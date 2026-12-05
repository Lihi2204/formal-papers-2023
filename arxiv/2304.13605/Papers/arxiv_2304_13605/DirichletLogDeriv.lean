module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13605.DirichletBounds

import Papers.arxiv_2304_13605.DirichletUncompleted
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Local Partial Fraction and Horizontal-Line Avoidance for `logDeriv χ.LFunction`

Internal analytic helper module for Section 4.2 (`QuadraticDensity.lean`) proving the
Borel–Carathéodory local partial-fraction expansion and horizontal/vertical contour bounds for
`logDeriv χ.LFunction`.
-/

public section

open Complex Real Filter Set Finset Metric
open scoped Topology

namespace Papers.arxiv_2304_13605

open DirichletCharacter

/-! ### Section 1: Polynomial product helpers and Borel–Carathéodory on closed balls -/

/-- Logarithmic derivative of a finite polynomial product `∏ ρ ∈ S, (z - ρ) ^ m ρ`. -/
private lemma logDeriv_prod_sub_pow {S : Finset ℂ} (m : ℂ → ℕ) {z : ℂ}
    (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hza : z ≠ a := hz a (Finset.mem_cons_self a s)
    have hzs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hfa : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hfs : (∏ ρ ∈ s, (z - ρ) ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs ρ hρ))
    have hda : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) ^ m a) z := by fun_prop
    have hds : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ ↦ by fun_prop
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs hda hds, ih hzs, Finset.sum_cons]
    congr 1
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ ↦ (w - a) ^ m a) z = (m a : ℂ) * (z - a) ^ (m a - 1) := by
      simp
    rw [hderiv]
    rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · simp [hm0]
    · have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      have hpow : (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) := by
        rw [← pow_succ, Nat.sub_add_cancel hmpos]
      rw [hpow]
      field_simp [hsub, pow_ne_zero _ hsub]

/-- Meromorphic order of `∏ ρ ∈ S, (w - ρ) ^ m ρ` at any point `z : ℂ`. -/
private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
    rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w
      simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) :=
        Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow (m ρ)
      exact (hdiff.analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza
        simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have hnz : z - a ≠ 0 := sub_ne_zero.mpr hza
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq, hsub_an.analyticOrderAt_eq_zero.mpr hnz]
          rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza
      simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

/-- Dividing `χ.LFunction` by the zero polynomial `∏ ρ ∈ S, (z - ρ) ^ m ρ` over
`S = dirichletZerosInClosedBall χ c 5` yields an entire function `g` with `χ.LFunction = P * g`
and `g z ≠ 0` on `closedBall c 5`. -/
private lemma exists_entire_quotient_on_closedBall {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (c : ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z : ℂ, χ.LFunction z =
        (∏ ρ ∈ dirichletZerosInClosedBall χ c 5, (z - ρ) ^ dirichletZeroOrder χ ρ) * g z) ∧
      (∀ z ∈ closedBall c 5, g z ≠ 0) := by
  set S : Finset ℂ := dirichletZerosInClosedBall χ c 5
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ dirichletZeroOrder χ ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  set g : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ χ.LFunction z / P z) univ
  have hgm : MeromorphicOn (fun z ↦ χ.LFunction z / P z) univ :=
    fun z _ ↦ (analyticAt_LFunction_of_ne_one hne z).meromorphicAt.div
      (hP_diff.analyticAt z).meromorphicAt
  have hgnf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hgord : ∀ z : ℂ, meromorphicOrderAt g z =
      if z ∈ S then 0 else ((dirichletZeroOrder χ z : ℤ) : WithTop ℤ) := by
    intro z
    dsimp only [g]
    rw [meromorphicOrderAt_toMeromorphicNFOn hgm (mem_univ z),
      fun_meromorphicOrderAt_div (analyticAt_LFunction_of_ne_one hne z).meromorphicAt
        (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow S (dirichletZeroOrder χ) z,
      meromorphicOrderAt_LFunction_eq hne z]
    split_ifs <;> simp
  have hg_an : ∀ z : ℂ, AnalyticAt ℂ g z := fun z ↦
    (hgnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
      rw [hgord z]; split_ifs <;> simp)
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z).differentiableAt
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod : ∀ z : ℂ, χ.LFunction z = P z * g z := by
    intro z
    have hge : χ.LFunction =ᶠ[𝓝[≠] z] fun w ↦ P w * g w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
            nhdsWithin_le_nhds
              ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne' hwS
          exact hw ⟨hwS, hne'⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hgm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z), hPne]
        with w hgw hPw
      have hgw' : g w = χ.LFunction w / P w := hgw
      rw [hgw', mul_div_cancel₀ _ hPw]
    exact (((analyticAt_LFunction_of_ne_one hne z).continuousAt
      |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hg_an z)).continuousAt).mp hge).eq_of_nhds
  refine ⟨g, hg_diff, hprod, fun z hz ↦ ?_⟩
  refine (hgnf (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp ?_
  rw [hgord z]
  by_cases hzS : z ∈ S
  · simp [hzS]
  · simp only [hzS, ↓reduceIte]
    have hnz : χ.LFunction z ≠ 0 :=
      fun h0 ↦ hzS ((mem_dirichletZerosInClosedBall hne).mpr ⟨hz, h0⟩)
    simp [(dirichletZeroOrder_eq_zero_iff hne).mpr hnz]

/-- Borel–Carathéodory + Cauchy derivative bound for a nonvanishing entire function `g` on
`ball c 5`: if `‖g z / g c‖ ≤ exp B` on `ball c 5` with `0 < B`, then
`‖logDeriv g s‖ ≤ 36 * B` for all `s ∈ closedBall c 4`. -/
private lemma norm_logDeriv_le_of_nonvanishing_ball {g : ℂ → ℂ} {c s : ℂ} {B : ℝ}
    (hB : 0 < B) (hg_diff : Differentiable ℂ g) (hg_ne : ∀ z ∈ ball c 5, g z ≠ 0)
    (hs : s ∈ closedBall c 4)
    (hbound : ∀ z ∈ ball c 5, Real.log (‖g z‖ / ‖g c‖) ≤ B) :
    ‖logDeriv g s‖ ≤ 36 * B := by
  have hsc : IsSimplyConnected (ball c 5) := by
    have : ContractibleSpace (ball c 5) := Metric.contractibleSpace_ball (by norm_num)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hg_diff.differentiableOn (by rintro ⟨z, hz, hz0⟩; exact hg_ne z hz hz0)
  set L₀ : ℂ → ℂ := fun w ↦ L (c + w) - L c
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 5) := by
    intro w hw
    have hcw : c + w ∈ ball c 5 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ L (c + u)) w :=
      ((hLd (c + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        (differentiableAt_id.const_add c)
    exact (hcomp.sub_const (L c)).differentiableWithinAt
  have hL₀_re : Set.MapsTo L₀ (ball 0 5) {z | z.re ≤ B} := by
    intro w hw
    have hcw : c + w ∈ ball c 5 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hce : c ∈ ball c 5 := mem_ball_self (by norm_num)
    have hexp : Complex.exp (L₀ w) = g (c + w) / g c := by
      simp only [L₀, Complex.exp_sub]
      rw [show Complex.exp (L (c + w)) = g (c + w) from hLeq hcw,
        show Complex.exp (L c) = g c from hLeq hce]
    have hnorm_exp : Real.exp (L₀ w).re = ‖g (c + w)‖ / ‖g c‖ := by
      rw [← Complex.norm_exp, hexp, norm_div]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact hbound (c + w) hcw
  have hL₀_norm : ∀ w ∈ closedBall (0 : ℂ) (9 / 2), ‖L₀ w‖ ≤ 18 * B := by
    intro w hw
    have hwn : ‖w‖ ≤ 9 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hw5 : w ∈ ball (0 : ℂ) 5 := by rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hB hL₀_diff hL₀_re (by norm_num) hw5 (by simp [L₀])
    calc ‖L₀ w‖ ≤ 2 * B * ‖w‖ / (5 - ‖w‖) := hbc
      _ ≤ 2 * B * (9 / 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
      _ = 18 * B := by ring
  have hsc_norm : ‖s - c‖ ≤ 4 := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hsub_cl : closedBall (s - c) (1 / 2) ⊆ ball (0 : ℂ) 5 := by
    intro w hw
    have h1 : ‖w - (s - c)‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
    rw [mem_ball, dist_zero_right]; linarith
  have hsub_cl' : sphere (s - c) (1 / 2) ⊆ closedBall (0 : ℂ) (9 / 2) := by
    intro w hw
    have h1 : ‖w - (s - c)‖ = 1 / 2 := by simpa only [mem_sphere, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
    rw [mem_closedBall, dist_zero_right]; linarith
  have hdiffcl : DiffContOnCl ℂ L₀ (ball (s - c) (1 / 2)) := by
    have hcl : closure (ball (s - c) (1 / 2)) ⊆ ball (0 : ℂ) 5 := by
      rw [closure_ball _ (by norm_num)]; exact hsub_cl
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub_cl), hL₀_diff.continuousOn.mono hcl⟩
  have hderiv_bd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s - c)
    (R := 1 / 2) (C := 18 * B) (by norm_num) hdiffcl (fun w hw ↦ hL₀_norm w (hsub_cl' hw))
  have hs_ball5 : s ∈ ball c 5 := by rw [mem_ball, dist_eq_norm]; linarith
  have hderiv_L₀ : deriv L₀ (s - c) = deriv L s := by
    have h1 : HasDerivAt L (deriv L s) s :=
      ((hLd s hs_ball5).differentiableAt (isOpen_ball.mem_nhds hs_ball5)).hasDerivAt
    have h1' : HasDerivAt L (deriv L (c + (s - c))) (c + (s - c)) := by
      simpa only [add_sub_cancel] using h1
    have h3 : HasDerivAt L₀ (deriv L (c + (s - c)) * 1) (s - c) :=
      (h1'.comp (s - c) ((hasDerivAt_id (s - c)).const_add c)).sub_const (L c)
    rw [h3.deriv, add_sub_cancel, mul_one]
  have hderiv_L : deriv L s = logDeriv g s :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ball5
  rw [← hderiv_L, ← hderiv_L₀]
  calc ‖deriv L₀ (s - c)‖ ≤ 18 * B / (1 / 2) := hderiv_bd
    _ = 36 * B := by ring

/-- **Borel–Carathéodory local partial fraction on `closedBall (3 + t * I) 4`**:
subtracting the zeros of `χ.LFunction` inside `closedBall (3 + t * I) 5` leaves a remainder of
norm `≤ C * log (q * (|t| + 4))`, uniformly in `q`, primitive `χ ≠ 1`, `t`, and
`s ∈ closedBall (3 + t * I) 4`. -/
theorem exists_norm_logDeriv_LFunction_sub_sum_closedBall_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (t : ℝ) (s : ℂ),
        s ∈ closedBall ((3 : ℂ) + (t : ℂ) * I) 4 → χ.LFunction s ≠ 0 →
        ‖logDeriv χ.LFunction s -
          ∑ ρ ∈ dirichletZerosInClosedBall χ ((3 : ℂ) + (t : ℂ) * I) 5,
            (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log ((q : ℝ) * (|t| + 4)) := by
  obtain ⟨C₁, A₁, B₁, hC₁, hA₁, hB₁, hstrip⟩ := exists_norm_LFunction_le_on_strip (-3) 9
  obtain ⟨C₂, hC₂, hcount⟩ := exists_sum_dirichletZeroOrder_closedBall_le
  set C₁' : ℝ := max 1 C₁
  obtain ⟨K₁, hK₁, hlogK⟩ := exists_log_strip_bound_le C₁' A₁ B₁ (le_max_left _ _) hA₁ hB₁
  set K₀ : ℝ := K₁ + C₂ * Real.log 5 + 1
  refine ⟨36 * K₀, by positivity, fun {q} _ χ hχ hne t s hs hLs ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  set c : ℂ := (3 : ℂ) + (t : ℂ) * I
  set S : Finset ℂ := dirichletZerosInClosedBall χ c 5
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ dirichletZeroOrder χ ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  obtain ⟨g, hg_diff, hprod, hg_ne⟩ := exists_entire_quotient_on_closedBall hne c
  set M : ℝ := C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < C₁' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hg_sphere : ∀ z ∈ sphere c 6, ‖g z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - c‖ = 6 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hP_ge1 : (1 : ℝ) ≤ ‖P z‖ := by
      rw [norm_prod, show (1 : ℝ) = ∏ _ ∈ S, (1 : ℝ) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun ρ hρ ↦ ?_
      rw [norm_pow]
      refine one_le_pow₀ ?_
      have hρdist : ‖ρ - c‖ ≤ 5 := by
        simpa only [mem_closedBall, dist_eq_norm] using
          ((mem_dirichletZerosInClosedBall hne).mp hρ).1
      have htri : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - ρ) (ρ - c)
      linarith
    have hPz_ne : P z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_ge1; linarith
    have hg_eq : ‖g z‖ = ‖χ.LFunction z‖ / ‖P z‖ := by
      have := congrArg norm (hprod z)
      rw [norm_mul] at this
      rw [eq_div_iff (norm_pos_iff.mpr hPz_ne).ne', mul_comm, ← this]
    rw [hg_eq]
    refine (div_le_self (norm_nonneg _) hP_ge1).trans ?_
    have hre_diff : |z.re - 3| ≤ 6 := by
      have h := Complex.abs_re_le_norm (z - c)
      simpa only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, hdist] using h
    have him_diff : |z.im - t| ≤ 6 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, hdist] using h
    have hzim : |z.im| ≤ |t| + 6 := by linarith [abs_sub_abs_le_abs_sub z.im t]
    have hrp : (|z.im| + 4) ^ B₁ ≤ (|t| + 10) ^ B₁ :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hqA_nn : 0 ≤ (q : ℝ) ^ A₁ := by positivity
    calc ‖χ.LFunction z‖ ≤ C₁ * (q : ℝ) ^ A₁ * (|z.im| + 4) ^ B₁ :=
            hstrip χ hχ hne z (by linarith [(abs_le.mp hre_diff).1])
              (by linarith [(abs_le.mp hre_diff).2])
      _ ≤ C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hqA_nn) hrp
            (by positivity) (by positivity)
  have hg_ball6 : ∀ z ∈ closedBall c 6, ‖g z‖ ≤ M := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_diff.diffContOnCl
      (fun w hw ↦ hg_sphere w (Metric.frontier_ball_subset_sphere hw))
      (by rwa [closure_ball c (by norm_num : (6 : ℝ) ≠ 0)])
  set N_S : ℕ := ∑ ρ ∈ S, dirichletZeroOrder χ ρ
  have hPc_le : ‖P c‖ ≤ (5 : ℝ) ^ N_S := by
    rw [norm_prod]
    calc ∏ ρ ∈ S, ‖(c - ρ) ^ dirichletZeroOrder χ ρ‖
        = ∏ ρ ∈ S, ‖c - ρ‖ ^ dirichletZeroOrder χ ρ :=
          Finset.prod_congr rfl fun ρ _ ↦ norm_pow _ _
      _ ≤ ∏ ρ ∈ S, (5 : ℝ) ^ dirichletZeroOrder χ ρ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ ?_
          have hρd : ‖c - ρ‖ ≤ 5 := by
            rw [norm_sub_rev]
            simpa only [mem_closedBall, dist_eq_norm] using
              ((mem_dirichletZerosInClosedBall hne).mp hρ).1
          gcongr
      _ = (5 : ℝ) ^ N_S := by rw [← Finset.prod_pow_eq_pow_sum]
  have hgc_ge : (1 / 2 : ℝ) * (5 : ℝ) ^ (-(N_S : ℝ)) ≤ ‖g c‖ := by
    have hLc := half_le_norm_LFunction_of_three_le_re χ (s := c) (by simp [c])
    have hprod_c := congrArg norm (hprod c)
    rw [norm_mul] at hprod_c
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have h1 : (1 / 2 : ℝ) ≤ (5 : ℝ) ^ N_S * ‖g c‖ := by
      calc (1 / 2 : ℝ) ≤ ‖χ.LFunction c‖ := hLc
        _ = ‖P c‖ * ‖g c‖ := hprod_c
        _ ≤ (5 : ℝ) ^ N_S * ‖g c‖ := by gcongr
    calc (1 / 2 : ℝ) * ((5 : ℝ) ^ N_S)⁻¹ = (1 / 2 : ℝ) / (5 : ℝ) ^ N_S := by ring
      _ ≤ ‖g c‖ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlogqt_pos : 0 < Real.log ((q : ℝ) * (|t| + 4)) :=
    Real.log_pos (by nlinarith [abs_nonneg t, (show (3 : ℝ) ≤ q by exact_mod_cast hq3)])
  set B_re : ℝ := K₀ * Real.log ((q : ℝ) * (|t| + 4))
  have hratio_log : ∀ z ∈ ball c 5, Real.log (‖g z‖ / ‖g c‖) ≤ B_re := by
    intro z hz
    have hz6 : z ∈ closedBall c 6 :=
      mem_closedBall.mpr (by linarith [mem_ball.mp hz])
    have hgc_pos : 0 < ‖g c‖ := norm_pos_iff.mpr (hg_ne c (mem_closedBall_self (by norm_num)))
    have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne z (ball_subset_closedBall hz))
    have hratio : ‖g z‖ / ‖g c‖ ≤
        (2 * C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁) * (5 : ℝ) ^ N_S := by
      calc ‖g z‖ / ‖g c‖ ≤ M / ((1 / 2 : ℝ) * (5 : ℝ) ^ (-(N_S : ℝ))) :=
              div_le_div₀ hM_pos.le (hg_ball6 z hz6) (by positivity) hgc_ge
        _ = (2 * C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁) * (5 : ℝ) ^ N_S := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; dsimp only [M]; field_simp
    have hlog_le := Real.log_le_log (div_pos hgz_pos hgc_pos) hratio
    have hp1 : (0 : ℝ) < 2 * C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁ := by
      have : (0 : ℝ) < C₁' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      positivity
    rw [Real.log_mul hp1.ne' (by positivity), Real.log_pow] at hlog_le
    have hN_mul : (N_S : ℝ) * Real.log 5 ≤ C₂ * Real.log 5 * Real.log ((q : ℝ) * (|t| + 4)) := by
      have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      calc (N_S : ℝ) * Real.log 5 ≤ (C₂ * Real.log ((q : ℝ) * (|t| + 4))) * Real.log 5 :=
              mul_le_mul_of_nonneg_right (hcount χ hχ hne t) hlog5
        _ = C₂ * Real.log 5 * Real.log ((q : ℝ) * (|t| + 4)) := by ring
    calc Real.log (‖g z‖ / ‖g c‖)
        ≤ Real.log (2 * C₁' * (q : ℝ) ^ A₁ * (|t| + 10) ^ B₁) + (N_S : ℝ) * Real.log 5 := hlog_le
      _ ≤ K₁ * Real.log ((q : ℝ) * (|t| + 4)) +
            C₂ * Real.log 5 * Real.log ((q : ℝ) * (|t| + 4)) +
            Real.log ((q : ℝ) * (|t| + 4)) := by linarith [hlogK hq3 t]
      _ = B_re := by dsimp only [B_re, K₀]; ring
  have hbd := norm_logDeriv_le_of_nonvanishing_ball (mul_pos (by positivity) hlogqt_pos) hg_diff
    (fun z hz ↦ hg_ne z (ball_subset_closedBall hz)) hs hratio_log
  have hs_notS : ∀ ρ ∈ S, s ≠ ρ := fun ρ hρ hEq ↦
    hLs (hEq ▸ ((mem_dirichletZerosInClosedBall hne).mp hρ).2)
  have hPs_ne : P s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs_notS ρ hρ))
  have hs_ball5 : s ∈ closedBall c 5 :=
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hs])
  have hlog_prod : logDeriv χ.LFunction s = logDeriv P s + logDeriv g s := by
    have hfn : χ.LFunction = P * g := funext hprod
    rw [hfn, logDeriv_mul s hPs_ne (hg_ne s hs_ball5) (hP_diff s) (hg_diff s)]
  have hident : logDeriv χ.LFunction s -
      ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) = logDeriv g s := by
    rw [hlog_prod, logDeriv_prod_sub_pow (dirichletZeroOrder χ) hs_notS]
    ring
  rw [hident]
  calc ‖logDeriv g s‖ ≤ 36 * B_re := hbd
    _ = 36 * K₀ * Real.log ((q : ℝ) * (|t| + 4)) := by dsimp only [B_re]; ring

/-! ### Section 2: Trivial zero isolation and local partial-fraction expansion -/

/-- The unique trivial zero of `χ.LFunction` in `[-1, 0]`: `0` when `χ` is even (`χ (-1) = 1`)
and `-1` when `χ` is odd (`χ (-1) = -1`). -/
@[expose] noncomputable def trivialZeroPole {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  let _ : Decidable χ.Even := Classical.propDecidable _
  if χ.Even then 0 else -1

/-- Definitional characterization of `trivialZeroPole`. -/
private lemma trivialZeroPole_eq {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (χ.Even → trivialZeroPole χ = 0) ∧ (χ.Odd → trivialZeroPole χ = -1) := by
  classical
  exact ⟨fun he ↦ by simp [trivialZeroPole, he],
    fun ho ↦ by simp [trivialZeroPole, Odd.not_even χ ho]⟩

/-- For an even character `χ`, `trivialZeroPole χ = 0`. -/
theorem trivialZeroPole_of_even {q : ℕ} {χ : DirichletCharacter ℂ q} (he : χ.Even) :
    trivialZeroPole χ = 0 :=
  (trivialZeroPole_eq χ).1 he

/-- For an odd character `χ`, `trivialZeroPole χ = -1`. -/
theorem trivialZeroPole_of_odd {q : ℕ} {χ : DirichletCharacter ℂ q} (ho : χ.Odd) :
    trivialZeroPole χ = -1 :=
  (trivialZeroPole_eq χ).2 ho

/-- Helper: every zero `ρ ∈ dirichletZerosInClosedBall χ (3 + s.im * I) 5` that is not in
`dirichletZeroFinset χ (s.im - 1) (s.im + 1)` and not equal to `trivialZeroPole χ` has
`1 ≤ ‖s - ρ‖` whenever `-1 ≤ s.re`. -/
private lemma one_le_norm_sub_of_not_band_of_ne_trivial {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s ρ : ℂ}
    (hs_lo : (-1 : ℝ) ≤ s.re)
    (hρ : ρ ∈ dirichletZerosInClosedBall χ ((3 : ℂ) + (s.im : ℂ) * I) 5)
    (hnot_band : ρ ∉ dirichletZeroFinset χ (s.im - 1) (s.im + 1))
    (hnot_triv : ρ ≠ trivialZeroPole χ) :
    (1 : ℝ) ≤ ‖s - ρ‖ := by
  have hLρ : χ.LFunction ρ = 0 := ((mem_dirichletZerosInClosedBall hne).mp hρ).2
  rcases re_mem_Ioo_or_im_eq_zero_of_LFunction_eq_zero hχ hne hLρ with ⟨h0, h1⟩ | ⟨_, hre0⟩
  · have hout : ¬ (s.im - 1 ≤ ρ.im ∧ ρ.im ≤ s.im + 1) := fun h ↦
      hnot_band ((mem_dirichletZeroFinset hne).mpr ⟨hLρ, h0, h1, h.1, h.2⟩)
    have him_ge : (1 : ℝ) ≤ |s.im - ρ.im| := by
      rw [not_and_or, not_le, not_le] at hout
      rcases hout with hlt | hgt
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have h := Complex.abs_im_le_norm (s - ρ)
    rw [sub_im] at h
    exact him_ge.trans h
  · have hρ_le : ρ.re ≤ -2 := by
      rcases (dirichlet_LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne hre0).mp hLρ with
        ⟨he, n, hn⟩ | ⟨ho, n, hn⟩
      · rcases eq_or_ne n 0 with rfl | hn0
        · exfalso; apply hnot_triv; rw [trivialZeroPole_of_even he]; simpa using hn
        · have hre := congrArg Complex.re hn
          simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
            sub_zero] at hre
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
          linarith
      · rcases eq_or_ne n 0 with rfl | hn0
        · exfalso; apply hnot_triv; rw [trivialZeroPole_of_odd ho]; linear_combination hn
        · have hre := congrArg Complex.re hn
          simp only [add_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
            mul_zero, sub_zero] at hre
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
          linarith
    have hre_ge : (1 : ℝ) ≤ |s.re - ρ.re| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [sub_re] at h
    exact hre_ge.trans h

/-- **Sharp local partial-fraction expansion of `logDeriv χ.LFunction` on `-1 ≤ s.re ≤ 2`**:
for every primitive nonprincipal character `χ : DirichletCharacter ℂ q` and every `s : ℂ` with
`-1 ≤ s.re ≤ 2` and `χ.LFunction s ≠ 0`, subtracting the nontrivial zeros with `|Im ρ - Im s| ≤ 1`
and the simple trivial zero at `trivialZeroPole χ` (`0` if `χ.Even`, `-1` if `χ.Odd`) leaves a
remainder of norm `≤ C * log (q * (|s.im| + 4))`, uniformly in `q`, `χ`, and `s`. -/
theorem exists_norm_logDeriv_LFunction_sub_sum_trivial_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ s : ℂ,
        (-1 : ℝ) ≤ s.re → s.re ≤ 2 → χ.LFunction s ≠ 0 →
        ‖logDeriv χ.LFunction s - (s - trivialZeroPole χ)⁻¹ -
          ∑ ρ ∈ dirichletZeroFinset χ (s.im - 1) (s.im + 1),
            (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log ((q : ℝ) * (|s.im| + 4)) := by
  classical
  obtain ⟨C₁, hC₁, hpf⟩ := exists_norm_logDeriv_LFunction_sub_sum_closedBall_le
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_sum_dirichletZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + C₂ + 1 / Real.log 2, by positivity, fun {q} _ χ hχ hne s hs_lo hs_hi hLs ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  set c : ℂ := (3 : ℂ) + (s.im : ℂ) * I
  set S : Finset ℂ := dirichletZerosInClosedBall χ c 5
  set B : Finset ℂ := dirichletZeroFinset χ (s.im - 1) (s.im + 1)
  set ρ₀ : ℂ := trivialZeroPole χ
  have hs_ball : s ∈ closedBall c 4 := by
    have hsc : s - c = ((s.re - 3 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [mem_closedBall, dist_eq_norm, hsc, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hB_sub : B ⊆ S := fun ρ hρ ↦ by
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    refine (mem_dirichletZerosInClosedBall hne).mpr ⟨?_, hL⟩
    rw [mem_closedBall, dist_eq_norm]
    have hre : |(ρ - c).re| ≤ 3 := by
      rw [show (ρ - c).re = ρ.re - 3 by simp [c], abs_le]; exact ⟨by linarith, by linarith⟩
    have him : |(ρ - c).im| ≤ 1 := by
      rw [show (ρ - c).im = ρ.im - s.im by simp [c], abs_le]; exact ⟨by linarith, by linarith⟩
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hρ₀_notB : ρ₀ ∉ B := fun hmem ↦ by
    have h0 := ((mem_dirichletZeroFinset hne).mp hmem).2.1
    rcases χ.even_or_odd with h | h
    · simp [ρ₀, trivialZeroPole_of_even h] at h0
    · simp [ρ₀, trivialZeroPole_of_odd h] at h0; norm_num at h0
  have hord_ρ₀ : dirichletZeroOrder χ ρ₀ = 1 := by
    rcases χ.even_or_odd with he | ho
    · simpa [ρ₀, trivialZeroPole_of_even he] using dirichletZeroOrder_zero_of_even hχ hne he
    · simpa [ρ₀, trivialZeroPole_of_odd ho] using dirichletZeroOrder_neg_one_of_odd hχ hne ho
  have hpf_s := hpf χ hχ hne s.im s hs_ball hLs
  have hcnt_s := hcnt χ hχ hne s.im
  have hsplit_S : ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) =
      (∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) +
      (∑ ρ ∈ S \ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) :=
    (Finset.sum_sdiff hB_sub).symm.trans (add_comm _ _)
  have hrest_bd : ∀ E : Finset ℂ, E ⊆ S \ B → ρ₀ ∉ E →
      ‖∑ ρ ∈ E, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
        C₂ * Real.log ((q : ℝ) * (|s.im| + 4)) := fun E hE hE0 ↦
    calc ‖∑ ρ ∈ E, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ E, ‖(dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ E, (dirichletZeroOrder χ ρ : ℝ) := Finset.sum_le_sum fun ρ hρ ↦ by
            have hmem := Finset.mem_sdiff.mp (hE hρ)
            have hne0 : ρ ≠ ρ₀ := fun h ↦ hE0 (h ▸ hρ)
            have hd1 := one_le_norm_sub_of_not_band_of_ne_trivial hχ hne hs_lo hmem.1 hmem.2 hne0
            rw [norm_div, Complex.norm_natCast]
            exact div_le_self (Nat.cast_nonneg _) hd1
      _ = ((∑ ρ ∈ E, dirichletZeroOrder χ ρ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((∑ ρ ∈ S, dirichletZeroOrder χ ρ : ℕ) : ℝ) := by
            exact_mod_cast Finset.sum_le_sum_of_subset (hE.trans Finset.sdiff_subset)
      _ ≤ C₂ * Real.log ((q : ℝ) * (|s.im| + 4)) := hcnt_s
  have hlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|s.im| + 4)) :=
    Real.log_le_log zero_lt_two
      (by nlinarith [abs_nonneg s.im, (show (3 : ℝ) ≤ q by exact_mod_cast hq3)])
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log ((q : ℝ) * (|s.im| + 4)) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  rw [show (s - ρ₀)⁻¹ = (1 : ℂ) / (s - ρ₀) by rw [one_div]]
  by_cases hρ₀S : ρ₀ ∈ S
  · have hsplit_SB : ∑ ρ ∈ S \ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) =
        (dirichletZeroOrder χ ρ₀ : ℂ) / (s - ρ₀) +
        ∑ ρ ∈ (S \ B).erase ρ₀, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hρ₀S, hρ₀_notB⟩)).symm
    have hident : logDeriv χ.LFunction s - (1 : ℂ) / (s - ρ₀) -
        ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) =
        (logDeriv χ.LFunction s - ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) +
        ∑ ρ ∈ (S \ B).erase ρ₀, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) := by
      rw [hsplit_S, hsplit_SB, hord_ρ₀, Nat.cast_one]; ring
    rw [hident]
    have hrem := hrest_bd ((S \ B).erase ρ₀) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    have htri := norm_add_le
      (logDeriv χ.LFunction s - ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ (S \ B).erase ρ₀, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
    linarith
  · have hLρ₀ : χ.LFunction ρ₀ = 0 := by
      rcases χ.even_or_odd with he | ho
      · simpa [ρ₀, trivialZeroPole_of_even he] using
          (dirichlet_LFunction_zero_eq_zero_iff_even hχ hne).mpr he
      · rw [show ρ₀ = -1 from trivialZeroPole_of_odd ho]
        exact (dirichlet_LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne (by simp)).mpr
          (Or.inr ⟨ho, 0, by simp⟩)
    have hdist_gt5 : 5 < ‖ρ₀ - c‖ := by
      by_contra hle; push Not at hle
      exact hρ₀S ((mem_dirichletZerosInClosedBall hne).mpr
        ⟨by rwa [mem_closedBall, dist_eq_norm], hLρ₀⟩)
    have hρ₀_im : ρ₀.im = 0 := by
      rcases χ.even_or_odd with h | h
      · simp [ρ₀, trivialZeroPole_of_even h]
      · simp [ρ₀, trivialZeroPole_of_odd h]
    have hρ₀_re : |ρ₀.re - 3| ≤ 4 := by
      rcases χ.even_or_odd with h | h
      · simp [ρ₀, trivialZeroPole_of_even h]; norm_num
      · simp [ρ₀, trivialZeroPole_of_odd h]; norm_num
    have hsim_gt1 : (1 : ℝ) ≤ |s.im| := by
      have htri := Complex.norm_le_abs_re_add_abs_im (ρ₀ - c)
      rw [show (ρ₀ - c).re = ρ₀.re - 3 by simp [c],
        show (ρ₀ - c).im = -s.im by simp [c, hρ₀_im], abs_neg] at htri
      linarith
    have hinv_le1 : ‖(1 : ℂ) / (s - ρ₀)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      have h := Complex.abs_im_le_norm (s - ρ₀)
      rw [sub_im, hρ₀_im, sub_zero] at h
      exact hsim_gt1.trans h
    have hident : logDeriv χ.LFunction s - (1 : ℂ) / (s - ρ₀) -
        ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) =
        (logDeriv χ.LFunction s - ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) +
        (∑ ρ ∈ S \ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) -
        (1 : ℂ) / (s - ρ₀) := by rw [hsplit_S]; ring
    rw [hident]
    have hrem := hrest_bd (S \ B) Finset.Subset.rfl (fun h ↦ hρ₀S (Finset.mem_sdiff.mp h).1)
    have h1 := norm_sub_le
      ((logDeriv χ.LFunction s - ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) +
        ∑ ρ ∈ S \ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
      ((1 : ℂ) / (s - ρ₀))
    have h2 := norm_add_le
      (logDeriv χ.LFunction s - ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ S \ B, (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
    linarith

/-- **Local partial-fraction expansion away from the trivial zero**:
for any `δ > 0`, there exists `C > 0` such that whenever `s` satisfies `-1 ≤ s.re ≤ 2`,
`χ.LFunction s ≠ 0`, and `δ ≤ ‖s - trivialZeroPole χ‖` (which holds automatically at `s = 1`, on
`s.re = -1 / 2`, or whenever `|s.im| ≥ δ`),
`‖logDeriv χ.LFunction s - ∑ ρ ∈ dirichletZeroFinset χ (s.im - 1) (s.im + 1),
  (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤ C * log (q * (|s.im| + 4))`. -/
theorem exists_norm_logDeriv_LFunction_sub_sum_le_of_dist {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ s : ℂ,
        (-1 : ℝ) ≤ s.re → s.re ≤ 2 → χ.LFunction s ≠ 0 →
        δ ≤ ‖s - trivialZeroPole χ‖ →
        ‖logDeriv χ.LFunction s -
          ∑ ρ ∈ dirichletZeroFinset χ (s.im - 1) (s.im + 1),
            (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log ((q : ℝ) * (|s.im| + 4)) := by
  classical
  obtain ⟨C₀, hC₀, hpf⟩ := exists_norm_logDeriv_LFunction_sub_sum_trivial_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ + 1 / (δ * Real.log 2), by positivity, fun {q} _ χ hχ hne s hs_lo hs_hi hLs hdist ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have htriv : ‖(s - trivialZeroPole χ)⁻¹‖ ≤ 1 / δ := by
    rw [norm_inv, one_div]; exact inv_anti₀ hδ hdist
  have hlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|s.im| + 4)) :=
    Real.log_le_log zero_lt_two
      (by nlinarith [abs_nonneg s.im, (show (3 : ℝ) ≤ q by exact_mod_cast hq3)])
  have h1δ : 1 / δ ≤ (1 / (δ * Real.log 2)) * Real.log ((q : ℝ) * (|s.im| + 4)) := by
    have h2 := mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_ge)
      (by positivity : (0 : ℝ) ≤ 1 / δ)
    linarith [show (1 / (δ * Real.log 2)) * Real.log ((q : ℝ) * (|s.im| + 4)) =
      (1 / δ) * (Real.log ((q : ℝ) * (|s.im| + 4)) / Real.log 2) by ring]
  have htri := norm_add_le
    (logDeriv χ.LFunction s - (s - trivialZeroPole χ)⁻¹ -
      ∑ ρ ∈ dirichletZeroFinset χ (s.im - 1) (s.im + 1),
        (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
    (s - trivialZeroPole χ)⁻¹
  rw [show (logDeriv χ.LFunction s - (s - trivialZeroPole χ)⁻¹ -
      ∑ ρ ∈ dirichletZeroFinset χ (s.im - 1) (s.im + 1),
        (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) + (s - trivialZeroPole χ)⁻¹ =
      logDeriv χ.LFunction s - ∑ ρ ∈ dirichletZeroFinset χ (s.im - 1) (s.im + 1),
        (dirichletZeroOrder χ ρ : ℂ) / (s - ρ) by ring] at htri
  linarith [hpf χ hχ hne s hs_lo hs_hi hLs]

/-! ### Section 3: Vertical-line bound on `Re s = -1 / 2` and horizontal-line avoidance -/

/-- **Vertical-line bound on `Re s = -1 / 2`**:
`‖logDeriv χ.LFunction (-1 / 2 + t * I)‖ ≤ C * log (q * (|t| + 4))`, uniformly in `q`,
primitive nonprincipal `χ`, and `t : ℝ`. -/
theorem exists_norm_logDeriv_LFunction_neg_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
        ‖logDeriv χ.LFunction ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          C * Real.log ((q : ℝ) * (|t| + 4)) := by
  classical
  obtain ⟨C₁, hC₁, hpf⟩ :=
    exists_norm_logDeriv_LFunction_sub_sum_le_of_dist (δ := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  refine ⟨C₁ + 2 * C₂, by positivity, fun {q} _ χ hχ hne t ↦ ?_⟩
  set s : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hLs : χ.LFunction s ≠ 0 := by
    intro h0
    rcases (dirichlet_LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne (by linarith)).mp h0 with
      ⟨_, n, hn⟩ | ⟨_, n, hn⟩
    · have hre := congrArg Complex.re hn
      simp only [hs_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero] at hre
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num at hre
      · have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        linarith
    · have hre := congrArg Complex.re hn
      simp only [add_re, hs_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
        mul_zero, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdist : (1 / 2 : ℝ) ≤ ‖s - trivialZeroPole χ‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (s - trivialZeroPole χ))
    rcases χ.even_or_odd with h | h
    · simp [trivialZeroPole_of_even h, hs_re]; norm_num
    · simp [trivialZeroPole_of_odd h, hs_re]; norm_num
  have hpf_s := hpf χ hχ hne s (by linarith) (by linarith) hLs hdist
  rw [hs_im] at hpf_s
  have hsum_bd : ‖∑ ρ ∈ dirichletZeroFinset χ (t - 1) (t + 1),
      (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
      2 * C₂ * Real.log ((q : ℝ) * (|t| + 4)) :=
    calc ‖∑ ρ ∈ dirichletZeroFinset χ (t - 1) (t + 1),
            (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ dirichletZeroFinset χ (t - 1) (t + 1),
            ‖(dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ dirichletZeroFinset χ (t - 1) (t + 1),
            2 * (dirichletZeroOrder χ ρ : ℝ) := Finset.sum_le_sum fun ρ hρ ↦ by
          have h0 : 0 < ρ.re := ((mem_dirichletZeroFinset hne).mp hρ).2.1
          have hd : (1 / 2 : ℝ) ≤ ‖s - ρ‖ := by
            have h := Complex.abs_re_le_norm (s - ρ)
            rw [sub_re, hs_re, abs_of_neg (by linarith)] at h; linarith
          rw [norm_div, Complex.norm_natCast]
          calc (dirichletZeroOrder χ ρ : ℝ) / ‖s - ρ‖
              ≤ (dirichletZeroOrder χ ρ : ℝ) / (1 / 2) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hd
            _ = 2 * (dirichletZeroOrder χ ρ : ℝ) := by ring
      _ = 2 * (dirichletZeroCount χ (t - 1) (t + 1) : ℝ) := by
            rw [← Finset.mul_sum, dirichletZeroCount_cast_eq_sum]
      _ ≤ 2 * (C₂ * Real.log ((q : ℝ) * (|t| + 4))) := by gcongr; exact hcnt χ hχ hne t
      _ = 2 * C₂ * Real.log ((q : ℝ) * (|t| + 4)) := by ring
  have htri := norm_add_le
    (logDeriv χ.LFunction s -
      ∑ ρ ∈ dirichletZeroFinset χ (t - 1) (t + 1), (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ dirichletZeroFinset χ (t - 1) (t + 1), (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
  rw [sub_add_cancel] at htri
  linarith

/-- Pigeonhole gap lemma: given a finite set `F` of reals, there exists `T' ∈ [T + 1/4, T + 3/4]`
at distance at least `1 / (4 * (F.card + 1))` from every element of `F`. -/
private lemma exists_mem_Icc_dist_ge_of_finset (F : Finset ℝ) (T : ℝ) :
    ∃ T' : ℝ, T + 1 / 4 ≤ T' ∧ T' ≤ T + 3 / 4 ∧
      ∀ y ∈ F, (1 : ℝ) / (4 * (F.card + 1 : ℝ)) ≤ |T' - y| := by
  classical
  set M : ℕ := F.card + 1
  set δ : ℝ := (1 : ℝ) / (4 * (M : ℝ))
  set pts : Finset ℕ := Finset.range (M + 1)
  let p : ℕ → ℝ := fun k ↦ T + 1 / 4 + (k : ℝ) / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hbad_card : (pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ).card ≤ F.card := by
    let bad := pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ
    have hchoose : ∀ k ∈ bad, ∃ y ∈ F, |p k - y| < δ :=
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    let f : ℕ → ℝ := fun k ↦ if h : ∃ y ∈ F, |p k - y| < δ then h.choose else 0
    refine Finset.card_le_card_of_injOn f (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hfeq ↦ ?_)
    · have hex := hchoose k hk
      simp only [f, hex, ↓reduceDIte]
      exact hex.choose_spec.1
    · have hex₁ := hchoose k₁ hk₁
      have hex₂ := hchoose k₂ hk₂
      simp only [f, hex₁, hex₂, ↓reduceDIte] at hfeq
      have h1 : |p k₁ - hex₁.choose| < δ := hex₁.choose_spec.2
      have h2 : |p k₂ - hex₁.choose| < δ := by rw [hfeq]; exact hex₂.choose_spec.2
      have hdiff : |p k₁ - p k₂| < 2 * δ := by
        have htri := abs_sub_le (p k₁) hex₁.choose (p k₂)
        rw [abs_sub_comm hex₁.choose (p k₂)] at htri
        linarith
      have hpdiff : |p k₁ - p k₂| = |(k₁ : ℝ) - (k₂ : ℝ)| / (2 * (M : ℝ)) := by
        dsimp only [p]
        have : T + 1 / 4 + (k₁ : ℝ) / (2 * (M : ℝ)) -
            (T + 1 / 4 + (k₂ : ℝ) / (2 * (M : ℝ))) =
            ((k₁ : ℝ) - (k₂ : ℝ)) / (2 * (M : ℝ)) := by ring
        rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
      rw [hpdiff, show 2 * δ = 1 / (2 * (M : ℝ)) by dsimp only [δ]; ring,
        div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (M : ℝ))] at hdiff
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      linarith
  have hlt : (pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ).card < pts.card := by
    rw [Finset.card_range]; omega
  obtain ⟨k, hkpts, hkbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hk_le : k ≤ M := by have := Finset.mem_range.mp hkpts; omega
  refine ⟨p k, ?_, ?_, fun y hy ↦ ?_⟩
  · dsimp only [p]; linarith [show 0 ≤ (k : ℝ) / (2 * (M : ℝ)) by positivity]
  · dsimp only [p]
    have hle : (k : ℝ) / (2 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
      have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
      linarith
    linarith
  · by_contra hlt'; push Not at hlt'
    have hltδ : |p k - y| < δ := by dsimp only [δ, M]; push_cast; exact hlt'
    exact hkbad (Finset.mem_filter.mpr ⟨hkpts, ⟨y, hy, hltδ⟩⟩)

/-- Helper: given a unit-band zero count bound `C₂`, there exists `T' ∈ [T + 1/4, T + 3/4]`
separated from all nontrivial zero ordinates `|ρ.im|` with `T - 1 ≤ |ρ.im| ≤ T + 3` by at least
`1 / (4 * (12 * C₂ * log (q * (T + 4)) + 1))`. -/
private lemma exists_horizontal_ordinate_gap {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {C₂ T : ℝ} (hC₂ : 0 < C₂) (hT : 2 ≤ T)
    (hcnt : ∀ u : ℝ, (dirichletZeroCount χ (u - 1) (u + 1) : ℝ) ≤
      C₂ * Real.log ((q : ℝ) * (|u| + 4))) :
    ∃ T' : ℝ, T + 1 / 4 ≤ T' ∧ T' ≤ T + 3 / 4 ∧
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        T - 1 ≤ |ρ.im| → |ρ.im| ≤ T + 3 →
        (1 : ℝ) / (4 * (12 * C₂ * Real.log ((q : ℝ) * (T + 4)) + 1)) ≤ |T' - (|ρ.im|)| := by
  classical
  have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlog_shift : ∀ y : ℝ, |y| ≤ T + 2 →
      Real.log ((q : ℝ) * (|y| + 4)) ≤ 2 * Real.log ((q : ℝ) * (T + 4)) := fun y hy ↦ by
    have hle : (q : ℝ) * (|y| + 4) ≤ ((q : ℝ) * (T + 4)) ^ (2 : ℕ) := by
      have h1 : |y| + 4 ≤ 2 * (T + 4) := by linarith
      have h2 : (2 : ℝ) ≤ (q : ℝ) * (T + 4) := by nlinarith
      nlinarith
    calc Real.log ((q : ℝ) * (|y| + 4))
        ≤ Real.log (((q : ℝ) * (T + 4)) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log ((q : ℝ) * (T + 4)) := by rw [Real.log_pow]; ring
  set Spos := dirichletZeroFinset χ (T - 1) (T + 1) ∪ dirichletZeroFinset χ (T + 1) (T + 3)
  set Sneg :=
    dirichletZeroFinset χ (-(T + 3)) (-(T + 1)) ∪ dirichletZeroFinset χ (-(T + 1)) (-(T - 1))
  set F : Finset ℝ := (Spos ∪ Sneg).image fun ρ ↦ |ρ.im|
  obtain ⟨T', hT'lo, hT'hi, hT'gap⟩ := exists_mem_Icc_dist_ge_of_finset F T
  have hcard_band : ∀ u : ℝ, |u| ≤ T + 2 →
      ((dirichletZeroFinset χ (u - 1) (u + 1)).card : ℝ) ≤
        2 * C₂ * Real.log ((q : ℝ) * (T + 4)) := fun u hu ↦ by
    have hcard_le : (dirichletZeroFinset χ (u - 1) (u + 1)).card ≤
        dirichletZeroCount χ (u - 1) (u + 1) :=
      card_dirichletZeroFinset_le_dirichletZeroCount hne (u - 1) (u + 1)
    nlinarith [(Nat.cast_le.mpr hcard_le).trans (hcnt u), hlog_shift u hu]
  have hF_card : (F.card : ℝ) ≤ 12 * C₂ * Real.log ((q : ℝ) * (T + 4)) := by
    have hnat : F.card ≤
        (dirichletZeroFinset χ (T - 1) (T + 1)).card +
        (dirichletZeroFinset χ (T + 1) (T + 3)).card +
        ((dirichletZeroFinset χ (-(T + 3)) (-(T + 1))).card +
          (dirichletZeroFinset χ (-(T + 1)) (-(T - 1))).card) :=
      Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
        (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
    have hcast : (F.card : ℝ) ≤
        ((dirichletZeroFinset χ (T - 1) (T + 1)).card : ℝ) +
        ((dirichletZeroFinset χ (T + 1) (T + 3)).card : ℝ) +
        (((dirichletZeroFinset χ (-(T + 3)) (-(T + 1))).card : ℝ) +
          ((dirichletZeroFinset χ (-(T + 1)) (-(T - 1))).card : ℝ)) := by exact_mod_cast hnat
    have hc1 := hcard_band T (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hc2 := hcard_band (T + 2) (by rw [abs_of_nonneg (by linarith)])
    have hc3 := hcard_band (-(T + 2)) (by rw [abs_neg, abs_of_nonneg (by linarith)])
    have hc4 := hcard_band (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
    rw [show T + 2 - 1 = T + 1 by ring, show T + 2 + 1 = T + 3 by ring] at hc2
    rw [show -(T + 2) - 1 = -(T + 3) by ring, show -(T + 2) + 1 = -(T + 1) by ring] at hc3
    rw [show -T - 1 = -(T + 1) by ring, show -T + 1 = -(T - 1) by ring] at hc4
    linarith
  refine ⟨T', hT'lo, hT'hi, fun ρ hLρ h0 h1 hlo hhi ↦ ?_⟩
  have hmem_F : |ρ.im| ∈ F := by
    refine Finset.mem_image.mpr ⟨ρ, Finset.mem_union.mpr ?_, rfl⟩
    rcases le_or_gt 0 ρ.im with hnn | hneg
    · left; rw [abs_of_nonneg hnn] at hlo hhi; rw [Finset.mem_union]
      by_cases hmid : ρ.im ≤ T + 1
      · left; exact (mem_dirichletZeroFinset hne).mpr ⟨hLρ, h0, h1, hlo, hmid⟩
      · right; exact (mem_dirichletZeroFinset hne).mpr ⟨hLρ, h0, h1, by linarith, hhi⟩
    · right; rw [abs_of_neg hneg] at hlo hhi; rw [Finset.mem_union]
      by_cases hmid : ρ.im ≤ -(T + 1)
      · left; exact (mem_dirichletZeroFinset hne).mpr ⟨hLρ, h0, h1, by linarith, hmid⟩
      · right; exact (mem_dirichletZeroFinset hne).mpr ⟨hLρ, h0, h1, by linarith, by linarith⟩
  exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) (hT'gap |ρ.im| hmem_F)

/-- **Horizontal-line avoidance & bound for `logDeriv χ.LFunction`**:
for every primitive nonprincipal `χ : DirichletCharacter ℂ q` and every `T ≥ 2`, there exists
`T' ∈ [T, T + 1]` avoiding all zero ordinates `|ρ.im|` of `χ.LFunction` such that
`‖logDeriv χ.LFunction (σ ± T' * I)‖ ≤ C * (log (q * (T + 4))) ^ 2` uniformly for `-1 ≤ σ ≤ 2`,
with `C > 0` independent of `q`, `χ`, and `T`. -/
theorem exists_horizontal_line_logDeriv_LFunction_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T →
        ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
          (∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≠ T') ∧
          ∀ σ : ℝ, (-1 : ℝ) ≤ σ → σ ≤ 2 →
            ‖logDeriv χ.LFunction ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
              C * (Real.log ((q : ℝ) * (T + 4))) ^ 2 ∧
            ‖logDeriv χ.LFunction ((σ : ℂ) - (T' : ℂ) * I)‖ ≤
              C * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hpf⟩ := exists_norm_logDeriv_LFunction_sub_sum_le_of_dist (δ := 1) one_pos
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_big : ℝ := (2 * C₁) / Real.log 2 + 2 * C₂ * (48 * C₂ + 4 / Real.log 2)
  refine ⟨C_big, by positivity, fun {q} _ χ hχ hne T hT ↦ ?_⟩
  have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogT_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (T + 4)) :=
    Real.log_le_log zero_lt_two (by nlinarith)
  have hlogT_pos : 0 < Real.log ((q : ℝ) * (T + 4)) := hlog2.trans_le hlogT_ge
  obtain ⟨T', hT'lo, hT'hi, hgap⟩ := exists_horizontal_ordinate_gap hne hC₂ hT (hcnt χ hχ hne)
  have hT'_pos : 0 < T' := by linarith
  set δ₀ : ℝ := 1 / (4 * (12 * C₂ * Real.log ((q : ℝ) * (T + 4)) + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hno_zero : ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≠ T' := fun ρ hLρ hEq ↦ by
    rcases re_mem_Ioo_or_im_eq_zero_of_LFunction_eq_zero hχ hne hLρ with ⟨h0, h1⟩ | ⟨him0, _⟩
    · have hg := hgap ρ hLρ h0 h1 (by linarith) (by linarith)
      rw [hEq, sub_self, abs_zero] at hg; linarith
    · rw [him0, abs_zero] at hEq; linarith
  have hbound_sign : ∀ y : ℝ, |y| = T' → ∀ σ : ℝ, (-1 : ℝ) ≤ σ → σ ≤ 2 →
      ‖logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        C_big * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := fun y hy σ hσlo hσhi ↦ by
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = y := by simp [s]
    have hLs : χ.LFunction s ≠ 0 := fun h0 ↦ hno_zero s h0 (by rw [hs_im, hy])
    have hdist1 : (1 : ℝ) ≤ ‖s - trivialZeroPole χ‖ := by
      have h := Complex.abs_im_le_norm (s - trivialZeroPole χ)
      have him : (s - trivialZeroPole χ).im = y := by
        rcases χ.even_or_odd with h | h
        · simp [trivialZeroPole_of_even h, hs_im]
        · simp [trivialZeroPole_of_odd h, hs_im]
      rw [him, hy] at h; linarith
    have hpf_s := hpf χ hχ hne s (by linarith) (by linarith) hLs hdist1
    rw [hs_im] at hpf_s
    have hlog_y : Real.log ((q : ℝ) * (|y| + 4)) ≤ 2 * Real.log ((q : ℝ) * (T + 4)) := by
      have hle : (q : ℝ) * (|y| + 4) ≤ ((q : ℝ) * (T + 4)) ^ (2 : ℕ) := by
        have h1 : |y| + 4 ≤ 2 * (T + 4) := by linarith
        have h2 : (2 : ℝ) ≤ (q : ℝ) * (T + 4) := by nlinarith
        nlinarith
      calc Real.log ((q : ℝ) * (|y| + 4))
          ≤ Real.log (((q : ℝ) * (T + 4)) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log ((q : ℝ) * (T + 4)) := by rw [Real.log_pow]; ring
    have hsum_bd : ‖∑ ρ ∈ dirichletZeroFinset χ (y - 1) (y + 1),
        (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
        (1 / δ₀) * (2 * C₂ * Real.log ((q : ℝ) * (T + 4))) :=
      calc ‖∑ ρ ∈ dirichletZeroFinset χ (y - 1) (y + 1),
              (dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ dirichletZeroFinset χ (y - 1) (y + 1),
              ‖(dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ dirichletZeroFinset χ (y - 1) (y + 1),
              (1 / δ₀) * (dirichletZeroOrder χ ρ : ℝ) := Finset.sum_le_sum fun ρ hρ ↦ by
            obtain ⟨hLρ, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
            have hdist_ge : δ₀ ≤ ‖s - ρ‖ := by
              have habs : |y - ρ.im| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
              have hlo' : T - 1 ≤ |ρ.im| := by linarith [abs_sub_abs_le_abs_sub y ρ.im]
              have hhi' : |ρ.im| ≤ T + 3 := by
                have hsub := abs_sub_abs_le_abs_sub ρ.im y
                rw [abs_sub_comm] at hsub; linarith
              have h2 := abs_abs_sub_abs_le_abs_sub y ρ.im
              rw [hy] at h2
              have h3 := Complex.abs_im_le_norm (s - ρ)
              rw [sub_im, hs_im] at h3
              exact (hgap ρ hLρ h0 h1 hlo' hhi').trans (h2.trans h3)
            rw [norm_div, Complex.norm_natCast]
            calc (dirichletZeroOrder χ ρ : ℝ) / ‖s - ρ‖
                ≤ (dirichletZeroOrder χ ρ : ℝ) / δ₀ :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ₀_pos hdist_ge
              _ = (1 / δ₀) * (dirichletZeroOrder χ ρ : ℝ) := by ring
        _ = (1 / δ₀) * (dirichletZeroCount χ (y - 1) (y + 1) : ℝ) := by
              rw [← Finset.mul_sum, dirichletZeroCount_cast_eq_sum]
        _ ≤ (1 / δ₀) * (C₂ * Real.log ((q : ℝ) * (|y| + 4))) := by gcongr; exact hcnt χ hχ hne y
        _ ≤ (1 / δ₀) * (2 * C₂ * Real.log ((q : ℝ) * (T + 4))) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log ((q : ℝ) * (T + 4)) := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT_ge
    have hinv_δ : 1 / δ₀ ≤ (48 * C₂ + 4 / Real.log 2) * Real.log ((q : ℝ) * (T + 4)) := by
      rw [show 1 / δ₀ = 4 * (12 * C₂ * Real.log ((q : ℝ) * (T + 4)) + 1) by
        dsimp only [δ₀]; rw [one_div_one_div]]
      have h4 : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log ((q : ℝ) * (T + 4)) := by
        have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show 4 * (1 / Real.log 2 * Real.log ((q : ℝ) * (T + 4))) =
          4 / Real.log 2 * Real.log ((q : ℝ) * (T + 4)) by ring]
      nlinarith
    have hterm1 : C₁ * Real.log ((q : ℝ) * (|y| + 4)) ≤
        ((2 * C₁) / Real.log 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by
      have hlog_sq : Real.log ((q : ℝ) * (T + 4)) ≤
          (1 / Real.log 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1_le hlogT_pos.le
        linarith [sq (Real.log ((q : ℝ) * (T + 4)))]
      calc C₁ * Real.log ((q : ℝ) * (|y| + 4))
          ≤ (2 * C₁) * Real.log ((q : ℝ) * (T + 4)) := by nlinarith
        _ ≤ (2 * C₁) * ((1 / Real.log 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2) := by gcongr
        _ = (2 * C₁) / Real.log 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by ring
    have hterm2 : (1 / δ₀) * (2 * C₂ * Real.log ((q : ℝ) * (T + 4))) ≤
        2 * C₂ * (48 * C₂ + 4 / Real.log 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2 :=
      calc (1 / δ₀) * (2 * C₂ * Real.log ((q : ℝ) * (T + 4)))
          ≤ ((48 * C₂ + 4 / Real.log 2) * Real.log ((q : ℝ) * (T + 4))) *
              (2 * C₂ * Real.log ((q : ℝ) * (T + 4))) := by gcongr
        _ = 2 * C₂ * (48 * C₂ + 4 / Real.log 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by ring
    have htri := norm_add_le
      (logDeriv χ.LFunction s -
        ∑ ρ ∈ dirichletZeroFinset χ (y - 1) (y + 1), (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ dirichletZeroFinset χ (y - 1) (y + 1), (dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
    rw [sub_add_cancel] at htri
    dsimp only [C_big]
    linarith
  refine ⟨T', by linarith, by linarith, hno_zero, fun σ hσlo hσhi ↦ ?_⟩
  refine ⟨hbound_sign T' (abs_of_pos hT'_pos) σ hσlo hσhi, ?_⟩
  rw [show (σ : ℂ) - (T' : ℂ) * I = (σ : ℂ) + ((-T' : ℝ) : ℂ) * I by push_cast; ring]
  exact hbound_sign (-T') (by rw [abs_neg, abs_of_pos hT'_pos]) σ hσlo hσhi

end Papers.arxiv_2304_13605

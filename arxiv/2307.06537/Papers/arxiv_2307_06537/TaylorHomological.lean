module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Papers.arxiv_2307_06537.SpectralSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Complex Taylor Expansion and Homological Jet Uniqueness

This module provides the local complex Taylor approximation, Fréchet derivative symmetry of
homogeneous Taylor terms, asymptotic vanishing of homogeneous polynomial sums, and multilinear
uniqueness for the homological equation on `range Π_c`, supporting Theorem `Thm_BF` in
Section 3.2 of M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing Manifolds
for Anticipating Tipping Points and Higher-order Critical Transitions* (`arXiv:2307.06537v2`,
compiled from `OPM_transitions_arXiv_v2.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_06537.isLittleO_sub_taylor_sum_of_contDiffAt`
- `Papers.arxiv_2307_06537.iteratedFDeriv_update_eq_snoc`
- `Papers.arxiv_2307_06537.fderiv_taylorTerm_eq`
- `Papers.arxiv_2307_06537.homog_sum_eq_zero_of_isLittleO`
- `Papers.arxiv_2307_06537.homological_multilinear_eq_zero`

## Source correspondence

Corresponds to the invariant-manifold Taylor-jet uniqueness argument for Theorem `Thm_BF` in
Section 3.2 (`Eq_homoligical`, `Eq_NR`, lines 397–421) of `OPM_transitions_arXiv_v2.tex`
(`arXiv:2307.06537v2`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_06537

open scoped InnerProductSpace Topology ContDiff Nat
open MeasureTheory NormedSpace Set Filter Asymptotics ContinuousLinearMap

/-- Local complex Taylor approximation: for `1 ≤ m` and `ContDiffAt ℂ m f 0`,
`f(x) - ∑_{j=0}^m (j!)⁻¹ D^j f(0)(x,...,x) = o(‖x‖^m)` as `x → 0`. -/
theorem isLittleO_sub_taylor_sum_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {m : ℕ} (hm : 1 ≤ m) {f : E → F} (hf : ContDiffAt ℂ m f 0) :
    (fun x : E ↦ f x - ∑ j ∈ Finset.range (m + 1),
      (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j f 0 (fun _ ↦ x)) =o[𝓝 0] (fun x : E ↦ ‖x‖ ^ m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hfR : ContDiffAt ℝ (n + 1 : ℕ) f 0 := hf.restrict_scalars ℝ
  have hres : ∀ (j : ℕ) (_ : j ≤ n + 1) (x : E),
      (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j f 0 (fun _ ↦ x) =
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f 0 (fun _ ↦ x) := by
    intro j hj x
    have h1 : (iteratedFDeriv ℂ j f 0).restrictScalars ℝ = iteratedFDeriv ℝ j f 0 :=
      (hf.of_le (by exact_mod_cast hj)).restrictScalars_iteratedFDeriv
    have h2 : iteratedFDeriv ℂ j f 0 (fun _ ↦ x) = iteratedFDeriv ℝ j f 0 (fun _ ↦ x) := by
      simpa using congrArg (fun M ↦ M (fun _ ↦ x)) h1
    rw [h2, ← Complex.coe_smul]
    congr 1; push_cast; rfl
  have heq_fun : (fun x : E ↦ f x - ∑ j ∈ Finset.range (n + 2),
        (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j f 0 (fun _ ↦ x)) =
      fun x : E ↦ f x - ∑ j ∈ Finset.range (n + 2),
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f 0 (fun _ ↦ x) := by
    funext x; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ hres j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) x
  rw [heq_fun]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h_ev1 : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ (n + 1 : ℕ) f y :=
    hfR.eventually (by simp)
  have h_cont : ContinuousAt (iteratedFDeriv ℝ (n + 1) f) 0 :=
    (hfR.iteratedFDeriv_right (i := n + 1) (m := 0) (by simp)).continuousAt
  have h_ev2 : ∀ᶠ y in 𝓝 (0 : E),
      ‖iteratedFDeriv ℝ (n + 1) f y - iteratedFDeriv ℝ (n + 1) f 0‖ ≤ c := by
    have hball := Metric.closedBall_mem_nhds (iteratedFDeriv ℝ (n + 1) f 0) hc
    filter_upwards [h_cont.preimage_mem_nhds hball] with y hy
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (h_ev1.and h_ev2)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun x hx ↦ ?_
  have hx_lt : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n + 1 : ℕ) f (0 + t • x) ∧
      ‖iteratedFDeriv ℝ (n + 1) f (0 + t • x) - iteratedFDeriv ℝ (n + 1) f 0‖ ≤ c := by
    intro t ht
    refine hδ ?_
    rw [dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx_lt
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (x := (0 : E)) (y := x) (n := n)
    (fun t ht ↦ by simpa using (hseg t ht).1)
  simp_rw [zero_add] at htaylor
  have hint_w : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n : ℝ) + 1)⁻¹ := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n), sub_zero, sub_self,
      integral_pow]
    simp
  have hlast : ((n + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (n + 1) f 0 (fun _ ↦ x) =
      (n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f 0 (fun _ ↦ x) := by
    rw [intervalIntegral.integral_smul_const, hint_w, smul_smul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, mul_inv, mul_comm]
  have hcont_seg : ContinuousOn
      (fun t : ℝ ↦ (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (t • x) (fun _ ↦ x))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hct : ContinuousAt (iteratedFDeriv ℝ (n + 1) f) (t • x) := by
      have hcd := (hseg t ht).1
      rw [zero_add] at hcd
      exact (hcd.iteratedFDeriv_right (i := n + 1) (m := 0) (by simp)).continuousAt
    have hs : ContinuousAt (fun s : ℝ ↦ s • x) t :=
      (continuous_id.smul continuous_const).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ ↦ iteratedFDeriv ℝ (n + 1) f (s • x) (fun _ ↦ x)) t :=
      (continuous_eval_const (fun _ ↦ x)).continuousAt.comp
        (ContinuousAt.comp (g := iteratedFDeriv ℝ (n + 1) f) hct hs)
    exact (((continuous_const.sub continuous_id).pow n).continuousAt.smul
      hcomp).continuousWithinAt
  have hdiff_eq : f x - ∑ j ∈ Finset.range (n + 2),
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f 0 (fun _ ↦ x) =
      (n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • (iteratedFDeriv ℝ (n + 1) f (t • x) -
          iteratedFDeriv ℝ (n + 1) f 0) (fun _ ↦ x) := by
    rw [Finset.sum_range_succ, htaylor, add_sub_add_left_eq_sub, hlast, ← smul_sub]
    congr 1
    have hcont_c : Continuous fun t : ℝ ↦
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f 0 (fun _ ↦ x) :=
      ((continuous_const.sub continuous_id).pow n).smul continuous_const
    rw [← intervalIntegral.integral_sub hcont_seg.intervalIntegrable
      (hcont_c.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [smul_sub]
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbound : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • (iteratedFDeriv ℝ (n + 1) f (t • x) -
        iteratedFDeriv ℝ (n + 1) f 0) (fun _ ↦ x)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (c * ‖x‖ ^ (n + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (((continuous_const.sub continuous_id).pow n).mul continuous_const
        |>.intervalIntegrable 0 1)
    filter_upwards with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1t : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.2 ht.2) n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t]
    refine mul_le_mul_of_nonneg_left ?_ h1t
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ (n + 1) f (t • x) - iteratedFDeriv ℝ (n + 1) f 0) (fun _ ↦ x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    have hcr := (hseg t ht').2
    rw [zero_add] at hcr
    exact hle.trans (mul_le_mul_of_nonneg_right hcr (pow_nonneg (norm_nonneg x) _))
  rw [intervalIntegral.integral_mul_const, hint_w] at hbound
  have hfac_le : ((n + 1)! : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  have hrhs : ‖‖x‖ ^ (n + 1)‖ = ‖x‖ ^ (n + 1) :=
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _)
  rw [hrhs]
  calc (n ! : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ n • (iteratedFDeriv ℝ (n + 1) f (t • x) -
            iteratedFDeriv ℝ (n + 1) f 0) (fun _ ↦ x)‖
      ≤ (n ! : ℝ)⁻¹ * (((n : ℝ) + 1)⁻¹ * (c * ‖x‖ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((n + 1)! : ℝ)⁻¹ * (c * ‖x‖ ^ (n + 1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv]; ring
    _ ≤ 1 * (c * ‖x‖ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right hfac_le (mul_nonneg hc.le (pow_nonneg (norm_nonneg x) _))
    _ = c * ‖x‖ ^ (n + 1) := one_mul _

private lemma iteratedFDeriv_swap_last_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℂ (m + 2 : ℕ) f x) (X V : E) :
    iteratedFDeriv ℂ (m + 1) (fderiv ℂ f) x (Fin.snoc (fun _ ↦ X) V) X =
      iteratedFDeriv ℂ (m + 2) f x (Fin.snoc (fun _ ↦ X) V) := by
  have hfd : ContDiffAt ℂ (m + 1 : ℕ) (fderiv ℂ f) x :=
    hf.fderiv_right (by norm_cast)
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have hsymm : ∀ᶠ y in 𝓝 x,
      fderiv ℂ (fderiv ℂ f) y V X = fderiv ℂ (fderiv ℂ f) y X V := by
    have h2 : ContDiffAt ℂ (2 : ℕ) f x := hf.of_le (by norm_cast; omega)
    filter_upwards [h2.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by simp) V X
  let ev : E → E → (E →L[ℂ] E →L[ℂ] F) →L[ℂ] F := fun a b ↦
    (ContinuousLinearMap.apply ℂ F b).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] F) a)
  have hev_eq :
      (ev V X ∘ fderiv ℂ (fderiv ℂ f)) =ᶠ[𝓝 x] (ev X V ∘ fderiv ℂ (fderiv ℂ f)) :=
    hsymm
  have hdd : ContDiffAt ℂ (m : ℕ) (fderiv ℂ (fderiv ℂ f)) x :=
    hfd.fderiv_right (by norm_cast)
  have hswap : iteratedFDeriv ℂ m (fderiv ℂ (fderiv ℂ f)) x (fun _ ↦ X) V X =
      iteratedFDeriv ℂ m (fderiv ℂ (fderiv ℂ f)) x (fun _ ↦ X) X V := by
    have h1 := (hev_eq.iteratedFDeriv (𝕜 := ℂ) m).eq_of_nhds
    have hL := (ev V X).iteratedFDeriv_comp_left hdd (le_refl (m : ℕ∞ω))
    have hR := (ev X V).iteratedFDeriv_comp_left hdd (le_refl (m : ℕ∞ω))
    have h2 := congrArg (fun M ↦ M (fun _ ↦ X)) (hL.symm.trans (h1.trans hR))
    simpa [ev] using h2
  rw [hswap]
  have hback1 : iteratedFDeriv ℂ m (fderiv ℂ (fderiv ℂ f)) x (fun _ ↦ X) X =
      iteratedFDeriv ℂ (m + 1) (fderiv ℂ f) x (fun _ ↦ X) := by
    rw [iteratedFDeriv_succ_apply_right]; rfl
  rw [hback1]
  have hback2 : iteratedFDeriv ℂ (m + 2) f x (Fin.snoc (fun _ : Fin (m + 1) ↦ X) V) =
      iteratedFDeriv ℂ (m + 1) (fderiv ℂ f) x (fun _ ↦ X) V := by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact hback2.symm

section

universe u₁ u₂

private theorem iteratedFDeriv_update_eq_snoc_aux
    {E : Type u₁} {F : Type (max u₁ u₂)}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℂ (m + 1 : ℕ) f x) (X V : E)
    (p : Fin (m + 1)) :
    iteratedFDeriv ℂ (m + 1) f x (Function.update (fun _ ↦ X) p V) =
      iteratedFDeriv ℂ (m + 1) f x (Fin.snoc (fun _ ↦ X) V) := by
  induction m generalizing f F with
  | zero =>
    congr 1; ext i; fin_cases p; fin_cases i; simp [Fin.snoc]
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ p
    · congr 1; ext i
      refine Fin.lastCases (by simp) (fun q ↦ by simp [Fin.castSucc_ne_last]) i
    · intro q
      have hinit : Fin.init (Function.update (fun _ : Fin (m + 2) ↦ X) q.castSucc V) =
          Function.update (fun _ : Fin (m + 1) ↦ X) q V := by
        ext i; simp [Fin.init, Function.update]
      have hlast :
          Function.update (fun _ : Fin (m + 2) ↦ X) q.castSucc V (Fin.last (m + 1)) = X := by
        simp [Function.update, (Fin.castSucc_ne_last q).symm]
      rw [iteratedFDeriv_succ_apply_right, hinit, hlast]
      have hfd : ContDiffAt ℂ (m + 1 : ℕ) (fderiv ℂ f) x :=
        hf.fderiv_right (by norm_cast)
      rw [ih hfd, iteratedFDeriv_swap_last_two hf X V]

end

/-- Local symmetry of `iteratedFDeriv ℂ` on vectors of the form
`Function.update (fun _ ↦ X) p V`. -/
theorem iteratedFDeriv_update_eq_snoc
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℂ (m + 1 : ℕ) f x) (X V : E)
    (p : Fin (m + 1)) :
    iteratedFDeriv ℂ (m + 1) f x (Function.update (fun _ ↦ X) p V) =
      iteratedFDeriv ℂ (m + 1) f x (Fin.snoc (fun _ ↦ X) V) := by
  cases m with
  | zero =>
    congr 1; ext i; fin_cases p; fin_cases i; simp [Fin.snoc]
  | succ m =>
    refine Fin.lastCases ?_ ?_ p
    · congr 1; ext i
      refine Fin.lastCases (by simp) (fun q ↦ by simp [Fin.castSucc_ne_last]) i
    · intro q
      have hinit : Fin.init (Function.update (fun _ : Fin (m + 2) ↦ X) q.castSucc V) =
          Function.update (fun _ : Fin (m + 1) ↦ X) q V := by
        ext i; simp [Fin.init, Function.update]
      have hlast :
          Function.update (fun _ : Fin (m + 2) ↦ X) q.castSucc V (Fin.last (m + 1)) = X := by
        simp [Function.update, (Fin.castSucc_ne_last q).symm]
      rw [iteratedFDeriv_succ_apply_right, hinit, hlast]
      have hfd : ContDiffAt ℂ (m + 1 : ℕ) (fderiv ℂ f) x :=
        hf.fderiv_right (by norm_cast)
      rw [iteratedFDeriv_update_eq_snoc_aux hfd, iteratedFDeriv_swap_last_two hf X V]

/-- Fréchet derivative of a homogeneous Taylor term `((j+1)!)⁻¹ D^{j+1} f(0)(X,...,X)` matches
`(j!)⁻¹ D^j (Df)(0)(X,...,X)`. -/
theorem fderiv_taylorTerm_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {j : ℕ} {f : E → F} (hf : ContDiffAt ℂ (j + 1 : ℕ) f 0) (X V : E) :
    fderiv ℂ (fun Y ↦ ((j + 1)! : ℂ)⁻¹ • iteratedFDeriv ℂ (j + 1) f 0 (fun _ ↦ Y)) X V =
      (j ! : ℂ)⁻¹ • iteratedFDeriv ℂ j (fderiv ℂ f) 0 (fun _ ↦ X) V := by
  let M := iteratedFDeriv ℂ (j + 1) f 0
  have hdM : HasFDerivAt (fun Y ↦ M (fun _ ↦ Y))
      (∑ p : Fin (j + 1), (M.toContinuousLinearMap (fun _ ↦ X) p).comp
        (ContinuousLinearMap.id ℂ E)) X :=
    HasFDerivAt.multilinear_comp (f := M) (fun _ : Fin (j + 1) ↦ hasFDerivAt_id X)
  have hd : HasFDerivAt
      (fun Y ↦ ((j + 1)! : ℂ)⁻¹ • iteratedFDeriv ℂ (j + 1) f 0 (fun _ ↦ Y))
      (((j + 1)! : ℂ)⁻¹ • ∑ p : Fin (j + 1),
        (M.toContinuousLinearMap (fun _ ↦ X) p).comp (ContinuousLinearMap.id ℂ E)) X :=
    hdM.const_smul ((j + 1)! : ℂ)⁻¹
  rw [hd.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have hsum : ∑ p : Fin (j + 1), M (Function.update (fun _ ↦ X) p V) =
      ((j + 1 : ℕ) : ℂ) • M (Fin.snoc (fun _ ↦ X) V) := by
    have hcongr : ∀ p ∈ (Finset.univ : Finset (Fin (j + 1))),
        M (Function.update (fun _ ↦ X) p V) = M (Fin.snoc (fun _ ↦ X) V) := fun p _ ↦
      iteratedFDeriv_update_eq_snoc hf X V p
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul]
  have hfac : ((j + 1)! : ℂ)⁻¹ * ((j + 1 : ℕ) : ℂ) = (j ! : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    have h2 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    field_simp [h1, h2]
  rw [hfac]
  congr 1
  simp only [M, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

/-- If a finite polynomial `∑_{m=2}^k t^m v_m` in `t > 0` is `o(t^k)` as `t → 0⁺`, then every
vector coefficient `v_m` (`2 ≤ m ≤ k`) vanishes. -/
theorem homog_sum_eq_zero_of_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {v : ℕ → E}
    (h : (fun t : ℝ ↦ ∑ m ∈ Finset.Icc 2 k, t ^ m • v m) =o[𝓝[Ioi 0] 0] (fun t : ℝ ↦ t ^ k)) :
    ∀ m ∈ Finset.Icc 2 k, v m = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmk : m ≤ k := (Finset.mem_Icc.1 hm).2
    have hsplit : ∀ t : ℝ, ∑ j ∈ Finset.Icc 2 k, t ^ j • v j =
        t ^ m • v m + ∑ j ∈ Finset.Ioc m k, t ^ j • v j := by
      intro t
      have hpart : Finset.Icc 2 k = Finset.Ico 2 m ∪ insert m (Finset.Ioc m k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
          Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ico 2 m) (insert m (Finset.Ioc m k)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hj1 hj2; omega
      rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hlow : ∑ j ∈ Finset.Ico 2 m, t ^ j • v j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.1 hj
        rw [ih j hj'.2 (Finset.mem_Icc.2 ⟨hj'.1, hj'.2.le.trans hmk⟩), smul_zero]
      rw [hlow, zero_add]
    have htail : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j)
        (𝓝[Ioi 0] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j) :=
        continuous_finsetSum _ fun j _ ↦ (continuous_pow _).smul continuous_const
      have hval : (∑ j ∈ Finset.Ioc m k, (0 : ℝ) ^ (j - m) • v j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hpos : j - m ≠ 0 := by have := (Finset.mem_Ioc.1 hj).1; omega
        rw [zero_pow hpos, zero_smul]
      simpa [hval] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hbigO : (fun t : ℝ ↦ t ^ k) =O[𝓝[Ioi 0] 0] (fun t : ℝ ↦ t ^ m) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Ioi 0] (0 : ℝ) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with t ht
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _),
        Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
      exact pow_le_pow_of_le_one ht.1.le ht.2.le hmk
    have hm_o := h.trans_isBigO hbigO
    have hdiv_zero : Tendsto (fun t : ℝ ↦ v m + ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j)
        (𝓝[Ioi 0] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev := (Asymptotics.isLittleO_iff.1 hm_o) (half_pos hε)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
      have ht_pos : 0 < t := htpos
      have htm_pos : 0 < t ^ m := pow_pos ht_pos m
      have heq_t : t ^ m • (v m + ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j) =
          ∑ j ∈ Finset.Icc 2 k, t ^ j • v j := by
        rw [hsplit t, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_smul, ← pow_add, Nat.add_sub_of_le (Finset.mem_Ioc.1 hj).1.le]
      rw [dist_zero_right]
      have hnorm : t ^ m * ‖v m + ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j‖ ≤
          (ε / 2) * t ^ m := by
        have h1 : t ^ m * ‖v m + ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j‖ =
            ‖t ^ m • (v m + ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j)‖ := by
          rw [norm_smul, Real.norm_of_nonneg htm_pos.le]
        rw [h1, heq_t]
        simpa [Real.norm_of_nonneg htm_pos.le] using ht
      have hle : ‖v m + ∑ j ∈ Finset.Ioc m k, t ^ (j - m) • v j‖ ≤ ε / 2 :=
        le_of_mul_le_mul_right (by linarith) htm_pos
      linarith
    have hvm : Tendsto (fun _ : ℝ ↦ v m) (𝓝[Ioi 0] 0) (𝓝 0) := by
      have hsub := hdiv_zero.sub htail
      simpa using hsub
    exact tendsto_nhds_unique tendsto_const_nhds hvm

/-- Uniqueness of homogeneous degree-`m` multilinear solutions to the homological equation on
`H_c = range Π_c` under non-resonance `∑_p λ_{j_p} - λ_n ≠ 0`. -/
theorem homological_multilinear_eq_zero {N m : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (hNRm : ∀ (j : Fin m → Fin N) (n : Fin N),
      (∀ p : Fin m, (j p).val < mc) → mc ≤ n.val → (∑ p : Fin m, lam (j p)) - lam n ≠ 0)
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hsmall : ∀ X : EuclideanSpace ℂ (Fin N), spectralCoarseProj e eStar mc X = X →
      spectralSmallProj e eStar mc (M (fun _ ↦ X)) = M (fun _ ↦ X))
    (hhom : ∀ X : EuclideanSpace ℂ (Fin N), spectralCoarseProj e eStar mc X = X →
      fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) X (coarseLinearOp A e eStar mc X) -
        smallLinearOp A e eStar mc (M (fun _ ↦ X)) = 0) :
    ∀ X : EuclideanSpace ℂ (Fin N), spectralCoarseProj e eStar mc X = X → M (fun _ ↦ X) = 0 := by
  let Pc := spectralCoarseProj e eStar mc
  let Ac := coarseLinearOp A e eStar mc
  let As := smallLinearOp A e eStar mc
  let coarseIdx := Finset.univ.filter (fun j : Fin N ↦ j.val < mc)
  let coarseTuples := Fintype.piFinset (fun _ : Fin m ↦ coarseIdx)
  have hinner_As : ∀ (n : Fin N), mc ≤ n.val → ∀ y : EuclideanSpace ℂ (Fin N),
      inner ℂ (eStar n) (As y) = lam n * inner ℂ (eStar n) y := by
    intro n hn y
    obtain ⟨_, hbiorth, hexp⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
    conv_lhs => rw [hexp y]
    dsimp only [As]
    rw [smallLinearOp_def]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single n]
    · rw [smallOp_eigen_of_ge hA mc hn, inner_smul_right, hbiorth]; simp [mul_comm]
    · intro i _ hin
      by_cases hi : mc ≤ i.val
      · rw [smallOp_eigen_of_ge hA mc hi, inner_smul_right, hbiorth]; simp [hin]
      · rw [smallOp_eigen_of_lt hA mc (Nat.lt_of_not_le hi)]; simp
    · intro hmem; exact absurd (Finset.mem_univ n) hmem
  have hmode_zero : ∀ (n : Fin N), mc ≤ n.val → ∀ (X : EuclideanSpace ℂ (Fin N)),
      Pc X = X → inner ℂ (eStar n) (M (fun _ ↦ X)) = 0 := by
    intro n hn
    let a : (Fin m → Fin N) → ℂ := fun j ↦ inner ℂ (eStar n) (M (fun p ↦ e (j p)))
    let mon : (Fin m → Fin N) → (Fin N →₀ ℕ) := fun j ↦ ∑ p : Fin m, Finsupp.single (j p) 1
    have hprod_X : ∀ j : Fin m → Fin N,
        (∏ p : Fin m, (MvPolynomial.X (j p) : MvPolynomial (Fin N) ℂ)) =
          MvPolynomial.monomial (mon j) 1 := by
      intro j
      have hsub : ∀ s : Finset (Fin m),
          (∏ p ∈ s, (MvPolynomial.X (j p) : MvPolynomial (Fin N) ℂ)) =
            MvPolynomial.monomial (∑ p ∈ s, Finsupp.single (j p) 1) 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
      exact hsub Finset.univ
    let poly : MvPolynomial (Fin N) ℂ :=
      ∑ j ∈ coarseTuples, MvPolynomial.C (a j) * ∏ p : Fin m, MvPolynomial.X (j p)
    let polyQ : MvPolynomial (Fin N) ℂ :=
      ∑ j ∈ coarseTuples,
        MvPolynomial.C (((∑ p : Fin m, lam (j p)) - lam n) * a j) *
          ∏ p : Fin m, MvPolynomial.X (j p)
    have heval_poly : ∀ X : EuclideanSpace ℂ (Fin N), Pc X = X →
        MvPolynomial.eval (fun i ↦ inner ℂ (eStar i) X) poly =
          inner ℂ (eStar n) (M (fun _ ↦ X)) := by
      intro X hX
      conv_rhs => rw [← hX, spectralCoarseProj_apply]
      have hmulti := M.toMultilinearMap.map_sum_finset
        (g := fun (_ : Fin m) (i : Fin N) ↦ inner ℂ (eStar i) X • e i)
        (A := fun _ : Fin m ↦ coarseIdx)
      simp only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.map_smul_univ]
        at hmulti
      rw [hmulti, inner_sum]
      simp only [poly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
        inner_smul_right, a]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have heval_polyQ : ∀ X : EuclideanSpace ℂ (Fin N), Pc X = X →
        MvPolynomial.eval (fun i ↦ inner ℂ (eStar i) X) polyQ = 0 := by
      intro X hX
      have h0 : inner ℂ (eStar n)
          (fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) X (Ac X) - As (M (fun _ ↦ X))) = 0 := by
        rw [hhom X hX, inner_zero_right]
      have hdM : fderiv ℂ (fun Y ↦ M (fun _ ↦ Y)) X (Ac X) =
          ∑ q : Fin m, M (Function.update (fun _ ↦ X) q (Ac X)) := by
        have hd : HasFDerivAt (fun Y ↦ M (fun _ ↦ Y))
            (∑ p : Fin m, (M.toContinuousLinearMap (fun _ ↦ X) p).comp
              (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)))) X :=
          HasFDerivAt.multilinear_comp (f := M) (fun _ : Fin m ↦ hasFDerivAt_id X)
        rw [hd.fderiv]
        simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
      have hAcX : Ac X = ∑ i ∈ coarseIdx, (lam i * inner ℂ (eStar i) X) • e i := by
        conv_lhs => rw [← hX, spectralCoarseProj_apply]
        dsimp only [Ac]
        rw [coarseLinearOp_def, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_smul, coarseOp_eigen_of_lt hA mc (Finset.mem_filter.1 hi).2, smul_smul, mul_comm]
      have hterm : ∀ q : Fin m,
          inner ℂ (eStar n) (M (Function.update (fun _ ↦ X) q (Ac X))) =
            ∑ j ∈ coarseTuples, lam (j q) * a j * ∏ p : Fin m, inner ℂ (eStar (j p)) X := by
        intro q
        have harg : Function.update (fun _ : Fin m ↦ X) q (Ac X) =
            fun p : Fin m ↦ ∑ i ∈ coarseIdx,
              (if p = q then lam i * inner ℂ (eStar i) X else inner ℂ (eStar i) X) • e i := by
          funext p
          by_cases hpq : p = q
          · subst hpq; simp [hAcX]
          · simp only [Function.update, hpq, ↓reduceIte]
            rw [← spectralCoarseProj_apply]; exact hX.symm
        rw [harg]
        have hmulti := M.toMultilinearMap.map_sum_finset
          (g := fun (p : Fin m) (i : Fin N) ↦
            (if p = q then lam i * inner ℂ (eStar i) X else inner ℂ (eStar i) X) • e i)
          (A := fun _ : Fin m ↦ coarseIdx)
        simp only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.map_smul_univ]
          at hmulti
        rw [hmulti, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right]
        have hprod : (∏ p : Fin m,
            if p = q then lam (j p) * inner ℂ (eStar (j p)) X else inner ℂ (eStar (j p)) X) =
            lam (j q) * ∏ p : Fin m, inner ℂ (eStar (j p)) X := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
            ← Finset.mul_prod_erase Finset.univ (fun p ↦ inner ℂ (eStar (j p)) X)
              (Finset.mem_univ q)]
          simp only [↓reduceIte, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          simp [(Finset.mem_erase.1 hp).1]
        rw [hprod]; simp only [a]; ring
      rw [inner_sub_right, hdM, inner_sum, hinner_As n hn, ← heval_poly X hX] at h0
      simp_rw [hterm] at h0
      rw [Finset.sum_comm] at h0
      simp only [polyQ, poly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
        MvPolynomial.eval_X] at h0 ⊢
      rw [← h0, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    have hpolyQ_zero : polyQ = 0 := by
      refine MvPolynomial.funext fun c ↦ ?_
      let X : EuclideanSpace ℂ (Fin N) := ∑ i ∈ coarseIdx, c i • e i
      have hXc : Pc X = X := by
        simp only [Pc, X, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_smul, spectralCoarseProj_eigen_of_lt hA mc (Finset.mem_filter.1 hi).2]
      have hcoord : ∀ i ∈ coarseIdx, inner ℂ (eStar i) X = c i := by
        intro i hi
        obtain ⟨_, hbiorth, _⟩ := (isBiorthogonalEigenbasis_iff A lam e eStar).1 hA
        simp only [X, inner_sum, inner_smul_right, hbiorth, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hmem; exact absurd hi hmem
      have heval_eq : MvPolynomial.eval c polyQ =
          MvPolynomial.eval (fun i ↦ inner ℂ (eStar i) X) polyQ := by
        simp only [polyQ, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        congr 1
        refine Finset.prod_congr rfl fun p _ ↦
          (hcoord (j p) (Fintype.mem_piFinset.1 hj p)).symm
      rw [heval_eq, heval_polyQ X hXc, map_zero]
    have hpoly_zero : poly = 0 := by
      ext d
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hcoeff_poly : poly.coeff d =
          ∑ j ∈ coarseTuples, if mon j = d then a j else 0 := by
        simp only [poly, MvPolynomial.coeff_sum, hprod_X, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial]
      have hcoeff_Q : polyQ.coeff d =
          (d.sum (fun i r ↦ (r : ℂ) * lam i) - lam n) * poly.coeff d := by
        simp only [polyQ, MvPolynomial.coeff_sum, hprod_X, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, hcoeff_poly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hjd
        · congr 1
          have hlam : d.sum (fun i r ↦ (r : ℂ) * lam i) = ∑ p : Fin m, lam (j p) := by
            rw [← hjd]
            simp only [mon]
            rw [← Finsupp.sum_finsetSum_index (by intro _; simp)
              (by intro _ _ _; push_cast; ring)]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp [Finsupp.sum_single_index]
          rw [hlam]
        · simp
      rw [hpolyQ_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_Q
      by_contra hne
      have hex : ∃ j ∈ coarseTuples, mon j = d := by
        by_contra hno
        push Not at hno
        have hz : poly.coeff d = 0 := by
          rw [hcoeff_poly]
          exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno j hj)
        exact hne hz
      obtain ⟨j, hj, hjd⟩ := hex
      have hlam_ne : d.sum (fun i r ↦ (r : ℂ) * lam i) - lam n ≠ 0 := by
        have hlam : d.sum (fun i r ↦ (r : ℂ) * lam i) = ∑ p : Fin m, lam (j p) := by
          rw [← hjd]
          simp only [mon]
          rw [← Finsupp.sum_finsetSum_index (by intro _; simp)
            (by intro _ _ _; push_cast; ring)]
          exact Finset.sum_congr rfl fun p _ ↦ by simp [Finsupp.sum_single_index]
        rw [hlam]
        exact hNRm j n (fun p ↦ (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hj p)).2) hn
      exact mul_ne_zero hlam_ne hne hcoeff_Q.symm
    intro X hX
    rw [← heval_poly X hX, hpoly_zero, map_zero]
  intro X hX
  rw [← hsmall X hX, spectralSmallProj_apply]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [hmode_zero n (Finset.mem_filter.1 hn).2 X hX, zero_smul]

end Papers.arxiv_2307_06537

end

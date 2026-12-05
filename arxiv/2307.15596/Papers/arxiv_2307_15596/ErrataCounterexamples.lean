module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15596.Defs

import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2307_15596.ContinuousFramework
import Papers.arxiv_2307_15596.Preliminaries
import Papers.arxiv_2307_15596.Prop38OscillationCounterexample
import TauCeti.Analysis.Calculus.Gradient

/-!
# Statement Discrepancy Counterexamples for Proposition 3.7 and Proposition 3.8

Explicit Lean 4 counterexamples showing the necessity of the statement repairs in `Proposition 3.7`
(`\label{convergence IRG constant}`, `main.tex:577-591`) and `Proposition 3.8`
(`\label{convergence IRG KL}`, `main.tex:593-602`), under standard Lean axioms.

## Main declarations

- `errata_counterexample_prop_3_7_tau2_and_disjunction`: refutes the literal `τ₂ < 2L` bound and
  inclusive `∨`-disjunction in `Proposition 3.7`.
- `errata_counterexample_prop_3_8_kl`: refutes the literal `τ₂ < 2L` bound, shows failure of
  R-linear convergence (`convergence_irg_kl_rates`) when `¬ (S.theta ≤ S.mu)`, and shows failure of
  full-sequence convergence (`convergence_irg_kl`) when `¬ (S.theta ≤ S.mu)`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

private lemma err_eucl2_norm_sq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma err_eucl2_norm_pair (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma err_eucl2_norm_zero_snd (v : ℝ) :
    ‖(!₂[0, v] : EuclideanSpace ℝ (Fin 2))‖ = |v| := by
  rw [err_eucl2_norm_pair]; simp [Real.sqrt_sq_eq_abs]

private lemma err_klPowerFun_half_deriv {M t : ℝ} (ht : 0 < t) :
    deriv (klPowerFun M (1 / 2)) t = (M / 2) * t ^ (-(1 / 2 : ℝ)) := by
  have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - (1 / 2 : ℝ))
    (Or.inl ht.ne')).const_mul M
  rw [show M * ((1 - (1 / 2 : ℝ)) * t ^ (1 - (1 / 2 : ℝ) - 1)) =
      (M / 2) * t ^ (-(1 / 2 : ℝ)) by norm_num; ring] at h1
  rw [klPowerFun_def]; exact h1.deriv

private lemma err_infinite_compl_nullIter_of {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : E → E} (S : InexactZeroScheme G)
    (hnull : (nullIterSet S.x).Infinite)
    (hcontra : ∀ M : ℕ, (∀ k ≥ M, k ∈ nullIterSet S.x) → (∀ m : ℕ, S.x (M + m) = S.x M) →
      Tendsto (fun k ↦ S.r k + S.eps k) atTop (𝓝 0) → False) :
    (nullIterSet S.x)ᶜ.Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  let M : ℕ := if hne : hfin.toFinset.Nonempty then hfin.toFinset.max' hne + 1 else 0
  have hall : ∀ k ≥ M, k ∈ nullIterSet S.x := fun k hk ↦ by_contra fun hno ↦ by
    have hm := hfin.mem_toFinset.2 hno; have hle := Finset.le_max' hfin.toFinset k hm
    dsimp only [M] at hk; split_ifs at hk with hne <;> [omega; exact hne ⟨k, hm⟩]
  have hconst : ∀ m : ℕ, S.x (M + m) = S.x M := fun m ↦ Nat.rec rfl (fun k ih ↦ by
    rw [Nat.add_succ, Nat.succ_eq_add_one,
      mem_nullIterSet_iff.1 (hall _ (Nat.le_add_right M k)), ih]) m
  exact hcontra M hall hconst (by
    simpa only [add_zero] using (S.tendsto_r_zero_iff_infinite_nullIter.2 hnull).add
      (S.tendsto_eps_zero_iff_infinite_nullIter.2 hnull))

/-! ### 1. Counterexamples to Literal Proposition 3.7 (`main.tex:577-591`) -/

section Prop37Errata

private lemma prop37a_grad (x : ℝ) : gradient (fun z : ℝ ↦ z ^ 2) x = 2 * x :=
  (hasGradientAt_iff_hasFDerivAt.2 ((hasDerivAt_pow 2 x).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul, mul_comm]))).gradient

private lemma prop37a_desc : SatisfiesDescent (fun z : ℝ ↦ z ^ 2) 2 := by
  refine satisfiesDescent_iff.2 ⟨by norm_num, (contDiff_id.pow 2).of_le le_top, fun x y ↦ ?_⟩
  rw [prop37a_grad, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x - y)]

private lemma prop37a_g_norm (k : ℕ) :
    ‖2 * ((-1 : ℝ) ^ k * (((3 : ℝ) ^ k + 1) / 2))‖ = (3 : ℝ) ^ k + 1 := by
  rw [show (2 : ℝ) * ((-1 : ℝ) ^ k * (((3 : ℝ) ^ k + 1) / 2)) = (-1 : ℝ) ^ k * ((3 : ℝ) ^ k + 1)
    by ring, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity)]

private noncomputable def prop37aScheme : InexactZeroScheme (gradient (fun z : ℝ ↦ z ^ 2)) :=
  { x := fun k ↦ (-1 : ℝ) ^ k * (((3 : ℝ) ^ k + 1) / 2)
    g := fun k ↦ 2 * ((-1 : ℝ) ^ k * (((3 : ℝ) ^ k + 1) / 2))
    d := fun k ↦ let gk : ℝ := 2 * ((-1 : ℝ) ^ k * (((3 : ℝ) ^ k + 1) / 2))
      if ‖gk‖ ≤ (1 / 2 : ℝ) + 1 / 2 then 0 else -((‖gk‖ - 1 / 2) / ‖gk‖) • gk
    eps := fun _ ↦ 1 / 2, r := fun _ ↦ 1 / 2, t := fun _ ↦ 2, mu := 1 / 2, theta := 1 / 2
    eps_pos := by norm_num, r_pos := by norm_num, mu_mem := by norm_num, theta_mem := by norm_num
    g_spec := fun _ ↦ by rw [prop37a_grad]; simp
    r_succ := fun k ↦ by
      rw [prop37a_g_norm, ite_eq_right (by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k])]
    eps_succ := fun k ↦ by
      rw [prop37a_g_norm, ite_eq_right (by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k])]
    d_eq := fun _ ↦ rfl, t_pos := fun _ ↦ by norm_num
    x_succ := fun k ↦ by
      dsimp only
      rw [prop37a_g_norm, ite_eq_right (by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k])]
      simp only [smul_eq_mul]; rw [pow_succ]; field_simp [show (3 : ℝ) ^ k + 1 ≠ 0 by positivity]
      ring }

private lemma prop37b_grad (x : ℝ) : gradient (fun z : ℝ ↦ z) x = 1 :=
  (hasGradientAt_iff_hasFDerivAt.2 ((hasDerivAt_id x).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp))).gradient

private lemma prop37b_desc : SatisfiesDescent (fun z : ℝ ↦ z) 1 := by
  refine satisfiesDescent_iff.2 ⟨one_pos, contDiff_id.of_le le_top, fun x y ↦ ?_⟩
  rw [prop37b_grad, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x - y)]

private noncomputable def prop37bScheme : InexactZeroScheme (gradient (fun z : ℝ ↦ z)) :=
  { x := fun k ↦ -(3 / 4 : ℝ) * k, g := fun _ ↦ 1
    d := fun _ ↦
      if ‖(1 : ℝ)‖ ≤ (1 / 4 : ℝ) + 1 / 4 then 0 else -((‖(1 : ℝ)‖ - 1 / 4) / ‖(1 : ℝ)‖) • 1
    eps := fun _ ↦ 1 / 4, r := fun _ ↦ 1 / 4, t := fun _ ↦ 1, mu := 1 / 2, theta := 1 / 2
    eps_pos := by norm_num, r_pos := by norm_num, mu_mem := by norm_num, theta_mem := by norm_num
    g_spec := fun _ ↦ by rw [prop37b_grad]; simp
    r_succ := fun _ ↦ by simp [norm_one]; norm_num
    eps_succ := fun _ ↦ by simp [norm_one]; norm_num
    d_eq := fun _ ↦ rfl, t_pos := fun _ ↦ one_pos
    x_succ := fun k ↦ by
      simp only [norm_one, smul_eq_mul]; rw [ite_eq_right (by norm_num)]; push_cast; ring }

/-- Counterexamples to the literal `τ₂ < 2L` stepsize bound and inclusive `∨`-disjunction in
`Proposition 3.7` (`\label{convergence IRG constant}`, `main.tex:577-591`). -/
theorem errata_counterexample_prop_3_7_tau2_and_disjunction :
    (∃ (f : ℝ → ℝ) (S : InexactZeroScheme (gradient f)),
      SatisfiesDescent f 2 ∧ (∀ k : ℕ, S.t k ∈ Set.Icc (2 : ℝ) 2) ∧ (2 : ℝ) < 2 * 2 ∧
      S.eps 0 ≤ S.r 0 ∧ S.theta ≤ S.mu ∧
      BddBelow (Set.range (f ∘ S.x)) ∧ ¬ Tendsto S.eps atTop (𝓝 0) ∧
      Optimization.clusterSet S.x = ∅) ∧
    (∃ (f : ℝ → ℝ) (S : InexactZeroScheme (gradient f)),
      SatisfiesDescent f 1 ∧ (∀ k : ℕ, S.t k ∈ Set.Icc (1 : ℝ) 1) ∧ (1 : ℝ) < 2 / 1 ∧
      S.eps 0 ≤ S.r 0 ∧ S.theta ≤ S.mu ∧
      ¬ (BddBelow (Set.range (f ∘ S.x)) ∨ Tendsto S.eps atTop (𝓝 0))) := by
  refine ⟨⟨fun z : ℝ ↦ z ^ 2, prop37aScheme, prop37a_desc, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      by norm_num, le_rfl, le_rfl, ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩, ?_, ?_⟩,
    ⟨fun z : ℝ ↦ z, prop37bScheme, prop37b_desc, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      by norm_num, le_rfl, le_rfl, ?_⟩⟩
  · intro h; dsimp [prop37aScheme] at h
    have h0 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at h0
  · refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|y| + 1)
    obtain ⟨k, hkN, hk_ball⟩ := Filter.frequently_atTop.1
      ((Optimization.mem_clusterSet_iff.1 hy).frequently (Metric.ball_mem_nhds y zero_lt_one)) N
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) k; norm_num at hbern
    have hk_norm : (N : ℝ) ≤ ‖prop37aScheme.x k‖ := by
      change (N : ℝ) ≤ ‖(-1 : ℝ) ^ k * (((3 : ℝ) ^ k + 1) / 2)‖
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity)]
      linarith [show (N : ℝ) ≤ k from Nat.cast_le.2 hkN]
    rw [Real.dist_eq] at hk_ball; have htri := abs_add_le (prop37aScheme.x k - y) y
    rw [sub_add_cancel, ← Real.norm_eq_abs] at htri; linarith
  · rintro (⟨m, hm⟩ | hlim)
    · obtain ⟨k, hk⟩ := exists_nat_gt (-4 / 3 * m); have hmk := hm ⟨k, rfl⟩
      change m ≤ -(3 / 4 : ℝ) * k at hmk; linarith
    · dsimp [prop37bScheme] at hlim
      have h0 := tendsto_nhds_unique tendsto_const_nhds hlim; norm_num at h0

end Prop37Errata

/-! ### 2. Counterexamples to Literal Proposition 3.8 (`main.tex:593-602`) -/

section Prop38Errata

private lemma prop38a_norm (k : ℕ) : ‖(9 / 4 : ℝ) * (-1 : ℝ) ^ k‖ = 9 / 4 := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]

private noncomputable def prop38aScheme : InexactZeroScheme (gradient (fun z : ℝ ↦ z ^ 2)) :=
  { x := fun k ↦ (-1 : ℝ) ^ k, g := fun k ↦ (9 / 4 : ℝ) * (-1 : ℝ) ^ k
    d := fun k ↦ let gk : ℝ := (9 / 4 : ℝ) * (-1 : ℝ) ^ k
      if ‖gk‖ ≤ (1 / 4 : ℝ) + 1 / 4 then 0 else -((‖gk‖ - 1 / 4) / ‖gk‖) • gk
    eps := fun _ ↦ 1 / 4, r := fun _ ↦ 1 / 4, t := fun _ ↦ 1, mu := 1 / 2, theta := 1 / 2
    eps_pos := by norm_num, r_pos := by norm_num, mu_mem := by norm_num, theta_mem := by norm_num
    d_eq := fun _ ↦ rfl, t_pos := fun _ ↦ one_pos
    g_spec := fun k ↦ by
      rw [prop37a_grad, show (9 / 4 : ℝ) * (-1 : ℝ) ^ k - 2 * (-1 : ℝ) ^ k =
          (1 / 4 : ℝ) * (-1 : ℝ) ^ k by ring, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    r_succ := fun k ↦ by rw [prop38a_norm, ite_eq_right (by norm_num)]
    eps_succ := fun k ↦ by rw [prop38a_norm, ite_eq_right (by norm_num)]
    x_succ := fun k ↦ by
      dsimp only; rw [prop38a_norm, ite_eq_right (by norm_num)]
      simp only [smul_eq_mul, pow_succ]; ring }

private noncomputable def prop38bF (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 1) ^ 2 / 2

private lemma prop38bF_contDiff : ContDiff ℝ 1 prop38bF :=
  (((EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).div_const 2

private lemma prop38bF_grad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient prop38bF x = !₂[0, x 1] := by
  have hf : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y 1 ^ 2) = prop38bF :=
    funext fun y ↦ by dsimp [prop38bF]; ring
  refine (hasGradientAt_iff_hasFDerivAt.2 ((hf ▸ (((EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_))).gradient
  change (1 / 2 : ℝ) * (((2 : ℕ) • x 1 ^ 1) • v 1) = ⟪!₂[0, x 1], v⟫_ℝ
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp; ring

private lemma prop38bF_desc : SatisfiesDescent prop38bF 1 := by
  refine satisfiesDescent_iff.2 ⟨one_pos, prop38bF_contDiff, fun x y ↦ ?_⟩
  rw [prop38bF_grad, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  dsimp [prop38bF]; nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private structure Prop38State where (u v eps r : ℝ) (n j : ℕ)

private noncomputable def prop38bStep (st : Prop38State) : Prop38State :=
  let ng := Real.sqrt (st.eps ^ 2 + st.v ^ 2)
  if ng ≤ st.r + st.eps then ⟨st.u, st.v, st.eps / 2, st.r / 4, st.n + 1, st.j⟩
  else ⟨st.u - ((ng - st.eps) / ng) * st.eps, st.v * (st.eps / ng), st.eps, st.r, st.n, st.j + 1⟩

private noncomputable def prop38bState (k : ℕ) : Prop38State :=
  Nat.iterate prop38bStep k ⟨0, 2, 1, 1, 0, 0⟩

private lemma prop38bState_succ (k : ℕ) : prop38bState (k + 1) = prop38bStep (prop38bState k) :=
  Function.iterate_succ_apply' prop38bStep k ⟨0, 2, 1, 1, 0, 0⟩

private noncomputable def prop38bQ (n : ℕ) (v : ℝ) : ℝ :=
  48 * (1 / 2 : ℝ) ^ n +
    6 * (1 / 4 : ℝ) ^ n * max 0 ((2 : ℝ) ^ n + 2 - 2 * (1 / 4 : ℝ) ^ n * (v ^ 2)⁻¹)

private lemma prop38b_eps_sq_inv (n : ℕ) : (((1 / 2 : ℝ) ^ n) ^ 2)⁻¹ = (4 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm n 2, pow_mul, ← inv_pow]; norm_num

private lemma prop38b_inv_step {v eps : ℝ} (hv : 0 < v) (he : 0 < eps) :
    ((v * (eps / Real.sqrt (eps ^ 2 + v ^ 2))) ^ 2)⁻¹ = (v ^ 2)⁻¹ + (eps ^ 2)⁻¹ := by
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_inv, inv_div,
    show (eps ^ 2 + v ^ 2) / eps ^ 2 = 1 + v ^ 2 * (eps ^ 2)⁻¹ by field_simp [he.ne']]
  field_simp [(sq_pos_of_pos hv).ne']

private lemma prop38bState_invariants (k : ℕ) :
    0 < (prop38bState k).v ∧ (prop38bState k).v ≤ 2 ∧
      (prop38bState k).eps = (1 / 2 : ℝ) ^ (prop38bState k).n ∧
      (prop38bState k).r = (1 / 4 : ℝ) ^ (prop38bState k).n ∧
      ((prop38bState k).v ^ 2)⁻¹ ≤
        1 / 4 + ((prop38bState k).j : ℝ) * (4 : ℝ) ^ (prop38bState k).n ∧
      (prop38bState k).v ^ 2 ≤ 24 * (1 / 8 : ℝ) ^ (prop38bState k).n ∧
      (2 : ℝ) ^ (prop38bState k).n ≤ 6 * ((prop38bState k).j : ℝ) + 2 := by
  induction k with
  | zero => simp [prop38bState]; norm_num
  | succ k ih =>
    obtain ⟨hv, hv2, he, hr, hinv, hv8, h2j⟩ := ih; set st := prop38bState k
    have he_pos : 0 < st.eps := by rw [he]; positivity
    have hng_pos : 0 < Real.sqrt (st.eps ^ 2 + st.v ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h4 : (st.eps ^ 2)⁻¹ = (4 : ℝ) ^ st.n := by rw [he, prop38b_eps_sq_inv]
    rw [prop38bState_succ]; dsimp only [prop38bStep]; split_ifs with hnull
    · have hv3 : st.v ^ 2 ≤ 3 * (1 / 8 : ℝ) ^ st.n := by
        have hle_sq : st.eps ^ 2 + st.v ^ 2 ≤ (st.r + st.eps) ^ 2 := (Real.sq_sqrt
          (by positivity : 0 ≤ st.eps ^ 2 + st.v ^ 2)) ▸ pow_le_pow_left₀ hng_pos.le hnull 2
        have h16 : (1 / 16 : ℝ) ^ st.n ≤ (1 / 8 : ℝ) ^ st.n := by gcongr; norm_num
        have hr2 : st.r ^ 2 = (1 / 16 : ℝ) ^ st.n := by
          rw [hr, ← pow_mul, mul_comm st.n 2, pow_mul]; norm_num
        have hre : st.r * st.eps = (1 / 8 : ℝ) ^ st.n := by rw [hr, he, ← mul_pow]; norm_num
        nlinarith
      have h1 : 1 ≤ 3 * (1 / 8 : ℝ) ^ st.n * (1 / 4 + (st.j : ℝ) * (4 : ℝ) ^ st.n) := by
        simpa [mul_inv_cancel₀ (sq_pos_of_pos hv).ne'] using
          mul_le_mul hv3 hinv (by positivity) (by positivity)
      have h8eq : (8 : ℝ) ^ st.n = (2 : ℝ) ^ st.n * (4 : ℝ) ^ st.n := by rw [← mul_pow]; norm_num
      have h8inv : (8 : ℝ) ^ st.n * (1 / 8 : ℝ) ^ st.n = 1 := by rw [← mul_pow]; norm_num
      have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ st.n := one_le_pow₀ (by norm_num)
      have hmul8 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ st.n)
      rw [mul_one, ← mul_assoc, ← mul_assoc, mul_comm ((8 : ℝ) ^ st.n) 3, mul_assoc 3, h8inv,
        mul_one] at hmul8
      have h2n := le_of_mul_le_mul_right (by nlinarith [h8eq, h4ge] :
        (2 : ℝ) ^ st.n * (4 : ℝ) ^ st.n ≤ (3 / 4 + 3 * (st.j : ℝ)) * (4 : ℝ) ^ st.n)
        (by positivity : (0 : ℝ) < (4 : ℝ) ^ st.n)
      refine ⟨hv, hv2, by change st.eps / 2 = (1 / 2 : ℝ) ^ (st.n + 1); rw [he, pow_succ']; ring,
        by change st.r / 4 = (1 / 4 : ℝ) ^ (st.n + 1); rw [hr, pow_succ']; ring, ?_,
        by change st.v ^ 2 ≤ 24 * (1 / 8 : ℝ) ^ (st.n + 1); rw [pow_succ' (1 / 8 : ℝ)]; linarith,
        by change (2 : ℝ) ^ (st.n + 1) ≤ _; rw [pow_succ' (2 : ℝ)]; linarith⟩
      change (st.v ^ 2)⁻¹ ≤ 1 / 4 + (st.j : ℝ) * (4 : ℝ) ^ (st.n + 1)
      have h4le : (4 : ℝ) ^ st.n ≤ (4 : ℝ) ^ (st.n + 1) := by rw [pow_succ']; linarith [h4ge]
      nlinarith [Nat.cast_nonneg (α := ℝ) st.j]
    · have hratio : st.eps / Real.sqrt (st.eps ^ 2 + st.v ^ 2) ≤ 1 :=
        (div_le_one hng_pos).2 (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg st.v]))
      refine ⟨mul_pos hv (div_pos he_pos hng_pos),
        (mul_le_of_le_one_right hv.le hratio).trans hv2, he, hr,
        by rw [prop38b_inv_step hv he_pos, h4, Nat.cast_add, Nat.cast_one]; linarith, ?_,
        by dsimp only; push_cast; linarith⟩
      have h1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (div_nonneg he_pos.le hng_pos.le) hratio (n := 2)) (sq_nonneg st.v)
      rw [mul_one, ← mul_pow] at h1; exact h1.trans hv8

private lemma prop38b_u_drop_le_Q (k : ℕ) :
    (prop38bState k).u - (prop38bState (k + 1)).u ≤
      prop38bQ (prop38bState k).n (prop38bState k).v -
        prop38bQ (prop38bState (k + 1)).n (prop38bState (k + 1)).v := by
  obtain ⟨hv, _, he, hr, _, hv8, _⟩ := prop38bState_invariants k
  set st := prop38bState k; set g := Real.sqrt (st.eps ^ 2 + st.v ^ 2)
  have he_pos : 0 < st.eps := by rw [he]; positivity
  have hr_pos : 0 < st.r := by rw [hr]; positivity
  have hg_pos : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hg_sq : g ^ 2 = st.eps ^ 2 + st.v ^ 2 := Real.sq_sqrt (by positivity)
  rw [prop38bState_succ]; dsimp only [prop38bStep]; split_ifs with hnull
  · rw [sub_self]; change 0 ≤ prop38bQ st.n st.v - prop38bQ (st.n + 1) st.v; dsimp [prop38bQ]
    have hmax_le : max 0 ((2 : ℝ) ^ (st.n + 1) + 2 - 2 * (1 / 4 : ℝ) ^ (st.n + 1) *
        (st.v ^ 2)⁻¹) ≤ (2 : ℝ) ^ (st.n + 1) + 2 := max_le (by positivity)
      (by linarith [show (0 : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ (st.n + 1) * (st.v ^ 2)⁻¹ by positivity])
    have h24 : (1 / 4 : ℝ) ^ (st.n + 1) * (2 : ℝ) ^ (st.n + 1) = (1 / 2 : ℝ) ^ (st.n + 1) := by
      rw [← mul_pow]; norm_num
    have h42 : (1 / 4 : ℝ) ^ (st.n + 1) ≤ (1 / 2 : ℝ) ^ (st.n + 1) := by gcongr; norm_num
    have hterm := mul_le_mul_of_nonneg_left hmax_le
      (by positivity : 0 ≤ 6 * (1 / 4 : ℝ) ^ (st.n + 1))
    have hdist : 6 * (1 / 4 : ℝ) ^ (st.n + 1) * ((2 : ℝ) ^ (st.n + 1) + 2) =
        6 * ((1 / 4 : ℝ) ^ (st.n + 1) * (2 : ℝ) ^ (st.n + 1)) +
          12 * (1 / 4 : ℝ) ^ (st.n + 1) := by ring
    have h0_le : 0 ≤ 6 * (1 / 4 : ℝ) ^ st.n *
        max 0 ((2 : ℝ) ^ st.n + 2 - 2 * (1 / 4 : ℝ) ^ st.n * (st.v ^ 2)⁻¹) := by positivity
    have h2_nn : (0 : ℝ) ≤ (1 / 2) ^ (st.n + 1) := by positivity
    rw [show (1 / 2 : ℝ) ^ st.n = 2 * (1 / 2 : ℝ) ^ (st.n + 1) by rw [pow_succ']; ring]; linarith
  · push Not at hnull
    have hg_gt : st.eps < g := by change st.r + st.eps < g at hnull; linarith
    have hdu : st.u - (st.u - ((g - st.eps) / g) * st.eps) ≤ 12 * (1 / 4 : ℝ) ^ st.n := by
      have hnum : (g - st.eps) * (g + st.eps) = st.v ^ 2 := by nlinarith [hg_sq]
      have hsub_le : g - st.eps ≤ st.v ^ 2 / (2 * st.eps) :=
        (le_div_iff₀ (by positivity)).2 (by nlinarith [sub_nonneg.2 hg_gt.le])
      have hfrac : (g - st.eps) * st.eps / g ≤ st.v ^ 2 / (2 * st.eps) :=
        ((mul_div_assoc _ st.eps _).symm ▸ mul_le_of_le_one_right (sub_nonneg.2 hg_gt.le)
          ((div_le_one hg_pos).2 hg_gt.le)).trans hsub_le
      have hv_div : st.v ^ 2 / (2 * st.eps) ≤ 12 * (1 / 4 : ℝ) ^ st.n := by
        rw [div_le_iff₀ (by positivity), he]; refine hv8.trans_eq ?_
        rw [show (1 / 8 : ℝ) ^ st.n = (1 / 4 : ℝ) ^ st.n * (1 / 2 : ℝ) ^ st.n by
          rw [← mul_pow]; norm_num]; ring
      linarith [show st.u - (st.u - (g - st.eps) / g * st.eps) =
        (g - st.eps) * st.eps / g by ring]
    have hinv_eq : ((st.v * (st.eps / g)) ^ 2)⁻¹ = (st.v ^ 2)⁻¹ + (4 : ℝ) ^ st.n :=
      (prop38b_inv_step hv he_pos).trans (by rw [he, prop38b_eps_sq_inv])
    have hprod_4 : (1 / 4 : ℝ) ^ st.n * (4 : ℝ) ^ st.n = 1 := by rw [← mul_pow]; norm_num
    have hinv_lt_2n : 2 * (1 / 4 : ℝ) ^ st.n * (st.v ^ 2)⁻¹ < (2 : ℝ) ^ st.n := by
      have h1 : (st.r + st.eps) ^ 2 < st.eps ^ 2 + st.v ^ 2 :=
        hg_sq ▸ pow_lt_pow_left₀ hnull (by positivity) two_ne_zero
      have hre : st.r * st.eps = (1 / 8 : ℝ) ^ st.n := by rw [hr, he, ← mul_pow]; norm_num
      have hv_gt : 2 * (1 / 8 : ℝ) ^ st.n < st.v ^ 2 := by nlinarith [sq_nonneg st.r]
      have hlt1 := div_eq_mul_inv _ (st.v ^ 2) ▸ (div_lt_one (sq_pos_of_pos hv)).2 hv_gt
      have h28 : (2 : ℝ) ^ st.n * (1 / 8 : ℝ) ^ st.n = (1 / 4 : ℝ) ^ st.n := by
        rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ st.n by positivity,
        show 2 * (1 / 4 : ℝ) ^ st.n * (st.v ^ 2)⁻¹ =
          (2 : ℝ) ^ st.n * (2 * (1 / 8 : ℝ) ^ st.n * (st.v ^ 2)⁻¹) by rw [← h28]; ring]
    dsimp only [prop38bQ]; rw [hinv_eq]
    have hsub_eq : 2 * (1 / 4 : ℝ) ^ st.n * ((st.v ^ 2)⁻¹ + (4 : ℝ) ^ st.n) =
        2 * (1 / 4 : ℝ) ^ st.n * (st.v ^ 2)⁻¹ + 2 := by linear_combination 2 * hprod_4
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    change st.u - (st.u - (g - st.eps) / g * st.eps) ≤ _
    rw [hsub_eq]; exact hdu.trans_eq (by ring)

private lemma prop38b_v_antitone : Antitone (fun k : ℕ ↦ (prop38bState k).v) :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨hv, _, he, _, _, _, _⟩ := prop38bState_invariants k
    have he_pos : 0 < (prop38bState k).eps := by rw [he]; positivity
    have hratio : (prop38bState k).eps /
        Real.sqrt ((prop38bState k).eps ^ 2 + (prop38bState k).v ^ 2) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.2 (by positivity))).2
        (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (prop38bState k).v]))
    rw [prop38bState_succ]; dsimp only [prop38bStep]
    split_ifs <;> [exact le_rfl; exact mul_le_of_le_one_right hv.le hratio]

private lemma prop38b_u_antitone : Antitone (fun k : ℕ ↦ (prop38bState k).u) :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨_, _, he, _, _, _, _⟩ := prop38bState_invariants k
    set st := prop38bState k; have he_pos : 0 < st.eps := by rw [he]; positivity
    have hng_ge := Real.le_sqrt_of_sq_le
      (by linarith [sq_nonneg st.v] : st.eps ^ 2 ≤ st.eps ^ 2 + st.v ^ 2)
    rw [prop38bState_succ]; dsimp only [prop38bStep]; split_ifs
    · exact le_rfl
    · dsimp only
      linarith [mul_nonneg (div_nonneg (sub_nonneg.2 hng_ge)
        (Real.sqrt_nonneg (st.eps ^ 2 + st.v ^ 2))) he_pos.le]

private lemma prop38b_u_bddBelow : BddBelow (Set.range (fun k : ℕ ↦ (prop38bState k).u)) := by
  let L : ℕ → ℝ := fun k ↦ (prop38bState k).u - prop38bQ (prop38bState k).n (prop38bState k).v
  have hL : Monotone L := monotone_nat_of_le_succ fun k ↦ by
    dsimp [L]; linarith [prop38b_u_drop_le_Q k]
  refine ⟨L 0, Set.forall_mem_range.2 fun k ↦ ?_⟩
  have h1 := hL (Nat.zero_le k)
  have hq : 0 ≤ prop38bQ (prop38bState k).n (prop38bState k).v := by dsimp [prop38bQ]; positivity
  dsimp only [L] at h1; linarith

private lemma prop38b_g_norm (k : ℕ) :
    ‖(!₂[(prop38bState k).eps, (prop38bState k).v] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt ((prop38bState k).eps ^ 2 + (prop38bState k).v ^ 2) := err_eucl2_norm_pair _ _

private noncomputable def prop38bScheme : InexactZeroScheme (gradient prop38bF) :=
  { x := fun k ↦ !₂[(prop38bState k).u, (prop38bState k).v]
    g := fun k ↦ !₂[(prop38bState k).eps, (prop38bState k).v]
    d := fun k ↦
      let gk : EuclideanSpace ℝ (Fin 2) := !₂[(prop38bState k).eps, (prop38bState k).v]
      if ‖gk‖ ≤ (prop38bState k).r + (prop38bState k).eps then 0
      else -((‖gk‖ - (prop38bState k).eps) / ‖gk‖) • gk
    eps := fun k ↦ (prop38bState k).eps, r := fun k ↦ (prop38bState k).r, t := fun _ ↦ 1
    mu := 1 / 4, theta := 1 / 2
    eps_pos := by simp [prop38bState], r_pos := by simp [prop38bState]
    mu_mem := by norm_num, theta_mem := by norm_num, d_eq := fun _ ↦ rfl, t_pos := fun _ ↦ one_pos
    g_spec := fun k ↦ by
      rw [prop38bF_grad]
      have hdiff : (!₂[(prop38bState k).eps, (prop38bState k).v] : EuclideanSpace ℝ (Fin 2)) -
          !₂[0, (!₂[(prop38bState k).u, (prop38bState k).v] : EuclideanSpace ℝ (Fin 2)) 1] =
          !₂[(prop38bState k).eps, 0] := by ext i; fin_cases i <;> simp
      have he_nn : 0 ≤ (prop38bState k).eps := by
        rw [(prop38bState_invariants k).2.2.1]; positivity
      rw [hdiff, err_eucl2_norm_pair]; simp [Real.sqrt_sq he_nn]
    r_succ := fun k ↦ by
      rw [prop38b_g_norm, prop38bState_succ]; dsimp [prop38bStep]; split_ifs <;> ring
    eps_succ := fun k ↦ by
      rw [prop38b_g_norm, prop38bState_succ]; dsimp [prop38bStep]; split_ifs <;> ring
    x_succ := fun k ↦ by
      change !₂[(prop38bState (k + 1)).u, (prop38bState (k + 1)).v] = _
      dsimp only; rw [prop38b_g_norm, prop38bState_succ]; dsimp only [prop38bStep]; split_ifs
      · simp
      · have hng_pos : Real.sqrt ((prop38bState k).eps ^ 2 + (prop38bState k).v ^ 2) ≠ 0 := by
          have := (prop38bState_invariants k).1; positivity
        ext i; fin_cases i <;> [dsimp; dsimp] <;> [ring; (field_simp [hng_pos]; ring)] }

private lemma prop38b_mem_nullIter_iff (k : ℕ) :
    k ∈ nullIterSet prop38bScheme.x ↔ Real.sqrt ((prop38bState k).eps ^ 2 +
      (prop38bState k).v ^ 2) ≤ (prop38bState k).r + (prop38bState k).eps := by
  refine ⟨fun hk ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hv_eq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (mem_nullIterSet_iff.1 hk)
    change (prop38bState (k + 1)).v = (prop38bState k).v at hv_eq
    rw [prop38bState_succ] at hv_eq; dsimp [prop38bStep] at hv_eq; rw [ite_eq_right hlt] at hv_eq
    have hv := (prop38bState_invariants k).1
    have hr' : 0 < (prop38bState k).r := by rw [(prop38bState_invariants k).2.2.2.1]; positivity
    have he_lt : (prop38bState k).eps <
        Real.sqrt ((prop38bState k).eps ^ 2 + (prop38bState k).v ^ 2) := by
      push Not at hlt; linarith
    linarith [mul_lt_of_lt_one_right hv ((div_lt_one (Real.sqrt_pos.2 (by positivity))).2 he_lt)]
  · rw [mem_nullIterSet_iff]; change !₂[(prop38bState (k + 1)).u, (prop38bState (k + 1)).v] =
      !₂[(prop38bState k).u, (prop38bState k).v]
    rw [prop38bState_succ]; dsimp only [prop38bStep]; rw [ite_eq_left hle]

private lemma prop38b_null_inf : (nullIterSet prop38bScheme.x).Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := prop38bScheme.bounds_of_finite_nullIter hfin; set stN := prop38bState N
  have htail : ∀ m : ℕ, (prop38bState (N + m)).n = stN.n ∧
      ((prop38bState (N + m)).v ^ 2)⁻¹ = (stN.v ^ 2)⁻¹ + (m : ℝ) * (4 : ℝ) ^ stN.n :=
    Nat.rec ⟨rfl, by simp [stN]⟩ fun m ih ↦ by
      have hk := (prop38b_mem_nullIter_iff (N + m)).not.1 (hN (N + m) (Nat.le_add_right N m)).1
      obtain ⟨hv, _, he, _, _, _, _⟩ := prop38bState_invariants (N + m)
      have he_pos : 0 < (prop38bState (N + m)).eps := by rw [he]; positivity
      rw [Nat.add_succ, Nat.succ_eq_add_one, prop38bState_succ]; dsimp [prop38bStep]
      rw [ite_eq_right hk]
      exact ⟨ih.1, by dsimp only; rw [prop38b_inv_step hv he_pos, he, ih.1,
        prop38b_eps_sq_inv, ih.2]; push_cast; ring⟩
  obtain ⟨_, _, heN, hrN, _, _, _⟩ := prop38bState_invariants N
  have hrN_pos : 0 < stN.r := by rw [hrN]; positivity
  have heN_pos : 0 < stN.eps := by rw [heN]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (stN.r ^ 2 + 2 * stN.r * stN.eps)⁻¹
  have hm_ge : (stN.r ^ 2 + 2 * stN.r * stN.eps)⁻¹ < ((prop38bState (N + m)).v ^ 2)⁻¹ := by
    have : (1 : ℝ) ≤ (4 : ℝ) ^ stN.n := one_le_pow₀ (by norm_num)
    rw [(htail m).2]; nlinarith [show 0 ≤ (stN.v ^ 2)⁻¹ by positivity]
  have hv_lt : (prop38bState (N + m)).v ^ 2 < stN.r ^ 2 + 2 * stN.r * stN.eps := by
    simpa only [inv_inv] using
      (inv_lt_inv₀ (by positivity) (sq_pos_of_pos (prop38bState_invariants (N + m)).1)).1 hm_ge
  have hnorm_g := (hN (N + m) (Nat.le_add_right N m)).2.2.2.1
  change stN.r + stN.eps < ‖(!₂[(prop38bState (N + m)).eps,
    (prop38bState (N + m)).v] : EuclideanSpace ℝ (Fin 2))‖ at hnorm_g
  have hsq_lt := pow_lt_pow_left₀ (prop38b_g_norm (N + m) ▸ hnorm_g) (by positivity) two_ne_zero
  rw [Real.sq_sqrt (by positivity), (prop38bState_invariants (N + m)).2.2.1,
    (htail m).1, ← heN] at hsq_lt; linarith

private lemma prop38b_nonnull_inf : (nullIterSet prop38bScheme.x)ᶜ.Infinite := by
  refine err_infinite_compl_nullIter_of prop38bScheme prop38b_null_inf fun M hall hconst hsum ↦ ?_
  change Tendsto (fun k ↦ (prop38bState k).r + (prop38bState k).eps) atTop (𝓝 0) at hsum
  obtain ⟨K, hK⟩ :=
    eventually_atTop.1 (hsum.eventually (Iio_mem_nhds (prop38bState_invariants M).1))
  let m := max K M - M
  have hnull := (prop38b_mem_nullIter_iff (M + m)).1 (hall (M + m) (Nat.le_add_right M m))
  have hvM : (prop38bState (M + m)).v = (prop38bState M).v :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (hconst m)
  have hv_le := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (prop38bState (M + m)).eps] :
    (prop38bState M).v ^ 2 ≤ (prop38bState (M + m)).eps ^ 2 + (prop38bState M).v ^ 2)
  rw [hvM] at hnull; linarith [hK (M + m) (by omega)]

private lemma prop38b_j_le_count (hdec : DecidablePred (fun m ↦ m ∉ nullIterSet prop38bScheme.x))
    (k : ℕ) :
    (prop38bState k).j ≤ @Nat.count (fun m ↦ m ∉ nullIterSet prop38bScheme.x) hdec k :=
  Nat.rec (by simp [prop38bState]) (fun m ih ↦ by
    rw [@Nat.count_succ (fun n ↦ n ∉ nullIterSet prop38bScheme.x) hdec, prop38bState_succ]
    dsimp only [prop38bStep]
    by_cases hnull : Real.sqrt ((prop38bState m).eps ^ 2 + (prop38bState m).v ^ 2) ≤
        (prop38bState m).r + (prop38bState m).eps
    · rw [ite_eq_left hnull]; exact ih.trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hnull]; dsimp only; by_cases hmem : m ∉ nullIterSet prop38bScheme.x
      · rw [ite_eq_left hmem]; exact Nat.add_le_add ih le_rfl
      · exact absurd ((prop38b_mem_nullIter_iff m).not.2 hnull) hmem) k

private lemma prop38b_tendsto :
    ∃ xBar ∈ Optimization.clusterSet prop38bScheme.x,
      Tendsto prop38bScheme.x atTop (𝓝 xBar) ∧ xBar 1 = 0 ∧
      HasDesingularizedKLAt (fun z ↦ (prop38bF z : EReal)) xBar
        (klPowerFun (Real.sqrt 2) (1 / 2)) := by
  let uBar : ℝ := ⨅ k : ℕ, (prop38bState k).u; let xBar : EuclideanSpace ℝ (Fin 2) := !₂[uBar, 0]
  have hu_lim : Tendsto (fun k : ℕ ↦ (prop38bState k).u) atTop (𝓝 uBar) :=
    tendsto_atTop_ciInf prop38b_u_antitone prop38b_u_bddBelow
  have hv_lim : Tendsto (fun k : ℕ ↦ (prop38bState k).v) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h0 := (prop38bScheme.tendsto_r_zero_iff_infinite_nullIter.2 prop38b_null_inf).add
      (prop38bScheme.tendsto_eps_zero_iff_infinite_nullIter.2 prop38b_null_inf)
    change Tendsto (fun k ↦ (prop38bState k).r + (prop38bState k).eps) atTop (𝓝 (0 + 0)) at h0
    rw [add_zero] at h0; obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (h0.eventually (Iio_mem_nhds hε))
    obtain ⟨K, hK_mem, hK_gt⟩ := prop38b_null_inf.exists_gt K₁
    have hk_null := (prop38b_mem_nullIter_iff K).1 hK_mem
    have := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (prop38bState K).eps] :
      (prop38bState K).v ^ 2 ≤ (prop38bState K).eps ^ 2 + (prop38bState K).v ^ 2)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (prop38bState_invariants k).1]
    exact (prop38b_v_antitone hk).trans_lt (by linarith [hK₁ K hK_gt.le])
  have hx_lim : Tendsto prop38bScheme.x atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine Tendsto.congr (fun k ↦ ?_)
      (by simpa using (((hu_lim.sub_const uBar).pow 2).add (hv_lim.pow 2)).sqrt)
    change _ = ‖(!₂[(prop38bState k).u, (prop38bState k).v] : EuclideanSpace ℝ (Fin 2)) - xBar‖
    rw [show (!₂[(prop38bState k).u, (prop38bState k).v] : EuclideanSpace ℝ (Fin 2)) - xBar =
      !₂[(prop38bState k).u - uBar, (prop38bState k).v] by ext i; fin_cases i <;> simp [xBar],
      err_eucl2_norm_pair]
  have hcl : xBar ∈ Optimization.clusterSet prop38bScheme.x :=
    (Optimization.clusterSet_eq_singleton_of_tendsto hx_lim).symm ▸ Set.mem_singleton _
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ (prop38bF z : EReal)) xBar := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        prop38bF_contDiff.contDiffAt, Set.mem_singleton_iff,
      (prop38bF_contDiff.differentiable one_ne_zero xBar).hasGradientAt.hasFDerivAt.fderiv,
      prop38bF_grad]
    ext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, xBar]
  refine ⟨xBar, hcl, hx_lim, by simp [xBar], hasDesingularizedKLAt_iff.2 ⟨⟨0, h0_sub⟩, ⊤,
    Set.univ, Filter.univ_mem,
    isKLDesingularizer_klPowerFun (Real.sqrt_pos.2 two_pos) (by norm_num) (by simp),
    fun x _ _ _ hlt _ ξ hξ ↦ ?_⟩⟩
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      prop38bF_contDiff.contDiffAt, Set.mem_singleton_iff] at hξ
  subst hξ; rw [← TauCeti.norm_gradient_eq_norm_fderiv]; simp only [EReal.toReal_coe] at hlt ⊢
  have hfxBar : prop38bF xBar = 0 := by simp [prop38bF, xBar]
  change prop38bF xBar < prop38bF x at hlt; rw [hfxBar] at hlt; change 0 < (x 1) ^ 2 / 2 at hlt
  have hx1_pos : 0 < |x 1| := abs_pos.2 (fun hz ↦ by rw [hz] at hlt; norm_num at hlt)
  have hrpow : ((x 1) ^ 2 / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / |x 1| := by
    rw [Real.rpow_neg hlt.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, inv_div]
  change 1 ≤ deriv (klPowerFun (Real.sqrt 2) (1 / 2)) (prop38bF x - prop38bF xBar) *
    ‖gradient prop38bF x‖
  rw [hfxBar, sub_zero, show prop38bF x = (x 1) ^ 2 / 2 from rfl, err_klPowerFun_half_deriv hlt,
    hrpow, prop38bF_grad, err_eucl2_norm_zero_snd]
  field_simp [hx1_pos.ne']; nlinarith [Real.mul_self_sqrt zero_le_two]

private lemma prop38b_not_rlinear {xBar : EuclideanSpace ℝ (Fin 2)} (hx1 : xBar 1 = 0) :
    ¬ Optimization.ConvergesRLinearlyTo (nonNullSeq prop38bScheme.x) xBar ∧
      ∀ j : ℕ, ((nonNullSeq prop38bScheme.x j) 1) ^ (-2 : ℝ) ≤ (6 * (j : ℝ) + 2) ^ 3 := by
  have hnn_eq (j : ℕ) : nonNullSeq prop38bScheme.x j =
      !₂[(prop38bState (nonNullIndex prop38bScheme.x j)).u,
         (prop38bState (nonNullIndex prop38bScheme.x j)).v] := by rw [nonNullSeq_apply]; rfl
  have hbound (j : ℕ) :
      ((nonNullSeq prop38bScheme.x j) 1) ^ (-2 : ℝ) ≤ (6 * (j : ℝ) + 2) ^ 3 := by
    set k := nonNullIndex prop38bScheme.x j
    rw [hnn_eq j]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    obtain ⟨hv, _, _, _, hinv, _, h2n⟩ := prop38bState_invariants k
    have hj_le : ((prop38bState k).j : ℝ) ≤ j := by
      classical
      exact_mod_cast (prop38b_j_le_count (fun _ ↦ Classical.propDecidable _) k).trans_eq
        (by dsimp only [k]; rw [nonNullIndex_def]
            convert Nat.count_nth_of_infinite prop38b_nonnull_inf j)
    have h4_le : (4 : ℝ) ^ (prop38bState k).n ≤ (6 * (j : ℝ) + 2) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (h2n.trans (by linarith)) 2
    have := mul_le_mul (by linarith : ((prop38bState k).j : ℝ) ≤ 6 * (j : ℝ) + 2)
      h4_le (by positivity) (by positivity)
    rw [show ((prop38bState k).v) ^ (-2 : ℝ) = ((prop38bState k).v ^ 2)⁻¹ by
      rw [Real.rpow_neg hv.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact hinv.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  refine ⟨fun hrlin ↦ ?_, hbound⟩
  obtain ⟨μ, hμ, C, hC, k₀, hk₀⟩ := Optimization.convergesRLinearlyTo_iff_exists_norm_le.1 hrlin
  have hlog (m : ℕ) (hm : k₀ ≤ m) : (6 * (m : ℝ) + 2) ^ (-(3 / 2 : ℝ)) ≤ C * μ ^ m := by
    have hvn : 0 < (nonNullSeq prop38bScheme.x m) 1 := by
      rw [hnn_eq m]; exact (prop38bState_invariants (nonNullIndex prop38bScheme.x m)).1
    have hcoord : (nonNullSeq prop38bScheme.x m) 1 ≤ ‖nonNullSeq prop38bScheme.x m - xBar‖ := by
      have hsq : ((nonNullSeq prop38bScheme.x m) 1) ^ 2 ≤
          ‖nonNullSeq prop38bScheme.x m - xBar‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply, hx1,
          sub_zero]; linarith [sq_nonneg ((nonNullSeq prop38bScheme.x m) 0 - xBar 0)]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    have h2 : (6 * (m : ℝ) + 2) ^ (-(3 / 2 : ℝ)) ≤ (nonNullSeq prop38bScheme.x m) 1 := by
      rw [show (6 * (m : ℝ) + 2) ^ (-(3 / 2 : ℝ)) =
            ((6 * (m : ℝ) + 2) ^ (3 : ℕ)) ^ (-(1 / 2 : ℝ)) by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num,
        ← show ((nonNullSeq prop38bScheme.x m) 1 ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) =
            (nonNullSeq prop38bScheme.x m) 1 by rw [← Real.rpow_mul hvn.le]; norm_num]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hvn _) (hbound m) (by norm_num)
    exact h2.trans (hcoord.trans (hk₀ m hm))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
    hμ.1.le hμ.2).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let N := max N₀ 1; have hμN : μ ^ N ≤ 1 / 8 := (hN₀ N (le_max_left _ _)).le
  have hlim_half : Tendsto (fun t : ℕ ↦ C * (6 * (N : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ t)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C * (6 * (N : ℝ) + 2) ^ 2)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim_half.eventually (Iio_mem_nhds one_pos))
  let t := max k₀ (max T 1); let m := N * t
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (le_max_right T 1).trans (le_max_right _ _)
  have h2 := hT t ((le_max_left T 1).trans (le_max_right _ _))
  have hmul : (6 * (m : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ C * (6 * (m : ℝ) + 2) ^ 2 * μ ^ m := by
    have h0 := mul_le_mul_of_nonneg_left (hlog m ((le_max_left _ _).trans
      (Nat.le_mul_of_pos_left t (by omega)))) (by positivity : 0 ≤ (6 * (m : ℝ) + 2) ^ (2 : ℝ))
    rw [← Real.rpow_add (by positivity), show (2 : ℝ) + -(3 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.rpow_two] at h0; exact h0.trans_eq (by ring)
  have h6m : (6 * (m : ℝ) + 2) ^ 2 ≤ (6 * (N : ℝ) + 2) ^ 2 * (t : ℝ) ^ 2 := by
    have hlin : (6 * (m : ℝ) + 2) ≤ (6 * (N : ℝ) + 2) * t := by
      simp only [m, Nat.cast_mul]; nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hlin 2
  have ht2 : (t : ℝ) ^ 2 ≤ (4 : ℝ) ^ t := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg t)
      (by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le : (t : ℝ) ≤ (2 : ℝ) ^ t) 2
    rw [← pow_mul, mul_comm t 2, pow_mul] at hp; norm_num at hp; exact hp
  have hμm : μ ^ m ≤ (1 / 8 : ℝ) ^ t := by
    dsimp [m]; rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hμ.1.le N) hμN t
  have h48 : (4 : ℝ) ^ t * (1 / 8 : ℝ) ^ t = (1 / 2 : ℝ) ^ t := by rw [← mul_pow]; norm_num
  have hge1 : (1 : ℝ) ≤ (6 * (m : ℝ) + 2) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) (by norm_num)
  have hle_t : C * (6 * (m : ℝ) + 2) ^ 2 * μ ^ m ≤
      C * (6 * (N : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ t := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (h6m.trans (mul_le_mul_of_nonneg_left ht2
      (by positivity))) hC.le) hμm (pow_nonneg hμ.1.le m) (by positivity)).trans_eq ?_
    linear_combination C * (6 * (N : ℝ) + 2) ^ 2 * h48
  linarith

/-- Counterexamples showing the necessity of the statement repairs in `Proposition 3.8`
(`\label{convergence IRG KL}`, `main.tex:593-602`):
1. `τ₂ < 2 / L` cannot be weakened to `τ₂ < 2 * L` (fails even with `S.eps 0 ≤ S.r 0` and
   `S.theta ≤ S.mu`);
2. `S.theta ≤ S.mu` is necessary for R-linear convergence in `convergence_irg_kl_rates` (even
   when `S.eps 0 ≤ S.r 0` and full-sequence convergence holds);
3. `S.theta ≤ S.mu` is necessary for full-sequence convergence in `convergence_irg_kl` (even when
   `S.eps 0 ≤ S.r 0`, infinitely many null and non-null iterations occur, and `f` satisfies the KL
   property at a cluster point `xBar`). -/
theorem errata_counterexample_prop_3_8_kl :
    (∃ (f : ℝ → ℝ) (S : InexactZeroScheme (gradient f)) (xBar : ℝ),
      SatisfiesDescent f 2 ∧ (∀ k : ℕ, S.t k ∈ Set.Icc (1 : ℝ) 1) ∧ (1 : ℝ) < 2 * 2 ∧
      S.eps 0 ≤ S.r 0 ∧ S.theta ≤ S.mu ∧ xBar ∈ Optimization.clusterSet S.x ∧
      HasKLPropertyAt (fun x ↦ (f x : EReal)) xBar ∧
      ¬ Tendsto S.x atTop (𝓝 xBar) ∧ gradient f xBar ≠ 0) ∧
    (∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (S : InexactZeroScheme (gradient f))
      (xBar : EuclideanSpace ℝ (Fin 2)),
      SatisfiesDescent f 1 ∧ (∀ k : ℕ, S.t k ∈ Set.Icc (1 : ℝ) 1) ∧ (1 : ℝ) < 2 / 1 ∧
      S.eps 0 ≤ S.r 0 ∧ ¬ (S.theta ≤ S.mu) ∧
      (nullIterSet S.x)ᶜ.Infinite ∧ (nullIterSet S.x).Infinite ∧
      xBar ∈ Optimization.clusterSet S.x ∧ Tendsto S.x atTop (𝓝 xBar) ∧
      HasDesingularizedKLAt (fun x ↦ (f x : EReal)) xBar (klPowerFun (Real.sqrt 2) (1 / 2)) ∧
      ¬ Optimization.ConvergesRLinearlyTo (nonNullSeq S.x) xBar) ∧
    (∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (S : InexactZeroScheme (gradient f))
      (xBar : EuclideanSpace ℝ (Fin 2)),
      SatisfiesDescent f 1 ∧ (∀ k : ℕ, S.t k ∈ Set.Icc (1 : ℝ) 1) ∧ (1 : ℝ) < 2 / 1 ∧
      S.eps 0 ≤ S.r 0 ∧ ¬ (S.theta ≤ S.mu) ∧
      (nullIterSet S.x)ᶜ.Infinite ∧ (nullIterSet S.x).Infinite ∧
      xBar ∈ Optimization.clusterSet S.x ∧
      HasKLPropertyAt (fun x ↦ (f x : EReal)) xBar ∧
      ¬ Tendsto S.x atTop (𝓝 xBar)) := by
  refine ⟨⟨fun z : ℝ ↦ z ^ 2, prop38aScheme, 1, prop37a_desc, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      by norm_num, le_rfl, le_rfl, ?_, ?_, ?_, by rw [prop37a_grad]; norm_num⟩, ?_,
      prop38_theta_gt_mu_divergent_counterexample⟩
  · refine Optimization.mem_clusterSet_iff.2 (mapClusterPt_iff_frequently.2 fun s hs ↦
      frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, by
        change ((-1 : ℝ) ^ (2 * N)) ∈ s; rw [pow_mul]; norm_num; exact mem_of_mem_nhds hs⟩)
  · refine hasKLPropertyAt_iff.2 ⟨klPowerFun (2 : ℝ) (1 / 2), hasDesingularizedKLAt_iff.2 ?_⟩
    have hcd : ContDiff ℝ 1 (fun z : ℝ ↦ z ^ 2) := (contDiff_id.pow 2).of_le le_top
    refine ⟨⟨InnerProductSpace.toDual ℝ ℝ 2, ?_⟩, ⊤, Set.univ, Filter.univ_mem,
      isKLDesingularizer_klPowerFun (by norm_num) (by norm_num) (by simp),
      fun x _ _ _ hlt _ ξ hξ ↦ ?_⟩
    · rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd.contDiffAt,
        Set.mem_singleton_iff,
        (hcd.differentiable one_ne_zero 1).hasGradientAt.hasFDerivAt.fderiv, prop37a_grad]
      ext; simp [mul_one]
    · rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd.contDiffAt,
        Set.mem_singleton_iff] at hξ
      subst hξ; rw [← TauCeti.norm_gradient_eq_norm_fderiv, prop37a_grad, Real.norm_eq_abs]
      simp only [EReal.toReal_coe] at hlt ⊢
      have hlt' : 1 < x ^ 2 := by simpa using hlt
      have hx1 : 1 < |x| := by nlinarith [abs_nonneg x, sq_abs x]
      have hpos : 0 < x ^ 2 - 1 := sub_pos.2 hlt'
      have hrpow : 1 / |x| ≤ (x ^ 2 - 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← one_div]
        exact (one_div_le_one_div (by positivity : 0 < |x|) (Real.sqrt_pos.2 hpos)).2
          ((Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq_eq_abs x))
      rw [show x ^ 2 - 1 ^ 2 = x ^ 2 - 1 by norm_num, err_klPowerFun_half_deriv hpos,
        abs_mul, abs_of_pos two_pos]
      exact (show (1 : ℝ) ≤ ((2 : ℝ) / 2) * (1 / |x|) * (2 * |x|) by
        field_simp [(by positivity : |x| ≠ 0)]; norm_num).trans (by gcongr)
  · intro hlim
    have hsub := hlim.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
    rw [show (prop38aScheme.x ∘ fun k : ℕ ↦ 2 * k + 1) = fun _ ↦ (-1 : ℝ) from funext fun k ↦ by
      change (-1 : ℝ) ^ (2 * k + 1) = -1; rw [pow_succ, pow_mul]; norm_num] at hsub
    have h1 := tendsto_nhds_unique tendsto_const_nhds hsub; norm_num at h1
  · obtain ⟨xBar, hcl, hx_lim, hx1, hkl⟩ := prop38b_tendsto
    exact ⟨prop38bF, prop38bScheme, xBar, prop38bF_desc, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      by norm_num, le_rfl, by dsimp [prop38bScheme]; norm_num, prop38b_nonnull_inf,
      prop38b_null_inf, hcl, hx_lim, hkl, (prop38b_not_rlinear hx1).1⟩

end Prop38Errata

end Papers.arxiv_2307_15596

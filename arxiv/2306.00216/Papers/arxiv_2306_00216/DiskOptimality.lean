module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00216.ProductEstimate
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

import Mathlib.Tactic

/-!
# Closed-Disk Optimality of Theorems 1 and 2 (Remark 1)

This module formalizes Remark 1 of Dimitri Jordan Kenne,
*A new estimate of the transfinite diameter of Bernstein sets* (`arXiv:2306.00216`):

- **Bernstein property of closed disks (`closedBall_isBernsteinSet`, Remark 1)**:
  every closed disk $D(0, R) = \{z \in \mathbb{C} : |z| \le R\}$ ($R > 0$) satisfies Bernstein's
  inequality $\sup_{D(0, R)} |P'| \le \frac{d}{R} \sup_{D(0, R)} |P|$, so $D(0, R)$ is a
  Bernstein set in $\mathbb{C}$ of parameter $M = 1 / R$.
- **Exact transfinite diameter of closed disks (`transfiniteDiameter_closedBall_eq_radius`,
  Remark 1)**: $\delta(D(0, R)) = R = 1 / M$, showing that Theorem 1 (`transfiniteDiameter_ge`)
  is sharp in dimension $n = 1$ and Theorem 2 (`transfiniteDiameter_pi_ge`) is sharp in all
  dimensions $n \ge 1$.
- **Comparison with prior estimates (`inv_mul_gt_inv_exp_mul`, `inv_mul_gt_inv_mul_two_pow`,
  Remark 1)**: $\frac{1}{n M} > \frac{1}{e n M}$ for all $n \ge 1$ and
  $\frac{1}{n M} > \frac{1}{M 2^{n-1}}$ for all $n \ge 3$.
- **Polydisk non-vacuity witness (`closedBall_pi_isBernsteinSet`,
  `unitPolydisk_theorem1_and_theorem2_witness`)**: $D(0, R)^n \subset \mathbb{C}^n$ is a
  Bernstein set of parameter $M = 1 / R$ for every $n \ge 1$, witnessing that the hypotheses
  of Theorem 1 and Theorem 2 are jointly satisfied on non-degenerate compact sets.

## Main declarations

- `Papers.arxiv_2306_00216.closedBall_isBernsteinSet` (**Remark 1**, Bernstein parameter).
- `Papers.arxiv_2306_00216.transfiniteDiameter_closedBall_eq_radius` (**Remark 1**, exact
  transfinite diameter).
- `Papers.arxiv_2306_00216.inv_mul_gt_inv_exp_mul`,
  `Papers.arxiv_2306_00216.inv_mul_gt_inv_mul_two_pow` (**Remark 1**, comparison bounds).
- `Papers.arxiv_2306_00216.closedBall_pi_isBernsteinSet`.
- `Papers.arxiv_2306_00216.unitPolydisk_theorem1_and_theorem2_witness`.

## Source correspondence

- `main.tex` (Remark 1, lines 121–123).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib

section ClosedDiskOptimality

private lemma finset_prod_le_prod_nonneg' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Bernstein's inequality on the closed unit disk $D(0, 1) \subset \mathbb{C}$ proved via
Gauss–Lucas and the Maximum Modulus Principle: for every polynomial $P \in \mathbb{C}[X]$ of degree
at most $d$, $\max_{|z| \le 1} |P'(z)| \le d \max_{|z| \le 1} |P(z)|$. -/
private lemma norm_derivative_eval_le_unitBall {P : Polynomial ℂ} {d : ℕ}
    (hdeg : P.natDegree ≤ d) {B : ℝ}
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖P.eval z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖P.derivative.eval z‖ ≤ (d : ℝ) * B := by
  cases d with
  | zero =>
    intro z _
    have hP : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero hdeg
    rw [hP, Polynomial.derivative_C]
    simp
  | succ d =>
    let m : ℕ := d + 1
    have hm1 : 1 ≤ m := Nat.succ_pos d
    let P_rev : Polynomial ℂ :=
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ (m - k)
    have hPrev_eq : ∀ u : ℂ, u ≠ 0 → P_rev.eval u = u ^ m * P.eval u⁻¹ := by
      intro u hu_ne
      dsimp only [P_rev]
      rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hkm : k ≤ m := Nat.le_of_lt_succ hk
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      calc
        P.coeff k * u ^ (m - k) = P.coeff k * (u ^ m * (u ^ k)⁻¹) := by
          rw [← pow_sub₀ u hu_ne hkm]
        _ = u ^ m * (P.coeff k * (u⁻¹) ^ k) := by rw [inv_pow]; ring
    have hPrev_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) 1, ‖P_rev.eval u‖ ≤ B := by
      intro u hu
      rw [mem_sphere_zero_iff_norm] at hu
      have hu_ne : u ≠ 0 := by
        intro h0
        simp [h0] at hu
      have hinv_mem : u⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, hu]
      rw [hPrev_eq u hu_ne, norm_mul, norm_pow, hu, one_pow, one_mul]
      exact hB u⁻¹ hinv_mem
    have hPrev_ball : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖P_rev.eval u‖ ≤ B := by
      intro u hu
      have hcl : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rwa [closure_ball (0 : ℂ) one_ne_zero]
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        P_rev.differentiable.differentiableOn.diffContOnCl ?_ hcl
      intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      exact hPrev_sphere w hw
    have hcoeff_top : ‖P.coeff m‖ ≤ B := by
      have h0 := hPrev_ball 0 (by simp)
      have heval0 : P_rev.eval 0 = P.coeff m := by
        dsimp only [P_rev]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k hk hkm
          rw [Finset.mem_range] at hk
          have hsub : m - k ≠ 0 := by omega
          simp [hsub]
        · intro hm_not
          exfalso
          exact hm_not (Finset.mem_range.2 (Nat.lt_succ_self m))
      rwa [heval0] at h0
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.derivative.eval z‖ ≤ (m : ℝ) * B := by
      intro z₀ hz₀
      by_contra hlt
      push Not at hlt
      rw [mem_sphere_zero_iff_norm] at hz₀
      have hz₀_ne : z₀ ≠ 0 := by
        intro h0
        simp [h0] at hz₀
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hden_ne : (m : ℂ) * z₀ ^ (m - 1) ≠ 0 :=
        mul_ne_zero hm_ne (pow_ne_zero _ hz₀_ne)
      let lam : ℂ := P.derivative.eval z₀ / ((m : ℂ) * z₀ ^ (m - 1))
      have hlam_gt : B < ‖lam‖ := by
        have hnorm : ‖lam‖ = ‖P.derivative.eval z₀‖ / (m : ℝ) := by
          simp [lam, norm_pow, hz₀]
        rw [hnorm, lt_div_iff₀ (Nat.cast_pos.2 hm1)]
        linarith
      let F : Polynomial ℂ := P - Polynomial.C lam * Polynomial.X ^ m
      have hF_coeff : F.coeff m ≠ 0 := by
        simp only [F, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ↓reduceIte, mul_one]
        intro heq
        have h1 : P.coeff m = lam := sub_eq_zero.1 heq
        rw [h1] at hcoeff_top
        linarith
      have hF_deg : F.natDegree = m := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hF_coeff)
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hF_deg_pos : 0 < F.degree := by
        have hne0 : F ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hF_deg
          omega
        rw [Polynomial.degree_eq_natDegree hne0, hF_deg]
        exact Nat.cast_pos.2 hm1
      have hF_roots : F.rootSet ℂ ⊆ Metric.ball (0 : ℂ) 1 := by
        intro w hw
        rw [Polynomial.mem_rootSet] at hw
        rw [Metric.mem_ball, dist_zero_right]
        by_contra hw1
        push Not at hw1
        have hw_ne : w ≠ 0 := by
          intro h0
          simp [h0] at hw1
          linarith
        have hwinv_mem : w⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
          exact inv_le_one_of_one_le₀ hw1
        have heval_w : P.eval w = w ^ m * P_rev.eval w⁻¹ := by
          rw [hPrev_eq w⁻¹ (inv_ne_zero hw_ne), inv_inv, inv_pow,
            mul_inv_cancel_left₀ (pow_ne_zero m hw_ne)]
        have hPw_le : ‖P.eval w‖ ≤ B * ‖w‖ ^ m := by
          rw [heval_w, norm_mul, norm_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (hPrev_ball w⁻¹ hwinv_mem) (pow_nonneg (norm_nonneg w) m)
        have hFeval : F.eval w = 0 := by
          simpa [Polynomial.aeval_def] using hw.2
        simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hFeval
        have hnorm_eq : ‖P.eval w‖ = ‖lam‖ * ‖w‖ ^ m := by
          rw [hFeval, norm_mul, norm_pow]
        have hw_pow_pos : 0 < ‖w‖ ^ m := pow_pos (lt_of_lt_of_le zero_lt_one hw1) m
        have hstrict : B * ‖w‖ ^ m < ‖lam‖ * ‖w‖ ^ m :=
          mul_lt_mul_of_pos_right hlam_gt hw_pow_pos
        linarith
      have hF'_roots : F.derivative.rootSet ℂ ⊆ Metric.ball (0 : ℂ) 1 :=
        Set.Subset.trans (Polynomial.rootSet_derivative_subset_convexHull_rootSet hF_deg_pos)
          (convexHull_min hF_roots (convex_ball (0 : ℂ) 1))
      have hF'_ne : F.derivative ≠ 0 := by
        intro h0
        have hdeg0 : F.natDegree = 0 := Polynomial.derivative_eq_zero.1 h0
        omega
      have hF'_eval : F.derivative.eval z₀ = 0 := by
        simp only [F, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, lam]
        rw [mul_assoc, div_mul_cancel₀ _ hden_ne, sub_self]
      have hz₀_in : z₀ ∈ F.derivative.rootSet ℂ := by
        rw [Polynomial.mem_rootSet]
        exact ⟨hF'_ne, by simpa [Polynomial.aeval_def] using hF'_eval⟩
      have hz₀_lt : ‖z₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hF'_roots hz₀_in
      linarith
    intro z hz
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      P.derivative.differentiable.differentiableOn.diffContOnCl ?_ hcl
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    exact hsphere w hw

/-- Bernstein's inequality on a closed disk $D(0, R) \subset \mathbb{C}$ ($R > 0$) with parameter
$M = 1 / R$. -/
private lemma norm_derivative_eval_le_closedBall {R : ℝ} (hR : 0 < R)
    {P : Polynomial ℂ} {d : ℕ} (hdeg : P.natDegree ≤ d) {B : ℝ}
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖P.eval z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖P.derivative.eval z‖ ≤ (1 / R) * (d : ℝ) * B := by
  let Q : Polynomial ℂ := P.comp (Polynomial.C (R : ℂ) * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ d := by
    have hlin : (Polynomial.C (R : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_trans Polynomial.natDegree_comp_le (by nlinarith)
  have hQ_bound : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖Q.eval u‖ ≤ B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hRu : (R : ℂ) * u ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR)]
      nlinarith
    simpa [Q, Polynomial.eval_comp] using hB _ hRu
  have hQ_deriv := norm_derivative_eval_le_unitBall hQ_deg hQ_bound
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hR)
  have hu_mem : z / (R : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR), div_le_one hR]
    exact hz
  have hQu := hQ_deriv (z / (R : ℂ)) hu_mem
  have hderiv_eq : Q.derivative.eval (z / (R : ℂ)) = P.derivative.eval z * (R : ℂ) := by
    simp only [Q, Polynomial.derivative_comp, Polynomial.derivative_C_mul_X,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm (R : ℂ), mul_div_cancel₀ _ hR_ne]
  rw [hderiv_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)] at hQu
  have h1 : ‖P.derivative.eval z‖ ≤ ((d : ℝ) * B) / R :=
    (le_div_iff₀ hR).2 hQu
  calc
    ‖P.derivative.eval z‖ ≤ ((d : ℝ) * B) / R := h1
    _ = (1 / R) * (d : ℝ) * B := by ring

/-- **Remark 1** of `arXiv:2306.00216` (Bernstein property of closed disks): for every $R > 0$,
the closed disk $D(0, R) = \{z \in \mathbb{C} : |z| \le R\}$ is a Bernstein set in $\mathbb{C}$ of
parameter $M = 1 / R$. -/
theorem closedBall_isBernsteinSet {R : ℝ} (hR : 0 < R) :
    IsBernsteinSet (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) (1 / R) := by
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  have hne : (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R).Nonempty :=
    ⟨fun _ ↦ 0, fun _ _ ↦ Metric.mem_closedBall_self (le_of_lt hR)⟩
  refine ⟨hcomp, hne, one_div_pos.2 hR, zero_lt_one, ?_⟩
  intro d m Q hQ
  rw [Subsingleton.elim m (0 : Fin 1), Real.rpow_one]
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (Q.coeff (Finsupp.single (0 : Fin 1) k)) * Polynomial.X ^ k
  have hP_deg : P.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkne : N ≠ k := by omega
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkne]
  have hQ_eval : ∀ z : ℂ, MvPolynomial.eval (fun _ : Fin 1 ↦ z) Q = P.eval z := by
    intro z
    rw [MvPolynomial.eval_eq']
    have hsupp :
        Q.support ⊆ (Finset.range (d + 1)).image (fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k) := by
      intro s hs
      have hdeg_s : s.sum (fun _ e ↦ e) ≤ d :=
        le_trans (Finset.le_sup (f := fun t : Fin 1 →₀ ℕ ↦ t.sum fun _ e ↦ e) hs)
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hQ)
      rw [Finset.mem_image]
      refine ⟨s 0, Finset.mem_range.2 ?_, ?_⟩
      · have hsum0 : s.sum (fun _ e ↦ e) = s 0 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
        omega
      · exact Finsupp.ext fun a ↦ by
          rw [Subsingleton.elim a (0 : Fin 1), Finsupp.single_eq_same]
    have hsub_eq :
        (∑ s ∈ Q.support, Q.coeff s * ∏ i : Fin 1, z ^ s i) =
          ∑ s ∈ (Finset.range (d + 1)).image (fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k),
            Q.coeff s * ∏ i : Fin 1, z ^ s i :=
      Finset.sum_subset hsupp fun s _ hnot ↦ by
        simp [MvPolynomial.notMem_support_iff.1 hnot]
    rw [hsub_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ by
      simpa using DFunLike.congr_fun h (0 : Fin 1))]
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finsupp.single_eq_same]
  have hQp_eval :
      ∀ z : ℂ, MvPolynomial.eval (fun _ : Fin 1 ↦ z) (MvPolynomial.pderiv (0 : Fin 1) Q) =
        P.derivative.eval z := by
    intro z
    have hderiv_coeff :
        ∀ k : ℕ,
          (MvPolynomial.pderiv (0 : Fin 1) Q).coeff (Finsupp.single (0 : Fin 1) k) =
            ((k + 1 : ℕ) : ℂ) * Q.coeff (Finsupp.single (0 : Fin 1) (k + 1)) := by
      intro k
      rw [MvPolynomial.coeff_pderiv, Finsupp.single_add]
      simp [mul_comm]
    have hsupp_d :
        (MvPolynomial.pderiv (0 : Fin 1) Q).support ⊆
          (Finset.range d).image (fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k) := by
      intro s hs
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
      have hne_coeff : Q.coeff (s + Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
        intro h0
        simp [h0] at hs
      have hmem_supp : s + Finsupp.single (0 : Fin 1) 1 ∈ Q.support :=
        MvPolynomial.mem_support_iff.2 hne_coeff
      have hdeg_s : (s + Finsupp.single (0 : Fin 1) 1).sum (fun _ e ↦ e) ≤ d :=
        le_trans (Finset.le_sup (f := fun t : Fin 1 →₀ ℕ ↦ t.sum fun _ e ↦ e) hmem_supp)
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hQ)
      have hsum0 : (s + Finsupp.single (0 : Fin 1) 1).sum (fun _ e ↦ e) = s 0 + 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Finsupp.add_apply, Finsupp.single_eq_same]
      rw [Finset.mem_image]
      refine ⟨s 0, Finset.mem_range.2 (by omega), ?_⟩
      exact Finsupp.ext fun b ↦ by
        rw [Subsingleton.elim b (0 : Fin 1), Finsupp.single_eq_same]
    have heq_lhs :
        MvPolynomial.eval (fun _ : Fin 1 ↦ z) (MvPolynomial.pderiv (0 : Fin 1) Q) =
          ∑ k ∈ Finset.range d,
            Q.coeff (Finsupp.single (0 : Fin 1) (k + 1)) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
      rw [MvPolynomial.eval_eq']
      have hsub_eq :
          (∑ s ∈ (MvPolynomial.pderiv (0 : Fin 1) Q).support,
              (MvPolynomial.pderiv (0 : Fin 1) Q).coeff s * ∏ i : Fin 1, z ^ s i) =
            ∑ s ∈ (Finset.range d).image (fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k),
              (MvPolynomial.pderiv (0 : Fin 1) Q).coeff s * ∏ i : Fin 1, z ^ s i :=
        Finset.sum_subset hsupp_d fun s _ hnot ↦ by
          simp [MvPolynomial.notMem_support_iff.1 hnot]
      rw [hsub_eq, Finset.sum_image (fun k₁ _ k₂ _ h ↦ by
        simpa using DFunLike.congr_fun h (0 : Fin 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hderiv_coeff k, mul_comm]
    have heq_rhs :
        P.derivative.eval z =
          ∑ k ∈ Finset.range d,
            Q.coeff (Finsupp.single (0 : Fin 1) (k + 1)) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
      have hderiv :
          P.derivative =
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (Q.coeff (Finsupp.single (0 : Fin 1) k) * (k : ℂ)) *
                Polynomial.X ^ (k - 1) := by
        simp only [P, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow, map_mul,
          map_natCast, mul_assoc]
      rw [hderiv, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
      simp
    rw [heq_lhs, heq_rhs]
  have hP_bound :
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖P.eval z‖ ≤ supNormOn (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) Q := by
    intro z hz
    rw [← hQ_eval z]
    exact norm_eval_le_supNormOn hcomp (fun _ _ ↦ hz) Q
  have hP'_bound :=
    norm_derivative_eval_le_closedBall hR hP_deg hP_bound
  rw [supNormOn_le_iff hcomp hne]
  intro w hw
  have hw0 : w = fun _ : Fin 1 ↦ w 0 := funext fun a ↦ by rw [Subsingleton.elim a (0 : Fin 1)]
  rw [hw0, hQp_eval (w 0)]
  exact hP'_bound (w 0) (hw 0 trivial)

/-- **Remark 1** of `arXiv:2306.00216` (exact transfinite diameter of closed disks): for every
$R > 0$, $\delta(D(0, R)) = R$, showing that Theorem 1 is optimal in dimension $n = 1$. -/
theorem transfiniteDiameter_closedBall_eq_radius {R : ℝ} (hR : 0 < R) :
    transfiniteDiameter (le_refl 1)
        (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) = R := by
  apply le_antisymm
  · have hcomp : IsCompact (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) :=
      isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
    have hne : (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R).Nonempty :=
      ⟨fun _ ↦ 0, fun _ _ ↦ Metric.mem_closedBall_self (le_of_lt hR)⟩
    have hvdm_nonneg :
        ∀ d : ℕ, 0 ≤ vandermondeSup (le_refl 1)
          (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) (polySpaceDim 1 d) :=
      fun d ↦ le_trans (norm_nonneg _)
        (norm_vdmDet_le_vandermondeSup (le_refl 1) hcomp fun _ ↦ hne.some_mem)
    have hV_upper :
        ∀ d : ℕ, 1 ≤ d →
          vandermondeSup (le_refl 1)
              (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) (polySpaceDim 1 d) ≤
            ((polySpaceDim 1 d).factorial : ℝ) * R ^ vandermondeTotalDeg 1 d := by
      intro d hd
      rw [vandermondeSup_le_iff (le_refl 1) hcomp hne]
      intro ξ hξ
      rw [vdmDet_def, Matrix.det_apply]
      calc
        ‖∑ σ : Equiv.Perm (Fin (polySpaceDim 1 d)),
            Equiv.Perm.sign σ • ∏ i : Fin (polySpaceDim 1 d), vdmMatrix (le_refl 1) ξ (σ i) i‖
            ≤ ∑ σ : Equiv.Perm (Fin (polySpaceDim 1 d)),
                ‖Equiv.Perm.sign σ •
                  ∏ i : Fin (polySpaceDim 1 d), vdmMatrix (le_refl 1) ξ (σ i) i‖ :=
              norm_sum_le _ _
        _ = ∑ σ : Equiv.Perm (Fin (polySpaceDim 1 d)),
              ∏ i : Fin (polySpaceDim 1 d), ‖vdmMatrix (le_refl 1) ξ (σ i) i‖ := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
              simp [hsign, norm_prod]
        _ ≤ ∑ _σ : Equiv.Perm (Fin (polySpaceDim 1 d)),
              R ^ vandermondeTotalDeg 1 d := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            have hprod_le :
                ∏ i : Fin (polySpaceDim 1 d), ‖vdmMatrix (le_refl 1) ξ (σ i) i‖ ≤
                  ∏ i : Fin (polySpaceDim 1 d),
                    R ^ Fin.multiDegree (gradedLexIndex (le_refl 1) (σ i)) := by
              refine finset_prod_le_prod_nonneg' _ _ _ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
              simp only [vdmMatrix_apply, eval_basisMonomial, Fin.tupleMonomial_def,
                norm_pow, Fin.multiDegree_def, Finset.univ_unique,
                Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton]
              have hmem0 : ‖ξ i 0‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hξ i 0 trivial
              exact pow_le_pow_left₀ (norm_nonneg _) hmem0 _
            refine le_trans hprod_le ?_
            rw [Finset.prod_pow_eq_pow_sum]
            have hsum_deg :
                ∑ i : Fin (polySpaceDim 1 d),
                  Fin.multiDegree (gradedLexIndex (le_refl 1) (σ i)) =
                    vandermondeTotalDeg 1 d := by
              rw [Equiv.sum_comp σ (fun i ↦ Fin.multiDegree (gradedLexIndex (le_refl 1) i)),
                Fin.sum_univ_eq_sum_range
                  (fun i : ℕ ↦ Fin.multiDegree (gradedLexIndex (le_refl 1) i))]
              exact sum_multiDegree_gradedLexIndex_eq (le_refl 1) d
            rw [hsum_deg]
        _ = ((polySpaceDim 1 d).factorial : ℝ) * R ^ vandermondeTotalDeg 1 d := by
            simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    have hnth_upper :
        ∀ d : ℕ, 1 ≤ d →
          nthTransfiniteDiameter (le_refl 1)
              (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) d ≤
            ((d + 1 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * R := by
      intro d hd
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
      have hld : vandermondeTotalDeg 1 d = d * (d + 1) / 2 := by
        simp only [vandermondeTotalDeg_def, one_mul]
        rw [show 1 + d = d + 1 by omega, Nat.choose_two_right, Nat.add_sub_cancel,
          mul_comm (d + 1) d]
      have hld_pos : 0 < vandermondeTotalDeg 1 d := vandermondeTotalDeg_pos (le_refl 1) hd
      have hld_rpos : (0 : ℝ) < (vandermondeTotalDeg 1 d : ℝ) := Nat.cast_pos.2 hld_pos
      have hdim : polySpaceDim 1 d = d + 1 := by simp [polySpaceDim_def, Nat.add_comm]
      have hfac_le : ((polySpaceDim 1 d).factorial : ℝ) ≤ (d + 1 : ℝ) ^ (d + 1) := by
        rw [hdim]
        exact_mod_cast Nat.factorial_le_pow (d + 1)
      have hV_le' :
          vandermondeSup (le_refl 1)
              (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) (polySpaceDim 1 d) ≤
            (d + 1 : ℝ) ^ (d + 1) * R ^ vandermondeTotalDeg 1 d :=
        le_trans (hV_upper d hd) (mul_le_mul_of_nonneg_right hfac_le (pow_nonneg (le_of_lt hR) _))
      rw [nthTransfiniteDiameter_def]
      calc
        (vandermondeSup (le_refl 1)
            (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) (polySpaceDim 1 d)) ^
              ((1 : ℝ) / (vandermondeTotalDeg 1 d : ℝ))
            ≤ ((d + 1 : ℝ) ^ (d + 1) * R ^ vandermondeTotalDeg 1 d) ^
                ((1 : ℝ) / (vandermondeTotalDeg 1 d : ℝ)) :=
              Real.rpow_le_rpow (hvdm_nonneg d) hV_le'
                (one_div_nonneg.2 (le_of_lt hld_rpos))
        _ = ((d + 1 : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (vandermondeTotalDeg 1 d : ℝ)) *
              (R ^ vandermondeTotalDeg 1 d) ^ ((1 : ℝ) / (vandermondeTotalDeg 1 d : ℝ)) :=
            Real.mul_rpow (by positivity) (pow_nonneg (le_of_lt hR) _)
        _ = ((d + 1 : ℝ) ^ (d + 1)) ^ ((1 : ℝ) / (vandermondeTotalDeg 1 d : ℝ)) * R := by
            rw [← Real.rpow_natCast R, ← Real.rpow_mul (le_of_lt hR),
              mul_one_div_cancel (ne_of_gt hld_rpos), Real.rpow_one]
        _ ≤ ((d + 1 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * R := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hR)
            rw [← Real.rpow_natCast (d + 1 : ℝ), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity)]
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have h2ld : (d : ℝ) * (d + 1) = 2 * (vandermondeTotalDeg 1 d : ℝ) := by
              have hnat : 2 * vandermondeTotalDeg 1 d = d * (d + 1) := by
                rw [hld]
                exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self d)
              exact_mod_cast hnat.symm
            rw [mul_one_div, mul_one_div, div_le_div_iff₀ hld_rpos hd_rpos]
            push_cast
            have hld_nonneg : (0 : ℝ) ≤ (vandermondeTotalDeg 1 d : ℝ) := Nat.cast_nonneg _
            linarith
    have htends :
        Filter.Tendsto (fun d : ℕ ↦ ((d + 1 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * R)
          Filter.atTop (nhds R) := by
      have hbase :
          Filter.Tendsto (fun d : ℕ ↦ ((d : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ)))
            Filter.atTop (nhds 1) := by
        have h1 :
            Filter.Tendsto (fun x : ℝ ↦ (x + 1) ^ ((1 : ℝ) / x))
              Filter.atTop (nhds 1) := by
          have hlog :
              Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x)
                Filter.atTop (nhds 0) := by
            have h1' :
                Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
              simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
            have h2' :
                Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1)) Filter.atTop (nhds 0) :=
              h1'.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
            have h3' :
                Filter.Tendsto (fun x : ℝ ↦ (x + 1) / x) Filter.atTop (nhds 1) := by
              have heq : ∀ᶠ x : ℝ in Filter.atTop, (x + 1) / x = 1 + x⁻¹ := by
                filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
                field_simp [ne_of_gt hx]
              rw [Filter.tendsto_congr' heq]
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
            have hmul := h2'.mul h3'
            rw [zero_mul] at hmul
            refine hmul.congr' ?_
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
            have hx1 : x + 1 ≠ 0 := by linarith
            field_simp [ne_of_gt hx, hx1]
          have hexp := (Real.continuous_exp.tendsto 0).comp hlog
          rw [Real.exp_zero] at hexp
          refine hexp.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.rpow_def_of_pos (by linarith)]
          ring_nf
          rfl
        exact h1.comp tendsto_natCast_atTop_atTop
      have h4 :
          Filter.Tendsto (fun d : ℕ ↦ (((d : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) ^ (4 : ℝ))
            Filter.atTop (nhds ((1 : ℝ) ^ (4 : ℝ))) :=
        hbase.rpow_const (Or.inl one_ne_zero)
      have hpow4 :
          Filter.Tendsto (fun d : ℕ ↦ (((d : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) ^ (4 : ℝ) * R)
            Filter.atTop (nhds R) := by
        simpa using h4.mul_const R
      refine hpow4.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hd0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      rw [← Real.rpow_mul hd0, ← Real.rpow_mul hd0, mul_comm (4 : ℝ)]
    rw [transfiniteDiameter_def]
    refine le_trans (Filter.limsup_le_limsup
      (Filter.eventually_atTop.2 ⟨1, hnth_upper⟩)
      (Filter.isCoboundedUnder_le_of_le Filter.atTop
        fun d ↦ Real.rpow_nonneg (hvdm_nonneg d) _)
      htends.isBoundedUnder_le) htends.limsup_eq.le
  · calc
      R = 1 / (((1 : ℕ) : ℝ) * (1 / R)) := by simp
      _ ≤ transfiniteDiameter (le_refl 1)
            (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) R) :=
          (closedBall_isBernsteinSet hR).transfiniteDiameter_ge (le_refl 1)

/-- Polydisks $D(0, R)^n \subset \mathbb{C}^n$ ($R > 0$) are Bernstein sets of parameter
$M = 1 / R$ (combining Remark 1 and Remark 3 of `arXiv:2306.00216`). -/
theorem closedBall_pi_isBernsteinSet {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsBernsteinSet (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) R) (1 / R) := by
  cases n with
  | zero =>
    refine ⟨isCompact_univ_pi fun i ↦ Fin.elim0 i, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      one_div_pos.2 hR, zero_lt_one, fun _ m _ _ ↦ Fin.elim0 m⟩
  | succ n =>
    exact isBernsteinSet_pi_of_forall (Nat.succ_pos n) fun _ ↦ closedBall_isBernsteinSet hR

/-- **Remark 1** of `arXiv:2306.00216` (comparison with Yazıcı's bound `\eqref{equ5}`):
for every $n \ge 1$ and $M > 0$, $\frac{1}{e n M} < \frac{1}{n M}$. -/
theorem inv_mul_gt_inv_exp_mul {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M) :
    1 / (Real.exp 1 * (n : ℝ) * M) < 1 / ((n : ℝ) * M) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hden1 : 0 < (n : ℝ) * M := mul_pos hn_pos hM
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
  refine one_div_lt_one_div_of_lt hden1 ?_
  calc
    (n : ℝ) * M = 1 * ((n : ℝ) * M) := (one_mul _).symm
    _ < Real.exp 1 * ((n : ℝ) * M) := mul_lt_mul_of_pos_right hexp hden1
    _ = Real.exp 1 * (n : ℝ) * M := (mul_assoc _ _ _).symm

/-- **Remark 1** of `arXiv:2306.00216` (comparison with Białas-Cież–Jędrzejowski's bound
`\eqref{equ4}`): for every $n \ge 3$ and $M > 0$, $\frac{1}{M 2^{n-1}} < \frac{1}{n M}$. -/
theorem inv_mul_gt_inv_mul_two_pow {n : ℕ} (hn : 3 ≤ n) {M : ℝ} (hM : 0 < M) :
    1 / (M * (2 : ℝ) ^ (n - 1)) < 1 / ((n : ℝ) * M) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hden1 : 0 < (n : ℝ) * M := mul_pos hn_pos hM
  have hnat_lt : n < 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn hn_pos hden1
    rw [show 3 + m - 1 = m + 2 by omega]
    induction m with
    | zero => decide
    | succ m ih =>
      have hpow : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
      rw [show 3 + (m + 1) = (3 + m) + 1 by omega,
        show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      linarith
  have hreal_lt : (n : ℝ) < (2 : ℝ) ^ (n - 1) := by exact_mod_cast hnat_lt
  refine one_div_lt_one_div_of_lt hden1 ?_
  calc
    (n : ℝ) * M < (2 : ℝ) ^ (n - 1) * M := mul_lt_mul_of_pos_right hreal_lt hM
    _ = M * (2 : ℝ) ^ (n - 1) := mul_comm _ _

/-- Concrete intended-domain non-vacuity witness for **Theorem 1** (`transfiniteDiameter_ge`) and
**Theorem 2** (`transfiniteDiameter_pi_ge`): for every $n \ge 1$, the $n$-dimensional closed unit
polydisk $D(0, 1)^n \subset \mathbb{C}^n$ is a Bernstein set with parameter $M = 1$, satisfying
$\delta(D(0, 1)^n) \ge 1 \ge 1 / n$. -/
theorem unitPolydisk_theorem1_and_theorem2_witness {n : ℕ} (hn : 1 ≤ n) :
    IsBernsteinSet (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1) 1 ∧
      1 / (n : ℝ) ≤ transfiniteDiameter hn
        (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1) ∧
      1 ≤ transfiniteDiameter hn
        (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1) := by
  have hbern : IsBernsteinSet (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) 1) 1 := by
    simpa using closedBall_pi_isBernsteinSet zero_lt_one
  refine ⟨hbern, ?_, ?_⟩
  · simpa using hbern.transfiniteDiameter_ge hn
  · simpa using hbern.transfiniteDiameter_pi_ge hn

end ClosedDiskOptimality

end Papers.arxiv_2306_00216

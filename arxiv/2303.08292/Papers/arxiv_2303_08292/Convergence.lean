module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Breckling, Malena I. Español, Victoria
   Uribe, Chrisitan Bobmara, Jordan Pillow, Brandon Baldonado, "Box-Constrained $L_1/L_2$
   Minimization in Single-View Tomographic Reconstruction", arXiv:2303.08292,
   https://arxiv.org/abs/2303.08292v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08292.AbelTransform
public import Papers.arxiv_2303_08292.AugLagDescent

/-!
# Convergence Analysis of Box-Constrained $L_1/L_2$ ADMM (Section 2.2)

This module proves global subsequential convergence (`convergence_boxL1L2Admm`)
of Breckling, Español, Uribe, Bobmara, Pillow, and Baldonado (*Box-Constrained $L_1/L_2$
Minimization in Single-View Tomographic Reconstruction*, `arXiv:2303.08292`) and its
parallel-beam specialization `convergence_boxL1L2Admm_parallelOnion`: whenever
$\mathrm{Null}(\nabla) \cap \mathrm{Null}(A) = \{0\}$, $\{\|\mathbf{h}^{(k)}\|_2\}$ has a
positive uniform lower bound $c > 0$, and $\rho_2 > 0$ is sufficiently large, every outer ADMM
sequence $\{(u^{(k)}, \mathbf{h}^{(k)})\}$ admits a subsequence converging to $(u^*, \nabla u^*)$
with $u^* \in [\alpha, \beta]^{nm}$, $\|\nabla u^*\|_2 \ge c > 0$, and
$0 \in \partial \Phi(u^*)$ (`VariationalAnalysis.limitingSubdiff`).

## Main declarations

- `frechetSubdiff_constrainedL1L2Obj_of_kkt`: Fréchet subdifferential stationarity
  $0 \in \hat{\partial}\Phi(u^*)$ from the limiting KKT system at $u^* \in [\alpha, \beta]^{nm}$
  with $\|\nabla u^*\|_2 > 0$.
- `convergence_boxL1L2Admm`: global subsequential convergence to a limiting-subdifferential
  critical point of the box-constrained $L_1/L_2$ objective (`Theorem 2.1`).
- `convergence_boxL1L2Admm_parallelOnion`: specialization to the parallel-beam onion-peeling
  projection operator `parallelOnionMatrix`.
- `exists_boxL1L2OuterSeq_parallelOnion_witness`: concrete $2 \times 2$ intended-domain witness
  inhabiting `IsBoxL1L2OuterSeq` and `(∀ k, 1 ≤ ‖h k‖)`.

## Source correspondence

From `ex_article.tex`:
- Section 2.2, `Theorem 2.1` and `\label{alg:box}` (lines 159–198):
  `frechetSubdiff_constrainedL1L2Obj_of_kkt`, `convergence_boxL1L2Admm`,
  `convergence_boxL1L2Admm_parallelOnion`, `exists_boxL1L2OuterSeq_parallelOnion_witness`.

## Formalization Notes

None (inherits the index-notation corrections on `\label{alg:box}` documented in
`Papers/arxiv_2303_08292/AdmmAlgorithms.lean`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2303_08292

/-! ### 1. Pure Real Remainder Bound for $L_1/L_2$ Fréchet Subdifferentiability -/

section SubdiffRemainder

private lemma grad2DAdj_eq_adjoint (n m : ℕ)
    (z : EuclideanSpace ℝ (Fin n × Fin m × Fin 2)) :
    grad2DAdj n m z = (grad2DCLM n m).adjoint z := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_grad2DAdj_left, ContinuousLinearMap.adjoint_inner_left]
  rfl

private lemma l1l2_taylor_rem_bound
    {rStar aStar ry ay G L1c ip gnorm du : ℝ}
    (hrStar : 0 < rStar) (haStar : 0 ≤ aStar) (hG : 0 ≤ G) (hL1c : 0 ≤ L1c) (hdu : 0 ≤ du)
    (hgnorm_nn : 0 ≤ gnorm)
    (hr_half : rStar / 2 ≤ ry) (hr_ub : ry ≤ 2 * rStar)
    (hay : |ay - aStar| ≤ L1c * du)
    (hinv : |1 / ry - 1 / rStar| ≤ (2 * G / rStar ^ 2) * du)
    (hgnorm : gnorm ≤ G * du)
    (hip : |ip| ≤ rStar * (G * du))
    (hry_sq : ry ^ 2 = rStar ^ 2 + 2 * ip + gnorm ^ 2) :
    -((aStar * (24 * G ^ 2 / rStar ^ 3) + 2 * L1c * G / rStar ^ 2) * du ^ 2) ≤
      (ay / ry - aStar / rStar) -
        ((ay - aStar) / rStar - (aStar / rStar ^ 3) * ip) := by
  have hry : 0 < ry := lt_of_lt_of_le (half_pos hrStar) hr_half
  have hden_pos : 0 < ry * rStar * (ry + rStar) := by positivity
  have hident : 1 / ry - 1 / rStar + ip / rStar ^ 3 =
      -(gnorm ^ 2 / (ry * rStar * (ry + rStar))) +
        ip * (1 / rStar ^ 3 - 2 / (ry * rStar * (ry + rStar))) := by
    have hdiff_sq : rStar ^ 2 - ry ^ 2 = -(2 * ip + gnorm ^ 2) := by linarith [hry_sq]
    have h1 : 1 / ry - 1 / rStar = (rStar ^ 2 - ry ^ 2) / (ry * rStar * (ry + rStar)) := by
      field_simp [hry.ne', hrStar.ne', (by positivity : ry + rStar ≠ 0)]; ring
    rw [h1, hdiff_sq]; ring
  have hden_lb : rStar ^ 3 * (3 / 4) ≤ ry * rStar * (ry + rStar) := by
    have hmul1 : (rStar / 2) * rStar ≤ ry * rStar :=
      mul_le_mul_of_nonneg_right hr_half hrStar.le
    have hmul2 : (rStar / 2) * rStar * (rStar / 2 + rStar) ≤ ry * rStar * (ry + rStar) :=
      mul_le_mul hmul1 (by linarith) (by positivity) (by positivity)
    linarith [show (rStar / 2) * rStar * (rStar / 2 + rStar) = rStar ^ 3 * (3 / 4) by ring]
  have hterm_a : gnorm ^ 2 / (ry * rStar * (ry + rStar)) ≤ (2 * G ^ 2 / rStar ^ 3) * du ^ 2 := by
    have hg_sq : gnorm ^ 2 ≤ G ^ 2 * du ^ 2 := by
      have h1 : gnorm ^ 2 ≤ (G * du) ^ 2 := by nlinarith [mul_nonneg hG hdu]
      linarith [show (G * du) ^ 2 = G ^ 2 * du ^ 2 by ring]
    calc gnorm ^ 2 / (ry * rStar * (ry + rStar))
        ≤ (G ^ 2 * du ^ 2) / (rStar ^ 3 * (3 / 4)) :=
          div_le_div₀ (by positivity) hg_sq (by positivity) hden_lb
      _ ≤ (2 * G ^ 2 / rStar ^ 3) * du ^ 2 := by
          have h43 : (G ^ 2 * du ^ 2) / (rStar ^ 3 * (3 / 4)) =
              (4 / 3) * ((G ^ 2 / rStar ^ 3) * du ^ 2) := by ring
          have h2eq : (2 * G ^ 2 / rStar ^ 3) * du ^ 2 =
              2 * ((G ^ 2 / rStar ^ 3) * du ^ 2) := by ring
          have hnonneg : 0 ≤ (G ^ 2 / rStar ^ 3) * du ^ 2 :=
            mul_nonneg (div_nonneg (sq_nonneg G) (pow_nonneg hrStar.le 3)) (sq_nonneg du)
          linarith
  have hr_abs : |ry - rStar| ≤ 4 * G * du := by
    have hsub_inv : 1 / ry - 1 / rStar = (rStar - ry) / (ry * rStar) := by
      field_simp [hry.ne', hrStar.ne']
    have habs_inv : |rStar - ry| / (ry * rStar) ≤ (2 * G / rStar ^ 2) * du := by
      have h1 := hinv
      rw [hsub_inv, abs_div, abs_of_pos (mul_pos hry hrStar)] at h1
      exact h1
    have hmul : |rStar - ry| ≤ (2 * G / rStar ^ 2) * du * (ry * rStar) :=
      (div_le_iff₀ (mul_pos hry hrStar)).mp habs_inv
    rw [abs_sub_comm] at hmul
    calc |ry - rStar|
        ≤ (2 * G / rStar ^ 2) * du * (ry * rStar) := hmul
      _ ≤ (2 * G / rStar ^ 2) * du * ((2 * rStar) * rStar) := by
          gcongr
      _ = 4 * G * du := by field_simp [hrStar.ne']; ring
  have hfactor_abs : |1 / rStar ^ 3 - 2 / (ry * rStar * (ry + rStar))| ≤
      (22 * G / rStar ^ 4) * du := by
    have hnum : 1 / rStar ^ 3 - 2 / (ry * rStar * (ry + rStar)) =
        (ry ^ 2 + ry * rStar - 2 * rStar ^ 2) /
          (rStar ^ 3 * ry * (ry + rStar)) := by
      field_simp [hrStar.ne', hry.ne', (by positivity : ry + rStar ≠ 0)]
    rw [hnum, abs_div, abs_of_pos (by positivity : 0 < rStar ^ 3 * ry * (ry + rStar))]
    have hpoly_fac : ry ^ 2 + ry * rStar - 2 * rStar ^ 2 = (ry - rStar) * (ry + 2 * rStar) := by
      ring
    have hnum_le : |ry ^ 2 + ry * rStar - 2 * rStar ^ 2| ≤ 16 * rStar * G * du := by
      rw [hpoly_fac, abs_mul, abs_of_pos (by positivity : 0 < ry + 2 * rStar)]
      calc |ry - rStar| * (ry + 2 * rStar)
          ≤ (4 * G * du) * (4 * rStar) := by gcongr; linarith
        _ = 16 * rStar * G * du := by ring
    have hden_lb2 : rStar ^ 5 * (3 / 4) ≤ rStar ^ 3 * ry * (ry + rStar) := by
      have h1 : rStar ^ 3 * (rStar / 2) * (rStar / 2 + rStar) ≤ rStar ^ 3 * ry * (ry + rStar) := by
        gcongr
      linarith [show rStar ^ 3 * (rStar / 2) * (rStar / 2 + rStar) = rStar ^ 5 * (3 / 4) by ring]
    calc |ry ^ 2 + ry * rStar - 2 * rStar ^ 2| / (rStar ^ 3 * ry * (ry + rStar))
        ≤ (16 * rStar * G * du) / (rStar ^ 5 * (3 / 4)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb2
      _ ≤ (22 * G / rStar ^ 4) * du := by
          have h16 : (16 * rStar * G * du) / (rStar ^ 5 * (3 / 4)) =
              (64 / 3) * ((G / rStar ^ 4) * du) := by
            field_simp [hrStar.ne']; ring
          have h22 : (22 * G / rStar ^ 4) * du = 22 * ((G / rStar ^ 4) * du) := by ring
          have hnonneg : 0 ≤ (G / rStar ^ 4) * du :=
            mul_nonneg (div_nonneg hG (pow_nonneg hrStar.le 4)) hdu
          linarith
  have hterm_b : |ip * (1 / rStar ^ 3 - 2 / (ry * rStar * (ry + rStar)))| ≤
      (22 * G ^ 2 / rStar ^ 3) * du ^ 2 := by
    rw [abs_mul]
    calc |ip| * |1 / rStar ^ 3 - 2 / (ry * rStar * (ry + rStar))|
        ≤ (rStar * (G * du)) * ((22 * G / rStar ^ 4) * du) := by gcongr
      _ = (22 * G ^ 2 / rStar ^ 3) * du ^ 2 := by field_simp [hrStar.ne']
  have hrem2 : -((24 * G ^ 2 / rStar ^ 3) * du ^ 2) ≤
      1 / ry - 1 / rStar + ip / rStar ^ 3 := by
    have hb1 := (abs_le.mp hterm_b).1
    linarith [hident, hterm_a, hb1,
      show (24 * G ^ 2 / rStar ^ 3) * du ^ 2 =
        (2 * G ^ 2 / rStar ^ 3) * du ^ 2 + (22 * G ^ 2 / rStar ^ 3) * du ^ 2 by ring]
  have hrem1 : -((2 * L1c * G / rStar ^ 2) * du ^ 2) ≤
      (ay - aStar) * (1 / ry - 1 / rStar) := by
    have habs : |(ay - aStar) * (1 / ry - 1 / rStar)| ≤
        (2 * L1c * G / rStar ^ 2) * du ^ 2 := by
      rw [abs_mul]
      calc |ay - aStar| * |1 / ry - 1 / rStar|
          ≤ (L1c * du) * ((2 * G / rStar ^ 2) * du) := by gcongr
        _ = (2 * L1c * G / rStar ^ 2) * du ^ 2 := by ring
    exact (abs_le.mp habs).1
  have hsplit : (ay / ry - aStar / rStar) - ((ay - aStar) / rStar - (aStar / rStar ^ 3) * ip) =
      aStar * (1 / ry - 1 / rStar + ip / rStar ^ 3) +
        (ay - aStar) * (1 / ry - 1 / rStar) := by ring
  have ha_rem2 := mul_le_mul_of_nonneg_left hrem2 haStar
  rw [hsplit]
  linarith [ha_rem2, hrem1,
    show -((aStar * (24 * G ^ 2 / rStar ^ 3) + 2 * L1c * G / rStar ^ 2) * du ^ 2) =
      aStar * -((24 * G ^ 2 / rStar ^ 3) * du ^ 2) + -((2 * L1c * G / rStar ^ 2) * du ^ 2) by ring]

/-- Fréchet subdifferential stationarity $0 \in \hat{\partial}\Phi(u^*)$ from the limiting KKT
system at $u^* \in [\alpha, \beta]^{nm}$ with $\lambda \ge 0$ and $\|\nabla u^*\|_2 > 0$. -/
theorem frechetSubdiff_constrainedL1L2Obj_of_kkt {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {lam α β : ℝ}
    {uStar g1 g3 : EuclideanSpace ℝ (Fin n × Fin m)}
    (hlam : 0 ≤ lam) (hu_mem : uStar ∈ boxSet α β) (hgrad_pos : 0 < ‖grad2D n m uStar‖)
    (hkkt : lam • A.adjoint (A uStar - d) +
      (1 / ‖grad2D n m uStar‖) • g1 -
      (EuclideanSpace.l1Norm (grad2D n m uStar) / ‖grad2D n m uStar‖ ^ 3) •
        grad2DAdj n m (grad2D n m uStar) + g3 = 0)
    (hg1 : ∀ w : EuclideanSpace ℝ (Fin n × Fin m),
      ⟪g1, w - uStar⟫_ℝ ≤
        EuclideanSpace.l1Norm (grad2D n m w) - EuclideanSpace.l1Norm (grad2D n m uStar))
    (hg3 : ∀ w ∈ boxSet α β, ⟪g3, w - uStar⟫_ℝ ≤ 0) :
    (0 : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (constrainedL1L2Obj A d lam α β) uStar := by
  have hval_uStar : constrainedL1L2Obj A d lam α β uStar =
      ((l1L2Obj A d lam uStar : ℝ) : EReal) :=
    constrainedL1L2Obj_of_mem A d lam α β hu_mem
  refine ⟨by rw [hval_uStar]; exact EReal.coe_ne_bot _,
    by rw [hval_uStar]; exact EReal.coe_ne_top _, fun eps heps ↦ ?_⟩
  rw [hval_uStar, EReal.toReal_coe]
  generalize hrStar_eq : ‖grad2D n m uStar‖ = rStar at hgrad_pos hkkt ⊢
  generalize haStar_eq : EuclideanSpace.l1Norm (grad2D n m uStar) = aStar at hkkt hg1 ⊢
  have haStar_nn : 0 ≤ aStar := haStar_eq ▸ EuclideanSpace.l1Norm_nonneg _
  generalize hG_eq : ‖grad2DCLM n m‖ = G
  have hG : 0 ≤ G := hG_eq ▸ norm_nonneg _
  let L1c : ℝ := Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * G
  have hL1c : 0 ≤ L1c := by positivity
  let C2 : ℝ := aStar * (24 * G ^ 2 / rStar ^ 3) + 2 * L1c * G / rStar ^ 2
  have hC2 : 0 ≤ C2 := by positivity
  let δ : ℝ := min (rStar / (2 * (G + 1))) (eps / (C2 + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds uStar hδ] with y hy
  by_cases hy_mem : y ∈ boxSet α β
  · rw [constrainedL1L2Obj_of_mem A d lam α β hy_mem, EReal.coe_le_coe_iff]
    change l1L2Obj A d lam uStar + 0 - eps * ‖y - uStar‖ ≤ _
    rw [add_zero]
    have hdist : ‖y - uStar‖ < δ := by simpa [dist_eq_norm] using hy
    have hdist1 : ‖y - uStar‖ ≤ rStar / (2 * (G + 1)) :=
      le_trans hdist.le (min_le_left _ _)
    have hdist2 : ‖y - uStar‖ ≤ eps / (C2 + 1) :=
      le_trans hdist.le (min_le_right _ _)
    have hgrad_diff_norm : ‖grad2D n m (y - uStar)‖ ≤ G * ‖y - uStar‖ :=
      hG_eq ▸ (grad2DCLM n m).le_opNorm (y - uStar)
    have hr_diff : |‖grad2D n m y‖ - rStar| ≤ G * ‖y - uStar‖ := by
      rw [← hrStar_eq]
      exact (abs_norm_sub_norm_le _ _).trans (by rwa [← map_sub])
    have hG_half : G * ‖y - uStar‖ ≤ rStar / 2 := by
      calc G * ‖y - uStar‖ ≤ (G + 1) * (rStar / (2 * (G + 1))) := by gcongr; linarith
        _ = rStar / 2 := by field_simp [(by positivity : G + 1 ≠ 0)]
    have hr_half : rStar / 2 ≤ ‖grad2D n m y‖ := by
      have := (abs_sub_le_iff.mp hr_diff).2; linarith
    have hr_ub : ‖grad2D n m y‖ ≤ 2 * rStar := by
      have := (abs_sub_le_iff.mp hr_diff).1; linarith
    have hA_quad : (lam / 2) * ‖A y - d‖ ^ 2 - (lam / 2) * ‖A uStar - d‖ ^ 2 =
        lam * ⟪A.adjoint (A uStar - d), y - uStar⟫_ℝ + (lam / 2) * ‖A (y - uStar)‖ ^ 2 := by
      have hs : A y - d = (A uStar - d) + A (y - uStar) := by rw [map_sub]; abel
      rw [hs, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]; ring
    have hA_nn : 0 ≤ (lam / 2) * ‖A (y - uStar)‖ ^ 2 := by positivity
    have hay_diff : |EuclideanSpace.l1Norm (grad2D n m y) - aStar| ≤ L1c * ‖y - uStar‖ := by
      have h1 : EuclideanSpace.l1Norm (grad2D n m y) - aStar ≤
          EuclideanSpace.l1Norm (grad2D n m (y - uStar)) := by
        have hs : grad2D n m y = grad2D n m uStar + grad2D n m (y - uStar) := by
          rw [map_sub]; abel
        have htri := EuclideanSpace.l1Norm_add_le (grad2D n m uStar) (grad2D n m (y - uStar))
        rw [← hs, haStar_eq] at htri; linarith
      have h2 : aStar - EuclideanSpace.l1Norm (grad2D n m y) ≤
          EuclideanSpace.l1Norm (grad2D n m (y - uStar)) := by
        have hs : grad2D n m uStar = grad2D n m y + grad2D n m (uStar - y) := by
          rw [map_sub]; abel
        have htri := EuclideanSpace.l1Norm_add_le (grad2D n m y) (grad2D n m (uStar - y))
        rw [← hs, haStar_eq] at htri
        have hneg : EuclideanSpace.l1Norm (grad2D n m (uStar - y)) =
            EuclideanSpace.l1Norm (grad2D n m (y - uStar)) := by
          have : grad2D n m (uStar - y) = -grad2D n m (y - uStar) := by
            rw [map_sub, map_sub, neg_sub]
          rw [this, EuclideanSpace.l1Norm_neg]
        linarith
      exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans
        (by dsimp only [L1c]; rw [← hG_eq]; exact l1Norm_grad2D_le_const n m (y - uStar))
    have hry_pos : 0 < ‖grad2D n m y‖ := lt_of_lt_of_le (half_pos hgrad_pos) hr_half
    have hinv_diff : |1 / ‖grad2D n m y‖ - 1 / rStar| ≤ (2 * G / rStar ^ 2) * ‖y - uStar‖ := by
      have hsub_eq : 1 / ‖grad2D n m y‖ - 1 / rStar =
          (rStar - ‖grad2D n m y‖) / (‖grad2D n m y‖ * rStar) := by
        field_simp [hry_pos.ne', hgrad_pos.ne']
      rw [hsub_eq, abs_div, abs_of_pos (mul_pos hry_pos hgrad_pos)]
      have hden : rStar ^ 2 / 2 ≤ ‖grad2D n m y‖ * rStar := by nlinarith
      calc |rStar - ‖grad2D n m y‖| / (‖grad2D n m y‖ * rStar)
          ≤ (G * ‖y - uStar‖) / (rStar ^ 2 / 2) :=
            div_le_div₀ (by positivity) (by rwa [abs_sub_comm]) (by positivity) hden
        _ = (2 * G / rStar ^ 2) * ‖y - uStar‖ := by ring
    have hip_le : |⟪grad2D n m uStar, grad2D n m (y - uStar)⟫_ℝ| ≤ rStar * (G * ‖y - uStar‖) := by
      rw [← hrStar_eq]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hgrad_diff_norm (norm_nonneg _))
    have hry_sq : ‖grad2D n m y‖ ^ 2 = rStar ^ 2 +
        2 * ⟪grad2D n m uStar, grad2D n m (y - uStar)⟫_ℝ + ‖grad2D n m (y - uStar)‖ ^ 2 := by
      have hs : grad2D n m y = grad2D n m uStar + grad2D n m (y - uStar) := by rw [map_sub]; abel
      rw [hs, norm_add_sq_real, hrStar_eq]
    have hrem := l1l2_taylor_rem_bound hgrad_pos haStar_nn hG hL1c (norm_nonneg _) (norm_nonneg _)
      hr_half hr_ub hay_diff hinv_diff hgrad_diff_norm hip_le hry_sq
    have hg1_div : (1 / rStar) * ⟪g1, y - uStar⟫_ℝ ≤
        (EuclideanSpace.l1Norm (grad2D n m y) - aStar) / rStar := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hg1 y) hgrad_pos.le
    have hkkt_inner : ⟪lam • A.adjoint (A uStar - d) +
        (1 / rStar) • g1 -
        (aStar / rStar ^ 3) • grad2DAdj n m (grad2D n m uStar) + g3, y - uStar⟫_ℝ = 0 := by
      rw [hkkt, inner_zero_left]
    simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial,
      inner_grad2DAdj_left] at hkkt_inner
    have hg3_le := hg3 y hy_mem
    have heps_quad : -eps * ‖y - uStar‖ ≤ -C2 * ‖y - uStar‖ ^ 2 := by
      have hmul : C2 * ‖y - uStar‖ ≤ eps := by
        calc C2 * ‖y - uStar‖ ≤ (C2 + 1) * (eps / (C2 + 1)) := by gcongr; linarith
          _ = eps := by field_simp [(by positivity : C2 + 1 ≠ 0)]
      nlinarith [norm_nonneg (y - uStar)]
    rw [l1L2Obj_def, l1L2Obj_def, l1L2Reg_def, l1L2Reg_def, hrStar_eq, haStar_eq]
    dsimp only [C2] at heps_quad
    linarith [hA_quad, hA_nn, hrem, hg1_div, hkkt_inner, hg3_le, heps_quad]
  · rw [constrainedL1L2Obj_of_notMem A d lam α β hy_mem]
    exact le_top

end SubdiffRemainder

/-! ### 2. Theorem 2.1: Global Subsequential Convergence of Algorithm 1 -/

section MainConvergenceTheorem

/-- **Global Subsequential Convergence of Box-Constrained $L_1/L_2$ ADMM**:
given a linear forward operator $A : \mathbb{R}^{n \times m} \to F$ with
$\mathrm{Null}(\nabla) \cap \mathrm{Null}(A) = \{0\}$, parameters $\lambda > 0$ and
$\alpha \le \beta$, and a uniform positive lower bound $c > 0$ on $\{\|\mathbf{h}^{(k)}\|_2\}$,
there exists a penalty threshold $\rho_{2,0} > 0$ such that for every $\rho_2 \ge \rho_{2,0}$ and
every outer ADMM sequence $\{(u^{(k)}, \mathbf{h}^{(k)}, \mathbf{b}_2^{(k)})\}$ satisfying
`IsBoxL1L2OuterSeq`, there exist a strictly increasing extraction
$\varphi : \mathbb{N} \to \mathbb{N}$ and a limit $u^* \in [\alpha, \beta]^{nm}$ with
$\|\nabla u^*\|_2 \ge c > 0$ such that:
1. $u^{(\varphi(k))} \to u^*$ as $k \to \infty$,
2. $\mathbf{h}^{(\varphi(k))} \to \nabla u^*$ as $k \to \infty$,
3. $0 \in \partial \Phi(u^*)$
   (`VariationalAnalysis.limitingSubdiff (constrainedL1L2Obj A d lam α β) u*`).
-/
theorem convergence_boxL1L2Admm {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {α β lam c : ℝ}
    (hαβ : α ≤ β) (hlam : 0 < lam) (hc : 0 < c)
    (hker : LinearMap.ker A.toLinearMap ⊓ LinearMap.ker (grad2DCLM n m).toLinearMap = ⊥) :
    ∃ rho2_0 : ℝ, 0 < rho2_0 ∧ ∀ {rho2 : ℝ}, rho2_0 ≤ rho2 →
      ∀ {u : ℕ → EuclideanSpace ℝ (Fin n × Fin m)}
        {h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)},
        IsBoxL1L2OuterSeq A d α β lam rho2 u h b2 →
        (∀ k, c ≤ ‖h k‖) →
        ∃ (φ : ℕ → ℕ) (uStar : EuclideanSpace ℝ (Fin n × Fin m)),
          StrictMono φ ∧
          uStar ∈ boxSet α β ∧
          c ≤ ‖grad2D n m uStar‖ ∧
          Tendsto (u ∘ φ) atTop (𝓝 uStar) ∧
          Tendsto (h ∘ φ) atTop (𝓝 (grad2D n m uStar)) ∧
          (0 : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff (constrainedL1L2Obj A d lam α β) uStar := by
  have hbox_ne : (boxSet (ι := Fin n × Fin m) α β).Nonempty := by
    rcases isEmpty_or_nonempty (Fin n × Fin m) with hemp | hne
    · exact ⟨0, fun p ↦ (hemp.false p).elim⟩
    · exact nonempty_boxSet_iff.mpr hαβ
  obtain ⟨mu1, hmu1, hcoerc⟩ := exists_coercivity_const_of_ker_inf_eq_bot A hlam hker
  set Lu := Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2
  set Lh := 4 * boxGradL1Bound n m α β / c ^ 3
  set rho2_0 : ℝ :=
    max 1 (max (8 * Lu ^ 2 / mu1) (4 * (boxGradL1Bound n m α β / c ^ 3) + 4 * Lh + 2))
  refine ⟨rho2_0, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {rho2} hrho2 {u h b2} hseq hh_lb ↦ ?_⟩
  have hrho2_1 : 1 ≤ rho2 := le_trans (le_max_left _ _) hrho2
  have hrho2_pos : 0 < rho2 := lt_of_lt_of_le zero_lt_one hrho2_1
  have hrho2_u : 8 * Lu ^ 2 / mu1 ≤ rho2 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrho2
  have hrho2_h : 4 * (boxGradL1Bound n m α β / c ^ 3) +
      4 * (4 * boxGradL1Bound n m α β / c ^ 3) + 2 ≤ rho2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrho2
  obtain ⟨hu_step0, _, hres0⟩ :=
    auglag_sufficient_descent_and_tendsto A d α β hlam.le hmu1 hc hcoerc hrho2_1 hrho2_u hrho2_h
      hseq hh_lb
  have hex_mult : ∀ k : ℕ, ∃ g1 g3 : EuclideanSpace ℝ (Fin n × Fin m),
      lam • A.adjoint (A (u (k + 1)) - d) +
          rho2 • grad2DAdj n m (grad2D n m (u (k + 1)) - h k + b2 k) + g1 + g3 = 0 ∧
        (∀ w : EuclideanSpace ℝ (Fin n × Fin m),
          ⟪g1, w - u (k + 1)⟫_ℝ ≤
            (EuclideanSpace.l1Norm (grad2D n m w) -
              EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))) / ‖h k‖) ∧
        (∀ w ∈ boxSet α β, ⟪g3, w - u (k + 1)⟫_ℝ ≤ 0) :=
    fun k ↦ (hseq.u_opt k).2
  choose g1 g3 hkkt_seq hg1_seq hg3_seq using hex_mult
  set Mg1 : ℝ := Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c
  have hg1_bound : ∀ k : ℕ, ‖g1 k‖ ≤ Mg1 := by
    intro k
    have htest := hg1_seq k (u (k + 1) + g1 k)
    have hsub : u (k + 1) + g1 k - u (k + 1) = g1 k := add_sub_cancel_left _ _
    rw [hsub, real_inner_self_eq_norm_sq] at htest
    have hl1_diff : EuclideanSpace.l1Norm (grad2D n m (u (k + 1) + g1 k)) -
        EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) ≤
        Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖g1 k‖ := by
      rw [map_add]
      have htri := EuclideanSpace.l1Norm_add_le (grad2D n m (u (k + 1))) (grad2D n m (g1 k))
      linarith [l1Norm_grad2D_le_const n m (g1 k)]
    have hhk_lb : c ≤ ‖h k‖ := hh_lb k
    have hdiv : (EuclideanSpace.l1Norm (grad2D n m (u (k + 1) + g1 k)) -
        EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))) / ‖h k‖ ≤ Mg1 * ‖g1 k‖ := by
      by_cases hnum : 0 ≤ EuclideanSpace.l1Norm (grad2D n m (u (k + 1) + g1 k)) -
          EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))
      · calc (EuclideanSpace.l1Norm (grad2D n m (u (k + 1) + g1 k)) -
              EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))) / ‖h k‖
            ≤ (EuclideanSpace.l1Norm (grad2D n m (u (k + 1) + g1 k)) -
                EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))) / c :=
              div_le_div_of_nonneg_left hnum hc hhk_lb
          _ ≤ (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖g1 k‖) / c :=
              div_le_div_of_nonneg_right hl1_diff hc.le
          _ = Mg1 * ‖g1 k‖ := by dsimp only [Mg1]; ring
      · push Not at hnum
        have hneg : (EuclideanSpace.l1Norm (grad2D n m (u (k + 1) + g1 k)) -
            EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))) / ‖h k‖ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum.le (norm_nonneg _)
        have hnn : 0 ≤ Mg1 * ‖g1 k‖ := by dsimp only [Mg1]; positivity
        linarith
    by_cases hg0 : g1 k = 0
    · rw [hg0, norm_zero]; dsimp only [Mg1]; positivity
    · have hpos : 0 < ‖g1 k‖ := norm_pos_iff.mpr hg0
      have hsq : ‖g1 k‖ * ‖g1 k‖ ≤ Mg1 * ‖g1 k‖ := by
        calc ‖g1 k‖ * ‖g1 k‖ = ‖g1 k‖ ^ 2 := (sq ‖g1 k‖).symm
          _ ≤ Mg1 * ‖g1 k‖ := htest.trans hdiv
      exact le_of_mul_le_mul_right hsq hpos
  set Mu : ℝ := Real.sqrt (Fintype.card (Fin n × Fin m)) * max |α| |β|
  have hu_norm_le : ∀ k : ℕ, ‖u (k + 1)‖ ≤ Mu :=
    fun k ↦ norm_le_of_mem_boxSet (hseq.u_opt k).1
  have hb2_norm_le : ∀ k : ℕ, ‖rho2 • b2 (k + 1)‖ ≤ boxGradL1Bound n m α β / c ^ 2 := by
    intro k
    have haCur_nn : 0 ≤ EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) :=
      EuclideanSpace.l1Norm_nonneg _
    have haCur_le : EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) ≤ boxGradL1Bound n m α β :=
      l1Norm_grad2D_le_boxGradL1Bound (hseq.u_opt k).1
    have hhk_lb : c ≤ ‖h (k + 1)‖ := hh_lb (k + 1)
    have hhk_pos : 0 < ‖h (k + 1)‖ := lt_of_lt_of_le hc hhk_lb
    have hb2_cur : rho2 • b2 (k + 1) =
        -((EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) / ‖h (k + 1)‖ ^ 3) • h (k + 1)) := by
      rw [hseq.b2_upd k, add_comm (b2 k)]
      exact rho2_smul_b2_eq_of_isAlg1HUpdate haCur_nn hrho2_pos (hseq.h_upd k)
    rw [hb2_cur, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcancel : EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) / ‖h (k + 1)‖ ^ 3 * ‖h (k + 1)‖ =
        EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) / ‖h (k + 1)‖ ^ 2 := by
      field_simp [hhk_pos.ne']
    rw [hcancel]
    have hsq : c ^ 2 ≤ ‖h (k + 1)‖ ^ 2 := by nlinarith
    calc EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) / ‖h (k + 1)‖ ^ 2
        ≤ EuclideanSpace.l1Norm (grad2D n m (u (k + 1))) / c ^ 2 :=
          div_le_div_of_nonneg_left haCur_nn (sq_pos_of_pos hc) hsq
      _ ≤ boxGradL1Bound n m α β / c ^ 2 :=
          div_le_div_of_nonneg_right haCur_le (sq_nonneg c)
  set Mg3 : ℝ := lam * ‖A.adjoint‖ * (‖A‖ * Mu + ‖d‖) +
    ‖(grad2DCLM n m).adjoint‖ *
      (rho2 * (‖grad2DCLM n m‖ * (2 * Mu)) + 3 * (boxGradL1Bound n m α β / c ^ 2)) + Mg1
  have hg3_bound : ∀ k : ℕ, ‖g3 (k + 2)‖ ≤ Mg3 := by
    intro k
    have hg3_eq : g3 (k + 2) = -(lam • A.adjoint (A (u (k + 3)) - d) +
        rho2 • grad2DAdj n m (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2)) + g1 (k + 2)) :=
      eq_neg_of_add_eq_zero_right (hkkt_seq (k + 2))
    have hA_term : ‖lam • A.adjoint (A (u (k + 3)) - d)‖ ≤
        lam * ‖A.adjoint‖ * (‖A‖ * Mu + ‖d‖) := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have h1 : ‖A.adjoint (A (u (k + 3)) - d)‖ ≤ ‖A.adjoint‖ * ‖A (u (k + 3)) - d‖ :=
        A.adjoint.le_opNorm _
      have h2 : ‖A (u (k + 3)) - d‖ ≤ ‖A‖ * Mu + ‖d‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hu_norm_le (k + 2)) (norm_nonneg _))) _)
      calc lam * ‖A.adjoint (A (u (k + 3)) - d)‖
          ≤ lam * (‖A.adjoint‖ * (‖A‖ * Mu + ‖d‖)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
              hlam.le
        _ = lam * ‖A.adjoint‖ * (‖A‖ * Mu + ‖d‖) := by ring
    have hres_smul : rho2 • (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2)) =
        rho2 • grad2D n m (u (k + 3) - u (k + 2)) +
          (rho2 • b2 (k + 2) - rho2 • b2 (k + 1)) + rho2 • b2 (k + 2) := by
      have hb_eq : grad2D n m (u (k + 2)) - h (k + 2) = b2 (k + 2) - b2 (k + 1) := by
        rw [hseq.b2_upd (k + 1)]; abel
      have hvec : grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2) =
          grad2D n m (u (k + 3) - u (k + 2)) + (grad2D n m (u (k + 2)) - h (k + 2)) +
            b2 (k + 2) := by
        rw [map_sub]; abel
      rw [hvec, hb_eq, smul_add, smul_add, smul_sub]
    have hres_bound : ‖rho2 • (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2))‖ ≤
        rho2 * (‖grad2DCLM n m‖ * (2 * Mu)) + 3 * (boxGradL1Bound n m α β / c ^ 2) := by
      rw [hres_smul]
      have h1 : ‖rho2 • grad2D n m (u (k + 3) - u (k + 2))‖ ≤
          rho2 * (‖grad2DCLM n m‖ * (2 * Mu)) := by
        rw [norm_smul, Real.norm_of_nonneg hrho2_pos.le]
        have hu2 : ‖u (k + 3) - u (k + 2)‖ ≤ 2 * Mu :=
          (norm_sub_le _ _).trans (by linarith [hu_norm_le (k + 2), hu_norm_le (k + 1)])
        exact mul_le_mul_of_nonneg_left ((grad2DCLM n m).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left hu2 (norm_nonneg _))) hrho2_pos.le
      have h2 : ‖rho2 • b2 (k + 2) - rho2 • b2 (k + 1)‖ ≤
          2 * (boxGradL1Bound n m α β / c ^ 2) :=
        (norm_sub_le _ _).trans (by linarith [hb2_norm_le (k + 1), hb2_norm_le k])
      have h3 : ‖rho2 • b2 (k + 2)‖ ≤ boxGradL1Bound n m α β / c ^ 2 := hb2_norm_le (k + 1)
      have htri := norm_add_le
        (rho2 • grad2D n m (u (k + 3) - u (k + 2)) + (rho2 • b2 (k + 2) - rho2 • b2 (k + 1)))
        (rho2 • b2 (k + 2))
      have htri2 := norm_add_le
        (rho2 • grad2D n m (u (k + 3) - u (k + 2)))
        (rho2 • b2 (k + 2) - rho2 • b2 (k + 1))
      linarith
    have hg_adj_term : ‖rho2 • grad2DAdj n m (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2))‖ ≤
        ‖(grad2DCLM n m).adjoint‖ *
          (rho2 * (‖grad2DCLM n m‖ * (2 * Mu)) + 3 * (boxGradL1Bound n m α β / c ^ 2)) := by
      have hsm : rho2 • grad2DAdj n m (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2)) =
          (grad2DCLM n m).adjoint (rho2 • (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2))) := by
        rw [grad2DAdj_eq_adjoint, map_smul]
      rw [hsm]
      exact ((grad2DCLM n m).adjoint.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hres_bound (norm_nonneg _))
    rw [hg3_eq, norm_neg]
    have htri := norm_add_le
      (lam • A.adjoint (A (u (k + 3)) - d) +
        rho2 • grad2DAdj n m (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2)))
      (g1 (k + 2))
    have htri2 := norm_add_le
      (lam • A.adjoint (A (u (k + 3)) - d))
      (rho2 • grad2DAdj n m (grad2D n m (u (k + 3)) - h (k + 2) + b2 (k + 2)))
    have hg1_k2 := hg1_bound (k + 2)
    dsimp only [Mg3]; linarith
  obtain ⟨uStar, huStar_mem, φ₁, hφ₁_mono, huStar_tend⟩ :=
    (isCompact_boxSet α β).tendsto_subseq (fun k ↦ (hseq.u_opt (k + 2)).1)
  have hMg1_nn : 0 ≤ Mg1 := by dsimp only [Mg1]; positivity
  obtain ⟨g1Raw, _, φ₂, hφ₂_mono, hg1_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n × Fin m)) Mg1).tendsto_subseq
      (fun k ↦ by simpa using hg1_bound (φ₁ k + 2))
  have hMg3_nn : 0 ≤ Mg3 := by
    have := boxGradL1Bound_nonneg n m α β; dsimp only [Mg3]; positivity
  obtain ⟨g3Star, _, φ₃, hφ₃_mono, hg3_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n × Fin m)) Mg3).tendsto_subseq
      (fun k ↦ by simpa using hg3_bound (φ₁ (φ₂ k)))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k)) + 2
  have hψ_mono : StrictMono ψ :=
    fun a b hab ↦ Nat.add_lt_add_right (hφ₁_mono (hφ₂_mono (hφ₃_mono hab))) 2
  let φ : ℕ → ℕ := fun k ↦ ψ k + 1
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1
  have hu_φ : Tendsto (u ∘ φ) atTop (𝓝 uStar) := by
    have hsub : (u ∘ φ) = (fun k ↦ u (φ₁ k + 3)) ∘ (φ₂ ∘ φ₃) := by
      ext k; rfl
    rw [hsub]
    exact huStar_tend.comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hg1_ψ : Tendsto (fun k ↦ g1 (ψ k)) atTop (𝓝 g1Raw) := by
    have hsub : (fun k ↦ g1 (ψ k)) = (fun k ↦ g1 (φ₁ (φ₂ k) + 2)) ∘ φ₃ := by
      ext k; rfl
    rw [hsub]
    exact hg1_tend.comp hφ₃_mono.tendsto_atTop
  have hg3_ψ : Tendsto (fun k ↦ g3 (ψ k)) atTop (𝓝 g3Star) := hg3_tend
  have hgrad_u_φ : Tendsto (fun k ↦ grad2D n m (u (φ k))) atTop (𝓝 (grad2D n m uStar)) :=
    (grad2DCLM n m).continuous.continuousAt.tendsto.comp hu_φ
  have hh_φ : Tendsto (h ∘ φ) atTop (𝓝 (grad2D n m uStar)) := by
    have hres_φ : Tendsto (fun k ↦ grad2D n m (u (φ k)) - h (φ k)) atTop (𝓝 0) :=
      hres0.comp hψ_mono.tendsto_atTop
    have heq : (h ∘ φ) = fun k ↦ grad2D n m (u (φ k)) - (grad2D n m (u (φ k)) - h (φ k)) := by
      ext k; simp
    rw [heq]
    simpa using hgrad_u_φ.sub hres_φ
  have hgrad_lb : c ≤ ‖grad2D n m uStar‖ :=
    ge_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hh_φ) (fun k ↦ hh_lb (φ k))
  have hgrad_pos : 0 < ‖grad2D n m uStar‖ := lt_of_lt_of_le hc hgrad_lb
  have hu_ψ : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 uStar) := by
    have hstep_ψ : Tendsto (fun k ↦ u (φ k) - u (ψ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hu_step0.comp hψ_mono.tendsto_atTop
    have heq : (fun k ↦ u (ψ k)) = fun k ↦ u (φ k) - (u (φ k) - u (ψ k)) := by
      ext k; simp
    rw [heq]
    simpa using hu_φ.sub hstep_ψ
  have hh_ψ : Tendsto (fun k ↦ h (ψ k)) atTop (𝓝 (grad2D n m uStar)) := by
    have hres_ψ : Tendsto (fun k ↦ grad2D n m (u (ψ k)) - h (ψ k)) atTop (𝓝 0) := by
      have hψ_tend : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
      have hshift : Tendsto (fun idx ↦ grad2D n m (u idx) - h idx) atTop (𝓝 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]; exact hres0
      exact hshift.comp hψ_tend
    have hgrad_u_ψ : Tendsto (fun k ↦ grad2D n m (u (ψ k))) atTop (𝓝 (grad2D n m uStar)) :=
      (grad2DCLM n m).continuous.continuousAt.tendsto.comp hu_ψ
    have heq : (fun k ↦ h (ψ k)) =
        fun k ↦ grad2D n m (u (ψ k)) - (grad2D n m (u (ψ k)) - h (ψ k)) := by
      ext k; simp
    rw [heq]
    simpa using hgrad_u_ψ.sub hres_ψ
  have hb2_ψ : Tendsto (fun k ↦ rho2 • b2 (ψ k)) atTop
      (𝓝 (-((EuclideanSpace.l1Norm (grad2D n m uStar) / ‖grad2D n m uStar‖ ^ 3) •
        grad2D n m uStar))) := by
    have heq : (fun k ↦ rho2 • b2 (ψ k)) = fun k ↦
        -((EuclideanSpace.l1Norm (grad2D n m (u (ψ k))) / ‖h (ψ k)‖ ^ 3) • h (ψ k)) := by
      funext k
      have hψ_eq : ψ k = (φ₁ (φ₂ (φ₃ k)) + 1) + 1 := rfl
      rw [hψ_eq, hseq.b2_upd, add_comm (b2 _)]
      exact rho2_smul_b2_eq_of_isAlg1HUpdate
        (EuclideanSpace.l1Norm_nonneg _) hrho2_pos (hseq.h_upd _)
    rw [heq]
    have hl1_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ↦
        EuclideanSpace.l1Norm z) := by
      simp_rw [EuclideanSpace.l1Norm_def]; fun_prop
    have hl1_tend : Tendsto (fun k ↦ EuclideanSpace.l1Norm (grad2D n m (u (ψ k)))) atTop
        (𝓝 (EuclideanSpace.l1Norm (grad2D n m uStar))) :=
      (hl1_cont.continuousAt.tendsto.comp
        ((grad2DCLM n m).continuous.continuousAt.tendsto.comp hu_ψ))
    have hnorm3_tend : Tendsto (fun k ↦ ‖h (ψ k)‖ ^ 3) atTop (𝓝 (‖grad2D n m uStar‖ ^ 3)) :=
      ((continuous_norm.pow 3).continuousAt.tendsto.comp hh_ψ)
    have hquot : Tendsto (fun k ↦ EuclideanSpace.l1Norm (grad2D n m (u (ψ k))) / ‖h (ψ k)‖ ^ 3)
        atTop (𝓝 (EuclideanSpace.l1Norm (grad2D n m uStar) / ‖grad2D n m uStar‖ ^ 3)) :=
      hl1_tend.div hnorm3_tend (pow_ne_zero 3 hgrad_pos.ne')
    exact (hquot.smul hh_ψ).neg
  have hkkt_lim : lam • A.adjoint (A uStar - d) +
      (1 / ‖grad2D n m uStar‖) • (‖grad2D n m uStar‖ • g1Raw) -
      (EuclideanSpace.l1Norm (grad2D n m uStar) / ‖grad2D n m uStar‖ ^ 3) •
        grad2DAdj n m (grad2D n m uStar) + g3Star = 0 := by
    have hseq_kkt : Tendsto (fun k ↦
        lam • A.adjoint (A (u (φ k)) - d) +
          (grad2DCLM n m).adjoint (rho2 • (grad2D n m (u (φ k)) - h (ψ k)) + rho2 • b2 (ψ k)) +
          g1 (ψ k) + g3 (ψ k)) atTop
        (𝓝 (lam • A.adjoint (A uStar - d) +
          (grad2DCLM n m).adjoint (rho2 • (grad2D n m uStar - grad2D n m uStar) +
            (-((EuclideanSpace.l1Norm (grad2D n m uStar) / ‖grad2D n m uStar‖ ^ 3) •
              grad2D n m uStar))) +
          g1Raw + g3Star)) := by
      have hA_t : Tendsto (fun k ↦ lam • A.adjoint (A (u (φ k)) - d)) atTop
          (𝓝 (lam • A.adjoint (A uStar - d))) := by
        have hc : Continuous (fun v : EuclideanSpace ℝ (Fin n × Fin m) ↦
            lam • A.adjoint (A v - d)) := by fun_prop
        exact hc.continuousAt.tendsto.comp hu_φ
      have hdiff_t : Tendsto (fun k ↦ rho2 • (grad2D n m (u (φ k)) - h (ψ k))) atTop
          (𝓝 (rho2 • (grad2D n m uStar - grad2D n m uStar))) :=
        tendsto_const_nhds.smul (hgrad_u_φ.sub hh_ψ)
      have hadj_t : Tendsto (fun k ↦
          (grad2DCLM n m).adjoint (rho2 • (grad2D n m (u (φ k)) - h (ψ k)) + rho2 • b2 (ψ k)))
          atTop
          (𝓝 ((grad2DCLM n m).adjoint (rho2 • (grad2D n m uStar - grad2D n m uStar) +
            (-((EuclideanSpace.l1Norm (grad2D n m uStar) / ‖grad2D n m uStar‖ ^ 3) •
              grad2D n m uStar))))) :=
        (grad2DCLM n m).adjoint.continuous.continuousAt.tendsto.comp (hdiff_t.add hb2_ψ)
      exact ((hA_t.add hadj_t).add hg1_ψ).add hg3_ψ
    have hzero_seq : (fun k ↦
        lam • A.adjoint (A (u (φ k)) - d) +
          (grad2DCLM n m).adjoint (rho2 • (grad2D n m (u (φ k)) - h (ψ k)) + rho2 • b2 (ψ k)) +
          g1 (ψ k) + g3 (ψ k)) = fun _ ↦ 0 := by
      funext k
      have hφ_k : φ k = ψ k + 1 := rfl
      have hmap : (grad2DCLM n m).adjoint
          (rho2 • (grad2D n m (u (φ k)) - h (ψ k)) + rho2 • b2 (ψ k)) =
          rho2 • grad2DAdj n m (grad2D n m (u (ψ k + 1)) - h (ψ k) + b2 (ψ k)) := by
        rw [hφ_k, ← smul_add, map_smul, grad2DAdj_eq_adjoint]
      rw [hφ_k, hmap]
      exact hkkt_seq (ψ k)
    rw [hzero_seq] at hseq_kkt
    have hlim0 := tendsto_nhds_unique hseq_kkt tendsto_const_nhds
    simp only [sub_self, smul_zero, zero_add, map_neg, map_smul, ← grad2DAdj_eq_adjoint] at hlim0
    have hcancel_g1 : (1 / ‖grad2D n m uStar‖) • (‖grad2D n m uStar‖ • g1Raw) = g1Raw := by
      rw [smul_smul, one_div_mul_cancel hgrad_pos.ne', one_smul]
    rw [hcancel_g1, ← hlim0]
    abel
  have hg1_lim : ∀ w : EuclideanSpace ℝ (Fin n × Fin m),
      ⟪‖grad2D n m uStar‖ • g1Raw, w - uStar⟫_ℝ ≤
        EuclideanSpace.l1Norm (grad2D n m w) - EuclideanSpace.l1Norm (grad2D n m uStar) := by
    intro w
    have hlim_lhs : Tendsto (fun k ↦ ⟪g1 (ψ k), w - u (φ k)⟫_ℝ) atTop
        (𝓝 ⟪g1Raw, w - uStar⟫_ℝ) :=
      hg1_ψ.inner (tendsto_const_nhds.sub hu_φ)
    have hl1_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ↦
        EuclideanSpace.l1Norm z) := by
      simp_rw [EuclideanSpace.l1Norm_def]; fun_prop
    have hl1_u : Tendsto (fun k ↦ EuclideanSpace.l1Norm (grad2D n m (u (φ k)))) atTop
        (𝓝 (EuclideanSpace.l1Norm (grad2D n m uStar))) :=
      hl1_cont.continuousAt.tendsto.comp
        ((grad2DCLM n m).continuous.continuousAt.tendsto.comp hu_φ)
    have hnorm_h : Tendsto (fun k ↦ ‖h (ψ k)‖) atTop (𝓝 ‖grad2D n m uStar‖) :=
      continuous_norm.continuousAt.tendsto.comp hh_ψ
    have hlim_rhs : Tendsto (fun k ↦
        (EuclideanSpace.l1Norm (grad2D n m w) - EuclideanSpace.l1Norm (grad2D n m (u (φ k)))) /
          ‖h (ψ k)‖) atTop
        (𝓝 ((EuclideanSpace.l1Norm (grad2D n m w) -
          EuclideanSpace.l1Norm (grad2D n m uStar)) / ‖grad2D n m uStar‖)) :=
      (tendsto_const_nhds.sub hl1_u).div hnorm_h hgrad_pos.ne'
    have hle_lim : ⟪g1Raw, w - uStar⟫_ℝ ≤
        (EuclideanSpace.l1Norm (grad2D n m w) - EuclideanSpace.l1Norm (grad2D n m uStar)) /
          ‖grad2D n m uStar‖ :=
      le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs (fun k ↦ hg1_seq (ψ k) w)
    rw [inner_smul_left, conj_trivial]
    have hmul := mul_le_mul_of_nonneg_left hle_lim hgrad_pos.le
    rwa [mul_div_cancel₀ _ hgrad_pos.ne'] at hmul
  have hg3_lim : ∀ w ∈ boxSet α β, ⟪g3Star, w - uStar⟫_ℝ ≤ 0 := by
    have hcone : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin m))) g3Star ∈
        VariationalAnalysis.frechetNormalCone (boxSet α β) uStar :=
      tendsto_boxSet_normal_of_tendsto hu_φ hg3_ψ
        (fun k ↦ innerSL_mem_frechetNormalCone_boxSet_iff.mpr
          ⟨(hseq.u_opt (ψ k)).1, hg3_seq (ψ k)⟩)
    exact (innerSL_mem_frechetNormalCone_boxSet_iff.mp hcone).2
  have hfrechet := frechetSubdiff_constrainedL1L2Obj_of_kkt A d hlam.le huStar_mem hgrad_pos
    hkkt_lim hg1_lim hg3_lim
  exact ⟨φ, uStar, hφ_mono, huStar_mem, hgrad_lb, hu_φ, hh_φ,
    VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hfrechet⟩

/-- Specialization of global subsequential ADMM convergence to the parallel-beam onion-layer
Abel operator `(Matrix.toEuclideanLin (parallelOnionMatrix detX detY radGrid yGrid))`
under staggered grids: because $\mathrm{Null}(A) = \{0\}$ (`ker_parallelOnionMatrix_eq_bot`),
the kernel condition $\mathrm{Null}(\nabla) \cap \mathrm{Null}(A) = \{0\}$ holds automatically
for every boundary condition on $\nabla$. -/
theorem convergence_boxL1L2Admm_parallelOnion {n m : ℕ}
    {detX : Fin n → ℝ} {detY : Fin m → ℝ}
    {radGrid : Fin (n + 1) → ℝ} {yGrid : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ radGrid 0) (hrad : StrictMono radGrid) (hy : StrictMono yGrid)
    (hx : ∀ i, detX i ∈ Ico (radGrid i.castSucc) (radGrid i.succ))
    (hdetY : ∀ j, detY j ∈ Ico (yGrid j.castSucc) (yGrid j.succ))
    (d : EuclideanSpace ℝ (Fin n × Fin m)) {α β lam c : ℝ}
    (hαβ : α ≤ β) (hlam : 0 < lam) (hc : 0 < c) :
    ∃ rho2_0 : ℝ, 0 < rho2_0 ∧ ∀ {rho2 : ℝ}, rho2_0 ≤ rho2 →
      ∀ {u : ℕ → EuclideanSpace ℝ (Fin n × Fin m)}
        {h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)},
        IsBoxL1L2OuterSeq
          (Matrix.toEuclideanLin
            (parallelOnionMatrix detX detY radGrid yGrid)).toContinuousLinearMap
          d α β lam rho2 u h b2 →
        (∀ k, c ≤ ‖h k‖) →
        ∃ (φ : ℕ → ℕ) (uStar : EuclideanSpace ℝ (Fin n × Fin m)),
          StrictMono φ ∧
          uStar ∈ boxSet α β ∧
          c ≤ ‖grad2D n m uStar‖ ∧
          Tendsto (u ∘ φ) atTop (𝓝 uStar) ∧
          Tendsto (h ∘ φ) atTop (𝓝 (grad2D n m uStar)) ∧
          (0 : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] ℝ) ∈
            VariationalAnalysis.limitingSubdiff
              (constrainedL1L2Obj
                (Matrix.toEuclideanLin
                  (parallelOnionMatrix detX detY radGrid yGrid)).toContinuousLinearMap
                d lam α β) uStar :=
  convergence_boxL1L2Admm
    (Matrix.toEuclideanLin (parallelOnionMatrix detX detY radGrid yGrid)).toContinuousLinearMap
    d hαβ hlam hc
    (ker_inf_ker_eq_bot_of_ker_eq_bot _ (grad2DCLM n m)
      (ker_parallelOnionMatrix_eq_bot h0 hrad hy hx hdetY))

private lemma alg1ScaleTau_eq_of_cubic {D τ : ℝ} (hD : 0 ≤ D) (hτ : 1 ≤ τ)
    (hcub : τ ^ 3 - τ ^ 2 - D = 0) : alg1ScaleTau D = τ := by
  set t₀ := alg1ScaleTau D
  have ht₀ : 1 ≤ t₀ := alg1ScaleTau_ge_one hD
  have hcub₀ : t₀ ^ 3 - t₀ ^ 2 - D = 0 := alg1ScaleTau_cubic hD
  have hdiff : (t₀ - τ) * (t₀ ^ 2 + t₀ * τ + τ ^ 2 - t₀ - τ) = 0 := by
    calc (t₀ - τ) * (t₀ ^ 2 + t₀ * τ + τ ^ 2 - t₀ - τ)
        = (t₀ ^ 3 - t₀ ^ 2 - D) - (τ ^ 3 - τ ^ 2 - D) := by ring
      _ = 0 := by rw [hcub₀, hcub, sub_self]
  have hpos : 0 < t₀ ^ 2 + t₀ * τ + τ ^ 2 - t₀ - τ := by
    nlinarith [sq_pos_of_pos (zero_lt_one.trans_le ht₀),
      sq_pos_of_pos (zero_lt_one.trans_le hτ)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')

/-- Intended-domain joint-satisfiability witness for `IsBoxL1L2OuterSeq` and `(∀ k, 1 ≤ ‖h k‖)` on a
concrete $2 \times 2$ staggered parallel-beam onion-peeling system (`parallelOnionMatrix`):
for every $\rho_2 \ge 2$, there exist $d$ and a trajectory $(u, \mathbf{h}, \mathbf{b}_2)$
satisfying `IsBoxL1L2OuterSeq` with $\|\mathbf{h}^{(k)}\|_2 = \sqrt{2} \ge 1$ for all $k$. -/
theorem exists_boxL1L2OuterSeq_parallelOnion_witness :
    let detX : Fin 2 → ℝ := ![0, 1]
    let detY : Fin 2 → ℝ := ![0, 1]
    let radGrid : Fin 3 → ℝ := ![0, 1, 2]
    let yGrid : Fin 3 → ℝ := ![0, 1, 2]
    let A :=
      (Matrix.toEuclideanLin (parallelOnionMatrix detX detY radGrid yGrid)).toContinuousLinearMap
    ∃ (d : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      ∀ {rho2 : ℝ}, 2 ≤ rho2 →
        ∃ (u : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2))
          (h b2 : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2)),
          IsBoxL1L2OuterSeq A d (-1) 2 1 rho2 u h b2 ∧
          (∀ k, 1 ≤ ‖h k‖) ∧
          (∀ k, grad2D 2 2 (u k) ≠ 0) := by
  intro detX detY radGrid yGrid A
  let uStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ if p = (0, 0) then 1 else 0
  let gStar : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) := grad2D 2 2 uStar
  have huStar_mem : uStar ∈ boxSet (-1 : ℝ) 2 := by
    intro p
    simp only [uStar, mem_Icc]
    split_ifs <;> norm_num
  have hgStar_coord : ∀ q : Fin 2 × Fin 2 × Fin 2,
      gStar q = if q = (0, 0, 0) ∨ q = (0, 0, 1) then -1 else 0 := by
    rintro ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [gStar, grad2D_apply, gradR_apply, gradY_apply, uStar]
  have haStar : EuclideanSpace.l1Norm gStar = 2 := by
    rw [EuclideanSpace.l1Norm_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, hgStar_coord]
    norm_num
  have hrStar_sq : ‖gStar‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, hgStar_coord]
    norm_num
  have hrStar : ‖gStar‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg gStar), hrStar_sq]
  have hrStar_pos : 0 < ‖gStar‖ := by rw [hrStar]; positivity
  have hrStar_ge_one : 1 ≤ ‖gStar‖ := by
    rw [hrStar]
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hgStar_ne : gStar ≠ 0 := norm_ne_zero_iff.mp hrStar_pos.ne'
  have hinner_self : ⟪gStar, gStar⟫_ℝ = 2 := by
    rw [real_inner_self_eq_norm_sq, hrStar_sq]
  have hg1_sub : ∀ w : EuclideanSpace ℝ (Fin 2 × Fin 2),
      ⟪(1 / ‖gStar‖) • grad2DAdj 2 2 gStar, w - uStar⟫_ℝ ≤
        (EuclideanSpace.l1Norm (grad2D 2 2 w) - EuclideanSpace.l1Norm gStar) / ‖gStar‖ := by
    intro w
    rw [inner_smul_left, conj_trivial, inner_grad2DAdj_left, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hrStar_pos.le
    rw [map_sub, inner_sub_right, hinner_self, haStar]
    suffices hle : ⟪gStar, grad2D 2 2 w⟫_ℝ ≤ EuclideanSpace.l1Norm (grad2D 2 2 w) by linarith
    rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hgStar_coord]
    split_ifs
    · have := neg_abs_le (grad2D 2 2 w q); linarith
    · simp [abs_nonneg]
  refine ⟨A uStar, fun {rho2} hrho2 ↦ ?_⟩
  have hrho2_pos : 0 < rho2 := by linarith
  let b2Star : EuclideanSpace ℝ (Fin 2 × Fin 2 × Fin 2) :=
    -((2 / (rho2 * ‖gStar‖ ^ 3)) • gStar)
  refine ⟨fun _ ↦ uStar, fun _ ↦ gStar, fun _ ↦ b2Star, ?_,
    fun _ ↦ hrStar_ge_one, fun _ ↦ hgStar_ne⟩
  refine
    { u_opt := fun _ ↦ ?_
      h_upd := fun _ ↦ ?_
      b2_upd := fun _ ↦ ?_ }
  · refine ⟨huStar_mem, (1 / ‖gStar‖) • grad2DAdj 2 2 gStar, 0, ?_, hg1_sub, fun _ _ ↦ by simp⟩
    have hgrad_eq : grad2D 2 2 uStar - gStar + b2Star = b2Star := sub_self gStar ▸ zero_add b2Star
    rw [sub_self, map_zero, smul_zero, zero_add, hgrad_eq, add_zero]
    dsimp only [b2Star]
    rw [map_neg, map_smul, smul_neg, smul_smul]
    have hcoeff : rho2 * (2 / (rho2 * ‖gStar‖ ^ 3)) = 1 / ‖gStar‖ := by
      have hsq2 : (2 : ℝ) = ‖gStar‖ ^ 2 := hrStar_sq.symm
      rw [hsq2]
      field_simp [hrho2_pos.ne', hrStar_pos.ne']
    rw [hcoeff]
    exact neg_add_cancel ((1 / ‖gStar‖) • grad2DAdj 2 2 gStar)
  · let αCoeff : ℝ := 2 / (rho2 * ‖gStar‖ ^ 3)
    have hα_pos : 0 < αCoeff := by dsimp only [αCoeff]; positivity
    have hα_lt_one : αCoeff < 1 := by
      have h1 : 1 ≤ ‖gStar‖ ^ 3 := one_le_pow₀ hrStar_ge_one
      have h2 : 2 < rho2 * ‖gStar‖ ^ 3 := by nlinarith
      dsimp only [αCoeff]
      exact (div_lt_one (by positivity)).mpr h2
    have hz_eq : grad2D 2 2 uStar + b2Star = (1 - αCoeff) • gStar := by
      change gStar + -((αCoeff) • gStar) = (1 - αCoeff) • gStar
      rw [sub_smul, one_smul, sub_eq_add_neg]
    have hz_ne : grad2D 2 2 uStar + b2Star ≠ 0 := by
      rw [hz_eq]
      exact smul_ne_zero (sub_ne_zero.mpr hα_lt_one.ne') hgStar_ne
    refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 hz_ne⟩
    have h1sub : 0 < 1 - αCoeff := sub_pos.mpr hα_lt_one
    have hznorm : ‖grad2D 2 2 uStar + b2Star‖ = (1 - αCoeff) * ‖gStar‖ := by
      rw [hz_eq, norm_smul, Real.norm_of_nonneg h1sub.le]
    have hD : alg1ParamD (EuclideanSpace.l1Norm gStar) rho2 ‖grad2D 2 2 uStar + b2Star‖ =
        αCoeff / (1 - αCoeff) ^ 3 := by
      rw [alg1ParamD_def, haStar, hznorm]
      dsimp only [αCoeff]
      field_simp [hrho2_pos.ne', hrStar_pos.ne', h1sub.ne']
    have hτ : alg1ScaleTau (alg1ParamD (EuclideanSpace.l1Norm gStar) rho2
        ‖grad2D 2 2 uStar + b2Star‖) = (1 - αCoeff)⁻¹ := by
      rw [hD]
      refine alg1ScaleTau_eq_of_cubic (by positivity)
        (one_le_inv₀ h1sub |>.mpr (by linarith)) ?_
      field_simp [h1sub.ne']
      ring
    change gStar = alg1ScaleTau (alg1ParamD (EuclideanSpace.l1Norm gStar) rho2
      ‖grad2D 2 2 uStar + b2Star‖) • (grad2D 2 2 uStar + b2Star)
    rw [hτ, hz_eq, smul_smul, inv_mul_cancel₀ h1sub.ne', one_smul]
  · change b2Star = b2Star + gStar - gStar
    abel

end MainConvergenceTheorem

end Papers.arxiv_2303_08292

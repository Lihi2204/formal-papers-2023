module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2311_12652.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Compositional Reformulations of Distributionally Robust Optimization

This module formalizes the KL-regularized and $\chi^2$-regularized distributionally robust
optimization (DRO) problems on the canonical probability simplex `Convexity.StdSimplex ℝ (Fin m)`
and proves their variational equivalences and $K$-client federated compositional decompositions
(`fedCompositeObj`) from Section 2.1 and Appendix A.1 of arXiv:2311.12652v1 under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2311_12652.generalDROInnerObj`: regularized DRO inner objective
  $\sum_{i=1}^m p_i \ell_i - \lambda D_*(p, \mathbf{1}/m)$.
* `Papers.arxiv_2311_12652.klDivergenceUniform`, `klDROInnerObj`, `klDROCompositeObj`,
  `klDROSoftmaxDist`, `klDROSoftmaxSimplex`, `generalDROInnerObj_kl_le`,
  `generalDROInnerObj_kl_softmax_eq`, `klDROCompositeObj_eq_fedCompositeObj`: KL-regularized DRO
  variational duality on `Convexity.StdSimplex ℝ (Fin m)` and distributed FL decomposition.
* `Papers.arxiv_2311_12652.chiSqDivergenceUniform`, `chiSqDROInnerObj`, `chiSqDRONonCompObj`,
  `chiSqDROOuterObj`, `chiSqDROCompositeObj`, `chiSqDROOptWeights`, `chiSqDROOptSimplex`,
  `generalDROInnerObj_chiSq_le`, `generalDROInnerObj_chiSq_opt_eq`,
  `chiSqDROCompositeObj_eq_fedCompositeObj`: $\chi^2$-regularized DRO variational duality and
  distributed FL decomposition.
* `Papers.arxiv_2311_12652.chiSqDRORepairedNonCompObj`, `chiSqDRORepairedOuterObj`,
  `chiSqDRORepairedCompositeObj`, `chiSqDRORepairedCompositeObj_eq_sub`,
  `chiSqDRORepairedCompositeObj_eq_add_empVar`, `generalDROInnerObj_chiSq_le_repaired`,
  `generalDROInnerObj_chiSq_optSimplex_eq_repaired`,
  `chiSqDRORepairedCompositeObj_eq_fedCompositeObj`,
  `chiSqDROCompositeObj_unrepaired_counterexample`: sharp repaired $\chi^2$-DRO compositional
  formulation, simplex attainment, distributed FL representation, and counterexample to the
  unrepaired Equation (5) expression.

## Source correspondence

* Section 2.1, Eq. (3): `generalDROInnerObj` on
  `Convexity.StdSimplex ℝ (Fin m)`
* Section 2.1, Eq. (4) & Appendix A.1: `klDivergenceUniform`,
  `klDROInnerObj`, `klDROCompositeObj`, `klDROSoftmaxDist`, `klDROSoftmaxSimplex`,
  `generalDROInnerObj_kl_eq`, `generalDROInnerObj_kl_le`, `generalDROInnerObj_kl_softmax_eq`,
  `klDROInnerObj_clientAverage_eq`, `klDROCompositeObj_eq_fedCompositeObj`
* Section 2.1, Eq. (5): `chiSqDivergenceUniform`, `chiSqDROInnerObj`,
  `chiSqDRONonCompObj`, `chiSqDROOuterObj`, `chiSqDROCompositeObj`,
  `chiSqDROCompositeObj_eq_neg_empVar`, `chiSqDROOptWeights`, `chiSqDROOptSimplex`,
  `generalDROInnerObj_chiSq_eq`, `generalDROInnerObj_chiSq_le`, `generalDROInnerObj_chiSq_opt_eq`,
  `chiSqDROCompositeObj_clientAverage_eq`, `chiSqDROCompositeObj_eq_fedCompositeObj`,
  `chiSqDRORepairedNonCompObj`, `chiSqDRORepairedOuterObj`, `chiSqDRORepairedCompositeObj`,
  `chiSqDRORepairedCompositeObj_eq_sub`, `chiSqDRORepairedCompositeObj_eq_add_empVar`,
  `generalDROInnerObj_chiSq_le_repaired`, `generalDROInnerObj_chiSq_optSimplex_eq_repaired`,
  `chiSqDRORepairedCompositeObj_eq_fedCompositeObj`,
  `chiSqDROCompositeObj_unrepaired_counterexample`

## Formalization Notes

* Section 2.1, Eq. (5) in arXiv:2311.12652v1 writes the $\chi^2$-DRO
  composite objective as $-\frac{1}{2 \lambda m} \sum_{i=1}^m \ell_i(x)^2 +
  \frac{1}{2 \lambda} \bar{\ell}(x)^2$ (`chiSqDROCompositeObj`), omitting the linear mean term
  $\bar{\ell}(x)$ and reversing the sign of the empirical variance relative to the simplex maximum
  in Eq. (3) (`chiSqDROCompositeObj_unrepaired_counterexample`). The exact variational dual value
  is $\bar{\ell}(x) + \frac{1}{2 \lambda m} \sum_{i=1}^m (\ell_i(x) - \bar{\ell}(x))^2$, formalized
  by `chiSqDRORepairedNonCompObj`, `chiSqDRORepairedOuterObj`, and `chiSqDRORepairedCompositeObj`
  (`generalDROInnerObj_chiSq_le_repaired`, `generalDROInnerObj_chiSq_optSimplex_eq_repaired`).
-/

public section

open Convexity
open scoped BigOperators

namespace Papers.arxiv_2311_12652

/-- General regularized DRO inner maximization objective
$\sum_{i=1}^m p_i \ell_i - \lambda D_*(p, \mathbf{1}/m)$. -/
def generalDROInnerObj {m : ℕ} (loss : Fin m → ℝ) (lam : ℝ)
    (divUniform : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, p i * loss i) - lam * divUniform p

/-- Unfolding lemma for `generalDROInnerObj`. -/
theorem generalDROInnerObj_def {m : ℕ} (loss : Fin m → ℝ) (lam : ℝ)
    (divUniform : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ) :
    generalDROInnerObj loss lam divUniform p =
      (∑ i : Fin m, p i * loss i) - lam * divUniform p := by rfl

/-- Constructor for a point of `StdSimplex ℝ (Fin m)` from a nonnegative weight function summing to
$1$. -/
noncomputable def mkStdSimplex {m : ℕ} (p : Fin m → ℝ)
    (hnonneg : ∀ i : Fin m, 0 ≤ p i) (hsum : ∑ i : Fin m, p i = 1) :
    StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg i := by simpa using hnonneg i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using hsum

/-- Coordinate evaluation of `mkStdSimplex`. -/
@[simp]
theorem mkStdSimplex_weights_apply {m : ℕ} (p : Fin m → ℝ)
    (hnonneg : ∀ i : Fin m, 0 ≤ p i) (hsum : ∑ i : Fin m, p i = 1) (i : Fin m) :
    (mkStdSimplex p hnonneg hsum).weights i = p i := by rfl

/-! ## Section 1: KL-Divergence Regularized DRO -/

/-- KL-divergence $D_{\mathrm{KL}}(p, \mathbf{1}/m) = \sum_{i=1}^m p_i \log(p_i m)$ from the
uniform distribution on $m$ samples. -/
noncomputable def klDivergenceUniform {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, p i * Real.log (p i * (m : ℝ))

/-- Inner compositional embedding $g(x) = \frac{1}{m} \sum_{i=1}^m \exp(\ell_i(x)/\lambda)$ for
KL-regularized DRO. -/
noncomputable def klDROInnerObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, Real.exp (loss i x / lam)

/-- Composite objective $\log(\frac{1}{m} \sum_{i=1}^m \exp(\ell_i(x)/\lambda))$ for
KL-regularized DRO. -/
noncomputable def klDROCompositeObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (klDROInnerObj loss lam x)

/-- Positivity of `klDROInnerObj` when $m > 0$. -/
theorem klDROInnerObj_pos {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < klDROInnerObj loss lam x := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Softmax dual weights
$p^*_i(x) = \frac{\exp(\ell_i(x)/\lambda)}{\sum_j \exp(\ell_j(x)/\lambda)}$ in KL-DRO. -/
noncomputable def klDROSoftmaxDist {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) : ℝ :=
  Real.exp (loss i x / lam) / ∑ j : Fin m, Real.exp (loss j x / lam)

/-- Softmax dual distribution as a point of the canonical simplex `StdSimplex ℝ (Fin m)` when
$m > 0$. -/
noncomputable def klDROSoftmaxSimplex {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : StdSimplex ℝ (Fin m) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsum : 0 < ∑ j : Fin m, Real.exp (loss j x / lam) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine mkStdSimplex (klDROSoftmaxDist loss lam x)
    (fun _ ↦ div_nonneg (Real.exp_pos _).le hsum.le) ?_
  simp only [klDROSoftmaxDist, ← Finset.sum_div]
  exact div_self hsum.ne'

@[simp]
theorem klDROSoftmaxSimplex_weights {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (klDROSoftmaxSimplex hm loss lam x).weights i = klDROSoftmaxDist loss lam x i := by rfl

private lemma mul_log_sub_mul_log_le {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hc : 0 < c) :
    p * Real.log (q * c) - p * Real.log (p * c) ≤ q - p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have hlog : Real.log (q * c) - Real.log (p * c) = Real.log (q / p) := by
      rw [← Real.log_div (mul_pos hq hc).ne' (mul_pos hp_pos hc).ne',
        mul_div_mul_right q p hc.ne']
    calc
      p * Real.log (q * c) - p * Real.log (p * c)
        = p * (Real.log (q * c) - Real.log (p * c)) := by ring
      _ = p * Real.log (q / p) := by rw [hlog]
      _ ≤ p * (q / p - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp_pos)) hp_pos.le
      _ = q - p := by field_simp [hp_pos.ne']

/-- Exact KL-divergence variational decomposition of the inner DRO objective with respect to the
softmax distribution `klDROSoftmaxDist`. -/
theorem generalDROInnerObj_kl_eq {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1) :
    generalDROInnerObj (fun i ↦ loss i x) lam klDivergenceUniform p =
      lam * klDROCompositeObj loss lam x +
        lam * ∑ i : Fin m,
          (p i * Real.log (klDROSoftmaxDist loss lam x i * (m : ℝ)) -
            p i * Real.log (p i * (m : ℝ))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S : ℝ := ∑ j : Fin m, Real.exp (loss j x / lam)
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let q : Fin m → ℝ := klDROSoftmaxDist loss lam x
  have hq_pos : ∀ i : Fin m, 0 < q i := fun _ ↦ div_pos (Real.exp_pos _) hS_pos
  have hZ_eq : klDROInnerObj loss lam x = S / (m : ℝ) := by
    simp [klDROInnerObj, S, div_eq_inv_mul]
  have hZ_pos : 0 < klDROInnerObj loss lam x := klDROInnerObj_pos hm loss lam x
  have hloss_eq : ∀ i : Fin m,
      loss i x = lam * Real.log (q i * (m : ℝ)) + lam * klDROCompositeObj loss lam x := fun i ↦ by
    have hqm : q i * (m : ℝ) * klDROInnerObj loss lam x = Real.exp (loss i x / lam) := by
      rw [hZ_eq]
      change (Real.exp (loss i x / lam) / S) * (m : ℝ) * (S / (m : ℝ)) = Real.exp (loss i x / lam)
      field_simp [hS_pos.ne', hm_pos.ne']
    have hlog := congrArg Real.log hqm
    rw [Real.log_mul (mul_pos (hq_pos i) hm_pos).ne' hZ_pos.ne', Real.log_exp] at hlog
    unfold klDROCompositeObj; linarith [(div_eq_iff hlam.ne').mp hlog.symm]
  unfold generalDROInnerObj klDivergenceUniform
  change (∑ i : Fin m, p i * loss i x) - lam * ∑ i : Fin m, p i * Real.log (p i * (m : ℝ)) =
    lam * klDROCompositeObj loss lam x +
      lam * ∑ i : Fin m, (p i * Real.log (q i * (m : ℝ)) - p i * Real.log (p i * (m : ℝ)))
  simp_rw [hloss_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul,
    ← mul_assoc, mul_comm (p _) lam, mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Variational upper bound for KL-regularized DRO on `StdSimplex ℝ (Fin m)`: for every
$w \in P_m$,
$\sum_{i=1}^m w_i \ell_i(x) - \lambda D_{\mathrm{KL}}(w, \mathbf{1}/m) \le
\lambda \log(\frac{1}{m} \sum_{i=1}^m \exp(\ell_i(x)/\lambda))$. -/
theorem generalDROInnerObj_kl_le {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (w : StdSimplex ℝ (Fin m)) :
    generalDROInnerObj (fun i ↦ loss i x) lam klDivergenceUniform (fun i ↦ w.weights i) ≤
      lam * klDROCompositeObj loss lam x := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_pos : 0 < ∑ j : Fin m, Real.exp (loss j x / lam) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let q := klDROSoftmaxSimplex hm loss lam x
  have hq_pos : ∀ i : Fin m, 0 < q.weights i := fun _ ↦ div_pos (Real.exp_pos _) hS_pos
  rw [generalDROInnerObj_kl_eq hm loss hlam x w.total_of_fintype]
  have hsum_le :
      ∑ i : Fin m, (w.weights i * Real.log (klDROSoftmaxDist loss lam x i * (m : ℝ)) -
        w.weights i * Real.log (w.weights i * (m : ℝ))) ≤ 0 := by
    calc
      ∑ i : Fin m, (w.weights i * Real.log (klDROSoftmaxDist loss lam x i * (m : ℝ)) -
          w.weights i * Real.log (w.weights i * (m : ℝ)))
        ≤ ∑ i : Fin m, (q.weights i - w.weights i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_log_sub_mul_log_le (w.weights_nonneg i) (hq_pos i) hm_pos
      _ = (∑ i : Fin m, q.weights i) - ∑ i : Fin m, w.weights i := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [q.total_of_fintype, w.total_of_fintype, sub_self]
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hsum_le]

/-- The softmax simplex element `klDROSoftmaxSimplex` attains equality in the KL-regularized DRO
variational bound. -/
theorem generalDROInnerObj_kl_softmax_eq {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalDROInnerObj (fun i ↦ loss i x) lam klDivergenceUniform
        (fun i ↦ (klDROSoftmaxSimplex hm loss lam x).weights i) =
      lam * klDROCompositeObj loss lam x := by
  rw [generalDROInnerObj_kl_eq hm loss hlam x (klDROSoftmaxSimplex hm loss lam x).total_of_fintype]
  simp

/-- Distributed $K$-client decomposition of the KL-DRO inner embedding when each of the $K$ clients
holds $m_{\mathrm{loc}}$ samples. -/
theorem klDROInnerObj_clientAverage_eq {K m_loc d : ℕ}
    (loss : Fin K → Fin m_loc → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (K : ℝ)⁻¹ * (∑ k : Fin K, klDROInnerObj (loss k) lam x) =
      ((K * m_loc : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin m_loc, Real.exp (loss k i x / lam) := by
  simp only [klDROInnerObj, ← Finset.mul_sum, Nat.cast_mul, mul_inv_rev]; ring

/-- Exact representation of the distributed $K$-client KL-DRO objective as an instance of
`fedCompositeObj` with $d_g = 1$, $h_k = 0$, $f(y) = \log(y_0)$, and
$g_k(x) = \mathrm{klDROInnerObj}(\ell_k, \lambda, x)$. -/
theorem klDROCompositeObj_eq_fedCompositeObj {K m_loc d : ℕ}
    (loss : Fin K → Fin m_loc → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (((K * m_loc : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i : Fin m_loc, Real.exp (loss k i x / lam)) =
      fedCompositeObj (fun _ _ ↦ 0) (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.log (y 0))
        (fun k z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ klDROInnerObj (loss k) lam z)) x := by
  rw [fedCompositeObj_def, globalNonCompObj_zero, zero_add, globalInnerObj_def,
    clientAverage_euclidean_apply, ← klDROInnerObj_clientAverage_eq]

/-! ## Section 2: $\chi^2$-Divergence Regularized DRO -/

/-- $\chi^2$-divergence $D_{\chi^2}(p, \mathbf{1}/m) = \frac{m}{2} \sum_{i=1}^m (p_i - 1/m)^2$ from
the uniform distribution on $m$ samples. -/
noncomputable def chiSqDivergenceUniform {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  ((m : ℝ) / 2) * ∑ i : Fin m, (p i - (m : ℝ)⁻¹) ^ 2

/-- Inner compositional embedding $g(x) = \frac{1}{m} \sum_{i=1}^m \ell_i(x)$ for
$\chi^2$-regularized DRO. -/
noncomputable def chiSqDROInnerObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, loss i x

/-- Non-compositional component $h(x) = -\frac{1}{2 \lambda m} \sum_{i=1}^m (\ell_i(x))^2$ of the
$\chi^2$-regularized DRO reformulation. -/
noncomputable def chiSqDRONonCompObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / (2 * lam * (m : ℝ))) * ∑ i : Fin m, (loss i x) ^ 2

/-- Outer compositional function $f(y) = \frac{y^2}{2 \lambda}$ for $\chi^2$-regularized DRO. -/
noncomputable def chiSqDROOuterObj (lam : ℝ) (y : ℝ) : ℝ := y ^ 2 / (2 * lam)

/-- Composite objective $h(x) + f(g(x)) = -\frac{1}{2 \lambda m} \sum_{i=1}^m \ell_i(x)^2 +
\frac{1}{2 \lambda} (\frac{1}{m} \sum_{i=1}^m \ell_i(x))^2$ for $\chi^2$-regularized DRO. -/
noncomputable def chiSqDROCompositeObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  chiSqDRONonCompObj loss lam x + chiSqDROOuterObj lam (chiSqDROInnerObj loss x)

/-- Empirical variance identity for `chiSqDROCompositeObj`:
$-\frac{1}{2 \lambda m} \sum_i \ell_i(x)^2 + \frac{1}{2 \lambda} \bar{\ell}(x)^2 =
-\frac{1}{2 \lambda m} \sum_i (\ell_i(x) - \bar{\ell}(x))^2$. -/
theorem chiSqDROCompositeObj_eq_neg_empVar {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    chiSqDROCompositeObj loss lam x =
      -(1 / (2 * lam * (m : ℝ))) * ∑ i : Fin m, (loss i x - chiSqDROInnerObj loss x) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ i : Fin m, loss i x = (m : ℝ) * chiSqDROInnerObj loss x := by
    unfold chiSqDROInnerObj; rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  have hvar : ∑ i : Fin m, (loss i x - chiSqDROInnerObj loss x) ^ 2 =
      (∑ i : Fin m, (loss i x) ^ 2) - (m : ℝ) * (chiSqDROInnerObj loss x) ^ 2 := by
    have hexp : ∀ i : Fin m, (loss i x - chiSqDROInnerObj loss x) ^ 2 =
        (loss i x) ^ 2 - 2 * chiSqDROInnerObj loss x * loss i x +
          (chiSqDROInnerObj loss x) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hvar]; unfold chiSqDROCompositeObj chiSqDRONonCompObj chiSqDROOuterObj
  field_simp [hm_ne, hlam]; ring

/-- Affine-simplex dual maximizer
$p^*_i(x) = \frac{1}{m} + \frac{\ell_i(x) - \bar{\ell}(x)}{\lambda m}$ for $\chi^2$-regularized
DRO. -/
noncomputable def chiSqDROOptWeights {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) : ℝ :=
  (m : ℝ)⁻¹ + (loss i x - chiSqDROInnerObj loss x) / (lam * (m : ℝ))

/-- The optimal weights `chiSqDROOptWeights` sum to $1$ when $m > 0$ and $\lambda \ne 0$. -/
theorem sum_chiSqDROOptWeights_eq_one {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin m, chiSqDROOptWeights loss lam x i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ i : Fin m, loss i x = (m : ℝ) * chiSqDROInnerObj loss x := by
    unfold chiSqDROInnerObj; rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  simp only [chiSqDROOptWeights, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hm_ne, hlam]; ring

/-- When $\lambda > 0$ satisfies $\bar{\ell}(x) - \ell_i(x) \le \lambda$ for every $i$, the optimal
dual weights `chiSqDROOptWeights` define a valid element of `StdSimplex ℝ (Fin m)`. -/
noncomputable def chiSqDROOptSimplex {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin m, chiSqDROInnerObj loss x - loss i x ≤ lam) :
    StdSimplex ℝ (Fin m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine mkStdSimplex (chiSqDROOptWeights loss lam x) (fun i ↦ ?_)
    (sum_chiSqDROOptWeights_eq_one hm loss hlam.ne' x)
  unfold chiSqDROOptWeights
  have h1 : (m : ℝ)⁻¹ + (loss i x - chiSqDROInnerObj loss x) / (lam * (m : ℝ)) =
      (lam - (chiSqDROInnerObj loss x - loss i x)) / (lam * (m : ℝ)) := by
    field_simp [hm_pos.ne', hlam.ne']; ring
  rw [h1]
  exact div_nonneg (sub_nonneg.mpr (hdom i)) (mul_pos hlam hm_pos).le

/-- Exact completing-the-square identity for the $\chi^2$-regularized DRO inner objective across
any affine weight vector $p$ with $\sum_{i=1}^m p_i = 1$. -/
theorem generalDROInnerObj_chiSq_eq {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1) :
    generalDROInnerObj (fun i ↦ loss i x) lam chiSqDivergenceUniform p =
      chiSqDROInnerObj loss x - chiSqDROCompositeObj loss lam x -
        (lam * (m : ℝ) / 2) * ∑ i : Fin m, (p i - chiSqDROOptWeights loss lam x i) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [chiSqDROCompositeObj_eq_neg_empVar hm loss hlam x]
  have hdev_sum : ∑ i : Fin m, (p i - (m : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hm_ne, sub_self]
  have hlin : ∑ i : Fin m, p i * loss i x = chiSqDROInnerObj loss x +
      ∑ i : Fin m, (p i - (m : ℝ)⁻¹) * (loss i x - chiSqDROInnerObj loss x) := by
    have hpt : ∀ i : Fin m, (p i - (m : ℝ)⁻¹) * (loss i x - chiSqDROInnerObj loss x) =
        p i * loss i x - (m : ℝ)⁻¹ * loss i x -
          (p i - (m : ℝ)⁻¹) * chiSqDROInnerObj loss x := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hdev_sum, zero_mul,
      sub_zero]
    unfold chiSqDROInnerObj; ring
  have hsq : ∀ i : Fin m, (lam * (m : ℝ) / 2) * (p i - chiSqDROOptWeights loss lam x i) ^ 2 =
      (lam * (m : ℝ) / 2) * (p i - (m : ℝ)⁻¹) ^ 2 -
        (p i - (m : ℝ)⁻¹) * (loss i x - chiSqDROInnerObj loss x) +
        (1 / (2 * lam * (m : ℝ))) * (loss i x - chiSqDROInnerObj loss x) ^ 2 := fun i ↦ by
    unfold chiSqDROOptWeights; field_simp [hm_ne, hlam]; ring
  have hsum_sq :
      (lam * (m : ℝ) / 2) * ∑ i : Fin m, (p i - chiSqDROOptWeights loss lam x i) ^ 2 =
        (lam * ((m : ℝ) / 2)) * ∑ i : Fin m, (p i - (m : ℝ)⁻¹) ^ 2 -
          (∑ i : Fin m, (p i - (m : ℝ)⁻¹) * (loss i x - chiSqDROInnerObj loss x)) +
          (1 / (2 * lam * (m : ℝ))) * ∑ i : Fin m, (loss i x - chiSqDROInnerObj loss x) ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  unfold generalDROInnerObj chiSqDivergenceUniform; linarith [hlin, hsum_sq]

/-- Dual upper bound for $\chi^2$-regularized DRO across `StdSimplex ℝ (Fin m)`. -/
theorem generalDROInnerObj_chiSq_le {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (w : StdSimplex ℝ (Fin m)) :
    generalDROInnerObj (fun i ↦ loss i x) lam chiSqDivergenceUniform (fun i ↦ w.weights i) ≤
      chiSqDROInnerObj loss x - chiSqDROCompositeObj loss lam x := by
  rw [generalDROInnerObj_chiSq_eq hm loss hlam.ne' x w.total_of_fintype]
  have hnonneg :
      0 ≤ (lam * (m : ℝ) / 2) *
        ∑ i : Fin m, (w.weights i - chiSqDROOptWeights loss lam x i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- The optimal weights `chiSqDROOptWeights` attain the dual bound in $\chi^2$-regularized DRO. -/
theorem generalDROInnerObj_chiSq_opt_eq {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalDROInnerObj (fun i ↦ loss i x) lam chiSqDivergenceUniform
        (chiSqDROOptWeights loss lam x) =
      chiSqDROInnerObj loss x - chiSqDROCompositeObj loss lam x := by
  rw [generalDROInnerObj_chiSq_eq hm loss hlam x (sum_chiSqDROOptWeights_eq_one hm loss hlam x)]
  simp

/-- Distributed $K$-client decomposition of the $\chi^2$-DRO inner and non-compositional objectives
when each of the $K$ clients holds $m_{\mathrm{loc}}$ samples. -/
theorem chiSqDROCompositeObj_clientAverage_eq {K m_loc d : ℕ}
    (loss : Fin K → Fin m_loc → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (K : ℝ)⁻¹ * (∑ k : Fin K, chiSqDROInnerObj (loss k) x) =
        ((K * m_loc : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin m_loc, loss k i x ∧
      (K : ℝ)⁻¹ * ∑ k : Fin K, chiSqDRONonCompObj (loss k) lam x =
        -(1 / (2 * lam * ((K * m_loc : ℕ) : ℝ))) *
          ∑ k : Fin K, ∑ i : Fin m_loc, (loss k i x) ^ 2 := by
  constructor
  · simp only [chiSqDROInnerObj, ← Finset.mul_sum, Nat.cast_mul, mul_inv_rev]; ring
  · simp only [chiSqDRONonCompObj, ← Finset.mul_sum, Nat.cast_mul]; ring

/-- Exact representation of the distributed $K$-client $\chi^2$-DRO objective as an instance of
`fedCompositeObj` with $d_g = 1$, $h_k = \mathrm{chiSqDRONonCompObj}(\ell_k, \lambda)$,
$f(y) = y_0^2 / (2\lambda)$, and $g_k(x) = \mathrm{chiSqDROInnerObj}(\ell_k, x)$. -/
theorem chiSqDROCompositeObj_eq_fedCompositeObj {K m_loc d : ℕ}
    (loss : Fin K → Fin m_loc → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -(1 / (2 * lam * ((K * m_loc : ℕ) : ℝ))) *
        (∑ k : Fin K, ∑ i : Fin m_loc, (loss k i x) ^ 2) +
      chiSqDROOuterObj lam (((K * m_loc : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i : Fin m_loc, loss k i x) =
    fedCompositeObj
      (fun k z ↦ chiSqDRONonCompObj (loss k) lam z)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ chiSqDROOuterObj lam (y 0))
      (fun k z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ chiSqDROInnerObj (loss k) z)) x := by
  rcases chiSqDROCompositeObj_clientAverage_eq loss lam x with ⟨hIn, hNon⟩
  rw [fedCompositeObj_def, globalNonCompObj_def, hNon, globalInnerObj_def,
    clientAverage_euclidean_apply]
  congr 2
  exact hIn.symm

/-! ## Section 3: Repaired $\chi^2$-DRO Formulation and Counterexample -/

/-- Repaired non-compositional component
$h(x) = \frac{1}{2 \lambda m} \sum_{i=1}^m (\ell_i(x))^2$ of the $\chi^2$-regularized DRO
reformulation. -/
noncomputable def chiSqDRORepairedNonCompObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (2 * lam * (m : ℝ))) * ∑ i : Fin m, (loss i x) ^ 2

/-- Repaired outer compositional function $f(y) = y - \frac{y^2}{2 \lambda}$ for
$\chi^2$-regularized DRO. -/
noncomputable def chiSqDRORepairedOuterObj (lam : ℝ) (y : ℝ) : ℝ := y - y ^ 2 / (2 * lam)

/-- Repaired composite objective $h(x) + f(g(x)) = \frac{1}{2 \lambda m} \sum_{i=1}^m \ell_i(x)^2 +
\bar{\ell}(x) - \frac{1}{2 \lambda} \bar{\ell}(x)^2$ for $\chi^2$-regularized DRO. -/
noncomputable def chiSqDRORepairedCompositeObj {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  chiSqDRORepairedNonCompObj loss lam x + chiSqDRORepairedOuterObj lam (chiSqDROInnerObj loss x)

/-- Algebraic identity relating the repaired $\chi^2$-DRO composite objective to the empirical mean
minus `chiSqDROCompositeObj`. -/
theorem chiSqDRORepairedCompositeObj_eq_sub {m d : ℕ}
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chiSqDRORepairedCompositeObj loss lam x =
      chiSqDROInnerObj loss x - chiSqDROCompositeObj loss lam x := by
  unfold chiSqDRORepairedCompositeObj chiSqDRORepairedNonCompObj chiSqDRORepairedOuterObj
    chiSqDROCompositeObj chiSqDRONonCompObj chiSqDROOuterObj
  ring

/-- Mean-plus-empirical-variance identity for `chiSqDRORepairedCompositeObj`:
$\frac{1}{2 \lambda m} \sum_i \ell_i(x)^2 + \bar{\ell}(x) - \frac{1}{2 \lambda} \bar{\ell}(x)^2 =
\bar{\ell}(x) + \frac{1}{2 \lambda m} \sum_i (\ell_i(x) - \bar{\ell}(x))^2$. -/
theorem chiSqDRORepairedCompositeObj_eq_add_empVar {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    chiSqDRORepairedCompositeObj loss lam x =
      chiSqDROInnerObj loss x +
        (1 / (2 * lam * (m : ℝ))) * ∑ i : Fin m, (loss i x - chiSqDROInnerObj loss x) ^ 2 := by
  rw [chiSqDRORepairedCompositeObj_eq_sub, chiSqDROCompositeObj_eq_neg_empVar hm loss hlam x]
  ring

/-- Variational upper bound for $\chi^2$-regularized DRO across `StdSimplex ℝ (Fin m)` in terms of
`chiSqDRORepairedCompositeObj`. -/
theorem generalDROInnerObj_chiSq_le_repaired {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (w : StdSimplex ℝ (Fin m)) :
    generalDROInnerObj (fun i ↦ loss i x) lam chiSqDivergenceUniform (fun i ↦ w.weights i) ≤
      chiSqDRORepairedCompositeObj loss lam x := by
  rw [chiSqDRORepairedCompositeObj_eq_sub]
  exact generalDROInnerObj_chiSq_le hm loss hlam x w

@[simp]
theorem chiSqDROOptSimplex_weights {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin m, chiSqDROInnerObj loss x - loss i x ≤ lam) (i : Fin m) :
    (chiSqDROOptSimplex hm loss hlam x hdom).weights i = chiSqDROOptWeights loss lam x i := by rfl

/-- When $\lambda > 0$ satisfies $\bar{\ell}(x) - \ell_i(x) \le \lambda$ for every $i$, the valid
simplex point `chiSqDROOptSimplex` attains `chiSqDRORepairedCompositeObj` on
`StdSimplex ℝ (Fin m)`. -/
theorem generalDROInnerObj_chiSq_optSimplex_eq_repaired {m d : ℕ} (hm : 0 < m)
    (loss : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin m, chiSqDROInnerObj loss x - loss i x ≤ lam) :
    generalDROInnerObj (fun i ↦ loss i x) lam chiSqDivergenceUniform
        (fun i ↦ (chiSqDROOptSimplex hm loss hlam x hdom).weights i) =
      chiSqDRORepairedCompositeObj loss lam x := by
  rw [chiSqDRORepairedCompositeObj_eq_sub]
  exact generalDROInnerObj_chiSq_opt_eq hm loss hlam.ne' x

/-- Exact representation of the distributed $K$-client repaired $\chi^2$-DRO objective as an
instance of `fedCompositeObj` with $d_g = 1$,
$h_k = \mathrm{chiSqDRORepairedNonCompObj}(\ell_k, \lambda)$, $f(y) = y_0 - y_0^2 / (2\lambda)$,
and $g_k(x) = \mathrm{chiSqDROInnerObj}(\ell_k, x)$. -/
theorem chiSqDRORepairedCompositeObj_eq_fedCompositeObj {K m_loc d : ℕ}
    (loss : Fin K → Fin m_loc → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * lam * ((K * m_loc : ℕ) : ℝ))) *
        (∑ k : Fin K, ∑ i : Fin m_loc, (loss k i x) ^ 2) +
      chiSqDRORepairedOuterObj lam (((K * m_loc : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i : Fin m_loc, loss k i x) =
    fedCompositeObj
      (fun k z ↦ chiSqDRORepairedNonCompObj (loss k) lam z)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ chiSqDRORepairedOuterObj lam (y 0))
      (fun k z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ chiSqDROInnerObj (loss k) z)) x := by
  have hIn := (chiSqDROCompositeObj_clientAverage_eq loss lam x).1
  have hNon : (K : ℝ)⁻¹ * ∑ k : Fin K, chiSqDRORepairedNonCompObj (loss k) lam x =
      (1 / (2 * lam * ((K * m_loc : ℕ) : ℝ))) *
        ∑ k : Fin K, ∑ i : Fin m_loc, (loss k i x) ^ 2 := by
    simp only [chiSqDRORepairedNonCompObj, ← Finset.mul_sum, Nat.cast_mul]; ring
  rw [fedCompositeObj_def, globalNonCompObj_def, hNon, globalInnerObj_def,
    clientAverage_euclidean_apply]
  congr 2
  exact hIn.symm

/-- For $m = 2$, $d = 1$, $\lambda = 1 > 0$, and the smooth loss family $\ell_0(x) = 2$,
$\ell_1(x) = 1$ (which satisfies $\bar{\ell}(0) - \ell_i(0) \le 1$ for every $i$), there exists an
optimal weight vector $w^* \in P_2$ maximizing `generalDROInnerObj` over `StdSimplex ℝ (Fin 2)`
with optimal value `chiSqDRORepairedCompositeObj` equal to $13/8$, strictly exceeding
`chiSqDROCompositeObj` equal to $-1/8$. -/
theorem chiSqDROCompositeObj_unrepaired_counterexample :
    let loss : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ ↦ if i = 0 then 2 else 1
    (∀ i : Fin 2, Differentiable ℝ (loss i)) ∧
      (∀ i : Fin 2, chiSqDROInnerObj loss 0 - loss i 0 ≤ 1) ∧
      chiSqDROCompositeObj loss 1 0 = -1 / 8 ∧
      chiSqDRORepairedCompositeObj loss 1 0 = 13 / 8 ∧
      ∃ w_star : StdSimplex ℝ (Fin 2),
        (∀ w : StdSimplex ℝ (Fin 2),
          generalDROInnerObj (fun i ↦ loss i 0) 1 chiSqDivergenceUniform (fun i ↦ w.weights i) ≤
            generalDROInnerObj (fun i ↦ loss i 0) 1 chiSqDivergenceUniform
              (fun i ↦ w_star.weights i)) ∧
        generalDROInnerObj (fun i ↦ loss i 0) 1 chiSqDivergenceUniform
            (fun i ↦ w_star.weights i) = chiSqDRORepairedCompositeObj loss 1 0 ∧
        chiSqDROCompositeObj loss 1 0 <
          generalDROInnerObj (fun i ↦ loss i 0) 1 chiSqDivergenceUniform
            (fun i ↦ w_star.weights i) := by
  intro loss
  have hinner : chiSqDROInnerObj loss 0 = 3 / 2 := by
    unfold chiSqDROInnerObj
    rw [Fin.sum_univ_two]
    dsimp [loss]
    norm_num
  have hdom : ∀ i : Fin 2, chiSqDROInnerObj loss 0 - loss i 0 ≤ 1 := by
    intro i
    rw [hinner]
    fin_cases i <;> dsimp [loss] <;> norm_num
  have hunrep : chiSqDROCompositeObj loss 1 0 = -1 / 8 := by
    unfold chiSqDROCompositeObj chiSqDRONonCompObj chiSqDROOuterObj
    rw [Fin.sum_univ_two, hinner]
    dsimp [loss]
    norm_num
  have hrep : chiSqDRORepairedCompositeObj loss 1 0 = 13 / 8 := by
    rw [chiSqDRORepairedCompositeObj_eq_sub, hinner, hunrep]
    norm_num
  have hm : 0 < 2 := by decide
  refine ⟨fun _ ↦ differentiable_const _, hdom, hunrep, hrep,
    chiSqDROOptSimplex hm loss zero_lt_one 0 hdom, ?_⟩
  have hopt : generalDROInnerObj (fun i ↦ loss i 0) 1 chiSqDivergenceUniform
      (fun i ↦ (chiSqDROOptSimplex hm loss zero_lt_one 0 hdom).weights i) =
      chiSqDRORepairedCompositeObj loss 1 0 :=
    generalDROInnerObj_chiSq_optSimplex_eq_repaired hm loss zero_lt_one 0 hdom
  refine ⟨fun w ↦ ?_, hopt, ?_⟩
  · rw [hopt]
    exact generalDROInnerObj_chiSq_le_repaired hm loss zero_lt_one 0 w
  · linarith [hopt, hunrep, hrep]

/-- Non-constant smooth counterexample establishing that Eq. (5) (`chiSqDROCompositeObj`) is not
even minimization-equivalent ($\arg\min_x$-equivalent) to the $\chi^2$-regularized DRO problem
Eq. (3): for $m = 2$, $d = 1$, $\lambda = 1$, and smooth losses $\ell_0(x) = x_0^2$,
$\ell_1(x) = 0$, the point $x = 0$ is the unique global minimizer of the true $\chi^2$-DRO
objective (`chiSqDRORepairedCompositeObj`, attaining $0$ at $0$ and $5/8 > 0$ at $x_1 = (1)$),
whereas Eq. (5) evaluates to $-1/8 < 0$ at $x_1 = (1)$, strictly below its value $0$ at $0$. -/
theorem chiSqDROCompositeObj_argmin_counterexample :
    let loss : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ if i = 0 then (x 0) ^ 2 else 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    (∀ i : Fin 2, Differentiable ℝ (loss i)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        chiSqDRORepairedCompositeObj loss 1 0 ≤ chiSqDRORepairedCompositeObj loss 1 x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        chiSqDRORepairedCompositeObj loss 1 x = chiSqDRORepairedCompositeObj loss 1 0 → x = 0) ∧
      (∀ i : Fin 2, chiSqDROInnerObj loss x₁ - loss i x₁ ≤ 1) ∧
      chiSqDRORepairedCompositeObj loss 1 0 < chiSqDRORepairedCompositeObj loss 1 x₁ ∧
      chiSqDROCompositeObj loss 1 x₁ < chiSqDROCompositeObj loss 1 0 := by
  intro loss x₁
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (loss i) := by
    intro i
    fin_cases i
    · intro x
      have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.differentiableAt
      have heq : loss 0 = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) *
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) := by
        ext y; simp [loss, pow_two]
      change DifferentiableAt ℝ (loss 0) x
      rw [heq]
      exact hproj.mul hproj
    · dsimp [loss]
      exact differentiable_const 0
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), chiSqDROInnerObj loss x = (x 0) ^ 2 / 2 := by
    intro x
    unfold chiSqDROInnerObj
    rw [Fin.sum_univ_two]
    dsimp [loss]
    ring
  have hrep : ∀ x : EuclideanSpace ℝ (Fin 1),
      chiSqDRORepairedCompositeObj loss 1 x = (x 0) ^ 2 / 2 + (x 0) ^ 4 / 8 := by
    intro x
    rw [chiSqDRORepairedCompositeObj_eq_add_empVar (by decide) loss one_ne_zero,
      Fin.sum_univ_two, hinner x]
    dsimp [loss]
    ring
  have hunrep : ∀ x : EuclideanSpace ℝ (Fin 1),
      chiSqDROCompositeObj loss 1 x = -((x 0) ^ 4 / 8) := by
    intro x
    rw [chiSqDROCompositeObj_eq_neg_empVar (by decide) loss one_ne_zero,
      Fin.sum_univ_two, hinner x]
    dsimp [loss]
    ring
  have hx1_0 : x₁ 0 = 1 := rfl
  refine ⟨hdiff, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hrep 0, hrep x]
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h0]
    nlinarith [sq_nonneg (x 0), sq_nonneg ((x 0) ^ 2)]
  · intro x hx
    rw [hrep x, hrep 0] at hx
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h0] at hx
    have hx0 : x 0 = 0 := by
      have hsq : (x 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg ((x 0) ^ 2)]
      exact sq_eq_zero_iff.mp hsq
    ext i
    fin_cases i
    exact hx0
  · intro i
    rw [hinner x₁, hx1_0]
    fin_cases i <;> simp [loss, hx1_0] <;> norm_num
  · rw [hrep 0, hrep x₁, hx1_0]
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h0]
    norm_num
  · rw [hunrep x₁, hunrep 0, hx1_0]
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    rw [h0]
    norm_num

end Papers.arxiv_2311_12652

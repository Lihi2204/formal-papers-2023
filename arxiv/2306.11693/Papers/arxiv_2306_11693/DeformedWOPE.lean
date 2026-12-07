module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11693.OPEContourKernel

/-!
# Singular OPE of the Deformed $\widetilde{W}_{1+\infty}$ Algebra

This module constructs the mixed antiholomorphic differential operator corresponding to the
homogeneous symbol polynomial $M(q_1, q_2, m, n, p)$ and the singular operator product expansion
of $\widetilde{W}_{1+\infty}$ currents (`arXiv:2306.11693v2`) under standard Lean axioms,
proving the 2D contour commutator identities across both the origin-centered contour regime
($m + q_1 \le 0$) and the radial-ordered contour regime around $\bar w$ (valid uniformly for all
integer and half-integer conformal weights with $m + q_1, n + q_2 \in \mathbb{Z}$), together with
invariance under holomorphic regular remainders, the explicit $p = 1$ undeformed $w_{1+\infty}$ OPE
formula, the MHV-wedge counterexample for origin-centered contours, and joint-hypothesis
non-vacuity witnesses in both contour regimes.

## Main declarations

* `Papers.arxiv_2306_11693.symbolMDiffOp`, `Papers.arxiv_2306_11693.symbolMDiffOp_exp`: mixed
  antiholomorphic differential operator corresponding to `symbolM` and its eigenvalue identity on
  plane waves $\exp(\alpha u + \beta v)$.
* `Papers.arxiv_2306_11693.wOPESingularTerm`, `Papers.arxiv_2306_11693.wOPESingular`:
  single-order and summed singular OPE kernels of $\widetilde{W}_{1+\infty}$ currents.
* `Papers.arxiv_2306_11693.twoDCommutatorZero_wOPESingularTerm_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_wOPESingular_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_eq_zero_of_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_wOPESingular_add_regular`: origin-centered 2D
  commutator evaluation for $k_1 \le 0$ and vanishing of remainders holomorphic in $z$ on
  $\overline{B}(w, R_z)$.
* `Papers.arxiv_2306_11693.twoDCommutatorRadial_wOPESingularTerm_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_wOPESingular_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_neg_wOPESingular_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_eq_zero_of_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_wOPESingular_add_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_neg_wOPESingular_add_regular`: radial-ordered 2D
  commutator evaluations valid uniformly for all $k_1, k_2 \in \mathbb{Z}$ (including the MHV
  wedge $|m| \le q_1 - 1$) and vanishing of holomorphic remainders.
* `Papers.arxiv_2306_11693.twoDCommutatorZero_wOPESingular_intModes`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_wOPESingular_intModes`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_neg_wOPESingular_intModes`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_neg_wOPESingular_halfIntModes`: integer-mode
  specializations for $q_1, q_2, m, n \in \mathbb{Z}$ and half-integer weight/mode specialization
  for $q_1, q_2, m, n \in \mathbb{Z} + \frac{1}{2}$.
* `Papers.arxiv_2306_11693.wOPESingularTerm_one_eq`: explicit $p = 1$ undeformed $w_{1+\infty}$
  OPE formula.
* `Papers.arxiv_2306_11693.twoDCommutatorZero_wOPESingular_eq_zero_of_pos`,
  `Papers.arxiv_2306_11693.wOPESingular_zeroContour_wedge_counterexample`: vanishing of the
  origin-centered 2D commutator for $k_1 \ge 1$ and explicit counterexample at
  $q_1 = q_2 = 1$, $m = n = 0$, $p = 0$.
* `Papers.arxiv_2306_11693.twoDCommutatorZero_wOPESingular_nonempty`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_wOPESingular_nonempty`: unconditional
  joint-hypothesis non-vacuity witnesses for the origin-centered ($k_1 \le 0$) and radial-ordered
  MHV-wedge ($|m| \le q_1 - 1$, $k_1 \ge 1$) commutator theorems.

## Source correspondence

* Section 3.2 Equations `(3.9)`--`(3.10)` (`arXiv:2306.11693v2`, lines 304--325): `symbolMDiffOp`,
  `symbolMDiffOp_exp`.
* Section 3.2 Theorem 3.4 `\label{th-OPE-W}`, Equation `(3.11)` (`\eqref{th-OPE-W-eq}`,
  `arXiv:2306.11693v2`, lines 328--349): `wOPESingularTerm`, `wOPESingular`,
  `wOPESingularTerm_one_eq`, `twoDCommutatorZero_wOPESingular_add_regular`,
  `twoDCommutatorRadial_wOPESingular_add_regular`,
  `twoDCommutatorRadial_neg_wOPESingular_add_regular`,
  `twoDCommutatorRadial_neg_wOPESingular_halfIntModes`.
* Section 3.2 Theorem 3.4 proof steps `(3.11)`--`(3.22)` (`\eqref{W-curr-commutator-2}`,
  `\eqref{theorem-integral-part}`, `\eqref{th-w-fourier-decomp}`, `\eqref{th-elementary-formula}`,
  `\eqref{th-w-derivative}`, `\eqref{th-integral-over-w-bar}`, `\eqref{th-integral-over-z}`,
  `\eqref{th-together}`, `\eqref{th-symbol1}`, `\eqref{th-symbol2}`, `arXiv:2306.11693v2`,
  lines 350--485): `twoDCommutatorZero_wOPESingularTerm_eq`,
  `twoDCommutatorZero_wOPESingular_eq`, `twoDCommutatorRadial_wOPESingularTerm_eq`,
  `twoDCommutatorRadial_wOPESingular_eq`, `twoDCommutatorRadial_neg_wOPESingular_eq`,
  `twoDCommutatorZero_wOPESingular_intModes`, `twoDCommutatorRadial_wOPESingular_intModes`,
  `twoDCommutatorRadial_neg_wOPESingular_intModes`.

## Formalization Notes

* Section 2 `\label{definition-2D-commutator}` and Section 3.2 `\label{th-OPE-W}`
  (`\eqref{theorem-integral-part}`--`\eqref{th-together}`, `arXiv:2306.11693v2`, lines 184--194
  and 350--485): evaluating the inner $\bar z$ contour around $0$ with
  $0 < \varepsilon_1 < \varepsilon_2$ (`twoDCommutatorZero`) reproduces
  $-\sum_p \frac{\kappa_p}{2} N(q_1, q_2, m, n, p) \widetilde{W}$ for $k_1 = m + q_1 \le 0$, where
  $(-m - q_1) \in \mathbb{N}$ and $\bar z^{k_1 - 1}$ has a pole at $0$. For $k_1 \ge 1$ (which
  includes the MHV wedge $|m| \le q_1 - 1$ whenever $q_1 \ge 1$), the integrand
  $\bar z^{k_1 - 1} (\bar z - \bar w)^{-p + j - 1}$ is holomorphic on
  $\overline{B}(0, \varepsilon_1)$ and `twoDCommutatorZero` vanishes identically
  (`twoDCommutatorZero_wOPESingular_eq_zero_of_pos`), whereas radial-ordered integration around
  $\bar w$ (`twoDCommutatorRadial`) applies uniformly for all $k_1 \in \mathbb{Z}$ and yields
  $+\sum_p \frac{\kappa_p}{2} N(q_1, q_2, m, n, p) \widetilde{W}$, requiring an overall minus sign
  on `wOPESingular` (`twoDCommutatorRadial_neg_wOPESingular_eq`,
  `twoDCommutatorRadial_neg_wOPESingular_add_regular`,
  `wOPESingular_zeroContour_wedge_counterexample`).
-/

@[expose] public section

open Filter Topology MeasureTheory Metric Set Complex

namespace Papers.arxiv_2306_11693

/-! ### Mixed differential symbol operator and singular OPE kernels -/

section SymbolAndOPE

/-- Mixed antiholomorphic differential operator corresponding to the homogeneous symbol polynomial
$M(q_1, q_2, m, n, p)$:
$\sum_{x = 0}^p (-1)^x \binom{p}{x} (2 q_1 - 1 - p)_x [2 q_2 - 2 - x]_{p - x}
\partial_{\bar z}^{p - x} \partial_{\bar w}^x F(\bar z, \bar w)$. -/
noncomputable def symbolMDiffOp (q₁ q₂ : ℂ) (p : ℕ) (F : ℂ → ℂ → ℂ)
    (zBar wBar : ℂ) : ℂ :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
      descPoch (2 * q₂ - 2 - x) (p - x) *
      iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ F u v) wBar) zBar

theorem symbolMDiffOp_def (q₁ q₂ : ℂ) (p : ℕ) (F : ℂ → ℂ → ℂ) (zBar wBar : ℂ) :
    symbolMDiffOp q₁ q₂ p F zBar wBar =
      ∑ x ∈ Finset.range (p + 1),
        (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x) *
          iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ F u v) wBar) zBar :=
  rfl

@[simp, grind =]
theorem symbolMDiffOp_zero (q₁ q₂ : ℂ) (F : ℂ → ℂ → ℂ) (zBar wBar : ℂ) :
    symbolMDiffOp q₁ q₂ 0 F zBar wBar = F zBar wBar := by
  simp [symbolMDiffOp_def]

/-- Action of `symbolMDiffOp` on exponential plane waves $F(u, v) = \exp(\alpha u + \beta v)$:
$M(q_1, q_2, \partial_{\bar z}, \partial_{\bar w}, p) e^{\alpha \bar z + \beta \bar w} =
M(q_1, q_2, \alpha, \beta, p) e^{\alpha \bar z + \beta \bar w}$. -/
theorem symbolMDiffOp_exp (q₁ q₂ α β : ℂ) (p : ℕ) (zBar wBar : ℂ) :
    symbolMDiffOp q₁ q₂ p (fun u v ↦ Complex.exp (α * u + β * v)) zBar wBar =
      symbolM q₁ q₂ α β p * Complex.exp (α * zBar + β * wBar) := by
  rw [symbolMDiffOp_def, symbolM_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdv : ∀ u : ℂ,
      iteratedDeriv x (fun v ↦ Complex.exp (α * u + β * v)) wBar =
        (β ^ x * Complex.exp (β * wBar)) * Complex.exp (α * u) := by
    intro u
    have hexp_v : (fun v : ℂ ↦ Complex.exp (α * u + β * v)) =
        (fun v : ℂ ↦ Complex.exp (α * u) * Complex.exp (β * v)) :=
      funext fun _ ↦ Complex.exp_add _ _
    rw [hexp_v, iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_cexp_const_mul x β) wBar]
    ring
  simp_rw [hdv]
  rw [iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_cexp_const_mul (p - x) α) zBar, Complex.exp_add]
  ring

/-- Single-interaction-order singular OPE kernel of $\widetilde{W}_{1+\infty}$ at order $p$:
$(z - w)^{-1} M(q_1, q_2, \partial_{\bar z}, \partial_{\bar w}, p)
\left(\frac{W_{\mathrm{out}}(w, \bar w)}{\bar z - \bar w}\right)$. -/
noncomputable def wOPESingularTerm (q₁ q₂ : ℂ) (p : ℕ) (W_out : ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) : ℂ :=
  (z - w)⁻¹ * symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out w v / (u - v)) zBar wBar

theorem wOPESingularTerm_def (q₁ q₂ : ℂ) (p : ℕ) (W_out : ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    wOPESingularTerm q₁ q₂ p W_out z zBar w wBar =
      (z - w)⁻¹ * symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out w v / (u - v)) zBar wBar :=
  rfl

@[simp, grind =]
theorem wOPESingularTerm_zero (q₁ q₂ : ℂ) (W_out : ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    wOPESingularTerm q₁ q₂ 0 W_out z zBar w wBar =
      (z - w)⁻¹ * (W_out w wBar / (zBar - wBar)) := by
  simp [wOPESingularTerm_def]

/-- Summed singular OPE kernel of $\widetilde{W}_{1+\infty}$ currents over an interaction-order set
`pSet` with coupling constants `κ` and output currents `W_out`:
$\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2} (z - w)^{-1}
M(q_1, q_2, \partial_{\bar z}, \partial_{\bar w}, p)
\left(\frac{W_{\mathrm{out}, p}(w, \bar w)}{\bar z - \bar w}\right)$. -/
noncomputable def wOPESingular (q₁ q₂ : ℂ) (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (W_out : ℕ → ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) : ℂ :=
  ∑ p ∈ pSet, (κ p / 2) * wOPESingularTerm q₁ q₂ p (W_out p) z zBar w wBar

theorem wOPESingular_def (q₁ q₂ : ℂ) (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (W_out : ℕ → ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar =
      ∑ p ∈ pSet, (κ p / 2) * wOPESingularTerm q₁ q₂ p (W_out p) z zBar w wBar :=
  rfl

@[simp, grind =]
theorem wOPESingular_empty (q₁ q₂ : ℂ) (κ : ℕ → ℂ) (W_out : ℕ → ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) :
    wOPESingular q₁ q₂ ∅ κ W_out z zBar w wBar = 0 := by
  simp [wOPESingular_def]

@[simp]
theorem wOPESingular_singleton (q₁ q₂ : ℂ) (p : ℕ) (κ : ℕ → ℂ)
    (W_out : ℕ → ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    wOPESingular q₁ q₂ {p} κ W_out z zBar w wBar =
      (κ p / 2) * wOPESingularTerm q₁ q₂ p (W_out p) z zBar w wBar := by
  simp [wOPESingular_def]

/-- Explicit $p = 1$ undeformed $w_{1+\infty}$ singular OPE formula: for $\bar z \neq \bar w$ and
$W_{\mathrm{out}}(w, \cdot)$ complex-differentiable at $\bar w$,
$\frac{\kappa}{2}\, \mathrm{wOPESingularTerm}(q_1, q_2, 1, W_{\mathrm{out}}, z, \bar z, w, \bar w)
= (z - w)^{-1} \left(-\frac{\kappa (q_1 + q_2 - 2) W_{\mathrm{out}}(w, \bar w)}
{(\bar z - \bar w)^2} - \frac{\kappa (q_1 - 1) \partial_{\bar w} W_{\mathrm{out}}(w, \bar w)}
{\bar z - \bar w}\right)$. -/
theorem wOPESingularTerm_one_eq (q₁ q₂ κ : ℂ) {W_out : ℂ → ℂ → ℂ} {z zBar w wBar : ℂ}
    (hzBar : zBar ≠ wBar) (hW : DifferentiableAt ℂ (W_out w) wBar) :
    (κ / 2) * wOPESingularTerm q₁ q₂ 1 W_out z zBar w wBar =
      (z - w)⁻¹ *
        (-κ * (q₁ + q₂ - 2) * W_out w wBar / (zBar - wBar) ^ 2 -
          κ * (q₁ - 1) * deriv (W_out w) wBar / (zBar - wBar)) := by
  have hsub_ne : zBar - wBar ≠ 0 := sub_ne_zero.mpr hzBar
  have hd0 : deriv (fun u : ℂ ↦ W_out w wBar / (u - wBar)) zBar =
      -W_out w wBar / (zBar - wBar) ^ 2 := by
    have hfun : (fun u : ℂ ↦ W_out w wBar / (u - wBar)) =
        (fun u : ℂ ↦ W_out w wBar * (u - wBar)⁻¹) :=
      funext fun _ ↦ div_eq_mul_inv _ _
    have hinv := iteratedDeriv_inv_sub_left 1 hzBar
    rw [iteratedDeriv_one] at hinv
    rw [hfun, deriv_const_mul_field, hinv,
      show (zBar - wBar) ^ (-((1 : ℕ) : ℤ) - 1) = ((zBar - wBar) ^ 2)⁻¹ by
        rw [show (-((1 : ℕ) : ℤ) - 1) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]]
    ring
  have hd1 : deriv (fun v : ℂ ↦ W_out w v / (zBar - v)) wBar =
      deriv (W_out w) wBar / (zBar - wBar) + W_out w wBar / (zBar - wBar) ^ 2 := by
    have hfun : (fun v : ℂ ↦ W_out w v / (zBar - v)) =
        W_out w * (fun v : ℂ ↦ (zBar - v)⁻¹) :=
      funext fun _ ↦ div_eq_mul_inv _ _
    have hd_inv : DifferentiableAt ℂ (fun v : ℂ ↦ (zBar - v)⁻¹) wBar :=
      ((differentiableAt_const zBar).sub differentiableAt_id).inv hsub_ne
    rw [hfun, deriv_mul hW hd_inv, deriv_inv_sub_right hzBar,
      show (zBar - wBar) ^ (-2 : ℤ) = ((zBar - wBar) ^ 2)⁻¹ by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]]
    ring
  rw [wOPESingularTerm_def, symbolMDiffOp_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one,
    sub_zero, ascPoch_zero, ascPoch_one, descPoch_zero, descPoch_one,
    iteratedDeriv_zero, iteratedDeriv_one]
  rw [hd0, hd1]
  field_simp [hsub_ne]
  ring

end SymbolAndOPE

/-! ### 2D commutator evaluation of the deformed $\widetilde{W}_{1+\infty}$ singular OPE -/

section CommutatorEvaluation

private lemma contourResidue_symbolMDiffOp_eq_sum {c wBar : ℂ} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ zBar ∈ sphere c R, zBar ≠ 0 ∧ zBar ≠ wBar)
    (q₁ q₂ : ℂ) (k₁ : ℤ) (p : ℕ) {g : ℂ → ℂ} (hg : ContDiffAt ℂ p g wBar) :
    CircleIntegrable
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        symbolMDiffOp q₁ q₂ p (fun u v ↦ g v / (u - v)) zBar wBar) c R ∧
    contourResidue c R
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        symbolMDiffOp q₁ q₂ p (fun u v ↦ g v / (u - v)) zBar wBar) =
      ∑ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x)) *
          contourResidue c R
            (fun zBar ↦ zBar ^ (k₁ - 1) *
              iteratedDeriv (p - x)
                (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar) := by
  have hci : ∀ x ∈ Finset.range (p + 1),
      CircleIntegrable
        (fun zBar ↦ ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x)) *
          (zBar ^ (k₁ - 1) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar)) c R := fun x hx ↦ by
    have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact circleIntegrable_const_mul _
      (contourResidue_mixedIteratedDeriv_eq_sum hR hsep k₁ hxp (hg.of_le (by exact_mod_cast hxp))).1
  have hcongr : EqOn
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        symbolMDiffOp q₁ q₂ p (fun u v ↦ g v / (u - v)) zBar wBar)
      (fun zBar ↦ ∑ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x)) *
          (zBar ^ (k₁ - 1) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar))
      (sphere c R) := by
    intro zBar _; dsimp only; rw [symbolMDiffOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨circleIntegrable_congr hR.le hcongr.symm (CircleIntegrable.fun_sum _ hci), ?_⟩
  rw [contourResidue_congr hR.le hcongr, contourResidue_finset_sum _ c R _ hci]
  exact Finset.sum_congr rfl fun _ _ ↦ contourResidue_const_mul _ _ _ _

private noncomputable def laurentInnerPoly (q₁ q₂ m : ℂ) (k₁ : ℤ) (p : ℕ)
    (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ) (wBar : ℂ) : ℂ :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
      ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) *
      ((-1 : ℂ) ^ x * ∑ r ∈ modeSet,
        descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r * wBar ^ (k₁ - p - 1 - r))

private lemma inner_symbolMDiffOp_gen {c wBar : ℂ} {R : ℝ} (hR : 0 < R)
    (hw0 : wBar ≠ 0) (hsep : ∀ zBar ∈ sphere c R, zBar ≠ 0 ∧ zBar ≠ wBar)
    (q₁ q₂ m : ℂ) (k₁ : ℤ) (hm : m + q₁ = (k₁ : ℂ)) (sgn : ℂ)
    (hpole : ∀ r : ℕ,
      contourResidue c R (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
        sgn * ((descPoch ((k₁ : ℂ) - 1) r / (r.factorial : ℂ)) * wBar ^ (k₁ - 1 - (r : ℤ))))
    (p : ℕ) (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ)
    {g : ℂ → ℂ} (hg : ∀ v ≠ 0, g v = ∑ r ∈ modeSet, W_shifted r * v ^ (-r)) :
    contourResidue c R
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          symbolMDiffOp q₁ q₂ p (fun u v ↦ g v / (u - v)) zBar wBar) =
      sgn * laurentInnerPoly q₁ q₂ m k₁ p modeSet W_shifted wBar := by
  rw [(contourResidue_symbolMDiffOp_eq_sum hR hsep q₁ q₂ k₁ p
    (contDiffAt_laurentModeSum_of_eq hw0 p hg)).2, laurentInnerPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [(contourResidue_mixedIteratedDeriv_eq_sum hR hsep k₁ hxp
    (contDiffAt_laurentModeSum_of_eq hw0 x hg)).2]
  have hderiv_g : ∀ j ∈ Finset.range (x + 1),
      iteratedDeriv j g wBar =
        iteratedDeriv j (fun v ↦ ∑ r ∈ modeSet, W_shifted r * v ^ (-r)) wBar := fun j _ ↦ by
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v hv using hg v hv
  have hterm : ∀ j ∈ Finset.range (x + 1),
      ((-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
        iteratedDeriv j g wBar) *
        contourResidue c R
          (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(((p - j : ℕ) : ℤ)) - 1)) =
      (sgn * (-1 : ℂ) ^ (p - x) * descPoch ((k₁ : ℂ) - 1) (p - x)) *
        ((x.choose j : ℂ) * iteratedDeriv j (fun v ↦ ∑ r ∈ modeSet, W_shifted r * v ^ (-r)) wBar *
          iteratedDeriv (x - j) (fun v : ℂ ↦ v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar) := by
    intro j hj
    have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hpole (p - j), iteratedDeriv_zpow _ (x - j) hw0, ← descPoch_def, hderiv_g j hj,
      show p - j = (p - x) + (x - j) by omega, descPoch_add_right,
      show k₁ - 1 - (((p - x + (x - j)) : ℕ) : ℤ) =
        k₁ + (x : ℤ) - (p : ℤ) - 1 - ((x - j : ℕ) : ℤ) by omega,
      show ((k₁ + (x : ℤ) - (p : ℤ) - 1 : ℤ) : ℂ) = (k₁ : ℂ) - 1 - ((p - x : ℕ) : ℂ) by
        rw [Nat.cast_sub hxp]; push_cast; ring]
    have hfac_pj : ((((p - x) + (x - j)).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_pj]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcd2 : ContDiffAt ℂ x (fun v : ℂ ↦ v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar :=
    (AnalyticAt.zpow analyticAt_id hw0).contDiffAt
  have hmul_deriv := iteratedDeriv_mul (contDiffAt_laurentModeSum modeSet W_shifted hw0 x) hcd2
  change iteratedDeriv x (fun v : ℂ ↦ (∑ r ∈ modeSet, W_shifted r * v ^ (-r)) *
      v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar =
    ∑ i ∈ Finset.range (x + 1),
      (x.choose i : ℂ) * iteratedDeriv i (fun v ↦ ∑ r ∈ modeSet, W_shifted r * v ^ (-r)) wBar *
        iteratedDeriv (x - i) (fun v ↦ v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar at hmul_deriv
  rw [← hmul_deriv, iteratedDeriv_laurentMode_mul modeSet W_shifted k₁ p x hw0, hm]
  let S := ∑ r ∈ modeSet,
    descPoch (k₁ + (x : ℤ) - (p : ℤ) - 1 - r : ℂ) x * W_shifted r *
      wBar ^ (k₁ - (p : ℤ) - 1 - r)
  change ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - (p : ℂ)) x *
      descPoch (2 * q₂ - 2 - (x : ℂ)) (p - x)) *
      (sgn * (-1 : ℂ) ^ (p - x) * descPoch ((k₁ : ℂ) - 1) (p - x) * S) =
    sgn * ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - (x : ℂ)) (p - x) *
      ascPoch (2 * q₁ - 1 - (p : ℂ)) x * descPoch ((k₁ : ℂ) - 1) (p - x) * ((-1 : ℂ) ^ x * S))
  ring

private lemma circleIntegrable_laurentInnerTerm {ε₂ : ℝ} (hε₂ : 0 < ε₂) (q₁ q₂ m : ℂ)
    (k₁ k₂ : ℤ) (p x : ℕ) (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ) :
    CircleIntegrable
      (fun wBar ↦
        ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
          ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x) *
          (wBar ^ (k₂ - 1) * ∑ r ∈ modeSet,
            descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r *
              wBar ^ (k₁ - p - 1 - r))) 0 ε₂ := by
  have hci_sum : CircleIntegrable
      (fun wBar ↦ ∑ r ∈ modeSet,
        (descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r) *
          wBar ^ (k₁ + k₂ - (p : ℤ) - 2 - r)) 0 ε₂ :=
    CircleIntegrable.fun_sum _ fun _ _ ↦ ContinuousOn.circleIntegrable hε₂.le
      (continuousOn_const.mul fun _ hw ↦ (continuousAt_id.zpow₀ _
        (Or.inl (ne_zero_of_mem_sphere_zero_real hε₂ hw))).continuousWithinAt)
  let A_coeff : ℂ := (-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
    ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x
  refine circleIntegrable_congr hε₂.le (fun wBar hwBar ↦ ?_)
    (circleIntegrable_const_mul A_coeff hci_sum)
  dsimp only [A_coeff]
  have hw0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
  have hinner_eq :
      wBar ^ (k₂ - 1) * ∑ r ∈ modeSet,
          descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r * wBar ^ (k₁ - p - 1 - r) =
        ∑ r ∈ modeSet,
          descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r *
            wBar ^ (k₁ + k₂ - (p : ℤ) - 2 - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow : wBar ^ (k₂ - 1) * wBar ^ (k₁ - (p : ℤ) - 1 - r) =
        wBar ^ (k₁ + k₂ - (p : ℤ) - 2 - r) := by
      rw [← zpow_add₀ hw0]
      congr 1
      omega
    rw [← hpow]
    ring
  rw [hinner_eq, Finset.mul_sum]

private lemma circleIntegrable_laurentInnerPoly {ε₂ : ℝ} (hε₂ : 0 < ε₂) (q₁ q₂ m : ℂ)
    (k₁ k₂ : ℤ) (p : ℕ) (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ) (c : ℂ) :
    CircleIntegrable
      (fun wBar ↦ c * (wBar ^ (k₂ - 1) *
        laurentInnerPoly q₁ q₂ m k₁ p modeSet W_shifted wBar)) 0 ε₂ := by
  refine circleIntegrable_const_mul c
    (circleIntegrable_congr hε₂.le (fun wBar _ ↦ ?_)
      (CircleIntegrable.fun_sum (Finset.range (p + 1)) fun x _ ↦
        circleIntegrable_laurentInnerTerm hε₂ q₁ q₂ m k₁ k₂ p x modeSet W_shifted))
  dsimp only [laurentInnerPoly]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun (x : ℕ) _ ↦ by ring

private lemma middle_wBar_structureN {ε₂ : ℝ} (hε₂ : 0 < ε₂) (q₁ q₂ m n : ℂ) (k₁ k₂ : ℤ)
    (hn : n + q₂ = (k₂ : ℂ)) (p : ℕ) (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ)
    (hr_mem : k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet) :
    contourResidue 0 ε₂
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          laurentInnerPoly q₁ q₂ m k₁ p modeSet W_shifted wBar) =
      structureN q₁ q₂ m n p * W_shifted (k₁ + k₂ - 1 - (p : ℤ)) := by
  have hcongr : EqOn
      (fun wBar ↦ wBar ^ (k₂ - 1) * laurentInnerPoly q₁ q₂ m k₁ p modeSet W_shifted wBar)
      (fun wBar ↦ ∑ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
          ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x) *
          (wBar ^ (k₂ - 1) * ∑ r ∈ modeSet,
            descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r *
              wBar ^ (k₁ - p - 1 - r)))
      (sphere 0 ε₂) := by
    intro wBar _; dsimp only [laurentInnerPoly]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [contourResidue_congr hε₂.le hcongr,
    contourResidue_finset_sum _ 0 ε₂ _ (fun x _ ↦
      circleIntegrable_laurentInnerTerm hε₂ q₁ q₂ m k₁ k₂ p x modeSet W_shifted),
    structureN_eq_structureNAlt, structureNAlt_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [contourResidue_const_mul]
  have hcongr_r : EqOn
      (fun wBar ↦ wBar ^ (k₂ - 1) *
        ∑ r ∈ modeSet,
          descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r * wBar ^ (k₁ - p - 1 - r))
      (fun wBar ↦ ∑ r ∈ modeSet,
        (descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r) * wBar ^ (k₁ + k₂ - p - 2 - r))
      (sphere 0 ε₂) := by
    intro wBar hwBar; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm, ← zpow_add₀ (ne_zero_of_mem_sphere_zero_real hε₂ hwBar),
      show (k₂ - 1) + (k₁ - (p : ℤ) - 1 - r) = k₁ + k₂ - (p : ℤ) - 2 - r by omega]
  rw [contourResidue_congr hε₂.le hcongr_r, contourResidue_sum_zpow _ _ _ hε₂]
  let r₀ : ℤ := k₁ + k₂ - 1 - (p : ℤ)
  rw [Finset.sum_eq_single r₀]
  · rw [ite_eq_left (by omega : k₁ + k₂ - (p : ℤ) - 2 - r₀ = -1)]
    have hdp_eq : descPoch (k₁ + x - p - 1 - r₀ : ℂ) x = descPoch ((x : ℂ) - n - q₂) x := by
      congr 1; dsimp [r₀]; push_cast; rw [← hn]; ring
    rw [hdp_eq, descPoch_sub_self_left n q₂ x]
    calc
      ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
          ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x) *
          ((-1 : ℂ) ^ x * descPoch (n + q₂ - 1) x * W_shifted r₀)
        = ((-1 : ℂ) ^ x * (-1 : ℂ) ^ x) *
            ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
              ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) *
              descPoch (n + q₂ - 1) x * W_shifted r₀) := by ring
      _ = _ := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · intro r _ hne
    exact ite_eq_right fun heq ↦ hne (by dsimp [r₀]; omega)
  · exact fun hnot ↦ absurd hr_mem hnot

private lemma commutatorGen_wOPESingular_add_regular {R_z R_zBar ε₂ : ℝ}
    (hRz : 0 < R_z) (hRzBar : 0 < R_zBar) (hε₂ : 0 < ε₂)
    (c_zBar : ℂ → ℂ) (hc : Continuous c_zBar)
    (hsep : ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      ∀ zBar ∈ sphere (c_zBar wBar) R_zBar, zBar ≠ 0 ∧ zBar ≠ wBar)
    {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ} (hn : n + q₂ = (k₂ : ℂ)) (sgn : ℂ)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    (h_inner : ∀ p ∈ pSet, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out p w v / (u - v)) zBar wBar) =
        sgn * laurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (fun r ↦ W_shifted p r w) wBar)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧
        q.2.1 ∈ sphere (c_zBar q.2.2) R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (c_zBar wBar) R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    contourResidue w R_z (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          (wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar + R_reg z zBar w wBar)))) =
      sgn * ∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  obtain ⟨hci₁, hci₂, hci₃, hvanish⟩ :=
    regular_triple_integrability_and_vanishing hRz hRzBar.le hε₂ c_zBar hc
      (fun wBar hw zBar hz ↦ (hsep wBar hw zBar hz).1) k₁ k₂ w R_reg hR_cont hR_holo
  let C_sing : ℂ := sgn * ∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
    W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w
  have hsing_inner : ∀ z : ℂ, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable
        (fun zBar ↦ zBar ^ (k₁ - 1) * wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar)
        (c_zBar wBar) R_zBar ∧
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) * wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar) =
      ∑ p ∈ pSet, (sgn * (κ p / 2) * (z - w)⁻¹) *
        laurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (fun r ↦ W_shifted p r w) wBar := by
    intro z wBar hwBar
    have hw0 : wBar ≠ 0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
    have hpull : (fun zBar ↦ zBar ^ (k₁ - 1) * wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar) =
        (fun zBar ↦ ∑ p ∈ pSet, ((κ p / 2) * (z - w)⁻¹) * (zBar ^ (k₁ - 1) *
          symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out p w v / (u - v)) zBar wBar)) := by
      funext zBar; rw [wOPESingular_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [wOPESingularTerm_def]; ring
    have hci_p : ∀ p ∈ pSet, CircleIntegrable
        (fun zBar ↦ ((κ p / 2) * (z - w)⁻¹) * (zBar ^ (k₁ - 1) *
          symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out p w v / (u - v)) zBar wBar))
        (c_zBar wBar) R_zBar := fun p hp ↦
      circleIntegrable_const_mul _
        (contourResidue_symbolMDiffOp_eq_sum hRzBar (hsep wBar hwBar) q₁ q₂ k₁ p
          (contDiffAt_laurentModeSum_of_eq hw0 p (hW p hp))).1
    rw [hpull]
    refine ⟨CircleIntegrable.fun_sum _ hci_p, ?_⟩
    rw [contourResidue_finset_sum pSet (c_zBar wBar) R_zBar _ hci_p]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [contourResidue_const_mul, h_inner p hp wBar hwBar]; ring
  have hcongr_z : EqOn
      (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) *
            (wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar + R_reg z zBar w wBar))))
      (fun z ↦ (z - w)⁻¹ * C_sing +
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue (c_zBar wBar) R_zBar
            (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)))
      (sphere w R_z) := by
    intro z hz; dsimp only
    have hcongr_w : EqOn
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue (c_zBar wBar) R_zBar
            (fun zBar ↦ zBar ^ (k₁ - 1) *
              (wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar + R_reg z zBar w wBar)))
        (fun wBar ↦
          (∑ p ∈ pSet, (sgn * (κ p / 2) * (z - w)⁻¹) *
            (wBar ^ (k₂ - 1) *
              laurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (fun r ↦ W_shifted p r w) wBar)) +
          wBar ^ (k₂ - 1) *
            contourResidue (c_zBar wBar) R_zBar
              (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))
        (sphere 0 ε₂) := by
      intro wBar hwBar; dsimp only
      obtain ⟨hci_s, heq_s⟩ := hsing_inner z wBar hwBar
      have hadd_eq :
          (fun zBar ↦ zBar ^ (k₁ - 1) *
            (wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar + R_reg z zBar w wBar)) =
          (fun zBar ↦ zBar ^ (k₁ - 1) * wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar +
            zBar ^ (k₁ - 1) * R_reg z zBar w wBar) := funext fun _ ↦ mul_add _ _ _
      rw [hadd_eq, contourResidue_add hci_s (hci₁ z hz wBar hwBar), mul_add, heq_s, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hci_p_w : ∀ p ∈ pSet, CircleIntegrable
        (fun wBar ↦ (sgn * (κ p / 2) * (z - w)⁻¹) *
          (wBar ^ (k₂ - 1) *
            laurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (fun r ↦ W_shifted p r w) wBar)) 0 ε₂ :=
      fun p _ ↦ circleIntegrable_laurentInnerPoly hε₂ q₁ q₂ m k₁ k₂ p (modeSet p)
        (fun r ↦ W_shifted p r w) _
    rw [contourResidue_congr hε₂.le hcongr_w,
      contourResidue_add (CircleIntegrable.fun_sum _ hci_p_w) (hci₂ z hz),
      contourResidue_finset_sum pSet 0 ε₂ _ hci_p_w]
    congr 1; dsimp [C_sing]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [contourResidue_const_mul,
      middle_wBar_structureN hε₂ q₁ q₂ m n k₁ k₂ hn p (modeSet p) (fun r ↦ W_shifted p r w)
        (hmem p hp)]
    ring
  have hci_inv_z : CircleIntegrable (fun z ↦ (z - w)⁻¹ * C_sing) w R_z :=
    ContinuousOn.circleIntegrable hRz.le fun z hz ↦
      (((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (ne_center_of_mem_sphere hRz hz))).mul
          continuousAt_const).continuousWithinAt
  rw [contourResidue_congr hRz.le hcongr_z, contourResidue_add hci_inv_z hci₃, hvanish, add_zero,
    contourResidue_mul_const, contourResidue_inv_sub w hRz, one_mul]

/-- Any regular remainder $R_{\mathrm{reg}}(z, \bar z, w, \bar w)$ jointly continuous on the
product of contours $|z - w| = R_z$, $|\bar z| = \varepsilon_1$, $|\bar w| = \varepsilon_2$ and
holomorphic in $z$ on $\overline{B}(w, R_z)$ has vanishing origin-centered 2D commutator for all
integer mode shifts $k_1, k_2 \in \mathbb{Z}$. -/
theorem twoDCommutatorZero_eq_zero_of_regular {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k₁ k₂ : ℤ) (w : ℂ)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ R_reg w = 0 := by
  rw [twoDCommutatorZero_def]
  exact (regular_triple_integrability_and_vanishing hRz hε₁.le hε₂ (fun _ ↦ 0) continuous_const
    (fun _ _ _ hz ↦ ne_zero_of_mem_sphere_zero_real hε₁ hz) k₁ k₂ w R_reg hR_cont hR_holo).2.2.2

/-- Any regular remainder $R_{\mathrm{reg}}(z, \bar z, w, \bar w)$ jointly continuous on the
radial contour domain $|z - w| = R_z$, $|\bar w| = \varepsilon_2$,
$|\bar z - \bar w| = R_{\bar z}$ and holomorphic in $z$ on $\overline{B}(w, R_z)$ has vanishing
radial-ordered 2D commutator for all integer mode shifts $k_1, k_2 \in \mathbb{Z}$. -/
theorem twoDCommutatorRadial_eq_zero_of_regular {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) (k₁ k₂ : ℤ) (w : ℂ)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂ R_reg w = 0 := by
  have hε₂ : 0 < ε₂ := hRzBar.trans hRε
  rw [twoDCommutatorRadial_def]
  exact (regular_triple_integrability_and_vanishing hRz hRzBar.le hε₂ (fun x ↦ x) continuous_id
    (fun wBar hw zBar hz ↦ (sep_sphere_wBar hRzBar
      (by rw [mem_sphere_zero_iff_norm] at hw; linarith) zBar hz).1)
    k₁ k₂ w R_reg hR_cont hR_holo).2.2.2

/-- Invariance of `twoDCommutatorZero` on `wOPESingular` under adding any regular OPE remainder
$R_{\mathrm{reg}}$ holomorphic in $z$ on $\overline{B}(w, R_z)$ and jointly continuous on the
contour spheres, for $k_1 \le 0$. -/
theorem twoDCommutatorZero_wOPESingular_add_regular {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ} (hk₁ : k₁ ≤ 0)
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar +
          R_reg z zBar w' wBar) w =
      -∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  have hε₂ : 0 < ε₂ := hε₁.trans hε₁₂
  rw [twoDCommutatorZero_def, ← neg_one_mul]
  exact commutatorGen_wOPESingular_add_regular hRz hε₁ hε₂ (fun _ ↦ 0) continuous_const
    (fun _ hw ↦ sep_sphere_zero hε₁ (by rw [mem_sphere_zero_iff_norm] at hw; linarith))
    hn (-1) pSet κ w hW hmem
    (fun p hp wBar hw ↦ by
      have hhw : ε₁ < ‖wBar‖ := by rw [mem_sphere_zero_iff_norm] at hw; linarith
      exact inner_symbolMDiffOp_gen hε₁ (ne_zero_of_mem_sphere_zero_real hε₂ hw)
        (sep_sphere_zero hε₁ hhw) q₁ q₂ m k₁ hm (-1)
        (contourResidue_zero_eq_neg_poch hε₁ hhw hk₁) p (modeSet p)
        (fun r ↦ W_shifted p r w) (hW p hp))
    hR_cont hR_holo

/-- Origin-centered summed OPE commutator evaluation: for $0 < R_z$,
$0 < \varepsilon_1 < \varepsilon_2$, integer shifts $k_1 \le 0$ and $k_2 \in \mathbb{Z}$ with
$m + q_1 = k_1$ and $n + q_2 = k_2$, and finite Laurent expansions
$W_{\mathrm{out}, p}(w, \bar w) = \sum_{r \in S_p} W_{p, r}(w) \bar w^{-r}$ ($\bar w \neq 0$)
containing $k_1 + k_2 - 1 - p \in S_p$,
$\mathrm{twoDCommutatorZero}(R_z, \varepsilon_1, \varepsilon_2, k_1, k_2,
\mathrm{wOPESingular}, w) = -\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2}
N(q_1, q_2, m, n, p)\, W_{p, k_1 + k_2 - 1 - p}(w)$. -/
theorem twoDCommutatorZero_wOPESingular_eq {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ} (hk₁ : k₁ ≤ 0)
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ (wOPESingular q₁ q₂ pSet κ W_out) w =
      -∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  simpa only [add_zero] using
    twoDCommutatorZero_wOPESingular_add_regular hRz hε₁ hε₁₂ hk₁ hm hn pSet κ w hW hmem
      (R_reg := fun _ _ _ _ ↦ 0) continuousOn_const (fun _ _ _ _ ↦ differentiableOn_const 0)

/-- Origin-centered single-order OPE commutator evaluation: for $0 < R_z$,
$0 < \varepsilon_1 < \varepsilon_2$, integer shifts $k_1 \le 0$ and $k_2 \in \mathbb{Z}$ with
$m + q_1 = k_1$ and $n + q_2 = k_2$, and a finite Laurent expansion
$W_{\mathrm{out}}(w, \bar w) = \sum_{r \in S} W_r(w) \bar w^{-r}$ ($\bar w \neq 0$) containing
$k_1 + k_2 - 1 - p \in S$, the origin-centered 2D commutator equals
$-N(q_1, q_2, m, n, p)\, W_{k_1 + k_2 - 1 - p}(w)$. -/
theorem twoDCommutatorZero_wOPESingularTerm_eq {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ} (hk₁ : k₁ ≤ 0)
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ)) (p : ℕ)
    {modeSet : Finset ℤ} {W_shifted : ℤ → ℂ → ℂ} {W_out : ℂ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ wBar ≠ 0, W_out w wBar = ∑ r ∈ modeSet, W_shifted r w * wBar ^ (-r))
    (hr_mem : k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ (wOPESingularTerm q₁ q₂ p W_out) w =
      -structureN q₁ q₂ m n p * W_shifted (k₁ + k₂ - 1 - (p : ℤ)) w := by
  have h := twoDCommutatorZero_wOPESingular_eq hRz hε₁ hε₁₂ hk₁ hm hn {p} (fun _ ↦ 2)
    (modeSet := fun _ ↦ modeSet) (W_out := fun _ ↦ W_out) (W_shifted := fun _ ↦ W_shifted) w
    (fun _ _ ↦ hW) (fun q hq ↦ by rwa [Finset.mem_singleton.mp hq])
  have hfn : wOPESingular q₁ q₂ {p} (fun _ ↦ 2) (fun _ ↦ W_out) =
      wOPESingularTerm q₁ q₂ p W_out := by funext z zBar w' wBar; simp
  rw [hfn, Finset.sum_singleton] at h
  simpa [neg_mul] using h

/-- Invariance of `twoDCommutatorRadial` on `wOPESingular` under adding any regular OPE remainder
$R_{\mathrm{reg}}$ holomorphic in $z$ on $\overline{B}(w, R_z)$ and jointly continuous on the
radial contour domain, valid for all $k_1, k_2 \in \mathbb{Z}$. -/
theorem twoDCommutatorRadial_wOPESingular_add_regular {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar +
          R_reg z zBar w' wBar) w =
      ∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  have hε₂ : 0 < ε₂ := hRzBar.trans hRε
  rw [twoDCommutatorRadial_def, ← one_mul (∑ p ∈ pSet, _)]
  exact commutatorGen_wOPESingular_add_regular hRz hRzBar hε₂ (fun x ↦ x) continuous_id
    (fun _ hw ↦ sep_sphere_wBar hRzBar (by rw [mem_sphere_zero_iff_norm] at hw; linarith))
    hn 1 pSet κ w hW hmem
    (fun p hp wBar hw ↦ by
      have hhw : R_zBar < ‖wBar‖ := by rw [mem_sphere_zero_iff_norm] at hw; linarith
      exact inner_symbolMDiffOp_gen hRzBar (ne_zero_of_mem_sphere_zero_real hε₂ hw)
        (sep_sphere_wBar hRzBar hhw) q₁ q₂ m k₁ hm 1
        (fun r ↦ by
          rw [one_mul, contourResidue_wBar_zpow_mul_sub_neg_pow hRzBar hhw (k₁ - 1) r,
            ← descPoch_def, Int.cast_sub, Int.cast_one])
        p (modeSet p) (fun r ↦ W_shifted p r w) (hW p hp))
    hR_cont hR_holo

/-- Invariance of `twoDCommutatorRadial` on the negated singular OPE kernel `-wOPESingular`
under adding any regular OPE remainder $R_{\mathrm{reg}}$ holomorphic in $z$ on
$\overline{B}(w, R_z)$ and jointly continuous on the radial contour domain, valid uniformly for
**all** $k_1, k_2 \in \mathbb{Z}$ (including the entire MHV wedge $|m| \le q_1 - 1$). -/
theorem twoDCommutatorRadial_neg_wOPESingular_add_regular {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ -wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar +
          R_reg z zBar w' wBar) w =
      -∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  have hneg :
      (fun z zBar w' wBar ↦ -wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar +
        R_reg z zBar w' wBar) =
        (fun z zBar w' wBar ↦ (-1 : ℂ) *
          (wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar + (-R_reg z zBar w' wBar))) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by ring
  rw [hneg, twoDCommutatorRadial_const_mul,
    twoDCommutatorRadial_wOPESingular_add_regular hRz hRzBar hRε hm hn pSet κ w hW hmem
      hR_cont.neg (fun wBar hwBar zBar hzBar ↦ (hR_holo wBar hwBar zBar hzBar).neg),
    neg_one_mul]

/-- Radial-ordered summed OPE commutator evaluation: for $0 < R_z$,
$0 < R_{\bar z} < \varepsilon_2$, and **all** integer shifts $k_1, k_2 \in \mathbb{Z}$ with
$m + q_1 = k_1$ and $n + q_2 = k_2$,
$\mathrm{twoDCommutatorRadial}(R_z, R_{\bar z}, \varepsilon_2, k_1, k_2, \mathrm{wOPESingular}, w)
= \sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2} N(q_1, q_2, m, n, p)\,
W_{p, k_1 + k_2 - 1 - p}(w)$. -/
theorem twoDCommutatorRadial_wOPESingular_eq {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂ (wOPESingular q₁ q₂ pSet κ W_out) w =
      ∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  simpa only [add_zero] using
    twoDCommutatorRadial_wOPESingular_add_regular hRz hRzBar hRε hm hn pSet κ w hW hmem
      (R_reg := fun _ _ _ _ ↦ 0) continuousOn_const (fun _ _ _ _ ↦ differentiableOn_const 0)

/-- Radial-ordered single-order OPE commutator evaluation: for $0 < R_z$,
$0 < R_{\bar z} < \varepsilon_2$, arbitrary integer shifts $k_1, k_2 \in \mathbb{Z}$ with
$m + q_1 = k_1$ and $n + q_2 = k_2$, and a finite Laurent expansion
$W_{\mathrm{out}}(w, \bar w) = \sum_{r \in S} W_r(w) \bar w^{-r}$ ($\bar w \neq 0$) containing
$k_1 + k_2 - 1 - p \in S$, the radial-ordered 2D commutator around $\bar w$ equals
$+N(q_1, q_2, m, n, p)\, W_{k_1 + k_2 - 1 - p}(w)$. -/
theorem twoDCommutatorRadial_wOPESingularTerm_eq {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ)) (p : ℕ)
    {modeSet : Finset ℤ} {W_shifted : ℤ → ℂ → ℂ} {W_out : ℂ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ wBar ≠ 0, W_out w wBar = ∑ r ∈ modeSet, W_shifted r w * wBar ^ (-r))
    (hr_mem : k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂ (wOPESingularTerm q₁ q₂ p W_out) w =
      structureN q₁ q₂ m n p * W_shifted (k₁ + k₂ - 1 - (p : ℤ)) w := by
  have h := twoDCommutatorRadial_wOPESingular_eq hRz hRzBar hRε hm hn {p} (fun _ ↦ 2)
    (modeSet := fun _ ↦ modeSet) (W_out := fun _ ↦ W_out) (W_shifted := fun _ ↦ W_shifted) w
    (fun _ _ ↦ hW) (fun q hq ↦ by rwa [Finset.mem_singleton.mp hq])
  have hfn : wOPESingular q₁ q₂ {p} (fun _ ↦ 2) (fun _ ↦ W_out) =
      wOPESingularTerm q₁ q₂ p W_out := by funext z zBar w' wBar; simp
  rw [hfn, Finset.sum_singleton] at h
  simpa using h

/-- Radial-ordered 2D commutator of the negated singular OPE kernel `-wOPESingular`: valid for
**all** integer shifts $k_1, k_2 \in \mathbb{Z}$ (including the entire MHV wedge
$|m| \le q_1 - 1$) and reproducing
$-\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2} N(q_1, q_2, m, n, p)\,
W_{p, k_1 + k_2 - 1 - p}(w)$. -/
theorem twoDCommutatorRadial_neg_wOPESingular_eq {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {modeSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ -wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar) w =
      -∑ p ∈ pSet, (κ p / 2) * structureN q₁ q₂ m n p *
        W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w := by
  have hneg :
      (fun z zBar w' wBar ↦ -wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar) =
        (fun z zBar w' wBar ↦ (-1 : ℂ) * wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by ring
  rw [hneg, twoDCommutatorRadial_const_mul,
    twoDCommutatorRadial_wOPESingular_eq hRz hRzBar hRε hm hn pSet κ w hW hmem, neg_one_mul]

/-! ### Pure integer-mode specializations -/

private def intModeSet (q₁ q₂ : ℤ) (jSet : ℕ → Finset ℤ) (p : ℕ) : Finset ℤ :=
  (jSet p).map (addRightEmbedding (q₁ + q₂ - 1 - (p : ℤ)))

private def intModeShifted (q₁ q₂ : ℤ) (W_mode : ℕ → ℤ → ℂ → ℂ) (p : ℕ) (r : ℤ) (w : ℂ) : ℂ :=
  W_mode p (r - (q₁ + q₂ - 1 - (p : ℤ))) w

private lemma intModes_shift_spec (q₁ q₂ m n : ℤ) (pSet : Finset ℕ)
    {jSet : ℕ → Finset ℤ} {W_out : ℕ → ℂ → ℂ → ℂ} {W_mode : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ j ∈ jSet p, W_mode p j w * wBar ^ (-j - (q₁ + q₂ - 1 - (p : ℤ))))
    (hmem : ∀ p ∈ pSet, m + n ∈ jSet p) :
    (∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar =
        ∑ r ∈ intModeSet q₁ q₂ jSet p, intModeShifted q₁ q₂ W_mode p r w * wBar ^ (-r)) ∧
    (∀ p ∈ pSet, (m + q₁) + (n + q₂) - 1 - (p : ℤ) ∈ intModeSet q₁ q₂ jSet p) ∧
    (∀ p, intModeShifted q₁ q₂ W_mode p ((m + q₁) + (n + q₂) - 1 - (p : ℤ)) w =
      W_mode p (m + n) w) := by
  refine ⟨fun p hp wBar hwBar ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · rw [hW p hp wBar hwBar, intModeSet, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [intModeShifted, addRightEmbedding]
    rw [show j + (q₁ + q₂ - 1 - (p : ℤ)) - (q₁ + q₂ - 1 - (p : ℤ)) = j by omega,
      show -(j + (q₁ + q₂ - 1 - (p : ℤ))) = -j - (q₁ + q₂ - 1 - (p : ℤ)) by omega]
  · rw [intModeSet, Finset.mem_map]
    exact ⟨m + n, hmem p hp, by dsimp [addRightEmbedding]; omega⟩
  · dsimp [intModeShifted]
    exact congrArg (fun k ↦ W_mode p k w) (by omega)

/-- Pure integer-mode specialization of `twoDCommutatorZero_wOPESingular_eq`: for
$q_1, q_2, m, n \in \mathbb{Z}$ with $m + q_1 \le 0$ and Laurent expansions
$W_{\mathrm{out}, p}(w, \bar w) = \sum_{j \in J_p} W_{p, j}(w)
\bar w^{-j - (q_1 + q_2 - 1 - p)}$ ($\bar w \neq 0$) containing $m + n \in J_p$, the
origin-centered 2D commutator equals
$-\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2} N(q_1, q_2, m, n, p)\, W_{p, m + n}(w)$. -/
theorem twoDCommutatorZero_wOPESingular_intModes {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) {q₁ q₂ m n : ℤ} (hmq : m + q₁ ≤ 0)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {jSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_mode : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ j ∈ jSet p, W_mode p j w * wBar ^ (-j - (q₁ + q₂ - 1 - (p : ℤ))))
    (hmem : ∀ p ∈ pSet, m + n ∈ jSet p) :
    twoDCommutatorZero R_z ε₁ ε₂ (m + q₁) (n + q₂)
        (wOPESingular (q₁ : ℂ) (q₂ : ℂ) pSet κ W_out) w =
      -∑ p ∈ pSet, (κ p / 2) * structureN (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) p *
        W_mode p (m + n) w := by
  obtain ⟨hW_s, hmem_s, hidx⟩ := intModes_shift_spec q₁ q₂ m n pSet w hW hmem
  rw [twoDCommutatorZero_wOPESingular_eq hRz hε₁ hε₁₂ hmq
    (by push_cast; rfl) (by push_cast; rfl) pSet κ w hW_s hmem_s]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [hidx p]

/-- Pure integer-mode specialization of `twoDCommutatorRadial_wOPESingular_eq`, valid for **all**
$q_1, q_2, m, n \in \mathbb{Z}$. -/
theorem twoDCommutatorRadial_wOPESingular_intModes {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) (q₁ q₂ m n : ℤ)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {jSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_mode : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ j ∈ jSet p, W_mode p j w * wBar ^ (-j - (q₁ + q₂ - 1 - (p : ℤ))))
    (hmem : ∀ p ∈ pSet, m + n ∈ jSet p) :
    twoDCommutatorRadial R_z R_zBar ε₂ (m + q₁) (n + q₂)
        (wOPESingular (q₁ : ℂ) (q₂ : ℂ) pSet κ W_out) w =
      ∑ p ∈ pSet, (κ p / 2) * structureN (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) p *
        W_mode p (m + n) w := by
  obtain ⟨hW_s, hmem_s, hidx⟩ := intModes_shift_spec q₁ q₂ m n pSet w hW hmem
  rw [twoDCommutatorRadial_wOPESingular_eq hRz hRzBar hRε
    (by push_cast; rfl) (by push_cast; rfl) pSet κ w hW_s hmem_s]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hidx p]

/-- Pure integer-mode specialization of `twoDCommutatorRadial_neg_wOPESingular_eq`, valid for
**all** $q_1, q_2, m, n \in \mathbb{Z}$ (including the entire MHV wedge $|m| \le q_1 - 1$) and
concluding $-\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2} N(q_1, q_2, m, n, p)\, W_{p, m + n}(w)$.
-/
theorem twoDCommutatorRadial_neg_wOPESingular_intModes {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) (q₁ q₂ m n : ℤ)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {jSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_mode : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ j ∈ jSet p, W_mode p j w * wBar ^ (-j - (q₁ + q₂ - 1 - (p : ℤ))))
    (hmem : ∀ p ∈ pSet, m + n ∈ jSet p) :
    twoDCommutatorRadial R_z R_zBar ε₂ (m + q₁) (n + q₂)
        (fun z zBar w' wBar ↦
          -wOPESingular (q₁ : ℂ) (q₂ : ℂ) pSet κ W_out z zBar w' wBar) w =
      -∑ p ∈ pSet, (κ p / 2) * structureN (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) p *
        W_mode p (m + n) w := by
  have hneg :
      (fun z zBar w' wBar ↦ -wOPESingular (q₁ : ℂ) (q₂ : ℂ) pSet κ W_out z zBar w' wBar) =
        (fun z zBar w' wBar ↦
          (-1 : ℂ) * wOPESingular (q₁ : ℂ) (q₂ : ℂ) pSet κ W_out z zBar w' wBar) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by ring
  rw [hneg, twoDCommutatorRadial_const_mul,
    twoDCommutatorRadial_wOPESingular_intModes hRz hRzBar hRε q₁ q₂ m n pSet κ w hW hmem,
    neg_one_mul]

/-- Half-integer weight and mode specialization of
`twoDCommutatorRadial_neg_wOPESingular_add_regular`: for half-integer conformal weights
$q_1 = r_1 + \tfrac{1}{2}$, $q_2 = r_2 + \tfrac{1}{2}$ and half-integer modes
$m = m_0 + \tfrac{1}{2}$, $n = n_0 + \tfrac{1}{2}$ ($r_1, r_2, m_0, n_0 \in \mathbb{Z}$), the
contour exponents $k_1 = m_0 + r_1 + 1$ and $k_2 = n_0 + r_2 + 1$, output conformal weight
$q_1 + q_2 - 1 - p = r_1 + r_2 - p$, and output mode index $m + n = m_0 + n_0 + 1$ are all
integers, and the radial-ordered 2D commutator of `-wOPESingular + R_reg` equals
$-\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2} N(q_1, q_2, m, n, p)\,
W_{p, m_0 + n_0 + 1}(w)$. -/
theorem twoDCommutatorRadial_neg_wOPESingular_halfIntModes {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) (r₁ r₂ m₀ n₀ : ℤ)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {jSet : ℕ → Finset ℤ}
    {W_out : ℕ → ℂ → ℂ → ℂ} {W_mode : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ j ∈ jSet p, W_mode p j w * wBar ^ (-j - (r₁ + r₂ - (p : ℤ))))
    (hmem : ∀ p ∈ pSet, m₀ + n₀ + 1 ∈ jSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ (m₀ + r₁ + 1) (n₀ + r₂ + 1)
        (fun z zBar w' wBar ↦
          -wOPESingular ((r₁ : ℂ) + 1 / 2) ((r₂ : ℂ) + 1 / 2) pSet κ W_out z zBar w' wBar +
            R_reg z zBar w' wBar) w =
      -∑ p ∈ pSet,
        (κ p / 2) *
          structureN ((r₁ : ℂ) + 1 / 2) ((r₂ : ℂ) + 1 / 2)
            ((m₀ : ℂ) + 1 / 2) ((n₀ : ℂ) + 1 / 2) p *
          W_mode p (m₀ + n₀ + 1) w := by
  let modeSet : ℕ → Finset ℤ := fun p ↦ (jSet p).map (addRightEmbedding (r₁ + r₂ - (p : ℤ)))
  let W_shifted : ℕ → ℤ → ℂ → ℂ := fun p r w' ↦ W_mode p (r - (r₁ + r₂ - (p : ℤ))) w'
  have hW_s : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r) := by
    intro p hp wBar hwBar
    rw [hW p hp wBar hwBar]
    dsimp only [modeSet]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [W_shifted, addRightEmbedding]
    rw [show j + (r₁ + r₂ - (p : ℤ)) - (r₁ + r₂ - (p : ℤ)) = j by omega,
      show -(j + (r₁ + r₂ - (p : ℤ))) = -j - (r₁ + r₂ - (p : ℤ)) by omega]
  have hmem_s : ∀ p ∈ pSet, (m₀ + r₁ + 1) + (n₀ + r₂ + 1) - 1 - (p : ℤ) ∈ modeSet p := by
    intro p hp
    dsimp only [modeSet]
    rw [Finset.mem_map]
    exact ⟨m₀ + n₀ + 1, hmem p hp, by dsimp [addRightEmbedding]; omega⟩
  have hm : ((m₀ : ℂ) + 1 / 2) + ((r₁ : ℂ) + 1 / 2) = ((m₀ + r₁ + 1 : ℤ) : ℂ) := by
    push_cast; ring
  have hn : ((n₀ : ℂ) + 1 / 2) + ((r₂ : ℂ) + 1 / 2) = ((n₀ + r₂ + 1 : ℤ) : ℂ) := by
    push_cast; ring
  rw [twoDCommutatorRadial_neg_wOPESingular_add_regular hRz hRzBar hRε hm hn pSet κ w hW_s hmem_s
    hR_cont hR_holo]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [W_shifted]
  rw [show (m₀ + r₁ + 1) + (n₀ + r₂ + 1) - 1 - (p : ℤ) - (r₁ + r₂ - (p : ℤ)) = m₀ + n₀ + 1 by
    omega]

/-! ### Positive-mode vanishing around $0$ and MHV-wedge counterexample -/

/-- When $k_1 \ge 1$ and $0 < \varepsilon_1 < \varepsilon_2$, the inner $\bar z$ integrand of
`twoDCommutatorZero` on `wOPESingular` is holomorphic on $\overline{B}(0, \varepsilon_1)$, so
`twoDCommutatorZero` vanishes identically for all $q_1, q_2 \in \mathbb{C}$, $k_2 \in \mathbb{Z}$,
and smooth output currents $W_{\mathrm{out}}$. -/
theorem twoDCommutatorZero_wOPESingular_eq_zero_of_pos (R_z : ℝ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) (q₁ q₂ : ℂ) {k₁ : ℤ} (hk₁ : 1 ≤ k₁) (k₂ : ℤ)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) {W_out : ℕ → ℂ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ∈ sphere (0 : ℂ) ε₂, ContDiffAt ℂ p (W_out p w) wBar) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ (wOPESingular q₁ q₂ pSet κ W_out) w = 0 := by
  have hε₂ : 0 < ε₂ := hε₁.trans hε₁₂
  obtain ⟨b, hb⟩ : ∃ b : ℕ, k₁ - 1 = (b : ℤ) := ⟨(k₁ - 1).toNat, by omega⟩
  have hmid : ∀ z : ℂ,
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁
          (fun zBar ↦ zBar ^ (k₁ - 1) * wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar)) = 0 := by
    intro z
    refine (contourResidue_congr hε₂.le fun wBar hwBar ↦ ?_).trans (contourResidue_zero 0 ε₂)
    have hhw : ε₁ < ‖wBar‖ := by rw [mem_sphere_zero_iff_norm] at hwBar; linarith
    have hsep := sep_sphere_zero hε₁ hhw
    have hpull : (fun zBar ↦ zBar ^ (k₁ - 1) * wOPESingular q₁ q₂ pSet κ W_out z zBar w wBar) =
        (fun zBar ↦ ∑ p ∈ pSet, ((κ p / 2) * (z - w)⁻¹) * (zBar ^ (k₁ - 1) *
          symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out p w v / (u - v)) zBar wBar)) := by
      funext zBar; rw [wOPESingular_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [wOPESingularTerm_def]; ring
    rw [hpull, contourResidue_finset_sum pSet 0 ε₁ _ (fun p hp ↦
      circleIntegrable_const_mul _
        (contourResidue_symbolMDiffOp_eq_sum hε₁ hsep q₁ q₂ k₁ p (hW p hp wBar hwBar)).1)]
    suffices hp_zero : ∀ p ∈ pSet,
        contourResidue 0 ε₁ (fun zBar ↦ ((κ p / 2) * (z - w)⁻¹) * (zBar ^ (k₁ - 1) *
          symbolMDiffOp q₁ q₂ p (fun u v ↦ W_out p w v / (u - v)) zBar wBar)) = 0 by
      rw [Finset.sum_eq_zero hp_zero, mul_zero]
    intro p hp
    rw [contourResidue_const_mul,
      (contourResidue_symbolMDiffOp_eq_sum hε₁ hsep q₁ q₂ k₁ p (hW p hp wBar hwBar)).2]
    suffices hx_zero : ∀ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x)) *
          contourResidue 0 ε₁
            (fun zBar ↦ zBar ^ (k₁ - 1) *
              iteratedDeriv (p - x)
                (fun u ↦ iteratedDeriv x (fun v ↦ W_out p w v / (u - v)) wBar) zBar) = 0 by
      rw [Finset.sum_eq_zero hx_zero, mul_zero]
    intro x hx
    have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [(contourResidue_mixedIteratedDeriv_eq_sum hε₁ hsep k₁ hxp
      ((hW p hp wBar hwBar).of_le (by exact_mod_cast hxp))).2]
    suffices hj_zero : ∀ j ∈ Finset.range (x + 1),
        ((-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
          iteratedDeriv j (W_out p w) wBar) *
          contourResidue 0 ε₁
            (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(((p - j : ℕ) : ℤ)) - 1)) = 0 by
      rw [Finset.sum_eq_zero hj_zero, mul_zero]
    intro j _
    simp only [hb, contourResidue_zero_nonneg_zpow_mul_sub_neg_pow hε₁ hhw b (p - j), mul_zero]
  rw [twoDCommutatorZero_def]
  simp only [hmid, contourResidue_zero]

/-- Concrete MHV-wedge counterexample at $q_1 = q_2 = 1$, $s_1 = s_2 = 1$, $m = n = 0$, $p = 0$
(so $|m| \le q_1 - 1$, $k_1 = m + q_1 = 1$, $k_2 = n + q_2 = 1$, and $N(1, 1, 0, 0, 0) = 1$):
for any $R_z > 0$, $0 < \varepsilon_1 < \varepsilon_2$, $0 < R_{\bar z} < \varepsilon_2$,
$\kappa_0 \neq 0$, and $W_0(w) \neq 0$:
1. The origin-centered commutator `twoDCommutatorZero` vanishes (`= 0`) and disagrees with
   $-(\kappa_0 / 2) N(1, 1, 0, 0, 0) W_0(w)$;
2. The unnegated radial commutator `twoDCommutatorRadial` evaluates to $+(\kappa_0 / 2) W_0(w)$
   and likewise disagrees with $-(\kappa_0 / 2) N(1, 1, 0, 0, 0) W_0(w)$ by a sign. -/
theorem wOPESingular_zeroContour_wedge_counterexample
    {R_z ε₁ ε₂ R_zBar : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂)
    (hRzBar : 0 < R_zBar) (hRε₂ : R_zBar < ε₂)
    {κ₀ : ℂ} (hκ₀ : κ₀ ≠ 0) {W₀ : ℂ → ℂ} {w : ℂ} (hW₀ : W₀ w ≠ 0) :
    let F := wOPESingular 1 1 {0} (fun _ ↦ κ₀) (fun _ w' wBar ↦ W₀ w' * wBar ^ (-1 : ℤ))
    let rhs := -(κ₀ / 2) * structureN (1 : ℂ) (1 : ℂ) 0 0 0 * W₀ w
    twoDCommutatorZero R_z ε₁ ε₂ 1 1 F w = 0 ∧
      twoDCommutatorZero R_z ε₁ ε₂ 1 1 F w ≠ rhs ∧
      twoDCommutatorRadial R_z R_zBar ε₂ 1 1 F w = (κ₀ / 2) * W₀ w ∧
      twoDCommutatorRadial R_z R_zBar ε₂ 1 1 F w ≠ rhs := by
  have hε₂ : 0 < ε₂ := hε₁.trans hε₁₂
  have hzero :
      twoDCommutatorZero R_z ε₁ ε₂ 1 1
        (wOPESingular 1 1 {0} (fun _ ↦ κ₀) (fun _ w' wBar ↦ W₀ w' * wBar ^ (-1 : ℤ))) w = 0 := by
    refine twoDCommutatorZero_wOPESingular_eq_zero_of_pos R_z hε₁ hε₁₂ 1 1 (by omega) 1 {0}
      (fun _ ↦ κ₀) w fun _ _ _ hwBar ↦ ?_
    exact contDiffAt_const.mul
      (AnalyticAt.zpow analyticAt_id (ne_zero_of_mem_sphere_zero_real hε₂ hwBar)).contDiffAt
  have hrad :
      twoDCommutatorRadial R_z R_zBar ε₂ 1 1
        (wOPESingular 1 1 {0} (fun _ ↦ κ₀) (fun _ w' wBar ↦ W₀ w' * wBar ^ (-1 : ℤ))) w =
      (κ₀ / 2) * W₀ w := by
    have hm : (0 : ℂ) + (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
    have hval := twoDCommutatorRadial_wOPESingular_eq hRz hRzBar hRε₂ hm hm {0} (fun _ ↦ κ₀)
      (modeSet := fun _ ↦ {1}) (W_shifted := fun _ _ w' ↦ W₀ w')
      (W_out := fun _ w' wBar ↦ W₀ w' * wBar ^ (-1 : ℤ)) w
      (fun _ _ _ _ ↦ by simp) (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; norm_num)
    simpa [structureN_zero] using hval
  have hprod_ne : (κ₀ / 2) * W₀ w ≠ 0 := mul_ne_zero (div_ne_zero hκ₀ two_ne_zero) hW₀
  have hrhs_eq : -(κ₀ / 2) * structureN (1 : ℂ) (1 : ℂ) 0 0 0 * W₀ w = -((κ₀ / 2) * W₀ w) := by
    rw [structureN_zero]; ring
  refine ⟨hzero, ?_, hrad, ?_⟩
  · rw [hzero, hrhs_eq]
    exact fun h ↦ hprod_ne (neg_eq_zero.mp h.symm)
  · rw [hrad, hrhs_eq]
    intro h
    have h2 : (2 : ℂ) * ((κ₀ / 2) * W₀ w) = 0 := by linear_combination h
    exact hprod_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-! ### Unconditional joint-hypothesis non-vacuity witnesses -/

/-- Unconditional joint-hypothesis non-vacuity witness for
`twoDCommutatorZero_wOPESingular_add_regular` in the $k_1 \le 0$ regime ($q_1 = q_2 = 2$,
$m = -2$, $n = 0$, $k_1 = 0 \le 0$, $k_2 = 2$, $\mathrm{pSet} = \{0, 1\}$, $\kappa_p = 2$,
nonzero Laurent modes, and nonzero holomorphic remainder $R_{\mathrm{reg}} \equiv 1$). -/
theorem twoDCommutatorZero_wOPESingular_nonempty :
    ∃ (R_z ε₁ ε₂ : ℝ) (q₁ q₂ m n : ℂ) (k₁ k₂ : ℤ)
      (pSet : Finset ℕ) (κ : ℕ → ℂ) (modeSet : ℕ → Finset ℤ)
      (W_out : ℕ → ℂ → ℂ → ℂ) (W_shifted : ℕ → ℤ → ℂ → ℂ) (w : ℂ)
      (R_reg : ℂ → ℂ → ℂ → ℂ → ℂ),
      0 < R_z ∧ 0 < ε₁ ∧ ε₁ < ε₂ ∧ k₁ ≤ 0 ∧
      m + q₁ = (k₁ : ℂ) ∧ n + q₂ = (k₂ : ℂ) ∧
      (∀ p ∈ pSet, ∀ wBar ≠ 0,
        W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r)) ∧
      (∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) ∧
      ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
        {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁} ∧
      (∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
        DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) ∧
      (∃ z zBar w' wBar, R_reg z zBar w' wBar ≠ 0) ∧
      twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂
          (fun z zBar w' wBar ↦ wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar +
            R_reg z zBar w' wBar) w ≠ 0 := by
  refine ⟨1, 1, 2, 2, 2, -2, 0, 0, 2, {0, 1}, fun _ ↦ 2, fun _ ↦ {0, 1},
    fun _ _ wBar ↦ ∑ r ∈ ({0, 1} : Finset ℤ), (1 : ℂ) * wBar ^ (-r),
    fun _ _ _ ↦ 1, 0, fun _ _ _ _ ↦ 1,
    by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num,
    fun _ _ _ _ ↦ rfl, ?_, continuousOn_const, fun _ _ _ _ ↦ differentiableOn_const 1,
    ⟨0, 0, 0, 0, one_ne_zero⟩, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl <;> norm_num
  · have hev := twoDCommutatorZero_wOPESingular_add_regular
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (by omega : (0 : ℤ) ≤ 0) (by norm_num : (-2 : ℂ) + 2 = ((0 : ℤ) : ℂ))
      (by norm_num : (0 : ℂ) + 2 = ((2 : ℤ) : ℂ))
      ({0, 1} : Finset ℕ) (fun _ ↦ 2)
      (modeSet := fun _ ↦ ({0, 1} : Finset ℤ))
      (W_out := fun _ _ wBar ↦ ∑ r ∈ ({0, 1} : Finset ℤ), (1 : ℂ) * wBar ^ (-r))
      (W_shifted := fun _ _ _ ↦ 1) 0
      (fun _ _ _ _ ↦ rfl)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        rcases hp with rfl | rfl <;> norm_num)
      (R_reg := fun _ _ _ _ ↦ 1) continuousOn_const
      (fun _ _ _ _ ↦ differentiableOn_const 1)
    rw [hev]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      structureN_zero, structureN_one]
    norm_num

/-- Unconditional joint-hypothesis non-vacuity witness for
`twoDCommutatorRadial_neg_wOPESingular_add_regular` inside the MHV wedge $|m| \le q_1 - 1$
($q_1 = q_2 = 2$, $m = 1$, $n = 0$, $k_1 = 3 \ge 1$, $k_2 = 2$, $\mathrm{pSet} = \{0, 1\}$,
$\kappa_p = 2$, nonzero Laurent modes, and nonzero holomorphic remainder $R_{\mathrm{reg}} \equiv
1$).
-/
theorem twoDCommutatorRadial_wOPESingular_nonempty :
    ∃ (R_z R_zBar ε₂ : ℝ) (q₁ q₂ m n : ℂ) (k₁ k₂ : ℤ)
      (pSet : Finset ℕ) (κ : ℕ → ℂ) (modeSet : ℕ → Finset ℤ)
      (W_out : ℕ → ℂ → ℂ → ℂ) (W_shifted : ℕ → ℤ → ℂ → ℂ) (w : ℂ)
      (R_reg : ℂ → ℂ → ℂ → ℂ → ℂ),
      0 < R_z ∧ 0 < R_zBar ∧ R_zBar < ε₂ ∧ 1 ≤ k₁ ∧
      m + q₁ = (k₁ : ℂ) ∧ n + q₂ = (k₂ : ℂ) ∧
      (∀ p ∈ pSet, ∀ wBar ≠ 0,
        W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r)) ∧
      (∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) ∧
      ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
        {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar} ∧
      (∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
        DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) ∧
      (∃ z zBar w' wBar, R_reg z zBar w' wBar ≠ 0) ∧
      twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
          (fun z zBar w' wBar ↦ -wOPESingular q₁ q₂ pSet κ W_out z zBar w' wBar +
            R_reg z zBar w' wBar) w ≠ 0 := by
  refine ⟨1, 1, 2, 2, 2, 1, 0, 3, 2, {0, 1}, fun _ ↦ 2, fun _ ↦ {3, 4},
    fun _ _ wBar ↦ ∑ r ∈ ({3, 4} : Finset ℤ), (1 : ℂ) * wBar ^ (-r),
    fun _ _ _ ↦ 1, 0, fun _ _ _ _ ↦ 1,
    by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num,
    fun _ _ _ _ ↦ rfl, ?_, continuousOn_const, fun _ _ _ _ ↦ differentiableOn_const 1,
    ⟨0, 0, 0, 0, one_ne_zero⟩, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl <;> norm_num
  · have hev := twoDCommutatorRadial_neg_wOPESingular_add_regular
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 : ℂ) + 2 = ((3 : ℤ) : ℂ))
      (by norm_num : (0 : ℂ) + 2 = ((2 : ℤ) : ℂ))
      ({0, 1} : Finset ℕ) (fun _ ↦ 2)
      (modeSet := fun _ ↦ ({3, 4} : Finset ℤ))
      (W_out := fun _ _ wBar ↦ ∑ r ∈ ({3, 4} : Finset ℤ), (1 : ℂ) * wBar ^ (-r))
      (W_shifted := fun _ _ _ ↦ 1) 0
      (fun _ _ _ _ ↦ rfl)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        rcases hp with rfl | rfl <;> norm_num)
      (R_reg := fun _ _ _ _ ↦ 1) continuousOn_const
      (fun _ _ _ _ ↦ differentiableOn_const 1)
    rw [hev]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      structureN_zero, structureN_one]
    norm_num

end CommutatorEvaluation

end Papers.arxiv_2306_11693

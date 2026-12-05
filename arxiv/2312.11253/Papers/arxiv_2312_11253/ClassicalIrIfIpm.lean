module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.ClassicalIFIPM

/-!
# Appendix B (Part 2): Classical IR-IF-IPM Complexity (Theorem 12) & Unified Witness

Formalizes Theorem 12 from Appendix B (`\label{sec: CGM}`, `sn-article.tex`, lines 1451–1453) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing
Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean axioms, together
with the unified `Fin 2` Chebyshev + active IF-QIPM / feasible-IR trajectory witness.

## Main declarations

- **Theorem 12 (Classical IR-IF-IPM complexity and errata)**:
  - `classicalIrIfIpm_thm12_complexity`: conditional on dimension-independent refining OSS
    conditioning $\kappa_{\mathrm{ref}} = \mathcal{O}(\omega^2 \kappa_T / \epsilon_{\mathrm{ref}})$,
    establishes $\widetilde{\mathcal{O}}_{n, \omega, \kappa_T, 1/\epsilon}(n^{4.5} \omega^2
    \kappa_T)$ total arithmetic complexity.
  - `classicalIrIfIpm_thm12_aho_complexity`: substitutes the repaired Theorem 5 AHO condition bound
    $\kappa_{\mathrm{ref}} = c_{\mathrm{ref}} n \omega^2 \kappa_T / \epsilon_{\mathrm{ref}}$
    (reflecting $\mu = \epsilon_{\mathrm{ref}} / n$ from
    `spectralCond_ossMatrixM_aho_le_of_trace_ge` and
    `exists_ossMatrixM_cond_eq_n_div_eps_of_two_le`), proves
    $\widetilde{\mathcal{O}}_{n, \omega, \kappa_T, 1/\epsilon}(n^{5.5} \omega^2 \kappa_T)$
    arithmetic complexity, and refutes $\widetilde{\mathcal{O}}(n^{4.5} \omega^2 \kappa_T)$ at
    fixed $\epsilon_{\mathrm{ref}}$ as $n \to \infty$.
  - `classicalIrIfIpm_thm12_lit_refutation`: refutes literal line 1452's omission of
    $\mathrm{polylog}(n, \omega, \kappa_T)$ against $\mathcal{O}(n^{4.5} \omega^2 \kappa_T
    \log(n \mu_0 / \epsilon))$.
  - `classicalIrIfIpm_refining_cond_blowup_fin_two`: links the $\Omega(\eta^2)$ refining OSS
    condition-number blowup (`exists_oss_ir_refining_cond_omega_sq_fin_two`) to $\Omega(\eta^2)$
    Chebyshev step cost.
- **Unified `Fin 2` witness**: `exists_classical_if_ipm_and_ir_witness_fin_two`.

## Source correspondence

`sn-article.tex`, Appendix B (`\label{sec: CGM}`, lines 1451–1453):
- Theorem 12 combines `FeasibleIR` with the classical Chebyshev IF-IPM inner solver.

## Formalization Notes

1. **Line 1452 (`O(...)` vs. `Õ(...)`)**: omits $\mathrm{polylog}(n, \omega, \kappa_T)$ from the
   Chebyshev $\ln(1/\xi)$ and inner IF-IPM factors (`classicalIrIfIpm_thm12_lit_refutation`).
2. **Line 1452 ($n^{4.5}$ vs. $n^{5.5}$ under Theorem 5 AHO conditioning)**: inherits line 1447's
   omission of the factor $n$ in $\kappa_{\mathrm{ref}} = \Theta(n \omega^2 \kappa_T /
   \epsilon_{\mathrm{ref}})$ at fixed inner precision $\epsilon_{\mathrm{ref}}$
   (`exists_ossMatrixM_cond_eq_n_div_eps_of_two_le`, `classicalIrIfIpm_thm12_aho_complexity`).
3. **Line 1452 (tacit bounded refining conditioning)**: assumes $\mathcal{O}(\omega^2 \kappa_T)$
   refining conditioning across outer IR steps, whereas
   `exists_oss_ir_refining_cond_omega_sq_fin_two` gives $\Omega(\eta^2)$ blowup
   (`classicalIrIfIpm_refining_cond_blowup_fin_two`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Theorem 12: Classical IR-IF-IPM Complexity and Literal Line 1452 Errata -/

section Theorem12

private lemma isSoftOCost_ir_prod {εRef α : ℝ} (hεRef0 : 0 < εRef) (hεRef1 : εRef < 1)
    {f : ℕ × ℝ × ℝ → ℝ}
    (hf : IsSoftOCost {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2} f
      (fun p ↦ (p.1 : ℝ) ^ α * p.2.1 ^ 2 * p.2.2)
      (fun p ↦ max (p.1 : ℝ) (max p.2.1 p.2.2))) :
    let D_ir : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧
        0 < q.2.2.2 ∧ q.2.2.2 ≤ min (εRef ^ 2) (1 / Real.exp (Real.exp 1))}
    let L_ir : ℕ × ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ max (q.1 : ℝ) (max q.2.1 (max q.2.2.1 (1 / q.2.2.2)))
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * f (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ α * q.2.1 ^ 2 * q.2.2.1 * Real.log (Real.log (1 / q.2.2.2)))
      L_ir ∧
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * f (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ α * q.2.1 ^ 2 * q.2.2.1) L_ir := by
  intro D_ir L_ir
  obtain ⟨c_ir, hc_ir, hb_ir⟩ := isBigOCost_iff.mp (isBigOCost_feasibleIrIterBound hεRef0 hεRef1)
  have hf_lift : IsSoftOCost D_ir (fun q ↦ f (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ α * q.2.1 ^ 2 * q.2.2.1) L_ir := by
    obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hf
    refine isSoftOCost_base_change (C := 1) (d := 1) (fun q _ ↦ ?_)
      (isSoftOCost_iff.mpr ⟨c, k, hc, fun q hq ↦ hb _ ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩)
    simp only [pow_one, one_mul, L_ir]
    exact max_le_max_left 2 (max_le (le_max_left _ _)
      (max_le ((le_max_left _ _).trans (le_max_right _ _))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))
  have hloglog : ∀ q ∈ D_ir, 1 ≤ Real.log (Real.log (1 / q.2.2.2)) ∧
      Real.log (Real.log (1 / q.2.2.2)) ≤ max 1 (Real.log (max 2 (L_ir q))) := fun q hq ↦ by
    have hε0 : 0 < q.2.2.2 := hq.2.2.2.1
    have hexp_le : Real.exp (Real.exp 1) ≤ 1 / q.2.2.2 := (le_div_iff₀ hε0).mpr (by
      have := mul_le_mul_of_nonneg_left (hq.2.2.2.2.trans (min_le_right _ _))
        (Real.exp_pos (Real.exp 1)).le
      rwa [mul_one_div_cancel (Real.exp_pos _).ne'] at this)
    have he1_le : Real.exp 1 ≤ Real.log (1 / q.2.2.2) := by
      have := Real.log_le_log (Real.exp_pos _) hexp_le; rwa [Real.log_exp] at this
    have h1_le : 1 ≤ Real.log (Real.log (1 / q.2.2.2)) := by
      have := Real.log_le_log (Real.exp_pos 1) he1_le; rwa [Real.log_exp] at this
    have hle_u : Real.log (Real.log (1 / q.2.2.2)) ≤ Real.log (1 / q.2.2.2) := by
      linarith [Real.log_le_sub_one_of_pos ((Real.exp_pos 1).trans_le he1_le)]
    have hinv_le : 1 / q.2.2.2 ≤ max 2 (L_ir q) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    exact ⟨h1_le, hle_u.trans ((Real.log_le_log (one_div_pos.mpr hε0) hinv_le).trans
      (le_max_right _ _))⟩
  have houter_ll : IsSoftOCost D_ir (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ))
      (fun q ↦ Real.log (Real.log (1 / q.2.2.2))) L_ir :=
    (isBigOCost_iff.mpr ⟨c_ir, hc_ir,
      fun q (hq : q ∈ D_ir) ↦ hb_ir q.2.2.2 ⟨hq.2.2.2.1, hq.2.2.2.2⟩⟩).isSoftOCost L_ir
  have houter_1 : IsSoftOCost D_ir (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ))
      (fun _ ↦ 1) L_ir := isSoftOCost_iff.mpr ⟨c_ir, 1, hc_ir, fun q hq ↦ by
    obtain ⟨hll1, hll_max⟩ := hloglog q hq
    have h := hb_ir q.2.2.2 ⟨hq.2.2.2.1, hq.2.2.2.2⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith)] at h
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_one, mul_one, pow_one]
    exact h.trans (mul_le_mul_of_nonneg_left hll_max hc_ir.le)⟩
  refine ⟨isSoftOCost_mul_scale zero_lt_one houter_ll hf_lift fun q _ ↦ ?_,
    isSoftOCost_mul_scale zero_lt_one houter_1 hf_lift fun q _ ↦ by simp [one_mul]⟩
  rw [mul_comm (Real.log _), one_mul]

/-- **Conditional Theorem 12 (`sn-article.tex`, lines 1451–1453)**: for fixed inner precision
`0 < εRef < 1` (covering `1 / 100`) and *conditional* on a dimension-independent refining OSS
conditioning bound $\kappa_{\mathrm{ref}} \le c_{\mathrm{ref}} \omega^2 \kappa_T /
\epsilon_{\mathrm{ref}}$ with polynomial Chebyshev precision `ξ`, the outer IR iteration count is
$\mathcal{O}(\log\log(1/\epsilon))$, the concrete Chebyshev inner IF-IPM cost is
$\widetilde{\mathcal{O}}_{n,\omega,\kappa_T}(n^{4.5}\omega^2\kappa_T)$, and the combined
IR-IF-IPM complexity is $\widetilde{\mathcal{O}}_{n,\omega,\kappa_T,1/\epsilon}(n^{4.5}\omega^2
\kappa_T)$ (with explicit $\log\log(1/\epsilon)$ dependence for arbitrary inner solvers).
See `classicalIrIfIpm_thm12_aho_complexity` for the repaired $n^{5.5}$ complexity under Theorem 5's
true $\kappa_{\mathrm{ref}} = \Theta(n \omega^2 \kappa_T / \epsilon_{\mathrm{ref}})$ AHO bound. -/
theorem classicalIrIfIpm_thm12_complexity {εRef δ β μ₀ cRef Cξ : ℝ} {dξ : ℕ}
    (hεRef0 : 0 < εRef) (hεRef1 : εRef < 1) (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    (hcRef : 1 ≤ cRef) (hCξ : 0 < Cξ)
    {ξ : ℕ × ℝ × ℝ → ℝ}
    (hξ : ∀ p ∈ {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2},
      0 < ξ p ∧ ξ p ≤ 1 ∧ 1 / ξ p ≤ Cξ * (max (p.1 : ℝ) (max p.2.1 p.2.2)) ^ dξ)
    {innerCost : ℕ × ℝ × ℝ → ℝ}
    (hinner : IsSoftOCost {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}
      innerCost (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2)
      (fun p ↦ max (p.1 : ℝ) (max p.2.1 p.2.2))) :
    let D_base : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}
    let L_base : ℕ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 : ℝ) (max p.2.1 p.2.2)
    let innerCheb : ℕ × ℝ × ℝ → ℝ := fun p ↦
      (ifQipmIterBound p.1 δ β μ₀ εRef : ℝ) *
        classicalIfIpmStepCost p.1 (cRef * p.2.1 ^ 2 * p.2.2 / εRef) (ξ p)
    let D_ir : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧
        0 < q.2.2.2 ∧ q.2.2.2 ≤ min (εRef ^ 2) (1 / Real.exp (Real.exp 1))}
    let L_ir : ℕ × ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ max (q.1 : ℝ) (max q.2.1 (max q.2.2.1 (1 / q.2.2.2)))
    IsBigOCost D_ir (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ))
      (fun q ↦ Real.log (Real.log (1 / q.2.2.2))) ∧
    IsSoftOCost D_base innerCheb
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) L_base ∧
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerCheb (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1) L_ir ∧
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerCost (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 * Real.log (Real.log (1 / q.2.2.2)))
      L_ir ∧
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerCost (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1) L_ir := by
  intro D_base L_base innerCheb D_ir L_ir
  have houter : IsBigOCost D_ir (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ))
      (fun q ↦ Real.log (Real.log (1 / q.2.2.2))) := by
    obtain ⟨c, hc, hb⟩ := isBigOCost_iff.mp (isBigOCost_feasibleIrIterBound hεRef0 hεRef1)
    exact isBigOCost_iff.mpr ⟨c, hc, fun q hq ↦ hb q.2.2.2 ⟨hq.2.2.2.1, hq.2.2.2.2⟩⟩
  have hiter_in : IsSoftOCost D_base (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ εRef : ℝ))
      (fun p ↦ Real.sqrt p.1) L_base :=
    ifQipmIterBound_isSoftOCost_of_dom (C := max 1 (1 / εRef)) (d := 1) hβδ hμ₀ fun p hp ↦
      ⟨hp.1, hεRef0, hεRef1.le,
        by rw [pow_one]
           exact le_trans ((le_max_left _ _).trans (le_max_right 2 (L_base p)))
             (le_mul_of_one_le_left (by positivity) (le_max_left _ _)),
        by rw [pow_one]
           exact le_trans (le_max_right 1 (1 / εRef))
             (le_mul_of_one_le_right (by positivity) (le_trans one_le_two (le_max_left _ _)))⟩
  have hstep_in : IsSoftOCost D_base
      (fun p ↦ classicalIfIpmStepCost p.1 (cRef * p.2.1 ^ 2 * p.2.2 / εRef) (ξ p))
      (fun p ↦ (p.1 : ℝ) ^ (4 : ℝ) * (cRef * p.2.1 ^ 2 * p.2.2 / εRef)) L_base :=
    isSoftOCost_classicalIfIpmStepCost fun p hp ↦ by
      have hκ : 1 ≤ cRef * p.2.1 ^ 2 * p.2.2 / εRef := by
        have h1 : 1 ≤ cRef * p.2.1 ^ 2 := one_le_mul_of_one_le_of_one_le hcRef (one_le_pow₀ hp.2.1)
        have h2 : 1 ≤ p.2.2 * (1 / εRef) :=
          one_le_mul_of_one_le_of_one_le hp.2.2 (one_le_one_div hεRef0 hεRef1.le)
        calc (1 : ℝ) ≤ (cRef * p.2.1 ^ 2) * (p.2.2 * (1 / εRef)) :=
              one_le_mul_of_one_le_of_one_le h1 h2
          _ = cRef * p.2.1 ^ 2 * p.2.2 / εRef := by ring
      obtain ⟨h1, h2, h3⟩ := hξ p hp
      refine ⟨hκ, h1, h2, h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (le_trans zero_le_one ((Nat.one_le_cast.mpr hp.1).trans (le_max_left _ _)))
        (le_max_right 2 (L_base p)) dξ) hCξ.le)⟩
  have hcheb_in : IsSoftOCost D_base innerCheb
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) L_base :=
    isSoftOCost_mul_scale (C := cRef / εRef) (div_pos (by linarith) hεRef0) hiter_in hstep_in
      fun p hp ↦ by
        rw [sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hp.1),
          show (p.1 : ℝ) ^ (9 / 2 : ℝ) * (cRef * p.2.1 ^ 2 * p.2.2 / εRef) =
            (cRef / εRef) * ((p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) by ring,
          abs_mul, abs_of_pos (div_pos (by linarith) hεRef0)]
  exact ⟨houter, hcheb_in, (isSoftOCost_ir_prod hεRef0 hεRef1 hcheb_in).2,
    isSoftOCost_ir_prod hεRef0 hεRef1 hinner⟩

/-- **Theorem 12 with repaired Theorem 5 AHO conditioning (`sn-article.tex`, line 1452)**:
substituting Theorem 5's true AHO condition bound at fixed inner precision `0 < εRef < 1`,
$\kappa_{\mathrm{ref}} = c_{\mathrm{ref}} n \omega^2 \kappa_T / \epsilon_{\mathrm{ref}}$
(with the factor of `n` from $\mu = \epsilon_{\mathrm{ref}} / n$, verified sharp by
`exists_ossMatrixM_cond_eq_n_div_eps_of_two_le`), gives:
1. inner Chebyshev IF-IPM cost $\widetilde{\mathcal{O}}_{n, \omega, \kappa_T}(n^{5.5} \omega^2
   \kappa_T)$ on `D_base`;
2. combined IR-IF-IPM cost $\widetilde{\mathcal{O}}_{n, \omega, \kappa_T, 1/\epsilon}(n^{5.5}
   \omega^2 \kappa_T \log\log(1/\epsilon))$ and $\widetilde{\mathcal{O}}_{n, \omega, \kappa_T,
   1/\epsilon}(n^{5.5} \omega^2 \kappa_T)$ on `D_ir`;
3. refutation of $\widetilde{\mathcal{O}}(n^{4.5} \omega^2 \kappa_T)$ for both the inner solver
   on `D_base` and the total IR-IF-IPM cost on `D_ir` as $n \to \infty$ at fixed
   $\epsilon_{\mathrm{ref}}$. -/
theorem classicalIrIfIpm_thm12_aho_complexity {εRef δ β μ₀ cRef Cξ : ℝ} {dξ : ℕ}
    (hεRef0 : 0 < εRef) (hεRef1 : εRef < 1) (hβδ : β < δ) (hμ₀ : 0 < μ₀)
    (hcRef : 1 ≤ cRef) (hCξ : 0 < Cξ)
    {ξ : ℕ × ℝ × ℝ → ℝ}
    (hξ : ∀ p ∈ {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2},
      0 < ξ p ∧ ξ p ≤ 1 ∧ 1 / ξ p ≤ Cξ * (max (p.1 : ℝ) (max p.2.1 p.2.2)) ^ dξ) :
    let D_base : Set (ℕ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}
    let L_base : ℕ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 : ℝ) (max p.2.1 p.2.2)
    let innerChebAho : ℕ × ℝ × ℝ → ℝ := fun p ↦
      (ifQipmIterBound p.1 δ β μ₀ εRef : ℝ) *
        classicalIfIpmStepCost p.1 (cRef * p.1 * p.2.1 ^ 2 * p.2.2 / εRef) (ξ p)
    let D_ir : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧
        0 < q.2.2.2 ∧ q.2.2.2 ≤ min (εRef ^ 2) (1 / Real.exp (Real.exp 1))}
    let L_ir : ℕ × ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ max (q.1 : ℝ) (max q.2.1 (max q.2.2.1 (1 / q.2.2.2)))
    IsSoftOCost D_base innerChebAho
      (fun p ↦ (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) L_base ∧
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerChebAho (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (11 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 * Real.log (Real.log (1 / q.2.2.2)))
      L_ir ∧
    IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerChebAho (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (11 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1) L_ir ∧
    ¬ IsSoftOCost D_base innerChebAho
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) L_base ∧
    ¬ IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerChebAho (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1) L_ir := by
  intro D_base L_base innerChebAho D_ir L_ir
  have hiter_in : IsSoftOCost D_base (fun p ↦ (ifQipmIterBound p.1 δ β μ₀ εRef : ℝ))
      (fun p ↦ Real.sqrt p.1) L_base :=
    ifQipmIterBound_isSoftOCost_of_dom (C := max 1 (1 / εRef)) (d := 1) hβδ hμ₀ fun p hp ↦
      ⟨hp.1, hεRef0, hεRef1.le,
        by rw [pow_one]
           exact le_trans ((le_max_left _ _).trans (le_max_right 2 (L_base p)))
             (le_mul_of_one_le_left (by positivity) (le_max_left _ _)),
        by rw [pow_one]
           exact le_trans (le_max_right 1 (1 / εRef))
             (le_mul_of_one_le_right (by positivity) (le_trans one_le_two (le_max_left _ _)))⟩
  have hstep_in : IsSoftOCost D_base
      (fun p ↦ classicalIfIpmStepCost p.1 (cRef * p.1 * p.2.1 ^ 2 * p.2.2 / εRef) (ξ p))
      (fun p ↦ (p.1 : ℝ) ^ (4 : ℝ) * (cRef * p.1 * p.2.1 ^ 2 * p.2.2 / εRef)) L_base :=
    isSoftOCost_classicalIfIpmStepCost fun p hp ↦ by
      have hκ : 1 ≤ cRef * p.1 * p.2.1 ^ 2 * p.2.2 / εRef := by
        have h1 : 1 ≤ cRef * p.1 := one_le_mul_of_one_le_of_one_le hcRef (Nat.one_le_cast.mpr hp.1)
        have h2 : 1 ≤ p.2.2 * (1 / εRef) :=
          one_le_mul_of_one_le_of_one_le hp.2.2 (one_le_one_div hεRef0 hεRef1.le)
        calc (1 : ℝ) ≤ (cRef * p.1 * p.2.1 ^ 2) * (p.2.2 * (1 / εRef)) :=
              one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hp.2.1)) h2
          _ = cRef * p.1 * p.2.1 ^ 2 * p.2.2 / εRef := by ring
      obtain ⟨h1, h2, h3⟩ := hξ p hp
      refine ⟨hκ, h1, h2, h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (le_trans zero_le_one ((Nat.one_le_cast.mpr hp.1).trans (le_max_left _ _)))
        (le_max_right 2 (L_base p)) dξ) hCξ.le)⟩
  have hcdiv_pos : 0 < cRef / εRef := div_pos (by linarith) hεRef0
  have hcheb_aho : IsSoftOCost D_base innerChebAho
      (fun p ↦ (p.1 : ℝ) ^ (11 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) L_base :=
    isSoftOCost_mul_scale (C := cRef / εRef) hcdiv_pos hiter_in hstep_in fun p hp ↦ by
      have hn_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp.1)
      have h11 : Real.sqrt p.1 * (p.1 : ℝ) ^ (4 : ℝ) * p.1 = (p.1 : ℝ) ^ (11 / 2 : ℝ) := by
        rw [mul_assoc, sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hp.1),
          show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
      rw [show Real.sqrt p.1 * ((p.1 : ℝ) ^ (4 : ℝ) * (cRef * p.1 * p.2.1 ^ 2 * p.2.2 / εRef)) =
          (cRef / εRef) * ((Real.sqrt p.1 * (p.1 : ℝ) ^ (4 : ℝ) * p.1) * p.2.1 ^ 2 * p.2.2)
          by ring, h11, abs_mul, abs_of_pos hcdiv_pos]
  obtain ⟨hir_ll, hir_1⟩ := isSoftOCost_ir_prod hεRef0 hεRef1 hcheb_aho
  have hinner_lb : ∀ n : ℕ, 2 ≤ n → Real.exp (δ - β) * εRef / μ₀ < (n : ℝ) →
      (cRef / εRef) * (n : ℝ) ^ (11 / 2 : ℝ) ≤ innerChebAho (n, 1, 1) := fun n hn2 hn_gt ↦ by
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiff : 0 < δ - β := sub_pos.mpr hβδ
    have hiter_ge : Real.sqrt n ≤ (ifQipmIterBound n δ β μ₀ εRef : ℝ) := by
      rw [ifQipmIterBound_def]
      have harg : Real.exp (δ - β) < (n : ℝ) * μ₀ / εRef := by
        rw [lt_div_iff₀ hεRef0]; exact (div_lt_iff₀ hμ₀).mp hn_gt
      have hlog : δ - β < Real.log ((n : ℝ) * μ₀ / εRef) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr harg
      have h1 : 1 ≤ Real.log ((n : ℝ) * μ₀ / εRef) / (δ - β) := (one_le_div hdiff).mpr hlog.le
      calc Real.sqrt n ≤ Real.sqrt n * (Real.log ((n : ℝ) * μ₀ / εRef) / (δ - β)) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
        _ = (Real.sqrt n / (δ - β)) * Real.log ((n : ℝ) * μ₀ / εRef) := by ring
        _ ≤ (Nat.ceil ((Real.sqrt n / (δ - β)) * Real.log ((n : ℝ) * μ₀ / εRef)) : ℝ) :=
            Nat.le_ceil _
    obtain ⟨hξ0, hξ1, _⟩ := hξ (n, 1, 1) ⟨hn1, le_rfl, le_rfl⟩
    have hκ_ge1 : 1 ≤ cRef * n * (1 : ℝ) ^ 2 * 1 / εRef := by
      have h1 : 1 ≤ cRef * n := one_le_mul_of_one_le_of_one_le hcRef (Nat.one_le_cast.mpr hn1)
      have h2 := one_le_mul_of_one_le_of_one_le h1 (one_le_one_div hεRef0 hεRef1.le)
      simpa [div_eq_mul_inv] using h2
    have hrpow11 : (n : ℝ) ^ (11 / 2 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) * n := by
      rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    have hrpow : Real.sqrt n * ((n : ℝ) ^ 4 * (cRef * n * (1 : ℝ) ^ 2 * 1 / εRef)) =
        (cRef / εRef) * (n : ℝ) ^ (11 / 2 : ℝ) := by
      rw [show (n : ℝ) ^ (4 : ℕ) = (n : ℝ) ^ (4 : ℝ) by norm_num,
        show Real.sqrt n * ((n : ℝ) ^ (4 : ℝ) * (cRef * n * (1 : ℝ) ^ 2 * 1 / εRef)) =
          (cRef / εRef) * ((Real.sqrt n * ((n : ℝ) ^ (4 : ℝ) * 1)) * n) by ring,
        sqrt_mul_pow4_mul (lt_of_lt_of_le Nat.zero_lt_one hn1) 1, mul_one, hrpow11]
    rw [← hrpow]
    exact mul_le_mul hiter_ge (classicalIfIpmStepCost_ge (n := n) hκ_ge1 hξ0 hξ1)
      (by positivity) (Nat.cast_nonneg _)
  have hnot_base : ¬ IsSoftOCost D_base innerChebAho
      (fun p ↦ (p.1 : ℝ) ^ (9 / 2 : ℝ) * p.2.1 ^ 2 * p.2.2) L_base := fun hbad ↦ by
    obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
    obtain ⟨n, hn2, hn_gt, hn_pow⟩ :=
      exists_nat_gt_mul_log_pow k (c / (cRef / εRef)) (Real.exp (δ - β) * εRef / μ₀)
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hbn := hb (n, 1, 1) ⟨hn1, le_rfl, le_rfl⟩
    have hL_eq : L_base (n, 1, 1) = (n : ℝ) := by
      dsimp [L_base]; simp [max_eq_left (Nat.one_le_cast.mpr hn1)]
    have hcost_ge := hinner_lb n hn2 hn_gt
    have hrpow11 : (n : ℝ) ^ (11 / 2 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) * n := by
      rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    rw [hL_eq, abs_of_nonneg (le_trans (by positivity) hcost_ge),
      abs_of_nonneg (by positivity)] at hbn
    have hmul : ((cRef / εRef) * (n : ℝ) ^ (9 / 2 : ℝ)) * (n : ℝ) ≤
        ((cRef / εRef) * (n : ℝ) ^ (9 / 2 : ℝ)) *
          ((c / (cRef / εRef)) * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k) := by
      calc ((cRef / εRef) * (n : ℝ) ^ (9 / 2 : ℝ)) * (n : ℝ)
        _ = (cRef / εRef) * (n : ℝ) ^ (11 / 2 : ℝ) := by rw [hrpow11]; ring
        _ ≤ c * (n : ℝ) ^ (9 / 2 : ℝ) * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k := by
            simpa only [one_pow, mul_one] using hcost_ge.trans hbn
        _ = _ := by field_simp [hcdiv_pos.ne']
    have hn_le := le_of_mul_le_mul_left hmul (mul_pos hcdiv_pos (Real.rpow_pos_of_pos hn_pos _))
    linarith
  have hnot_ir : ¬ IsSoftOCost D_ir
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) * innerChebAho (q.1, q.2.1, q.2.2.1))
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1) L_ir := fun hbad ↦ by
    obtain ⟨c, k, hc, hb⟩ := isSoftOCost_iff.mp hbad
    have hee_gt2 : (2 : ℝ) < Real.exp (Real.exp 1) := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
      linarith [Real.add_one_lt_exp (Real.exp_pos 1).ne']
    let ε₀ : ℝ := min (εRef ^ 2) (1 / Real.exp (Real.exp 1))
    have hε₀_pos : 0 < ε₀ := lt_min (sq_pos_of_pos hεRef0) (one_div_pos.mpr (by linarith))
    have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _)
      ((div_lt_one (by linarith)).mpr (by linarith))
    have hir_ge1 : (1 : ℝ) ≤ (feasibleIrIterBound εRef ε₀ : ℝ) := by
      rw [feasibleIrIterBound_def]
      have h1 := Real.log_pos (one_lt_one_div hε₀_pos hε₀_lt1)
      have h2 := Real.log_pos (one_lt_one_div hεRef0 hεRef1)
      exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr
        (div_pos (Real.log_pos (by linarith [div_pos h1 h2])) (Real.log_pos one_lt_two)))
    obtain ⟨n, hn2, hn_gt, hn_pow⟩ := exists_nat_gt_mul_log_pow k (c / (cRef / εRef))
      (max (Real.exp (δ - β) * εRef / μ₀) (1 / ε₀))
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hbn := hb (n, 1, 1, ε₀) ⟨hn1, le_rfl, le_rfl, hε₀_pos, le_rfl⟩
    have hinv_le_n : 1 / ε₀ ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_gt.le
    have hL_eq : L_ir (n, 1, 1, ε₀) = (n : ℝ) := by
      dsimp [L_ir]
      have h1_le_n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
      rw [max_eq_left (max_le h1_le_n (max_le h1_le_n hinv_le_n))]
    have hcost_in := hinner_lb n hn2 (lt_of_le_of_lt (le_max_left _ _) hn_gt)
    have hcost_ge : (cRef / εRef) * (n : ℝ) ^ (11 / 2 : ℝ) ≤
        (feasibleIrIterBound εRef ε₀ : ℝ) * innerChebAho (n, 1, 1) :=
      hcost_in.trans (le_mul_of_one_le_left (le_trans (by positivity) hcost_in) hir_ge1)
    have hrpow11 : (n : ℝ) ^ (11 / 2 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) * n := by
      rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    rw [hL_eq, abs_of_nonneg (le_trans (by positivity) hcost_ge),
      abs_of_nonneg (by positivity)] at hbn
    have hmul : ((cRef / εRef) * (n : ℝ) ^ (9 / 2 : ℝ)) * (n : ℝ) ≤
        ((cRef / εRef) * (n : ℝ) ^ (9 / 2 : ℝ)) *
          ((c / (cRef / εRef)) * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k) := by
      calc ((cRef / εRef) * (n : ℝ) ^ (9 / 2 : ℝ)) * (n : ℝ)
        _ = (cRef / εRef) * (n : ℝ) ^ (11 / 2 : ℝ) := by rw [hrpow11]; ring
        _ ≤ c * (n : ℝ) ^ (9 / 2 : ℝ) * (max 1 (Real.log (max 2 (n : ℝ)))) ^ k := by
            simpa only [one_pow, mul_one] using hcost_ge.trans hbn
        _ = _ := by field_simp [hcdiv_pos.ne']
    have hn_le := le_of_mul_le_mul_left hmul (mul_pos hcdiv_pos (Real.rpow_pos_of_pos hn_pos _))
    linarith
  exact ⟨hcheb_aho, hir_ll, hir_1, hnot_base, hnot_ir⟩

private lemma not_isBigOCost_lit1452_of_fixed_eps {εRef δ β μ₀ cRef ε₀ : ℝ}
    (hεRef0 : 0 < εRef) (hεRef1 : εRef < 1) (hβδ : β < δ) (hμ₀ : 0 < μ₀) (hcRef : 1 ≤ cRef)
    (hε0_pos : 0 < ε₀) (hε0_le : ε₀ ≤ 1 / 2)
    {ξ : ℕ × ℝ × ℝ → ℝ}
    (hξ : ∀ p ∈ {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2},
      0 < ξ p ∧ ξ p ≤ 1 ∧ ξ p ≤ 1 / ((p.1 : ℝ) * p.2.1 * p.2.2))
    {D : Set (ℕ × ℝ × ℝ × ℝ)}
    (hD_mem : ∀ n : ℕ, 1 ≤ n → ∀ ω : ℝ, 1 ≤ ω → (n, ω, (1 : ℝ), ε₀) ∈ D) :
    ¬ IsBigOCost D
      (fun q ↦ (feasibleIrIterBound εRef q.2.2.2 : ℝ) *
        ((ifQipmIterBound q.1 δ β μ₀ εRef : ℝ) *
          classicalIfIpmStepCost q.1 (cRef * q.2.1 ^ 2 * q.2.2.1 / εRef)
            (ξ (q.1, q.2.1, q.2.2.1))))
      (fun q ↦ (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 *
        Real.log ((q.1 : ℝ) * μ₀ / q.2.2.2)) := by
  intro hbad
  obtain ⟨c, hc, hb⟩ := isBigOCost_iff.mp hbad
  let n₀ : ℕ := max 2 (Nat.ceil (max (2 * εRef) 2 / μ₀) + 1)
  have hn0_ge1 : 1 ≤ n₀ := le_trans (by decide) (le_max_left 2 _)
  have hn0_pos : (0 : ℝ) < n₀ := by positivity
  have hn0_gt : max (2 * εRef) 2 / μ₀ < (n₀ : ℝ) := by
    have h1 : max (2 * εRef) 2 / μ₀ ≤ (Nat.ceil (max (2 * εRef) 2 / μ₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max (2 * εRef) 2 / μ₀) : ℝ) + 1 ≤ (n₀ : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (max (2 * εRef) 2 / μ₀) + 1)
    linarith
  have hn0_μ : max (2 * εRef) 2 < (n₀ : ℝ) * μ₀ := (div_lt_iff₀ hμ₀).mp hn0_gt
  have hir_ge1 : (1 : ℝ) ≤ (feasibleIrIterBound εRef ε₀ : ℝ) := by
    rw [feasibleIrIterBound_def]
    have h1 := Real.log_pos (one_lt_one_div hε0_pos (lt_of_le_of_lt hε0_le (by norm_num)))
    have h2 := Real.log_pos (one_lt_one_div hεRef0 hεRef1)
    exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr
      (div_pos (Real.log_pos (by linarith [div_pos h1 h2])) (Real.log_pos one_lt_two)))
  have hif_ge1 : (1 : ℝ) ≤ (ifQipmIterBound n₀ δ β μ₀ εRef : ℝ) := by
    rw [ifQipmIterBound_def]
    have h2ε := (lt_div_iff₀ hεRef0).mpr (lt_of_le_of_lt (le_max_left _ _) hn0_μ)
    exact_mod_cast Nat.succ_le_of_lt (Nat.ceil_pos.mpr
      (mul_pos (div_pos (Real.sqrt_pos.mpr hn0_pos) (sub_pos.mpr hβδ))
        (Real.log_pos (by linarith))))
  have hlog_n0_pos : 0 < Real.log ((n₀ : ℝ) * μ₀ / ε₀) := by
    have hgt : 4 < (n₀ : ℝ) * μ₀ / ε₀ :=
      calc (4 : ℝ) = 2 / (1 / 2) := by norm_num
        _ < ((n₀ : ℝ) * μ₀) / (1 / 2) :=
            div_lt_div_of_pos_right (lt_of_le_of_lt (le_max_right _ _) hn0_μ) (by norm_num)
        _ ≤ ((n₀ : ℝ) * μ₀) / ε₀ := div_le_div_of_nonneg_left (by positivity) hε0_pos hε0_le
    exact Real.log_pos (by linarith)
  let L_val : ℝ := (n₀ : ℝ) ^ (9 / 2 : ℝ) * Real.log ((n₀ : ℝ) * μ₀ / ε₀)
  let K_low : ℝ := 2 * (n₀ : ℝ) ^ 4 * cRef / εRef
  have hK_low_pos : 0 < K_low := by positivity
  let ω : ℝ := Real.exp (c * L_val / K_low + 1)
  have hω1 : 1 ≤ ω := Real.one_le_exp (by positivity)
  have hbd := hb (n₀, ω, 1, ε₀) (hD_mem n₀ hn0_ge1 ω hω1)
  obtain ⟨hξ0, _, hξ_bd⟩ := hξ (n₀, ω, 1) ⟨hn0_ge1, hω1, le_rfl⟩
  have hlog_ξ : Real.log ω ≤ Real.log (2 / ξ (n₀, ω, 1)) := by
    have h1 : (n₀ : ℝ) * ω * 1 ≤ 1 / ξ (n₀, ω, 1) := (le_div_iff₀ hξ0).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (n₀ : ℝ) * ω * 1)).mp hξ_bd)
    have h2 : ω ≤ (n₀ : ℝ) * ω * 1 := by
      have : (1 : ℝ) ≤ n₀ := Nat.one_le_cast.mpr hn0_ge1
      nlinarith [zero_le_one.trans hω1]
    exact Real.log_le_log (by linarith)
      ((h2.trans h1).trans (div_le_div_of_nonneg_right (by norm_num) hξ0.le))
  have hstep_nn : 0 ≤ classicalIfIpmStepCost n₀ (cRef * ω ^ 2 * 1 / εRef) (ξ (n₀, ω, 1)) := by
    rw [classicalIfIpmStepCost_def]; positivity
  have hcost_ge : K_low * ω ^ 2 * Real.log ω ≤
      (feasibleIrIterBound εRef ε₀ : ℝ) * ((ifQipmIterBound n₀ δ β μ₀ εRef : ℝ) *
        classicalIfIpmStepCost n₀ (cRef * ω ^ 2 * 1 / εRef) (ξ (n₀, ω, 1))) := by
    calc K_low * ω ^ 2 * Real.log ω
      _ ≤ 2 * (n₀ : ℝ) ^ 4 * (cRef * ω ^ 2 * 1 / εRef) * Real.log (2 / ξ (n₀, ω, 1)) := by
          rw [show 2 * (n₀ : ℝ) ^ 4 * (cRef * ω ^ 2 * 1 / εRef) = K_low * ω ^ 2 by
            dsimp [K_low]; ring]
          exact mul_le_mul_of_nonneg_left hlog_ξ (by positivity)
      _ ≤ classicalIfIpmStepCost n₀ (cRef * ω ^ 2 * 1 / εRef) (ξ (n₀, ω, 1)) :=
          classicalIfIpmStepCost_ge_mul_log
      _ ≤ _ := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left hstep_nn (one_le_mul_of_one_le_of_one_le hir_ge1 hif_ge1)
  have hrhs_eq : |(n₀ : ℝ) ^ (9 / 2 : ℝ) * ω ^ 2 * 1 * Real.log ((n₀ : ℝ) * μ₀ / ε₀)| =
      L_val * ω ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn0_pos.le _)
      (sq_nonneg ω)) zero_le_one) hlog_n0_pos.le)]
    dsimp [L_val]; ring
  rw [abs_of_nonneg (le_trans (mul_nonneg (mul_nonneg hK_low_pos.le (sq_nonneg ω))
    (Real.log_nonneg hω1)) hcost_ge), hrhs_eq] at hbd
  have hcontra : c * L_val * ω ^ 2 < K_low * ω ^ 2 * Real.log ω := by
    rw [Real.log_exp]
    have hK_eq : K_low * ω ^ 2 * (c * L_val / K_low + 1) =
        c * L_val * ω ^ 2 + K_low * ω ^ 2 := by field_simp [hK_low_pos.ne']
    linarith [mul_pos hK_low_pos (sq_pos_of_pos (zero_lt_one.trans_le hω1))]
  linarith

/-- **Refutation of literal Theorem 12 (`sn-article.tex`, line 1452)**: omitting
$\mathrm{polylog}(n, \omega, \kappa_T)$ from the Chebyshev normal-equation factor fails against
$\mathcal{O}(n^{4.5} \omega^2 \kappa_T \log(n \mu_0 / \epsilon))$ whenever
$\xi(n, \omega, \kappa_T) \le 1 / (n \omega \kappa_T)$, both at fixed $\epsilon = 1 / 2$ on
`D_wide` and on the IR convergence domain `D_ir`. -/
theorem classicalIrIfIpm_thm12_lit_refutation {εRef δ β μ₀ cRef : ℝ}
    (hεRef0 : 0 < εRef) (hεRef1 : εRef < 1) (hβδ : β < δ) (hμ₀ : 0 < μ₀) (hcRef : 1 ≤ cRef)
    {ξ : ℕ × ℝ × ℝ → ℝ}
    (hξ : ∀ p ∈ {p : ℕ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2},
      0 < ξ p ∧ ξ p ≤ 1 ∧ ξ p ≤ 1 / ((p.1 : ℝ) * p.2.1 * p.2.2)) :
    let D_wide : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 ≤ 1 / 2}
    let D_ir : Set (ℕ × ℝ × ℝ × ℝ) :=
      {q | 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧
        0 < q.2.2.2 ∧ q.2.2.2 ≤ min (εRef ^ 2) (1 / Real.exp (Real.exp 1))}
    let cost : ℕ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      (feasibleIrIterBound εRef q.2.2.2 : ℝ) *
        ((ifQipmIterBound q.1 δ β μ₀ εRef : ℝ) *
          classicalIfIpmStepCost q.1 (cRef * q.2.1 ^ 2 * q.2.2.1 / εRef)
            (ξ (q.1, q.2.1, q.2.2.1)))
    let litBound : ℕ × ℝ × ℝ × ℝ → ℝ := fun q ↦
      (q.1 : ℝ) ^ (9 / 2 : ℝ) * q.2.1 ^ 2 * q.2.2.1 * Real.log ((q.1 : ℝ) * μ₀ / q.2.2.2)
    ¬ IsBigOCost D_wide cost litBound ∧ ¬ IsBigOCost D_ir cost litBound := by
  have hee_gt2 : (2 : ℝ) < Real.exp (Real.exp 1) := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    linarith [Real.add_one_lt_exp (Real.exp_pos 1).ne']
  let ε₀ : ℝ := min (εRef ^ 2) (1 / Real.exp (Real.exp 1))
  have hε₀_pos : 0 < ε₀ := lt_min (sq_pos_of_pos hεRef0) (one_div_pos.mpr (by linarith))
  have hε₀_le : ε₀ ≤ 1 / 2 :=
    (min_le_right _ _).trans ((div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith))
  exact ⟨not_isBigOCost_lit1452_of_fixed_eps hεRef0 hεRef1 hβδ hμ₀ hcRef (by norm_num) le_rfl
      hξ (fun n hn ω hω ↦ ⟨hn, hω, le_rfl, by norm_num, le_rfl⟩),
    not_isBigOCost_lit1452_of_fixed_eps hεRef0 hεRef1 hβδ hμ₀ hcRef hε₀_pos hε₀_le
      hξ (fun n hn ω hω ↦ ⟨hn, hω, le_rfl, hε₀_pos, le_rfl⟩)⟩

/-- **Cross-link to refining OSS conditioning blowup (`OssConditioningWitnesses`)**: on the
strictly complementary `Fin 2` witness `exists_oss_ir_refining_cond_omega_sq_fin_two`, the
refining OSS condition number `κ η` grows as `Ω(η^2)` and is not `O(1)`, so the Chebyshev step
cost `classicalIfIpmStepCost 2 (κ η) (1 / 2)` also grows as `Ω(η^2)` and is not `O(1)`. -/
theorem classicalIrIfIpm_refining_cond_blowup_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (Q₂ : Matrix (UpperTriIdx 2) (Fin 2) ℝ) (εRef : ℝ)
      (Xk XHat SHat : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧
      IsSdoPrimalOptimal A b C 0 ∧ IsSdoDualOptimal A b C 0 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      (∃ hT : ((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂).PosDef, hT.spectralCond = 2) ∧
      εRef = 1 / 100 ∧
      (∀ η ∈ Set.Ici (1 : ℝ),
        IsSdoPrimalInterior A b (Xk η) ∧ 1 / (Xk η * 1).trace = η ∧
        ∃ hG : ((ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ *
            ossMatrixM A Q₂ 1 (XHat η) (SHat η)).PosDef,
          Real.sqrt hG.spectralCond = (Real.sqrt 2 / εRef) * η ^ 2) ∧
      ∀ κ : ℝ → ℝ,
        (∀ η ∈ Set.Ici (1 : ℝ),
          ∀ hG : ((ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ *
              ossMatrixM A Q₂ 1 (XHat η) (SHat η)).PosDef,
            κ η = Real.sqrt hG.spectralCond) →
        IsBigOmegaCost (Set.Ici (1 : ℝ)) κ (fun η ↦ η ^ 2) ∧
          ¬ IsBigOCost (Set.Ici (1 : ℝ)) κ (fun _ ↦ 1) ∧
        IsBigOmegaCost (Set.Ici (1 : ℝ)) (fun η ↦ classicalIfIpmStepCost 2 (κ η) (1 / 2))
            (fun η ↦ η ^ 2) ∧
          ¬ IsBigOCost (Set.Ici (1 : ℝ)) (fun η ↦ classicalIfIpmStepCost 2 (κ η) (1 / 2))
            (fun _ ↦ 1) := by
  obtain ⟨A, b, C, Q₂, εRef, Xk, XHat, SHat, hA, hC, hAli, hipc, hPopt, hDopt, hQ2o, hQ2, hTc,
    hεR, hper, hbl⟩ := exists_oss_ir_refining_cond_omega_sq_fin_two
  refine ⟨A, b, C, Q₂, εRef, Xk, XHat, SHat, hA, hC, hAli, hipc, hPopt, hDopt, hQ2o, hQ2, hTc,
    hεR, fun η hη ↦ let ⟨hp, _, htr, _, _, _, hG, hsc⟩ := hper η hη; ⟨hp, htr, hG, hsc⟩,
    fun κ hκ ↦ ?_⟩
  obtain ⟨hOm_k, hnotO_k⟩ := hbl κ hκ
  have hκ_ge1 : ∀ η ∈ Set.Ici (1 : ℝ), 1 ≤ κ η := fun η hη ↦ by
    obtain ⟨_, _, _, _, _, _, hG, hsc⟩ := hper η hη
    rw [hκ η hη hG, hsc, hεR]
    have hrt2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
    have hη2 : (1 : ℝ) ≤ η ^ 2 := by have : 1 ≤ η := hη; nlinarith
    nlinarith
  have hstep_ge : ∀ η ∈ Set.Ici (1 : ℝ),
      16 * κ η ≤ classicalIfIpmStepCost 2 (κ η) (1 / 2) := fun η hη ↦ by
    have h := classicalIfIpmStepCost_ge (n := 2) (ξ := 1 / 2) (hκ_ge1 η hη) (by norm_num)
      (by norm_num)
    norm_num at h; linarith
  obtain ⟨c, hc, hcb⟩ := isBigOmegaCost_iff.mp hOm_k
  refine ⟨hOm_k, hnotO_k, isBigOmegaCost_iff.mpr ⟨16 * c, by positivity, fun η hη ↦ ?_⟩,
    fun hbad ↦ hnotO_k ?_⟩
  · have h1 := hcb η hη; have h2 := hstep_ge η hη
    have hk_nn : 0 ≤ κ η := zero_le_one.trans (hκ_ge1 η hη)
    rw [abs_of_nonneg hk_nn, abs_of_nonneg (sq_nonneg η)] at h1
    rw [abs_of_nonneg (sq_nonneg η), abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨c', hc', hb'⟩ := isBigOCost_iff.mp hbad
    exact isBigOCost_iff.mpr ⟨c' / 16, by positivity, fun η hη ↦ by
      have h1 := hb' η hη; have h2 := hstep_ge η hη
      have hk_nn : 0 ≤ κ η := zero_le_one.trans (hκ_ge1 η hη)
      rw [abs_of_nonneg hk_nn, abs_one, mul_one]
      rw [abs_of_nonneg (by linarith), abs_one, mul_one] at h1; linarith⟩

end Theorem12

/-! ### 2. Unified `Fin 2` Chebyshev + Active IF-QIPM / Feasible-IR Trajectory Witness -/

section UnifiedWitnessFinTwo

private def upperTriTwoEquiv : UpperTriIdx 2 ≃ Fin 3 where
  toFun u := if u.1.1 = 0 then if u.1.2 = 0 then 0 else 1 else 2
  invFun
    | 0 => ⟨(0, 0), le_rfl⟩
    | 1 => ⟨(0, 1), by decide⟩
    | 2 => ⟨(1, 1), le_rfl⟩
  left_inv u := by
    rcases u with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  right_inv k := by fin_cases k <;> rfl

private noncomputable def witnessIfMu : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if 2 * witnessIfMu k ≤ 1 / 2 then witnessIfMu k
    else (1 - (1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100) * witnessIfMu k

private lemma witnessIfMu_pos (k : ℕ) : 0 < witnessIfMu k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    simp only [witnessIfMu]; split_ifs
    · exact ih
    · have hrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      exact mul_pos (by linarith [div_lt_self (by norm_num : (0 : ℝ) < 1 / 5) hrt]) ih

private noncomputable def witnessIrScale : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => if 2 * witnessIrScale k ≤ 1 / 16 then witnessIrScale k else (witnessIrScale k) ^ 2

private lemma witnessIrScale_pos (k : ℕ) : 0 < witnessIrScale k := by
  induction k with
  | zero => norm_num [witnessIrScale]
  | succ k ih => simp only [witnessIrScale]; split_ifs <;> [exact ih; exact pow_pos ih 2]

/-- **Unified `Fin 2` witness**: on a single normalized strictly feasible SDO instance
`A := fun _ ↦ (1 / √2) • diagonal ![1, -1]`, `b := 0`, `C := 1` with orthonormal nullspace
basis `Q₂ : Matrix (UpperTriIdx 2) (Fin 2) ℝ`:
1. reindexing `ossMatrixM A Q₂ 1 ((1 / 2 : ℝ) • 1) 1` gives `M₃ : Matrix (Fin 3) (Fin 3) ℝ` with
   `M₃ᵀ * M₃ = diagonal ![1 / 4, 1, 1]`, `‖M₃‖ = 1`, `‖M₃⁻¹‖ = 2`, `M₃.l2CondNumber = 2`,
   satisfying the `chebyshevNormalApprox_err_of_opNorm_eq_one` and `normalHornerEval` bounds at
   `κ = 2`, `ξ = 1 / 4`, `d = chebyshevDegBound 2 (1 / 4)` with `v ≠ 0`;
2. an active `IsIfQipmRun` trajectory satisfies `(X_if 0 * S_if 0).trace = 2 > 1 / 2`,
   `X_if 1 ≠ X_if 0`, and converges via `ifQipm_converges`;
3. an active `IsFeasibleIrRun` trajectory satisfies `(X_ir 0 * S_ir 0).trace = 1 / 2 > 1 / 16`,
   `X_ir 1 ≠ X_ir 0`, and converges via `feasibleIrRun_converges`. -/
theorem exists_classical_if_ipm_and_ir_witness_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (Q₂ : Matrix (UpperTriIdx 2) (Fin 2) ℝ) (M₃ : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)
      (X_if S_if : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y_if : ℕ → Fin 1 → ℝ) (μ_if : ℕ → ℝ)
      (X_ir S_ir : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y_ir : ℕ → Fin 1 → ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      IsUnit M₃ ∧ M₃ᵀ * M₃ = diagonal ![1 / 4, 1, 1] ∧
      ‖M₃‖ = 1 ∧ ‖M₃⁻¹‖ = 2 ∧ M₃.l2CondNumber = 2 ∧
      v ≠ 0 ∧ 0 < ‖WithLp.toLp 2 (M₃⁻¹ *ᵥ v)‖ ∧
      ‖WithLp.toLp 2 (chebyshevNormalApprox M₃ v 2 (chebyshevDegBound 2 (1 / 4)) - M₃⁻¹ *ᵥ v)‖ ≤
        (1 / 4 : ℝ) * ‖WithLp.toLp 2 (M₃⁻¹ *ᵥ v)‖ ∧
      chebyshevNormalApprox M₃ v 2 (chebyshevDegBound 2 (1 / 4)) =
        normalHornerEval M₃ (M₃ᵀ *ᵥ v)
          (chebyshevInvApproxPoly 2 (chebyshevDegBound 2 (1 / 4))).natDegree
          (chebyshevInvApproxPoly 2 (chebyshevDegBound 2 (1 / 4))) ∧
      (X_if 0 * S_if 0).trace = 2 ∧ X_if 1 ≠ X_if 0 ∧
      IsIfQipmRun A b C Q₂ (1 / 4) (1 / 5) (1 / 50) (1 / 2) X_if y_if S_if μ_if ∧
      (X_if (ifQipmIterBound 2 (1 / 5) (1 / 50) (μ_if 0) (1 / 2)) *
        S_if (ifQipmIterBound 2 (1 / 5) (1 / 50) (μ_if 0) (1 / 2))).trace ≤ 1 / 2 ∧
      (X_ir 0 * S_ir 0).trace = 1 / 2 ∧ X_ir 1 ≠ X_ir 0 ∧
      IsFeasibleIrRun A b C (1 / 2) (1 / 16) X_ir y_ir S_ir ∧
      (X_ir (feasibleIrIterBound (1 / 2) (1 / 16)) *
        S_ir (feasibleIrIterBound (1 / 2) (1 / 16))).trace ≤ 1 / 16 := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := normDiffDiagA 2
  let b : Fin 1 → ℝ := 0; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  obtain ⟨hA, hAli, hAtr, -, hipc⟩ := normDiffDiagA_props (n := 2) le_rfl
  obtain ⟨d, Q₂, hQ₂_orth, hQ₂⟩ := exists_orthonormal_isSdoNullspaceBasis A
  have hd2 : d = 2 := by simpa using card_eq_sub_of_isSdoNullspaceBasis hA hAli hQ₂
  subst hd2
  let M : Matrix (UpperTriIdx 2) (Fin 1 ⊕ Fin 2) ℝ := ossMatrixM A Q₂ 1 ((1 / 2 : ℝ) • 1) 1
  have h14 : (fun _ : Fin 1 ↦ (1 / 2 : ℝ) ^ 2) = fun _ ↦ (1 / 4 : ℝ) := by ext; norm_num
  have hMtM : Mᵀ * M =
      diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) := by
    rw [← h14]; exact (normDiffDiagA_ossGram (n := 2) le_rfl hQ₂_orth hQ₂ (1 / 2)).2
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    M.submatrix upperTriTwoEquiv.symm (finSumFinEquiv (m := 1) (n := 2)).symm
  have hM₃tM₃ : M₃ᵀ * M₃ = diagonal ![1 / 4, 1, 1] := by
    have hsub : M₃ᵀ * M₃ = (Mᵀ * M).submatrix
        (finSumFinEquiv (m := 1) (n := 2)).symm (finSumFinEquiv (m := 1) (n := 2)).symm := by
      dsimp only [M₃]; rw [Matrix.transpose_submatrix]
      exact Matrix.submatrix_mul_equiv Mᵀ M (finSumFinEquiv (m := 1) (n := 2)).symm
        upperTriTwoEquiv.symm (finSumFinEquiv (m := 1) (n := 2)).symm
    have h0 : (finSumFinEquiv (m := 1) (n := 2)).symm (0 : Fin 3) = Sum.inl 0 :=
      finSumFinEquiv_symm_apply_castAdd (n := 2) (0 : Fin 1)
    have h1 : (finSumFinEquiv (m := 1) (n := 2)).symm (1 : Fin 3) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (m := 1) (0 : Fin 2)
    have h2 : (finSumFinEquiv (m := 1) (n := 2)).symm (2 : Fin 3) = Sum.inr 1 :=
      finSumFinEquiv_symm_apply_natAdd (m := 1) (1 : Fin 2)
    rw [hsub, hMtM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, h0, h1, h2]
  have hM₃_det : IsUnit M₃.det := by
    have hdet_sq : M₃.det * M₃.det = 1 / 4 := by
      have h1 : (M₃ᵀ * M₃).det = (diagonal ![(1 / 4 : ℝ), 1, 1]).det := congrArg det hM₃tM₃
      rw [det_mul, det_transpose, det_diagonal, Fin.prod_univ_three] at h1
      norm_num at h1; exact h1
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hdet_sq; norm_num at hdet_sq
  have hM₃_unit : IsUnit M₃ := (Matrix.isUnit_iff_isUnit_det M₃).mpr hM₃_det
  have hnorm_d1 : ‖(![(1 / 4 : ℝ), 1, 1] : Fin 3 → ℝ)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        fin_cases i <;> simp; norm_num)
      (by simpa using norm_le_pi_norm (![(1 / 4 : ℝ), 1, 1] : Fin 3 → ℝ) 1)
  have hM₃_norm : ‖M₃‖ = 1 := by
    have hsq : ‖M₃‖ ^ 2 = 1 := by
      calc ‖M₃‖ ^ 2 = ‖M₃‖ * ‖M₃‖ := sq _
        _ = ‖M₃ᴴ * M₃‖ := (l2_opNorm_conjTranspose_mul_self M₃).symm
        _ = ‖M₃ᵀ * M₃‖ := by rw [conjTranspose_eq_transpose_of_trivial]
        _ = 1 := by rw [hM₃tM₃, l2_opNorm_diagonal, hnorm_d1]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg M₃])
  have hGram_inv : M₃⁻¹ * (M₃⁻¹)ᵀ = diagonal ![4, 1, 1] := by
    have hprod : (M₃ᵀ * M₃) * (M₃⁻¹ * (M₃⁻¹)ᵀ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₃, mul_nonsing_inv M₃ hM₃_det, Matrix.one_mul,
        ← transpose_mul, nonsing_inv_mul M₃ hM₃_det, transpose_one]
    have hdiag_mul : diagonal ![(4 : ℝ), 1, 1] * (M₃ᵀ * M₃) = 1 := by
      rw [hM₃tM₃, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc M₃⁻¹ * (M₃⁻¹)ᵀ = (diagonal ![(4 : ℝ), 1, 1] * (M₃ᵀ * M₃)) * (M₃⁻¹ * (M₃⁻¹)ᵀ) := by
          rw [hdiag_mul, Matrix.one_mul]
      _ = diagonal ![4, 1, 1] := by rw [Matrix.mul_assoc, hprod, Matrix.mul_one]
  have hnorm_d4 : ‖(![(4 : ℝ), 1, 1] : Fin 3 → ℝ)‖ = 4 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![(4 : ℝ), 1, 1] : Fin 3 → ℝ) 0)
  have hM₃inv_norm : ‖M₃⁻¹‖ = 2 := by
    have hsq : ‖M₃⁻¹‖ ^ 2 = 2 ^ 2 := by
      calc ‖M₃⁻¹‖ ^ 2 = ‖(M₃⁻¹)ᴴ‖ ^ 2 := by rw [l2_opNorm_conjTranspose]
        _ = ‖(M₃⁻¹)ᵀ‖ * ‖(M₃⁻¹)ᵀ‖ := by rw [conjTranspose_eq_transpose_of_trivial, sq]
        _ = ‖((M₃⁻¹)ᵀ)ᴴ * (M₃⁻¹)ᵀ‖ := (l2_opNorm_conjTranspose_mul_self _).symm
        _ = ‖M₃⁻¹ * (M₃⁻¹)ᵀ‖ := by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
        _ = 2 ^ 2 := by rw [hGram_inv, l2_opNorm_diagonal, hnorm_d4]; norm_num
    have hfac : (‖M₃⁻¹‖ - 2) * (‖M₃⁻¹‖ + 2) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).elim (fun h ↦ by linarith)
      (fun h ↦ by linarith [norm_nonneg M₃⁻¹])
  have hM₃_cond : M₃.l2CondNumber = 2 := by rw [l2CondNumber_def, hM₃_norm, hM₃inv_norm, one_mul]
  let v : Fin 3 → ℝ := ![1, 0, 0]
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [v] at h
  have hMinvv_pos : 0 < ‖WithLp.toLp 2 (M₃⁻¹ *ᵥ v)‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne <| by
    have h1 := congrArg (M₃ *ᵥ ·) (congrArg WithLp.ofLp h0)
    rwa [WithLp.ofLp_zero, mulVec_mulVec, mul_nonsing_inv M₃ hM₃_det, one_mulVec, mulVec_zero] at h1
  have hcheb_err := (chebyshevNormalApprox_err_of_opNorm_eq_one v hM₃_unit hM₃_norm
    hM₃_cond.le (d := chebyshevDegBound 2 (1 / 4))).2 (ξ := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by rw [chebyshevDegBound_def])
  have hcheb_horner :=
    chebyshevNormalApprox_eq_normalHornerEval M₃ v 2 (chebyshevDegBound 2 (1 / 4))
  have hA_tr_c : ∀ c : ℝ, ∀ i : Fin 1, (A i * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 0 :=
    fun c i ↦ by
      simp only [A, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, hAtr i, mul_zero]
  have hP_int : ∀ c : ℝ, 0 < c → IsSdoPrimalInterior A b (c • 1) := fun c hc ↦
    isSdoPrimalInterior_iff.mpr ⟨PosDef.one.smul hc, fun i ↦ by simpa [b] using hA_tr_c c i⟩
  have hD_int : IsSdoDualInterior A C 0 1 :=
    isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero A 1).symm, PosDef.one⟩
  have hcp : ∀ c : ℝ, 0 < c → IsSdoCentralPath A b C c (c • 1) 0 1 := fun c hc ↦
    isSdoCentralPath_iff.mpr ⟨hP_int c hc, hD_int, by simp⟩
  have htr_c : ∀ c : ℝ, ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1).trace = 2 * c :=
    fun c ↦ by simp [trace_smul, trace_one, mul_comm]
  have hrt_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  let X_if : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ witnessIfMu k • 1
  let S_if : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let y_if : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hXif1_ne : X_if 1 ≠ X_if 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    have hμ1 : witnessIfMu 1 = 1 - (1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100 := by
      simp [witnessIfMu]; norm_num
    simp only [X_if, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      show witnessIfMu 0 = 1 from rfl, hμ1] at h00
    have : (1 / 10 : ℝ) < (1 / 5 : ℝ) / Real.sqrt 2 :=
      (lt_div_iff₀ (zero_lt_one.trans hrt_gt1)).mpr (by nlinarith [Real.sq_sqrt zero_le_two])
    linarith
  have hrun_if : IsIfQipmRun A b C Q₂ (1 / 4) (1 / 5) (1 / 50) (1 / 2)
      X_if y_if S_if witnessIfMu := by
    refine isIfQipmRun_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, hA, hQ₂,
      (hcp (witnessIfMu 0) (witnessIfMu_pos 0)).isInFrobeniusNeighborhood
        (witnessIfMu_pos 0) (by norm_num),
      by dsimp [X_if, S_if]; simpa using htr_c (witnessIfMu 0),
      fun k ↦ isIfQipmStep_iff.mpr ⟨?_, ?_⟩⟩
    · intro hle
      have hle' : 2 * witnessIfMu k ≤ 1 / 2 := by simpa using hle
      have hμ_eq : witnessIfMu (k + 1) = witnessIfMu k := by
        simp only [witnessIfMu]; split_ifs with hc <;> [rfl; exact absurd hle' hc]
      exact ⟨by dsimp [X_if]; rw [hμ_eq], rfl, rfl, hμ_eq⟩
    · intro hgt
      have hgt' : ¬ (2 * witnessIfMu k ≤ 1 / 2) := by simpa using not_le.mpr hgt
      set μk := witnessIfMu k; have hμk_pos : 0 < μk := witnessIfMu_pos k
      set cΔ : ℝ := (-(1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100) * μk
      let ΔX : Matrix (Fin 2) (Fin 2) ℝ := cΔ • 1
      let rc : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 100 : ℝ) * μk) • 1
      have hΔX_symm : ΔX.IsSymm := isSymm_one.smul cΔ
      have hnull : sdoConstraintMatrix A *ᵥ ΔX.svec = 0 := by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [sdoConstraintMatrix_mulVec_svec 0 (hA 0) hΔX_symm, Pi.zero_apply]; exact hA_tr_c cΔ 0
      obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 ΔX.svec hnull
      have hP_unit : IsUnit (sdpNtScalingG (X_if k) (S_if k)) :=
        isUnit_sdpNtScalingG (PosDef.one.smul hμk_pos) PosDef.one
      have hrc_norm : matrixFrobNorm rc ≤ (1 / 50 : ℝ) * μk := by
        have h1 : matrixFrobNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.sqrt 2 := by
          rw [matrixFrobNorm_def]; simp [Fin.sum_univ_two]; norm_num
        rw [show rc = ((1 / 100 : ℝ) * μk) • 1 from rfl, matrixFrobNorm_smul,
          Real.norm_eq_abs, abs_of_pos (by positivity), h1]
        have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
        nlinarith
      have hoss : IsInexactOssStep A Q₂ (sdpNtScalingG (X_if k) (S_if k))
          (X_if k) (S_if k) (1 - (1 / 5) / Real.sqrt 2) μk (1 / 50) lam 0 ΔX 0 rc := by
        refine isInexactOssStep_iff.mpr ⟨isSymm_one.smul _, hrc_norm, ?_, ?_, by simp⟩
        · rw [hlam, mulVec_zero, mulVec_zero, sub_zero,
            ← add_zero (ossMatrixE (sdpNtScalingG (X_if k) (S_if k)) (S_if k) *ᵥ ΔX.svec),
            ← mulVec_zero (ossMatrixF (sdpNtScalingG (X_if k) (S_if k)) (X_if k)), ← svec_zero,
            ossMatrixE_mulVec_add_ossMatrixF_mulVec _
              (isHermitian_iff_isSymm.mp (PosDef.one.smul hμk_pos).isHermitian)
              isSymm_one hΔX_symm isSymm_zero,
            Matrix.mul_zero, zero_add, show S_if k = 1 from rfl, Matrix.mul_one,
            ossRhs_def, Matrix.mul_one, show X_if k = μk • 1 from rfl,
            zhangTransform_smul_one hP_unit, zhangTransform_smul_one hP_unit]
          congr 1; ext i j
          simp only [rc, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          split_ifs <;> ring
        · rw [hlam, svecInv_svec hΔX_symm]
      have hμ_next : witnessIfMu (k + 1) = (1 - (1 / 5 : ℝ) / Real.sqrt 2 + 1 / 100) * μk := by
        simp only [witnessIfMu, μk]; split_ifs with hc <;> [exact absurd hc hgt'; rfl]
      exact ⟨lam, 0, ΔX, 0, rc, hoss,
        by dsimp [X_if]; rw [hμ_next, ← add_smul]; congr 1; dsimp [cΔ]; ring,
        by simp [y_if], by simp [S_if],
        by dsimp [X_if, S_if]; simpa using htr_c (witnessIfMu (k + 1)),
        (hcp _ (witnessIfMu_pos _)).isInFrobeniusNeighborhood (witnessIfMu_pos _) (by norm_num)⟩
  let X_ir : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ witnessIrScale k • 1
  let S_ir : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let y_ir : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hXir1_ne : X_ir 1 ≠ X_ir 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [X_ir, witnessIrScale] at h00; norm_num at h00
  have hrun_ir : IsFeasibleIrRun A b C (1 / 2) (1 / 16) X_ir y_ir S_ir := by
    refine isFeasibleIrRun_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      hP_int _ (witnessIrScale_pos 0), hD_int,
      by dsimp [X_ir, S_ir, witnessIrScale]; rw [htr_c]; norm_num,
      fun k ↦ isFeasibleIrStep_iff.mpr ⟨?_, ?_⟩⟩
    · intro hle
      have hle' : 2 * witnessIrScale k ≤ 1 / 16 := by
        dsimp [X_ir, S_ir] at hle; rwa [htr_c] at hle
      have hsc : witnessIrScale (k + 1) = witnessIrScale k := by
        simp only [witnessIrScale]; split_ifs with hc <;> [rfl; exact absurd hle' hc]
      exact ⟨by dsimp [X_ir]; rw [hsc], rfl, rfl⟩
    · intro hgt
      have hgt' : ¬ (2 * witnessIrScale k ≤ 1 / 16) := by
        dsimp [X_ir, S_ir] at hgt; rw [htr_c] at hgt; linarith
      set ck := witnessIrScale k; have hck_pos : 0 < ck := witnessIrScale_pos k
      set η : ℝ := 1 / (2 * ck); have hη_pos : 0 < η := one_div_pos.mpr (by linarith)
      have hη_eq : 1 / (X_ir k * S_ir k).trace = η := by dsimp [X_ir, S_ir]; rw [htr_c]
      have hsc : witnessIrScale (k + 1) = ck ^ 2 := by
        simp only [witnessIrScale]; split_ifs with hc <;> [exact absurd hc hgt'; rfl]
      rw [hη_eq]
      refine ⟨(η * (ck ^ 2 - ck)) • 1, 0, η • 1, ?_, ?_, by simp [y_ir],
        by dsimp [S_ir, y_ir, C]; exact (sdoDualSlack_zero A 1).symm⟩
      · have hsum1 : (η * (ck ^ 2 - ck)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + η • X_ir k =
            (η * ck ^ 2) • 1 := by
          dsimp [X_ir]; rw [smul_smul, ← add_smul]; congr 1; ring
        have hsum2 : η • X_ir k + (η * (ck ^ 2 - ck)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (η * ck ^ 2) • 1 := by rw [add_comm, hsum1]
        refine isFeasibleRefiningInteriorEpsOptimal_iff.mpr
          ⟨isFeasibleRefiningPrimalInterior_iff.mpr ⟨hA_tr_c _,
            by rw [hsum1]; exact PosDef.one.smul (by positivity)⟩,
            isFeasibleRefiningDualInterior_iff.mpr
              ⟨(sdoDualSlack_zero A (η • 1)).symm, PosDef.one.smul hη_pos⟩, ?_⟩
        rw [hsum2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, trace_smul,
          trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
        calc (η * ck ^ 2 * η) * 2 = 2 * (1 / (2 * ck)) ^ 2 * ck ^ 2 := by dsimp [η]; ring
          _ ≤ 1 / 2 := by field_simp [hck_pos.ne']; norm_num
      · dsimp [X_ir]; rw [hsc, smul_smul, ← add_smul]; congr 1
        have heq_alg : ck + η⁻¹ * (η * (ck ^ 2 - ck)) = ck ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]; ring
        exact heq_alg.symm
  exact ⟨A, b, C, Q₂, M₃, v, X_if, S_if, y_if, witnessIfMu, X_ir, S_ir, y_ir,
    hA, hAli, hipc, hQ₂_orth, hQ₂, hM₃_unit, hM₃tM₃, hM₃_norm, hM₃inv_norm, hM₃_cond,
    hv_ne, hMinvv_pos, hcheb_err, hcheb_horner,
    by dsimp [X_if, S_if, witnessIfMu]; rw [htr_c]; norm_num, hXif1_ne, hrun_if,
    ifQipm_converges (n := 2) (by norm_num) hrun_if le_rfl,
    by dsimp [X_ir, S_ir, witnessIrScale]; rw [htr_c]; norm_num, hXir1_ne, hrun_ir,
    feasibleIrRun_converges hrun_ir le_rfl⟩

end UnifiedWitnessFinTwo

end Papers.arxiv_2312_11253

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Generalized degenerate stirling numbers arising from degenerate boson normal ordering",
   arXiv:2305.04302 (v1), https://arxiv.org/abs/2305.04302v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04302.BosonFockOperators

import Papers.arxiv_2305_04302.DegenerateLah

/-!
# Coherent-State Expectations, Generating Functions, and Divergence

This module develops the coherent-state evaluations, formal and convergent generating functions,
operator pull-through recurrence bridges, number-state series identities, and analytic divergence
for the generalized degenerate $(r, r)$-Bell and degenerate $r$-Bell polynomials on `SymFock ℂ`,
under standard Lean axioms.

## Main declarations

- `genDegBellEval_diag_coherentState`, `genDegBellNumber_diag_eq_coherentState`: coherent-state
  expectation and alternating-difference formula for $\phi_{n,\lambda}^{(r,r)}(|z|^2)$ and
  $\phi_{n,\lambda}^{(r,r)}$.
- `coherentState_genDegDiag_powerSeries`, `not_summable_genDegBellEval_diag_div_factorial`:
  formal exponential generating series in $\mathbb{C}\llbracket X \rrbracket$ and analytic
  divergence for $r \ge 2$, $z \ne 0$, $t \ne 0$.
- `inner_coherentState_bosonNumber_add_degDescFactorial`,
  `coherentState_bosonNumber_add_degExp_powerSeries`, `degRBell_coherentState_powerSeries_eq`,
  `hasSum_coherentState_bosonNumber_add_degExp`, `tsum_coherentState_bosonNumber_add_degExp`,
  `tsum_degRBell_coherentState_eq`: coherent-state expectation and formal/convergent exponential
  generating series for degenerate $r$-Bell polynomials.
- `coherentState_degFactOp_succ_bridge`,
  `derivative_coherentState_bosonNumber_add_degExp_powerSeries`: Fock-space operator pull-through
  bridge and formal derivative identity.
- `hasSum_inner_coherentState_genDegDiag_numberState`,
  `inner_coherentState_genDegDiag_eq_tsum_numberState`,
  `genDegBellEval_diag_norm_sq_eq_tsum_numberState`, `genDegBellNumber_diag_eq_tsum_numberState`:
  number-state `HasSum`/`tsum` series representations.
- `exists_bosonCoherentStates_witness`: non-vacuity, non-commutativity, and separation witnesses on
  `SymFock ℂ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.04302v1`):

- Section 2 (lines 517–576, 602–698): Eqs. (36)–(38), (42)–(48), and Theorems 7–11
  (`genDegBellEval_diag_coherentState`, `genDegBellNumber_diag_eq_coherentState`,
  `coherentState_genDegDiag_powerSeries`, `not_summable_genDegBellEval_diag_div_factorial`,
  `inner_coherentState_bosonNumber_add_degDescFactorial`,
  `coherentState_bosonNumber_add_degExp_powerSeries`, `degRBell_coherentState_powerSeries_eq`,
  `hasSum_coherentState_bosonNumber_add_degExp`, `tsum_degRBell_coherentState_eq`,
  `coherentState_degFactOp_succ_bridge`,
  `derivative_coherentState_bosonNumber_add_degExp_powerSeries`,
  `inner_coherentState_genDegDiag_eq_tsum_numberState`,
  `genDegBellEval_diag_norm_sq_eq_tsum_numberState`, `genDegBellNumber_diag_eq_tsum_numberState`).

## Formalization Notes

- Eq. (38) and Theorem 8 (`main.tex` lines 559–576) express the generating series
  $\sum_{n=0}^{\infty} \phi_{n,\lambda}^{(r,r)}(\lvert z \rvert^2)\frac{t^n}{n!}$ as a numerical
  identity for every $r \ge 1$; this holds in the formal power series ring $\mathbb{C}\llbracket X
  \rrbracket$ (`coherentState_genDegDiag_powerSeries`), whereas the scalar series diverges
  analytically for all $r \ge 2$, $z \ne 0$, $t \ne 0$, and $\lambda \in \mathbb{R}$
  (`not_summable_genDegBellEval_diag_div_factorial`). See also `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset PaperLib.SymmetricFock Polynomial Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal PowerSeries Topology

namespace Papers.arxiv_2305_04302

private lemma inv_factorial_eq_ratCast' (n : ℕ) :
    algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) = (n.factorial : ℂ)⁻¹ := by
  rw [one_div, map_inv₀, map_natCast]

private lemma neg_one_pow_mul_neg_one_pow_complex {m k : ℕ} (h : k ≤ m) :
    (-1 : ℂ) ^ m * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (m - k) := by
  rw [← pow_add, show m + k = (m - k) + 2 * k by omega, pow_add, pow_mul]; simp

/-! ### 1. Coherent-State Formulas and Formal Generating Series for $(r, r)$-Bell Polynomials -/

section DiagonalBellGenerating

/-- Coherent-state expectation and alternating-difference formula for diagonal
generalized degenerate $(r, r)$-Bell polynomials:
$\phi_{n, \lambda}^{(r, r)}(|z|^2)
= \langle z \mid \prod_{k=0}^{n-1} ((a^\dag)^r a^r - k\lambda) \mid z \rangle
= \sum_{p=0}^{nr} \sum_{k=p}^{nr} \frac{(-1)^{k-p}}{k!} \binom{k}{p} ((p)_r)_{n, \lambda}
(|z|^2)^k$. -/
theorem genDegBellEval_diag_coherentState (lam z : ℂ) (r n : ℕ) :
    genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r n =
      ⟪coherentState z,
        (((List.range n).map fun k : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ r -
              ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ ∧
    ⟪coherentState z,
        (((List.range n).map fun k : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ r -
              ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ =
      ∑ p ∈ Finset.range (n * r + 1), ∑ k ∈ Finset.Icc p (n * r),
        ((-1 : ℂ) ^ (k - p) / (k.factorial : ℂ)) * (k.choose p : ℂ) *
          degenerateDescFactorial lam ((descPochhammer ℂ r).eval (p : ℂ)) n *
          ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k := by
  have hord := (boson_genDegNormalOrder lam (r := r) (s := r) le_rfl n).2
  simp only [Nat.sub_self, pow_zero, mul_zero, one_mul] at hord
  have hfirst :
      genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r n =
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate ^ r * bosonAnnihil ^ r -
                ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ := by
    rw [hord, genDegBellEval_def]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      inner_sum, inner_smul_right, inner_coherentState_bosonCreate_pow_mul_bosonAnnihil_pow]
  refine ⟨hfirst, ?_⟩
  rw [← hfirst, genDegBellEval_def]
  have hterm : ∀ k ∈ Finset.range (n * r + 1),
      genDegStirlingSecond lam r r n k * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k =
        ∑ p ∈ Finset.range (n * r + 1),
          if p ≤ k then
            ((-1 : ℂ) ^ (k - p) / (k.factorial : ℂ)) * (k.choose p : ℂ) *
              degenerateDescFactorial lam ((descPochhammer ℂ r).eval (p : ℂ)) n *
              ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k
          else 0 := fun k hk ↦ by
    have hk_le : k ≤ n * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilt : (Finset.range (n * r + 1)).filter (· ≤ k) = Finset.range (k + 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [genDegStirlingSecond_self_eq_inv_factorial_mul_sum, inv_factorial_eq_ratCast',
      Finset.mul_sum, Finset.sum_mul, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hpk
    · rw [← div_eq_mul_inv]
      calc
        (-1 : ℂ) ^ k * (k.factorial : ℂ)⁻¹ *
            ((-1 : ℂ) ^ p * (k.choose p : ℂ) *
              degenerateDescFactorial lam ((descPochhammer ℂ r).eval (p : ℂ)) n) *
            ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k
          = (((-1 : ℂ) ^ k * (-1 : ℂ) ^ p) / (k.factorial : ℂ)) * (k.choose p : ℂ) *
              degenerateDescFactorial lam ((descPochhammer ℂ r).eval (p : ℂ)) n *
              ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k := by
            rw [div_eq_mul_inv]; ring
        _ = _ := by rw [neg_one_pow_mul_neg_one_pow_complex hpk]
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- Unit-circle specialization ($|z| = 1$) of `genDegBellEval_diag_coherentState` giving
$\phi_{n, \lambda}^{(r, r)}$. -/
theorem genDegBellNumber_diag_eq_coherentState (lam : ℂ) {z : ℂ} (hz : ‖z‖ = 1) (r n : ℕ) :
    genDegBellNumber lam r r n =
      ⟪coherentState z,
        (((List.range n).map fun k : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ r -
              ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ ∧
    ⟪coherentState z,
        (((List.range n).map fun k : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ r -
              ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ =
      ∑ p ∈ Finset.range (n * r + 1), ∑ k ∈ Finset.Icc p (n * r),
        ((-1 : ℂ) ^ (k - p) / (k.factorial : ℂ)) * (k.choose p : ℂ) *
          degenerateDescFactorial lam ((descPochhammer ℂ r).eval (p : ℂ)) n := by
  have h := genDegBellEval_diag_coherentState lam z r n
  simp only [hz, one_pow, Complex.ofReal_one, ← genDegBellNumber_def, mul_one] at h
  exact h

/-- Formal exponential generating series in $\mathbb{C}\llbracket X \rrbracket$ for the
diagonal generalized degenerate $(r, r)$-Bell polynomials via coherent-state expectations:
$\sum_{n=0}^{\infty} \langle z \mid ((a^\dag)^r a^r)_{n, \lambda} \mid z \rangle \frac{X^n}{n!}
= \sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r, r)}(|z|^2) \frac{X^n}{n!}$. -/
theorem coherentState_genDegDiag_powerSeries (lam z : ℂ) (r : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate ^ r * bosonAnnihil ^ r -
                ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ) =
      PowerSeries.mk (fun n : ℕ ↦
        (n.factorial : ℂ)⁻¹ * genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r n) := by
  ext n
  simp only [PowerSeries.coeff_mk, (genDegBellEval_diag_coherentState lam z r n).1]

end DiagonalBellGenerating

/-! ### 2. Degenerate $r$-Bell Generating Functions and Pull-Through Bridge -/

section DegenerateRBellGenerating

/-- Coherent-state expectation of the shifted degenerate number operator:
$\langle z \mid (a^\dag a + r)_{n, \lambda} \mid z \rangle = \phi_{n, \lambda}^{(r)}(|z|^2)$. -/
theorem inner_coherentState_bosonNumber_add_degDescFactorial (lam z : ℂ) (r n : ℕ) :
    ⟪coherentState z,
        (((List.range n).map fun k : ℕ ↦
            bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
              ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ =
      degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r n := by
  rw [bosonNumber_add_degDescFactorial_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, inner_smul_right, inner_coherentState_bosonCreate_pow_mul_bosonAnnihil_pow,
    degRBellEval_def]

/-- Formal exponential generating series in $\mathbb{C}\llbracket X \rrbracket$ for the
shifted coherent-state expectation:
$\sum_{n=0}^{\infty} \langle z \mid (a^\dag a + r)_{n, \lambda} \mid z \rangle \frac{X^n}{n!}
= e_\lambda^r(X)\, \exp\bigl(|z|^2 (e_\lambda(X) - 1)\bigr)$. -/
theorem coherentState_bosonNumber_add_degExp_powerSeries (lam z : ℂ) (r : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ) =
      PowerSeries.degExp lam (r : ℂ) *
        (PowerSeries.exp ℂ).subst
          (PowerSeries.C ((‖z‖ ^ 2 : ℝ) : ℂ) * (PowerSeries.degExp lam 1 - 1)) := by
  have h := degRBell_powerSeries_eq lam ((‖z‖ ^ 2 : ℝ) : ℂ) r
  convert h using 1
  ext n
  simp only [PowerSeries.coeff_mk, inner_coherentState_bosonNumber_add_degDescFactorial,
    inv_factorial_eq_ratCast']

/-- Convergent real-analytic coherent-state generating series for $|\lambda t| < 1$:
$\sum_{n=0}^{\infty} \langle z \mid (a^\dag a + r)_{n, \lambda} \mid z \rangle \frac{t^n}{n!}
= e_\lambda^r(t)\, \exp\bigl(|z|^2 (e_\lambda(t) - 1)\bigr)$. -/
theorem hasSum_coherentState_bosonNumber_add_degExp {lam : ℝ} (z : ℂ) (r : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * (lam : ℂ)) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ * ((t : ℂ) ^ n / (n.factorial : ℂ)))
      ((Real.degenerateExp lam (r : ℝ) t : ℂ) *
        Complex.exp (((‖z‖ ^ 2 : ℝ) : ℂ) * ((Real.degenerateExp lam 1 t : ℂ) - 1))) := by
  have hc := Complex.ofRealCLM.hasSum (hasSum_degRBellEval_norm_sq (lam := lam) z r ht)
  rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [Complex.ofRealCLM_apply, inner_coherentState_bosonNumber_add_degDescFactorial]
  have hmap := map_degRBellEval Complex.ofRealHom lam (‖z‖ ^ 2) r n
  have hpoly : ((degRBellEval lam (‖z‖ ^ 2) r n : ℝ) : ℂ) =
      degRBellEval (lam : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) r n := by simpa using hmap
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    at hpoly ⊢
  rw [hpoly]

/-- `tsum` form of `hasSum_coherentState_bosonNumber_add_degExp` for $|\lambda t| < 1$. -/
theorem tsum_coherentState_bosonNumber_add_degExp {lam : ℝ} (z : ℂ) (r : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    ∑' n : ℕ,
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * (lam : ℂ)) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ * ((t : ℂ) ^ n / (n.factorial : ℂ)) =
      (Real.degenerateExp lam (r : ℝ) t : ℂ) *
        Complex.exp (((‖z‖ ^ 2 : ℝ) : ℂ) * ((Real.degenerateExp lam 1 t : ℂ) - 1)) :=
  (hasSum_coherentState_bosonNumber_add_degExp z r ht).tsum_eq

/-- Combined formal exponential generating-series identity in $\mathbb{C}\llbracket X \rrbracket$
equating $\sum_{n=0}^{\infty} \phi_{n,\lambda}^{(r)}(|z|^2) \frac{X^n}{n!}$,
$\sum_{n=0}^{\infty} \langle z \mid (a^\dag a + r)_{n,\lambda} \mid z \rangle \frac{X^n}{n!}$, and
$e_\lambda^r(X)\, \exp\bigl(|z|^2 (e_\lambda(X) - 1)\bigr)$. -/
theorem degRBell_coherentState_powerSeries_eq (lam z : ℂ) (r : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦
        (n.factorial : ℂ)⁻¹ * degRBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r n) =
      PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ) ∧
    PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ) =
      PowerSeries.degExp lam (r : ℂ) *
        (PowerSeries.exp ℂ).subst
          (PowerSeries.C ((‖z‖ ^ 2 : ℝ) : ℂ) * (PowerSeries.degExp lam 1 - 1)) := by
  refine ⟨?_, coherentState_bosonNumber_add_degExp_powerSeries lam z r⟩
  ext n
  simp only [PowerSeries.coeff_mk, inner_coherentState_bosonNumber_add_degDescFactorial]

/-- Combined convergent generating-series identity for $|\lambda t| < 1$ equating
$\sum_{n=0}^{\infty} \phi_{n,\lambda}^{(r)}(|z|^2) \frac{t^n}{n!}$,
$\sum_{n=0}^{\infty} \langle z \mid (a^\dag a + r)_{n,\lambda} \mid z \rangle \frac{t^n}{n!}$, and
$e_\lambda^r(t)\, \exp\bigl(|z|^2 (e_\lambda(t) - 1)\bigr)$. -/
theorem tsum_degRBell_coherentState_eq {lam : ℝ} (z : ℂ) (r : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    (∑' n : ℕ,
        degRBellEval (lam : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) r n * ((t : ℂ) ^ n / (n.factorial : ℂ))) =
      (∑' n : ℕ,
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * (lam : ℂ)) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ * ((t : ℂ) ^ n / (n.factorial : ℂ))) ∧
    (∑' n : ℕ,
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
                ((k : ℂ) * (lam : ℂ)) • (1 : Module.End ℂ smoothFockSubmodule)).prod
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ * ((t : ℂ) ^ n / (n.factorial : ℂ))) =
      (Real.degenerateExp lam (r : ℝ) t : ℂ) *
        Complex.exp (((‖z‖ ^ 2 : ℝ) : ℂ) * ((Real.degenerateExp lam 1 t : ℂ) - 1)) := by
  refine ⟨tsum_congr fun n ↦ ?_, tsum_coherentState_bosonNumber_add_degExp z r ht⟩
  rw [inner_coherentState_bosonNumber_add_degDescFactorial]

/-- Fock-space operator pull-through bridge deriving the first recurrence directly from
$\langle z \mid (a^\dag a + r)_{n+1,\lambda} \mid z \rangle$:
combining `degFactOp_succ'`, `degFactOp_sub_lam_eq_sum`, `bosonNumber_mul_degFactOp`, and the
coherent-state eigenrelations recovers the shift recurrence. -/
theorem coherentState_degFactOp_succ_bridge (lam z : ℂ) (r n : ℕ) :
    ⟪coherentState z,
        (degFactOp (bosonCreate * bosonAnnihil + (r : ℂ) • 1) lam (n + 1)
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (-lam) ^ (n - k) * ((n - k).factorial : ℂ) *
          (((‖z‖ ^ 2 : ℝ) : ℂ) *
              ⟪coherentState z,
                (degFactOp (bosonCreate * bosonAnnihil + ((r + 1 : ℕ) : ℂ) • 1) lam k
                  (smoothCoherentState z) : SymFock ℂ)⟫_ℂ +
            (r : ℂ) *
              ⟪coherentState z,
                (degFactOp (bosonCreate * bosonAnnihil + (r : ℂ) • 1) lam k
                  (smoothCoherentState z) : SymFock ℂ)⟫_ℂ) := by
  rw [degFactOp_succ', degFactOp_sub_lam_eq_sum, Finset.mul_sum]
  simp only [mul_smul_comm, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degenerateDescFactorial_neg_self, add_mul, bosonNumber_mul_degFactOp, smul_mul_assoc,
    one_mul, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    inner_add_right, inner_smul_right, mul_apply_eq_comp, mul_apply_eq_comp,
    inner_coherentState_bosonCreate, bosonAnnihil_smoothCoherentState, map_smul,
    Submodule.coe_smul, inner_smul_right,
    ← mul_assoc ((starRingEnd ℂ) z), Complex.conj_mul', Complex.ofReal_pow]
  ring

/-- Formal $\frac{\mathrm{d}}{\mathrm{d}X}$ differential equation in $\mathbb{C}\llbracket X
\rrbracket$ for the coherent-state generating series of
$\langle z \mid (a^\dag a + r)_{n,\lambda} \mid z \rangle$. -/
theorem derivative_coherentState_bosonNumber_add_degExp_powerSeries (lam z : ℂ) (r : ℕ) :
    d⁄dX (PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
        ⟪coherentState z,
          (degFactOp (bosonCreate * bosonAnnihil + (r : ℂ) • 1) lam n
            (smoothCoherentState z) : SymFock ℂ)⟫_ℂ)) =
      PowerSeries.degExp lam (-lam) *
        (PowerSeries.C ((‖z‖ ^ 2 : ℝ) : ℂ) *
            PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
              ⟪coherentState z,
                (degFactOp (bosonCreate * bosonAnnihil + ((r + 1 : ℕ) : ℂ) • 1) lam n
                  (smoothCoherentState z) : SymFock ℂ)⟫_ℂ) +
          PowerSeries.C (r : ℂ) *
            PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
              ⟪coherentState z,
                (degFactOp (bosonCreate * bosonAnnihil + (r : ℂ) • 1) lam n
                  (smoothCoherentState z) : SymFock ℂ)⟫_ℂ)) := by
  have h := derivative_degRBell_powerSeries_eq_shift lam ((‖z‖ ^ 2 : ℝ) : ℂ) r
  convert h using 2 <;>
    · ext n
      simp only [PowerSeries.coeff_mk, degFactOp_def,
        inner_coherentState_bosonNumber_add_degDescFactorial, inv_factorial_eq_ratCast']

end DegenerateRBellGenerating

/-! ### 3. Number-State Expansions and Analytic Divergence for $r \ge 2$ -/

section NumberStateAndDivergence

/-- Number-state `HasSum` expansion of the coherent-state expectation:
$\langle z \mid \prod_{l=0}^{k-1} ((a^\dag)^r a^r - l\lambda) \mid z \rangle
= e^{-|z|^2} \sum_{n=0}^{\infty} \frac{(|z|^2)^n}{n!} ((n)_r)_{k, \lambda}$. -/
theorem hasSum_inner_coherentState_genDegDiag_numberState (lam z : ℂ) (r k : ℕ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
          ((((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
            degenerateDescFactorial lam (n.descFactorial r : ℂ) k))
      ⟪coherentState z,
        (((List.range k).map fun l : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ r -
              ((l : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ := by
  have hs := (lp.summable_inner (𝕜 := ℂ) (coherentState z)
    (degFactOp (bosonCreate ^ r * bosonAnnihil ^ r) lam k
      (smoothCoherentState z) : SymFock ℂ)).hasSum
  rw [← lp.inner_eq_tsum] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hexp_conj : starRingEnd ℂ (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)) =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [show -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 = ((-(‖z‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.conj_ofReal]
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hsqrt : ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) =
      (n.factorial : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hfac_pos.le, Complex.ofReal_natCast]
  have hzz : (z * starRingEnd ℂ z) ^ n = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ n := by
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  rw [coe_degFactOp_bosonCreate_pow_mul_bosonAnnihil_pow_apply,
    inner_smul_right, coe_smoothCoherentState, coherentState_def, lp.coeFn_smul, Pi.smul_apply,
    inner_smul_left, inner_smul_right, expVec_apply, inner_smul_left, inner_smul_right,
    inner_symPow, RCLike.inner_apply, Complex.conj_ofReal, hexp_conj, Complex.ofReal_inv,
    ← mul_assoc (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2)), ← Complex.exp_add,
    show -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 + -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 = -((‖z‖ ^ 2 : ℝ) : ℂ) by ring,
    ← mul_assoc ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹), hsqrt, hzz, div_eq_mul_inv]
  ring

/-- Number-state `tsum` expansion of the coherent-state expectation:
$\langle z \mid \prod_{l=0}^{k-1} ((a^\dag)^r a^r - l\lambda) \mid z \rangle
= e^{-|z|^2} \sum_{n=0}^{\infty} \frac{(|z|^2)^n}{n!} ((n)_r)_{k, \lambda}$. -/
theorem inner_coherentState_genDegDiag_eq_tsum_numberState (lam z : ℂ) (r k : ℕ) :
    ⟪coherentState z,
        (((List.range k).map fun l : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ r -
              ((l : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ∑' n : ℕ, (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
          degenerateDescFactorial lam (n.descFactorial r : ℂ) k := by
  have hs := hasSum_inner_coherentState_genDegDiag_numberState lam z r k
  rw [← hs.tsum_eq, tsum_mul_left]

private lemma ofReal_genDegBellEval_diag (lam x : ℝ) (r n : ℕ) :
    ((genDegBellEval lam x r r n : ℝ) : ℂ) = genDegBellEval (lam : ℂ) (x : ℂ) r r n := by
  rw [genDegBellEval_def, genDegBellEval_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm := map_genDegStirlingSecond Complex.ofRealHom lam r r n j
  have hst : ((genDegStirlingSecond lam r r n j : ℝ) : ℂ) =
      genDegStirlingSecond (lam : ℂ) r r n j := by simpa using hm
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hst]

private lemma hasSum_genDegBellEval_diag_real (lam : ℝ) (z : ℂ) (r k : ℕ) :
    HasSum
      (fun n : ℕ ↦ Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
        degenerateDescFactorial lam (n.descFactorial r : ℝ) k)
      (genDegBellEval lam (‖z‖ ^ 2) r r k) := by
  have hraw := hasSum_inner_coherentState_genDegDiag_numberState (lam : ℂ) z r k
  rw [← (genDegBellEval_diag_coherentState (lam : ℂ) z r k).1,
    ← ofReal_genDegBellEval_diag lam (‖z‖ ^ 2) r k] at hraw
  have hc : (fun n : ℕ ↦ ((Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
      degenerateDescFactorial lam (n.descFactorial r : ℝ) k : ℝ) : ℂ)) =
      fun n : ℕ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ((((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
          degenerateDescFactorial (lam : ℂ) (n.descFactorial r : ℂ) k) := by
    ext n
    have hd := RingHom.map_degenerateDescFactorial Complex.ofRealHom lam (n.descFactorial r : ℝ) k
    have hdc : ((degenerateDescFactorial lam (n.descFactorial r : ℝ) k : ℝ) : ℂ) =
        degenerateDescFactorial (lam : ℂ) (n.descFactorial r : ℂ) k := by simpa using hd
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_neg, hdc, mul_assoc]
  rw [← hc] at hraw
  exact Complex.hasSum_ofReal.mp hraw

/-- Coherent-state number-state series for $\phi_{k, \lambda}^{(r, r)}(|z|^2)$ when $r, k \ge 1$:
$\phi_{k, \lambda}^{(r, r)}(|z|^2) = e^{-|z|^2} \sum_{n=1}^{\infty} \frac{(|z|^2)^n}{n!}
((n)_r)_{k, \lambda}$ (here indexed by `n : ℕ` via `n + 1`). -/
theorem genDegBellEval_diag_norm_sq_eq_tsum_numberState (lam : ℝ) (z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam (‖z‖ ^ 2) r r k =
      Real.exp (-(‖z‖ ^ 2)) *
        ∑' n : ℕ, ((‖z‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          degenerateDescFactorial lam ((n + 1).descFactorial r : ℝ) k := by
  have hs := hasSum_genDegBellEval_diag_real lam z r k
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  have h0 : Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      degenerateDescFactorial lam ((0 : ℕ).descFactorial r : ℝ) k = 0 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.zero_lt_succ r'), Nat.cast_zero,
      degenerateDescFactorial_zero_arg_succ, mul_zero]
  rw [h0, zero_add, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- Unit-circle specialization ($|z| = 1$) of `genDegBellEval_diag_norm_sq_eq_tsum_numberState`:
$\phi_{k, \lambda}^{(r, r)} = \frac{1}{e} \sum_{n=1}^{\infty} \frac{1}{n!} ((n)_r)_{k, \lambda}$.
-/
theorem genDegBellNumber_diag_eq_tsum_numberState (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k =
      (Real.exp 1)⁻¹ *
        ∑' n : ℕ, (((n + 1).factorial : ℝ))⁻¹ *
          degenerateDescFactorial lam ((n + 1).descFactorial r : ℝ) k := by
  have h := genDegBellEval_diag_norm_sq_eq_tsum_numberState lam (1 : ℂ) hr hk
  simpa only [norm_one, one_pow, one_div, Real.exp_neg, ← genDegBellNumber_def] using h

private lemma factorial_ge_div_exp_pow (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (m : ℝ)).summable
  have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have h1 := hsum.le_tsum m fun j _ ↦ by positivity
    rwa [(NormedSpace.expSeries_div_hasSum_exp (m : ℝ)).tsum_eq, ← Real.exp_eq_exp_ℝ] at h1
  have hexp : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, ← hexp]
  have hf : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have he : (0 : ℝ) < Real.exp m := Real.exp_pos _
  rw [div_le_iff₀ he]; rw [div_le_iff₀ hf] at hle; linarith

private lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma prod_range_le_prod_range {n : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ j < n, 0 ≤ f j) (hfg : ∀ j < n, f j ≤ g j) :
    ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul (ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj)))
      (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n))
      (Finset.prod_nonneg fun j hj ↦
        (hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).trans
          (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))

private lemma descFactorial_ge_half_sq {r m : ℕ} (hr : 2 ≤ r) (hm : 2 * r ≤ m) :
    ((m : ℝ) / 2) ^ 2 ≤ (m.descFactorial r : ℝ) := by
  have hprod : m.descFactorial r = ∏ j ∈ Finset.range r, (m - j) := by
    clear hr hm
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
  rw [hprod, Nat.cast_prod]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) / 2 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (by omega : 4 ≤ 2 * r) hm
    linarith
  have hterm : ∀ j < r, (m : ℝ) / 2 ≤ ((m - j : ℕ) : ℝ) := fun j hjr ↦ by
    rw [Nat.cast_sub (by omega : j ≤ m)]
    have hj_le : (j : ℝ) ≤ (m : ℝ) / 2 := by
      have : (2 : ℝ) * j ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ m)
      linarith
    linarith
  have h1 : ((m : ℝ) / 2) ^ r ≤ ∏ j ∈ Finset.range r, ((m - j : ℕ) : ℝ) := by
    calc
      ((m : ℝ) / 2) ^ r = ∏ _j ∈ Finset.range r, ((m : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range r, ((m - j : ℕ) : ℝ) :=
        prod_range_le_prod_range (fun _ _ ↦ by positivity) hterm
  exact (pow_le_pow_right₀ (by linarith) hr).trans h1

/-- Analytic divergence of the coherent-state exponential generating series when $r \ge 2$,
$z \ne 0$, and $t \ne 0$ (justifying the formal power series formulation): for every
$\lambda \in \mathbb{R}$,
$\sum_{n=0}^{\infty} \phi_{n, \lambda}^{(r, r)}(|z|^2) \frac{t^n}{n!}$ diverges. -/
theorem not_summable_genDegBellEval_diag_div_factorial {lam : ℝ} {r : ℕ} (hr : 2 ≤ r)
    {z t : ℂ} (hz : z ≠ 0) (ht : t ≠ 0) :
    ¬ Summable (fun n : ℕ ↦
      genDegBellEval (lam : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) r r n * (t ^ n / (n.factorial : ℂ))) := by
  intro hsum
  have htend : Tendsto (fun n : ℕ ↦
      ‖genDegBellEval (lam : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) r r n * (t ^ n / (n.factorial : ℂ))‖)
      atTop (𝓝 0) := by simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let x : ℝ := ‖z‖ ^ 2
  let τ : ℝ := ‖t‖
  have hx : 0 < x := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hτ : 0 < τ := norm_pos_iff.mpr ht
  let C0 : ℝ := (3 * |lam| * τ * Real.exp 1) ^ 2
  have hC0 : 0 ≤ C0 := sq_nonneg _
  let k : ℕ := N + 2 * r + Nat.ceil (16 * |lam|) +
    Nat.ceil (512 * (C0 + 1) * (Real.exp x + 1) / (x * τ ^ 2)) + 2
  have hk_pos : 1 ≤ k := by omega
  have hk_r : 2 * r ≤ k := by omega
  have hk_N : N ≤ 2 * k := by omega
  have hk_lam : 16 * |lam| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
    Nat.ceil (16 * |lam|) ≤ k))
  have hk_big : 512 * (C0 + 1) * (Real.exp x + 1) / (x * τ ^ 2) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (512 * (C0 + 1) * (Real.exp x + 1) / (x * τ ^ 2)) ≤ k))
  let n : ℕ := 2 * k
  have hlt1 : |genDegBellEval lam x r r n| * (τ ^ n / (n.factorial : ℝ)) < 1 := by
    have hnorm := hN n hk_N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      ← ofReal_genDegBellEval_diag lam x r n, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, norm_pow, Complex.norm_natCast] at hnorm
    exact hnorm
  have hsum_r := hasSum_genDegBellEval_diag_real lam z r n
  have hf_abs : Summable (fun m : ℕ ↦ ‖Real.exp (-x) * (x ^ m / (m.factorial : ℝ)) *
      degenerateDescFactorial lam (m.descFactorial r : ℝ) n‖) := hsum_r.summable.norm
  let B : ℝ := 2 * (n : ℝ) * |lam|
  let f : ℕ → ℝ := fun m ↦ Real.exp (-x) * (x ^ m / (m.factorial : ℝ)) *
    degenerateDescFactorial lam (m.descFactorial r : ℝ) n
  let f_good : ℕ → ℝ := fun m ↦ if B ≤ (m.descFactorial r : ℝ) then f m else 0
  let f_bad : ℕ → ℝ := fun m ↦ if B ≤ (m.descFactorial r : ℝ) then 0 else f m
  have hfg_sum : Summable f_good := Summable.of_norm_bounded hf_abs fun m ↦ by
    dsimp only [f_good]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hfb_sum : Summable f_bad := Summable.of_norm_bounded hf_abs fun m ↦ by
    dsimp only [f_bad]; split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have hsplit_tsum : genDegBellEval lam x r r n = ∑' m, f_good m + ∑' m, f_bad m := by
    rw [← hsum_r.tsum_eq, ← hfg_sum.tsum_add hfb_sum]
    exact tsum_congr fun m ↦ by dsimp only [f_good, f_bad, f]; split_ifs <;> ring
  have hgood_nonneg : ∀ m : ℕ, 0 ≤ f_good m := fun m ↦ by
    dsimp only [f_good]
    split_ifs with hm
    · refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) ?_
      refine Finset.prod_nonneg fun j hj ↦ ?_
      have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hjl : (j : ℝ) * lam ≤ (n : ℝ) * |lam| := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul_of_nonneg_right hj_le (abs_nonneg lam))
      linarith [show B = 2 * (n : ℝ) * |lam| from rfl]
    · exact le_rfl
  have hB_k : B ≤ (k.descFactorial r : ℝ) := by
    refine le_trans ?_ (descFactorial_ge_half_sq hr hk_r)
    have : B = 4 * (k : ℝ) * |lam| := by dsimp [B, n]; push_cast; ring
    rw [this]; nlinarith [hk_lam, (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hgood_ge : Real.exp (-x) * (x ^ k / (k.factorial : ℝ)) *
      ((k : ℝ) ^ 2 / 8) ^ n ≤ ∑' m, f_good m := by
    have hle := hfg_sum.le_tsum k fun j _ ↦ hgood_nonneg j
    dsimp only [f_good] at hle
    rw [ite_eq_left hB_k] at hle
    refine le_trans ?_ hle
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (by positivity))
    rw [degenerateDescFactorial_def]
    calc
      ((k : ℝ) ^ 2 / 8) ^ n = ∏ _j ∈ Finset.range n, ((k : ℝ) ^ 2 / 8) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range n, ((k.descFactorial r : ℝ) - (j : ℝ) * lam) := by
          refine prod_range_le_prod_range (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.le
          have hjl : (j : ℝ) * lam ≤ (n : ℝ) * |lam| := (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
            exact mul_le_mul_of_nonneg_right hj_le (abs_nonneg lam))
          have hhalf : (k : ℝ) ^ 2 / 8 ≤ (k.descFactorial r : ℝ) / 2 := by
            linarith [descFactorial_ge_half_sq hr hk_r]
          linarith [show B = 2 * (n : ℝ) * |lam| from rfl]
  have hbad_le : |∑' m, f_bad m| ≤ (3 * (n : ℝ) * |lam|) ^ n := by
    let g : ℕ → ℝ := fun m ↦ Real.exp (-x) * (x ^ m / (m.factorial : ℝ)) * (3 * (n : ℝ) * |lam|) ^ n
    have hg_sum : Summable g :=
      (((NormedSpace.expSeries_div_hasSum_exp x).summable.mul_left (Real.exp (-x))).mul_right
        ((3 * (n : ℝ) * |lam|) ^ n)).congr fun m ↦ by dsimp [g]
    have hfb_bound : ∀ m : ℕ, ‖f_bad m‖ ≤ g m := fun m ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f_bad]
      split_ifs with hm
      · rw [abs_zero]; dsimp [g]; positivity
      · push Not at hm
        dsimp only [f, g]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg (by positivity : 0 ≤ x ^ m / (m.factorial : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (by positivity))
        rw [degenerateDescFactorial_def, Finset.abs_prod]
        calc
          ∏ j ∈ Finset.range n, |(m.descFactorial r : ℝ) - (j : ℝ) * lam|
            ≤ ∏ _j ∈ Finset.range n, (3 * (n : ℝ) * |lam|) := by
              refine prod_range_le_prod_range (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
              have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.le
              calc
                |(m.descFactorial r : ℝ) - (j : ℝ) * lam|
                  ≤ |(m.descFactorial r : ℝ)| + |(j : ℝ) * lam| := abs_sub _ _
                _ = (m.descFactorial r : ℝ) + (j : ℝ) * |lam| := by
                    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
                      abs_of_nonneg (Nat.cast_nonneg j)]
                _ ≤ B + (n : ℝ) * |lam| := by gcongr
                _ = 3 * (n : ℝ) * |lam| := by dsimp [B]; ring
          _ = (3 * (n : ℝ) * |lam|) ^ n := by rw [Finset.prod_const, Finset.card_range]
    have hg_tsum : ∑' m, g m = (3 * (n : ℝ) * |lam|) ^ n := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
      rw [← Real.exp_eq_exp_ℝ] at hexp
      calc
        ∑' m, g m = (Real.exp (-x) * ∑' m : ℕ, x ^ m / (m.factorial : ℝ)) *
            (3 * (n : ℝ) * |lam|) ^ n := by simp_rw [g, tsum_mul_right, tsum_mul_left]
        _ = (Real.exp (-x) * Real.exp x) * (3 * (n : ℝ) * |lam|) ^ n := by rw [hexp]
        _ = (3 * (n : ℝ) * |lam|) ^ n := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    calc
      |∑' m, f_bad m| ≤ ∑' m, ‖f_bad m‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfb_sum.norm
      _ ≤ ∑' m, g m := Summable.tsum_le_tsum hfb_bound hfb_sum.norm hg_sum
      _ = (3 * (n : ℝ) * |lam|) ^ n := hg_tsum
  have hbad_scaled : |∑' m, f_bad m| * (τ ^ n / (n.factorial : ℝ)) ≤ C0 ^ k := by
    have hn_fac := factorial_ge_div_exp_pow n
    have hn0 : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
    have hn_pos : (0 : ℝ) < ((n : ℝ) / Real.exp 1) ^ n :=
      pow_pos (div_pos (by dsimp [n]; positivity) (Real.exp_pos 1)) n
    calc
      |∑' m, f_bad m| * (τ ^ n / (n.factorial : ℝ))
        ≤ (3 * (n : ℝ) * |lam|) ^ n * (τ ^ n / (((n : ℝ) / Real.exp 1) ^ n)) := by gcongr
      _ = ((3 * (n : ℝ) * |lam|) * (τ / ((n : ℝ) / Real.exp 1))) ^ n := by
          rw [← div_pow, ← mul_pow]
      _ = (3 * |lam| * τ * Real.exp 1) ^ n := by congr 1; field_simp [hn0]
      _ = C0 ^ k := by dsimp [C0, n]; rw [pow_mul]
  have hgood_scaled :
      Real.exp (-x) * ((k : ℝ) * x * τ ^ 2 / 256) ^ k ≤
        (∑' m, f_good m) * (τ ^ n / (n.factorial : ℝ)) := by
    have hk_fac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast factorial_le_pow_self k
    have hn_fac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
    have hfac_prod : (k.factorial : ℝ) * (n.factorial : ℝ) ≤ 4 ^ k * (k : ℝ) ^ (3 * k) := by
      have hn_pow : (n : ℝ) ^ n = 4 ^ k * (k : ℝ) ^ (2 * k) := by
        dsimp [n]; push_cast
        rw [mul_pow, pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num]
      calc
        (k.factorial : ℝ) * (n.factorial : ℝ) ≤ (k : ℝ) ^ k * (n : ℝ) ^ n := by gcongr
        _ = 4 ^ k * ((k : ℝ) ^ k * (k : ℝ) ^ (2 * k)) := by rw [hn_pow]; ring
        _ = 4 ^ k * (k : ℝ) ^ (3 * k) := by rw [← pow_add, show k + 2 * k = 3 * k by omega]
    have h1 : (Real.exp (-x) * (x ^ k / (k.factorial : ℝ)) * ((k : ℝ) ^ 2 / 8) ^ n) *
        (τ ^ n / (n.factorial : ℝ)) ≤ (∑' m, f_good m) * (τ ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hgood_ge (by positivity)
    refine le_trans ?_ h1
    have hnum_eq : (Real.exp (-x) * (x ^ k / (k.factorial : ℝ)) * ((k : ℝ) ^ 2 / 8) ^ n) *
        (τ ^ n / (n.factorial : ℝ)) =
        Real.exp (-x) * (x ^ k * τ ^ (2 * k) * (k : ℝ) ^ (4 * k)) /
          (64 ^ k * ((k.factorial : ℝ) * (n.factorial : ℝ))) := by
      dsimp [n]
      rw [div_pow, ← pow_mul, ← pow_mul, show 2 * (2 * k) = 4 * k by omega,
        pow_mul (8 : ℝ) 2 k, show (8 : ℝ) ^ 2 = 64 by norm_num]
      ring
    have htarget_eq : Real.exp (-x) * ((k : ℝ) * x * τ ^ 2 / 256) ^ k =
        Real.exp (-x) * (x ^ k * τ ^ (2 * k) * (k : ℝ) ^ (4 * k)) /
          (64 ^ k * (4 ^ k * (k : ℝ) ^ (3 * k))) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rw [div_pow, mul_pow, mul_pow, pow_mul τ 2 k,
        show (256 : ℝ) ^ k = 64 ^ k * 4 ^ k by rw [← mul_pow]; norm_num,
        show 4 * k = k + 3 * k by omega, pow_add (k : ℝ) k (3 * k)]
      field_simp [hk0]
    rw [hnum_eq, htarget_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hfac_prod (by positivity))
  have hgood_big : C0 ^ k + 1 ≤ Real.exp (-x) * ((k : ℝ) * x * τ ^ 2 / 256) ^ k := by
    have hbase : 2 * (C0 + 1) * (Real.exp x + 1) ≤ (k : ℝ) * x * τ ^ 2 / 256 := by
      have hxt : 0 < x * τ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hk_big hxt.le
      rw [div_mul_cancel₀ _ hxt.ne'] at this; linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase k
    have h_exp : 1 ≤ Real.exp (-x) * (Real.exp x + 1) ^ k := by
      have he1 : Real.exp x ≤ (Real.exp x + 1) ^ k := calc
        Real.exp x ≤ Real.exp x + 1 := by linarith
        _ = (Real.exp x + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Real.exp x + 1) ^ k := pow_le_pow_right₀ (by linarith [Real.exp_pos x]) hk_pos
      calc
        1 = Real.exp (-x) * Real.exp x := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-x) * (Real.exp x + 1) ^ k :=
          mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
    have h_C0 : C0 ^ k + 1 ≤ (2 * (C0 + 1)) ^ k := by
      have hc1 : C0 ^ k + 1 ≤ (C0 + 1) ^ k + (C0 + 1) ^ k := by
        linarith [pow_le_pow_left₀ hC0 (by linarith : C0 ≤ C0 + 1) k,
          (one_le_pow₀ (by linarith : 1 ≤ C0 + 1) : (1 : ℝ) ≤ (C0 + 1) ^ k)]
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_pos
      calc
        C0 ^ k + 1 ≤ 2 * (C0 + 1) ^ k := by linarith
        _ ≤ (2 : ℝ) ^ k * (C0 + 1) ^ k := mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = (2 * (C0 + 1)) ^ k := (mul_pow _ _ _).symm
    calc
      C0 ^ k + 1 ≤ 1 * (2 * (C0 + 1)) ^ k := by linarith
      _ ≤ (Real.exp (-x) * (Real.exp x + 1) ^ k) * (2 * (C0 + 1)) ^ k :=
        mul_le_mul_of_nonneg_right h_exp (by positivity)
      _ = Real.exp (-x) * (2 * (C0 + 1) * (Real.exp x + 1)) ^ k := by
        rw [mul_assoc, ← mul_pow, mul_comm (Real.exp x + 1)]
      _ ≤ Real.exp (-x) * ((k : ℝ) * x * τ ^ 2 / 256) ^ k :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have h1 : (∑' m, f_good m) * (τ ^ n / (n.factorial : ℝ)) -
      |∑' m, f_bad m| * (τ ^ n / (n.factorial : ℝ)) ≤
      |genDegBellEval lam x r r n| * (τ ^ n / (n.factorial : ℝ)) := by
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hsplit_tsum]
    have habs := abs_sub_abs_le_abs_add (∑' m, f_good m) (∑' m, f_bad m)
    rwa [abs_of_nonneg (tsum_nonneg hgood_nonneg)] at habs
  linarith [hgood_big, hgood_scaled, hbad_scaled, h1, hlt1]

end NumberStateAndDivergence

/-! ### 4. Non-Vacuity and Intended-Domain Witnesses -/

section Witnesses

/-- Intended-domain non-vacuity and separation witness on `SymFock ℂ` and `smoothFockSubmodule`:
verifies nontriviality of `smoothFockSubmodule`, non-commutativity of `bosonAnnihil` and
`bosonCreate`, concrete normal ordering at $(r, s, n) = (2, 1, 3)$, and separation between
$\lambda = 2$ and $\lambda = 0$ on coherent-state expectations. -/
theorem exists_bosonCoherentStates_witness :
    Nontrivial smoothFockSubmodule ∧
      bosonAnnihil * bosonCreate ≠ bosonCreate * bosonAnnihil ∧
      smoothCoherentState (2 : ℂ) ≠ smoothNumberState 2 ∧
      ⟪coherentState (2 : ℂ),
          ((((List.range 3).map fun k : ℕ ↦
              bosonCreate ^ 2 * bosonAnnihil ^ 1 -
                ((k : ℂ) * (2 : ℂ)) • bosonCreate ^ (2 - 1)).prod)
            (smoothCoherentState 2) : SymFock ℂ)⟫_ℂ =
        ⟪coherentState (2 : ℂ),
          ((bosonCreate ^ 3 * ∑ k ∈ Finset.range 4,
              genDegStirlingSecond (2 : ℂ) 2 1 3 k • (bosonCreate ^ k * bosonAnnihil ^ k))
            (smoothCoherentState 2) : SymFock ℂ)⟫_ℂ ∧
      ⟪coherentState (2 : ℂ),
          ((((List.range 3).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * (2 : ℂ)) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod)
            (smoothCoherentState 2) : SymFock ℂ)⟫_ℂ ≠
      ⟪coherentState (2 : ℂ),
          ((((List.range 3).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * (0 : ℂ)) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod)
            (smoothCoherentState 2) : SymFock ℂ)⟫_ℂ := by
  have hccr : bosonAnnihil * bosonCreate ≠ bosonCreate * bosonAnnihil := by
    intro h
    have hvac := congrArg (fun T : Module.End ℂ smoothFockSubmodule ↦ T smoothVacuum) h
    have hv0 : (bosonAnnihil * bosonCreate) smoothVacuum = smoothVacuum := by
      rw [mul_apply_eq_comp, ← smoothNumberState_zero, bosonCreate_smoothNumberState,
        map_smul, bosonAnnihil_smoothNumberState_succ]; simp
    have hv1 : (bosonCreate * bosonAnnihil) smoothVacuum = 0 := by
      rw [mul_apply_eq_comp, ← smoothNumberState_zero, bosonAnnihil_smoothNumberState_zero,
        map_zero]
    rw [hv0, hv1] at hvac
    exact vacuum_ne_zero (congrArg Subtype.val hvac)
  have hcoh_ne : smoothCoherentState (2 : ℂ) ≠ smoothNumberState 2 := by
    intro h
    have h0 := congrArg (fun Ψ : smoothFockSubmodule ↦ (Ψ : SymFock ℂ) 0) h
    rw [coe_smoothCoherentState, coe_smoothNumberState, numberState_apply_of_ne (by decide),
      coherentState_def, lp.coeFn_smul, Pi.smul_apply, expVec_apply] at h0
    have hn : ‖Complex.exp (-((‖(2 : ℂ)‖ ^ 2 : ℝ) : ℂ) / 2) •
        (((Real.sqrt ((0 : ℕ).factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow 0 (2 : ℂ)‖ = 0 := by
      rw [h0, norm_zero]
    rw [norm_smul, norm_smul, norm_symPow, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      Real.sqrt_one, inv_one, Complex.norm_real, Real.norm_eq_abs, abs_one, mul_one] at hn
    exact (Complex.exp_ne_zero _) (norm_eq_zero.mp hn)
  have h213 := (boson_genDegNormalOrder (2 : ℂ) (r := 2) (s := 1) (by decide) 3).2
  have hsep :
      ⟪coherentState (2 : ℂ),
          ((((List.range 3).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * (2 : ℂ)) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod)
            (smoothCoherentState 2) : SymFock ℂ)⟫_ℂ ≠
      ⟪coherentState (2 : ℂ),
          ((((List.range 3).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * (0 : ℂ)) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod)
            (smoothCoherentState 2) : SymFock ℂ)⟫_ℂ := by
    rw [inner_coherentState_bosonNumber_degDescFactorial,
      inner_coherentState_bosonNumber_degDescFactorial]
    have hnorm2 : ((‖(2 : ℂ)‖ ^ 2 : ℝ) : ℂ) = 4 := by norm_num
    rw [hnorm2, degenerateBellPoly_def, degenerateBellPoly_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateStirlingSecond_succ_zero, degenerateStirlingSecond_self,
      degenerateStirlingSecond_zero_left]
    have hs21 : degenerateStirlingSecond (2 : ℂ) 3 1 = 3 := by
      simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
        Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
    have hs22 : degenerateStirlingSecond (2 : ℂ) 3 2 = -3 := by
      simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
        Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
    rw [hs21, hs22, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [Nat.stirlingSecond]
  refine ⟨inferInstance, hccr, hcoh_ne, ?_, hsep⟩
  rw [h213]

end Witnesses

end Papers.arxiv_2305_04302

end

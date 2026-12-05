module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.CIRFiltering
public import Papers.arxiv_2310_00599.WFMoranRescaling

import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Counterexamples for Source Discrepancies

Genuine-carrier Lean 4 counterexamples witnessing the mathematical errata in Guillaume Kon Kam King,
Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate filtering via discrete dual
processes* (`arXiv:2310.00599`, `23.11.25_proofs.tex`), proved
under standard Lean axioms:

1. **Equation (5) at L299 (`\eqref{weights rearrangement after propagation}`)**: the display writes
   $w_{\mathbf{n}}$ inside $\sum_{\mathbf{m}} w_{\mathbf{n}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)$
   in place of $w_{\mathbf{m}}$. On the genuine CIR model ($\delta = 2, \gamma = 1, \sigma = 1,
   \Delta = 1, \theta = 2, w_m = \mathbf{1}_{m = 0}$), the literal formula vanishes at $n = 1$ while
   the true propagated weight is strictly positive, and the resulting density at $x = 0$ fails to
   match $\psi_\Delta(\nu)$.
2. **Proposition 4.1 at L604–610**: the statement omits the
   standing parameter condition $\theta \ge \gamma / \sigma^2$. When $\theta < \gamma / \sigma^2$,
   every birth rate $\lambda_m$ is strictly negative; at the boundary $\theta = \gamma / \sigma^2$,
   $x \mapsto h(x, m, \theta)$ is unbounded on $[0, \infty)$ for all $m \ge 1$.
3. **Proof of Proposition 5.1 at L863**: the expanded generator $2\mathcal{A}$ omits the factor
   $x_i$ in $-\sum_{i \ne j} \alpha_j \partial_{x_i}$. On `wfSimplex 2` at $x = (1/2, 1/2)$ with
   $\alpha = (1, 1)$ and $f(x) = x_1$, $2\mathcal{A} f(x) = 0$ while the literal L860–863 formula
   evaluates to $-1/2$.
4. **Rescaled Moran generator at L911–914**: the display for $\mathcal{C}_{|\mathbf{n}|}$ omits
   the $\frac{1}{2}$ factor while asserting $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f =
   \mathcal{A} f + O(|\mathbf{n}|^{-1})$. Along $n_k = (k + 1, k + 1)$ on `wfSimplex 2` with
   $\alpha = (3, 1)$ and $f(x) = x_1$, $|\mathbf{n}_k|^2 \mathcal{C}_{|\mathbf{n}_k|} f(x_{n_k}) -
   \mathcal{A} f(x_{n_k}) = 1/2$ for all $k \in \mathbb{N}$ (hence does not tend to $0$).

## Main declarations

* `literalL299PropWeights`, `erratum_L299_propWeights_and_density_mismatch`: genuine CIR
  counterexample to the literal L299 weight formula and propagated density.
* `erratum_L605_cirBirthRate_neg`, `erratum_L605_cirBirthRate_witness`,
  `erratum_L605_cirDualityFun_unbounded_at_boundary`: negative birth rates for
  $\theta < \gamma / \sigma^2$ and unbounded duality functions at $\theta = \gamma / \sigma^2$.
* `literalL863TwoWFGenerator`, `erratum_L863_two_wfGenerator_ne`: literal L860–863 formula vs
  `2 * wfGenerator` on `wfSimplex 2`.
* `erratum_L911_rescaledMoranGenerator_ne_wfGenerator`: concrete `wfSimplex 2` witness showing
  $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f - \mathcal{A} f \not\to 0$ without the $1/2$ factor.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`):
  L299 (`\eqref{weights rearrangement after propagation}`), L604–610 (`prop: CIR duality`),
  L860–863 (`prop: WF duality` proof), and L911–914 (rescaled Moran generator).
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2310_00599

/-! ### Erratum 1: Equation (5) at L299 (`w_n` vs `w_m`) -/

section ErratumL299

/-- Unshifted weight-rearrangement formula
$\sum_{\mathbf{m}} w_{\mathbf{n}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)$ using $w_{\mathbf{n}}$
instead of $w_{\mathbf{m}}$. -/
def literalL299PropWeights {M Θ : Type*} (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ)
    (w : M → ℝ) (n : M) : ℝ :=
  ∑' m, w n * pDual t θ m n

/-- Definitional equality for `literalL299PropWeights`. -/
lemma literalL299PropWeights_def {M Θ : Type*} (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ)
    (w : M → ℝ) :
    literalL299PropWeights pDual t θ w = fun n ↦ ∑' m, w n * pDual t θ m n := by rfl

/-- Pointwise evaluation of `literalL299PropWeights`. -/
@[simp, grind =] lemma literalL299PropWeights_apply {M Θ : Type*}
    (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ) (w : M → ℝ) (n : M) :
    literalL299PropWeights pDual t θ w n = ∑' m, w n * pDual t θ m n := by rfl

private lemma cirBDTransitionProb_at_zero_target {δ γ σ t θ : ℝ}
    (ht : 0 < t) (hθ : γ / σ ^ 2 ≤ θ) (m : ℕ) :
    cirBDTransitionProb δ γ σ t θ m 0 =
      (1 - cirTavareG γ σ θ t) ^ m *
        (TauCeti.Probability.negativeBinomialMeasure (δ / 2)
          (cirTavareH γ σ θ t)).real {0} := by
  simp [cirBDTransitionProb_apply, not_le.mpr ht, hθ]

private lemma gammaPDFReal_one_add_zero (r : ℝ) (n : ℕ) :
    ProbabilityTheory.gammaPDFReal (1 + (n : ℝ)) r 0 = if n = 0 then r else 0 := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg le_rfl]
  cases n with
  | zero =>
    simp [Real.Gamma_one]
  | succ k =>
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (1 + ((k + 1 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) by ring, Real.zero_rpow hne]
    simp

/-- **Counterexample to the unshifted $w_{\mathbf{n}}$ propagation formula**: on the genuine CIR
HMM ($\delta = 2, \gamma = 1, \sigma = 1, \Delta = 1, \theta = 2 \ge \gamma/\sigma^2$) with
normalized point-mass weights $w_m = \mathbf{1}_{m = 0}$, `literalL299PropWeights` gives weight `0`
at $n = 1$ while the true propagated weight is strictly positive, and the resulting mixture
density at $x = 0 \in \mathrm{cirDomain}$ strictly exceeds $\psi_\Delta(\nu)(0)$. -/
theorem erratum_L299_propWeights_and_density_mismatch :
    let θ : CIRParam 1 1 := ⟨2, by norm_num⟩
    let w : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 0
    let pDual : ℝ → CIRParam 1 1 → ℕ → ℕ → ℝ :=
      fun t ϑ m n ↦ cirBDTransitionProb 2 1 1 t ϑ.1 m n
    let h : ℝ → ℕ → CIRParam 1 1 → ℝ := fun x m ϑ ↦ cirDualityFun 2 1 1 x m ϑ.1
    let π₀ := cirPriorDensity 2 1 1
    (∀ m, 0 ≤ w m) ∧ Summable w ∧ (∑' m, w m = 1) ∧
    literalL299PropWeights pDual 1 θ w 1 = 0 ∧
    0 < propWeights pDual 1 θ w 1 ∧
    literalL299PropWeights pDual 1 θ w ≠ propWeights pDual 1 θ w ∧
    (0 : ℝ) ∈ cirDomain ∧
    propOp volume (cirTransitionDensity 2 1 1) 1 (dualityMixture h π₀ w θ) 0 <
      dualityMixture h π₀ (literalL299PropWeights pDual 1 θ w) θ 0 := by
  dsimp only
  let θ : CIRParam 1 1 := ⟨2, by norm_num⟩
  let w : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 0
  let pDual : ℝ → CIRParam 1 1 → ℕ → ℕ → ℝ :=
    fun t ϑ m n ↦ cirBDTransitionProb 2 1 1 t ϑ.1 m n
  let h : ℝ → ℕ → CIRParam 1 1 → ℝ := fun x m ϑ ↦ cirDualityFun 2 1 1 x m ϑ.1
  let π₀ := cirPriorDensity 2 1 1
  have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_sum : Summable w := summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
    have hm0 : m ≠ 0 := by simpa using hm
    simp [w, hm0]
  have hw_one : ∑' m, w m = 1 := by
    rw [tsum_eq_single 0]
    · simp [w]
    · intro m hm; simp [w, hm]
  have hθ_le : (1 : ℝ) / 1 ^ 2 ≤ θ.1 := by simp [θ]
  have hp_pos : 0 < cirTavareH 1 1 2 1 := cirTavareH_pos zero_lt_one zero_lt_one zero_lt_one hθ_le
  have hp_lt : cirTavareH 1 1 2 1 < 1 := by
    have h1 := one_sub_cirTavareH_eq zero_lt_one zero_lt_one zero_lt_one hθ_le
    have hc := cirScaleRate_pos zero_lt_one zero_lt_one zero_lt_one
    have hpos : 0 < 1 - cirTavareH 1 1 2 1 := by
      rw [h1]; exact div_pos (by norm_num) (by linarith)
    linarith
  have hlit_1 : literalL299PropWeights pDual 1 θ w 1 = 0 := by
    simp [literalL299PropWeights_apply, w]
  have htrue_1 : 0 < propWeights pDual 1 θ w 1 := by
    have heq : propWeights pDual 1 θ w 1 = cirBDTransitionProb 2 1 1 1 2 0 1 := by
      rw [propWeights_apply, tsum_eq_single 0]
      · simp [w, pDual, θ]
      · intro m hm; simp [w, hm]
    rw [heq, cirBDTransitionProb_apply]
    simp only [not_le.mpr zero_lt_one, show (1 : ℝ) / 1 ^ 2 ≤ 2 by norm_num, ↓reduceIte,
      Nat.zero_min, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
      Nat.cast_one, pow_zero, Nat.sub_zero, mul_one, one_mul, Nat.sub_self]
    rw [show (2 : ℝ) / 2 + (0 : ℕ) = 1 by norm_num,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton (by norm_num) hp_pos hp_lt.le,
      TauCeti.Probability.negativeBinomialWeightReal_pos_iff (by norm_num) hp_pos hp_lt.le]
    exact Or.inr ⟨zero_lt_one, hp_lt⟩
  have hne_w : literalL299PropWeights pDual 1 θ w ≠ propWeights pDual 1 θ w := by
    intro heq
    have h0 := congrFun heq 1
    linarith
  have hg_pos := cirTavareG_pos zero_lt_one zero_lt_one zero_lt_one hθ_le
  have hg_lt := cirTavareG_lt_one zero_lt_one zero_lt_one zero_lt_one hθ_le
  have hnb0_pos : 0 < (TauCeti.Probability.negativeBinomialMeasure 1
      (cirTavareH 1 1 2 1)).real {0} := by
    rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton (by norm_num) hp_pos hp_lt.le,
      TauCeti.Probability.negativeBinomialWeightReal_pos_iff (by norm_num) hp_pos hp_lt.le]
    exact Or.inl rfl
  have hp10_pos : 0 < pDual 1 θ 1 0 := by
    dsimp [pDual, θ]
    rw [cirBDTransitionProb_at_zero_target zero_lt_one hθ_le 1]
    simp only [pow_one, show (2 : ℝ) / 2 = 1 by norm_num]
    exact mul_pos (sub_pos.mpr hg_lt) hnb0_pos
  have hp_sum0 : Summable (fun m ↦ pDual 1 θ m 0) := by
    have heq : (fun m ↦ pDual 1 θ m 0) = fun m ↦
        (1 - cirTavareG 1 1 2 1) ^ m *
          (TauCeti.Probability.negativeBinomialMeasure 1 (cirTavareH 1 1 2 1)).real {0} := by
      ext m; dsimp [pDual, θ]
      rw [cirBDTransitionProb_at_zero_target zero_lt_one hθ_le m,
        show (2 : ℝ) / 2 = 1 by norm_num]
    rw [heq]
    refine (summable_geometric_of_lt_one (sub_nonneg.mpr hg_lt.le) (by linarith)).mul_right _
  have hprop_eq : propOp volume (cirTransitionDensity 2 1 1) 1 (dualityMixture h π₀ w θ) 0 =
      2 * pDual 1 θ 0 0 := by
    have h1 := cir_isReversibleSignalDensity (δ := 2) (γ := 1) (σ := 1)
      (by norm_num) zero_lt_one zero_lt_one
    have h2 := cir_isIntegrableConjugateDualityFamily (δ := 2) (γ := 1) (σ := 1) (τ := 1)
      (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    have h3 := cir_isDiscreteDualProcess (δ := 2) (γ := 1) (σ := 1)
      (by norm_num) zero_lt_one zero_lt_one
    have hpp := (prop_prop_and_update_of_integrable h1 h2 h3 hw_nn hw_sum hw_one θ).1
      (t := 1) zero_lt_one
    rw [hpp.2.2.2 0, dualityMixture_apply]
    have hterm : ∀ n : ℕ, propWeights pDual 1 θ w n *
        dualityFamilyDensity h π₀ 0 n θ =
        if n = 0 then propWeights pDual 1 θ w 0 * 2 else 0 := fun n ↦ by
      rw [dualityFamilyDensity_apply, cirDualityFun_mul_prior_eq_gammaPDFReal
        (by norm_num) zero_lt_one zero_lt_one _ n 0,
        show (2 : ℝ) / 2 + (n : ℝ) = 1 + (n : ℝ) by norm_num,
        gammaPDFReal_one_add_zero θ.1 n, show (θ : ℝ) = 2 from rfl]
      split_ifs with h0
      · subst h0; rfl
      · rw [mul_zero]
    rw [tsum_congr hterm, tsum_ite_eq]
    have hpw0 : propWeights pDual 1 θ w 0 = pDual 1 θ 0 0 := by
      rw [propWeights_apply, tsum_eq_single 0]
      · simp [w]
      · intro m hm; simp [w, hm]
    rw [hpw0, mul_comm]
  have hlit_eq : dualityMixture h π₀ (literalL299PropWeights pDual 1 θ w) θ 0 =
      2 * ∑' m, pDual 1 θ m 0 := by
    rw [dualityMixture_apply]
    have hterm : ∀ n : ℕ, literalL299PropWeights pDual 1 θ w n *
        dualityFamilyDensity h π₀ 0 n θ =
        if n = 0 then literalL299PropWeights pDual 1 θ w 0 * 2 else 0 := fun n ↦ by
      rw [dualityFamilyDensity_apply, cirDualityFun_mul_prior_eq_gammaPDFReal
        (by norm_num) zero_lt_one zero_lt_one _ n 0,
        show (2 : ℝ) / 2 + (n : ℝ) = 1 + (n : ℝ) by norm_num,
        gammaPDFReal_one_add_zero θ.1 n, show (θ : ℝ) = 2 from rfl]
      split_ifs with h0
      · subst h0; rfl
      · rw [mul_zero]
    rw [tsum_congr hterm, tsum_ite_eq]
    rw [literalL299PropWeights_apply]
    simp only [w, ↓reduceIte, one_mul, mul_comm]
  have hsum_gt : pDual 1 θ 0 0 < ∑' m, pDual 1 θ m 0 := by
    have hpair : pDual 1 θ 0 0 + pDual 1 θ 1 0 ≤ ∑' m, pDual 1 θ m 0 :=
      hp_sum0.sum_le_tsum {0, 1} (fun m _ ↦ cirBDTransitionProb_nonneg
        zero_lt_one zero_lt_one zero_le_one hθ_le m 0) |>.trans_eq'
          (Finset.sum_pair (by decide))
    linarith
  exact ⟨hw_nn, hw_sum, hw_one, hlit_1, htrue_1, hne_w, (mem_cirDomain 0).mpr le_rfl,
    by rw [hprop_eq, hlit_eq]; linarith⟩

end ErratumL299

/-! ### Erratum 2: Proposition 4.1 at L604–610 (`θ ≥ γ / σ^2`) -/

section ErratumL605

/-- For any $\delta, \sigma > 0$, whenever $\theta < \gamma / \sigma^2$, the CIR dual birth rate
$\lambda_m = 2\sigma^2(\delta/2 + m)(\theta - \gamma/\sigma^2)$ is strictly negative for all
$m \in \mathbb{N}$ (invalidating the B&D chain when the condition $\theta \ge \gamma / \sigma^2$
is omitted). -/
theorem erratum_L605_cirBirthRate_neg {δ γ σ θ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hθ : θ < γ / σ ^ 2) (m : ℕ) : cirBirthRate δ γ σ θ m < 0 := by
  rw [cirBirthRate_apply]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hθ)

/-- Concrete numerical witness for `erratum_L605_cirBirthRate_neg` at
$\delta = 2, \gamma = 1, \sigma = 1, \theta = 1/2, m = 0$. -/
theorem erratum_L605_cirBirthRate_witness :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      cirBirthRate 2 1 1 (1 / 2) 0 = -1 ∧ cirBirthRate 2 1 1 (1 / 2) 0 < 0 := by
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, by norm_num, ?_, ?_⟩
  · rw [cirBirthRate_apply]; norm_num
  · exact erratum_L605_cirBirthRate_neg (by norm_num) zero_lt_one (by norm_num) 0

/-- At the prior boundary $\theta = \gamma / \sigma^2$, the CIR duality function $x \mapsto h(x, m,
\theta)$ is unbounded above on `cirDomain = [0, ∞)` for every $m \ge 1$ (so the bounded-observable
hypothesis of the Jansen–Kurt semigroup bridge fails at $\theta = \gamma / \sigma^2$). -/
theorem erratum_L605_cirDualityFun_unbounded_at_boundary {δ γ σ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ C : ℝ, ∀ x ∈ cirDomain, cirDualityFun δ γ σ x m (γ / σ ^ 2) ≤ C := by
  rintro ⟨C, hC⟩
  let c : ℝ := (Real.Gamma (δ / 2) / Real.Gamma (δ / 2 + m)) *
    (γ / σ ^ 2) ^ (-(δ / 2)) * (γ / σ ^ 2) ^ (δ / 2 + m)
  have hβ : 0 < γ / σ ^ 2 := div_pos hγ (pow_pos hσ 2)
  have hc : 0 < c := by
    have := Real.Gamma_pos_of_pos (half_pos hδ)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < δ / 2 + (m : ℝ))
    have := Real.rpow_pos_of_pos hβ (-(δ / 2))
    have := Real.rpow_pos_of_pos hβ (δ / 2 + (m : ℝ))
    dsimp [c]; positivity
  let x : ℝ := max 1 ((|C| + 1) / c)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx_dom : x ∈ cirDomain := (mem_cirDomain x).mpr (le_trans zero_le_one hx1)
  have hval : cirDualityFun δ γ σ x m (γ / σ ^ 2) = c * x ^ m := by
    rw [cirDualityFun_apply, sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one]
  have hxm : x ≤ x ^ m := le_self_pow₀ hx1 (by omega)
  have hcx : |C| + 1 ≤ c * x := by
    have hdiv : (|C| + 1) / c ≤ x := le_max_right _ _
    exact (div_le_iff₀ hc).mp hdiv |>.trans_eq (mul_comm _ _)
  have hgt : C < c * x ^ m := by
    have h1 : C ≤ |C| := le_abs_self C
    have h2 : c * x ≤ c * x ^ m := mul_le_mul_of_nonneg_left hxm hc.le
    linarith
  exact (not_le_of_gt hgt) (hval ▸ hC x hx_dom)

end ErratumL605

/-! ### Erratum 3: Proof of Proposition 5.1 at L863 (missing `x_i` factor in `2\AA`) -/

section ErratumL863

/-- Candidate expression for $2\mathcal{A} f(x)$ in which the final cross-drift sum
$-\sum_{1 \le i \ne j \le K} \alpha_j \partial_{x_i} f(x)$ omits the factor $x_i$. -/
def literalL863TwoWFGenerator {K : ℕ} (α : Fin K → ℝ)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  let g : (Fin K → ℝ) → ℝ := fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)
  let y : Fin K → ℝ := EuclideanSpace.equiv (Fin K) ℝ x
  (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      y i * y j * ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial i g) y) -
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      y i * y j * ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial j g) y) +
    (∑ i : Fin K, α i * ∑ j ∈ Finset.univ.erase i, y j * ProbabilityTheory.coordPartial i g y) -
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, α j * ProbabilityTheory.coordPartial i g y)

private lemma coordPartial_proj0 (i : Fin 2) (y : Fin 2 → ℝ) :
    ProbabilityTheory.coordPartial i (fun z : Fin 2 → ℝ ↦ z 0) y = if i = 0 then 1 else 0 := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  fin_cases i <;> dsimp
  · have hfun : (fun t : ℝ ↦ Function.update y 0 t 0) = fun t ↦ t := funext fun t ↦ by simp
    rw [hfun, deriv_id'']
  · have hfun : (fun t : ℝ ↦ Function.update y 1 t 0) = fun _ ↦ y 0 :=
      funext fun t ↦ by simp
    rw [hfun, deriv_const]

private lemma coordPartial2_proj0 (i j : Fin 2) (y : Fin 2 → ℝ) :
    ProbabilityTheory.coordPartial i
      (ProbabilityTheory.coordPartial j (fun z : Fin 2 → ℝ ↦ z 0)) y = 0 := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ ProbabilityTheory.coordPartial j
      (fun z : Fin 2 → ℝ ↦ z 0) (Function.update y i t)) =
      fun _ ↦ if j = 0 then (1 : ℝ) else 0 := funext fun t ↦ coordPartial_proj0 j _
  rw [hfun, deriv_const]

/-- **Counterexample to the $x_i$-omitting formula `literalL863TwoWFGenerator` for $2\mathcal{A}$**:
on `wfSimplex 2` with $\alpha = (1, 1)$, $x = (1/2, 1/2)$, and smooth coordinate observable
$f(z) = z_0$, we have $2\mathcal{A} f(x) = 0$ while `literalL863TwoWFGenerator` evaluates to
$-1/2 \ne 0$. -/
theorem erratum_L863_two_wfGenerator_ne :
    let α : Fin 2 → ℝ := ![1, 1]
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    (∀ i, 0 < α i) ∧ x ∈ wfSimplex 2 ∧
      2 * wfGenerator α f x = 0 ∧
      literalL863TwoWFGenerator α f x = -(1 / 2) ∧
      literalL863TwoWFGenerator α f x ≠ 2 * wfGenerator α f x := by
  dsimp only
  let α : Fin 2 → ℝ := ![1, 1]
  let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 1 / 2]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hx_coord : ∀ i : Fin 2, x i = 1 / 2 := fun i ↦ by
    fin_cases i <;> simp [x, PiLp.toLp_apply]
  have hx_sim : x ∈ wfSimplex 2 := by
    rw [mem_wfSimplex_iff]
    refine ⟨fun i ↦ by rw [hx_coord i]; norm_num, ?_⟩
    rw [Fin.sum_univ_two, hx_coord 0, hx_coord 1]; norm_num
  have hg_eq : (fun y : Fin 2 → ℝ ↦ f ((EuclideanSpace.equiv (Fin 2) ℝ).symm y)) =
      fun y ↦ y 0 := funext fun y ↦ by
    simp [f, EuclideanSpace.equiv, PiLp.toLp_apply]
  have hwf0 : 2 * wfGenerator α f x = 0 := by
    rw [wfGenerator_apply, ProbabilityTheory.multivariateDiffusionGenerator_apply, hg_eq]
    simp only [coordPartial_proj0, coordPartial2_proj0, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_two]
    simp [wfDrift_apply, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, α, hx_coord]
    norm_num
  have hlit : literalL863TwoWFGenerator α f x = -(1 / 2) := by
    rw [literalL863TwoWFGenerator, hg_eq]
    simp only [coordPartial_proj0, coordPartial2_proj0, mul_zero, Finset.sum_const_zero, sub_self,
      zero_add]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [EuclideanSpace.equiv, α, hx_coord]
    norm_num
  exact ⟨hα, hx_sim, hwf0, hlit, by rw [hwf0, hlit]; norm_num⟩

end ErratumL863

/-! ### Erratum 4: Rescaled Moran generator at L911–914 (missing `1/2` factor) -/

section ErratumL911

/-- **Counterexample to the unscaled limit $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f =
\mathcal{A} f + O(|\mathbf{n}|^{-1})$**: on `wfSimplex 2` with $\alpha = (3, 1)$,
$f(z) = z_0$, and diagonal Moran sequence $n_k = (k + 1, k + 1)$, the rescaled generator without
the $1/2$ prefactor satisfies $|\mathbf{n}_k|^2 \mathcal{C}_{|\mathbf{n}_k|} f(x_{n_k}) = 1$
and $\mathcal{A} f(x_{n_k}) = 1/2$ for every $k \in \mathbb{N}$ (consistent with the general $C^2$
limit $2 \mathcal{A} f$ proved in `rescaledMoranGenerator_unscaled_limit_gap`). -/
theorem erratum_L911_rescaledMoranGenerator_ne_wfGenerator :
    let α : Fin 2 → ℝ := ![3, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    let n : ℕ → MultiIndex 2 := fun k ↦ ![k + 1, k + 1]
    (∀ i, 0 < α i) ∧
    (∀ k : ℕ, 1 ≤ multiIndexTotal (n k) ∧ rescaledMoranPoint (n k) ∈ wfSimplex 2) ∧
    (∀ k : ℕ, (multiIndexTotal (n k) : ℝ) ^ 2 *
        rescaledMoranGenerator α (n k) f (rescaledMoranPoint (n k)) = 1) ∧
    (∀ k : ℕ, wfGenerator α f (rescaledMoranPoint (n k)) = 1 / 2) ∧
    (∀ k : ℕ, (multiIndexTotal (n k) : ℝ) ^ 2 *
        rescaledMoranGenerator α (n k) f (rescaledMoranPoint (n k)) -
      wfGenerator α f (rescaledMoranPoint (n k)) = 1 / 2) ∧
    ¬ Tendsto (fun k : ℕ ↦ (multiIndexTotal (n k) : ℝ) ^ 2 *
        rescaledMoranGenerator α (n k) f (rescaledMoranPoint (n k)) -
      wfGenerator α f (rescaledMoranPoint (n k))) atTop (nhds 0) := by
  dsimp only
  let α : Fin 2 → ℝ := ![3, 1]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  let n : ℕ → MultiIndex 2 := fun k ↦ ![k + 1, k + 1]
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have htot : ∀ k : ℕ, multiIndexTotal (n k) = 2 * (k + 1) := fun k ↦ by
    rw [multiIndexTotal_apply, Fin.sum_univ_two]; simp [n]; omega
  have hmem : ∀ k : ℕ, 1 ≤ multiIndexTotal (n k) ∧ rescaledMoranPoint (n k) ∈ wfSimplex 2 :=
    fun k ↦ by
      have h1 : 1 ≤ multiIndexTotal (n k) := by rw [htot k]; omega
      exact ⟨h1, rescaledMoranPoint_mem_wfSimplex h1⟩
  have hpt : ∀ k : ℕ, ∀ i : Fin 2, rescaledMoranPoint (n k) i = 1 / 2 := fun k i ↦ by
    rw [rescaledMoranPoint_apply, htot k]
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    fin_cases i <;> simp [n] <;> field_simp [hk0]
  have hres : ∀ k : ℕ, (multiIndexTotal (n k) : ℝ) ^ 2 *
      rescaledMoranGenerator α (n k) f (rescaledMoranPoint (n k)) = 1 := fun k ↦ by
    rw [rescaledMoranGenerator_apply]
    dsimp only
    rw [Fin.sum_univ_two, htot k]
    have hN0 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    have hf01 : f (rescaledMoranPoint (n k) -
        EuclideanSpace.single 0 (1 / ((2 * (k + 1) : ℕ) : ℝ)) +
        EuclideanSpace.single 1 (1 / ((2 * (k + 1) : ℕ) : ℝ))) -
        f (rescaledMoranPoint (n k)) = -(1 / ((2 * (k + 1) : ℕ) : ℝ)) := by
      simp [f, PiLp.add_apply, PiLp.sub_apply]
    have hf10 : f (rescaledMoranPoint (n k) -
        EuclideanSpace.single 1 (1 / ((2 * (k + 1) : ℕ) : ℝ)) +
        EuclideanSpace.single 0 (1 / ((2 * (k + 1) : ℕ) : ℝ))) -
        f (rescaledMoranPoint (n k)) = 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
      simp [f, PiLp.add_apply, PiLp.sub_apply]
    rw [hf01, hf10]
    simp only [n, α, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hN0]; ring
  have hg_eq : (fun y : Fin 2 → ℝ ↦ f ((EuclideanSpace.equiv (Fin 2) ℝ).symm y)) =
      fun y ↦ y 0 := funext fun y ↦ by
    simp [f, EuclideanSpace.equiv, PiLp.toLp_apply]
  have hwf : ∀ k : ℕ, wfGenerator α f (rescaledMoranPoint (n k)) = 1 / 2 := fun k ↦ by
    rw [wfGenerator_apply, ProbabilityTheory.multivariateDiffusionGenerator_apply, hg_eq]
    simp only [coordPartial_proj0, coordPartial2_proj0, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_two]
    simp_rw [wfDrift_apply, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, hpt k]
    simp [α]
    norm_num
  have hdiff : ∀ k : ℕ, (multiIndexTotal (n k) : ℝ) ^ 2 *
      rescaledMoranGenerator α (n k) f (rescaledMoranPoint (n k)) -
      wfGenerator α f (rescaledMoranPoint (n k)) = 1 / 2 := fun k ↦ by
    rw [hres k, hwf k]; norm_num
  have hnot : ¬ Tendsto (fun k : ℕ ↦ (multiIndexTotal (n k) : ℝ) ^ 2 *
      rescaledMoranGenerator α (n k) f (rescaledMoranPoint (n k)) -
      wfGenerator α f (rescaledMoranPoint (n k))) atTop (nhds 0) := by
    simp_rw [hdiff]
    intro hlim
    have hEq := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at hEq
  exact ⟨hα, hmem, hres, hwf, hdiff, hnot⟩

end ErratumL911

end Papers.arxiv_2310_00599

end

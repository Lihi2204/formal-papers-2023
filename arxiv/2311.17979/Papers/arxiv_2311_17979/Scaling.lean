module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Papers.arxiv_2311_17979.Regimes

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous

/-!
# Volume-Scaled Residual, Small-Inflow Asymptotics, and Adjoint Bounds

This module formalizes under standard Lean axioms the volume-scaled global-balance residual
$\mathcal{B}^*_V(a)$, the comparison with the printed form of `\eqref{BV}`, the symmetric-rate
limit $\kappa'_0 \to \kappa'_1$, the small-inflow ($D \to 0^+$) hypergeometric asymptotics, the
off-ray $O(D)$ residual decay alongside the exact nonzero $O(1)$ limits on the two
boundary-adjacent interior rays $\{(k, 1), (1, k) : k \ge 2\}$, and the unconditional $O(D)$
decay of the unnormalized adjoint $\mathcal{A}^* \tilde{\Pi}_V(a)$ on all states
$a \in \mathbb{N}^2$, following Section 3.1 of Cameron Gallinger and Lea Popovic,
*Asymmetric autocatalytic reactions and their stationary distribution* (`arXiv:2311.17979`).

## Main declarations

* `Papers.arxiv_2311_17979.scaledBalanceResidual`,
  `Papers.arxiv_2311_17979.scaledHypergeoF_one`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_eq_hypergeoF`: the volume-scaled balance
  residual $\mathcal{B}^*_V(a)$, the unit-level hypergeometric identity ${}_2F_1 = 2$, and the
  exact hypergeometric formula for $\mathcal{B}^*_V(a)$.
* `Papers.arxiv_2311_17979.printedBVResidual`,
  `Papers.arxiv_2311_17979.printedBVResidual_eq_neg_add`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_eq_zero_of_symm`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_tendsto_symm`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_ratio_tendsto_one`: comparison with the printed
  form of `\eqref{BV}`, symmetric vanishing, and convergence to $0$ as $\kappa'_0 \to \kappa'_1$.
* `Papers.arxiv_2311_17979.scaledHypergeoF_eq_of_pos`,
  `Papers.arxiv_2311_17979.one_le_scaledHypergeoF`,
  `Papers.arxiv_2311_17979.scaledHypergeoF_sub_isBigO`,
  `Papers.arxiv_2311_17979.scaledHypergeoF_tendsto_zero`: $D \to 0^+$ hypergeometric expansion,
  uniform lower bound $1 \le F_n$, and $O(D)$ convergence to $1 + (\kappa'_0 / \kappa'_1)^{n - 1}$.
* `Papers.arxiv_2311_17979.scaledBalanceResidual_isBigO_off_rays`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_tendsto_zero_off_rays`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_ray_fst_tendsto`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_ray_snd_tendsto`: pointwise $O(D)$ residual
  decay off the rays $\{(k, 1), (1, k) : k \ge 2\}$ and exact nonzero limits on those rays when
  $\kappa'_0 \neq \kappa'_1$.
* `Papers.arxiv_2311_17979.scaledLevelPMF_two_interior_isBigO`,
  `Papers.arxiv_2311_17979.tkAdjoint_scaledApproxPi_isBigO`: $O(D)$ interior conditional-PMF
  decay and unconditional $O(D)$ decay of $\mathcal{A}^* \tilde{\Pi}_V(a)$ on all $a \in
  \mathbb{N}^2$.
* `Papers.arxiv_2311_17979.scaledBalanceResidual_asymmetric_witness`,
  `Papers.arxiv_2311_17979.scaledBalanceResidual_ray_witness`: concrete numerical witnesses.

## Source correspondence

All references correspond to `CG_paper.tex` (Section 3.1):

* Volume-scaled residual (`\eqref{scalingKBW}`, `\eqref{BV}`, lines 313–343):
  `scaledBalanceResidual`, `scaledBalanceResidual_eq_hypergeoF`, `printedBVResidual`,
  `printedBVResidual_eq_neg_add`.
* Small-$D$ behavior and $\kappa'_0 / \kappa'_1 \to 1$ limit (lines 345–357):
  `scaledHypergeoF_eq_of_pos`, `scaledHypergeoF_tendsto_zero`,
  `scaledBalanceResidual_isBigO_off_rays`, `scaledBalanceResidual_ray_fst_tendsto`,
  `scaledBalanceResidual_ray_snd_tendsto`, `tkAdjoint_scaledApproxPi_isBigO`,
  `scaledBalanceResidual_tendsto_symm`.

## Formalization Notes

* `CG_paper.tex`, Section 3.1 (`\eqref{BV}`, lines 338–341): inherits the overall sign inversion
  from `\eqref{DBeqn}`, omits the $1 / V$ factor on $\kappa'_2$ in lines 340 and 341, and omits
  $1 / \kappa'_2$ inside $\alpha'_2 = D / (d \kappa'_2)$ in the bracketed `- D V / d` term on line
  341 (`printedBVResidual_eq_neg_add`, `scaledBalanceResidual_asymmetric_witness`).
* `CG_paper.tex`, Section 3.1 (lines 345, 355): for $\kappa'_0 \neq \kappa'_1$, the relative
  residual $\mathcal{B}^*_V(a)$ is $O(D)$ off the boundary-adjacent interior rays
  $\{(k, 1), (1, k) : k \ge 2\}$ (`scaledBalanceResidual_isBigO_off_rays`), whereas on those rays
  it has nonzero $O(1)$ limits as $D \to 0^+$ (`scaledBalanceResidual_ray_fst_tendsto`,
  `scaledBalanceResidual_ray_snd_tendsto`); meanwhile the unnormalized adjoint
  $\mathcal{A}^* \tilde{\Pi}_V(a)$ is $O(D)$ everywhere (`tkAdjoint_scaledApproxPi_isBigO`), and
  at $n = 0, 1$ the ratios $F_0 / F_1 = 1 / 2$ and $F_1 / F_0 = 2$ do not approach $1$
  (`scaledHypergeoF_one`).
-/

@[expose] public section

noncomputable section

open Asymptotics Finset Filter MeasureTheory Real
open scoped Nat Topology

namespace Papers.arxiv_2311_17979

/-! ### 1. Volume-Scaled Balance Residual and Repaired `\eqref{BV}` -/

section ScaledResidual

/-- Volume-scaled relative global-balance residual
$\mathcal{B}^*_V(a) = \mathcal{A}^* \tilde{\Pi}_V(a) / \tilde{\Pi}_V(a)$ for $d = 2$. -/
noncomputable def scaledBalanceResidual (κ' : Fin 2 → ℝ) (D V : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  tkBalanceResidual (scaledKappa κ' V) (scaledLam (d := 2) D V) D a

/-- Definitional expansion of `scaledBalanceResidual`. -/
lemma scaledBalanceResidual_def (κ' : Fin 2 → ℝ) (D V : ℝ) (a : Fin 2 → ℕ) :
    scaledBalanceResidual κ' D V a =
      tkBalanceResidual (scaledKappa κ' V) (scaledLam (d := 2) D V) D a := rfl

private lemma scaledKappa_div_eq {κ' : Fin 2 → ℝ} {V : ℝ} (hV : 0 < V) :
    scaledKappa κ' V 0 / scaledKappa κ' V 1 = κ' 0 / κ' 1 := by
  rw [scaledKappa_apply, scaledKappa_apply, div_div_div_cancel_right₀ hV.ne']

private lemma scaledAlpha_ratio_eq {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hκ0 : κ' 0 ≠ 0) :
    (κ' 0 / κ' 1) * scaledAlpha κ' D V 0 = scaledAlpha κ' D V 1 := by
  rw [scaledAlpha_apply, scaledAlpha_apply]
  field_simp [hκ0]

/-- At level $n = 1$, the scaled hypergeometric normalizing factor evaluates to $2$ for all
$D > 0$, $V > 0$, and $\kappa'_0, \kappa'_1 > 0$. -/
theorem scaledHypergeoF_one {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) :
    hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) 1 = 2 := by
  have hα1 : scaledAlpha κ' D V 1 ≠ 0 := (scaledAlpha_pos (by decide) hD hV hκ' 1).ne'
  rw [hypergeoF_eq_sum_choose, sum_range_succ, sum_range_one]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero,
    Polynomial.eval_one, div_one, mul_one, pow_one, Nat.choose_self, ascPochhammer_one,
    Polynomial.eval_X]
  rw [show 1 - scaledAlpha κ' D V 1 - 1 = -scaledAlpha κ' D V 1 by ring]
  have hrat : (κ' 0 / κ' 1) * scaledAlpha κ' D V 0 / scaledAlpha κ' D V 1 = 1 := by
    rw [scaledAlpha_ratio_eq (hκ' 0).ne', div_self hα1]
  have heq : 1 + -1 * (scaledAlpha κ' D V 0 / -scaledAlpha κ' D V 1) * (κ' 0 / κ' 1) =
      1 + (κ' 0 / κ' 1) * scaledAlpha κ' D V 0 / scaledAlpha κ' D V 1 := by ring
  rw [heq, hrat]
  norm_num

/-- Exact hypergeometric formula for the volume-scaled balance residual $\mathcal{B}^*_V(a)$ at
$d = 2$ (repaired `\eqref{BV}`). -/
theorem scaledBalanceResidual_eq_hypergeoF {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (a : Fin 2 → ℕ) :
    scaledBalanceResidual κ' D V a =
      let n : ℕ := a 0 + a 1
      let α₀ := scaledAlpha κ' D V 0
      let α₁ := scaledAlpha κ' D V 1
      let z := κ' 0 / κ' 1
      let t₀ : ℝ := if a 0 = 0 then 0 else (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀)
      let t₁ : ℝ := if a 1 = 0 then 0 else (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
      let tsum : ℝ := t₀ + t₁
      2 * D * V *
          ((hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n + 1) - 1) +
            (1 / ((n : ℝ) + α₁)) * (hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n + 1)) *
              ((a 0 : ℝ) * (z - 1) + α₁)) +
        (if n = 0 then (0 : ℝ) else
          (κ' 1 / V) * ((n : ℝ) - 1 + α₁) * tsum *
            (hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n - 1) - 1)) +
        (κ' 1 / V) * tsum * ((a 0 : ℝ) * (1 - z) - α₁) +
        (κ' 1 / V) * t₀ * (z - 1) := by
  have hκs : ∀ i : Fin 2, 0 < scaledKappa κ' V i := fun i ↦ div_pos (hκ' i) hV
  have hlam : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V i := fun _ ↦ mul_pos hD hV
  rw [scaledBalanceResidual_def, tkBalanceResidual_two_eq_hypergeoF hD hκs hlam a]
  dsimp only
  rw [tkAlpha_scaled, tkAlpha_scaled, scaledKappa_div_eq hV, scaledKappa_apply,
    scaledLam_apply, scaledLam_apply, scaledAlpha_ratio_eq (hκ' 0).ne']
  by_cases hn : a 0 + a 1 = 0
  · have ha0 : a 0 = 0 := by omega
    have ha1 : a 1 = 0 := by omega
    simp only [ha0, ha1, ↓reduceIte, add_zero, zero_add]
    ring
  · simp only [hn, ↓reduceIte]
    ring

/-- Printed expression for `\eqref{BV}` in `CG_paper.tex` lines 338–341 ($d = 2$), retaining the
inverted sign, omitted $1 / V$ factors, and omitted $1 / \kappa'_1$ inside `- D V / 2`. -/
noncomputable def printedBVResidual (κ' : Fin 2 → ℝ) (D V : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  let n : ℕ := a 0 + a 1
  let α₀ := D * V / (2 * κ' 0)
  let α₁ := D * V / (2 * κ' 1)
  let z := κ' 0 / κ' 1
  let Fn := ordinaryHypergeometric (-(n : ℝ)) α₀ (1 - α₁ - (n : ℝ)) z
  let Fp := ordinaryHypergeometric (-1 - (n : ℝ)) α₀ (-α₁ - (n : ℝ)) z
  let Fm := ordinaryHypergeometric (1 - (n : ℝ)) α₀ (2 - α₁ - (n : ℝ)) z
  let tsum := (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀) +
    (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
  2 * D * V *
      ((1 - Fn / Fp) + (1 / ((n : ℝ) + α₁)) * (Fn / Fp) * ((a 0 : ℝ) * (1 - z) - α₁)) -
    κ' 1 * ((n : ℝ) - 1 + α₁) * (Fn / Fm - 1) * tsum -
    κ' 1 * ((a 0 : ℝ) * (1 - z) - D * V / 2) * tsum +
    κ' 1 * ((a 0 : ℝ) * (D / (2 * κ' 0)) / ((a 0 : ℝ) - 1 + α₀)) * (1 - z)

/-- Definitional expansion of `printedBVResidual`. -/
lemma printedBVResidual_def (κ' : Fin 2 → ℝ) (D V : ℝ) (a : Fin 2 → ℕ) :
    printedBVResidual κ' D V a =
      let n : ℕ := a 0 + a 1
      let α₀ := D * V / (2 * κ' 0)
      let α₁ := D * V / (2 * κ' 1)
      let z := κ' 0 / κ' 1
      let Fn := ordinaryHypergeometric (-(n : ℝ)) α₀ (1 - α₁ - (n : ℝ)) z
      let Fp := ordinaryHypergeometric (-1 - (n : ℝ)) α₀ (-α₁ - (n : ℝ)) z
      let Fm := ordinaryHypergeometric (1 - (n : ℝ)) α₀ (2 - α₁ - (n : ℝ)) z
      let tsum := (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀) +
        (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
      2 * D * V *
          ((1 - Fn / Fp) + (1 / ((n : ℝ) + α₁)) * (Fn / Fp) * ((a 0 : ℝ) * (1 - z) - α₁)) -
        κ' 1 * ((n : ℝ) - 1 + α₁) * (Fn / Fm - 1) * tsum -
        κ' 1 * ((a 0 : ℝ) * (1 - z) - D * V / 2) * tsum +
        κ' 1 * ((a 0 : ℝ) * (D / (2 * κ' 0)) / ((a 0 : ℝ) - 1 + α₀)) * (1 - z) := rfl

private lemma scaledCoeff_ite_eq {x : ℕ} {α : ℝ} (h : x = 0 → α ≠ 1) :
    (if x = 0 then (0 : ℝ) else (x : ℝ) * α / ((x : ℝ) - 1 + α)) =
      (x : ℝ) * α / ((x : ℝ) - 1 + α) := by
  by_cases hx : x = 0
  · have hne : ((0 : ℕ) : ℝ) - 1 + α ≠ 0 := by
      rw [Nat.cast_zero, zero_sub]; intro heq; exact h hx (by linarith)
    simp only [hx, ↓reduceIte]
    exact eq_div_of_mul_eq hne (by simp)
  · simp [hx]

/-- Exact discrepancy relating the printed `\eqref{BV}` formula to `-scaledBalanceResidual`
(under the non-degeneracy conditions $1 \le a_0 + a_1$ and $a_i = 0 \implies \alpha_i \neq 1$
ensuring terminating series and nonzero denominators in the printed formula). -/
theorem printedBVResidual_eq_neg_add {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {a : Fin 2 → ℕ}
    (hn : 1 ≤ a 0 + a 1) (ha0 : a 0 = 0 → scaledAlpha κ' D V 0 ≠ 1)
    (ha1 : a 1 = 0 → scaledAlpha κ' D V 1 ≠ 1) :
    printedBVResidual κ' D V a =
      -scaledBalanceResidual κ' D V a -
        let n : ℕ := a 0 + a 1
        let α₀ := scaledAlpha κ' D V 0
        let α₁ := scaledAlpha κ' D V 1
        let z := κ' 0 / κ' 1
        let tsum := (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀) +
          (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
        (κ' 1 * (1 - V⁻¹) * ((n : ℝ) - 1 + α₁) * tsum *
            (hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n - 1) - 1) +
          κ' 1 * tsum * ((1 - V⁻¹) * (a 0 : ℝ) * (1 - z) - (D * V / 2) * (1 - (κ' 1 * V)⁻¹))) := by
  have hα0 : scaledAlpha κ' D V 0 = D * V / (2 * κ' 0) := by rw [scaledAlpha_apply]; norm_num
  have hα1 : scaledAlpha κ' D V 1 = D * V / (2 * κ' 1) := by rw [scaledAlpha_apply]; norm_num
  have hFp : ordinaryHypergeometric (-1 - ((a 0 + a 1 : ℕ) : ℝ)) (scaledAlpha κ' D V 0)
      (-scaledAlpha κ' D V 1 - ((a 0 + a 1 : ℕ) : ℝ)) (κ' 0 / κ' 1) =
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 + 1) := by
    rw [hypergeoF_def]; congr 1 <;> push_cast <;> ring
  have hFm : ordinaryHypergeometric (1 - ((a 0 + a 1 : ℕ) : ℝ)) (scaledAlpha κ' D V 0)
      (2 - scaledAlpha κ' D V 1 - ((a 0 + a 1 : ℕ) : ℝ)) (κ' 0 / κ' 1) =
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 - 1) := by
    rw [hypergeoF_def, Nat.cast_sub hn]; congr 1 <;> push_cast <;> ring
  have hlast : κ' 1 * ((a 0 : ℝ) * (D / (2 * κ' 0)) / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0)) *
        (1 - κ' 0 / κ' 1) =
      -(κ' 1 / V) * ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0)) *
        (κ' 0 / κ' 1 - 1) := by
    rw [hα0]; field_simp [hV.ne', (hκ' 0).ne', (hκ' 1).ne']; ring
  have hn0 : a 0 + a 1 ≠ 0 := by omega
  rw [printedBVResidual_def, scaledBalanceResidual_eq_hypergeoF hD hV hκ' a]
  dsimp only
  simp only [hn0, ↓reduceIte]
  rw [← hα0, ← hα1, ← hypergeoF_def, hFp, hFm, scaledCoeff_ite_eq ha0, scaledCoeff_ite_eq ha1,
    hlast, hα0, hα1]
  field_simp [hV.ne', (hκ' 0).ne', (hκ' 1).ne']
  ring

/-- Symmetric vanishing of the volume-scaled residual when $\kappa'_0 = \kappa'_1$. -/
theorem scaledBalanceResidual_eq_zero_of_symm {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (hκ_eq : κ' 0 = κ' 1)
    (a : Fin 2 → ℕ) :
    scaledBalanceResidual κ' D V a = 0 := by
  have hκs : ∀ i : Fin 2, 0 < scaledKappa κ' V i := fun i ↦ div_pos (hκ' i) hV
  have hlam : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V i := fun _ ↦ mul_pos hD hV
  have hsymm : scaledKappa κ' V 0 = scaledKappa κ' V 1 := by
    rw [scaledKappa_apply, scaledKappa_apply, hκ_eq]
  exact tkBalanceResidual_two_eq_zero_of_symm hD hκs hlam hsymm a

/-- Convergence of the volume-scaled residual to $0$ as $\kappa'_0 \to \kappa'_1$ with
$D, V, \kappa'_1 > 0$ fixed. -/
theorem scaledBalanceResidual_tendsto_symm {D V k1 : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hk1 : 0 < k1) (a : Fin 2 → ℕ) :
    Tendsto (fun k0 ↦ scaledBalanceResidual ![k0, k1] D V a) (𝓝 k1) (𝓝 0) := by
  by_cases hn0 : a 0 + a 1 = 0
  · have ha0 : a 0 = 0 := by omega
    have ha1 : a 1 = 0 := by omega
    have ha_zero : a = 0 := by ext k; fin_cases k <;> simp [ha0, ha1]
    subst ha_zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [isOpen_Ioi.mem_nhds hk1] with k0 hk0
    have hκ : ∀ i : Fin 2, 0 < (![k0, k1] : Fin 2 → ℝ) i :=
      Fin.forall_fin_two.mpr ⟨Set.mem_Ioi.mp hk0, hk1⟩
    exact (tkBalanceResidual_two_zero hD (fun i ↦ div_pos (hκ i) hV) fun _ ↦ mul_pos hD hV).symm
  · let F : ℝ → ℕ → ℝ := fun k0 m ↦
      hypergeoF (D * V / (2 * k0)) (D * V / (2 * k1)) (k0 / k1) m
    let t0 : ℝ → ℝ := fun k0 ↦
      if a 0 = 0 then 0 else (a 0 : ℝ) * (D * V / (2 * k0)) / ((a 0 : ℝ) - 1 + D * V / (2 * k0))
    let t1 : ℝ := if a 1 = 0 then 0 else
      (a 1 : ℝ) * (D * V / (2 * k1)) / ((a 1 : ℝ) - 1 + D * V / (2 * k1))
    let g : ℝ → ℝ := fun k0 ↦
      2 * D * V * ((F k0 (a 0 + a 1) / F k0 (a 0 + a 1 + 1) - 1) +
          (1 / (((a 0 + a 1 : ℕ) : ℝ) + D * V / (2 * k1))) *
            (F k0 (a 0 + a 1) / F k0 (a 0 + a 1 + 1)) *
            ((a 0 : ℝ) * (k0 / k1 - 1) + D * V / (2 * k1))) +
        (k1 / V) * (((a 0 + a 1 : ℕ) : ℝ) - 1 + D * V / (2 * k1)) * (t0 k0 + t1) *
          (F k0 (a 0 + a 1) / F k0 (a 0 + a 1 - 1) - 1) +
        (k1 / V) * (t0 k0 + t1) * ((a 0 : ℝ) * (1 - k0 / k1) - D * V / (2 * k1)) +
        (k1 / V) * t0 k0 * (k0 / k1 - 1)
    have hα₁ : 0 < D * V / (2 * k1) := by positivity
    have hα_cont : ContinuousAt (fun k0 ↦ D * V / (2 * k0)) k1 :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
    have hz_cont : ContinuousAt (fun k0 ↦ k0 / k1) k1 := continuousAt_id.div_const k1
    have hF_cont : ∀ m : ℕ, ContinuousAt (fun k0 ↦ F k0 m) k1 := fun m ↦ by
      have hfun : (fun k0 ↦ F k0 m) = fun k0 ↦ ∑ i ∈ range (m + 1),
          (-1 : ℝ) ^ i * (m.choose i : ℝ) * ((ascPochhammer ℝ i).eval (D * V / (2 * k0)) /
            (ascPochhammer ℝ i).eval (1 - D * V / (2 * k1) - (m : ℝ))) * (k0 / k1) ^ i := by
        ext k0; exact hypergeoF_eq_sum_choose _ _ _ m
      rw [hfun]
      exact tendsto_finsetSum _ fun i _ ↦ (continuousAt_const.mul
        (((ascPochhammer ℝ i).continuous.continuousAt.comp hα_cont).div_const _)).mul
        (hz_cont.pow i)
    have hF_ne : ∀ m : ℕ, F k1 m ≠ 0 :=
      fun m ↦ (hypergeoF_pos hα₁ hα₁ (by positivity) m).ne'
    have ht0_cont : ContinuousAt t0 k1 := by
      by_cases h0 : a 0 = 0
      · simp only [t0, h0, ↓reduceIte]; exact continuousAt_const
      · simp only [t0, h0, ↓reduceIte]
        have hden_ne : (a 0 : ℝ) - 1 + D * V / (2 * k1) ≠ 0 := by
          have : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          linarith
        exact (continuousAt_const.mul hα_cont).div (continuousAt_const.add hα_cont) hden_ne
    have hg_cont : ContinuousAt g k1 := by
      have hFp := (hF_cont (a 0 + a 1)).div (hF_cont (a 0 + a 1 + 1)) (hF_ne (a 0 + a 1 + 1))
      have hFm := (hF_cont (a 0 + a 1)).div (hF_cont (a 0 + a 1 - 1)) (hF_ne (a 0 + a 1 - 1))
      have h1 : ContinuousAt (fun k0 ↦ 2 * D * V *
          ((F k0 (a 0 + a 1) / F k0 (a 0 + a 1 + 1) - 1) +
            (1 / (((a 0 + a 1 : ℕ) : ℝ) + D * V / (2 * k1))) *
              (F k0 (a 0 + a 1) / F k0 (a 0 + a 1 + 1)) *
              ((a 0 : ℝ) * (k0 / k1 - 1) + D * V / (2 * k1)))) k1 :=
        continuousAt_const.mul ((hFp.sub continuousAt_const).add ((continuousAt_const.mul hFp).mul
          ((continuousAt_const.mul (hz_cont.sub continuousAt_const)).add continuousAt_const)))
      have h2 : ContinuousAt (fun k0 ↦ (k1 / V) * (((a 0 + a 1 : ℕ) : ℝ) - 1 + D * V / (2 * k1)) *
          (t0 k0 + t1) * (F k0 (a 0 + a 1) / F k0 (a 0 + a 1 - 1) - 1)) k1 :=
        (continuousAt_const.mul (ht0_cont.add continuousAt_const)).mul (hFm.sub continuousAt_const)
      have h3 : ContinuousAt (fun k0 ↦ (k1 / V) * (t0 k0 + t1) *
          ((a 0 : ℝ) * (1 - k0 / k1) - D * V / (2 * k1))) k1 :=
        (continuousAt_const.mul (ht0_cont.add continuousAt_const)).mul
          ((continuousAt_const.mul (continuousAt_const.sub hz_cont)).sub continuousAt_const)
      have h4 : ContinuousAt (fun k0 ↦ (k1 / V) * t0 k0 * (k0 / k1 - 1)) k1 :=
        (continuousAt_const.mul ht0_cont).mul (hz_cont.sub continuousAt_const)
      exact ((h1.add h2).add h3).add h4
    have heq : ∀ᶠ k0 in 𝓝 k1, g k0 = scaledBalanceResidual ![k0, k1] D V a := by
      filter_upwards [isOpen_Ioi.mem_nhds hk1] with k0 hk0
      have hκ : ∀ i : Fin 2, 0 < (![k0, k1] : Fin 2 → ℝ) i :=
        Fin.forall_fin_two.mpr ⟨Set.mem_Ioi.mp hk0, hk1⟩
      rw [scaledBalanceResidual_eq_hypergeoF hD hV hκ a]
      have ha0 : scaledAlpha ![k0, k1] D V 0 = D * V / (2 * k0) := by
        rw [scaledAlpha_apply]; norm_num
      have ha1 : scaledAlpha ![k0, k1] D V 1 = D * V / (2 * k1) := by
        rw [scaledAlpha_apply]; norm_num
      dsimp only
      simp only [hn0, ↓reduceIte]
      rw [ha0, ha1]
      rfl
    have hg_at : g k1 = 0 := by
      have hκ : ∀ i : Fin 2, 0 < (![k1, k1] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hk1, hk1⟩
      rw [heq.self_of_nhds, scaledBalanceResidual_eq_zero_of_symm hD hV hκ rfl a]
    exact (hg_at ▸ hg_cont.tendsto).congr' heq

/-- Convergence of the volume-scaled residual to $0$ as the ratio $r = \kappa'_0 / \kappa'_1 \to 1$.
-/
theorem scaledBalanceResidual_ratio_tendsto_one {D V k1 : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hk1 : 0 < k1) (a : Fin 2 → ℕ) :
    Tendsto (fun r ↦ scaledBalanceResidual ![r * k1, k1] D V a) (𝓝 1) (𝓝 0) := by
  have hmul : Tendsto (fun r : ℝ ↦ r * k1) (𝓝 1) (𝓝 k1) := by
    simpa using (tendsto_id.mul_const k1 : Tendsto (fun r : ℝ ↦ r * k1) (𝓝 1) (𝓝 (1 * k1)))
  exact (scaledBalanceResidual_tendsto_symm hD hV hk1 a).comp hmul

end ScaledResidual

/-! ### 2. Small-Inflow (`D → 0⁺`) Hypergeometric Expansions and Limits -/

section SmallInflowHypergeometric

private lemma ascPochhammer_eval_one_sub_nat_sub_eq_prod (n k : ℕ) (y : ℝ) :
    (ascPochhammer ℝ k).eval (1 - (n : ℝ) - y) =
      (-1 : ℝ) ^ k * ∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + y) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ, prod_range_succ]
    ring

private lemma ascPochhammer_eval_succ_eq_mul_prod (m : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (m + 1)).eval x = x * ∏ j ∈ range m, ((j : ℝ) + 1 + x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, prod_range_succ]
    push_cast
    ring

private lemma prod_range_reflect_shift (m : ℕ) (y : ℝ) :
    ∏ j ∈ range m, ((m : ℝ) - (j : ℝ) + y) = ∏ j ∈ range m, ((j : ℝ) + 1 + y) := by
  have h := Finset.prod_range_reflect (fun j ↦ ((j : ℝ) + 1 + y)) m
  refine Eq.trans (Finset.prod_congr rfl fun j hj ↦ ?_) h
  have hjm : j < m := mem_range.mp hj
  have hsub : ((m - 1 - j : ℕ) : ℝ) + 1 + y = (m : ℝ) - (j : ℝ) + y := by
    rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    ring
  rw [hsub]

/-- Explicit pole-free decomposition of the scaled hypergeometric factor `hypergeoF` for `D > 0`
and `1 ≤ n`, isolating the leading limit $1 + (\kappa'_0 / \kappa'_1)^{n - 1}$ and the $O(D)$
remainder. -/
theorem scaledHypergeoF_eq_of_pos {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {n : ℕ} (hn : 1 ≤ n) :
    let c₀ := V / (2 * κ' 0)
    let c₁ := V / (2 * κ' 1)
    let z := κ' 0 / κ' 1
    hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z n =
      1 + z ^ (n - 1) *
          (∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D) / ((j : ℝ) + 1 + c₁ * D)) +
        D * (∑ k ∈ Ico 1 n, (n.choose k : ℝ) * z ^ k * c₀ *
          (∏ j ∈ range (k - 1), ((j : ℝ) + 1 + c₀ * D)) /
          (∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D))) := by
  intro c₀ c₁ z
  have hα0 : scaledAlpha κ' D V 0 = c₀ * D := by
    rw [scaledAlpha_apply]; dsimp [c₀]; ring
  have hα1 : scaledAlpha κ' D V 1 = c₁ * D := by
    rw [scaledAlpha_apply]; dsimp [c₁]; ring
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have hk0 := hκ' 0; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; have hk1 := hκ' 1; positivity
  have hcz : c₀ * z = c₁ := by
    dsimp [c₀, c₁, z]; field_simp [(hκ' 0).ne', (hκ' 1).ne']
  rw [hα0, hα1, hypergeoF_eq_sum_choose, sum_range_succ, Finset.range_eq_Ico,
    sum_eq_sum_Ico_succ_bot hn]
  have h0 : (-1 : ℝ) ^ 0 * (n.choose 0 : ℝ) *
      ((ascPochhammer ℝ 0).eval (c₀ * D) /
        (ascPochhammer ℝ 0).eval (1 - c₁ * D - (n : ℝ))) * z ^ 0 = 1 := by simp
  have hm_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have htop : (-1 : ℝ) ^ n * (n.choose n : ℝ) *
      ((ascPochhammer ℝ n).eval (c₀ * D) /
        (ascPochhammer ℝ n).eval (1 - c₁ * D - (n : ℝ))) * z ^ n =
      z ^ (n - 1) * (∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D) / ((j : ℝ) + 1 + c₁ * D)) := by
    have hnum : (ascPochhammer ℝ n).eval (c₀ * D) =
        (c₀ * D) * ∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D) := by
      nth_rw 1 [hm_eq]; exact ascPochhammer_eval_succ_eq_mul_prod (n - 1) (c₀ * D)
    have hden_prod : ∏ j ∈ range n, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D) =
        (c₁ * D) * ∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₁ * D) := by
      nth_rw 1 [hm_eq]
      rw [prod_range_succ,
        show (n : ℝ) - 1 - ((n - 1 : ℕ) : ℝ) + c₁ * D = c₁ * D by
          rw [Nat.cast_sub hn]; push_cast; ring]
      have hcast : ∀ j ∈ range (n - 1),
          (n : ℝ) - 1 - (j : ℝ) + c₁ * D = ((n - 1 : ℕ) : ℝ) - (j : ℝ) + c₁ * D := by
        intro j _; rw [Nat.cast_sub hn]; push_cast; ring
      rw [prod_congr rfl hcast, prod_range_reflect_shift, mul_comm]
    have hden : (ascPochhammer ℝ n).eval (1 - c₁ * D - (n : ℝ)) =
        (-1 : ℝ) ^ n * ((c₁ * D) * ∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₁ * D)) := by
      rw [show 1 - c₁ * D - (n : ℝ) = 1 - (n : ℝ) - c₁ * D by ring,
        ascPochhammer_eval_one_sub_nat_sub_eq_prod, hden_prod]
    have hprod_den_ne : ∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₁ * D) ≠ 0 :=
      (prod_pos fun j _ ↦ by positivity).ne'
    have hpow_z : z ^ n = z * z ^ (n - 1) := by nth_rw 1 [hm_eq, pow_succ']
    rw [Nat.choose_self, Nat.cast_one, mul_one, hnum, hden, hpow_z, prod_div_distrib]
    have hc1D_ne : c₁ * D ≠ 0 := (mul_pos hc₁_pos hD).ne'
    have hm1_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    calc (-1 : ℝ) ^ n * ((c₀ * D * ∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D)) /
          ((-1 : ℝ) ^ n * (c₁ * D * ∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₁ * D)))) *
          (z * z ^ (n - 1))
      _ = ((c₀ * z) / c₁) * (D / D) * ((-1 : ℝ) ^ n / (-1 : ℝ) ^ n) * z ^ (n - 1) *
          ((∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D)) /
            (∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₁ * D))) := by ring
      _ = z ^ (n - 1) *
          ((∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D)) /
            (∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₁ * D))) := by
          rw [hcz, div_self hc₁_pos.ne', div_self hD.ne', div_self hm1_ne]; ring
  have hmid : ∑ k ∈ Ico 1 n, (-1 : ℝ) ^ k * (n.choose k : ℝ) *
      ((ascPochhammer ℝ k).eval (c₀ * D) /
        (ascPochhammer ℝ k).eval (1 - c₁ * D - (n : ℝ))) * z ^ k =
      D * (∑ k ∈ Ico 1 n, (n.choose k : ℝ) * z ^ k * c₀ *
        (∏ j ∈ range (k - 1), ((j : ℝ) + 1 + c₀ * D)) /
        (∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D))) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkn : k < n := (mem_Ico.mp hk).2
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hnum : (ascPochhammer ℝ k).eval (c₀ * D) =
        (c₀ * D) * ∏ j ∈ range (k - 1), ((j : ℝ) + 1 + c₀ * D) := by
      nth_rw 1 [hk_eq]; exact ascPochhammer_eval_succ_eq_mul_prod (k - 1) (c₀ * D)
    have hden : (ascPochhammer ℝ k).eval (1 - c₁ * D - (n : ℝ)) =
        (-1 : ℝ) ^ k * ∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D) := by
      rw [show 1 - c₁ * D - (n : ℝ) = 1 - (n : ℝ) - c₁ * D by ring,
        ascPochhammer_eval_one_sub_nat_sub_eq_prod]
    have hden_ne : ∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D) ≠ 0 :=
      (prod_pos fun j hj ↦ by
        have hjn : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
          have : j + 1 ≤ n - 1 := by have := mem_range.mp hj; omega
          exact_mod_cast this
        linarith [mul_pos hc₁_pos hD]).ne'
    have hm1_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hnum, hden]
    field_simp [hm1_ne, hden_ne]
  rw [h0, htop, hmid]
  ring

/-- Uniform lower bound $1 \le F_n$ for all $D > 0$, $V > 0$, $\kappa'_0, \kappa'_1 > 0$, and
$n \in \mathbb{N}$. -/
theorem one_le_scaledHypergeoF {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (n : ℕ) :
    1 ≤ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n := by
  cases n with
  | zero => rw [hypergeoF_zero]
  | succ m =>
    rw [scaledHypergeoF_eq_of_pos hD hV hκ' (by omega : 1 ≤ m + 1)]
    have hk0 : 0 < κ' 0 := hκ' 0
    have hk1 : 0 < κ' 1 := hκ' 1
    have hc₀ : 0 < V / (2 * κ' 0) := by positivity
    have hc₁ : 0 < V / (2 * κ' 1) := by positivity
    have hz : 0 ≤ κ' 0 / κ' 1 := (div_pos hk0 hk1).le
    have hterm1 : 0 ≤ (κ' 0 / κ' 1) ^ ((m + 1) - 1) *
        ∏ j ∈ range ((m + 1) - 1),
          ((j : ℝ) + 1 + V / (2 * κ' 0) * D) / ((j : ℝ) + 1 + V / (2 * κ' 1) * D) :=
      mul_nonneg (pow_nonneg hz _) (prod_nonneg fun j _ ↦ by positivity)
    have hterm2 : 0 ≤ D * ∑ k ∈ Ico 1 (m + 1),
        ((m + 1).choose k : ℝ) * (κ' 0 / κ' 1) ^ k * (V / (2 * κ' 0)) *
          (∏ j ∈ range (k - 1), ((j : ℝ) + 1 + V / (2 * κ' 0) * D)) /
          (∏ j ∈ range k, (((m + 1 : ℕ) : ℝ) - 1 - (j : ℝ) + V / (2 * κ' 1) * D)) := by
      refine mul_nonneg hD.le (sum_nonneg fun k hk ↦ ?_)
      have hkn : k < m + 1 := (mem_Ico.mp hk).2
      refine div_nonneg ?_ (prod_nonneg fun j hj ↦ ?_)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _)) hc₀.le)
          (prod_nonneg fun j _ ↦ by positivity)
      · have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by
          have : j + 1 ≤ m := by have := mem_range.mp hj; omega
          exact_mod_cast this
        have hmul : 0 < V / (2 * κ' 1) * D := mul_pos hc₁ hD
        push_cast
        linarith
    linarith

private lemma prod_div_sub_one_isBigO (c₀ c₁ : ℝ) (m : ℕ) :
    (fun D : ℝ ↦
      (∏ j ∈ range m, ((j : ℝ) + 1 + c₀ * D) / ((j : ℝ) + 1 + c₁ * D)) - 1) =O[𝓝[>] 0]
      (fun D ↦ D) := by
  induction m with
  | zero => simpa using isBigO_zero (fun D : ℝ ↦ D) (𝓝[>] 0)
  | succ k ih =>
    let P : ℝ → ℝ := fun D ↦ ∏ j ∈ range k, ((j : ℝ) + 1 + c₀ * D) / ((j : ℝ) + 1 + c₁ * D)
    let r : ℝ → ℝ := fun D ↦ ((k : ℝ) + 1 + c₀ * D) / ((k : ℝ) + 1 + c₁ * D)
    have hden : Tendsto (fun D : ℝ ↦ (k : ℝ) + 1 + c₁ * D) (𝓝[>] 0) (𝓝 ((k : ℝ) + 1)) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) :
        Tendsto (fun D : ℝ ↦ (k : ℝ) + 1 + c₁ * D) (𝓝[>] 0) (𝓝 ((k : ℝ) + 1 + c₁ * 0)))
    have hr_tend : Tendsto r (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun D : ℝ ↦ (k : ℝ) + 1 + c₀ * D) (𝓝[>] 0) (𝓝 ((k : ℝ) + 1)) := by
        simpa using (tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) :
          Tendsto (fun D : ℝ ↦ (k : ℝ) + 1 + c₀ * D) (𝓝[>] 0) (𝓝 ((k : ℝ) + 1 + c₀ * 0)))
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hdiv : Tendsto (fun D : ℝ ↦ ((k : ℝ) + 1 + c₀ * D) / ((k : ℝ) + 1 + c₁ * D))
          (𝓝[>] 0) (𝓝 (((k : ℝ) + 1) / ((k : ℝ) + 1))) := hnum.div hden hk1
      simpa [r, div_self hk1] using hdiv
    have hr_one : r =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := hr_tend.isBigO_one ℝ
    have hr_sub : (fun D ↦ r D - 1) =O[𝓝[>] 0] (fun D ↦ D) := by
      have hq : Tendsto (fun D : ℝ ↦ (c₀ - c₁) / ((k : ℝ) + 1 + c₁ * D))
          (𝓝[>] 0) (𝓝 ((c₀ - c₁) / ((k : ℝ) + 1))) :=
        tendsto_const_nhds.div hden (by positivity)
      have hO := (isBigO_refl (fun D : ℝ ↦ D) (𝓝[>] 0)).mul (hq.isBigO_one ℝ)
      simp only [mul_one] at hO
      refine hO.congr' ?_ EventuallyEq.rfl
      filter_upwards [hden.eventually_ne (by positivity)] with D hD
      dsimp only [r]
      rw [div_sub_one hD, mul_div_assoc']
      congr 1
      ring
    have hsplit : (fun D : ℝ ↦
        (∏ j ∈ range (k + 1), ((j : ℝ) + 1 + c₀ * D) / ((j : ℝ) + 1 + c₁ * D)) - 1) =
        fun D ↦ (P D - 1) * r D + (r D - 1) := by
      ext D; rw [prod_range_succ]; dsimp only [P, r]; ring
    rw [hsplit]
    have h1 : (fun D ↦ (P D - 1) * r D) =O[𝓝[>] 0] (fun D ↦ D) := by
      dsimp only [P, r]
      simpa [mul_one] using ih.mul hr_one
    exact h1.add hr_sub

/-- $O(D)$ convergence rate of `hypergeoF` to $1 + (\kappa'_0 / \kappa'_1)^{n - 1}$ as $D \to 0^+$
for $1 \le n$. -/
theorem scaledHypergeoF_sub_isBigO {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {n : ℕ} (hn : 1 ≤ n) :
    (fun D ↦ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n -
        (1 + (κ' 0 / κ' 1) ^ (n - 1))) =O[𝓝[>] 0] (fun D ↦ D) := by
  let c₀ := V / (2 * κ' 0)
  let c₁ := V / (2 * κ' 1)
  let z := κ' 0 / κ' 1
  let S : ℝ → ℝ := fun D ↦ ∑ k ∈ Ico 1 n, (n.choose k : ℝ) * z ^ k * c₀ *
    (∏ j ∈ range (k - 1), ((j : ℝ) + 1 + c₀ * D)) /
    (∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D))
  have hS_cont : ContinuousAt S 0 := by
    dsimp only [S]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hkn : k < n := (mem_Ico.mp hk).2
    have hnum_cont : ContinuousAt (fun D : ℝ ↦ (n.choose k : ℝ) * z ^ k * c₀ *
        ∏ j ∈ range (k - 1), ((j : ℝ) + 1 + c₀ * D)) 0 :=
      continuousAt_const.mul (tendsto_finsetProd _ fun j _ ↦
        continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    have hden_cont : ContinuousAt
        (fun D : ℝ ↦ ∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * D)) 0 :=
      tendsto_finsetProd _ fun j _ ↦
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hden_ne : (∏ j ∈ range k, ((n : ℝ) - 1 - (j : ℝ) + c₁ * 0)) ≠ 0 :=
      (prod_pos fun j hj ↦ by
        have h1 : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
          have : j + 1 ≤ n - 1 := by have := mem_range.mp hj; omega
          exact_mod_cast this
        linarith).ne'
    exact hnum_cont.div hden_cont hden_ne
  have hS_one : S =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds hS_cont.tendsto).isBigO_one ℝ
  have h1 : (fun D : ℝ ↦ z ^ (n - 1) *
      ((∏ j ∈ range (n - 1), ((j : ℝ) + 1 + c₀ * D) / ((j : ℝ) + 1 + c₁ * D)) - 1)) =O[𝓝[>] 0]
      (fun D ↦ D) :=
    (prod_div_sub_one_isBigO c₀ c₁ (n - 1)).const_mul_left (z ^ (n - 1))
  have h2 : (fun D : ℝ ↦ D * S D) =O[𝓝[>] 0] (fun D ↦ D) := by
    simpa [mul_one] using (isBigO_refl (fun D : ℝ ↦ D) (𝓝[>] 0)).mul hS_one
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with D hD
  rw [scaledHypergeoF_eq_of_pos (Set.mem_Ioi.mp hD) hV hκ' hn]
  dsimp only [c₀, c₁, z, S]
  ring

/-- Small-inflow limit of `hypergeoF` as $D \to 0^+$ for $1 \le n$:
`hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n` converges to
$1 + (\kappa'_0 / \kappa'_1)^{n - 1}$. -/
theorem scaledHypergeoF_tendsto_zero {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun D ↦ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n)
      (𝓝[>] 0) (𝓝 (1 + (κ' 0 / κ' 1) ^ (n - 1))) := by
  have hsub : Tendsto (fun D ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n -
        (1 + (κ' 0 / κ' 1) ^ (n - 1))) (𝓝[>] 0) (𝓝 0) :=
    (scaledHypergeoF_sub_isBigO hV hκ' hn).trans_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  simpa using hsub.add_const (1 + (κ' 0 / κ' 1) ^ (n - 1))

end SmallInflowHypergeometric

/-! ### 3. Off-Ray `O(D)` Decay, Boundary-Adjacent Ray Limits, and Adjoint Bounds -/

section SmallInflowAsymptotics

private lemma scaledHypergeoF_tendsto_limit {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (m : ℕ) :
    Tendsto (fun D ↦ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) m)
      (𝓝[>] 0) (𝓝 (if m = 0 then 1 else 1 + (κ' 0 / κ' 1) ^ (m - 1))) := by
  cases m with
  | zero => simp [hypergeoF_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    simpa using scaledHypergeoF_tendsto_zero hV hκ' (Nat.succ_pos k)

private lemma scaledHypergeoF_limit_pos {κ' : Fin 2 → ℝ} (hκ' : ∀ i : Fin 2, 0 < κ' i) (m : ℕ) :
    0 < (if m = 0 then (1 : ℝ) else 1 + (κ' 0 / κ' 1) ^ (m - 1)) := by
  split_ifs
  · exact one_pos
  · have hz : 0 ≤ (κ' 0 / κ' 1) ^ (m - 1) := pow_nonneg (div_pos (hκ' 0) (hκ' 1)).le _
    linarith

private lemma scaledHypergeoF_ratio_isBigO_one {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (m k : ℕ) :
    (fun D ↦ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) m /
        hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) k) =O[𝓝[>] 0]
      (fun _ ↦ (1 : ℝ)) :=
  ((scaledHypergeoF_tendsto_limit hV hκ' m).div (scaledHypergeoF_tendsto_limit hV hκ' k)
    (scaledHypergeoF_limit_pos hκ' k).ne').isBigO_one ℝ

private lemma scaledCoeff_t_isBigO_of_ne_one {c : ℝ} (_hc : 0 < c) {k : ℕ} (hk : k ≠ 1) :
    (fun D : ℝ ↦ (k : ℝ) * (c * D) / ((k : ℝ) - 1 + c * D)) =O[𝓝[>] 0] (fun D ↦ D) := by
  by_cases hk0 : k = 0
  · simpa [hk0] using isBigO_zero (fun D : ℝ ↦ D) (𝓝[>] 0)
  · have hk2 : 2 ≤ k := by omega
    have hden_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hq : Tendsto (fun D : ℝ ↦ (k : ℝ) * c / ((k : ℝ) - 1 + c * D))
        (𝓝[>] 0) (𝓝 ((k : ℝ) * c / ((k : ℝ) - 1))) := by
      have hden : Tendsto (fun D : ℝ ↦ (k : ℝ) - 1 + c * D) (𝓝[>] 0) (𝓝 ((k : ℝ) - 1)) := by
        simpa using (tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) :
          Tendsto (fun D : ℝ ↦ (k : ℝ) - 1 + c * D) (𝓝[>] 0) (𝓝 ((k : ℝ) - 1 + c * 0)))
      exact tendsto_const_nhds.div hden hden_pos.ne'
    have hO := (isBigO_refl (fun D : ℝ ↦ D) (𝓝[>] 0)).mul (hq.isBigO_one ℝ)
    simp only [mul_one] at hO
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with D _
    ring

private lemma scaledCoeff_t_isBigO_one {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (fun D : ℝ ↦ (k : ℝ) * (c * D) / ((k : ℝ) - 1 + c * D)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  by_cases hk : k = 1
  · subst hk
    refine (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with D hD
    have hcD : c * D ≠ 0 := (mul_pos hc (Set.mem_Ioi.mp hD)).ne'
    simp only [Nat.cast_one, one_mul, sub_self, zero_add]
    exact (div_self hcD).symm
  · exact (scaledCoeff_t_isBigO_of_ne_one hc hk).trans
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).isBigO_one ℝ)

private lemma scaledCoeff_t_tendsto_zero_of_ne_one {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 1) :
    Tendsto (fun D : ℝ ↦ (k : ℝ) * (c * D) / ((k : ℝ) - 1 + c * D)) (𝓝[>] 0) (𝓝 0) :=
  (scaledCoeff_t_isBigO_of_ne_one hc hk).trans_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

private lemma scaledAlpha_eq_mul {κ' : Fin 2 → ℝ} (D V : ℝ) (i : Fin 2) :
    scaledAlpha κ' D V i = (V / (2 * κ' i)) * D := by
  rw [scaledAlpha_apply]; norm_num; ring

private lemma scaledAlpha_tendsto_zero (κ' : Fin 2 → ℝ) (V : ℝ) (i : Fin 2) :
    Tendsto (fun D : ℝ ↦ scaledAlpha κ' D V i) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [scaledAlpha_eq_mul]
  simpa using (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) :
    Tendsto (fun D : ℝ ↦ (V / (2 * κ' i)) * D) (𝓝[>] 0) (𝓝 ((V / (2 * κ' i)) * 0)))

private lemma scaledBalanceResidual_term1_5_isBigO {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {a : Fin 2 → ℕ} (hn : 1 ≤ a 0 + a 1) :
    (fun D : ℝ ↦ 2 * D * V *
      ((hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
          hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 + 1) -
          1) +
        (1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) *
          (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 + 1)) *
          ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1))) =O[𝓝[>] 0]
      (fun D ↦ D) := by
  let rat : ℝ → ℝ := fun D ↦
    hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 + 1)
  have hF : rat =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    scaledHypergeoF_ratio_isBigO_one hV hκ' (a 0 + a 1) (a 0 + a 1 + 1)
  have h1 : (fun D : ℝ ↦ rat D - 1) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := hF.sub (isBigO_refl _ _)
  have hn_pos : (0 : ℝ) < ((a 0 + a 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hα_tend : Tendsto (fun D : ℝ ↦ scaledAlpha κ' D V 1) (𝓝[>] 0) (𝓝 0) :=
    scaledAlpha_tendsto_zero κ' V 1
  have hden_tend : Tendsto (fun D : ℝ ↦ 1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1))
      (𝓝[>] 0) (𝓝 (1 / ((a 0 + a 1 : ℕ) : ℝ))) := by
    refine tendsto_const_nhds.div ?_ hn_pos.ne'
    simpa using tendsto_const_nhds.add hα_tend
  have hbr_tend : Tendsto (fun D : ℝ ↦ (a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1)
      (𝓝[>] 0) (𝓝 ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1))) := by
    simpa using tendsto_const_nhds.add hα_tend
  have h2 : (fun D : ℝ ↦ (1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) * rat D *
      ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa [mul_one] using ((hden_tend.isBigO_one ℝ).mul hF).mul (hbr_tend.isBigO_one ℝ)
  have hsum : (fun D : ℝ ↦ 2 * V * ((rat D - 1) +
      (1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) * rat D *
        ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1))) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (h1.add h2).const_mul_left (2 * V)
  have hmul : (fun D : ℝ ↦ D * (2 * V * ((rat D - 1) +
      (1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) * rat D *
        ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1)))) =O[𝓝[>] 0] (fun D ↦ D) := by
    simpa [mul_one] using (isBigO_refl (fun D : ℝ ↦ D) (𝓝[>] 0)).mul hsum
  exact hmul.congr_left fun D ↦ by dsimp only [rat]; ring

private lemma scaledBalanceResidual_eq_split {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {a : Fin 2 → ℕ}
    (hn : 1 ≤ a 0 + a 1) (ha0 : a 0 = 0 → scaledAlpha κ' D V 0 ≠ 1)
    (ha1 : a 1 = 0 → scaledAlpha κ' D V 1 ≠ 1) :
    scaledBalanceResidual κ' D V a =
      2 * D * V *
          ((hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
              hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1)
                (a 0 + a 1 + 1) - 1) +
            (1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) *
              (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
                hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1)
                  (a 0 + a 1 + 1)) *
              ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1)) +
        ((κ' 1 / V) * (((a 0 + a 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
            ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
              (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1)) *
            (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
              hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1)
                (a 0 + a 1 - 1) - 1) +
          (κ' 1 / V) *
            ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
              (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1)) *
            ((a 0 : ℝ) * (1 - κ' 0 / κ' 1) - scaledAlpha κ' D V 1) +
          (κ' 1 / V) * ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0)) *
            (κ' 0 / κ' 1 - 1)) := by
  have hn0 : a 0 + a 1 ≠ 0 := by omega
  rw [scaledBalanceResidual_eq_hypergeoF hD hV hκ' a]
  dsimp only
  simp only [hn0, ↓reduceIte]
  rw [scaledCoeff_ite_eq ha0, scaledCoeff_ite_eq ha1]
  ring

/-- Pointwise $O(D)$ decay of $\mathcal{B}^*_V(a)$ as $D \to 0^+$ away from the two
boundary-adjacent interior rays $\{(k, 1), (1, k) : k \ge 2\}$. -/
theorem scaledBalanceResidual_isBigO_off_rays {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {a : Fin 2 → ℕ}
    (ha0 : a 0 = 1 → a 1 ≤ 1) (ha1 : a 1 = 1 → a 0 ≤ 1) :
    (fun D ↦ scaledBalanceResidual κ' D V a) =O[𝓝[>] 0] (fun D ↦ D) := by
  have hk0 : 0 < κ' 0 := hκ' 0
  have hk1 : 0 < κ' 1 := hκ' 1
  have hc₀ : 0 < V / (2 * κ' 0) := by positivity
  have hc₁ : 0 < V / (2 * κ' 1) := by positivity
  have h1_isO : (fun D : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := isBigO_refl _ _
  have hD_isO_one : (fun D : ℝ ↦ D) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).isBigO_one ℝ
  by_cases hn0 : a 0 + a 1 = 0
  · have ha0' : a 0 = 0 := by omega
    have ha1' : a 1 = 0 := by omega
    have ha_zero : a = 0 := by ext k; fin_cases k <;> simp [ha0', ha1']
    subst ha_zero
    refine (isBigO_zero (fun D : ℝ ↦ D) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with D hD
    have hκs : ∀ i : Fin 2, 0 < scaledKappa κ' V i := fun i ↦ div_pos (hκ' i) hV
    have hlam : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V i := fun _ ↦ mul_pos (Set.mem_Ioi.mp hD) hV
    exact (tkBalanceResidual_two_zero (Set.mem_Ioi.mp hD) hκs hlam).symm
  · have hn : 1 ≤ a 0 + a 1 := Nat.pos_of_ne_zero hn0
    have hpart15 := scaledBalanceResidual_term1_5_isBigO hV hκ' hn
    have hpart24 :
        (fun D : ℝ ↦
          (κ' 1 / V) * (((a 0 + a 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
              ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
                (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1)) *
              (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
                hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1)
                  (a 0 + a 1 - 1) - 1) +
            (κ' 1 / V) *
              ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
                (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1)) *
              ((a 0 : ℝ) * (1 - κ' 0 / κ' 1) - scaledAlpha κ' D V 1) +
            (κ' 1 / V) *
              ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0)) *
              (κ' 0 / κ' 1 - 1)) =O[𝓝[>] 0] (fun D ↦ D) := by
      by_cases hne : a 0 ≠ 1 ∧ a 1 ≠ 1
      · have ht0 : (fun D : ℝ ↦
            (a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0))
            =O[𝓝[>] 0] (fun D ↦ D) := by
          simp_rw [scaledAlpha_eq_mul]
          exact scaledCoeff_t_isBigO_of_ne_one hc₀ hne.1
        have ht1 : (fun D : ℝ ↦
            (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1))
            =O[𝓝[>] 0] (fun D ↦ D) := by
          simp_rw [scaledAlpha_eq_mul]
          exact scaledCoeff_t_isBigO_of_ne_one hc₁ hne.2
        have htsum : (fun D : ℝ ↦
            (a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
              (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1))
            =O[𝓝[>] 0] (fun D ↦ D) := ht0.add ht1
        have hF := (scaledHypergeoF_ratio_isBigO_one hV hκ' (a 0 + a 1) (a 0 + a 1 - 1)).sub h1_isO
        have hα1_one : (fun D : ℝ ↦ scaledAlpha κ' D V 1) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
          simp_rw [scaledAlpha_eq_mul]
          simpa [mul_one] using hD_isO_one.const_mul_left (V / (2 * κ' 1))
        have hnα : (fun D : ℝ ↦ (κ' 1 / V) * (((a 0 + a 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1))
            =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
          ((tendsto_const_nhds (x := ((a 0 + a 1 : ℕ) : ℝ) - 1)).isBigO_one ℝ |>.add
            hα1_one).const_mul_left (κ' 1 / V)
        have hp2 : (fun D : ℝ ↦
            (κ' 1 / V) * (((a 0 + a 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
              ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
                (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1)) *
              (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
                hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1)
                  (a 0 + a 1 - 1) - 1)) =O[𝓝[>] 0] (fun D ↦ D) := by
          have h := ((hnα.mul htsum).mul hF)
          simpa only [one_mul, mul_one] using h
        have hbr : (fun D : ℝ ↦ (a 0 : ℝ) * (1 - κ' 0 / κ' 1) - scaledAlpha κ' D V 1)
            =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
          ((tendsto_const_nhds (x := (a 0 : ℝ) * (1 - κ' 0 / κ' 1))).isBigO_one ℝ).sub hα1_one
        have hp3 : (fun D : ℝ ↦
            (κ' 1 / V) *
              ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0) +
                (a 1 : ℝ) * scaledAlpha κ' D V 1 / ((a 1 : ℝ) - 1 + scaledAlpha κ' D V 1)) *
              ((a 0 : ℝ) * (1 - κ' 0 / κ' 1) - scaledAlpha κ' D V 1)) =O[𝓝[>] 0] (fun D ↦ D) := by
          have h := ((htsum.const_mul_left (κ' 1 / V)).mul hbr)
          simpa only [mul_one] using h
        have hp4 : (fun D : ℝ ↦
            (κ' 1 / V) *
              ((a 0 : ℝ) * scaledAlpha κ' D V 0 / ((a 0 : ℝ) - 1 + scaledAlpha κ' D V 0)) *
              (κ' 0 / κ' 1 - 1)) =O[𝓝[>] 0] (fun D ↦ D) :=
          ((ht0.const_mul_left (κ' 1 / V)).const_mul_left (κ' 0 / κ' 1 - 1)).congr_left
            fun _ ↦ by ring
        exact (hp2.add hp3).add hp4
      · by_cases ha0_eq1 : a 0 = 1
        · have ha1_le : a 1 ≤ 1 := ha0 ha0_eq1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1_le with ha1_eq0 | ha1_eq1
          · refine (isBigO_zero (fun D : ℝ ↦ D) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
            filter_upwards [self_mem_nhdsWithin] with D hD
            have hDp : 0 < D := Set.mem_Ioi.mp hD
            have hα0p : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hDp hV hκ' 0
            have hF1 := scaledHypergeoF_one hDp hV hκ'
            simp only [ha0_eq1, ha1_eq0, add_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
              zero_div, sub_self, zero_add, Nat.sub_self, hypergeoF_zero, hF1]
            rw [div_self hα0p.ne']
            ring
          · have hF2 := scaledHypergeoF_sub_isBigO hV hκ' (n := 2) (by decide)
            have hF2_one : (fun D ↦
                hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) 2)
                =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
              (scaledHypergeoF_tendsto_zero hV hκ' (n := 2) (by decide)).isBigO_one ℝ
            have hdiff : (fun D ↦
                (κ' 1 / V) * ((hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1)
                  (κ' 0 / κ' 1) 2 - (1 + (κ' 0 / κ' 1) ^ 1)) +
                  (V / (2 * κ' 1)) * D * (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1)
                    (κ' 0 / κ' 1) 2 - 4))) =O[𝓝[>] 0] (fun D ↦ D) := by
              have hA : (fun D ↦ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1)
                  (κ' 0 / κ' 1) 2 - (1 + (κ' 0 / κ' 1) ^ 1)) =O[𝓝[>] 0] (fun D ↦ D) := by
                simpa using hF2
              have hB : (fun D ↦ (V / (2 * κ' 1)) * D *
                  (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1)
                    (κ' 0 / κ' 1) 2 - 4)) =O[𝓝[>] 0] (fun D ↦ D) := by
                have h := ((isBigO_refl (fun D : ℝ ↦ D) (𝓝[>] 0)).const_mul_left
                  (V / (2 * κ' 1))).mul (hF2_one.sub (h1_isO.const_mul_left 4))
                simpa [mul_one] using h
              exact (hA.add hB).const_mul_left (κ' 1 / V)
            refine hdiff.congr' ?_ EventuallyEq.rfl
            filter_upwards [self_mem_nhdsWithin] with D hD
            have hDp : 0 < D := Set.mem_Ioi.mp hD
            have hα0p : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hDp hV hκ' 0
            have hα1p : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hDp hV hκ' 1
            have hF1 := scaledHypergeoF_one hDp hV hκ'
            simp only [ha0_eq1, ha1_eq1, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
              Nat.cast_one, one_mul, sub_self, zero_add, hF1, pow_one]
            rw [div_self hα0p.ne', div_self hα1p.ne', scaledAlpha_eq_mul D V 1]
            ring
        · have ha1_eq1 : a 1 = 1 := by tauto
          have ha0_le : a 0 ≤ 1 := ha1 ha1_eq1
          have ha0_eq0 : a 0 = 0 := by omega
          refine (isBigO_zero (fun D : ℝ ↦ D) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
          filter_upwards [self_mem_nhdsWithin] with D hD
          have hDp : 0 < D := Set.mem_Ioi.mp hD
          have hα1p : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hDp hV hκ' 1
          have hF1 := scaledHypergeoF_one hDp hV hκ'
          simp only [ha0_eq0, ha1_eq1, zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div,
            one_mul, sub_self, Nat.sub_self, hypergeoF_zero, hF1]
          rw [div_self hα1p.ne']
          ring
    have hD_top : 0 < min (κ' 0 / V) (κ' 1 / V) := lt_min (div_pos hk0 hV) (div_pos hk1 hV)
    refine (hpart15.add hpart24).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hD_top] with D hD
    have hα_ne : ∀ i : Fin 2, scaledAlpha κ' D V i ≠ 1 := fun i ↦ by
      have hk_le : D < κ' i / V := by
        fin_cases i
        · exact lt_of_lt_of_le hD.2 (min_le_left _ _)
        · exact lt_of_lt_of_le hD.2 (min_le_right _ _)
      have hlt : scaledAlpha κ' D V i < 1 / 2 := by
        rw [scaledAlpha_eq_mul]
        calc (V / (2 * κ' i)) * D < (V / (2 * κ' i)) * (κ' i / V) :=
              mul_lt_mul_of_pos_left hk_le (by have := hκ' i; positivity)
          _ = 1 / 2 := by have := hκ' i; field_simp [hV.ne', this.ne']
      linarith
    exact (scaledBalanceResidual_eq_split hD.1 hV hκ' hn
      (fun _ ↦ hα_ne 0) (fun _ ↦ hα_ne 1)).symm

/-- Pointwise convergence $\mathcal{B}^*_V(a) \to 0$ as $D \to 0^+$ away from the boundary-adjacent
rays $\{(k, 1), (1, k) : k \ge 2\}$. -/
theorem scaledBalanceResidual_tendsto_zero_off_rays {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {a : Fin 2 → ℕ}
    (ha0 : a 0 = 1 → a 1 ≤ 1) (ha1 : a 1 = 1 → a 0 ≤ 1) :
    Tendsto (fun D ↦ scaledBalanceResidual κ' D V a) (𝓝[>] 0) (𝓝 0) :=
  (scaledBalanceResidual_isBigO_off_rays hV hκ' ha0 ha1).trans_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

private lemma ray_term15_tendsto_zero {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (a : Fin 2 → ℕ) (hn : 1 ≤ a 0 + a 1) :
    Tendsto (fun D : ℝ ↦ 2 * D * V *
      ((hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
          hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 + 1) -
          1) +
        (1 / (((a 0 + a 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) *
          (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1 + 1)) *
          ((a 0 : ℝ) * (κ' 0 / κ' 1 - 1) + scaledAlpha κ' D V 1))) (𝓝[>] 0) (𝓝 0) :=
  (scaledBalanceResidual_term1_5_isBigO hV hκ' hn).trans_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

/-- Exact nonzero $O(1)$ small-inflow limit on the boundary-adjacent ray `![k, 1]` for $k \ge 2$:
$\mathcal{B}^*_V(k, 1) \to \frac{\kappa'_1}{V} k \frac{1 - z}{1 + z^{k - 1}}$ as $D \to 0^+$,
where $z = \kappa'_0 / \kappa'_1$. -/
theorem scaledBalanceResidual_ray_fst_tendsto {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun D ↦ scaledBalanceResidual κ' D V ![k, 1]) (𝓝[>] 0)
      (𝓝 ((κ' 1 / V) * (k : ℝ) * (1 - κ' 0 / κ' 1) / (1 + (κ' 0 / κ' 1) ^ (k - 1)))) := by
  have hk0 : 0 < κ' 0 := hκ' 0
  have hk1 : 0 < κ' 1 := hκ' 1
  have hc₀ : 0 < V / (2 * κ' 0) := by positivity
  have hc₁ : 0 < V / (2 * κ' 1) := by positivity
  let z := κ' 0 / κ' 1
  have hz_pos : 0 < z := div_pos hk0 hk1
  have hden_ne : 1 + z ^ (k - 1) ≠ 0 := by positivity
  have ht15 := ray_term15_tendsto_zero hV hκ' ![k, 1] (by simp)
  have ht0 : Tendsto (fun D : ℝ ↦
      (k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [scaledAlpha_eq_mul]
    exact scaledCoeff_t_tendsto_zero_of_ne_one hc₀ (by omega)
  have hα1_tend : Tendsto (fun D : ℝ ↦ scaledAlpha κ' D V 1) (𝓝[>] 0) (𝓝 0) :=
    scaledAlpha_tendsto_zero κ' V 1
  have hFn : Tendsto (fun D : ℝ ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1))
      (𝓝[>] 0) (𝓝 (1 + z ^ k)) := by
    simpa [Nat.add_sub_cancel] using scaledHypergeoF_tendsto_zero hV hκ' (n := k + 1) (by omega)
  have hFm : Tendsto (fun D : ℝ ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z k)
      (𝓝[>] 0) (𝓝 (1 + z ^ (k - 1))) :=
    scaledHypergeoF_tendsto_zero hV hκ' (n := k) (by omega)
  have hFrat : Tendsto (fun D : ℝ ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1) /
        hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z k - 1)
      (𝓝[>] 0) (𝓝 ((1 + z ^ k) / (1 + z ^ (k - 1)) - 1)) :=
    (hFn.div hFm hden_ne).sub_const 1
  let g : ℝ → ℝ := fun D ↦
    2 * D * V *
        ((hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1 + 1) - 1) +
          (1 / (((k + 1 : ℕ) : ℝ) + scaledAlpha κ' D V 1)) *
            (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1) /
              hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1 + 1)) *
            ((k : ℝ) * (z - 1) + scaledAlpha κ' D V 1)) +
      ((κ' 1 / V) * (((k + 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
          ((k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0) + 1) *
          (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z k - 1) +
        (κ' 1 / V) *
          ((k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0) + 1) *
          ((k : ℝ) * (1 - z) - scaledAlpha κ' D V 1) +
        (κ' 1 / V) * ((k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0)) *
          (z - 1))
  have hg_tend : Tendsto g (𝓝[>] 0)
      (𝓝 ((κ' 1 / V) * (k : ℝ) * (1 - z) / (1 + z ^ (k - 1)))) := by
    have h2 : Tendsto (fun D : ℝ ↦
        (κ' 1 / V) * (((k + 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
          ((k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0) + 1) *
          (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (k + 1) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z k - 1))
        (𝓝[>] 0)
        (𝓝 ((κ' 1 / V) * (k : ℝ) * (0 + 1) * ((1 + z ^ k) / (1 + z ^ (k - 1)) - 1))) := by
      have hk_lim : Tendsto (fun D : ℝ ↦ ((k + 1 : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1)
          (𝓝[>] 0) (𝓝 (k : ℝ)) := by
        have : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        rw [this]
        simpa using tendsto_const_nhds.add hα1_tend
      exact ((tendsto_const_nhds.mul hk_lim).mul (ht0.add_const 1)).mul hFrat
    have h3 : Tendsto (fun D : ℝ ↦
        (κ' 1 / V) *
          ((k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0) + 1) *
          ((k : ℝ) * (1 - z) - scaledAlpha κ' D V 1))
        (𝓝[>] 0) (𝓝 ((κ' 1 / V) * (0 + 1) * ((k : ℝ) * (1 - z) - 0))) :=
      (tendsto_const_nhds.mul (ht0.add_const 1)).mul (tendsto_const_nhds.sub hα1_tend)
    have h4 : Tendsto (fun D : ℝ ↦
        (κ' 1 / V) * ((k : ℝ) * scaledAlpha κ' D V 0 / ((k : ℝ) - 1 + scaledAlpha κ' D V 0)) *
          (z - 1))
        (𝓝[>] 0) (𝓝 ((κ' 1 / V) * 0 * (z - 1))) :=
      (tendsto_const_nhds.mul ht0).mul_const (z - 1)
    have htot := ht15.add ((h2.add h3).add h4)
    have hlim_eq : 0 + ((κ' 1 / V) * (k : ℝ) * (0 + 1) *
          ((1 + z ^ k) / (1 + z ^ (k - 1)) - 1) +
          (κ' 1 / V) * (0 + 1) * ((k : ℝ) * (1 - z) - 0) + (κ' 1 / V) * 0 * (z - 1)) =
        (κ' 1 / V) * (k : ℝ) * (1 - z) / (1 + z ^ (k - 1)) := by
      have hz_pow : z ^ k = z * z ^ (k - 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hz_pow]
      field_simp [hden_ne]
      ring
    rwa [hlim_eq] at htot
  refine hg_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hDp : 0 < D := Set.mem_Ioi.mp hD
  have hα1p : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hDp hV hκ' 1
  rw [scaledBalanceResidual_eq_split hDp hV hκ' (by simp : 1 ≤ (![k, 1] : Fin 2 → ℕ) 0 + ![k, 1] 1)
    (fun h ↦ by simp at h; omega) (fun h ↦ by simp at h)]
  dsimp only [g, z]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_one, one_mul, sub_self, zero_add, Nat.add_sub_cancel]
  rw [div_self hα1p.ne']

/-- Failure of $O(D)$ decay on `![k, 1]` ($k \ge 2$) whenever $\kappa'_0 \neq \kappa'_1$. -/
theorem scaledBalanceResidual_ray_fst_not_isBigO {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (hκ_ne : κ' 0 ≠ κ' 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun D ↦ scaledBalanceResidual κ' D V ![k, 1]) =O[𝓝[>] 0] (fun D ↦ D) := by
  intro hO
  have hk0 : 0 < κ' 0 := hκ' 0
  have hk1 : 0 < κ' 1 := hκ' 1
  have hz_ne : 1 - κ' 0 / κ' 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hκ_ne ((div_eq_one_iff_eq hk1.ne').mp h.symm)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : 1 + (κ' 0 / κ' 1) ^ (k - 1) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_pos hk1 hV).ne' hk_ne) hz_ne) hden_ne
    (tendsto_nhds_unique (scaledBalanceResidual_ray_fst_tendsto hV hκ' hk)
      (hO.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))

/-- Exact nonzero $O(1)$ small-inflow limit on the boundary-adjacent ray `![1, k]` for $k \ge 2$:
$\mathcal{B}^*_V(1, k) \to -\frac{\kappa'_1}{V} k \frac{(1 - z) z^{k - 1}}{1 + z^{k - 1}}$ as
$D \to 0^+$, where $z = \kappa'_0 / \kappa'_1$. -/
theorem scaledBalanceResidual_ray_snd_tendsto {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun D ↦ scaledBalanceResidual κ' D V ![1, k]) (𝓝[>] 0)
      (𝓝 (-(κ' 1 / V) * (k : ℝ) * (1 - κ' 0 / κ' 1) * (κ' 0 / κ' 1) ^ (k - 1) /
        (1 + (κ' 0 / κ' 1) ^ (k - 1)))) := by
  have hk0 : 0 < κ' 0 := hκ' 0
  have hk1 : 0 < κ' 1 := hκ' 1
  have hc₁ : 0 < V / (2 * κ' 1) := by positivity
  let z := κ' 0 / κ' 1
  have hz_pos : 0 < z := div_pos hk0 hk1
  have hden_ne : 1 + z ^ (k - 1) ≠ 0 := by positivity
  have ht15 := ray_term15_tendsto_zero hV hκ' ![1, k] (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one] at ht15
  have ht1 : Tendsto (fun D : ℝ ↦
      (k : ℝ) * scaledAlpha κ' D V 1 / ((k : ℝ) - 1 + scaledAlpha κ' D V 1)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [scaledAlpha_eq_mul]
    exact scaledCoeff_t_tendsto_zero_of_ne_one hc₁ (by omega)
  have hα1_tend : Tendsto (fun D : ℝ ↦ scaledAlpha κ' D V 1) (𝓝[>] 0) (𝓝 0) :=
    scaledAlpha_tendsto_zero κ' V 1
  have hFn : Tendsto (fun D : ℝ ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k))
      (𝓝[>] 0) (𝓝 (1 + z ^ k)) := by
    simpa [Nat.add_comm 1 k, Nat.add_sub_cancel] using
      scaledHypergeoF_tendsto_zero hV hκ' (n := 1 + k) (by omega)
  have hFm : Tendsto (fun D : ℝ ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k - 1))
      (𝓝[>] 0) (𝓝 (1 + z ^ (k - 1))) := by
    simpa [Nat.add_sub_cancel_left] using scaledHypergeoF_tendsto_zero hV hκ' (n := k) (by omega)
  have hFrat : Tendsto (fun D : ℝ ↦
      hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k) /
        hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k - 1) - 1)
      (𝓝[>] 0) (𝓝 ((1 + z ^ k) / (1 + z ^ (k - 1)) - 1)) :=
    (hFn.div hFm hden_ne).sub_const 1
  let g : ℝ → ℝ := fun D ↦
    2 * D * V *
        ((hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k + 1) - 1) +
          (1 / (((1 + k : ℕ) : ℝ) + scaledAlpha κ' D V 1)) *
            (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k) /
              hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k + 1)) *
            ((1 : ℝ) * (z - 1) + scaledAlpha κ' D V 1)) +
      ((κ' 1 / V) * (((1 + k : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
          (1 + (k : ℝ) * scaledAlpha κ' D V 1 / ((k : ℝ) - 1 + scaledAlpha κ' D V 1)) *
          (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k - 1) - 1) +
        (κ' 1 / V) *
          (1 + (k : ℝ) * scaledAlpha κ' D V 1 / ((k : ℝ) - 1 + scaledAlpha κ' D V 1)) *
          ((1 : ℝ) * (1 - z) - scaledAlpha κ' D V 1) +
        (κ' 1 / V) * 1 * (z - 1))
  have hg_tend : Tendsto g (𝓝[>] 0)
      (𝓝 (-(κ' 1 / V) * (k : ℝ) * (1 - z) * z ^ (k - 1) / (1 + z ^ (k - 1)))) := by
    have h2 : Tendsto (fun D : ℝ ↦
        (κ' 1 / V) * (((1 + k : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1) *
          (1 + (k : ℝ) * scaledAlpha κ' D V 1 / ((k : ℝ) - 1 + scaledAlpha κ' D V 1)) *
          (hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k) /
            hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) z (1 + k - 1) - 1))
        (𝓝[>] 0)
        (𝓝 ((κ' 1 / V) * (k : ℝ) * (1 + 0) * ((1 + z ^ k) / (1 + z ^ (k - 1)) - 1))) := by
      have hk_lim : Tendsto (fun D : ℝ ↦ ((1 + k : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1)
          (𝓝[>] 0) (𝓝 (k : ℝ)) := by
        have : ((1 + k : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        rw [this]
        simpa using tendsto_const_nhds.add hα1_tend
      exact ((tendsto_const_nhds.mul hk_lim).mul (tendsto_const_nhds.add ht1)).mul hFrat
    have h3 : Tendsto (fun D : ℝ ↦
        (κ' 1 / V) *
          (1 + (k : ℝ) * scaledAlpha κ' D V 1 / ((k : ℝ) - 1 + scaledAlpha κ' D V 1)) *
          ((1 : ℝ) * (1 - z) - scaledAlpha κ' D V 1))
        (𝓝[>] 0) (𝓝 ((κ' 1 / V) * (1 + 0) * ((1 : ℝ) * (1 - z) - 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add ht1)).mul
        (tendsto_const_nhds.sub hα1_tend)
    have htot := ht15.add ((h2.add h3).add (tendsto_const_nhds (x := (κ' 1 / V) * 1 * (z - 1))))
    have hlim_eq : 0 + ((κ' 1 / V) * (k : ℝ) * (1 + 0) *
          ((1 + z ^ k) / (1 + z ^ (k - 1)) - 1) +
          (κ' 1 / V) * (1 + 0) * ((1 : ℝ) * (1 - z) - 0) + (κ' 1 / V) * 1 * (z - 1)) =
        -(κ' 1 / V) * (k : ℝ) * (1 - z) * z ^ (k - 1) / (1 + z ^ (k - 1)) := by
      have hz_pow : z ^ k = z * z ^ (k - 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hz_pow]
      field_simp [hden_ne]
      ring
    rw [hlim_eq] at htot
    simpa [g, z] using htot
  refine hg_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hDp : 0 < D := Set.mem_Ioi.mp hD
  have hα0p : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hDp hV hκ' 0
  rw [scaledBalanceResidual_eq_split hDp hV hκ' (by simp : 1 ≤ (![1, k] : Fin 2 → ℕ) 0 + ![1, k] 1)
    (fun h ↦ by simp at h) (fun h ↦ by simp at h; omega)]
  dsimp only [g, z]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_one, one_mul, sub_self, zero_add]
  rw [div_self hα0p.ne']

/-- Failure of $O(D)$ decay on `![1, k]` ($k \ge 2$) whenever $\kappa'_0 \neq \kappa'_1$. -/
theorem scaledBalanceResidual_ray_snd_not_isBigO {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (hκ_ne : κ' 0 ≠ κ' 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ (fun D ↦ scaledBalanceResidual κ' D V ![1, k]) =O[𝓝[>] 0] (fun D ↦ D) := by
  intro hO
  have hk0 : 0 < κ' 0 := hκ' 0
  have hk1 : 0 < κ' 1 := hκ' 1
  have hz_ne : 1 - κ' 0 / κ' 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hκ_ne ((div_eq_one_iff_eq hk1.ne').mp h.symm)
  have hpow_ne : (κ' 0 / κ' 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ (div_pos hk0 hk1).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : 1 + (κ' 0 / κ' 1) ^ (k - 1) ≠ 0 := by positivity
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_pos hk1 hV).ne') hk_ne) hz_ne)
      hpow_ne)
    hden_ne
    (tendsto_nhds_unique (scaledBalanceResidual_ray_snd_tendsto hV hκ' hk)
      (hO.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))

private lemma ascPochhammer_eval_eq_prod (k : ℕ) (x : ℝ) :
    (ascPochhammer ℝ k).eval x = ∏ j ∈ range k, (x + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- On every interior two-species state ($1 \le a_0$ and $1 \le a_1$), the conditional stationary
PMF satisfies $\tilde{\pi}_{n,V}(a) = O(D)$ as $D \to 0^+$. -/
theorem scaledLevelPMF_two_interior_isBigO {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) {a : Fin 2 → ℕ}
    (ha0 : 1 ≤ a 0) (ha1 : 1 ≤ a 1) :
    (fun D ↦ scaledLevelPMF κ' D V (a 0 + a 1) a) =O[𝓝[>] 0] (fun D ↦ D) := by
  have hk0 : 0 < κ' 0 := hκ' 0
  have hk1 : 0 < κ' 1 := hκ' 1
  have hc₀ : 0 < V / (2 * κ' 0) := by positivity
  have hc₁ : 0 < V / (2 * κ' 1) := by positivity
  let C : ℝ := (κ' 0 / κ' 1) ^ a 0 * ((a 0 + a 1).choose (a 0) : ℝ) *
    (V / (2 * κ' 0)) * (∏ j ∈ range (a 0 - 1), ((j : ℝ) + 1 + V / (2 * κ' 0)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with D hD
  rcases hD with ⟨hD_pos, hD_le⟩
  have hsum : ∑ j : Fin 2, a j = a 0 + a 1 := Fin.sum_univ_two a
  have hpi_nn : 0 ≤ scaledLevelPMF κ' D V (a 0 + a 1) a := by
    rw [scaledLevelPMF_def]
    exact tkLevelPMF_nonneg hD_pos (fun i ↦ div_pos (hκ' i) hV) (fun _ ↦ mul_pos hD_pos hV) _ a
  have ha_vec : a = ![a 0, (a 0 + a 1) - a 0] := by
    ext k; fin_cases k <;> simp
  have hpmf := scaledLevelPMF_two_eq_hypergeoF hD_pos hV hκ' (Nat.le_add_right (a 0) (a 1))
  rw [← ha_vec, Nat.add_sub_cancel_left] at hpmf
  have hF_ge1 : 1 ≤ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1)
      (κ' 0 / κ' 1) (a 0 + a 1) :=
    one_le_scaledHypergeoF hD_pos hV hκ' (a 0 + a 1)
  have hinv_le1 :
      1 / hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1) ≤ 1 :=
    div_le_one_of_le₀ hF_ge1 (by linarith)
  have hα0 : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hD_pos hV hκ' 0
  have hα1 : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hD_pos hV hκ' 1
  have hΓ0_eq : Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) /
      Real.Gamma (scaledAlpha κ' D V 0) =
      (scaledAlpha κ' D V 0) * ∏ j ∈ range (a 0 - 1), ((j : ℝ) + 1 + scaledAlpha κ' D V 0) := by
    rw [← Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hα0 (a 0)]
    nth_rw 1 [show a 0 = (a 0 - 1) + 1 by omega]
    exact ascPochhammer_eval_succ_eq_mul_prod (a 0 - 1) (scaledAlpha κ' D V 0)
  have hΓ0_le : Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) /
      Real.Gamma (scaledAlpha κ' D V 0) ≤
      (V / (2 * κ' 0)) * D * (∏ j ∈ range (a 0 - 1), ((j : ℝ) + 1 + V / (2 * κ' 0))) := by
    rw [hΓ0_eq, scaledAlpha_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    have hmul : (V / (2 * κ' 0)) * D ≤ (V / (2 * κ' 0)) * 1 :=
      mul_le_mul_of_nonneg_left hD_le.le hc₀.le
    linarith
  have hΓ1_le1 : Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ)) /
      Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ)) ≤ 1 := by
    have h1 : 0 < Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hmul_eq : Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ)) =
        Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ)) *
          ∏ j ∈ range (a 0), (scaledAlpha κ' D V 1 + (a 1 : ℝ) + (j : ℝ)) := by
      have hdiv := Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div
        (show 0 < scaledAlpha κ' D V 1 + (a 1 : ℝ) by positivity) (a 0)
      rw [show scaledAlpha κ' D V 1 + (a 1 : ℝ) + (a 0 : ℝ) =
        scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ) by push_cast; ring] at hdiv
      have hΓeq : Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ)) =
          Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ)) *
            (ascPochhammer ℝ (a 0)).eval (scaledAlpha κ' D V 1 + (a 1 : ℝ)) := by
        rw [hdiv, mul_div_cancel₀ _ h1.ne']
      rw [hΓeq, ascPochhammer_eval_eq_prod]
    have hprod_ge1 : 1 ≤ ∏ j ∈ range (a 0), (scaledAlpha κ' D V 1 + (a 1 : ℝ) + (j : ℝ)) := by
      refine Finset.one_le_prod₀ fun j _ ↦ ?_
      have ha1_r : (1 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast ha1
      linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
    rw [hmul_eq, div_le_one (mul_pos h1 (by linarith))]
    exact le_mul_of_one_le_right h1.le hprod_ge1
  have hprod_bound :
      (Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) *
          Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ))) /
        (Real.Gamma (scaledAlpha κ' D V 0) *
          Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ))) ≤
      (V / (2 * κ' 0)) * D * (∏ j ∈ range (a 0 - 1), ((j : ℝ) + 1 + V / (2 * κ' 0))) := by
    rw [← div_mul_div_comm]
    have hΓ0_nn : 0 ≤ Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) /
        Real.Gamma (scaledAlpha κ' D V 0) := div_nonneg (by positivity) (by positivity)
    calc (Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) / Real.Gamma (scaledAlpha κ' D V 0)) *
          (Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ)) /
            Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ)))
      _ ≤ (Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) / Real.Gamma (scaledAlpha κ' D V 0)) * 1 :=
          mul_le_mul_of_nonneg_left hΓ1_le1 hΓ0_nn
      _ ≤ (V / (2 * κ' 0)) * D * (∏ j ∈ range (a 0 - 1), ((j : ℝ) + 1 + V / (2 * κ' 0))) := by
          simpa using hΓ0_le
  have hpre_nn : 0 ≤ (κ' 0 / κ' 1) ^ a 0 * ((a 0 + a 1).choose (a 0) : ℝ) := by positivity
  rw [Real.norm_of_nonneg hpi_nn, Real.norm_of_nonneg hD_pos.le, hpmf]
  calc (1 / hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1)) *
        (κ' 0 / κ' 1) ^ a 0 * ((a 0 + a 1).choose (a 0) : ℝ) *
        ((Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) *
            Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ))) /
          (Real.Gamma (scaledAlpha κ' D V 0) *
            Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ))))
    _ = (1 / hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) (a 0 + a 1)) *
          ((κ' 0 / κ' 1) ^ a 0 * ((a 0 + a 1).choose (a 0) : ℝ) *
            ((Real.Gamma (scaledAlpha κ' D V 0 + (a 0 : ℝ)) *
                Real.Gamma (scaledAlpha κ' D V 1 + (a 1 : ℝ))) /
              (Real.Gamma (scaledAlpha κ' D V 0) *
                Real.Gamma (scaledAlpha κ' D V 1 + ((a 0 + a 1 : ℕ) : ℝ))))) := by ring
    _ ≤ 1 * ((κ' 0 / κ' 1) ^ a 0 * ((a 0 + a 1).choose (a 0) : ℝ) *
          ((V / (2 * κ' 0)) * D * (∏ j ∈ range (a 0 - 1), ((j : ℝ) + 1 + V / (2 * κ' 0))))) :=
        mul_le_mul hinv_le1 (mul_le_mul_of_nonneg_left hprod_bound hpre_nn)
          (by positivity) zero_le_one
    _ = C * D := by dsimp [C]; ring

/-- Unconditional $O(D)$ decay as $D \to 0^+$ of the unnormalized adjoint residual
$\mathcal{A}^* \tilde{\Pi}_V(a)$ at every state $a \in \mathbb{N}^2$, including the
boundary-adjacent interior rays $\{(k, 1), (1, k) : k \ge 2\}$. -/
theorem tkAdjoint_scaledApproxPi_isBigO {κ' : Fin 2 → ℝ} {V : ℝ}
    (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) (a : Fin 2 → ℕ) :
    (fun D ↦ tkAdjoint (scaledKappa κ' V) (scaledLam (d := 2) D V) D
        (scaledApproxPi κ' D V) a) =O[𝓝[>] 0] (fun D ↦ D) := by
  have hpois_eq : ∀ D : ℝ, 0 < D →
      tkPoissonLevel (scaledLam (d := 2) D V) D (a 0 + a 1) =
        ProbabilityTheory.mmInfPoissonPMF (2 * V) (a 0 + a 1) := fun D hD ↦ by
    rw [tkPoissonLevel_def, Fin.sum_univ_two, scaledLam_apply, scaledLam_apply]
    have hm : (D * V + D * V) / D = 2 * V := by field_simp [hD.ne']; ring
    rw [hm]
  have hpi_sum_eq : ∑ i : Fin 2, a i = a 0 + a 1 := Fin.sum_univ_two a
  have hmul_eq : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      tkAdjoint (scaledKappa κ' V) (scaledLam (d := 2) D V) D (scaledApproxPi κ' D V) a =
        ProbabilityTheory.mmInfPoissonPMF (2 * V) (a 0 + a 1) *
          scaledLevelPMF κ' D V (a 0 + a 1) a * scaledBalanceResidual κ' D V a := by
    filter_upwards [self_mem_nhdsWithin] with D hD
    have hDp : 0 < D := Set.mem_Ioi.mp hD
    have hκs : ∀ i : Fin 2, 0 < scaledKappa κ' V i := fun i ↦ div_pos (hκ' i) hV
    have hlam : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V i := fun _ ↦ mul_pos hDp hV
    have hpos : scaledApproxPi κ' D V a ≠ 0 :=
      (tkApproxPi_pos (by decide) hDp hκs hlam a).ne'
    have hpi_eq : scaledApproxPi κ' D V a =
        ProbabilityTheory.mmInfPoissonPMF (2 * V) (a 0 + a 1) *
          scaledLevelPMF κ' D V (a 0 + a 1) a := by
      rw [scaledApproxPi_def, tkApproxPi_def, hpi_sum_eq, hpois_eq D hDp, scaledLevelPMF_def]
    have happrox_fun : tkApproxPi (scaledKappa κ' V) (scaledLam (d := 2) D V) D =
        scaledApproxPi κ' D V := by ext x; rw [scaledApproxPi_def]
    rw [scaledBalanceResidual_def, tkBalanceResidual_def, happrox_fun, ← hpi_eq,
      mul_div_cancel₀ _ hpos]
  have hpois_isO :
      (fun _ : ℝ ↦ ProbabilityTheory.mmInfPoissonPMF (2 * V) (a 0 + a 1)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ)) :=
    tendsto_const_nhds.isBigO_one ℝ
  by_cases hrays : (a 0 = 1 → a 1 ≤ 1) ∧ (a 1 = 1 → a 0 ≤ 1)
  · have hB : (fun D ↦ scaledBalanceResidual κ' D V a) =O[𝓝[>] 0] (fun D ↦ D) :=
      scaledBalanceResidual_isBigO_off_rays hV hκ' hrays.1 hrays.2
    have hpmf_bd : (fun D ↦ scaledLevelPMF κ' D V (a 0 + a 1) a) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with D hD
      have hDp : 0 < D := Set.mem_Ioi.mp hD
      have hκs : ∀ i : Fin 2, 0 < scaledKappa κ' V i := fun i ↦ div_pos (hκ' i) hV
      have hlam : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V i := fun _ ↦ mul_pos hDp hV
      have hnn : 0 ≤ scaledLevelPMF κ' D V (a 0 + a 1) a := by
        rw [scaledLevelPMF_def]
        exact tkLevelPMF_nonneg hDp hκs hlam _ a
      have hle1 : scaledLevelPMF κ' D V (a 0 + a 1) a ≤ 1 := by
        have hmem : a ∈ Finset.piAntidiag Finset.univ (a 0 + a 1) :=
          Finset.mem_piAntidiag.mpr ⟨hpi_sum_eq, fun _ _ ↦ Finset.mem_univ _⟩
        have hsingle : tkLevelPMF (scaledKappa κ' V) (scaledLam (d := 2) D V) D (a 0 + a 1) a ≤
            ∑ b ∈ Finset.piAntidiag Finset.univ (a 0 + a 1),
              tkLevelPMF (scaledKappa κ' V) (scaledLam (d := 2) D V) D (a 0 + a 1) b :=
          Finset.single_le_sum (fun b _ ↦ tkLevelPMF_nonneg hDp hκs hlam _ b) hmem
        rw [sum_piAntidiag_tkLevelPMF (by decide) hDp hκs hlam (a 0 + a 1)] at hsingle
        rwa [scaledLevelPMF_def]
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg zero_le_one]
      simpa using hle1
    have hprod := ((hpois_isO.mul hpmf_bd).mul hB)
    simp only [one_mul] at hprod
    exact hprod.congr' (hmul_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  · have hpmf_D : (fun D ↦ scaledLevelPMF κ' D V (a 0 + a 1) a) =O[𝓝[>] 0] (fun D ↦ D) := by
      have hcases : (a 0 = 1 ∧ 2 ≤ a 1) ∨ (2 ≤ a 0 ∧ a 1 = 1) := by
        by_contra hnot
        apply hrays
        constructor <;> intro h <;> omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact scaledLevelPMF_two_interior_isBigO hV hκ' (by omega) (by omega)
      · exact scaledLevelPMF_two_interior_isBigO hV hκ' (by omega) (by omega)
    have hB_one : (fun D ↦ scaledBalanceResidual κ' D V a) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      have hcases : (a 0 = 1 ∧ 2 ≤ a 1) ∨ (2 ≤ a 0 ∧ a 1 = 1) := by
        by_contra hnot
        apply hrays
        constructor <;> intro h <;> omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have ha_eq : a = ![1, a 1] := by ext k; fin_cases k <;> simp [h0]
        rw [ha_eq]
        exact (scaledBalanceResidual_ray_snd_tendsto hV hκ' h1).isBigO_one ℝ
      · have ha_eq : a = ![a 0, 1] := by ext k; fin_cases k <;> simp [h1]
        rw [ha_eq]
        exact (scaledBalanceResidual_ray_fst_tendsto hV hκ' h0).isBigO_one ℝ
    have hprod := ((hpois_isO.mul hpmf_D).mul hB_one)
    simp only [one_mul, mul_one] at hprod
    exact hprod.congr' (hmul_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl

end SmallInflowAsymptotics

/-! ### 4. Concrete Scaling and Ray Witnesses -/

section Witnesses

/-- Concrete asymmetric witness comparing `scaledBalanceResidual` and `printedBVResidual` at
$\kappa' = (1, 2), D = 1, V = 2, a = (1, 0)$: `scaledBalanceResidual` equals `-4 / 7`, whereas
`printedBVResidual` equals `15 / 14` (distinct from both `+B*_V` and `-B*_V`). -/
theorem scaledBalanceResidual_asymmetric_witness :
    let κ' : Fin 2 → ℝ := ![1, 2]
    scaledBalanceResidual κ' 1 2 ![1, 0] = -4 / 7 ∧
      printedBVResidual κ' 1 2 ![1, 0] = 15 / 14 ∧
      printedBVResidual κ' 1 2 ![1, 0] ≠ scaledBalanceResidual κ' 1 2 ![1, 0] ∧
      printedBVResidual κ' 1 2 ![1, 0] ≠ -scaledBalanceResidual κ' 1 2 ![1, 0] := by
  intro κ'
  have hD : (0 : ℝ) < 1 := one_pos
  have hV : (0 : ℝ) < 2 := by norm_num
  have hκ' : ∀ i : Fin 2, 0 < κ' i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [κ'], by norm_num [κ']⟩
  have hα0 : scaledAlpha κ' 1 2 0 = 1 := by
    rw [scaledAlpha_apply]; norm_num [κ']
  have hα1 : scaledAlpha κ' 1 2 1 = 1 / 2 := by
    rw [scaledAlpha_apply]; norm_num [κ']
  have hz : κ' 0 / κ' 1 = 1 / 2 := by norm_num [κ']
  have hF0 : hypergeoF (scaledAlpha κ' 1 2 0) (scaledAlpha κ' 1 2 1) (κ' 0 / κ' 1) 0 = 1 :=
    hypergeoF_zero _ _ _
  have hF1 : hypergeoF (scaledAlpha κ' 1 2 0) (scaledAlpha κ' 1 2 1) (κ' 0 / κ' 1) 1 = 2 :=
    scaledHypergeoF_one hD hV hκ'
  have hF2 : hypergeoF (scaledAlpha κ' 1 2 0) (scaledAlpha κ' 1 2 1) (κ' 0 / κ' 1) 2 = 7 / 3 := by
    have hpoch2 : ∀ x : ℝ, (ascPochhammer ℝ 2).eval x = x * (x + 1) := fun x ↦ by
      rw [ascPochhammer_succ_right]; simp
    rw [hα0, hα1, hz, hypergeoF_eq_sum_choose, sum_range_succ, sum_range_succ, sum_range_one]
    simp [hpoch2]
    norm_num
  have hres : scaledBalanceResidual κ' 1 2 ![1, 0] = -4 / 7 := by
    rw [scaledBalanceResidual_eq_hypergeoF hD hV hκ' ![1, 0]]
    dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.reduceSub,
      one_ne_zero, ↓reduceIte, Nat.cast_one]
    rw [hF0, hF1, hF2, hα0, hα1, hz]
    norm_num [κ']
  have hpr : printedBVResidual κ' 1 2 ![1, 0] = 15 / 14 := by
    have ha0 : (![1, 0] : Fin 2 → ℕ) 0 = 0 → scaledAlpha κ' 1 2 0 ≠ 1 := fun h ↦ by simp at h
    have ha1 : (![1, 0] : Fin 2 → ℕ) 1 = 0 → scaledAlpha κ' 1 2 1 ≠ 1 := fun _ ↦ by
      rw [hα1]; norm_num
    rw [printedBVResidual_eq_neg_add hD hV hκ' (by decide) ha0 ha1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_zero, Nat.sub_self]
    rw [hres, hF0, hF1, hα0, hα1, hz]
    norm_num [κ']
  exact ⟨hres, hpr, by rw [hres, hpr]; norm_num, by rw [hres, hpr]; norm_num⟩

/-- Concrete counterexample on the boundary-adjacent rays ($\kappa' = (1, 2), V = 1$): as
$D \to 0^+$, $\mathcal{B}^*_V(2, 1) \to 4 / 3 \neq 0$ and $\mathcal{B}^*_V(1, 2) \to -2 / 3 \neq 0$,
neither is $O(D)$, while $\mathcal{A}^* \tilde{\Pi}_V$ is $O(D)$ on both rays. -/
theorem scaledBalanceResidual_ray_witness :
    let κ' : Fin 2 → ℝ := ![1, 2]
    Tendsto (fun D ↦ scaledBalanceResidual κ' D 1 ![2, 1]) (𝓝[>] 0) (𝓝 (4 / 3)) ∧
      Tendsto (fun D ↦ scaledBalanceResidual κ' D 1 ![1, 2]) (𝓝[>] 0) (𝓝 (-2 / 3)) ∧
      ¬ (fun D ↦ scaledBalanceResidual κ' D 1 ![2, 1]) =O[𝓝[>] 0] (fun D ↦ D) ∧
      ¬ (fun D ↦ scaledBalanceResidual κ' D 1 ![1, 2]) =O[𝓝[>] 0] (fun D ↦ D) ∧
      (fun D ↦ tkAdjoint (scaledKappa κ' 1) (scaledLam (d := 2) D 1) D
          (scaledApproxPi κ' D 1) ![2, 1]) =O[𝓝[>] 0] (fun D ↦ D) := by
  intro κ'
  have hV : (0 : ℝ) < 1 := one_pos
  have hκ' : ∀ i : Fin 2, 0 < κ' i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [κ'], by norm_num [κ']⟩
  have hκ_ne : κ' 0 ≠ κ' 1 := by norm_num [κ']
  have h1 := scaledBalanceResidual_ray_fst_tendsto hV hκ' (k := 2) (by decide)
  have h2 := scaledBalanceResidual_ray_snd_tendsto hV hκ' (k := 2) (by decide)
  norm_num [κ'] at h1 h2
  have h2' : Tendsto (fun D ↦ scaledBalanceResidual κ' D 1 ![1, 2]) (𝓝[>] 0) (𝓝 (-2 / 3)) := by
    simpa [neg_div] using h2
  exact ⟨h1, h2', scaledBalanceResidual_ray_fst_not_isBigO hV hκ' hκ_ne (by decide),
    scaledBalanceResidual_ray_snd_not_isBigO hV hκ' hκ_ne (by decide),
    tkAdjoint_scaledApproxPi_isBigO hV hκ' ![2, 1]⟩

end Witnesses

end Papers.arxiv_2311_17979

end

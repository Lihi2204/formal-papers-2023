module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.ScaledDelta

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Infinite-Volume Local Thermodynamic Bethe Ansatz and Bounded Uniqueness

This module formalizes `Theorem \ref{theoTBA2}` and the infinite-volume bounds of
`Theorem \ref{thsummaryTBA}` (`arXiv:2312.14855v1`) under standard Lean axioms (the Section 5.3 /
Theorem 2.3 source-statement discrepancy counterexamples live in `TBACounterexamples.lean`):

1. Existence of `localTBAPseudoEnergy` solving the local TBA equation `\eqref{pseudoenergydeflocal}`
   for a.e. $x \in \mathbb{R}$ and all $\theta \in \mathbb{R}$, uniform-in-$\theta$ convergence
   of $\Delta_L(x, \theta)$ and $e^{-\varepsilon_L(Lx, \theta)}$ (`tendsto_scaledDelta_uniform_ae`
   and `tendsto_exp_neg_finiteVolPseudoEnergy_uniform_ae`), Dominated Convergence $f_L \to f$,
   sharp repaired bounds $-(F / (2\pi)) (1 - A)^{-1} \le f \le -F / (2\pi) \le 0$, and strict
   bound $e^{-\varepsilon(x, \theta)} \varphi_{\mathrm{tot}} < 2\pi$ (`theoTBA2_local`).
2. Bounded uniqueness of solutions to `\eqref{pseudoenergydeflocal}` under any uniform bound
   $e^{-\varepsilon(x, \theta)} \varphi_{\mathrm{tot}} \le c < 2\pi$
   (`localTBAPseudoEnergy_unique_of_bound` and `localTBAPseudoEnergy_unique_ae`).

## Main declarations

- `tendsto_scaledDelta_uniform_ae`, `tendsto_exp_neg_finiteVolPseudoEnergy_uniform_ae`
- `theoTBA2_local`, `localTBAPseudoEnergy_unique_of_bound`, `localTBAPseudoEnergy_unique_ae`

## Source correspondence

- `main.tex`, Section 2.4 (`Theorem \ref{thsummaryTBA}`,
  `\eqref{eq:boundsolutionsummary}`), Section 5.3 (`Theorem \ref{theoTBA2}`,
  `\eqref{eq:uniformcontinuity}`–`\eqref{eq:proofTBA}`, lines 1308–1492).

## Formalization notes

- `Theorem \ref{thsummaryTBA}`, `\eqref{eq:boundsolutionsummary}` (`arXiv:2312.14855v1`,
  line 467): states $-F/(2\pi) \cdot A/(1 - A) \le f \le 0$ instead of $-F/(2\pi) (1 - A)^{-1}
  \le f \le -F/(2\pi) \le 0$.
- `Theorem \ref{thsummaryTBA}` (line 459) and `Theorem \ref{theoTBA2}` (line 1320): state
  unqualified uniqueness of the solution to `\eqref{pseudoenergydeflocal}` (their proof proves
  uniqueness only among uniformly bounded solutions); see `TBACounterexamples.lean`.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

/-! ### 1. Existence, Convergence, and Repaired Bounds (`Theorem \ref{theoTBA2}`) -/

private lemma scaledDelta_seq_cauchy_of_ae (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {u : ℝ} (huIco : u ∈ Ico (0 : ℝ) 1)
    (hu_D : ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u)
    (hΔ_bdd : ∀ {L : ℝ}, 0 < L → ∀ x θ : ℝ, -u ≤ scaledDelta P β L x θ ∧ scaledDelta P β L x θ ≤ 0)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀)
    {x : ℝ} (hxS : ∀ᵐ θ' : ℝ, (x, θ') ∉ S) (θ : ℝ) :
    ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y) := by
  have h1u : 0 < 1 - u := sub_pos.mpr huIco.2
  have hinf := scaledDelta_sub_scaledDeltaInf_tendsto P hβ hφ hsup hA hS hR_lim hR
  refine cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε₁ hε₁ ↦ ?_
  obtain ⟨L₀, _, he⟩ := hinf ((1 - u) * ε₁ / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt L₀
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm1 : L₀ ≤ (m : ℝ) + 1 := hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hm)
  have hn1 : L₀ ≤ (n : ℝ) + 1 := hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  have hle := scaledDelta_cauchy_le_of_bounds P hβ hφ hsup huIco hu_D hΔ_bdd
    (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (he hxS hm1) (he hxS hn1) θ
  rw [Real.dist_eq]
  calc |scaledDelta P β ((m : ℝ) + 1) x θ - scaledDelta P β ((n : ℝ) + 1) x θ|
    _ ≤ (1 - u)⁻¹ * ((1 - u) * ε₁ / 4 + (1 - u) * ε₁ / 4) := hle
    _ = ε₁ / 2 := by field_simp [h1u.ne']; ring
    _ < ε₁ := half_lt_self hε₁

private lemma scaledDelta_uniform_of_ae (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {u : ℝ} (huIco : u ∈ Ico (0 : ℝ) 1)
    (hu_D : ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u)
    (hΔ_bdd : ∀ {L : ℝ}, 0 < L → ∀ x θ : ℝ, -u ≤ scaledDelta P β L x θ ∧ scaledDelta P β L x θ ≤ 0)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    ∀ ε₀ > 0, ∃ L₀ > 0, ∀ {x : ℝ}, (∀ᵐ θ' : ℝ, (x, θ') ∉ S) → ∀ {L : ℝ}, L₀ ≤ L → ∀ θ : ℝ,
      |scaledDelta P β L x θ - scaledDeltaLimit P β x θ| ≤ ε₀ := by
  have h1u : 0 < 1 - u := sub_pos.mpr huIco.2
  have hinf := scaledDelta_sub_scaledDeltaInf_tendsto P hβ hφ hsup hA hS hR_lim hR
  intro ε₀ hε₀
  obtain ⟨L₀, hL₀, he⟩ := hinf ((1 - u) * ε₀ / 2) (by positivity)
  refine ⟨L₀, hL₀, fun {x} hxS {L} hL θ ↦ ?_⟩
  have hex := scaledDelta_seq_cauchy_of_ae P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR_lim hR hxS θ
  have hseq_tend : Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop
      (𝓝 (scaledDeltaLimit P β x θ)) := by
    rw [scaledDeltaLimit_eq_limUnder hex]
    exact tendsto_nhds_limUnder hex
  obtain ⟨N, hN⟩ := exists_nat_gt L₀
  have hN_ge : L₀ ≤ (N : ℝ) + 1 := hN.le.trans (by linarith)
  have hpos_L : 0 < L := hL₀.trans_le hL
  have h1 : ∀ n : ℕ, N ≤ n → |scaledDelta P β L x θ - scaledDelta P β ((n : ℝ) + 1) x θ| ≤ ε₀ :=
    fun n hn ↦ by
      have hn_ge : L₀ ≤ (n : ℝ) + 1 := hN_ge.trans (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hle := scaledDelta_cauchy_le_of_bounds P hβ hφ hsup huIco hu_D hΔ_bdd hpos_L
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) (he hxS hL) (he hxS hn_ge) θ
      calc |scaledDelta P β L x θ - scaledDelta P β ((n : ℝ) + 1) x θ|
        _ ≤ (1 - u)⁻¹ * ((1 - u) * ε₀ / 2 + (1 - u) * ε₀ / 2) := hle
        _ = ε₀ := by field_simp [h1u.ne']; ring
  exact le_of_tendsto (continuous_const.sub continuous_id |>.abs.tendsto _ |>.comp hseq_tend)
    (eventually_atTop.mpr ⟨N, h1⟩)

/-- Uniform convergence in $(x, \theta)$ of the scaled finite-volume deviation
$\lim_{L \to \infty} \Delta_L(x, \theta) = \Delta_*(x, \theta)$ for $x$ outside a null set
(`main.tex`, lines 1462–1467, 1474, and 1491). -/
theorem tendsto_scaledDelta_uniform_ae (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ ε₀ > 0, ∃ L₀ > 0, ∀ x ∉ N, ∀ {L : ℝ}, L₀ ≤ L → ∀ θ : ℝ,
      |scaledDelta P β L x θ - scaledDeltaLimit P β x θ| ≤ ε₀ := by
  obtain ⟨u, huIco, hu_D, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  have hae_x : ∀ᵐ x : ℝ, ∀ᵐ θ' : ℝ, (x, θ') ∉ S :=
    Measure.ae_ae_of_ae_prod (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      compl_mem_ae_iff.mpr hS)
  refine ⟨{x : ℝ | ¬ ∀ᵐ θ' : ℝ, (x, θ') ∉ S}, ae_iff.mp hae_x, fun ε₀ hε₀ ↦ ?_⟩
  obtain ⟨L₀, hL₀, hΔ⟩ :=
    scaledDelta_uniform_of_ae P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR_lim hR ε₀ hε₀
  exact ⟨L₀, hL₀, fun x hxN {L} hL θ ↦ hΔ (not_not.mp hxN) hL θ⟩

/-- Uniform convergence in $(x, \theta)$ of the rescaled Boltzmann density
$\lim_{L \to \infty} e^{-\varepsilon_L(L x, \theta)} = e^{-\varepsilon(x, \theta)}$ for $x$
outside a null set (`main.tex`, lines 1474 and 1491). -/
theorem tendsto_exp_neg_finiteVolPseudoEnergy_uniform_ae (P : BethePotential)
    {β : ℝ × ℝ → EReal} (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q))
    (hφ : Integrable (scatteringShift P)) (hsup : boltzmannSup β < ⊤)
    (hA : tbaCoupling P β < 1) {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ}
    (hR_lim : Tendsto R (𝓝 0) (𝓝 0)) (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ ε₀ > 0, ∃ L₀ > 0, ∀ x ∉ N, ∀ {L : ℝ}, L₀ ≤ L → ∀ θ : ℝ,
      |(EReal.exp (-finiteVolPseudoEnergy P β L (L * x, θ))).toReal -
        (EReal.exp (-localTBAPseudoEnergy P β (x, θ))).toReal| ≤ ε₀ := by
  obtain ⟨u, huIco, hu_D, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  have hae_x : ∀ᵐ x : ℝ, ∀ᵐ θ' : ℝ, (x, θ') ∉ S :=
    Measure.ae_ae_of_ae_prod (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      compl_mem_ae_iff.mpr hS)
  refine ⟨{x : ℝ | ¬ ∀ᵐ θ' : ℝ, (x, θ') ∉ S}, ae_iff.mp hae_x, fun ε₀ hε₀ ↦ ?_⟩
  let C : ℝ := ((boltzmannSup β).toReal + 1) * Real.exp u
  have hC_pos : 0 < C := by positivity
  obtain ⟨L₀, hL₀, hΔ_unif⟩ :=
    scaledDelta_uniform_of_ae P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR_lim hR (ε₀ / C)
      (div_pos hε₀ hC_pos)
  refine ⟨L₀, hL₀, fun x hxN {L} hL θ ↦ ?_⟩
  have hxS : ∀ᵐ θ' : ℝ, (x, θ') ∉ S := not_not.mp hxN
  have hpos_L : 0 < L := hL₀.trans_le hL
  rw [exp_neg_finiteVolPseudoEnergy,
    exp_neg_finiteVolPseudoEnergy_scaled P hβ hφ hsup hA hpos_L x θ,
    exp_neg_localTBAPseudoEnergy_toReal hsup x θ, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  have hlim_ge : -u ≤ scaledDeltaLimit P β x θ := by
    classical
    have hex := scaledDelta_seq_cauchy_of_ae P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR_lim hR hxS θ
    rw [scaledDeltaLimit_eq_limUnder hex]
    exact ge_of_tendsto (tendsto_nhds_limUnder hex)
      (Eventually.of_forall fun n ↦ (hΔ_bdd (by positivity) x θ).1)
  have hexp_le : |Real.exp (-scaledDelta P β L x θ) - Real.exp (-scaledDeltaLimit P β x θ)| ≤
      Real.exp u * |scaledDelta P β L x θ - scaledDeltaLimit P β x θ| := by
    have h1 := abs_exp_sub_exp_le (a := -scaledDelta P β L x θ)
      (b := -scaledDeltaLimit P β x θ) (M := u)
      (by linarith [(hΔ_bdd hpos_L x θ).1]) (by linarith)
    rwa [show |-scaledDelta P β L x θ - -scaledDeltaLimit P β x θ| =
      |scaledDelta P β L x θ - scaledDeltaLimit P β x θ| by
        rw [← abs_neg]; congr 1; ring] at h1
  calc (EReal.exp (-β (x, θ))).toReal *
        |Real.exp (-scaledDelta P β L x θ) - Real.exp (-scaledDeltaLimit P β x θ)|
    _ ≤ (boltzmannSup β).toReal *
          (Real.exp u * |scaledDelta P β L x θ - scaledDeltaLimit P β x θ|) :=
        mul_le_mul (boltzmannWeight_toReal_le_sup hsup (x, θ)) hexp_le (abs_nonneg _)
          ENNReal.toReal_nonneg
    _ = ((boltzmannSup β).toReal * Real.exp u) *
          |scaledDelta P β L x θ - scaledDeltaLimit P β x θ| := by ring
    _ ≤ C * (ε₀ / C) := by
        refine mul_le_mul ?_ (hΔ_unif hxS hL θ) (abs_nonneg _) hC_pos.le
        dsimp only [C]
        nlinarith [Real.exp_pos u]
    _ = ε₀ := mul_div_cancel₀ ε₀ hC_pos.ne'

/-- Infinite-volume local TBA theorem (`Theorem \ref{theoTBA2}` / `Theorem \ref{thsummaryTBA}`),
generalized to all $0 \le A < 1$ via the Lambert-$W_0$ fixed point and equipped with the sharp
repaired free-energy lower bound $-(F/(2\pi))(1 - A)^{-1} \le f \le -F/(2\pi) \le 0$. -/
theorem theoTBA2_local (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
    let ε := localTBAPseudoEnergy P β
    let f := ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)
    Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)) ∧
      Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
      (∀ᵐ p : ℝ × ℝ, Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - p.2) * mbFreeEnergy (ε (p.1, θ')))) ∧
      (∀ᵐ x : ℝ, ∀ θ : ℝ,
        Integrable (fun θ' : ℝ ↦
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ'))) ∧
        ε (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')) : ℝ) : EReal)) ∧
      (∀ x θ : ℝ, (EReal.exp (-ε (x, θ))).toReal * totalScatteringShift P < 2 * Real.pi ∧
        (EReal.exp (-ε (x, θ))).toReal ≤ (boltzmannSup β).toReal * (1 - tbaCoupling P β)⁻¹) ∧
      -(boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) ≤ f ∧
      f ≤ -(boltzmannLIntegral β).toReal / (2 * Real.pi) ∧ f ≤ 0 := by
  classical
  intro Z ε f
  obtain ⟨u, huIco, hu_D, hu_inv, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  have hae_x : ∀ᵐ x : ℝ, ∀ᵐ θ' : ℝ, (x, θ') ∉ S :=
    Measure.ae_ae_of_ae_prod (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      compl_mem_ae_iff.mpr hS)
  have hconv_x : ∀ {x : ℝ}, (∀ᵐ θ' : ℝ, (x, θ') ∉ S) → ∀ θ : ℝ,
      Tendsto (fun L : ℝ ↦ scaledDelta P β L x θ) atTop (𝓝 (scaledDeltaLimit P β x θ)) := by
    intro x hxS θ
    rw [Metric.tendsto_atTop]
    intro ε₁ hε₁
    obtain ⟨L₀, _, hle⟩ :=
      scaledDelta_uniform_of_ae P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR_lim hR (ε₁ / 2)
        (half_pos hε₁)
    refine ⟨L₀, fun L hL ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hle hxS hL θ).trans_lt (half_lt_self hε₁)
  have hlim_bounds : ∀ x θ : ℝ,
      -u ≤ scaledDeltaLimit P β x θ ∧ scaledDeltaLimit P β x θ ≤ 0 := fun x θ ↦ by
    by_cases h : ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y)
    · have ht := tendsto_nhds_limUnder h
      rw [scaledDeltaLimit_eq_limUnder h]
      exact ⟨ge_of_tendsto ht (Eventually.of_forall fun n ↦ (hΔ_bdd (by positivity) x θ).1),
        le_of_tendsto ht (Eventually.of_forall fun n ↦ (hΔ_bdd (by positivity) x θ).2)⟩
    · rw [scaledDeltaLimit_eq_zero_of_not_exists h]; exact ⟨neg_nonpos.mpr huIco.1, le_rfl⟩
  have hae_p : ∀ᵐ p : ℝ × ℝ, ∀ᵐ θ' : ℝ, (p.1, θ') ∉ S := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact Measure.quasiMeasurePreserving_fst.ae hae_x
  have hae_lim_p : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) p.1 p.2) atTop
      (𝓝 (scaledDeltaLimit P β p.1 p.2)) := by
    filter_upwards [hae_p] with p hp
    exact (hconv_x hp p.2).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hae_meas_Δ : AEMeasurable (fun p : ℝ × ℝ ↦ scaledDeltaLimit P β p.1 p.2) volume :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ (measurable_scaledDelta P hβ ((n : ℝ) + 1)).aemeasurable) hae_lim_p
  have hf_eq_fn : (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)) = fun p : ℝ × ℝ ↦
      -(2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp (-scaledDeltaLimit P β p.1 p.2)) :=
    funext fun p ↦ by
      dsimp only [ε]
      rw [mbFreeEnergy_def, show p = (p.1, p.2) from rfl,
        exp_neg_localTBAPseudoEnergy_toReal hsup p.1 p.2]; ring
  have hint_bound : Integrable (fun p : ℝ × ℝ ↦
      (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β p)).toReal) :=
    (integrable_boltzmann_toReal hβ hF).const_mul _
  have hint_f : Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)) := by
    rw [hf_eq_fn]
    have hae_f : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ -(2 * Real.pi)⁻¹ *
        ((EReal.exp (-β p)).toReal * Real.exp (-scaledDeltaLimit P β p.1 p.2))) volume :=
      (aemeasurable_const.mul ((ENNReal.measurable_toReal.comp hβ).aemeasurable.mul
        (Real.continuous_exp.measurable.comp_aemeasurable hae_meas_Δ.neg))).aestronglyMeasurable
    refine hint_bound.mono' hae_f (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.exp_pos _).le]
    have hmul : (EReal.exp (-β p)).toReal * Real.exp (-scaledDeltaLimit P β p.1 p.2) ≤
        (EReal.exp (-β p)).toReal * Real.exp u :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hlim_bounds p.1 p.2).1]))
        ENNReal.toReal_nonneg
    calc (2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp (-scaledDeltaLimit P β p.1 p.2))
      _ ≤ (2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp u) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β p)).toReal := by ring
  have htend_f : Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) := by
    let g (L : ℝ) (p : ℝ × ℝ) : ℝ :=
      (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L (L * p.1, p.2))
    have hg_eq : ∀ {L : ℝ}, 0 < L → ∀ p : ℝ × ℝ, g L p = -(2 * Real.pi)⁻¹ *
        ((EReal.exp (-β p)).toReal * Real.exp (-scaledDelta P β L p.1 p.2)) := fun hL p ↦ by
      dsimp only [g]
      rw [mbFreeEnergy_finiteVolPseudoEnergy,
        exp_neg_finiteVolPseudoEnergy_scaled P hβ hφ hsup hA hL p.1 p.2]; ring
    have hg_meas : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable (g L) volume := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [funext (hg_eq hL)]
      exact (measurable_const.mul ((ENNReal.measurable_toReal.comp hβ).mul
        (Real.continuous_exp.measurable.comp
          (measurable_scaledDelta P hβ L).neg))).aestronglyMeasurable
    have hg_bd : ∀ᶠ L : ℝ in atTop, ∀ᵐ p : ℝ × ℝ,
        ‖g L p‖ ≤ (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β p)).toReal := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      refine Eventually.of_forall fun p ↦ ?_
      rw [hg_eq hL p, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
        abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.exp_pos _).le]
      have hmul : (EReal.exp (-β p)).toReal * Real.exp (-scaledDelta P β L p.1 p.2) ≤
          (EReal.exp (-β p)).toReal * Real.exp u :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL p.1 p.2).1]))
          ENNReal.toReal_nonneg
      calc (2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp (-scaledDelta P β L p.1 p.2))
        _ ≤ (2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp u) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β p)).toReal := by ring
    have hg_lim : ∀ᵐ p : ℝ × ℝ,
        Tendsto (fun L : ℝ ↦ g L p) atTop (𝓝 ((2 * Real.pi)⁻¹ * mbFreeEnergy (ε p))) := by
      filter_upwards [hae_p] with p hp
      have htΔ := hconv_x hp p.2
      have htexp : Tendsto (fun L : ℝ ↦ -(2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal *
          Real.exp (-scaledDelta P β L p.1 p.2))) atTop
          (𝓝 ((2 * Real.pi)⁻¹ * mbFreeEnergy (ε p))) := by
        rw [congrFun hf_eq_fn p]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
          ((Real.continuous_exp.tendsto _).comp htΔ.neg))
      refine htexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact (hg_eq hL p).symm
    have hfL_eq : ∀ᶠ L : ℝ in atTop, finiteVolFreeEnergy Z L = ∫ p : ℝ × ℝ, g L p := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [(finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL).2.2.1]
      have hint_L := integrable_mbFreeEnergy_finiteVolPseudoEnergy P hβ hφ hF hsup hA hL
      have hint_g : Integrable (g L) := by
        rw [funext (hg_eq hL)]
        refine hint_bound.mono' ((measurable_const.mul ((ENNReal.measurable_toReal.comp hβ).mul
          (Real.continuous_exp.measurable.comp
            (measurable_scaledDelta P hβ L).neg))).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
          abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.exp_pos _).le]
        have hmul : (EReal.exp (-β p)).toReal * Real.exp (-scaledDelta P β L p.1 p.2) ≤
            (EReal.exp (-β p)).toReal * Real.exp u :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL p.1 p.2).1]))
            ENNReal.toReal_nonneg
        calc (2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp (-scaledDelta P β L p.1 p.2))
          _ ≤ (2 * Real.pi)⁻¹ * ((EReal.exp (-β p)).toReal * Real.exp u) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β p)).toReal := by ring
      have h1 : (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L p)) =
          ∫ θ : ℝ, ∫ x' : ℝ, (2 * Real.pi)⁻¹ *
            mbFreeEnergy (finiteVolPseudoEnergy P β L (x', θ)) := by
        rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
        exact MeasureTheory.integral_prod_symm _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_L)
      have h2 : ∀ θ : ℝ, (∫ x' : ℝ, (2 * Real.pi)⁻¹ *
          mbFreeEnergy (finiteVolPseudoEnergy P β L (x', θ))) =
          L * ∫ x : ℝ, g L (x, θ) := fun θ ↦ by
        have hcomp := MeasureTheory.Measure.integral_comp_mul_left
          (fun x' : ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (finiteVolPseudoEnergy P β L (x', θ))) L
        rw [abs_inv, abs_of_pos hL, smul_eq_mul] at hcomp
        have hmul := congrArg (L * ·) hcomp
        rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
        exact hmul.symm
      rw [h1]; simp_rw [h2]; rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact (MeasureTheory.integral_prod_symm (g L)
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_g)).symm
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp u * (EReal.exp (-β p)).toReal)
      hg_meas hg_bd hint_bound hg_lim
    exact hdom.congr' (hfL_eq.mono fun _ h ↦ h.symm)
  have hslice_x : ∀ {x : ℝ}, (∀ᵐ θ' : ℝ, (x, θ') ∉ S) → ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
        mbFreeEnergy (ε (x, θ'))) ∧
      ε (x, θ) = β (x, θ) + ((∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
        mbFreeEnergy (ε (x, θ')) : ℝ) : EReal) := fun {x} hxS θ ↦ by
    have hmβ_x : Measurable fun θ' : ℝ ↦ (EReal.exp (-β (x, θ'))).toReal :=
      ENNReal.measurable_toReal.comp (hβ.comp (measurable_const.prodMk measurable_id))
    have hmΔ_x : Measurable fun θ' : ℝ ↦ scaledDeltaLimit P β x θ' :=
      measurable_of_tendsto_metrizable
        (fun n ↦ (measurable_scaledDelta P hβ ((n : ℝ) + 1)).comp
          (measurable_const.prodMk measurable_id))
        (tendsto_pi_nhds.mpr fun θ' ↦ (hconv_x hxS θ').comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hφ_sub : Integrable (fun θ' : ℝ ↦ scatteringShift P (θ' - θ)) := hφ.comp_sub_right θ
    let bd : ℝ → ℝ := fun θ' ↦ (2 * Real.pi)⁻¹ * ((boltzmannSup β).toReal * Real.exp u) *
      scatteringShift P (θ' - θ)
    have hbd_int : Integrable bd := hφ_sub.const_mul _
    have hint_slice : Integrable (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
        mbFreeEnergy (ε (x, θ'))) := by
      have heq_f : (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
          mbFreeEnergy (ε (x, θ'))) = fun θ' : ℝ ↦ -(2 * Real.pi)⁻¹ *
          (scatteringShift P (θ' - θ) * ((EReal.exp (-β (x, θ'))).toReal *
            Real.exp (-scaledDeltaLimit P β x θ'))) := funext fun θ' ↦ by
        dsimp only [ε]
        rw [mbFreeEnergy_def, exp_neg_localTBAPseudoEnergy_toReal hsup x θ']; ring
      have hm_f : AEStronglyMeasurable (fun θ' : ℝ ↦ -(2 * Real.pi)⁻¹ *
          (scatteringShift P (θ' - θ) * ((EReal.exp (-β (x, θ'))).toReal *
            Real.exp (-scaledDeltaLimit P β x θ')))) volume :=
        (measurable_const.mul (((contDiff_scatteringShift P).continuous.comp
          (continuous_id.sub continuous_const)).measurable.mul
          (hmβ_x.mul (Real.continuous_exp.measurable.comp hmΔ_x.neg)))).aestronglyMeasurable
      rw [heq_f]
      refine hbd_int.mono' hm_f (Eventually.of_forall fun θ' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
        abs_of_nonneg (scatteringShift_nonneg P _),
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
      have h1 : (EReal.exp (-β (x, θ'))).toReal * Real.exp (-scaledDeltaLimit P β x θ') ≤
          (boltzmannSup β).toReal * Real.exp u :=
        mul_le_mul (boltzmannWeight_toReal_le_sup hsup _)
          (Real.exp_le_exp.mpr (by linarith [(hlim_bounds x θ').1])) (Real.exp_pos _).le
          ENNReal.toReal_nonneg
      calc (2 * Real.pi)⁻¹ * (scatteringShift P (θ' - θ) * _)
        _ ≤ (2 * Real.pi)⁻¹ * (scatteringShift P (θ' - θ) * ((boltzmannSup β).toReal *
            Real.exp u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (scatteringShift_nonneg P _)) (by positivity)
        _ = bd θ' := by dsimp only [bd]; ring
    have hinf_lim : Tendsto (fun n : ℕ ↦ scaledDeltaInf P β ((n : ℝ) + 1) x θ) atTop
        (𝓝 (∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
          mbFreeEnergy (ε (x, θ')))) := by
      let G (n : ℕ) (θ' : ℝ) : ℝ := -(2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') *
        (EReal.exp (-β (x, θ'))).toReal * Real.exp (-scaledDelta P β ((n : ℝ) + 1) x θ'))
      have hG_meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (G n) volume :=
        Eventually.of_forall fun n ↦
          (measurable_const.mul ((((contDiff_scatteringShift P).continuous.comp
            (continuous_const.sub continuous_id)).measurable.mul hmβ_x).mul
            (Real.continuous_exp.measurable.comp ((measurable_scaledDelta P hβ ((n : ℝ) + 1)).comp
              (measurable_const.prodMk measurable_id)).neg))).aestronglyMeasurable
      have hG_bd : ∀ᶠ n : ℕ in atTop, ∀ᵐ θ' : ℝ, ‖G n θ'‖ ≤ bd θ' :=
        Eventually.of_forall fun n ↦ Eventually.of_forall fun θ' ↦ by
          dsimp only [G, bd]
          rw [Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), abs_mul, abs_mul,
            abs_of_nonneg (scatteringShift_nonneg P _), abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg (Real.exp_pos _).le,
            show scatteringShift P (θ - θ') = scatteringShift P (θ' - θ) by
              rw [← scatteringShift_neg P (θ' - θ), neg_sub]]
          have h1 : (EReal.exp (-β (x, θ'))).toReal *
              Real.exp (-scaledDelta P β ((n : ℝ) + 1) x θ') ≤
              (boltzmannSup β).toReal * Real.exp u :=
            mul_le_mul (boltzmannWeight_toReal_le_sup hsup _)
              (Real.exp_le_exp.mpr
                (by linarith [(hΔ_bdd (L := (n : ℝ) + 1) (by positivity) x θ').1]))
              (Real.exp_pos _).le ENNReal.toReal_nonneg
          calc (2 * Real.pi)⁻¹ * (scatteringShift P (θ' - θ) * (EReal.exp (-β (x, θ'))).toReal *
              Real.exp (-scaledDelta P β ((n : ℝ) + 1) x θ'))
            _ = (2 * Real.pi)⁻¹ * (scatteringShift P (θ' - θ) *
                  ((EReal.exp (-β (x, θ'))).toReal *
                    Real.exp (-scaledDelta P β ((n : ℝ) + 1) x θ'))) := by ring
            _ ≤ (2 * Real.pi)⁻¹ * (scatteringShift P (θ' - θ) *
                  ((boltzmannSup β).toReal * Real.exp u)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h1 (scatteringShift_nonneg P _)) (by positivity)
            _ = (2 * Real.pi)⁻¹ * ((boltzmannSup β).toReal * Real.exp u) *
                  scatteringShift P (θ' - θ) := by ring
      have hG_lim : ∀ᵐ θ' : ℝ, Tendsto (fun n : ℕ ↦ G n θ') atTop
          (𝓝 ((2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')))) :=
        Eventually.of_forall fun θ' ↦ by
          have ht := (hconv_x hxS θ').comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          have hlim_eq : (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')) =
              -(2 * Real.pi)⁻¹ * (scatteringShift P (θ - θ') * (EReal.exp (-β (x, θ'))).toReal *
                Real.exp (-scaledDeltaLimit P β x θ')) := by
            dsimp only [ε]
            rw [mbFreeEnergy_def, exp_neg_localTBAPseudoEnergy_toReal hsup x θ',
              show scatteringShift P (θ - θ') = scatteringShift P (θ' - θ) by
                rw [← scatteringShift_neg P (θ' - θ), neg_sub]]
            ring
          rw [hlim_eq]
          exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul tendsto_const_nhds).mul
            ((Real.continuous_exp.tendsto _).comp ht.neg))
      have hdom_G := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        bd hG_meas hG_bd hbd_int hG_lim
      refine hdom_G.congr fun n ↦ ?_
      rw [scaledDeltaInf_def, ← integral_const_mul]
    have hinf_lim2 : Tendsto (fun n : ℕ ↦ scaledDeltaInf P β ((n : ℝ) + 1) x θ) atTop
        (𝓝 (scaledDeltaLimit P β x θ)) := by
      have hseq := (hconv_x hxS θ).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hdiff_zero : Tendsto (fun n : ℕ ↦ scaledDeltaInf P β ((n : ℝ) + 1) x θ -
          scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε₁ hε₁
        obtain ⟨L₀, _, he⟩ :=
          scaledDelta_sub_scaledDeltaInf_tendsto P hβ hφ hsup hA hS hR_lim hR (ε₁ / 2)
            (half_pos hε₁)
        obtain ⟨N, hN⟩ := exists_nat_gt L₀
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_sub_comm]
        exact (he hxS (hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn)) θ).trans_lt
          (half_lt_self hε₁)
      simpa only [add_zero] using
        ((hseq.add hdiff_zero).congr
          (f₂ := fun n : ℕ ↦ scaledDeltaInf P β ((n : ℝ) + 1) x θ) fun n ↦ by
            simp only [Function.comp_apply]; ring)
    have hΔ_eq : scaledDeltaLimit P β x θ = ∫ θ' : ℝ, (2 * Real.pi)⁻¹ *
        scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')) :=
      tendsto_nhds_unique hinf_lim2 hinf_lim
    refine ⟨hint_slice, ?_⟩
    dsimp only [ε]
    rw [localTBAPseudoEnergy_def, hΔ_eq]
  have hae_slice : ∀ᵐ p : ℝ × ℝ, Integrable (fun θ' : ℝ ↦
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - p.2) * mbFreeEnergy (ε (p.1, θ'))) := by
    filter_upwards [hae_p] with p hp
    exact (hslice_x hp p.2).1
  have hae_tba : ∀ᵐ x : ℝ, ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ'))) ∧
      ε (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')) : ℝ) : EReal) := by
    filter_upwards [hae_x] with x hxS
    exact fun θ ↦ hslice_x hxS θ
  have hpt_bounds : ∀ x θ : ℝ,
      (EReal.exp (-ε (x, θ))).toReal * totalScatteringShift P < 2 * Real.pi ∧
      (EReal.exp (-ε (x, θ))).toReal ≤ (boltzmannSup β).toReal * (1 - tbaCoupling P β)⁻¹ := by
    intro x θ
    dsimp only [ε]
    rw [exp_neg_localTBAPseudoEnergy_toReal hsup x θ]
    have hle_exp : (EReal.exp (-β (x, θ))).toReal * Real.exp (-scaledDeltaLimit P β x θ) ≤
        (boltzmannSup β).toReal * Real.exp u :=
      mul_le_mul (boltzmannWeight_toReal_le_sup hsup (x, θ))
        (Real.exp_le_exp.mpr (by linarith [(hlim_bounds x θ).1]))
        (Real.exp_pos _).le ENNReal.toReal_nonneg
    refine ⟨?_, hle_exp.trans (mul_le_mul_of_nonneg_left hu_inv ENNReal.toReal_nonneg)⟩
    have hmul := mul_le_mul_of_nonneg_right hle_exp (totalScatteringShift_nonneg P)
    have heq_u : ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P =
        (2 * Real.pi) * u := by
      have := congrArg (fun t ↦ (2 * Real.pi) * t) hu_D
      field_simp [Real.pi_pos.ne'] at this ⊢
      linarith
    rw [heq_u] at hmul
    exact hmul.trans_lt (by nlinarith [Real.pi_pos, huIco.2])
  have hf_lower : -(boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) ≤ f := by
    have hge : ∀ᶠ L : ℝ in atTop,
        -(boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) ≤
          finiteVolFreeEnergy Z L := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hbd := (finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL).2.2.2.2.2
      rw [neg_div]
      linarith [neg_le_of_abs_le hbd]
    exact ge_of_tendsto htend_f hge
  have hf_upper : f ≤ -(boltzmannLIntegral β).toReal / (2 * Real.pi) := by
    have hle : ∀ᶠ L : ℝ in atTop,
        finiteVolFreeEnergy Z L ≤ -(boltzmannLIntegral β).toReal / (2 * Real.pi) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact (finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL).2.2.2.1
    exact le_of_tendsto htend_f hle
  have hf_nonpos : f ≤ 0 := by
    have hle : ∀ᶠ L : ℝ in atTop, finiteVolFreeEnergy Z L ≤ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact (finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL).2.2.2.2.1
    exact le_of_tendsto htend_f hle
  exact ⟨hint_f, htend_f, hae_slice, hae_tba, hpt_bounds, hf_lower, hf_upper, hf_nonpos⟩

/-! ### 2. Bounded Uniqueness for the Local TBA Integral Equation -/

private lemma localTBAPseudoEnergy_unique_slice (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hφ : Integrable (scatteringShift P)) (hsup : boltzmannSup β < ⊤) {x : ℝ}
    {ε₁ ε₂ : ℝ → EReal} {c : ℝ} (hc : c < 2 * Real.pi)
    (hInt₁ : ∀ θ : ℝ, Integrable (fun θ' : ℝ ↦
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ θ')))
    (hInt₂ : ∀ θ : ℝ, Integrable (fun θ' : ℝ ↦
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ θ')))
    (hEq₁ : ∀ θ : ℝ, ε₁ θ = β (x, θ) + ((∫ θ' : ℝ,
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ θ') : ℝ) : EReal))
    (hEq₂ : ∀ θ : ℝ, ε₂ θ = β (x, θ) + ((∫ θ' : ℝ,
      (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ θ') : ℝ) : EReal))
    (hB₁ : ∀ θ : ℝ, (EReal.exp (-ε₁ θ)).toReal * totalScatteringShift P ≤ c)
    (hB₂ : ∀ θ : ℝ, (EReal.exp (-ε₂ θ)).toReal * totalScatteringShift P ≤ c) :
    ∀ θ : ℝ, ε₁ θ = ε₂ θ := by
  let I₁ (θ : ℝ) : ℝ :=
    ∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ θ')
  let I₂ (θ : ℝ) : ℝ :=
    ∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ θ')
  rcases eq_or_lt_of_le (totalScatteringShift_nonneg P) with htot0 | htot_pos
  · have hφ0 : scatteringShift P = 0 := by
      have hae : scatteringShift P =ᵐ[volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun θ ↦ scatteringShift_nonneg P θ) hφ).mp
          (by simpa [totalScatteringShift_apply] using htot0.symm)
      exact (Continuous.ae_eq_iff_eq volume (contDiff_scatteringShift P).continuous
        continuous_const).mp hae
    intro θ
    rw [hEq₁ θ, hEq₂ θ]
    simp [hφ0]
  · have hc_nn : 0 ≤ c := by
      have h0 := hB₁ 0
      have : 0 ≤ (EReal.exp (-ε₁ 0)).toReal * totalScatteringShift P :=
        mul_nonneg ENNReal.toReal_nonneg htot_pos.le
      linarith
    let M : ℝ := c / totalScatteringShift P
    have hM_nn : 0 ≤ M := div_nonneg hc_nn htot_pos.le
    have hdiff_exp : ∀ θ' : ℝ, |(EReal.exp (-ε₁ θ')).toReal - (EReal.exp (-ε₂ θ')).toReal| ≤
        M * |I₁ θ' - I₂ θ'| := fun θ' ↦ by
      cases hv : β (x, θ') using EReal.rec with
      | bot => exact (beta_ne_bot hsup (x, θ') hv).elim
      | top =>
        have h1 : ε₁ θ' = ⊤ := by rw [hEq₁ θ', hv]; simp
        have h2 : ε₂ θ' = ⊤ := by rw [hEq₂ θ', hv]; simp
        simpa [h1, h2] using mul_nonneg hM_nn (abs_nonneg _)
      | coe r =>
        have h1 : ε₁ θ' = ((r + I₁ θ' : ℝ) : EReal) := by
          rw [hEq₁ θ', hv, EReal.coe_add]
        have h2 : ε₂ θ' = ((r + I₂ θ' : ℝ) : EReal) := by
          rw [hEq₂ θ', hv, EReal.coe_add]
        have he₁ : (EReal.exp (-ε₁ θ')).toReal = Real.exp (-(r + I₁ θ')) := by
          rw [h1, ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        have he₂ : (EReal.exp (-ε₂ θ')).toReal = Real.exp (-(r + I₂ θ')) := by
          rw [h2, ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        have hM_pos : 0 < M := by
          have hb := (le_div_iff₀ htot_pos).mpr (hB₁ θ')
          have hexp_pos : 0 < (EReal.exp (-ε₁ θ')).toReal := by
            rw [he₁]; exact Real.exp_pos _
          exact hexp_pos.trans_le hb
        have ha_le : -(r + I₁ θ') ≤ Real.log M :=
          (Real.le_log_iff_exp_le hM_pos).mpr (by
            rw [← he₁]; exact (le_div_iff₀ htot_pos).mpr (hB₁ θ'))
        have hb_le : -(r + I₂ θ') ≤ Real.log M :=
          (Real.le_log_iff_exp_le hM_pos).mpr (by
            rw [← he₂]; exact (le_div_iff₀ htot_pos).mpr (hB₂ θ'))
        have hex := abs_exp_sub_exp_le ha_le hb_le
        rw [Real.exp_log hM_pos, ← he₁, ← he₂,
          show |-(r + I₁ θ') - -(r + I₂ θ')| = |I₁ θ' - I₂ θ'| by
            rw [← abs_neg]; congr 1; ring] at hex
        exact hex
    have hI_le : ∀ {ε : ℝ → EReal} (hInt : ∀ θ, Integrable (fun θ' ↦
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε θ')))
        (hB : ∀ θ, (EReal.exp (-ε θ)).toReal * totalScatteringShift P ≤ c) (θ : ℝ),
        |∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε θ')| ≤
          c / (2 * Real.pi) := fun {ε} hInt hB θ ↦ by
      have hbd : Integrable (fun θ' : ℝ ↦ (2 * Real.pi)⁻¹ * M * scatteringShift P (θ' - θ)) :=
        (hφ.comp_sub_right θ).const_mul _
      have hmono := (abs_integral_le_integral_abs).trans <|
        integral_mono (hInt θ).norm hbd fun θ' ↦ by
          dsimp only
          rw [mbFreeEnergy_def, mul_neg, abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
            abs_of_nonneg (scatteringShift_nonneg P _),
            abs_of_nonneg ENNReal.toReal_nonneg]
          have h1 : (EReal.exp (-ε θ')).toReal ≤ M := (le_div_iff₀ htot_pos).mpr (hB θ')
          calc (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * (EReal.exp (-ε θ')).toReal
            _ ≤ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * M :=
                mul_le_mul_of_nonneg_left h1
                  (mul_nonneg (by positivity) (scatteringShift_nonneg P _))
            _ = (2 * Real.pi)⁻¹ * M * scatteringShift P (θ' - θ) := by ring
      rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (scatteringShift P) θ,
        ← totalScatteringShift_apply] at hmono
      calc _ ≤ (2 * Real.pi)⁻¹ * M * totalScatteringShift P := hmono
        _ = c / (2 * Real.pi) := by
            dsimp only [M]; field_simp [Real.pi_pos.ne', htot_pos.ne']
    let D : ℝ := ⨆ θ' : ℝ, |I₁ θ' - I₂ θ'|
    have hD_bdd : BddAbove (range fun θ' : ℝ ↦ |I₁ θ' - I₂ θ'|) :=
      ⟨2 * (c / (2 * Real.pi)), by
        rintro _ ⟨θ', rfl⟩
        have h1 := abs_le.mp (hI_le hInt₁ hB₁ θ')
        have h2 := abs_le.mp (hI_le hInt₂ hB₂ θ')
        rw [abs_le]; constructor <;> linarith⟩
    have hD_le : ∀ θ' : ℝ, |I₁ θ' - I₂ θ'| ≤ D := fun θ' ↦ le_ciSup hD_bdd θ'
    have hstep : ∀ θ : ℝ, |I₁ θ - I₂ θ| ≤ (c / (2 * Real.pi)) * D := fun θ ↦ by
      dsimp only [I₁, I₂]
      rw [← integral_sub (hInt₁ θ) (hInt₂ θ)]
      have hbd : Integrable (fun θ' : ℝ ↦
          (2 * Real.pi)⁻¹ * (M * D) * scatteringShift P (θ' - θ)) :=
        (hφ.comp_sub_right θ).const_mul _
      have hmono := (abs_integral_le_integral_abs).trans <|
        integral_mono ((hInt₁ θ).sub (hInt₂ θ)).norm hbd fun θ' ↦ by
          dsimp only [Pi.sub_apply]
          rw [mbFreeEnergy_def, mbFreeEnergy_def,
            show (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * -(EReal.exp (-ε₁ θ')).toReal -
                (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * -(EReal.exp (-ε₂ θ')).toReal =
              -((2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
                ((EReal.exp (-ε₁ θ')).toReal - (EReal.exp (-ε₂ θ')).toReal)) by ring,
            abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
            abs_of_nonneg (scatteringShift_nonneg P _)]
          have h1 := (hdiff_exp θ').trans (mul_le_mul_of_nonneg_left (hD_le θ') hM_nn)
          calc (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
                |(EReal.exp (-ε₁ θ')).toReal - (EReal.exp (-ε₂ θ')).toReal|
            _ ≤ (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * (M * D) :=
                mul_le_mul_of_nonneg_left h1
                  (mul_nonneg (by positivity) (scatteringShift_nonneg P _))
            _ = (2 * Real.pi)⁻¹ * (M * D) * scatteringShift P (θ' - θ) := by ring
      rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (scatteringShift P) θ,
        ← totalScatteringShift_apply] at hmono
      calc _ ≤ (2 * Real.pi)⁻¹ * (M * D) * totalScatteringShift P := hmono
        _ = (c / (2 * Real.pi)) * D := by
            dsimp only [M]; field_simp [Real.pi_pos.ne', htot_pos.ne']
    have hD_fin : D ≤ (c / (2 * Real.pi)) * D := ciSup_le hstep
    have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hD_le 0)
    have hcontr : c / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hc
    have hD0 : D = 0 := by nlinarith
    intro θ
    have hI_eq : I₁ θ = I₂ θ := by
      have h0 : |I₁ θ - I₂ θ| ≤ 0 := by simpa [hD0] using hD_le θ
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    rw [hEq₁ θ, hEq₂ θ, show (∫ θ' : ℝ, (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) *
      mbFreeEnergy (ε₁ θ')) = I₁ θ from rfl, hI_eq]

/-- Bounded uniqueness of solutions to the local TBA integral equation relative to
`localTBAPseudoEnergy`: any solution satisfying a uniform bound
$e^{-\varepsilon(x, \theta)} \varphi_{\mathrm{tot}} \le c < 2\pi$ agrees with
`localTBAPseudoEnergy P β` for a.e. $x \in \mathbb{R}$ and all $\theta \in \mathbb{R}$. -/
theorem localTBAPseudoEnergy_unique_of_bound (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀)
    {ε' : ℝ × ℝ → EReal}
    (hSol : ∀ᵐ x : ℝ, ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε' (x, θ'))) ∧
      ε' (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε' (x, θ')) : ℝ) : EReal))
    {c : ℝ} (hc : c < 2 * Real.pi)
    (hBnd : ∀ x θ : ℝ, (EReal.exp (-ε' (x, θ))).toReal * totalScatteringShift P ≤ c) :
    ∀ᵐ x : ℝ, ∀ θ : ℝ, ε' (x, θ) = localTBAPseudoEnergy P β (x, θ) := by
  have htba := theoTBA2_local P hβ hφ hF hsup hA hS hR_lim hR
  obtain ⟨u, huIco, hu_D, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  have hconv_bdd : ∀ x θ : ℝ,
      (EReal.exp (-localTBAPseudoEnergy P β (x, θ))).toReal * totalScatteringShift P ≤
        2 * Real.pi * u := fun x θ ↦ by
    classical
    have hlim_ge : -u ≤ scaledDeltaLimit P β x θ := by
      by_cases h : ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y)
      · rw [scaledDeltaLimit_eq_limUnder h]
        exact ge_of_tendsto (tendsto_nhds_limUnder h)
          (Eventually.of_forall fun n ↦ (hΔ_bdd (by positivity) x θ).1)
      · rw [scaledDeltaLimit_eq_zero_of_not_exists h]; exact neg_nonpos.mpr huIco.1
    rw [exp_neg_localTBAPseudoEnergy_toReal hsup x θ]
    have h1 : (EReal.exp (-β (x, θ))).toReal * Real.exp (-scaledDeltaLimit P β x θ) ≤
        (boltzmannSup β).toReal * Real.exp u :=
      mul_le_mul (boltzmannWeight_toReal_le_sup hsup _)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le ENNReal.toReal_nonneg
    calc ((EReal.exp (-β (x, θ))).toReal * Real.exp (-scaledDeltaLimit P β x θ)) *
          totalScatteringShift P
      _ ≤ ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P :=
          mul_le_mul_of_nonneg_right h1 (totalScatteringShift_nonneg P)
      _ = 2 * Real.pi * u := by
          have := congrArg (fun t ↦ (2 * Real.pi) * t) hu_D
          field_simp [Real.pi_pos.ne'] at this ⊢; linarith
  let c₀ : ℝ := max c (2 * Real.pi * u)
  have hc₀ : c₀ < 2 * Real.pi := max_lt hc (by nlinarith [Real.pi_pos, huIco.2])
  filter_upwards [hSol, htba.2.2.2.1] with x hS₁ hS₂ θ
  exact localTBAPseudoEnergy_unique_slice P hφ hsup hc₀
    (fun θ ↦ (hS₁ θ).1) (fun θ ↦ (hS₂ θ).1) (fun θ ↦ (hS₁ θ).2) (fun θ ↦ (hS₂ θ).2)
    (fun θ ↦ (hBnd x θ).trans (le_max_left _ _))
    (fun θ ↦ (hconv_bdd x θ).trans (le_max_right _ _)) θ

/-- Bounded uniqueness between any two uniformly bounded solutions of `\eqref{pseudoenergydeflocal}`
for a.e. $(x, \theta) \in \mathbb{R}^2$. -/
theorem localTBAPseudoEnergy_unique_ae (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hφ : Integrable (scatteringShift P)) (hsup : boltzmannSup β < ⊤)
    {ε₁ ε₂ : ℝ × ℝ → EReal} {c₁ c₂ : ℝ} (hc₁ : c₁ < 2 * Real.pi) (hc₂ : c₂ < 2 * Real.pi)
    (hSol₁ : ∀ᵐ x : ℝ, ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ (x, θ'))) ∧
      ε₁ (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₁ (x, θ')) : ℝ) : EReal))
    (hSol₂ : ∀ᵐ x : ℝ, ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ (x, θ'))) ∧
      ε₂ (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε₂ (x, θ')) : ℝ) : EReal))
    (hB₁ : ∀ x θ : ℝ, (EReal.exp (-ε₁ (x, θ))).toReal * totalScatteringShift P ≤ c₁)
    (hB₂ : ∀ x θ : ℝ, (EReal.exp (-ε₂ (x, θ))).toReal * totalScatteringShift P ≤ c₂) :
    ∀ᵐ p : ℝ × ℝ, ε₁ p = ε₂ p := by
  have hslice : ∀ᵐ x : ℝ, ∀ θ : ℝ, ε₁ (x, θ) = ε₂ (x, θ) := by
    filter_upwards [hSol₁, hSol₂] with x hS₁ hS₂ θ
    exact localTBAPseudoEnergy_unique_slice P hφ hsup (max_lt hc₁ hc₂)
      (fun θ ↦ (hS₁ θ).1) (fun θ ↦ (hS₂ θ).1) (fun θ ↦ (hS₁ θ).2) (fun θ ↦ (hS₂ θ).2)
      (fun θ ↦ (hB₁ x θ).trans (le_max_left _ _))
      (fun θ ↦ (hB₂ x θ).trans (le_max_right _ _)) θ
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hslice] with p hp
  exact hp p.2

end Papers.arxiv_2312_14855

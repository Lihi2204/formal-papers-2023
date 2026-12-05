module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15057.CentralLimitTheorem
public import Papers.arxiv_2306_15057.LargeDeviationsLLN
public import Papers.arxiv_2306_15057.ToralSpectrum

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Applications to Hyperbolic Toral Automorphisms and Vempala's Coupled Cat Map

Formalizes under standard Lean axioms Section 4 (`Applications`, lines 421–447) of Leonid A.
Bunimovich and Yaofeng Su, *Estimates of constants in the limit theorems for chaotic dynamical
systems*, `arXiv:2306.15057v1`:

1. Transfer of the quantitative Central Limit Theorem, Large Deviations Principle, and Strong Law of
   Large Numbers from symbolic equilibrium states on `ShiftSpace S` to any hyperbolic linear toral
   automorphism `torusAutomorphism g` on `UnitAddTorus (Fin (2 * d))` via a measurable
   measure-preserving semiconjugacy $\pi : \mathbb{A} \to \mathbb{T}^{2d}$.
2. Specialization to Vempala's coupled cat-map family $f_d = A_d B_d A_d \in \mathrm{SL}(2d,
   \mathbb{Z})$ ($d \ge 1$) with its exact spectral contraction rate $\theta_d = \lambda_d^{-1}$
   and unstable Jacobian log-determinant $C_{p,d} = \sum_{j=1}^d \ln \lambda_+(d, j)$, plus
   rigorous parameter verification and explicit bounds for $d = 3$.
3. Compiling counterexamples to source statement discrepancies in Sections 2–4 of
   `arXiv:2306.15057v1`.

## Main declarations

* `toralUnstableLogDet`, `toralPotentialNorm`, `toralTheta`, `toralAsymptoticVar`,
  `toralSllnBadEvent`, `toralSllnExceedanceCount`: toral unstable-determinant parameters and
  dynamical invariants on `UnitAddTorus (Fin (2 * d))`.
* `toral_clt_characteristic_error_le`, `toral_large_deviation_estimate_le`,
  `toral_lintegral_sllnExceedanceCount_le`, `toral_slln_almost_everywhere`: quantitative CLT,
  LDP, and SLLN transferred along a symbolic semiconjugacy to `UnitAddTorus (Fin (2 * d))`.
* `vempala_clt_characteristic_error_le`, `vempala_large_deviation_estimate_le`,
  `vempala_slln_almost_everywhere`: specialization to `vempalaToralAuto d` ($d \ge 1$).
* `vempala_d3_epsilon_mem_Ioo`, `vempala_d3_z0_mem_Ioo`:
  rigorous $d = 3$ parameter admissibility under the exact spectral parameters.
* `erratum_clt_small_t_absorption_false`, `erratum_largenumber_index_false`,
  `erratum_largenumber_zero_index_sum`, `erratum_vempala_d3_z0_exceeds_upper_bound`:
  compiling counterexamples documenting source statement discrepancies.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2306.15057v1`), Section 4
(`Applications`, lines 421–447), and verifies statement discrepancies for Theorems `\label{clt}`
(line 252), `\label{largenumber}` (lines 273–274), and Section 4 Example (lines 428–445).

## Formalization Notes

See `README.md#formalization-notes` and Part 3 of this module for formal counterexamples.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_15057

/-! ### Part 1: Symbolic transfer of limit theorems to hyperbolic toral automorphisms -/

section ToralTransfer

/-- Unstable Jacobian log-determinant $\sum_{i=1}^d \ln \lambda_i$ for unstable eigenvalues
`lam : Fin d → ℝ` (`template.tex`, line 424). -/
noncomputable def toralUnstableLogDet {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, Real.log (lam i)

/-- Explicit formula for `toralUnstableLogDet`. -/
lemma toralUnstableLogDet_def {d : ℕ} (lam : Fin d → ℝ) :
    toralUnstableLogDet lam = ∑ i : Fin d, Real.log (lam i) := rfl

/-- Clamped potential Lipschitz constant $\|\phi_p\| = \max\{1, \sum_{i=1}^d \ln \lambda_i\}$
(`template.tex`, line 424). -/
noncomputable def toralPotentialNorm {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  max 1 (toralUnstableLogDet lam)

/-- Explicit formula for `toralPotentialNorm`. -/
lemma toralPotentialNorm_def {d : ℕ} (lam : Fin d → ℝ) :
    toralPotentialNorm lam = max 1 (toralUnstableLogDet lam) := rfl

/-- `toralPotentialNorm` is always at least `1`. -/
lemma one_le_toralPotentialNorm {d : ℕ} (lam : Fin d → ℝ) : 1 ≤ toralPotentialNorm lam :=
  le_max_left 1 _

/-- Symbolic contraction rate $\theta = \lambda_d^{-1}$ from the smallest expanding eigenvalue
$\lambda_d > 1$ (`template.tex`, line 424). -/
noncomputable def toralTheta {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℝ) : ℝ :=
  (lam ⟨d - 1, by omega⟩)⁻¹

/-- Explicit formula for `toralTheta`. -/
lemma toralTheta_def {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℝ) :
    toralTheta hd lam = (lam ⟨d - 1, by omega⟩)⁻¹ := rfl

/-- When $\lambda_d > 1$, `toralTheta hd lam` lies in `(0, 1)`. -/
lemma toralTheta_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℝ}
    (hlam : 1 < lam ⟨d - 1, by omega⟩) : toralTheta hd lam ∈ Set.Ioo 0 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans hlam), inv_lt_one_of_one_lt₀ hlam⟩

/-- Green–Kubo asymptotic variance $\Sigma_{\mathbb{T}}^2(\psi, g) = \int \psi^2 \, d\mathrm{vol} +
2 \sum_{i \ge 1} \int \psi(z)\,\psi(f^i z)\,d\mathrm{vol}$ for an observable $\psi$ on the
$2d$-torus under `torusAutomorphism g`. -/
noncomputable def toralAsymptoticVar {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ)
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) : ℝ :=
  (∫ z, ψ z ^ 2 ∂volume) +
    2 * ∑' i : ℕ, ∫ z, ψ z * ψ ((⇑(torusAutomorphism g))^[i + 1] z) ∂volume

/-- Explicit formula for `toralAsymptoticVar`. -/
lemma toralAsymptoticVar_def {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ)
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) :
    toralAsymptoticVar g ψ = (∫ z, ψ z ^ 2 ∂volume) +
      2 * ∑' i : ℕ, ∫ z, ψ z * ψ ((⇑(torusAutomorphism g))^[i + 1] z) ∂volume := rfl

/-- Toral bad event at time $n \ge 1$ where
$\left|\sum_{j < n} \psi(f^j z)\right| \ge n^{1/2 + \delta}$. -/
def toralSllnBadEvent {d : ℕ} (g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ)
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) (δ : ℝ) (n : ℕ) :
    Set (UnitAddTorus (Fin (2 * d))) :=
  {z | 1 ≤ n ∧ (n : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤
    |∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)|}

/-- Toral exceedance count $N_{z,\delta}^{\mathbb{T}} =
\sum_{N \ge 0} \mathbf{1}_{\bigcup_{n \ge N} E_n^{\mathbb{T}}}(z)$ on
`UnitAddTorus (Fin (2 * d))`. -/
noncomputable def toralSllnExceedanceCount {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ)
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) (δ : ℝ)
    (z : UnitAddTorus (Fin (2 * d))) : ENNReal :=
  ∑' N : ℕ, (⋃ n ≥ N, toralSllnBadEvent g ψ δ n).indicator 1 z

/-- Explicit formula for `toralSllnExceedanceCount`. -/
lemma toralSllnExceedanceCount_def {d : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ)
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) (δ : ℝ)
    (z : UnitAddTorus (Fin (2 * d))) :
    toralSllnExceedanceCount g ψ δ z =
      ∑' N : ℕ, (⋃ n ≥ N, toralSllnBadEvent g ψ δ n).indicator 1 z := rfl

private lemma semiconj_iterate {S : Type*} {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hconj : ∀ x, π (leftShift x) = torusAutomorphism g (π x)) (n : ℕ) (x : ShiftSpace S) :
    π (leftShift^[n] x) = (⇑(torusAutomorphism g))^[n] (π x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hconj]

private lemma preimage_toralSllnBadEvent {S : Type*} {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hconj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) (δ : ℝ) (n : ℕ) :
    π ⁻¹' toralSllnBadEvent g ψ δ n = sllnBadEvent (fun x ↦ ψ (π x)) δ n := by
  ext x
  rw [sllnBadEvent_def]
  simp only [Set.mem_preimage, toralSllnBadEvent, Set.mem_ofPred_eq,
    semiconj_iterate hconj]

private lemma comp_toralSllnExceedanceCount {S : Type*} {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hconj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (ψ : UnitAddTorus (Fin (2 * d)) → ℝ) (δ : ℝ) (x : ShiftSpace S) :
    toralSllnExceedanceCount g ψ δ (π x) = sllnExceedanceCount (fun y ↦ ψ (π y)) δ x := by
  rw [toralSllnExceedanceCount_def, sllnExceedanceCount_def]
  refine tsum_congr fun N ↦ ?_
  have hpre : π ⁻¹' (⋃ n ≥ N, toralSllnBadEvent g ψ δ n) =
      ⋃ n ≥ N, sllnBadEvent (fun y ↦ ψ (π y)) δ n := by
    simp only [Set.preimage_iUnion, preimage_toralSllnBadEvent hconj]
  rw [← hpre, ← Set.indicator_comp_right (g := (1 : UnitAddTorus (Fin (2 * d)) → ENNReal))]
  rfl

/-- Along a measurable measure-preserving semiconjugacy $\pi : \mathbb{A} \to \mathbb{T}^{2d}$,
the toral asymptotic variance $\Sigma_{\mathbb{T}}^2(\psi, g)$ coincides with the symbolic
asymptotic variance `asymptoticVar (ψ ∘ π) μ`. -/
theorem toralAsymptoticVar_eq_asymptoticVar {S : Type*} {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {μ : Measure (ShiftSpace S)} {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (hπ_map : Measure.map π μ = volume) {ψ : UnitAddTorus (Fin (2 * d)) → ℝ}
    (hψ_cont : Continuous ψ) :
    toralAsymptoticVar g ψ = asymptoticVar (fun x ↦ ψ (π x)) μ := by
  have h0 : ∫ z, ψ z ^ 2 ∂volume = ∫ x, ψ (π x) ^ 2 ∂μ := by
    have hψ2_cont : Continuous fun z ↦ ψ z ^ 2 := hψ_cont.pow 2
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hψ2_cont.aestronglyMeasurable]
  have hi : ∀ i : ℕ, ∫ z, ψ z * ψ ((⇑(torusAutomorphism g))^[i + 1] z) ∂volume =
      ∫ x, ψ (π x) * ψ (π (leftShift^[i + 1] x)) ∂μ := fun i ↦ by
    have hcont_i : Continuous fun z : UnitAddTorus (Fin (2 * d)) ↦
        ψ z * ψ ((⇑(torusAutomorphism g))^[i + 1] z) :=
      hψ_cont.mul (hψ_cont.comp ((torusAutomorphism g).continuous.iterate (i + 1)))
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hcont_i.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [semiconj_iterate hπ_conj]
  rw [toralAsymptoticVar_def, asymptoticVar_def, h0]; simp only [hi]

/-- **Quantitative Toral Central Limit Theorem** (`template.tex`, lines 421–433 & 440):
for any hyperbolic toral automorphism `torusAutomorphism g` on `UnitAddTorus (Fin (2 * d))`
lifted along a measurable measure-preserving semiconjugacy $\pi : \mathbb{A} \to \mathbb{T}^{2d}$
and any continuous zero-mean observable $\psi : \mathbb{T}^{2d} \to \mathbb{R}$ whose lift
$\phi = \psi \circ \pi$ is $\theta$-Lipschitz with constant $C_\phi$, for all $|t| \ge 1$ and
$n \ge 1$,
$$\Big\|\int_{\mathbb{T}^{2d}} \exp\!\Big(i t \frac{\sum_{j < n} \psi(f^j z)}{\sqrt{n}}\Big)
  \, d\mathrm{vol}(z) - \exp\!\Big(-\frac{t^2 \Sigma_{\mathbb{T}}^2(\psi, g)}{2}\Big)\Big\|
  \le C_{t,n}.$$ -/
theorem toral_clt_characteristic_error_le {S : Type*} [Fintype S] {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {θ C_p C_ϕ ε z₀ : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith θ (fun x ↦ ψ (π x)) C_ϕ) (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    {t : ℝ} (ht : 1 ≤ |t|) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ z, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z) : ℝ) / Real.sqrt n)) ∂volume) -
      Complex.exp (-(t : ℂ) ^ 2 * (toralAsymptoticVar g ψ : ℂ) / 2)‖ ≤
      cltErrorBound θ C_p C_ϕ ε z₀ t n := by
  have hmean_shift : ∫ x, ψ (π x) ∂μ = 0 := by
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hψ_cont.aestronglyMeasurable] at hmean
    exact hmean
  have hF_cont : Continuous fun z : UnitAddTorus (Fin (2 * d)) ↦
      Complex.exp (Complex.I * (t : ℂ) *
        ((∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z) : ℝ) / Real.sqrt n)) := by
    refine Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp ?_).div_const _))
    exact continuous_finset_sum' _ _ fun j _ ↦
      hψ_cont.comp ((torusAutomorphism g).continuous.iterate j)
  have hint_eq :
      (∫ z, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z) : ℝ) / Real.sqrt n)) ∂volume) =
      ∫ x, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ j ∈ Finset.range n, ψ (π (leftShift^[j] x)) : ℝ) / Real.sqrt n)) ∂μ := by
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hF_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [semiconj_iterate hπ_conj]
  rw [hint_eq, toralAsymptoticVar_eq_asymptoticVar hπ_meas hπ_conj hπ_map hψ_cont]
  exact clt_characteristic_error_le hθ hnorm hϕ_p hμ hϕ hmean_shift hε hz₀ ht hn

/-- **Quantitative Toral Large Deviations Estimate** (`template.tex`, line 442):
under the same symbolic lift as `toral_clt_characteristic_error_le`, for any $u > 0$ and $n \ge 1$,
$$\mathrm{vol}_{\mathbb{R}}\Big\{z \in \mathbb{T}^{2d} :
  u \le \Big|\frac{\sum_{j < n} \psi(f^j z)}{n}\Big|\Big\}
  \le \mathrm{ldpErrorBound}(\theta, C_p, C_\phi, \varepsilon, z_0, u, n).$$ -/
theorem toral_large_deviation_estimate_le {S : Type*} [Fintype S] {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {θ C_p C_ϕ ε z₀ u : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith θ (fun x ↦ ψ (π x)) C_ϕ) (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (UnitAddTorus (Fin (2 * d)))).real
      {z | u ≤ |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)|} ≤
      ldpErrorBound θ C_p C_ϕ ε z₀ u n := by
  have hmean_shift : ∫ x, ψ (π x) ∂μ = 0 := by
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hψ_cont.aestronglyMeasurable] at hmean
    exact hmean
  let E : Set (UnitAddTorus (Fin (2 * d))) :=
    {z | u ≤ |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)|}
  have hE_meas : MeasurableSet E := by
    have hm : Measurable fun z : UnitAddTorus (Fin (2 * d)) ↦
        |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| :=
      ((Finset.measurable_fun_sum _ fun j _ ↦
        hψ_cont.measurable.comp ((torusAutomorphism g).continuous.measurable.iterate j)).div_const
        _).norm
    exact measurableSet_le measurable_const hm
  have hvol_eq : (volume : Measure (UnitAddTorus (Fin (2 * d)))).real E = μ.real (π ⁻¹' E) := by
    rw [← hπ_map, Measure.real_def, Measure.real_def, Measure.map_apply hπ_meas hE_meas]
  have hpre : π ⁻¹' E =
      {x : ShiftSpace S | u ≤ |(∑ j ∈ Finset.range n, ψ (π (leftShift^[j] x))) / (n : ℝ)|} := by
    ext x
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, semiconj_iterate hπ_conj]
  rw [hvol_eq, hpre]
  exact large_deviation_estimate_le hθ hnorm hϕ_p hμ hϕ hmean_shift hε hz₀ hu hn

/-- $L^1$ bound on the toral exceedance count `toralSllnExceedanceCount g ψ δ` with respect to
Haar `volume` (`template.tex`, line 445). -/
theorem toral_lintegral_sllnExceedanceCount_le {S : Type*} [Fintype S] {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {θ C_p C_ϕ ε z₀ δ : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith θ (fun x ↦ ψ (π x)) C_ϕ) (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∫⁻ z, toralSllnExceedanceCount g ψ δ z ∂volume ≤
      ENNReal.ofReal (4 * Real.exp (mixingScaleD θ C_p ε z₀ /
          (36 * C_ϕ * z₀ ^ (1 / 2 : ℝ))) *
        ∑' m : ℕ, (m : ℝ) * Real.exp (- ((m : ℝ) ^ (2 * δ) *
          mixingScaleD θ C_p ε z₀ ^ 2 / (72 * C_ϕ ^ 2)))) := by
  have hmean_shift : ∫ x, ψ (π x) ∂μ = 0 := by
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hψ_cont.aestronglyMeasurable] at hmean
    exact hmean
  have hmeas_bad : ∀ n : ℕ, MeasurableSet (toralSllnBadEvent g ψ δ n) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · have hset : toralSllnBadEvent g ψ δ n =
          {z : UnitAddTorus (Fin (2 * d)) | (n : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤
            |∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)|} := by
        ext z; simp [toralSllnBadEvent, hn]
      rw [hset]
      have hm : Measurable fun z : UnitAddTorus (Fin (2 * d)) ↦
          |∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)| :=
        (Finset.measurable_fun_sum _ fun j _ ↦
          hψ_cont.measurable.comp ((torusAutomorphism g).continuous.measurable.iterate j)).norm
      exact measurableSet_le measurable_const hm
    · have hemp : toralSllnBadEvent g ψ δ n = ∅ := by
        ext z; simp [toralSllnBadEvent, hn]
      rw [hemp]
      exact MeasurableSet.empty
  have hmeas_cnt : Measurable (toralSllnExceedanceCount g ψ δ) := by
    refine Measurable.tsum fun N ↦ Measurable.indicator measurable_const ?_
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hmeas_bad n
  rw [← hπ_map, lintegral_map hmeas_cnt hπ_meas]
  simp_rw [comp_toralSllnExceedanceCount hπ_conj]
  exact lintegral_sllnExceedanceCount_le hθ hnorm hϕ_p hμ hϕ hmean_shift hε hz₀ hδ

/-- **Quantitative Toral Strong Law of Large Numbers** (`template.tex`, lines 444–445):
for any $\delta \in (0, 1/2)$, for `volume`-almost every $z \in \mathbb{T}^{2d}$, the exceedance
count $N_{z,\delta}^{\mathbb{T}}$ is finite and for all $n \ge 1$ with
$n \ge N_{z,\delta}^{\mathbb{T}}$,
$$\Big|\frac{\sum_{j < n} \psi(f^j z)}{n}\Big| \le n^{-(1/2 - \delta)}.$$ -/
theorem toral_slln_almost_everywhere {S : Type*} [Fintype S] {d : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ}
    {θ C_p C_ϕ ε z₀ δ : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = torusAutomorphism g (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith θ (fun x ↦ ψ (π x)) C_ϕ) (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∀ᵐ z ∂volume, toralSllnExceedanceCount g ψ δ z < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → toralSllnExceedanceCount g ψ δ z ≤ (n : ENNReal) →
        |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| ≤
          (n : ℝ) ^ (-((1 / 2 : ℝ) - δ)) := by
  have hmean_shift : ∫ x, ψ (π x) ∂μ = 0 := by
    rw [← hπ_map, integral_map hπ_meas.aemeasurable hψ_cont.aestronglyMeasurable] at hmean
    exact hmean
  have hae := slln_almost_everywhere hθ hnorm hϕ_p hμ hϕ hmean_shift hε hz₀ hδ
  have hmeas_bad : ∀ n : ℕ, MeasurableSet (toralSllnBadEvent g ψ δ n) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · have hset : toralSllnBadEvent g ψ δ n =
          {z : UnitAddTorus (Fin (2 * d)) | (n : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤
            |∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)|} := by
        ext z; simp [toralSllnBadEvent, hn]
      rw [hset]
      have hm : Measurable fun z : UnitAddTorus (Fin (2 * d)) ↦
          |∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)| :=
        (Finset.measurable_fun_sum _ fun j _ ↦
          hψ_cont.measurable.comp ((torusAutomorphism g).continuous.measurable.iterate j)).norm
      exact measurableSet_le measurable_const hm
    · have hemp : toralSllnBadEvent g ψ δ n = ∅ := by
        ext z; simp [toralSllnBadEvent, hn]
      rw [hemp]
      exact MeasurableSet.empty
  have hmeas_cnt : Measurable (toralSllnExceedanceCount g ψ δ) := by
    refine Measurable.tsum fun N ↦ Measurable.indicator measurable_const ?_
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hmeas_bad n
  have hgood_meas : MeasurableSet
      {z : UnitAddTorus (Fin (2 * d)) | toralSllnExceedanceCount g ψ δ z < ⊤ ∧
        ∀ n : ℕ, 1 ≤ n → toralSllnExceedanceCount g ψ δ z ≤ (n : ENNReal) →
          |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| ≤
            (n : ℝ) ^ (-((1 / 2 : ℝ) - δ))} := by
    have h1 : MeasurableSet {z : UnitAddTorus (Fin (2 * d)) |
        toralSllnExceedanceCount g ψ δ z < ⊤} :=
      measurableSet_lt hmeas_cnt measurable_const
    have h2 : MeasurableSet (⋂ n : ℕ, ⋂ (_ : 1 ≤ n),
        ({z : UnitAddTorus (Fin (2 * d)) | (n : ENNReal) < toralSllnExceedanceCount g ψ δ z} ∪
          {z : UnitAddTorus (Fin (2 * d)) |
            |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| ≤
              (n : ℝ) ^ (-((1 / 2 : ℝ) - δ))})) := by
      refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
      refine (measurableSet_lt measurable_const hmeas_cnt).union ?_
      have hm : Measurable fun z : UnitAddTorus (Fin (2 * d)) ↦
          |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| :=
        ((Finset.measurable_fun_sum _ fun j _ ↦
          hψ_cont.measurable.comp ((torusAutomorphism g).continuous.measurable.iterate j)).div_const
          _).norm
      exact measurableSet_le hm measurable_const
    convert h1.inter h2 using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hfin, hall⟩
      refine ⟨hfin, fun n hn ↦ ?_⟩
      by_cases hle : toralSllnExceedanceCount g ψ δ z ≤ (n : ENNReal)
      · exact Or.inr (hall n hn hle)
      · exact Or.inl (not_le.mp hle)
    · rintro ⟨hfin, hall⟩
      refine ⟨hfin, fun n hn hle ↦ ?_⟩
      rcases hall n hn with hgt | hbd
      · exact absurd hle (not_le.mpr hgt)
      · exact hbd
  rw [ae_iff]
  change volume {z | toralSllnExceedanceCount g ψ δ z < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → toralSllnExceedanceCount g ψ δ z ≤ (n : ENNReal) →
        |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| ≤
          (n : ℝ) ^ (-((1 / 2 : ℝ) - δ))}ᶜ = 0
  rw [← hπ_map, Measure.map_apply hπ_meas hgood_meas.compl]
  have hsub : π ⁻¹' {z | toralSllnExceedanceCount g ψ δ z < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → toralSllnExceedanceCount g ψ δ z ≤ (n : ENNReal) →
        |(∑ j ∈ Finset.range n, ψ ((⇑(torusAutomorphism g))^[j] z)) / (n : ℝ)| ≤
          (n : ℝ) ^ (-((1 / 2 : ℝ) - δ))}ᶜ ⊆
      {x : ShiftSpace S | sllnExceedanceCount (fun y ↦ ψ (π y)) δ x < ⊤ ∧
        ∀ n : ℕ, 1 ≤ n → sllnExceedanceCount (fun y ↦ ψ (π y)) δ x ≤ (n : ENNReal) →
          |(∑ j ∈ Finset.range n, ψ (π (leftShift^[j] x))) / (n : ℝ)| ≤
            (n : ℝ) ^ (-((1 / 2 : ℝ) - δ))}ᶜ := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      comp_toralSllnExceedanceCount hπ_conj, semiconj_iterate hπ_conj] at hx ⊢
    exact hx
  exact measure_mono_null hsub hae

/-- Concrete joint non-vacuity witness for the toral semiconjugacy hypotheses on
`UnitAddTorus (Fin 0)` and `bernoulliEquilibriumBool`. -/
lemma unitAddTorusFin0_semiconj_bernoulli :
    let π : ShiftSpace Bool → UnitAddTorus (Fin 0) := fun _ ↦ 0
    Measurable π ∧
      (∀ x, π (leftShift x) = torusAutomorphism (1 : Matrix.SpecialLinearGroup (Fin (2 * 0)) ℤ)
        (π x)) ∧
      Measure.map π bernoulliEquilibriumBool = volume := by
  have : IsProbabilityMeasure bernoulliEquilibriumBool :=
    isEquilibriumState_bernoulliEquilibriumBool.1
  refine ⟨measurable_const, fun _ ↦ by simp, ?_⟩
  have hprob_map : IsProbabilityMeasure
      (Measure.map (fun _ : ShiftSpace Bool ↦ (0 : UnitAddTorus (Fin 0)))
        bernoulliEquilibriumBool) :=
    ⟨by rw [Measure.map_apply measurable_const MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  ext s
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨z, hz⟩
  · simp
  · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim z y ▸ hz
    rw [huniv, measure_univ, measure_univ]

end ToralTransfer

/-! ### Part 2: Vempala's coupled cat-map family $f_d = A_d B_d A_d$
(`template.tex`, lines 425–447) -/

section VempalaExample

/-- Specialization of the quantitative CLT to Vempala's coupled cat-map automorphism
`vempalaToralAuto d` ($d \ge 1$) using its exact spectral contraction rate
`vempalaTrueTheta d hd` and unstable log-determinant `vempalaUnstableLogDet d`. -/
theorem vempala_clt_characteristic_error_le {S : Type*} [Fintype S] {d : ℕ} (hd : 1 ≤ d)
    {C_ϕ ε z₀ : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith (vempalaTrueTheta d hd) ϕ_p (vempalaUnstableLogDet d))
    (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = vempalaToralAuto d (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith (vempalaTrueTheta d hd) (fun x ↦ ψ (π x)) C_ϕ)
    (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0
      (min (1 - mixingParamA (vempalaTrueTheta d hd) (vempalaUnstableLogDet d))
        (1 - vempalaTrueTheta d hd)))
    (hz₀ : z₀ ∈ Set.Ioo 1
      (mixingUpperBoundZ0 (vempalaTrueTheta d hd) (vempalaUnstableLogDet d) ε))
    {t : ℝ} (ht : 1 ≤ |t|) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ z, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ j ∈ Finset.range n, ψ ((⇑(vempalaToralAuto d))^[j] z) : ℝ) / Real.sqrt n)) ∂volume) -
      Complex.exp (-(t : ℂ) ^ 2 * (toralAsymptoticVar (vempalaSL d) ψ : ℂ) / 2)‖ ≤
      cltErrorBound (vempalaTrueTheta d hd) (vempalaUnstableLogDet d) C_ϕ ε z₀ t n := by
  rw [vempalaToralAuto_def] at hπ_conj ⊢
  exact toral_clt_characteristic_error_le (vempalaTrueTheta_mem_Ioo hd) hnorm hϕ_p hμ hπ_meas
    hπ_conj hπ_map hψ_cont hϕ hmean hε hz₀ ht hn

/-- Specialization of the quantitative LDP to Vempala's coupled cat-map automorphism
`vempalaToralAuto d` ($d \ge 1$). -/
theorem vempala_large_deviation_estimate_le {S : Type*} [Fintype S] {d : ℕ} (hd : 1 ≤ d)
    {C_ϕ ε z₀ u : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith (vempalaTrueTheta d hd) ϕ_p (vempalaUnstableLogDet d))
    (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = vempalaToralAuto d (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith (vempalaTrueTheta d hd) (fun x ↦ ψ (π x)) C_ϕ)
    (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0
      (min (1 - mixingParamA (vempalaTrueTheta d hd) (vempalaUnstableLogDet d))
        (1 - vempalaTrueTheta d hd)))
    (hz₀ : z₀ ∈ Set.Ioo 1
      (mixingUpperBoundZ0 (vempalaTrueTheta d hd) (vempalaUnstableLogDet d) ε))
    (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (UnitAddTorus (Fin (2 * d)))).real
      {z | u ≤ |(∑ j ∈ Finset.range n, ψ ((⇑(vempalaToralAuto d))^[j] z)) / (n : ℝ)|} ≤
      ldpErrorBound (vempalaTrueTheta d hd) (vempalaUnstableLogDet d) C_ϕ ε z₀ u n := by
  rw [vempalaToralAuto_def] at hπ_conj ⊢
  exact toral_large_deviation_estimate_le (vempalaTrueTheta_mem_Ioo hd) hnorm hϕ_p hμ hπ_meas
    hπ_conj hπ_map hψ_cont hϕ hmean hε hz₀ hu hn

/-- Specialization of the quantitative SLLN to Vempala's coupled cat-map automorphism
`vempalaToralAuto d` ($d \ge 1$). -/
theorem vempala_slln_almost_everywhere {S : Type*} [Fintype S] {d : ℕ} (hd : 1 ≤ d)
    {C_ϕ ε z₀ δ : ℝ} {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    {π : ShiftSpace S → UnitAddTorus (Fin (2 * d))}
    (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith (vempalaTrueTheta d hd) ϕ_p (vempalaUnstableLogDet d))
    (hμ : IsEquilibriumState ϕ_p μ)
    (hπ_meas : Measurable π) (hπ_conj : ∀ x, π (leftShift x) = vempalaToralAuto d (π x))
    (hπ_map : Measure.map π μ = volume)
    {ψ : UnitAddTorus (Fin (2 * d)) → ℝ} (hψ_cont : Continuous ψ)
    (hϕ : IsShiftLipschitzWith (vempalaTrueTheta d hd) (fun x ↦ ψ (π x)) C_ϕ)
    (hmean : ∫ z, ψ z ∂volume = 0)
    (hε : ε ∈ Set.Ioo 0
      (min (1 - mixingParamA (vempalaTrueTheta d hd) (vempalaUnstableLogDet d))
        (1 - vempalaTrueTheta d hd)))
    (hz₀ : z₀ ∈ Set.Ioo 1
      (mixingUpperBoundZ0 (vempalaTrueTheta d hd) (vempalaUnstableLogDet d) ε))
    (hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∀ᵐ z ∂volume, toralSllnExceedanceCount (vempalaSL d) ψ δ z < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → toralSllnExceedanceCount (vempalaSL d) ψ δ z ≤ (n : ENNReal) →
        |(∑ j ∈ Finset.range n, ψ ((⇑(vempalaToralAuto d))^[j] z)) / (n : ℝ)| ≤
          (n : ℝ) ^ (-((1 / 2 : ℝ) - δ)) := by
  rw [vempalaToralAuto_def] at hπ_conj ⊢
  exact toral_slln_almost_everywhere (vempalaTrueTheta_mem_Ioo hd) hnorm hϕ_p hμ hπ_meas
    hπ_conj hπ_map hψ_cont hϕ hmean hε hz₀ hδ

private lemma sqrt_two_bounds :
    (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_221_bounds :
    (14866 / 1000 : ℝ) < Real.sqrt 221 ∧ Real.sqrt 221 < 14867 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14866 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14867 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_77_bounds :
    (87749 / 10000 : ℝ) < Real.sqrt 77 ∧ Real.sqrt 77 < 87750 / 10000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 87749 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 87750 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2719 / 1000 := by
  have hb := Complex.exp_bound (x := (1 : ℂ)) (by simp) (n := 8) (by norm_num)
  have hre : (Complex.exp 1).re = Real.exp 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [show (∑ m ∈ Finset.range 8, (1 : ℂ) ^ m / m.factorial) = ((685 / 252 : ℝ) : ℂ) by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at hb
  have h1 := (Complex.abs_re_le_norm (Complex.exp 1 - ((685 / 252 : ℝ) : ℂ))).trans hb
  rw [Complex.sub_re, hre, Complex.ofReal_re] at h1; norm_num [Nat.factorial] at h1
  have habs := abs_le.mp h1
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private lemma vempalaUnstableLogDet_three_bounds :
    (6 : ℝ) < vempalaUnstableLogDet 3 ∧ vempalaUnstableLogDet 3 < 7 := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  obtain ⟨hs221_lo, hs221_hi⟩ := sqrt_221_bounds
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have hp_pos : 0 < (15 + Real.sqrt 221) / 2 := by linarith
  have hq_pos : 0 < 3 + 2 * Real.sqrt 2 := by linarith
  have hprod_eq : vempalaUnstableLogDet 3 =
      Real.log (((15 + Real.sqrt 221) / 2) * (3 + 2 * Real.sqrt 2) ^ 2) := by
    rw [vempalaUnstableLogDet_three, Real.log_mul hp_pos.ne' (pow_ne_zero 2 hq_pos.ne'),
      Real.log_pow]; push_cast; ring
  rw [hprod_eq]
  have hprod_lo : (506 : ℝ) < ((15 + Real.sqrt 221) / 2) * (3 + 2 * Real.sqrt 2) ^ 2 := by
    nlinarith
  have hprod_hi : ((15 + Real.sqrt 221) / 2) * (3 + 2 * Real.sqrt 2) ^ 2 < 509 := by
    nlinarith
  have he6_lt : Real.exp 6 < 506 := by
    rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have he7_gt : (509 : ℝ) < Real.exp 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (509 : ℝ) < (2718 / 1000) ^ 7).trans
      (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num))
  exact ⟨(Real.lt_log_iff_exp_lt (by linarith)).mpr (he6_lt.trans hprod_lo),
    (Real.log_lt_iff_lt_exp (by linarith)).mpr (hprod_hi.trans he7_gt)⟩

/-- Rigorous admissibility of $\varepsilon = 5 \times 10^{-5}$ for Vempala's coupled cat map at
$d = 3$ (`template.tex`, line 438) under the exact spectral parameters
`θ = vempalaTrueTheta 3` and `C_p = vempalaUnstableLogDet 3`. -/
theorem vempala_d3_epsilon_mem_Ioo :
    (5 / 100000 : ℝ) ∈ Set.Ioo 0
      (min (1 - mixingParamA (vempalaTrueTheta 3 (by decide)) (vempalaUnstableLogDet 3))
        (1 - vempalaTrueTheta 3 (by decide))) := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  obtain ⟨_, hCp_hi⟩ := vempalaUnstableLogDet_three_bounds
  obtain ⟨_, he_hi⟩ := exp_one_bounds
  have hθ_eq : vempalaTrueTheta 3 (by decide) = 3 - 2 * Real.sqrt 2 := vempalaTrueTheta_three
  have h1θ_lo : (8284 / 10000 : ℝ) < 1 - vempalaTrueTheta 3 (by decide) := by linarith
  have h1θ_pos : 0 < 1 - vempalaTrueTheta 3 (by decide) := by linarith
  have hratio_lt :
      vempalaUnstableLogDet 3 / (1 - vempalaTrueTheta 3 (by decide)) < 9 := by
    rw [div_lt_iff₀ h1θ_pos]; linarith
  have hexp_gt : Real.exp (-9) <
      Real.exp (-vempalaUnstableLogDet 3 / (1 - vempalaTrueTheta 3 (by decide))) := by
    rw [neg_div]
    exact Real.exp_lt_exp.mpr (by linarith)
  have he9_gt : (1 / 10000 : ℝ) < Real.exp (-9) := by
    rw [Real.exp_neg]
    have hpow9 : Real.exp 9 < (10000 : ℝ) := by
      rw [show (9 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    exact lt_inv_of_lt_inv₀ (Real.exp_pos _) (by norm_num; exact hpow9)
  have h1a : (1 / 10000 : ℝ) <
      1 - mixingParamA (vempalaTrueTheta 3 (by decide)) (vempalaUnstableLogDet 3) := by
    rw [mixingParamA_def, ← div_eq_mul_inv, sub_sub_cancel]; linarith
  refine ⟨by norm_num, lt_min (by linarith) (by linarith)⟩

/-- Rigorous admissibility of the repaired parameter $z_0 = 1 + 83 \times 10^{-12} =
1.000000000083$ for Vempala's coupled cat map at $d = 3$ (`template.tex`, line 438). -/
theorem vempala_d3_z0_mem_Ioo :
    (1 + 83 / 1000000000000 : ℝ) ∈ Set.Ioo 1
      (mixingUpperBoundZ0 (vempalaTrueTheta 3 (by decide)) (vempalaUnstableLogDet 3)
        (5 / 100000)) := by
  set θ := vempalaTrueTheta 3 (by decide)
  set Cp := vempalaUnstableLogDet 3
  set ε : ℝ := 5 / 100000
  set z₀ : ℝ := 1 + 83 / 1000000000000
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  obtain ⟨hCp_lo, hCp_hi⟩ := vempalaUnstableLogDet_three_bounds
  obtain ⟨he_lo, _⟩ := exp_one_bounds
  have hθ_eq : θ = 3 - 2 * Real.sqrt 2 := vempalaTrueTheta_three
  have hθ_lo : (1714 / 10000 : ℝ) < θ := by linarith
  have hθ_hi : θ < 1716 / 10000 := by linarith
  have h1θ_lo : (8284 / 10000 : ℝ) < 1 - θ := by linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have ha_mem := mixingParamA_mem_Ioo (θ := θ) (C_p := Cp) ⟨by linarith, by linarith⟩
    (one_le_vempalaUnstableLogDet (d := 3) (by decide))
  have hr_gt : (724 / 100 : ℝ) < Cp / (1 - θ) := by rw [lt_div_iff₀ h1θ_pos]; linarith
  have ha_gt : (999 / 1000 : ℝ) < mixingParamA θ Cp := by
    rw [mixingParamA_def, ← div_eq_mul_inv]
    have hexp_lt : Real.exp (-Cp / (1 - θ)) < Real.exp (-7) := by
      rw [neg_div]
      exact Real.exp_lt_exp.mpr (by linarith)
    have he7_inv : Real.exp (-7) < 1 / 1000 := by
      rw [Real.exp_neg, show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact inv_lt_of_inv_lt₀ (by norm_num)
        ((by norm_num : (1 / 1000 : ℝ)⁻¹ < (2718 / 1000) ^ 7).trans
          (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)))
    linarith
  have hU_gt : (1 / 300000 : ℝ) < mixingExponentU θ Cp ε := by
    rw [mixingExponentU_def]
    have h1ε_pos : 0 < 1 - ε := by dsimp [ε]; norm_num
    have hnum_le : Real.log (1 - ε) ≤ -ε := by
      linarith [Real.log_le_sub_one_of_pos h1ε_pos]
    have harg_gt : (7 / 1000000 : ℝ) < θ * ε * (1 - ε - θ) := by
      have : (8283 / 10000 : ℝ) < 1 - ε - θ := by dsimp [ε]; linarith
      nlinarith
    have h2Cp_lt : 2 * Cp < 14 := by linarith
    have hquot_gt : (5 / 10000000 : ℝ) < θ * ε * (1 - ε - θ) / (2 * Cp) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have he15_lt : Real.exp (-15) < 5 / 10000000 := by
      rw [Real.exp_neg, show (15 : ℝ) = (15 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact inv_lt_of_inv_lt₀ (by norm_num)
        ((by norm_num : (5 / 10000000 : ℝ)⁻¹ < (2718 / 1000) ^ 15).trans
          (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)))
    have hden_gt : (-15 : ℝ) < Real.log (θ * ε * (1 - ε - θ) / (2 * Cp)) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (he15_lt.trans hquot_gt)
    have hden_neg : Real.log (θ * ε * (1 - ε - θ) / (2 * Cp)) < 0 :=
      Real.log_neg (by positivity) (by rw [div_lt_one (by linarith)]; dsimp [ε]; nlinarith)
    rw [← Real.log_div (by dsimp [ε]; positivity) (by positivity), lt_div_iff_of_neg hden_neg]
    dsimp [ε] at hnum_le ⊢
    nlinarith
  have hlog_a_gt : (2499 / 100000000 : ℝ) <
      Real.log ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) := by
    have hpos : 0 < (mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp :=
      div_pos (by linarith [ha_mem.1]) ha_mem.1
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    rw [inv_div] at h1
    have hsub_gt : (2499 / 100000000 : ℝ) <
        1 - mixingParamA θ Cp / (mixingParamA θ Cp + ε / 2) := by
      rw [one_sub_div (by linarith [ha_mem.1]), lt_div_iff₀ (by linarith [ha_mem.1])]
      dsimp [ε]; linarith [ha_mem.2]
    linarith
  have hpow_gt :
      z₀ < ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) ^ mixingExponentU θ Cp ε := by
    have hbase_pos : 0 < (mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp :=
      div_pos (by linarith [ha_mem.1]) ha_mem.1
    rw [Real.rpow_def_of_pos hbase_pos]
    have hprod_gt : (83 / 1000000000000 : ℝ) <
        Real.log ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) * mixingExponentU θ Cp ε := by
      nlinarith
    have hexp_ge := Real.add_one_le_exp
      (Real.log ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) * mixingExponentU θ Cp ε)
    dsimp [z₀]; linarith
  refine ⟨by dsimp [z₀]; norm_num, ?_⟩
  rw [mixingUpperBoundZ0_def]
  refine lt_min hpow_gt (lt_min ?_ (lt_min ?_ ?_))
  · rw [lt_div_iff₀ (by linarith)]; dsimp [z₀, ε]; nlinarith
  · rw [lt_div_iff₀ (by linarith)]; dsimp [z₀, ε]; nlinarith
  · have he2 : (2 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      push_cast; nlinarith [he_lo]
    dsimp [z₀]; linarith

end VempalaExample

/-! ### Part 3: Compiling counterexamples to source discrepancies -/

section ErrataCounterexamples

/-- **Counterexample to Erratum 1** (`template.tex`, lines 252 & 357–378):
for $0 < t < D < 1$ and $C_\phi = 1$, absorbing $t^2 / D^2$ into $t^4 / D^4$ fails since
$t^4 / D^4 < t^2 / D^2$ whenever $0 < t < D$. -/
theorem erratum_clt_small_t_absorption_false {t D : ℝ} (ht0 : 0 < t) (htD : t < D) (_hD1 : D < 1) :
    t ^ 4 / D ^ 4 < t ^ 2 / D ^ 2 := by
  have hD0 : 0 < D := ht0.trans htD
  rw [div_lt_div_iff₀ (pow_pos hD0 4) (pow_pos hD0 2)]
  have h1 : t ^ 2 < D ^ 2 := by nlinarith
  have hpos : 0 < t ^ 2 * D ^ 2 := by positivity
  have hmul := mul_lt_mul_of_pos_left h1 hpos
  linarith [show t ^ 2 * D ^ 2 * t ^ 2 = t ^ 4 * D ^ 2 by ring,
    show t ^ 2 * D ^ 2 * D ^ 2 = t ^ 2 * D ^ 4 by ring]

/-- **Counterexample to Erratum 2a** (`template.tex`, line 273):
for the mean-zero Rademacher observable $\phi(x) = \text{if } x_0 \text{ then } 3/4 \text{ else }
-3/4$ on `ShiftSpace Bool` and the fixed point $x = \text{constFalseBool}$, the $n$-term Birkhoff
average at $n = 1$ satisfies
$|\sum_{i < 1} \phi(\sigma^i x)| / 1 = 3/4 \le 1 = 1^{-(1/2 - \delta)}$, yet the $(n+1)$-term sum at
$n = 1$ written in line 273 has
$|\sum_{i=0}^{1} \phi(\sigma^i x)| / 1 = 3/2 > 1 = 1^{-(1/2 - \delta)}$. -/
theorem erratum_largenumber_index_false {δ : ℝ} (_hδ : δ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    let ϕ : ShiftSpace Bool → ℝ := fun x ↦ if x 0 then (3 / 4 : ℝ) else -(3 / 4 : ℝ)
    (|(∑ i ∈ Finset.range 1, ϕ (leftShift^[i] constFalseBool)) / (1 : ℝ)| ≤
        (1 : ℝ) ^ (-((1 / 2 : ℝ) - δ))) ∧
      ((1 : ℝ) ^ (-((1 / 2 : ℝ) - δ)) <
        |(∑ i ∈ Finset.range 2, ϕ (leftShift^[i] constFalseBool)) / (1 : ℝ)|) := by
  intro ϕ
  have hsum1 :
      |(∑ i ∈ Finset.range 1, ϕ (leftShift^[i] constFalseBool)) / (1 : ℝ)| = 3 / 4 := by
    rw [Finset.sum_range_one]
    simp [ϕ, constFalseBool_apply]
    norm_num
  have hsum2 :
      |(∑ i ∈ Finset.range 2, ϕ (leftShift^[i] constFalseBool)) / (1 : ℝ)| = 3 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [ϕ, constFalseBool_apply]
    norm_num
  rw [hsum1, hsum2, Real.one_rpow]
  norm_num

/-- **Counterexample to Erratum 2b** (`template.tex`, lines 274 & 416–417):
starting the outer sum of $N_{x,\delta}$ at $N = 0$ adds $\sum_{n \ge 1} f(n)$ to
$\sum_{N \ge 1} \sum_{n \ge N} f(n) = \sum_{n \ge 1} n f(n)$, yielding
$\sum_{n \ge 1} (n + 1) f(n) > \sum_{n \ge 1} n f(n)$ whenever $f(1) > 0$. -/
theorem erratum_largenumber_zero_index_sum {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf1 : 0 < f 1)
    (hsum : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * f (n + 1)) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1)) <
      (∑' n : ℕ, f (n + 1)) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) := by
  have hsum_f : Summable fun n : ℕ ↦ f (n + 1) :=
    Summable.of_nonneg_of_le (fun n ↦ hf_nn (n + 1))
      (fun n ↦ le_mul_of_one_le_left (hf_nn (n + 1)) (by exact_mod_cast Nat.succ_pos n)) hsum
  have hpos : 0 < ∑' n : ℕ, f (n + 1) :=
    lt_of_lt_of_le hf1 (hsum_f.le_tsum 0 fun n _ ↦ hf_nn (n + 1))
  linarith

/-- **Counterexample to Erratum 3** (`template.tex`, line 438):
at $d = 3$ with $\theta = (9 - \sqrt{77})/2$, $\|\phi_p\| = 3 \ln\frac{15 + \sqrt{221}}{2}$,
and $\varepsilon = 5 \times 10^{-5}$, the paper's value $z_0 = 1.00000000083$ exceeds
`mixingUpperBoundZ0 θ \|\phi_p\| ε`. -/
theorem erratum_vempala_d3_z0_exceeds_upper_bound :
    let θ : ℝ := (9 - Real.sqrt 77) / 2
    let Cp : ℝ := 3 * Real.log ((15 + Real.sqrt 221) / 2)
    let ε : ℝ := 5 / 100000
    mixingUpperBoundZ0 θ Cp ε < 1 + 83 / 100000000000 := by
  intro θ Cp ε
  obtain ⟨hs77_lo, hs77_hi⟩ := sqrt_77_bounds
  obtain ⟨hs221_lo, _⟩ := sqrt_221_bounds
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have hθ_lo : (1125 / 10000 : ℝ) < θ := by dsimp [θ]; linarith
  have hθ_hi : θ < 1126 / 10000 := by dsimp [θ]; linarith
  have h1θ_lo : (8874 / 10000 : ℝ) < 1 - θ := by linarith
  have h1θ_hi : 1 - θ < 8875 / 10000 := by linarith
  have hCp_lo : (81 / 10 : ℝ) < Cp := by
    dsimp [Cp]
    have harg : (14933 / 1000 : ℝ) < (15 + Real.sqrt 221) / 2 := by linarith
    have he27 : Real.exp (27 / 10) < 14933 / 1000 := by
      have hpow10 : Real.exp (27 : ℝ) < (14933 / 1000 : ℝ) ^ 10 := by
        rw [show (27 : ℝ) = (27 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      have h10 : (Real.exp (27 / 10)) ^ 10 < (14933 / 1000 : ℝ) ^ 10 := by
        rw [← Real.exp_nat_mul]; convert hpow10 using 2; norm_num
      by_contra hnot
      push Not at hnot
      exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hnot 10) h10
    have hlog_gt : (27 / 10 : ℝ) < Real.log ((15 + Real.sqrt 221) / 2) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (he27.trans harg)
    linarith
  have hCp_hi : Cp < 825 / 100 := by
    obtain ⟨_, hs221_hi⟩ := sqrt_221_bounds
    dsimp [Cp]
    have harg : (15 + Real.sqrt 221) / 2 < 14934 / 1000 := by linarith
    have he275 : (14934 / 1000 : ℝ) < Real.exp (11 / 4) := by
      have hpow4 : (14934 / 1000 : ℝ) ^ 4 < Real.exp (11 : ℝ) := by
        rw [show (11 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact (by norm_num : (14934 / 1000 : ℝ) ^ 4 < (2718 / 1000) ^ 11).trans
          (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num))
      have h4 : (14934 / 1000 : ℝ) ^ 4 < (Real.exp (11 / 4)) ^ 4 := by
        rw [← Real.exp_nat_mul]; convert hpow4 using 2; norm_num
      by_contra hnot
      push Not at hnot
      exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_pos _).le hnot 4) h4
    have hlog_lt : Real.log ((15 + Real.sqrt 221) / 2) < 11 / 4 :=
      (Real.log_lt_iff_lt_exp (by linarith)).mpr (harg.trans he275)
    linarith
  have h1a_gt : (7 / 100000 : ℝ) < 1 - mixingParamA θ Cp := by
    rw [mixingParamA_def, ← div_eq_mul_inv]
    have hquot_lt : Cp / (1 - θ) < 19 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hexp_gt : Real.exp (-(19 / 2)) < Real.exp (-Cp / (1 - θ)) := by
      rw [neg_div]
      exact Real.exp_lt_exp.mpr (by linarith)
    have he_lo_bound : (7 / 100000 : ℝ) < Real.exp (-(19 / 2)) := by
      rw [Real.exp_neg]
      have hpow2 : (Real.exp (19 / 2)) ^ 2 < ((7 / 100000 : ℝ)⁻¹) ^ 2 := by
        rw [← Real.exp_nat_mul,
          show (2 : ℕ) * (19 / 2 : ℝ) = (19 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      have hlt : Real.exp (19 / 2) < (7 / 100000 : ℝ)⁻¹ := by
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hnot 2) hpow2
      exact lt_inv_of_lt_inv₀ (Real.exp_pos _) hlt
    linarith
  have ha_gt : (7999 / 8000 : ℝ) < mixingParamA θ Cp := by
    rw [mixingParamA_def, ← div_eq_mul_inv]
    have hquot_gt : (9 : ℝ) < Cp / (1 - θ) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hexp_lt : Real.exp (-Cp / (1 - θ)) < Real.exp (-9) := by
      rw [neg_div]
      exact Real.exp_lt_exp.mpr (by linarith)
    have he9_inv : Real.exp (-9) < 1 / 8000 := by
      rw [Real.exp_neg, show (9 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact inv_lt_of_inv_lt₀ (by norm_num)
        ((by norm_num : (1 / 8000 : ℝ)⁻¹ < (2718 / 1000) ^ 9).trans
          (pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)))
    linarith
  have ha_mem := mixingParamA_mem_Ioo (θ := θ) (C_p := Cp) ⟨by linarith, by linarith⟩
    (by linarith : 1 ≤ Cp)
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hθ_pos : 0 < θ := by linarith
  have h1εθ_pos : 0 < 1 - ε - θ := by dsimp [ε]; linarith
  have hU_lt : mixingExponentU θ Cp ε < 68 / 10000000 := by
    rw [mixingExponentU_def]
    have h1ε_pos : 0 < 1 - ε := by dsimp [ε]; norm_num
    have hnum_ge : -2 * ε ≤ Real.log (1 - ε) := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1ε_pos
      have h2 : -2 * ε ≤ 1 - (1 - ε)⁻¹ := by
        rw [← sub_nonneg]
        have hdiff : 1 - (1 - ε)⁻¹ - (-2 * ε) = ε * (1 - 2 * ε) / (1 - ε) := by
          field_simp [h1ε_pos.ne']; ring
        rw [hdiff]; dsimp [ε]; norm_num
      exact h2.trans h1
    have harg_lt : θ * ε * (1 - ε - θ) < 51 / 10000000 := by
      have : 1 - ε - θ < 8875 / 10000 := by dsimp [ε]; linarith
      nlinarith
    have hquot_lt : θ * ε * (1 - ε - θ) / (2 * Cp) < 32 / 100000000 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have he149_gt : (32 / 100000000 : ℝ) < Real.exp (-(149 / 10)) := by
      rw [Real.exp_neg]
      have hpow10 : (Real.exp (149 / 10)) ^ 10 < (100000000 / 32 : ℝ) ^ 10 := by
        rw [← Real.exp_nat_mul,
          show (10 : ℕ) * (149 / 10 : ℝ) = (149 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      have hlt : Real.exp (149 / 10) < 100000000 / 32 := by
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hnot 10) hpow10
      exact lt_inv_of_lt_inv₀ (Real.exp_pos _) (by norm_num; linarith)
    have hden_lt : Real.log (θ * ε * (1 - ε - θ) / (2 * Cp)) < -(149 / 10) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr (hquot_lt.trans he149_gt)
    have hden_neg : Real.log (θ * ε * (1 - ε - θ) / (2 * Cp)) < 0 := by linarith
    rw [← Real.log_div (by positivity) (by positivity), div_lt_iff_of_neg hden_neg]
    dsimp [ε] at hnum_ge ⊢
    nlinarith
  have hU_pos : 0 < mixingExponentU θ Cp ε :=
    mixingExponentU_pos ⟨by linarith, by linarith⟩ (by linarith : 1 ≤ Cp)
      ⟨hε_pos, lt_min (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)⟩
  have hlog_a_lt : Real.log ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) < 26 / 1000000 := by
    have hpos : 0 < (mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp :=
      div_pos (by linarith [ha_mem.1]) ha_mem.1
    have h1 := Real.log_le_sub_one_of_pos hpos
    have ha_pos := ha_mem.1
    have hsub_lt : (mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp - 1 < 26 / 1000000 := by
      rw [div_sub_one ha_pos.ne', div_lt_iff₀ ha_pos]
      dsimp [ε]; linarith [ha_gt]
    linarith
  have hpow_lt : ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) ^ mixingExponentU θ Cp ε <
      1 + 83 / 100000000000 := by
    have hbase_pos : 0 < (mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp :=
      div_pos (by linarith [ha_mem.1]) ha_mem.1
    have hbase_ge1 : 1 ≤ (mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp :=
      (one_le_div ha_mem.1).mpr (by dsimp [ε]; linarith)
    have hlog_nn : 0 ≤ Real.log ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) :=
      Real.log_nonneg hbase_ge1
    rw [Real.rpow_def_of_pos hbase_pos]
    set x := Real.log ((mixingParamA θ Cp + ε / 2) / mixingParamA θ Cp) * mixingExponentU θ Cp ε
    have hx_nn : 0 ≤ x := mul_nonneg hlog_nn hU_pos.le
    have hx_lt : x < 18 / 100000000000 := by dsimp [x]; nlinarith
    have hexp_le : Real.exp x ≤ 1 + 2 * x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      nlinarith [Real.exp_pos x]
    linarith
  rw [mixingUpperBoundZ0_def]
  exact min_lt_of_left_lt hpow_lt

end ErrataCounterexamples

end Papers.arxiv_2306_15057

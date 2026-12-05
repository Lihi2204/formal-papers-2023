module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2303_11605.NonlinearSpectrum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Weyl Counting Audit, 1D Trigonometric Modes, and 2-Radical Wave & Heat Equations

Sections 8 (second half, `main.tex:457–518`) and 9 (`main.tex:519–646`) of `arXiv:2303.11605v1`
develop:

1. **Theorem 2 — Weyl's Law (`main.tex:457–467`)**: claims that the counting function
   $N(\mu) = \#\{j : \sqrt{|\lambda_j|} \le \mu\}$ satisfies
   $\lim_{\mu \to +\infty} N(\mu) / \mu^{n / 2} = (2\pi)^{-n} \omega_n \mathrm{vol}(M) > 0$, and
   computes one-dimensional Dirichlet (`main.tex:481–485`) and Neumann (`main.tex:500–517`)
   trigonometric modes $\sqrt{2/L}\sin(\pi k x / L)$ and $\sqrt{2/L}\cos(\pi k x / L)$ on $[0, L]$.
2. **Section 9 — 2-Radical Wave and Heat Equations (`main.tex:519–646`)**: introduces the literal
   nonlinear 2-radical wave equation $\mathfrak{D}v = \sqrt{(\rho / \tau)\,v_{tt}}$
   (`main.tex:561`) and 2-radical heat equation $\mathfrak{D}u = |\sqrt{u_t}|$ (`main.tex:612`),
   applies separation of variables $v(t, x) = \chi(t)\varphi(x)$ (`main.tex:569–580`) and
   $u(t, x) = A\,e^{-\mu t}\varphi(x)$ (`main.tex:620–632`), and invokes linear superposition
   (`main.tex:582–585, 634–645`).

This module establishes both the negative audit theorems and the genuine mathematical counterparts:

* **Universal Counting Dichotomy & Refutation of Theorem 2**: for any positive cone $\mathcal{A}$
  on $(M, g)$, the 2-radical counting function `spectralCountingFn` either satisfies
  $N(\mu) \le 1$ for all $\mu \in \mathbb{R}$ or $N(\mu) = \infty$ (`⊤`) for every $\mu > 0$,
  refuting `ClaimedRadicalWeylLaw` (with literal exponent $\mu^{n / 2}$) on every Riemannian
  manifold.
* **Audit & Repair of 1D Trigonometric Modes (`main.tex:470–518`)**: $\sqrt{2/L}\sin(\pi k x / L)$
  and $\sqrt{2/L}\cos(\pi k x / L)$ ($k \ge 1$) never solve the 1D Dirichlet or Neumann 2-radical
  eigenvalue problems, whereas they genuinely solve the classical linear Sturm–Liouville problem
  $-\varphi'' = (\pi k / L)^2 \varphi$ whose counting function $\lfloor L\mu / \pi \rfloor$
  satisfies $\lfloor L\mu / \pi \rfloor / \mu \to L / \pi$ as $\mu \to +\infty$.
* **Audit & Nonlinear Replacement for Section 9 Wave and Heat Equations**:
  - Linear superposition fails for both $\mathfrak{D}v = \sqrt{(\rho / \tau)\,v_{tt}}$
    (`main.tex:561, 582–585`) and $\mathfrak{D}u = |\sqrt{u_t}|$ (`main.tex:612, 634–645`).
  - Separated-variable harmonic-oscillator wave modes (`main.tex:569–580`) collapse identically to
    $0$ because oscillatory sign changes violate the real square-root domain guard
    $(\rho / \tau)\,v_{tt} \ge 0$; separated exponential heat modes $A\,e^{-\mu t}\varphi(x)$
    built from 2-radical eigenfunctions (`main.tex:620–632`) collapse identically to $0$ on any
    connected open domain $\Omega \subseteq \mathbb{R}$.
  - The literal 2-radical heat equation $\mathfrak{D}u = |\sqrt{u_t}|$ with $u_t \ge 0$ is
    pointwise equivalent to $u_t = |u_{xx}|$ (`isRadicalHeatSolution1D_iff_deriv_eq_abs_laplacian`),
    and admits genuine separated exponential solutions $u(t, x) = c\,e^{-\lambda t}\varphi(x)$
    built from nonpositive classical subharmonic eigenfunctions $-\varphi'' = \lambda\varphi$
    (`genuine_radical_heat_subharmonic_exp_decay`), while the classical linear heat equation
    genuinely satisfies modal superposition.

## Main declarations

* `Papers.arxiv_2303_11605.spectralCountingFn`,
  `Papers.arxiv_2303_11605.radicalSpectrumOn_counting_dichotomy`
* `Papers.arxiv_2303_11605.ClaimedRadicalWeylLaw`,
  `Papers.arxiv_2303_11605.not_claimedRadicalWeylLaw_of_positiveCone`
* `Papers.arxiv_2303_11605.not_isDirichletRadicalEigenpair1D_sinMode`,
  `Papers.arxiv_2303_11605.not_isNeumannRadicalEigenpair1D_cosMode`,
  `Papers.arxiv_2303_11605.tendsto_classical1DWeylRatio`
* `Papers.arxiv_2303_11605.IsRadicalWaveSolution1D`,
  `Papers.arxiv_2303_11605.ClaimedRadicalWaveSuperposition1D`,
  `Papers.arxiv_2303_11605.not_claimedRadicalWaveSuperposition1D`,
  `Papers.arxiv_2303_11605.exists_nontrivial_radicalWaveSolution1D_witness`,
  `Papers.arxiv_2303_11605.separated_radical_wave_oscillator_forces_zero`
* `Papers.arxiv_2303_11605.IsRadicalHeatSolution1D`,
  `Papers.arxiv_2303_11605.isRadicalHeatSolution1D_iff_deriv_eq_abs_laplacian`,
  `Papers.arxiv_2303_11605.ClaimedRadicalHeatSuperposition1D`,
  `Papers.arxiv_2303_11605.not_claimedRadicalHeatSuperposition1D`,
  `Papers.arxiv_2303_11605.separated_radical_heat_exp_decay_forces_zero`,
  `Papers.arxiv_2303_11605.genuine_radical_heat_subharmonic_exp_decay`,
  `Papers.arxiv_2303_11605.exists_nontrivial_radical_heat_solution_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

/-! ### 1. Counting Dichotomy and Refutation of Theorem 2 (`main.tex:457–467`) -/

/-- Extended-natural counting function $N_\Sigma(\mu) = \#\{\nu \in \Sigma : \nu \le \mu\} \in
\mathbb{N}_\infty$ associated to a spectral subset $\Sigma \subseteq \mathbb{R}$. -/
def spectralCountingFn (S : Set ℝ) (μ : ℝ) : ℕ∞ :=
  (S ∩ Set.Iic μ).encard

/-- Unfolding identity for `spectralCountingFn`. -/
theorem spectralCountingFn_def (S : Set ℝ) (μ : ℝ) :
    spectralCountingFn S μ = (S ∩ Set.Iic μ).encard := by rfl

/-- Every nonempty open interval $(0, \mu]$ with $\mu > 0$ has infinite extended cardinality
`encard = ⊤`. -/
theorem encard_Ioc_zero_pos_eq_top {μ : ℝ} (hμ : 0 < μ) :
    (Set.Ioi (0 : ℝ) ∩ Set.Iic μ).encard = ⊤ := by
  let ι : ℕ → ℝ := fun k ↦ μ / ((k : ℝ) + 1)
  have hinj : Function.Injective ι := by
    intro k₁ k₂ heq
    dsimp [ι] at heq
    have hk₁ : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
    have hk₂ : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hμ, ne_of_gt hk₁, ne_of_gt hk₂] at heq
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  have hsub : Set.range ι ⊆ Set.Ioi (0 : ℝ) ∩ Set.Iic μ := by
    rintro y ⟨k, rfl⟩
    dsimp [ι]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨div_pos hμ hk_pos, ?_⟩
    change μ / ((k : ℝ) + 1) ≤ μ
    rw [div_le_iff₀ hk_pos]
    nlinarith
  have hinf : (Set.Ioi (0 : ℝ) ∩ Set.Iic μ).Infinite :=
    (Set.infinite_range_of_injective hinj).mono hsub
  exact hinf.encard_eq

section WeylAudit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Universal Counting Dichotomy for 2-Radical Spectra**: on every Riemannian manifold $(M, g)$,
subset $\Omega \subseteq M$, and positive cone $\mathcal{A}$, either $N(\mu) \le 1$ for all
$\mu \in \mathbb{R}$, or $N(\mu) = \infty$ (`⊤`) for every $\mu > 0$. -/
theorem radicalSpectrumOn_counting_dichotomy {Ω : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) :
    (∀ μ : ℝ, spectralCountingFn (radicalSpectrumOn I Ω 𝒜) μ ≤ 1) ∨
      (∀ μ : ℝ, 0 < μ → spectralCountingFn (radicalSpectrumOn I Ω 𝒜) μ = ⊤) := by
  rcases radicalSpectrumOn_pos_dichotomy I hcone with hemp | hall
  · left
    intro μ
    rw [spectralCountingFn_def]
    have hsub : radicalSpectrumOn I Ω 𝒜 ∩ Set.Iic μ ⊆ ({0} : Set ℝ) := by
      rintro ν ⟨hν_spec, _⟩
      have hν0 : 0 ≤ ν := nonneg_of_mem_radicalSpectrumOn I hν_spec
      rcases eq_or_lt_of_le hν0 with rfl | hν_pos
      · exact Set.mem_singleton 0
      · exfalso
        have hmem : ν ∈ radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 := ⟨hν_spec, hν_pos⟩
        rw [hemp] at hmem
        exact hmem
    calc
      (radicalSpectrumOn I Ω 𝒜 ∩ Set.Iic μ).encard ≤ ({0} : Set ℝ).encard :=
        Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton 0
  · right
    intro μ hμ
    rw [spectralCountingFn_def]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Iic μ ⊆ radicalSpectrumOn I Ω 𝒜 ∩ Set.Iic μ := by
      rintro ν ⟨hν_pos, hν_le⟩
      have hν_in : ν ∈ radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 := by
        rw [hall]
        exact hν_pos
      exact ⟨hν_in.1, hν_le⟩
    have htop_le : (⊤ : ℕ∞) ≤ (radicalSpectrumOn I Ω 𝒜 ∩ Set.Iic μ).encard := by
      rw [← encard_Ioc_zero_pos_eq_top hμ]
      exact Set.encard_le_encard hsub
    exact top_unique htop_le

/-- Literal **Theorem 2** Weyl asymptotic claim (`main.tex:457–467`): the 2-radical eigenvalue
counting function is finite at every threshold $\mu \in \mathbb{R}$ and satisfies
$N(\mu) / \mu^{n / 2} \to c > 0$ as $\mu \to +\infty$ for $n \ge 1$. -/
def ClaimedRadicalWeylLaw (Ω : Set M) (𝒜 : Set (M → ℝ)) (n : ℕ) : Prop :=
  0 < n ∧ ∃ N : ℝ → ℕ,
    (∀ μ : ℝ, (N μ : ℕ∞) = spectralCountingFn (radicalSpectrumOn I Ω 𝒜) μ) ∧
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun μ : ℝ ↦ (N μ : ℝ) / μ ^ ((n : ℝ) / 2)) atTop (𝓝 c)

/-- **Unconditional disproof of Theorem 2 (`main.tex:457–467`)**: no positive cone $\mathcal{A}$ on
any Riemannian manifold $(M, g)$ satisfies Weyl's counting law $N(\mu) / \mu^{n / 2} \to c > 0$
for the 2-radical operator. -/
theorem not_claimedRadicalWeylLaw_of_positiveCone {Ω : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) {n : ℕ} :
    ¬ ClaimedRadicalWeylLaw I Ω 𝒜 n := by
  rintro ⟨hn, N, hN_eq, c, hc_pos, htend⟩
  rcases radicalSpectrumOn_counting_dichotomy I hcone with hle_one | htop
  · have hev := (Metric.tendsto_nhds.mp htend) (c / 2) (half_pos hc_pos)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨B, hB⟩
    let μ : ℝ := max (max B 1) ((2 / c + 1) ^ 2)
    have hμ_ge_B : B ≤ μ := le_trans (le_max_left B 1) (le_max_left _ _)
    have hμ_ge_1 : (1 : ℝ) ≤ μ := le_trans (le_max_right B 1) (le_max_left _ _)
    have hμ_ge_sq : (2 / c + 1) ^ 2 ≤ μ := le_max_right _ _
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge_1
    have hdist : dist ((N μ : ℝ) / μ ^ ((n : ℝ) / 2)) c < c / 2 := hB μ hμ_ge_B
    rw [Real.dist_eq, abs_lt] at hdist
    have hN_le1 : N μ ≤ 1 := by
      have hcast : (N μ : ℕ∞) ≤ (1 : ℕ) := by
        simpa [hN_eq μ] using hle_one μ
      exact Nat.cast_le.mp hcast
    have hN_real : (N μ : ℝ) ≤ 1 := by exact_mod_cast hN_le1
    have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
    have hsqrt_ge : 2 / c + 1 ≤ Real.sqrt μ := by
      have hnonneg : 0 ≤ 2 / c + 1 := by positivity
      calc
        2 / c + 1 = Real.sqrt ((2 / c + 1) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ ≤ Real.sqrt μ := Real.sqrt_le_sqrt hμ_ge_sq
    have hpow_ge : Real.sqrt μ ≤ μ ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.rpow_le_rpow_of_exponent_le hμ_ge_1 (by linarith)
    have hpow_pos : 0 < μ ^ ((n : ℝ) / 2) := lt_of_lt_of_le hsqrt_pos hpow_ge
    have hquot_le : (N μ : ℝ) / μ ^ ((n : ℝ) / 2) ≤ 1 / Real.sqrt μ := by
      have h1 : (N μ : ℝ) / μ ^ ((n : ℝ) / 2) ≤ 1 / μ ^ ((n : ℝ) / 2) :=
        div_le_div_of_nonneg_right hN_real hpow_pos.le
      have h2 : 1 / μ ^ ((n : ℝ) / 2) ≤ 1 / Real.sqrt μ :=
        one_div_le_one_div_of_le hsqrt_pos hpow_ge
      exact h1.trans h2
    have h1_lt : 1 / Real.sqrt μ < c / 2 := by
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul : 2 < c * Real.sqrt μ := by
        have hcμ : c * (2 / c + 1) ≤ c * Real.sqrt μ :=
          mul_le_mul_of_nonneg_left hsqrt_ge hc_pos.le
        have hsimp : c * (2 / c + 1) = 2 + c := by
          field_simp [ne_of_gt hc_pos]
        linarith
      linarith
    linarith [hdist.1]
  · have h1 : (N 1 : ℕ∞) = ⊤ := (hN_eq 1).trans (htop 1 zero_lt_one)
    exact ENat.natCast_ne_top (N 1) h1

end WeylAudit

/-! ### 2. Audit & Classical Repair of 1D Trigonometric Modes (`main.tex:470–518`) -/

/-- Normalized one-dimensional sine mode $\psi_k(x) = \sqrt{2 / L}\,\sin(\pi k x / L)$ on $[0, L]$
(`main.tex:484`). -/
def dirichletSinMode (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (Real.pi * (k : ℝ) * x / L)

/-- Unfolding identity for `dirichletSinMode`. -/
theorem dirichletSinMode_def (L : ℝ) (k : ℕ) (x : ℝ) :
    dirichletSinMode L k x = Real.sqrt (2 / L) * Real.sin (Real.pi * (k : ℝ) * x / L) := by rfl

/-- Normalized one-dimensional cosine mode $\eta_k(x) = \sqrt{2 / L}\,\cos(\pi k x / L)$ on
$[0, L]$ (`main.tex:506`). -/
def neumannCosMode (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.cos (Real.pi * (k : ℝ) * x / L)

/-- Unfolding identity for `neumannCosMode`. -/
theorem neumannCosMode_def (L : ℝ) (k : ℕ) (x : ℝ) :
    neumannCosMode L k x = Real.sqrt (2 / L) * Real.cos (Real.pi * (k : ℝ) * x / L) := by rfl

/-- Smoothness of `dirichletSinMode L k`. -/
theorem contDiff_dirichletSinMode (L : ℝ) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dirichletSinMode L k) := by
  unfold dirichletSinMode
  refine contDiff_const.mul (Real.contDiff_sin.comp ?_)
  exact ((contDiff_const.mul contDiff_id).div_const L)

/-- Smoothness of `neumannCosMode L k`. -/
theorem contDiff_neumannCosMode (L : ℝ) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (neumannCosMode L k) := by
  unfold neumannCosMode
  refine contDiff_const.mul (Real.contDiff_cos.comp ?_)
  exact ((contDiff_const.mul contDiff_id).div_const L)

/-- Exact second derivative of `dirichletSinMode L k`: it solves the **classical linear**
Sturm–Liouville equation $-\psi_k''(x) = (\pi k / L)^2 \psi_k(x)$ with $\psi_k(0) = \psi_k(L) = 0$.
-/
theorem iteratedDeriv_two_dirichletSinMode {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (dirichletSinMode L k) x =
      -((Real.pi * (k : ℝ) / L) ^ 2) * dirichletSinMode L k x ∧
    dirichletSinMode L k 0 = 0 ∧ dirichletSinMode L k L = 0 := by
  let w : ℝ := Real.pi * (k : ℝ) / L
  let c : ℝ := Real.sqrt (2 / L)
  have hrew : dirichletSinMode L k = fun y : ℝ ↦ c * Real.sin (w * y) := by
    ext y
    dsimp [dirichletSinMode, c, w]
    ring_nf
  have hd1 (y : ℝ) : deriv (fun z : ℝ ↦ c * Real.sin (w * z)) y = c * w * Real.cos (w * y) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ w * z) (w * 1) y := (hasDerivAt_id' y).const_mul w
    have hmul : HasDerivAt (fun z : ℝ ↦ c * Real.sin (w * z)) (c * w * Real.cos (w * y)) y := by
      convert ((Real.hasDerivAt_sin (w * y)).scomp y hlin).const_mul c using 1
      · rfl
      · simp [smul_eq_mul]
        ring
    exact hmul.deriv
  have hd2 : deriv (fun y : ℝ ↦ c * w * Real.cos (w * y)) x = -(w ^ 2) * (c * Real.sin (w * x)) :=
    by
      have hlin : HasDerivAt (fun z : ℝ ↦ w * z) (w * 1) x := (hasDerivAt_id' x).const_mul w
      have hmul : HasDerivAt (fun y : ℝ ↦ c * w * Real.cos (w * y))
          (-(w ^ 2) * (c * Real.sin (w * x))) x := by
        convert ((Real.hasDerivAt_cos (w * x)).scomp x hlin).const_mul (c * w) using 1
        · rfl
        · simp [smul_eq_mul]
          ring
      exact hmul.deriv
  have hsin_kpi (m : ℕ) : Real.sin ((m : ℝ) * Real.pi) = 0 := by
    induction m with
    | zero => simp
    | succ j ih =>
      push_cast
      rw [add_one_mul, Real.sin_add, ih, Real.sin_pi]
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hrew, iteratedDeriv_succ, iteratedDeriv_one, funext hd1, hd2]
  · simp [dirichletSinMode]
  · dsimp [dirichletSinMode]
    have harg : Real.pi * (k : ℝ) * L / L = (k : ℝ) * Real.pi := by
      field_simp [ne_of_gt hL]
    rw [harg, hsin_kpi k, mul_zero]

/-- **Refutation of `main.tex:481–485`**: for every $L > 0$, $k \ge 1$, and $\mu \in \mathbb{R}$,
the sine mode $\psi_k(x) = \sqrt{2 / L}\sin(\pi k x / L)$ is **never** a 1D Dirichlet 2-radical
eigenfunction on $[0, L]$, because $\psi_k(L / (2k)) = \sqrt{2 / L} > 0$ violates strict interior
negativity (`dirichlet_radical_eigenfunction_strict_neg_1D`)! -/
theorem not_isDirichletRadicalEigenpair1D_sinMode {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    (μ : ℝ) :
    ¬ IsDirichletRadicalEigenpair1D 0 L μ (dirichletSinMode L k) := by
  intro hpair
  have hneg := dirichlet_radical_eigenfunction_strict_neg_1D hL hpair
  let x₀ : ℝ := L / (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hx₀_mem : x₀ ∈ Set.Ioo 0 L := by
    refine ⟨div_pos hL (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hlt : dirichletSinMode L k x₀ < 0 := hneg x₀ hx₀_mem
  have hval : dirichletSinMode L k x₀ = Real.sqrt (2 / L) := by
    rw [dirichletSinMode_def]
    have harg : Real.pi * (k : ℝ) * x₀ / L = Real.pi / 2 := by
      dsimp [x₀]
      field_simp [ne_of_gt hL, ne_of_gt hk_pos]
    rw [harg, Real.sin_pi_div_two, mul_one]
  have hpos : 0 < Real.sqrt (2 / L) := Real.sqrt_pos.mpr (div_pos (by norm_num) hL)
  linarith

/-- **Refutation of `main.tex:500–517`**: for every $L > 0$, $k \ge 1$, and $\mu \in \mathbb{R}$,
the cosine mode $\eta_k(x) = \sqrt{2 / L}\cos(\pi k x / L)$ is **never** a 1D Neumann 2-radical
eigenfunction on $[0, L]$. -/
theorem not_isNeumannRadicalEigenpair1D_cosMode {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    (μ : ℝ) :
    ¬ IsNeumannRadicalEigenpair1D 0 L μ (neumannCosMode L k) := by
  intro hpair
  have hμ_mem : μ ∈ neumannRadicalSpectrum1D 0 L :=
    mem_neumannRadicalSpectrum1D_iff.mpr ⟨neumannCosMode L k, hpair⟩
  rw [neumannRadicalSpectrum1D_eq_singleton_zero hL, Set.mem_singleton_iff] at hμ_mem
  subst hμ_mem
  have heq0 := (isNeumannRadicalEigenpair1D_iff.mp hpair).2.2.2.2.2 0
    (Set.left_mem_Icc.mpr hL.le)
  rw [zero_mul, add_zero, radicalLaplacian1D_eq_zero_iff] at heq0
  let w : ℝ := Real.pi * (k : ℝ) / L
  let c : ℝ := Real.sqrt (2 / L)
  have hrew : neumannCosMode L k = fun y : ℝ ↦ c * Real.cos (w * y) := by
    ext y
    dsimp [neumannCosMode, c, w]
    ring_nf
  have hd1 (y : ℝ) : deriv (fun z : ℝ ↦ c * Real.cos (w * z)) y = -(c * w) * Real.sin (w * y) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ w * z) (w * 1) y := (hasDerivAt_id' y).const_mul w
    have hmul : HasDerivAt (fun z : ℝ ↦ c * Real.cos (w * z)) (-(c * w) * Real.sin (w * y)) y := by
      convert ((Real.hasDerivAt_cos (w * y)).scomp y hlin).const_mul c using 1
      · rfl
      · simp [smul_eq_mul]
        ring
    exact hmul.deriv
  have hd2 : deriv (fun y : ℝ ↦ -(c * w) * Real.sin (w * y)) 0 = -(c * w ^ 2) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ w * z) (w * 1) 0 := (hasDerivAt_id' 0).const_mul w
    have hmul : HasDerivAt (fun y : ℝ ↦ -(c * w) * Real.sin (w * y)) (-(c * w ^ 2)) 0 := by
      convert ((Real.hasDerivAt_sin (w * 0)).scomp 0 hlin).const_mul (-(c * w)) using 1
      · rfl
      · simp [smul_eq_mul]
        ring
    exact hmul.deriv
  rw [hrew, iteratedDeriv_succ, iteratedDeriv_one, funext hd1, hd2] at heq0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) hL)
  have hw_pos : 0 < w := div_pos (mul_pos Real.pi_pos hk_pos) hL
  have hprod_pos : 0 < c * w ^ 2 := mul_pos hc_pos (sq_pos_of_pos hw_pos)
  linarith

/-- Classical 1D Dirichlet square-root spectral sequence $\sigma_k = \pi (k + 1) / L$ ($k \ge 0$)
for $-\varphi'' = \lambda \varphi$ on $[0, L]$ (`main.tex:485`). -/
def classicalDirichletFreq (L : ℝ) (k : ℕ) : ℝ :=
  Real.pi * ((k + 1 : ℕ) : ℝ) / L

/-- Exact characterization of the classical 1D Dirichlet counting function
$\#\{k \in \mathbb{N} : \sigma_k \le \mu\} = \lfloor L \mu / \pi \rfloor$ for $\mu \ge 0$. -/
theorem classicalDirichletFreq_le_iff {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (k : ℕ) :
    classicalDirichletFreq L k ≤ μ ↔ k + 1 ≤ Nat.floor (L * μ / Real.pi) := by
  unfold classicalDirichletFreq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ L * μ / Real.pi := div_nonneg (mul_nonneg hL.le hμ) hpi.le
  rw [Nat.le_floor_iff hnonneg, div_le_iff₀ hL, le_div_iff₀ hpi]
  push_cast
  constructor <;> intro h <;> linarith

/-- **Genuine 1D Classical Weyl Asymptotic (`main.tex:486–498` repaired for $-\Delta$)**: for every
$L > 0$, $\lfloor L \mu / \pi \rfloor / \mu \to L / \pi$ as $\mu \to +\infty$. -/
theorem tendsto_classical1DWeylRatio {L : ℝ} (hL : 0 < L) :
    Tendsto (fun μ : ℝ ↦ (Nat.floor (L * μ / Real.pi) : ℝ) / μ) atTop (𝓝 (L / Real.pi)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (1 / ε + 1), fun μ hμ ↦ ?_⟩
  have hμ_ge1 : (1 : ℝ) ≤ μ := le_trans (le_max_left _ _) hμ
  have hμ_gt_inv : 1 / ε < μ := by
    have hle : 1 / ε + 1 ≤ μ := le_trans (le_max_right _ _) hμ
    linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
  have hx_nonneg : 0 ≤ L * μ / Real.pi :=
    div_nonneg (mul_nonneg hL.le hμ_pos.le) Real.pi_pos.le
  have hfl_le : (Nat.floor (L * μ / Real.pi) : ℝ) ≤ L * μ / Real.pi := Nat.floor_le hx_nonneg
  have hlt_fl : L * μ / Real.pi - 1 < (Nat.floor (L * μ / Real.pi) : ℝ) :=
    Nat.sub_one_lt_floor (L * μ / Real.pi)
  have hdiff_nonpos : (Nat.floor (L * μ / Real.pi) : ℝ) / μ - L / Real.pi ≤ 0 := by
    have h1 : (Nat.floor (L * μ / Real.pi) : ℝ) / μ ≤ (L * μ / Real.pi) / μ :=
      div_le_div_of_nonneg_right hfl_le hμ_pos.le
    have h2 : (L * μ / Real.pi) / μ = L / Real.pi := by field_simp [ne_of_gt hμ_pos]
    linarith
  have hdiff_gt : -(1 / μ) < (Nat.floor (L * μ / Real.pi) : ℝ) / μ - L / Real.pi := by
    have h1 : (L * μ / Real.pi - 1) / μ < (Nat.floor (L * μ / Real.pi) : ℝ) / μ :=
      div_lt_div_of_pos_right hlt_fl hμ_pos
    have h2 : (L * μ / Real.pi - 1) / μ = L / Real.pi - 1 / μ := by
      field_simp [ne_of_gt hμ_pos]
    linarith
  have hinv_lt_ε : 1 / μ < ε := by
    rw [div_lt_iff₀ hμ_pos]
    have hmul : (1 / ε) * ε < μ * ε := mul_lt_mul_of_pos_right hμ_gt_inv hε
    have h1 : (1 / ε) * ε = 1 := by field_simp [ne_of_gt hε]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Section 9 Audit & Genuine Replacements for 2-Radical Wave and Heat Equations -/

private theorem iteratedDeriv_two_quad (a c z : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ c + a * s ^ 2) z = 2 * a := by
  have hd1 (u : ℝ) : deriv (fun s : ℝ ↦ c + a * s ^ 2) u = 2 * a * u := by
    have hd : HasDerivAt (fun s : ℝ ↦ c + a * s ^ 2) (0 + a * (2 * u ^ (2 - 1) * 1)) u :=
      (hasDerivAt_const u c).add (((hasDerivAt_id' u).fun_pow 2).const_mul a)
    rw [hd.deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * a * u) (2 * a * 1) z :=
    (hasDerivAt_id' z).const_mul (2 * a)
  rw [hd2.deriv]
  ring

/-- Literal one-dimensional **2-radical wave equation**
$\mathfrak{D}(v(t, \cdot))(x) = \sqrt{(\rho / \tau)\,v_{tt}(t, x)}$ (`main.tex:561`), including
the real square-root domain guard $(\rho / \tau)\,v_{tt}(t, x) \ge 0$. -/
def IsRadicalWaveSolution1D (rho tau : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    0 ≤ (rho / tau) * iteratedDeriv 2 (fun s : ℝ ↦ v s x) t ∧
    radicalLaplacian1D (fun y : ℝ ↦ v t y) x =
      Real.sqrt ((rho / tau) * iteratedDeriv 2 (fun s : ℝ ↦ v s x) t)

/-- Unfolding characterization of `IsRadicalWaveSolution1D`. -/
theorem isRadicalWaveSolution1D_iff {rho tau : ℝ} {v : ℝ → ℝ → ℝ} :
    IsRadicalWaveSolution1D rho tau v ↔
      ∀ t x : ℝ,
        0 ≤ (rho / tau) * iteratedDeriv 2 (fun s : ℝ ↦ v s x) t ∧
        radicalLaplacian1D (fun y : ℝ ↦ v t y) x =
          Real.sqrt ((rho / tau) * iteratedDeriv 2 (fun s : ℝ ↦ v s x) t) := by rfl

/-- Literal linear-superposition claim for the 2-radical wave equation (`main.tex:582–585`). -/
def ClaimedRadicalWaveSuperposition1D (rho tau : ℝ) : Prop :=
  ∀ v₁ v₂ : ℝ → ℝ → ℝ,
    IsRadicalWaveSolution1D rho tau v₁ →
    IsRadicalWaveSolution1D rho tau v₂ →
    IsRadicalWaveSolution1D rho tau (fun t x ↦ v₁ t x + v₂ t x)

/-- Non-vacuity witness for `IsRadicalWaveSolution1D`: for every $\rho > 0$ and $\tau > 0$,
$v(t, x) = x^2 + (\tau / \rho)\,t^2$ is a nontrivial solution of the literal 2-radical wave
equation (`main.tex:561`). -/
theorem exists_nontrivial_radicalWaveSolution1D_witness {rho tau : ℝ}
    (hrho : 0 < rho) (htau : 0 < tau) :
    ∃ v : ℝ → ℝ → ℝ, IsRadicalWaveSolution1D rho tau v ∧ v 0 1 ≠ 0 := by
  refine ⟨fun t x ↦ x ^ 2 + (tau / rho) * t ^ 2, ?_, by norm_num⟩
  rw [isRadicalWaveSolution1D_iff]
  intro t x
  have ht : iteratedDeriv 2 (fun s : ℝ ↦ x ^ 2 + (tau / rho) * s ^ 2) t = 2 * (tau / rho) :=
    iteratedDeriv_two_quad (tau / rho) (x ^ 2) t
  have hx : iteratedDeriv 2 (fun y : ℝ ↦ y ^ 2 + (tau / rho) * t ^ 2) x = 2 := by
    have hfun : (fun y : ℝ ↦ y ^ 2 + (tau / rho) * t ^ 2) =
        fun y : ℝ ↦ (tau / rho) * t ^ 2 + 1 * y ^ 2 := by
      ext y; ring
    rw [hfun, iteratedDeriv_two_quad 1 ((tau / rho) * t ^ 2) x]
    ring
  have hprod : (rho / tau) * (2 * (tau / rho)) = 2 := by
    field_simp [ne_of_gt hrho, ne_of_gt htau]
  rw [ht, hprod, radicalLaplacian1D_def, hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨by norm_num, rfl⟩

/-- **Unconditional disproof of wave linear superposition (`main.tex:561, 582–585`)**: for every
$\rho > 0$ and $\tau > 0$, $v_1(t, x) = x^2 + (\tau / \rho)\,t^2$ and
$v_2(t, x) = -x^2 + (\tau / \rho)\,t^2$ both solve $\mathfrak{D}v = \sqrt{(\rho / \tau)\,v_{tt}}$
with value $\sqrt{2}$, whereas $(v_1 + v_2)(t, x) = (2\tau / \rho)\,t^2$ satisfies
$\mathfrak{D}(v_1 + v_2) = 0 \ne 2 = \sqrt{4}$. -/
theorem not_claimedRadicalWaveSuperposition1D {rho tau : ℝ} (hrho : 0 < rho) (htau : 0 < tau) :
    ¬ ClaimedRadicalWaveSuperposition1D rho tau := by
  intro hsup
  let v₁ : ℝ → ℝ → ℝ := fun t x ↦ x ^ 2 + (tau / rho) * t ^ 2
  let v₂ : ℝ → ℝ → ℝ := fun t x ↦ -x ^ 2 + (tau / rho) * t ^ 2
  have hprod2 : (rho / tau) * (2 * (tau / rho)) = 2 := by
    field_simp [ne_of_gt hrho, ne_of_gt htau]
  have hv₁ : IsRadicalWaveSolution1D rho tau v₁ := by
    rw [isRadicalWaveSolution1D_iff]
    intro t x
    have ht : iteratedDeriv 2 (fun s : ℝ ↦ v₁ s x) t = 2 * (tau / rho) :=
      iteratedDeriv_two_quad (tau / rho) (x ^ 2) t
    have hx : iteratedDeriv 2 (fun y : ℝ ↦ v₁ t y) x = 2 := by
      have hfun : (fun y : ℝ ↦ v₁ t y) = fun y : ℝ ↦ (tau / rho) * t ^ 2 + 1 * y ^ 2 := by
        ext y; dsimp [v₁]; ring
      rw [hfun, iteratedDeriv_two_quad 1 ((tau / rho) * t ^ 2) x]
      ring
    rw [ht, hprod2, radicalLaplacian1D_def, hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨by norm_num, rfl⟩
  have hv₂ : IsRadicalWaveSolution1D rho tau v₂ := by
    rw [isRadicalWaveSolution1D_iff]
    intro t x
    have ht : iteratedDeriv 2 (fun s : ℝ ↦ v₂ s x) t = 2 * (tau / rho) :=
      iteratedDeriv_two_quad (tau / rho) (-x ^ 2) t
    have hx : iteratedDeriv 2 (fun y : ℝ ↦ v₂ t y) x = -2 := by
      have hfun : (fun y : ℝ ↦ v₂ t y) = fun y : ℝ ↦ (tau / rho) * t ^ 2 + (-1) * y ^ 2 := by
        ext y; dsimp [v₂]; ring
      rw [hfun, iteratedDeriv_two_quad (-1) ((tau / rho) * t ^ 2) x]
      ring
    rw [ht, hprod2, radicalLaplacian1D_def, hx, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨by norm_num, rfl⟩
  have hsum := ((isRadicalWaveSolution1D_iff.mp (hsup v₁ v₂ hv₁ hv₂)) 0 0).2
  have hsum_t : (fun s : ℝ ↦ v₁ s 0 + v₂ s 0) = fun s : ℝ ↦ 0 + (2 * (tau / rho)) * s ^ 2 := by
    ext s; dsimp [v₁, v₂]; ring
  have hsum_x : (fun y : ℝ ↦ v₁ 0 y + v₂ 0 y) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext y; dsimp [v₁, v₂]; ring
  have hdd0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by simp
  have hprod4 : (rho / tau) * (2 * (2 * (tau / rho))) = 4 := by
    field_simp [ne_of_gt hrho, ne_of_gt htau]
    ring
  rw [hsum_t, iteratedDeriv_two_quad (2 * (tau / rho)) 0 0, hprod4,
    hsum_x, radicalLaplacian1D_def, hdd0, abs_zero, Real.sqrt_zero] at hsum
  have h4pos : (0 : ℝ) < Real.sqrt 4 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Complete collapse of the separated harmonic-oscillator wave ansatz
(`main.tex:561, 569–580`)**: if $\rho, \tau, \mu > 0$, $\varphi(x_0) \ne 0$, and
$\chi \in C^2(\mathbb{R})$ satisfies *both* the linear oscillator ODE
$\rho\chi''(t) + \tau\mu\,\chi(t) = 0$ (`main.tex:573`) and the literal 2-radical wave equation
(`main.tex:561`) for $v(t, x) = \chi(t)\varphi(x)$, then $\chi(t) = 0$ for **every**
$t \in \mathbb{R}$. -/
theorem separated_radical_wave_oscillator_forces_zero {rho tau μ x₀ : ℝ}
    (hrho : 0 < rho) (htau : 0 < tau) (hμ : 0 < μ)
    {φ χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hφx₀ : φ x₀ ≠ 0)
    (hode : ∀ t : ℝ, rho * iteratedDeriv 2 χ t + tau * μ * χ t = 0)
    (hwave : IsRadicalWaveSolution1D rho tau (fun t x ↦ χ t * φ x)) :
    ∀ t : ℝ, χ t = 0 := by
  let w : ℝ := Real.sqrt (tau * μ / rho)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (div_pos (mul_pos htau hμ) hrho)
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hw_sq : w ^ 2 = tau * μ / rho :=
    Real.sq_sqrt (div_nonneg (mul_nonneg htau.le hμ.le) hrho.le)
  have hddχ (t : ℝ) : iteratedDeriv 2 χ t = -(w ^ 2) * χ t := by
    rw [hw_sq]
    have h := hode t
    field_simp [ne_of_gt hrho]
    linarith
  have hχ_diff : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hdχ_diff : Differentiable ℝ (deriv χ) := by
    have h1 := hχ.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_one] using h1
  have hd_dχ (t : ℝ) : HasDerivAt (deriv χ) (-(w ^ 2) * χ t) t := by
    have h := (hdχ_diff t).hasDerivAt
    have heq : deriv (deriv χ) t = -(w ^ 2) * χ t := by
      have h2 := hddχ t
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rwa [heq] at h
  let A : ℝ → ℝ := fun t ↦ χ t * Real.cos (w * t) - (deriv χ t / w) * Real.sin (w * t)
  let B : ℝ → ℝ := fun t ↦ χ t * Real.sin (w * t) + (deriv χ t / w) * Real.cos (w * t)
  have hA_hasDeriv (t : ℝ) : HasDerivAt A 0 t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ w * s) (w * 1) t := (hasDerivAt_id' t).const_mul w
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (w * s)) (-Real.sin (w * t) * (w * 1)) t :=
      hlin.cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (w * s)) (Real.cos (w * t) * (w * 1)) t :=
      hlin.sin
    have h1 := (hχ_diff t).hasDerivAt.mul hcos
    have h2 := ((hd_dχ t).div_const w).mul hsin
    have hsub := h1.sub h2
    have hzero : (deriv χ t * Real.cos (w * t) + χ t * (-Real.sin (w * t) * (w * 1))) -
        (-(w ^ 2) * χ t / w * Real.sin (w * t) + deriv χ t / w * (Real.cos (w * t) * (w * 1))) =
        0 := by
      field_simp [hw_ne]
      ring
    rwa [hzero] at hsub
  have hB_hasDeriv (t : ℝ) : HasDerivAt B 0 t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ w * s) (w * 1) t := (hasDerivAt_id' t).const_mul w
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (w * s)) (-Real.sin (w * t) * (w * 1)) t :=
      hlin.cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (w * s)) (Real.cos (w * t) * (w * 1)) t :=
      hlin.sin
    have h1 := (hχ_diff t).hasDerivAt.mul hsin
    have h2 := ((hd_dχ t).div_const w).mul hcos
    have hadd := h1.add h2
    have hzero : (deriv χ t * Real.sin (w * t) + χ t * (Real.cos (w * t) * (w * 1))) +
        (-(w ^ 2) * χ t / w * Real.cos (w * t) + deriv χ t / w * (-Real.sin (w * t) * (w * 1))) =
        0 := by
      field_simp [hw_ne]
      ring
    rwa [hzero] at hadd
  have hA_const (t : ℝ) : A t = A 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hA_hasDeriv s).differentiableAt)
      (fun s ↦ (hA_hasDeriv s).deriv) t 0
  have hB_const (t : ℝ) : B t = B 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hB_hasDeriv s).differentiableAt)
      (fun s ↦ (hB_hasDeriv s).deriv) t 0
  have hχ_formula (t : ℝ) : χ t = A 0 * Real.cos (w * t) + B 0 * Real.sin (w * t) := by
    rw [← hA_const t, ← hB_const t]
    dsimp [A, B]
    calc
      χ t = χ t * (Real.cos (w * t) ^ 2 + Real.sin (w * t) ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (χ t * Real.cos (w * t) - deriv χ t / w * Real.sin (w * t)) * Real.cos (w * t) +
          (χ t * Real.sin (w * t) + deriv χ t / w * Real.cos (w * t)) * Real.sin (w * t) := by
        ring
  have hanti (t : ℝ) : χ (t + Real.pi / w) = -χ t := by
    rw [hχ_formula (t + Real.pi / w), hχ_formula t]
    have harg : w * (t + Real.pi / w) = w * t + Real.pi := by
      field_simp [hw_ne]
    rw [harg, Real.cos_add_pi, Real.sin_add_pi]
    ring
  have hsign (t : ℝ) : 0 ≤ μ * (-φ x₀) * χ t := by
    have hnn := ((isRadicalWaveSolution1D_iff.mp hwave) t x₀).1
    have hsmul_t : (fun s : ℝ ↦ χ s * φ x₀) = (φ x₀) • χ := by
      ext s; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsmul_t, iteratedDeriv_const_smul_field (φ x₀) χ, smul_eq_mul, hddχ t, hw_sq] at hnn
    have hsimp : (rho / tau) * (φ x₀ * (-(tau * μ / rho) * χ t)) = μ * (-φ x₀) * χ t := by
      field_simp [ne_of_gt hrho, ne_of_gt htau]
    rwa [hsimp] at hnn
  intro t
  rcases lt_or_gt_of_ne hφx₀ with hneg | hpos
  · have hc_pos : 0 < μ * (-φ x₀) := mul_pos hμ (neg_pos.mpr hneg)
    have hge (s : ℝ) : 0 ≤ χ s := by
      have hs := hsign s
      nlinarith
    have h1 : 0 ≤ χ t := hge t
    have h2 : 0 ≤ -χ t := by
      rw [← hanti t]
      exact hge (t + Real.pi / w)
    linarith
  · have hc_neg : μ * (-φ x₀) < 0 := mul_neg_of_pos_of_neg hμ (neg_lt_zero.mpr hpos)
    have hle (s : ℝ) : χ s ≤ 0 := by
      have hs := hsign s
      nlinarith
    have h1 : χ t ≤ 0 := hle t
    have h2 : -χ t ≤ 0 := by
      rw [← hanti t]
      exact hle (t + Real.pi / w)
    linarith

/-- Literal one-dimensional **2-radical heat equation**
$\mathfrak{D}(u(t, \cdot))(x) = |\sqrt{u_t(t, x)}|$ (`main.tex:612`), including the real
square-root domain guard $u_t(t, x) \ge 0$. -/
def IsRadicalHeatSolution1D (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    0 ≤ deriv (fun s : ℝ ↦ u s x) t ∧
    radicalLaplacian1D (fun y : ℝ ↦ u t y) x =
      |Real.sqrt (deriv (fun s : ℝ ↦ u s x) t)|

/-- Unfolding characterization of `IsRadicalHeatSolution1D`. -/
theorem isRadicalHeatSolution1D_iff {u : ℝ → ℝ → ℝ} :
    IsRadicalHeatSolution1D u ↔
      ∀ t x : ℝ,
        0 ≤ deriv (fun s : ℝ ↦ u s x) t ∧
        radicalLaplacian1D (fun y : ℝ ↦ u t y) x =
          |Real.sqrt (deriv (fun s : ℝ ↦ u s x) t)| := by rfl

/-- Exact squaring equivalence for the literal 2-radical heat equation (`main.tex:612`):
$\mathfrak{D}u = |\sqrt{u_t}|$ with $u_t \ge 0$ holds pointwise if and only if
$u_t(t, x) = |u_{xx}(t, x)|$ for all $(t, x) \in \mathbb{R}^2$. -/
theorem isRadicalHeatSolution1D_iff_deriv_eq_abs_laplacian {u : ℝ → ℝ → ℝ} :
    IsRadicalHeatSolution1D u ↔
      ∀ t x : ℝ, deriv (fun s : ℝ ↦ u s x) t = |iteratedDeriv 2 (fun y : ℝ ↦ u t y) x| := by
  rw [isRadicalHeatSolution1D_iff]
  constructor
  · intro h t x
    rcases h t x with ⟨hnn, heq⟩
    rw [radicalLaplacian1D_def, abs_of_nonneg (Real.sqrt_nonneg _)] at heq
    calc
      deriv (fun s : ℝ ↦ u s x) t = Real.sqrt (deriv (fun s : ℝ ↦ u s x) t) ^ 2 :=
        (Real.sq_sqrt hnn).symm
      _ = Real.sqrt |iteratedDeriv 2 (fun y : ℝ ↦ u t y) x| ^ 2 := by rw [heq]
      _ = |iteratedDeriv 2 (fun y : ℝ ↦ u t y) x| := Real.sq_sqrt (abs_nonneg _)
  · intro h t x
    have heq := h t x
    refine ⟨by rw [heq]; exact abs_nonneg _, ?_⟩
    rw [radicalLaplacian1D_def, heq, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Literal linear-superposition claim for the 2-radical heat equation (`main.tex:612, 634–645`). -/
def ClaimedRadicalHeatSuperposition1D : Prop :=
  ∀ u₁ u₂ : ℝ → ℝ → ℝ,
    IsRadicalHeatSolution1D u₁ →
    IsRadicalHeatSolution1D u₂ →
    IsRadicalHeatSolution1D (fun t x ↦ u₁ t x + u₂ t x)

/-- **Unconditional disproof of heat linear superposition (`main.tex:612, 634–645`)**:
$u_1(t, x) = x^2 + 2t$ and $u_2(t, x) = -x^2 + 2t$ both solve $\mathfrak{D}u = |\sqrt{u_t}|$,
whereas $(u_1 + u_2)(t, x) = 4t$ satisfies $(u_1 + u_2)_t = 4 \ne 0 = |(u_1 + u_2)_{xx}|$. -/
theorem not_claimedRadicalHeatSuperposition1D :
    ¬ ClaimedRadicalHeatSuperposition1D := by
  intro hsup
  let u₁ : ℝ → ℝ → ℝ := fun t x ↦ x ^ 2 + 2 * t
  let u₂ : ℝ → ℝ → ℝ := fun t x ↦ -x ^ 2 + 2 * t
  have hd_lin (c a t : ℝ) : deriv (fun s : ℝ ↦ c + a * s) t = a := by
    have hd : HasDerivAt (fun s : ℝ ↦ c + a * s) (0 + a * 1) t :=
      (hasDerivAt_const t c).add ((hasDerivAt_id' t).const_mul a)
    rw [hd.deriv]
    ring
  have hu₁ : IsRadicalHeatSolution1D u₁ := by
    rw [isRadicalHeatSolution1D_iff_deriv_eq_abs_laplacian]
    intro t x
    have ht : deriv (fun s : ℝ ↦ u₁ s x) t = 2 := hd_lin (x ^ 2) 2 t
    have hx : iteratedDeriv 2 (fun y : ℝ ↦ u₁ t y) x = 2 := by
      have hfun : (fun y : ℝ ↦ u₁ t y) = fun y : ℝ ↦ 2 * t + 1 * y ^ 2 := by
        ext y; dsimp [u₁]; ring
      rw [hfun, iteratedDeriv_two_quad 1 (2 * t) x]
      ring
    rw [ht, hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hu₂ : IsRadicalHeatSolution1D u₂ := by
    rw [isRadicalHeatSolution1D_iff_deriv_eq_abs_laplacian]
    intro t x
    have ht : deriv (fun s : ℝ ↦ u₂ s x) t = 2 := hd_lin (-x ^ 2) 2 t
    have hx : iteratedDeriv 2 (fun y : ℝ ↦ u₂ t y) x = -2 := by
      have hfun : (fun y : ℝ ↦ u₂ t y) = fun y : ℝ ↦ 2 * t + (-1) * y ^ 2 := by
        ext y; dsimp [u₂]; ring
      rw [hfun, iteratedDeriv_two_quad (-1) (2 * t) x]
      ring
    rw [ht, hx, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := (isRadicalHeatSolution1D_iff_deriv_eq_abs_laplacian.mp (hsup u₁ u₂ hu₁ hu₂)) 0 0
  have hsum_t : (fun s : ℝ ↦ u₁ s 0 + u₂ s 0) = fun s : ℝ ↦ 0 + 4 * s := by
    ext s; dsimp [u₁, u₂]; ring
  have hsum_x : (fun y : ℝ ↦ u₁ 0 y + u₂ 0 y) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext y; dsimp [u₁, u₂]; ring
  have hdd0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by simp
  rw [hsum_t, hd_lin 0 4 0, hsum_x, hdd0, abs_zero] at hsum
  norm_num at hsum

/-- **Refutation of the separated exponential heat mode (`main.tex:612, 620–632`)**: on any
nonempty connected open set $\Omega \subseteq \mathbb{R}$, if $\mu > 0$ and $\varphi \in C^2$ is
a nontrivial 2-radical eigenfunction on $\Omega$ satisfying $\mathfrak{D}\varphi + \mu\varphi = 0$,
then the exponential ansatz $u(t, x) = A\,e^{-\mu t}\varphi(x)$ solves the literal 2-radical heat
equation $\mathfrak{D}u = |\sqrt{u_t}|$ on $\mathbb{R} \times \Omega$ only when $A = 0$. -/
theorem separated_radical_heat_exp_decay_forces_zero {μ A : ℝ} (hμ : 0 < μ)
    {Ω : Set ℝ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hnz : ∃ x ∈ Ω, φ x ≠ 0)
    (heig : ∀ x ∈ Ω, radicalLaplacian1D φ x + μ * φ x = 0)
    (hheat : ∀ t : ℝ, ∀ x ∈ Ω,
      0 ≤ deriv (fun s : ℝ ↦ A * Real.exp (-μ * s) * φ x) t ∧
      radicalLaplacian1D (fun y : ℝ ↦ A * Real.exp (-μ * t) * φ y) x =
        |Real.sqrt (deriv (fun s : ℝ ↦ A * Real.exp (-μ * s) * φ x) t)|) :
    A = 0 := by
  have hd0 (x : ℝ) :
      deriv (fun s : ℝ ↦ A * Real.exp (-μ * s) * φ x) 0 = μ * A * (-φ x) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -μ * s) (-μ * 1) 0 :=
      (hasDerivAt_id' 0).const_mul (-μ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s))
        (Real.exp (-μ * 0) * (-μ * 1)) 0 := hlin.exp
    have hmul : HasDerivAt (fun s : ℝ ↦ (A * φ x) * Real.exp (-μ * s))
        ((A * φ x) * (Real.exp (-μ * 0) * (-μ * 1))) 0 :=
      hexp.const_mul (A * φ x)
    have hfun : (fun s : ℝ ↦ A * Real.exp (-μ * s) * φ x) =
        fun s : ℝ ↦ (A * φ x) * Real.exp (-μ * s) := by
      ext s; ring
    rw [hfun, hmul.deriv, mul_zero, Real.exp_zero]
    ring
  have hφ_nonpos {x : ℝ} (hx : x ∈ Ω) : φ x ≤ 0 := by
    have hrad : radicalLaplacian1D φ x = -(μ * φ x) := by linarith [heig x hx]
    have hnn : 0 ≤ -(μ * φ x) := by
      rw [← hrad, radicalLaplacian1D_def]
      exact Real.sqrt_nonneg _
    nlinarith
  rcases hnz with ⟨x₀, hx₀Ω, hφx₀_ne⟩
  have hφx₀_neg : φ x₀ < 0 := lt_of_le_of_ne (hφ_nonpos hx₀Ω) hφx₀_ne
  rcases lt_trichotomy A 0 with hA_neg | rfl | hA_pos
  · exfalso
    have hnn := (hheat 0 x₀ hx₀Ω).1
    rw [hd0 x₀] at hnn
    have hlt : μ * A * (-φ x₀) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ hA_neg) (neg_pos.mpr hφx₀_neg)
    linarith
  · rfl
  · exfalso
    have hbin (x : ℝ) (hx : x ∈ Ω) : φ x = 0 ∨ φ x = -1 / μ := by
      have heq := (hheat 0 x hx).2
      rw [hd0 x, abs_of_nonneg (Real.sqrt_nonneg _)] at heq
      have hsmul : (fun y : ℝ ↦ A * Real.exp (-μ * 0) * φ y) = A • φ := by
        ext y; simp [Pi.smul_apply, smul_eq_mul]
      have hrad : radicalLaplacian1D φ x = μ * (-φ x) := by linarith [heig x hx]
      rw [hsmul, radicalLaplacian1D_smul A φ x, abs_of_pos hA_pos, hrad] at heq
      have hrhs : Real.sqrt (μ * A * (-φ x)) = Real.sqrt A * Real.sqrt (μ * (-φ x)) := by
        have hmul : μ * A * (-φ x) = A * (μ * (-φ x)) := by ring
        rw [hmul, Real.sqrt_mul hA_pos.le]
      rw [hrhs] at heq
      have hsqrtA_ne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
      have hfixed : μ * (-φ x) = Real.sqrt (μ * (-φ x)) := mul_left_cancel₀ hsqrtA_ne heq
      have hnn : 0 ≤ μ * (-φ x) := mul_nonneg hμ.le (neg_nonneg.mpr (hφ_nonpos hx))
      have hfixed' : μ * (-φ x) = Real.sqrt |μ * (-φ x)| := by
        rwa [abs_of_nonneg hnn]
      rcases (eq_sqrt_abs_iff (μ * (-φ x))).mp hfixed' with h0 | h1
      · left
        rcases mul_eq_zero.mp h0 with hμ0 | hφ0
        · linarith
        · linarith
      · right
        field_simp [ne_of_gt hμ]
        linarith
    let g : ℝ → ℝ := fun x ↦ φ x + 1 / (2 * μ)
    have hg_cont : Continuous g := hφ.continuous.add continuous_const
    have hg_ne : ∀ x ∈ Ω, g x ≠ 0 := by
      intro x hx hg0
      have hhalf_pos : 0 < 1 / (2 * μ) := by positivity
      rcases hbin x hx with h0 | h1
      · dsimp [g] at hg0
        linarith
      · dsimp [g] at hg0
        have hval : -1 / μ + 1 / (2 * μ) = -(1 / (2 * μ)) := by
          field_simp [ne_of_gt hμ]
          ring
        rw [h1, hval] at hg0
        linarith
    rcases constant_sign_on_preconnected_of_ne_zero hΩ_conn hg_cont hg_ne with hgt | hlt
    · have hg0 : 0 < g x₀ := hgt x₀ hx₀Ω
      rcases hbin x₀ hx₀Ω with h0 | h1
      · exact hφx₀_ne h0
      · dsimp [g] at hg0
        have hval : -1 / μ + 1 / (2 * μ) = -(1 / (2 * μ)) := by
          field_simp [ne_of_gt hμ]
          ring
        have hhalf_pos : 0 < 1 / (2 * μ) := by positivity
        rw [h1, hval] at hg0
        linarith
    · have hconst : ∀ x ∈ Ω, φ x = -1 / μ := by
        intro x hx
        rcases hbin x hx with h0 | h1
        · exfalso
          have hgx : g x < 0 := hlt x hx
          have hhalf_pos : 0 < 1 / (2 * μ) := by positivity
          dsimp [g] at hgx
          linarith
        · exact h1
      have hev : φ =ᶠ[𝓝 x₀] fun _ : ℝ ↦ -1 / μ :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds hx₀Ω) hconst
      have hdd_eq : iteratedDeriv 2 φ x₀ = iteratedDeriv 2 (fun _ : ℝ ↦ -1 / μ) x₀ :=
        (hev.iteratedDeriv 2).eq_of_nhds
      have hdd_const : iteratedDeriv 2 (fun _ : ℝ ↦ -1 / μ) x₀ = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        simp
      have hrad0 : radicalLaplacian1D φ x₀ = 0 := by
        rw [radicalLaplacian1D_def, hdd_eq, hdd_const, abs_zero, Real.sqrt_zero]
      have heig0 := heig x₀ hx₀Ω
      rw [hrad0, zero_add, hconst x₀ hx₀Ω] at heig0
      have hprod : μ * (-1 / μ) = -1 := by
        field_simp [ne_of_gt hμ]
      linarith

/-- **Genuine separated exponential solution of the literal 2-radical heat equation
(`main.tex:612`)**: if $c \ge 0$, $\lambda \ge 0$, and $\varphi$ is a nonpositive classical
subharmonic eigenfunction satisfying $-\varphi''(x) = \lambda\,\varphi(x)$ and $\varphi(x) \le 0$
on $\Omega \subseteq \mathbb{R}$, then $u(t, x) = c\,e^{-\lambda t}\,\varphi(x)$ satisfies
$u_t(t, x) \ge 0$ and $\mathfrak{D}(u(t, \cdot))(x) = |\sqrt{u_t(t, x)}|$ for all
$t \in \mathbb{R}$ and $x \in \Omega$. The decay rate is the classical eigenvalue $\lambda$
(not $\sqrt{\lambda}$), and $\varphi$ is a classical eigenfunction rather than a 2-radical
eigenfunction. -/
theorem genuine_radical_heat_subharmonic_exp_decay {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) {Ω : Set ℝ} {φ : ℝ → ℝ}
    (hφ_neg : ∀ x ∈ Ω, φ x ≤ 0)
    (heig : ∀ x ∈ Ω, -iteratedDeriv 2 φ x = lam * φ x) :
    ∀ t : ℝ, ∀ x ∈ Ω,
      0 ≤ deriv (fun s : ℝ ↦ c * Real.exp (-lam * s) * φ x) t ∧
      radicalLaplacian1D (fun y : ℝ ↦ c * Real.exp (-lam * t) * φ y) x =
        |Real.sqrt (deriv (fun s : ℝ ↦ c * Real.exp (-lam * s) * φ x) t)| := by
  intro t x hx
  have hd_t : deriv (fun s : ℝ ↦ c * Real.exp (-lam * s) * φ x) t =
      c * Real.exp (-lam * t) * lam * (-φ x) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) t :=
      (hasDerivAt_id' t).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
        (Real.exp (-lam * t) * (-lam * 1)) t := hlin.exp
    have hmul : HasDerivAt (fun s : ℝ ↦ (c * φ x) * Real.exp (-lam * s))
        ((c * φ x) * (Real.exp (-lam * t) * (-lam * 1))) t :=
      hexp.const_mul (c * φ x)
    have hfun : (fun s : ℝ ↦ c * Real.exp (-lam * s) * φ x) =
        fun s : ℝ ↦ (c * φ x) * Real.exp (-lam * s) := by
      ext s; ring
    rw [hfun, hmul.deriv]
    ring
  have hnn : 0 ≤ c * Real.exp (-lam * t) * lam * (-φ x) := by
    have hneg : 0 ≤ -φ x := neg_nonneg.mpr (hφ_neg x hx)
    have hexp : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
    positivity
  have hsmul_x : (fun y : ℝ ↦ c * Real.exp (-lam * t) * φ y) =
      (c * Real.exp (-lam * t)) • φ := by
    ext y; simp [Pi.smul_apply, smul_eq_mul]
  have hdd_x : iteratedDeriv 2 (fun y : ℝ ↦ c * Real.exp (-lam * t) * φ y) x =
      c * Real.exp (-lam * t) * lam * (-φ x) := by
    rw [hsmul_x, iteratedDeriv_const_smul_field, smul_eq_mul]
    have hφ2 : iteratedDeriv 2 φ x = lam * (-φ x) := by linarith [heig x hx]
    rw [hφ2]
    ring
  rw [hd_t]
  refine ⟨hnn, ?_⟩
  rw [radicalLaplacian1D_def, hdd_x, abs_of_nonneg hnn, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Concrete non-vacuity witness for `genuine_radical_heat_subharmonic_exp_decay` on
$\Omega = (0, \pi) \subseteq \mathbb{R}$: $\varphi(x) = -\sin x$ satisfies Dirichlet boundary
conditions $\varphi(0) = \varphi(\pi) = 0$ and $\varphi(x) < 0$ on $(0, \pi)$, producing a
nontrivial separated solution $u(t, x) = e^{-t}(-\sin x)$ of the literal 2-radical heat equation
(`main.tex:612`) for all $t \in \mathbb{R}$ and $x \in (0, \pi)$. -/
theorem exists_nontrivial_radical_heat_solution_witness :
    ∃ (c lam : ℝ) (φ : ℝ → ℝ),
      0 < c ∧ 0 < lam ∧ ContDiff ℝ ∞ φ ∧
      φ 0 = 0 ∧ φ Real.pi = 0 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, φ x < 0) ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) Real.pi, φ x ≠ 0) ∧
      ∀ t : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
        0 ≤ deriv (fun s : ℝ ↦ c * Real.exp (-lam * s) * φ x) t ∧
        radicalLaplacian1D (fun y : ℝ ↦ c * Real.exp (-lam * t) * φ y) x =
          |Real.sqrt (deriv (fun s : ℝ ↦ c * Real.exp (-lam * s) * φ x) t)| := by
  let φ : ℝ → ℝ := fun x ↦ -Real.sin x
  have hneg : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, φ x < 0 := fun x hx ↦
    neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have heig : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, -iteratedDeriv 2 φ x = 1 * φ x := by
    intro x _
    have hd1 : deriv φ = fun y ↦ -Real.cos y := by
      ext y
      exact (Real.hasDerivAt_sin y).neg.deriv
    have hdd : iteratedDeriv 2 φ x = Real.sin x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have hd2 : HasDerivAt (fun y : ℝ ↦ -Real.cos y) (-(-Real.sin x)) x :=
        (Real.hasDerivAt_cos x).neg
      rw [hd2.deriv]
      ring
    rw [hdd]
    dsimp [φ]
    ring
  refine ⟨1, 1, φ, zero_lt_one, zero_lt_one, Real.contDiff_sin.neg, by simp [φ], by simp [φ],
    hneg, ⟨Real.pi / 2, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩, ?_⟩,
    genuine_radical_heat_subharmonic_exp_decay zero_le_one zero_le_one
      (fun x hx ↦ (hneg x hx).le) heig⟩
  dsimp [φ]
  rw [Real.sin_pi_div_two]
  norm_num

/-- **Genuine linear superposition for the classical 1D linear heat equation**
$u_t = \kappa u_{xx}$ (`main.tex:612, 634–639` repaired for $\Delta$ in place of $\mathfrak{D}$):
for any finite linear combination of solutions, the sum solves $u_t = \kappa u_{xx}$. -/
theorem classical_linear_heat_superposition_1D {kappa : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (h₂_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (h₁_x : ∀ t, ContDiff ℝ 2 (fun y ↦ u₁ t y))
    (h₂_x : ∀ t, ContDiff ℝ 2 (fun y ↦ u₂ t y))
    (hsol₁ : ∀ t x, deriv (fun s ↦ u₁ s x) t = kappa * iteratedDeriv 2 (fun y ↦ u₁ t y) x)
    (hsol₂ : ∀ t x, deriv (fun s ↦ u₂ s x) t = kappa * iteratedDeriv 2 (fun y ↦ u₂ t y) x)
    (c₁ c₂ : ℝ) :
    ∀ t x : ℝ,
      deriv (fun s ↦ c₁ * u₁ s x + c₂ * u₂ s x) t =
        kappa * iteratedDeriv 2 (fun y ↦ c₁ * u₁ t y + c₂ * u₂ t y) x := by
  intro t x
  have hdt : deriv (fun s ↦ c₁ * u₁ s x + c₂ * u₂ s x) t =
      c₁ * deriv (fun s ↦ u₁ s x) t + c₂ * deriv (fun s ↦ u₂ s x) t := by
    have hd := ((h₁_t t x).hasDerivAt.const_mul c₁).add ((h₂_t t x).hasDerivAt.const_mul c₂)
    exact hd.deriv
  have hdx : iteratedDeriv 2 (fun y ↦ c₁ * u₁ t y + c₂ * u₂ t y) x =
      c₁ * iteratedDeriv 2 (fun y ↦ u₁ t y) x + c₂ * iteratedDeriv 2 (fun y ↦ u₂ t y) x := by
    have hfun : (fun y ↦ c₁ * u₁ t y + c₂ * u₂ t y) =
        (fun y ↦ c₁ • u₁ t y) + (fun y ↦ c₂ • u₂ t y) := by
      ext y; simp [Pi.add_apply, smul_eq_mul]
    rw [hfun, iteratedDeriv_add
      (((h₁_x t).const_smul c₁).contDiffAt)
      (((h₂_x t).const_smul c₂).contDiffAt)]
    change iteratedDeriv 2 (c₁ • fun y ↦ u₁ t y) x +
      iteratedDeriv 2 (c₂ • fun y ↦ u₂ t y) x = _
    rw [iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field]
    simp [smul_eq_mul]
  rw [hdt, hdx, hsol₁ t x, hsol₂ t x]
  ring

end Papers.arxiv_2303_11605

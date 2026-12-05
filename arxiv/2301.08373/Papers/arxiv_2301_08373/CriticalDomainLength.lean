module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob C. Vandenberg, Mark B. Flegg, "Turing
   pattern or system heterogeneity? A numerical continuation approach to assessing the role of
   Turing instabilities in heterogeneous reaction-diffusion systems", arXiv:2301.08373 (v1),
   https://arxiv.org/abs/2301.08373v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NeumannBVP.Spectral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2301_08373.GiererMeinhardtModel
public import Papers.arxiv_2301_08373.SchnakenbergModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic

/-!
# Critical Domain Length, Opposite Parameter Monotonicity, and Local Turing Persistence

Formalization of the critical scale parameter $\gamma_{c,\theta}$, dimensionless critical domain
length $L_{c,\theta} = \sqrt{\gamma_{c,\theta}}$, exact classical ($\theta = 0$) critical domain
length formula for two-species reaction-diffusion systems, opposite parameter monotonicity of
$L_{c,0}$ in the Schnakenberg ($\partial_{\beta_0} L_{c,0} < 0$) and Gierer–Meinhardt
($\partial_{a_0} L_{c,0} > 0$) systems, persistence of nonempty open local Turing subintervals for
arbitrary cosine heterogeneity amplitude $\theta \in \mathbb{R}$, benchmark local excursion and
central decoupling-gap comparisons, and non-existence of $\gamma_{c,0}$ outside the Turing region
from Section 3.3 of Vandenberg and Flegg (`arXiv:2301.08373v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08373.IsCriticalScaleParam`, `IsCriticalScaleParam.pos`,
  `IsCriticalScaleParam.unique`, `IsCriticalScaleParam.le_of_unstable`,
  `IsCriticalScaleParam.of_stable_below_and_unstable_interval`,
  `not_exists_isCriticalScaleParam_of_forall_stable`.
* `Papers.arxiv_2301_08373.criticalDomainLength`, `criticalDomainLength_pos`,
  `sq_criticalDomainLength`, `strictMonoOn_criticalDomainLength`.
* `Papers.arxiv_2301_08373.IsHomModalStable`, `IsHomModalTuringUnstable`,
  `IsHomModalStable.not_isHomModalTuringUnstable`, `InTwoSpeciesTuringRegion`,
  `homCriticalGamma0`, `homCriticalLength0`, `homCriticalGamma0_eq_div_add`,
  `det_neumannModeMatrix_one_homCriticalGamma0`,
  `det_neumannModeMatrix_pos_of_ne_one_homCriticalGamma0`,
  `isCriticalScaleParam_homCriticalGamma0`.
* `Papers.arxiv_2301_08373.InSchnakenbergTuringRegion`,
  `inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion`, `schnakenbergCriticalGamma0`,
  `schnakenbergCriticalLength0`, `isCriticalScaleParam_schnakenbergCriticalGamma0`,
  `strictAntiOn_schnakenbergCriticalGamma0`, `strictAntiOn_schnakenbergCriticalLength0`,
  `deriv_schnakenbergCriticalLength0_neg`,
  `schnakenbergCriticalLength0_nine_tenths_lt_four_fifths`,
  `schnakenbergCriticalLength0_four_fifths_lt_one`.
* `Papers.arxiv_2301_08373.InGiererMeinhardtTuringRegion`,
  `inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion`, `giererMeinhardtCriticalGamma0`,
  `giererMeinhardtCriticalLength0`, `isCriticalScaleParam_giererMeinhardtCriticalGamma0`,
  `strictMonoOn_giererMeinhardtCriticalGamma0`, `strictMonoOn_giererMeinhardtCriticalLength0`,
  `deriv_giererMeinhardtCriticalLength0_pos`,
  `giererMeinhardtCriticalLength0_one_tenth_lt_one_fifth`.
* `Papers.arxiv_2301_08373.exists_local_turing_subinterval_schnakenberg`,
  `exists_local_turing_subinterval_giererMeinhardt`,
  `schnakenberg_local_excursion_benchmark_mode_one`,
  `schnakenberg_decoupling_gap_strict_subset_mode_two`,
  `isHomModalStable_schnakenberg_outside_turing`,
  `not_exists_isCriticalScaleParam_schnakenberg_outside_turing`.

## Source correspondence

*  (`main.tex:856–876`): `IsCriticalScaleParam`,
  `IsCriticalScaleParam.of_stable_below_and_unstable_interval`,
  `IsCriticalScaleParam.le_of_unstable`, `criticalDomainLength`,
  `strictMonoOn_criticalDomainLength`.
* Exact classical $\theta = 0$ critical scale parameter and $\Lambda_1 = 0$ characterization
  (`main.tex:857–864`): `IsHomModalStable`, `IsHomModalTuringUnstable`, `InTwoSpeciesTuringRegion`,
  `homCriticalGamma0`, `homCriticalLength0`, `homCriticalGamma0_eq_div_add`,
  `det_neumannModeMatrix_one_homCriticalGamma0`, `isCriticalScaleParam_homCriticalGamma0`.
*  (`main.tex:864, 893–910`): `InSchnakenbergTuringRegion`,
  `schnakenbergCriticalGamma0`, `schnakenbergCriticalLength0`,
  `isCriticalScaleParam_schnakenbergCriticalGamma0`, `strictAntiOn_schnakenbergCriticalGamma0`,
  `strictAntiOn_schnakenbergCriticalLength0`, `deriv_schnakenbergCriticalLength0_neg`,
  `schnakenbergCriticalLength0_nine_tenths_lt_four_fifths`,
  `schnakenbergCriticalLength0_four_fifths_lt_one`.
*  (`main.tex:864, 901–912`): `InGiererMeinhardtTuringRegion`,
  `giererMeinhardtCriticalGamma0`, `giererMeinhardtCriticalLength0`,
  `isCriticalScaleParam_giererMeinhardtCriticalGamma0`,
  `strictMonoOn_giererMeinhardtCriticalGamma0`, `strictMonoOn_giererMeinhardtCriticalLength0`,
  `deriv_giererMeinhardtCriticalLength0_pos`,
  `giererMeinhardtCriticalLength0_one_tenth_lt_one_fifth`.
*  and outside-Turing discussion (`main.tex:878–881,
  913–932`): `exists_local_turing_subinterval_schnakenberg`,
  `exists_local_turing_subinterval_giererMeinhardt`,
  `schnakenberg_local_excursion_benchmark_mode_one`,
  `schnakenberg_decoupling_gap_strict_subset_mode_two`,
  `det_schnakenbergModeMatrix_pos_outside_turing`,
  `isHomModalStable_schnakenberg_outside_turing`,
  `not_exists_isCriticalScaleParam_schnakenberg_outside_turing`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08373

open Filter Set Topology
open scoped Matrix Real

/-! ### 1. Critical scale parameter $\gamma_{c,\theta}$ and critical domain length $L_{c,\theta}$ -/

section CriticalScaleAndLength

/-- A positive scale parameter $\gamma_c > 0$ is the critical scale parameter with respect to
stability and Turing-instability predicates `Stable, Unstable : ℝ → Prop` if it is the greatest
$\gamma_0 > 0$ such that the base state is stable for all $\gamma \in (0, \gamma_0)$ and exhibits
Turing instability for some $\gamma > \gamma_0$. -/
def IsCriticalScaleParam (Stable Unstable : ℝ → Prop) (γc : ℝ) : Prop :=
  IsGreatest {γ0 : ℝ | 0 < γ0 ∧ (∀ γ ∈ Ioo 0 γ0, Stable γ) ∧ (∃ γ > γ0, Unstable γ)} γc

theorem isCriticalScaleParam_def (Stable Unstable : ℝ → Prop) (γc : ℝ) :
    IsCriticalScaleParam Stable Unstable γc =
      IsGreatest {γ0 : ℝ | 0 < γ0 ∧ (∀ γ ∈ Ioo 0 γ0, Stable γ) ∧ (∃ γ > γ0, Unstable γ)} γc := by
  rfl

@[simp, grind =]
theorem isCriticalScaleParam_iff (Stable Unstable : ℝ → Prop) (γc : ℝ) :
    IsCriticalScaleParam Stable Unstable γc ↔
      IsGreatest {γ0 : ℝ | 0 < γ0 ∧ (∀ γ ∈ Ioo 0 γ0, Stable γ) ∧ (∃ γ > γ0, Unstable γ)} γc := by
  rfl

/-- Every critical scale parameter is strictly positive. -/
theorem IsCriticalScaleParam.pos {Stable Unstable : ℝ → Prop} {γc : ℝ}
    (h : IsCriticalScaleParam Stable Unstable γc) : 0 < γc :=
  h.1.1

/-- Stability holds for every scale parameter $\gamma \in (0, \gamma_c)$ below the critical
threshold. -/
theorem IsCriticalScaleParam.stable_of_mem_Ioo {Stable Unstable : ℝ → Prop} {γc γ : ℝ}
    (h : IsCriticalScaleParam Stable Unstable γc) (hγ : γ ∈ Ioo 0 γc) : Stable γ :=
  h.1.2.1 γ hγ

/-- There exists at least one scale parameter $\gamma > \gamma_c$ above the critical threshold at
which Turing instability occurs. -/
theorem IsCriticalScaleParam.exists_unstable_gt {Stable Unstable : ℝ → Prop} {γc : ℝ}
    (h : IsCriticalScaleParam Stable Unstable γc) : ∃ γ > γc, Unstable γ :=
  h.1.2.2

/-- Uniqueness of the critical scale parameter when it exists. -/
theorem IsCriticalScaleParam.unique {Stable Unstable : ℝ → Prop} {γ₁ γ₂ : ℝ}
    (h₁ : IsCriticalScaleParam Stable Unstable γ₁)
    (h₂ : IsCriticalScaleParam Stable Unstable γ₂) : γ₁ = γ₂ :=
  IsGreatest.unique h₁ h₂

/-- Continuation search bound: if `Stable` and `Unstable` are mutually exclusive and Turing
instability already occurs at $\gamma_0 > 0$, then $\gamma_c \le \gamma_0$. -/
theorem IsCriticalScaleParam.le_of_unstable {Stable Unstable : ℝ → Prop} {γc γ₀ : ℝ}
    (h : IsCriticalScaleParam Stable Unstable γc) (hdisj : ∀ γ, Stable γ → ¬ Unstable γ)
    (hγ₀ : 0 < γ₀) (hunst : Unstable γ₀) : γc ≤ γ₀ := by
  by_contra hlt
  push Not at hlt
  exact hdisj γ₀ (h.stable_of_mem_Ioo ⟨hγ₀, hlt⟩) hunst

/-- Sufficient criterion for $\gamma_1$ to be the exact critical scale parameter: if $\gamma_1 > 0$
has `Stable` on $(0, \gamma_1)$ and `Unstable` on a nonempty right-adjacent interval
$(\gamma_1, \gamma_2)$, and `Stable` excludes `Unstable`, then `IsCriticalScaleParam Stable
Unstable γ₁`. -/
theorem IsCriticalScaleParam.of_stable_below_and_unstable_interval
    {Stable Unstable : ℝ → Prop} {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (h₁₂ : γ₁ < γ₂)
    (hstab : ∀ γ ∈ Ioo 0 γ₁, Stable γ) (hunst : ∀ γ ∈ Ioo γ₁ γ₂, Unstable γ)
    (hdisj : ∀ γ, Stable γ → ¬ Unstable γ) :
    IsCriticalScaleParam Stable Unstable γ₁ := by
  rw [isCriticalScaleParam_iff]
  refine ⟨⟨hγ₁, hstab, (γ₁ + γ₂) / 2, by linarith, hunst _ ⟨by linarith, by linarith⟩⟩, ?_⟩
  rintro γ0 ⟨_, h0_stab, _⟩
  by_contra hgt
  push Not at hgt
  let γm : ℝ := (γ₁ + min γ0 γ₂) / 2
  have hmin : γ₁ < min γ0 γ₂ := lt_min hgt h₁₂
  have hm_lo : γ₁ < γm := by dsimp [γm]; linarith
  have hm_0 : γm < γ0 := by
    have hle : min γ0 γ₂ ≤ γ0 := min_le_left _ _
    dsimp [γm]; linarith
  have hm_2 : γm < γ₂ := by
    have hle : min γ0 γ₂ ≤ γ₂ := min_le_right _ _
    dsimp [γm]; linarith
  exact hdisj γm (h0_stab γm ⟨hγ₁.trans hm_lo, hm_0⟩) (hunst γm ⟨hm_lo, hm_2⟩)

/-- If stability holds for all $\gamma > 0$ and excludes `Unstable`, then no critical scale
parameter exists. -/
theorem not_exists_isCriticalScaleParam_of_forall_stable {Stable Unstable : ℝ → Prop}
    (hstab : ∀ γ > 0, Stable γ) (hdisj : ∀ γ > 0, Stable γ → ¬ Unstable γ) :
    ¬ ∃ γc : ℝ, IsCriticalScaleParam Stable Unstable γc := by
  rintro ⟨γc, h⟩
  obtain ⟨γ, hγ_gt, hunst⟩ := h.exists_unstable_gt
  have hγ_pos : 0 < γ := h.pos.trans hγ_gt
  exact hdisj γ hγ_pos (hstab γ hγ_pos) hunst

/-- Dimensionless critical domain length $L_c := \sqrt{\gamma_c}$ associated with a critical scale
parameter $\gamma_c$. -/
def criticalDomainLength (γc : ℝ) : ℝ := √γc

theorem criticalDomainLength_def : criticalDomainLength = Real.sqrt := by rfl

@[simp, grind =]
theorem criticalDomainLength_apply (γc : ℝ) : criticalDomainLength γc = √γc := by rfl

/-- Nonnegativity of `criticalDomainLength`. -/
theorem criticalDomainLength_nonneg (γc : ℝ) : 0 ≤ criticalDomainLength γc :=
  Real.sqrt_nonneg γc

/-- Strict positivity of `criticalDomainLength γc` whenever $\gamma_c > 0$. -/
theorem criticalDomainLength_pos {γc : ℝ} (hγc : 0 < γc) : 0 < criticalDomainLength γc :=
  Real.sqrt_pos.mpr hγc

/-- Squaring `criticalDomainLength γc` recovers $\gamma_c$ for $\gamma_c \ge 0$. -/
theorem sq_criticalDomainLength {γc : ℝ} (hγc : 0 ≤ γc) : criticalDomainLength γc ^ 2 = γc :=
  Real.sq_sqrt hγc

/-- `criticalDomainLength` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_criticalDomainLength : StrictMonoOn criticalDomainLength (Ici 0) :=
  fun _ ha _ _ hab ↦ Real.sqrt_lt_sqrt ha hab

end CriticalScaleAndLength

/-! ### 2. Classical ($\theta = 0$) two-species critical domain length formula -/

section GeneralTwoSpecies

/-- Modal linear stability of a homogeneous two-species reaction-diffusion system on $[0, 1]$ with
diffusion vector `![1, d]` and reaction Jacobian `J0` at scale parameter $\gamma$: every root of
every Neumann modal matrix $\mathsf{A}_m$ ($m \in \mathbb{N}$) has strictly negative real part. -/
def IsHomModalStable (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) : Prop :=
  ∀ m : ℕ, ∀ μ : ℂ,
    Polynomial.aeval μ (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).charpoly = 0 → μ.re < 0

theorem isHomModalStable_def (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) :
    IsHomModalStable d J0 γ =
      (∀ m : ℕ, ∀ μ : ℂ,
        Polynomial.aeval μ (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).charpoly = 0 →
          μ.re < 0) := by rfl

@[simp, grind =]
theorem isHomModalStable_iff (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) :
    IsHomModalStable d J0 γ ↔
      ∀ m : ℕ, ∀ μ : ℂ,
        Polynomial.aeval μ (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).charpoly = 0 →
          μ.re < 0 := by rfl

/-- Modal Turing instability of a homogeneous two-species reaction-diffusion system on $[0, 1]$:
the diffusionless reaction Jacobian `J0` is Hurwitz stable, while some nonconstant spatial Neumann
mode $m \ge 1$ admits a characteristic root with strictly positive real part. -/
def IsHomModalTuringUnstable (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) : Prop :=
  (∀ μ : ℂ, Polynomial.aeval μ J0.charpoly = 0 → μ.re < 0) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∃ μ : ℂ,
      Polynomial.aeval μ (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).charpoly = 0 ∧
        0 < μ.re

theorem isHomModalTuringUnstable_def (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) :
    IsHomModalTuringUnstable d J0 γ =
      ((∀ μ : ℂ, Polynomial.aeval μ J0.charpoly = 0 → μ.re < 0) ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∃ μ : ℂ,
          Polynomial.aeval μ (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).charpoly = 0 ∧
            0 < μ.re) := by rfl

@[simp, grind =]
theorem isHomModalTuringUnstable_iff (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) :
    IsHomModalTuringUnstable d J0 γ ↔
      (∀ μ : ℂ, Polynomial.aeval μ J0.charpoly = 0 → μ.re < 0) ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∃ μ : ℂ,
          Polynomial.aeval μ (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).charpoly = 0 ∧
            0 < μ.re := by rfl

/-- Modal stability and modal Turing instability are mutually exclusive at every $\gamma \in
\mathbb{R}$. -/
theorem IsHomModalStable.not_isHomModalTuringUnstable {d γ : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsHomModalStable d J0 γ) : ¬ IsHomModalTuringUnstable d J0 γ := by
  rintro ⟨_, m, _, μ, hμ, hpos⟩
  exact (h m μ hμ).not_gt hpos

/-- Classical two-species Turing parameter space for diffusion ratio $d$ and homogeneous reaction
Jacobian `J0`: $d > 0$, $\mathrm{tr}(J_0) < 0$, $\det(J_0) > 0$, and
$d (J_0)_{00} + (J_0)_{11} > 2\sqrt{d \det(J_0)}$. -/
def InTwoSpeciesTuringRegion (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < d ∧ J0.trace < 0 ∧ 0 < J0.det ∧ 2 * √(d * J0.det) < d * J0 0 0 + J0 1 1

theorem inTwoSpeciesTuringRegion_def (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) :
    InTwoSpeciesTuringRegion d J0 =
      (0 < d ∧ J0.trace < 0 ∧ 0 < J0.det ∧ 2 * √(d * J0.det) < d * J0 0 0 + J0 1 1) := by rfl

@[simp, grind =]
theorem inTwoSpeciesTuringRegion_iff (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) :
    InTwoSpeciesTuringRegion d J0 ↔
      0 < d ∧ J0.trace < 0 ∧ 0 < J0.det ∧ 2 * √(d * J0.det) < d * J0 0 0 + J0 1 1 := by rfl

/-- Exact closed-form classical ($\theta = 0$) critical scale parameter $\gamma_{c,0}$ for a
two-species reaction-diffusion system on $[0, 1]$, given by the smaller positive root of the
fundamental ($m = 1$) modal dispersion quadratic $\det(\mathsf{A}_1(\gamma)) = 0$. -/
def homCriticalGamma0 (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((d * J0 0 0 + J0 1 1) - √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det)) / (2 * J0.det) * π ^ 2

theorem homCriticalGamma0_def (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) :
    homCriticalGamma0 d J0 =
      ((d * J0 0 0 + J0 1 1) - √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det)) /
        (2 * J0.det) * π ^ 2 := by rfl

/-- Exact classical ($\theta = 0$) critical domain length $L_{c,0} := \sqrt{\gamma_{c,0}}$. -/
def homCriticalLength0 (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  criticalDomainLength (homCriticalGamma0 d J0)

theorem homCriticalLength0_def (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) :
    homCriticalLength0 d J0 = criticalDomainLength (homCriticalGamma0 d J0) := by rfl

private def homUpperGamma0 (d : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((d * J0 0 0 + J0 1 1) + √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det)) / (2 * J0.det) * π ^ 2

private lemma trace_neumannModeMatrix_twoSpecies (d γ : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ)
    (m : ℕ) :
    (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).trace =
      -(1 + d) * ((m : ℝ) * π) ^ 2 + γ * J0.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [ODE.neumannModeMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, sub_zero, div_one]
  ring

private lemma det_neumannModeMatrix_twoSpecies (d γ : ℝ) (J0 : Matrix (Fin 2) (Fin 2) ℝ)
    (m : ℕ) :
    (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).det =
      J0.det * γ ^ 2 - (d * J0 0 0 + J0 1 1) * ((m : ℝ) * π) ^ 2 * γ + d * ((m : ℝ) * π) ^ 4 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [ODE.neumannModeMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Fin.zero_eq_one_iff,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, sub_zero, div_one, zero_add]
  ring

private lemma det_neumannModeMatrix_twoSpecies_scale {m : ℕ} (hm : m ≠ 0) (d γ : ℝ)
    (J0 : Matrix (Fin 2) (Fin 2) ℝ) :
    (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).det =
      (m : ℝ) ^ 4 * (ODE.neumannModeMatrix 0 1 2 ![1, d] ((γ / (m : ℝ) ^ 2) • J0) 1).det := by
  have hm_cast : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [det_neumannModeMatrix_twoSpecies, det_neumannModeMatrix_twoSpecies]
  simp only [Nat.cast_one, one_mul]
  field_simp [hm_cast]

private lemma aeval_charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    Polynomial.aeval μ M.charpoly = μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.charmatrix, sub_eq_add_neg]
  ring

private lemma hurwitz_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace < 0) :
    ((∀ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 → μ.re < 0) ↔ 0 < M.det) ∧
      ((∃ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 ∧ 0 < μ.re) ↔ M.det < 0) := by
  have h := giererMeinhardtModeMatrix_charpoly_re_iff htr
  simp only [← aeval_charpoly_fin_two_eq] at h
  exact ⟨h.2.2, h.2.1⟩

private lemma turing_discriminant_bounds {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) :
    0 < d * J0 0 0 + J0 1 1 ∧
      0 < (d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det ∧
      √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det) < d * J0 0 0 + J0 1 1 := by
  rcases h with ⟨hd, _, hdet, hS⟩
  have hd_det : 0 < d * J0.det := mul_pos hd hdet
  have hsqrt_pos : 0 < √(d * J0.det) := Real.sqrt_pos.mpr hd_det
  have hS_pos : 0 < d * J0 0 0 + J0 1 1 := by linarith
  have hsq : √(d * J0.det) ^ 2 = d * J0.det := Real.sq_sqrt hd_det.le
  have h4_lt : 4 * d * J0.det < (d * J0 0 0 + J0 1 1) ^ 2 := by
    calc 4 * d * J0.det = (2 * √(d * J0.det)) ^ 2 := by linear_combination -4 * hsq
      _ < (d * J0 0 0 + J0 1 1) ^ 2 := sq_lt_sq' (by linarith) hS
  have hdisc_pos : 0 < (d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det := sub_pos.mpr h4_lt
  have hsqrt_lt : √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det) < d * J0 0 0 + J0 1 1 := by
    conv_rhs => rw [← Real.sqrt_sq hS_pos.le]
    exact Real.sqrt_lt_sqrt hdisc_pos.le (by linarith)
  exact ⟨hS_pos, hdisc_pos, hsqrt_lt⟩

/-- Rationalized conjugate formula for `homCriticalGamma0` on `InTwoSpeciesTuringRegion`:
$$\gamma_{c,0} = \frac{2 d \pi^2}{(d (J_0)_{00} + (J_0)_{11}) +
\sqrt{(d (J_0)_{00} + (J_0)_{11})^2 - 4 d \det(J_0)}}.$$ -/
theorem homCriticalGamma0_eq_div_add {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) :
    homCriticalGamma0 d J0 =
      2 * d * π ^ 2 /
        ((d * J0 0 0 + J0 1 1) + √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det)) := by
  obtain ⟨hS_pos, hdisc_pos, _⟩ := turing_discriminant_bounds h
  rcases h with ⟨_, _, hdet, _⟩
  rw [homCriticalGamma0_def]
  set S : ℝ := d * J0 0 0 + J0 1 1
  set rt : ℝ := √(S ^ 2 - 4 * d * J0.det)
  have hrt_nonneg : 0 ≤ rt := Real.sqrt_nonneg _
  have hdenom_ne : S + rt ≠ 0 := by linarith
  have hdet_ne : 2 * J0.det ≠ 0 := by linarith
  have hsq : rt ^ 2 = S ^ 2 - 4 * d * J0.det := Real.sq_sqrt hdisc_pos.le
  rw [eq_div_iff hdenom_ne]
  calc (S - rt) / (2 * J0.det) * π ^ 2 * (S + rt)
      = (S ^ 2 - rt ^ 2) / (2 * J0.det) * π ^ 2 := by ring
    _ = (4 * d * J0.det) / (2 * J0.det) * π ^ 2 := by rw [hsq]; ring
    _ = 2 * d * π ^ 2 := by field_simp [hdet.ne']; ring

/-- Strict positivity of `homCriticalGamma0` inside `InTwoSpeciesTuringRegion`. -/
theorem homCriticalGamma0_pos {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) : 0 < homCriticalGamma0 d J0 := by
  obtain ⟨hS_pos, _, _⟩ := turing_discriminant_bounds h
  rw [homCriticalGamma0_eq_div_add h]
  have hnum : 0 < 2 * d * π ^ 2 := mul_pos (mul_pos (by norm_num) h.1) (sq_pos_of_pos Real.pi_pos)
  have hden : 0 < (d * J0 0 0 + J0 1 1) + √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det) :=
    add_pos_of_pos_of_nonneg hS_pos (Real.sqrt_nonneg _)
  exact div_pos hnum hden

/-- Strict positivity of `homCriticalLength0` inside `InTwoSpeciesTuringRegion`. -/
theorem homCriticalLength0_pos {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) : 0 < homCriticalLength0 d J0 :=
  criticalDomainLength_pos (homCriticalGamma0_pos h)

private lemma det_neumannModeMatrix_one_factor {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) (γ : ℝ) :
    (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) 1).det =
      J0.det * (γ - homCriticalGamma0 d J0) * (γ - homUpperGamma0 d J0) := by
  obtain ⟨_, hdisc_pos, _⟩ := turing_discriminant_bounds h
  have hdet_ne : J0.det ≠ 0 := h.2.2.1.ne'
  rw [det_neumannModeMatrix_twoSpecies, homCriticalGamma0_def, homUpperGamma0]
  simp only [Nat.cast_one, one_mul]
  set S : ℝ := d * J0 0 0 + J0 1 1
  set rt : ℝ := √(S ^ 2 - 4 * d * J0.det)
  have hsq : rt ^ 2 = S ^ 2 - 4 * d * J0.det := Real.sq_sqrt hdisc_pos.le
  symm
  calc J0.det * (γ - (S - rt) / (2 * J0.det) * π ^ 2) * (γ - (S + rt) / (2 * J0.det) * π ^ 2)
      = J0.det * γ ^ 2 - (2 * J0.det / (2 * J0.det)) * S * π ^ 2 * γ +
          J0.det * (S ^ 2 - rt ^ 2) / (2 * J0.det) ^ 2 * π ^ 4 := by ring
    _ = J0.det * γ ^ 2 - S * π ^ 2 * γ + d * π ^ 4 := by
        rw [hsq]
        field_simp [hdet_ne]
        ring

private lemma homCriticalGamma0_lt_homUpperGamma0 {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) : homCriticalGamma0 d J0 < homUpperGamma0 d J0 := by
  obtain ⟨_, hdisc_pos, _⟩ := turing_discriminant_bounds h
  have hrt_pos : 0 < √((d * J0 0 0 + J0 1 1) ^ 2 - 4 * d * J0.det) := Real.sqrt_pos.mpr hdisc_pos
  have hdet_pos : 0 < 2 * J0.det := mul_pos (by norm_num) h.2.2.1
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [homCriticalGamma0_def, homUpperGamma0]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hdet_pos) hpi2

/-- At $\gamma = \gamma_{c,0}$, the fundamental ($m = 1$) Neumann modal matrix has zero
determinant ($\Lambda_1 = 0$). -/
theorem det_neumannModeMatrix_one_homCriticalGamma0 {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) :
    (ODE.neumannModeMatrix 0 1 2 ![1, d] (homCriticalGamma0 d J0 • J0) 1).det = 0 := by
  rw [det_neumannModeMatrix_one_factor h, sub_self, mul_zero, zero_mul]

/-- At $\gamma = \gamma_{c,0}$, every non-fundamental Neumann mode $m \ne 1$ has strictly positive
determinant and is therefore Hurwitz stable. -/
theorem det_neumannModeMatrix_pos_of_ne_one_homCriticalGamma0 {d : ℝ}
    {J0 : Matrix (Fin 2) (Fin 2) ℝ} (h : InTwoSpeciesTuringRegion d J0) {m : ℕ} (hm : m ≠ 1) :
    0 < (ODE.neumannModeMatrix 0 1 2 ![1, d] (homCriticalGamma0 d J0 • J0) m).det := by
  have hγc : 0 < homCriticalGamma0 d J0 := homCriticalGamma0_pos h
  have hlt : homCriticalGamma0 d J0 < homUpperGamma0 d J0 := homCriticalGamma0_lt_homUpperGamma0 h
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [det_neumannModeMatrix_twoSpecies]
    simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, add_zero]
    exact mul_pos h.2.2.1 (sq_pos_of_pos hγc)
  · have hm2 : 2 ≤ m := by omega
    have hm_sq : (1 : ℝ) < (m : ℝ) ^ 2 := by
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
      nlinarith
    have hdiv_lt : homCriticalGamma0 d J0 / (m : ℝ) ^ 2 < homCriticalGamma0 d J0 :=
      div_lt_self hγc hm_sq
    rw [det_neumannModeMatrix_twoSpecies_scale hm0, det_neumannModeMatrix_one_factor h]
    have hm4_pos : 0 < (m : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (by omega)) 4
    have hprod_pos :
        0 < J0.det * (homCriticalGamma0 d J0 / (m : ℝ) ^ 2 - homCriticalGamma0 d J0) *
          (homCriticalGamma0 d J0 / (m : ℝ) ^ 2 - homUpperGamma0 d J0) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.2.2.1 (sub_neg.mpr hdiv_lt))
        (sub_neg.mpr (hdiv_lt.trans hlt))
    exact mul_pos hm4_pos hprod_pos

/-- Exact characterization of the classical critical scale parameter: inside
`InTwoSpeciesTuringRegion d J0`, `homCriticalGamma0 d J0` is the unique critical scale parameter
separating modal stability on $(0, \gamma_{c,0})$ from modal Turing instability above
$\gamma_{c,0}$. -/
theorem isCriticalScaleParam_homCriticalGamma0 {d : ℝ} {J0 : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InTwoSpeciesTuringRegion d J0) :
    IsCriticalScaleParam (IsHomModalStable d J0) (IsHomModalTuringUnstable d J0)
      (homCriticalGamma0 d J0) := by
  have hγc : 0 < homCriticalGamma0 d J0 := homCriticalGamma0_pos h
  have hlt : homCriticalGamma0 d J0 < homUpperGamma0 d J0 := homCriticalGamma0_lt_homUpperGamma0 h
  refine IsCriticalScaleParam.of_stable_below_and_unstable_interval hγc hlt ?_ ?_
    fun _ ↦ IsHomModalStable.not_isHomModalTuringUnstable
  · intro γ hγ m
    have htr : (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) m).trace < 0 := by
      rw [trace_neumannModeMatrix_twoSpecies]
      have h1 : 0 ≤ (1 + d) * ((m : ℝ) * π) ^ 2 := mul_nonneg (by linarith [h.1]) (sq_nonneg _)
      have h2 : γ * J0.trace < 0 := mul_neg_of_pos_of_neg hγ.1 h.2.1
      linarith
    rw [(hurwitz_fin_two_iff htr).1]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [det_neumannModeMatrix_twoSpecies]
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, add_zero]
      exact mul_pos h.2.2.1 (sq_pos_of_pos hγ.1)
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
        nlinarith
      have hdiv_le : γ / (m : ℝ) ^ 2 ≤ γ := div_le_self hγ.1.le hm_ge
      have hdiv_lt : γ / (m : ℝ) ^ 2 < homCriticalGamma0 d J0 := hdiv_le.trans_lt hγ.2
      rw [det_neumannModeMatrix_twoSpecies_scale hm0, det_neumannModeMatrix_one_factor h]
      have hm4_pos : 0 < (m : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) 4
      have hprod_pos :
          0 < J0.det * (γ / (m : ℝ) ^ 2 - homCriticalGamma0 d J0) *
            (γ / (m : ℝ) ^ 2 - homUpperGamma0 d J0) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.2.2.1 (sub_neg.mpr hdiv_lt))
          (sub_neg.mpr (hdiv_lt.trans hlt))
      exact mul_pos hm4_pos hprod_pos
  · intro γ hγ
    have hγ_pos : 0 < γ := hγc.trans hγ.1
    rw [isHomModalTuringUnstable_iff]
    refine ⟨(hurwitz_fin_two_iff h.2.1).1.mpr h.2.2.1, 1, le_rfl, ?_⟩
    have htr1 : (ODE.neumannModeMatrix 0 1 2 ![1, d] (γ • J0) 1).trace < 0 := by
      rw [trace_neumannModeMatrix_twoSpecies]
      have h1 : 0 ≤ (1 + d) * ((1 : ℕ) * π) ^ 2 := mul_nonneg (by linarith [h.1]) (sq_nonneg _)
      have h2 : γ * J0.trace < 0 := mul_neg_of_pos_of_neg hγ_pos h.2.1
      linarith
    rw [(hurwitz_fin_two_iff htr1).2, det_neumannModeMatrix_one_factor h]
    exact mul_neg_of_pos_of_neg (mul_pos h.2.2.1 (sub_pos.mpr hγ.1)) (sub_neg.mpr hγ.2)

end GeneralTwoSpecies

/-! ### 3. Opposite parameter monotonicity in Schnakenberg vs. Gierer–Meinhardt -/

section MonotonicityHelpers

private lemma div_add_sqrt_sq_sub_lt {c a u v : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hu : √a < u) (huv : u < v) :
    c / (v + √(v ^ 2 - a)) < c / (u + √(u ^ 2 - a)) := by
  have hu_pos : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg a) hu
  have hau : a < u ^ 2 := by
    calc a = √a ^ 2 := (Real.sq_sqrt ha).symm
      _ < u ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg a]) hu
  have huv_sq : u ^ 2 < v ^ 2 := sq_lt_sq' (by linarith) huv
  have hrt_lt : √(u ^ 2 - a) < √(v ^ 2 - a) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hau.le) (by linarith)
  have hden_pos : 0 < u + √(u ^ 2 - a) := add_pos_of_pos_of_nonneg hu_pos (Real.sqrt_nonneg _)
  exact div_lt_div_of_pos_left hc hden_pos (add_lt_add huv hrt_lt)

private lemma hasDerivAt_div_add_sqrt_sq_sub {σ : ℝ → ℝ} {c a x₀ σ' : ℝ}
    (ha_pos : 0 < σ x₀ ^ 2 - a) (hσ_pos : 0 < σ x₀) (hσ : HasDerivAt σ σ' x₀) :
    HasDerivAt (fun x ↦ c / (σ x + √(σ x ^ 2 - a)))
      (-(c / ((σ x₀ + √(σ x₀ ^ 2 - a)) * √(σ x₀ ^ 2 - a))) * σ') x₀ := by
  let rt : ℝ := √(σ x₀ ^ 2 - a)
  let den : ℝ := σ x₀ + rt
  have hrt_pos : 0 < rt := Real.sqrt_pos.mpr ha_pos
  have hden_pos : 0 < den := add_pos hσ_pos hrt_pos
  have hsq : HasDerivAt (fun x ↦ σ x ^ 2 - a) (2 * σ x₀ * σ') x₀ := by
    refine ((hσ.pow 2).sub_const a).congr_deriv ?_
    ring
  have hrt_deriv : HasDerivAt (fun x ↦ √(σ x ^ 2 - a)) (σ x₀ * σ' / rt) x₀ := by
    refine (hsq.sqrt ha_pos.ne').congr_deriv ?_
    change (2 * σ x₀ * σ') / (2 * rt) = σ x₀ * σ' / rt
    field_simp [hrt_pos.ne']
  have hden_deriv : HasDerivAt (fun x ↦ σ x + √(σ x ^ 2 - a)) (den / rt * σ') x₀ := by
    refine (hσ.add hrt_deriv).congr_deriv ?_
    dsimp [den]
    field_simp [hrt_pos.ne']
    ring
  have hinv : HasDerivAt (fun x ↦ (σ x + √(σ x ^ 2 - a))⁻¹) (-(1 / (den * rt)) * σ') x₀ := by
    refine (hden_deriv.inv hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne', hrt_pos.ne']
    ring
  have hmul : HasDerivAt (fun x ↦ c * (σ x + √(σ x ^ 2 - a))⁻¹)
      (-(c / (den * rt)) * σ') x₀ := by
    refine (hinv.const_mul c).congr_deriv ?_
    ring
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv c _).symm)

private lemma hasDerivAt_sqrt_div_add_sqrt_sq_sub {σ : ℝ → ℝ} {c a x₀ σ' : ℝ}
    (hc_pos : 0 < c) (ha_pos : 0 < σ x₀ ^ 2 - a) (hσ_pos : 0 < σ x₀)
    (hσ : HasDerivAt σ σ' x₀) :
    HasDerivAt (fun x ↦ √(c / (σ x + √(σ x ^ 2 - a))))
      (-(√(c / (σ x₀ + √(σ x₀ ^ 2 - a))) / (2 * √(σ x₀ ^ 2 - a))) * σ') x₀ := by
  let rt : ℝ := √(σ x₀ ^ 2 - a)
  let den : ℝ := σ x₀ + rt
  let g0 : ℝ := c / den
  have hrt_pos : 0 < rt := Real.sqrt_pos.mpr ha_pos
  have hden_pos : 0 < den := add_pos hσ_pos hrt_pos
  have hg0_pos : 0 < g0 := div_pos hc_pos hden_pos
  have hrt_g0_pos : 0 < √g0 := Real.sqrt_pos.mpr hg0_pos
  have hg := hasDerivAt_div_add_sqrt_sq_sub (c := c) ha_pos hσ_pos hσ
  refine (hg.sqrt hg0_pos.ne').congr_deriv ?_
  have hsq : √g0 ^ 2 = g0 := Real.sq_sqrt hg0_pos.le
  change (-(c / (den * rt)) * σ') / (2 * √g0) = -(√g0 / (2 * rt)) * σ'
  have hc_eq : c = den * √g0 ^ 2 := by
    dsimp [g0] at hsq
    rw [eq_div_iff hden_pos.ne'] at hsq
    linarith
  rw [hc_eq]
  field_simp [hden_pos.ne', hrt_pos.ne', hrt_g0_pos.ne']

end MonotonicityHelpers

section SchnakenbergCriticalLength

/-- Classical Turing parameter region for the homogeneous Schnakenberg system:
$d > 0$ and $\frac{(1 + \sqrt{d})^2}{2} < \beta_0 < 1$. -/
def InSchnakenbergTuringRegion (d β0 : ℝ) : Prop :=
  0 < d ∧ β0 < 1 ∧ (1 + √d) ^ 2 / 2 < β0

theorem inSchnakenbergTuringRegion_def (d β0 : ℝ) :
    InSchnakenbergTuringRegion d β0 = (0 < d ∧ β0 < 1 ∧ (1 + √d) ^ 2 / 2 < β0) := by rfl

@[simp, grind =]
theorem inSchnakenbergTuringRegion_iff (d β0 : ℝ) :
    InSchnakenbergTuringRegion d β0 ↔ 0 < d ∧ β0 < 1 ∧ (1 + √d) ^ 2 / 2 < β0 := by rfl

/-- `InSchnakenbergTuringRegion d β0` is equivalent to the general two-species Turing condition
`InTwoSpeciesTuringRegion d (schnakenbergJacobian0 β0)`. -/
theorem inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion (d β0 : ℝ) :
    InSchnakenbergTuringRegion d β0 ↔ InTwoSpeciesTuringRegion d (schnakenbergJacobian0 β0) := by
  rw [inSchnakenbergTuringRegion_iff, inTwoSpeciesTuringRegion_iff,
    trace_schnakenbergJacobian0_lt_zero_iff, det_schnakenbergJacobian0,
    schnakenbergJacobian0_zero_zero, schnakenbergJacobian0_one_one]
  refine ⟨fun ⟨hd, hβ1, hβ2⟩ ↦ ⟨hd, hβ1, zero_lt_one, ?_⟩,
    fun ⟨hd, hβ1, _, hS⟩ ↦ ⟨hd, hβ1, ?_⟩⟩
  · have hsq : √d ^ 2 = d := Real.sq_sqrt hd.le
    rw [mul_one]
    nlinarith
  · have hsq : √d ^ 2 = d := Real.sq_sqrt hd.le
    rw [mul_one] at hS
    nlinarith

/-- For fixed $d \in \mathbb{R}$, `{β0 | InSchnakenbergTuringRegion d β0}` is open. -/
theorem isOpen_schnakenbergTuringRegion (d : ℝ) :
    IsOpen {β0 : ℝ | InSchnakenbergTuringRegion d β0} := by
  by_cases hd : 0 < d
  · have hEq : {β0 : ℝ | InSchnakenbergTuringRegion d β0} = Ioo ((1 + √d) ^ 2 / 2) 1 := by
      ext β0
      simp [InSchnakenbergTuringRegion, hd, and_comm]
    rw [hEq]
    exact isOpen_Ioo
  · have hEq : {β0 : ℝ | InSchnakenbergTuringRegion d β0} = ∅ := by
      ext β0
      simp [InSchnakenbergTuringRegion, hd]
    rw [hEq]
    exact isOpen_empty

/-- For $d > 0$, the Schnakenberg Turing interval is nonempty iff $\sqrt{d} < \sqrt{2} - 1$. -/
theorem nonempty_schnakenbergTuringRegion_iff {d : ℝ} (hd : 0 < d) :
    {β0 : ℝ | InSchnakenbergTuringRegion d β0}.Nonempty ↔ √d < √2 - 1 := by
  have hEq : {β0 : ℝ | InSchnakenbergTuringRegion d β0} = Ioo ((1 + √d) ^ 2 / 2) 1 := by
    ext β0
    simp [InSchnakenbergTuringRegion, hd, and_comm]
  rw [hEq, nonempty_Ioo]
  have hrt_pos : 0 < 1 + √d := by linarith [Real.sqrt_pos.mpr hd]
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have h1 : √2 ≤ 1 + √d := by linarith
    have h2 : √2 ^ 2 ≤ (1 + √d) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) h1
    linarith
  · intro hlt
    have h1 : 1 + √d < √2 := by linarith
    have h2 : (1 + √d) ^ 2 < √2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) h1
    linarith

/-- Classical ($\theta = 0$) critical scale parameter $\gamma_{c,0}$ of the Schnakenberg model. -/
def schnakenbergCriticalGamma0 (d β0 : ℝ) : ℝ :=
  homCriticalGamma0 d (schnakenbergJacobian0 β0)

theorem schnakenbergCriticalGamma0_def (d β0 : ℝ) :
    schnakenbergCriticalGamma0 d β0 = homCriticalGamma0 d (schnakenbergJacobian0 β0) := by rfl

/-- Classical ($\theta = 0$) critical domain length $L_{c,0} = \sqrt{\gamma_{c,0}}$ of the
Schnakenberg model. -/
def schnakenbergCriticalLength0 (d β0 : ℝ) : ℝ :=
  criticalDomainLength (schnakenbergCriticalGamma0 d β0)

theorem schnakenbergCriticalLength0_def (d β0 : ℝ) :
    schnakenbergCriticalLength0 d β0 = criticalDomainLength (schnakenbergCriticalGamma0 d β0) := by
  rfl

/-- Strict positivity of `schnakenbergCriticalGamma0 d β0` inside `InSchnakenbergTuringRegion`. -/
theorem schnakenbergCriticalGamma0_pos {d β0 : ℝ} (h : InSchnakenbergTuringRegion d β0) :
    0 < schnakenbergCriticalGamma0 d β0 :=
  homCriticalGamma0_pos ((inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β0).mp h)

/-- Strict positivity of `schnakenbergCriticalLength0 d β0` inside `InSchnakenbergTuringRegion`. -/
theorem schnakenbergCriticalLength0_pos {d β0 : ℝ} (h : InSchnakenbergTuringRegion d β0) :
    0 < schnakenbergCriticalLength0 d β0 :=
  criticalDomainLength_pos (schnakenbergCriticalGamma0_pos h)

/-- At $\gamma = \gamma_{c,0}$, the fundamental Schnakenberg modal matrix has zero determinant. -/
theorem det_schnakenbergModeMatrix_one_schnakenbergCriticalGamma0 {d β0 : ℝ}
    (h : InSchnakenbergTuringRegion d β0) :
    (schnakenbergModeMatrix d (schnakenbergCriticalGamma0 d β0) β0 1).det = 0 := by
  rw [schnakenbergModeMatrix_def, schnakenbergDiff_def, schnakenbergCriticalGamma0_def]
  exact det_neumannModeMatrix_one_homCriticalGamma0
    ((inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β0).mp h)

/-- Inside `InSchnakenbergTuringRegion d β0`, `schnakenbergCriticalGamma0 d β0` is the exact
critical scale parameter of the homogeneous Schnakenberg model. -/
theorem isCriticalScaleParam_schnakenbergCriticalGamma0 {d β0 : ℝ}
    (h : InSchnakenbergTuringRegion d β0) :
    IsCriticalScaleParam
      (IsHomModalStable d (schnakenbergJacobian0 β0))
      (IsHomModalTuringUnstable d (schnakenbergJacobian0 β0))
      (schnakenbergCriticalGamma0 d β0) :=
  isCriticalScaleParam_homCriticalGamma0
    ((inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β0).mp h)

/-- Strict decrease of $\gamma_{c,0}$ with respect to $\beta_0$ across the Schnakenberg Turing
interval. -/
theorem strictAntiOn_schnakenbergCriticalGamma0 {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (schnakenbergCriticalGamma0 d) (Ioo ((1 + √d) ^ 2 / 2) 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : InTwoSpeciesTuringRegion d (schnakenbergJacobian0 β₁) :=
    (inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β₁).mp ⟨hd, hβ₁.2, hβ₁.1⟩
  have h2 : InTwoSpeciesTuringRegion d (schnakenbergJacobian0 β₂) :=
    (inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β₂).mp ⟨hd, hβ₂.2, hβ₂.1⟩
  rw [schnakenbergCriticalGamma0_def, schnakenbergCriticalGamma0_def,
    homCriticalGamma0_eq_div_add h1, homCriticalGamma0_eq_div_add h2]
  simp only [schnakenbergJacobian0_zero_zero, schnakenbergJacobian0_one_one,
    det_schnakenbergJacobian0, mul_neg, mul_one]
  have hc : 0 < 2 * d * π ^ 2 := mul_pos (mul_pos (by norm_num) hd) (sq_pos_of_pos Real.pi_pos)
  have hsq : √(4 * d) = 2 * √d := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hu : √(4 * d) < -d + (2 * β₁ - 1) := by
    have hd_sq : √d ^ 2 = d := Real.sq_sqrt hd.le
    rw [hsq]
    nlinarith [hβ₁.1]
  exact div_add_sqrt_sq_sub_lt hc (by positivity) hu (by linarith)

/-- Strict decrease of $L_{c,0}$ with respect to $\beta_0$ across the Schnakenberg Turing
interval. -/
theorem strictAntiOn_schnakenbergCriticalLength0 {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (schnakenbergCriticalLength0 d) (Ioo ((1 + √d) ^ 2 / 2) 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hγ₂_pos : 0 < schnakenbergCriticalGamma0 d β₂ :=
    schnakenbergCriticalGamma0_pos ⟨hd, hβ₂.2, hβ₂.1⟩
  exact Real.sqrt_lt_sqrt hγ₂_pos.le (strictAntiOn_schnakenbergCriticalGamma0 hd hβ₁ hβ₂ hlt)

/-- Strictly negative derivative $\partial_{\beta_0} L_{c,0}(d, \beta_0) < 0$ at every point
$\beta_0$ of the Schnakenberg Turing interval. -/
theorem deriv_schnakenbergCriticalLength0_neg {d β0 : ℝ} (hd : 0 < d)
    (hβ0 : β0 ∈ Ioo ((1 + √d) ^ 2 / 2) 1) :
    deriv (schnakenbergCriticalLength0 d) β0 < 0 := by
  let σ : ℝ → ℝ := fun β ↦ 2 * β - 1 - d
  let c : ℝ := 2 * d * π ^ 2
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) hd) (sq_pos_of_pos Real.pi_pos)
  have h2 : InTwoSpeciesTuringRegion d (schnakenbergJacobian0 β0) :=
    (inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β0).mp ⟨hd, hβ0.2, hβ0.1⟩
  obtain ⟨hS_pos, hdisc_pos, _⟩ := turing_discriminant_bounds h2
  have hσ_eq : d * schnakenbergJacobian0 β0 0 0 + schnakenbergJacobian0 β0 1 1 = σ β0 := by
    simp [σ]; ring
  have hσ_pos : 0 < σ β0 := by rwa [← hσ_eq]
  have ha_pos : 0 < σ β0 ^ 2 - 4 * d := by
    rw [← hσ_eq]
    simpa [det_schnakenbergJacobian0] using hdisc_pos
  have hσ_deriv : HasDerivAt σ 2 β0 := by
    refine (((hasDerivAt_id β0).const_mul 2).sub_const 1 |>.sub_const d).congr_deriv ?_
    ring
  have hEq : schnakenbergCriticalLength0 d =ᶠ[𝓝 β0]
      fun β ↦ √(c / (σ β + √(σ β ^ 2 - 4 * d))) := by
    filter_upwards [Ioo_mem_nhds hβ0.1 hβ0.2] with β hβ
    have hβ_turing : InTwoSpeciesTuringRegion d (schnakenbergJacobian0 β) :=
      (inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion d β).mp ⟨hd, hβ.2, hβ.1⟩
    rw [schnakenbergCriticalLength0_def, criticalDomainLength_apply,
      schnakenbergCriticalGamma0_def, homCriticalGamma0_eq_div_add hβ_turing]
    simp only [schnakenbergJacobian0_zero_zero, schnakenbergJacobian0_one_one,
      det_schnakenbergJacobian0, mul_one, c, σ]
    congr 3 <;> ring
  have hd_main := (hasDerivAt_sqrt_div_add_sqrt_sq_sub hc_pos ha_pos hσ_pos hσ_deriv
    |>.congr_of_eventuallyEq hEq).deriv
  rw [hd_main]
  have hnum_pos : 0 < √(c / (σ β0 + √(σ β0 ^ 2 - 4 * d))) :=
    Real.sqrt_pos.mpr (div_pos hc_pos (add_pos hσ_pos (Real.sqrt_pos.mpr ha_pos)))
  have hden_pos : 0 < 2 * √(σ β0 ^ 2 - 4 * d) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr ha_pos)
  have hfrac_pos : 0 < √(c / (σ β0 + √(σ β0 ^ 2 - 4 * d))) / (2 * √(σ β0 ^ 2 - 4 * d)) :=
    div_pos hnum_pos hden_pos
  linarith

private lemma sqrt_one_fortieth_bounds :
    (79 / 500 : ℝ) < √(1 / 40) ∧ √(1 / 40) < (1 / 6 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 79 / 500)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Benchmark parameter $(d, \beta_0) = (1/40, 4/5)$ lies inside `InSchnakenbergTuringRegion`. -/
theorem inSchnakenbergTuringRegion_four_fifths :
    InSchnakenbergTuringRegion (1 / 40) (4 / 5) := by
  have hhi := sqrt_one_fortieth_bounds.2
  have hpos : 0 ≤ √(1 / 40 : ℝ) := Real.sqrt_nonneg _
  rw [inSchnakenbergTuringRegion_iff]
  exact ⟨by norm_num, by norm_num, by nlinarith⟩

/-- Benchmark parameter $(d, \beta_0) = (1/40, 9/10)$ lies inside `InSchnakenbergTuringRegion`. -/
theorem inSchnakenbergTuringRegion_nine_tenths :
    InSchnakenbergTuringRegion (1 / 40) (9 / 10) := by
  have hhi := sqrt_one_fortieth_bounds.2
  have hpos : 0 ≤ √(1 / 40 : ℝ) := Real.sqrt_nonneg _
  rw [inSchnakenbergTuringRegion_iff]
  exact ⟨by norm_num, by norm_num, by nlinarith⟩

/-- Concrete decrease check: $L_{c,0}(1/40, 9/10) < L_{c,0}(1/40, 4/5)$. -/
theorem schnakenbergCriticalLength0_nine_tenths_lt_four_fifths :
    schnakenbergCriticalLength0 (1 / 40) (9 / 10) <
      schnakenbergCriticalLength0 (1 / 40) (4 / 5) := by
  have h45 := inSchnakenbergTuringRegion_four_fifths
  have h910 := inSchnakenbergTuringRegion_nine_tenths
  exact strictAntiOn_schnakenbergCriticalLength0 (by norm_num)
    ⟨h45.2.2, h45.2.1⟩ ⟨h910.2.2, h910.2.1⟩ (by norm_num)

/-- At the benchmark parameters $(d, \beta_0) = (1/40, 4/5)$, the classical critical domain length
satisfies $L_{c,0} < 1$ (and $\gamma_{c,0} < 1$), consistent with $\gamma = 1$ lying in the
unstable regime. -/
theorem schnakenbergCriticalLength0_four_fifths_lt_one :
    schnakenbergCriticalGamma0 (1 / 40) (4 / 5) < 1 ∧
      schnakenbergCriticalLength0 (1 / 40) (4 / 5) < 1 := by
  have h45 := inSchnakenbergTuringRegion_four_fifths
  have h2 := (inSchnakenbergTuringRegion_iff_inTwoSpeciesTuringRegion (1 / 40) (4 / 5)).mp h45
  have hγ_pos : 0 < schnakenbergCriticalGamma0 (1 / 40) (4 / 5) :=
    schnakenbergCriticalGamma0_pos h45
  have hγ_lt : schnakenbergCriticalGamma0 (1 / 40) (4 / 5) < 1 := by
    rw [schnakenbergCriticalGamma0_def, homCriticalGamma0_eq_div_add h2]
    simp only [schnakenbergJacobian0_zero_zero, schnakenbergJacobian0_one_one,
      det_schnakenbergJacobian0, mul_neg, mul_one]
    have hrt_gt :
        (19 / 40 : ℝ) < √(((1 / 40 : ℝ) * -1 + (2 * (4 / 5) - 1)) ^ 2 - 4 * (1 / 40)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 40)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
    have hpi_pos : 0 < π := Real.pi_pos
    have hpi2_hi : π ^ 2 < 10 := by nlinarith
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨hγ_lt, ?_⟩
  rw [schnakenbergCriticalLength0_def, criticalDomainLength_apply]
  conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt hγ_pos.le hγ_lt

end SchnakenbergCriticalLength

section GiererMeinhardtCriticalLength

/-- Classical Turing parameter region for the homogeneous Gierer–Meinhardt system:
$d > 0$, $b > 0$, $a_0 > -1$, $b(1 - a_0) < a_0 + 1$, and
$1 + 2\sqrt{d b} < \frac{d b (1 - a_0)}{a_0 + 1}$. -/
def InGiererMeinhardtTuringRegion (d b a0 : ℝ) : Prop :=
  0 < d ∧ 0 < b ∧ -1 < a0 ∧ b * (1 - a0) < a0 + 1 ∧
    1 + 2 * √(d * b) < d * b * (1 - a0) / (a0 + 1)

theorem inGiererMeinhardtTuringRegion_def (d b a0 : ℝ) :
    InGiererMeinhardtTuringRegion d b a0 =
      (0 < d ∧ 0 < b ∧ -1 < a0 ∧ b * (1 - a0) < a0 + 1 ∧
        1 + 2 * √(d * b) < d * b * (1 - a0) / (a0 + 1)) := by rfl

@[simp, grind =]
theorem inGiererMeinhardtTuringRegion_iff (d b a0 : ℝ) :
    InGiererMeinhardtTuringRegion d b a0 ↔
      0 < d ∧ 0 < b ∧ -1 < a0 ∧ b * (1 - a0) < a0 + 1 ∧
        1 + 2 * √(d * b) < d * b * (1 - a0) / (a0 + 1) := by rfl

/-- Under the physical positive-activator condition $a_0 > -1$, `InGiererMeinhardtTuringRegion d b
a0` is equivalent to `InTwoSpeciesTuringRegion d (giererMeinhardtJacobian0 b a0)`. -/
theorem inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion {d b a0 : ℝ}
    (ha0 : -1 < a0) :
    InGiererMeinhardtTuringRegion d b a0 ↔
      InTwoSpeciesTuringRegion d (giererMeinhardtJacobian0 b a0) := by
  have ha0_ne : a0 + 1 ≠ 0 := by linarith
  rw [inGiererMeinhardtTuringRegion_iff, inTwoSpeciesTuringRegion_iff,
    trace_giererMeinhardtJacobian0_lt_zero_iff ha0]
  constructor
  · rintro ⟨hd, hb, _, htr, hS⟩
    rw [det_giererMeinhardtJacobian0 hb.ne' ha0_ne, giererMeinhardtJacobian0_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨hd, htr, hb, ?_⟩
    have hmul : d * (b * (1 - a0) / (a0 + 1)) + -1 = d * b * (1 - a0) / (a0 + 1) - 1 := by ring
    linarith
  · rintro ⟨hd, htr, hdet, hS⟩
    have hb_ne : b ≠ 0 := by
      intro hb0
      subst hb0
      rw [giererMeinhardtJacobian0_def, Matrix.det_fin_two_of] at hdet
      simp at hdet
    rw [det_giererMeinhardtJacobian0 hb_ne ha0_ne] at hdet hS
    rw [giererMeinhardtJacobian0_def] at hS
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hS
    have hmul : d * (b * (1 - a0) / (a0 + 1)) + -1 = d * b * (1 - a0) / (a0 + 1) - 1 := by ring
    exact ⟨hd, hdet, ha0, htr, by linarith⟩

/-- For fixed $d, b \in \mathbb{R}$, `{a0 | InGiererMeinhardtTuringRegion d b a0}` is open. -/
theorem isOpen_giererMeinhardtTuringRegion (d b : ℝ) :
    IsOpen {a0 : ℝ | InGiererMeinhardtTuringRegion d b a0} := by
  have hEq : {a0 : ℝ | InGiererMeinhardtTuringRegion d b a0} =
      {a0 : ℝ | 0 < d} ∩ {a0 : ℝ | 0 < b} ∩ {a0 : ℝ | -1 < a0} ∩
        {a0 : ℝ | b * (1 - a0) < a0 + 1} ∩
        {a0 : ℝ | (1 + 2 * √(d * b)) * (a0 + 1) < d * b * (1 - a0)} := by
    ext a0
    simp only [mem_inter_iff, mem_ofPred_eq, inGiererMeinhardtTuringRegion_iff]
    refine ⟨fun ⟨hd, hb, ha0, htr, hS⟩ ↦ ⟨⟨⟨⟨hd, hb⟩, ha0⟩, htr⟩, ?_⟩,
      fun ⟨⟨⟨⟨hd, hb⟩, ha0⟩, htr⟩, hlin⟩ ↦ ⟨hd, hb, ha0, htr, ?_⟩⟩
    · exact (lt_div_iff₀ (by linarith)).mp hS
    · exact (lt_div_iff₀ (by linarith)).mpr hlin
  rw [hEq]
  refine ((((isOpen_const.inter isOpen_const).inter
    (isOpen_lt continuous_const continuous_id)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))).inter
    (isOpen_lt (by fun_prop) (by fun_prop)))

/-- Classical ($\theta = 0$) critical scale parameter $\gamma_{c,0}$ of the Gierer–Meinhardt
model. -/
def giererMeinhardtCriticalGamma0 (d b a0 : ℝ) : ℝ :=
  homCriticalGamma0 d (giererMeinhardtJacobian0 b a0)

theorem giererMeinhardtCriticalGamma0_def (d b a0 : ℝ) :
    giererMeinhardtCriticalGamma0 d b a0 = homCriticalGamma0 d (giererMeinhardtJacobian0 b a0) := by
  rfl

/-- Classical ($\theta = 0$) critical domain length $L_{c,0} = \sqrt{\gamma_{c,0}}$ of the
Gierer–Meinhardt model. -/
def giererMeinhardtCriticalLength0 (d b a0 : ℝ) : ℝ :=
  criticalDomainLength (giererMeinhardtCriticalGamma0 d b a0)

theorem giererMeinhardtCriticalLength0_def (d b a0 : ℝ) :
    giererMeinhardtCriticalLength0 d b a0 =
      criticalDomainLength (giererMeinhardtCriticalGamma0 d b a0) := by rfl

/-- Strict positivity of `giererMeinhardtCriticalGamma0 d b a0` inside
`InGiererMeinhardtTuringRegion`. -/
theorem giererMeinhardtCriticalGamma0_pos {d b a0 : ℝ}
    (h : InGiererMeinhardtTuringRegion d b a0) :
    0 < giererMeinhardtCriticalGamma0 d b a0 :=
  homCriticalGamma0_pos
    ((inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion h.2.2.1).mp h)

/-- Strict positivity of `giererMeinhardtCriticalLength0 d b a0` inside
`InGiererMeinhardtTuringRegion`. -/
theorem giererMeinhardtCriticalLength0_pos {d b a0 : ℝ}
    (h : InGiererMeinhardtTuringRegion d b a0) :
    0 < giererMeinhardtCriticalLength0 d b a0 :=
  criticalDomainLength_pos (giererMeinhardtCriticalGamma0_pos h)

/-- At $\gamma = \gamma_{c,0}$, the fundamental Gierer–Meinhardt modal matrix has zero
determinant. -/
theorem det_giererMeinhardtModeMatrix_one_giererMeinhardtCriticalGamma0 {d b a0 : ℝ}
    (h : InGiererMeinhardtTuringRegion d b a0) :
    (giererMeinhardtModeMatrix d (giererMeinhardtCriticalGamma0 d b a0) b a0 1).det = 0 := by
  rw [giererMeinhardtModeMatrix_def, giererMeinhardtDiff_def, giererMeinhardtCriticalGamma0_def]
  exact det_neumannModeMatrix_one_homCriticalGamma0
    ((inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion h.2.2.1).mp h)

/-- Inside `InGiererMeinhardtTuringRegion d b a0`, `giererMeinhardtCriticalGamma0 d b a0` is the
exact critical scale parameter of the homogeneous Gierer–Meinhardt model. -/
theorem isCriticalScaleParam_giererMeinhardtCriticalGamma0 {d b a0 : ℝ}
    (h : InGiererMeinhardtTuringRegion d b a0) :
    IsCriticalScaleParam
      (IsHomModalStable d (giererMeinhardtJacobian0 b a0))
      (IsHomModalTuringUnstable d (giererMeinhardtJacobian0 b a0))
      (giererMeinhardtCriticalGamma0 d b a0) :=
  isCriticalScaleParam_homCriticalGamma0
    ((inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion h.2.2.1).mp h)

private lemma giererMeinhardt_sigma_eq {d b a0 : ℝ} (ha0 : a0 + 1 ≠ 0) :
    d * giererMeinhardtJacobian0 b a0 0 0 + giererMeinhardtJacobian0 b a0 1 1 =
      2 * d * b / (a0 + 1) - d * b - 1 := by
  rw [giererMeinhardtJacobian0_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [ha0]
  ring

/-- Reverse parameter monotonicity: $\gamma_{c,0}$ is strictly increasing with respect to the
activator production rate $a_0$ across the Gierer–Meinhardt Turing region. -/
theorem strictMonoOn_giererMeinhardtCriticalGamma0 (d b : ℝ) :
    StrictMonoOn (giererMeinhardtCriticalGamma0 d b)
      {a0 : ℝ | InGiererMeinhardtTuringRegion d b a0} := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have h1 := (inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion ha₁.2.2.1).mp ha₁
  have h2 := (inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion ha₂.2.2.1).mp ha₂
  have ha₁_pos : 0 < a₁ + 1 := by linarith [ha₁.2.2.1]
  have ha₂_pos : 0 < a₂ + 1 := by linarith [ha₂.2.2.1]
  rw [giererMeinhardtCriticalGamma0_def, giererMeinhardtCriticalGamma0_def,
    homCriticalGamma0_eq_div_add h1, homCriticalGamma0_eq_div_add h2,
    det_giererMeinhardtJacobian0 ha₁.2.1.ne' ha₁_pos.ne',
    det_giererMeinhardtJacobian0 ha₂.2.1.ne' ha₂_pos.ne',
    giererMeinhardt_sigma_eq ha₁_pos.ne', giererMeinhardt_sigma_eq ha₂_pos.ne']
  have hc : 0 < 2 * d * π ^ 2 :=
    mul_pos (mul_pos (by norm_num) ha₁.1) (sq_pos_of_pos Real.pi_pos)
  have hdb_pos : 0 < 2 * d * b := mul_pos (mul_pos (by norm_num) ha₁.1) ha₁.2.1
  have hdiv_lt : 2 * d * b / (a₂ + 1) < 2 * d * b / (a₁ + 1) :=
    div_lt_div_of_pos_left hdb_pos ha₁_pos (by linarith)
  have hrt4 : √(4 * d * b) = 2 * √(d * b) := by
    rw [show 4 * d * b = 4 * (d * b) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hu : √(4 * d * b) < 2 * d * b / (a₂ + 1) - d * b - 1 := by
    have hS₂ := ha₂.2.2.2.2
    have hId : d * b * (1 - a₂) / (a₂ + 1) = 2 * d * b / (a₂ + 1) - d * b := by
      field_simp [ha₂_pos.ne']
      ring
    rw [hrt4]
    linarith
  have ha_nonneg : 0 ≤ 4 * d * b := mul_nonneg (mul_nonneg (by norm_num) ha₁.1.le) ha₁.2.1.le
  exact div_add_sqrt_sq_sub_lt hc ha_nonneg hu (by linarith)

/-- Reverse parameter monotonicity: the critical domain length $L_{c,0}$ is strictly increasing
with respect to $a_0$ across the Gierer–Meinhardt Turing region. -/
theorem strictMonoOn_giererMeinhardtCriticalLength0 (d b : ℝ) :
    StrictMonoOn (giererMeinhardtCriticalLength0 d b)
      {a0 : ℝ | InGiererMeinhardtTuringRegion d b a0} := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hγ₁_pos : 0 < giererMeinhardtCriticalGamma0 d b a₁ :=
    giererMeinhardtCriticalGamma0_pos ha₁
  exact Real.sqrt_lt_sqrt hγ₁_pos.le
    (strictMonoOn_giererMeinhardtCriticalGamma0 d b ha₁ ha₂ hlt)

/-- Strictly positive derivative $\partial_{a_0} L_{c,0}(d, b, a_0) > 0$ at every point $a_0$ in
the Gierer–Meinhardt Turing region. -/
theorem deriv_giererMeinhardtCriticalLength0_pos {d b a0 : ℝ}
    (h : InGiererMeinhardtTuringRegion d b a0) :
    0 < deriv (giererMeinhardtCriticalLength0 d b) a0 := by
  let σ : ℝ → ℝ := fun a ↦ 2 * d * b / (a + 1) - d * b - 1
  let c : ℝ := 2 * d * π ^ 2
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) h.1) (sq_pos_of_pos Real.pi_pos)
  have h2 := (inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion h.2.2.1).mp h
  obtain ⟨hS_pos, hdisc_pos, _⟩ := turing_discriminant_bounds h2
  have ha0_pos : 0 < a0 + 1 := by linarith [h.2.2.1]
  have hσ_eq : d * giererMeinhardtJacobian0 b a0 0 0 + giererMeinhardtJacobian0 b a0 1 1 =
      σ a0 := giererMeinhardt_sigma_eq ha0_pos.ne'
  have hσ_pos : 0 < σ a0 := by rwa [← hσ_eq]
  have ha_pos : 0 < σ a0 ^ 2 - 4 * d * b := by
    rw [← hσ_eq]
    simpa [det_giererMeinhardtJacobian0 h.2.1.ne' ha0_pos.ne'] using hdisc_pos
  have hσ_deriv : HasDerivAt σ (-(2 * d * b / (a0 + 1) ^ 2)) a0 := by
    have h_add : HasDerivAt (fun a : ℝ ↦ a + 1) 1 a0 := (hasDerivAt_id a0).add_const 1
    have h_inv : HasDerivAt (fun a : ℝ ↦ (a + 1)⁻¹) (-(1 / (a0 + 1) ^ 2)) a0 := by
      refine (h_add.inv ha0_pos.ne').congr_deriv ?_
      ring
    have h_mul : HasDerivAt (fun a : ℝ ↦ 2 * d * b * (a + 1)⁻¹)
        (-(2 * d * b / (a0 + 1) ^ 2)) a0 := by
      refine (h_inv.const_mul (2 * d * b)).congr_deriv ?_
      ring
    have h_div : HasDerivAt (fun a : ℝ ↦ 2 * d * b / (a + 1))
        (-(2 * d * b / (a0 + 1) ^ 2)) a0 :=
      h_mul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a ↦ (div_eq_mul_inv (2 * d * b) (a + 1)).symm)
    exact (h_div.sub_const (d * b) |>.sub_const 1)
  have hEq : giererMeinhardtCriticalLength0 d b =ᶠ[𝓝 a0]
      fun a ↦ √(c / (σ a + √(σ a ^ 2 - 4 * d * b))) := by
    filter_upwards [(isOpen_giererMeinhardtTuringRegion d b).mem_nhds h] with a ha
    have ha_turing := (inGiererMeinhardtTuringRegion_iff_inTwoSpeciesTuringRegion ha.2.2.1).mp ha
    have ha1_ne : a + 1 ≠ 0 := by linarith [ha.2.2.1]
    rw [giererMeinhardtCriticalLength0_def, criticalDomainLength_apply,
      giererMeinhardtCriticalGamma0_def, homCriticalGamma0_eq_div_add ha_turing,
      det_giererMeinhardtJacobian0 ha.2.1.ne' ha1_ne, giererMeinhardt_sigma_eq ha1_ne]
  have hd_main := (hasDerivAt_sqrt_div_add_sqrt_sq_sub hc_pos ha_pos hσ_pos hσ_deriv
    |>.congr_of_eventuallyEq hEq).deriv
  rw [hd_main]
  have hnum_pos : 0 < √(c / (σ a0 + √(σ a0 ^ 2 - 4 * d * b))) :=
    Real.sqrt_pos.mpr (div_pos hc_pos (add_pos hσ_pos (Real.sqrt_pos.mpr ha_pos)))
  have hden_pos : 0 < 2 * √(σ a0 ^ 2 - 4 * d * b) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr ha_pos)
  have hfrac_pos : 0 < √(c / (σ a0 + √(σ a0 ^ 2 - 4 * d * b))) /
      (2 * √(σ a0 ^ 2 - 4 * d * b)) := div_pos hnum_pos hden_pos
  have hslope_pos : 0 < 2 * d * b / (a0 + 1) ^ 2 :=
    div_pos (mul_pos (mul_pos (by norm_num) h.1) h.2.1) (sq_pos_of_pos ha0_pos)
  have hprod_pos : 0 < (√(c / (σ a0 + √(σ a0 ^ 2 - 4 * d * b))) /
      (2 * √(σ a0 ^ 2 - 4 * d * b))) * (2 * d * b / (a0 + 1) ^ 2) :=
    mul_pos hfrac_pos hslope_pos
  linarith

private lemma sqrt_twenty_lt : √(20 : ℝ) < 9 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Default Gierer–Meinhardt benchmark $(d, b, a_0) = (20, 1, 1/10)$ lies inside
`InGiererMeinhardtTuringRegion`. -/
theorem inGiererMeinhardtTuringRegion_one_tenth :
    InGiererMeinhardtTuringRegion 20 1 (1 / 10) := by
  have hrt := sqrt_twenty_lt
  rw [inGiererMeinhardtTuringRegion_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [mul_one]
  linarith

/-- Benchmark $(d, b, a_0) = (20, 1, 1/5)$ lies inside `InGiererMeinhardtTuringRegion`. -/
theorem inGiererMeinhardtTuringRegion_one_fifth :
    InGiererMeinhardtTuringRegion 20 1 (1 / 5) := by
  have hrt := sqrt_twenty_lt
  rw [inGiererMeinhardtTuringRegion_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [mul_one]
  linarith

/-- Concrete reverse-monotonicity check: $L_{c,0}(20, 1, 1/10) < L_{c,0}(20, 1, 1/5)$. -/
theorem giererMeinhardtCriticalLength0_one_tenth_lt_one_fifth :
    giererMeinhardtCriticalLength0 20 1 (1 / 10) <
      giererMeinhardtCriticalLength0 20 1 (1 / 5) :=
  strictMonoOn_giererMeinhardtCriticalLength0 20 1
    inGiererMeinhardtTuringRegion_one_tenth inGiererMeinhardtTuringRegion_one_fifth (by norm_num)

end GiererMeinhardtCriticalLength

/-! ### 4. Local Turing persistence, decoupling gap analysis, and outside-Turing sharpness -/

section LocalPersistenceAndSharpness

private lemma exists_local_subinterval_of_cos_modulation {P : ℝ → Prop} (hopen : IsOpen {y | P y})
    {y₀ : ℝ} (hy₀ : P y₀) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ 1 ∧
      ∀ x ∈ Ioo x₁ x₂, P (y₀ * (1 + θ * Real.cos ((n : ℝ) * π * x))) := by
  let x₀ : ℝ := 1 / (2 * (n : ℝ))
  let f : ℝ → ℝ := fun x ↦ y₀ * (1 + θ * Real.cos ((n : ℝ) * π * x))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx₀_mem : x₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos one_pos (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  have hcos : Real.cos ((n : ℝ) * π * x₀) = 0 := by
    have harg : (n : ℝ) * π * x₀ = π / 2 := by
      dsimp [x₀]
      field_simp [hn_pos.ne']
    rw [harg, Real.cos_pi_div_two]
  have hf_x₀ : f x₀ = y₀ := by dsimp [f]; rw [hcos, mul_zero, add_zero, mul_one]
  have hcont : Continuous f := by fun_prop
  have hmem : x₀ ∈ f ⁻¹' {y | P y} := by change P (f x₀); rwa [hf_x₀]
  have hnhds : (f ⁻¹' {y | P y}) ∩ Ioo 0 1 ∈ 𝓝 x₀ :=
    ((hopen.preimage hcont).inter isOpen_Ioo).mem_nhds ⟨hmem, hx₀_mem⟩
  obtain ⟨l, u, hx₀_lu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  refine ⟨max 0 l, min 1 u, le_max_left 0 l, ?_, min_le_left 1 u, fun x hx ↦ ?_⟩
  · exact lt_trans (max_lt hx₀_mem.1 hx₀_lu.1) (lt_min hx₀_mem.2 hx₀_lu.2)
  · exact (hsub ⟨(le_max_right 0 l).trans_lt hx.1, hx.2.trans_le (min_le_right 1 u)⟩).1

/-- Persistence of a nonempty open local Turing subinterval in the Schnakenberg model: whenever the
homogeneous system ($\theta = 0$) lies in `InSchnakenbergTuringRegion d β0` and $n \ge 1$, for
every heterogeneity amplitude $\theta \in \mathbb{R}$ there exists a nonempty open subinterval
$(x_1, x_2) \subseteq [0, 1]$ on which $\beta(x)$ remains locally inside the classical Turing
region. -/
theorem exists_local_turing_subinterval_schnakenberg {d β0 : ℝ} {n : ℕ}
    (h : InSchnakenbergTuringRegion d β0) (hn : 1 ≤ n) (θ : ℝ) :
    ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ 1 ∧
      ∀ x ∈ Ioo x₁ x₂, InSchnakenbergTuringRegion d (schnakenbergBeta β0 θ n x) := by
  obtain ⟨x₁, x₂, hx₁, hlt, hx₂, hall⟩ :=
    exists_local_subinterval_of_cos_modulation (isOpen_schnakenbergTuringRegion d) h hn θ
  refine ⟨x₁, x₂, hx₁, hlt, hx₂, fun x hx ↦ ?_⟩
  rw [schnakenbergBeta_def]
  exact hall x hx

/-- Persistence of a nonempty open local Turing subinterval in the Gierer–Meinhardt model: whenever
`InGiererMeinhardtTuringRegion d b a0` holds and $n \ge 1$, for every heterogeneity amplitude
$\theta \in \mathbb{R}$ there exists a nonempty open subinterval $(x_1, x_2) \subseteq [0, 1]$ on
which $a(x)$ remains locally inside `InGiererMeinhardtTuringRegion d b`. -/
theorem exists_local_turing_subinterval_giererMeinhardt {d b a0 : ℝ} {n : ℕ}
    (h : InGiererMeinhardtTuringRegion d b a0) (hn : 1 ≤ n) (θ : ℝ) :
    ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ ≤ 1 ∧
      ∀ x ∈ Ioo x₁ x₂, InGiererMeinhardtTuringRegion d b (giererMeinhardtProd a0 θ n x) := by
  obtain ⟨x₁, x₂, hx₁, hlt, hx₂, hall⟩ :=
    exists_local_subinterval_of_cos_modulation (isOpen_giererMeinhardtTuringRegion d b) h hn θ
  refine ⟨x₁, x₂, hx₁, hlt, hx₂, fun x hx ↦ ?_⟩
  rw [giererMeinhardtProd_def]
  exact hall x hx

/-- Benchmark local excursion for $d = 1/40$, $\theta = 1/3$, and $n = 1$ at $\beta_0 = 4/5$ and
$\beta_0 = 9/10$: at $x = 0$ both profiles exceed $1$ (violating local diffusionless trace
stability), at $x = 1/2$ both profiles lie strictly inside the local Turing region, and at $x = 1$
both profiles drop strictly below the lower Turing instability threshold
$\frac{(1 + \sqrt{1/40})^2}{2}$. -/
theorem schnakenberg_local_excursion_benchmark_mode_one :
    (1 < schnakenbergBeta (4 / 5) (1 / 3) 1 0 ∧
      ¬ InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (4 / 5) (1 / 3) 1 0)) ∧
    (1 < schnakenbergBeta (9 / 10) (1 / 3) 1 0 ∧
      ¬ InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (9 / 10) (1 / 3) 1 0)) ∧
    InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (4 / 5) (1 / 3) 1 (1 / 2)) ∧
    InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (9 / 10) (1 / 3) 1 (1 / 2)) ∧
    (schnakenbergBeta (4 / 5) (1 / 3) 1 1 = 8 / 15 ∧
      schnakenbergBeta (4 / 5) (1 / 3) 1 1 < (1 + √(1 / 40)) ^ 2 / 2) ∧
    (schnakenbergBeta (9 / 10) (1 / 3) 1 1 = 3 / 5 ∧
      schnakenbergBeta (9 / 10) (1 / 3) 1 1 < (1 + √(1 / 40)) ^ 2 / 2) := by
  have hlo := sqrt_one_fortieth_bounds.1
  have hmid : (1 : ℝ) * π * (1 / 2) = π / 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hgt : 1 < schnakenbergBeta (4 / 5) (1 / 3) 1 0 := by
      rw [schnakenbergBeta_def]
      simp [Real.cos_zero]
      norm_num
    exact ⟨hgt, fun h ↦ h.2.1.not_gt hgt⟩
  · have hgt : 1 < schnakenbergBeta (9 / 10) (1 / 3) 1 0 := by
      rw [schnakenbergBeta_def]
      simp [Real.cos_zero]
      norm_num
    exact ⟨hgt, fun h ↦ h.2.1.not_gt hgt⟩
  · rw [schnakenbergBeta_def]
    simp only [Nat.cast_one, hmid, Real.cos_pi_div_two, mul_zero, add_zero, mul_one]
    exact inSchnakenbergTuringRegion_four_fifths
  · rw [schnakenbergBeta_def]
    simp only [Nat.cast_one, hmid, Real.cos_pi_div_two, mul_zero, add_zero, mul_one]
    exact inSchnakenbergTuringRegion_nine_tenths
  · have heq : schnakenbergBeta (4 / 5) (1 / 3) 1 1 = 8 / 15 := by
      rw [schnakenbergBeta_def]
      simp [Real.cos_pi]
      norm_num
    refine ⟨heq, ?_⟩
    rw [heq]
    nlinarith
  · have heq : schnakenbergBeta (9 / 10) (1 / 3) 1 1 = 3 / 5 := by
      rw [schnakenbergBeta_def]
      simp [Real.cos_pi]
      norm_num
    refine ⟨heq, ?_⟩
    rw [heq]
    nlinarith

/-- Two-interval local Turing structure and strict central decoupling-gap inclusion at $d = 1/40$,
$\theta = 1/3$, $n = 2$ comparing $\beta_0 = 4/5$ and $\beta_0 = 9/10$: both profiles lie locally
in the Turing region at $x = 1/4$ and $x = 3/4$ on either side of the central trough $x = 1/2$,
both drop out of the Turing region at $x = 1/2$, and the central sub-threshold decoupling zone
$\{x \in [0, 1] \mid \beta(x) \le \frac{(1 + \sqrt{1/40})^2}{2}\}$ for $\beta_0 = 9/10$ is a
strict subset of that for $\beta_0 = 4/5$ (witnessed at $x = 1/3$, where $\beta_{9/10}(1/3) = 3/4$
is still locally Turing-unstable while $\beta_{4/5}(1/3) = 2/3$ has already entered the gap). -/
theorem schnakenberg_decoupling_gap_strict_subset_mode_two :
    InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (4 / 5) (1 / 3) 2 (1 / 4)) ∧
    InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (4 / 5) (1 / 3) 2 (3 / 4)) ∧
    InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (9 / 10) (1 / 3) 2 (1 / 4)) ∧
    InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (9 / 10) (1 / 3) 2 (3 / 4)) ∧
    ¬ InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (4 / 5) (1 / 3) 2 (1 / 2)) ∧
    ¬ InSchnakenbergTuringRegion (1 / 40) (schnakenbergBeta (9 / 10) (1 / 3) 2 (1 / 2)) ∧
    {x ∈ Icc (0 : ℝ) 1 | schnakenbergBeta (9 / 10) (1 / 3) 2 x ≤ (1 + √(1 / 40)) ^ 2 / 2} ⊂
      {x ∈ Icc (0 : ℝ) 1 | schnakenbergBeta (4 / 5) (1 / 3) 2 x ≤ (1 + √(1 / 40)) ^ 2 / 2} := by
  obtain ⟨hlo, hhi⟩ := sqrt_one_fortieth_bounds
  have hpos_rt : 0 ≤ √(1 / 40 : ℝ) := Real.sqrt_nonneg _
  have h14 : ((2 : ℕ) : ℝ) * π * (1 / 4) = π / 2 := by norm_num; ring
  have h34 : ((2 : ℕ) : ℝ) * π * (3 / 4) = π / 2 + π := by norm_num; ring
  have h12 : ((2 : ℕ) : ℝ) * π * (1 / 2) = π := by norm_num; ring
  have hcos34 : Real.cos (((2 : ℕ) : ℝ) * π * (3 / 4)) = 0 := by
    rw [h34, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [schnakenbergBeta_def, h14, Real.cos_pi_div_two]
    simpa using inSchnakenbergTuringRegion_four_fifths
  · rw [schnakenbergBeta_def, hcos34]
    simpa using inSchnakenbergTuringRegion_four_fifths
  · rw [schnakenbergBeta_def, h14, Real.cos_pi_div_two]
    simpa using inSchnakenbergTuringRegion_nine_tenths
  · rw [schnakenbergBeta_def, hcos34]
    simpa using inSchnakenbergTuringRegion_nine_tenths
  · intro h
    have hval : schnakenbergBeta (4 / 5) (1 / 3) 2 (1 / 2) = 8 / 15 := by
      rw [schnakenbergBeta_def, h12, Real.cos_pi]
      norm_num
    have hgt := h.2.2
    rw [hval] at hgt
    nlinarith
  · intro h
    have hval : schnakenbergBeta (9 / 10) (1 / 3) 2 (1 / 2) = 3 / 5 := by
      rw [schnakenbergBeta_def, h12, Real.cos_pi]
      norm_num
    have hgt := h.2.2
    rw [hval] at hgt
    nlinarith
  · refine ssubset_iff_subset_not_subset.mpr ⟨fun x ⟨hx_mem, hx_le⟩ ↦ ⟨hx_mem, ?_⟩, fun hsub ↦ ?_⟩
    · set c : ℝ := Real.cos (((2 : ℕ) : ℝ) * π * x)
      have hcos_ge : -1 ≤ c := Real.neg_one_le_cos _
      have hlt : schnakenbergBeta (4 / 5) (1 / 3) 2 x < schnakenbergBeta (9 / 10) (1 / 3) 2 x := by
        rw [schnakenbergBeta_def, schnakenbergBeta_def]
        change (4 / 5 : ℝ) * (1 + 1 / 3 * c) < (9 / 10 : ℝ) * (1 + 1 / 3 * c)
        linarith
      exact hlt.le.trans hx_le
    · have hcos13 : Real.cos (((2 : ℕ) : ℝ) * π * (1 / 3)) = -(1 / 2) := by
        have harg : ((2 : ℕ) : ℝ) * π * (1 / 3) = π - π / 3 := by norm_num; ring
        rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      have h45_mem : (1 / 3 : ℝ) ∈ {x ∈ Icc (0 : ℝ) 1 |
          schnakenbergBeta (4 / 5) (1 / 3) 2 x ≤ (1 + √(1 / 40)) ^ 2 / 2} := by
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rw [schnakenbergBeta_def, hcos13]
        nlinarith
      have h910_le := (hsub h45_mem).2
      rw [schnakenbergBeta_def, hcos13] at h910_le
      nlinarith

/-- Strictly outside the Schnakenberg Turing region ($0 < d$, $\beta_0 < 1$, and
$\beta_0 < \frac{(1 + \sqrt{d})^2}{2}$), every Neumann modal matrix $\mathsf{A}_m$ has strictly
positive determinant for every scale parameter $\gamma > 0$. -/
theorem det_schnakenbergModeMatrix_pos_outside_turing {d γ β0 : ℝ} (hd : 0 < d) (hγ : 0 < γ)
    (hβ0 : β0 < (1 + √d) ^ 2 / 2) (m : ℕ) :
    0 < (schnakenbergModeMatrix d γ β0 m).det := by
  rw [det_schnakenbergModeMatrix]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, add_zero]
    exact sq_pos_of_pos hγ
  · let k2 : ℝ := ((m : ℝ) * π) ^ 2
    have hk2_pos : 0 < k2 :=
      sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) Real.pi_pos)
    have hsq : √d ^ 2 = d := Real.sq_sqrt hd.le
    have hgap : 0 < 2 * √d - (2 * β0 - 1 - d) := by nlinarith
    have hpos_term : 0 < (2 * √d - (2 * β0 - 1 - d)) * k2 * γ :=
      mul_pos (mul_pos hgap hk2_pos) hγ
    have hnonneg_sq : 0 ≤ (γ - √d * k2) ^ 2 := sq_nonneg _
    change 0 < γ ^ 2 - (2 * β0 - 1 - d) * k2 * γ + d * ((m : ℝ) * π) ^ 4
    have hk4 : ((m : ℝ) * π) ^ 4 = k2 ^ 2 := by dsimp [k2]; ring
    rw [hk4]
    nlinarith

/-- Strictly outside the Schnakenberg Turing region, the uniform base state is modally stable for
every scale parameter $\gamma > 0$. -/
theorem isHomModalStable_schnakenberg_outside_turing {d β0 : ℝ} (hd : 0 < d) (hβ1 : β0 < 1)
    (hβ0 : β0 < (1 + √d) ^ 2 / 2) {γ : ℝ} (hγ : 0 < γ) :
    IsHomModalStable d (schnakenbergJacobian0 β0) γ := by
  rw [isHomModalStable_iff]
  intro m
  rw [← schnakenbergDiff_def d, ← schnakenbergModeMatrix_def d γ β0 m,
    forall_schnakenbergModeMatrix_neg_re_iff hd.le hγ hβ1 m]
  exact det_schnakenbergModeMatrix_pos_outside_turing hd hγ hβ0 m

/-- On the entire complement $0 \le d$, $\beta_0 \le \frac{(1 + \sqrt{d})^2}{2}$ (including the
boundary curve $\beta_0 = \frac{(1 + \sqrt{d})^2}{2}$), every modal determinant is nonnegative for
all $\gamma > 0$. -/
theorem det_schnakenbergModeMatrix_nonneg_of_le_turing_threshold {d γ β0 : ℝ} (hd : 0 ≤ d)
    (hγ : 0 < γ) (hβ0 : β0 ≤ (1 + √d) ^ 2 / 2) (m : ℕ) :
    0 ≤ (schnakenbergModeMatrix d γ β0 m).det := by
  rw [det_schnakenbergModeMatrix]
  let k2 : ℝ := ((m : ℝ) * π) ^ 2
  have hk2_nonneg : 0 ≤ k2 := sq_nonneg _
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hgap : 0 ≤ 2 * √d - (2 * β0 - 1 - d) := by nlinarith
  have hnonneg_term : 0 ≤ (2 * √d - (2 * β0 - 1 - d)) * k2 * γ :=
    mul_nonneg (mul_nonneg hgap hk2_nonneg) hγ.le
  have hnonneg_sq : 0 ≤ (γ - √d * k2) ^ 2 := sq_nonneg _
  change 0 ≤ γ ^ 2 - (2 * β0 - 1 - d) * k2 * γ + d * ((m : ℝ) * π) ^ 4
  have hk4 : ((m : ℝ) * π) ^ 4 = k2 ^ 2 := by dsimp [k2]; ring
  rw [hk4]
  nlinarith

/-- Sharpness outside the Schnakenberg Turing region: whenever $d \ge 0$, $\beta_0 < 1$, and
$\beta_0 \le \frac{(1 + \sqrt{d})^2}{2}$, no classical critical scale parameter $\gamma_{c,0}$
exists. -/
theorem not_exists_isCriticalScaleParam_schnakenberg_outside_turing {d β0 : ℝ} (hd : 0 ≤ d)
    (hβ1 : β0 < 1) (hβ0 : β0 ≤ (1 + √d) ^ 2 / 2) :
    ¬ ∃ γc : ℝ, IsCriticalScaleParam
        (IsHomModalStable d (schnakenbergJacobian0 β0))
        (IsHomModalTuringUnstable d (schnakenbergJacobian0 β0)) γc := by
  rintro ⟨γc, h⟩
  obtain ⟨γ, hγ_gt, _, m, _, μ, hμ, hpos⟩ := h.exists_unstable_gt
  have hγ_pos : 0 < γ := h.pos.trans hγ_gt
  rw [← schnakenbergDiff_def d, ← schnakenbergModeMatrix_def d γ β0 m] at hμ
  have hlt : (schnakenbergModeMatrix d γ β0 m).det < 0 :=
    (exists_schnakenbergModeMatrix_pos_re_iff hd hγ_pos hβ1 m).mp ⟨μ, hμ, hpos⟩
  exact (det_schnakenbergModeMatrix_nonneg_of_le_turing_threshold hd hγ_pos hβ0 m).not_gt hlt

end LocalPersistenceAndSharpness

end Papers.arxiv_2301_08373

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Definitions for Local Empirical Processes under Strong Mixing

Core definitions for Luis Alvarez and Cristine Pinto, *"A maximal inequality for local empirical
processes under weak dependence"* (`arXiv:2307.01328v1`), built on canonical `Mathlib` and
`PaperLib` carriers (`ProbabilityTheory.psiOrliczNorm`,
`ProbabilityTheory.natProcessAlphaMixing`, `MeasureTheory.eLpNorm`, and
`Metric.coveringNumber`).

## Main declarations

- `Papers.arxiv_2307_01328.localEmpiricalProcess`: the local empirical process
  $S_n(x, f; h) = \frac{1}{\sqrt{n h}} \sum_{i < n} \mathbf{1}_{[x - h, x + h]}(X_i)\,f(Z_i)$.
- `Papers.arxiv_2307_01328.centeredLocalEmpiricalProcess`: the centered local empirical process
  $S_n(x, f; h) - \mathbb{E}[S_n(x, f; h)]$.
- `Papers.arxiv_2307_01328.uniformLocalizedProcess`: the uniform-localized empirical process
  $Z_n(u, f) = \frac{1}{\sqrt{n}} \sum_{i < n} (\mathbf{1}_{(-\infty, u]}(U_i)\,f(Z_i) -
  \mathbb{E}[\mathbf{1}_{(-\infty, u]}(U_i)\,f(Z_i)])$.
- `Papers.arxiv_2307_01328.dyadicProj`, `Papers.arxiv_2307_01328.dyadicIncrement`: dyadic grid
  projection $\Pi_J(u) = \lfloor 2^J u \rfloor / 2^J$ and dyadic increment $\Delta_l(f)$.
- `Papers.arxiv_2307_01328.HasExpAlphaMixing`: geometric decay $\alpha(k) \le \exp(-2 c k)$
  of the strong mixing coefficients of $\{(X_i, Z_i)\}_{i \in \mathbb{N}}$.
- `Papers.arxiv_2307_01328.uniformLqCoveringNumber`: worst-case $L^q(P)$ covering number
  $\omega(\varepsilon) = \sup_{P \in \mathcal{P}(\mathcal{Z})}
  \mathcal{N}(2\varepsilon M, \mathcal{F}, \|\cdot\|_{q, P})$.
- `Papers.arxiv_2307_01328.thmPsiTerm`, `Papers.arxiv_2307_01328.lemmaPsiTerm`: complexity
  penalty functionals $\psi_l(\delta)$ appearing in Theorem 1 and Lemma 1.

## Source correspondence

- `document.tex` (`\label{sec_ineq}`, lines 88–114):
  `HasExpAlphaMixing`, `localEmpiricalProcess`, `centeredLocalEmpiricalProcess`,
  `uniformLqCoveringNumber`, `thmPsiTerm`, `thmLowerLevel`, `upperLevel`.
- `document.tex` (`\label{app_proof_main}`, lines 189–215):
  `uniformLocalizedProcess`, `dyadicProj`, `dyadicIncrement`, `lemmaPsiTerm`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2307_01328

section ProcessesAndProjections

variable {Ω 𝒵 : Type*}

/-- The local empirical process
$S_n(x, f; h) = \frac{1}{\sqrt{n h}} \sum_{i < n} \mathbf{1}_{[x - h, x + h]}(X_i)\,f(Z_i)$. -/
noncomputable def localEmpiricalProcess (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (n : ℕ) (x : ℝ) (f : 𝒵 → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt ((n : ℝ) * h))⁻¹ *
    ∑ i ∈ Finset.range n, (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (X i ω) * f (Z i ω)

/-- Definitional expansion of `localEmpiricalProcess`. -/
lemma localEmpiricalProcess_def (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (n : ℕ) (x : ℝ) (f : 𝒵 → ℝ) (h : ℝ) (ω : Ω) :
    localEmpiricalProcess X Z n x f h ω =
      (Real.sqrt ((n : ℝ) * h))⁻¹ *
        ∑ i ∈ Finset.range n,
          (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) (X i ω) * f (Z i ω) := rfl

/-- The centered local empirical process $S_n(x, f; h) - \mathbb{E}_P[S_n(x, f; h)]$. -/
noncomputable def centeredLocalEmpiricalProcess [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n : ℕ) (x : ℝ) (f : 𝒵 → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  localEmpiricalProcess X Z n x f h ω - ∫ ω', localEmpiricalProcess X Z n x f h ω' ∂P

/-- Definitional expansion of `centeredLocalEmpiricalProcess`. -/
lemma centeredLocalEmpiricalProcess_def [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n : ℕ) (x : ℝ) (f : 𝒵 → ℝ) (h : ℝ) (ω : Ω) :
    centeredLocalEmpiricalProcess P X Z n x f h ω =
      localEmpiricalProcess X Z n x f h ω - ∫ ω', localEmpiricalProcess X Z n x f h ω' ∂P := rfl

/-- The uniform-localized empirical process
$Z_n(u, f) = \frac{1}{\sqrt{n}} \sum_{i < n} (\mathbf{1}_{(-\infty, u]}(U_i)\,f(Z_i) -
\mathbb{E}_P[\mathbf{1}_{(-\infty, u]}(U_i)\,f(Z_i)])$. -/
noncomputable def uniformLocalizedProcess [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n : ℕ) (u : ℝ) (f : 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    ∑ i ∈ Finset.range n,
      ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
        ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P)

/-- Definitional expansion of `uniformLocalizedProcess`. -/
lemma uniformLocalizedProcess_def [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n : ℕ) (u : ℝ) (f : 𝒵 → ℝ) (ω : Ω) :
    uniformLocalizedProcess P U Z n u f ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        ∑ i ∈ Finset.range n,
          ((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
            ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P) := rfl

/-- Dyadic grid projection $\Pi_J(u) = \lfloor 2^J u \rfloor / 2^J$. -/
noncomputable def dyadicProj (J : ℕ) (u : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ J * u⌋ : ℝ) / (2 : ℝ) ^ J

/-- Definitional expansion of `dyadicProj`. -/
lemma dyadicProj_def (J : ℕ) (u : ℝ) :
    dyadicProj J u = (⌊(2 : ℝ) ^ J * u⌋ : ℝ) / (2 : ℝ) ^ J := rfl

/-- The dyadic projection always satisfies $\Pi_J(u) \le u$. -/
theorem dyadicProj_le (J : ℕ) (u : ℝ) : dyadicProj J u ≤ u := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  rw [dyadicProj_def, div_le_iff₀ h2]
  exact (Int.floor_le ((2 : ℝ) ^ J * u)).trans_eq (mul_comm _ _)

/-- Every point $u \in \mathbb{R}$ satisfies $u < \Pi_J(u) + 2^{-J}$. -/
theorem lt_dyadicProj_add (J : ℕ) (u : ℝ) : u < dyadicProj J u + ((2 : ℝ) ^ J)⁻¹ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  rw [dyadicProj_def, inv_eq_one_div, ← add_div, lt_div_iff₀ h2, mul_comm u]
  exact Int.lt_floor_add_one ((2 : ℝ) ^ J * u)

/-- For $u \in [0, 1]$, the dyadic projection $\Pi_J(u)$ lies in $[0, 1]$. -/
theorem dyadicProj_mem_Icc {J : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dyadicProj J u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (dyadicProj_le J u).trans hu.2⟩
  have h2 : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hfl : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ J * u⌋ := Int.floor_nonneg.mpr (mul_nonneg h2.le hu.1)
  have hfl' : (0 : ℝ) ≤ (⌊(2 : ℝ) ^ J * u⌋ : ℝ) := by exact_mod_cast hfl
  rw [dyadicProj_def]
  exact div_nonneg hfl' h2.le

/-- Dyadic grid increment $\Delta_l(f) = \sup_{k \in \{1, \dots, 2^l\}}
|Z_n((k - 1)/2^l, f) - Z_n(k/2^l, f)|$. -/
noncomputable def dyadicIncrement [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n l : ℕ) (f : 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (Finset.Icc 1 (2 ^ l)).sup'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
    fun k ↦ |uniformLocalizedProcess P U Z n (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) f ω -
      uniformLocalizedProcess P U Z n ((k : ℝ) / (2 : ℝ) ^ l) f ω|

/-- Definitional expansion of `dyadicIncrement`. -/
lemma dyadicIncrement_def [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n l : ℕ) (f : 𝒵 → ℝ) (ω : Ω) :
    dyadicIncrement P U Z n l f ω =
      (Finset.Icc 1 (2 ^ l)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
        fun k ↦ |uniformLocalizedProcess P U Z n (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) f ω -
          uniformLocalizedProcess P U Z n ((k : ℝ) / (2 : ℝ) ^ l) f ω| := rfl

/-- Nonnegativity of `dyadicIncrement`. -/
theorem dyadicIncrement_nonneg [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n l : ℕ) (f : 𝒵 → ℝ) (ω : Ω) :
    0 ≤ dyadicIncrement P U Z n l f ω :=
  (abs_nonneg _).trans
    (Finset.le_sup' (f := fun k ↦
      |uniformLocalizedProcess P U Z n (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) f ω -
        uniformLocalizedProcess P U Z n ((k : ℝ) / (2 : ℝ) ^ l) f ω|)
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩))

end ProcessesAndProjections

section MixingAndComplexity

variable {Ω 𝒵 : Type*}

/-- Exponential strong ($\alpha$-) mixing decay $\alpha_{(X, Z)}(k) \le \exp(-2 c k)$ ($c > 0$)
for the joint sequence $\{(X_i, Z_i)\}_{i \in \mathbb{N}}$ on `(Ω, P)`. -/
def HasExpAlphaMixing [MeasurableSpace Ω] [MeasurableSpace 𝒵] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (c : ℝ) : Prop :=
  0 < c ∧ ∀ k : ℕ,
    ProbabilityTheory.natProcessAlphaMixing (fun i ω ↦ (X i ω, Z i ω)) P k ≤
      Real.exp (-2 * c * (k : ℝ))

/-- Definitional expansion of `HasExpAlphaMixing`. -/
lemma hasExpAlphaMixing_def [MeasurableSpace Ω] [MeasurableSpace 𝒵] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (c : ℝ) :
    HasExpAlphaMixing P X Z c =
      (0 < c ∧ ∀ k : ℕ,
        ProbabilityTheory.natProcessAlphaMixing (fun i ω ↦ (X i ω, Z i ω)) P k ≤
          Real.exp (-2 * c * (k : ℝ))) := rfl

/-- Characterization of `HasExpAlphaMixing`. -/
@[simp, grind =] theorem hasExpAlphaMixing_iff [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} {c : ℝ} :
    HasExpAlphaMixing P X Z c ↔
      0 < c ∧ ∀ k : ℕ,
        ProbabilityTheory.natProcessAlphaMixing (fun i ω ↦ (X i ω, Z i ω)) P k ≤
          Real.exp (-2 * c * (k : ℝ)) := Iff.rfl

/-- Type synonym for `𝒵 → ℝ` equipped with the $L^q(P)$ seminorm pseudometric ($1 \le q$). -/
@[nolint unusedArguments]
def LqFun [MeasurableSpace 𝒵] (_ : ℝ≥0∞) (_ : Measure 𝒵) : Type _ := 𝒵 → ℝ

/-- Canonical equivalence between `𝒵 → ℝ` and `LqFun q P`. -/
def toLqFun [MeasurableSpace 𝒵] (q : ℝ≥0∞) (P : Measure 𝒵) : (𝒵 → ℝ) ≃ LqFun q P :=
  Equiv.refl _

/-- Forward evaluation of `toLqFun`. -/
lemma toLqFun_apply [MeasurableSpace 𝒵] (q : ℝ≥0∞) (P : Measure 𝒵) (f : 𝒵 → ℝ) :
    toLqFun q P f = f := rfl

/-- Inverse evaluation of `toLqFun`. -/
lemma toLqFun_symm_apply [MeasurableSpace 𝒵] (q : ℝ≥0∞) (P : Measure 𝒵) (u : LqFun q P) :
    (toLqFun q P).symm u = u := rfl

/-- $L^q(P)$ extended pseudometric space structure on `LqFun q P` for $1 \le q$. -/
noncomputable instance instPseudoEMetricSpaceLqFun [MeasurableSpace 𝒵]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (P : Measure 𝒵) :
    PseudoEMetricSpace (LqFun q P) where
  edist u v := MeasureTheory.eLpNorm ((toLqFun q P).symm u - (toLqFun q P).symm v) q P
  edist_self u := by simp
  edist_comm u v := by rw [← neg_sub, eLpNorm_neg]
  edist_triangle u v w := by
    set f := (toLqFun q P).symm u
    set g := (toLqFun q P).symm v
    set h := (toLqFun q P).symm w
    rcases eq_top_or_lt_top (eLpNorm (f - g) q P) with hfg | hfg
    · simp [hfg]
    · rcases eq_top_or_lt_top (eLpNorm (g - h) q P) with hgh | hgh
      · simp [hgh]
      · have hsub : f - h = (f - g) + (g - h) := by ring
        rw [hsub]
        exact (eLpNorm_add_le' q).trans_eq (by simp [ENNReal.LpAddConst, Fact.out])

/-- Uniform $L^q$ covering number
$\omega(\varepsilon) = \sup_{P \in \mathcal{P}(\mathcal{Z})}
\mathcal{N}(2\varepsilon M, \mathcal{F}, \|\cdot\|_{q, P})$. -/
noncomputable def uniformLqCoveringNumber [MeasurableSpace 𝒵] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (M : ℝ) (ℱ : Set (𝒵 → ℝ)) (ε : ℝ) : ℕ∞ :=
  ⨆ P : ProbabilityMeasure 𝒵,
    Metric.coveringNumber (Real.toNNReal (2 * ε * M)) (toLqFun q (P : Measure 𝒵) '' ℱ)

/-- Definitional expansion of `uniformLqCoveringNumber`. -/
lemma uniformLqCoveringNumber_def [MeasurableSpace 𝒵] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (M : ℝ) (ℱ : Set (𝒵 → ℝ)) (ε : ℝ) :
    uniformLqCoveringNumber q M ℱ ε =
      ⨆ P : ProbabilityMeasure 𝒵,
        Metric.coveringNumber (Real.toNNReal (2 * ε * M)) (toLqFun q (P : Measure 𝒵) '' ℱ) := rfl

/-- Lower summation scale $\lceil -\log_2(M_g b_n) \rceil$ in Theorem 1. -/
noncomputable def thmLowerLevel (Mg bn : ℝ) : ℤ :=
  ⌈-Real.logb 2 (Mg * bn)⌉

/-- Upper dyadic truncation scale $\lceil \log_2(n) \rceil$ in Theorem 1 and Lemma 1. -/
noncomputable def upperLevel (n : ℕ) : ℕ :=
  ⌈Real.logb 2 (n : ℝ)⌉₊

/-- Complexity penalty functional $\psi_l(\delta)$ in Lemma 1 (`lemma_maximal`, eq. on line 201). -/
noncomputable def lemmaPsiTerm (n l : ℕ) (q : ℝ) (ω : ℝ → ℝ) (δ : ℝ) : ℝ :=
  let ent := max ((l + 1 : ℝ)) (Real.log (ω δ))
  ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ent +
    Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) * Real.sqrt ent) +
    Real.sqrt (n : ℝ) * δ *
      (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
        Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
          Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
        ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹)

/-- Definitional expansion of `lemmaPsiTerm`. -/
lemma lemmaPsiTerm_def (n l : ℕ) (q : ℝ) (ω : ℝ → ℝ) (δ : ℝ) :
    lemmaPsiTerm n l q ω δ =
      let ent := max ((l + 1 : ℝ)) (Real.log (ω δ))
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * ent +
        Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) * Real.sqrt ent) +
        Real.sqrt (n : ℝ) * δ *
          (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
            Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
              Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
            ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹) := rfl

/-- Complexity penalty functional $\psi_l(\delta)$ in Theorem 1 (`eq_bound_thm`, line 110). -/
noncomputable def thmPsiTerm (n l : ℕ) (q : ℝ) (ω : ℝ → ℝ) (δ : ℝ) : ℝ :=
  let ent := max ((l + 1 : ℝ)) (Real.log (ω δ))
  ((Real.log (n : ℝ)) ^ 2 * ent +
    Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) * Real.sqrt ent) +
    (n : ℝ) * δ *
      (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
        Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
          Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
        ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹)

/-- Definitional expansion of `thmPsiTerm`. -/
lemma thmPsiTerm_def (n l : ℕ) (q : ℝ) (ω : ℝ → ℝ) (δ : ℝ) :
    thmPsiTerm n l q ω δ =
      let ent := max ((l + 1 : ℝ)) (Real.log (ω δ))
      ((Real.log (n : ℝ)) ^ 2 * ent +
        Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) * Real.sqrt ent) +
        (n : ℝ) * δ *
          (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
            Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
              Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
            ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹) := rfl

/-- Exact scaling relation `thmPsiTerm n l q ω δ = √n * lemmaPsiTerm n l q ω δ` for $n \ge 1$. -/
theorem thmPsiTerm_eq_sqrt_mul_lemmaPsiTerm {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (q : ℝ)
    (ω : ℝ → ℝ) (δ : ℝ) :
    thmPsiTerm n l q ω δ = Real.sqrt (n : ℝ) * lemmaPsiTerm n l q ω δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    norm_num
  have h2 : Real.sqrt (n : ℝ) * Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) =
      Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) := by
    rw [← Real.sqrt_mul hn_pos.le, mul_max_of_nonneg _ _ hn_pos.le]
    congr 1; congr 1
    · ring
    · exact mul_inv_cancel₀ hn_pos.ne'
  have h3 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [thmPsiTerm_def, lemmaPsiTerm_def]
  dsimp only
  calc
    ((Real.log (n : ℝ)) ^ 2 * max ((l + 1 : ℝ)) (Real.log (ω δ)) +
      Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) *
        Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ω δ)))) +
      (n : ℝ) * δ *
        (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
          Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
            Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
          ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹)
      = (Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) * (Real.log (n : ℝ)) ^ 2 *
          max ((l + 1 : ℝ)) (Real.log (ω δ)) +
          Real.sqrt (n : ℝ) * Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) *
            Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ω δ)))) +
        (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * δ *
          (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
            Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
              Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
            ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹) := by
          rw [h1, h2, h3, one_mul]
    _ = Real.sqrt (n : ℝ) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 *
            max ((l + 1 : ℝ)) (Real.log (ω δ)) +
            Real.sqrt (max ((l : ℝ) / (2 : ℝ) ^ l) ((n : ℝ)⁻¹)) *
              Real.sqrt (max ((l + 1 : ℝ)) (Real.log (ω δ)))) +
            Real.sqrt (n : ℝ) * δ *
              (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (l + 1 : ℝ) +
                Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
                  Real.sqrt (l + 1 : ℝ)) ^ ((q - 1) / q) +
                ((2 : ℝ) ^ (((q - 1) / q) * (l + 1 : ℝ)))⁻¹)) := by
          ring

end MixingAndComplexity

end Papers.arxiv_2307_01328

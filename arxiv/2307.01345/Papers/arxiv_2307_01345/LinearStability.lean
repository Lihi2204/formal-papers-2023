module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Lajos Lóczi, "Linear multistep
   methods with repeated global Richardson extrapolation", arXiv:2307.01345 (v2),
   https://arxiv.org/abs/2307.01345. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_01345.Defs
public import «Papers».arxiv_2307_01345.BaseMethods
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Linear Stability Analysis of LMM-RGRE Methods

Formalization of Section 3 (`\label{seclinstab}`) of `arXiv:2307.01345v2`:
the regions of absolute stability $\mathcal{S}_{\mathrm{LMM}}$ and
$\mathcal{S}_{\mathrm{RGRE}}^{[\ell]}$ on the scalar linear test equation $y'(t) = \lambda y(t)$,
the two-sided stability-region sandwich inclusion (Lemma `\label{stabregionlemma}`),
invariance of the $A(\alpha)$-stability angle for $\mathrm{BDF}k$-$\ell\mathrm{GRE}$ methods
($2 \le k \le 6$, $\ell \in \mathbb{N}^+$), and exact equality
$\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} = \mathcal{S}_{\mathrm{LMM}}$ whenever
$\mathcal{S}_{\mathrm{LMM}}$ is convex and contains $0$ (Lemma `\label{convexlemma}`).

## Main declarations

- `Papers.arxiv_2307_01345.IsTestEqSeq`: homogeneous linear multistep recurrence on the scalar
  Dahlquist test problem $y' = \lambda y$ with $\mu = h \lambda$.
- `Papers.arxiv_2307_01345.lmmStabilityRegion`: region of absolute stability
  $\mathcal{S}_{\mathrm{LMM}} \subset \mathbb{C}$.
- `Papers.arxiv_2307_01345.rgreStabilityRegion`: region of absolute stability
  $\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} \subset \mathbb{C}$ of the $\ell$-fold RGRE method.
- `Papers.arxiv_2307_01345.iInter_pow_two_smul_subset_rgreStabilityRegion`,
  `Papers.arxiv_2307_01345.rgreStabilityRegion_subset_lmmStabilityRegion`: Lemma
  `\label{stabregionlemma}`, establishing
  $\bigcap_{j=0}^\ell (2^j \mathcal{S}_{\mathrm{LMM}}) \subseteq
  \mathcal{S}_{\mathrm{RGRE}}^{[\ell]} \subseteq \mathcal{S}_{\mathrm{LMM}}$.
- `Papers.arxiv_2307_01345.aAlphaWedge`, `Papers.arxiv_2307_01345.HasAAlphaStability`,
  `Papers.arxiv_2307_01345.aAlphaStabilityAngle`,
  `Papers.arxiv_2307_01345.hasAAlphaStability_rgreStabilityRegion_iff`,
  `Papers.arxiv_2307_01345.bdf_rgre_aAlphaStabilityAngle_eq`,
  `Papers.arxiv_2307_01345.bdfGeneral_rgre_aAlphaStabilityAngle_eq`,
  `Papers.arxiv_2307_01345.aAlphaWedge_pi_div_two_subset_lmmStabilityRegion_bdf2`,
  `Papers.arxiv_2307_01345.aAlphaStabilityAngle_rgre_bdfGeneral_two`: Lemma at
  `FL_ArXiv.tex:357-359` on preservation of $A(\alpha)$-stability angles for
  $\mathrm{BDF}k$-$\ell\mathrm{GRE}$ ($2 \le k \le 6$, $\ell \ge 1$) and $A$-stability
  ($\alpha = \pi/2$) for $\mathrm{BDF}2$-$\ell\mathrm{GRE}$.
- `Papers.arxiv_2307_01345.zero_mem_lmmStabilityRegion_of_isZeroStable`,
  `Papers.arxiv_2307_01345.rgreStabilityRegion_eq_lmmStabilityRegion_of_convex`,
  `Papers.arxiv_2307_01345.zero_mem_lmmStabilityRegion_abGeneral`,
  `Papers.arxiv_2307_01345.zero_mem_lmmStabilityRegion_amGeneral`,
  `Papers.arxiv_2307_01345.zero_mem_lmmStabilityRegion_bdfGeneral`,
  `Papers.arxiv_2307_01345.rgreStabilityRegion_abGeneral_eq_of_convex`,
  `Papers.arxiv_2307_01345.rgreStabilityRegion_amGeneral_eq_of_convex`,
  `Papers.arxiv_2307_01345.rgreStabilityRegion_bdfGeneral_eq_of_convex`,
  `Papers.arxiv_2307_01345.lmmStabilityRegion_am2_eq`,
  `Papers.arxiv_2307_01345.convex_lmmStabilityRegion_am2`,
  `Papers.arxiv_2307_01345.rgreStabilityRegion_am2_eq`: Lemma `\label{convexlemma}` showing
  $\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} = \mathcal{S}_{\mathrm{LMM}}$ when
  $\mathcal{S}_{\mathrm{LMM}}$ is convex and $0 \in \mathcal{S}_{\mathrm{LMM}}$, instantiated
  to $\mathrm{AB}k$, $\mathrm{AM}k$, $\mathrm{BDF}k$, and $\mathrm{AM}2$.

## Source correspondence

- `FL_ArXiv.tex` (`arXiv:2307.01345v2`,
  Section `\label{seclinstab}`):
  - Definition of $\mathcal{S}_{\mathrm{RGRE}}^{[\ell]}$ (`FL_ArXiv.tex:284-288`):
    `IsTestEqSeq`, `lmmStabilityRegion`, `rgreStabilityRegion`.
  - Lemma `\label{stabregionlemma}` (`FL_ArXiv.tex:292-297`):
    `iInter_pow_two_smul_subset_rgreStabilityRegion`,
    `rgreStabilityRegion_subset_lmmStabilityRegion`.
  - Lemma at `FL_ArXiv.tex:357-359`: `aAlphaWedge`, `HasAAlphaStability`, `aAlphaStabilityAngle`,
    `hasAAlphaStability_rgreStabilityRegion_iff`, `bdf_rgre_aAlphaStabilityAngle_eq`,
    `bdfGeneral_rgre_aAlphaStabilityAngle_eq`,
    `aAlphaWedge_pi_div_two_subset_lmmStabilityRegion_bdf2`,
    `aAlphaStabilityAngle_rgre_bdfGeneral_two`.
  - Lemma `\label{convexlemma}` (`FL_ArXiv.tex:279, 379-386`):
    `zero_mem_lmmStabilityRegion_of_isZeroStable`,
    `rgreStabilityRegion_eq_lmmStabilityRegion_of_convex`,
    `zero_mem_lmmStabilityRegion_abGeneral`, `zero_mem_lmmStabilityRegion_amGeneral`,
    `zero_mem_lmmStabilityRegion_bdfGeneral`,
    `rgreStabilityRegion_abGeneral_eq_of_convex`,
    `rgreStabilityRegion_amGeneral_eq_of_convex`,
    `rgreStabilityRegion_bdfGeneral_eq_of_convex`,
    `lmmStabilityRegion_am2_eq`, `convex_lmmStabilityRegion_am2`,
    `rgreStabilityRegion_am2_eq`.

## Formalization notes

None.
-/

public section

open LinearMultistep
open scoped Pointwise

namespace Papers.arxiv_2307_01345

section StabilityRegions

variable {k : ℕ}

/-- A sequence $y : \mathbb{N} \to \mathbb{C}$ satisfies the scalar linear test equation
$y'(t) = \lambda y(t)$ recurrence for $M$ at $\mu = h \lambda \in \mathbb{C}$ if
$\sum_{j=0}^k (\alpha_j - \mu \beta_j) y_{n+j} = 0$ for all $n \in \mathbb{N}$. -/
def IsTestEqSeq (M : LinearMultistep k) (μ : ℂ) (y : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ∑ j : Fin (k + 1),
    ((M.alpha j : ℂ) - μ * (M.beta j : ℂ)) * y (n + (j : ℕ)) = 0

/-- Definitional unfolding of `IsTestEqSeq`. -/
lemma isTestEqSeq_def (M : LinearMultistep k) (μ : ℂ) (y : ℕ → ℂ) :
    IsTestEqSeq M μ y =
      (∀ n : ℕ, ∑ j : Fin (k + 1),
        ((M.alpha j : ℂ) - μ * (M.beta j : ℂ)) * y (n + (j : ℕ)) = 0) := by rfl

/-- Region of absolute stability $\mathcal{S}_{\mathrm{LMM}} \subset \mathbb{C}$ of a $k$-step
linear multistep method $M$: the set of $\mu \in \mathbb{C}$ such that
$\alpha_k - \mu \beta_k \ne 0$ and every solution sequence $n \mapsto y_n$ of the linear test
recurrence at $\mu$ is bounded. -/
def lmmStabilityRegion (M : LinearMultistep k) : Set ℂ :=
  {μ : ℂ | ((M.alpha (Fin.last k) : ℂ) - μ * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
    ∀ y : ℕ → ℂ, IsTestEqSeq M μ y → Bornology.IsBounded (Set.range y)}

/-- Definitional unfolding of `lmmStabilityRegion`. -/
lemma lmmStabilityRegion_def (M : LinearMultistep k) :
    lmmStabilityRegion M =
      {μ : ℂ | ((M.alpha (Fin.last k) : ℂ) - μ * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
        ∀ y : ℕ → ℂ, IsTestEqSeq M μ y → Bornology.IsBounded (Set.range y)} := by rfl

/-- Region of absolute stability $\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} \subset \mathbb{C}$ of
the $\ell$-fold repeated global Richardson extrapolation method based on $M$: the set of
$\mu \in \mathbb{C}$ such that $\alpha_k - (\mu / 2^j) \beta_k \ne 0$ for all
$j \in \{0, \dots, \ell\}$ and $n \mapsto r_n^{[\ell]}(h)$ is bounded for any choice of
component test sequences $n \mapsto y_n(h / 2^j)$. -/
def rgreStabilityRegion (M : LinearMultistep k) (p ℓ : ℕ) : Set ℂ :=
  {μ : ℂ | (∀ j ≤ ℓ, ((M.alpha (Fin.last k) : ℂ) -
      (μ / (2 : ℂ) ^ j) * (M.beta (Fin.last k) : ℂ)) ≠ 0) ∧
    ∀ yGrid : ℕ → ℕ → ℂ,
      (∀ j ≤ ℓ, IsTestEqSeq M (μ / (2 : ℂ) ^ j) (yGrid j)) →
      Bornology.IsBounded (Set.range (rgreSeq p ℓ yGrid))}

/-- Definitional unfolding of `rgreStabilityRegion`. -/
lemma rgreStabilityRegion_def (M : LinearMultistep k) (p ℓ : ℕ) :
    rgreStabilityRegion M p ℓ =
      {μ : ℂ | (∀ j ≤ ℓ, ((M.alpha (Fin.last k) : ℂ) -
          (μ / (2 : ℂ) ^ j) * (M.beta (Fin.last k) : ℂ)) ≠ 0) ∧
        ∀ yGrid : ℕ → ℕ → ℂ,
          (∀ j ≤ ℓ, IsTestEqSeq M (μ / (2 : ℂ) ^ j) (yGrid j)) →
          Bornology.IsBounded (Set.range (rgreSeq p ℓ yGrid))} := by rfl

/-- Lemma `\label{stabregionlemma}` (left inclusion):
$\bigcap_{j=0}^\ell (2^j \mathcal{S}_{\mathrm{LMM}}) \subseteq
\mathcal{S}_{\mathrm{RGRE}}^{[\ell]}$. -/
theorem iInter_pow_two_smul_subset_rgreStabilityRegion (M : LinearMultistep k) (p ℓ : ℕ) :
    (⋂ j ∈ Finset.range (ℓ + 1), ((2 : ℂ) ^ j) • lmmStabilityRegion M) ⊆
      rgreStabilityRegion M p ℓ := by
  intro μ hμ
  rw [Set.mem_iInter₂] at hμ
  have hmem : ∀ j ≤ ℓ, μ / (2 : ℂ) ^ j ∈ lmmStabilityRegion M := by
    intro j hj
    obtain ⟨z, hz, hzq⟩ := hμ j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    dsimp only at hzq
    have hzeq : z = μ / (2 : ℂ) ^ j := by
      rw [← hzq, smul_eq_mul, mul_div_cancel_left₀ _ h2]
    rwa [← hzeq]
  refine ⟨fun j hj ↦ (hmem j hj).1, fun yGrid hyGrid ↦ ?_⟩
  have hbnd : ∀ j ≤ ℓ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖yGrid j m‖ ≤ C := by
    intro j hj
    obtain ⟨C, hC⟩ := ((hmem j hj).2 (yGrid j) (hyGrid j hj)).exists_norm_le
    exact ⟨max C 0, le_max_right _ _, fun m ↦ (hC (yGrid j m) ⟨m, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbnd
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨∑ j ∈ Finset.range (ℓ + 1),
    if hj : j ≤ ℓ then |rgreWeight p ℓ j| * C j hj else 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, rgreSeq_eq_sum_rgreWeight]
  calc ‖∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j • yGrid j (2 ^ j * n)‖
      ≤ ∑ j ∈ Finset.range (ℓ + 1), ‖rgreWeight p ℓ j • yGrid j (2 ^ j * n)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (ℓ + 1),
          if hj : j ≤ ℓ then |rgreWeight p ℓ j| * C j hj else 0 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [dite_eq_left hjle, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC j hjle (2 ^ j * n)) (abs_nonneg _)

/-- Lemma `\label{stabregionlemma}` (right inclusion):
$\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} \subseteq \mathcal{S}_{\mathrm{LMM}}$ for all $p \ge 1$. -/
theorem rgreStabilityRegion_subset_lmmStabilityRegion (M : LinearMultistep k) {p : ℕ}
    (hp : 1 ≤ p) (ℓ : ℕ) :
    rgreStabilityRegion M p ℓ ⊆ lmmStabilityRegion M := by
  intro μ ⟨hlead, hbound⟩
  refine ⟨by simpa using hlead 0 (Nat.zero_le ℓ), fun y₀ hy₀ ↦ ?_⟩
  let yGrid : ℕ → ℕ → ℂ := fun j m ↦ if j = 0 then y₀ m else 0
  have hyGrid : ∀ j ≤ ℓ, IsTestEqSeq M (μ / (2 : ℂ) ^ j) (yGrid j) := by
    intro j _ n
    by_cases hj0 : j = 0
    · subst hj0; simpa [yGrid] using hy₀ n
    · simp [yGrid, hj0]
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp (hbound yGrid hyGrid)
  have hw0 : rgreWeight p ℓ 0 ≠ 0 := rgreWeight_zero_ne_zero hp ℓ
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨|rgreWeight p ℓ 0|⁻¹ * max B 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hrgre : rgreSeq p ℓ yGrid n = rgreWeight p ℓ 0 • y₀ n := by
    rw [rgreSeq_eq_sum_rgreWeight, Finset.sum_eq_single 0]
    · simp [yGrid]
    · intro j _ hj; simp [yGrid, hj]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ)))
  have hnorm_rgre : ‖rgreSeq p ℓ yGrid n‖ ≤ max B 0 := by
    have hmem := hB ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy₀_eq : y₀ n = (rgreWeight p ℓ 0)⁻¹ • rgreSeq p ℓ yGrid n := by
    rw [hrgre, smul_smul, inv_mul_cancel₀ hw0, one_smul]
  rw [hy₀_eq, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  exact mul_le_mul_of_nonneg_left hnorm_rgre (by positivity)

end StabilityRegions

section AAlphaAndConvexity

variable {k : ℕ}

/-- Angular wedge $\{\mu \in \mathbb{C} \setminus \{0\} : |\arg(-\mu)| \le \alpha\}$ defining
$A(\alpha)$-stability (`FL_ArXiv.tex:357-359`). -/
def aAlphaWedge (α : ℝ) : Set ℂ :=
  {μ : ℂ | μ ≠ 0 ∧ |Complex.arg (-μ)| ≤ α}

/-- Definitional unfolding of `aAlphaWedge`. -/
lemma aAlphaWedge_def (α : ℝ) :
    aAlphaWedge α = {μ : ℂ | μ ≠ 0 ∧ |Complex.arg (-μ)| ≤ α} := by rfl

/-- A stability region $S \subset \mathbb{C}$ is $A(\alpha)$-stable if `aAlphaWedge α ⊆ S`. -/
def HasAAlphaStability (S : Set ℂ) (α : ℝ) : Prop :=
  aAlphaWedge α ⊆ S

/-- Definitional unfolding of `HasAAlphaStability`. -/
lemma hasAAlphaStability_def (S : Set ℂ) (α : ℝ) :
    HasAAlphaStability S α = (aAlphaWedge α ⊆ S) := by rfl

/-- The $A(\alpha)$-stability angle of a stability region $S \subset \mathbb{C}$:
$\sup \{\alpha \in (0, \pi/2] : \mathrm{aAlphaWedge}\,\alpha \subseteq S\}$. -/
noncomputable def aAlphaStabilityAngle (S : Set ℂ) : ℝ :=
  sSup {α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) | HasAAlphaStability S α}

/-- Definitional unfolding of `aAlphaStabilityAngle`. -/
lemma aAlphaStabilityAngle_def (S : Set ℂ) :
    aAlphaStabilityAngle S =
      sSup {α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) | HasAAlphaStability S α} := by rfl

private lemma pow_two_smul_aAlphaWedge (j : ℕ) (α : ℝ) :
    ((2 : ℂ) ^ j) • aAlphaWedge α = aAlphaWedge α := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  ext μ
  simp only [Set.mem_smul_set, aAlphaWedge, Set.mem_ofPred_eq, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hz0, harg⟩, rfl⟩
    have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    refine ⟨mul_ne_zero h2 hz0, ?_⟩
    have hmul : -((2 : ℂ) ^ j * z) = (((2 : ℝ) ^ j : ℝ) : ℂ) * (-z) := by
      push_cast; ring
    rw [hmul, Complex.arg_real_mul _ hpos]
    exact harg
  · intro ⟨hμ0, harg⟩
    have h2 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    refine ⟨((2 : ℂ) ^ j)⁻¹ * μ, ⟨mul_ne_zero (inv_ne_zero h2) hμ0, ?_⟩,
      mul_inv_cancel_left₀ h2 μ⟩
    have hpos' : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := inv_pos.mpr hpos
    have hmul : -(((2 : ℂ) ^ j)⁻¹ * μ) = ((((2 : ℝ) ^ j)⁻¹ : ℝ) : ℂ) * (-μ) := by
      push_cast; ring
    rw [hmul, Complex.arg_real_mul _ hpos']
    exact harg

/-- For any linear multistep method $M$, any base order $p \ge 1$, any $\ell \in \mathbb{N}$,
and any angle $\alpha \in \mathbb{R}$, $\mathcal{S}_{\mathrm{RGRE}}^{[\ell]}$ is
$A(\alpha)$-stable if and only if $\mathcal{S}_{\mathrm{LMM}}$ is $A(\alpha)$-stable. -/
theorem hasAAlphaStability_rgreStabilityRegion_iff (M : LinearMultistep k) {p : ℕ}
    (hp : 1 ≤ p) (ℓ : ℕ) (α : ℝ) :
    HasAAlphaStability (rgreStabilityRegion M p ℓ) α ↔
      HasAAlphaStability (lmmStabilityRegion M) α := by
  refine ⟨fun h ↦ h.trans (rgreStabilityRegion_subset_lmmStabilityRegion M hp ℓ), fun h ↦ ?_⟩
  refine Set.Subset.trans ?_ (iInter_pow_two_smul_subset_rgreStabilityRegion M p ℓ)
  rw [Set.subset_iInter₂_iff]
  intro j _
  rw [← pow_two_smul_aAlphaWedge j α]
  exact Set.smul_set_mono h

/-- Lemma at `FL_ArXiv.tex:357-359`: for any $2 \le k \le 6$ and $\ell \ge 1$ (and in fact for
any method $M$ and $p \ge 1$), the $\mathrm{BDF}k$-$\ell\mathrm{GRE}$ method has the exact same
$A(\alpha)$-stability angle as the underlying $\mathrm{BDF}k$ method. -/
theorem bdf_rgre_aAlphaStabilityAngle_eq (M : LinearMultistep k) {p : ℕ}
    (hp : 1 ≤ p) (ℓ : ℕ) :
    aAlphaStabilityAngle (rgreStabilityRegion M p ℓ) =
      aAlphaStabilityAngle (lmmStabilityRegion M) := by
  simp only [aAlphaStabilityAngle, hasAAlphaStability_rgreStabilityRegion_iff M hp ℓ]

private lemma companion_one_step_complex {M : LinearMultistep k} (hnorm : M.IsNormalized)
    {y : ℕ → ℂ}
    (hrec : ∀ n : ℕ, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * y (n + (j : ℕ)) = 0)
    (r : Fin k) :
    ∑ s : Fin k, (M.companionMatrix r s : ℂ) * y (s : ℕ) = y (1 + (r : ℕ)) := by
  simp only [companionMatrix_apply]
  by_cases hr : (r : ℕ) + 1 < k
  · simp only [ite_eq_left hr]
    rw [Finset.sum_eq_single ⟨(r : ℕ) + 1, hr⟩]
    · simp [Nat.add_comm 1]
    · intro s _ hs
      have hne : (s : ℕ) ≠ (r : ℕ) + 1 := fun h ↦ hs (Fin.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [ite_eq_right hr, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    have h0 := hrec 0
    rw [Fin.sum_univ_castSucc] at h0
    simp only [zero_add, Fin.val_castSucc, Fin.val_last, isNormalized_iff.mp hnorm,
      Complex.ofReal_one, one_mul] at h0
    have hrk : 1 + (r : ℕ) = k := by have := r.isLt; omega
    rw [hrk]
    exact (eq_neg_of_add_eq_zero_right h0).symm

private lemma companion_sliding_window_complex {M : LinearMultistep k} (hnorm : M.IsNormalized) :
    ∀ (n : ℕ) {y : ℕ → ℂ},
      (∀ m : ℕ, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * y (m + (j : ℕ)) = 0) →
      ∀ r : Fin k, ∑ s : Fin k, ((M.companionMatrix ^ n) r s : ℂ) * y (s : ℕ) = y (n + (r : ℕ))
  | 0, y, _, r => by
      simp only [pow_zero, Matrix.one_apply, zero_add]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact False.elim (h (Finset.mem_univ r))
  | n + 1, y, hrec, r => by
      have hrec' : ∀ m : ℕ, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * y (m + (j : ℕ) + 1) = 0 :=
        fun m ↦ by simpa only [Nat.add_assoc, Nat.add_comm 1] using hrec (m + 1)
      have ih := companion_sliding_window_complex hnorm n (y := fun m ↦ y (m + 1)) hrec' r
      rw [pow_succ]
      have hmul : ∀ s : Fin k,
          (((M.companionMatrix ^ n * M.companionMatrix) r s : ℝ) : ℂ) =
            ∑ m : Fin k, ((M.companionMatrix ^ n) r m : ℂ) * (M.companionMatrix m s : ℂ) := by
        intro s
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun m _ ↦ Complex.ofReal_mul _ _
      simp_rw [hmul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hstep : (∑ m : Fin k, ∑ s : Fin k,
          ((M.companionMatrix ^ n) r m : ℂ) * (M.companionMatrix m s : ℂ) * y (s : ℕ)) =
          ∑ m : Fin k, ((M.companionMatrix ^ n) r m : ℂ) * y ((m : ℕ) + 1) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, Nat.add_comm (m : ℕ) 1,
          companion_one_step_complex hnorm hrec m]
      rw [hstep, ih]
      congr 1; omega

/-- Zero-stability of a normalized $k$-step method ($k \ge 1$) implies
$0 \in \mathcal{S}_{\mathrm{LMM}}$. -/
theorem zero_mem_lmmStabilityRegion_of_isZeroStable {M : LinearMultistep k} (hk : 1 ≤ k)
    (hnorm : M.IsNormalized) (hzs : M.IsZeroStable) :
    (0 : ℂ) ∈ lmmStabilityRegion M := by
  obtain ⟨K, _, hK⟩ := hzs
  refine ⟨by simp [isNormalized_iff.mp hnorm], fun y hy ↦ ?_⟩
  have hrec : ∀ n : ℕ, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * y (n + (j : ℕ)) = 0 := by
    intro n; simpa [IsTestEqSeq] using hy n
  let Y₀ : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun s : Fin k ↦ ‖y (s : ℕ)‖
  have hY₀ : 0 ≤ Y₀ :=
    le_trans (norm_nonneg (y 0))
      (Finset.le_sup' (fun s : Fin k ↦ ‖y (s : ℕ)‖) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨K * Y₀, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrep : y n = ∑ s : Fin k, ((M.companionMatrix ^ n) ⟨0, hk⟩ s : ℂ) * y (s : ℕ) := by
    simpa using (companion_sliding_window_complex hnorm n hrec ⟨0, hk⟩).symm
  rw [hrep]
  calc ‖∑ s : Fin k, ((M.companionMatrix ^ n) ⟨0, hk⟩ s : ℂ) * y (s : ℕ)‖
      ≤ ∑ s : Fin k, ‖((M.companionMatrix ^ n) ⟨0, hk⟩ s : ℂ) * y (s : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ s : Fin k, |(M.companionMatrix ^ n) ⟨0, hk⟩ s| * Y₀ := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun i : Fin k ↦ ‖y (i : ℕ)‖) (Finset.mem_univ s)) (abs_nonneg _)
    _ = (∑ s : Fin k, |(M.companionMatrix ^ n) ⟨0, hk⟩ s|) * Y₀ := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixInfNorm (M.companionMatrix ^ n) * Y₀ :=
        mul_le_mul_of_nonneg_right (row_sum_le_matrixInfNorm (M.companionMatrix ^ n) ⟨0, hk⟩) hY₀
    _ ≤ K * Y₀ := mul_le_mul_of_nonneg_right (hK n) hY₀

/-- Lemma `\label{convexlemma}`: if $\mathcal{S}_{\mathrm{LMM}}$ is convex and contains $0$
(which holds for every zero-stable base method), then
$\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} = \mathcal{S}_{\mathrm{LMM}}$ for all $p \ge 1$ and
$\ell \in \mathbb{N}$. -/
theorem rgreStabilityRegion_eq_lmmStabilityRegion_of_convex (M : LinearMultistep k) {p : ℕ}
    (hp : 1 ≤ p) (ℓ : ℕ) (h0 : (0 : ℂ) ∈ lmmStabilityRegion M)
    (hconv : Convex ℝ (lmmStabilityRegion M)) :
    rgreStabilityRegion M p ℓ = lmmStabilityRegion M := by
  refine Set.Subset.antisymm (rgreStabilityRegion_subset_lmmStabilityRegion M hp ℓ) ?_
  refine Set.Subset.trans ?_ (iInter_pow_two_smul_subset_rgreStabilityRegion M p ℓ)
  rw [Set.subset_iInter₂_iff]
  intro j _ z hz
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2ne : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have ha : 0 ≤ 1 - ((2 : ℝ) ^ j)⁻¹ := by
    have hle : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hb : 0 ≤ ((2 : ℝ) ^ j)⁻¹ := inv_nonneg.mpr h2pos.le
  have hab : (1 - ((2 : ℝ) ^ j)⁻¹) + ((2 : ℝ) ^ j)⁻¹ = 1 := by ring
  have hscaled : ((2 : ℂ) ^ j)⁻¹ * z ∈ lmmStabilityRegion M := by
    have hcomb := hconv h0 hz ha hb hab
    simpa [Complex.real_smul] using hcomb
  refine ⟨((2 : ℂ) ^ j)⁻¹ * z, hscaled, ?_⟩
  dsimp only
  rw [smul_eq_mul, mul_inv_cancel_left₀ h2ne]

/-- Corollary of Lemma `\label{convexlemma}` for normalized zero-stable methods ($k \ge 1$):
convexity of $\mathcal{S}_{\mathrm{LMM}}$ implies
$\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} = \mathcal{S}_{\mathrm{LMM}}$. -/
theorem rgreStabilityRegion_eq_lmmStabilityRegion_of_isZeroStable_of_convex
    {M : LinearMultistep k} (hk : 1 ≤ k) (hnorm : M.IsNormalized) (hzs : M.IsZeroStable)
    {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) (hconv : Convex ℝ (lmmStabilityRegion M)) :
    rgreStabilityRegion M p ℓ = lmmStabilityRegion M :=
  rgreStabilityRegion_eq_lmmStabilityRegion_of_convex M hp ℓ
    (zero_mem_lmmStabilityRegion_of_isZeroStable hk hnorm hzs) hconv

end AAlphaAndConvexity

section BaseMethodStability

/-- Lemma at `FL_ArXiv.tex:357-359`: for any $2 \le k \le 6$ and $\ell \ge 1$, the
$\mathrm{BDF}k$-$\ell\mathrm{GRE}$ method of order $p = k$ has the exact same
$A(\alpha)$-stability angle as the underlying $\mathrm{BDF}k$ method. -/
theorem bdfGeneral_rgre_aAlphaStabilityAngle_eq {k ℓ : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) : 1 ≤ ℓ →
    aAlphaStabilityAngle (rgreStabilityRegion (bdfGeneral k) k ℓ) =
      aAlphaStabilityAngle (lmmStabilityRegion (bdfGeneral k)) := fun _ ↦
  bdf_rgre_aAlphaStabilityAngle_eq (bdfGeneral k) (by omega) ℓ

private lemma bdfUnnormRho_two_eq :
    LinearMultistep.bdfUnnormRho 2 =
      Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
  rw [LinearMultistep.bdfUnnormRho_def]
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  norm_num
  ring

private lemma bdf2_coeffs :
    LinearMultistep.bdf2.alpha 0 = 1 / 3 ∧
    LinearMultistep.bdf2.alpha 1 = -4 / 3 ∧
    LinearMultistep.bdf2.alpha 2 = 1 ∧
    LinearMultistep.bdf2.beta 0 = 0 ∧
    LinearMultistep.bdf2.beta 1 = 0 ∧
    LinearMultistep.bdf2.beta 2 = 2 / 3 := by
  rw [← bdfGeneral_two]
  have hH : bdfHarmonic 2 = 3 / 2 := by
    rw [bdfHarmonic_succ, bdfHarmonic_succ, bdfHarmonic_zero]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bdfGeneral_alpha, hH, bdfUnnormRho_two_eq]; simp; norm_num
  · rw [bdfGeneral_alpha, hH, bdfUnnormRho_two_eq]; simp; norm_num
  · have hn := isNormalized_iff.mp (isNormalized_bdfGeneral (k := 2) (by decide))
    simpa [Fin.last] using hn
  · simpa using bdfGeneral_beta_castSucc 2 0
  · simpa using bdfGeneral_beta_castSucc 2 1
  · rw [show (2 : Fin 3) = Fin.last 2 from rfl, bdfGeneral_beta_last, hH]
    norm_num

/-- The canonical $2$-step method $\mathrm{BDF}2$ is $A$-stable ($\alpha = \pi/2$):
`aAlphaWedge (Real.pi / 2) ⊆ lmmStabilityRegion LinearMultistep.bdf2`, proved via Dahlquist's
$G$-norm identity `LinearMultistep.bdf2_g_identity`. -/
theorem aAlphaWedge_pi_div_two_subset_lmmStabilityRegion_bdf2 :
    aAlphaWedge (Real.pi / 2) ⊆ lmmStabilityRegion LinearMultistep.bdf2 := by
  intro μ hμ
  rw [aAlphaWedge_def] at hμ
  have hre : μ.re ≤ 0 := by
    have hnonneg : 0 ≤ (-μ).re := Complex.abs_arg_le_pi_div_two_iff.mp hμ.2
    simpa using hnonneg
  obtain ⟨hα0, hα1, hα2, hβ0, hβ1, hβ2⟩ := bdf2_coeffs
  rw [lmmStabilityRegion_def]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · intro h0
    have hre0 := congr_arg Complex.re h0
    rw [show Fin.last 2 = (2 : Fin 3) from rfl, hα2, hβ2] at hre0
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre0
    linarith
  · have hmono : ∀ n : ℕ,
        LinearMultistep.bdf2GNorm (y (n + 2)) (y (n + 1)) ≤
          LinearMultistep.bdf2GNorm (y (n + 1)) (y n) := by
      intro n
      have hrec := (isTestEqSeq_def _ _ _).mp hy n
      rw [Fin.sum_univ_three] at hrec
      simp only [Fin.isValue, Fin.val_zero, add_zero, Fin.val_one, Fin.val_two,
        hα0, hα1, hα2, hβ0, hβ1, hβ2] at hrec
      norm_num at hrec
      have hstep : (3 / 2 : ℝ) • y (n + 2) - (2 : ℝ) • y (n + 1) + (1 / 2 : ℝ) • y n =
          μ * y (n + 2) := by
        simp only [Complex.real_smul]
        push_cast
        linear_combination (3 / 2 : ℂ) * hrec
      have hid := LinearMultistep.bdf2_g_identity (y (n + 2)) (y (n + 1)) (y n)
      rw [hstep] at hid
      have hinner : inner ℝ (μ * y (n + 2)) (y (n + 2)) = μ.re * ‖y (n + 2)‖ ^ 2 := by
        rw [Complex.inner, show y (n + 2) * starRingEnd ℂ (μ * y (n + 2)) =
            starRingEnd ℂ μ * ((Complex.normSq (y (n + 2)) : ℝ) : ℂ) by
              rw [map_mul, mul_left_comm, Complex.mul_conj],
          Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      have hnonpos : inner ℝ (μ * y (n + 2)) (y (n + 2)) ≤ 0 := by
        rw [hinner]
        exact mul_nonpos_of_nonpos_of_nonneg hre (sq_nonneg _)
      linarith [sq_nonneg ‖y (n + 2) - (2 : ℝ) • y (n + 1) + y n‖]
    have hg_le : ∀ n : ℕ,
        LinearMultistep.bdf2GNorm (y (n + 1)) (y n) ≤
          LinearMultistep.bdf2GNorm (y 1) (y 0) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (hmono n).trans ih
    have hsucc_bound : ∀ n : ℕ,
        ‖y (n + 1)‖ ≤ Real.sqrt (4 * LinearMultistep.bdf2GNorm (y 1) (y 0)) := by
      intro n
      have hgn : (1 / 4 : ℝ) * ‖y (n + 1)‖ ^ 2 ≤
          LinearMultistep.bdf2GNorm (y (n + 1)) (y n) := by
        rw [LinearMultistep.bdf2GNorm_def]
        linarith [sq_nonneg ‖(2 : ℝ) • y (n + 1) - y n‖]
      have hsq : ‖y (n + 1)‖ ^ 2 ≤ 4 * LinearMultistep.bdf2GNorm (y 1) (y 0) := by
        linarith [hg_le n]
      exact Real.le_sqrt_of_sq_le hsq
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max ‖y 0‖ (Real.sqrt (4 * LinearMultistep.bdf2GNorm (y 1) (y 0))), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact (hsucc_bound n).trans (le_max_right _ _)

/-- For every $\ell \ge 1$, the $A$-stable $\mathrm{BDF}2$-$\ell\mathrm{GRE}$ method has
exact $A(\alpha)$-stability angle $\pi/2$ and satisfies `HasAAlphaStability ... (Real.pi / 2)`. -/
theorem aAlphaStabilityAngle_rgre_bdfGeneral_two {ℓ : ℕ} : 1 ≤ ℓ →
    aAlphaStabilityAngle (rgreStabilityRegion (bdfGeneral 2) 2 ℓ) = Real.pi / 2 ∧
      HasAAlphaStability (rgreStabilityRegion (bdfGeneral 2) 2 ℓ) (Real.pi / 2) := by
  intro _
  have hA : HasAAlphaStability (rgreStabilityRegion (bdfGeneral 2) 2 ℓ) (Real.pi / 2) := by
    rw [bdfGeneral_two, hasAAlphaStability_rgreStabilityRegion_iff _ (by decide) ℓ,
      hasAAlphaStability_def]
    exact aAlphaWedge_pi_div_two_subset_lmmStabilityRegion_bdf2
  refine ⟨?_, hA⟩
  rw [aAlphaStabilityAngle_def]
  have hmem : Real.pi / 2 ∈
      {α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) |
        HasAAlphaStability (rgreStabilityRegion (bdfGeneral 2) 2 ℓ) α} :=
    ⟨⟨half_pos Real.pi_pos, le_rfl⟩, hA⟩
  have hbdd : BddAbove
      {α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) |
        HasAAlphaStability (rgreStabilityRegion (bdfGeneral 2) 2 ℓ) α} :=
    ⟨Real.pi / 2, fun _ hx ↦ hx.1.2⟩
  exact le_antisymm
    (csSup_le ⟨Real.pi / 2, hmem⟩ fun _ hx ↦ hx.1.2)
    (le_csSup hbdd hmem)

/-- For every $k \ge 1$, $0 \in \mathcal{S}_{\mathrm{LMM}}(\mathrm{AB}k)$. -/
theorem zero_mem_lmmStabilityRegion_abGeneral {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℂ) ∈ lmmStabilityRegion (abGeneral k) :=
  zero_mem_lmmStabilityRegion_of_isZeroStable hk
    (isNormalized_abGeneral k) (isZeroStable_abGeneral hk)

/-- For every $k \ge 1$, $0 \in \mathcal{S}_{\mathrm{LMM}}(\mathrm{AM}k)$. -/
theorem zero_mem_lmmStabilityRegion_amGeneral {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℂ) ∈ lmmStabilityRegion (amGeneral k) :=
  zero_mem_lmmStabilityRegion_of_isZeroStable hk
    (isNormalized_amGeneral k) (isZeroStable_amGeneral hk)

/-- For every $1 \le k \le 6$, $0 \in \mathcal{S}_{\mathrm{LMM}}(\mathrm{BDF}k)$. -/
theorem zero_mem_lmmStabilityRegion_bdfGeneral {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (0 : ℂ) ∈ lmmStabilityRegion (bdfGeneral k) :=
  zero_mem_lmmStabilityRegion_of_isZeroStable hk1
    (isNormalized_bdfGeneral hk1) (isZeroStable_bdfGeneral hk1 hk6)

/-- Lemma `\label{convexlemma}` instantiated for $\mathrm{AB}k$ ($k \ge 2$, order $p = k$). -/
theorem rgreStabilityRegion_abGeneral_eq_of_convex {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ)
    (hconv : Convex ℝ (lmmStabilityRegion (abGeneral k))) :
    rgreStabilityRegion (abGeneral k) k ℓ = lmmStabilityRegion (abGeneral k) :=
  rgreStabilityRegion_eq_lmmStabilityRegion_of_convex (abGeneral k) (by omega) ℓ
    (zero_mem_lmmStabilityRegion_abGeneral (by omega)) hconv

/-- Lemma `\label{convexlemma}` instantiated for $\mathrm{AM}k$ ($k \ge 2$, order $p = k + 1$). -/
theorem rgreStabilityRegion_amGeneral_eq_of_convex {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ)
    (hconv : Convex ℝ (lmmStabilityRegion (amGeneral k))) :
    rgreStabilityRegion (amGeneral k) (k + 1) ℓ = lmmStabilityRegion (amGeneral k) :=
  rgreStabilityRegion_eq_lmmStabilityRegion_of_convex (amGeneral k) (by omega) ℓ
    (zero_mem_lmmStabilityRegion_amGeneral (by omega)) hconv

/-- Lemma `\label{convexlemma}` instantiated for $\mathrm{BDF}k$ ($2 \le k \le 6$,
order $p = k$). -/
theorem rgreStabilityRegion_bdfGeneral_eq_of_convex {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (ℓ : ℕ) (hconv : Convex ℝ (lmmStabilityRegion (bdfGeneral k))) :
    rgreStabilityRegion (bdfGeneral k) k ℓ = lmmStabilityRegion (bdfGeneral k) :=
  rgreStabilityRegion_eq_lmmStabilityRegion_of_convex (bdfGeneral k) (by omega) ℓ
    (zero_mem_lmmStabilityRegion_bdfGeneral (by omega) hk6) hconv

private lemma am2_coeffs :
    LinearMultistep.am2.alpha 0 = -1 ∧
    LinearMultistep.am2.alpha 1 = 1 ∧
    LinearMultistep.am2.beta 0 = 1 / 2 ∧
    LinearMultistep.am2.beta 1 = 1 / 2 := by
  rw [LinearMultistep.am2_def, LinearMultistep.adamsMethod_alpha,
    LinearMultistep.adamsMethod_beta]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using LinearMultistep.adamsAlpha_pred (k := 1) le_rfl
  · simpa [Fin.last] using LinearMultistep.adamsAlpha_last 1
  · simp
  · simp

private lemma am2_normSq_diff (μ : ℂ) :
    ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ ^ 2 - ‖(1 : ℂ) + μ * (1 / 2 : ℂ)‖ ^ 2 = -2 * μ.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.sub_im,
    Complex.add_im, Complex.one_im, Complex.mul_im]
  norm_num
  ring

/-- The region of absolute stability of the implicit trapezoidal method $\mathrm{AM}2$ is the
closed left half-plane $\{\mu \in \mathbb{C} : \mathrm{Re}(\mu) \le 0\}$. -/
theorem lmmStabilityRegion_am2_eq :
    lmmStabilityRegion LinearMultistep.am2 = {μ : ℂ | μ.re ≤ 0} := by
  obtain ⟨hα0, hα1, hβ0, hβ1⟩ := am2_coeffs
  ext μ
  rw [lmmStabilityRegion_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hlead, hbound⟩ ↦ ?_, fun hre ↦ ?_⟩
  · by_contra! hpos
    have hden_ne : (1 : ℂ) - μ * (1 / 2 : ℂ) ≠ 0 := by
      simpa [Fin.last, hα1, hβ1] using hlead
    have hdiff := am2_normSq_diff μ
    have hnorm_lt : ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ < ‖(1 : ℂ) + μ * (1 / 2 : ℂ)‖ := by
      nlinarith [norm_nonneg ((1 : ℂ) - μ * (1 / 2 : ℂ)),
        norm_nonneg ((1 : ℂ) + μ * (1 / 2 : ℂ))]
    let q : ℂ := ((1 : ℂ) + μ * (1 / 2 : ℂ)) / ((1 : ℂ) - μ * (1 / 2 : ℂ))
    have hq_gt : 1 < ‖q‖ := by
      rw [norm_div]
      exact (one_lt_div (norm_pos_iff.mpr hden_ne)).mpr hnorm_lt
    have hy : IsTestEqSeq LinearMultistep.am2 μ (fun n : ℕ ↦ q ^ n) := by
      rw [isTestEqSeq_def]
      intro n
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.val_zero, add_zero, Fin.val_one, hα0, hα1, hβ0, hβ1]
      norm_num
      have hmul : ((1 : ℂ) - μ * (1 / 2 : ℂ)) * q = (1 : ℂ) + μ * (1 / 2 : ℂ) := by
        dsimp [q]
        exact mul_div_cancel₀ _ hden_ne
      calc (-1 - μ * (1 / 2 : ℂ)) * q ^ n + (1 - μ * (1 / 2 : ℂ)) * q ^ (n + 1)
          = q ^ n * (((1 : ℂ) - μ * (1 / 2 : ℂ)) * q - ((1 : ℂ) + μ * (1 / 2 : ℂ))) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hmul, sub_self, mul_zero]
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp (hbound _ hy)
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually_gt_atTop B).exists
    have hmem := hB ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow] at hmem
    linarith
  · have hden_pos : 0 < ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hre0 := congr_arg Complex.re h0
      simp only [Complex.zero_re, Complex.sub_re, Complex.one_re, Complex.mul_re] at hre0
      norm_num at hre0
      linarith
    refine ⟨?_, fun y hy ↦ ?_⟩
    · simpa [Fin.last, hα1, hβ1] using norm_pos_iff.mp hden_pos
    · have hnorm_le : ∀ n : ℕ, ‖y (n + 1)‖ ≤ ‖y n‖ := by
        intro n
        have hrec := (isTestEqSeq_def _ _ _).mp hy n
        rw [Fin.sum_univ_two] at hrec
        simp only [Fin.isValue, Fin.val_zero, add_zero, Fin.val_one, hα0, hα1, hβ0, hβ1] at hrec
        norm_num at hrec
        have heq : ((1 : ℂ) - μ * (1 / 2 : ℂ)) * y (n + 1) =
            ((1 : ℂ) + μ * (1 / 2 : ℂ)) * y n := by
          linear_combination hrec
        have hmul_norm :
            ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ * ‖y (n + 1)‖ =
              ‖(1 : ℂ) + μ * (1 / 2 : ℂ)‖ * ‖y n‖ := by
          rw [← norm_mul, ← norm_mul, heq]
        have hdiff := am2_normSq_diff μ
        have hcoef : ‖(1 : ℂ) + μ * (1 / 2 : ℂ)‖ ≤ ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ := by
          nlinarith [norm_nonneg ((1 : ℂ) - μ * (1 / 2 : ℂ)),
            norm_nonneg ((1 : ℂ) + μ * (1 / 2 : ℂ))]
        have hprod : ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ * ‖y (n + 1)‖ ≤
            ‖(1 : ℂ) - μ * (1 / 2 : ℂ)‖ * ‖y n‖ := by
          rw [hmul_norm]
          exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
        exact le_of_mul_le_mul_left hprod hden_pos
      have hle0 : ∀ n : ℕ, ‖y n‖ ≤ ‖y 0‖ := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (hnorm_le n).trans ih
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨‖y 0‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hle0 n

/-- The stability region of $\mathrm{AM}2$ is convex over $\mathbb{R}$. -/
theorem convex_lmmStabilityRegion_am2 :
    Convex ℝ (lmmStabilityRegion LinearMultistep.am2) := by
  rw [lmmStabilityRegion_am2_eq]
  intro x hx y hy a b ha hb _
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  nlinarith

/-- Concrete witness of Lemma `\label{convexlemma}`: for every $\ell \ge 1$, the $\mathrm{AM}2$
stability region is preserved under $\ell$-fold RGRE with order $p = 2$. -/
theorem rgreStabilityRegion_am2_eq {ℓ : ℕ} : 1 ≤ ℓ →
    rgreStabilityRegion LinearMultistep.am2 2 ℓ = lmmStabilityRegion LinearMultistep.am2 :=
  fun _ ↦ rgreStabilityRegion_eq_lmmStabilityRegion_of_isZeroStable_of_convex
    le_rfl LinearMultistep.isNormalized_am2
    (by rw [← amGeneral_one]; exact isZeroStable_amGeneral le_rfl)
    (by decide) ℓ convex_lmmStabilityRegion_am2

end BaseMethodStability

end Papers.arxiv_2307_01345

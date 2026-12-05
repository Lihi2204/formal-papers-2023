module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramona Anton, Nicolae Mihalache, and François
Vigneron, "A short ODE proof of the Fundamental Theorem of Algebra", arXiv:2304.03776 (v1),
https://arxiv.org/abs/2304.03776v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complex Polynomial Zero Loci, Critical Loci, Sublevel Sets, and Ray Arguments

This module develops the topological, coercivity, and asymptotic properties of complex polynomials
$P \in \mathbb{C}[X]$ used in the Newton-flow ODE proof of the Fundamental Theorem of Algebra
(`FTA.tex`), strictly without assuming algebraic closure of
$\mathbb{C}$:
1. The zero locus $\mathcal{Z}(P) = P^{-1}(0)$ (`Papers.arxiv_2304_03776.newtonZeroSet`), its
   relation to `Polynomial.criticalPoints` ($\mathrm{Crit}(P) = \mathcal{Z}(P')$) and
   `Polynomial.criticalValues` ($\mathcal{V}(P) = P(\mathrm{Crit}(P))$), closedness/openness of the
   zero and critical loci, finiteness of $\mathrm{Crit}(P)$ for $0 < \deg P$, and the zero
   critical-value dichotomy $0 \in \mathcal{V}(P) \iff \exists c \in \mathrm{Crit}(P),\;
   c \in \mathcal{Z}(P)$.
2. The compact polynomial sublevel set $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le
   |P(z)|\}$ (`Papers.arxiv_2304_03776.newtonSublevel`) via cocompact coercivity
   $\lim_{|y| \to \infty} |P(y)| = +\infty$.
3. Leading-monomial asymptotics $\lim_{|z| \to \infty} z^{-d} P(z) = \alpha \in \mathbb{C}^\times$
   and ray-argument selection producing $z_0 = r e^{i \vartheta} \notin \mathrm{Crit}(P)$ with
   $P(z_0) \ne 0$ whose evaluation argument $\arg P(z_0)$ avoids the finite set
   $\arg(\mathcal{V}(P))$.
4. Concrete non-vacuity checks on $X^2 + 1 \in \mathbb{C}[X]$.

## Main declarations
- `Papers.arxiv_2304_03776.newtonZeroSet`: the zero locus
  $\mathcal{Z}(P) = \{z \in \mathbb{C} \mid P(z) = 0\}$, with
  `Papers.arxiv_2304_03776.newtonZeroSet_derivative`,
  `Papers.arxiv_2304_03776.isClosed_newtonZeroSet`,
  `Papers.arxiv_2304_03776.isClosed_criticalPoints`,
  `Papers.arxiv_2304_03776.isOpen_compl_criticalPoints`,
  `Papers.arxiv_2304_03776.degree_pos_iff_forall_ne_C`,
  `Papers.arxiv_2304_03776.finite_criticalPoints_of_degree_pos`,
  `Papers.arxiv_2304_03776.image_eval_criticalPoints_eq_criticalValues_of_degree_pos`, and
  `Papers.arxiv_2304_03776.zero_mem_criticalValues_iff_exists_mem_criticalPoints_newtonZeroSet`.
- `Papers.arxiv_2304_03776.newtonSublevel`: the sublevel set
  $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le |P(z)|\}$, with
  `Papers.arxiv_2304_03776.tendsto_norm_eval_cocompact_atTop_of_degree_pos` and
  `Papers.arxiv_2304_03776.isCompact_newtonSublevel`.
- `Papers.arxiv_2304_03776.exists_degree_tendsto_inv_pow_mul_eval_cocompact`,
  `Papers.arxiv_2304_03776.exists_ray_arg_eval_notMem_image_criticalValues`,
  `Papers.arxiv_2304_03776.notMem_criticalPoints_of_arg_eval_notMem_image_criticalValues`,
  `Papers.arxiv_2304_03776.exists_notMem_criticalPoints_and_arg_eval_notMem_image_criticalValues`:
  leading-term cocompact asymptotics and starting-point selection outside $\mathrm{Crit}(P)$ with
  non-vanishing evaluation and argument avoiding $\arg(\mathcal{V}(P))$.
- `Papers.arxiv_2304_03776.degree_X_sq_add_one_complex_pos`,
  `Papers.arxiv_2304_03776.criticalPoints_X_sq_add_one_complex`,
  `Papers.arxiv_2304_03776.criticalValues_X_sq_add_one_complex`: concrete evaluation on
  $X^2 + 1 \in \mathbb{C}[X]$.

## Source correspondence
- Zero locus $\mathcal{Z}(P)$, critical points $\mathrm{Crit}(P) = \mathcal{Z}(P')$, and critical
  values $\mathcal{V}(P) = P(\mathrm{Crit}(P))$ (`FTA.tex`, lines
  165–167, 197): `Papers.arxiv_2304_03776.newtonZeroSet`,
  `Papers.arxiv_2304_03776.newtonZeroSet_def`, `Papers.arxiv_2304_03776.mem_newtonZeroSet`,
  `Papers.arxiv_2304_03776.mem_newtonZeroSet_iff_isRoot`,
  `Papers.arxiv_2304_03776.newtonZeroSet_derivative`,
  `Papers.arxiv_2304_03776.isClosed_newtonZeroSet`,
  `Papers.arxiv_2304_03776.isClosed_criticalPoints`,
  `Papers.arxiv_2304_03776.isOpen_compl_criticalPoints`,
  `Papers.arxiv_2304_03776.degree_pos_iff_forall_ne_C`,
  `Papers.arxiv_2304_03776.finite_criticalPoints_of_degree_pos`,
  `Papers.arxiv_2304_03776.image_eval_criticalPoints_eq_criticalValues_of_degree_pos`,
  `Papers.arxiv_2304_03776.zero_mem_criticalValues_iff_exists_mem_criticalPoints_newtonZeroSet`.
- Sublevel set $\mathcal{B}(z)$ and compactness via $\lim_{|z| \to \infty} |P(z)| = +\infty$
  (`FTA.tex`, equation `\label{eq:Lyapunov}` discussion, lines
  189–190): `Papers.arxiv_2304_03776.newtonSublevel`,
  `Papers.arxiv_2304_03776.newtonSublevel_def`, `Papers.arxiv_2304_03776.mem_newtonSublevel`,
  `Papers.arxiv_2304_03776.self_mem_newtonSublevel`,
  `Papers.arxiv_2304_03776.newtonZeroSet_subset_newtonSublevel`,
  `Papers.arxiv_2304_03776.isClosed_newtonSublevel`,
  `Papers.arxiv_2304_03776.tendsto_norm_eval_cocompact_atTop_of_degree_pos`,
  `Papers.arxiv_2304_03776.isCompact_newtonSublevel`.
- Leading-term asymptotics $\lim_{|z| \to \infty} z^{-d} P(z) = \alpha$ and ray selection
  $z_0 = r e^{i \vartheta}$ with $P(z_0) \ne 0$ and $\arg P(z_0) \notin \arg(\mathcal{V}(P))$
  (`FTA.tex`, lines 204–206):
  `Papers.arxiv_2304_03776.exists_degree_tendsto_inv_pow_mul_eval_cocompact`,
  `Papers.arxiv_2304_03776.exists_ray_arg_eval_notMem_image_criticalValues`,
  `Papers.arxiv_2304_03776.notMem_criticalPoints_of_arg_eval_notMem_image_criticalValues`,
  `Papers.arxiv_2304_03776.exists_notMem_criticalPoints_and_arg_eval_notMem_image_criticalValues`.
- Concrete non-vacuity checks on $X^2 + 1 \in \mathbb{C}[X]$:
  `Papers.arxiv_2304_03776.degree_X_sq_add_one_complex_pos`,
  `Papers.arxiv_2304_03776.criticalPoints_X_sq_add_one_complex`,
  `Papers.arxiv_2304_03776.criticalValues_X_sq_add_one_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03776

open Polynomial
open scoped Polynomial Topology

/-! ### 1. Zero locus and critical loci -/

/-- The zero locus $\mathcal{Z}(P) = \{z \in \mathbb{C} \mid P(z) = 0\}$ of a complex polynomial
$P \in \mathbb{C}[X]$. -/
def newtonZeroSet (P : ℂ[X]) : Set ℂ :=
  {z : ℂ | P.eval z = 0}

/-- Definitional unfolding of `Papers.arxiv_2304_03776.newtonZeroSet`. -/
lemma newtonZeroSet_def (P : ℂ[X]) : newtonZeroSet P = {z : ℂ | P.eval z = 0} := by
  ext z
  rfl

/-- A complex number $z \in \mathbb{C}$ belongs to `Papers.arxiv_2304_03776.newtonZeroSet` of
$P \in \mathbb{C}[X]$ if and only if $P(z) = 0$. -/
@[simp, grind =] lemma mem_newtonZeroSet {P : ℂ[X]} {z : ℂ} :
    z ∈ newtonZeroSet P ↔ P.eval z = 0 := Iff.rfl

/-- Membership in `Papers.arxiv_2304_03776.newtonZeroSet` of $P \in \mathbb{C}[X]$ is equivalent
to `Polynomial.IsRoot`. -/
lemma mem_newtonZeroSet_iff_isRoot {P : ℂ[X]} {z : ℂ} :
    z ∈ newtonZeroSet P ↔ P.IsRoot z := Iff.rfl

/-- For any complex polynomial $P \in \mathbb{C}[X]$, the zero locus $\mathcal{Z}(P')$ of its
formal derivative $P'$ coincides with its critical locus $\mathrm{Crit}(P)$
(`Polynomial.criticalPoints`). -/
@[simp] lemma newtonZeroSet_derivative (P : ℂ[X]) :
    newtonZeroSet P.derivative = P.criticalPoints := by
  ext z
  rw [mem_newtonZeroSet, mem_criticalPoints]

/-- For any complex polynomial $P \in \mathbb{C}[X]$, its zero locus $\mathcal{Z}(P)$ is closed in
$\mathbb{C}$. -/
lemma isClosed_newtonZeroSet (P : ℂ[X]) : IsClosed (newtonZeroSet P) :=
  isClosed_eq P.continuous continuous_const

/-- For any complex polynomial $P \in \mathbb{C}[X]$, its critical locus $\mathrm{Crit}(P)$ is
closed in $\mathbb{C}$. -/
lemma isClosed_criticalPoints (P : ℂ[X]) : IsClosed P.criticalPoints := by
  rw [← newtonZeroSet_derivative]
  exact isClosed_newtonZeroSet P.derivative

/-- For any complex polynomial $P \in \mathbb{C}[X]$, the complement $\mathbb{C} \setminus
\mathrm{Crit}(P)$ of its critical locus is open in $\mathbb{C}$. -/
lemma isOpen_compl_criticalPoints (P : ℂ[X]) : IsOpen P.criticalPointsᶜ :=
  (isClosed_criticalPoints P).isOpen_compl

/-- A complex polynomial $P \in \mathbb{C}[X]$ has positive degree ($0 < \deg P$) if and only if
$P$ is not equal to any constant polynomial $C(c)$ ($c \in \mathbb{C}$). -/
lemma degree_pos_iff_forall_ne_C {P : ℂ[X]} :
    0 < P.degree ↔ ∀ c : ℂ, P ≠ Polynomial.C c := by
  constructor
  · intro hP c hEq
    subst hEq
    exact not_lt_of_ge degree_C_le hP
  · intro hne
    by_contra hle
    push Not at hle
    exact hne (P.coeff 0) (eq_C_of_degree_le_zero hle)

/-- Every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$) has finitely many
critical points in $\mathbb{C}$. -/
lemma finite_criticalPoints_of_degree_pos {P : ℂ[X]} (hP : 0 < P.degree) :
    P.criticalPoints.Finite :=
  criticalPoints_finite (Nat.succ_le_of_lt (natDegree_pos_iff_degree_pos.mpr hP))

/-- For every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$), the evaluation
image $P(\mathrm{Crit}(P))$ of its critical points coincides with its critical values
$\mathcal{V}(P)$ (`Polynomial.criticalValues`). -/
lemma image_eval_criticalPoints_eq_criticalValues_of_degree_pos {P : ℂ[X]} (hP : 0 < P.degree) :
    P.eval '' P.criticalPoints = P.criticalValues ℂ :=
  image_criticalPoints_eq_criticalValues
    (derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr hP).ne')

/-- For every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$), $0$ belongs to
the critical values $\mathcal{V}(P)$ if and only if some critical point $c \in \mathrm{Crit}(P)$
belongs to the zero locus $\mathcal{Z}(P)$. -/
lemma zero_mem_criticalValues_iff_exists_mem_criticalPoints_newtonZeroSet {P : ℂ[X]}
    (hP : 0 < P.degree) :
    (0 : ℂ) ∈ P.criticalValues ℂ ↔ ∃ c ∈ P.criticalPoints, c ∈ newtonZeroSet P := by
  rw [← image_eval_criticalPoints_eq_criticalValues_of_degree_pos hP, Set.mem_image]
  simp only [mem_newtonZeroSet]

/-! ### 2. Sublevel set $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le |P(z)|\}$ -/

/-- The polynomial sublevel set $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le |P(z)|\}$ of
$P \in \mathbb{C}[X]$ at level $|P(z)|$. -/
def newtonSublevel (P : ℂ[X]) (z : ℂ) : Set ℂ :=
  {y : ℂ | ‖P.eval y‖ ≤ ‖P.eval z‖}

/-- Definitional unfolding of `Papers.arxiv_2304_03776.newtonSublevel`. -/
lemma newtonSublevel_def (P : ℂ[X]) (z : ℂ) :
    newtonSublevel P z = {y : ℂ | ‖P.eval y‖ ≤ ‖P.eval z‖} := by
  ext y
  rfl

/-- A complex number $y \in \mathbb{C}$ belongs to `Papers.arxiv_2304_03776.newtonSublevel`
$\mathcal{B}(z)$ of $P \in \mathbb{C}[X]$ if and only if $|P(y)| \le |P(z)|$. -/
@[simp, grind =] lemma mem_newtonSublevel {P : ℂ[X]} {z y : ℂ} :
    y ∈ newtonSublevel P z ↔ ‖P.eval y‖ ≤ ‖P.eval z‖ := Iff.rfl

/-- Every point $z \in \mathbb{C}$ belongs to its own sublevel set $\mathcal{B}(z)$ for any
$P \in \mathbb{C}[X]$. -/
lemma self_mem_newtonSublevel (P : ℂ[X]) (z : ℂ) : z ∈ newtonSublevel P z :=
  mem_newtonSublevel.mpr le_rfl

/-- For any $P \in \mathbb{C}[X]$ and $z \in \mathbb{C}$, the zero locus $\mathcal{Z}(P)$ is
contained in the sublevel set $\mathcal{B}(z)$. -/
lemma newtonZeroSet_subset_newtonSublevel (P : ℂ[X]) (z : ℂ) :
    newtonZeroSet P ⊆ newtonSublevel P z := by
  intro y hy
  rw [mem_newtonSublevel, mem_newtonZeroSet.mp hy, norm_zero]
  exact norm_nonneg (P.eval z)

/-- For any $P \in \mathbb{C}[X]$ and $z \in \mathbb{C}$, the sublevel set $\mathcal{B}(z)$ is
closed in $\mathbb{C}$. -/
lemma isClosed_newtonSublevel (P : ℂ[X]) (z : ℂ) : IsClosed (newtonSublevel P z) :=
  isClosed_le P.continuous.norm continuous_const

/-- Coercivity of non-constant complex polynomials: if $0 < \deg P$, then $|P(y)| \to +\infty$
along `Filter.cocompact ℂ`. -/
lemma tendsto_norm_eval_cocompact_atTop_of_degree_pos {P : ℂ[X]} (hP : 0 < P.degree) :
    Filter.Tendsto (fun y : ℂ ↦ ‖P.eval y‖) (Filter.cocompact ℂ) Filter.atTop :=
  P.tendsto_norm_atTop hP tendsto_norm_cocompact_atTop

/-- For every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$) and every
$z \in \mathbb{C}$, the sublevel set $\mathcal{B}(z) = \{y \in \mathbb{C} \mid |P(y)| \le |P(z)|\}$
is compact. -/
theorem isCompact_newtonSublevel {P : ℂ[X]} (hP : 0 < P.degree) (z : ℂ) :
    IsCompact (newtonSublevel P z) := by
  have hev : ∀ᶠ y : ℂ in Filter.cocompact ℂ, ‖P.eval z‖ < ‖P.eval y‖ :=
    (tendsto_norm_eval_cocompact_atTop_of_degree_pos hP).eventually
      (Filter.eventually_gt_atTop ‖P.eval z‖)
  rcases Filter.mem_cocompact.mp hev with ⟨K, hK_compact, hK_compl⟩
  refine hK_compact.of_isClosed_subset (isClosed_newtonSublevel P z) fun y hy ↦ ?_
  by_contra hyK
  exact not_lt_of_ge (mem_newtonSublevel.mp hy) (hK_compl hyK)

/-! ### 3. Leading-term asymptotics and ray-argument selection -/

/-- Every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$) admits a positive
integer degree $d \ge 1$ with $\deg P = d$, nonzero leading coefficient $\alpha \ne 0$, and
cocompact limit $\lim_{|z| \to \infty} z^{-d} P(z) = \alpha$. -/
theorem exists_degree_tendsto_inv_pow_mul_eval_cocompact {P : ℂ[X]} (hP : 0 < P.degree) :
    ∃ d : ℕ, 1 ≤ d ∧ P.degree = d ∧ P.leadingCoeff ≠ 0 ∧
      Filter.Tendsto (fun z : ℂ ↦ (z ^ d)⁻¹ * P.eval z)
        (Filter.cocompact ℂ) (𝓝 P.leadingCoeff) := by
  let d := P.natDegree
  have hP0 : P ≠ 0 := ne_zero_of_degree_gt hP
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (natDegree_pos_iff_degree_pos.mpr hP)
  have hdeg : P.degree = d := degree_eq_natDegree hP0
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  refine ⟨d, hd1, hdeg, hlead, ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  rcases P.isEquivalent_cobounded_leading_monomial.exists_eq_mul with ⟨φ, hφ, hEq⟩
  have hz0 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  have hlim : Filter.Tendsto (fun z : ℂ ↦ φ z * P.leadingCoeff)
      (Bornology.cobounded ℂ) (𝓝 P.leadingCoeff) := by
    simpa only [one_mul] using hφ.mul_const P.leadingCoeff
  refine hlim.congr' ?_
  filter_upwards [hEq, hz0] with z hz hz_ne
  have hzd : z ^ d ≠ 0 := pow_ne_zero d hz_ne
  dsimp only [Pi.mul_apply] at hz ⊢
  rw [hz]
  calc φ z * P.leadingCoeff
      = φ z * P.leadingCoeff * ((z ^ d)⁻¹ * z ^ d) := by rw [inv_mul_cancel₀ hzd, mul_one]
    _ = (z ^ d)⁻¹ * (φ z * (P.leadingCoeff * z ^ d)) := by ring

/-- For every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$), there exists a
ray angle $\vartheta \in \mathbb{R}$ such that for all sufficiently large radii $r > 0$,
$P(r e^{i \vartheta}) \ne 0$ and $\arg P(r e^{i \vartheta}) \notin \arg(\mathcal{V}(P))$. -/
theorem exists_ray_arg_eval_notMem_image_criticalValues {P : ℂ[X]} (hP : 0 < P.degree) :
    ∃ θ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      0 < r ∧
        P.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 ∧
        Complex.arg (P.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∉
          Complex.arg '' P.criticalValues ℂ := by
  rcases exists_degree_tendsto_inv_pow_mul_eval_cocompact hP with ⟨d, hd1, _, hα, hlim_cocompact⟩
  let α : ℂ := P.leadingCoeff
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hα_norm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hα_norm_ne : ‖α‖ ≠ 0 := hα_norm_pos.ne'
  have hα_norm_c_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_norm_ne
  have hunit_ne : α / (‖α‖ : ℂ) ≠ 0 := div_ne_zero hα hα_norm_c_ne
  let B : Set ℝ := Complex.arg '' P.criticalValues ℂ
  have hB_fin : B.Finite := (P.criticalValues_finite (S := ℂ)).image Complex.arg
  let F : Set ℂ := (fun β : ℝ ↦ Complex.exp ((β : ℂ) * Complex.I)) '' B ∪ {-1}
  have hF_fin : F.Finite := (hB_fin.image _).union (Set.finite_singleton (-1))
  let u : ℝ → ℂ :=
    fun θ : ℝ ↦ (α / (‖α‖ : ℂ)) * Complex.exp ((((d : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  let I : Set ℝ := Set.Ioo (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ))
  have hI_lt : -Real.pi / (d : ℝ) < Real.pi / (d : ℝ) :=
    div_lt_div_of_pos_right (neg_lt_self Real.pi_pos) hd_pos
  have hu_inj : Set.InjOn u I := by
    intro θ₁ hθ₁ θ₂ hθ₂ hu_eq
    have hexp_eq :
        Complex.exp ((((d : ℝ) * θ₁ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((((d : ℝ) * θ₂ : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ hunit_ne hu_eq
    have harg_of_mem : ∀ {θ : ℝ}, θ ∈ I →
        Complex.arg (Complex.exp ((((d : ℝ) * θ : ℝ) : ℂ) * Complex.I)) = (d : ℝ) * θ := by
      intro θ hθ
      have hmem : (d : ℝ) * θ ∈ Set.Ioc (-Real.pi) Real.pi := by
        refine ⟨?_, ?_⟩
        · have h1 := (div_lt_iff₀ hd_pos).mp hθ.1
          linarith
        · have h2 := (lt_div_iff₀ hd_pos).mp hθ.2
          linarith
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I hmem
    have hdθ : (d : ℝ) * θ₁ = (d : ℝ) * θ₂ := by
      rw [← harg_of_mem hθ₁, hexp_eq, harg_of_mem hθ₂]
    exact mul_left_cancel₀ hd_ne hdθ
  have hdiff_nonempty : ((u '' I) \ F).Nonempty :=
    (((Set.Ioo_infinite hI_lt).image hu_inj).sdiff hF_fin).nonempty
  rcases hdiff_nonempty with ⟨w, ⟨⟨θ, _, rfl⟩, hw_notF⟩⟩
  refine ⟨θ, ?_⟩
  have hw_norm : ‖u θ‖ = 1 := by
    simp only [u, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα_norm_pos, div_self hα_norm_ne, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_ne_neg_one : u θ ≠ -1 := fun hEq ↦ hw_notF (Or.inr hEq)
  have hw_ne_zero : u θ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    exact zero_ne_one hw_norm
  have hw_arg_ne_pi : Complex.arg (u θ) ≠ Real.pi := by
    intro hpi
    have hexp := Complex.norm_mul_exp_arg_mul_I (u θ)
    rw [hw_norm, Complex.ofReal_one, one_mul, hpi, Complex.exp_pi_mul_I] at hexp
    exact hw_ne_neg_one hexp.symm
  have hw_slit : u θ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨hw_arg_ne_pi, hw_ne_zero⟩
  have hw_arg_notB : Complex.arg (u θ) ∉ B := by
    intro hmemB
    apply hw_notF
    refine Or.inl ⟨Complex.arg (u θ), hmemB, ?_⟩
    simpa only [hw_norm, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (u θ)
  let zRay : ℝ → ℂ := fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_zRay : Filter.Tendsto (fun r : ℝ ↦ ‖zRay r‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_id.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
    simp only [zRay, id_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzRay_cocompact : Filter.Tendsto zRay Filter.atTop (Filter.cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact hnorm_zRay
  let E : ℂ := Complex.exp ((((d : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hE_pow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ d = E := by
    rw [← Complex.exp_nat_mul]
    simp only [E, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  let q : ℝ → ℂ := fun r : ℝ ↦ (((r ^ d * ‖α‖)⁻¹ : ℝ) : ℂ) * P.eval (zRay r)
  have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 (u θ)) := by
    have hprod : Filter.Tendsto
        (fun r : ℝ ↦ ((zRay r ^ d)⁻¹ * P.eval (zRay r)) * ((‖α‖ : ℂ)⁻¹ * E))
        Filter.atTop (𝓝 (u θ)) := by
      have htarget : α * ((‖α‖ : ℂ)⁻¹ * E) = u θ := by
        simp only [u, E, div_eq_mul_inv, mul_assoc]
      rw [← htarget]
      exact (hlim_cocompact.comp hzRay_cocompact).mul_const ((‖α‖ : ℂ)⁻¹ * E)
    refine hprod.congr' (Filter.Eventually.of_forall fun r ↦ ?_)
    have hzpow : zRay r ^ d = ((r ^ d : ℝ) : ℂ) * E := by
      rw [mul_pow, hE_pow, Complex.ofReal_pow]
    dsimp only [q]
    rw [hzpow, mul_inv_rev, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv_rev]
    calc (E⁻¹ * ((r ^ d : ℝ) : ℂ)⁻¹ * P.eval (zRay r)) * ((‖α‖ : ℂ)⁻¹ * E)
        = (‖α‖ : ℂ)⁻¹ * ((r ^ d : ℝ) : ℂ)⁻¹ * P.eval (zRay r) * (E⁻¹ * E) := by ring
      _ = ((‖α‖ : ℂ)⁻¹ * ((r ^ d : ℝ) : ℂ)⁻¹) * P.eval (zRay r) := by
          rw [inv_mul_cancel₀ hE_ne, mul_one]
  have hev_q_ne : ∀ᶠ r : ℝ in Filter.atTop, q r ≠ 0 :=
    hq_lim.eventually_ne hw_ne_zero
  have harg_lim :
      Filter.Tendsto (fun r : ℝ ↦ Complex.arg (q r)) Filter.atTop (𝓝 (Complex.arg (u θ))) :=
    (Complex.continuousAt_arg hw_slit).tendsto.comp hq_lim
  have hev_notB : ∀ᶠ r : ℝ in Filter.atTop, Complex.arg (q r) ∈ Bᶜ :=
    harg_lim.eventually (hB_fin.isClosed.isOpen_compl.mem_nhds hw_arg_notB)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hev_q_ne, hev_notB] with r hr hq_ne hnotB
  refine ⟨hr, right_ne_zero_of_mul hq_ne, ?_⟩
  have hscale_pos : 0 < (r ^ d * ‖α‖)⁻¹ :=
    inv_pos.mpr (mul_pos (pow_pos hr d) hα_norm_pos)
  have harg_eq : Complex.arg (q r) = Complex.arg (P.eval (zRay r)) :=
    Complex.arg_real_mul (P.eval (zRay r)) hscale_pos
  rwa [← harg_eq]

/-- For every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$), any point
$z \in \mathbb{C}$ satisfying $\arg P(z) \notin \arg(\mathcal{V}(P))$ lies outside the critical
locus $\mathrm{Crit}(P)$. -/
lemma notMem_criticalPoints_of_arg_eval_notMem_image_criticalValues {P : ℂ[X]} (hP : 0 < P.degree)
    {z : ℂ} (harg : Complex.arg (P.eval z) ∉ Complex.arg '' P.criticalValues ℂ) :
    z ∉ P.criticalPoints := by
  intro hz
  apply harg
  rw [← image_eval_criticalPoints_eq_criticalValues_of_degree_pos hP]
  exact Set.mem_image_of_mem Complex.arg (Set.mem_image_of_mem P.eval hz)

/-- For every non-constant complex polynomial $P \in \mathbb{C}[X]$ ($0 < \deg P$), there exists a
starting point $z_0 \in \mathbb{C} \setminus \mathrm{Crit}(P)$ with $P(z_0) \ne 0$ whose evaluation
argument avoids $\arg(\mathcal{V}(P))$. -/
theorem exists_notMem_criticalPoints_and_arg_eval_notMem_image_criticalValues {P : ℂ[X]}
    (hP : 0 < P.degree) :
    ∃ z₀ : ℂ,
      z₀ ∉ P.criticalPoints ∧
        P.eval z₀ ≠ 0 ∧
        Complex.arg (P.eval z₀) ∉ Complex.arg '' P.criticalValues ℂ := by
  rcases exists_ray_arg_eval_notMem_image_criticalValues hP with ⟨θ, hev⟩
  rcases hev.exists with ⟨r, _, hne, harg⟩
  exact ⟨(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
    notMem_criticalPoints_of_arg_eval_notMem_image_criticalValues hP harg, hne, harg⟩

/-! ### 4. Concrete non-vacuity checks on $X^2 + 1 \in \mathbb{C}[X]$ -/

/-- The quadratic polynomial $X^2 + 1 \in \mathbb{C}[X]$ has positive degree. -/
theorem degree_X_sq_add_one_complex_pos : 0 < (X ^ 2 + 1 : ℂ[X]).degree := by
  have hdeg : (X ^ 2 + 1 : ℂ[X]).degree = ((2 : ℕ) : WithBot ℕ) := by
    simpa only [map_one] using degree_X_pow_add_C (by positivity : 0 < 2) (1 : ℂ)
  rw [hdeg]
  exact Nat.cast_pos.mpr zero_lt_two

/-- The critical locus of $X^2 + 1 \in \mathbb{C}[X]$ is $\{0\}$. -/
theorem criticalPoints_X_sq_add_one_complex :
    (X ^ 2 + 1 : ℂ[X]).criticalPoints = {0} := by
  simpa only [map_one] using criticalPoints_X_sq_add_C (1 : ℂ)

/-- The critical value set of $X^2 + 1 \in \mathbb{C}[X]$ in $\mathbb{C}$ is $\{1\}$. -/
theorem criticalValues_X_sq_add_one_complex :
    (X ^ 2 + 1 : ℂ[X]).criticalValues ℂ = {1} := by
  rw [← image_eval_criticalPoints_eq_criticalValues_of_degree_pos degree_X_sq_add_one_complex_pos,
    criticalPoints_X_sq_add_one_complex, Set.image_singleton]
  simp only [eval_add, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    eval_one, zero_add]

end Papers.arxiv_2304_03776

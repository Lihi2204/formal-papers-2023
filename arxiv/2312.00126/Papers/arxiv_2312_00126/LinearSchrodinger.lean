module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian Beznea, Alexandra Teodor, "Positive
   solutions to semilinear Dirichlet problems with general boundary data", arXiv:2312.00126,
   https://arxiv.org/abs/2312.00126. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianPotential.FeynmanKacBoundary
public import PaperLib.Probability.BrownianPotential.FeynmanKacResolvent
public import Papers.arxiv_2312_00126.ControlledDirichlet

/-!
# Kato Class, Green-Tight Potentials, and Linear Schrödinger Dirichlet Uniqueness

This module formalizes Subsection 2.2 of Lucian Beznea and Alexandra Teodor, *Positive solutions
to semilinear Dirichlet problems with general boundary data* (`arXiv:2312.00126`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_00126.katoKernel`, `Papers.arxiv_2312_00126.IsInKatoClass`,
  `Papers.arxiv_2312_00126.IsGreenTightOn`, `Papers.arxiv_2312_00126.greenTightNormOn`,
  `Papers.arxiv_2312_00126.greenPotentialOp`: dimension-dependent Kato singularity kernel
  $g_d$, Kato class $J$, Green-tightness and norm $\|w\|_D$, and the killed Brownian Green
  potential $G_D q$.
* `Papers.arxiv_2312_00126.greenPotential_continuousOn_and_tendsto_zero`,
  `Papers.arxiv_2312_00126.greenPotential_weak_poisson`: continuity and boundary vanishing
  $\lim_{x \to z} (G_D q)(x) = 0$ and weak Poisson identity $\frac{1}{2}\Delta(G_D q) = -q$ for
  Green-tight weights on bounded regular open sets.
* `Papers.arxiv_2312_00126.remark_2_6_isGreenTight_iff_indicator_in_kato`: equivalence between
  Green-tightness of a Borel function $w$ on $D$ and Kato-class membership $\mathbf{1}_D w \in J$.
* `Papers.arxiv_2312_00126.erratum_kato_exponent_d_ge_three_counterexample`: 3D radial
  counterexample showing that the exponent $|u|^{d - 2}$ printed in the paper's display for $g(u)$
  ($d \ge 3$) admits non-Green-tight functions, whereas the canonical singular exponent
  $\|u\|^{2 - d}$ characterizes Green-tightness.
* `Papers.arxiv_2312_00126.feynmanKacSemigroupOp`,
  `Papers.arxiv_2312_00126.feynmanKacPotentialOp`,
  `Papers.arxiv_2312_00126.IsWeakSchrodingerDirichletSol`,
  `Papers.arxiv_2312_00126.theorem_2_7_schrodinger_uniqueness`: killed Feynman–Kac semigroup
  $T_t$, potential $V$, weak solutions to $\frac{1}{2}\Delta u + q u = 0$ under superharmonic
  control, and uniqueness of bounded continuous weak solutions for nonpositive Kato potentials.
* `Papers.arxiv_2312_00126.erratum_theorem_2_7_positive_potential_counterexample`: 3D radial
  Dirichlet eigenfunction counterexample on $B(0, 1) \subset \mathbb{R}^3$ showing that uniqueness
  fails for general positive Kato potentials without nonpositivity or gaugeability.

## Source correspondence

* `main.tex`:
  - Subsection 2.1 transition (`main.tex:371-450`, Eqs. `(2.2)`–`(2.3)` `\label{Gq=0}`):
    `katoKernel`, `IsInKatoClass`, `IsGreenTightOn`,
    `greenTightNormOn`, `greenPotentialOp`, `greenPotential_continuousOn_and_tendsto_zero`,
    `greenPotential_weak_poisson`.
  - Remark 2.6 (`main.tex:455-457`):
    `remark_2_6_isGreenTight_iff_indicator_in_kato`.
  - Subsection 2.2 (`main.tex:465-498`): `feynmanKacSemigroupOp`, `feynmanKacPotentialOp`,
    `IsWeakSchrodingerDirichletSol`.
  - Theorem 2.7 (`main.tex:500-582`):
    `theorem_2_7_schrodinger_uniqueness_ereal`, `theorem_2_7_schrodinger_uniqueness`.

## Formalization Notes

* `main.tex:375`: the display for $g(u)$ in dimension $d \ge 3$ prints $|u|^{d - 2}$ instead of
  $|u|^{2 - d}$ (contradicting `main.tex:410, 417, 425`); formalized with the singular kernel
  `ProbabilityTheory.katoGreenProfile` ($\|u\|^{2 - d}$ for $d \ge 3$), with the discrepancy
  verified in `erratum_kato_exponent_d_ge_three_counterexample`.
* `main.tex:500-508`: Theorem 2.7 states uniqueness of bounded continuous weak solutions to
  $\frac{1}{2}\Delta u + q u = 0$ for any $q \in J$ without assuming $q \le 0$ (or
  subcriticality/gaugeability); formalized with the sharp hypothesis `∀ x ∈ D, q x ≤ 0`, with
  non-uniqueness at the resonant positive Kato potential $q = \frac{\pi^2}{2}\mathbf{1}_{B(0, 1)}$
  verified in `erratum_theorem_2_7_positive_potential_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00126

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Kato Class, Green-Tight Functions, and Green Potential Regularity -/

/-- Dimension-dependent Kato singularity kernel $g_d$ on $\mathbb{R}^d$. -/
noncomputable def katoKernel (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.katoGreenProfile d u

/-- Explicit definitional unfolding of `katoKernel`. -/
theorem katoKernel_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    katoKernel d u = ProbabilityTheory.katoGreenProfile d u := rfl

/-- In dimensions $d \ge 3$, `katoKernel d u = ‖u‖ ^ (2 - (d : ℝ))`. -/
theorem katoKernel_of_three_le {d : ℕ} (hd : 3 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    katoKernel d u = ‖u‖ ^ (2 - (d : ℝ)) :=
  ProbabilityTheory.katoGreenProfile_of_three_le hd u

/-- Kato class $J$ on $\mathbb{R}^d$: real-valued Borel measurable functions $q$ with vanishing
uniform small-ball integral against `katoKernel d`. -/
def IsInKatoClass {d : ℕ} (q : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ProbabilityTheory.IsKatoClass q

/-- Explicit definitional unfolding of `IsInKatoClass`. -/
theorem isInKatoClass_def {d : ℕ} (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInKatoClass q = ProbabilityTheory.IsKatoClass q := rfl

/-- Logical characterization of `IsInKatoClass`. -/
@[simp, grind =]
theorem isInKatoClass_iff {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsInKatoClass q ↔ ProbabilityTheory.IsKatoClass q := Iff.rfl

/-- Green-tight norm $\|w\|_D = \sup_{x \in D} \int_D |w(y)| \|x - y\|^{2 - d}\,\mathrm{d}y$ on
a domain $D \subseteq \mathbb{R}^d$ ($d \ge 3$). -/
noncomputable def greenTightNormOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ProbabilityTheory.greenTightNorm D w

/-- Explicit definitional unfolding of `greenTightNormOn`. -/
theorem greenTightNormOn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    greenTightNormOn D w = ProbabilityTheory.greenTightNorm D w := rfl

/-- Green-tightness of a real-valued Borel measurable function $w$ on a bounded domain
$D \subseteq \mathbb{R}^d$ ($d \ge 3$). -/
def IsGreenTightOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ProbabilityTheory.IsGreenTight D w

/-- Explicit definitional unfolding of `IsGreenTightOn`. -/
theorem isGreenTightOn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGreenTightOn D w = ProbabilityTheory.IsGreenTight D w := rfl

/-- Logical characterization of `IsGreenTightOn`. -/
@[simp, grind =]
theorem isGreenTightOn_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsGreenTightOn D w ↔ ProbabilityTheory.IsGreenTight D w := Iff.rfl

/-- Green potential operator $(G_D q)(x) = \int_D G_D(x, y) q(y)\,\mathrm{d}y$ of the operator
$\frac{1}{2}\Delta$ on $D \subseteq \mathbb{R}^d$. -/
noncomputable def greenPotentialOp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.brownianGreenPotential d D q x

/-- Explicit definitional unfolding of `greenPotentialOp`. -/
theorem greenPotentialOp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    greenPotentialOp d D q x = ProbabilityTheory.brownianGreenPotential d D q x := rfl

/-- Continuity, uniform bound, and boundary vanishing $\lim_{D \ni x \to z} (G_D q)(x) = 0$ for
any Green-tight weight $q$ on a bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$). -/
theorem greenPotential_continuousOn_and_tendsto_zero {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hsolv : IsClassicalDirichletSolvable D)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTightOn D q) :
    ContinuousOn (greenPotentialOp d D q) D ∧
      (∀ x ∈ D, |greenPotentialOp d D q x| ≤
        ProbabilityTheory.brownianNewtonianConst d * greenTightNormOn D q) ∧
      ∀ z ∈ frontier D, Tendsto (greenPotentialOp d D q) (𝓝[D] z) (𝓝 0) := by
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    (isClassicalDirichletSolvable_iff_forall_exists_isBarrier hD hbdd).mp hsolv
  refine ⟨ProbabilityTheory.continuousOn_brownianGreenPotential_of_isGreenTight hd hD hbdd hreg hq,
    fun x hx ↦ (ProbabilityTheory.abs_brownianGreenPotential_le_greenTightNorm hd hD hq x).2.2,
    ProbabilityTheory.tendsto_brownianGreenPotential_nhdsWithin_zero_of_isGreenTight
      hd hD hbdd hreg hq⟩

/-- Weak Poisson identity $\frac{1}{2}\Delta(G_D q) = -q$ on $D$: for every smooth test function
$\psi \in C_c^\infty(D)$, $\frac{1}{2}\int_D (G_D q)(x)\,\Delta\psi(x)\,\mathrm{d}x =
-\int_D q(x)\,\psi(x)\,\mathrm{d}x$. -/
theorem greenPotential_weak_poisson {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hsolv : IsClassicalDirichletSolvable D)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTightOn D q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ D) :
    (1 / 2 : ℝ) * ∫ x in D, greenPotentialOp d D q x * Laplacian.laplacian ψ x =
      -(∫ x in D, q x * ψ x) := by
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    (isClassicalDirichletSolvable_iff_forall_exists_isBarrier hD hbdd).mp hsolv
  exact ProbabilityTheory.integral_brownianGreenPotential_mul_laplacian_of_isGreenTight
    hd hD hbdd hreg hq hψ hsupp hsub

/-- Characterization of Green-tight functions on a bounded open set $D \subseteq \mathbb{R}^d$
($d \ge 3$): a real-valued Borel measurable function $w$ is Green-tight on $D$ if and only if its
zero extension $\mathbf{1}_D w$ belongs to the Kato class $J$. -/
theorem remark_2_6_isGreenTight_iff_indicator_in_kato {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Measurable w) :
    IsGreenTightOn D w ↔ IsInKatoClass (D.indicator w) :=
  ProbabilityTheory.isGreenTight_iff_isKatoClass_indicator hd hD hbdd hw

/-- Counterexample for the typo $|u|^{d - 2}$ in the paper's display for $g(u)$ ($d \ge 3$):
on $D = B(0, 1) \subset \mathbb{R}^3$, the integrable radial function $w(y) = \|y\|^{-5/2}$
satisfies the small-ball limit with exponent $d - 2 = 1$, yet fails `IsGreenTightOn D w` and
`IsInKatoClass (D.indicator w)`. -/
theorem erratum_kato_exponent_d_ge_three_counterexample :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ (-(5 / 2 : ℝ))
    IntegrableOn w D volume ∧
      ¬ IsGreenTightOn D w ∧
      ¬ IsInKatoClass (D.indicator w) ∧
      Tendsto (fun α : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 3),
        ∫ y in Metric.ball x α,
          ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|)
        (𝓝[>] 0) (𝓝 0) :=
  ProbabilityTheory.not_isGreenTight_rpow_neg_five_halves_unitBall_three

/-! ### 2. Feynman–Kac Semigroup, Potential Operator, and Linear Schrödinger Uniqueness -/

/-- Killed Feynman–Kac semigroup $T_t f(x) = \mathbb{E}^x[\mathrm{e}^{\int_0^t q(X_s)\,\mathrm{d}s}
f(X_t) \mathbf{1}_{\{t < \tau_D\}}]$ on $D \subseteq \mathbb{R}^d$. -/
noncomputable def feynmanKacSemigroupOp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.brownianFeynmanKacSemigroup d D q f t x

/-- Explicit definitional unfolding of `feynmanKacSemigroupOp`. -/
theorem feynmanKacSemigroupOp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    feynmanKacSemigroupOp d D q f t x =
      ProbabilityTheory.brownianFeynmanKacSemigroup d D q f t x := rfl

/-- Potential operator $V f(x) = \int_0^\infty T_t f(x)\,\mathrm{d}t =
\mathbb{E}^x[\int_0^{\tau_D} \mathrm{e}^{\int_0^t q(X_s)\,\mathrm{d}s} f(X_t)\,\mathrm{d}t]$
on $D \subseteq \mathbb{R}^d$. -/
noncomputable def feynmanKacPotentialOp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.brownianFeynmanKacPotential d D q f x

/-- Explicit definitional unfolding of `feynmanKacPotentialOp`. -/
theorem feynmanKacPotentialOp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    feynmanKacPotentialOp d D q f x =
      ProbabilityTheory.brownianFeynmanKacPotential d D q f x := rfl

/-- Uniform exit-time bound $0 \le (V 1)(x) \le \mathbb{E}^x[\tau_D] \le R^2 / d$ when $q \le 0$
on a bounded open set $D \subseteq B(0, R) \subset \mathbb{R}^d$. -/
theorem feynmanKacPotential_one_le_exitTime {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hsub : D ⊆ Metric.ball 0 R) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_m : Measurable q)
    (hq_le : ∀ y ∈ D, q y ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ feynmanKacPotentialOp d D q 1 x ∧
      feynmanKacPotentialOp d D q 1 x ≤
        ∫ ω, (ProbabilityTheory.stableExitTime d 2 D ω).toReal
          ∂(ProbabilityTheory.stablePathMeasure d 2 x) ∧
      (∫ ω, (ProbabilityTheory.stableExitTime d 2 D ω).toReal
        ∂(ProbabilityTheory.stablePathMeasure d 2 x)) ≤ R ^ 2 / (d : ℝ) :=
  ProbabilityTheory.brownianFeynmanKacPotential_one_le_exitTime hd hR hD hsub hq_m hq_le x

/-- Feynman–Kac resolvent identity $V(q f) = G_D(q f) + V(q\,G_D(q f))$ for a nonpositive
Green-tight potential $q \le 0$ and Green-tight weight $f$ on a bounded open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$). -/
theorem feynmanKacPotential_resolvent_eq {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {q f : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTightOn D q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hf : IsGreenTightOn D f) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    feynmanKacPotentialOp d D q f x =
      greenPotentialOp d D f x +
        feynmanKacPotentialOp d D q (fun y ↦ q y * greenPotentialOp d D f y) x :=
  (ProbabilityTheory.brownianFeynmanKacPotential_resolvent_eq_of_isGreenTight
    hd hD hbdd hq hq_le hf hx).2

/-- Weak solution to the linear Dirichlet problem associated with $\frac{1}{2}\Delta + q$ and
extended-real boundary datum $\phi$: a function $u$ continuous on $D$, solving
$\frac{1}{2}\Delta u + q u = 0$ weakly on $D$, and converging to $\phi$ controlled by a
superharmonic function $k$ on $D$. -/
def IsWeakSchrodingerDirichletSol {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → EReal)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u D ∧
    ProbabilityTheory.IsWeakSchrodingerOn D q u ∧
    ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
      InnerProductSpace.IsSuperharmonicOn k D ∧ Filter.TendstoControlled D u k ϕ

/-- Explicit definitional unfolding of `IsWeakSchrodingerDirichletSol`. -/
theorem isWeakSchrodingerDirichletSol_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → EReal)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakSchrodingerDirichletSol D q ϕ u =
      (ContinuousOn u D ∧
        ProbabilityTheory.IsWeakSchrodingerOn D q u ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧ Filter.TendstoControlled D u k ϕ) := rfl

/-- Logical characterization of `IsWeakSchrodingerDirichletSol`. -/
@[simp, grind =]
theorem isWeakSchrodingerDirichletSol_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → EReal}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakSchrodingerDirichletSol D q ϕ u ↔
      ContinuousOn u D ∧
        ProbabilityTheory.IsWeakSchrodingerOn D q u ∧
        ∃ k : EuclideanSpace ℝ (Fin d) → ℝ,
          InnerProductSpace.IsSuperharmonicOn k D ∧ Filter.TendstoControlled D u k ϕ := Iff.rfl

/-- Uniqueness of bounded continuous weak solutions to the linear Dirichlet problem for
$\frac{1}{2}\Delta + q$ with general extended-real boundary data $\phi$ on a bounded regular
open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), for any nonpositive Kato-class potential $q$
($\mathbf{1}_D q \in J$, $q \le 0$ on $D$). -/
theorem theorem_2_7_schrodinger_uniqueness_ereal {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hsolv : IsClassicalDirichletSolvable D)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_kato : IsInKatoClass (D.indicator q))
    (hq_le : ∀ x ∈ D, q x ≤ 0)
    {ϕ : EuclideanSpace ℝ (Fin d) → EReal}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_bdd : BddAbove ((fun x ↦ |u₁ x|) '' D))
    (hu₂_bdd : BddAbove ((fun x ↦ |u₂ x|) '' D))
    (hsol₁ : IsWeakSchrodingerDirichletSol D q ϕ u₁)
    (hsol₂ : IsWeakSchrodingerDirichletSol D q ϕ u₂) :
    EqOn u₁ u₂ D := by
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    (isClassicalDirichletSolvable_iff_forall_exists_isBarrier hD hbdd).mp hsolv
  have hq_meas_D : Measurable (D.indicator q) := hq_kato.1
  have hgt_ind : ProbabilityTheory.IsGreenTight D (D.indicator q) :=
    (ProbabilityTheory.isGreenTight_iff_isKatoClass_indicator hd hD hbdd hq_meas_D).mpr
      (by rwa [Set.indicator_indicator, Set.inter_self])
  have hq_ind_le : ∀ x ∈ D, D.indicator q x ≤ 0 := fun x hx ↦ by
    simp [hx, hq_le x hx]
  have hweak_ind : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      ProbabilityTheory.IsWeakSchrodingerOn D q u →
      ProbabilityTheory.IsWeakSchrodingerOn D (D.indicator q) u := by
    intro u ⟨_, hu_loc, hqu_loc, hpair⟩
    refine ⟨hD, hu_loc,
      hqu_loc.congr ((ae_restrict_mem hD.measurableSet).mono fun x hx ↦ by simp [Pi.mul_apply, hx]),
      fun ψ hψ hsupp hsub ↦ ?_⟩
    have hcongr : (∫ x in D, D.indicator q x * u x * ψ x) = ∫ x in D, q x * u x * ψ x :=
      setIntegral_congr_fun hD.measurableSet fun x hx ↦ by simp [hx]
    rw [hcongr]
    exact hpair ψ hψ hsupp hsub
  obtain ⟨M₁, hM₁⟩ := hu₁_bdd
  obtain ⟨M₂, hM₂⟩ := hu₂_bdd
  obtain ⟨hu₁_cont, hu₁_weak, k₁, hk₁, htc₁⟩ := hsol₁
  obtain ⟨hu₂_cont, hu₂_weak, k₂, hk₂, htc₂⟩ := hsol₂
  exact ProbabilityTheory.eqOn_of_isWeakSchrodingerOn_tendstoControlled hd hD hbdd hreg
    hgt_ind hq_ind_le hu₁_cont hu₂_cont
    ⟨M₁, fun x hx ↦ hM₁ (mem_image_of_mem _ hx)⟩
    ⟨M₂, fun x hx ↦ hM₂ (mem_image_of_mem _ hx)⟩
    (hweak_ind hu₁_weak) (hweak_ind hu₂_weak) hk₁ hk₂ htc₁ htc₂

/-- Uniqueness of bounded continuous weak solutions to the linear Dirichlet problem for
$\frac{1}{2}\Delta + q$ with bounded nonnegative Borel boundary data $\phi \in b\mathcal{B}_+
(\partial D)$ on a bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), for any
nonpositive Kato-class potential $q$ ($\mathbf{1}_D q \in J$, $q \le 0$ on $D$). -/
theorem theorem_2_7_schrodinger_uniqueness {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hsolv : IsClassicalDirichletSolvable D)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_kato : IsInKatoClass (D.indicator q))
    (hq_le : ∀ x ∈ D, q x ≤ 0)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (_hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_bdd : BddAbove ((fun x ↦ |u₁ x|) '' D))
    (hu₂_bdd : BddAbove ((fun x ↦ |u₂ x|) '' D))
    (hsol₁ : IsWeakSchrodingerDirichletSol D q (fun y ↦ (ϕ y : EReal)) u₁)
    (hsol₂ : IsWeakSchrodingerDirichletSol D q (fun y ↦ (ϕ y : EReal)) u₂) :
    EqOn u₁ u₂ D :=
  theorem_2_7_schrodinger_uniqueness_ereal hd hD hbdd hsolv hq_kato hq_le
    hu₁_bdd hu₂_bdd hsol₁ hsol₂

/-- Counterexample showing that Theorem 2.7 fails for positive Kato potentials when $q \le 0$ is
omitted: on $D = B(0, 1) \subset \mathbb{R}^3$ with $q = \frac{\pi^2}{2}\mathbf{1}_{B(0, 1)}
\in J$ and $\phi = 0 \in b\mathcal{B}_+(\partial D)$, the radial Dirichlet eigenfunction
$u_1(x) = \sin(\pi \|x\|) / \|x\|$ and $u_2 = 0$ are two distinct bounded continuous weak
solutions to $\frac{1}{2}\Delta u + q u = 0$ with boundary data $0$. -/
theorem erratum_theorem_2_7_positive_potential_counterexample :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := D.indicator fun _ ↦ Real.pi ^ 2 / 2
    let u₁ : EuclideanSpace ℝ (Fin 3) → ℝ := ProbabilityTheory.radialSchrodingerEigenfun
    let u₂ : EuclideanSpace ℝ (Fin 3) → ℝ := 0
    IsClassicalDirichletSolvable D ∧
      IsInKatoClass (D.indicator q) ∧
      IsBddNonnegBorelOn (frontier D) 0 ∧
      BddAbove ((fun x ↦ |u₁ x|) '' D) ∧
      BddAbove ((fun x ↦ |u₂ x|) '' D) ∧
      IsWeakSchrodingerDirichletSol D q 0 u₁ ∧
      IsWeakSchrodingerDirichletSol D q 0 u₂ ∧
      u₁ 0 ≠ u₂ 0 := by
  intro D q u₁ u₂
  obtain ⟨hq_kato, _hgt_q, _hreg_ball, hu₁_cd, hu₁_bdd, hu₁_weak, hu₁_tc, hu₂_weak, hu₂_tc,
    hu₁_zero, hu₁_ne⟩ := ProbabilityTheory.radialSchrodingerEigenfun_counterexample_unitBall_three
  have hq_ind : D.indicator q = q := by
    dsimp only [q]
    rw [Set.indicator_indicator, Set.inter_self]
  have hsolv : IsClassicalDirichletSolvable D :=
    isClassicalDirichletSolvable_ball (by norm_num) zero_lt_one
  have hϕ_bdd : IsBddNonnegBorelOn (frontier D) 0 :=
    ⟨measurable_zero, fun _ _ ↦ le_rfl, 0, fun _ _ ↦ le_rfl⟩
  have hu₁_abs_bdd : BddAbove ((fun x ↦ |u₁ x|) '' D) := by
    obtain ⟨R, _, hR⟩ := hu₁_bdd.exists_pos_norm_le
    exact ⟨R, forall_mem_image.mpr fun x hx ↦ by
      simpa [u₁, Real.norm_eq_abs] using hR (u₁ x) (mem_image_of_mem u₁ hx)⟩
  have hu₂_bdd : BddAbove ((fun x ↦ |u₂ x|) '' D) :=
    ⟨0, forall_mem_image.mpr fun _ _ ↦ by simp [u₂]⟩
  refine ⟨hsolv, by rw [hq_ind]; exact hq_kato, hϕ_bdd, hu₁_abs_bdd, hu₂_bdd,
    ⟨hu₁_cd.continuous.continuousOn, hu₁_weak, 0,
      InnerProductSpace.isSuperharmonicOn_zero Metric.isOpen_ball, hu₁_tc⟩,
    ⟨continuousOn_const, hu₂_weak, 0,
      InnerProductSpace.isSuperharmonicOn_zero Metric.isOpen_ball, hu₂_tc⟩,
    by simp [u₁, u₂, hu₁_zero]⟩

end Papers.arxiv_2312_00126

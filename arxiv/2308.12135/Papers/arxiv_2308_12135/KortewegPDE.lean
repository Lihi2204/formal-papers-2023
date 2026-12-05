module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.EulerPDE

/-!
# Relativistic Barotropic Euler–Korteweg PDEs

Formalization of Section 3 (barotropic Korteweg fluids, the $(\bar f, \nu)$ formulation, and 1D
stationary profile identities) of Heinrich Freistühler, *On Phase Boundaries in Relativistic
Korteweg Fluids* (`arXiv:2308.12135v1`, `main.tex`). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_12135.extendedEnergy` ($\bar\rho$),
  `Papers.arxiv_2308_12135.extendedLichnerowicz` ($\bar f$),
  `Papers.arxiv_2308_12135.extendedPressure` ($\bar p$),
  `Papers.arxiv_2308_12135.kortewegNonScalar` ($\check K^{\alpha\beta}$),
  `Papers.arxiv_2308_12135.kortewegTensor` ($K^{\alpha\beta}$), and
  `Papers.arxiv_2308_12135.kortewegStressTensor` ($\bar T^{\alpha\beta}$), with zero-capillarity
  and 1D profile specialization lemmas (`extendedEnergy_comp_one`, `extendedLichnerowicz_comp_one`).
* `Papers.arxiv_2308_12135.extendedLichnerowicz_eq_eulerLagrange`: equivalence of $\bar f$ with
  the Euler–Lagrange variational derivative $\delta\bar\rho/\delta\nu$.
* `Papers.arxiv_2308_12135.tensorDiv_kortewegStressTensor_eq`,
  `Papers.arxiv_2308_12135.minkowskiInner_tensorDiv_kortewegStressTensor_eq`: divergence and
  velocity-projection identities for $\bar T^{\alpha\beta}$.
* `Papers.arxiv_2308_12135.korteweg_sufficiency`,
  `Papers.arxiv_2308_12135.korteweg_iff_of_dense_ne_zero`, and
  `Papers.arxiv_2308_12135.not_korteweg_forward_of_extendedLichnerowicz_eq_zero`: repaired
  Section 3 equivalence and Erratum 2 counterexample.

## Source correspondence

* Section 3 definitions (`lines 352–389`): `extendedEnergy`, `extendedLichnerowicz`,
  `extendedPressure`, `kortewegNonScalar`, `kortewegTensor`, `kortewegStressTensor`,
  `extendedLichnerowicz_eq_eulerLagrange`.
* Section 3 equivalence (`lines 390–404`): `korteweg_sufficiency`,
  `korteweg_iff_of_dense_ne_zero`, `not_korteweg_forward_of_extendedLichnerowicz_eq_zero`.
* 1D stationary profile formulas (`lines 552–557`): `extendedEnergy_comp_one`,
  `extendedLichnerowicz_comp_one`.

## Formalization Notes

In `arXiv:2308.12135v1`, Section 3 (`lines 390–404`) asserts unconditionally for smooth solutions
that $\bar T^{\alpha\beta}_{,\beta} = 0$ iff $(\nu U^\beta)_{,\beta} = 0$ and
$U^\beta(\bar f U^\alpha)_{,\beta} + \bar f^{,\alpha} = 0$. The forward implication fails where
$\bar f$ vanishes on a nonempty open set: on $\Omega = \mathbb{R}^4$, $r(\nu) = \nu^2$,
$\kappa \equiv 1$, $U = (\sqrt{2}, 1, 0, 0)$, and $\nu(x) = \exp(\sqrt{2}\,x^1) > 0$ satisfy
$\bar f \equiv 0$ and $\bar T^{\alpha\beta}_{,\beta} \equiv 0$ while $(\nu U^\beta)_{,\beta} \ne 0$
(`not_korteweg_forward_of_extendedLichnerowicz_eq_zero`). Adding dense non-vanishing
$\forall x \in \Omega,\, x \in \overline{\{y \in \Omega \mid \bar f(y) \ne 0\}}$ restores the
full equivalence (`korteweg_iff_of_dense_ne_zero`).
-/

@[expose] public section

noncomputable section

open Filter PseudoEuclidean Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2308_12135

section KortewegDefinitions

/-- Extended energy density $\bar\rho(\nu, \partial\nu) = r(\nu) +
\frac{1}{2}\kappa(\nu)\,\nu_{,\gamma}\nu^{,\gamma}$ for a barotropic Korteweg fluid. -/
def extendedEnergy (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  r (ν x) + (1 / 2) * κ (ν x) * minkowskiInner (gradContravariant ν x) (gradContravariant ν x)

/-- Definitional unfolding lemma for `extendedEnergy`. -/
theorem extendedEnergy_def (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extendedEnergy r κ ν x =
      r (ν x) + (1 / 2) * κ (ν x) *
        minkowskiInner (gradContravariant ν x) (gradContravariant ν x) := rfl

@[simp, grind =]
theorem extendedEnergy_zero_kappa (r : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extendedEnergy r 0 ν x = r (ν x) := by simp [extendedEnergy_def]

/-- Extended Lichnerowicz index $\bar f(\nu, \partial\nu, \partial^2\nu) = r'(\nu) -
\frac{1}{2}\kappa'(\nu)\,\nu_{,\gamma}\nu^{,\gamma} - \kappa(\nu)\,\Box\nu$. -/
def extendedLichnerowicz (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv r (ν x) -
    (1 / 2) * deriv κ (ν x) * minkowskiInner (gradContravariant ν x) (gradContravariant ν x) -
    κ (ν x) * dalembertian ν x

/-- Definitional unfolding lemma for `extendedLichnerowicz`. -/
theorem extendedLichnerowicz_def (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extendedLichnerowicz r κ ν x =
      deriv r (ν x) -
        (1 / 2) * deriv κ (ν x) * minkowskiInner (gradContravariant ν x) (gradContravariant ν x) -
        κ (ν x) * dalembertian ν x := rfl

@[simp, grind =]
theorem extendedLichnerowicz_zero_kappa (r : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extendedLichnerowicz r 0 ν x = deriv r (ν x) := by simp [extendedLichnerowicz_def]

/-- Extended pressure $\bar p(\nu, \partial\nu, \partial^2\nu) = \nu \bar f - \bar\rho$ for a
barotropic Korteweg fluid. -/
def extendedPressure (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ν x * extendedLichnerowicz r κ ν x - extendedEnergy r κ ν x

/-- Definitional unfolding lemma for `extendedPressure`. -/
theorem extendedPressure_def (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extendedPressure r κ ν x =
      ν x * extendedLichnerowicz r κ ν x - extendedEnergy r κ ν x := rfl

@[simp, grind =]
theorem extendedPressure_zero_kappa (r : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extendedPressure r 0 ν x = barotropicPressure r (ν x) := by
  simp [extendedPressure_def, barotropicPressure_def]

@[simp, grind =]
theorem extendedPressure_add_extendedEnergy (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    extendedPressure r κ ν x + extendedEnergy r κ ν x =
      ν x * extendedLichnerowicz r κ ν x := by
  rw [extendedPressure_def]; ring

/-- Non-scalar part $\check K^{\alpha\beta} = \kappa(\nu)\,\nu^{,\alpha}\nu^{,\beta}$ of the
(negative) relativistic Korteweg tensor. -/
def kortewegNonScalar (κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (α β : Fin 4) : ℝ :=
  κ (ν x) * gradContravariant ν x α * gradContravariant ν x β

/-- Definitional unfolding lemma for `kortewegNonScalar`. -/
theorem kortewegNonScalar_def (κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (α β : Fin 4) :
    kortewegNonScalar κ ν x α β =
      κ (ν x) * gradContravariant ν x α * gradContravariant ν x β := rfl

@[simp, grind =]
theorem kortewegNonScalar_zero_kappa (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (α β : Fin 4) :
    kortewegNonScalar 0 ν x α β = 0 := by simp [kortewegNonScalar_def]

/-- Symmetry of `kortewegNonScalar` in its tensor indices. -/
theorem kortewegNonScalar_symm (κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (α β : Fin 4) :
    kortewegNonScalar κ ν x α β = kortewegNonScalar κ ν x β α := by
  simp only [kortewegNonScalar_def]; ring

/-- Negative relativistic Korteweg tensor
$K^{\alpha\beta} = -\nu(\kappa(\nu)\nu^{,\gamma})_{,\gamma}\Pi^{\alpha\beta} +
\kappa(\nu)\nu^{,\alpha}\nu^{,\beta}$. -/
def kortewegTensor (κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  -(ν x * vecDiv (fun y γ ↦ κ (ν y) * gradContravariant ν y γ) x) *
      minkowskiOrthoProj (U x) α β +
    kortewegNonScalar κ ν x α β

/-- Definitional unfolding lemma for `kortewegTensor`. -/
theorem kortewegTensor_def (κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegTensor κ ν U x α β =
      -(ν x * vecDiv (fun y γ ↦ κ (ν y) * gradContravariant ν y γ) x) *
          minkowskiOrthoProj (U x) α β +
        kortewegNonScalar κ ν x α β := rfl

@[simp, grind =]
theorem kortewegTensor_zero_kappa (ν : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegTensor 0 ν U x α β = 0 := by simp [kortewegTensor_def]

/-- Symmetry of `kortewegTensor` in its tensor indices. -/
theorem kortewegTensor_symm (κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ) (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegTensor κ ν U x α β = kortewegTensor κ ν U x β α := by
  simp only [kortewegTensor_def, minkowskiOrthoProj_symm, kortewegNonScalar_symm]

/-- Full Korteweg stress-energy tensor
$\bar T^{\alpha\beta} = \bar\rho U^\alpha U^\beta + \bar p \Pi^{\alpha\beta} +
\check K^{\alpha\beta}$. -/
def kortewegStressTensor (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  extendedEnergy r κ ν x * U x α * U x β +
    extendedPressure r κ ν x * minkowskiOrthoProj (U x) α β +
    kortewegNonScalar κ ν x α β

/-- Definitional unfolding lemma for `kortewegStressTensor`. -/
theorem kortewegStressTensor_def (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegStressTensor r κ ν U x α β =
      extendedEnergy r κ ν x * U x α * U x β +
        extendedPressure r κ ν x * minkowskiOrthoProj (U x) α β +
        kortewegNonScalar κ ν x α β := rfl

@[simp, grind =]
theorem kortewegStressTensor_zero_kappa (r : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegStressTensor r 0 ν U x α β =
      idealStressTensor (r ∘ ν) (barotropicPressure r ∘ ν) U x α β := by
  simp [kortewegStressTensor_def, idealStressTensor_def]

/-- Symmetry of `kortewegStressTensor` in its tensor indices. -/
theorem kortewegStressTensor_symm (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegStressTensor r κ ν U x α β = kortewegStressTensor r κ ν U x β α := by
  simp only [kortewegStressTensor_def, minkowskiOrthoProj_symm, kortewegNonScalar_symm]; ring

/-- Metric-expanded representation of `kortewegStressTensor` used in divergence calculations. -/
theorem kortewegStressTensor_eq_lichnerowicz_add (r κ : ℝ → ℝ) (ν : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    kortewegStressTensor r κ ν U x α β =
      (ν x * extendedLichnerowicz r κ ν x) * U x α * U x β +
        extendedPressure r κ ν x * minkowskiMetric α β +
        kortewegNonScalar κ ν x α β := by
  simp only [kortewegStressTensor_def, extendedPressure_def, minkowskiOrthoProj_def]; ring

end KortewegDefinitions

section VariationalAndDivergenceIdentities

private lemma differentiableAt_of_contDiffOn_Ioi {f : ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (Ioi 0)) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ f t :=
  ((hf.of_le hn).differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds ht)

private lemma differentiableAt_deriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv f) t :=
  ((hf.deriv_of_isOpen isOpen_Ioi (by norm_num)).differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioi.mem_nhds ht)

private lemma differentiableAt_gradContravariant_of_contDiffAt {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hν : ContDiffAt ℝ 2 ν x) (γ : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ gradContravariant ν y γ) x :=
  (contDiffAt_gradContravariant_apply γ hν (m := 1) (n := 2) (by norm_num)).differentiableAt
    one_ne_zero

private lemma contDiffAt_minkowskiInner_gradContravariant_self {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} {m n : ℕ∞ω} (hν : ContDiffAt ℝ n ν x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y)) x := by
  have hfun :
      (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y)) =
        fun y ↦ ∑ γ : Fin 4, minkowskiMetric γ γ * (partialDeriv γ ν y) ^ 2 :=
    funext fun y ↦ minkowskiInner_gradContravariant_self ν y
  rw [hfun]
  exact ContDiffAt.sum fun γ _ ↦ contDiffAt_const.mul ((contDiffAt_partialDeriv hν hmn).pow 2)

private lemma contDiffAt_dalembertian {ν : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hν : ContDiffAt ℝ 3 ν x) : ContDiffAt ℝ 1 (dalembertian ν) x := by
  have hfun : dalembertian ν =
      fun y ↦ ∑ γ : Fin 4, partialDeriv γ (fun z ↦ gradContravariant ν z γ) y :=
    funext fun y ↦ dalembertian_def ν y
  rw [hfun]
  exact ContDiffAt.sum fun γ _ ↦
    contDiffAt_partialDeriv
      (contDiffAt_gradContravariant_apply γ hν (m := 2) (n := 3) (by norm_num))
      (m := 1) (n := 2) (by norm_num)

private lemma partialDeriv_minkowskiInner_gradContravariant_self {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hν : ContDiffAt ℝ 2 ν x) (α : Fin 4) :
    partialDeriv α (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y)) x =
      2 * ∑ γ : Fin 4, gradContravariant ν x γ * partialDeriv γ (partialDeriv α ν) x := by
  have hfun :
      (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y)) =
        fun y ↦ ∑ γ : Fin 4, minkowskiMetric γ γ * (partialDeriv γ ν y) ^ 2 :=
    funext fun y ↦ minkowskiInner_gradContravariant_self ν y
  have hdiff : ∀ γ ∈ (Finset.univ : Finset (Fin 4)),
      DifferentiableAt ℝ (fun y ↦ minkowskiMetric γ γ * (partialDeriv γ ν y) ^ 2) x :=
    fun γ _ ↦ ((differentiableAt_partialDeriv hν).pow 2).const_mul (minkowskiMetric γ γ)
  rw [hfun, partialDeriv_sum Finset.univ hdiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hsq : DifferentiableAt ℝ (fun y ↦ (partialDeriv γ ν y) ^ 2) x :=
    (differentiableAt_partialDeriv hν).pow 2
  rw [partialDeriv_const_mul (minkowskiMetric γ γ) hsq,
    partialDeriv_sq (differentiableAt_partialDeriv hν),
    partialDeriv_comm hν, gradContravariant_def]
  ring

private lemma vecDiv_kappa_gradContravariant_eq {κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hκ : DifferentiableAt ℝ κ (ν x)) (hν : ContDiffAt ℝ 2 ν x) :
    vecDiv (fun y γ ↦ κ (ν y) * gradContravariant ν y γ) x =
      deriv κ (ν x) * minkowskiInner (gradContravariant ν x) (gradContravariant ν x) +
        κ (ν x) * dalembertian ν x := by
  have hν_diff : DifferentiableAt ℝ ν x := (hν.of_le (by norm_num)).differentiableAt one_ne_zero
  have hκν : DifferentiableAt ℝ (fun y ↦ κ (ν y)) x := hκ.comp x hν_diff
  have hg : ∀ γ : Fin 4, DifferentiableAt ℝ (fun y ↦ gradContravariant ν y γ) x :=
    differentiableAt_gradContravariant_of_contDiffAt hν
  rw [vecDiv_def, dalembertian_def, minkowskiInner_gradContravariant, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [partialDeriv_mul hκν (hg γ), partialDeriv_comp hκ hν_diff]; ring

/-- Euler–Lagrange variational identity for the extended Lichnerowicz index:
$\bar f = \frac{\partial\bar\rho}{\partial\nu} -
\left(\frac{\partial\bar\rho}{\partial\nu_{,\gamma}}\right)_{,\gamma} =
\left(r'(\nu) + \frac{1}{2}\kappa'(\nu)\nu_{,\gamma}\nu^{,\gamma}\right) -
\left(\kappa(\nu)\nu^{,\gamma}\right)_{,\gamma}$. -/
theorem extendedLichnerowicz_eq_eulerLagrange {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hκ : DifferentiableAt ℝ κ (ν x)) (hν : ContDiffAt ℝ 2 ν x) :
    extendedLichnerowicz r κ ν x =
      (deriv r (ν x) + (1 / 2) * deriv κ (ν x) *
          minkowskiInner (gradContravariant ν x) (gradContravariant ν x)) -
        vecDiv (fun y γ ↦ κ (ν y) * gradContravariant ν y γ) x := by
  rw [vecDiv_kappa_gradContravariant_eq hκ hν, extendedLichnerowicz_def]; ring

private lemma extendedEnergy_differentiableAt {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hν_pos : 0 < ν x) (hν : ContDiffAt ℝ 2 ν x)
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0)) :
    DifferentiableAt ℝ (extendedEnergy r κ ν) x := by
  have hν_diff : DifferentiableAt ℝ ν x := (hν.of_le (by norm_num)).differentiableAt one_ne_zero
  have hr_diff := differentiableAt_of_contDiffOn_Ioi hr (by norm_num) hν_pos
  have hκ_diff := differentiableAt_of_contDiffOn_Ioi hκ (by norm_num) hν_pos
  have hnorm_diff :
      DifferentiableAt ℝ (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y))
        x :=
    (contDiffAt_minkowskiInner_gradContravariant_self hν (m := 1) (n := 2)
      (by norm_num)).differentiableAt one_ne_zero
  rw [show extendedEnergy r κ ν = fun y ↦
      r (ν y) + (1 / 2) * κ (ν y) *
        minkowskiInner (gradContravariant ν y) (gradContravariant ν y) from
    funext (extendedEnergy_def r κ ν)]
  exact (hr_diff.comp x hν_diff).add (((hκ_diff.comp x hν_diff).const_mul (1 / 2)).mul hnorm_diff)

private lemma extendedLichnerowicz_differentiableAt {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hν_pos : 0 < ν x) (hν : ContDiffAt ℝ 3 ν x)
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0)) :
    DifferentiableAt ℝ (extendedLichnerowicz r κ ν) x := by
  have hν2 : ContDiffAt ℝ 2 ν x := hν.of_le (by norm_num)
  have hν_diff : DifferentiableAt ℝ ν x := (hν.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdr_diff := differentiableAt_deriv_of_contDiffOn_Ioi hr hν_pos
  have hκ_diff := differentiableAt_of_contDiffOn_Ioi hκ (by norm_num) hν_pos
  have hdκ_diff := differentiableAt_deriv_of_contDiffOn_Ioi hκ hν_pos
  have hnorm_diff :
      DifferentiableAt ℝ (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y))
        x :=
    (contDiffAt_minkowskiInner_gradContravariant_self hν2 (m := 1) (n := 2)
      (by norm_num)).differentiableAt one_ne_zero
  have hbox_diff := (contDiffAt_dalembertian hν).differentiableAt one_ne_zero
  rw [show extendedLichnerowicz r κ ν = fun y ↦
      deriv r (ν y) -
        (1 / 2) * deriv κ (ν y) *
          minkowskiInner (gradContravariant ν y) (gradContravariant ν y) -
        κ (ν y) * dalembertian ν y from funext (extendedLichnerowicz_def r κ ν)]
  exact ((hdr_diff.comp x hν_diff).sub
    (((hdκ_diff.comp x hν_diff).const_mul (1 / 2)).mul hnorm_diff)).sub
    ((hκ_diff.comp x hν_diff).mul hbox_diff)

private lemma gradContravariant_extendedEnergy_eq {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hν_pos : 0 < ν x) (hν : ContDiffAt ℝ 2 ν x)
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0)) (α : Fin 4) :
    gradContravariant (extendedEnergy r κ ν) x α =
      (deriv r (ν x) + (1 / 2) * deriv κ (ν x) *
          minkowskiInner (gradContravariant ν x) (gradContravariant ν x)) *
        gradContravariant ν x α +
        κ (ν x) * ∑ γ : Fin 4,
          gradContravariant ν x γ * partialDeriv γ (fun y ↦ gradContravariant ν y α) x := by
  have hν_diff : DifferentiableAt ℝ ν x := (hν.of_le (by norm_num)).differentiableAt one_ne_zero
  have hr_diff := differentiableAt_of_contDiffOn_Ioi hr (by norm_num) hν_pos
  have hκ_diff := differentiableAt_of_contDiffOn_Ioi hκ (by norm_num) hν_pos
  have hrν : DifferentiableAt ℝ (fun y ↦ r (ν y)) x := hr_diff.comp x hν_diff
  have hκν : DifferentiableAt ℝ (fun y ↦ κ (ν y)) x := hκ_diff.comp x hν_diff
  have hhalfκ : DifferentiableAt ℝ (fun y ↦ (1 / 2) * κ (ν y)) x := hκν.const_mul (1 / 2)
  have hnorm_diff :
      DifferentiableAt ℝ (fun y ↦ minkowskiInner (gradContravariant ν y) (gradContravariant ν y))
        x :=
    (contDiffAt_minkowskiInner_gradContravariant_self hν (m := 1) (n := 2)
      (by norm_num)).differentiableAt one_ne_zero
  have hterm : DifferentiableAt ℝ (fun y ↦
      (1 / 2) * κ (ν y) * minkowskiInner (gradContravariant ν y) (gradContravariant ν y)) x :=
    hhalfκ.mul hnorm_diff
  have hfun : extendedEnergy r κ ν = fun y ↦
      r (ν y) + (1 / 2) * κ (ν y) *
        minkowskiInner (gradContravariant ν y) (gradContravariant ν y) :=
    funext (extendedEnergy_def r κ ν)
  rw [gradContravariant_def, hfun, partialDeriv_add hrν hterm,
    partialDeriv_comp hr_diff hν_diff, partialDeriv_mul hhalfκ hnorm_diff,
    partialDeriv_const_mul (1 / 2) hκν, partialDeriv_comp hκ_diff hν_diff,
    partialDeriv_minkowskiInner_gradContravariant_self hν α]
  have hsum :
      minkowskiMetric α α *
          ((1 / 2) * κ (ν x) *
            (2 * ∑ γ : Fin 4, gradContravariant ν x γ * partialDeriv γ (partialDeriv α ν) x)) =
        κ (ν x) * ∑ γ : Fin 4,
          gradContravariant ν x γ * partialDeriv γ (fun y ↦ gradContravariant ν y α) x := by
    have hterm_eq : ∀ γ : Fin 4,
        minkowskiMetric α α * partialDeriv γ (partialDeriv α ν) x =
          partialDeriv γ (fun y ↦ gradContravariant ν y α) x := fun γ ↦ by
      rw [show (fun y ↦ gradContravariant ν y α) = fun y ↦ minkowskiMetric α α * partialDeriv α ν y
          from funext fun y ↦ gradContravariant_def ν y α,
        partialDeriv_const_mul (minkowskiMetric α α) (differentiableAt_partialDeriv hν)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [← hterm_eq γ]; ring
  rw [mul_add, mul_add, hsum, gradContravariant_def]; ring

private lemma tensorDiv_kortewegNonScalar_eq {κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hκ : DifferentiableAt ℝ κ (ν x)) (hν : ContDiffAt ℝ 2 ν x) (α : Fin 4) :
    tensorDiv (kortewegNonScalar κ ν) x α =
      vecDiv (fun y γ ↦ κ (ν y) * gradContravariant ν y γ) x * gradContravariant ν x α +
        κ (ν x) * ∑ γ : Fin 4,
          gradContravariant ν x γ * partialDeriv γ (fun y ↦ gradContravariant ν y α) x := by
  have hν_diff : DifferentiableAt ℝ ν x := (hν.of_le (by norm_num)).differentiableAt one_ne_zero
  have hκν : DifferentiableAt ℝ (fun y ↦ κ (ν y)) x := hκ.comp x hν_diff
  have hg := differentiableAt_gradContravariant_of_contDiffAt hν
  have hκg : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ κ (ν y) * gradContravariant ν y β) x :=
    fun β ↦ hκν.mul (hg β)
  have hfun : kortewegNonScalar κ ν =
      fun y γ β ↦ gradContravariant ν y γ * (κ (ν y) * gradContravariant ν y β) := by
    ext y γ β; rw [kortewegNonScalar_def]; ring
  rw [hfun, tensorDiv_mul_vec (hg α) hκg, Finset.mul_sum, add_comm]
  congr 1
  · rw [mul_comm]
  · exact Finset.sum_congr rfl fun γ _ ↦ by ring

private lemma tensorDiv_add_fun {T S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hT : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ T y α β) x)
    (hS : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ S y α β) x) (α : Fin 4) :
    tensorDiv (fun y γ β ↦ T y γ β + S y γ β) x α = tensorDiv T x α + tensorDiv S x α :=
  tensorDiv_add hT hS α

/-- Divergence identity for the Korteweg stress-energy tensor:
$\bar T^{\alpha\beta}_{,\beta} = (\nu U^\beta)_{,\beta}\,\bar f\,U^\alpha +
\nu\left(U^\beta(\bar f U^\alpha)_{,\beta} + \bar f^{,\alpha}\right)$. -/
theorem tensorDiv_kortewegStressTensor_eq {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ} (hν_pos : 0 < ν x)
    (hν : ContDiffAt ℝ 3 ν x) (hU : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x)
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0)) (α : Fin 4) :
    tensorDiv (kortewegStressTensor r κ ν U) x α =
      vecDiv (fun y ↦ ν y • U y) x * extendedLichnerowicz r κ ν x * U x α +
        ν x * eulerEOM (extendedLichnerowicz r κ ν) U x α := by
  have hν2 : ContDiffAt ℝ 2 ν x := hν.of_le (by norm_num)
  have hν_diff : DifferentiableAt ℝ ν x := (hν.of_le (by norm_num)).differentiableAt one_ne_zero
  have hκ_diff := differentiableAt_of_contDiffOn_Ioi hκ (by norm_num) hν_pos
  have hf_diff := extendedLichnerowicz_differentiableAt hν_pos hν hr hκ
  have hE_diff := extendedEnergy_differentiableAt hν_pos hν2 hr hκ
  have hp_diff : DifferentiableAt ℝ (extendedPressure r κ ν) x := by
    rw [show extendedPressure r κ ν =
        fun y ↦ ν y * extendedLichnerowicz r κ ν y - extendedEnergy r κ ν y from
      funext (extendedPressure_def r κ ν)]
    exact (hν_diff.mul hf_diff).sub hE_diff
  have hT1 : ∀ γ β : Fin 4, DifferentiableAt ℝ
      (fun y ↦ (ν y * extendedLichnerowicz r κ ν y) * U y γ * U y β) x :=
    fun γ β ↦ ((hν_diff.mul hf_diff).mul (hU γ)).mul (hU β)
  have hT2 : ∀ γ β : Fin 4, DifferentiableAt ℝ
      (fun y ↦ extendedPressure r κ ν y * minkowskiMetric γ β) x :=
    fun γ β ↦ hp_diff.mul_const (minkowskiMetric γ β)
  have hK : ∀ γ β : Fin 4, DifferentiableAt ℝ (fun y ↦ kortewegNonScalar κ ν y γ β) x := by
    intro γ β
    rw [show (fun y ↦ kortewegNonScalar κ ν y γ β) =
        fun y ↦ κ (ν y) * gradContravariant ν y γ * gradContravariant ν y β from
      funext fun y ↦ kortewegNonScalar_def κ ν y γ β]
    exact ((hκ_diff.comp x hν_diff).mul
      (differentiableAt_gradContravariant_of_contDiffAt hν2 γ)).mul
      (differentiableAt_gradContravariant_of_contDiffAt hν2 β)
  have hT12 : ∀ γ β : Fin 4, DifferentiableAt ℝ
      (fun y ↦ (ν y * extendedLichnerowicz r κ ν y) * U y γ * U y β +
        extendedPressure r κ ν y * minkowskiMetric γ β) x :=
    fun γ β ↦ (hT1 γ β).add (hT2 γ β)
  have hsplit : kortewegStressTensor r κ ν U =
      fun y γ β ↦ ((ν y * extendedLichnerowicz r κ ν y) * U y γ * U y β +
        extendedPressure r κ ν y * minkowskiMetric γ β) +
        kortewegNonScalar κ ν y γ β := by
    ext y γ β; exact kortewegStressTensor_eq_lichnerowicz_add r κ ν U y γ β
  rw [hsplit, tensorDiv_add_fun hT12 hK α, tensorDiv_add_fun hT1 hT2 α]
  have hdiv2 :
      tensorDiv (fun y γ β ↦ extendedPressure r κ ν y * minkowskiMetric γ β) x α =
        ν x * gradContravariant (extendedLichnerowicz r κ ν) x α +
          extendedLichnerowicz r κ ν x * gradContravariant ν x α -
          gradContravariant (extendedEnergy r κ ν) x α := by
    rw [tensorDiv_mul_minkowskiMetric hp_diff α]
    have hνf : DifferentiableAt ℝ (fun y ↦ ν y * extendedLichnerowicz r κ ν y) x :=
      hν_diff.mul hf_diff
    rw [show extendedPressure r κ ν =
        fun y ↦ ν y * extendedLichnerowicz r κ ν y - extendedEnergy r κ ν y from
      funext (extendedPressure_def r κ ν), gradContravariant_sub hνf hE_diff α,
      gradContravariant_mul hν_diff hf_diff α]
    ring
  rw [tensorDiv_mul_vec_eulerEOM hν_diff hf_diff hU α, hdiv2,
    tensorDiv_kortewegNonScalar_eq hκ_diff hν2 α,
    gradContravariant_extendedEnergy_eq hν_pos hν2 hr hκ α,
    extendedLichnerowicz_eq_eulerLagrange hκ_diff hν2, eulerEOM_def]
  ring

/-- Contracting the divergence of the Korteweg stress-energy tensor with a unit timelike
4-velocity $U$ yields $-(\nu U^\beta)_{,\beta}\,\bar f$. -/
theorem minkowskiInner_tensorDiv_kortewegStressTensor_eq {Ω : Set (Fin 4 → ℝ)}
    (hΩ : IsOpen Ω) {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hU : ∀ y ∈ Ω, IsUnitTimelike (U y)) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hν_pos : 0 < ν x) (hν : ContDiffAt ℝ 3 ν x)
    (hU_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x)
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0)) :
    minkowskiInner (U x) (tensorDiv (kortewegStressTensor r κ ν U) x) =
      -vecDiv (fun y ↦ ν y • U y) x * extendedLichnerowicz r κ ν x := by
  have hdiv :
      tensorDiv (kortewegStressTensor r κ ν U) x =
        (vecDiv (fun y ↦ ν y • U y) x * extendedLichnerowicz r κ ν x) • U x +
          ν x • eulerEOM (extendedLichnerowicz r κ ν) U x := by
    ext α
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using
      tensorDiv_kortewegStressTensor_eq hν_pos hν hU_diff hr hκ α
  have hf_diff := extendedLichnerowicz_differentiableAt hν_pos hν hr hκ
  rw [hdiv, minkowskiInner_add_right, minkowskiInner_smul_right, minkowskiInner_smul_right,
    (isUnitTimelike_def (U x)).mp (hU x hx),
    minkowskiInner_eulerEOM_eq_zero hΩ hU hx hf_diff hU_diff]
  ring

end VariationalAndDivergenceIdentities

section KortewegEquivalence

private lemma differentiableAt_pi_of_contDiffOn {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} (hU : ContDiffOn ℝ 1 U Ω) {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (α : Fin 4) : DifferentiableAt ℝ (fun y ↦ U y α) x :=
  ((contDiffOn_pi.mp hU α).differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)

private lemma continuousAt_vecDiv_smul {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hν : ContDiffOn ℝ 1 ν Ω) (hU : ContDiffOn ℝ 1 U Ω) {x : Fin 4 → ℝ} (hx : x ∈ Ω) :
    ContinuousAt (vecDiv (fun y ↦ ν y • U y)) x := by
  have hfun : vecDiv (fun y ↦ ν y • U y) =
      fun y ↦ ∑ β : Fin 4, partialDeriv β (fun z ↦ ν z * U z β) y :=
    funext fun y ↦ vecDiv_def (fun z ↦ ν z • U z) y
  have hc : ∀ β : Fin 4, ContinuousOn (fun y ↦ partialDeriv β (fun z ↦ ν z * U z β) y) Ω :=
    fun β ↦ (contDiffOn_partialDeriv (hν.mul (contDiffOn_pi.mp hU β))
      hΩ (m := 0) (n := 1) (by norm_num)).continuousOn
  have hcont : ContinuousOn (vecDiv (fun y ↦ ν y • U y)) Ω := by
    rw [hfun, show (fun y ↦ ∑ β : Fin 4, partialDeriv β (fun z ↦ ν z * U z β) y) =
        fun y ↦ partialDeriv 0 (fun z ↦ ν z * U z 0) y +
          partialDeriv 1 (fun z ↦ ν z * U z 1) y +
          partialDeriv 2 (fun z ↦ ν z * U z 2) y +
          partialDeriv 3 (fun z ↦ ν z * U z 3) y from funext fun y ↦ Fin.sum_univ_four _]
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  exact hcont.continuousAt (hΩ.mem_nhds hx)

/-- Sufficiency direction of the barotropic Euler–Korteweg equivalence (Section 3): at any point
where $(\nu U^\beta)_{,\beta} = 0$ and the $(\bar f, U)$ equations of motion hold, the Korteweg
stress-energy tensor is divergence-free. -/
theorem korteweg_sufficiency {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ}
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ} (hν_pos : 0 < ν x)
    (hν : ContDiffAt ℝ 3 ν x) (hU : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x)
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0))
    (hcons : vecDiv (fun y ↦ ν y • U y) x = 0)
    (heom : ∀ α : Fin 4, eulerEOM (extendedLichnerowicz r κ ν) U x α = 0) :
    ∀ α : Fin 4, tensorDiv (kortewegStressTensor r κ ν U) x α = 0 := fun α ↦ by
  rw [tensorDiv_kortewegStressTensor_eq hν_pos hν hU hr hκ α, hcons, heom α]; ring

/-- Repaired barotropic Euler–Korteweg equivalence (Section 3): on an open spacetime domain
$\Omega$ where $\bar f$ does not vanish on any nonempty open subset (every $x \in \Omega$ lies in
the closure of $\{y \in \Omega \mid \bar f(y) \ne 0\}$), the Korteweg conservation laws
$\bar T^{\alpha\beta}_{,\beta} = 0$ hold on $\Omega$ iff both $(\nu U^\beta)_{,\beta} = 0$ and
$U^\beta(\bar f U^\alpha)_{,\beta} + \bar f^{,\alpha} = 0$ hold on $\Omega$. -/
theorem korteweg_iff_of_dense_ne_zero {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {r κ : ℝ → ℝ} {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hν : ContDiffOn ℝ 3 ν Ω) (hU : ContDiffOn ℝ 1 U Ω)
    (hdom : ∀ y ∈ Ω, 0 < ν y ∧ IsUnitTimelike (U y))
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0))
    (hdense : ∀ x ∈ Ω, x ∈ closure {y ∈ Ω | extendedLichnerowicz r κ ν y ≠ 0}) :
    (∀ x ∈ Ω, ∀ α : Fin 4, tensorDiv (kortewegStressTensor r κ ν U) x α = 0) ↔
      (∀ x ∈ Ω, vecDiv (fun y ↦ ν y • U y) x = 0 ∧
        ∀ α : Fin 4, eulerEOM (extendedLichnerowicz r κ ν) U x α = 0) := by
  constructor
  · intro hT x hx
    have hcons : vecDiv (fun y ↦ ν y • U y) x = 0 := by
      let S : Set (Fin 4 → ℝ) := {y ∈ Ω | extendedLichnerowicz r κ ν y ≠ 0}
      have hS_zero : ∀ y ∈ S, vecDiv (fun z ↦ ν z • U z) y = 0 := fun y hy ↦ by
        have hinner := minkowskiInner_tensorDiv_kortewegStressTensor_eq hΩ
          (fun z hz ↦ (hdom z hz).2) hy.1 (hdom y hy.1).1
          (hν.contDiffAt (hΩ.mem_nhds hy.1))
          (differentiableAt_pi_of_contDiffOn hΩ hU hy.1) hr hκ
        have hT0 : tensorDiv (kortewegStressTensor r κ ν U) y = 0 := funext (hT y hy.1)
        rw [hT0, minkowskiInner_zero_right] at hinner
        exact (mul_eq_zero.mp (by linarith)).resolve_right hy.2
      have hcont := continuousAt_vecDiv_smul hΩ (hν.of_le (by norm_num)) hU hx
      have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense x hx)
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hS_zero y hy).symm))
    refine ⟨hcons, fun α ↦ ?_⟩
    have hdiv := tensorDiv_kortewegStressTensor_eq (hdom x hx).1
      (hν.contDiffAt (hΩ.mem_nhds hx)) (differentiableAt_pi_of_contDiffOn hΩ hU hx) hr hκ α
    rw [hT x hx α, hcons] at hdiv
    exact (mul_eq_zero.mp (by linarith)).resolve_left (hdom x hx).1.ne'
  · intro h x hx
    exact korteweg_sufficiency (hdom x hx).1 (hν.contDiffAt (hΩ.mem_nhds hx))
      (differentiableAt_pi_of_contDiffOn hΩ hU hx) hr hκ (h x hx).1 (h x hx).2

/-- Counterexample showing that the forward implication of the Section 3 Euler–Korteweg
equivalence fails without a non-vanishing hypothesis on $\bar f$: for the strictly convex stable
barotropic EOS $r(\nu) = \nu^2$, constant capillarity $\kappa \equiv 1$, constant future unit
timelike velocity $U = (\sqrt{2}, 1, 0, 0)$, and $\nu(x) = \exp(\sqrt{2}\, x^1) > 0$, we have
$\bar f \equiv 0$ and $\bar T^{\alpha\beta}_{,\beta} \equiv 0$ everywhere on $\mathbb{R}^4$,
yet $(\nu U^\beta)_{,\beta} \ne 0$ everywhere. -/
theorem not_korteweg_forward_of_extendedLichnerowicz_eq_zero :
    let r : ℝ → ℝ := energyOfConjIndex id
    let κ : ℝ → ℝ := fun _ ↦ 1
    let ν : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.exp (√2 * x 1)
    let U : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![√2, 1, 0, 0]
    (ContDiff ℝ 3 ν ∧ ContDiff ℝ 1 U) ∧
      (∀ x : Fin 4 → ℝ, 0 < ν x ∧ IsFutureTimelike (U x)) ∧
      (ContDiffOn ℝ 2 r (Ioi 0) ∧ ContDiffOn ℝ 2 κ (Ioi 0)) ∧
      (∀ x : Fin 4 → ℝ, extendedLichnerowicz r κ ν x = 0) ∧
      (∀ x : Fin 4 → ℝ, ∀ α : Fin 4, tensorDiv (kortewegStressTensor r κ ν U) x α = 0) ∧
      (∀ x : Fin 4 → ℝ, vecDiv (fun y ↦ ν y • U y) x ≠ 0) := by
  intro r κ ν U
  have hg_cd : ContDiff ℝ 3 (fun t : ℝ ↦ Real.exp (√2 * t)) :=
    (contDiff_const.mul contDiff_id).exp
  have hν_cd : ContDiff ℝ 3 ν := contDiff_comp_one hg_cd
  have hU_cd : ContDiff ℝ 1 U := contDiff_const
  have hν_pos : ∀ x : Fin 4 → ℝ, 0 < ν x := fun x ↦ Real.exp_pos (√2 * x 1)
  have hU_ft : ∀ x : Fin 4 → ℝ, IsFutureTimelike (U x) := fun _ ↦ by
    have hft := isFutureTimelike_mk1D 1
    rwa [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num] at hft
  have hr_eq : Set.EqOn r (fun t : ℝ ↦ t ^ 2) (Ioi 0) := fun t ht ↦ energyOfConjIndex_id ht
  have hr_cd : ContDiffOn ℝ 2 r (Ioi 0) :=
    ((contDiff_id.pow 2 : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2)).contDiffOn).congr hr_eq
  have hκ_cd : ContDiffOn ℝ 2 κ (Ioi 0) := contDiffOn_const
  have hderiv_r : ∀ {t : ℝ}, 0 < t → deriv r t = 2 * t := fun {t} ht ↦ by
    have hev : r =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ energyOfConjIndex_id hs
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hd_g : deriv (fun t : ℝ ↦ Real.exp (√2 * t)) = fun t ↦ √2 * Real.exp (√2 * t) := by
    ext t
    have hmul : HasDerivAt (fun s : ℝ ↦ √2 * s) (√2) t := by
      simpa using (hasDerivAt_id t).const_mul (√2)
    have hcomp : HasDerivAt (fun s : ℝ ↦ Real.exp (√2 * s)) (Real.exp (√2 * t) * √2) t :=
      (Real.hasDerivAt_exp (√2 * t)).comp t hmul
    rw [hcomp.deriv, mul_comm]
  have hdd_g : deriv (deriv (fun t : ℝ ↦ Real.exp (√2 * t))) = fun t ↦ 2 * Real.exp (√2 * t) := by
    ext t; rw [hd_g]
    have hmul : HasDerivAt (fun s : ℝ ↦ √2 * s) (√2) t := by
      simpa using (hasDerivAt_id t).const_mul (√2)
    have hcomp := ((Real.hasDerivAt_exp (√2 * t)).comp t hmul).const_mul (√2)
    have hsq : √2 * (Real.exp (√2 * t) * √2) = 2 * Real.exp (√2 * t) := by
      calc √2 * (Real.exp (√2 * t) * √2) = (√2 * √2) * Real.exp (√2 * t) := by ring
        _ = 2 * Real.exp (√2 * t) := by rw [Real.mul_self_sqrt (by positivity)]
    simpa [hsq] using hcomp.deriv
  have hbarf : ∀ x : Fin 4 → ℝ, extendedLichnerowicz r κ ν x = 0 := fun x ↦ by
    have hbox : dalembertian ν x = 2 * ν x := by
      change dalembertian (fun y ↦ Real.exp (√2 * y 1)) x = 2 * Real.exp (√2 * x 1)
      rw [dalembertian_comp_one (fun t : ℝ ↦ Real.exp (√2 * t)) x, hdd_g]
    rw [extendedLichnerowicz_def, hderiv_r (hν_pos x), show deriv κ (ν x) = 0 by simp [κ], hbox]
    simp only [κ]; ring
  have hT : ∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
      tensorDiv (kortewegStressTensor r κ ν U) x α = 0 := fun x α ↦ by
    have hdiv := tensorDiv_kortewegStressTensor_eq (U := U) (hν_pos x) hν_cd.contDiffAt
      (fun γ ↦ differentiableAt_const (U x γ)) hr_cd hκ_cd α
    have hbarf_fun : extendedLichnerowicz r κ ν = 0 := funext hbarf
    rw [hdiv, hbarf, hbarf_fun, eulerEOM_zero]; ring
  have hdiv_ne : ∀ x : Fin 4 → ℝ, vecDiv (fun y ↦ ν y • U y) x ≠ 0 := fun x ↦ by
    have hV : (fun y ↦ ν y • U y) = fun y ↦ (fun t ↦ Real.exp (√2 * t) • ![√2, 1, 0, 0]) (y 1) :=
      rfl
    rw [hV, vecDiv_comp_one (fun t : ℝ ↦ Real.exp (√2 * t) • ![√2, 1, 0, 0]) x,
      show (fun t : ℝ ↦ (Real.exp (√2 * t) • ![√2, 1, 0, 0]) 1) =
        fun t ↦ Real.exp (√2 * t) by ext t; simp [Pi.smul_apply, smul_eq_mul], hd_g]
    exact mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (Real.exp_pos _).ne'
  exact ⟨⟨hν_cd, hU_cd⟩, fun x ↦ ⟨hν_pos x, hU_ft x⟩, ⟨hr_cd, hκ_cd⟩, hbarf, hT, hdiv_ne⟩

end KortewegEquivalence

section OneDimensionalProfiles

/-- 1D stationary profile specialization of `extendedEnergy` (`lines 552–553`):
$\bar\rho(g, \dot g) = r(g) + \frac{1}{2}\kappa(g)\dot g^2$ for $x \mapsto g(x^1)$. -/
theorem extendedEnergy_comp_one (r κ g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    extendedEnergy r κ (fun y ↦ g (y 1)) x =
      r (g (x 1)) + (1 / 2) * κ (g (x 1)) * (deriv g (x 1)) ^ 2 := by
  rw [extendedEnergy_def, minkowskiInner_gradContravariant_comp_one]

/-- 1D stationary profile specialization of `extendedLichnerowicz` (`lines 554–557`):
$\bar f(g, \dot g, \ddot g) = r'(g) - \frac{1}{2}\kappa'(g)\dot g^2 - \kappa(g)\ddot g$
for $x \mapsto g(x^1)$. -/
theorem extendedLichnerowicz_comp_one (r κ g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    extendedLichnerowicz r κ (fun y ↦ g (y 1)) x =
      deriv r (g (x 1)) - (1 / 2) * deriv κ (g (x 1)) * (deriv g (x 1)) ^ 2 -
        κ (g (x 1)) * deriv (deriv g) (x 1) := by
  rw [extendedLichnerowicz_def, minkowskiInner_gradContravariant_comp_one, dalembertian_comp_one]

end OneDimensionalProfiles

end Papers.arxiv_2308_12135

end

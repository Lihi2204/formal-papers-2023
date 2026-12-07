module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kalarickal, David Rotunno, Salil
   Singh, and Tomasz Tkocz, "Convexity properties of sections of 1-symmetric bodies and
   Rademacher sums", arXiv:2312.13922 (v3), https://arxiv.org/abs/2312.13922 (published in
   Proc. Amer. Math. Soc. Ser. B 12 (2025), 187-196). Original paper copyright (c) 2023-2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.LpProjectionBody.Polytope
public import PaperLib.Probability.Distributions.UniformSphere

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Algebra.Order.Rearrangement

/-!
# Maximum Representation of `L¹` Rademacher Sums and Cross-Polytope Projections

Formalization of Section 3.2 (stretched cross-polytope projection formula, statement-discrepancy
analysis, and the inverse-moment log-convexity conjecture) and Section 3.4 (representation of
`L¹` Rademacher norms as finite maxima of linear forms over ordered nonnegative coefficients,
and the resulting alternative proof of log-convexity) of Joseph Kalarickal, David Rotunno, Salil
Singh, and Tomasz Tkocz, *"Convexity properties of sections of 1-symmetric bodies and Rademacher
sums"* (`arXiv:2312.13922v3`), proved under standard Lean axioms.

## Main declarations

* **Section 3.4 — Representation as a maximum (`Papers.arxiv_2312_13922`)**:
  - `Papers.arxiv_2312_13922.nonincreasingNonnegCone`,
    `Papers.arxiv_2312_13922.nonincreasingNonnegCone_def`,
    `Papers.arxiv_2312_13922.mem_nonincreasingNonnegCone_iff`: the cone
    `T_n = {x ∈ ℝⁿ | x₁ ≥ ⋯ ≥ xₙ ≥ 0}`.
  - `Papers.arxiv_2312_13922.rademacherSignCorr`,
    `Papers.arxiv_2312_13922.rademacherSignCorr_def`,
    `Papers.arxiv_2312_13922.rademacherSignCorr_eq_expect_sign`,
    `Papers.arxiv_2312_13922.finite_range_rademacherSignCorr`,
    `Papers.arxiv_2312_13922.finite_image_rademacherSignCorr`,
    `Papers.arxiv_2312_13922.rademacherSignCorr_mem_nonincreasingNonnegCone`,
    `Papers.arxiv_2312_13922.sum_rademacherSignCorr_mul`,
    `Papers.arxiv_2312_13922.rademacherSignCorr_ne_zero_of_ne_zero`: the signum correlation map
    `α_j(x) = 𝔼[ε_j sgn(∑_i x_i ε_i)]`, odd-symmetry identity, finiteness, and invariance of `T_n`.
  - `Papers.arxiv_2312_13922.rademacherRepFinset`,
    `Papers.arxiv_2312_13922.mem_rademacherRepFinset_iff`,
    `Papers.arxiv_2312_13922.rademacherRepFinset_nonempty`,
    `Papers.arxiv_2312_13922.rademacherRepFinset_subset_cone`,
    `Papers.arxiv_2312_13922.ne_zero_of_mem_rademacherRepFinset`,
    `Papers.arxiv_2312_13922.pos_zero_of_mem_rademacherRepFinset`: canonical finite nonempty set
    `A_n = α(T_n \ {0}) ⊆ T_n` of nonzero representing vectors.
  - `Papers.arxiv_2312_13922.expect_abs_sum_mul_eq_sup'_rademacherRepFinset`,
    `Papers.arxiv_2312_13922.integral_abs_sum_mul_eq_sup'_rademacherRepFinset`,
    `Papers.arxiv_2312_13922.exists_finset_cone_expect_abs_sum_mul`,
    `Papers.arxiv_2312_13922.exists_finset_cone_integral_abs_sum_mul`: Lemma 8 (`lm:rep`) in
    explicit and existential forms, on both the finite sign cube and arbitrary probability spaces.
  - `Papers.arxiv_2312_13922.expect_abs_sum_mul_eq_sup'_prod_of_rep`,
    `Papers.arxiv_2312_13922.integral_abs_sum_mul_eq_sup'_prod_of_rep`,
    `Papers.arxiv_2312_13922.expect_abs_sum_mul_eq_sup'_prod`,
    `Papers.arxiv_2312_13922.integral_abs_sum_mul_eq_sup'_prod`: Corollary 9 (`cor:full-rep`) via
    descending rearrangement and the rearrangement inequality.
  - `Papers.arxiv_2312_13922.sum_exp_perm_pos_of_mem_rademacherRepFinset`,
    `Papers.arxiv_2312_13922.log_expect_abs_sum_exp_mul_eq_sup'`,
    `Papers.arxiv_2312_13922.log_integral_abs_sum_exp_mul_eq_sup'`,
    `Papers.arxiv_2312_13922.convexOn_univ_log_sum_mul_exp_perm`,
    `Papers.arxiv_2312_13922.convexOn_univ_log_expect_abs_sum_exp_via_rep`,
    `Papers.arxiv_2312_13922.convexOn_univ_log_integral_abs_sum_exp_via_rep`,
    `Papers.arxiv_2312_13922.convexOn_univ_log_expect_abs_sum_exp_neg`: alternative proof of
    convexity of `t ↦ log 𝔼|∑_j e^{t_j} ε_j|` via `Finset.logSumExp`.
* **Section 3.2 — Stretched cross-polytope projections & open conjecture**:
  - `Papers.arxiv_2312_13922.stretchedCrossPolytope`,
    `Papers.arxiv_2312_13922.stretchedCrossPolytope_def`,
    `Papers.arxiv_2312_13922.stretchedCrossPolytope_eq_setOf_sum_exp_neg_abs`,
    `Papers.arxiv_2312_13922.mem_stretchedCrossPolytope_iff`,
    `Papers.arxiv_2312_13922.convex_stretchedCrossPolytope`,
    `Papers.arxiv_2312_13922.isCompact_stretchedCrossPolytope`,
    `Papers.arxiv_2312_13922.neg_mem_stretchedCrossPolytope_iff`,
    `Papers.arxiv_2312_13922.zero_mem_interior_stretchedCrossPolytope`,
    `Papers.arxiv_2312_13922.stretchedCrossPolytopeBody`,
    `Papers.arxiv_2312_13922.coe_stretchedCrossPolytopeBody`: stretched cross-polytope
    `conv{± e^{t_j} e_j}`.
  - `Papers.arxiv_2312_13922.allOnesEuclidean`, `Papers.arxiv_2312_13922.allOnesEuclidean_def`,
    `Papers.arxiv_2312_13922.allOnesEuclidean_apply`,
    `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj`,
    `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj_def`,
    `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj_eq_convexHull`: orthogonal projection
    `P_t` onto `(1, …, 1)ᗮ`.
  - `Papers.arxiv_2312_13922.volume_real_stretchedCrossPolytopeDiagProj`: sharp repaired
    `(n - 1)`-volume formula
    `vol_{n-1}(P_t) = (2^{n-1} / ((n - 1)! √n)) e^{∑ t_j} 𝔼|∑ e^{-t_j} ε_j|` for all `n ≥ 1`.
  - `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj_counterexample_fin2`: counterexample
    at `n = 2, t = 0` (`vol₁(P₀) = √2 ≠ 4`) witnessing the missing factors `1 / n!` and `1 / √n`
    in the source formula.
  - `Papers.arxiv_2312_13922.convexOn_log_volume_real_stretchedCrossPolytopeDiagProj_iff`,
    `Papers.arxiv_2312_13922.convexOn_log_volume_real_stretchedCrossPolytopeDiagProj`:
    equivalence of log-convexity of `vol_{n-1}(P_t)` and `𝔼|∑ e^{-t_j} ε_j|`, and unconditional
    proof.
  - `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjectureAt`,
    `Papers.arxiv_2312_13922.sphereInvMomentLogConvexConjectureAt_def`,
    `Papers.arxiv_2312_13922.sphereInvMomentLogConvexConjectureAt_iff`,
    `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjecture`,
    `Papers.arxiv_2312_13922.sphereInvMomentLogConvexConjecture_def`,
    `Papers.arxiv_2312_13922.sphereInvMomentLogConvexConjecture_iff`,
    `Papers.arxiv_2312_13922.sphereInvMomentLogConvexConjectureAt_one`: open conjecture on
    negative moments `t ↦ -log 𝔼[‖∑ e^{t_j} ξ_j‖^{-q}]` for `0 < q ≤ 1` (`S² ⊆ ℝ³`), plus the
    `n = 1` base case.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.13922v3`):
* Section 3.2 (lines 293–305): `Papers.arxiv_2312_13922.stretchedCrossPolytope`,
  `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj`,
  `Papers.arxiv_2312_13922.volume_real_stretchedCrossPolytopeDiagProj`,
  `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj_counterexample_fin2`,
  `Papers.arxiv_2312_13922.convexOn_log_volume_real_stretchedCrossPolytopeDiagProj`.
* Section 3.2 open conjecture (lines 305–309):
  `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjecture`,
  `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjectureAt`,
  `Papers.arxiv_2312_13922.sphereInvMomentLogConvexConjectureAt_one`.
* Section 3.4 (`lm:rep`, `cor:full-rep`, `eq:convexityL1sum`, lines 338–437):
  `Papers.arxiv_2312_13922.nonincreasingNonnegCone`,
  `Papers.arxiv_2312_13922.rademacherSignCorr`,
  `Papers.arxiv_2312_13922.rademacherRepFinset`,
  `Papers.arxiv_2312_13922.exists_finset_cone_expect_abs_sum_mul`,
  `Papers.arxiv_2312_13922.exists_finset_cone_integral_abs_sum_mul`,
  `Papers.arxiv_2312_13922.expect_abs_sum_mul_eq_sup'_prod`,
  `Papers.arxiv_2312_13922.integral_abs_sum_mul_eq_sup'_prod`,
  `Papers.arxiv_2312_13922.convexOn_univ_log_expect_abs_sum_exp_via_rep`,
  `Papers.arxiv_2312_13922.convexOn_univ_log_integral_abs_sum_exp_via_rep`.

## Formalization Notes

In Section 3.2 (`main.tex`, `arXiv:2312.13922v3`, lines 297–299),
the `(n - 1)`-volume of each facet of `conv{± e^{t_j} e_j}` is written as
`n (∑ e^{-2t_j})^{1/2} e^{∑ t_j}` instead of `((n - 1)!)⁻¹ (∑ e^{-2t_j})^{1/2} e^{∑ t_j}`
(omitting the simplex factor `1 / n!` in `n / n!`), and the subsequent application of Cauchy's
projection formula omits the `1 / √n` normalization of the unit normal to `(1, …, 1)ᗮ`, yielding
`2^{n-1} n e^{∑ t_j} 𝔼|∑ e^{-t_j} ε_j|` instead of
`(2^{n-1} / ((n - 1)! √n)) e^{∑ t_j} 𝔼|∑ e^{-t_j} ε_j|`. The exact constant fails for all
`n ≥ 2` (witnessed at `n = 2, t = 0` by
`Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj_counterexample_fin2`,
where `√2 ≠ 4`), while the log-convexity conclusion remains valid
(`Papers.arxiv_2312_13922.convexOn_log_volume_real_stretchedCrossPolytopeDiagProj`).
-/

@[expose] public section

noncomputable section

open Convex Filter Finset MeasureTheory Metric Module ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2312_13922

/-! ### Private signum, units, and probability-space helpers -/

section Helpers

private def eBoolUnits : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma eBoolUnits_apply_cast (b : Bool) :
    ((eBoolUnits b : ℤ) : ℝ) = if b then 1 else -1 := by
  cases b <;> simp [eBoolUnits]

private lemma units_mul_sign_mul (u : ℤˣ) (r : ℝ) :
    ((u : ℤ) : ℝ) * Real.sign (((u : ℤ) : ℝ) * r) = Real.sign r := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Real.sign_neg]

private lemma monotone_real_sign : Monotone Real.sign := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [Real.sign_of_neg ha, Real.sign_of_neg hb]
  · simp [Real.sign_of_neg ha]
  · simp [Real.sign_of_neg ha, Real.sign_of_pos hb]
  · linarith
  · simp
  · simp [Real.sign_of_pos hb]
  · linarith
  · linarith
  · simp [Real.sign_of_pos ha, Real.sign_of_pos hb]

private lemma mul_sign_self (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, mul_one]

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rw [mul_comm, mul_sign_self]

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma expect_units_abs_sum_eq_pi {n : ℕ} (x : Fin n → ℝ) :
    (𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)|) =
      ∫ ε : Fin n → ℝ, |∑ j : Fin n, x j * ε j|
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [ConvexBody.integral_pi_rademacherMeasure]
  let e : (Fin n → Bool) ≃ (Fin n → ℤˣ) := Equiv.piCongrRight fun _ ↦ eBoolUnits
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (Fin n → ℤˣ) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 from rfl]
    norm_cast
  rw [hcard, div_eq_mul_inv, mul_comm, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun δ _ ↦ congrArg abs ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e, eBoolUnits_apply_cast]

private lemma integral_rademacher_eq_expect_units
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (x : Fin n → ℝ) :
    ∫ ω, |∑ j, x j * ε j ω| ∂P = 𝔼 δ : Fin n → ℤˣ, |∑ j, x j * ((δ j : ℤ) : ℝ)| := by
  have hlaw : HasLaw (fun ω j ↦ ε j ω)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) P :=
    hε_ind.hasLaw_pi hε_law
  have hm : Measurable (fun y : Fin n → ℝ ↦ |∑ j, x j * y j|) := by fun_prop
  calc ∫ ω, |∑ j, x j * ε j ω| ∂P
      = ∫ y : Fin n → ℝ, |∑ j, x j * y j|
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
        hlaw.integral_comp hm.aestronglyMeasurable
    _ = 𝔼 δ : Fin n → ℤˣ, |∑ j, x j * ((δ j : ℤ) : ℝ)| :=
        (expect_units_abs_sum_eq_pi x).symm

private lemma expect_abs_sum_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (𝔼 ε : Fin n → ℤˣ, |∑ j, x (σ j) * ((ε j : ℤ) : ℝ)|) =
      𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)| := by
  let e : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    { toFun := fun ε i ↦ ε (σ.symm i)
      invFun := fun ε i ↦ ε (σ i)
      left_inv := fun ε ↦ by ext1 i; simp
      right_inv := fun ε ↦ by ext1 i; simp }
  refine Fintype.expect_equiv e _ _ fun ε ↦ congrArg abs ?_
  calc ∑ j, x (σ j) * ((ε j : ℤ) : ℝ)
      = ∑ j, x (σ j) * ((e ε (σ j) : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [e]
    _ = ∑ j, x j * ((e ε j : ℤ) : ℝ) :=
          σ.sum_comp Finset.univ (fun i ↦ x i * ((e ε i : ℤ) : ℝ)) (by simp)

private lemma antitone_monovary {ι α β : Type*} [LinearOrder ι] [Preorder α] [Preorder β]
    {f : ι → α} {g : ι → β} (hf : Antitone f) (hg : Antitone g) : Monovary f g := by
  intro i j hij
  exact hf (lt_of_not_ge fun hle ↦ (hg hle).not_gt hij).le

private lemma convexOn_univ_finset_sup' {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (g : ι → E → ℝ) (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ s.sup' hs fun i ↦ g i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    have hsup := (hg i (Finset.mem_cons_self i t)).sup
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))
    convert hsup using 1
    ext x
    exact Finset.sup'_cons (f := fun j ↦ g j x) ht

end Helpers

/-! ### Section 3.4: Representation of `L¹` Rademacher Sums as a Maximum -/

section ConeAndSignCorr

/-- The cone `T_n = {x ∈ ℝⁿ | x₁ ≥ x₂ ≥ ⋯ ≥ xₙ ≥ 0}` of nonincreasing nonnegative vectors
in `Fin n → ℝ`. -/
def nonincreasingNonnegCone (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Antitone x ∧ ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `Papers.arxiv_2312_13922.nonincreasingNonnegCone`. -/
theorem nonincreasingNonnegCone_def (n : ℕ) :
    nonincreasingNonnegCone n = {x | Antitone x ∧ ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2312_13922.nonincreasingNonnegCone`. -/
@[simp, grind =]
theorem mem_nonincreasingNonnegCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonincreasingNonnegCone n ↔ Antitone x ∧ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The signum correlation map `α : ℝⁿ → ℝⁿ` given coordinatewise by
`α_j(x) = 𝔼_{ε ∈ {±1}ⁿ}[ε_j sgn(∑_i x_i ε_i)]`. -/
noncomputable def rademacherSignCorr {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  𝔼 ε : Fin n → ℤˣ, ((ε j : ℤ) : ℝ) * Real.sign (∑ i, x i * ((ε i : ℤ) : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2312_13922.rademacherSignCorr`. -/
theorem rademacherSignCorr_def {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    rademacherSignCorr x j =
      𝔼 ε : Fin n → ℤˣ, ((ε j : ℤ) : ℝ) * Real.sign (∑ i, x i * ((ε i : ℤ) : ℝ)) :=
  rfl

/-- Odd-symmetry formula for `rademacherSignCorr`:
`α_j(x) = 𝔼[sgn(x_j + ∑_{i ≠ j} x_i ε_i)]`. -/
theorem rademacherSignCorr_eq_expect_sign {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    rademacherSignCorr x j =
      𝔼 ε : Fin n → ℤˣ,
        Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)) := by
  let ψ : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    { toFun := fun ε i ↦ if i = j then ε j else ε j * ε i
      invFun := fun ε i ↦ if i = j then ε j else ε j * ε i
      left_inv := fun ε ↦ by
        ext1 i
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hj]
      right_inv := fun ε ↦ by
        ext1 i
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hj] }
  rw [rademacherSignCorr_def]
  refine (Fintype.expect_equiv ψ _ _ fun ε ↦ ?_).symm
  have hψ_self (ε : Fin n → ℤˣ) : ψ ε j = ε j := by simp [ψ]
  have hψ_ne (ε : Fin n → ℤˣ) {i : Fin n} (hij : i ≠ j) : ψ ε i = ε j * ε i := by simp [ψ, hij]
  have hsum : ∑ i, x i * ((ψ ε i : ℤ) : ℝ) =
      ((ε j : ℤ) : ℝ) * (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_term : x j * ((ψ ε j : ℤ) : ℝ) = ((ε j : ℤ) : ℝ) * x j := by
      rw [hψ_self ε, mul_comm]
    have herase : ∑ i ∈ Finset.univ.erase j, x i * ((ψ ε i : ℤ) : ℝ) =
        ((ε j : ℤ) : ℝ) * ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [hψ_ne ε hij, Units.val_mul, Int.cast_mul]
      ring
    rw [hj_term, herase, mul_add]
  have hψj : ((ψ ε j : ℤ) : ℝ) = ((ε j : ℤ) : ℝ) := by rw [hψ_self ε]
  rw [hsum, hψj, units_mul_sign_mul]

/-- Claim (1) (range finiteness): the signum correlation map `rademacherSignCorr` takes only
finitely many values on `Fin n → ℝ`. -/
theorem finite_range_rademacherSignCorr (n : ℕ) :
    (Set.range (rademacherSignCorr (n := n))).Finite := by
  let S : Set ((Fin n → ℤˣ) → ℝ) := Set.univ.pi (fun _ ↦ {(-1 : ℝ), 0, 1})
  have hS : S.Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  let Φ : ((Fin n → ℤˣ) → ℝ) → (Fin n → ℝ) :=
    fun s j ↦ 𝔼 ε : Fin n → ℤˣ, ((ε j : ℤ) : ℝ) * s ε
  refine (hS.image Φ).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun ε ↦ Real.sign (∑ i, x i * ((ε i : ℤ) : ℝ)), fun ε _ ↦ ?_, rfl⟩
  rcases Real.sign_apply_eq (∑ i, x i * ((ε i : ℤ) : ℝ)) with h | h | h <;> simp [h]

/-- Claim (1): the image of `nonincreasingNonnegCone n` under `rademacherSignCorr` is finite. -/
theorem finite_image_rademacherSignCorr (n : ℕ) :
    (rademacherSignCorr '' nonincreasingNonnegCone n).Finite :=
  (finite_range_rademacherSignCorr n).subset (Set.image_subset_range _ _)

/-- Claim (2): `rademacherSignCorr` maps `nonincreasingNonnegCone n` into itself. -/
theorem rademacherSignCorr_mem_nonincreasingNonnegCone {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ nonincreasingNonnegCone n) :
    rademacherSignCorr x ∈ nonincreasingNonnegCone n := by
  rw [mem_nonincreasingNonnegCone_iff] at hx ⊢
  refine ⟨fun j k hjk ↦ ?_, fun j ↦ ?_⟩
  · rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    have hne : j ≠ k := hlt.ne
    have hxk_le : x k ≤ x j := hx.1 hjk
    rw [rademacherSignCorr_eq_expect_sign, rademacherSignCorr_eq_expect_sign]
    let eSwap : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      { toFun := fun ε ↦ ε ∘ Equiv.swap j k
        invFun := fun ε ↦ ε ∘ Equiv.swap j k
        left_inv := fun ε ↦ by ext1 i; simp
        right_inv := fun ε ↦ by ext1 i; simp }
    have heSwap : (𝔼 ε : Fin n → ℤˣ,
          Real.sign (x k + ∑ i ∈ Finset.univ.erase k, x i * ((ε i : ℤ) : ℝ))) =
        𝔼 ε : Fin n → ℤˣ,
          Real.sign (x k + ∑ i ∈ Finset.univ.erase k, x i * ((eSwap ε i : ℤ) : ℝ)) :=
      Fintype.expect_equiv eSwap
        (fun ε ↦ Real.sign (x k + ∑ i ∈ Finset.univ.erase k, x i * ((ε i : ℤ) : ℝ)))
        (fun ε ↦ Real.sign (x k + ∑ i ∈ Finset.univ.erase k, x i * ((eSwap ε i : ℤ) : ℝ)))
        fun ε ↦ by simp [eSwap]
    rw [heSwap]
    refine Finset.expect_le_expect fun ε _ ↦ monotone_real_sign ?_
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
    have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
    have hL : ∑ i ∈ Finset.univ.erase k, x i * ((eSwap ε i : ℤ) : ℝ) =
        x j * ((ε k : ℤ) : ℝ) +
          ∑ i ∈ (Finset.univ.erase j).erase k, x i * ((ε i : ℤ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hj_mem, Finset.erase_right_comm]
      congr 1
      · simp [eSwap]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [eSwap, Equiv.swap_apply_of_ne_of_ne hij hik]
    have hR : ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ) =
        x k * ((ε k : ℤ) : ℝ) +
          ∑ i ∈ (Finset.univ.erase j).erase k, x i * ((ε i : ℤ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hk_mem]
    rw [hL, hR]
    rcases Int.units_eq_one_or (ε k) with hk1 | hk1 <;> simp [hk1] <;> linarith
  · rw [rademacherSignCorr_eq_expect_sign]
    let eNeg : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      { toFun := fun ε ↦ -ε
        invFun := fun ε ↦ -ε
        left_inv := fun ε ↦ neg_neg ε
        right_inv := fun ε ↦ neg_neg ε }
    have heNeg : (𝔼 ε : Fin n → ℤˣ,
          Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ))) =
        𝔼 ε : Fin n → ℤˣ,
          Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((eNeg ε i : ℤ) : ℝ)) :=
      Fintype.expect_equiv eNeg
        (fun ε ↦ Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)))
        (fun ε ↦ Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((eNeg ε i : ℤ) : ℝ)))
        fun ε ↦ by simp [eNeg]
    have htwo : 2 * 𝔼 ε : Fin n → ℤˣ,
          Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)) =
        𝔼 ε : Fin n → ℤˣ,
          (Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)) +
            Real.sign (x j - ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ))) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [heNeg]
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_congr rfl fun ε _ ↦ ?_
      congr 1
      have hneg_sum : ∑ i ∈ Finset.univ.erase j, x i * ((eNeg ε i : ℤ) : ℝ) =
          -∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [eNeg]
      rw [hneg_sum, ← sub_eq_add_neg]
    have hnn_two : 0 ≤ 2 * 𝔼 ε : Fin n → ℤˣ,
        Real.sign (x j + ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)) := by
      rw [htwo]
      refine Finset.expect_nonneg fun ε _ ↦ ?_
      set s := ∑ i ∈ Finset.univ.erase j, x i * ((ε i : ℤ) : ℝ)
      have hle : -(x j + s) ≤ x j - s := by linarith [hx.2 j]
      have hmono := monotone_real_sign hle
      rw [Real.sign_neg] at hmono
      linarith
    linarith

/-- Inner product identity for `rademacherSignCorr`:
`∑ j, rademacherSignCorr x j * x j = 𝔼 ε, |∑ j, x j * ε j|`. -/
theorem sum_rademacherSignCorr_mul {n : ℕ} (x : Fin n → ℝ) :
    ∑ j, rademacherSignCorr x j * x j =
      𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)| := by
  simp_rw [rademacherSignCorr_def, Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  calc ∑ j : Fin n, ((ε j : ℤ) : ℝ) * Real.sign (∑ i, x i * ((ε i : ℤ) : ℝ)) * x j
      = Real.sign (∑ i, x i * ((ε i : ℤ) : ℝ)) * ∑ j : Fin n, x j * ((ε j : ℤ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = |∑ j, x j * ((ε j : ℤ) : ℝ)| := sign_mul_self _

/-- Whenever `x ∈ nonincreasingNonnegCone n` is nonzero, `rademacherSignCorr x ≠ 0`. -/
theorem rademacherSignCorr_ne_zero_of_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ nonincreasingNonnegCone n) (hne : x ≠ 0) :
    rademacherSignCorr x ≠ 0 := by
  have hpos_sum : 0 < ∑ j, rademacherSignCorr x j * x j := by
    rw [sum_rademacherSignCorr_mul, Fintype.expect_eq_sum_div_card]
    refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x j₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (funext h0)
    have hxj₀ : 0 < x j₀ := lt_of_le_of_ne ((mem_nonincreasingNonnegCone_iff.mp hx).2 j₀) hj₀.symm
    let ε₁ : Fin n → ℤˣ := fun _ ↦ 1
    have hterm_pos : 0 < |∑ j, x j * ((ε₁ j : ℤ) : ℝ)| := by
      have hs : 0 < ∑ j, x j * ((ε₁ j : ℤ) : ℝ) := by
        calc 0 < x j₀ := hxj₀
          _ = x j₀ * ((ε₁ j₀ : ℤ) : ℝ) := by simp [ε₁]
          _ ≤ ∑ j, x j * ((ε₁ j : ℤ) : ℝ) :=
              Finset.single_le_sum (f := fun j ↦ x j * ((ε₁ j : ℤ) : ℝ)) (fun j _ ↦ by
                have hnn := (mem_nonincreasingNonnegCone_iff.mp hx).2 j
                simpa [ε₁] using hnn) (Finset.mem_univ j₀)
      exact abs_pos.mpr hs.ne'
    exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨ε₁, Finset.mem_univ ε₁, hterm_pos⟩
  intro h0
  rw [h0] at hpos_sum
  simp at hpos_sum

end ConeAndSignCorr

section RademacherRep

/-- The canonical finite subset `A_n = α(T_n \ {0}) ⊆ T_n` representing `L¹` Rademacher sums
on `nonincreasingNonnegCone n`. -/
noncomputable def rademacherRepFinset (n : ℕ) : Finset (Fin n → ℝ) :=
  ((finite_range_rademacherSignCorr n).subset
    (Set.image_subset_range rademacherSignCorr (nonincreasingNonnegCone n \ {0}))).toFinset

/-- Membership characterization for `Papers.arxiv_2312_13922.rademacherRepFinset`. -/
@[simp, grind =]
theorem mem_rademacherRepFinset_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ rademacherRepFinset n ↔ a ∈ rademacherSignCorr '' (nonincreasingNonnegCone n \ {0}) :=
  Set.Finite.mem_toFinset _

/-- For `n ≥ 1`, `rademacherRepFinset n` is nonempty (witnessed by `rademacherSignCorr 1`). -/
theorem rademacherRepFinset_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (rademacherRepFinset n).Nonempty := by
  refine ⟨rademacherSignCorr (fun _ ↦ 1), mem_rademacherRepFinset_iff.mpr ?_⟩
  refine ⟨fun _ ↦ 1, ⟨⟨fun _ _ _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, fun h0 ↦ ?_⟩, rfl⟩
  have h00 := congrArg (fun v : Fin n → ℝ ↦ v ⟨0, hn⟩) h0
  norm_num at h00

/-- Every vector in `rademacherRepFinset n` lies in `nonincreasingNonnegCone n`. -/
theorem rademacherRepFinset_subset_cone (n : ℕ) :
    (rademacherRepFinset n : Set (Fin n → ℝ)) ⊆ nonincreasingNonnegCone n := by
  intro a ha
  rcases mem_rademacherRepFinset_iff.mp (Finset.mem_coe.mp ha) with ⟨y, hy, rfl⟩
  exact rademacherSignCorr_mem_nonincreasingNonnegCone hy.1

/-- Every vector in `rademacherRepFinset n` is nonzero. -/
theorem ne_zero_of_mem_rademacherRepFinset {n : ℕ} {a : Fin n → ℝ}
    (ha : a ∈ rademacherRepFinset n) : a ≠ 0 := by
  rcases mem_rademacherRepFinset_iff.mp ha with ⟨y, hy, rfl⟩
  exact rademacherSignCorr_ne_zero_of_ne_zero hy.1 hy.2

/-- For `n ≥ 1`, every vector `a ∈ rademacherRepFinset n` satisfies `0 < a 0`. -/
theorem pos_zero_of_mem_rademacherRepFinset {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : a ∈ rademacherRepFinset n) : 0 < a ⟨0, hn⟩ := by
  have ha_cone := mem_nonincreasingNonnegCone_iff.mp (rademacherRepFinset_subset_cone n ha)
  have ha_ne := ne_zero_of_mem_rademacherRepFinset ha
  refine lt_of_le_of_ne (ha_cone.2 ⟨0, hn⟩) ?_
  intro h0
  apply ha_ne
  exact funext fun i ↦
    le_antisymm ((ha_cone.1 (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans h0.symm.le) (ha_cone.2 i)

/-- **Lemma 8 (`lm:rep`, explicit finite sign-cube form)**: for `n ≥ 1` and every
`x ∈ nonincreasingNonnegCone n`,
`𝔼_{ε ∈ {±1}ⁿ} |∑_j x_j ε_j| = max_{a ∈ rademacherRepFinset n} ∑_j a_j x_j`. -/
theorem expect_abs_sum_mul_eq_sup'_rademacherRepFinset {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ nonincreasingNonnegCone n) :
    (𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)|) =
      (rademacherRepFinset n).sup' (rademacherRepFinset_nonempty hn)
        (fun a ↦ ∑ j, a j * x j) := by
  refine le_antisymm ?_ ?_
  · by_cases h0 : x = 0
    · subst h0
      obtain ⟨a₀, ha₀⟩ := rademacherRepFinset_nonempty hn
      calc (𝔼 ε : Fin n → ℤˣ, |∑ j, (0 : ℝ) * ((ε j : ℤ) : ℝ)|) = 0 := by simp
        _ = ∑ j, a₀ j * 0 := by simp
        _ ≤ (rademacherRepFinset n).sup' (rademacherRepFinset_nonempty hn)
              (fun a ↦ ∑ j, a j * 0) :=
            Finset.le_sup' (fun a ↦ ∑ j, a j * 0) ha₀
    · rw [← sum_rademacherSignCorr_mul x]
      exact Finset.le_sup' (fun a ↦ ∑ j, a j * x j)
        (mem_rademacherRepFinset_iff.mpr ⟨x, ⟨hx, h0⟩, rfl⟩)
  · refine Finset.sup'_le (rademacherRepFinset_nonempty hn) _ fun a ha ↦ ?_
    rcases mem_rademacherRepFinset_iff.mp ha with ⟨y, -, rfl⟩
    simp_rw [rademacherSignCorr_def, Finset.expect_mul]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    calc ∑ j : Fin n, ((ε j : ℤ) : ℝ) * Real.sign (∑ i, y i * ((ε i : ℤ) : ℝ)) * x j
        = Real.sign (∑ i, y i * ((ε i : ℤ) : ℝ)) * ∑ j : Fin n, x j * ((ε j : ℤ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ |Real.sign (∑ i, y i * ((ε i : ℤ) : ℝ)) * ∑ j : Fin n, x j * ((ε j : ℤ) : ℝ)| :=
            le_abs_self _
      _ = |Real.sign (∑ i, y i * ((ε i : ℤ) : ℝ))| * |∑ j : Fin n, x j * ((ε j : ℤ) : ℝ)| :=
            abs_mul _ _
      _ ≤ 1 * |∑ j : Fin n, x j * ((ε j : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right (abs_sign_le_one _) (abs_nonneg _)
      _ = |∑ j : Fin n, x j * ((ε j : ℤ) : ℝ)| := one_mul _

/-- **Lemma 8 (`lm:rep`, explicit general probability-space form)**: for `n ≥ 1`, independent
Rademacher random variables `ε : Fin n → Ω → ℝ`, and `x ∈ nonincreasingNonnegCone n`,
`∫ ω, |∑_j x_j ε_j(ω)| ∂P = max_{a ∈ rademacherRepFinset n} ∑_j a_j x_j`. -/
theorem integral_abs_sum_mul_eq_sup'_rademacherRepFinset
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {x : Fin n → ℝ} (hx : x ∈ nonincreasingNonnegCone n) :
    ∫ ω, |∑ j, x j * ε j ω| ∂P =
      (rademacherRepFinset n).sup' (rademacherRepFinset_nonempty hn)
        (fun a ↦ ∑ j, a j * x j) := by
  rw [integral_rademacher_eq_expect_units hε_ind hε_law x]
  exact expect_abs_sum_mul_eq_sup'_rademacherRepFinset hn hx

/-- **Lemma 8 (`lm:rep`, finite sign-cube existential form)**: for every `n ≥ 1`, there exists
a finite nonempty subset `A ⊆ nonincreasingNonnegCone n` such that
`𝔼_{ε ∈ {±1}ⁿ} |∑_j x_j ε_j| = max_{a ∈ A} ∑_j a_j x_j` for all `x ∈ nonincreasingNonnegCone n`. -/
theorem exists_finset_cone_expect_abs_sum_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Finset (Fin n → ℝ), ∃ hAne : A.Nonempty,
      (A : Set (Fin n → ℝ)) ⊆ nonincreasingNonnegCone n ∧
        ∀ x ∈ nonincreasingNonnegCone n,
          (𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)|) =
            A.sup' hAne (fun a ↦ ∑ j, a j * x j) :=
  ⟨rademacherRepFinset n, rademacherRepFinset_nonempty hn, rademacherRepFinset_subset_cone n,
    fun _ hx ↦ expect_abs_sum_mul_eq_sup'_rademacherRepFinset hn hx⟩

/-- **Lemma 8 (`lm:rep`, general probability-space existential form)**: for every `n ≥ 1` and
independent Rademacher random variables `ε : Fin n → Ω → ℝ`, there exists a finite nonempty
subset `A ⊆ nonincreasingNonnegCone n` such that
`∫ ω, |∑_j x_j ε_j(ω)| ∂P = max_{a ∈ A} ∑_j a_j x_j` for all `x ∈ nonincreasingNonnegCone n`. -/
theorem exists_finset_cone_integral_abs_sum_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    ∃ A : Finset (Fin n → ℝ), ∃ hAne : A.Nonempty,
      (A : Set (Fin n → ℝ)) ⊆ nonincreasingNonnegCone n ∧
        ∀ x ∈ nonincreasingNonnegCone n,
          ∫ ω, |∑ j, x j * ε j ω| ∂P = A.sup' hAne (fun a ↦ ∑ j, a j * x j) :=
  ⟨rademacherRepFinset n, rademacherRepFinset_nonempty hn, rademacherRepFinset_subset_cone n,
    fun _ hx ↦ integral_abs_sum_mul_eq_sup'_rademacherRepFinset hn hε_ind hε_law hx⟩

/-- **Corollary 9 (`cor:full-rep`, general transfer on the finite sign cube)**: for any finite
nonempty `A ⊆ nonincreasingNonnegCone n` satisfying Lemma 8's representation on
`nonincreasingNonnegCone n`, and every `x : Fin n → ℝ` with `∀ j, 0 ≤ x j`,
`𝔼 |∑_j x_j ε_j| = max_{(a, σ) ∈ A × S_n} ∑_j a_j x_{σ(j)}`. -/
theorem expect_abs_sum_mul_eq_sup'_prod_of_rep {n : ℕ} {A : Finset (Fin n → ℝ)}
    (hAne : A.Nonempty) (hAsub : (A : Set (Fin n → ℝ)) ⊆ nonincreasingNonnegCone n)
    (hArep : ∀ y ∈ nonincreasingNonnegCone n,
      (𝔼 ε : Fin n → ℤˣ, |∑ j, y j * ((ε j : ℤ) : ℝ)|) =
        A.sup' hAne (fun a ↦ ∑ j, a j * y j))
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    (𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)|) =
      (A ×ˢ Finset.univ).sup' (hAne.product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦ ∑ j, p.1 j * x (p.2 j)) := by
  let σ₀ : Equiv.Perm (Fin n) := Tuple.sortDesc x
  have hsort_mem : x ∘ σ₀ ∈ nonincreasingNonnegCone n :=
    ⟨Tuple.antitone_sortDesc x, fun j ↦ hx (σ₀ j)⟩
  have hperm : (𝔼 ε : Fin n → ℤˣ, |∑ j, x (σ₀ j) * ((ε j : ℤ) : ℝ)|) =
      𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)| := expect_abs_sum_comp_perm x σ₀
  have hrep := hArep (x ∘ σ₀) hsort_mem
  simp only [Function.comp_apply] at hrep
  rw [← hperm, hrep]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hAne _ fun a ha ↦ ?_
    have hmem : (a, σ₀) ∈ A ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))) :=
      Finset.mem_product.mpr ⟨ha, Finset.mem_univ σ₀⟩
    exact Finset.le_sup' (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦ ∑ j, p.1 j * x (p.2 j)) hmem
  · refine Finset.sup'_le (hAne.product Finset.univ_nonempty) _ fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨ha, -⟩
    have ha_anti : Antitone p.1 := (mem_nonincreasingNonnegCone_iff.mp (hAsub ha)).1
    have hmono : Monovary p.1 (x ∘ σ₀) := antitone_monovary ha_anti (Tuple.antitone_sortDesc x)
    have hrearr := hmono.sum_mul_comp_perm_le_sum_mul (σ := σ₀⁻¹ * p.2)
    have hLHS : ∑ j : Fin n, p.1 j * (x ∘ σ₀) ((σ₀⁻¹ * p.2) j) = ∑ j : Fin n, p.1 j * x (p.2 j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hLHS] at hrearr
    exact hrearr.trans (Finset.le_sup' (fun a ↦ ∑ j, a j * (x ∘ σ₀) j) ha)

/-- **Corollary 9 (`cor:full-rep`, general transfer on an arbitrary probability space)**: for any
finite nonempty `A ⊆ nonincreasingNonnegCone n` satisfying Lemma 8's representation for
`ε : Fin n → Ω → ℝ`, and every `x : Fin n → ℝ` with `∀ j, 0 ≤ x j`,
`∫ ω, |∑_j x_j ε_j(ω)| ∂P = max_{(a, σ) ∈ A × S_n} ∑_j a_j x_{σ(j)}`. -/
theorem integral_abs_sum_mul_eq_sup'_prod_of_rep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {A : Finset (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : (A : Set (Fin n → ℝ)) ⊆ nonincreasingNonnegCone n)
    (hArep : ∀ y ∈ nonincreasingNonnegCone n,
      ∫ ω, |∑ j, y j * ε j ω| ∂P = A.sup' hAne (fun a ↦ ∑ j, a j * y j))
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∫ ω, |∑ j, x j * ε j ω| ∂P =
      (A ×ˢ Finset.univ).sup' (hAne.product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦ ∑ j, p.1 j * x (p.2 j)) := by
  rw [integral_rademacher_eq_expect_units hε_ind hε_law x]
  refine expect_abs_sum_mul_eq_sup'_prod_of_rep hAne hAsub (fun y hy ↦ ?_) hx
  rw [← integral_rademacher_eq_expect_units hε_ind hε_law y]
  exact hArep y hy

/-- **Corollary 9 (`cor:full-rep`, concrete finite sign-cube specialization)**: for `n ≥ 1` and
every `x : Fin n → ℝ` with `∀ j, 0 ≤ x j`,
`𝔼 |∑_j x_j ε_j| = max_{(a, σ) ∈ rademacherRepFinset n × S_n} ∑_j a_j x_{σ(j)}`. -/
theorem expect_abs_sum_mul_eq_sup'_prod {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    (𝔼 ε : Fin n → ℤˣ, |∑ j, x j * ((ε j : ℤ) : ℝ)|) =
      (rademacherRepFinset n ×ˢ Finset.univ).sup'
        ((rademacherRepFinset_nonempty hn).product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦ ∑ j, p.1 j * x (p.2 j)) :=
  expect_abs_sum_mul_eq_sup'_prod_of_rep (rademacherRepFinset_nonempty hn)
    (rademacherRepFinset_subset_cone n)
    (fun _ hy ↦ expect_abs_sum_mul_eq_sup'_rademacherRepFinset hn hy) hx

/-- **Corollary 9 (`cor:full-rep`, concrete probability-space specialization)**: for `n ≥ 1`,
independent Rademacher variables `ε : Fin n → Ω → ℝ`, and `x : Fin n → ℝ` with `∀ j, 0 ≤ x j`,
`∫ ω, |∑_j x_j ε_j(ω)| ∂P = max_{(a, σ) ∈ rademacherRepFinset n × S_n} ∑_j a_j x_{σ(j)}`. -/
theorem integral_abs_sum_mul_eq_sup'_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∫ ω, |∑ j, x j * ε j ω| ∂P =
      (rademacherRepFinset n ×ˢ Finset.univ).sup'
        ((rademacherRepFinset_nonempty hn).product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦ ∑ j, p.1 j * x (p.2 j)) :=
  integral_abs_sum_mul_eq_sup'_prod_of_rep hε_ind hε_law (rademacherRepFinset_nonempty hn)
    (rademacherRepFinset_subset_cone n)
    (fun _ hy ↦ integral_abs_sum_mul_eq_sup'_rademacherRepFinset hn hε_ind hε_law hy) hx

end RademacherRep

section ConvexityViaRepresentation

/-- Every pair `(a, σ) ∈ rademacherRepFinset n × S_n` (`n ≥ 1`) gives a strictly positive sum
`0 < ∑ j, a_j e^{t_{σ(j)}}` for all `t : Fin n → ℝ`, so `Real.log` is never evaluated at `0`. -/
theorem sum_exp_perm_pos_of_mem_rademacherRepFinset {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : a ∈ rademacherRepFinset n) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) :
    0 < ∑ j : Fin n, a j * Real.exp (t (σ j)) := by
  have ha_nn : ∀ j, 0 ≤ a j := (mem_nonincreasingNonnegCone_iff.mp
    (rademacherRepFinset_subset_cone n ha)).2
  have ha0 : 0 < a ⟨0, hn⟩ := pos_zero_of_mem_rademacherRepFinset hn ha
  have hterm0 : 0 < a ⟨0, hn⟩ * Real.exp (t (σ ⟨0, hn⟩)) := mul_pos ha0 (Real.exp_pos _)
  exact hterm0.trans_le (Finset.single_le_sum (f := fun j ↦ a j * Real.exp (t (σ j)))
    (fun j _ ↦ mul_nonneg (ha_nn j) (Real.exp_pos (t (σ j))).le)
    (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

/-- Pointwise-maximum representation of `eq:convexityL1sum` (finite sign-cube form): for `n ≥ 1`
and `t : Fin n → ℝ`,
`log 𝔼|∑_j e^{t_j} ε_j| = max_{(a, σ) ∈ A_n × S_n} log (∑_j a_j e^{t_{σ(j)}})`. -/
theorem log_expect_abs_sum_exp_mul_eq_sup' {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)|) =
      (rademacherRepFinset n ×ˢ Finset.univ).sup'
        ((rademacherRepFinset_nonempty hn).product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
          Real.log (∑ j, p.1 j * Real.exp (t (p.2 j)))) := by
  have hexp := expect_abs_sum_mul_eq_sup'_prod hn (x := fun j ↦ Real.exp (t j))
    (fun j ↦ (Real.exp_pos _).le)
  rw [hexp]
  set S := rademacherRepFinset n ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))
  have hS : S.Nonempty := (rademacherRepFinset_nonempty hn).product Finset.univ_nonempty
  set f : (Fin n → ℝ) × Equiv.Perm (Fin n) → ℝ := fun p ↦ ∑ j, p.1 j * Real.exp (t (p.2 j))
  have hf_pos : ∀ p ∈ S, 0 < f p := fun p hp ↦
    sum_exp_perm_pos_of_mem_rademacherRepFinset hn (Finset.mem_product.mp hp).1 p.2 t
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' hS f
  refine le_antisymm ?_ ?_
  · rw [hp₀_eq]
    exact Finset.le_sup' (fun p ↦ Real.log (f p)) hp₀
  · refine Finset.sup'_le hS _ fun p hp ↦ ?_
    exact Real.log_le_log (hf_pos p hp) (Finset.le_sup' f hp)

/-- Pointwise-maximum representation of `eq:convexityL1sum` (general probability-space form). -/
theorem log_integral_abs_sum_exp_mul_eq_sup'
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) (t : Fin n → ℝ) :
    Real.log (∫ ω, |∑ j, Real.exp (t j) * ε j ω| ∂P) =
      (rademacherRepFinset n ×ˢ Finset.univ).sup'
        ((rademacherRepFinset_nonempty hn).product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
          Real.log (∑ j, p.1 j * Real.exp (t (p.2 j)))) := by
  rw [integral_rademacher_eq_expect_units hε_ind hε_law (fun j ↦ Real.exp (t j))]
  exact log_expect_abs_sum_exp_mul_eq_sup' hn t

/-- Convexity of each individual log-linear-exponential term
`t ↦ log (∑_j a_j e^{t_{σ(j)}})` whenever `a ≥ 0` and `a ≠ 0`. -/
theorem convexOn_univ_log_sum_mul_exp_perm {n : ℕ} {a : Fin n → ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (ha_ne : a ≠ 0) (σ : Equiv.Perm (Fin n)) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦ Real.log (∑ j, a j * Real.exp (t (σ j)))) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun j ↦ 0 < a j)
  have hs : s.Nonempty := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, a j₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact ha_ne (funext h0)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_of_le_of_ne (ha_nn j₀) hj₀.symm⟩⟩
  let Llin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun t j ↦ t (σ j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    Llin.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) (fun j ↦ Real.log (a j))
  have hL : ∀ t j, L t j = t (σ j) + Real.log (a j) := fun _ _ ↦ rfl
  have hconv : ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦ s.logSumExp (L t)) :=
    (Finset.convexOn_univ_logSumExp hs).comp_affineMap L
  have heq : (fun t : Fin n → ℝ ↦ Real.log (∑ j, a j * Real.exp (t (σ j)))) =
      fun t : Fin n → ℝ ↦ s.logSumExp (L t) := by
    ext t
    rw [Finset.logSumExp_def]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < a j)
      (fun j ↦ a j * Real.exp (t (σ j)))]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < a j), a j * Real.exp (t (σ j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : a j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [le_antisymm hj_le (ha_nn j), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < a j := (Finset.mem_filter.mp hj).2
    rw [hL t j, add_comm, Real.exp_add, Real.exp_log hj_pos]
  rwa [heq]

/-- **Alternative proof of `eq:convexityL1sum` (finite sign-cube form)**: for `n ≥ 1`,
`t ↦ log 𝔼_{ε ∈ {±1}ⁿ} |∑_j e^{t_j} ε_j|` is convex on `Set.univ` as a finite maximum of
log-sum-exp functions. -/
theorem convexOn_univ_log_expect_abs_sum_exp_via_rep {n : ℕ} (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)|)) := by
  have heq : (fun t : Fin n → ℝ ↦
        Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((ε j : ℤ) : ℝ)|)) =
      fun t : Fin n → ℝ ↦ (rademacherRepFinset n ×ˢ Finset.univ).sup'
        ((rademacherRepFinset_nonempty hn).product Finset.univ_nonempty)
        (fun p : (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
          Real.log (∑ j, p.1 j * Real.exp (t (p.2 j)))) :=
    funext (log_expect_abs_sum_exp_mul_eq_sup' hn)
  rw [heq]
  refine convexOn_univ_finset_sup' ((rademacherRepFinset_nonempty hn).product Finset.univ_nonempty)
    _ fun p hp ↦ ?_
  have ha := (Finset.mem_product.mp hp).1
  exact convexOn_univ_log_sum_mul_exp_perm
    (mem_nonincreasingNonnegCone_iff.mp (rademacherRepFinset_subset_cone n ha)).2
    (ne_zero_of_mem_rademacherRepFinset ha) p.2

/-- **Alternative proof of `eq:convexityL1sum` (general probability-space form)**: for `n ≥ 1` and
independent Rademacher variables `ε : Fin n → Ω → ℝ`,
`t ↦ log ∫ ω, |∑_j e^{t_j} ε_j(ω)| ∂P` is convex on `Set.univ`. -/
theorem convexOn_univ_log_integral_abs_sum_exp_via_rep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Fin n → Ω → ℝ} (hε_ind : iIndepFun ε P)
    (hε_law : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) :
    ConvexOn ℝ Set.univ
      (fun t : Fin n → ℝ ↦ Real.log (∫ ω, |∑ j, Real.exp (t j) * ε j ω| ∂P)) := by
  have heq : (fun t : Fin n → ℝ ↦ Real.log (∫ ω, |∑ j, Real.exp (t j) * ε j ω| ∂P)) =
      fun t : Fin n → ℝ ↦
        Real.log (𝔼 δ : Fin n → ℤˣ, |∑ j, Real.exp (t j) * ((δ j : ℤ) : ℝ)|) :=
    funext fun t ↦ congrArg Real.log
      (integral_rademacher_eq_expect_units hε_ind hε_law (fun j ↦ Real.exp (t j)))
  simpa only [heq] using convexOn_univ_log_expect_abs_sum_exp_via_rep hn

/-- Reflected form of `eq:convexityL1sum`: `t ↦ log 𝔼|∑_j e^{-t_j} ε_j|` is convex on `Set.univ`
for `n ≥ 1`. -/
theorem convexOn_univ_log_expect_abs_sum_exp_neg {n : ℕ} (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|)) :=
  (convexOn_univ_log_expect_abs_sum_exp_via_rep hn).comp_linearMap
    (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

end ConvexityViaRepresentation

/-! ### Section 3.2: Inverse-Moment Log-Convexity Conjecture on `S² ⊆ ℝ³` -/

section SphereInvMomentConjecture

/-- Per-`(n, q)` instance of the inverse-moment log-convexity conjecture from Section 3.2:
`t ↦ -log(𝔼[‖e^{t₁} ξ₁ + ⋯ + e^{tₙ} ξₙ‖^{-q}])` is convex on `ℝⁿ`, where `ξ₁, …, ξₙ` are i.i.d.
uniform on `S² ⊆ ℝ³` (`ProbabilityTheory.unitSphereUniformMeasure3`). -/
def SphereInvMomentLogConvexConjectureAt (n : ℕ) (q : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
    -Real.log (ENNReal.toReal
      (∫⁻ u : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ENNReal.ofReal ‖∑ j : Fin n, Real.exp (t j) • (u j : EuclideanSpace ℝ (Fin 3))‖) ^ (-q)
        ∂(Measure.pi fun _ : Fin n ↦ unitSphereUniformMeasure3))))

/-- Definitional unfolding of `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjectureAt`. -/
theorem sphereInvMomentLogConvexConjectureAt_def (n : ℕ) (q : ℝ) :
    SphereInvMomentLogConvexConjectureAt n q =
      ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
        -Real.log (ENNReal.toReal
          (∫⁻ u : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (ENNReal.ofReal ‖∑ j : Fin n, Real.exp (t j) • (u j : EuclideanSpace ℝ (Fin 3))‖) ^
              (-q)
            ∂(Measure.pi fun _ : Fin n ↦ unitSphereUniformMeasure3)))) :=
  rfl

/-- Characterization of `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjectureAt`. -/
@[simp, grind =]
theorem sphereInvMomentLogConvexConjectureAt_iff (n : ℕ) (q : ℝ) :
    SphereInvMomentLogConvexConjectureAt n q ↔
      ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
        -Real.log (ENNReal.toReal
          (∫⁻ u : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (ENNReal.ofReal ‖∑ j : Fin n, Real.exp (t j) • (u j : EuclideanSpace ℝ (Fin 3))‖) ^
              (-q)
            ∂(Measure.pi fun _ : Fin n ↦ unitSphereUniformMeasure3)))) :=
  Iff.rfl

/-- **Kalarickal–Rotunno–Singh–Tkocz inverse-moment log-convexity conjecture** (Section 3.2):
for every `n ≥ 1` and `0 < q ≤ 1`, the function `t ↦ -log(𝔼[‖e^{t₁} ξ₁ + ⋯ + e^{tₙ} ξₙ‖^{-q}])`
is convex on `ℝⁿ` for i.i.d. uniform vectors `ξ₁, …, ξₙ` on `S² ⊆ ℝ³`. -/
def SphereInvMomentLogConvexConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ q ∈ Set.Ioc (0 : ℝ) 1, SphereInvMomentLogConvexConjectureAt n q

/-- Definitional unfolding of `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjecture`. -/
theorem sphereInvMomentLogConvexConjecture_def :
    SphereInvMomentLogConvexConjecture =
      (∀ n : ℕ, 1 ≤ n → ∀ q ∈ Set.Ioc (0 : ℝ) 1, SphereInvMomentLogConvexConjectureAt n q) :=
  rfl

/-- Characterization of `Papers.arxiv_2312_13922.SphereInvMomentLogConvexConjecture`. -/
@[simp, grind =]
theorem sphereInvMomentLogConvexConjecture_iff :
    SphereInvMomentLogConvexConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∀ q ∈ Set.Ioc (0 : ℝ) 1, SphereInvMomentLogConvexConjectureAt n q :=
  Iff.rfl

/-- **Base case `n = 1` of the inverse-moment log-convexity conjecture**: for every `q : ℝ`
(in particular every `q ∈ (0, 1]`), `‖e^{t₀} ξ₀‖^{-q} = e^{-q t₀}` identically on `S²`, so
`-log(𝔼[‖e^{t₀} ξ₀‖^{-q}]) = q t₀` is affine and hence convex on `ℝ¹`. -/
theorem sphereInvMomentLogConvexConjectureAt_one (q : ℝ) :
    SphereInvMomentLogConvexConjectureAt 1 q := by
  rw [sphereInvMomentLogConvexConjectureAt_iff]
  have heq : (fun t : Fin 1 → ℝ ↦
        -Real.log (ENNReal.toReal
          (∫⁻ u : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (ENNReal.ofReal ‖∑ j : Fin 1, Real.exp (t j) • (u j : EuclideanSpace ℝ (Fin 3))‖) ^
              (-q)
            ∂(Measure.pi fun _ : Fin 1 ↦ unitSphereUniformMeasure3)))) =
      fun t : Fin 1 → ℝ ↦ q * t 0 := by
    ext t
    have hconst : ∀ u : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ENNReal.ofReal ‖∑ j : Fin 1, Real.exp (t j) • (u j : EuclideanSpace ℝ (Fin 3))‖) ^ (-q) =
          ENNReal.ofReal (Real.exp (t 0 * (-q))) := by
      intro u
      have hu1 : ‖(u 0 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        simp
      have hnorm : ‖∑ j : Fin 1, Real.exp (t j) • (u j : EuclideanSpace ℝ (Fin 3))‖ =
          Real.exp (t 0) := by
        rw [Fin.sum_univ_one, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hu1, mul_one]
      rw [hnorm, ENNReal.ofReal_rpow_of_pos (Real.exp_pos (t 0)), ← Real.exp_mul]
    simp_rw [hconst]
    rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_exp]
    ring
  rw [heq]
  convert ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).smulRight q).convexOn
    convex_univ using 1
  ext t
  simp [mul_comm]

end SphereInvMomentConjecture

/-! ### Section 3.2: Stretched Cross-Polytope Projection Formula and Discrepancy Analysis -/

section StretchedCrossPolytope

/-- The stretched cross-polytope `conv{± e^{t_j} e_j} ⊆ ℝⁿ`. -/
noncomputable def stretchedCrossPolytope {n : ℕ} (t : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (⋃ j : Fin n,
    {Real.exp (t j) • EuclideanSpace.single j (1 : ℝ),
     -(Real.exp (t j) • EuclideanSpace.single j (1 : ℝ))})

/-- Definitional unfolding of `Papers.arxiv_2312_13922.stretchedCrossPolytope`. -/
theorem stretchedCrossPolytope_def {n : ℕ} (t : Fin n → ℝ) :
    stretchedCrossPolytope t =
      convexHull ℝ (⋃ j : Fin n,
        {Real.exp (t j) • EuclideanSpace.single j (1 : ℝ),
         -(Real.exp (t j) • EuclideanSpace.single j (1 : ℝ))}) :=
  rfl

/-- Diagonal exponential scaling `x ↦ (e^{t_j} x_j)_j` on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def diagExpLin {n : ℕ} (t : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun j ↦ Real.exp (t j) * x j)
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by ext j; simp; ring

private lemma diagExpLin_apply {n : ℕ} (t : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    diagExpLin t x j = Real.exp (t j) * x j :=
  rfl

private lemma diagExpLin_neg_left_inv {n : ℕ} (t : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagExpLin (-t) (diagExpLin t x) = x := by
  ext j
  simp only [diagExpLin_apply, Pi.neg_apply, Real.exp_neg, ← mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

private lemma diagExpLin_neg_right_inv {n : ℕ} (t : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagExpLin t (diagExpLin (-t) x) = x := by
  ext j
  simp only [diagExpLin_apply, Pi.neg_apply, Real.exp_neg, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

private lemma diagExpLin_injective {n : ℕ} (t : Fin n → ℝ) : Function.Injective (diagExpLin t) :=
  fun x y h ↦ by simpa [diagExpLin_neg_left_inv] using congrArg (diagExpLin (-t)) h

private lemma diagExpLin_det {n : ℕ} (t : Fin n → ℝ) :
    LinearMap.det (diagExpLin t) = Real.exp (∑ j, t j) := by
  classical
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : LinearMap.toMatrix o.toBasis o.toBasis (diagExpLin t) =
      Matrix.diagonal (fun j : Fin n ↦ Real.exp (t j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, o.coe_toBasis_repr_apply, o.coe_toBasis]
    simp only [o, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, diagExpLin_apply,
      PiLp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix o.toBasis, hmat, Matrix.det_diagonal, Real.exp_sum]

private noncomputable def diagExpCLE {n : ℕ} (t : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofLinearMap (diagExpLin t) (diagExpLin (-t))
    (LinearMap.ext (diagExpLin_neg_right_inv t))
    (LinearMap.ext (diagExpLin_neg_left_inv t))).toContinuousLinearEquiv

private lemma diagExpCLE_apply {n : ℕ} (t : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagExpCLE t x = diagExpLin t x :=
  rfl

/-- For `n ≥ 1`, `stretchedCrossPolytope t` coincides with the weighted `ℓ¹` ball
`{x | ∑_j e^{-t_j} |x_j| ≤ 1}`. -/
theorem stretchedCrossPolytope_eq_setOf_sum_exp_neg_abs {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    stretchedCrossPolytope t =
      {x : EuclideanSpace ℝ (Fin n) | ∑ j : Fin n, Real.exp (-t j) * |x j| ≤ 1} := by
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | ∑ j : Fin n, Real.exp (-t j) * |x j| ≤ 1}
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change ∑ j, Real.exp (-t j) * |(a • x + b • y) j| ≤ 1
    calc ∑ j, Real.exp (-t j) * |(a • x + b • y) j|
        ≤ ∑ j, Real.exp (-t j) * (a * |x j| + b * |y j|) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
              abs_of_nonneg hb] using abs_add_le (a * x j) (b * y j)
      _ = a * (∑ j, Real.exp (-t j) * |x j|) + b * (∑ j, Real.exp (-t j) * |y j|) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
              (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  refine Set.Subset.antisymm (convexHull_min ?_ hB_conv) ?_
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    rcases hxj with rfl | hneg
    · change ∑ i, Real.exp (-t i) * |(Real.exp (t j) • EuclideanSpace.single j (1 : ℝ)) i| ≤ 1
      rw [Finset.sum_eq_single j]
      · simp [Real.exp_neg, abs_of_pos (Real.exp_pos _)]
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [Set.mem_singleton_iff] at hneg
      subst hneg
      change ∑ i, Real.exp (-t i) * |(-(Real.exp (t j) • EuclideanSpace.single j (1 : ℝ))) i| ≤ 1
      rw [Finset.sum_eq_single j]
      · simp [Real.exp_neg, abs_of_pos (Real.exp_pos _)]
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro x hx
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ stretchedCrossPolytope t := by
      let j₀ : Fin n := ⟨0, hn⟩
      let v : EuclideanSpace ℝ (Fin n) := Real.exp (t j₀) • EuclideanSpace.single j₀ (1 : ℝ)
      have hv_pos : v ∈ stretchedCrossPolytope t := subset_convexHull ℝ _ (Set.mem_iUnion.mpr
        ⟨j₀, Set.mem_insert v _⟩)
      have hv_neg : -v ∈ stretchedCrossPolytope t := subset_convexHull ℝ _ (Set.mem_iUnion.mpr
        ⟨j₀, Set.mem_insert_of_mem v (Set.mem_singleton (-v))⟩)
      have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by module
      rw [← hmid]
      exact (convex_convexHull ℝ _) hv_pos hv_neg (by norm_num) (by norm_num) (by norm_num)
    let pts : Option (Fin n) → EuclideanSpace ℝ (Fin n) :=
      Option.elim' 0 fun j ↦
        (if 0 ≤ x j then (1 : ℝ) else -1) • (Real.exp (t j) • EuclideanSpace.single j (1 : ℝ))
    let w : Option (Fin n) → ℝ :=
      Option.elim' (1 - ∑ j : Fin n, Real.exp (-t j) * |x j|) fun j ↦ Real.exp (-t j) * |x j|
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
      rintro (_ | j) _
      · exact sub_nonneg.mpr hx
      · exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hw_sum : ∑ o : Option (Fin n), w o = 1 := by
      rw [Fintype.sum_option]
      simp [w]
    have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
        pts o ∈ stretchedCrossPolytope t := by
      rintro (_ | j) _
      · exact h0_mem
      · refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        dsimp only [pts, Option.elim']
        split_ifs
        · simp
        · simp
    have hx_comb : ∑ o : Option (Fin n), w o • pts o = x := by
      rw [Fintype.sum_option]
      simp only [w, pts, Option.elim', smul_zero, zero_add]
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
        have hsign : (if 0 ≤ x k then (1 : ℝ) else -1) * |x k| = x k := by
          split_ifs with hk
          · rw [one_mul, abs_of_nonneg hk]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hk), neg_neg]
        calc Real.exp (-t k) * |x k| * ((if 0 ≤ x k then (1 : ℝ) else -1) * Real.exp (t k))
            = (Real.exp (-t k) * Real.exp (t k)) * ((if 0 ≤ x k then (1 : ℝ) else -1) * |x k|) :=
              by ring
          _ = x k := by
              rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul, hsign]
      · intro j _ hjk
        split_ifs <;> simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← hx_comb]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum hpts_mem

/-- Membership characterization for `Papers.arxiv_2312_13922.stretchedCrossPolytope`
when `n ≥ 1`. -/
@[simp, grind =]
theorem mem_stretchedCrossPolytope_iff {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stretchedCrossPolytope t ↔ ∑ j : Fin n, Real.exp (-t j) * |x j| ≤ 1 := by
  rw [stretchedCrossPolytope_eq_setOf_sum_exp_neg_abs hn t, Set.mem_ofPred_eq]

private lemma image_diagExpLin_l1UnitBall {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    diagExpLin t '' (ConvexBody.l1UnitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      stretchedCrossPolytope t := by
  ext y
  rw [mem_stretchedCrossPolytope_iff hn]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, ConvexBody.mem_l1UnitBall] at hx
    have heq : ∑ j, Real.exp (-t j) * |diagExpLin t x j| = ∑ j, |x j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diagExpLin_apply, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, Real.exp_neg,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    rwa [heq]
  · intro hy
    refine ⟨diagExpLin (-t) y, ?_, diagExpLin_neg_right_inv t y⟩
    rw [SetLike.mem_coe, ConvexBody.mem_l1UnitBall]
    simpa [diagExpLin_apply, abs_mul, abs_of_pos (Real.exp_pos _)] using hy

/-- `stretchedCrossPolytope t` is convex. -/
theorem convex_stretchedCrossPolytope {n : ℕ} (t : Fin n → ℝ) :
    Convex ℝ (stretchedCrossPolytope t) :=
  convex_convexHull ℝ _

/-- `stretchedCrossPolytope t` is compact. -/
theorem isCompact_stretchedCrossPolytope {n : ℕ} (t : Fin n → ℝ) :
    IsCompact (stretchedCrossPolytope t) := by
  have hfin : (⋃ j : Fin n,
      {Real.exp (t j) • EuclideanSpace.single j (1 : ℝ),
       -(Real.exp (t j) • EuclideanSpace.single j (1 : ℝ))}).Finite :=
    Set.finite_iUnion fun j ↦ Set.Finite.insert _ (Set.finite_singleton _)
  exact hfin.isCompact_convexHull ℝ

/-- `stretchedCrossPolytope t` is centrally symmetric around the origin. -/
theorem neg_mem_stretchedCrossPolytope_iff {n : ℕ} {t : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    -x ∈ stretchedCrossPolytope t ↔ x ∈ stretchedCrossPolytope t := by
  by_cases hn : 1 ≤ n
  · simp [mem_stretchedCrossPolytope_iff hn]
  · have h0 : n = 0 := by omega
    subst h0
    simp [stretchedCrossPolytope_def]

/-- For `n ≥ 1`, the origin lies in the interior of `stretchedCrossPolytope t`. -/
theorem zero_mem_interior_stretchedCrossPolytope {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (stretchedCrossPolytope t) := by
  have himg : (diagExpCLE t).toHomeomorph ''
      (ConvexBody.l1UnitBall n : Set (EuclideanSpace ℝ (Fin n))) = stretchedCrossPolytope t :=
    image_diagExpLin_l1UnitBall hn t
  rw [← himg, ← Homeomorph.image_interior]
  refine ⟨0, ConvexBody.zero_mem_interior_l1UnitBall n, ?_⟩
  exact map_zero (diagExpCLE t)

/-- `stretchedCrossPolytope t` bundled as a `ConvexBody` for `n ≥ 1`. -/
noncomputable def stretchedCrossPolytopeBody {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := stretchedCrossPolytope t
  convex' := convex_stretchedCrossPolytope t
  isCompact' := isCompact_stretchedCrossPolytope t
  nonempty' := ⟨0, interior_subset (zero_mem_interior_stretchedCrossPolytope hn t)⟩

/-- Coercion of `Papers.arxiv_2312_13922.stretchedCrossPolytopeBody` to a set. -/
@[simp, grind =]
theorem coe_stretchedCrossPolytopeBody {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    (stretchedCrossPolytopeBody hn t : Set (EuclideanSpace ℝ (Fin n))) =
      stretchedCrossPolytope t :=
  rfl

/-- The diagonal all-ones vector `(1, …, 1) ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def allOnesEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2312_13922.allOnesEuclidean`. -/
theorem allOnesEuclidean_def (n : ℕ) :
    allOnesEuclidean n = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2312_13922.allOnesEuclidean`. -/
@[simp, grind =]
theorem allOnesEuclidean_apply (n : ℕ) (j : Fin n) : allOnesEuclidean n j = 1 :=
  rfl

/-- Orthogonal projection `P_t` of `stretchedCrossPolytope t` onto the hyperplane
`(1, …, 1)ᗮ = (ℝ ∙ allOnesEuclidean n)ᗮ`. -/
noncomputable def stretchedCrossPolytopeDiagProj {n : ℕ} (t : Fin n → ℝ) :
    Set (ℝ ∙ allOnesEuclidean n)ᗮ :=
  Subtype.val ⁻¹' ((ℝ ∙ allOnesEuclidean n)ᗮ.starProjection '' stretchedCrossPolytope t)

/-- Definitional unfolding of `Papers.arxiv_2312_13922.stretchedCrossPolytopeDiagProj`. -/
theorem stretchedCrossPolytopeDiagProj_def {n : ℕ} (t : Fin n → ℝ) :
    stretchedCrossPolytopeDiagProj t =
      Subtype.val ⁻¹' ((ℝ ∙ allOnesEuclidean n)ᗮ.starProjection '' stretchedCrossPolytope t) :=
  rfl

/-- Equivalence of the two expressions for `P_t` in Section 3.2:
`Proj_{(1,…,1)ᗮ}(conv{± e^{t_j} e_j}) = conv{± e^{t_j} Proj_{(1,…,1)ᗮ} e_j}`. -/
theorem stretchedCrossPolytopeDiagProj_eq_convexHull {n : ℕ} (t : Fin n → ℝ) :
    stretchedCrossPolytopeDiagProj t =
      convexHull ℝ (⋃ j : Fin n,
        {Real.exp (t j) •
            (⟨(ℝ ∙ allOnesEuclidean n)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
              Submodule.starProjection_apply_mem _ _⟩ : (ℝ ∙ allOnesEuclidean n)ᗮ),
         -(Real.exp (t j) •
            (⟨(ℝ ∙ allOnesEuclidean n)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
              Submodule.starProjection_apply_mem _ _⟩ : (ℝ ∙ allOnesEuclidean n)ᗮ))}) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (ℝ ∙ allOnesEuclidean n)ᗮ :=
    ((ℝ ∙ allOnesEuclidean n)ᗮ.starProjection.toLinearMap).codRestrict _
      (Submodule.starProjection_apply_mem _)
  have hproj : stretchedCrossPolytopeDiagProj t = L '' stretchedCrossPolytope t := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  have hL_pt (j : Fin n) : L (EuclideanSpace.single j (1 : ℝ)) =
      ⟨(ℝ ∙ allOnesEuclidean n)ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)),
        Submodule.starProjection_apply_mem _ _⟩ :=
    rfl
  rw [hproj, stretchedCrossPolytope_def, LinearMap.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨j, rfl | rfl⟩, rfl⟩
    · exact ⟨j, Or.inl (by rw [map_smul, hL_pt])⟩
    · exact ⟨j, Or.inr (by rw [map_neg, map_smul, hL_pt])⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨Real.exp (t j) • EuclideanSpace.single j (1 : ℝ), ⟨j, Or.inl rfl⟩,
        by rw [map_smul, hL_pt]⟩
    · exact ⟨-(Real.exp (t j) • EuclideanSpace.single j (1 : ℝ)), ⟨j, Or.inr rfl⟩,
        by rw [map_neg, map_smul, hL_pt]⟩

private lemma norm_allOnesEuclidean (n : ℕ) : ‖allOnesEuclidean n‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  simp [allOnesEuclidean_apply]

/-- **Sharp repaired projection-volume formula (Section 3.2)**: for all `n ≥ 1` and all
`t : Fin n → ℝ`,
`vol_{n-1}(P_t) = (2^{n-1} / ((n - 1)! √n)) * e^{∑ t_j} * 𝔼_{ε ∈ {±1}ⁿ} |∑_j e^{-t_j} ε_j|`. -/
theorem volume_real_stretchedCrossPolytopeDiagProj {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    volume.real (stretchedCrossPolytopeDiagProj t) =
      ((2 : ℝ) ^ (n - 1) / (((n - 1).factorial : ℝ) * Real.sqrt n)) *
        Real.exp (∑ j, t j) *
          (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|) := by
  let K := stretchedCrossPolytopeBody hn t
  let B := ConvexBody.l1UnitBall n
  let u : EuclideanSpace ℝ (Fin n) := allOnesEuclidean n
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ Real.exp (-t j))
  have hDw : diagExpLin t w = u := by
    ext j
    simp only [diagExpLin_apply, w, u, allOnesEuclidean_apply, Real.exp_neg,
      mul_inv_cancel₀ (Real.exp_pos _).ne']
  have himg_inter (s : ℝ) :
      diagExpLin t '' ((B : Set (EuclideanSpace ℝ (Fin n))) ∩
          (s • w +ᵥ (B : Set (EuclideanSpace ℝ (Fin n))))) =
        (K : Set (EuclideanSpace ℝ (Fin n))) ∩
          (s • u +ᵥ (K : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [Set.image_inter (diagExpLin_injective t), coe_stretchedCrossPolytopeBody hn t,
      image_diagExpLin_l1UnitBall hn t]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : -(s • u) + diagExpLin t x = diagExpLin t (-(s • w) + x) := by
        rw [map_add, map_neg, map_smul, hDw]
      rw [hmem, ← image_diagExpLin_l1UnitBall hn t]
      exact ⟨-(s • w) + x, hx, rfl⟩
    · intro hy
      refine ⟨diagExpLin (-t) y, ?_, diagExpLin_neg_right_inv t y⟩
      have hy' : -(s • u) + y ∈ stretchedCrossPolytope t := hy
      rw [← image_diagExpLin_l1UnitBall hn t] at hy'
      rcases hy' with ⟨z, hz, hzy⟩
      have heq_z : z = -(s • w) + diagExpLin (-t) y := by
        calc z = diagExpLin (-t) (diagExpLin t z) := (diagExpLin_neg_left_inv t z).symm
          _ = diagExpLin (-t) (-(s • u) + y) := by rw [hzy]
          _ = -(s • diagExpLin (-t) u) + diagExpLin (-t) y := by
              rw [map_add, map_neg, map_smul]
          _ = -(s • w) + diagExpLin (-t) y := by
              congr 2; ext j; simp [diagExpLin_apply, w, u]
      rwa [← heq_z]
  have hvol_eq :
      (fun s : ℝ ↦ Real.exp (∑ j, t j) * volume.real
          ((B : Set (EuclideanSpace ℝ (Fin n))) ∩
            (s • w +ᵥ (B : Set (EuclideanSpace ℝ (Fin n)))))) =
        fun s : ℝ ↦ volume.real
          ((K : Set (EuclideanSpace ℝ (Fin n))) ∩
            (s • u +ᵥ (K : Set (EuclideanSpace ℝ (Fin n))))) := by
    ext s
    rw [← himg_inter s, measureReal_def, measureReal_def, Measure.addHaar_image_linearMap,
      diagExpLin_det t, abs_of_pos (Real.exp_pos _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hdK := K.hasDerivWithinAt_volume_real_inter_vadd
    ⟨0, zero_mem_interior_stretchedCrossPolytope hn t⟩ u
  have hdB := (B.hasDerivWithinAt_volume_real_inter_vadd
    ⟨0, ConvexBody.zero_mem_interior_l1UnitBall n⟩ w).const_mul (Real.exp (∑ j, t j))
  rw [hvol_eq] at hdB
  have hproj_eq : -K.projArea u = Real.exp (∑ j, t j) * (-B.projArea w) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici (0 : ℝ)) hdK hdB
  have hproj_area : K.projArea u = Real.exp (∑ j, t j) * B.projArea w := by linarith
  have hK_area : K.projArea u = Real.sqrt n * volume.real (stretchedCrossPolytopeDiagProj t) := by
    rw [ConvexBody.projArea_def, norm_allOnesEuclidean n]
    rfl
  have hB_area : B.projArea w =
      ((2 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|) := by
    rw [← ConvexBody.lpProjectionSupport_one_eq_projArea B
      (ConvexBody.zero_mem_interior_l1UnitBall n) w]
    have hpow := ConvexBody.lpProjectionSupport_rpow_l1UnitBall_rademacher hn zero_lt_one w
    simp only [Real.rpow_one] at hpow
    rw [hpow, ← expect_units_abs_sum_eq_pi (fun j ↦ w.ofLp j)]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [hK_area, hB_area] at hproj_area
  have hdiv := congrArg (· / Real.sqrt n) hproj_area
  rw [mul_div_cancel_left₀ _ hsqrt_pos.ne'] at hdiv
  rw [hdiv]
  ring

/-- **Compiling disproof counterexample (Section 3.2, lines 297–299)**: at `n = 2` and `t = 0`,
the true `(n - 1)`-volume of `stretchedCrossPolytopeDiagProj 0` equals `√2`, whereas the
source paper's formula `2^{n-1} n e^{∑ t_j} 𝔼|∑ e^{-t_j} ε_j|` evaluates to `4 ≠ √2`. -/
theorem stretchedCrossPolytopeDiagProj_counterexample_fin2 :
    volume.real (stretchedCrossPolytopeDiagProj (0 : Fin 2 → ℝ)) = Real.sqrt 2 ∧
      volume.real (stretchedCrossPolytopeDiagProj (0 : Fin 2 → ℝ)) ≠
        (2 : ℝ) ^ (2 - 1) * (2 : ℝ) * Real.exp (∑ _ : Fin 2, (0 : ℝ)) *
          (𝔼 ε : Fin 2 → ℤˣ,
            |∑ j : Fin 2, Real.exp (-(0 : Fin 2 → ℝ) j) * ((ε j : ℤ) : ℝ)|) := by
  have hrad : (𝔼 ε : Fin 2 → ℤˣ,
      |∑ j : Fin 2, Real.exp (-(0 : Fin 2 → ℝ) j) * ((ε j : ℤ) : ℝ)|) = 1 := by
    let e : (Fin 2 → Bool) ≃ (Fin 2 → ℤˣ) :=
      Equiv.piCongrRight fun _ ↦
        { toFun := fun b ↦ if b then 1 else -1
          invFun := fun u ↦ decide (u = 1)
          left_inv := fun b ↦ by cases b <;> decide
          right_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide }
    rw [← Fintype.expect_equiv e _ _ fun _ ↦ rfl]
    have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
    rw [Fintype.expect_eq_sum_div_card, hcard]
    let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun δ ↦ (δ 0, δ 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun δ ↦ by ext i; fin_cases i <;> rfl }
    have hsum : (∑ δ : Fin 2 → Bool,
        |∑ j : Fin 2, Real.exp (-(0 : Fin 2 → ℝ) j) * ((e δ j : ℤ) : ℝ)|) = 4 := by
      rw [← Fintype.sum_equiv e2 (fun p : Bool × Bool ↦
        |∑ j : Fin 2, Real.exp (-(0 : Fin 2 → ℝ) j) * ((e (e2 p) j : ℤ) : ℝ)|) _ fun _ ↦ rfl]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.sum_univ_two, Pi.zero_apply, neg_zero, Real.exp_zero,
        one_mul, e, e2, Equiv.piCongrRight_apply, Equiv.coe_fn_mk]
      norm_num
    rw [hsum]
    norm_num
  have hvol : volume.real (stretchedCrossPolytopeDiagProj (0 : Fin 2 → ℝ)) = Real.sqrt 2 := by
    rw [volume_real_stretchedCrossPolytopeDiagProj (by decide : 1 ≤ 2), hrad]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Pi.zero_apply,
      Finset.sum_const_zero, Real.exp_zero, mul_one, Nat.cast_ofNat]
    field_simp [hsq]
    exact (Real.sq_sqrt zero_le_two).symm
  refine ⟨hvol, ?_⟩
  rw [hvol, hrad]
  simp only [Nat.reduceSub, pow_one, Finset.sum_const_zero, Real.exp_zero, mul_one]
  intro heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Log-convexity equivalence (Section 3.2): despite the missing constant factor `1 / ((n - 1)! √n)`
in the source formula, `t ↦ log vol_{n-1}(P_t)` is convex iff `t ↦ log 𝔼|∑ e^{-t_j} ε_j|` is
convex (they differ by an affine function of `t`). -/
theorem convexOn_log_volume_real_stretchedCrossPolytopeDiagProj_iff {n : ℕ} (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ
        (fun t : Fin n → ℝ ↦ Real.log (volume.real (stretchedCrossPolytopeDiagProj t))) ↔
      ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
        Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|)) := by
  let C : ℝ := (2 : ℝ) ^ (n - 1) / (((n - 1).factorial : ℝ) * Real.sqrt n)
  have hC_pos : 0 < C := by
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  have hE_pos : ∀ t : Fin n → ℝ,
      0 < 𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)| := by
    intro t
    rw [Fintype.expect_eq_sum_div_card]
    refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
    let ε₁ : Fin n → ℤˣ := fun _ ↦ 1
    have h1 : 0 < |∑ j : Fin n, Real.exp (-t j) * ((ε₁ j : ℤ) : ℝ)| := by
      have hs : 0 < ∑ j : Fin n, Real.exp (-t j) :=
        Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      simpa [ε₁] using abs_pos.mpr hs.ne'
    exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨ε₁, Finset.mem_univ ε₁, h1⟩
  have hlog : (fun t : Fin n → ℝ ↦ Real.log (volume.real (stretchedCrossPolytopeDiagProj t))) =
      fun t : Fin n → ℝ ↦
        (Real.log C + ∑ j, t j) +
          Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|) := by
    ext t
    rw [volume_real_stretchedCrossPolytopeDiagProj hn t,
      Real.log_mul (mul_pos hC_pos (Real.exp_pos _)).ne' (hE_pos t).ne',
      Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have haff_pos : ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦ Real.log C + ∑ j, t j) := by
    let l : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun t ↦ ∑ j, t j
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun c t ↦ by simp [Finset.mul_sum] }
    exact (convexOn_const (Real.log C) convex_univ).add (l.convexOn convex_univ)
  have haff_neg : ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦ -(Real.log C + ∑ j, t j)) := by
    let l : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun t ↦ -∑ j, t j
        map_add' := fun x y ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add]
        map_smul' := fun c t ↦ by simp [Finset.mul_sum] }
    convert (convexOn_const (-Real.log C) convex_univ).add (l.convexOn convex_univ) using 1
    ext t
    change -(Real.log C + ∑ j, t j) = -Real.log C + -∑ j, t j
    ring
  rw [hlog]
  constructor
  · intro h
    have hadd := haff_neg.add h
    convert hadd using 1
    ext t
    change Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|) =
      -(Real.log C + ∑ j, t j) + (Real.log C + ∑ j, t j +
        Real.log (𝔼 ε : Fin n → ℤˣ, |∑ j, Real.exp (-t j) * ((ε j : ℤ) : ℝ)|))
    ring
  · intro h
    exact haff_pos.add h

/-- Unconditional log-convexity of the projected cross-polytope volume `vol_{n-1}(P_t)` for
all `n ≥ 1`. -/
theorem convexOn_log_volume_real_stretchedCrossPolytopeDiagProj {n : ℕ} (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ
      (fun t : Fin n → ℝ ↦ Real.log (volume.real (stretchedCrossPolytopeDiagProj t))) :=
  (convexOn_log_volume_real_stretchedCrossPolytopeDiagProj_iff hn).mpr
    (convexOn_univ_log_expect_abs_sum_exp_neg hn)

end StretchedCrossPolytope

end Papers.arxiv_2312_13922

end

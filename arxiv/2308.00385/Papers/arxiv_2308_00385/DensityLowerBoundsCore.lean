module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Papers.arxiv_2308_00385.DeterministicPhaseRetrieval
import Papers.arxiv_2308_00385.BargmannSymmetries
import Papers.arxiv_2308_00385.SymmetricPhaseRetrieval
import Papers.arxiv_2308_00385.UniformDensityInvariance

/-!
# Deterministic Perturbation and Sublattice Density Reductions for Gabor Phase Retrieval

This module formalizes the explicit right-angled deterministic perturbation construction on
uniformly discrete sets and the sublattice partition and Beurling-density reductions for Gabor
phase-retrieval uniqueness sets in `L²(ℝ, ℂ)`, `L²(ℝ, ℝ)`, and `L²_e(ℝ, ℝ)` from Philipp Grohs,
Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock space and perturbation of Liouville
sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), parameterized solely by the Fock Liouville
property of the corresponding square or shifted square lattice so that all geometric, symmetry,
separation, and density arguments are self-contained under standard Lean axioms.

## Main declarations

- Right-angled perturbation builder on uniformly discrete sets:
  `rightPerturbStep`, `rightPerturbA`, `rightPerturbB`, `rightPerturbC`,
  `triMiddleAngle_rightPerturb`, `areUniformlyNoncollinear_rightPerturb`,
  `isFClose_rightPerturbA`, `isFClose_rightPerturbB`, `isFClose_rightPerturbC`,
  `injective_rightPerturbA`, `injective_rightPerturbB`, `injective_rightPerturbC`,
  `disjoint_range_rightPerturb`, `exists_rightAngled_perturbation`.
- Lattice step-size bounds:
  `sqrt_three_div_mem_Ioo`, `sqrt_three_div_two_mul_mem_Ioo`, `sqrt_three_div_four_mul_mem_Ioo`.
- Deterministic Gabor phase-retrieval density reductions:
  `exists_gaborPhaseRetrievalSet_univ_of_squareLattice_liouville`,
  `exists_gaborPhaseRetrievalSet_realL2_of_shiftedSquare_liouville`,
  `exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_quarterFull_liouville`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 2.5 (`main.tex:393-401`, `\label{thm:density_lower_bound}`) and Section 6.5
  (`main.tex:1556-1636`): right-angled uniformly noncollinear `f`-close perturbations and the
  three Gabor phase-retrieval density reductions on `Set.univ` (`d > 12`), `realL2` (`d > 6`),
  and `evenRealL2` (`d > 3`, separated).

-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Right-Angled Deterministic Perturbation Builder on Uniformly Discrete Sets -/

/-- Pointwise perturbation step `η(z) = min (δ / 8) (exp (-γ ‖z‖²) / 2)` for constructing
separated, exponentially `f`-close right-angled triples around a `δ`-uniformly discrete set. -/
def rightPerturbStep (δ γ : ℝ) (z : ℂ) : ℝ :=
  min (δ / 8) (Real.exp (-γ * ‖z‖ ^ 2) / 2)

/-- Definitional equation for `rightPerturbStep`. -/
theorem rightPerturbStep_def (δ γ : ℝ) (z : ℂ) :
    rightPerturbStep δ γ z = min (δ / 8) (Real.exp (-γ * ‖z‖ ^ 2) / 2) := by rfl

/-- Evaluation of `rightPerturbStep`. -/
@[simp, grind =]
theorem rightPerturbStep_apply (δ γ : ℝ) (z : ℂ) :
    rightPerturbStep δ γ z = min (δ / 8) (Real.exp (-γ * ‖z‖ ^ 2) / 2) := by rfl

/-- Unperturbed base sequence `a(z) = z` on a subset `Λ' ⊆ ℂ`. -/
def rightPerturbA (Λ' : Set ℂ) (z : Λ') : ℂ :=
  (z : ℂ)

/-- Definitional equation for `rightPerturbA`. -/
theorem rightPerturbA_def (Λ' : Set ℂ) :
    rightPerturbA Λ' = fun z : Λ' ↦ (z : ℂ) := by rfl

/-- Evaluation of `rightPerturbA`. -/
@[simp, grind =]
theorem rightPerturbA_apply (Λ' : Set ℂ) (z : Λ') :
    rightPerturbA Λ' z = (z : ℂ) := by rfl

/-- Horizontal perturbation sequence `b(z) = z + η(z)` on `Λ' ⊆ ℂ`. -/
def rightPerturbB (δ γ : ℝ) (Λ' : Set ℂ) (z : Λ') : ℂ :=
  (z : ℂ) + (rightPerturbStep δ γ z : ℂ)

/-- Definitional equation for `rightPerturbB`. -/
theorem rightPerturbB_def (δ γ : ℝ) (Λ' : Set ℂ) :
    rightPerturbB δ γ Λ' = fun z : Λ' ↦ (z : ℂ) + (rightPerturbStep δ γ z : ℂ) := by rfl

/-- Evaluation of `rightPerturbB`. -/
@[simp, grind =]
theorem rightPerturbB_apply (δ γ : ℝ) (Λ' : Set ℂ) (z : Λ') :
    rightPerturbB δ γ Λ' z = (z : ℂ) + (rightPerturbStep δ γ z : ℂ) := by rfl

/-- Vertical perturbation sequence `c(z) = z + i η(z)` on `Λ' ⊆ ℂ`. -/
def rightPerturbC (δ γ : ℝ) (Λ' : Set ℂ) (z : Λ') : ℂ :=
  (z : ℂ) + Complex.I * (rightPerturbStep δ γ z : ℂ)

/-- Definitional equation for `rightPerturbC`. -/
theorem rightPerturbC_def (δ γ : ℝ) (Λ' : Set ℂ) :
    rightPerturbC δ γ Λ' =
      fun z : Λ' ↦ (z : ℂ) + Complex.I * (rightPerturbStep δ γ z : ℂ) := by rfl

/-- Evaluation of `rightPerturbC`. -/
@[simp, grind =]
theorem rightPerturbC_apply (δ γ : ℝ) (Λ' : Set ℂ) (z : Λ') :
    rightPerturbC δ γ Λ' z = (z : ℂ) + Complex.I * (rightPerturbStep δ γ z : ℂ) := by rfl

/-- `rightPerturbStep δ γ z` is strictly positive whenever `0 < δ`. -/
theorem rightPerturbStep_pos {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (z : ℂ) :
    0 < rightPerturbStep δ γ z := by
  rw [rightPerturbStep_apply]
  exact lt_min (by positivity) (half_pos (Real.exp_pos _))

/-- `rightPerturbStep δ γ z` is bounded above by `δ / 8`. -/
theorem rightPerturbStep_le_div_eight (δ γ : ℝ) (z : ℂ) :
    rightPerturbStep δ γ z ≤ δ / 8 :=
  min_le_left _ _

/-- `rightPerturbStep δ γ z` is bounded above by `exp (-γ ‖z‖²) / 2`. -/
theorem rightPerturbStep_le_exp_div_two (δ γ : ℝ) (z : ℂ) :
    rightPerturbStep δ γ z ≤ Real.exp (-γ * ‖z‖ ^ 2) / 2 :=
  min_le_right _ _

private lemma rightPerturbStep_conj (δ γ : ℝ) (z : ℂ) :
    rightPerturbStep δ γ (starRingEnd ℂ z) = rightPerturbStep δ γ z := by
  simp only [rightPerturbStep_apply, Complex.norm_conj]

private lemma rightPerturbStep_neg (δ γ : ℝ) (z : ℂ) :
    rightPerturbStep δ γ (-z) = rightPerturbStep δ γ z := by
  simp only [rightPerturbStep_apply, norm_neg]

private lemma norm_rightPerturbA_sub (Λ' : Set ℂ) (z : Λ') :
    ‖rightPerturbA Λ' z - (z : ℂ)‖ = 0 := by
  simp

private lemma norm_rightPerturbB_sub {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {Λ' : Set ℂ} (z : Λ') :
    ‖rightPerturbB δ γ Λ' z - (z : ℂ)‖ = rightPerturbStep δ γ z := by
  have hpos : 0 < rightPerturbStep δ γ z := rightPerturbStep_pos hδ γ z
  rw [rightPerturbB_apply, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma norm_rightPerturbC_sub {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {Λ' : Set ℂ} (z : Λ') :
    ‖rightPerturbC δ γ Λ' z - (z : ℂ)‖ = rightPerturbStep δ γ z := by
  have hpos : 0 < rightPerturbStep δ γ z := rightPerturbStep_pos hδ γ z
  rw [rightPerturbC_apply, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma triMiddleAngle_zero_one_I :
    triMiddleAngle 0 1 Complex.I = Real.pi / 4 := by
  have him : (starRingEnd ℂ ((1 : ℂ) - 0) * (Complex.I - 0)).im ≠ 0 := by simp
  have hnorm1 : ‖Complex.I - 1‖ = Real.sqrt 2 := by
    have hsq : ‖Complex.I - 1‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.I_re, Complex.one_re, Complex.sub_im, Complex.I_im,
        Complex.one_im]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (Complex.I - 1)), hsq]
  have hnorm2 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rwa [norm_sub_rev]
  have hcos_eq : 1 / Real.sqrt 2 = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have harccos : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
    rw [hcos_eq]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hv0 : triVertexAngle 0 1 Complex.I = Real.pi / 2 := by
    have hne0 : ¬ ((0 : ℂ) = 1 ∨ (0 : ℂ) = Complex.I) := by
      simp [Complex.ext_iff]
    rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hne0)]
    have hre0 : (starRingEnd ℂ ((1 : ℂ) - 0) * (Complex.I - 0)).re = 0 := by simp
    rw [hre0, zero_div, Real.arccos_zero]
  have hv1 : triVertexAngle 1 Complex.I 0 = Real.pi / 4 := by
    have hne1 : ¬ ((1 : ℂ) = Complex.I ∨ (1 : ℂ) = 0) := by
      simp [Complex.ext_iff]
    rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hne1)]
    have hre1 : (starRingEnd ℂ (Complex.I - 1) * (0 - 1)).re = 1 := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im]
      norm_num
    have hn01 : ‖(0 : ℂ) - 1‖ = 1 := by simp
    rw [hre1, hnorm1, hn01, mul_one, harccos]
  have hv2 : triVertexAngle Complex.I 0 1 = Real.pi / 4 := by
    have hne2 : ¬ (Complex.I = 0 ∨ Complex.I = 1) := by
      simp [Complex.ext_iff]
    rw [triVertexAngle_def, ite_eq_right_iff.mpr (absurd · hne2)]
    have hre2 : (starRingEnd ℂ (0 - Complex.I) * (1 - Complex.I)).re = 1 := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im]
      norm_num
    have hnI0 : ‖(0 : ℂ) - Complex.I‖ = 1 := by simp
    rw [hre2, hnI0, hnorm2, one_mul, harccos]
  rw [triMiddleAngle_def, ite_eq_right_iff.mpr (absurd · him)]
  dsimp only
  rw [hv0, hv1, hv2]
  have hle : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [min_eq_right hle, min_self, min_eq_left hle, max_self, max_self]

/-- Every right-angled perturbation triple `(a z, b z, c z)` is an isosceles right triangle with
middle interior angle `π / 4`. -/
theorem triMiddleAngle_rightPerturb {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {Λ' : Set ℂ} (z : Λ') :
    triMiddleAngle (rightPerturbA Λ' z) (rightPerturbB δ γ Λ' z) (rightPerturbC δ γ Λ' z) =
      Real.pi / 4 := by
  let η : ℝ := rightPerturbStep δ γ z
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rightPerturbStep_pos hδ γ z).ne'
  have ha : rightPerturbA Λ' z = (η : ℂ) * 0 + (z : ℂ) := by simp
  have hb : rightPerturbB δ γ Λ' z = (η : ℂ) * 1 + (z : ℂ) := by
    simp [η, add_comm]
  have hc : rightPerturbC δ γ Λ' z = (η : ℂ) * Complex.I + (z : ℂ) := by
    simp [η, add_comm, mul_comm]
  rw [ha, hb, hc, triMiddleAngle_add_const, triMiddleAngle_const_mul _ _ _ hη_ne,
    triMiddleAngle_zero_one_I]

/-- The right-angled perturbation sequences `rightPerturbA`, `rightPerturbB`, `rightPerturbC` are
uniformly noncollinear with constant lower angle bound `π / 4`. -/
theorem areUniformlyNoncollinear_rightPerturb {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (Λ' : Set ℂ) :
    AreUniformlyNoncollinear (rightPerturbA Λ') (rightPerturbB δ γ Λ')
      (rightPerturbC δ γ Λ') := by
  refine areUniformlyNoncollinear_iff.mpr ⟨Real.pi / 4, ⟨by positivity, ?_⟩, fun z ↦ ?_⟩
  · linarith [Real.pi_pos]
  · rw [triMiddleAngle_rightPerturb hδ γ z]

/-- `rightPerturbA Λ'` is `exp (-γ ‖·‖²)`-close to `Λ'`. -/
theorem isFClose_rightPerturbA (γ : ℝ) (Λ' : Set ℂ) :
    IsFClose (rightPerturbA Λ') Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) :=
  isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ by simp [(Real.exp_pos _).le]⟩

/-- `rightPerturbB δ γ Λ'` is `exp (-γ ‖·‖²)`-close to `Λ'` whenever `0 < δ`. -/
theorem isFClose_rightPerturbB {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (Λ' : Set ℂ) :
    IsFClose (rightPerturbB δ γ Λ') Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) := by
  refine isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ ?_⟩
  rw [norm_rightPerturbB_sub hδ γ z, one_mul]
  exact (rightPerturbStep_le_exp_div_two δ γ z).trans
    (by linarith [Real.exp_pos (-γ * ‖(z : ℂ)‖ ^ 2)])

/-- `rightPerturbC δ γ Λ'` is `exp (-γ ‖·‖²)`-close to `Λ'` whenever `0 < δ`. -/
theorem isFClose_rightPerturbC {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (Λ' : Set ℂ) :
    IsFClose (rightPerturbC δ γ Λ') Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) := by
  refine isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ ?_⟩
  rw [norm_rightPerturbC_sub hδ γ z, one_mul]
  exact (rightPerturbStep_le_exp_div_two δ γ z).trans
    (by linarith [Real.exp_pos (-γ * ‖(z : ℂ)‖ ^ 2)])

/-- `rightPerturbA Λ'` is injective. -/
theorem injective_rightPerturbA (Λ' : Set ℂ) :
    Function.Injective (rightPerturbA Λ') :=
  Subtype.val_injective

/-- `rightPerturbB δ γ Λ'` is injective whenever `Λ'` is `δ`-uniformly discrete. -/
theorem injective_rightPerturbB {δ : ℝ} {Λ' : Set ℂ}
    (hΛ' : Metric.IsUniformlyDiscreteWith δ Λ') (γ : ℝ) :
    Function.Injective (rightPerturbB δ γ Λ') := by
  refine (isUniformlyDiscreteWith_range_of_perturbed hΛ' (Δ := δ / 8) (fun z ↦ ?_)
    (by linarith [hΛ'.pos])).2
  rw [norm_rightPerturbB_sub hΛ'.pos γ z]
  exact rightPerturbStep_le_div_eight δ γ z

/-- `rightPerturbC δ γ Λ'` is injective whenever `Λ'` is `δ`-uniformly discrete. -/
theorem injective_rightPerturbC {δ : ℝ} {Λ' : Set ℂ}
    (hΛ' : Metric.IsUniformlyDiscreteWith δ Λ') (γ : ℝ) :
    Function.Injective (rightPerturbC δ γ Λ') := by
  refine (isUniformlyDiscreteWith_range_of_perturbed hΛ' (Δ := δ / 8) (fun z ↦ ?_)
    (by linarith [hΛ'.pos])).2
  rw [norm_rightPerturbC_sub hΛ'.pos γ z]
  exact rightPerturbStep_le_div_eight δ γ z

private lemma disjoint_range_of_le_div_eight {δ : ℝ} {Λ' : Set ℂ}
    (hΛ' : Metric.IsUniformlyDiscreteWith δ Λ') {s₁ s₂ : Λ' → ℂ}
    (hs₁ : ∀ z : Λ', ‖s₁ z - (z : ℂ)‖ ≤ δ / 8)
    (hs₂ : ∀ z : Λ', ‖s₂ z - (z : ℂ)‖ ≤ δ / 8)
    (hne : ∀ z : Λ', s₁ z ≠ s₂ z) :
    Disjoint (Set.range s₁) (Set.range s₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z₁, rfl⟩ ⟨z₂, heq⟩
  by_cases hz : z₁ = z₂
  · subst hz
    exact hne z₁ heq.symm
  · have hdist : δ ≤ dist (z₁ : ℂ) (z₂ : ℂ) :=
      hΛ'.le_dist z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hz)
    rw [dist_eq_norm] at hdist
    have hsplit : (z₁ : ℂ) - (z₂ : ℂ) = ((z₁ : ℂ) - s₁ z₁) + (s₂ z₂ - (z₂ : ℂ)) := by
      rw [heq]
      ring
    have htri : ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ≤ ‖s₁ z₁ - (z₁ : ℂ)‖ + ‖s₂ z₂ - (z₂ : ℂ)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (z₁ : ℂ) (s₁ z₁)])
    linarith [hs₁ z₁, hs₂ z₂, hΛ'.pos]

/-- The ranges of `rightPerturbA`, `rightPerturbB`, and `rightPerturbC` are pairwise disjoint
whenever `Λ'` is `δ`-uniformly discrete. -/
theorem disjoint_range_rightPerturb {δ : ℝ} {Λ' : Set ℂ}
    (hΛ' : Metric.IsUniformlyDiscreteWith δ Λ') (γ : ℝ) :
    Disjoint (Set.range (rightPerturbA Λ')) (Set.range (rightPerturbB δ γ Λ')) ∧
      Disjoint (Set.range (rightPerturbA Λ')) (Set.range (rightPerturbC δ γ Λ')) ∧
      Disjoint (Set.range (rightPerturbB δ γ Λ')) (Set.range (rightPerturbC δ γ Λ')) := by
  have hδ : 0 < δ := hΛ'.pos
  have ha_le : ∀ z : Λ', ‖rightPerturbA Λ' z - (z : ℂ)‖ ≤ δ / 8 := fun z ↦ by
    rw [norm_rightPerturbA_sub]
    positivity
  have hb_le : ∀ z : Λ', ‖rightPerturbB δ γ Λ' z - (z : ℂ)‖ ≤ δ / 8 := fun z ↦ by
    rw [norm_rightPerturbB_sub hδ γ z]
    exact rightPerturbStep_le_div_eight δ γ z
  have hc_le : ∀ z : Λ', ‖rightPerturbC δ γ Λ' z - (z : ℂ)‖ ≤ δ / 8 := fun z ↦ by
    rw [norm_rightPerturbC_sub hδ γ z]
    exact rightPerturbStep_le_div_eight δ γ z
  refine ⟨disjoint_range_of_le_div_eight hΛ' ha_le hb_le fun z h ↦ ?_,
    disjoint_range_of_le_div_eight hΛ' ha_le hc_le fun z h ↦ ?_,
    disjoint_range_of_le_div_eight hΛ' hb_le hc_le fun z h ↦ ?_⟩
  · have hη := rightPerturbStep_pos hδ γ z
    have h0 : (rightPerturbStep δ γ z : ℂ) = 0 := by
      simpa [rightPerturbA_apply, rightPerturbB_apply] using h.symm
    exact hη.ne' (Complex.ofReal_eq_zero.mp h0)
  · have hη := rightPerturbStep_pos hδ γ z
    have h0 : Complex.I * (rightPerturbStep δ γ z : ℂ) = 0 := by
      simpa [rightPerturbA_apply, rightPerturbC_apply] using h.symm
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') h0
  · have hη := rightPerturbStep_pos hδ γ z
    have heq : (rightPerturbStep δ γ z : ℂ) = Complex.I * (rightPerturbStep δ γ z : ℂ) :=
      add_left_cancel h
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
    exact hη.ne' him.symm

/-- Packaged right-angled deterministic perturbation builder on any `δ`-uniformly discrete set
`Λ' ⊆ ℂ`: yields injective, uniformly noncollinear, `exp (-γ ‖·‖²)`-close sequences `a, b, c`
within `δ / 8` of `Λ'` whose ranges are pairwise disjoint. -/
theorem exists_rightAngled_perturbation {δ : ℝ} {Λ' : Set ℂ}
    (hΛ' : Metric.IsUniformlyDiscreteWith δ Λ') (γ : ℝ) :
    ∃ a b c : Λ' → ℂ,
      AreUniformlyNoncollinear a b c ∧
      IsFClose a Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) ∧
      IsFClose b Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) ∧
      IsFClose c Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) ∧
      Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
      Disjoint (Set.range a) (Set.range b) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      Disjoint (Set.range b) (Set.range c) ∧
      (∀ z : Λ', ‖a z - (z : ℂ)‖ ≤ δ / 8 ∧ ‖b z - (z : ℂ)‖ ≤ δ / 8 ∧
        ‖c z - (z : ℂ)‖ ≤ δ / 8) := by
  have hδ : 0 < δ := hΛ'.pos
  obtain ⟨hd_ab, hd_ac, hd_bc⟩ := disjoint_range_rightPerturb hΛ' γ
  refine ⟨rightPerturbA Λ', rightPerturbB δ γ Λ', rightPerturbC δ γ Λ',
    areUniformlyNoncollinear_rightPerturb hδ γ Λ',
    isFClose_rightPerturbA γ Λ',
    isFClose_rightPerturbB hδ γ Λ',
    isFClose_rightPerturbC hδ γ Λ',
    injective_rightPerturbA Λ',
    injective_rightPerturbB hΛ' γ,
    injective_rightPerturbC hΛ' γ,
    hd_ab, hd_ac, hd_bc, fun z ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [norm_rightPerturbA_sub]
    positivity
  · rw [norm_rightPerturbB_sub hδ γ z]
    exact rightPerturbStep_le_div_eight δ γ z
  · rw [norm_rightPerturbC_sub hδ γ z]
    exact rightPerturbStep_le_div_eight δ γ z

/-! ### 2. Lattice Step-Size Arithmetic and Conjugation Helpers -/

/-- For `d > 12`, the square-lattice step `√(3 / d)` lies strictly in `(0, 1 / 2)`. -/
theorem sqrt_three_div_mem_Ioo {d : ℝ} (hd : 12 < d) :
    Real.sqrt (3 / d) ∈ Set.Ioo 0 (1 / 2) := by
  have hd_pos : 0 < d := by linarith
  refine ⟨Real.sqrt_pos.mpr (div_pos (by norm_num) hd_pos), ?_⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_iff₀ hd_pos]
  linarith

/-- For `d > 6`, the square-lattice step `√(3 / (2 * d))` lies strictly in `(0, 1 / 2)`. -/
theorem sqrt_three_div_two_mul_mem_Ioo {d : ℝ} (hd : 6 < d) :
    Real.sqrt (3 / (2 * d)) ∈ Set.Ioo 0 (1 / 2) := by
  have h2d : 12 < 2 * d := by linarith
  exact sqrt_three_div_mem_Ioo h2d

/-- For `d > 3`, the square-lattice step `√(3 / (4 * d))` lies strictly in `(0, 1 / 2)`. -/
theorem sqrt_three_div_four_mul_mem_Ioo {d : ℝ} (hd : 3 < d) :
    Real.sqrt (3 / (4 * d)) ∈ Set.Ioo 0 (1 / 2) := by
  have h4d : 12 < 4 * d := by linarith
  exact sqrt_three_div_mem_Ioo h4d

private lemma conj_image_conj_image (S : Set ℂ) :
    (starRingEnd ℂ : ℂ → ℂ) '' ((starRingEnd ℂ : ℂ → ℂ) '' S) = S := by
  ext z
  simp

private lemma isUniformlyDiscrete_image_conj {S : Set ℂ}
    (hS : Metric.IsUniformlyDiscrete S) :
    Metric.IsUniformlyDiscrete ((starRingEnd ℂ : ℂ → ℂ) '' S) := by
  obtain ⟨δ, hδ⟩ := hS
  refine ⟨δ, Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ.pos, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
  have hd := hδ.le_dist hx hy hxy
  rw [dist_eq_norm] at hd ⊢
  rwa [← map_sub, Complex.norm_conj]

private lemma isUniformlyDistributed_three_ranges {Λ' : Set ℂ} {δ d₀ γ : ℝ}
    (hΛ'_ud : Metric.IsUniformlyDiscreteWith δ Λ')
    (hΛ'_dist : IsUniformlyDistributed Λ' d₀) (hγ : 0 ≤ γ) :
    IsUniformlyDistributed
      (Set.range (rightPerturbA Λ') ∪ Set.range (rightPerturbB δ γ Λ') ∪
        Set.range (rightPerturbC δ γ Λ'))
      (3 * d₀) := by
  have hδ : 0 < δ := hΛ'_ud.pos
  obtain ⟨hd_ab, hd_ac, hd_bc⟩ := disjoint_range_rightPerturb hΛ'_ud γ
  have ha_dist : IsUniformlyDistributed (Set.range (rightPerturbA Λ')) d₀ :=
    isUniformlyDistributed_range_of_isFClose_exp hΛ'_dist (injective_rightPerturbA Λ') hγ
      (isFClose_rightPerturbA γ Λ')
  have hb_dist : IsUniformlyDistributed (Set.range (rightPerturbB δ γ Λ')) d₀ :=
    isUniformlyDistributed_range_of_isFClose_exp hΛ'_dist (injective_rightPerturbB hΛ'_ud γ) hγ
      (isFClose_rightPerturbB hδ γ Λ')
  have hc_dist : IsUniformlyDistributed (Set.range (rightPerturbC δ γ Λ')) d₀ :=
    isUniformlyDistributed_range_of_isFClose_exp hΛ'_dist (injective_rightPerturbC hΛ'_ud γ) hγ
      (isFClose_rightPerturbC hδ γ Λ')
  have hab_dist : IsUniformlyDistributed
      (Set.range (rightPerturbA Λ') ∪ Set.range (rightPerturbB δ γ Λ')) (d₀ + d₀) :=
    isUniformlyDistributed_union_disjoint hd_ab ha_dist hb_dist
  have habc_dist : IsUniformlyDistributed
      (Set.range (rightPerturbA Λ') ∪ Set.range (rightPerturbB δ γ Λ') ∪
        Set.range (rightPerturbC δ γ Λ')) (d₀ + d₀ + d₀) :=
    isUniformlyDistributed_union_disjoint (hd_ac.union_left hd_bc) hab_dist hc_dist
  rwa [show d₀ + d₀ + d₀ = 3 * d₀ by ring] at habc_dist

/-! ### 3. Deterministic Gabor Phase-Retrieval Density Reductions -/

/-- For every `d > 12`, if the square lattice `v (ℤ + i ℤ)` of step `v = √(3 / d)` is a Liouville
set for `BargmannFockSpace (4 * π)`, then there exists a uniformly distributed Gabor
phase-retrieval uniqueness set `U ⊆ ℂ` for `L²(ℝ, ℂ)` (`Set.univ`) having uniform density `d`. -/
theorem exists_gaborPhaseRetrievalSet_univ_of_squareLattice_liouville {d : ℝ} (hd : 12 < d)
    (hLiouv : IsFockLiouvilleSet (4 * Real.pi)
      (Submodule.span ℤ
        ({(Real.sqrt (3 / d) : ℂ),
          Complex.I * (Real.sqrt (3 / d) : ℂ)} : Set ℂ) : Set ℂ)) :
    ∃ U : Set ℂ, IsUniformlyDistributed U d ∧ IsGaborPhaseRetrievalSet Set.univ U := by
  let v : ℝ := Real.sqrt (3 / d)
  have hd_pos : 0 < d := by linarith
  have hv_pos : 0 < v := (sqrt_three_div_mem_Ioo hd).1
  have hv_sq : v ^ 2 = 3 / d := Real.sq_sqrt (by positivity)
  let Γ : Set ℂ := (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)
  let γ : ℝ := 3 * Real.pi
  have hγ_gt : 2 * Real.pi < γ := by dsimp only [γ]; linarith [Real.pi_pos]
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hΓ_ud : Metric.IsUniformlyDiscreteWith v Γ := isUniformlyDiscreteWith_squareLattice hv_pos
  have hΓ_dist : IsUniformlyDistributed Γ (v⁻¹ ^ 2) := isUniformlyDistributed_squareLattice hv_pos
  let U₀ : Set ℂ :=
    Set.range (rightPerturbA Γ) ∪ Set.range (rightPerturbB v γ Γ) ∪
      Set.range (rightPerturbC v γ Γ)
  have hU₀_pr : IsFockPhaseRetrievalSet Real.pi U₀ :=
    isFockPhaseRetrievalSet_of_areUniformlyNoncollinear hγ_gt hLiouv
      (isFClose_rightPerturbA γ Γ)
      (isFClose_rightPerturbB hv_pos γ Γ)
      (isFClose_rightPerturbC hv_pos γ Γ)
      (areUniformlyNoncollinear_rightPerturb hv_pos γ Γ)
  have hU₀_dist : IsUniformlyDistributed U₀ d := by
    have h3 := isUniformlyDistributed_three_ranges hΓ_ud hΓ_dist hγ_nn
    have hd_eq : 3 * v⁻¹ ^ 2 = d := by
      rw [inv_pow, hv_sq]
      field_simp [hd_pos.ne']
    rwa [hd_eq] at h3
  refine ⟨(starRingEnd ℂ : ℂ → ℂ) '' U₀, (isUniformlyDistributed_image_conj U₀ d).mpr hU₀_dist,
    isGaborPhaseRetrievalSet_univ_of_fock ?_⟩
  rwa [conj_image_conj_image]

/-- For every `d > 6`, if the half-imaginary shifted square lattice `v (ℤ + i ℤ) + (v / 2) i` of
step `v = √(3 / (2 * d))` is a Liouville set for `BargmannFockSpace (4 * π)`, then there exists a
uniformly distributed Gabor phase-retrieval uniqueness set `U ⊆ ℂ` for `realL2` having uniform
density `d`. -/
theorem exists_gaborPhaseRetrievalSet_realL2_of_shiftedSquare_liouville {d : ℝ} (hd : 6 < d)
    (hLiouv : IsFockLiouvilleSet (4 * Real.pi)
      ((((Real.sqrt (3 / (2 * d)) / 2 : ℝ) : ℂ) * Complex.I + ·) ''
        (Submodule.span ℤ
          ({(Real.sqrt (3 / (2 * d)) : ℂ),
            Complex.I * (Real.sqrt (3 / (2 * d)) : ℂ)} : Set ℂ) : Set ℂ))) :
    ∃ U : Set ℂ, IsUniformlyDistributed U d ∧ IsGaborPhaseRetrievalSet realL2 U := by
  let v : ℝ := Real.sqrt (3 / (2 * d))
  have hd_pos : 0 < d := by linarith
  have hv_pos : 0 < v := (sqrt_three_div_two_mul_mem_Ioo hd).1
  have hv_sq : v ^ 2 = 3 / (2 * d) := Real.sq_sqrt (by positivity)
  let shift : ℂ := ((v / 2 : ℝ) : ℂ) * Complex.I
  let Λ' : Set ℂ := (shift + ·) '' Complex.realMatrixLattice ![![v, v], ![v, -v]]
  obtain ⟨_, _, hunion⟩ := halfImagShift_diagSym_partition hv_pos.ne'
  have hHalf : IsFockHalfLiouvilleSet (4 * Real.pi) Λ' := by
    rw [isFockHalfLiouvilleSet_iff]
    dsimp only [Λ', shift]
    rwa [hunion]
  let γ : ℝ := 3 * Real.pi
  have hγ_gt : 2 * Real.pi < γ := by dsimp only [γ]; linarith [Real.pi_pos]
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hΛ'_ud : Metric.IsUniformlyDiscreteWith v Λ' :=
    isUniformlyDiscreteWith_shifted_diagSym_square hv_pos shift
  have hΛ'_dist : IsUniformlyDistributed Λ' (2 * v ^ 2)⁻¹ :=
    isUniformlyDistributed_shifted_diagSym_square hv_pos shift
  let U₀ : Set ℂ :=
    Set.range (rightPerturbA Λ') ∪ Set.range (rightPerturbB v γ Λ') ∪
      Set.range (rightPerturbC v γ Λ')
  have hU₀_pr : ∀ F H : Complex.BargmannFockSpace Real.pi,
      (F : ℂ → ℂ) ∈ symConj → (H : ℂ → ℂ) ∈ symConj →
      (∀ u ∈ U₀, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) :=
    isFockPhaseRetrievalSet_symConj_of_areUniformlyNoncollinear hγ_gt hHalf
      (isFClose_rightPerturbA γ Λ')
      (isFClose_rightPerturbB hv_pos γ Λ')
      (isFClose_rightPerturbC hv_pos γ Λ')
      (areUniformlyNoncollinear_rightPerturb hv_pos γ Λ')
      Set.subset_union_left
  have hU₀_dist : IsUniformlyDistributed U₀ d := by
    have h3 := isUniformlyDistributed_three_ranges hΛ'_ud hΛ'_dist hγ_nn
    have hd_eq : 3 * (2 * v ^ 2)⁻¹ = d := by
      rw [hv_sq]
      field_simp [hd_pos.ne']
    rwa [hd_eq] at h3
  refine ⟨(starRingEnd ℂ : ℂ → ℂ) '' U₀, (isUniformlyDistributed_image_conj U₀ d).mpr hU₀_dist,
    isGaborPhaseRetrievalSet_realL2_of_fock_symConj ?_⟩
  rwa [conj_image_conj_image]

private lemma quarterOrbit_subset_of_reflected_ranges {Λ' : Set ℂ} {a b c : Λ' → ℂ} :
    let U₀ : Set ℂ :=
      ((starRingEnd ℂ : ℂ → ℂ) '' Set.range a) ∪ (Neg.neg '' Set.range b) ∪
        (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Set.range c))
    Set.range a ∪ Set.range b ∪ Set.range c ⊆
      U₀ ∪ ((starRingEnd ℂ : ℂ → ℂ) '' U₀) ∪ (Neg.neg '' U₀) ∪
        (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' U₀)) := by
  intro U₀ x hx
  rcases hx with (⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩
  · refine Or.inl (Or.inl (Or.inr ⟨starRingEnd ℂ (a z), ?_, Complex.conj_conj (a z)⟩))
    exact Or.inl (Or.inl ⟨a z, ⟨z, rfl⟩, rfl⟩)
  · refine Or.inl (Or.inr ⟨-(b z), ?_, neg_neg (b z)⟩)
    exact Or.inl (Or.inr ⟨b z, ⟨z, rfl⟩, rfl⟩)
  · refine Or.inr ⟨starRingEnd ℂ (-(starRingEnd ℂ (c z))),
      ⟨-(starRingEnd ℂ (c z)), ?_, rfl⟩, by simp⟩
    exact Or.inr ⟨starRingEnd ℂ (c z), ⟨c z, ⟨z, rfl⟩, rfl⟩, rfl⟩

/-- For every `d > 3`, if the `(v / 2)(1 + i)`-shifted square lattice
`v (ℤ + i ℤ) + (v / 2)(1 + i)` of step `v = √(3 / (4 * d))` is a Liouville set for
`BargmannFockSpace (4 * π)`, then there exists a separated (`Metric.IsUniformlyDiscrete`),
uniformly distributed Gabor phase-retrieval uniqueness set `U ⊆ ℂ` for `evenRealL2` having
uniform density `d`. -/
theorem exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_quarterFull_liouville {d : ℝ}
    (hd : 3 < d)
    (hLiouv : IsFockLiouvilleSet (4 * Real.pi)
      ((((Real.sqrt (3 / (4 * d)) / 2 : ℝ) : ℂ) * (1 + Complex.I) + ·) ''
        (Submodule.span ℤ
          ({(Real.sqrt (3 / (4 * d)) : ℂ),
            Complex.I * (Real.sqrt (3 / (4 * d)) : ℂ)} : Set ℂ) : Set ℂ))) :
    ∃ U : Set ℂ, Metric.IsUniformlyDiscrete U ∧ IsUniformlyDistributed U d ∧
      IsGaborPhaseRetrievalSet evenRealL2 U := by
  classical
  let v : ℝ := Real.sqrt (3 / (4 * d))
  have hd_pos : 0 < d := by linarith
  have hv_pos : 0 < v := (sqrt_three_div_four_mul_mem_Ioo hd).1
  have hv_sq : v ^ 2 = 3 / (4 * d) := Real.sq_sqrt (by positivity)
  let shift : ℂ := ((v / 2 : ℝ) : ℂ) * (1 + Complex.I)
  let Λ : Set ℂ :=
    (shift + ·) '' (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)
  let Λ' : Set ℂ := quarterSublattice v
  obtain ⟨_, _, _, hd12, hd13, hd23, hunion⟩ := quarterSublattice_partition hv_pos.ne'
  have hsdiff : Λ \ Λ' =
      ((starRingEnd ℂ : ℂ → ℂ) '' Λ') ∪ (Neg.neg '' Λ') ∪
        (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')) :=
    quarterSublattice_sdiff_eq hv_pos.ne'
  have hQuarter : IsFockQuarterLiouvilleSet (4 * Real.pi) Λ' := by
    rw [isFockQuarterLiouvilleSet_iff]
    dsimp only [Λ']
    rwa [hunion]
  let γ : ℝ := 3 * Real.pi
  have hγ_gt : 2 * Real.pi < γ := by dsimp only [γ]; linarith [Real.pi_pos]
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  let a : Λ' → ℂ := rightPerturbA Λ'
  let b : Λ' → ℂ := rightPerturbB v γ Λ'
  let c : Λ' → ℂ := rightPerturbC v γ Λ'
  let U₀ : Set ℂ :=
    ((starRingEnd ℂ : ℂ → ℂ) '' Set.range a) ∪ (Neg.neg '' Set.range b) ∪
      (Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Set.range c))
  have hU₀_pr : ∀ F H : Complex.BargmannFockSpace Real.pi,
      (F : ℂ → ℂ) ∈ symEvenConj → (H : ℂ → ℂ) ∈ symEvenConj →
      (∀ u ∈ U₀, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) :=
    isFockPhaseRetrievalSet_symEvenConj_of_areUniformlyNoncollinear hγ_gt hQuarter
      (isFClose_rightPerturbA γ Λ')
      (isFClose_rightPerturbB hv_pos γ Λ')
      (isFClose_rightPerturbC hv_pos γ Λ')
      (areUniformlyNoncollinear_rightPerturb hv_pos γ Λ')
      quarterOrbit_subset_of_reflected_ranges
  let S₁ : Set ℂ := (starRingEnd ℂ : ℂ → ℂ) '' Λ'
  let S₂ : Set ℂ := Neg.neg '' Λ'
  let S₃ : Set ℂ := Neg.neg '' ((starRingEnd ℂ : ℂ → ℂ) '' Λ')
  have hw1 : ∀ {w : ℂ}, w ∈ S₁ → starRingEnd ℂ w ∈ Λ' := by
    rintro w ⟨z, hz, rfl⟩
    simpa using hz
  have hw2 : ∀ {w : ℂ}, w ∈ S₂ → -w ∈ Λ' := by
    rintro w ⟨z, hz, rfl⟩
    simpa using hz
  have hw3 : ∀ {w : ℂ}, w ∈ Λ \ Λ' → w ∉ S₁ → w ∉ S₂ → -(starRingEnd ℂ w) ∈ Λ' := by
    intro w hw hnot1 hnot2
    have hw_u : w ∈ S₁ ∪ S₂ ∪ S₃ := hsdiff ▸ hw
    rcases hw_u with (h1 | h2) | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · exact absurd h1 hnot1
    · exact absurd h2 hnot2
    · simpa using hz
  let enumU₀ : ↥(Λ \ Λ') → ℂ := fun w ↦
    if h1 : (w : ℂ) ∈ S₁ then
      starRingEnd ℂ (a ⟨starRingEnd ℂ (w : ℂ), hw1 h1⟩)
    else if h2 : (w : ℂ) ∈ S₂ then
      -(b ⟨-(w : ℂ), hw2 h2⟩)
    else
      -(starRingEnd ℂ (c ⟨-(starRingEnd ℂ (w : ℂ)), hw3 w.2 h1 h2⟩))
  have hrange_enum : Set.range enumU₀ = U₀ := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      dsimp only [enumU₀]
      split_ifs with h1 h2
      · exact Or.inl (Or.inl ⟨a ⟨starRingEnd ℂ w, hw1 h1⟩, ⟨_, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨b ⟨-w, hw2 h2⟩, ⟨_, rfl⟩, rfl⟩)
      · exact Or.inr ⟨starRingEnd ℂ (c ⟨-(starRingEnd ℂ w), hw3 w.2 h1 h2⟩),
          ⟨c ⟨-(starRingEnd ℂ w), hw3 w.2 h1 h2⟩, ⟨_, rfl⟩, rfl⟩, rfl⟩
    · rintro ((⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨_, ⟨z, rfl⟩, rfl⟩) | ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩)
      · have hm1 : starRingEnd ℂ (z : ℂ) ∈ S₁ := ⟨z.1, z.2, rfl⟩
        have hmem : starRingEnd ℂ (z : ℂ) ∈ Λ \ Λ' := hsdiff.symm ▸ Or.inl (Or.inl hm1)
        refine ⟨⟨starRingEnd ℂ (z : ℂ), hmem⟩, ?_⟩
        dsimp only [enumU₀]
        rw [dite_eq_left hm1]
        congr 2
        exact Subtype.ext (Complex.conj_conj (z : ℂ))
      · have hm2 : -(z : ℂ) ∈ S₂ := ⟨z.1, z.2, rfl⟩
        have hnot1 : -(z : ℂ) ∉ S₁ := Set.disjoint_right.mp hd12 hm2
        have hmem : -(z : ℂ) ∈ Λ \ Λ' := hsdiff.symm ▸ Or.inl (Or.inr hm2)
        refine ⟨⟨-(z : ℂ), hmem⟩, ?_⟩
        dsimp only [enumU₀]
        rw [dite_eq_right hnot1, dite_eq_left hm2]
        congr 2
        exact Subtype.ext (neg_neg (z : ℂ))
      · have hm3 : -(starRingEnd ℂ (z : ℂ)) ∈ S₃ :=
          ⟨starRingEnd ℂ (z : ℂ), ⟨z.1, z.2, rfl⟩, rfl⟩
        have hnot1 : -(starRingEnd ℂ (z : ℂ)) ∉ S₁ := Set.disjoint_right.mp hd13 hm3
        have hnot2 : -(starRingEnd ℂ (z : ℂ)) ∉ S₂ := Set.disjoint_right.mp hd23 hm3
        have hmem : -(starRingEnd ℂ (z : ℂ)) ∈ Λ \ Λ' := hsdiff.symm ▸ Or.inr hm3
        refine ⟨⟨-(starRingEnd ℂ (z : ℂ)), hmem⟩, ?_⟩
        dsimp only [enumU₀]
        rw [dite_eq_right hnot1, dite_eq_right hnot2]
        congr 3
        exact Subtype.ext (by simp)
  have hstep_enum : ∀ w : ↥(Λ \ Λ'), ‖enumU₀ w - (w : ℂ)‖ ≤ rightPerturbStep v γ (w : ℂ) := by
    intro w
    dsimp only [enumU₀]
    split_ifs with h1 h2
    · let z : Λ' := ⟨starRingEnd ℂ (w : ℂ), hw1 h1⟩
      have hsub : starRingEnd ℂ (a z) - (w : ℂ) = starRingEnd ℂ (a z - (z : ℂ)) := by
        simp [z]
      rw [hsub, Complex.norm_conj, norm_rightPerturbA_sub]
      exact (rightPerturbStep_pos hv_pos γ (w : ℂ)).le
    · let z : Λ' := ⟨-(w : ℂ), hw2 h2⟩
      have hsub : -(b z) - (w : ℂ) = -(b z - (z : ℂ)) := by
        simp [z]; ring
      rw [hsub, norm_neg, norm_rightPerturbB_sub hv_pos γ z]
      exact (rightPerturbStep_neg v γ (w : ℂ)).le
    · let z : Λ' := ⟨-(starRingEnd ℂ (w : ℂ)), hw3 w.2 h1 h2⟩
      have hsub : -(starRingEnd ℂ (c z)) - (w : ℂ) = -(starRingEnd ℂ (c z - (z : ℂ))) := by
        simp [z]; ring
      rw [hsub, norm_neg, Complex.norm_conj, norm_rightPerturbC_sub hv_pos γ z]
      rw [show (z : ℂ) = -(starRingEnd ℂ (w : ℂ)) from rfl, rightPerturbStep_neg,
        rightPerturbStep_conj]
  have hsdiff_ud : Metric.IsUniformlyDiscreteWith v (Λ \ Λ') :=
    isUniformlyDiscreteWith_sdiff_quarterSublattice hv_pos
  have henum_pert : Metric.IsUniformlyDiscreteWith (v - 2 * (v / 8)) (Set.range enumU₀) ∧
      Function.Injective enumU₀ :=
    isUniformlyDiscreteWith_range_of_perturbed hsdiff_ud
      (fun w ↦ (hstep_enum w).trans (rightPerturbStep_le_div_eight v γ (w : ℂ)))
      (by linarith [hv_pos])
  have henum_close : IsFClose enumU₀ Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) := by
    refine isFClose_iff.mpr ⟨1, zero_lt_one, fun w ↦ ?_⟩
    rw [one_mul]
    exact (hstep_enum w).trans ((rightPerturbStep_le_exp_div_two v γ (w : ℂ)).trans
      (by linarith [Real.exp_pos (-γ * ‖(w : ℂ)‖ ^ 2)]))
  have hsdiff_dist : IsUniformlyDistributed (Λ \ Λ') d := by
    have h := isUniformlyDistributed_sdiff_quarterSublattice hv_pos
    have hd_eq : 3 / (4 * v ^ 2) = d := by
      rw [hv_sq]
      field_simp [hd_pos.ne']
    rwa [hd_eq] at h
  have hU₀_ud : Metric.IsUniformlyDiscrete U₀ :=
    hrange_enum ▸ henum_pert.1.isUniformlyDiscrete
  have hU₀_dist : IsUniformlyDistributed U₀ d :=
    hrange_enum ▸ isUniformlyDistributed_range_of_isFClose_exp hsdiff_dist henum_pert.2 hγ_nn
      henum_close
  refine ⟨(starRingEnd ℂ : ℂ → ℂ) '' U₀, isUniformlyDiscrete_image_conj hU₀_ud,
    (isUniformlyDistributed_image_conj U₀ d).mpr hU₀_dist,
    isGaborPhaseRetrievalSet_evenRealL2_of_fock_symEvenConj ?_⟩
  rwa [conj_image_conj_image]

end Papers.arxiv_2308_00385

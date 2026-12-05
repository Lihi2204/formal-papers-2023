module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.GeneralCriteria
public import Papers.arxiv_2305_04144.Commutators

/-!
# Section 4, Example 1, Case 2B (Part 1): Shared Trigonometric Criteria and Proportional-$B$ Cases

This module formalizes shared algebraic-analytic criteria for four-term trigonometric integral
operators `trigFourOp` together with the first two families of Case 2B in Example 1 of Section 4
(`\label{SecRepreBothLIExample}`) of Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`)
under standard Lean axioms, where $B$ is given and $A$ is determined so that $AB = \delta BA^2$ on
`Lp ℝ p volume`:

1. Equal-pair coefficients $\theta_{B,1} = \theta_{B,3}$ and $\theta_{B,2} = \theta_{B,4}$
   (`\eqref{SolSystEquationSolvinForAGivenBpairsCoefEqual1}`).
2. Proportional coefficients $\theta_{B,3} = \frac{2\sigma_2}{\sigma_1}\theta_{B,2}$ with
   $\theta_{B,4} = 0$ (`\label{ExampleFourierWaveletOpGivenBCase2BfindB:item1..8}`), including
   the omitted 9th branch, an $L^2(\mathbb{R})$ counterexample, and the repaired equivalence.

## Main declarations

* `Papers.«arxiv-2305.04144».trigFourQuadEqs`, `trigFour_quad_rel_of_eqs`, `trigFour_quad_rel_iff`:
  four-equation algebraic characterization of $AB = \delta BA^2$ for `trigFourOp`.
* `Papers.«arxiv-2305.04144».case2B_family1_rel`: Family 1 ($AB = \delta BA^2 = BA$ and $A \neq 0$).
* `Papers.«arxiv-2305.04144».case2BFamily2EightItems`, `case2BFamily2Branch9`,
  `case2B_family2_items_rel`, `case2B_family2_iff_repaired`,
  `case2B_family2_iff_eight_of_boundary`, `case2B_family2_counterexample_eightItems`: Family 2
  sufficiency, item 1–8 operator/commutator formulas, repaired equivalence, and counterexample.

## Source correspondence

* Section 4, Example 1, Case 2B (`\eqref{SolSystEquationSolvinForAGivenBpairsCoefEqual1}`):
  `case2B_family1_rel`.
* Section 4, Example 1, Case 2B (`\label{ExampleFourierWaveletOpGivenBCase2BfindB:item1..8}`):
  `case2BFamily2EightItems`, `case2BFamily2Branch9`, `case2B_family2_items_rel`,
  `case2B_family2_item1_eq_zero` through `case2B_family2_item8_rel`, `case2B_family2_iff_repaired`,
  `case2B_family2_iff_eight_of_boundary`, `case2B_family2_counterexample_eightItems`.

## Formalization notes

* In Case 2B Family 2 (`arXiv:2305.04144v1`, Section 4, Example 1), the 8-item "if and only if"
  classification omits the 9th branch when $\theta_{A,4}, \theta_{B,1}, \theta_{B,2} \neq 0$
  (`case2B_family2_counterexample_eightItems`, repaired in `case2B_family2_iff_repaired`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

/-! ### Shared Algebraic & Analytic Criteria for `trigFourOp` -/

section TrigFourHelpers

/-- The four scalar quadratic equations characterizing `A ∘L B = δ • (B ∘L (A ∘L A))` for
four-term trigonometric integral operators with pairings `σ₁` and `σ₂`. -/
def trigFourQuadEqs (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  (θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ =
    δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 + δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ +
      δ * θA 0 * θA 1 * θB 2 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2) ∧
  (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ =
    δ * θA 2 * θA 0 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ +
      δ * θA 0 * θA 1 * θB 3 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2) ∧
  (θA 2 * θB 2 * σ₁ + θA 0 * θB 3 * σ₂ =
    δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ +
      δ * θA 3 * θA 0 * θB 2 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2) ∧
  (θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ =
    δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ +
      δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2)

/-- Definitional unfolding lemma for `trigFourQuadEqs`. -/
theorem trigFourQuadEqs_def (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    trigFourQuadEqs δ σ₁ σ₂ θA θB ↔
      (θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ = δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 +
        δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ + δ * θA 0 * θA 1 * θB 2 * σ₁ * σ₂ +
        δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2) ∧
      (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ = δ * θA 2 * θA 0 * θB 3 * σ₁ ^ 2 +
        δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 0 * θA 1 * θB 3 * σ₁ * σ₂ +
        δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2) ∧
      (θA 2 * θB 2 * σ₁ + θA 0 * θB 3 * σ₂ = δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2 +
        δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 2 * σ₁ * σ₂ +
        δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2) ∧
      (θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ = δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 +
        δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ +
        δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2) := Iff.rfl

private theorem fin4_sum_fin2_fun (f : (Fin 2 → Fin 4) → ℝ) :
    (∑ idx : Fin 2 → Fin 4, f idx) =
      ∑ i : Fin 4, ∑ j : Fin 4, f (fun k ↦ if k = 0 then i else j) := by
  let e : (Fin 4 × Fin 4) ≃ (Fin 2 → Fin 4) :=
    { toFun := fun p k ↦ if k = 0 then p.1 else p.2, invFun := fun idx ↦ (idx 0, idx 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun idx ↦ by ext k; fin_cases k <;> rfl }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun p ↦ f (e p)) f fun _ ↦ rfl).symm

private def trigFourQuadPoly (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) (ω t s : ℝ) : ℝ :=
  (θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ - (δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 +
    δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ + δ * θA 0 * θA 1 * θB 2 * σ₁ * σ₂ +
    δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2)) * Real.sin (ω * t) * Real.cos (ω * s) +
  (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ - (δ * θA 2 * θA 0 * θB 3 * σ₁ ^ 2 +
    δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 0 * θA 1 * θB 3 * σ₁ * σ₂ +
    δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2)) * Real.cos (ω * t) * Real.cos (ω * s) +
  (θA 2 * θB 2 * σ₁ + θA 0 * θB 3 * σ₂ - (δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2 +
    δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 2 * σ₁ * σ₂ +
    δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2)) * Real.sin (ω * t) * Real.sin (ω * s) +
  (θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ - (δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 +
    δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ +
    δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2)) * Real.cos (ω * t) * Real.sin (ω * s)

private theorem trigFourQuadPoly_apply (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) (ω t s : ℝ) :
    trigFourQuadPoly δ σ₁ σ₂ θA θB ω t s =
      (θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ - (δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 +
        δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ + δ * θA 0 * θA 1 * θB 2 * σ₁ * σ₂ +
        δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2)) * Real.sin (ω * t) * Real.cos (ω * s) +
      (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ - (δ * θA 2 * θA 0 * θB 3 * σ₁ ^ 2 +
        δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 0 * θA 1 * θB 3 * σ₁ * σ₂ +
        δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2)) * Real.cos (ω * t) * Real.cos (ω * s) +
      (θA 2 * θB 2 * σ₁ + θA 0 * θB 3 * σ₂ - (δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2 +
        δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 2 * σ₁ * σ₂ +
        δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2)) * Real.sin (ω * t) * Real.sin (ω * s) +
      (θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ - (δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 +
        δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ +
        δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2)) * Real.cos (ω * t) * Real.sin (ω * s) := rfl

private theorem trigFour_quad_kernel_diff {α β α₁ β₁ : ℝ}
    (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (t s : ℝ) :
    (∑ k : Fin 4, ∑ m : Fin 4,
      trigLeftFun α β ω θA m t *
        pairingQ volume (Set.Icc α₁ β₁) (trigLeftFun α β ω θB k) (trigRightFun ω m) *
        trigRightFun ω k s) -
    (∑ k : Fin 4, ∑ idx : Fin 2 → Fin 4,
      δ * trigLeftFun α β ω θB k t *
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω k) (trigLeftFun α β ω θA (idx 0)) *
        iterGamma volume (Set.Icc α₁ β₁) (trigLeftFun α β ω θA) (trigRightFun ω) 1 idx *
        trigRightFun ω (idx (Fin.last 1)) s) =
    (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
      trigFourQuadPoly δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ω t s := by
  have hcomm : ∀ k m : Fin 4,
      pairingQ volume (Set.Icc α₁ β₁) (trigLeftFun α β ω θB k) (trigRightFun ω m) =
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω m) (trigLeftFun α β ω θB k) :=
    fun _ _ ↦ pairingQ_comm _ _ _ _
  have hcommA : ∀ i j : Fin 4,
      pairingQ volume (Set.Icc α₁ β₁) (trigLeftFun α β ω θA i) (trigRightFun ω j) =
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω j) (trigLeftFun α β ω θA i) :=
    fun _ _ ↦ pairingQ_comm _ _ _ _
  have h01 : (Fin.last 1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h00 : ((Fin.last 0).castSucc : Fin 2) = (0 : Fin 2) := rfl
  rw [trigFourQuadPoly_apply]
  simp_rw [hcomm, fin4_sum_fin2_fun, iterGamma_succ, iterGamma_zero, one_mul, hcommA]
  simp only [h00, h01, ↓reduceIte, Fin.sum_univ_four,
    pairingQ_trigRight_trigLeft hα₁β₁ hα hβ ω hω, trigLeftFun_def, trigRightFun_def,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  norm_num only [↓reduceIte]
  ring

/-- Sufficiency of `trigFourQuadEqs` for `A ∘L B = δ • (B ∘L (A ∘L A))` when `α₁ ≤ β₁` and
`[α₁, β₁] ⊆ [α, β]` satisfy trigonometric orthogonality. -/
theorem trigFour_quad_rel_of_eqs {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (heqs : trigFourQuadEqs δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) := by
  have hsq : trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA =
      trigFourOp p q α β α₁ β₁ ω θA ^ (1 + 1) := by rw [pow_two]; rfl
  rw [hsq, trigFourOp_def, trigFourOp_def,
    corDiedroRelBothIntOPGenSeptedKernels_sameDomain (p := p) (q := q) measurableSet_Icc
      (trigLeftFun_memLp p α β ω θA) (trigRightFun_memLp q α₁ β₁ ω)
      (trigLeftFun_memLp p α β ω θB) (trigRightFun_memLp q α₁ β₁ ω) δ 1]
  rcases heqs with ⟨h1, h2, h3, h4⟩
  refine Filter.Eventually.of_forall fun p ↦ ?_
  have hdiff := trigFour_quad_kernel_diff hα₁β₁ hα hβ ω hω δ θA θB p.1 p.2
  rw [trigFourQuadPoly_apply, h1, h2, h3, h4] at hdiff
  simp only [sub_self, zero_mul, add_zero, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Equivalence between `A ∘L B = δ • (B ∘L (A ∘L A))` and `trigFourQuadEqs` when `α₁ < β₁`,
`[α₁, β₁] ⊆ [α, β]`, `ω ≠ 0`, and trigonometric orthogonality holds on `[α₁, β₁]`. -/
theorem trigFour_quad_rel_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω_ne : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ↔
      trigFourQuadEqs δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB := by
  refine ⟨fun hrel ↦ ?_, trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB⟩
  have hsq : trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA =
      trigFourOp p q α β α₁ β₁ ω θA ^ (1 + 1) := by rw [pow_two]; rfl
  rw [hsq, trigFourOp_def, trigFourOp_def,
    corDiedroRelBothIntOPGenSeptedKernels_sameDomain (p := p) (q := q) measurableSet_Icc
      (trigLeftFun_memLp p α β ω θA) (trigRightFun_memLp q α₁ β₁ ω)
      (trigLeftFun_memLp p α β ω θB) (trigRightFun_memLp q α₁ β₁ ω) δ 1] at hrel
  have hae_Icc : ∀ᵐ t ∂(volume.restrict (Set.Icc α₁ β₁)),
      ∀ᵐ s ∂(volume.restrict (Set.Icc α₁ β₁)),
      trigFourQuadPoly δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ω t s = 0 := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hrel),
      ae_restrict_mem measurableSet_Icc] with t ht htIcc
    have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc) _
    filter_upwards [ht] with s hs
    have hdiff := trigFour_quad_kernel_diff hα₁β₁.le hα hβ ω hω δ θA θB t s
    rw [hs, sub_self, hind, one_mul] at hdiff
    exact hdiff.symm
  simp_rw [trigFourQuadPoly_apply] at hae_Icc
  obtain ⟨h1, h2, h3, h4⟩ :=
    eq_zero_of_ae_prod_sin_cos_eq_zero_on_Icc hα₁β₁ hα₁β₁ hω_ne hω_ne hae_Icc
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩

/-- When all four coefficients `θ 0, θ 1, θ 2, θ 3` vanish, `trigFourOp` is the zero operator. -/
theorem trigFour_eq_zero_of_all_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] (α β α₁ β₁ ω : ℝ) (θ : Fin 4 → ℝ)
    (hθ : θ 0 = 0 ∧ θ 1 = 0 ∧ θ 2 = 0 ∧ θ 3 = 0) :
    trigFourOp p q α β α₁ β₁ ω θ = 0 := by
  rw [trigFourOp_def]
  refine sepIntOp_eq_zero_of_ae_kernel_eq_zero _ _ (Filter.Eventually.of_forall fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ by
      simp [Fin.sum_univ_four, trigLeftFun_def, hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2])

/-- When `α₁ < β₁`, `[α₁, β₁] ⊆ [α, β]`, `ω ≠ 0`, trigonometric orthogonality holds on `[α₁, β₁]`,
and at least one `θ i` is nonzero, `trigFourOp` is nonzero. -/
theorem trigFour_ne_zero_of_coeff_ne_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {ω : ℝ} (hω_ne : ω ≠ 0) (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θ : Fin 4 → ℝ) (hθ : θ 0 ≠ 0 ∨ θ 1 ≠ 0 ∨ θ 2 ≠ 0 ∨ θ 3 ≠ 0) :
    trigFourOp p q α β α₁ β₁ ω θ ≠ 0 := by
  intro h0
  have hcos_cont : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_cont : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos_mem : MemLp ((Set.Icc α₁ β₁).indicator (fun s ↦ Real.cos (ω * s))) p volume :=
    memLp_indicator_of_continuousOn_Icc hcos_cont.continuousOn p
  have hsin_mem : MemLp ((Set.Icc α₁ β₁).indicator (fun s ↦ Real.sin (ω * s))) p volume :=
    memLp_indicator_of_continuousOn_Icc hsin_cont.continuousOn p
  have eval_at : ∀ (f : ℝ → ℝ) (hf : MemLp ((Set.Icc α₁ β₁).indicator f) p volume),
      (fun t ↦ (θ 0 * pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) f +
          θ 2 * pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) f) * Real.sin (ω * t) +
        (θ 1 * pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) f +
          θ 3 * pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) f) * Real.cos (ω * t))
        =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 := by
    intro f hf
    let x : Lp ℝ p volume := hf.toLp _
    have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc α₁ β₁)] f := by
      filter_upwards [ae_restrict_of_ae hf.coeFn_toLp, ae_restrict_mem measurableSet_Icc]
        with s hs hsIcc
      rw [hs, Set.indicator_of_mem hsIcc]
    have hx0 : ((trigFourOp p q α β α₁ β₁ ω θ x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume] 0 := by
      rw [h0, zero_apply]; exact Lp.coeFn_zero ℝ p volume
    rw [trigFourOp_def] at hx0
    have hq_eq : ∀ i : Fin 4, pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i) x =
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i) f :=
      fun i ↦ pairingQ_congr_ae_right volume (Set.Icc α₁ β₁) _ hx_ae
    filter_upwards [ae_restrict_of_ae (coeFn_sepIntOp_sum (Set.Icc α₁ β₁)
        (trigLeftFun_memLp p α β ω θ) (trigRightFun_memLp q α₁ β₁ ω) x),
      ae_restrict_of_ae hx0, ae_restrict_mem measurableSet_Icc] with t ht hz htIcc
    have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc) _
    have hr0 : trigRightFun ω 0 = fun s ↦ Real.cos (ω * s) :=
      funext fun s ↦ by rw [trigRightFun_def]; norm_num
    have hr1 : trigRightFun ω 1 = fun s ↦ Real.cos (ω * s) :=
      funext fun s ↦ by rw [trigRightFun_def]; norm_num
    have hr2 : trigRightFun ω 2 = fun s ↦ Real.sin (ω * s) :=
      funext fun s ↦ by rw [trigRightFun_def]; norm_num
    have hr3 : trigRightFun ω 3 = fun s ↦ Real.sin (ω * s) :=
      funext fun s ↦ by rw [trigRightFun_def]; norm_num
    rw [hz, Pi.zero_apply] at ht
    simp only [Fin.sum_univ_four, hq_eq, hr0, hr1, hr2, hr3, trigLeftFun_def, hind, one_mul,
      show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl] at ht
    norm_num only [↓reduceIte] at ht
    simp only [Pi.zero_apply]
    linarith
  have hc := eq_zero_of_ae_sin_cos_eq_zero_on_Icc hα₁β₁ hω_ne (eval_at _ hcos_mem)
  have hs := eq_zero_of_ae_sin_cos_eq_zero_on_Icc hα₁β₁ hω_ne (eval_at _ hsin_mem)
  have hsc := pairingQ_trig_sin_cos_eq_zero α₁ β₁ ω hω
  have hcs : pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s))
      (fun s ↦ Real.sin (ω * s)) = 0 := by rw [pairingQ_comm, hsc]
  simp only [pairingQ_trig_cos_sq hα₁β₁.le ω, hsc, mul_zero, add_zero] at hc
  simp only [pairingQ_trig_sin_sq hα₁β₁.le ω, hcs, mul_zero, zero_add] at hs
  have hσ₁ := (trigSigma1_pos hα₁β₁ hω_ne).ne'
  have hσ₂ := (trigSigma2_pos hα₁β₁ ω).ne'
  rcases hθ with h | h | h | h
  · exact h ((mul_eq_zero.mp hc.1).resolve_right hσ₂)
  · exact h ((mul_eq_zero.mp hc.2).resolve_right hσ₂)
  · exact h ((mul_eq_zero.mp hs.1).resolve_right hσ₁)
  · exact h ((mul_eq_zero.mp hs.2).resolve_right hσ₁)

/-- Single-term `cos(ω t) sin(ω s)` reduction of the commutator `(A ∘L B - B ∘L A) x` when the
first three commutator coefficients vanish and the fourth equals `c`. -/
theorem trigFour_commutator_cos_sin_term {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ) (c : ℝ)
    (h1 : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
        θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω = 0)
    (h2 : θB 0 * θA 3 - θA 0 * θB 3 = 0)
    (h4 : θA 3 * θB 2 * trigSigma1 α₁ β₁ ω - θB 3 * θA 2 * trigSigma1 α₁ β₁ ω +
        θA 1 * θB 3 * trigSigma2 α₁ β₁ ω - θB 1 * θA 3 * trigSigma2 α₁ β₁ ω = c)
    (x : Lp ℝ p volume) :
    (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
        trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
        Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ c * ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t) * Real.sin (ω * s) *
          x s ∂volume := by
  have h3 : θA 0 * θB 3 - θB 0 * θA 3 = 0 := by linarith
  filter_upwards [prop2_commutator_eq (q := q) hα₁β₁ hα hβ ω hω θA θB x] with t ht
  rw [ht, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by rw [h1, h2, h3, h4]; ring)

/-- Commutativity `A ∘L B = B ∘L A` for `trigFourOp` when all commutator kernel coefficients
vanish. -/
theorem trigFour_commute_of_eqs {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ)
    (h1 : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
        θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω = 0)
    (h2 : θB 0 * θA 3 - θA 0 * θB 3 = 0)
    (h4 : θA 3 * θB 2 * trigSigma1 α₁ β₁ ω - θB 3 * θA 2 * trigSigma1 α₁ β₁ ω +
        θA 1 * θB 3 * trigSigma2 α₁ β₁ ω - θB 1 * θA 3 * trigSigma2 α₁ β₁ ω = 0) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA := by
  rw [← sub_eq_zero]
  ext x
  filter_upwards [trigFour_commutator_cos_sin_term (q := q) hα₁β₁ hα hβ ω hω θA θB 0 h1 h2 h4 x,
    Lp.coeFn_zero ℝ p volume] with t ht hz
  rw [ht, zero_mul, zero_apply, hz, Pi.zero_apply]

/-- When `θB 0 = 0`, `θB 3 = 0`, `θA 0 = 0`, and either `θB 2 = 0` or
`θB 2 = 2 * σ₂ / σ₁ * θB 1`, the operators `A` and `B` commute iff `θA 3 = 0 ∨ θB 1 = 0`. -/
theorem trigFour_commute_iff_A3_or_B1 {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (θA θB : Fin 4 → ℝ)
    (hB0 : θB 0 = 0) (hB3 : θB 3 = 0) (hA0 : θA 0 = 0)
    (hB2 : θB 2 = 0 ∨ θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA ↔
        θA 3 = 0 ∨ θB 1 = 0 := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  rw [prop2_commute_iff (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB, hB0, hB3, hA0]
  simp only [mul_zero, zero_mul, sub_zero, true_and]
  rcases hB2 with h0 | h2
  · rw [h0]
    exact ⟨fun h ↦ (mul_eq_zero.mp ((mul_eq_zero.mp (show θB 1 * θA 3 * trigSigma2 α₁ β₁ ω = 0 by
      linarith)).resolve_right hσ₂)).symm,
      fun h ↦ h.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  · rw [h2]
    have hlhs : θA 3 * (2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) *
        trigSigma1 α₁ β₁ ω = 2 * (θA 3 * θB 1 * trigSigma2 α₁ β₁ ω) := by field_simp [hσ₁]
    rw [hlhs]
    exact ⟨fun h ↦ mul_eq_zero.mp ((mul_eq_zero.mp (show θA 3 * θB 1 * trigSigma2 α₁ β₁ ω = 0 by
      linarith)).resolve_right hσ₂), fun h ↦ h.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩

/-- Nondegenerate trigonometric parameter package on `[-1, 1]` at frequency `ω = π / 4`:
`-1 < 1`, `π / 4 ≠ 0`, trigonometric orthogonality holds on `[-1, 1]`, both `σ₁` and `σ₂` are
strictly positive, and `σ₁ ≠ σ₂`. -/
theorem trig_pi_div_four_params :
    (-1 : ℝ) < 1 ∧
      Real.pi / 4 ≠ 0 ∧
      ((∃ k : ℤ, (Real.pi / 4) / Real.pi * (1 - -1) = k) ∨
        (∃ k : ℤ, (Real.pi / 4) / Real.pi * (1 + -1) = k)) ∧
      0 < trigSigma1 (-1) 1 (Real.pi / 4) ∧
      0 < trigSigma2 (-1) 1 (Real.pi / 4) ∧
      trigSigma1 (-1) 1 (Real.pi / 4) ≠ trigSigma2 (-1) 1 (Real.pi / 4) := by
  have hαβ : (-1 : ℝ) < 1 := by norm_num
  have hω_ne : Real.pi / 4 ≠ 0 := by positivity
  have hω_orth : (∃ k : ℤ, (Real.pi / 4) / Real.pi * (1 - -1) = k) ∨
      (∃ k : ℤ, (Real.pi / 4) / Real.pi * (1 + -1) = k) := Or.inr ⟨0, by norm_num⟩
  have hσ_ne : trigSigma1 (-1) 1 (Real.pi / 4) ≠ trigSigma2 (-1) 1 (Real.pi / 4) := by
    have harg1 : Real.pi / 4 * (-1 + 1) = 0 := by ring
    have harg2 : Real.pi / 4 * (1 - -1) = Real.pi / 2 := by ring
    have h1 : trigSigma1 (-1) 1 (Real.pi / 4) = 1 - 2 / Real.pi := by
      rw [trigSigma1_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hω_ne h),
        harg1, harg2, Real.cos_zero, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]; ring
    have h2 : trigSigma2 (-1) 1 (Real.pi / 4) = 1 + 2 / Real.pi := by
      rw [trigSigma2_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hω_ne h),
        harg1, harg2, Real.cos_zero, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]; ring
    intro heq; rw [h1, h2] at heq; exact div_ne_zero two_ne_zero Real.pi_ne_zero (by linarith)
  exact ⟨hαβ, hω_ne, hω_orth, trigSigma1_pos hαβ hω_ne, trigSigma2_pos hαβ (Real.pi / 4), hσ_ne⟩

end TrigFourHelpers

/-! ### Case 2B, Family 1: $\theta_{B,1} = \theta_{B,3}$ and $\theta_{B,2} = \theta_{B,4}$ -/

section Case2BFamily1

/-- When `θB 0 = θB 2`, `θB 1 = θB 3`, and `δ * (θB 0 * σ₁ + θB 1 * σ₂) ≠ 0`, setting
`θA 0 = θA 2 = θB 0 / (δ * (θB 0 * σ₁ + θB 1 * σ₂))` and
`θA 1 = θA 3 = θB 1 / (δ * (θB 0 * σ₁ + θB 1 * σ₂))` yields a nonzero operator `A` satisfying
`A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A`. -/
theorem case2B_family1_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω_ne : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB02 : θB 0 = θB 2) (hB13 : θB 1 = θB 3)
    (hden : δ * (θB 0 * trigSigma1 α₁ β₁ ω + θB 1 * trigSigma2 α₁ β₁ ω) ≠ 0)
    (hA0 : θA 0 = θB 0 / (δ * (θB 0 * trigSigma1 α₁ β₁ ω + θB 1 * trigSigma2 α₁ β₁ ω)))
    (hA2 : θA 2 = θA 0)
    (hA1 : θA 1 = θB 1 / (δ * (θB 0 * trigSigma1 α₁ β₁ ω + θB 1 * trigSigma2 α₁ β₁ ω)))
    (hA3 : θA 3 = θA 1) :
    trigFourOp p q α β α₁ β₁ ω θA ≠ 0 ∧
      (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
        δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
          (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
      (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
        trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) := by
  have hB_nz : θB 0 ≠ 0 ∨ θB 1 ≠ 0 := by
    by_contra h; push Not at h; exact hden (by simp [h.1, h.2])
  have hAne : trigFourOp p q α β α₁ β₁ ω θA ≠ 0 := by
    refine trigFour_ne_zero_of_coeff_ne_zero hα₁β₁ hα hβ hω_ne hω θA ?_
    rcases hB_nz with h0ne | h1ne
    · exact Or.inl (by rw [hA0]; exact div_ne_zero h0ne hden)
    · exact Or.inr (Or.inl (by rw [hA1]; exact div_ne_zero h1ne hden))
  have hδ : δ ≠ 0 := left_ne_zero_of_mul hden
  have hS : θB 0 * trigSigma1 α₁ β₁ ω + θB 1 * trigSigma2 α₁ β₁ ω ≠ 0 := right_ne_zero_of_mul hden
  refine ⟨hAne, trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB ⟨?_, ?_, ?_, ?_⟩,
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB ?_ ?_ ?_⟩
  · simp only [hA2, hA3, hA0, hA1, ← hB02]; field_simp [hδ, hS]; ring
  · simp only [hA2, hA3, hA0, hA1, ← hB13]; field_simp [hδ, hS]; ring
  · simp only [hA2, hA3, hA0, hA1, ← hB02, ← hB13]; field_simp [hδ, hS]; ring
  · simp only [hA2, hA3, hA0, hA1, ← hB02, ← hB13]; field_simp [hδ, hS]; ring
  · simp only [hA2, hA0, hA1, ← hB02]; ring
  · simp only [hA3, hA0, hA1, ← hB13]; ring
  · simp only [hA2, hA3, hA0, hA1, ← hB02, ← hB13]; ring

end Case2BFamily1

/-! ### Case 2B, Family 2: $\theta_{B,3} = \frac{2\sigma_2}{\sigma_1}\theta_{B,2}$,
$\theta_{B,4} = 0$ -/

section Case2BFamily2

/-- Eight-branch parameter disjunction for `θB 2 = 2 * σ₂ / σ₁ * θB 1` and `θB 3 = 0` in 0-based
`Fin 4` indexing. -/
def case2BFamily2EightItems (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  (θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0) ∨
  (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0) ∨
  (θA 2 = δ * σ₂ ^ 2 / σ₁ * θA 1 ^ 2 ∧ θA 3 = 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧
    σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 ≠ 0) ∨
  (θA 0 = θB 0 / (θB 1 * δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ θA 1 = 0 ∧ θA 3 = 0 ∧
    δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 1 ≠ 0) ∨
  (θA 0 = -(θB 0 / (θB 1 * δ * σ₂)) ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 0 ∧ θA 3 = 0 ∧
    δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 1 ≠ 0) ∨
  (θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ θA 3 = 0 ∧
    δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 ≠ 0 ∧ θB 1 ≠ 0) ∨
  (θA 0 ≠ 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ θA 3 = 0 ∧
    δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 ≠ 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0) ∨
  (θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧
    δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 = 0 ∧ θB 1 ≠ 0)

/-- Definitional unfolding lemma for `case2BFamily2EightItems`. -/
theorem case2BFamily2EightItems_def (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    case2BFamily2EightItems δ σ₁ σ₂ θA θB ↔
      (θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0) ∨
      (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0) ∨
      (θA 2 = δ * σ₂ ^ 2 / σ₁ * θA 1 ^ 2 ∧ θA 3 = 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧
        σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 ≠ 0) ∨
      (θA 0 = θB 0 / (θB 1 * δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ θA 1 = 0 ∧ θA 3 = 0 ∧
        δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 1 ≠ 0) ∨
      (θA 0 = -(θB 0 / (θB 1 * δ * σ₂)) ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 0 ∧ θA 3 = 0 ∧
        δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 1 ≠ 0) ∨
      (θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ θA 3 = 0 ∧
        δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 ≠ 0 ∧ θB 1 ≠ 0) ∨
      (θA 0 ≠ 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ θA 3 = 0 ∧
        δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 ≠ 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0) ∨
      (θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧
        δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 0 = 0 ∧ θB 1 ≠ 0) :=
  Iff.rfl

/-- Ninth solution branch for `θB 2 = 2 * σ₂ / σ₁ * θB 1` and `θB 3 = 0` when `θA 3`, `θB 0`, and
`θB 1` are all allowed to be nonzero. -/
def case2BFamily2Branch9 (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  θA 0 = -(θA 3 * θB 0 ^ 2 * σ₁) / (θB 1 ^ 2 * σ₂) ∧
  θA 1 = (θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1) ∧
  θA 2 = -(θA 3 * θB 0 * δ * σ₁ - θB 1) / (σ₁ * δ * θB 1) ∧
  δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 1 ≠ 0

/-- Definitional unfolding lemma for `case2BFamily2Branch9`. -/
theorem case2BFamily2Branch9_def (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    case2BFamily2Branch9 δ σ₁ σ₂ θA θB ↔
      θA 0 = -(θA 3 * θB 0 ^ 2 * σ₁) / (θB 1 ^ 2 * σ₂) ∧
      θA 1 = (θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1) ∧
      θA 2 = -(θA 3 * θB 0 * δ * σ₁ - θB 1) / (σ₁ * δ * θB 1) ∧
      δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θB 1 ≠ 0 :=
  Iff.rfl

/-- Vanishing of all `θA i` implies `A = 0` and `A ∘L B = δ • (B ∘L (A ∘L A))`. -/
theorem case2B_family2_item1_eq_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ ω δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hA : θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0) :
    trigFourOp p q α β α₁ β₁ ω θA = 0 ∧
      trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
        δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
          (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) := by
  have h0 := trigFour_eq_zero_of_all_zero (p := p) (q := q) α β α₁ β₁ ω θA hA
  exact ⟨h0, by simp [h0]⟩

/-- Vanishing of all `θB i` implies `B = 0` and `A ∘L B = δ • (B ∘L (A ∘L A))`. -/
theorem case2B_family2_item2_eq_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ ω δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB : θB 0 = 0 ∧ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0) :
    trigFourOp p q α β α₁ β₁ ω θB = 0 ∧
      trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
        δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
          (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) := by
  have h0 := trigFour_eq_zero_of_all_zero (p := p) (q := q) α β α₁ β₁ ω θB hB
  exact ⟨h0, by simp [h0]⟩

/-- When `θA 2 = δ * σ₂ ^ 2 / σ₁ * θA 1 ^ 2`, `θA 3 = 0`, and `θB 1 = θB 2 = θB 3 = 0` with
`σ₁ ≠ 0`, the operators satisfy `A ∘L B = δ • (B ∘L (A ∘L A))`. -/
theorem case2B_family2_item3_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hA2 : θA 2 = δ * trigSigma2 α₁ β₁ ω ^ 2 / trigSigma1 α₁ β₁ ω * θA 1 ^ 2)
    (hA3 : θA 3 = 0) (hB1 : θB 1 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) :=
  trigFour_quad_rel_of_eqs hα₁β₁ hα hβ ω hω δ θA θB
    ⟨by rw [hA2, hA3, hB1, hB2]; field_simp [hσ₁]; ring, by rw [hA3, hB1, hB3]; ring,
     by rw [hA3, hB2, hB3]; ring, by rw [hA3, hB1, hB2, hB3]; ring⟩

/-- When `θB 2 = 2 * σ₂ / σ₁ * θB 1`, `θB 3 = 0`, `θA 0 = θB 0 / (θB 1 * δ * σ₂)`,
`θA 2 = 1 / (δ * σ₁)`, and `θA 1 = θA 3 = 0`, both `A ∘L B = δ • (B ∘L (A ∘L A))` and
`A ∘L B = B ∘L A` hold. -/
theorem case2B_family2_item4_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB2 : θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = θB 0 / (θB 1 * δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA1 : θA 1 = 0) (hA3 : θA 3 = 0)
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) (hB1 : θB 1 ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      ⟨by rw [hB2, hA0, hA2, hA1, hA3]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring,
       by rw [hB3, hA1, hA3]; ring,
       by rw [hB2, hB3, hA2, hA3]; field_simp [hδ, hσ₁]; ring,
       by rw [hB3, hA1, hA3]; ring⟩,
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB2, hA0, hA2, hA1]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring)
      (by rw [hB3, hA3]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 2 = 2 * σ₂ / σ₁ * θB 1`, `θB 3 = 0`, `θA 0 = -(θB 0 / (θB 1 * δ * σ₂))`,
`θA 1 = 1 / (δ * σ₂)`, and `θA 2 = θA 3 = 0`, both `A ∘L B = δ • (B ∘L (A ∘L A))` and
`A ∘L B = B ∘L A` hold. -/
theorem case2B_family2_item5_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB2 : θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = -(θB 0 / (θB 1 * δ * trigSigma2 α₁ β₁ ω)))
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω)) (hA2 : θA 2 = 0) (hA3 : θA 3 = 0)
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) (hB1 : θB 1 ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      ⟨by rw [hB2, hA0, hA1, hA2, hA3]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring,
       by rw [hB3, hA1, hA2, hA3]; field_simp [hδ, hσ₂]; ring,
       by rw [hB3, hA2, hA3]; ring, by rw [hB3, hA2, hA3]; ring⟩,
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB2, hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring)
      (by rw [hB3, hA3]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 3 = 0`, `θA 0 = 0`, `θA 1 = 1 / (δ * σ₂)`, `θA 2 = 1 / (δ * σ₁)`, and `θA 3 = 0`,
both `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold. -/
theorem case2B_family2_item6_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0)
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      ⟨by rw [hA0, hA1, hA2, hA3]; field_simp [hδ, hσ₁, hσ₂]; ring,
       by rw [hB3, hA0, hA1, hA3]; field_simp [hδ, hσ₂]; ring,
       by rw [hB3, hA0, hA2, hA3]; field_simp [hδ, hσ₁]; ring, by rw [hB3, hA3]; ring⟩,
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂]; ring)
      (by rw [hB3, hA3]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 1 = θB 2 = θB 3 = 0`, `θA 1 = 1 / (δ * σ₂)`, `θA 2 = 1 / (δ * σ₁)`, and `θA 3 = 0`,
both `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold for arbitrary `θA 0`. -/
theorem case2B_family2_item7_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB1 : θB 1 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0)
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      ⟨by rw [hB1, hB2, hA1, hA2, hA3]; field_simp [hδ, hσ₁, hσ₂]; ring,
       by rw [hB1, hB3, hA3]; ring, by rw [hB2, hB3, hA3]; ring,
       by rw [hB1, hB2, hB3, hA3]; ring⟩,
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB1, hB2, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂]; ring)
      (by rw [hB3, hA3]; ring) (by rw [hB1, hB2, hB3, hA3]; ring)⟩

/-- When `θB 0 = 0`, `θB 2 = 2 * σ₂ / σ₁ * θB 1`, `θB 3 = 0`, `θA 0 = 0`,
`θA 1 = 1 / (δ * σ₂)`, and `θA 2 = 1 / (δ * σ₁)`, we have `A ∘L B = δ • (B ∘L (A ∘L A))`, the
exact commutator formula with coefficient `θA 3 * σ₂ * θB 1`, and
`A ∘L B = B ∘L A ↔ θA 3 = 0 ∨ θB 1 = 0`. -/
theorem case2B_family2_item8_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0)
    (hB2 : θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (∀ x : Lp ℝ p volume,
      (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
          trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
          Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ θA 3 * trigSigma2 α₁ β₁ ω * θB 1 * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t) * Real.sin (ω * s) *
            x s ∂volume) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA ↔
        θA 3 = 0 ∨ θB 1 = 0) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      ⟨by rw [hB0, hA0]; ring, by rw [hB0, hB3, hA0, hA1]; field_simp [hδ, hσ₂]; ring,
       by rw [hB0, hB3, hA0, hA2]; field_simp [hδ, hσ₁]; ring,
       by rw [hB2, hB3, hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂]; ring⟩,
    fun x ↦ trigFour_commutator_cos_sin_term (q := q) hα₁β₁ hα hβ ω hω θA θB
      (θA 3 * trigSigma2 α₁ β₁ ω * θB 1) (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring)
      (by rw [hB2, hB3]; field_simp [hσ₁]; ring) x,
    trigFour_commute_iff_A3_or_B1 (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB hB0 hB3 hA0 (Or.inr hB2)⟩

/-- Sufficiency of `case2BFamily2EightItems` or `case2BFamily2Branch9` for
`A ∘L B = δ • (B ∘L (A ∘L A))` when `θB 2 = 2 * σ₂ / σ₁ * θB 1` and `θB 3 = 0`. -/
theorem case2B_family2_items_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB2 : θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) (hB3 : θB 3 = 0)
    (hsol : case2BFamily2EightItems δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ∨
      case2BFamily2Branch9 δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) := by
  rcases hsol with (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8) | ⟨hA0, hA1, hA2, hδ, hσ₁, hσ₂, hB1⟩
  · exact (case2B_family2_item1_eq_zero α β α₁ β₁ ω δ θA θB h1).2
  · exact (case2B_family2_item2_eq_zero α β α₁ β₁ ω δ θA θB h2).2
  · exact case2B_family2_item3_rel hα₁β₁.le hα hβ ω hω δ θA θB h3.1 h3.2.1 h3.2.2.1
      h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2.1
  · exact (case2B_family2_item4_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB hB2 hB3 h4.1 h4.2.1
      h4.2.2.1 h4.2.2.2.1 h4.2.2.2.2.1 h4.2.2.2.2.2.1 h4.2.2.2.2.2.2.1 h4.2.2.2.2.2.2.2).1
  · exact (case2B_family2_item5_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB hB2 hB3 h5.1 h5.2.1
      h5.2.2.1 h5.2.2.2.1 h5.2.2.2.2.1 h5.2.2.2.2.2.1 h5.2.2.2.2.2.2.1 h5.2.2.2.2.2.2.2).1
  · exact (case2B_family2_item6_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB hB3 h6.1 h6.2.1
      h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2.1 h6.2.2.2.2.2.2.1).1
  · exact (case2B_family2_item7_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB h7.2.2.2.2.2.2.2.2.1
      h7.2.2.2.2.2.2.2.2.2.1 h7.2.2.2.2.2.2.2.2.2.2 h7.2.1 h7.2.2.1 h7.2.2.2.1
      h7.2.2.2.2.1 h7.2.2.2.2.2.1 h7.2.2.2.2.2.2.1).1
  · exact (case2B_family2_item8_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB h8.2.2.2.2.2.2.1 hB2 hB3
      h8.1 h8.2.1 h8.2.2.1 h8.2.2.2.1 h8.2.2.2.2.1 h8.2.2.2.2.2.1).1
  · exact trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      ⟨by rw [hB2, hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring,
       by rw [hB3, hA0, hA1]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring,
       by rw [hB2, hB3, hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring,
       by rw [hB2, hB3, hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring⟩

private theorem case2B_family2_algebra {δ σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (θA θB : Fin 4 → ℝ) (hB2 : θB 2 = 2 * σ₂ / σ₁ * θB 1) (hB3 : θB 3 = 0)
    (heqs : trigFourQuadEqs δ σ₁ σ₂ θA θB) :
    case2BFamily2EightItems δ σ₁ σ₂ θA θB ∨ case2BFamily2Branch9 δ σ₁ σ₂ θA θB := by
  rcases heqs with ⟨e1, e2, e3, e4⟩
  rw [hB2] at e1 e3 e4
  rw [hB3] at e2 e3 e4
  by_cases hB1 : θB 1 = 0
  · simp only [hB1, mul_zero, zero_mul, add_zero, zero_add] at e1 e2 e3 e4 hB2
    by_cases hB0 : θB 0 = 0
    · exact Or.inl (Or.inr (Or.inl ⟨hB0, hB1, hB2, hB3⟩))
    · have hA3 : θA 3 = 0 :=
        (mul_eq_zero.mp (show θA 3 * (θB 0 * σ₁) = 0 by linarith)).resolve_right
          (mul_ne_zero hB0 hσ₁)
      rw [hA3] at e1
      have hA2 : θA 2 = δ * σ₂ ^ 2 / σ₁ * θA 1 ^ 2 := by
        have h' : θA 2 * σ₁ - δ * θA 1 ^ 2 * σ₂ ^ 2 = 0 :=
          (mul_eq_zero.mp (show (θA 2 * σ₁ - δ * θA 1 ^ 2 * σ₂ ^ 2) * θB 0 = 0 by
            linarith)).resolve_right hB0
        field_simp [hσ₁]; linarith
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hA2, hA3, hB1, hB2, hB3, hσ₁, hσ₂, hB0⟩)))
  · have h4 : θA 3 * (2 - (δ * θA 2 * σ₁ + δ * θA 1 * σ₂)) = 0 := by
      have hm : θA 3 * (2 * σ₂ / σ₁ * θB 1) * σ₁ = 2 * θA 3 * θB 1 * σ₂ := by field_simp [hσ₁]
      exact (mul_eq_zero.mp (show θA 3 * (2 - (δ * θA 2 * σ₁ + δ * θA 1 * σ₂)) *
        (θB 1 * σ₂) = 0 by linarith)).resolve_right (mul_ne_zero hB1 hσ₂)
    have h3 : 2 * θA 2 * θB 1 * σ₂ =
        2 * δ * θA 2 ^ 2 * θB 1 * σ₁ * σ₂ + δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ +
          2 * δ * θA 3 * θA 0 * θB 1 * σ₂ ^ 2 + δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2 := by
      have m1 : θA 2 * (2 * σ₂ / σ₁ * θB 1) * σ₁ = 2 * θA 2 * θB 1 * σ₂ := by field_simp [hσ₁]
      have m2 : δ * θA 2 ^ 2 * (2 * σ₂ / σ₁ * θB 1) * σ₁ ^ 2 =
          2 * δ * θA 2 ^ 2 * θB 1 * σ₁ * σ₂ := by field_simp [hσ₁]
      have m3 : δ * θA 3 * θA 0 * (2 * σ₂ / σ₁ * θB 1) * σ₁ * σ₂ =
          2 * δ * θA 3 * θA 0 * θB 1 * σ₂ ^ 2 := by field_simp [hσ₁]
      linarith
    have h1 : θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ =
        2 * δ * θA 2 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ +
          2 * δ * θA 0 * θA 1 * θB 1 * σ₂ ^ 2 + δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2 := by
      have m1 : δ * θA 2 * θA 0 * (2 * σ₂ / σ₁ * θB 1) * σ₁ ^ 2 =
          2 * δ * θA 2 * θA 0 * θB 1 * σ₁ * σ₂ := by field_simp [hσ₁]
      have m2 : δ * θA 0 * θA 1 * (2 * σ₂ / σ₁ * θB 1) * σ₁ * σ₂ =
          2 * δ * θA 0 * θA 1 * θB 1 * σ₂ ^ 2 := by field_simp [hσ₁]
      linarith
    rcases mul_eq_zero.mp h4 with hA3 | hsum2'
    · simp only [hA3, zero_mul, mul_zero, add_zero, zero_add] at h1 e2 h3
      have hA1_eq : θA 1 * (1 - δ * θA 1 * σ₂) = 0 :=
        (mul_eq_zero.mp (show θA 1 * (1 - δ * θA 1 * σ₂) * (θB 1 * σ₂) = 0 by
          linarith)).resolve_right (mul_ne_zero hB1 hσ₂)
      have hA2_eq : θA 2 * (1 - δ * θA 2 * σ₁) = 0 :=
        (mul_eq_zero.mp (show θA 2 * (1 - δ * θA 2 * σ₁) * (2 * θB 1 * σ₂) = 0 by
          linarith)).resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero hB1) hσ₂)
      rcases mul_eq_zero.mp hA1_eq with hA1 | hA1v <;> rcases mul_eq_zero.mp hA2_eq with hA2 | hA2v
      · rw [hA1, hA2] at h1
        have hA0 : θA 0 = 0 :=
          (mul_eq_zero.mp (show θA 0 * (θB 1 * σ₂) = 0 by linarith)).resolve_right
            (mul_ne_zero hB1 hσ₂)
        exact Or.inl (Or.inl ⟨hA0, hA1, hA2, hA3⟩)
      · have hδ : δ ≠ 0 := by rintro rfl; linarith
        have hA2_val : θA 2 = 1 / (δ * σ₁) := by field_simp [hδ, hσ₁]; linarith
        rw [hA1, hA2_val] at h1
        have hA0_val : θA 0 = θB 0 / (θB 1 * δ * σ₂) := by
          have ha : 1 / (δ * σ₁) * θB 0 * σ₁ = θB 0 / δ := by field_simp [hδ, hσ₁]
          have hb : 2 * δ * (1 / (δ * σ₁)) * θA 0 * θB 1 * σ₁ * σ₂ =
              2 * θA 0 * θB 1 * σ₂ := by field_simp [hδ, hσ₁]
          have h1' : θA 0 * θB 1 * σ₂ = θB 0 / δ := by linarith
          field_simp [hδ, hσ₂, hB1] at h1' ⊢; linarith
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hA0_val, hA2_val, hA1, hA3, hδ, hσ₁, hσ₂, hB1⟩))))
      · have hδ : δ ≠ 0 := by rintro rfl; linarith
        have hA1_val : θA 1 = 1 / (δ * σ₂) := by field_simp [hδ, hσ₂]; linarith
        rw [hA2, hA1_val] at h1
        have hA0_val : θA 0 = -(θB 0 / (θB 1 * δ * σ₂)) := by
          have ha : 2 * δ * θA 0 * (1 / (δ * σ₂)) * θB 1 * σ₂ ^ 2 =
              2 * θA 0 * θB 1 * σ₂ := by field_simp [hδ, hσ₂]
          have hb : δ * (1 / (δ * σ₂)) ^ 2 * θB 0 * σ₂ ^ 2 = θB 0 / δ := by field_simp [hδ, hσ₂]
          have h1' : θA 0 * θB 1 * σ₂ = -(θB 0 / δ) := by linarith
          field_simp [hδ, hσ₂, hB1] at h1' ⊢; linarith
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hA0_val, hA1_val, hA2, hA3, hδ, hσ₁, hσ₂, hB1⟩)))))
      · have hδ : δ ≠ 0 := by rintro rfl; linarith
        have hA1_val : θA 1 = 1 / (δ * σ₂) := by field_simp [hδ, hσ₂]; linarith
        have hA2_val : θA 2 = 1 / (δ * σ₁) := by field_simp [hδ, hσ₁]; linarith
        rw [hA1_val, hA2_val] at h1
        have hA0 : θA 0 = 0 := by
          have ha : 1 / (δ * σ₁) * θB 0 * σ₁ = θB 0 / δ := by field_simp [hδ, hσ₁]
          have hb : 2 * δ * (1 / (δ * σ₁)) * θA 0 * θB 1 * σ₁ * σ₂ =
              2 * θA 0 * θB 1 * σ₂ := by field_simp [hδ, hσ₁]
          have hc : 2 * δ * θA 0 * (1 / (δ * σ₂)) * θB 1 * σ₂ ^ 2 =
              2 * θA 0 * θB 1 * σ₂ := by field_simp [hδ, hσ₂]
          have hd : δ * (1 / (δ * σ₂)) ^ 2 * θB 0 * σ₂ ^ 2 = θB 0 / δ := by field_simp [hδ, hσ₂]
          exact (mul_eq_zero.mp (show θA 0 * (3 * θB 1 * σ₂) = 0 by linarith)).resolve_right
            (mul_ne_zero (mul_ne_zero (by norm_num) hB1) hσ₂)
        by_cases hB0 : θB 0 = 0
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hA0, hA1_val, hA2_val, hδ, hσ₁, hσ₂, hB0, hB1⟩)))))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hA0, hA1_val, hA2_val, hA3, hδ, hσ₁, hσ₂, hB0, hB1⟩))))))
    · have hsum2 : δ * θA 2 * σ₁ + δ * θA 1 * σ₂ = 2 := by linarith
      have hδ : δ ≠ 0 := by rintro rfl; linarith
      have he2' : θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ =
          δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2 := by linarith
      have hA3_0 : θA 2 * θB 1 - δ * θA 2 ^ 2 * θB 1 * σ₁ - δ * θA 3 * θA 0 * θB 1 * σ₂ =
          θA 3 * θB 0 := by
        have h3' : (2 * θA 2 * θB 1 - 2 * δ * θA 2 ^ 2 * θB 1 * σ₁ -
            2 * δ * θA 3 * θA 0 * θB 1 * σ₂ - 2 * θA 3 * θB 0) * σ₂ = 0 := by
          have : θA 3 * θB 0 * (δ * θA 2 * σ₁ + δ * θA 1 * σ₂) * σ₂ = 2 * θA 3 * θB 0 * σ₂ := by
            rw [hsum2]; ring
          linarith
        linarith [(mul_eq_zero.mp h3').resolve_right hσ₂]
      have hlin : (δ * θA 1 * σ₂ - 1) * θB 1 = θA 3 * θB 0 * δ * σ₁ := by
        set x := δ * θA 1 * σ₂
        set y := δ * θA 2 * σ₁
        have hsub : 2 * θA 3 * θB 0 * δ * σ₁ + (x - x ^ 2 - y + y ^ 2) * θB 1 = 0 := by
          have hs : (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ -
                (δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2)) * δ -
              (θA 2 * θB 1 - δ * θA 2 ^ 2 * θB 1 * σ₁ -
                δ * θA 3 * θA 0 * θB 1 * σ₂ - θA 3 * θB 0) * (δ * σ₁) = 0 := by
            rw [he2', hA3_0, sub_self, sub_self, zero_mul, zero_mul, sub_zero]
          have hid : (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ -
                (δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2)) * δ -
              (θA 2 * θB 1 - δ * θA 2 ^ 2 * θB 1 * σ₁ -
                δ * θA 3 * θA 0 * θB 1 * σ₂ - θA 3 * θB 0) * (δ * σ₁) =
              2 * θA 3 * θB 0 * δ * σ₁ + (x - x ^ 2 - y + y ^ 2) * θB 1 := by
            dsimp only [x, y]; ring
          linarith
        have hy : y = 2 - x := by linarith
        rw [hy] at hsub
        have : 2 * θA 3 * θB 0 * δ * σ₁ - 2 * (x - 1) * θB 1 = 0 := by linarith
        dsimp only [x] at this; linarith
      have hA1_val : θA 1 = (θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1) := by
        field_simp [hδ, hσ₂, hB1]; linarith
      have hA2_val : θA 2 = -(θA 3 * θB 0 * δ * σ₁ - θB 1) / (σ₁ * δ * θB 1) := by
        have : (δ * θA 2 * σ₁ + δ * θA 1 * σ₂) * θB 1 = 2 * θB 1 := by rw [hsum2]
        field_simp [hδ, hσ₁, hB1]; linarith
      have hA0_eq : (θA 0 * (θB 1 ^ 2 * σ₂) + θA 3 * θB 0 ^ 2 * σ₁) *
          (3 * θB 1 + θA 3 * θB 0 * δ * σ₁) = 0 := by
        have h1_simp : θA 0 * σ₂ * (3 * θB 1 + δ * θA 3 * θB 0 * σ₁) =
            θA 2 * θB 0 * σ₁ - δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2 := by
          have : 2 * δ * θA 2 * θA 0 * θB 1 * σ₁ * σ₂ + 2 * δ * θA 0 * θA 1 * θB 1 * σ₂ ^ 2 =
              4 * θA 0 * θB 1 * σ₂ := by
            calc _ = 2 * θA 0 * θB 1 * σ₂ * (δ * θA 2 * σ₁ + δ * θA 1 * σ₂) := by ring
              _ = 4 * θA 0 * θB 1 * σ₂ := by rw [hsum2]; ring
          linarith
        have hrhs : θA 2 * θB 0 * σ₁ - δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2 =
            -(θA 3 * θB 0 ^ 2 * σ₁) * (3 * θB 1 + θA 3 * θB 0 * δ * σ₁) / (θB 1 ^ 2) := by
          rw [hA1_val, hA2_val]; field_simp [hδ, hσ₁, hσ₂, hB1]; ring
        rw [hrhs] at h1_simp
        have hmul := congrArg (· * θB 1 ^ 2) h1_simp
        field_simp [hB1] at hmul; linarith
      have he2_simp : θA 3 * (θA 0 * (θB 1 ^ 2 * σ₂) + θA 3 * θB 0 ^ 2 * σ₁) = 0 := by
        rw [hA1_val] at he2'
        have hmul : (θA 3 * θB 0 * σ₁ +
            (θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1) * θB 1 * σ₂ -
            (δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ +
              δ * ((θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1)) ^ 2 * θB 1 * σ₂ ^ 2)) *
            (δ * θB 1) = 0 := by rw [he2', sub_self, zero_mul]
        have heq : (θA 3 * θB 0 * σ₁ +
            (θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1) * θB 1 * σ₂ -
            (δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ +
              δ * ((θA 3 * θB 0 * δ * σ₁ + θB 1) / (σ₂ * δ * θB 1)) ^ 2 * θB 1 * σ₂ ^ 2)) *
            (δ * θB 1) =
            -(δ ^ 2 * σ₁) * (θA 3 * (θA 0 * (θB 1 ^ 2 * σ₂) + θA 3 * θB 0 ^ 2 * σ₁)) := by
          field_simp [hδ, hσ₂, hB1]; ring
        rw [heq] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left
          (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hδ) hσ₁))
      have hA0_val : θA 0 = -(θA 3 * θB 0 ^ 2 * σ₁) / (θB 1 ^ 2 * σ₂) := by
        rcases mul_eq_zero.mp hA0_eq with hcore | h3b
        · field_simp [hB1, hσ₂]; linarith
        · rcases mul_eq_zero.mp he2_simp with hA30 | hcore
          · rw [hA30] at h3b; exact False.elim (hB1 (by linarith))
          · field_simp [hB1, hσ₂]; linarith
      exact Or.inr ⟨hA0_val, hA1_val, hA2_val, hδ, hσ₁, hσ₂, hB1⟩

/-- Full equivalence when `θB 2 = 2 * σ₂ / σ₁ * θB 1` and `θB 3 = 0`: the relation
`A ∘L B = δ • (B ∘L (A ∘L A))` holds iff either `case2BFamily2EightItems` or
`case2BFamily2Branch9` holds. -/
theorem case2B_family2_iff_repaired {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω_ne : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB2 : θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) (hB3 : θB 3 = 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ↔
      (case2BFamily2EightItems δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ∨
        case2BFamily2Branch9 δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB) :=
  ⟨fun hrel ↦ case2B_family2_algebra (trigSigma1_pos hα₁β₁ hω_ne).ne' (trigSigma2_pos hα₁β₁ ω).ne'
      θA θB hB2 hB3 ((trigFour_quad_rel_iff (q := q) hα₁β₁ hα hβ hω_ne hω δ θA θB).mp hrel),
    case2B_family2_items_rel hα₁β₁ hα hβ ω hω δ θA θB hB2 hB3⟩

/-- Under the boundary condition `θA 3 = 0 ∨ θB 0 = 0 ∨ θB 1 = 0`, the relation
`A ∘L B = δ • (B ∘L (A ∘L A))` for `θB 2 = 2 * σ₂ / σ₁ * θB 1` and `θB 3 = 0` reduces to
`case2BFamily2EightItems`. -/
theorem case2B_family2_iff_eight_of_boundary {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω_ne : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ)
    (hB2 : θB 2 = 2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω * θB 1) (hB3 : θB 3 = 0)
    (hbd : θA 3 = 0 ∨ θB 0 = 0 ∨ θB 1 = 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ↔
      case2BFamily2EightItems δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB := by
  rw [case2B_family2_iff_repaired (q := q) hα₁β₁ hα hβ hω_ne hω δ θA θB hB2 hB3]
  refine ⟨fun h ↦ h.elim id fun ⟨hA0, hA1, hA2, hδ, hσ₁, hσ₂, hB1⟩ ↦ ?_, Or.inl⟩
  rcases hbd with hA3 | hB0 | hB10
  · rw [hA3] at hA0 hA1 hA2
    have hA0' : θA 0 = 0 := by simpa using hA0
    have hA1' : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω) := by rw [hA1]; field_simp [hδ, hσ₂, hB1]; ring
    have hA2' : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω) := by rw [hA2]; field_simp [hδ, hσ₁, hB1]; ring
    by_cases hB0 : θB 0 = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hA0', hA1', hA2', hδ, hσ₁, hσ₂, hB0, hB1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hA0', hA1', hA2', hA3, hδ, hσ₁, hσ₂, hB0, hB1⟩)))))
  · rw [hB0] at hA0 hA1 hA2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simpa using hA0, by rw [hA1]; field_simp [hδ, hσ₂, hB1]; ring,
        by rw [hA2]; field_simp [hδ, hσ₁, hB1]; ring, hδ, hσ₁, hσ₂, hB0, hB1⟩))))))
  · exact False.elim (hB1 hB10)

/-- Genuine-carrier counterexample on `Lp ℝ 2 volume` showing that nonzero operators `A, B`
satisfying `θB 2 = 2 * σ₂ / σ₁ * θB 1`, `θB 3 = 0`, all standing interval/frequency hypotheses,
and `A ∘L B = δ • (B ∘L (A ∘L A))` need not satisfy `case2BFamily2EightItems`. -/
theorem case2B_family2_counterexample_eightItems :
    ∃ (α β ω δ : ℝ) (θA θB : Fin 4 → ℝ),
      α < β ∧ ω ≠ 0 ∧ δ ≠ 0 ∧
      ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
      trigSigma1 α β ω ≠ 0 ∧ trigSigma2 α β ω ≠ 0 ∧
      θB 2 = 2 * trigSigma2 α β ω / trigSigma1 α β ω * θB 1 ∧ θB 3 = 0 ∧
      trigFourOp 2 2 α β α β ω θA ≠ 0 ∧ trigFourOp 2 2 α β α β ω θB ≠ 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB =
        δ • (trigFourOp 2 2 α β α β ω θB ∘L
          (trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θA)) ∧
      ¬ case2BFamily2EightItems δ (trigSigma1 α β ω) (trigSigma2 α β ω) θA θB := by
  obtain ⟨hαβ, hω_ne, hω_orth, hσ₁_pos, hσ₂_pos, _⟩ := trig_pi_div_four_params
  let σ₁ := trigSigma1 (-1) 1 (Real.pi / 4)
  let σ₂ := trigSigma2 (-1) 1 (Real.pi / 4)
  let θB : Fin 4 → ℝ := ![1, 1, 2 * σ₂ / σ₁, 0]
  let θA : Fin 4 → ℝ := ![-(σ₁ / σ₂), (σ₁ + 1) / σ₂, -(σ₁ - 1) / σ₁, 1]
  refine ⟨-1, 1, Real.pi / 4, 1, θA, θB, hαβ, hω_ne, one_ne_zero, hω_orth,
    hσ₁_pos.ne', hσ₂_pos.ne', by change 2 * σ₂ / σ₁ = 2 * σ₂ / σ₁ * 1; ring, rfl,
    trigFour_ne_zero_of_coeff_ne_zero hαβ le_rfl le_rfl hω_ne hω_orth θA
      (Or.inr (Or.inr (Or.inr one_ne_zero))),
    trigFour_ne_zero_of_coeff_ne_zero hαβ le_rfl le_rfl hω_ne hω_orth θB (Or.inl one_ne_zero),
    ?_, ?_⟩
  · refine case2B_family2_items_rel (p := 2) (q := 2) hαβ le_rfl le_rfl (Real.pi / 4) hω_orth 1
      θA θB (by change 2 * σ₂ / σ₁ = 2 * σ₂ / σ₁ * 1; ring) rfl (Or.inr ?_)
    exact ⟨by change -(σ₁ / σ₂) = -(1 * 1 ^ 2 * σ₁) / (1 ^ 2 * σ₂); ring,
      by change (σ₁ + 1) / σ₂ = (1 * 1 * 1 * σ₁ + 1) / (σ₂ * 1 * 1); ring,
      by change -(σ₁ - 1) / σ₁ = -(1 * 1 * 1 * σ₁ - 1) / (σ₁ * 1 * 1); ring,
      one_ne_zero, hσ₁_pos.ne', hσ₂_pos.ne', one_ne_zero⟩
  · rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8)
    exacts [one_ne_zero h1.2.2.2, one_ne_zero h2.1, one_ne_zero h3.2.1, one_ne_zero h4.2.2.2.1,
      one_ne_zero h5.2.2.2.1, one_ne_zero h6.2.2.2.1, one_ne_zero h7.2.2.2.1,
      one_ne_zero h8.2.2.2.2.2.2.1]

end Case2BFamily2

end Papers.arxiv_2305_04144

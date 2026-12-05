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

/-!
# Three-Index Separable Criteria and Lexicographic Reduction (Theorem 1 and Remark 1)

This module formalizes Theorem 1 (`\label{thmBothIntOPSupGenSeptedKernels}`) and Remark 1
(lexicographic order on $\mathbb{N}^3$ and the equivalence between 1-index and 3-index separable
integral operators) from Section 3 (`\label{SecRepreBothLI}`) of Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».thmBothIntOPSupGenSeptedKernels_aeval`,
  `Papers.«arxiv-2305.04144».thmBothIntOPSupGenSeptedKernels`: 3-index separable operator
  covariance criteria `A ∘L B = B ∘L Polynomial.aeval A F` on measurable domains `G_A, G_B`.
* `Papers.«arxiv-2305.04144».tripleLexLE`, `Papers.«arxiv-2305.04144».tripleLexLT`,
  `Papers.«arxiv-2305.04144».tripleLexLinearOrder`, `Papers.«arxiv-2305.04144».TripleLex`:
  lexicographic total order on `ℕ × ℕ × ℕ`.
* `Papers.«arxiv-2305.04144».tripleLexIndex`,
  `Papers.«arxiv-2305.04144».finTripleLexEquiv`: 1-based lexicographic indexing bijection and
  finite product equivalence `Fin l₁ × Fin l₂ × Fin l₃ ≃ Fin (l₁ * l₂ * l₃)`.
* `Papers.«arxiv-2305.04144».sepIntOp_eq_sepIntOp3`,
  `Papers.«arxiv-2305.04144».sepIntOp3_eq_sepIntOp`,
  `Papers.«arxiv-2305.04144».sepIntOp3_fin_eq_sepIntOp`: equivalence between 1-index and
  3-index separable operator representations.

## Source correspondence

* Section 3 (`\label{thmBothIntOPSupGenSeptedKernels}`): `thmBothIntOPSupGenSeptedKernels_aeval`,
  `thmBothIntOPSupGenSeptedKernels`.
* Section 3 (Remark 1 after Theorem 1): `tripleLexLE`, `tripleLexLinearOrder`, `tripleLexIndex`,
  `finTripleLexEquiv`, `sepIntOp_eq_sepIntOp3`, `sepIntOp3_eq_sepIntOp`,
  `sepIntOp3_fin_eq_sepIntOp`.

## Formalization notes

Theorem 1 is generalized to omit unnecessary nonzero assumptions on $A, B$.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

/-! ### Theorem 1: 3-index separable operator criteria -/

section TheoremOne

private theorem iterGamma3_prod_coeff {X : Type*} [MeasurableSpace X] {ι₁ ι₂ ι₃ : Type*}
    (μ : Measure X) (G : Set X) (γ : ι₁ → ι₂ → ι₃ → ℝ)
    (a : ι₁ → ι₃ → X → ℝ) (c : ι₂ → ι₃ → X → ℝ)
    (m : ℕ) (idx : Fin (m + 1) → ι₁ × ι₂ × ι₃) :
    iterGamma μ G (fun p ↦ γ p.1 p.2.1 p.2.2 • a p.1 p.2.2)
        (fun p ↦ c p.2.1 p.2.2) m idx *
        γ (idx 0).1 (idx 0).2.1 (idx 0).2.2 =
      (∏ v : Fin (m + 1), γ (idx v).1 (idx v).2.1 (idx v).2.2) *
        iterGamma3 μ G a c m idx := by
  have h1 : iterGamma μ G (fun p ↦ γ p.1 p.2.1 p.2.2 • a p.1 p.2.2)
      (fun p ↦ c p.2.1 p.2.2) m idx =
      (∏ v : Fin m, γ (idx v.succ).1 (idx v.succ).2.1 (idx v.succ).2.2) *
        iterGamma3 μ G a c m idx := by
    rw [iterGamma_eq_prod, iterGamma3_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ pairingQ_smul_left μ G _ _ _
  rw [h1, mul_comm _ (γ (idx 0).1 (idx 0).2.1 (idx 0).2.2), ← mul_assoc, ← Fin.prod_univ_succ
    (fun v : Fin (m + 1) ↦ γ (idx v).1 (idx v).2.1 (idx v).2.2)]

/-- Characterization of `A ∘L B = B ∘L Polynomial.aeval A F` for 3-index separable integral
operators `sepIntOp3` and an arbitrary polynomial `F : ℝ[X]`. -/
theorem thmBothIntOPSupGenSeptedKernels_aeval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA₁ ιA₂ ιA₃ ιB₁ ιB₂ ιB₃ : Type*}
    [Fintype ιA₁] [Fintype ιA₂] [Fintype ιA₃] [Fintype ιB₁] [Fintype ιB₂] [Fintype ιB₃]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    (γA : ιA₁ → ιA₂ → ιA₃ → ℝ) {aA : ιA₁ → ιA₃ → X → ℝ} {cA : ιA₂ → ιA₃ → X → ℝ}
    (haA : ∀ k l, MemLp (aA k l) p μ) (hcA : ∀ i l, MemLp (cA i l) q (μ.restrict G_A))
    (γB : ιB₁ → ιB₂ → ιB₃ → ℝ) {bB : ιB₁ → ιB₃ → X → ℝ} {eB : ιB₂ → ιB₃ → X → ℝ}
    (hbB : ∀ u₀ r₀, MemLp (bB u₀ r₀) p μ) (heB : ∀ w₀ r₀, MemLp (eB w₀ r₀) q (μ.restrict G_B))
    (F : ℝ[X]) :
    (sepIntOp3 G_A γA haA hcA ∘L sepIntOp3 G_B γB hbB heB =
      sepIntOp3 G_B γB hbB heB ∘L Polynomial.aeval (sepIntOp3 G_A γA haA hcA) F) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -(∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            F.coeff 0 * γB u₀ w₀ r₀ * bB u₀ r₀ p.1 * eB w₀ r₀ p.2) +
          (∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃, ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            γA k i l * γB u₀ w₀ r₀ * aA k l p.1 *
              pairingQ μ G_A (cA i l) (bB u₀ r₀) * eB w₀ r₀ p.2) =
        ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
          ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
            F.coeff (j + 1) * iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
              (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
              pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
              bB u₀ r₀ p.1 * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
          ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
            F.coeff (j + 1) * iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
              (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
              pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
              bB u₀ r₀ p.1 * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            F.coeff 0 * γB u₀ w₀ r₀ * bB u₀ r₀ p.1 * eB w₀ r₀ p.2) =
          (∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃, ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            γA k i l * γB u₀ w₀ r₀ * aA k l p.1 *
              pairingQ μ G_A (cA i l) (bB u₀ r₀) * eB w₀ r₀ p.2)) := by
  rw [sepIntOp3_def, sepIntOp3_def, thmBothIntOPGenSeptedKernels_aeval hGA hGB _ _ _ _ F]
  have ht1 : ∀ t s : X,
      (∑ idxB : ιB₁ × ιB₂ × ιB₃,
        F.coeff 0 * (γB idxB.1 idxB.2.1 idxB.2.2 • bB idxB.1 idxB.2.2) t *
          eB idxB.2.1 idxB.2.2 s) =
      ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
        F.coeff 0 * γB u₀ w₀ r₀ * bB u₀ r₀ t * eB w₀ r₀ s := fun t s ↦ by
    simp_rw [Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht2 : ∀ t s : X,
      (∑ idxB : ιB₁ × ιB₂ × ιB₃, ∑ idxA : ιA₁ × ιA₂ × ιA₃,
        (γA idxA.1 idxA.2.1 idxA.2.2 • aA idxA.1 idxA.2.2) t *
          pairingQ μ G_A (γB idxB.1 idxB.2.1 idxB.2.2 • bB idxB.1 idxB.2.2)
            (cA idxA.2.1 idxA.2.2) * eB idxB.2.1 idxB.2.2 s) =
      ∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃, ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
        γA k i l * γB u₀ w₀ r₀ * aA k l t *
          pairingQ μ G_A (cA i l) (bB u₀ r₀) * eB w₀ r₀ s := by
    intro t s; rw [Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u₀ _ ↦
        Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, pairingQ_smul_left]
    rw [pairingQ_comm μ G_A (bB u₀ r₀) (cA i l)]; ring
  have ht3 : ∀ t s : X,
      (∑ idxB : ιB₁ × ιB₂ × ιB₃, ∑ j ∈ Finset.range F.natDegree,
        ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
          F.coeff (j + 1) * (γB idxB.1 idxB.2.1 idxB.2.2 • bB idxB.1 idxB.2.2) t *
            pairingQ μ G_B (eB idxB.2.1 idxB.2.2)
              (γA (idx 0).1 (idx 0).2.1 (idx 0).2.2 • aA (idx 0).1 (idx 0).2.2) *
            iterGamma μ G_A (fun p ↦ γA p.1 p.2.1 p.2.2 • aA p.1 p.2.2)
              (fun p ↦ cA p.2.1 p.2.2) j idx *
            cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s) =
      ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
        ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
          F.coeff (j + 1) * iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
            (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
            pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
            bB u₀ r₀ t * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s := fun t s ↦ by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun w₀ _ ↦
      Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, pairingQ_smul_right]
    have hprod := iterGamma3_prod_coeff μ G_A γA aA cA j idx
    linear_combination (F.coeff (j + 1) * γB u₀ w₀ r₀ * bB u₀ r₀ t *
      pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
      cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s) * hprod
  have ht2' : ∀ t s : X,
      (∑ idxB : ιB₁ × ιB₂ × ιB₃, ∑ idxA : ιA₁ × ιA₂ × ιA₃,
        pairingQ μ G_A (γB idxB.1 idxB.2.1 idxB.2.2 • bB idxB.1 idxB.2.2)
          (cA idxA.2.1 idxA.2.2) *
        (γA idxA.1 idxA.2.1 idxA.2.2 • aA idxA.1 idxA.2.2) t * eB idxB.2.1 idxB.2.2 s) =
      ∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃, ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
        γA k i l * γB u₀ w₀ r₀ * aA k l t *
          pairingQ μ G_A (cA i l) (bB u₀ r₀) * eB w₀ r₀ s := by
    intro t s; rw [← ht2 t s]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact and_congr
    (Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by rw [ht1, ht2, ht3]))
    (and_congr (Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by rw [ht3]))
      (Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by rw [ht1, ht2'])))

/-- Characterization of `A ∘L B = B ∘L Polynomial.aeval A F` for 3-index separable integral
operators `sepIntOp3` and `F(z) = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j)`. -/
theorem thmBothIntOPSupGenSeptedKernels {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA₁ ιA₂ ιA₃ ιB₁ ιB₂ ιB₃ : Type*}
    [Fintype ιA₁] [Fintype ιA₂] [Fintype ιA₃] [Fintype ιB₁] [Fintype ιB₂] [Fintype ιB₃]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    (γA : ιA₁ → ιA₂ → ιA₃ → ℝ) {aA : ιA₁ → ιA₃ → X → ℝ} {cA : ιA₂ → ιA₃ → X → ℝ}
    (haA : ∀ k l, MemLp (aA k l) p μ) (hcA : ∀ i l, MemLp (cA i l) q (μ.restrict G_A))
    (γB : ιB₁ → ιB₂ → ιB₃ → ℝ) {bB : ιB₁ → ιB₃ → X → ℝ} {eB : ιB₂ → ιB₃ → X → ℝ}
    (hbB : ∀ u₀ r₀, MemLp (bB u₀ r₀) p μ) (heB : ∀ w₀ r₀, MemLp (eB w₀ r₀) q (μ.restrict G_B))
    (n : ℕ) (δ : ℕ → ℝ) :
    (sepIntOp3 G_A γA haA hcA ∘L sepIntOp3 G_B γB hbB heB =
      sepIntOp3 G_B γB hbB heB ∘L Polynomial.aeval (sepIntOp3 G_A γA haA hcA)
        (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j))) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -(∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            δ 0 * γB u₀ w₀ r₀ * bB u₀ r₀ p.1 * eB w₀ r₀ p.2) +
          (∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃, ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            γA k i l * γB u₀ w₀ r₀ * aA k l p.1 *
              pairingQ μ G_A (cA i l) (bB u₀ r₀) * eB w₀ r₀ p.2) =
        ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
          ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
            δ (j + 1) * iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
              (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
              pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
              bB u₀ r₀ p.1 * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
          ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
            δ (j + 1) * iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
              (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
              pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
              bB u₀ r₀ p.1 * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            δ 0 * γB u₀ w₀ r₀ * bB u₀ r₀ p.1 * eB w₀ r₀ p.2) =
          (∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃, ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            γA k i l * γB u₀ w₀ r₀ * aA k l p.1 *
              pairingQ μ G_A (cA i l) (bB u₀ r₀) * eB w₀ r₀ p.2)) := by
  rw [thmBothIntOPSupGenSeptedKernels_aeval hGA hGB γA haA hcA γB hbB heB]
  have hsum : ∀ t s : X,
      (∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
        ∑ j ∈ Finset.range
            (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).natDegree,
          ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
            (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).coeff (j + 1) *
              iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
              (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
              pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
              bB u₀ r₀ t * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s) =
      ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
        ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
          δ (j + 1) * iterGamma3 μ G_A aA cA j idx * γB u₀ w₀ r₀ *
            (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
            pairingQ μ G_B (eB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
            bB u₀ r₀ t * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s := fun t s ↦ by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; exact sum_range_natDegree_poly_eq n δ _
  simp_rw [coeff_zero_sum_monomial, hsum]

end TheoremOne

/-! ### Remark 1: Lexicographic order on $\mathbb{N}^3$ and 1-index/3-index equivalence -/

section TripleLexAndEquivalence

/-- Lexicographic order relation `≤` on `ℕ × ℕ × ℕ`. -/
@[expose]
def tripleLexLE (p q : ℕ × ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≤ q.2.2)

/-- Strict lexicographic order relation `<` on `ℕ × ℕ × ℕ`. -/
@[expose]
def tripleLexLT (p q : ℕ × ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)

instance : DecidableRel tripleLexLE := fun p q ↦
  inferInstanceAs (Decidable
    (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≤ q.2.2)))

instance : DecidableRel tripleLexLT := fun p q ↦
  inferInstanceAs (Decidable
    (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)))

theorem tripleLexLE_def (p q : ℕ × ℕ × ℕ) :
    tripleLexLE p q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≤ q.2.2) :=
  Iff.rfl

theorem tripleLexLT_def (p q : ℕ × ℕ × ℕ) :
    tripleLexLT p q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2) :=
  Iff.rfl

theorem tripleLexLE_refl (p : ℕ × ℕ × ℕ) : tripleLexLE p p :=
  Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩)

theorem tripleLexLE_antisymm {p q : ℕ × ℕ × ℕ}
    (h₁ : tripleLexLE p q) (h₂ : tripleLexLE q p) : p = q := by
  rcases p with ⟨i₁, j₁, k₁⟩; rcases q with ⟨i₂, j₂, k₂⟩
  simp only [tripleLexLE_def] at h₁ h₂
  have hi : i₁ = i₂ := by omega
  have hj : j₁ = j₂ := by omega
  have hk : k₁ = k₂ := by omega
  subst hi hj hk; rfl

theorem tripleLexLE_trans {p q r : ℕ × ℕ × ℕ}
    (h₁ : tripleLexLE p q) (h₂ : tripleLexLE q r) : tripleLexLE p r := by
  rcases p with ⟨i₁, j₁, k₁⟩; rcases q with ⟨i₂, j₂, k₂⟩; rcases r with ⟨i₃, j₃, k₃⟩
  simp only [tripleLexLE_def] at h₁ h₂ ⊢; omega

theorem tripleLexLE_total (p q : ℕ × ℕ × ℕ) : tripleLexLE p q ∨ tripleLexLE q p := by
  rcases p with ⟨i₁, j₁, k₁⟩; rcases q with ⟨i₂, j₂, k₂⟩
  simp only [tripleLexLE_def]; omega

theorem tripleLexLT_iff_le_not_ge (p q : ℕ × ℕ × ℕ) :
    tripleLexLT p q ↔ tripleLexLE p q ∧ ¬ tripleLexLE q p := by
  rcases p with ⟨i₁, j₁, k₁⟩; rcases q with ⟨i₂, j₂, k₂⟩
  simp only [tripleLexLT_def, tripleLexLE_def]; omega

/-- Type synonym for `ℕ × ℕ × ℕ` equipped with the lexicographic `LinearOrder`. -/
@[expose]
def TripleLex : Type := ℕ × ℕ × ℕ

instance : LE TripleLex := ⟨tripleLexLE⟩

instance : LT TripleLex := ⟨tripleLexLT⟩

instance : DecidableLE TripleLex :=
  inferInstanceAs (DecidableRel tripleLexLE)

instance : DecidableLT TripleLex :=
  inferInstanceAs (DecidableRel tripleLexLT)

instance : DecidableEq TripleLex :=
  inferInstanceAs (DecidableEq (ℕ × ℕ × ℕ))

/-- Lexicographic `LinearOrder` on `TripleLex`. -/
instance tripleLexLinearOrder : LinearOrder TripleLex where
  le_refl := tripleLexLE_refl
  le_trans := @tripleLexLE_trans
  le_antisymm := @tripleLexLE_antisymm
  le_total := tripleLexLE_total
  lt_iff_le_not_ge := tripleLexLT_iff_le_not_ge
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance

/-- Linear index `(i - 1) * l₂ * l₃ + (j - 1) * l₃ + k` for 1-based triples
`1 ≤ i ≤ l₁`, `1 ≤ j ≤ l₂`, `1 ≤ k ≤ l₃`. -/
@[expose]
def tripleLexIndex (l₂ l₃ i j k : ℕ) : ℕ :=
  (i - 1) * l₂ * l₃ + (j - 1) * l₃ + k

theorem tripleLexIndex_def (l₂ l₃ i j k : ℕ) :
    tripleLexIndex l₂ l₃ i j k = (i - 1) * l₂ * l₃ + (j - 1) * l₃ + k :=
  rfl

theorem tripleLexIndex_pos {l₂ l₃ i j k : ℕ} (hk : 1 ≤ k) :
    1 ≤ tripleLexIndex l₂ l₃ i j k := by
  rw [tripleLexIndex_def]; omega

theorem tripleLexIndex_le {l₁ l₂ l₃ i j k : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ l₁) (hj1 : 1 ≤ j) (hj2 : j ≤ l₂) (hk2 : k ≤ l₃) :
    tripleLexIndex l₂ l₃ i j k ≤ l₁ * l₂ * l₃ := by
  rw [tripleLexIndex_def]
  calc (i - 1) * l₂ * l₃ + (j - 1) * l₃ + k
      ≤ (i - 1) * l₂ * l₃ + (l₂ - 1) * l₃ + l₃ := by gcongr
    _ = (i - 1) * l₂ * l₃ + ((l₂ - 1) + 1) * l₃ := by ring
    _ = (i - 1) * l₂ * l₃ + l₂ * l₃ := by rw [Nat.sub_add_cancel (hj1.trans hj2)]
    _ = ((i - 1) + 1) * l₂ * l₃ := by ring
    _ = i * l₂ * l₃ := by rw [Nat.sub_add_cancel hi1]
    _ ≤ l₁ * l₂ * l₃ := by gcongr

private theorem tripleLexIndex_strict_lt {l₂ l₃ i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (hi1 : 1 ≤ i₁) (hj1 : 1 ≤ j₁) (hj1' : j₁ ≤ l₂) (hk1' : k₁ ≤ l₃) (hk2 : 1 ≤ k₂)
    (hlt : tripleLexLT (i₁, j₁, k₁) (i₂, j₂, k₂)) :
    tripleLexIndex l₂ l₃ i₁ j₁ k₁ < tripleLexIndex l₂ l₃ i₂ j₂ k₂ := by
  rw [tripleLexLT_def] at hlt
  dsimp only at hlt
  rcases hlt with hi | ⟨rfl, hj⟩ | ⟨rfl, rfl, hk⟩
  · calc tripleLexIndex l₂ l₃ i₁ j₁ k₁
        ≤ i₁ * l₂ * l₃ := tripleLexIndex_le hi1 le_rfl hj1 hj1' hk1'
      _ ≤ (i₂ - 1) * l₂ * l₃ := by
          have : i₁ ≤ i₂ - 1 := by omega
          gcongr
      _ < (i₂ - 1) * l₂ * l₃ + (j₂ - 1) * l₃ + k₂ := by omega
  · rw [tripleLexIndex_def, tripleLexIndex_def]
    have hsub : (j₁ - 1) * l₃ + k₁ ≤ (j₂ - 1) * l₃ := by
      calc (j₁ - 1) * l₃ + k₁
          ≤ (j₁ - 1) * l₃ + l₃ := by gcongr
        _ = ((j₁ - 1) + 1) * l₃ := by ring
        _ = j₁ * l₃ := by rw [Nat.sub_add_cancel hj1]
        _ ≤ (j₂ - 1) * l₃ := by
            have : j₁ ≤ j₂ - 1 := by omega
            gcongr
    omega
  · simp only [tripleLexIndex_def]; omega

/-- Strict order-preservation of `tripleLexIndex` on `1 ≤ i ≤ l₁`, `1 ≤ j ≤ l₂`, `1 ≤ k ≤ l₃`. -/
theorem tripleLexIndex_lt_iff {l₂ l₃ i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (hi1 : 1 ≤ i₁) (hj1 : 1 ≤ j₁) (hj1' : j₁ ≤ l₂) (hk1 : 1 ≤ k₁) (hk1' : k₁ ≤ l₃)
    (hi2 : 1 ≤ i₂) (hj2 : 1 ≤ j₂) (hj2' : j₂ ≤ l₂) (hk2 : 1 ≤ k₂) (hk2' : k₂ ≤ l₃) :
    tripleLexLT (i₁, j₁, k₁) (i₂, j₂, k₂) ↔
      tripleLexIndex l₂ l₃ i₁ j₁ k₁ < tripleLexIndex l₂ l₃ i₂ j₂ k₂ := by
  refine ⟨tripleLexIndex_strict_lt hi1 hj1 hj1' hk1' hk2, fun hlt ↦ ?_⟩
  by_contra hnot
  have hle : tripleLexLE (i₂, j₂, k₂) (i₁, j₁, k₁) := by
    rcases tripleLexLE_total (i₁, j₁, k₁) (i₂, j₂, k₂) with h1 | h2
    · rw [tripleLexLT_iff_le_not_ge] at hnot
      exact by_contra fun hn ↦ hnot ⟨h1, hn⟩
    · exact h2
  rcases eq_or_ne (i₁, j₁, k₁) (i₂, j₂, k₂) with heq | hne
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    exact lt_irrefl _ hlt
  · exact lt_asymm hlt (tripleLexIndex_strict_lt hi2 hj2 hj2' hk2' hk1
      ((tripleLexLT_iff_le_not_ge _ _).mpr ⟨hle, fun h ↦ hne (tripleLexLE_antisymm h hle)⟩))

/-- Monotonicity equivalence for `tripleLexIndex` on `1 ≤ i ≤ l₁`, `1 ≤ j ≤ l₂`, `1 ≤ k ≤ l₃`. -/
theorem tripleLexIndex_le_iff {l₂ l₃ i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (hi1 : 1 ≤ i₁) (hj1 : 1 ≤ j₁) (hj1' : j₁ ≤ l₂) (hk1 : 1 ≤ k₁) (hk1' : k₁ ≤ l₃)
    (hi2 : 1 ≤ i₂) (hj2 : 1 ≤ j₂) (hj2' : j₂ ≤ l₂) (hk2 : 1 ≤ k₂) (hk2' : k₂ ≤ l₃) :
    tripleLexLE (i₁, j₁, k₁) (i₂, j₂, k₂) ↔
      tripleLexIndex l₂ l₃ i₁ j₁ k₁ ≤ tripleLexIndex l₂ l₃ i₂ j₂ k₂ := by
  have hlt := tripleLexIndex_lt_iff (l₂ := l₂) (l₃ := l₃)
    hi2 hj2 hj2' hk2 hk2' hi1 hj1 hj1' hk1 hk1'
  rw [← not_lt, ← hlt, tripleLexLT_iff_le_not_ge]
  by_cases h : tripleLexLE (i₁, j₁, k₁) (i₂, j₂, k₂)
  · simp [h]
  · have h2 := (tripleLexLE_total (i₁, j₁, k₁) (i₂, j₂, k₂)).resolve_left h; simp [h, h2]

/-- Injectivity of `tripleLexIndex` on the box `1 ≤ i ≤ l₁`, `1 ≤ j ≤ l₂`, `1 ≤ k ≤ l₃`. -/
theorem tripleLexIndex_inj {l₂ l₃ i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (hi1 : 1 ≤ i₁) (hj1 : 1 ≤ j₁) (hj1' : j₁ ≤ l₂) (hk1 : 1 ≤ k₁) (hk1' : k₁ ≤ l₃)
    (hi2 : 1 ≤ i₂) (hj2 : 1 ≤ j₂) (hj2' : j₂ ≤ l₂) (hk2 : 1 ≤ k₂) (hk2' : k₂ ≤ l₃)
    (heq : tripleLexIndex l₂ l₃ i₁ j₁ k₁ = tripleLexIndex l₂ l₃ i₂ j₂ k₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hp := tripleLexLE_antisymm
    ((tripleLexIndex_le_iff hi1 hj1 hj1' hk1 hk1' hi2 hj2 hj2' hk2 hk2').mpr heq.le)
    ((tripleLexIndex_le_iff hi2 hj2 hj2' hk2 hk2' hi1 hj1 hj1' hk1 hk1').mpr heq.ge)
  exact ⟨congrArg Prod.fst hp, congrArg (fun x ↦ x.2.1) hp, congrArg (fun x ↦ x.2.2) hp⟩

/-- Explicit equivalence `Fin l₁ × Fin l₂ × Fin l₃ ≃ Fin (l₁ * l₂ * l₃)` induced by
`tripleLexIndex`. -/
@[expose]
def finTripleLexEquiv (l₁ l₂ l₃ : ℕ) : (Fin l₁ × Fin l₂ × Fin l₃) ≃ Fin (l₁ * l₂ * l₃) where
  toFun p :=
    ⟨tripleLexIndex l₂ l₃ (p.1.1 + 1) (p.2.1.1 + 1) (p.2.2.1 + 1) - 1, by
      have hle := tripleLexIndex_le (by omega : 1 ≤ p.1.1 + 1)
        (by have := p.1.isLt; omega : p.1.1 + 1 ≤ l₁)
        (by omega : 1 ≤ p.2.1.1 + 1)
        (by have := p.2.1.isLt; omega : p.2.1.1 + 1 ≤ l₂)
        (by have := p.2.2.isLt; omega : p.2.2.1 + 1 ≤ l₃)
      have hpos := tripleLexIndex_pos (l₂ := l₂) (l₃ := l₃) (i := p.1.1 + 1)
        (j := p.2.1.1 + 1) (by omega : 1 ≤ p.2.2.1 + 1)
      omega⟩
  invFun m :=
    if h : l₁ * l₂ * l₃ = 0 then Fin.elim0 (h ▸ m)
    else
      have hl1 : 0 < l₁ :=
        Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero h))
      have hl2 : 0 < l₂ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero h))
      have hl3 : 0 < l₃ := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h)
      (⟨m.1 / (l₂ * l₃), Nat.div_lt_of_lt_mul (by
          have hm : l₁ * l₂ * l₃ = (l₂ * l₃) * l₁ := by ring
          exact hm ▸ m.isLt)⟩,
       ⟨(m.1 % (l₂ * l₃)) / l₃, Nat.div_lt_of_lt_mul
          (mul_comm l₂ l₃ ▸ Nat.mod_lt m.1 (mul_pos hl2 hl3))⟩,
       ⟨(m.1 % (l₂ * l₃)) % l₃, Nat.mod_lt _ hl3⟩)
  left_inv p := by
    rcases p with ⟨i, j, k⟩
    have hl1 : 0 < l₁ := i.pos; have hl2 : 0 < l₂ := j.pos; have hl3 : 0 < l₃ := k.pos
    have hne : l₁ * l₂ * l₃ ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hl1.ne' hl2.ne') hl3.ne'
    dsimp only
    simp only [hne, ↓reduceDIte]
    have hidx : tripleLexIndex l₂ l₃ (i.1 + 1) (j.1 + 1) (k.1 + 1) - 1 =
        l₂ * l₃ * i.1 + (l₃ * j.1 + k.1) := by
      rw [tripleLexIndex_def, Nat.add_sub_cancel, Nat.add_sub_cancel, ← add_assoc,
        Nat.add_sub_cancel]
      ring
    have hjk : l₃ * j.1 + k.1 < l₂ * l₃ := by nlinarith [j.isLt, k.isLt]
    ext
    · dsimp only; rw [hidx, Nat.mul_add_div (mul_pos hl2 hl3), Nat.div_eq_of_lt hjk, add_zero]
    · dsimp only; rw [hidx, Nat.mul_add_mod, Nat.mod_eq_of_lt hjk,
        Nat.mul_add_div hl3, Nat.div_eq_of_lt k.isLt, add_zero]
    · dsimp only; rw [hidx, Nat.mul_add_mod, Nat.mod_eq_of_lt hjk,
        Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  right_inv m := by
    by_cases h : l₁ * l₂ * l₃ = 0
    · exact Fin.elim0 (h ▸ m)
    · simp only [h, ↓reduceDIte, tripleLexIndex_def, Nat.add_sub_cancel]; ext
      calc (m.1 / (l₂ * l₃)) * l₂ * l₃ + ((m.1 % (l₂ * l₃)) / l₃) * l₃ + (m.1 % (l₂ * l₃)) % l₃
          = (l₂ * l₃) * (m.1 / (l₂ * l₃)) + (l₃ * ((m.1 % (l₂ * l₃)) / l₃) +
              (m.1 % (l₂ * l₃)) % l₃) := by ring
        _ = (l₂ * l₃) * (m.1 / (l₂ * l₃)) + m.1 % (l₂ * l₃) := by rw [Nat.div_add_mod]
        _ = m.1 := Nat.div_add_mod m.1 (l₂ * l₃)

/-- Embedding a 1-index separable integral operator `sepIntOp` into `sepIntOp3` with `Fin 1`. -/
theorem sepIntOp_eq_sepIntOp3 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Set X) {a c : ι → X → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    sepIntOp G ha hc =
      sepIntOp3 G (fun k i (_ : Fin 1) ↦ if k = i then (1 : ℝ) else 0)
        (fun k _ ↦ ha k) (fun i _ ↦ hc i) := by
  rw [sepIntOp3_def]
  refine sepIntOp_eq_of_ae_kernel_eq ha hc _ _ (Filter.Eventually.of_forall fun t ↦
    Filter.Eventually.of_forall fun s ↦ ?_)
  simp_rw [Fintype.sum_prod_type]; simp

/-- Reindexing a 3-index separable integral operator `sepIntOp3` into `sepIntOp` over
`ι₁ × ι₂ × ι₃`. -/
theorem sepIntOp3_eq_sepIntOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set X) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → X → ℝ} {c : ι₂ → ι₃ → X → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G)) :
    sepIntOp3 G γ ha hc =
      sepIntOp G (fun idx : ι₁ × ι₂ × ι₃ ↦ (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
        (fun idx : ι₁ × ι₂ × ι₃ ↦ hc idx.2.1 idx.2.2) :=
  sepIntOp3_def G γ ha hc

/-- Reindexing `sepIntOp3` on `Fin l₁ × Fin l₂ × Fin l₃` into `sepIntOp` on
`Fin (l₁ * l₂ * l₃)` via `finTripleLexEquiv`. -/
theorem sepIntOp3_fin_eq_sepIntOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (l₁ l₂ l₃ : ℕ) (G : Set X) (γ : Fin l₁ → Fin l₂ → Fin l₃ → ℝ)
    {a : Fin l₁ → Fin l₃ → X → ℝ} {c : Fin l₂ → Fin l₃ → X → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G)) :
    sepIntOp3 G γ ha hc =
      sepIntOp G
        (fun m : Fin (l₁ * l₂ * l₃) ↦
          let idx := (finTripleLexEquiv l₁ l₂ l₃).symm m
          (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
        (fun m : Fin (l₁ * l₂ * l₃) ↦
          let idx := (finTripleLexEquiv l₁ l₂ l₃).symm m
          hc idx.2.1 idx.2.2) := by
  rw [sepIntOp3_def]
  refine sepIntOp_eq_of_ae_kernel_eq _ _ _ _ (Filter.Eventually.of_forall fun t ↦
    Filter.Eventually.of_forall fun s ↦ ?_)
  exact Fintype.sum_equiv (finTripleLexEquiv l₁ l₂ l₃) _ _ fun idx ↦ by simp

end TripleLexAndEquivalence

end Papers.arxiv_2305_04144

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v2), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.ConstrainedMayerVietoris

/-!
# Hypergraph Constrained Mayer–Vietoris Sequences and Functoriality

Formalization of Proposition 4.2 (`\label{pr-3.9nm21}`, lines 1270–1313), Proposition 4.4
(`\label{pr-5.mmm1}`, lines 1420–1537), morphisms of hypergraph constrained Mayer–Vietoris
sequences (`\label{eq-5.98aq1}`–`\label{eq-5.98aq5}`, lines 1539–1589), and Theorem 4.5 (Main
Result II, lines 1590–1654) from Section 4 of Shiquan Ren,
*Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent
Homology* (`arXiv:2310.13449v2`). All results are proved under standard Lean axioms.

## Main declarations

- `simplicialEvenMVMorphism`, `simplicialEvenMVMorphism_comp`, `simplicialEvenMVMorphism_comm`,
  `simplicialBijectionMVMorphism_comp_evenMVMorphism`, `independenceEvenMVMorphism`,
  `independenceEvenMVMorphism_comp`, `independenceEvenMVMorphism_comm`,
  `independenceBijectionMVMorphism_comp_evenMVMorphism` (Proposition 4.2).
- `simplicialInclusionMVMorphism`, `independenceInclusionMVMorphism`,
  `hypergraphLowerToUpperMVMorphism`, `hypergraphLowerToUpperCohomologyMVMorphism` (Prop. 4.4).
- `HypergraphMVMorphism`, `HypergraphCohomologyMVMorphism`, `hypergraphBijectionMVMorphism`,
  `hypergraphBijectionCohomologyMVMorphism`, `hypergraphEvenMVMorphism`,
  `hypergraphEvenCohomologyMVMorphism` (Theorem 4.5, Main Result II).
-/

@[expose] public section

namespace Papers.arxiv_2310_13449
noncomputable section

open CategoryTheory
open PreAbstractSimplicialComplex (SimplicialMap)
open IndependenceHypergraph (Hom)
open scoped Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Proposition 4.2: Even-Degree Morphisms on Mayer–Vietoris Sequences -/

section Proposition42
universe u v
variable {V V' : Type u} {R : Type v} [LinearOrder V] [LinearOrder V'] [CommRing R]

private lemma inclusion_comp_evenChainMap {A B : PreAbstractSimplicialComplex V} (hAB : A ≤ B)
    {t s : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m - 2 * (s : ℤ) = m') :
    constrainedInclusionChainMap hAB α m ≫ constrainedEvenChainMap B α β hm =
      constrainedEvenChainMap A α β hm ≫ constrainedInclusionChainMap hAB α m' := by
  rw [constrainedInclusionChainMap_def, constrainedInclusionChainMap_def]
  exact (constrainedSimplicialChainMap_comp_evenChainMap (SimplicialMap.inclusion hAB)
    (bijective_simplicialMap_inclusion hAB) _ (extPowerEquivOfEquiv_of_eq_refl R
      (SimplicialMap.inclusion_apply hAB) (bijective_simplicialMap_inclusion hAB) (2 * s) β)
    hm).symm
private lemma inclusion_comp_evenCochainMap {A B : IndependenceHypergraph V} (hAB : A ≤ B)
    {t s : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m + 2 * (s : ℤ) = m') :
    constrainedInclusionCochainMap hAB ω m ≫ constrainedEvenCochainMap B ω μ hm =
      constrainedEvenCochainMap A ω μ hm ≫ constrainedInclusionCochainMap hAB ω m' := by
  rw [constrainedInclusionCochainMap_def, constrainedInclusionCochainMap_def]
  exact (constrainedIndependenceCochainMap_comp_evenCochainMap (Hom.inclusion hAB)
    (bijective_independenceHom_inclusion hAB) _ (extPowerEquivOfEquiv_of_eq_refl R
      (Hom.inclusion_apply hAB) (bijective_independenceHom_inclusion hAB) (2 * s) μ) hm).symm

/-- **Proposition 4.2(1)** (`\label{eq-5.1.bjkl1}`, lines 1274–1286): morphism $\beta_*$ of
simplicial Mayer–Vietoris sequences induced by an even exterior element $\beta$. -/
def simplicialEvenMVMorphism (K₁ K₂ : PreAbstractSimplicialComplex V) {t s : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m - 2 * (s : ℤ) = m') : SimplicialMVMorphism K₁ K₂ α m K₁ K₂ α m' :=
  MVSeqMorphism.ofComplexMaps (constrainedEvenChainMap (K₁ ⊓ K₂) α β hm)
    (constrainedEvenChainMap K₁ α β hm) (constrainedEvenChainMap K₂ α β hm)
    (constrainedEvenChainMap (K₁ ⊔ K₂) α β hm)
    (by exact inclusion_comp_evenChainMap inf_le_left α β hm)
    (by exact inclusion_comp_evenChainMap inf_le_right α β hm)
    (by exact inclusion_comp_evenChainMap le_sup_left α β hm)
    (by exact inclusion_comp_evenChainMap le_sup_right α β hm)
@[simp] theorem simplicialEvenMVMorphism_one (K₁ K₂ : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (hm : m - 2 * ((0 : ℕ) : ℤ) = m) :
    simplicialEvenMVMorphism K₁ K₂ α (evenExtOne R (V →₀ R)) hm =
      MVSeqMorphism.id (simplicialMVSeq K₁ K₂ α m) :=
  MVSeqMorphism.ofComplexMaps_eq_id (constrainedEvenChainMap_one (K₁ ⊓ K₂) α hm)
    (constrainedEvenChainMap_one K₁ α hm) (constrainedEvenChainMap_one K₂ α hm)
    (constrainedEvenChainMap_one (K₁ ⊔ K₂) α hm)
/-- **Proposition 4.2(1)**: $(\beta_2)_* \circ (\beta_1)_* =
(\beta_1 \wedge \beta_2)_*$ on `SimplicialMVMorphism`. -/
theorem simplicialEvenMVMorphism_comp (K₁ K₂ : PreAbstractSimplicialComplex V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₁ : m - 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ - 2 * (s₂ : ℤ) = m₂)
    (hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (simplicialEvenMVMorphism K₁ K₂ α β₂ hm₂).comp (simplicialEvenMVMorphism K₁ K₂ α β₁ hm₁) =
      simplicialEvenMVMorphism K₁ K₂ α (evenExtMul β₁ β₂) hm₁₂ := by
  unfold simplicialEvenMVMorphism; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr (constrainedEvenChainMap_comp (K₁ ⊓ K₂) α β₁ β₂ hm₁ hm₂ _)
    (constrainedEvenChainMap_comp K₁ α β₁ β₂ hm₁ hm₂ hm₁₂)
    (constrainedEvenChainMap_comp K₂ α β₁ β₂ hm₁ hm₂ hm₁₂)
    (constrainedEvenChainMap_comp (K₁ ⊔ K₂) α β₁ β₂ hm₁ hm₂ hm₁₂)
/-- **Proposition 4.2(1)**: $(\beta_1)_* \circ (\beta_2)_* =
(\beta_1 \wedge \beta_2)_*$ on `SimplicialMVMorphism`. -/
theorem simplicialEvenMVMorphism_comp_swap (K₁ K₂ : PreAbstractSimplicialComplex V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₂ : m - 2 * (s₂ : ℤ) = m₁) (hm₁ : m₁ - 2 * (s₁ : ℤ) = m₂)
    (hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (simplicialEvenMVMorphism K₁ K₂ α β₁ hm₁).comp (simplicialEvenMVMorphism K₁ K₂ α β₂ hm₂) =
      simplicialEvenMVMorphism K₁ K₂ α (evenExtMul β₁ β₂) hm₁₂ := by
  unfold simplicialEvenMVMorphism; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedEvenChainMap_comp_swap (K₁ ⊓ K₂) α β₁ β₂ hm₂ hm₁ hm₁₂)
    (constrainedEvenChainMap_comp_swap K₁ α β₁ β₂ hm₂ hm₁ hm₁₂)
    (constrainedEvenChainMap_comp_swap K₂ α β₁ β₂ hm₂ hm₁ hm₁₂)
    (constrainedEvenChainMap_comp_swap (K₁ ⊔ K₂) α β₁ β₂ hm₂ hm₁ hm₁₂)
/-- **Proposition 4.2(1)**: $(\beta_2)_* \circ (\beta_1)_* =
(\beta_1)_* \circ (\beta_2)_*$ on `SimplicialMVMorphism`. -/
theorem simplicialEvenMVMorphism_comm (K₁ K₂ : PreAbstractSimplicialComplex V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ m' : ℤ} (hm₁ : m - 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ - 2 * (s₂ : ℤ) = m')
    (hm₂' : m - 2 * (s₂ : ℤ) = m₂) (hm₁' : m₂ - 2 * (s₁ : ℤ) = m') :
    (simplicialEvenMVMorphism K₁ K₂ α β₂ hm₂).comp (simplicialEvenMVMorphism K₁ K₂ α β₁ hm₁) =
      (simplicialEvenMVMorphism K₁ K₂ α β₁ hm₁').comp
        (simplicialEvenMVMorphism K₁ K₂ α β₂ hm₂') :=
  have hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m' := by push_cast; omega
  (simplicialEvenMVMorphism_comp K₁ K₂ α β₁ β₂ hm₁ hm₂ hm₁₂).trans
    (simplicialEvenMVMorphism_comp_swap K₁ K₂ α β₁ β₂ hm₂' hm₁' hm₁₂).symm
/-- **Proposition 4.2(1)** (`\label{pr-3.9nm21}`, lines 1284–1286 & 1300–1311): naturality of
`simplicialEvenMVMorphism` with respect to `simplicialBijectionMVMorphism`. -/
theorem simplicialBijectionMVMorphism_comp_evenMVMorphism
    {K₁ K₂ : PreAbstractSimplicialComplex V} {K₁' K₂' : PreAbstractSimplicialComplex V'}
    (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂') (hφ : ⇑φ₁ = ⇑φ₂)
    (hbij : Function.Bijective φ₁) {t s : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) α = α')
    {β : ⋀[R]^(2 * s) (V →₀ R)} {β' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hβ : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * s) β = β')
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') :
    (simplicialBijectionMVMorphism φ₁ φ₂ hφ hbij hα m').comp
        (simplicialEvenMVMorphism K₁ K₂ α β hm) =
      (simplicialEvenMVMorphism K₁' K₂' α' β' hm).comp
        (simplicialBijectionMVMorphism φ₁ φ₂ hφ hbij hα m) := by
  unfold simplicialEvenMVMorphism
  rw [MVSeqMorphism.ofComplexMaps_comp, MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedSimplicialChainMap_comp_evenChainMap (simplicialMapInf φ₁ φ₂ hφ) _ _
      ((extPowerEquivOfBijective_congr _ hbij (coe_simplicialMapInf φ₁ φ₂ hφ) _ β).trans hβ) hm)
    (constrainedSimplicialChainMap_comp_evenChainMap φ₁ hbij hα hβ hm)
    (constrainedSimplicialChainMap_comp_evenChainMap φ₂ _ _
      ((extPowerEquivOfBijective_congr _ hbij hφ.symm _ β).trans hβ) hm)
    (constrainedSimplicialChainMap_comp_evenChainMap (simplicialMapSup φ₁ φ₂ hφ) _ _
      ((extPowerEquivOfBijective_congr _ hbij (coe_simplicialMapSup φ₁ φ₂ hφ) _ β).trans hβ) hm)

/-- **Proposition 4.2(2)** (`\label{eq-5.1.bjkl2}`, lines 1287–1299): morphism $\mu_*$ of
independence Mayer–Vietoris sequences induced by an even exterior element $\mu$. -/
def independenceEvenMVMorphism (L₁ L₂ : IndependenceHypergraph V) {t s : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m + 2 * (s : ℤ) = m') : IndependenceMVMorphism L₁ L₂ ω m L₁ L₂ ω m' :=
  MVSeqMorphism.ofComplexMaps (constrainedEvenCochainMap (L₁ ⊓ L₂) ω μ hm)
    (constrainedEvenCochainMap L₁ ω μ hm) (constrainedEvenCochainMap L₂ ω μ hm)
    (constrainedEvenCochainMap (L₁ ⊔ L₂) ω μ hm)
    (by exact inclusion_comp_evenCochainMap inf_le_left ω μ hm)
    (by exact inclusion_comp_evenCochainMap inf_le_right ω μ hm)
    (by exact inclusion_comp_evenCochainMap le_sup_left ω μ hm)
    (by exact inclusion_comp_evenCochainMap le_sup_right ω μ hm)
@[simp] theorem independenceEvenMVMorphism_one (L₁ L₂ : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (hm : m + 2 * ((0 : ℕ) : ℤ) = m) :
    independenceEvenMVMorphism L₁ L₂ ω (evenExtOne R (V →₀ R)) hm =
      MVSeqMorphism.id (independenceMVSeq L₁ L₂ ω m) :=
  MVSeqMorphism.ofComplexMaps_eq_id (constrainedEvenCochainMap_one (L₁ ⊓ L₂) ω hm)
    (constrainedEvenCochainMap_one L₁ ω hm) (constrainedEvenCochainMap_one L₂ ω hm)
    (constrainedEvenCochainMap_one (L₁ ⊔ L₂) ω hm)
/-- **Proposition 4.2(2)**: $(\mu_2)_* \circ (\mu_1)_* =
(\mu_1 \wedge \mu_2)_*$ on `IndependenceMVMorphism`. -/
theorem independenceEvenMVMorphism_comp (L₁ L₂ : IndependenceHypergraph V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₁ : m + 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ + 2 * (s₂ : ℤ) = m₂)
    (hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (independenceEvenMVMorphism L₁ L₂ ω μ₂ hm₂).comp
        (independenceEvenMVMorphism L₁ L₂ ω μ₁ hm₁) =
      independenceEvenMVMorphism L₁ L₂ ω (evenExtMul μ₁ μ₂) hm₁₂ := by
  unfold independenceEvenMVMorphism; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedEvenCochainMap_comp (L₁ ⊓ L₂) ω μ₁ μ₂ hm₁ hm₂ hm₁₂)
    (constrainedEvenCochainMap_comp L₁ ω μ₁ μ₂ hm₁ hm₂ hm₁₂)
    (constrainedEvenCochainMap_comp L₂ ω μ₁ μ₂ hm₁ hm₂ hm₁₂)
    (constrainedEvenCochainMap_comp (L₁ ⊔ L₂) ω μ₁ μ₂ hm₁ hm₂ hm₁₂)
/-- **Proposition 4.2(2)**: $(\mu_1)_* \circ (\mu_2)_* =
(\mu_1 \wedge \mu_2)_*$ on `IndependenceMVMorphism`. -/
theorem independenceEvenMVMorphism_comp_swap (L₁ L₂ : IndependenceHypergraph V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₂ : m + 2 * (s₂ : ℤ) = m₁) (hm₁ : m₁ + 2 * (s₁ : ℤ) = m₂)
    (hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (independenceEvenMVMorphism L₁ L₂ ω μ₁ hm₁).comp
        (independenceEvenMVMorphism L₁ L₂ ω μ₂ hm₂) =
      independenceEvenMVMorphism L₁ L₂ ω (evenExtMul μ₁ μ₂) hm₁₂ := by
  unfold independenceEvenMVMorphism; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedEvenCochainMap_comp_swap (L₁ ⊓ L₂) ω μ₁ μ₂ hm₂ hm₁ hm₁₂)
    (constrainedEvenCochainMap_comp_swap L₁ ω μ₁ μ₂ hm₂ hm₁ hm₁₂)
    (constrainedEvenCochainMap_comp_swap L₂ ω μ₁ μ₂ hm₂ hm₁ hm₁₂)
    (constrainedEvenCochainMap_comp_swap (L₁ ⊔ L₂) ω μ₁ μ₂ hm₂ hm₁ hm₁₂)
/-- **Proposition 4.2(2)**: $(\mu_2)_* \circ (\mu_1)_* =
(\mu_1)_* \circ (\mu_2)_*$ on `IndependenceMVMorphism`. -/
theorem independenceEvenMVMorphism_comm (L₁ L₂ : IndependenceHypergraph V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ m' : ℤ} (hm₁ : m + 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ + 2 * (s₂ : ℤ) = m')
    (hm₂' : m + 2 * (s₂ : ℤ) = m₂) (hm₁' : m₂ + 2 * (s₁ : ℤ) = m') :
    (independenceEvenMVMorphism L₁ L₂ ω μ₂ hm₂).comp
        (independenceEvenMVMorphism L₁ L₂ ω μ₁ hm₁) =
      (independenceEvenMVMorphism L₁ L₂ ω μ₁ hm₁').comp
        (independenceEvenMVMorphism L₁ L₂ ω μ₂ hm₂') :=
  have hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m' := by push_cast; omega
  (independenceEvenMVMorphism_comp L₁ L₂ ω μ₁ μ₂ hm₁ hm₂ hm₁₂).trans
    (independenceEvenMVMorphism_comp_swap L₁ L₂ ω μ₁ μ₂ hm₂' hm₁' hm₁₂).symm
/-- **Proposition 4.2(2)** (`\label{pr-3.9nm21}`, lines 1297–1313): naturality of
`independenceEvenMVMorphism` with respect to `independenceBijectionMVMorphism`. -/
theorem independenceBijectionMVMorphism_comp_evenMVMorphism
    {L₁ L₂ : IndependenceHypergraph V} {L₁' L₂' : IndependenceHypergraph V'}
    (φ₁ : Hom L₁ L₁') (φ₂ : Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂) (hbij : Function.Bijective φ₁)
    {t s : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) ω = ω')
    {μ : ⋀[R]^(2 * s) (V →₀ R)} {μ' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hμ : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * s) μ = μ')
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') :
    (independenceBijectionMVMorphism φ₁ φ₂ hφ hbij hω m').comp
        (independenceEvenMVMorphism L₁ L₂ ω μ hm) =
      (independenceEvenMVMorphism L₁' L₂' ω' μ' hm).comp
        (independenceBijectionMVMorphism φ₁ φ₂ hφ hbij hω m) := by
  unfold independenceEvenMVMorphism
  rw [MVSeqMorphism.ofComplexMaps_comp, MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedIndependenceCochainMap_comp_evenCochainMap (independenceHomInf φ₁ φ₂ hφ) _ _
      ((extPowerEquivOfBijective_congr _ hbij (coe_independenceHomInf φ₁ φ₂ hφ) _ μ).trans hμ) hm)
    (constrainedIndependenceCochainMap_comp_evenCochainMap φ₁ hbij hω hμ hm)
    (constrainedIndependenceCochainMap_comp_evenCochainMap φ₂ _ _
      ((extPowerEquivOfBijective_congr _ hbij hφ.symm _ μ).trans hμ) hm)
    (constrainedIndependenceCochainMap_comp_evenCochainMap (independenceHomSup φ₁ φ₂ hφ) _ _
      ((extPowerEquivOfBijective_congr _ hbij (coe_independenceHomSup φ₁ φ₂ hφ) _ μ).trans hμ) hm)
end Proposition42

/-! ### 2. Inclusion Morphisms and Proposition 4.4 -/

section Proposition44
universe u v
variable {V V' : Type u} {R : Type v} [LinearOrder V] [LinearOrder V'] [CommRing R]

/-- Morphism of simplicial Mayer–Vietoris sequences induced by inclusions `K₁ ≤ K₁'`, `K₂ ≤ K₂'`. -/
def simplicialInclusionMVMorphism {K₁ K₂ K₁' K₂' : PreAbstractSimplicialComplex V}
    (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂') {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    SimplicialMVMorphism K₁ K₂ α m K₁' K₂' α m :=
  MVSeqMorphism.ofComplexMaps (constrainedInclusionChainMap (inf_le_inf h₁ h₂) α m)
    (constrainedInclusionChainMap h₁ α m) (constrainedInclusionChainMap h₂ α m)
    (constrainedInclusionChainMap (sup_le_sup h₁ h₂) α m)
    (by rw [← constrainedInclusionChainMap_trans, ← constrainedInclusionChainMap_trans])
    (by rw [← constrainedInclusionChainMap_trans, ← constrainedInclusionChainMap_trans])
    (by rw [← constrainedInclusionChainMap_trans, ← constrainedInclusionChainMap_trans])
    (by rw [← constrainedInclusionChainMap_trans, ← constrainedInclusionChainMap_trans])
@[simp] theorem simplicialInclusionMVMorphism_rfl (K₁ K₂ : PreAbstractSimplicialComplex V)
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    simplicialInclusionMVMorphism (le_refl K₁) (le_refl K₂) α m =
      MVSeqMorphism.id (simplicialMVSeq K₁ K₂ α m) :=
  MVSeqMorphism.ofComplexMaps_eq_id (constrainedInclusionChainMap_rfl (K₁ ⊓ K₂) α m)
    (constrainedInclusionChainMap_rfl K₁ α m) (constrainedInclusionChainMap_rfl K₂ α m)
    (constrainedInclusionChainMap_rfl (K₁ ⊔ K₂) α m)
/-- Transitivity of `simplicialInclusionMVMorphism` with respect to subcomplex inclusions. -/
theorem simplicialInclusionMVMorphism_trans {K₁ K₂ K₁' K₂' K₁'' K₂'' :
    PreAbstractSimplicialComplex V} (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂') (h₁' : K₁' ≤ K₁'')
    (h₂' : K₂' ≤ K₂'') {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    simplicialInclusionMVMorphism (h₁.trans h₁') (h₂.trans h₂') α m =
      (simplicialInclusionMVMorphism h₁' h₂' α m).comp
        (simplicialInclusionMVMorphism h₁ h₂ α m) := by
  unfold simplicialInclusionMVMorphism; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedInclusionChainMap_trans (inf_le_inf h₁ h₂) (inf_le_inf h₁' h₂') α m)
    (constrainedInclusionChainMap_trans h₁ h₁' α m) (constrainedInclusionChainMap_trans h₂ h₂' α m)
    (constrainedInclusionChainMap_trans (sup_le_sup h₁ h₂) (sup_le_sup h₁' h₂') α m)
/-- Naturality of `simplicialInclusionMVMorphism` with `simplicialEvenMVMorphism`. -/
theorem simplicialInclusionMVMorphism_comp_evenMVMorphism
    {K₁ K₂ K₁' K₂' : PreAbstractSimplicialComplex V} (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂') {t s : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m - 2 * (s : ℤ) = m') :
    (simplicialInclusionMVMorphism h₁ h₂ α m').comp (simplicialEvenMVMorphism K₁ K₂ α β hm) =
      (simplicialEvenMVMorphism K₁' K₂' α β hm).comp (simplicialInclusionMVMorphism h₁ h₂ α m) := by
  unfold simplicialInclusionMVMorphism simplicialEvenMVMorphism
  rw [MVSeqMorphism.ofComplexMaps_comp, MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (inclusion_comp_evenChainMap (inf_le_inf h₁ h₂) α β hm).symm
    (inclusion_comp_evenChainMap h₁ α β hm).symm (inclusion_comp_evenChainMap h₂ α β hm).symm
    (inclusion_comp_evenChainMap (sup_le_sup h₁ h₂) α β hm).symm
/-- Naturality of `simplicialInclusionMVMorphism` with `simplicialBijectionMVMorphism`. -/
theorem simplicialInclusionMVMorphism_comp_bijectionMVMorphism
    {K₁ K₂ J₁ J₂ : PreAbstractSimplicialComplex V}
    {K₁' K₂' J₁' J₂' : PreAbstractSimplicialComplex V'}
    (h₁ : K₁ ≤ J₁) (h₂ : K₂ ≤ J₂) (h₁' : K₁' ≤ J₁') (h₂' : K₂' ≤ J₂')
    (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂') (hφ : ⇑φ₁ = ⇑φ₂)
    (hbij : Function.Bijective φ₁) (ψ₁ : SimplicialMap J₁ J₁') (ψ₂ : SimplicialMap J₂ J₂')
    (hψ : ⇑ψ₁ = ⇑ψ₂) (hbijψ : Function.Bijective ψ₁) (hφψ : ⇑φ₁ = ⇑ψ₁) {t : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) α = α')
    (hαψ : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) α = α') (m : ℤ) :
    (simplicialInclusionMVMorphism h₁' h₂' α' m).comp
        (simplicialBijectionMVMorphism φ₁ φ₂ hφ hbij hα m) =
      (simplicialBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hαψ m).comp
        (simplicialInclusionMVMorphism h₁ h₂ α m) := by
  unfold simplicialInclusionMVMorphism
  rw [MVSeqMorphism.ofComplexMaps_comp, MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (inclusion_comp_simplicialChainMap (inf_le_inf h₁ h₂) (inf_le_inf h₁' h₂') _ _ _ _
      (by simp [hφψ]) _ _ m).symm
    (inclusion_comp_simplicialChainMap h₁ h₁' φ₁ hbij ψ₁ hbijψ hφψ hα hαψ m).symm
    (inclusion_comp_simplicialChainMap h₂ h₂' φ₂ _ ψ₂ _ (hφ.symm.trans (hφψ.trans hψ)) _ _ m).symm
    (inclusion_comp_simplicialChainMap (sup_le_sup h₁ h₂) (sup_le_sup h₁' h₂') _ _ _ _
      (by simp [hφψ]) _ _ m).symm

/-- Morphism of independence Mayer–Vietoris sequences from inclusions `L₁ ≤ L₁'`, `L₂ ≤ L₂'`. -/
def independenceInclusionMVMorphism {L₁ L₂ L₁' L₂' : IndependenceHypergraph V}
    (h₁ : L₁ ≤ L₁') (h₂ : L₂ ≤ L₂') {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    IndependenceMVMorphism L₁ L₂ ω m L₁' L₂' ω m :=
  MVSeqMorphism.ofComplexMaps (constrainedInclusionCochainMap (inf_le_inf h₁ h₂) ω m)
    (constrainedInclusionCochainMap h₁ ω m) (constrainedInclusionCochainMap h₂ ω m)
    (constrainedInclusionCochainMap (sup_le_sup h₁ h₂) ω m)
    (by rw [← constrainedInclusionCochainMap_trans, ← constrainedInclusionCochainMap_trans])
    (by rw [← constrainedInclusionCochainMap_trans, ← constrainedInclusionCochainMap_trans])
    (by rw [← constrainedInclusionCochainMap_trans, ← constrainedInclusionCochainMap_trans])
    (by rw [← constrainedInclusionCochainMap_trans, ← constrainedInclusionCochainMap_trans])
@[simp] theorem independenceInclusionMVMorphism_rfl (L₁ L₂ : IndependenceHypergraph V)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    independenceInclusionMVMorphism (le_refl L₁) (le_refl L₂) ω m =
      MVSeqMorphism.id (independenceMVSeq L₁ L₂ ω m) :=
  MVSeqMorphism.ofComplexMaps_eq_id (constrainedInclusionCochainMap_rfl (L₁ ⊓ L₂) ω m)
    (constrainedInclusionCochainMap_rfl L₁ ω m) (constrainedInclusionCochainMap_rfl L₂ ω m)
    (constrainedInclusionCochainMap_rfl (L₁ ⊔ L₂) ω m)
/-- Transitivity of `independenceInclusionMVMorphism` with respect to inclusions. -/
theorem independenceInclusionMVMorphism_trans {L₁ L₂ L₁' L₂' L₁'' L₂'' : IndependenceHypergraph V}
    (h₁ : L₁ ≤ L₁') (h₂ : L₂ ≤ L₂') (h₁' : L₁' ≤ L₁'') (h₂' : L₂' ≤ L₂'') {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    independenceInclusionMVMorphism (h₁.trans h₁') (h₂.trans h₂') ω m =
      (independenceInclusionMVMorphism h₁' h₂' ω m).comp
        (independenceInclusionMVMorphism h₁ h₂ ω m) := by
  unfold independenceInclusionMVMorphism; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (constrainedInclusionCochainMap_trans (inf_le_inf h₁ h₂) (inf_le_inf h₁' h₂') ω m)
    (constrainedInclusionCochainMap_trans h₁ h₁' ω m)
    (constrainedInclusionCochainMap_trans h₂ h₂' ω m)
    (constrainedInclusionCochainMap_trans (sup_le_sup h₁ h₂) (sup_le_sup h₁' h₂') ω m)
/-- Naturality of `independenceInclusionMVMorphism` with `independenceEvenMVMorphism`. -/
theorem independenceInclusionMVMorphism_comp_evenMVMorphism
    {L₁ L₂ L₁' L₂' : IndependenceHypergraph V} (h₁ : L₁ ≤ L₁') (h₂ : L₂ ≤ L₂') {t s : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m + 2 * (s : ℤ) = m') :
    (independenceInclusionMVMorphism h₁ h₂ ω m').comp (independenceEvenMVMorphism L₁ L₂ ω μ hm) =
      (independenceEvenMVMorphism L₁' L₂' ω μ hm).comp
        (independenceInclusionMVMorphism h₁ h₂ ω m) := by
  unfold independenceInclusionMVMorphism independenceEvenMVMorphism
  rw [MVSeqMorphism.ofComplexMaps_comp, MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (inclusion_comp_evenCochainMap (inf_le_inf h₁ h₂) ω μ hm).symm
    (inclusion_comp_evenCochainMap h₁ ω μ hm).symm (inclusion_comp_evenCochainMap h₂ ω μ hm).symm
    (inclusion_comp_evenCochainMap (sup_le_sup h₁ h₂) ω μ hm).symm
/-- Naturality of `independenceInclusionMVMorphism` with `independenceBijectionMVMorphism`. -/
theorem independenceInclusionMVMorphism_comp_bijectionMVMorphism
    {L₁ L₂ M₁ M₂ : IndependenceHypergraph V} {L₁' L₂' M₁' M₂' : IndependenceHypergraph V'}
    (h₁ : L₁ ≤ M₁) (h₂ : L₂ ≤ M₂) (h₁' : L₁' ≤ M₁') (h₂' : L₂' ≤ M₂')
    (φ₁ : Hom L₁ L₁') (φ₂ : Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂) (hbij : Function.Bijective φ₁)
    (ψ₁ : Hom M₁ M₁') (ψ₂ : Hom M₂ M₂') (hψ : ⇑ψ₁ = ⇑ψ₂) (hbijψ : Function.Bijective ψ₁)
    (hφψ : ⇑φ₁ = ⇑ψ₁) {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) ω = ω')
    (hωψ : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) ω = ω') (m : ℤ) :
    (independenceInclusionMVMorphism h₁' h₂' ω' m).comp
        (independenceBijectionMVMorphism φ₁ φ₂ hφ hbij hω m) =
      (independenceBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hωψ m).comp
        (independenceInclusionMVMorphism h₁ h₂ ω m) := by
  unfold independenceInclusionMVMorphism
  rw [MVSeqMorphism.ofComplexMaps_comp, MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (inclusion_comp_independenceCochainMap (inf_le_inf h₁ h₂) (inf_le_inf h₁' h₂') _ _ _ _
      (by simp [hφψ]) _ _ m).symm
    (inclusion_comp_independenceCochainMap h₁ h₁' φ₁ hbij ψ₁ hbijψ hφψ hω hωψ m).symm
    (inclusion_comp_independenceCochainMap h₂ h₂' φ₂ _ ψ₂ _ (hφ.symm.trans (hφψ.trans hψ)) _ _
      m).symm (inclusion_comp_independenceCochainMap (sup_le_sup h₁ h₂) (sup_le_sup h₁' h₂') _ _ _
      _ (by simp [hφψ]) _ _ m).symm
/-- **Proposition 4.4(1)**: canonical lower-to-upper homology MV morphism. -/
abbrev hypergraphLowerToUpperMVMorphism (H₁ H₂ : Hypergraph V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :=
  simplicialInclusionMVMorphism (lowerSimplicial_le_upperSimplicial H₁)
    (lowerSimplicial_le_upperSimplicial H₂) α m
/-- **Proposition 4.4(2)**: canonical lower-to-upper cohomology MV map. -/
abbrev hypergraphLowerToUpperCohomologyMVMorphism (H₁ H₂ : Hypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :=
  independenceInclusionMVMorphism (lowerIndependence_le_upperIndependence H₁)
    (lowerIndependence_le_upperIndependence H₂) ω m
end Proposition44
/-! ### 3. Hypergraph Mayer–Vietoris Morphisms and Theorem 4.5 (Main Result II) -/
section Theorem45
universe u v

/-- A morphism of hypergraph constrained homology Mayer–Vietoris sequences (`\label{eq-5.98aq2}`,
lines 1539–1562), commuting with `hypergraphLowerToUpperMVMorphism`. -/
@[ext] structure HypergraphMVMorphism {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R] (H₁ H₂ : Hypergraph V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (H₁' H₂' : Hypergraph V') {t' : ℕ}
    (α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)) (m' : ℤ) where
  /-- Induced morphism on lower-simplicial Mayer–Vietoris sequences. -/
  lowerHom : SimplicialMVMorphism (lowerSimplicial H₁) (lowerSimplicial H₂) α m
    (lowerSimplicial H₁') (lowerSimplicial H₂') α' m'
  /-- Induced morphism on upper-simplicial Mayer–Vietoris sequences. -/
  upperHom : SimplicialMVMorphism (upperSimplicial H₁) (upperSimplicial H₂) α m
    (upperSimplicial H₁') (upperSimplicial H₂') α' m'
  /-- Commutative square `(\ref{eq-5.98aq2})` with `hypergraphLowerToUpperMVMorphism`. -/
  comm : (hypergraphLowerToUpperMVMorphism H₁' H₂' α' m').comp lowerHom =
    upperHom.comp (hypergraphLowerToUpperMVMorphism H₁ H₂ α m)

namespace HypergraphMVMorphism
variable {V V' V'' V''' : Type u} {R : Type v}
  [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [LinearOrder V'''] [CommRing R]
/-- Identity morphism on a hypergraph constrained homology Mayer–Vietoris pair. -/
def id (H₁ H₂ : Hypergraph V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    HypergraphMVMorphism H₁ H₂ α m H₁ H₂ α m :=
  ⟨MVSeqMorphism.id _, MVSeqMorphism.id _, by rw [MVSeqMorphism.comp_id, MVSeqMorphism.id_comp]⟩
/-- Composition of `HypergraphMVMorphism`s. -/
def comp {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {H₁'' H₂'' : Hypergraph V''}
    {t t' t'' : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)}
    {α'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)} {m m' m'' : ℤ}
    (Ψ : HypergraphMVMorphism H₁' H₂' α' m' H₁'' H₂'' α'' m'')
    (Φ : HypergraphMVMorphism H₁ H₂ α m H₁' H₂' α' m') :
    HypergraphMVMorphism H₁ H₂ α m H₁'' H₂'' α'' m'' :=
  ⟨Ψ.lowerHom.comp Φ.lowerHom, Ψ.upperHom.comp Φ.upperHom, by
    rw [← MVSeqMorphism.comp_assoc, Ψ.comm, MVSeqMorphism.comp_assoc, Φ.comm,
      ← MVSeqMorphism.comp_assoc]⟩
@[simp] theorem comp_id {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {t t' : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : HypergraphMVMorphism H₁ H₂ α m H₁' H₂' α' m') :
    Φ.comp (HypergraphMVMorphism.id H₁ H₂ α m) = Φ := by ext : 1 <;> exact MVSeqMorphism.comp_id _
@[simp] theorem id_comp {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {t t' : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : HypergraphMVMorphism H₁ H₂ α m H₁' H₂' α' m') :
    (HypergraphMVMorphism.id H₁' H₂' α' m').comp Φ = Φ := by
  ext : 1 <;> exact MVSeqMorphism.id_comp _
/-- Associativity of `HypergraphMVMorphism.comp`. -/
theorem comp_assoc {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {H₁'' H₂'' : Hypergraph V''}
    {H₁''' H₂''' : Hypergraph V'''} {t t' t'' t''' : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {α'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)}
    {α''' : ⋀[R]^(2 * t''' + 1) (V''' →₀ R)} {m m' m'' m''' : ℤ}
    (Χ : HypergraphMVMorphism H₁'' H₂'' α'' m'' H₁''' H₂''' α''' m''')
    (Ψ : HypergraphMVMorphism H₁' H₂' α' m' H₁'' H₂'' α'' m'')
    (Φ : HypergraphMVMorphism H₁ H₂ α m H₁' H₂' α' m') :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by ext : 1 <;> exact MVSeqMorphism.comp_assoc _ _ _
end HypergraphMVMorphism

/-- A morphism of hypergraph constrained cohomology Mayer–Vietoris sequences (`\label{eq-5.98aq5}`,
lines 1564–1589), commuting with `hypergraphLowerToUpperCohomologyMVMorphism`. -/
@[ext] structure HypergraphCohomologyMVMorphism {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R] (H₁ H₂ : Hypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (H₁' H₂' : Hypergraph V') {t' : ℕ}
    (ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)) (m' : ℤ) where
  /-- Induced morphism on lower-independence Mayer–Vietoris sequences. -/
  lowerHom : IndependenceMVMorphism (lowerIndependence H₁) (lowerIndependence H₂) ω m
    (lowerIndependence H₁') (lowerIndependence H₂') ω' m'
  /-- Induced morphism on upper-independence Mayer–Vietoris sequences. -/
  upperHom : IndependenceMVMorphism (upperIndependence H₁) (upperIndependence H₂) ω m
    (upperIndependence H₁') (upperIndependence H₂') ω' m'
  /-- Commutative square `(\ref{eq-5.98aq5})` with `hypergraphLowerToUpperCohomologyMVMorphism`. -/
  comm : (hypergraphLowerToUpperCohomologyMVMorphism H₁' H₂' ω' m').comp lowerHom =
    upperHom.comp (hypergraphLowerToUpperCohomologyMVMorphism H₁ H₂ ω m)

namespace HypergraphCohomologyMVMorphism
variable {V V' V'' V''' : Type u} {R : Type v}
  [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [LinearOrder V'''] [CommRing R]
/-- Identity morphism on a hypergraph constrained cohomology Mayer–Vietoris pair. -/
def id (H₁ H₂ : Hypergraph V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁ H₂ ω m :=
  ⟨MVSeqMorphism.id _, MVSeqMorphism.id _, by rw [MVSeqMorphism.comp_id, MVSeqMorphism.id_comp]⟩
/-- Composition of `HypergraphCohomologyMVMorphism`s. -/
def comp {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {H₁'' H₂'' : Hypergraph V''}
    {t t' t'' : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)}
    {ω'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)} {m m' m'' : ℤ}
    (Ψ : HypergraphCohomologyMVMorphism H₁' H₂' ω' m' H₁'' H₂'' ω'' m'')
    (Φ : HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁' H₂' ω' m') :
    HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁'' H₂'' ω'' m'' :=
  ⟨Ψ.lowerHom.comp Φ.lowerHom, Ψ.upperHom.comp Φ.upperHom, by
    rw [← MVSeqMorphism.comp_assoc, Ψ.comm, MVSeqMorphism.comp_assoc, Φ.comm,
      ← MVSeqMorphism.comp_assoc]⟩
@[simp] theorem comp_id {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {t t' : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁' H₂' ω' m') :
    Φ.comp (HypergraphCohomologyMVMorphism.id H₁ H₂ ω m) = Φ := by
  ext : 1 <;> exact MVSeqMorphism.comp_id _
@[simp] theorem id_comp {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {t t' : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁' H₂' ω' m') :
    (HypergraphCohomologyMVMorphism.id H₁' H₂' ω' m').comp Φ = Φ := by
  ext : 1 <;> exact MVSeqMorphism.id_comp _
/-- Associativity of `HypergraphCohomologyMVMorphism.comp`. -/
theorem comp_assoc {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {H₁'' H₂'' : Hypergraph V''}
    {H₁''' H₂''' : Hypergraph V'''} {t t' t'' t''' : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {ω'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)}
    {ω''' : ⋀[R]^(2 * t''' + 1) (V''' →₀ R)} {m m' m'' m''' : ℤ}
    (Χ : HypergraphCohomologyMVMorphism H₁'' H₂'' ω'' m'' H₁''' H₂''' ω''' m''')
    (Ψ : HypergraphCohomologyMVMorphism H₁' H₂' ω' m' H₁'' H₂'' ω'' m'')
    (Φ : HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁' H₂' ω' m') :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by ext : 1 <;> exact MVSeqMorphism.comp_assoc _ _ _
end HypergraphCohomologyMVMorphism

section MainResultII
variable {V V' V'' : Type u} {R : Type v}
  [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [CommRing R]

private lemma simplicialBijectionMVMorphism_congr {K₁ K₂ : PreAbstractSimplicialComplex V}
    {K₁' K₂' : PreAbstractSimplicialComplex V'} {φ₁ ψ₁ : SimplicialMap K₁ K₁'}
    {φ₂ ψ₂ : SimplicialMap K₂ K₂'} (h₁ : φ₁ = ψ₁) (h₂ : φ₂ = ψ₂) {hφ : ⇑φ₁ = ⇑φ₂} {hψ : ⇑ψ₁ = ⇑ψ₂}
    {hbijφ : Function.Bijective φ₁} {hbijψ : Function.Bijective ψ₁} {t : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {hαφ : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbijφ) (2 * t + 1) α = α'}
    {hαψ : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) α = α'} (m : ℤ) :
    simplicialBijectionMVMorphism φ₁ φ₂ hφ hbijφ hαφ m =
      simplicialBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hαψ m := by subst h₁; subst h₂; rfl
private lemma independenceBijectionMVMorphism_congr {L₁ L₂ : IndependenceHypergraph V}
    {L₁' L₂' : IndependenceHypergraph V'} {φ₁ ψ₁ : Hom L₁ L₁'} {φ₂ ψ₂ : Hom L₂ L₂'}
    (h₁ : φ₁ = ψ₁) (h₂ : φ₂ = ψ₂) {hφ : ⇑φ₁ = ⇑φ₂} {hψ : ⇑ψ₁ = ⇑ψ₂}
    {hbijφ : Function.Bijective φ₁} {hbijψ : Function.Bijective ψ₁} {t : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {hωφ : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbijφ) (2 * t + 1) ω = ω'}
    {hωψ : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) ω = ω'} (m : ℤ) :
    independenceBijectionMVMorphism φ₁ φ₂ hφ hbijφ hωφ m =
      independenceBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hωψ m := by subst h₁; subst h₂; rfl

/-- **Theorem 4.5(1)** (`\label{pr-5.829a}`, lines 1598–1601 & 1614–1623): `HypergraphMVMorphism`
induced by hypergraph morphisms sharing a bijective vertex map. -/
def hypergraphBijectionMVMorphism {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'}
    (φ₁ : HypergraphHom H₁ H₁') (φ₂ : HypergraphHom H₂ H₂') (hφ : ⇑φ₁ = ⇑φ₂)
    (hbij : Function.Bijective φ₁) {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) α = α') (m : ℤ) :
    HypergraphMVMorphism H₁ H₂ α m H₁' H₂' α' m where
  lowerHom := simplicialBijectionMVMorphism φ₁.lowerSimplicial φ₂.lowerSimplicial
    (by rw [HypergraphHom.coe_lowerSimplicial, HypergraphHom.coe_lowerSimplicial]; exact hφ)
    (by rw [HypergraphHom.coe_lowerSimplicial]; exact hbij)
    ((extPowerEquivOfBijective_congr _ hbij (HypergraphHom.coe_lowerSimplicial φ₁) _ α).trans hα) m
  upperHom := simplicialBijectionMVMorphism φ₁.upperSimplicial φ₂.upperSimplicial
    (by rw [HypergraphHom.coe_upperSimplicial, HypergraphHom.coe_upperSimplicial]; exact hφ)
    (by rw [HypergraphHom.coe_upperSimplicial]; exact hbij)
    ((extPowerEquivOfBijective_congr _ hbij (HypergraphHom.coe_upperSimplicial φ₁) _ α).trans hα) m
  comm := simplicialInclusionMVMorphism_comp_bijectionMVMorphism _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [HypergraphHom.coe_lowerSimplicial, HypergraphHom.coe_upperSimplicial]) _ _ m
@[simp] theorem hypergraphBijectionMVMorphism_id (H₁ H₂ : Hypergraph V)
    (hφ : ⇑(HypergraphHom.id H₁) = ⇑(HypergraphHom.id H₂))
    (hbij : Function.Bijective (HypergraphHom.id H₁)) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective _ hbij) (2 * t + 1) α = α) (m : ℤ) :
    hypergraphBijectionMVMorphism (.id H₁) (.id H₂) hφ hbij hα m =
      HypergraphMVMorphism.id H₁ H₂ α m := by
  ext : 1
  · exact (simplicialBijectionMVMorphism_congr (HypergraphHom.lowerSimplicial_id H₁)
      (HypergraphHom.lowerSimplicial_id H₂) (hφ := _) (hψ := by simp) (hbijφ := _)
      (hbijψ := by rw [SimplicialMap.coe_id]; exact Function.bijective_id) (hαφ := _)
      (hαψ := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [SimplicialMap.id_apply]) _ _ α)
      m).trans (simplicialBijectionMVMorphism_id _ _ _ _ α _ m)
  · exact (simplicialBijectionMVMorphism_congr (HypergraphHom.upperSimplicial_id H₁)
      (HypergraphHom.upperSimplicial_id H₂) (hφ := _) (hψ := by simp) (hbijφ := _)
      (hbijψ := by rw [SimplicialMap.coe_id]; exact Function.bijective_id) (hαφ := _)
      (hαψ := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [SimplicialMap.id_apply]) _ _ α)
      m).trans (simplicialBijectionMVMorphism_id _ _ _ _ α _ m)
/-- Composition functoriality of `hypergraphBijectionMVMorphism` (Theorem 4.5(1)). -/
theorem hypergraphBijectionMVMorphism_comp {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'}
    {H₁'' H₂'' : Hypergraph V''} (ψ₁ : HypergraphHom H₁' H₁'') (ψ₂ : HypergraphHom H₂' H₂'')
    (hψ : ⇑ψ₁ = ⇑ψ₂) (hbijψ : Function.Bijective ψ₁) (φ₁ : HypergraphHom H₁ H₁')
    (φ₂ : HypergraphHom H₂ H₂') (hφ : ⇑φ₁ = ⇑φ₂) (hbijφ : Function.Bijective φ₁) {t : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {α'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbijφ) (2 * t + 1) α = α')
    (hα' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) α' = α'')
    (hα'' : extPowerEquivOfEquiv R (Equiv.ofBijective (ψ₁.comp φ₁)
      (by rw [HypergraphHom.coe_comp]; exact hbijψ.comp hbijφ)) (2 * t + 1) α = α'') (m : ℤ) :
    (hypergraphBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hα' m).comp
        (hypergraphBijectionMVMorphism φ₁ φ₂ hφ hbijφ hα m) =
      hypergraphBijectionMVMorphism (ψ₁.comp φ₁) (ψ₂.comp φ₂)
        (by ext v; simp [congrFun hψ, congrFun hφ]) _ hα'' m := by
  ext : 1
  · exact (simplicialBijectionMVMorphism_comp _ _ _ _ _ _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ _ (by ext v; simp) _ α).trans hα'') m).trans
      (simplicialBijectionMVMorphism_congr (HypergraphHom.lowerSimplicial_comp ψ₁ φ₁).symm
        (HypergraphHom.lowerSimplicial_comp ψ₂ φ₂).symm m)
  · exact (simplicialBijectionMVMorphism_comp _ _ _ _ _ _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ _ (by ext v; simp) _ α).trans hα'') m).trans
      (simplicialBijectionMVMorphism_congr (HypergraphHom.upperSimplicial_comp ψ₁ φ₁).symm
        (HypergraphHom.upperSimplicial_comp ψ₂ φ₂).symm m)

/-- **Theorem 4.5(1)** (`\label{eq-5.2vla1}`, lines 1592–1601): morphism $\beta_*$ of hypergraph
constrained homology Mayer–Vietoris sequences induced by an even exterior element $\beta$. -/
def hypergraphEvenMVMorphism (H₁ H₂ : Hypergraph V) {t s : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (β : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') :
    HypergraphMVMorphism H₁ H₂ α m H₁ H₂ α m' :=
  ⟨simplicialEvenMVMorphism (lowerSimplicial H₁) (lowerSimplicial H₂) α β hm,
    simplicialEvenMVMorphism (upperSimplicial H₁) (upperSimplicial H₂) α β hm,
    simplicialInclusionMVMorphism_comp_evenMVMorphism _ _ α β hm⟩
@[simp] theorem hypergraphEvenMVMorphism_one (H₁ H₂ : Hypergraph V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (hm : m - 2 * ((0 : ℕ) : ℤ) = m) :
    hypergraphEvenMVMorphism H₁ H₂ α (evenExtOne R (V →₀ R)) hm =
      HypergraphMVMorphism.id H₁ H₂ α m := by
  ext : 1 <;> exact simplicialEvenMVMorphism_one _ _ α m hm
/-- **Theorem 4.5(1)**: $(\beta_2)_* \circ (\beta_1)_* =
(\beta_1 \wedge \beta_2)_*$ on `HypergraphMVMorphism`. -/
theorem hypergraphEvenMVMorphism_comp (H₁ H₂ : Hypergraph V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₁ : m - 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ - 2 * (s₂ : ℤ) = m₂)
    (hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (hypergraphEvenMVMorphism H₁ H₂ α β₂ hm₂).comp (hypergraphEvenMVMorphism H₁ H₂ α β₁ hm₁) =
      hypergraphEvenMVMorphism H₁ H₂ α (evenExtMul β₁ β₂) hm₁₂ := by
  ext : 1 <;> exact simplicialEvenMVMorphism_comp _ _ α β₁ β₂ hm₁ hm₂ hm₁₂
/-- **Theorem 4.5(1)**: $(\beta_1)_* \circ (\beta_2)_* =
(\beta_1 \wedge \beta_2)_*$ on `HypergraphMVMorphism`. -/
theorem hypergraphEvenMVMorphism_comp_swap (H₁ H₂ : Hypergraph V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₂ : m - 2 * (s₂ : ℤ) = m₁) (hm₁ : m₁ - 2 * (s₁ : ℤ) = m₂)
    (hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (hypergraphEvenMVMorphism H₁ H₂ α β₁ hm₁).comp (hypergraphEvenMVMorphism H₁ H₂ α β₂ hm₂) =
      hypergraphEvenMVMorphism H₁ H₂ α (evenExtMul β₁ β₂) hm₁₂ := by
  ext : 1 <;> exact simplicialEvenMVMorphism_comp_swap _ _ α β₁ β₂ hm₂ hm₁ hm₁₂
/-- **Theorem 4.5(1)**: $(\beta_2)_* \circ (\beta_1)_* =
(\beta_1)_* \circ (\beta_2)_*$ on `HypergraphMVMorphism`. -/
theorem hypergraphEvenMVMorphism_comm (H₁ H₂ : Hypergraph V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ m' : ℤ} (hm₁ : m - 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ - 2 * (s₂ : ℤ) = m')
    (hm₂' : m - 2 * (s₂ : ℤ) = m₂) (hm₁' : m₂ - 2 * (s₁ : ℤ) = m') :
    (hypergraphEvenMVMorphism H₁ H₂ α β₂ hm₂).comp (hypergraphEvenMVMorphism H₁ H₂ α β₁ hm₁) =
      (hypergraphEvenMVMorphism H₁ H₂ α β₁ hm₁').comp
        (hypergraphEvenMVMorphism H₁ H₂ α β₂ hm₂') := by
  ext : 1 <;> exact simplicialEvenMVMorphism_comm _ _ α β₁ β₂ hm₁ hm₂ hm₂' hm₁'
/-- **Theorem 4.5(1)** (`\label{pr-5.829a}`, lines 1599–1623): naturality of
`hypergraphEvenMVMorphism` with respect to `hypergraphBijectionMVMorphism`. -/
theorem hypergraphBijectionMVMorphism_comp_evenMVMorphism
    {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} (φ₁ : HypergraphHom H₁ H₁')
    (φ₂ : HypergraphHom H₂ H₂') (hφ : ⇑φ₁ = ⇑φ₂) (hbij : Function.Bijective φ₁) {t s : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) α = α')
    {β : ⋀[R]^(2 * s) (V →₀ R)} {β' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hβ : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * s) β = β') {m m' : ℤ}
    (hm : m - 2 * (s : ℤ) = m') :
    (hypergraphBijectionMVMorphism φ₁ φ₂ hφ hbij hα m').comp
        (hypergraphEvenMVMorphism H₁ H₂ α β hm) =
      (hypergraphEvenMVMorphism H₁' H₂' α' β' hm).comp
        (hypergraphBijectionMVMorphism φ₁ φ₂ hφ hbij hα m) := by
  ext : 1
  · exact simplicialBijectionMVMorphism_comp_evenMVMorphism _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ hbij (HypergraphHom.coe_lowerSimplicial φ₁) _ β).trans hβ)
      hm
  · exact simplicialBijectionMVMorphism_comp_evenMVMorphism _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ hbij (HypergraphHom.coe_upperSimplicial φ₁) _ β).trans hβ)
      hm

/-- **Theorem 4.5(2)** (`\label{pr-5.829a}`, lines 1602–1611 & 1644–1653):
`HypergraphCohomologyMVMorphism` induced by hypergraph morphisms sharing a bijective vertex map. -/
def hypergraphBijectionCohomologyMVMorphism {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'}
    (φ₁ : HypergraphHom H₁ H₁') (φ₂ : HypergraphHom H₂ H₂') (hφ : ⇑φ₁ = ⇑φ₂)
    (hbij : Function.Bijective φ₁) {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) ω = ω') (m : ℤ) :
    HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁' H₂' ω' m where
  lowerHom := independenceBijectionMVMorphism (φ₁.lowerIndependence hbij)
    (φ₂.lowerIndependence (hφ ▸ hbij))
    (by rw [HypergraphHom.coe_lowerIndependence, HypergraphHom.coe_lowerIndependence]; exact hφ)
    (by rw [HypergraphHom.coe_lowerIndependence]; exact hbij)
    ((extPowerEquivOfBijective_congr _ hbij
      (HypergraphHom.coe_lowerIndependence φ₁ hbij) _ ω).trans hω) m
  upperHom := independenceBijectionMVMorphism φ₁.upperIndependence φ₂.upperIndependence
    (by rw [HypergraphHom.coe_upperIndependence, HypergraphHom.coe_upperIndependence]; exact hφ)
    (by rw [HypergraphHom.coe_upperIndependence]; exact hbij)
    ((extPowerEquivOfBijective_congr _ hbij (HypergraphHom.coe_upperIndependence φ₁) _ ω).trans hω)
    m
  comm := independenceInclusionMVMorphism_comp_bijectionMVMorphism _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [HypergraphHom.coe_lowerIndependence, HypergraphHom.coe_upperIndependence]) _ _ m
@[simp] theorem hypergraphBijectionCohomologyMVMorphism_id (H₁ H₂ : Hypergraph V)
    (hφ : ⇑(HypergraphHom.id H₁) = ⇑(HypergraphHom.id H₂))
    (hbij : Function.Bijective (HypergraphHom.id H₁)) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective _ hbij) (2 * t + 1) ω = ω) (m : ℤ) :
    hypergraphBijectionCohomologyMVMorphism (.id H₁) (.id H₂) hφ hbij hω m =
      HypergraphCohomologyMVMorphism.id H₁ H₂ ω m := by
  ext : 1
  · exact (independenceBijectionMVMorphism_congr (HypergraphHom.lowerIndependence_id H₁)
      (HypergraphHom.lowerIndependence_id H₂) (hφ := _) (hψ := by simp) (hbijφ := _)
      (hbijψ := by rw [Hom.coe_id]; exact Function.bijective_id) (hωφ := _)
      (hωψ := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [Hom.id_apply]) _ _ ω) m).trans
      (independenceBijectionMVMorphism_id _ _ _ _ ω _ m)
  · exact (independenceBijectionMVMorphism_congr (HypergraphHom.upperIndependence_id H₁)
      (HypergraphHom.upperIndependence_id H₂) (hφ := _) (hψ := by simp) (hbijφ := _)
      (hbijψ := by rw [Hom.coe_id]; exact Function.bijective_id) (hωφ := _)
      (hωψ := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [Hom.id_apply]) _ _ ω) m).trans
      (independenceBijectionMVMorphism_id _ _ _ _ ω _ m)
/-- Composition functoriality of `hypergraphBijectionCohomologyMVMorphism` (Theorem 4.5(2)). -/
theorem hypergraphBijectionCohomologyMVMorphism_comp
    {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} {H₁'' H₂'' : Hypergraph V''}
    (ψ₁ : HypergraphHom H₁' H₁'') (ψ₂ : HypergraphHom H₂' H₂'') (hψ : ⇑ψ₁ = ⇑ψ₂)
    (hbijψ : Function.Bijective ψ₁) (φ₁ : HypergraphHom H₁ H₁') (φ₂ : HypergraphHom H₂ H₂')
    (hφ : ⇑φ₁ = ⇑φ₂) (hbijφ : Function.Bijective φ₁) {t : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {ω'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbijφ) (2 * t + 1) ω = ω')
    (hω' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) ω' = ω'')
    (hω'' : extPowerEquivOfEquiv R (Equiv.ofBijective (ψ₁.comp φ₁)
      (by rw [HypergraphHom.coe_comp]; exact hbijψ.comp hbijφ)) (2 * t + 1) ω = ω'') (m : ℤ) :
    (hypergraphBijectionCohomologyMVMorphism ψ₁ ψ₂ hψ hbijψ hω' m).comp
        (hypergraphBijectionCohomologyMVMorphism φ₁ φ₂ hφ hbijφ hω m) =
      hypergraphBijectionCohomologyMVMorphism (ψ₁.comp φ₁) (ψ₂.comp φ₂)
        (by ext v; simp [congrFun hψ, congrFun hφ]) _ hω'' m := by
  ext : 1
  · exact (independenceBijectionMVMorphism_comp _ _ _ _ _ _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ _ (by ext v; simp) _ ω).trans hω'') m).trans
      (independenceBijectionMVMorphism_congr
        (HypergraphHom.lowerIndependence_comp ψ₁ φ₁ hbijψ hbijφ).symm
        (HypergraphHom.lowerIndependence_comp ψ₂ φ₂ (hψ ▸ hbijψ) (hφ ▸ hbijφ)).symm m)
  · exact (independenceBijectionMVMorphism_comp _ _ _ _ _ _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ _ (by ext v; simp) _ ω).trans hω'') m).trans
      (independenceBijectionMVMorphism_congr (HypergraphHom.upperIndependence_comp ψ₁ φ₁).symm
        (HypergraphHom.upperIndependence_comp ψ₂ φ₂).symm m)

/-- **Theorem 4.5(2)** (`\label{eq-5.2vla2}`, lines 1602–1611): morphism $\mu_*$ of hypergraph
constrained cohomology Mayer–Vietoris sequences induced by an even exterior element $\mu$. -/
def hypergraphEvenCohomologyMVMorphism (H₁ H₂ : Hypergraph V) {t s : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m + 2 * (s : ℤ) = m') : HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁ H₂ ω m' :=
  ⟨independenceEvenMVMorphism (lowerIndependence H₁) (lowerIndependence H₂) ω μ hm,
    independenceEvenMVMorphism (upperIndependence H₁) (upperIndependence H₂) ω μ hm,
    independenceInclusionMVMorphism_comp_evenMVMorphism _ _ ω μ hm⟩
@[simp] theorem hypergraphEvenCohomologyMVMorphism_one (H₁ H₂ : Hypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (hm : m + 2 * ((0 : ℕ) : ℤ) = m) :
    hypergraphEvenCohomologyMVMorphism H₁ H₂ ω (evenExtOne R (V →₀ R)) hm =
      HypergraphCohomologyMVMorphism.id H₁ H₂ ω m := by
  ext : 1 <;> exact independenceEvenMVMorphism_one _ _ ω m hm
/-- **Theorem 4.5(2)**: $(\mu_2)_* \circ (\mu_1)_* =
(\mu_1 \wedge \mu_2)_*$ on `HypergraphCohomologyMVMorphism`. -/
theorem hypergraphEvenCohomologyMVMorphism_comp (H₁ H₂ : Hypergraph V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₁ : m + 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ + 2 * (s₂ : ℤ) = m₂)
    (hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₂ hm₂).comp
        (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₁ hm₁) =
      hypergraphEvenCohomologyMVMorphism H₁ H₂ ω (evenExtMul μ₁ μ₂) hm₁₂ := by
  ext : 1 <;> exact independenceEvenMVMorphism_comp _ _ ω μ₁ μ₂ hm₁ hm₂ hm₁₂
/-- **Theorem 4.5(2)**: $(\mu_1)_* \circ (\mu_2)_* =
(\mu_1 \wedge \mu_2)_*$ on `HypergraphCohomologyMVMorphism`. -/
theorem hypergraphEvenCohomologyMVMorphism_comp_swap (H₁ H₂ : Hypergraph V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₂ : m + 2 * (s₂ : ℤ) = m₁) (hm₁ : m₁ + 2 * (s₁ : ℤ) = m₂)
    (hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₁ hm₁).comp
        (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₂ hm₂) =
      hypergraphEvenCohomologyMVMorphism H₁ H₂ ω (evenExtMul μ₁ μ₂) hm₁₂ := by
  ext : 1 <;> exact independenceEvenMVMorphism_comp_swap _ _ ω μ₁ μ₂ hm₂ hm₁ hm₁₂
/-- **Theorem 4.5(2)**: $(\mu_2)_* \circ (\mu_1)_* =
(\mu_1)_* \circ (\mu_2)_*$ on `HypergraphCohomologyMVMorphism`. -/
theorem hypergraphEvenCohomologyMVMorphism_comm (H₁ H₂ : Hypergraph V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ m' : ℤ} (hm₁ : m + 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ + 2 * (s₂ : ℤ) = m')
    (hm₂' : m + 2 * (s₂ : ℤ) = m₂) (hm₁' : m₂ + 2 * (s₁ : ℤ) = m') :
    (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₂ hm₂).comp
        (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₁ hm₁) =
      (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₁ hm₁').comp
        (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ₂ hm₂') := by
  ext : 1 <;> exact independenceEvenMVMorphism_comm _ _ ω μ₁ μ₂ hm₁ hm₂ hm₂' hm₁'
/-- **Theorem 4.5(2)** (`\label{pr-5.829a}`, lines 1609–1611 & 1644–1654): naturality of
`hypergraphEvenCohomologyMVMorphism` with respect to `hypergraphBijectionCohomologyMVMorphism`. -/
theorem hypergraphBijectionCohomologyMVMorphism_comp_evenMVMorphism
    {H₁ H₂ : Hypergraph V} {H₁' H₂' : Hypergraph V'} (φ₁ : HypergraphHom H₁ H₁')
    (φ₂ : HypergraphHom H₂ H₂') (hφ : ⇑φ₁ = ⇑φ₂) (hbij : Function.Bijective φ₁) {t s : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) ω = ω')
    {μ : ⋀[R]^(2 * s) (V →₀ R)} {μ' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hμ : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * s) μ = μ') {m m' : ℤ}
    (hm : m + 2 * (s : ℤ) = m') :
    (hypergraphBijectionCohomologyMVMorphism φ₁ φ₂ hφ hbij hω m').comp
        (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ hm) =
      (hypergraphEvenCohomologyMVMorphism H₁' H₂' ω' μ' hm).comp
        (hypergraphBijectionCohomologyMVMorphism φ₁ φ₂ hφ hbij hω m) := by
  ext : 1
  · exact independenceBijectionMVMorphism_comp_evenMVMorphism _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ hbij
        (HypergraphHom.coe_lowerIndependence φ₁ hbij) _ μ).trans hμ) hm
  · exact independenceBijectionMVMorphism_comp_evenMVMorphism _ _ _ _ _
      ((extPowerEquivOfBijective_congr _ hbij (HypergraphHom.coe_upperIndependence φ₁) _ μ).trans
        hμ) hm

end MainResultII
end Theorem45
end
end Papers.arxiv_2310_13449
end

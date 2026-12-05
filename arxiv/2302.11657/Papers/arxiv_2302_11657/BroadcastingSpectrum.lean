module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11657.TreeGibbs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Broadcasting with Random Matrices: Broadcasting Processes, Equivalence, and Spectrum

Formalization of the deterministic and random-matrix tree broadcasting models, Kesten–Stigum
thresholds, Appendix A indicator-vs-product spin-glass equivalence, the Section 2 tree
broadcasting-to-Gibbs bridge, and Appendix B Klein-four spectral reduction for the second-moment
tensor $\Xi$ from Efthymiou and Zampetakis, *"Broadcasting with Random Matrices"*
(`arXiv:2302.11657v1`).

## Main declarations

- **Section 1.1 & 1.2 (Broadcasting processes and Kesten–Stigum thresholds)**:
  `edgeBroadcastWeight`, `randomMatrixBroadcastMeasure`, `determBroadcastMeasure`,
  `sum_edgeBroadcastWeight_eq_one`, `isProbabilityMeasure_randomMatrixBroadcastMeasure`,
  `sphereCondLaw`, `DetermReconstruction`, `determDeltaKS`, `RandomMatrixReconstruction`,
  `matrixXi`, `orthoMarginalsSubspace`, `generalDeltaKS`.
- **Appendix A & Section 2 Bridge (`sec:IndProdEquiv`, `\eqref{def:SpinGlass}`)**:
  `prodSpinGlassGibbsMeasure`, `prodSpinGlassGibbsMeasure_eq_spinGlassGibbsMeasure`,
  `randomMatrixBroadcastMeasure_spinGlass_eq`.
- **Appendix B (`sec:KSMatrix`, `ob:LinearSpec`, `lem:CommuteEL`, `\eqref{eq:DeltaKSBPhi}`)**:
  `kleinFourMatrix`, `kleinFourEigenvalues`, `kleinFourEigenvector`,
  `kleinFourMatrix_mulVec_eigenvector`, `kleinFourMatrix_charpoly`,
  `kleinFour_eigenvalue_expectation_commute`, `generalDeltaKS_spinGlass_eq`.

## Source correspondence

In Efthymiou & Zampetakis (`arXiv:2302.11657v1`):
- Section 1.1 (`def:DetermReconstruction`, `\eqref{def:DetermDeltaKS}`):
  `determBroadcastMeasure`, `DetermReconstruction`, `determDeltaKS`.
- Section 1.2 (`def:RandomReconstruction`, `\eqref{def:MatrixXi}`, `\eqref{def:GlassDeltaKS}`):
  `randomMatrixBroadcastMeasure`, `RandomMatrixReconstruction`, `matrixXi`, `generalDeltaKS`.
- Appendix A (`sec:IndProdEquiv`) & Section 2 (`\eqref{def:SpinGlass}`):
  `prodSpinGlassGibbsMeasure`, `prodSpinGlassGibbsMeasure_eq_spinGlassGibbsMeasure`,
  `randomMatrixBroadcastMeasure_spinGlass_eq`.
- Appendix B (`sec:KSMatrix`, `ob:LinearSpec`, `lem:CommuteEL`, `\eqref{eq:DeltaKSBPhi}`):
  `kleinFourMatrix`, `kleinFourEigenvalues`, `kleinFourEigenvector`,
  `kleinFourMatrix_mulVec_eigenvector`, `kleinFourMatrix_charpoly`,
  `kleinFour_eigenvalue_expectation_commute`, `generalDeltaKS_spinGlass_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11657

open Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Polynomial

/-! ### 1. Deterministic and random-matrix tree broadcasting and Kesten–Stigum thresholds -/

section Broadcasting

/-- Parent vertex of `w` in `ulamHarrisBallFinset ω h` (mapping the root `[]` to itself). -/
def uhParent {ω : List ℕ → ℕ} {h : ℕ} (w : ulamHarrisBallFinset ω h) :
    ulamHarrisBallFinset ω h :=
  ⟨w.1.dropLast, mem_ulamHarrisBallFinset.mpr
    ⟨List.length_dropLast.le.trans ((Nat.sub_le _ _).trans (mem_ulamHarrisBallFinset.mp w.2).1),
      ulamHarrisAlive_of_prefix (List.dropLast_prefix w.1) (mem_ulamHarrisBallFinset.mp w.2).2⟩⟩

private lemma uhParent_coe {ω : List ℕ → ℕ} {h : ℕ} (w : ulamHarrisBallFinset ω h) :
    (uhParent w).1 = w.1.dropLast := rfl

private lemma uhParent_length_lt {ω : List ℕ → ℕ} {h : ℕ} (w : ulamHarrisBallFinset ω h)
    (hne : w.1 ≠ []) : (uhParent w).1.length < w.1.length := by
  rw [uhParent_coe, List.length_dropLast]
  exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos

/-- Unnormalized broadcasting weight of configuration `σ` on `ulamHarrisBallFinset ω h` with
uniform root prior and edge transition matrices `M_e`. -/
noncomputable def edgeBroadcastWeight {A : Type*} [Fintype A] {ω : List ℕ → ℕ} {h : ℕ}
    (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ)
    (σ : ulamHarrisBallFinset ω h → A) : ℝ :=
  (1 / (Fintype.card A : ℝ)) *
    ∏ w : ulamHarrisBallFinset ω h,
      if w.1 = [] then 1 else M s(uhParent w, w) (σ (uhParent w)) (σ w)

/-- Definitional unfolding of `edgeBroadcastWeight`. -/
theorem edgeBroadcastWeight_def {A : Type*} [Fintype A] {ω : List ℕ → ℕ} {h : ℕ}
    (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ)
    (σ : ulamHarrisBallFinset ω h → A) :
    edgeBroadcastWeight M σ = (1 / (Fintype.card A : ℝ)) *
      ∏ w : ulamHarrisBallFinset ω h,
        if w.1 = [] then 1 else M s(uhParent w, w) (σ (uhParent w)) (σ w) := rfl

/-- Broadcasting probability measure on `ulamHarrisBallFinset ω h → A` for general edge
stochastic matrices `M`. -/
noncomputable def randomMatrixBroadcastMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    (ω : List ℕ → ℕ) (h : ℕ)
    (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ) :
    Measure (ulamHarrisBallFinset ω h → A) :=
  Measure.sum fun σ : ulamHarrisBallFinset ω h → A ↦
    ENNReal.ofReal (edgeBroadcastWeight M σ) • Measure.dirac σ

/-- Deterministic broadcasting probability measure with constant transition matrix `M`. -/
noncomputable def determBroadcastMeasure {A : Type*} [Fintype A] [MeasurableSpace A]
    (M : Matrix A A ℝ) (ω : List ℕ → ℕ) (h : ℕ) :
    Measure (ulamHarrisBallFinset ω h → A) :=
  randomMatrixBroadcastMeasure ω h (fun _ ↦ M)

/-- Definitional unfolding of `determBroadcastMeasure`. -/
theorem determBroadcastMeasure_def {A : Type*} [Fintype A] [MeasurableSpace A]
    (M : Matrix A A ℝ) (ω : List ℕ → ℕ) (h : ℕ) :
    determBroadcastMeasure M ω h = randomMatrixBroadcastMeasure ω h (fun _ ↦ M) := rfl

private noncomputable def levelBroadcastWeight {A : Type*} [Fintype A] {ω : List ℕ → ℕ} {h : ℕ}
    (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ) (k : ℕ)
    (σ : {w : ulamHarrisBallFinset ω h // w.1.length ≤ k} → A) : ℝ :=
  (1 / (Fintype.card A : ℝ)) *
    ∏ w : {w : ulamHarrisBallFinset ω h // w.1.length ≤ k},
      if hne : w.1.1 = [] then 1 else
        M s(uhParent w.1, w.1)
          (σ ⟨uhParent w.1, Nat.le_of_lt ((uhParent_length_lt w.1 hne).trans_le w.2)⟩)
          (σ w)

private lemma sum_levelBroadcastWeight_eq_one {A : Type*} [Fintype A] [Nonempty A]
    (ω : List ℕ → ℕ) (h : ℕ) (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ)
    (hM1 : ∀ e (a : A), ∑ b : A, M e a b = 1) (k : ℕ) :
    ∑ σ : {w : ulamHarrisBallFinset ω h // w.1.length ≤ k} → A,
      levelBroadcastWeight M k σ = 1 := by
  classical
  induction k with
  | zero =>
    let V0 := {w : ulamHarrisBallFinset ω h // w.1.length ≤ 0}
    let equiv0 : V0 ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨ulamHarrisTreeRoot ω h, by simp [ulamHarrisTreeRoot_coe]⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          have hnil : w.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
          ext1; ext1; exact (ulamHarrisTreeRoot_coe ω h).trans hnil.symm
        right_inv := fun ⟨⟩ ↦ rfl }
    let equivCfg0 : (V0 → A) ≃ A :=
      (Equiv.piCongrLeft (fun _ ↦ A) equiv0).trans (Equiv.funUnique Unit A)
    have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.sum_equiv equivCfg0 _ (fun _ ↦ (1 / (Fintype.card A : ℝ))) fun σ ↦ by
      simp only [levelBroadcastWeight]
      rw [Fintype.prod_equiv equiv0 _ (fun _ ↦ (1 : ℝ)) fun w ↦ by
        have hnil : w.1.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero w.2)
        simp [hnil]]
      simp]
    simp [hcard]
  | succ k ih =>
    let Vle := {w : ulamHarrisBallFinset ω h // w.1.length ≤ k}
    let Veq := {w : ulamHarrisBallFinset ω h // w.1.length = k + 1}
    let Vsucc := {w : ulamHarrisBallFinset ω h // w.1.length ≤ k + 1}
    let equivV_toFun : Vsucc → Vle ⊕ Veq := fun ⟨w, hw⟩ ↦
      if hle : w.1.length ≤ k then Sum.inl ⟨w, hle⟩ else Sum.inr ⟨w, by omega⟩
    let equivV : Vsucc ≃ Vle ⊕ Veq :=
      { toFun := equivV_toFun
        invFun := fun s ↦ match s with
          | Sum.inl ⟨w, hw⟩ => ⟨w, hw.trans (Nat.le_succ k)⟩
          | Sum.inr ⟨w, hw⟩ => ⟨w, hw.le⟩
        left_inv := fun ⟨w, hw⟩ ↦ by dsimp only [equivV_toFun]; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨w, hw⟩ | ⟨w, hw⟩ <;> dsimp only [equivV_toFun]
          · rw [dite_eq_left hw]
          · rw [dite_eq_right (by omega)] }
    let equivCfg : (Vsucc → A) ≃ (Vle → A) × (Veq → A) :=
      { toFun := fun σ ↦ (fun w ↦ σ ⟨w.1, w.2.trans (Nat.le_succ k)⟩, fun w ↦ σ ⟨w.1, w.2.le⟩)
        invFun := fun p w ↦ match equivV w with
          | Sum.inl w' => p.1 w'
          | Sum.inr w' => p.2 w'
        left_inv := fun σ ↦ funext fun ⟨w, hw⟩ ↦ by
          change (match equivV_toFun ⟨w, hw⟩ with
            | Sum.inl w' => σ ⟨w'.1, w'.2.trans (Nat.le_succ k)⟩
            | Sum.inr w' => σ ⟨w'.1, w'.2.le⟩) = σ ⟨w, hw⟩
          dsimp only [equivV_toFun]; split_ifs <;> rfl
        right_inv := fun ⟨σ₀, σ₁⟩ ↦ Prod.ext
          (funext fun ⟨w, hw⟩ ↦ by
            change (match equivV_toFun ⟨w, hw.trans (Nat.le_succ k)⟩ with
              | Sum.inl w' => σ₀ w'
              | Sum.inr w' => σ₁ w') = σ₀ ⟨w, hw⟩
            dsimp only [equivV_toFun]; rw [dite_eq_left hw])
          (funext fun ⟨w, hw⟩ ↦ by
            change (match equivV_toFun ⟨w, hw.le⟩ with
              | Sum.inl w' => σ₀ w'
              | Sum.inr w' => σ₁ w') = σ₁ ⟨w, hw⟩
            dsimp only [equivV_toFun]; rw [dite_eq_right (by omega)]) }
    have hfactor : ∀ (σ₀ : Vle → A) (σ₁ : Veq → A),
        levelBroadcastWeight M (k + 1) (equivCfg.symm (σ₀, σ₁)) =
          levelBroadcastWeight M k σ₀ *
            ∏ w : Veq, M s(uhParent w.1, w.1)
              (σ₀ ⟨uhParent w.1, by
                have hne : w.1.1 ≠ [] := fun h0 ↦ by have := w.2; simp [h0] at this
                have hlt := uhParent_length_lt w.1 hne
                have hw2 := w.2
                omega⟩) (σ₁ w) := by
      intro σ₀ σ₁
      simp only [levelBroadcastWeight]
      rw [Fintype.prod_equiv equivV
        (fun w : Vsucc ↦
          if hne : w.1.1 = [] then (1 : ℝ) else
            M s(uhParent w.1, w.1)
              (equivCfg.symm (σ₀, σ₁)
                ⟨uhParent w.1, Nat.le_of_lt ((uhParent_length_lt w.1 hne).trans_le w.2)⟩)
              (equivCfg.symm (σ₀, σ₁) w))
        (fun s : Vle ⊕ Veq ↦ match s with
          | Sum.inl w => if hne : w.1.1 = [] then (1 : ℝ) else
              M s(uhParent w.1, w.1)
                (σ₀ ⟨uhParent w.1, Nat.le_of_lt ((uhParent_length_lt w.1 hne).trans_le w.2)⟩)
                (σ₀ w)
          | Sum.inr w => M s(uhParent w.1, w.1)
              (σ₀ ⟨uhParent w.1, by
                have hne : w.1.1 ≠ [] := fun h0 ↦ by have := w.2; simp [h0] at this
                have hlt := uhParent_length_lt w.1 hne
                have hw2 := w.2
                omega⟩) (σ₁ w))
        fun ⟨w, hw⟩ ↦ by
          by_cases hle : w.1.length ≤ k
          · by_cases hne : w.1 = []
            · simp only [equivCfg, Equiv.coe_fn_symm_mk, equivV, Equiv.coe_fn_mk,
                equivV_toFun, dite_eq_left hle, dite_eq_left hne]
            · have hp_le : (uhParent w).1.length ≤ k := by
                have := uhParent_length_lt w hne; omega
              simp only [equivCfg, Equiv.coe_fn_symm_mk, equivV, Equiv.coe_fn_mk,
                equivV_toFun, dite_eq_left hle, dite_eq_right hne, dite_eq_left hp_le]
          · have heq : w.1.length = k + 1 := by omega
            have hne : w.1 ≠ [] := fun h0 ↦ by simp [h0] at heq
            have hp_le : (uhParent w).1.length ≤ k := by
              have := uhParent_length_lt w hne; omega
            simp only [equivCfg, Equiv.coe_fn_symm_mk, equivV, Equiv.coe_fn_mk,
              equivV_toFun, dite_eq_right hle, dite_eq_right hne, dite_eq_left hp_le]]
      rw [Fintype.prod_sum_type, mul_assoc]
    rw [Fintype.sum_equiv equivCfg _
      (fun p : (Vle → A) × (Veq → A) ↦ levelBroadcastWeight M (k + 1) (equivCfg.symm p))
      (fun σ ↦ by simp)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ σ₀ : Vle → A, (∑ σ₁ : Veq → A,
        levelBroadcastWeight M (k + 1) (equivCfg.symm (σ₀, σ₁))) =
        levelBroadcastWeight M k σ₀ := fun σ₀ ↦ by
      simp_rw [hfactor σ₀, ← Finset.mul_sum]
      have hpi : (∑ σ₁ : Veq → A, ∏ w : Veq, M s(uhParent w.1, w.1)
          (σ₀ ⟨uhParent w.1, by
            have hne : w.1.1 ≠ [] := fun h0 ↦ by have := w.2; simp [h0] at this
            have hlt := uhParent_length_lt w.1 hne
            have hw2 := w.2
            omega⟩) (σ₁ w)) = 1 := by
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
        exact Finset.prod_eq_one fun w _ ↦ hM1 _ _
      rw [hpi, mul_one]
    simp_rw [hinner]
    exact ih

/-- For row-stochastic matrices `M`, `edgeBroadcastWeight M` sums to `1`. -/
theorem sum_edgeBroadcastWeight_eq_one {A : Type*} [Fintype A] [Nonempty A]
    (ω : List ℕ → ℕ) (h : ℕ) (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ)
    (hM1 : ∀ e (a : A), ∑ b : A, M e a b = 1) :
    ∑ σ : ulamHarrisBallFinset ω h → A, edgeBroadcastWeight M σ = 1 := by
  let equivV : {w : ulamHarrisBallFinset ω h // w.1.length ≤ h} ≃ ulamHarrisBallFinset ω h :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, (mem_ulamHarrisBallFinset.mp w.2).1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let equivCfg : ({w : ulamHarrisBallFinset ω h // w.1.length ≤ h} → A) ≃
      (ulamHarrisBallFinset ω h → A) :=
    Equiv.piCongrLeft (fun _ ↦ A) equivV
  rw [← Fintype.sum_equiv equivCfg
    (fun σ ↦ levelBroadcastWeight M h σ) (fun σ ↦ edgeBroadcastWeight M σ) fun σ ↦ by
      simp only [levelBroadcastWeight, edgeBroadcastWeight_def, equivCfg]
      congr 1
      refine Fintype.prod_equiv equivV
        (fun w : {w : ulamHarrisBallFinset ω h // w.1.length ≤ h} ↦
          if hne : w.1.1 = [] then (1 : ℝ) else
            M s(uhParent w.1, w.1)
              (σ ⟨uhParent w.1, Nat.le_of_lt ((uhParent_length_lt w.1 hne).trans_le w.2)⟩)
              (σ w))
        (fun w : ulamHarrisBallFinset ω h ↦
          if w.1 = [] then (1 : ℝ) else
            M s(uhParent w, w) ((Equiv.piCongrLeft (fun _ ↦ A) equivV) σ (uhParent w))
              ((Equiv.piCongrLeft (fun _ ↦ A) equivV) σ w))
        fun w ↦ ?_
      by_cases hne : w.1.1 = []
      · have hne' : (equivV w).1 = [] := hne
        rw [dite_eq_left hne, ite_eq_left hne']
      · have hne' : (equivV w).1 ≠ [] := hne
        rw [dite_eq_right hne, ite_eq_right hne']
        have h1 : (Equiv.piCongrLeft (fun _ ↦ A) equivV) σ (uhParent (equivV w)) =
            σ ⟨uhParent w.1, Nat.le_of_lt ((uhParent_length_lt w.1 hne).trans_le w.2)⟩ :=
          Equiv.piCongrLeft_apply_apply (fun _ ↦ A) equivV σ
            ⟨uhParent w.1, Nat.le_of_lt ((uhParent_length_lt w.1 hne).trans_le w.2)⟩
        have h2 : (Equiv.piCongrLeft (fun _ ↦ A) equivV) σ (equivV w) = σ w :=
          Equiv.piCongrLeft_apply_apply (fun _ ↦ A) equivV σ w
        rw [h1, h2]; rfl]
  exact sum_levelBroadcastWeight_eq_one ω h M hM1 h

/-- When each matrix `M e` is stochastic, `randomMatrixBroadcastMeasure ω h M` is a probability
measure. -/
theorem isProbabilityMeasure_randomMatrixBroadcastMeasure {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A]
    (ω : List ℕ → ℕ) (h : ℕ) (M : Sym2 (ulamHarrisBallFinset ω h) → Matrix A A ℝ)
    (hM0 : ∀ e (a b : A), 0 ≤ M e a b) (hM1 : ∀ e (a : A), ∑ b : A, M e a b = 1) :
    IsProbabilityMeasure (randomMatrixBroadcastMeasure ω h M) := by
  refine ⟨?_⟩
  rw [randomMatrixBroadcastMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype]
  have hnonneg : ∀ σ : ulamHarrisBallFinset ω h → A, 0 ≤ edgeBroadcastWeight M σ := fun σ ↦ by
    rw [edgeBroadcastWeight_def]
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦ ?_)
    split_ifs
    · exact zero_le_one
    · exact hM0 _ _ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hnonneg σ),
    sum_edgeBroadcastWeight_eq_one ω h M hM1, ENNReal.ofReal_one]

/-- Conditional sphere distribution given the root spin `σ(r) = s` under any measure `μ`. -/
noncomputable def sphereCondLaw {A : Type*} [MeasurableSpace A]
    (ω : List ℕ → ℕ) (h : ℕ) (μ : Measure (ulamHarrisBallFinset ω h → A)) (s : A) :
    Measure (spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h → A) :=
  (μ[|{σ : ulamHarrisBallFinset ω h → A | σ (ulamHarrisTreeRoot ω h) = s}]).map
    (fun (σ : ulamHarrisBallFinset ω h → A)
      (v : spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h) ↦ σ v.1)

/-- Deterministic tree reconstruction predicate (`def:DetermReconstruction`): existence of root
spins `i, j` whose conditional height-`h` sphere distributions do not converge to zero in TV. -/
def DetermReconstruction (A : Type*) [Fintype A] [MeasurableSpace A]
    (M : Matrix A A ℝ) (Δ : ℕ) : Prop :=
  ∃ i j : A, 0 < Filter.limsup (fun h : ℕ ↦ (1 / 2 : ℝ) *
    (MeasureTheory.tvDist
      (sphereCondLaw (fun _ : List ℕ ↦ Δ) h (determBroadcastMeasure M (fun _ : List ℕ ↦ Δ) h) i)
      (sphereCondLaw (fun _ : List ℕ ↦ Δ) h (determBroadcastMeasure M (fun _ : List ℕ ↦ Δ) h) j)))
    Filter.atTop

/-- Deterministic Kesten–Stigum threshold `Δ_KS(M) = λ_2(M)^{-2}` (`\eqref{def:DetermDeltaKS}`),
defined via the second-largest eigenvalue modulus of `M`. -/
noncomputable def determDeltaKS {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℝ) :
    ℝ≥0∞ :=
  let eigNorms : List ℝ := ((M.map Complex.ofReal).charpoly.roots.map norm).sort (· ≥ ·)
  (ENNReal.ofReal ((eigNorms.getD 1 0) ^ 2))⁻¹

/-- Definitional unfolding of `determDeltaKS`. -/
theorem determDeltaKS_def {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℝ) :
    determDeltaKS M =
      (ENNReal.ofReal
        ((((M.map Complex.ofReal).charpoly.roots.map norm).sort (· ≥ ·)).getD 1 0 ^ 2))⁻¹ := rfl

/-- Random-matrix tree reconstruction predicate (`def:RandomReconstruction`) for an edge-matrix
distribution `ψ`. -/
def RandomMatrixReconstruction (A : Type*) [Fintype A] [MeasurableSpace A]
    (ψ : Measure (Matrix A A ℝ)) (Δ : ℕ) : Prop :=
  ∃ i j : A, 0 < Filter.limsup (fun h : ℕ ↦
    ∫ M : Sym2 (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) → Matrix A A ℝ,
      (1 / 2 : ℝ) * (MeasureTheory.tvDist
        (sphereCondLaw (fun _ : List ℕ ↦ Δ) h
          (randomMatrixBroadcastMeasure (fun _ : List ℕ ↦ Δ) h M) i)
        (sphereCondLaw (fun _ : List ℕ ↦ Δ) h
          (randomMatrixBroadcastMeasure (fun _ : List ℕ ↦ Δ) h M) j))
    ∂Measure.pi (fun _ ↦ ψ)) Filter.atTop

/-- Second-moment tensor `Ξ(ψ) = E_{M ~ ψ}[M ⊗ M]` (`\eqref{def:MatrixXi}`). -/
noncomputable def matrixXi {A : Type*} (ψ : Measure (Matrix A A ℝ)) :
    Matrix (A × A) (A × A) ℝ :=
  Matrix.of fun p q ↦ ∫ M : Matrix A A ℝ, M p.1 q.1 * M p.2 q.2 ∂ψ

/-- On `Bool`, `matrixXi ψ` coincides definitionally with `ProbabilityTheory.ksTensor ψ`. -/
theorem matrixXi_bool_eq_ksTensor (ψ : Measure (Matrix Bool Bool ℝ)) :
    matrixXi ψ = ksTensor ψ := rfl

/-- Orthogonal-to-marginals subspace `E` in `EuclideanSpace ℝ (A × A)`. -/
noncomputable def orthoMarginalsSubspace (A : Type*) [Fintype A] :
    Submodule ℝ (EuclideanSpace ℝ (A × A)) where
  carrier := {z | ∀ y : A → ℝ,
    inner ℝ z (WithLp.toLp 2 (fun p : A × A ↦ y p.2)) = 0 ∧
    inner ℝ z (WithLp.toLp 2 (fun p : A × A ↦ y p.1)) = 0}
  add_mem' ha hb y := by
    simp only [inner_add_left, (ha y).1, (hb y).1, (ha y).2, (hb y).2, add_zero, and_self]
  zero_mem' y := by simp
  smul_mem' c x hx y := by
    simp only [inner_smul_left, starRingEnd_apply, star_trivial, (hx y).1, (hx y).2,
      mul_zero, and_self]

/-- General random-matrix Kesten–Stigum threshold
`Δ_KS(ψ) = (sup_{z ∈ E, ‖z‖ = 1} ⟨Ξ(ψ) z, z⟩)^{-1}` (`\eqref{def:GlassDeltaKS}`). -/
noncomputable def generalDeltaKS {A : Type*} [Fintype A] (ψ : Measure (Matrix A A ℝ)) : ℝ≥0∞ :=
  (⨆ (z : EuclideanSpace ℝ (A × A)) (_ : z ∈ orthoMarginalsSubspace A) (_ : ‖z‖ = 1),
    ENNReal.ofReal (∑ p : A × A, ∑ q : A × A, z p * matrixXi ψ p q * z q))⁻¹

/-- Definitional unfolding of `generalDeltaKS`. -/
theorem generalDeltaKS_def {A : Type*} [Fintype A] (ψ : Measure (Matrix A A ℝ)) :
    generalDeltaKS ψ =
      (⨆ (z : EuclideanSpace ℝ (A × A)) (_ : z ∈ orthoMarginalsSubspace A) (_ : ‖z‖ = 1),
        ENNReal.ofReal (∑ p : A × A, ∑ q : A × A, z p * matrixXi ψ p q * z q))⁻¹ := rfl

end Broadcasting

/-! ### 2. Appendix A: Indicator-vs-product Gibbs correspondence and broadcasting bridge -/

section IndicatorVsProduct

/-- Product-form spin-glass Gibbs distribution `μ_P(β; σ) ∝ exp(β ∑_{u~v} σ(u) σ(v) J_{u,v})`
(`sec:IndProdEquiv`). -/
noncomputable def prodSpinGlassGibbsMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) : Measure (V → Bool) :=
  @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _
    fun σ : V → Bool ↦ Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      @ite ℝ (G.Adj u v) (Classical.propDecidable _)
        ((if σ u = σ v then (1 : ℝ) else -1) * J s(u, v)) 0))

/-- **Appendix A (`sec:IndProdEquiv`)**: The product-form spin-glass Gibbs distribution at
inverse temperature `β` equals the indicator spin-glass Gibbs distribution at `2 * β`. -/
theorem prodSpinGlassGibbsMeasure_eq_spinGlassGibbsMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) :
    prodSpinGlassGibbsMeasure G J β = spinGlassGibbsMeasure G J (2 * β) := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let c : ℝ := Real.exp (-β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    @ite ℝ (G.Adj u v) (Classical.propDecidable _) (J s(u, v)) 0))
  have hc_pos : 0 < c := Real.exp_pos _
  have hw : ∀ σ : V → Bool,
      Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        @ite ℝ (G.Adj u v) (Classical.propDecidable _)
          ((if σ u = σ v then (1 : ℝ) else -1) * J s(u, v)) 0)) =
        c * spinGlassIndWeight G J (2 * β) σ := fun σ ↦ by
    rw [spinGlassIndWeight_def, spinGlassIndEnergy_def]
    simp only [c, ← Real.exp_add]
    congr 1
    have hsum : (∑ u : V, ∑ v : V,
        @ite ℝ (G.Adj u v) (Classical.propDecidable _)
          ((if σ u = σ v then (1 : ℝ) else -1) * J s(u, v)) 0) =
        2 * (∑ u : V, ∑ v : V,
          @ite ℝ (G.Adj u v ∧ σ u = σ v) (Classical.propDecidable _) (J s(u, v)) 0) -
          (∑ u : V, ∑ v : V,
            @ite ℝ (G.Adj u v) (Classical.propDecidable _) (J s(u, v)) 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v <;> by_cases huv : σ u = σ v <;> simp [hadj, huv]; ring
    rw [hsum]
    ring
  have hpart : (∑ σ : V → Bool, Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      @ite ℝ (G.Adj u v) (Classical.propDecidable _)
        ((if σ u = σ v then (1 : ℝ) else -1) * J s(u, v)) 0))) =
      c * spinGlassIndPartition G J (2 * β) := by
    rw [spinGlassIndPartition_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hw σ
  refine Measure.ext_iff_singleton.mpr fun σ ↦ ?_
  have h1 : (@latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _
      (fun η : V → Bool ↦ Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        @ite ℝ (G.Adj u v) (Classical.propDecidable _)
          ((if η u = η v then (1 : ℝ) else -1) * J s(u, v)) 0)))).real {σ} =
      Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        @ite ℝ (G.Adj u v) (Classical.propDecidable _)
          ((if σ u = σ v then (1 : ℝ) else -1) * J s(u, v)) 0)) /
        (∑ η : V → Bool, Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          @ite ℝ (G.Adj u v) (Classical.propDecidable _)
            ((if η u = η v then (1 : ℝ) else -1) * J s(u, v)) 0))) := by
    rw [latticeGibbsMeasure_real_apply (fun _ ↦ (Real.exp_pos _).le)]
    simp
  have h2 : (spinGlassGibbsMeasure G J (2 * β)).real {σ} =
      spinGlassIndWeight G J (2 * β) σ / spinGlassIndPartition G J (2 * β) :=
    spinGlassGibbsMeasure_real_singleton G J (2 * β) σ
  have hreal : (prodSpinGlassGibbsMeasure G J β).real {σ} =
      (spinGlassGibbsMeasure G J (2 * β)).real {σ} := by
    change (@latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _ _).real {σ} = _
    rw [h1, h2, hw σ, hpart, mul_div_mul_left _ _ hc_pos.ne']
  have hne_top_prod : prodSpinGlassGibbsMeasure G J β {σ} ≠ ⊤ := by
    rw [prodSpinGlassGibbsMeasure, latticeGibbsMeasure_def]
    set Z := ∑ z : V → Bool, Real.exp (β * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      @ite ℝ (G.Adj u v) (Classical.propDecidable _)
        ((if z u = z v then (1 : ℝ) else -1) * J s(u, v)) 0))
    generalize (Finset.univ : Finset (V → Bool)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply]
      refine ENNReal.add_ne_top.mpr ⟨?_, ih⟩
      by_cases has : a = σ <;> simp [has]
  rw [← ENNReal.ofReal_toReal hne_top_prod,
    ← ENNReal.ofReal_toReal (measure_ne_top (spinGlassGibbsMeasure G J (2 * β)) {σ}),
    ← measureReal_def, ← measureReal_def, hreal]

/-- **Section 2 Broadcasting-to-Gibbs Bridge (`\eqref{def:SpinGlass}`)**: On any Ulam–Harris
finite tree `ulamHarrisTreeGraph ω h`, the random-matrix broadcasting measure with edge matrices
`M_e = spinGlassMatrix β (J e)` equals `spinGlassGibbsMeasure (ulamHarrisTreeGraph ω h) J β`. -/
theorem randomMatrixBroadcastMeasure_spinGlass_eq (ω : List ℕ → ℕ) (h : ℕ)
    (J : Sym2 (ulamHarrisBallFinset ω h) → ℝ) (β : ℝ) :
    randomMatrixBroadcastMeasure ω h (fun e ↦ spinGlassMatrix β (J e)) =
      spinGlassGibbsMeasure (ulamHarrisTreeGraph ω h) J β := by
  classical
  let T := ulamHarrisTreeGraph ω h
  let den : ℝ := ∏ w : ulamHarrisBallFinset ω h,
    if w.1 = [] then 1 else Real.exp (β * J s(uhParent w, w)) + 1
  have hden_pos : 0 < den := Finset.prod_pos fun w _ ↦ by
    split_ifs
    · exact zero_lt_one
    · positivity
  have hw_eq : ∀ σ : ulamHarrisBallFinset ω h → Bool,
      edgeBroadcastWeight (fun e ↦ spinGlassMatrix β (J e)) σ =
        spinGlassIndWeight T J β σ / (2 * den) := fun σ ↦ by
    rw [edgeBroadcastWeight_def]
    have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
    have hnum_prod : (∏ w : ulamHarrisBallFinset ω h,
        if w.1 = [] then (1 : ℝ) else
          spinGlassMatrix β (J s(uhParent w, w)) (σ (uhParent w)) (σ w)) =
        (∏ w : ulamHarrisBallFinset ω h,
          if w.1 = [] then 1 else
            Real.exp (β * (if σ (uhParent w) = σ w then J s(uhParent w, w) else 0))) / den := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      by_cases hw0 : w.1 = []
      · simp [hw0]
      · simp only [hw0, ↓reduceIte, spinGlassMatrix_apply]
        split_ifs <;> simp [Real.exp_zero]
    have henergy_eq : spinGlassIndEnergy T J σ = ∑ w : ulamHarrisBallFinset ω h,
        if w.1 = [] then (0 : ℝ) else
          if σ (uhParent w) = σ w then J s(uhParent w, w) else 0 := by
      have hT_energy : spinGlassIndEnergy T J σ = (1 / 2 : ℝ) *
          ∑ a : ulamHarrisBallFinset ω h, ∑ b : ulamHarrisBallFinset ω h,
            if T.Adj a b then
              (if σ a = σ b then J s(a, b) else 0)
            else 0 := by
        rw [spinGlassIndEnergy_def]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hadj : T.Adj a b <;> by_cases hab : σ a = σ b <;> simp [hadj, hab]
      let g : ulamHarrisBallFinset ω h → ulamHarrisBallFinset ω h → ℝ :=
        fun a b ↦ if σ a = σ b then J s(a, b) else 0
      have hg_symm : ∀ a b, g a b = g b a := fun a b ↦ by
        simp only [g, eq_comm, Sym2.eq_swap]
      have hadj_iff : ∀ a b : ulamHarrisBallFinset ω h,
          T.Adj a b ↔ (b.1 ≠ [] ∧ uhParent b = a) ∨ (a.1 ≠ [] ∧ uhParent a = b) := fun a b ↦ by
        rw [ulamHarrisTreeGraph_adj, ulamHarrisGraph_adj_iff_dropLast, Subtype.ext_iff,
          Subtype.ext_iff, uhParent_coe, uhParent_coe]
      have hsplit : (∑ a : ulamHarrisBallFinset ω h, ∑ b : ulamHarrisBallFinset ω h,
          if T.Adj a b then g a b else 0) =
          (∑ a, ∑ b, if b.1 ≠ [] ∧ uhParent b = a then g a b else 0) +
          (∑ a, ∑ b, if a.1 ≠ [] ∧ uhParent a = b then g a b else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hab : T.Adj a b <;>
          by_cases h1 : b.1 ≠ [] ∧ uhParent b = a <;>
          by_cases h2 : a.1 ≠ [] ∧ uhParent a = b
        · have hlt1 := uhParent_length_lt b h1.1
          have hlt2 := uhParent_length_lt a h2.1
          rw [h1.2] at hlt1; rw [h2.2] at hlt2; omega
        · simp [hab, h1, h2]
        · simp [hab, h1, h2]
        · exact absurd ((hadj_iff a b).mp hab) (by simp [h1, h2])
        · exact absurd ((hadj_iff a b).mpr (Or.inl h1)) hab
        · exact absurd ((hadj_iff a b).mpr (Or.inl h1)) hab
        · exact absurd ((hadj_iff a b).mpr (Or.inr h2)) hab
        · simp [hab, h1, h2]
      have hs1 : (∑ a : ulamHarrisBallFinset ω h, ∑ b : ulamHarrisBallFinset ω h,
          if b.1 ≠ [] ∧ uhParent b = a then g a b else 0) =
          ∑ w : ulamHarrisBallFinset ω h, if w.1 = [] then 0 else g (uhParent w) w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw0 : w.1 = []
        · simp [hw0]
        · simp only [hw0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.sum_ite_eq,
            Finset.mem_univ]
      have hs2 : (∑ a : ulamHarrisBallFinset ω h, ∑ b : ulamHarrisBallFinset ω h,
          if a.1 ≠ [] ∧ uhParent a = b then g a b else 0) =
          ∑ w : ulamHarrisBallFinset ω h, if w.1 = [] then 0 else g (uhParent w) w := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw0 : w.1 = []
        · simp [hw0]
        · simp only [hw0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Finset.sum_ite_eq,
            Finset.mem_univ, hg_symm]
      rw [hT_energy, hsplit, hs1, hs2, ← two_mul]
      ring_nf
      rfl
    have hexp_prod : spinGlassIndWeight T J β σ =
        ∏ w : ulamHarrisBallFinset ω h,
          if w.1 = [] then 1 else
            Real.exp (β * (if σ (uhParent w) = σ w then J s(uhParent w, w) else 0)) := by
      rw [spinGlassIndWeight_def, henergy_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      by_cases hw0 : w.1 = []
      · simp [hw0]
      · simp [hw0]
    rw [hcard, hnum_prod, hexp_prod]
    ring
  have hpart : spinGlassIndPartition T J β = 2 * den := by
    have hsum1 := sum_edgeBroadcastWeight_eq_one ω h (fun e ↦ spinGlassMatrix β (J e))
      (fun e a ↦ spinGlassMatrix_row_sum β (J e) a)
    have hsum1' : (∑ σ : ulamHarrisBallFinset ω h → Bool,
        spinGlassIndWeight T J β σ / (2 * den)) = 1 := by
      simpa only [hw_eq] using hsum1
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)] at hsum1'
    rw [spinGlassIndPartition_def,
      show @Finset.univ (ulamHarrisBallFinset ω h → Bool) (Fintype.ofFinite _) =
        @Finset.univ (ulamHarrisBallFinset ω h → Bool) Pi.instFintype from
        Finset.ext fun _ ↦ by simp only [Finset.mem_univ]]
    exact hsum1'
  refine Measure.ext_iff_singleton.mpr fun σ ↦ ?_
  rw [randomMatrixBroadcastMeasure, Measure.sum_apply _ (measurableSet_singleton σ)]
  have htsum : (∑' τ : ulamHarrisBallFinset ω h → Bool,
      (ENNReal.ofReal (edgeBroadcastWeight (fun e ↦ spinGlassMatrix β (J e)) τ) •
        Measure.dirac τ) {σ}) =
      ENNReal.ofReal (edgeBroadcastWeight (fun e ↦ spinGlassMatrix β (J e)) σ) := by
    rw [tsum_eq_single σ (fun τ hτ ↦ by simp [hτ])]
    simp
  rw [htsum, hw_eq σ, ← hpart, spinGlassGibbsMeasure_singleton]

end IndicatorVsProduct

/-! ### 3. Appendix B: Klein-four spectral decomposition and Kesten–Stigum identity -/

section KleinFourSpectrum

/-- Four-parameter symmetric Klein-four matrix `B(a, b, c)` on `Bool × Bool`
(`\eqref{eq:easyForm}`). -/
def kleinFourMatrix (a b c : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun p q ↦ if p = q then a else if p.1 = q.1 ∨ p.2 = q.2 then b else c

/-- The four eigenvalues `(a + 2b + c, a - c, a - c, a - 2b + c)` of `kleinFourMatrix a b c`
(`ob:LinearSpec`). -/
def kleinFourEigenvalues (a b c : ℝ) : Fin 4 → ℝ :=
  ![a + 2 * b + c, a - c, a - c, a - 2 * b + c]

/-- Explicit Hadamard-type orthogonal basis vectors on `Bool × Bool`. -/
def kleinFourEigenvector : Fin 4 → (Bool × Bool → ℝ)
  | 0 => fun _ ↦ 1
  | 1 => fun p ↦ if p.1 then 1 else -1
  | 2 => fun p ↦ if p.2 then 1 else -1
  | 3 => fun p ↦ if p.1 = p.2 then 1 else -1

/-- **Observation `ob:LinearSpec` (Eigenvector equations)**: Each `kleinFourEigenvector k` is
an eigenvector of `kleinFourMatrix a b c` with eigenvalue `kleinFourEigenvalues a b c k`. -/
theorem kleinFourMatrix_mulVec_eigenvector (a b c : ℝ) (k : Fin 4) :
    kleinFourMatrix a b c *ᵥ kleinFourEigenvector k =
      (kleinFourEigenvalues a b c k) • kleinFourEigenvector k := by
  ext p
  rcases p with ⟨b₁, b₂⟩
  fin_cases k <;> cases b₁ <;> cases b₂ <;>
    simp [kleinFourMatrix, kleinFourEigenvector, kleinFourEigenvalues, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type] <;>
    ring

/-- **Observation `ob:LinearSpec` (Exact characteristic polynomial)**: The characteristic
polynomial of `kleinFourMatrix a b c` factors completely over `ℝ` into the four linear factors
corresponding to `(a + 2b + c, a - c, a - c, a - 2b + c)`. -/
theorem kleinFourMatrix_charpoly (a b c : ℝ) :
    (kleinFourMatrix a b c).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (kleinFourEigenvalues a b c k)) := by
  let e : Fin 4 ≃ Bool × Bool :=
    { toFun := ![(true, true), (true, false), (false, true), (false, false)]
      invFun := fun p ↦ if p.1 then (if p.2 then 0 else 1) else (if p.2 then 2 else 3)
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> rfl }
  let P : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
    Matrix.of fun p q ↦ kleinFourEigenvector (e.symm p) q
  let Q : Matrix (Bool × Bool) (Bool × Bool) ℝ := (1 / 4 : ℝ) • Pᵀ
  have hQP : Q * P = 1 := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
      simp [P, Q, e, kleinFourEigenvector, Matrix.mul_apply, Fintype.sum_prod_type,
        Function.swap] <;>
      norm_num
  have hdiag : P * kleinFourMatrix a b c * Q =
      Matrix.diagonal (fun p ↦ kleinFourEigenvalues a b c (e.symm p)) := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
      simp [P, Q, e, kleinFourMatrix, kleinFourEigenvector, kleinFourEigenvalues,
        Matrix.mul_apply, Fintype.sum_prod_type, Function.swap] <;>
      ring
  have hchar : (P * kleinFourMatrix a b c * Q).charpoly = (kleinFourMatrix a b c).charpoly := by
    rw [Matrix.mul_assoc P (kleinFourMatrix a b c) Q, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc (kleinFourMatrix a b c) Q P, hQP, Matrix.mul_one]
  rw [← hchar, hdiag, Matrix.charpoly_diagonal]
  exact Fintype.prod_equiv e.symm _
    (fun k : Fin 4 ↦ Polynomial.X - Polynomial.C (kleinFourEigenvalues a b c k)) fun _ ↦ rfl

/-- **Lemma `lem:CommuteEL`**: Taking expectation commutes with each of the four eigenvalues
`kleinFourEigenvalues`. -/
theorem kleinFour_eigenvalue_expectation_commute {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b c : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (k : Fin 4) :
    kleinFourEigenvalues (∫ ω, a ω ∂μ) (∫ ω, b ω ∂μ) (∫ ω, c ω ∂μ) k =
      ∫ ω, kleinFourEigenvalues (a ω) (b ω) (c ω) k ∂μ := by
  have h2b : Integrable (fun ω ↦ 2 * b ω) μ := hb.const_mul 2
  fin_cases k
  · change (∫ ω, a ω ∂μ) + 2 * (∫ ω, b ω ∂μ) + (∫ ω, c ω ∂μ) = ∫ ω, (a ω + 2 * b ω + c ω) ∂μ
    have h1 : (∫ ω, a ω ∂μ) + 2 * (∫ ω, b ω ∂μ) = ∫ ω, (a ω + 2 * b ω) ∂μ := by
      rw [← integral_const_mul]; exact (integral_add ha h2b).symm
    rw [h1]; exact (integral_add (ha.add h2b) hc).symm
  · change (∫ ω, a ω ∂μ) - (∫ ω, c ω ∂μ) = ∫ ω, (a ω - c ω) ∂μ
    exact (integral_sub ha hc).symm
  · change (∫ ω, a ω ∂μ) - (∫ ω, c ω ∂μ) = ∫ ω, (a ω - c ω) ∂μ
    exact (integral_sub ha hc).symm
  · change (∫ ω, a ω ∂μ) - 2 * (∫ ω, b ω ∂μ) + (∫ ω, c ω ∂μ) = ∫ ω, (a ω - 2 * b ω + c ω) ∂μ
    have h1 : (∫ ω, a ω ∂μ) - 2 * (∫ ω, b ω ∂μ) = ∫ ω, (a ω - 2 * b ω) ∂μ := by
      rw [← integral_const_mul]; exact (integral_sub ha h2b).symm
    rw [h1]; exact (integral_add (ha.sub h2b) hc).symm

/-- **Section 2 & Appendix B Kesten–Stigum Identity (`\eqref{eq:DeltaKSBPhi}`)**: For any
inverse temperature `β` and finite Borel measure `φ` on `ℝ`, the variational tensor threshold
`generalDeltaKS (φ.map (spinGlassMatrix β))` equals `ksThreshold β φ`. -/
theorem generalDeltaKS_spinGlass_eq (β : ℝ) (φ : Measure ℝ) [IsFiniteMeasure φ] :
    generalDeltaKS (φ.map (spinGlassMatrix β)) = ksThreshold β φ := by
  rw [generalDeltaKS_def, ksThreshold_def]
  congr 1
  simp_rw [matrixXi_bool_eq_ksTensor]
  have hsub : orthoMarginalsSubspace Bool = ksOrthoSubspace := rfl
  rw [hsub]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ iSup_le fun hnorm ↦ ?_
    rw [ksTensor_map_spinGlassMatrix_inner β φ hz, hnorm, one_pow, one_mul]
  · let z₀ : EuclideanSpace ℝ (Bool × Bool) :=
      WithLp.toLp 2 (fun p : Bool × Bool ↦ if p.1 = p.2 then (1 / 2 : ℝ) else (-1 / 2 : ℝ))
    have hz₀_mem : z₀ ∈ ksOrthoSubspace := by
      rw [mem_ksOrthoSubspace_iff_coords]
      norm_num [z₀]
    have hz₀_norm : ‖z₀‖ = 1 := by
      have hsq : ‖z₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, z₀, Real.norm_eq_abs, sq_abs]
        norm_num
      nlinarith [norm_nonneg z₀]
    refine le_iSup_of_le z₀ (le_iSup_of_le hz₀_mem (le_iSup_of_le hz₀_norm ?_))
    rw [ksTensor_map_spinGlassMatrix_inner β φ hz₀_mem, hz₀_norm, one_pow, one_mul]

end KleinFourSpectrum

end Papers.arxiv_2302_11657

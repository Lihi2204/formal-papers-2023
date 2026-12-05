module

public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.InvertibleCase
public import Papers.arxiv_2307_01132.JordanBlock
public import Papers.arxiv_2307_01132.JordanInduction
public import Papers.arxiv_2307_01132.MainTheorem
public import Papers.arxiv_2307_01132.PlaneOperators
public import PaperLib.Probability.Distributions.CramerDecomposition

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FinCases

/-!
# Normal-Form Spectral Cases 1A, 1B, 2A(i), 2A(ii), and 2B in `ℝ²`

Formalization of G.M. Feldman's case-by-case normal-form analysis in `ℝ²`
(`arXiv:2307.01132`, `main.tex`, lines 494–554):

* **Case 1A (`main.tex:498`)**: `plane_case1A_pos`, `plane_case1A_neg`.
* **Case 1B (`main.tex:500-511`)**: `plane_case1B_jordan`, `plane_case1B_scalar`.
* **Case 2A(i) (`main.tex:529-531`)**: `plane_case2Ai_pos`, `plane_case2Ai_mixed`,
  `plane_case2Ai_mixed_right`, `plane_case2Ai_neg`.
* **Case 2A(ii) (`main.tex:533-543`)**: `plane_case2Aii_jordan_pos`, `plane_case2Aii_jordan_neg`,
  `plane_case2Aii_scalar_pos`, `plane_case2Aii_scalar_neg`.
* **Case 2B (`main.tex:545-553`)**: `plane_case2B_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section CaseOne

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma eq_zero_of_add_mul_eq_zero_nonneg {x y c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) (h : x + c * y = 0) : x = 0 ∧ y = 0 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma charFun_axisZero_eq_one_of_supp
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ν (axisOneSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0) (t : ℝ) :
    charFun ν (t • basisE₀) = 1 := by
  have hae : ∀ᵐ x ∂ν, x ∈ axisOneSubmodule := by rwa [ae_iff]
  rw [charFun_apply]; trans ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℂ) ∂ν
  · refine integral_congr_ae ?_; filter_upwards [hae] with x hx
    simp [inner_vec₂, show x 0 = 0 from hx]
  · simp

private lemma charFun_axisOne_eq_one_of_supp
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ν (axisZeroSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0) (t : ℝ) :
    charFun ν (t • basisE₁) = 1 := by
  have hae : ∀ᵐ x ∂ν, x ∈ axisZeroSubmodule := by rwa [ae_iff]
  rw [charFun_apply]; trans ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℂ) ∂ν
  · refine integral_congr_ae ?_; filter_upwards [hae] with x hx
    simp [inner_vec₂, show x 1 = 0 from hx]
  · simp

private lemma shift_balance_of_satisfiesHeydeEq_conv_dirac
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : E →ₗ[ℝ] E) (ω : Measure E) [IsProbabilityMeasure ω]
    (hω_heyde : SatisfiesHeydeEq α ω ω) {x₁ x₂ : E}
    (hshift_heyde : SatisfiesHeydeEq α (ω ∗ Measure.dirac x₁) (ω ∗ Measure.dirac x₂)) :
    x₁ + α x₂ = 0 := by
  apply ext_inner_right ℝ; intro w; rw [inner_zero_left]
  let φ : ℝ → ℂ := fun t ↦ charFun ω (t • w) * charFun ω (LinearMap.adjoint α (t • w))
  have hφ_cont : Continuous φ :=
    ((MeasureTheory.continuous_charFun (μ := ω)).comp
      (continuous_id.smul continuous_const)).mul
      ((MeasureTheory.continuous_charFun (μ := ω)).comp
        ((LinearMap.adjoint α).continuous_of_finiteDimensional.comp
          (continuous_id.smul continuous_const)))
  obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt 1 zero_lt_one
  refine eq_zero_of_cexp_two_mul_eq_one hδ_pos fun t ht_pos ht_lt ↦ ?_
  have hφt : φ t ≠ 0 := fun h0 ↦ by
    have hd := hδ_ne (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt)
    rw [h0, dist_zero_left] at hd; simp [φ] at hd
  have he1 := hshift_heyde 0 (t • w); have he2 := hω_heyde 0 (t • w)
  simp only [zero_add, zero_sub, charFun_conv, charFun_dirac] at he1 he2
  have hphase : ∀ u : E, Complex.exp ((⟪x₁, u⟫ : ℂ) * I) *
      Complex.exp ((⟪x₂, LinearMap.adjoint α u⟫ : ℂ) * I) =
      Complex.exp ((⟪x₁ + α x₂, u⟫ : ℂ) * I) := fun u ↦ by
    rw [← Complex.exp_add, LinearMap.adjoint_inner_right, ← add_mul, ← Complex.ofReal_add,
      ← inner_add_left]
  have hleft : charFun ω (t • w) * Complex.exp ((⟪x₁, t • w⟫ : ℂ) * I) *
      (charFun ω (LinearMap.adjoint α (t • w)) *
        Complex.exp ((⟪x₂, LinearMap.adjoint α (t • w)⟫ : ℂ) * I)) =
      φ t * Complex.exp ((⟪x₁ + α x₂, t • w⟫ : ℂ) * I) := by
    dsimp [φ]; rw [← hphase (t • w)]; ring
  have hright : charFun ω (-(t • w)) * Complex.exp ((⟪x₁, -(t • w)⟫ : ℂ) * I) *
      (charFun ω (-LinearMap.adjoint α (t • w)) *
        Complex.exp ((⟪x₂, -LinearMap.adjoint α (t • w)⟫ : ℂ) * I)) =
      φ t * Complex.exp ((⟪x₁ + α x₂, -(t • w)⟫ : ℂ) * I) := by
    have hneg : Complex.exp ((⟪x₁, -(t • w)⟫ : ℂ) * I) *
        Complex.exp ((⟪x₂, -LinearMap.adjoint α (t • w)⟫ : ℂ) * I) =
        Complex.exp ((⟪x₁ + α x₂, -(t • w)⟫ : ℂ) * I) := by simpa using hphase (-(t • w))
    calc charFun ω (-(t • w)) * Complex.exp ((⟪x₁, -(t • w)⟫ : ℂ) * I) *
          (charFun ω (-LinearMap.adjoint α (t • w)) *
            Complex.exp ((⟪x₂, -LinearMap.adjoint α (t • w)⟫ : ℂ) * I))
      _ = (charFun ω (-(t • w)) * charFun ω (-LinearMap.adjoint α (t • w))) *
            (Complex.exp ((⟪x₁, -(t • w)⟫ : ℂ) * I) *
              Complex.exp ((⟪x₂, -LinearMap.adjoint α (t • w)⟫ : ℂ) * I)) := by ring
      _ = φ t * Complex.exp ((⟪x₁ + α x₂, -(t • w)⟫ : ℂ) * I) := by rw [← he2, hneg]
  rw [hleft, hright] at he1
  have hmul := congrArg (· * Complex.exp ((⟪x₁ + α x₂, t • w⟫ : ℂ) * I)) (mul_left_cancel₀ hφt he1)
  simp only [inner_neg_right, Complex.ofReal_neg, neg_mul, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero] at hmul
  have harg : (⟪x₁ + α x₂, t • w⟫ : ℂ) * I + (⟪x₁ + α x₂, t • w⟫ : ℂ) * I =
      ((2 * t * ⟪x₁ + α x₂, w⟫ : ℝ) : ℂ) * I := by rw [real_inner_smul_right]; push_cast; ring
  rwa [harg] at hmul

private lemma case1A_decomp_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀_ne0 : lam₀ ≠ 0) (hlam₀_ne1 : lam₀ ≠ -1)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ (-1) lam₀ (by norm_num) hlam₀_ne0 (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ ω : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧ γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      IsProbabilityMeasure ω ∧
      γ₁ (axisOneSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
      γ₂ (axisOneSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
      ω (axisZeroSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
      P.map ξ₁ = (γ₁ ∗ ω) ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = (γ₂ ∗ ω) ∗ Measure.dirac x₂ := by
  let α := diagEquiv₂ (-1) lam₀ (by norm_num) hlam₀_ne0
  obtain ⟨G, γ₁, γ₂, ω, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hω_p, hG_inv, hKG_disj,
    hγ₁_supp, hγ₂_supp, hω_supp, hμ₁, hμ₂⟩ := heyde_characterization_rn α hξ₁ hξ₂ hind hsymm
  dsimp only [α] at hKG_disj hω_supp
  rw [diagEquiv₂_toLinearMap, ker_one_add_diagOp₂ hlam₀_ne1] at hKG_disj hω_supp
  have hG_le : G ≤ axisOneSubmodule := fun v hv ↦ by
    rw [mem_axisOneSubmodule_iff]
    have hdiff : ((lam₀ + 1) * v 0) • basisE₀ = lam₀ • v - α v := by
      dsimp only [α]
      refine ext_fin2 ?_ ?_
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisE₀_zero]
        change (lam₀ + 1) * v 0 * 1 = lam₀ * v 0 - (-1 * v 0); ring
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, basisE₀_one]
        change (lam₀ + 1) * v 0 * 0 = lam₀ * v 1 - (lam₀ * v 1); ring
    have hzero : ((lam₀ + 1) * v 0) • basisE₀ = 0 :=
      Submodule.disjoint_def.mp hKG_disj _ (by rw [mem_axisZeroSubmodule_iff]; simp)
        (by rw [hdiff]; exact G.sub_mem (G.smul_mem lam₀ hv) (hG_inv v hv))
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hzero; simp at h0
    exact h0.resolve_left (fun h1 ↦ hlam₀_ne1 (by linarith))
  have hsub := Set.compl_subset_compl.mpr hG_le
  exact ⟨γ₁, γ₂, ω, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hω_p,
    measure_mono_null hsub hγ₁_supp, measure_mono_null hsub hγ₂_supp, hω_supp, hμ₁, hμ₂⟩

/-- **Case 1A (`main.tex:498`, `lam₀ > 0`).** When `α = diag(-1, lam₀)` with `lam₀ > 0`,
`K = ker(I + α)` has dimension `1`, `P.map ξ₁ = ω ∗ dirac x₁`, and `P.map ξ₂ = ω ∗ dirac x₂`
for a probability measure `ω` supported in `K` and shifts satisfying `x₁ + α x₂ = 0`. -/
theorem plane_case1A_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ (-1) lam₀ (by norm_num) hlam₀.ne' (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    Module.finrank ℝ (LinearMap.ker
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        diagOp₂ (-1) lam₀)) = 1 ∧
    ∃ (ω : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure ω ∧
      ω ((LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          diagOp₂ (-1) lam₀) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      x₁ + diagOp₂ (-1) lam₀ x₂ = 0 ∧
      P.map ξ₁ = ω ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = ω ∗ Measure.dirac x₂ := by
  have hlam₀_ne1 : lam₀ ≠ -1 := by linarith
  have hK_eq := ker_one_add_diagOp₂ hlam₀_ne1
  refine ⟨by rw [hK_eq]; exact finrank_axisZeroSubmodule, ?_⟩
  obtain ⟨γ₁, γ₂, ω, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hω_p,
    hγ₁_supp, hγ₂_supp, hω_supp, hμ₁, hμ₂⟩ :=
    case1A_decomp_aux hlam₀.ne' hlam₀_ne1 hξ₁ hξ₂ hind hsymm
  obtain ⟨A₁, hA₁_symm, hA₁_pos, hcf₁⟩ :=
    ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self γ₁ hγ₁_s
  obtain ⟨A₂, hA₂_symm, hA₂_pos, hcf₂⟩ :=
    ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self γ₂ hγ₂_s
  have ha₁ : ⟪A₁ basisE₀, basisE₀⟫ = 0 := by
    have h := (ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff
      γ₁ A₁ hA₁_symm hA₁_pos hcf₁ axisOneSubmodule).mp hγ₁_supp basisE₀
      (by rw [Submodule.mem_orthogonal]; intro y hy; simp [inner_vec₂, show y 0 = 0 from hy])
    rw [h, inner_zero_left]
  have ha₂ : ⟪A₂ basisE₀, basisE₀⟫ = 0 := by
    have h := (ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff
      γ₂ A₂ hA₂_symm hA₂_pos hcf₂ axisOneSubmodule).mp hγ₂_supp basisE₀
      (by rw [Submodule.mem_orthogonal]; intro y hy; simp [inner_vec₂, show y 0 = 0 from hy])
    rw [h, inner_zero_left]
  have hheyde_all := (isCondDistribSymmetric_iff_satisfiesHeydeEq
    (diagEquiv₂ (-1) lam₀ (by norm_num) hlam₀.ne') hξ₁ hξ₂ hind).mp hsymm
  have hadj_axisOne : ∀ t : ℝ,
      LinearMap.adjoint (diagOp₂ (-1) lam₀) (t • basisE₁) = (lam₀ * t) • basisE₁ := fun t ↦ by
    rw [adjoint_diagOp₂]; ext i; fin_cases i <;> simp; ring
  have hphase_1 : Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I) *
      Complex.exp ((⟪x₂, lam₀ • basisE₁⟫ : ℂ) * I) =
      Complex.exp ((⟪x₁, -basisE₁⟫ : ℂ) * I) *
      Complex.exp ((⟪x₂, -(lam₀ • basisE₁)⟫ : ℂ) * I) := by
    have he0 := hheyde_all 0 basisE₁
    rw [hμ₁, hμ₂] at he0
    repeat rw [charFun_conv] at he0
    repeat rw [charFun_dirac] at he0
    rw [diagEquiv₂_toLinearMap,
      show LinearMap.adjoint (diagOp₂ (-1) lam₀) basisE₁ = lam₀ • basisE₁ by
        simpa using hadj_axisOne 1,
      zero_add, zero_sub, zero_add, zero_sub,
      show charFun ω basisE₁ = 1 by simpa using charFun_axisOne_eq_one_of_supp ω hω_supp 1,
      show charFun ω (lam₀ • basisE₁) = 1 from charFun_axisOne_eq_one_of_supp ω hω_supp lam₀,
      show charFun ω (-basisE₁) = 1 by
        simpa using charFun_axisOne_eq_one_of_supp ω hω_supp (-1),
      show charFun ω (-(lam₀ • basisE₁)) = 1 by
        rw [← neg_smul]; exact charFun_axisOne_eq_one_of_supp ω hω_supp (-lam₀),
      mul_one, mul_one, mul_one, mul_one] at he0
    have hγ_even : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ],
        γ.map (-id) = γ → ∀ y, charFun γ (-y) = charFun γ y := fun γ _ hsym y ↦ by
      have h1 := congrArg (fun ν ↦ charFun ν y) hsym
      have hneg : (-id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = Neg.neg :=
        funext fun _ ↦ rfl
      rw [charFun_apply, hneg, integral_map (by fun_prop) (by fun_prop)] at h1
      have h2 : (∫ x : EuclideanSpace ℝ (Fin 2), Complex.exp ((⟪-x, y⟫ : ℂ) * I) ∂γ) =
          charFun γ (-y) := by
        rw [charFun_apply]; congr 1 with x; simp [inner_neg_left, inner_neg_right]
      exact h2.symm.trans h1
    rw [hγ_even γ₁ hγ₁_s, hγ_even γ₂ hγ₂_s] at he0
    rw [mul_assoc (charFun γ₁ basisE₁) (Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I)),
      mul_assoc (charFun γ₁ basisE₁) (Complex.exp ((⟪x₁, -basisE₁⟫ : ℂ) * I))] at he0
    have hne₁ : charFun γ₁ basisE₁ ≠ 0 := by rw [hcf₁]; exact Complex.exp_ne_zero _
    have he0' := mul_left_cancel₀ hne₁ he0
    rw [mul_left_comm (Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I)),
      mul_left_comm (Complex.exp ((⟪x₁, -basisE₁⟫ : ℂ) * I))] at he0'
    have hne₂ : charFun γ₂ (lam₀ • basisE₁) ≠ 0 := by rw [hcf₂]; exact Complex.exp_ne_zero _
    exact mul_left_cancel₀ hne₂ he0'
  have hc_rel : ⟪A₁ basisE₁, basisE₁⟫ + lam₀ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have he := hheyde_all basisE₁ basisE₁
    rw [hμ₁, hμ₂] at he
    repeat rw [charFun_conv] at he
    repeat rw [charFun_dirac] at he
    rw [diagEquiv₂_toLinearMap,
      show LinearMap.adjoint (diagOp₂ (-1) lam₀) basisE₁ = lam₀ • basisE₁ by
        simpa using hadj_axisOne 1,
      ← two_smul ℝ, show basisE₁ + lam₀ • basisE₁ = (1 + lam₀) • basisE₁ by module,
      show basisE₁ - lam₀ • basisE₁ = (1 - lam₀) • basisE₁ by module,
      sub_self,
      charFun_axisOne_eq_one_of_supp ω hω_supp 2,
      charFun_axisOne_eq_one_of_supp ω hω_supp (1 + lam₀),
      charFun_axisOne_eq_one_of_supp ω hω_supp (1 - lam₀)] at he
    simp only [charFun_zero, probReal_univ, Complex.ofReal_one, one_mul, mul_one] at he
    have hph' : Complex.exp ((⟪x₁, (2 : ℝ) • basisE₁⟫ : ℂ) * I) *
        Complex.exp ((⟪x₂, (1 + lam₀) • basisE₁⟫ : ℂ) * I) =
        Complex.exp ((⟪x₁, 0⟫ : ℂ) * I) *
        Complex.exp ((⟪x₂, (1 - lam₀) • basisE₁⟫ : ℂ) * I) := by
      have hph := congrArg (fun z : ℂ ↦
        z * (Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I) * Complex.exp ((⟪x₂, basisE₁⟫ : ℂ) * I)))
        hphase_1
      have hl : Complex.exp ((⟪x₁, (2 : ℝ) • basisE₁⟫ : ℂ) * I) *
          Complex.exp ((⟪x₂, (1 + lam₀) • basisE₁⟫ : ℂ) * I) =
          Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I) * Complex.exp ((⟪x₂, lam₀ • basisE₁⟫ : ℂ) * I) *
          (Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I) * Complex.exp ((⟪x₂, basisE₁⟫ : ℂ) * I)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp [inner_vec₂]; ring
      have hr : Complex.exp ((⟪x₁, 0⟫ : ℂ) * I) *
          Complex.exp ((⟪x₂, (1 - lam₀) • basisE₁⟫ : ℂ) * I) =
          Complex.exp ((⟪x₁, -basisE₁⟫ : ℂ) * I) * Complex.exp ((⟪x₂, -(lam₀ • basisE₁)⟫ : ℂ) * I) *
          (Complex.exp ((⟪x₁, basisE₁⟫ : ℂ) * I) * Complex.exp ((⟪x₂, basisE₁⟫ : ℂ) * I)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp [inner_vec₂]; ring
      rw [hl, hr]; exact hph
    have he' : charFun γ₁ ((2 : ℝ) • basisE₁) * charFun γ₂ ((1 + lam₀) • basisE₁) *
        (Complex.exp ((⟪x₁, (2 : ℝ) • basisE₁⟫ : ℂ) * I) *
          Complex.exp ((⟪x₂, (1 + lam₀) • basisE₁⟫ : ℂ) * I)) =
        charFun γ₂ ((1 - lam₀) • basisE₁) *
          (Complex.exp ((⟪x₁, 0⟫ : ℂ) * I) *
            Complex.exp ((⟪x₂, (1 - lam₀) • basisE₁⟫ : ℂ) * I)) := by
      calc charFun γ₁ ((2 : ℝ) • basisE₁) * charFun γ₂ ((1 + lam₀) • basisE₁) *
            (Complex.exp ((⟪x₁, (2 : ℝ) • basisE₁⟫ : ℂ) * I) *
              Complex.exp ((⟪x₂, (1 + lam₀) • basisE₁⟫ : ℂ) * I))
        _ = charFun γ₁ ((2 : ℝ) • basisE₁) * Complex.exp ((⟪x₁, (2 : ℝ) • basisE₁⟫ : ℂ) * I) *
              (charFun γ₂ ((1 + lam₀) • basisE₁) *
                Complex.exp ((⟪x₂, (1 + lam₀) • basisE₁⟫ : ℂ) * I)) := by ring
        _ = Complex.exp ((⟪x₁, 0⟫ : ℂ) * I) *
              (charFun γ₂ ((1 - lam₀) • basisE₁) *
                Complex.exp ((⟪x₂, (1 - lam₀) • basisE₁⟫ : ℂ) * I)) := he
        _ = charFun γ₂ ((1 - lam₀) • basisE₁) *
              (Complex.exp ((⟪x₁, 0⟫ : ℂ) * I) *
                Complex.exp ((⟪x₂, (1 - lam₀) • basisE₁⟫ : ℂ) * I)) := by ring
    rw [hph'] at he'
    have h1 := mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) he'
    rw [hcf₁, hcf₂, hcf₂, ← Complex.exp_add] at h1
    have hn := congrArg (fun z : ℂ ↦ ‖z‖) h1
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at hn
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, map_smul,
      real_inner_smul_left, real_inner_smul_right] at hn
    linarith
  obtain ⟨hc₁, hc₂⟩ := eq_zero_of_add_mul_eq_zero_nonneg (hA₁_pos _) (hA₂_pos _) hlam₀ hc_rel
  have hγ₁_zero := dirac_zero_of_psd_diag_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ ha₁ hc₁
  have hγ₂_zero := dirac_zero_of_psd_diag_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ ha₂ hc₂
  have hμ₁_shift : P.map ξ₁ = ω ∗ Measure.dirac x₁ := by
    rw [hμ₁, hγ₁_zero]; apply Measure.ext_of_charFun; ext y
    repeat rw [charFun_conv]
    repeat rw [charFun_dirac]
    simp
  have hμ₂_shift : P.map ξ₂ = ω ∗ Measure.dirac x₂ := by
    rw [hμ₂, hγ₂_zero]; apply Measure.ext_of_charFun; ext y
    repeat rw [charFun_conv]
    repeat rw [charFun_dirac]
    simp
  have hω_heyde : SatisfiesHeydeEq (diagOp₂ (-1) lam₀) ω ω := by
    rw [satisfiesHeydeEq_iff]; intro u v
    have hae : ∀ᵐ x ∂ω, x ∈ axisZeroSubmodule := by rwa [ae_iff]
    have hcf_adj : ∀ w : EuclideanSpace ℝ (Fin 2),
        charFun ω (u + LinearMap.adjoint (diagOp₂ (-1) lam₀) w) = charFun ω (u - w) := fun w ↦ by
      rw [charFun_apply, charFun_apply]; refine integral_congr_ae ?_
      filter_upwards [hae] with x hx; rw [mem_axisZeroSubmodule_iff] at hx
      congr 2; rw [adjoint_diagOp₂]; congr 1
      simp only [inner_vec₂, PiLp.add_apply, PiLp.sub_apply, diagOp₂_apply_zero, hx]; ring
    have hcf_sub : ∀ w : EuclideanSpace ℝ (Fin 2),
        charFun ω (u - LinearMap.adjoint (diagOp₂ (-1) lam₀) w) = charFun ω (u + w) := fun w ↦ by
      simpa [sub_eq_add_neg, map_neg] using hcf_adj (-w)
    rw [hcf_adj v, hcf_sub v, mul_comm]
  exact ⟨ω, x₁, x₂, hω_p, by rwa [hK_eq],
    shift_balance_of_satisfiesHeydeEq_conv_dirac (diagOp₂ (-1) lam₀) ω hω_heyde
      (by rwa [← hμ₁_shift, ← hμ₂_shift]),
    hμ₁_shift, hμ₂_shift⟩

/-- **Case 1A (`main.tex:498`, `lam₀ < 0`, `lam₀ ≠ -1`).** When `α = diag(-1, lam₀)` with
`lam₀ < 0` and `lam₀ ≠ -1`, `P.map ξ₁ = γ₁ ∗ ω` and `P.map ξ₂ = γ₂ ∗ ω` where `γ₁, γ₂` are
Gaussian measures supported in `eigenspace α lam₀` and `ω` is a probability measure supported in
`ker(I + α)`. -/
theorem plane_case1A_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀ : lam₀ < 0) (hlam₀_ne1 : lam₀ ≠ -1)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ (-1) lam₀ (by norm_num) hlam₀.ne (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ ω : Measure (EuclideanSpace ℝ (Fin 2))),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧ IsProbabilityMeasure ω ∧
      γ₁ ((Module.End.eigenspace (diagOp₂ (-1) lam₀) lam₀ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      γ₂ ((Module.End.eigenspace (diagOp₂ (-1) lam₀) lam₀ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      ω ((LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          diagOp₂ (-1) lam₀) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      P.map ξ₁ = γ₁ ∗ ω ∧
      P.map ξ₂ = γ₂ ∗ ω := by
  obtain ⟨γ₁, γ₂, ω, x₁, x₂, hγ₁_g, hγ₂_g, _, _, hω_p,
    hγ₁_supp, hγ₂_supp, hω_supp, hμ₁, hμ₂⟩ :=
    case1A_decomp_aux hlam₀.ne hlam₀_ne1 hξ₁ hξ₂ hind hsymm
  have hheyde_all := (isCondDistribSymmetric_iff_satisfiesHeydeEq
    (diagEquiv₂ (-1) lam₀ (by norm_num) hlam₀.ne) hξ₁ hξ₂ hind).mp hsymm
  have hx0_eq : x₁ 0 = x₂ 0 := by
    let φ : ℝ → ℂ := fun t ↦ charFun ω ((2 * t) • basisE₀)
    have hφ_cont : Continuous φ :=
      (MeasureTheory.continuous_charFun (μ := ω)).comp
        ((continuous_const.mul continuous_id).smul continuous_const)
    obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt 1 zero_lt_one
    have hdiff0 : x₁ 0 - x₂ 0 = 0 := by
      refine eq_zero_of_cexp_two_mul_eq_one hδ_pos fun t ht_pos ht_lt ↦ ?_
      have hφt : φ t ≠ 0 := fun h0 ↦ by
        have hd := hδ_ne (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt)
        rw [h0, dist_zero_left] at hd; simp [φ] at hd
      have he := hheyde_all (t • basisE₀) (t • basisE₀)
      simp only [diagEquiv₂_toLinearMap] at he
      have hadj : LinearMap.adjoint (diagOp₂ (-1) lam₀) (t • basisE₀) = -(t • basisE₀) := by
        rw [adjoint_diagOp₂]; ext i; fin_cases i <;> simp
      rw [hμ₁, hμ₂, hadj, add_neg_cancel, sub_self, sub_neg_eq_add,
        ← two_smul ℝ, smul_smul] at he
      repeat rw [charFun_conv] at he
      repeat rw [charFun_dirac] at he
      rw [charFun_axisZero_eq_one_of_supp γ₁ hγ₁_supp (2 * t),
        charFun_axisZero_eq_one_of_supp γ₂ hγ₂_supp (2 * t)] at he
      simp only [charFun_zero, probReal_univ, Complex.ofReal_one, inner_zero_right,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at he
      have h1 := mul_left_cancel₀ hφt he
      have harg1 : (⟪x₁, (2 * t) • basisE₀⟫ : ℂ) * I =
          (⟪x₂, (2 * t) • basisE₀⟫ : ℂ) * I + ((2 * t * (x₁ 0 - x₂ 0) : ℝ) : ℂ) * I := by
        simp [inner_vec₂]; ring
      rw [harg1, Complex.exp_add] at h1
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans (mul_one _).symm)
    linarith
  let cK : EuclideanSpace ℝ (Fin 2) := vec₂ (x₁ 0) 0
  let x₁L : EuclideanSpace ℝ (Fin 2) := vec₂ 0 (x₁ 1)
  let x₂L : EuclideanSpace ℝ (Fin 2) := vec₂ 0 (x₂ 1)
  let ω' : Measure (EuclideanSpace ℝ (Fin 2)) := ω ∗ Measure.dirac cK
  have hsupp_conv : ∀ (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)),
      ν (S : Set _)ᶜ = 0 → c ∈ S → (ν ∗ Measure.dirac c) (S : Set _)ᶜ = 0 :=
    fun ν _ S c hsupp hc ↦ by
      rw [conv_dirac_eq_map_add, Measure.map_apply (by fun_prop)
        (Submodule.isClosed_of_finiteDimensional S).isOpen_compl.measurableSet]
      exact measure_mono_null (t := (S : Set _)ᶜ) (fun x hx hmem ↦ hx (S.add_mem hmem hc)) hsupp
  have heig_lam₀ := eigenspace_diagOp₂_right (show (-1 : ℝ) ≠ lam₀ from hlam₀_ne1.symm)
  have hK_eq := ker_one_add_diagOp₂ hlam₀_ne1
  have hdecomp_eq : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
      (xL x : EuclideanSpace ℝ (Fin 2)), xL + cK = x →
      (γ ∗ ω) ∗ Measure.dirac x = (γ ∗ Measure.dirac xL) ∗ ω' := fun γ _ xL x hsum ↦ by
    apply Measure.ext_of_charFun; ext y; dsimp [ω']
    repeat rw [charFun_conv]; repeat rw [charFun_dirac]
    rw [← hsum]; simp only [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  refine ⟨γ₁ ∗ Measure.dirac x₁L, γ₂ ∗ Measure.dirac x₂L, ω',
    inferInstance, inferInstance, inferInstance,
    by rw [heig_lam₀]; exact hsupp_conv γ₁ axisOneSubmodule x₁L hγ₁_supp rfl,
    by rw [heig_lam₀]; exact hsupp_conv γ₂ axisOneSubmodule x₂L hγ₂_supp rfl,
    by rw [hK_eq]; exact hsupp_conv ω axisZeroSubmodule cK hω_supp rfl, ?_, ?_⟩
  · rw [hμ₁]; exact hdecomp_eq γ₁ x₁L x₁ (ext_fin2 (by simp [x₁L, cK]) (by simp [x₁L, cK]))
  · rw [hμ₂]; exact hdecomp_eq γ₂ x₂L x₂
      (ext_fin2 (by simp [x₂L, cK, hx0_eq]) (by simp [x₂L, cK]))

/-- **Case 1B (`main.tex:500-505`, Jordan cell at `-1`).** When `α = jordanNegOneEquiv 2`,
`K = ker(I + α)` has dimension `1`, `P.map ξ₁ = ω ∗ dirac x₁`, and `P.map ξ₂ = ω ∗ dirac x₂`
for a probability measure `ω` supported in `K` and shifts satisfying `x₁ + α x₂ = 0`. -/
theorem plane_case1B_jordan
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + jordanNegOneEquiv 2 (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    Module.finrank ℝ (LinearMap.ker
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        jordanNegOneOp 2)) = 1 ∧
    ∃ (ω : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure ω ∧
      ω ((LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          jordanNegOneOp 2) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      x₁ + jordanNegOneOp 2 x₂ = 0 ∧
      P.map ξ₁ = ω ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = ω ∗ Measure.dirac x₂ := by
  have hker_eq : LinearMap.ker
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        jordanNegOneOp 2) = axisZeroSubmodule := by
    ext x; rw [mem_ker_one_add_jordanNegOneOp_iff (by norm_num : 1 ≤ 2), mem_axisZeroSubmodule_iff]
    refine ⟨fun h ↦ h 1 (by decide), fun hx1 i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hx1
  refine ⟨by rw [hker_eq]; exact finrank_axisZeroSubmodule, ?_⟩
  obtain ⟨t₁, t₂, ω, hω_p, ht₁, ht₂, hω_supp, _⟩ :=
    exists_shift_supported_in_ker_jordanNegOneOp.{_, 0} (by norm_num : 2 ≤ 2) hξ₁ hξ₂ hind hsymm
  have hunshift : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
      (t : EuclideanSpace ℝ (Fin 2)), μ ∗ Measure.dirac t = ω → μ = ω ∗ Measure.dirac (-t) :=
    fun μ _ t h ↦ by
      have h1 := congrArg (· ∗ Measure.dirac (-t)) h
      rw [conv_assoc_self, Measure.dirac_conv_dirac, add_neg_cancel] at h1
      have h0 : μ ∗ Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) = μ := by
        apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp
      rwa [h0] at h1
  have hμ₁ := hunshift (P.map ξ₁) t₁ ht₁; have hμ₂ := hunshift (P.map ξ₂) t₂ ht₂
  have hheyde_all : SatisfiesHeydeEq (jordanNegOneOp 2) (P.map ξ₁) (P.map ξ₂) := by
    have h := (isCondDistribSymmetric_iff_satisfiesHeydeEq
      (jordanNegOneEquiv 2) hξ₁ hξ₂ hind).mp hsymm
    rwa [jordanNegOneEquiv_toLinearMap] at h
  have hω_heyde : SatisfiesHeydeEq (jordanNegOneOp 2) ω ω := by
    simpa [Measure.dirac_conv_dirac] using
      jordanNegOneOp_sharpness (by norm_num : 2 ≤ 2) ω hω_supp (t₁ := 0) (t₂ := 0) (by simp)
  exact ⟨ω, -t₁, -t₂, hω_p, hω_supp,
    shift_balance_of_satisfiesHeydeEq_conv_dirac (jordanNegOneOp 2) ω hω_heyde
      (by rwa [← hμ₁, ← hμ₂]),
    hμ₁, hμ₂⟩

/-- **Case 1B (`main.tex:506-511`, scalar `-I`).** When `α = -1`, `P.map ξ₁ = P.map ξ₂`. -/
theorem plane_case1B_scalar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ (-1) (-1) (by norm_num) (by norm_num) (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    P.map ξ₁ = P.map ξ₂ := by
  have hheyde := (isCondDistribSymmetric_iff_satisfiesHeydeEq
    (diagEquiv₂ (-1) (-1) (by norm_num) (by norm_num)) hξ₁ hξ₂ hind).mp hsymm
  rw [satisfiesHeydeEq_iff] at hheyde; apply Measure.ext_of_charFun; ext y
  have he := hheyde ((1 / 2 : ℝ) • y) ((1 / 2 : ℝ) • y)
  have hadj : LinearMap.adjoint
      ((diagEquiv₂ (-1) (-1) (by norm_num) (by norm_num)).toLinearMap) ((1 / 2 : ℝ) • y) =
      -((1 / 2 : ℝ) • y) := by
    rw [diagEquiv₂_toLinearMap, adjoint_diagOp₂]
    ext i; fin_cases i <;> simp
  have hhalf : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by rw [← add_smul]; norm_num
  rw [hadj, add_neg_cancel, sub_self, sub_neg_eq_add, hhalf] at he
  simp only [charFun_zero, probReal_univ, Complex.ofReal_one, mul_one, one_mul] at he
  exact he

end CaseOne

section CaseTwo

private lemma inner_basisE₀_basisE₁
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (hAsymm : A.IsSymmetric) :
    ⟪A basisE₀, basisE₁⟫ = ⟪A basisE₁, basisE₀⟫ := by
  rw [hAsymm basisE₀ basisE₁, real_inner_comm]

private lemma dirac_pair_of_psd_diag_zero
    {μ₁ μ₂ γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsGaussian γ₁] [IsGaussian γ₂] {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hμ₁ : μ₁ = γ₁ ∗ Measure.dirac x₁) (hμ₂ : μ₂ = γ₂ ∗ Measure.dirac x₂)
    (A₁ A₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA₁_symm : A₁.IsSymmetric) (hA₁_pos : ∀ y, 0 ≤ ⟪A₁ y, y⟫)
    (hcf₁ : ∀ y, charFun γ₁ y = Complex.exp (-⟪A₁ y, y⟫))
    (hA₂_symm : A₂.IsSymmetric) (hA₂_pos : ∀ y, 0 ≤ ⟪A₂ y, y⟫)
    (hcf₂ : ∀ y, charFun γ₂ y = Complex.exp (-⟪A₂ y, y⟫))
    (ha₁ : ⟪A₁ basisE₀, basisE₀⟫ = 0) (hc₁ : ⟪A₁ basisE₁, basisE₁⟫ = 0)
    (ha₂ : ⟪A₂ basisE₀, basisE₀⟫ = 0) (hc₂ : ⟪A₂ basisE₁, basisE₁⟫ = 0) :
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2), μ₁ = Measure.dirac y₁ ∧ μ₂ = Measure.dirac y₂ := by
  have hγ₁ := dirac_zero_of_psd_diag_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ ha₁ hc₁
  have hγ₂ := dirac_zero_of_psd_diag_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ ha₂ hc₂
  refine ⟨x₁, x₂, ?_, ?_⟩
  · rw [hμ₁, hγ₁]; apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp
  · rw [hμ₂, hγ₂]; apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp

private lemma case2_gaussian_psd_reduction
    (α : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hbij : Function.Bijective
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        α.toLinearMap))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2))
      (A₁ A₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ ∧
      A₁.IsSymmetric ∧ (∀ y, 0 ≤ ⟪A₁ y, y⟫) ∧
      (∀ y, charFun γ₁ y = Complex.exp (-⟪A₁ y, y⟫)) ∧
      A₂.IsSymmetric ∧ (∀ y, 0 ≤ ⟪A₂ y, y⟫) ∧
      (∀ y, charFun γ₂ y = Complex.exp (-⟪A₂ y, y⟫)) ∧
      ∀ u v, ⟪A₁ u, v⟫ + ⟪A₂ u, LinearMap.adjoint α.toLinearMap v⟫ = 0 := by
  obtain ⟨hg₁, hg₂⟩ := heyde_theorem_B_dual α hbij hξ₁ hξ₂ hind hsymm
  obtain ⟨γ₁, x₁, hγ₁_g, hγ₁_s, hμ₁⟩ := exists_symmGaussian_conv_dirac_of_isGaussian (P.map ξ₁)
  obtain ⟨γ₂, x₂, hγ₂_g, hγ₂_s, hμ₂⟩ := exists_symmGaussian_conv_dirac_of_isGaussian (P.map ξ₂)
  obtain ⟨A₁, hA₁_symm, hA₁_pos, hcf₁⟩ :=
    ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self γ₁ hγ₁_s
  obtain ⟨A₂, hA₂_symm, hA₂_pos, hcf₂⟩ :=
    ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self γ₂ hγ₂_s
  have hheyde_symm := satisfiesHeydeEq_symmetrize α.toLinearMap (P.map ξ₁) (P.map ξ₂)
    ((isCondDistribSymmetric_iff_satisfiesHeydeEq α hξ₁ hξ₂ hind).mp hsymm)
  rw [satisfiesHeydeEq_iff] at hheyde_symm
  have hcf_symm_shift : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (hcf : ∀ y, charFun γ y = Complex.exp (-⟪A y, y⟫))
      (x y : EuclideanSpace ℝ (Fin 2)),
      charFun ((γ ∗ Measure.dirac x) ∗ (γ ∗ Measure.dirac x).map (-id)) y =
        ((Real.exp (-⟪A y, y⟫) ^ 2 : ℝ) : ℂ) := by
    intro γ _ A hcf x y
    have hneg : (-id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = Neg.neg :=
      funext fun _ ↦ rfl
    rw [charFun_conv]
    have hconj_int : (∫ z : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((⟪-z, y⟫ : ℂ) * I) ∂(γ ∗ Measure.dirac x)) =
        starRingEnd ℂ (charFun (γ ∗ Measure.dirac x) y) := by
      rw [charFun_apply, ← integral_conj]; congr 1 with z
      rw [← Complex.exp_conj]; congr 1
      simp only [inner_neg_left, Complex.ofReal_neg, neg_mul, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg]
    conv_lhs =>
      arg 2
      rw [hneg, charFun_apply, integral_map (by fun_prop) (by fun_prop), hconj_int]
    rw [charFun_conv, charFun_dirac, hcf y,
      map_mul, ← Complex.exp_conj, ← Complex.exp_conj,
      map_neg, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hexp_cancel :
        Complex.exp ((⟪x, y⟫ : ℂ) * I) * Complex.exp (-((⟪x, y⟫ : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc Complex.exp (-↑⟪A y, y⟫) * Complex.exp ((⟪x, y⟫ : ℂ) * I) *
          (Complex.exp (-↑⟪A y, y⟫) * Complex.exp (-((⟪x, y⟫ : ℂ) * I)))
      _ = (Complex.exp (-↑⟪A y, y⟫) * Complex.exp (-↑⟪A y, y⟫)) *
            (Complex.exp ((⟪x, y⟫ : ℂ) * I) * Complex.exp (-((⟪x, y⟫ : ℂ) * I))) := by ring
      _ = ((Real.exp (-⟪A y, y⟫) ^ 2 : ℝ) : ℂ) := by
          rw [hexp_cancel, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
            ← Complex.ofReal_mul, sq]
  have hγ_heyde : SatisfiesHeydeEq α.toLinearMap γ₁ γ₂ := by
    rw [satisfiesHeydeEq_iff]; intro u v
    have he := hheyde_symm u v
    rw [hμ₁, hμ₂,
      hcf_symm_shift γ₁ A₁ hcf₁ x₁ (u + v),
      hcf_symm_shift γ₂ A₂ hcf₂ x₂ (u + LinearMap.adjoint α.toLinearMap v),
      hcf_symm_shift γ₁ A₁ hcf₁ x₁ (u - v),
      hcf_symm_shift γ₂ A₂ hcf₂ x₂ (u - LinearMap.adjoint α.toLinearMap v)] at he
    have hre := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hsq : Real.exp (-⟪A₁ (u + v), u + v⟫) *
          Real.exp (-⟪A₂ (u + LinearMap.adjoint α.toLinearMap v),
            u + LinearMap.adjoint α.toLinearMap v⟫) =
        Real.exp (-⟪A₁ (u - v), u - v⟫) *
          Real.exp (-⟪A₂ (u - LinearMap.adjoint α.toLinearMap v),
            u - LinearMap.adjoint α.toLinearMap v⟫) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      linarith [show (Real.exp (-⟪A₁ (u + v), u + v⟫) *
          Real.exp (-⟪A₂ (u + LinearMap.adjoint α.toLinearMap v),
            u + LinearMap.adjoint α.toLinearMap v⟫)) ^ 2 =
        Real.exp (-⟪A₁ (u + v), u + v⟫) ^ 2 *
          Real.exp (-⟪A₂ (u + LinearMap.adjoint α.toLinearMap v),
            u + LinearMap.adjoint α.toLinearMap v⟫) ^ 2 by ring,
        show (Real.exp (-⟪A₁ (u - v), u - v⟫) *
          Real.exp (-⟪A₂ (u - LinearMap.adjoint α.toLinearMap v),
            u - LinearMap.adjoint α.toLinearMap v⟫)) ^ 2 =
        Real.exp (-⟪A₁ (u - v), u - v⟫) ^ 2 *
          Real.exp (-⟪A₂ (u - LinearMap.adjoint α.toLinearMap v),
            u - LinearMap.adjoint α.toLinearMap v⟫) ^ 2 by ring]
    rw [hcf₁, hcf₂, hcf₁, hcf₂, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hsq]
  obtain ⟨B₁, B₂, hB₁_symm, hB₁_pos, hB₁_cf, hB₂_symm, hB₂_pos, hB₂_cf, hB_rel⟩ :=
    heyde_symmetricGaussian_operator_eq α.toLinearMap hγ₁_s hγ₂_s hγ_heyde
  exact ⟨γ₁, γ₂, x₁, x₂, B₁, B₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂,
    hB₁_symm, hB₁_pos, hB₁_cf, hB₂_symm, hB₂_pos, hB₂_cf, hB_rel⟩

private lemma bijective_of_coord_ker_trivial
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : ∀ x : EuclideanSpace ℝ (Fin 2), f x 0 = 0 → f x 1 = 0 → x 0 = 0 ∧ x 1 = 0) :
    Function.Bijective f := by
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_bot]
    obtain ⟨hx0, hx1⟩ := h x
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx)
    exact ext_fin2 hx0 hx1
  exact ⟨LinearMap.ker_eq_bot.mp hker,
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)⟩

private lemma bijective_one_add_diagOp₂ {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ -1) (hd₁ : d₁ ≠ -1) :
    Function.Bijective
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        diagOp₂ d₀ d₁) := by
  refine bijective_of_coord_ker_trivial _ fun x h0 h1 ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, PiLp.add_apply, diagOp₂_apply_zero,
    diagOp₂_apply_one] at h0 h1
  exact ⟨(mul_eq_zero.mp (by linarith : (1 + d₀) * x 0 = 0)).resolve_left
      (fun h ↦ hd₀ (by linarith)),
    (mul_eq_zero.mp (by linarith : (1 + d₁) * x 1 = 0)).resolve_left
      (fun h ↦ hd₁ (by linarith))⟩

private lemma bijective_one_add_jordanOp₂ {lam₀ : ℝ} (hlam₀ : lam₀ ≠ -1) :
    Function.Bijective
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        jordanOp₂ lam₀) := by
  refine bijective_of_coord_ker_trivial _ fun x h0 h1 ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, PiLp.add_apply, jordanOp₂_apply_zero,
    jordanOp₂_apply_one] at h0 h1
  have hx1 : x 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (1 + lam₀) * x 1 = 0)).resolve_left
      (fun h ↦ hlam₀ (by linarith))
  rw [hx1, add_zero] at h0
  exact ⟨(mul_eq_zero.mp (by linarith : (1 + lam₀) * x 0 = 0)).resolve_left
      (fun h ↦ hlam₀ (by linarith)), hx1⟩

private lemma bijective_one_add_rotScaleOp₂ (x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0) :
    Function.Bijective
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        rotScaleOp₂ x₀ y₀) := by
  refine bijective_of_coord_ker_trivial _ fun x h0 h1 ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, PiLp.add_apply, rotScaleOp₂_apply_zero,
    rotScaleOp₂_apply_one] at h0 h1
  have hpos : (1 + x₀) ^ 2 + y₀ ^ 2 ≠ 0 := by positivity
  have hx0 : x 0 = 0 := by
    have hlin : ((1 + x₀) ^ 2 + y₀ ^ 2) * x 0 =
        (1 + x₀) * (x 0 + (x₀ * x 0 + y₀ * x 1)) - y₀ * (x 1 + (-y₀ * x 0 + x₀ * x 1)) := by ring
    rw [h0, h1, mul_zero, mul_zero, sub_self] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hpos
  have hx1 : x 1 = 0 := by
    have hlin : ((1 + x₀) ^ 2 + y₀ ^ 2) * x 1 =
        y₀ * (x 0 + (x₀ * x 0 + y₀ * x 1)) + (1 + x₀) * (x 1 + (-y₀ * x 0 + x₀ * x 1)) := by ring
    rw [h0, h1, mul_zero, mul_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hpos
  exact ⟨hx0, hx1⟩

private lemma diagOp₂_basisE₀ (d₀ d₁ : ℝ) : diagOp₂ d₀ d₁ basisE₀ = d₀ • basisE₀ :=
  ext_fin2 (by simp) (by simp)

private lemma diagOp₂_basisE₁ (d₀ d₁ : ℝ) : diagOp₂ d₀ d₁ basisE₁ = d₁ • basisE₁ :=
  ext_fin2 (by simp) (by simp)

/-- **Case 2A(i) (`main.tex:529`, `lam₁ > 0`, `lam₂ > 0`).** When `α = diag(lam₁, lam₂)` with both
eigenvalues strictly positive, `P.map ξ₁` and `P.map ξ₂` are degenerate (Dirac) distributions. -/
theorem plane_case2Ai_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ lam₁ lam₂ hlam₁.ne' hlam₂.ne' (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      P.map ξ₁ = Measure.dirac x₁ ∧ P.map ξ₂ = Measure.dirac x₂ := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, _, _, _, _, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (diagEquiv₂ lam₁ lam₂ hlam₁.ne' hlam₂.ne')
      (bijective_one_add_diagOp₂ (by linarith) (by linarith)) hξ₁ hξ₂ hind hsymm
  have ha_rel : ⟪A₁ basisE₀, basisE₀⟫ + lam₁ * ⟪A₂ basisE₀, basisE₀⟫ = 0 := by
    have h := hrel basisE₀ basisE₀
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₀, real_inner_smul_right] at h
  have hc_rel : ⟪A₁ basisE₁, basisE₁⟫ + lam₂ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h := hrel basisE₁ basisE₁
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₁, real_inner_smul_right] at h
  obtain ⟨ha₁, ha₂⟩ := eq_zero_of_add_mul_eq_zero_nonneg (hA₁_pos _) (hA₂_pos _) hlam₁ ha_rel
  obtain ⟨hc₁, hc₂⟩ := eq_zero_of_add_mul_eq_zero_nonneg (hA₁_pos _) (hA₂_pos _) hlam₂ hc_rel
  exact dirac_pair_of_psd_diag_zero hμ₁ hμ₂ A₁ A₂ hA₁_symm hA₁_pos hcf₁
    hA₂_symm hA₂_pos hcf₂ ha₁ hc₁ ha₂ hc₂

/-- **Case 2A(i) (`main.tex:530`, `lam₁ < 0 < lam₂`).** When `α = diag(lam₁, lam₂)` with
`lam₁ < 0`, `lam₁ ≠ -1`, and `0 < lam₂`, `P.map ξ₁ = γ₁ ∗ dirac x₁` and
`P.map ξ₂ = γ₂ ∗ dirac x₂` where `γ₁, γ₂` are symmetric Gaussian measures supported in
`eigenspace α lam₁`. -/
theorem plane_case2Ai_mixed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₁_ne1 : lam₁ ≠ -1) (hlam₂ : 0 < lam₂)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ lam₁ lam₂ hlam₁.ne hlam₂.ne' (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      γ₁ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₁ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      γ₂ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₁ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (diagEquiv₂ lam₁ lam₂ hlam₁.ne hlam₂.ne')
      (bijective_one_add_diagOp₂ hlam₁_ne1 (by linarith)) hξ₁ hξ₂ hind hsymm
  have hc_rel : ⟪A₁ basisE₁, basisE₁⟫ + lam₂ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h := hrel basisE₁ basisE₁
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₁, real_inner_smul_right] at h
  obtain ⟨hc₁, hc₂⟩ := eq_zero_of_add_mul_eq_zero_nonneg (hA₁_pos _) (hA₂_pos _) hlam₂ hc_rel
  have heig : Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₁ = axisZeroSubmodule :=
    eigenspace_diagOp₂_left (ne_of_lt (lt_trans hlam₁ hlam₂))
  refine ⟨γ₁, γ₂, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, ?_, ?_, hμ₁, hμ₂⟩
  · rw [heig]; exact compl_axisZero_eq_zero_of_psd_c_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ hc₁
  · rw [heig]; exact compl_axisZero_eq_zero_of_psd_c_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ hc₂

/-- **Case 2A(i) (`main.tex:530`, `lam₁ > 0 > lam₂`).** Symmetric counterpart of
`plane_case2Ai_mixed` with `0 < lam₁`, `lam₂ < 0`, and `lam₂ ≠ -1`. -/
theorem plane_case2Ai_mixed_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : lam₂ < 0) (hlam₂_ne1 : lam₂ ≠ -1)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ lam₁ lam₂ hlam₁.ne' hlam₂.ne (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      γ₁ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₂ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      γ₂ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₂ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (diagEquiv₂ lam₁ lam₂ hlam₁.ne' hlam₂.ne)
      (bijective_one_add_diagOp₂ (by linarith) hlam₂_ne1) hξ₁ hξ₂ hind hsymm
  have ha_rel : ⟪A₁ basisE₀, basisE₀⟫ + lam₁ * ⟪A₂ basisE₀, basisE₀⟫ = 0 := by
    have h := hrel basisE₀ basisE₀
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₀, real_inner_smul_right] at h
  obtain ⟨ha₁, ha₂⟩ := eq_zero_of_add_mul_eq_zero_nonneg (hA₁_pos _) (hA₂_pos _) hlam₁ ha_rel
  have heig : Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₂ = axisOneSubmodule :=
    eigenspace_diagOp₂_right (ne_of_gt (lt_trans hlam₂ hlam₁))
  refine ⟨γ₁, γ₂, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, ?_, ?_, hμ₁, hμ₂⟩
  · rw [heig]; exact compl_axisOne_eq_zero_of_psd_a_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ ha₁
  · rw [heig]; exact compl_axisOne_eq_zero_of_psd_a_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ ha₂

/-- **Case 2A(i) (`main.tex:531`, `lam₁ < 0`, `lam₂ < 0`, `lam₁ ≠ lam₂`).** When
`α = diag(lam₁, lam₂)` with distinct negative eigenvalues different from `-1`,
`P.map ξ₁ = γ₁ ∗ dirac x₁` and `P.map ξ₂ = γ₂ ∗ dirac x₂` where the symmetric Gaussians `γ₁, γ₂`
are either both `dirac 0`, both supported in `eigenspace α lam₁`, both supported in
`eigenspace α lam₂`, or both not supported in any proper linear subspace of `ℝ²`. -/
theorem plane_case2Ai_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0)
    (hne : lam₁ ≠ lam₂) (hlam₁_ne1 : lam₁ ≠ -1) (hlam₂_ne1 : lam₂ ≠ -1)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ lam₁ lam₂ hlam₁.ne hlam₂.ne (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ ∧
      ((γ₁ = Measure.dirac 0 ∧ γ₂ = Measure.dirac 0) ∨
        (γ₁ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₁ :
          Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
         γ₂ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₁ :
          Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0) ∨
        (γ₁ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₂ :
          Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
         γ₂ ((Module.End.eigenspace (diagOp₂ lam₁ lam₂) lam₂ :
          Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0) ∨
        (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), W < ⊤ →
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0)) := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (diagEquiv₂ lam₁ lam₂ hlam₁.ne hlam₂.ne)
      (bijective_one_add_diagOp₂ hlam₁_ne1 hlam₂_ne1) hξ₁ hξ₂ hind hsymm
  have ha_rel : ⟪A₁ basisE₀, basisE₀⟫ + lam₁ * ⟪A₂ basisE₀, basisE₀⟫ = 0 := by
    have h := hrel basisE₀ basisE₀
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₀, real_inner_smul_right] at h
  have hc_rel : ⟪A₁ basisE₁, basisE₁⟫ + lam₂ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h := hrel basisE₁ basisE₁
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₁, real_inner_smul_right] at h
  have hb_rel1 : ⟪A₁ basisE₀, basisE₁⟫ + lam₂ * ⟪A₂ basisE₀, basisE₁⟫ = 0 := by
    have h := hrel basisE₀ basisE₁
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₁, real_inner_smul_right] at h
  have hb_rel2 : ⟪A₁ basisE₁, basisE₀⟫ + lam₁ * ⟪A₂ basisE₁, basisE₀⟫ = 0 := by
    have h := hrel basisE₁ basisE₀
    rwa [diagEquiv₂_toLinearMap, adjoint_diagOp₂, diagOp₂_basisE₀, real_inner_smul_right] at h
  have hb₂ : ⟪A₂ basisE₁, basisE₀⟫ = 0 := by
    have hdiff : (lam₁ - lam₂) * ⟪A₂ basisE₁, basisE₀⟫ = 0 := by
      rw [inner_basisE₀_basisE₁ A₁ hA₁_symm, inner_basisE₀_basisE₁ A₂ hA₂_symm] at hb_rel1; linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hb₁ : ⟪A₁ basisE₁, basisE₀⟫ = 0 := by
    rw [hb₂, mul_zero, add_zero] at hb_rel2; exact hb_rel2
  refine ⟨γ₁, γ₂, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂, ?_⟩
  by_cases ha₂ : ⟪A₂ basisE₀, basisE₀⟫ = 0 <;> by_cases hc₂ : ⟪A₂ basisE₁, basisE₁⟫ = 0
  · left
    have ha₁ : ⟪A₁ basisE₀, basisE₀⟫ = 0 := by rw [ha₂, mul_zero, add_zero] at ha_rel; exact ha_rel
    have hc₁ : ⟪A₁ basisE₁, basisE₁⟫ = 0 := by rw [hc₂, mul_zero, add_zero] at hc_rel; exact hc_rel
    exact ⟨dirac_zero_of_psd_diag_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ ha₁ hc₁,
      dirac_zero_of_psd_diag_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ ha₂ hc₂⟩
  · right; right; left; rw [eigenspace_diagOp₂_right hne]
    have ha₁ : ⟪A₁ basisE₀, basisE₀⟫ = 0 := by rw [ha₂, mul_zero, add_zero] at ha_rel; exact ha_rel
    exact ⟨compl_axisOne_eq_zero_of_psd_a_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ ha₁,
      compl_axisOne_eq_zero_of_psd_a_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ ha₂⟩
  · right; left; rw [eigenspace_diagOp₂_left hne]
    have hc₁ : ⟪A₁ basisE₁, basisE₁⟫ = 0 := by rw [hc₂, mul_zero, add_zero] at hc_rel; exact hc_rel
    exact ⟨compl_axisZero_eq_zero_of_psd_c_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ hc₁,
      compl_axisZero_eq_zero_of_psd_c_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ hc₂⟩
  · right; right; right
    have ha₂_pos : 0 < ⟪A₂ basisE₀, basisE₀⟫ := lt_of_le_of_ne (hA₂_pos basisE₀) (Ne.symm ha₂)
    have hc₂_pos : 0 < ⟪A₂ basisE₁, basisE₁⟫ := lt_of_le_of_ne (hA₂_pos basisE₁) (Ne.symm hc₂)
    have ha₁_pos : 0 < ⟪A₁ basisE₀, basisE₀⟫ := by
      have heq : ⟪A₁ basisE₀, basisE₀⟫ = (-lam₁) * ⟪A₂ basisE₀, basisE₀⟫ := by linarith
      rw [heq]; exact mul_pos (neg_pos.mpr hlam₁) ha₂_pos
    have hc₁_pos : 0 < ⟪A₁ basisE₁, basisE₁⟫ := by
      have heq : ⟪A₁ basisE₁, basisE₁⟫ = (-lam₂) * ⟪A₂ basisE₁, basisE₁⟫ := by linarith
      rw [heq]; exact mul_pos (neg_pos.mpr hlam₂) hc₂_pos
    have hdet₁ : 0 < ⟪A₁ basisE₀, basisE₀⟫ * ⟪A₁ basisE₁, basisE₁⟫ -
        ⟪A₁ basisE₁, basisE₀⟫ ^ 2 := by rw [hb₁]; nlinarith
    have hdet₂ : 0 < ⟪A₂ basisE₀, basisE₀⟫ * ⟪A₂ basisE₁, basisE₁⟫ -
        ⟪A₂ basisE₁, basisE₀⟫ ^ 2 := by rw [hb₂]; nlinarith
    exact fun W hW ↦
      ⟨fullSupport_of_psd_det_pos γ₁ A₁ hA₁_symm hA₁_pos hcf₁ hdet₁ W hW,
       fullSupport_of_psd_det_pos γ₂ A₂ hA₂_symm hA₂_pos hcf₂ hdet₂ W hW⟩

private lemma jordanOp₂_c_zero_of_rel {lam₀ : ℝ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA₁_symm : A₁.IsSymmetric) (hA₂_symm : A₂.IsSymmetric)
    (hrel : ∀ u v, ⟪A₁ u, v⟫ + ⟪A₂ u, LinearMap.adjoint (jordanOp₂ lam₀) v⟫ = 0) :
    ⟪A₁ basisE₁, basisE₁⟫ = 0 ∧ ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
  have hc_rel : ⟪A₁ basisE₁, basisE₁⟫ + lam₀ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h := hrel basisE₁ basisE₁
    rwa [adjoint_jordanOp₂_basisE₁, real_inner_smul_right] at h
  have hb_rel1 : ⟪A₁ basisE₀, basisE₁⟫ + lam₀ * ⟪A₂ basisE₀, basisE₁⟫ = 0 := by
    have h := hrel basisE₀ basisE₁
    rwa [adjoint_jordanOp₂_basisE₁, real_inner_smul_right] at h
  have hb_rel2 : ⟪A₁ basisE₁, basisE₀⟫ +
      (lam₀ * ⟪A₂ basisE₁, basisE₀⟫ + ⟪A₂ basisE₁, basisE₁⟫) = 0 := by
    have h := hrel basisE₁ basisE₀
    rwa [adjoint_jordanOp₂_basisE₀, inner_add_right, real_inner_smul_right] at h
  rw [inner_basisE₀_basisE₁ A₁ hA₁_symm, inner_basisE₀_basisE₁ A₂ hA₂_symm] at hb_rel1
  have hc₂ : ⟪A₂ basisE₁, basisE₁⟫ = 0 := by linarith
  have hc₁ : ⟪A₁ basisE₁, basisE₁⟫ = 0 := by rw [hc₂, mul_zero, add_zero] at hc_rel; exact hc_rel
  exact ⟨hc₁, hc₂⟩

/-- **Case 2A(ii) (`main.tex:535-537`, Jordan cell, `lam₀ > 0`).** When
`α = jordanOp₂ lam₀` (`[[lam₀, 1], [0, lam₀]]`) with `lam₀ > 0`, `P.map ξ₁` and `P.map ξ₂` are
Dirac distributions. -/
theorem plane_case2Aii_jordan_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + jordanEquiv₂ lam₀ hlam₀.ne' (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      P.map ξ₁ = Measure.dirac x₁ ∧ P.map ξ₂ = Measure.dirac x₂ := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, _, _, _, _, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (jordanEquiv₂ lam₀ hlam₀.ne')
      (bijective_one_add_jordanOp₂ (by linarith)) hξ₁ hξ₂ hind hsymm
  obtain ⟨hc₁, hc₂⟩ := jordanOp₂_c_zero_of_rel hA₁_symm hA₂_symm (by simpa using hrel)
  obtain ⟨_, _, hb₂_le⟩ := psd_two_bounds A₂ hA₂_symm hA₂_pos
  rw [hc₂, mul_zero] at hb₂_le
  have hb₂ : ⟪A₂ basisE₁, basisE₀⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm hb₂_le (sq_nonneg _))
  have ha_rel : ⟪A₁ basisE₀, basisE₀⟫ + lam₀ * ⟪A₂ basisE₀, basisE₀⟫ = 0 := by
    have h := hrel basisE₀ basisE₀
    rwa [jordanEquiv₂_toLinearMap, adjoint_jordanOp₂_basisE₀, inner_add_right,
      real_inner_smul_right, inner_basisE₀_basisE₁ A₂ hA₂_symm, hb₂, add_zero] at h
  obtain ⟨ha₁, ha₂⟩ := eq_zero_of_add_mul_eq_zero_nonneg (hA₁_pos _) (hA₂_pos _) hlam₀ ha_rel
  exact dirac_pair_of_psd_diag_zero hμ₁ hμ₂ A₁ A₂ hA₁_symm hA₁_pos hcf₁
    hA₂_symm hA₂_pos hcf₂ ha₁ hc₁ ha₂ hc₂

/-- **Case 2A(ii) (`main.tex:538-539`, Jordan cell, `lam₀ < 0`, `lam₀ ≠ -1`).** When
`α = jordanOp₂ lam₀` (`[[lam₀, 1], [0, lam₀]]`) with `lam₀ < 0` and `lam₀ ≠ -1`,
`P.map ξ₁ = γ₁ ∗ dirac x₁` and `P.map ξ₂ = γ₂ ∗ dirac x₂` where `γ₁, γ₂` are symmetric Gaussian
measures supported in `eigenspace α lam₀`. -/
theorem plane_case2Aii_jordan_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀ : lam₀ < 0) (hlam₀_ne1 : lam₀ ≠ -1)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + jordanEquiv₂ lam₀ hlam₀.ne (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      γ₁ ((Module.End.eigenspace (jordanOp₂ lam₀) lam₀ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      γ₂ ((Module.End.eigenspace (jordanOp₂ lam₀) lam₀ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (jordanEquiv₂ lam₀ hlam₀.ne)
      (bijective_one_add_jordanOp₂ hlam₀_ne1) hξ₁ hξ₂ hind hsymm
  obtain ⟨hc₁, hc₂⟩ := jordanOp₂_c_zero_of_rel hA₁_symm hA₂_symm (by simpa using hrel)
  refine ⟨γ₁, γ₂, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, ?_, ?_, hμ₁, hμ₂⟩
  · rw [eigenspace_jordanOp₂]
    exact compl_axisZero_eq_zero_of_psd_c_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ hc₁
  · rw [eigenspace_jordanOp₂]
    exact compl_axisZero_eq_zero_of_psd_c_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ hc₂

/-- **Case 2A(ii) (`main.tex:541`, scalar `lam₀ I`, `lam₀ > 0`).** When `α = lam₀ • 1` with
`lam₀ > 0`, `P.map ξ₁` and `P.map ξ₂` are Dirac distributions. -/
theorem plane_case2Aii_scalar_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ lam₀ lam₀ hlam₀.ne' hlam₀.ne' (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      P.map ξ₁ = Measure.dirac x₁ ∧ P.map ξ₂ = Measure.dirac x₂ :=
  plane_case2Ai_pos hlam₀ hlam₀ hξ₁ hξ₂ hind hsymm

/-- **Case 2A(ii) (`main.tex:542-543`, scalar `lam₀ I`, `lam₀ < 0`, `lam₀ ≠ -1`).** When
`α = lam₀ • 1` with `lam₀ < 0` and `lam₀ ≠ -1`, `P.map ξ₁ = γ₁ ∗ dirac x₁` and
`P.map ξ₂ = γ₂ ∗ dirac x₂` where the symmetric Gaussians `γ₁, γ₂` are either both `dirac 0`,
both supported in the same 1-dimensional subspace `W`, or both not supported in any proper
linear subspace of `ℝ²`. -/
theorem plane_case2Aii_scalar_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam₀ : ℝ} (hlam₀ : lam₀ < 0) (hlam₀_ne1 : lam₀ ≠ -1)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + diagEquiv₂ lam₀ lam₀ hlam₀.ne hlam₀.ne (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ ∧
      ((γ₁ = Measure.dirac 0 ∧ γ₂ = Measure.dirac 0) ∨
        (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
          Module.finrank ℝ W = 1 ∧
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0) ∨
        (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), W < ⊤ →
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0)) := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (diagEquiv₂ lam₀ lam₀ hlam₀.ne hlam₀.ne)
      (bijective_one_add_diagOp₂ hlam₀_ne1 hlam₀_ne1) hξ₁ hξ₂ hind hsymm
  have hA₁_eq : A₁ = (-lam₀) • A₂ := by
    apply LinearMap.ext; intro u; apply ext_inner_left ℝ; intro v
    have h := hrel u v
    rw [diagEquiv₂_toLinearMap, adjoint_diagOp₂] at h
    have hadj : diagOp₂ lam₀ lam₀ v = lam₀ • v := ext_fin2 (by simp) (by simp)
    rw [hadj, real_inner_smul_right] at h
    rw [LinearMap.smul_apply, real_inner_smul_right]
    rw [real_inner_comm v (A₁ u), real_inner_comm v (A₂ u)] at h; linarith
  refine ⟨γ₁, γ₂, x₁, x₂, hγ₁_g, hγ₂_g, hγ₁_s, hγ₂_s, hμ₁, hμ₂, ?_⟩
  by_cases hzero : ⟪A₂ basisE₀, basisE₀⟫ = 0 ∧ ⟪A₂ basisE₁, basisE₁⟫ = 0
  · left
    have ha₁ : ⟪A₁ basisE₀, basisE₀⟫ = 0 := by
      rw [hA₁_eq, LinearMap.smul_apply, real_inner_smul_left, hzero.1, mul_zero]
    have hc₁ : ⟪A₁ basisE₁, basisE₁⟫ = 0 := by
      rw [hA₁_eq, LinearMap.smul_apply, real_inner_smul_left, hzero.2, mul_zero]
    exact ⟨dirac_zero_of_psd_diag_zero γ₁ A₁ hA₁_symm hA₁_pos hcf₁ ha₁ hc₁,
      dirac_zero_of_psd_diag_zero γ₂ A₂ hA₂_symm hA₂_pos hcf₂ hzero.1 hzero.2⟩
  · have hne := not_and_or.mp hzero
    obtain ⟨_, _, hb₂_le⟩ := psd_two_bounds A₂ hA₂_symm hA₂_pos
    by_cases hdet : ⟪A₂ basisE₀, basisE₀⟫ * ⟪A₂ basisE₁, basisE₁⟫ -
        ⟪A₂ basisE₁, basisE₀⟫ ^ 2 = 0
    · right; left
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := (LinearMap.ker A₂)ᗮ
      refine ⟨W, finrank_orthogonal_ker_eq_one_of_psd_rank_one A₂ hA₂_symm hne hdet, ?_, ?_⟩
      · rw [ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff
          γ₁ A₁ hA₁_symm hA₁_pos hcf₁]
        intro z hz
        have hz' : z ∈ LinearMap.ker A₂ := by
          dsimp [W] at hz; rwa [Submodule.orthogonal_orthogonal] at hz
        rw [LinearMap.mem_ker] at hz'; rw [hA₁_eq, LinearMap.smul_apply, hz', smul_zero]
      · rw [ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff
          γ₂ A₂ hA₂_symm hA₂_pos hcf₂]
        intro z hz
        have hz' : z ∈ LinearMap.ker A₂ := by
          dsimp [W] at hz; rwa [Submodule.orthogonal_orthogonal] at hz
        rwa [LinearMap.mem_ker] at hz'
    · right; right
      have hdet₂ : 0 < ⟪A₂ basisE₀, basisE₀⟫ * ⟪A₂ basisE₁, basisE₁⟫ -
          ⟪A₂ basisE₁, basisE₀⟫ ^ 2 := lt_of_le_of_ne (sub_nonneg.mpr hb₂_le) (Ne.symm hdet)
      have hdet₁ : 0 < ⟪A₁ basisE₀, basisE₀⟫ * ⟪A₁ basisE₁, basisE₁⟫ -
          ⟪A₁ basisE₁, basisE₀⟫ ^ 2 := by
        rw [hA₁_eq]
        simp only [LinearMap.smul_apply, real_inner_smul_left]
        have hid : (-lam₀ * ⟪A₂ basisE₀, basisE₀⟫) * (-lam₀ * ⟪A₂ basisE₁, basisE₁⟫) -
            (-lam₀ * ⟪A₂ basisE₁, basisE₀⟫) ^ 2 =
            (-lam₀) ^ 2 * (⟪A₂ basisE₀, basisE₀⟫ * ⟪A₂ basisE₁, basisE₁⟫ -
              ⟪A₂ basisE₁, basisE₀⟫ ^ 2) := by ring
        rw [hid]; exact mul_pos (sq_pos_of_pos (neg_pos.mpr hlam₀)) hdet₂
      exact fun W hW ↦
        ⟨fullSupport_of_psd_det_pos γ₁ A₁ hA₁_symm hA₁_pos hcf₁ hdet₁ W hW,
         fullSupport_of_psd_det_pos γ₂ A₂ hA₂_symm hA₂_pos hcf₂ hdet₂ W hW⟩

/-- **Case 2B (`main.tex:545-553`, complex-conjugate eigenvalues `x₀ ± i y₀`, `y₀ ≠ 0`).** When
`α = rotScaleEquiv₂ x₀ y₀ hy₀` (`[[x₀, y₀], [-y₀, x₀]]`) with `y₀ ≠ 0`, `P.map ξ₁` and `P.map ξ₂`
are Dirac distributions. -/
theorem plane_case2B_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric
      (fun ω ↦ ξ₁ ω + rotScaleEquiv₂ x₀ y₀ hy₀ (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      P.map ξ₁ = Measure.dirac x₁ ∧ P.map ξ₂ = Measure.dirac x₂ := by
  obtain ⟨γ₁, γ₂, x₁, x₂, A₁, A₂, _, _, _, _, hμ₁, hμ₂,
    hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, hrel⟩ :=
    case2_gaussian_psd_reduction (rotScaleEquiv₂ x₀ y₀ hy₀)
      (bijective_one_add_rotScaleOp₂ x₀ y₀ hy₀) hξ₁ hξ₂ hind hsymm
  have hadj₀ : LinearMap.adjoint (rotScaleOp₂ x₀ y₀) basisE₀ = x₀ • basisE₀ + y₀ • basisE₁ :=
    ext_fin2 (by rw [adjoint_rotScaleOp₂]; simp)
      (by rw [adjoint_rotScaleOp₂]; simp)
  have hadj₁ : LinearMap.adjoint (rotScaleOp₂ x₀ y₀) basisE₁ = (-y₀) • basisE₀ + x₀ • basisE₁ :=
    ext_fin2 (by rw [adjoint_rotScaleOp₂]; simp)
      (by rw [adjoint_rotScaleOp₂]; simp)
  have heq00 : ⟪A₁ basisE₀, basisE₀⟫ +
      x₀ * ⟪A₂ basisE₀, basisE₀⟫ + y₀ * ⟪A₂ basisE₁, basisE₀⟫ = 0 := by
    have h := hrel basisE₀ basisE₀
    rw [rotScaleEquiv₂_toLinearMap, hadj₀, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_basisE₀_basisE₁ A₂ hA₂_symm] at h; linarith
  have heq11 : ⟪A₁ basisE₁, basisE₁⟫ -
      y₀ * ⟪A₂ basisE₁, basisE₀⟫ + x₀ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h := hrel basisE₁ basisE₁
    rw [rotScaleEquiv₂_toLinearMap, hadj₁, inner_add_right, real_inner_smul_right,
      real_inner_smul_right] at h; linarith
  have heq01 : ⟪A₁ basisE₁, basisE₀⟫ -
      y₀ * ⟪A₂ basisE₀, basisE₀⟫ + x₀ * ⟪A₂ basisE₁, basisE₀⟫ = 0 := by
    have h := hrel basisE₀ basisE₁
    rw [rotScaleEquiv₂_toLinearMap, hadj₁, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_basisE₀_basisE₁ A₁ hA₁_symm,
      inner_basisE₀_basisE₁ A₂ hA₂_symm] at h; linarith
  have heq10 : ⟪A₁ basisE₁, basisE₀⟫ +
      x₀ * ⟪A₂ basisE₁, basisE₀⟫ + y₀ * ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h := hrel basisE₁ basisE₀
    rw [rotScaleEquiv₂_toLinearMap, hadj₀, inner_add_right, real_inner_smul_right,
      real_inner_smul_right] at h; linarith
  have hsum_ac₂ : ⟪A₂ basisE₀, basisE₀⟫ + ⟪A₂ basisE₁, basisE₁⟫ = 0 :=
    (mul_eq_zero.mp
      (by linarith : y₀ * (⟪A₂ basisE₀, basisE₀⟫ + ⟪A₂ basisE₁, basisE₁⟫) = 0)).resolve_left hy₀
  have ha₂ : ⟪A₂ basisE₀, basisE₀⟫ = 0 := by
    have h1 := hA₂_pos basisE₀; have h2 := hA₂_pos basisE₁; linarith
  have hc₂ : ⟪A₂ basisE₁, basisE₁⟫ = 0 := by
    have h1 := hA₂_pos basisE₀; have h2 := hA₂_pos basisE₁; linarith
  obtain ⟨_, _, hb₂_le⟩ := psd_two_bounds A₂ hA₂_symm hA₂_pos
  rw [ha₂, hc₂, mul_zero] at hb₂_le
  have hb₂ : ⟪A₂ basisE₁, basisE₀⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm hb₂_le (sq_nonneg _))
  have ha₁ : ⟪A₁ basisE₀, basisE₀⟫ = 0 := by
    rw [ha₂, hb₂, mul_zero, mul_zero, add_zero, add_zero] at heq00; exact heq00
  have hc₁ : ⟪A₁ basisE₁, basisE₁⟫ = 0 := by
    rw [hb₂, hc₂, mul_zero, mul_zero, sub_zero, add_zero] at heq11; exact heq11
  exact dirac_pair_of_psd_diag_zero hμ₁ hμ₂ A₁ A₂ hA₁_symm hA₁_pos hcf₁
    hA₂_symm hA₂_pos hcf₂ ha₁ hc₁ ha₂ hc₂

end CaseTwo

end Papers.arxiv_2307_01132

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon J. A. Malham, "Coagulation,
   non-associative algebras and binary trees", arXiv:2307.00029 (v1),
   https://arxiv.org/abs/2307.00029. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2307_00029.BanachCoagulation
public import Papers.arxiv_2307_00029.TreeEvolution

/-!
# Classical Coagulation Kernels, Inviscid Burgers Reduction, and Characteristic Series

Formalizes the constant, additive, and multiplicative coagulation kernels, associativity vs.
non-associativity, time-rescaling to inviscid Burgers, pre-gelation characteristics, and low-order
Taylor match from Sections 1 and 3 of Simon J. A. Malham, *"Coagulation, non-associative algebras
and binary trees"*, `arXiv:2307.00029v1`, under standard Lean axioms.

## Main declarations

* `constCoagMul`, `bernstein_constKernel_doubleIntegral`,
  `generalTransform_smoluchowskiRHS_constKernel`, `evalTree_constCoagMul`,
  `gradedBranchOp_iterate_eval_constCoagMul`, `hasSum_constKernel_treeSeries`,
  `hasDerivAt_constKernelSol`: constant kernel `K = 1`, tree evaluations, series, and ODE.
* `modBernsteinKernel`, `bernstein_additiveKernel_doubleIntegral`,
  `generalTransform_smoluchowskiRHS_additiveKernel`, `transformedKernel_modBernsteinKernel_mul`,
  `modBernstein_multiplicativeKernel_doubleIntegral`,
  `generalTransform_smoluchowskiRHS_multiplicativeKernel`: additive `K = y + z` (`M₁ = 1`) and
  multiplicative `K = y z` weak Bernstein identities.
* `burgersProd`, `burgersProd_exp_not_assoc`, `hasDerivAt_additiveExpRescale`,
  `hasDerivAt_additiveToMultRescale`, `burgersCharacteristics_solution`, `expBernsteinChar`,
  `expBernsteinChar_solves_burgers`: non-associativity of `f ∂_s g`, rescaling `κ = 1 - e^{-t}`,
  and Burgers characteristics instantiated on `ξ(s) = s / (1 + s)`.
* `hasSum_charDeriv_geometric`, `charSol_taylor_zero`, `charSol_secondDeriv_discrepancy`,
  `expBernstein_secondDeriv_discrepancy`: Taylor match at `t = 0` and counterexamples.

## Source correspondence

Section 1 (`coagtrees.tex:157-159`), Section 3 Example 4 (`ex:constant`, `coagtrees.tex:831-851`),
Example 5 (`ex:addmult`, `coagtrees.tex:853-886`), Remark 12 (`rmk:explicit`,
`coagtrees.tex:888-906`), and Remark 16 (`coagtrees.tex:986-989`).

## Formalization Notes

In Remark 12 (`coagtrees.tex:901-902` of `arXiv:2307.00029v1`), the intermediate expansion of
`∂_t² 𝔤|_{t=0}` prints `(ξ ∘ h)(∂ξ ∘ h)² + (ξ ∘ h)² (∂²ξ ∘ h + (∂ξ ∘ h)²)` at `t = 0`, carrying
`(ξ ∘ h)²` instead of `(ξ ∘ h)` on the second `(∂ξ ∘ h)²` term (`24 ≠ 16` on `ξ(s) = 2 s`,
`s = 1`, and `-1/64 ≠ 0` on `ξ(s) = s / (1 + s)`, `s = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2307_00029

open MeasureTheory Filter Topology
open scoped BinaryTree

/-! ### Local API equations and integrability helpers -/

private theorem generalTransform_eq (h : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ) :
    generalTransform h g s = ∫ x in Set.Ioi 0, h s x * g x := rfl
private theorem bernsteinKernel_eq (s x : ℝ) : bernsteinKernel s x = 1 - Real.exp (-s * x) := rfl
private theorem transformedKernel_eq (h : ℝ → ℝ → ℝ) (s y z : ℝ) :
    transformedKernel h s y z = (1 / 2 : ℝ) * (h s (y + z) - h s y - h s z) := rfl
private theorem measurableSet_Ioi_prod : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  measurableSet_Ioi.prod measurableSet_Ioi
private theorem integrableOn_bdd_mul_Ioi {f ψ : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hψ_cont : Continuous ψ) (hψ_bdd : ∀ y : ℝ, 0 < y → |ψ y| ≤ 1) :
    IntegrableOn (fun y : ℝ ↦ ψ y * f y) (Set.Ioi 0) := by
  refine hf.norm.mono' (hψ_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bdd y hy)
private theorem integrableOn_prod_mul_Ioi {φ₁ φ₂ : ℝ → ℝ} (h₁ : IntegrableOn φ₁ (Set.Ioi 0))
    (h₂ : IntegrableOn φ₂ (Set.Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₂ p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hmul := h₁.integrable.mul_prod h₂.integrable
  rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at hmul
private theorem abs_bernstein_le_one {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    |1 - Real.exp (-s * y)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -s * y ≤ 0)],
    by linarith [Real.exp_pos (-s * y)]⟩
private theorem integrableOn_exp_neg_mul_Ioi {f : ℝ → ℝ} (s : ℝ) (hs : 0 ≤ s)
    (hf : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * f y) (Set.Ioi 0) :=
  integrableOn_bdd_mul_Ioi hf (by fun_prop) fun y hy ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith)
private theorem integrableOn_bernstein_mul_Ioi {f : ℝ → ℝ} (s : ℝ) (hs : 0 ≤ s)
    (hf : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-s * y)) * f y) (Set.Ioi 0) :=
  integrableOn_bdd_mul_Ioi hf (by fun_prop) fun y hy ↦ abs_bernstein_le_one hs hy
private theorem integrableOn_bernstein_sum_mul_Ioi {φ₁ φ₂ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h1 : IntegrableOn φ₁ (Set.Ioi 0)) (h2 : IntegrableOn φ₂ (Set.Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (1 - Real.exp (-s * (p.1 + p.2))) * (φ₁ p.1 * φ₂ p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hp := integrableOn_prod_mul_Ioi h1 h2
  refine hp.norm.mono' ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      1 - Real.exp (-s * (p.1 + p.2))).aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi_prod] with p hp'
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_bernstein_le_one hs (add_pos hp'.1 hp'.2))
private theorem prod_symm_doubleIntegral {φ₁ φ₂ : ℝ → ℝ} (c : ℝ)
    (h1 : IntegrableOn φ₁ (Set.Ioi 0)) (h2 : IntegrableOn φ₂ (Set.Ioi 0)) :
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, c * (φ₁ p.1 * φ₂ p.2) + c * (φ₂ p.1 * φ₁ p.2)) =
      2 * c * ((∫ y in Set.Ioi 0, φ₁ y) * (∫ y in Set.Ioi 0, φ₂ y)) := by
  rw [integral_add ((integrableOn_prod_mul_Ioi h1 h2).const_mul c)
      ((integrableOn_prod_mul_Ioi h2 h1).const_mul c),
    integral_const_mul, integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul φ₁ φ₂ (Set.Ioi 0) (Set.Ioi 0),
    setIntegral_prod_mul φ₂ φ₁ (Set.Ioi 0) (Set.Ioi 0)]; ring
private theorem generalTransform_smoluchowskiRHS_symm (h K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ)
    (hK_symm : ∀ y z : ℝ, 0 < y → 0 < z → K y z = K z y)
    (hInt_sum : IntegrableOn (fun p : ℝ × ℝ ↦ h s (p.1 + p.2) * (K p.1 p.2 * g p.1 * g p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hInt_left : IntegrableOn (fun p : ℝ × ℝ ↦ h s p.1 * (K p.1 p.2 * g p.1 * g p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    generalTransform h (smoluchowskiRHS K g) s = ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
      transformedKernel h s p.1 p.2 * K p.1 p.2 * g p.1 * g p.2 := by
  rw [generalTransform_eq, generalTransform_smoluchowskiRHS h K g s hK_symm
      (hInt_sum.congr_fun (fun ⟨y, z⟩ _ ↦ by dsimp only; ring) measurableSet_Ioi_prod)
      (hInt_left.congr_fun (fun ⟨y, z⟩ _ ↦ by dsimp only; ring) measurableSet_Ioi_prod)]
  exact setIntegral_congr_fun measurableSet_Ioi_prod fun ⟨y, z⟩ _ ↦ by dsimp only; ring

/-! ### Constant kernel `K(y, z) = 1` -/

/-- For `K(y, z) = 1`, the symmetrized Bernstein double integral equals `-(1 / 2) * 𝔤(s)^2`. -/
theorem bernstein_constKernel_doubleIntegral (g : ℝ → ℝ) (s : ℝ) :
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
      transformedKernel bernsteinKernel s p.1 p.2 * 1 * g p.1 * g p.2) =
      -(1 / 2 : ℝ) * (generalTransform bernsteinKernel g s) ^ 2 := by
  let φ : ℝ → ℝ := fun y ↦ (1 - Real.exp (-s * y)) * g y
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦ transformedKernel bernsteinKernel s p.1 p.2 * 1 * g p.1 * g p.2)
      (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (φ p.1 * φ p.2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    fun ⟨y, z⟩ _ ↦ by dsimp only [φ]; rw [transformedKernel_bernsteinKernel]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi_prod hcongr,
    integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul φ φ (Set.Ioi 0) (Set.Ioi 0), generalTransform_eq]
  simp_rw [φ, bernsteinKernel_eq]; ring
/-- Applying the Bernstein transform to `smoluchowskiRHS (fun _ _ ↦ 1) g` at `s ≥ 0` yields
`-(1 / 2) * (generalTransform bernsteinKernel g s) ^ 2` for `g` integrable on `(0, ∞)`. -/
theorem generalTransform_smoluchowskiRHS_constKernel {g : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hg : IntegrableOn g (Set.Ioi 0)) :
    generalTransform bernsteinKernel (smoluchowskiRHS (fun _ _ ↦ 1) g) s =
      -(1 / 2 : ℝ) * (generalTransform bernsteinKernel g s) ^ 2 := by
  rw [generalTransform_smoluchowskiRHS_symm bernsteinKernel (fun _ _ ↦ 1) g s
      (fun _ _ _ _ ↦ rfl)
      ((integrableOn_bernstein_sum_mul_Ioi hs hg hg).congr_fun
        (fun ⟨y, z⟩ _ ↦ by dsimp only; rw [bernsteinKernel_eq]; ring) measurableSet_Ioi_prod)
      ((integrableOn_prod_mul_Ioi (integrableOn_bernstein_mul_Ioi s hs hg) hg).congr_fun
        (fun ⟨y, z⟩ _ ↦ by dsimp only; rw [bernsteinKernel_eq]; ring) measurableSet_Ioi_prod),
    bernstein_constKernel_doubleIntegral]

/-- Scalar multiplication `a ⋆ b = -(1 / 2) * a * b` induced by the constant kernel. -/
noncomputable def constCoagMul (a b : ℝ) : ℝ := -(1 / 2 : ℝ) * a * b
/-- Explicit unfolding equation for `constCoagMul`. -/
theorem constCoagMul_def (a b : ℝ) : constCoagMul a b = -(1 / 2 : ℝ) * a * b := rfl
/-- In the constant-kernel case, `constCoagMul` is associative. -/
theorem constCoagMul_assoc (a b c : ℝ) :
    constCoagMul (constCoagMul a b) c = constCoagMul a (constCoagMul b c) := by
  simp only [constCoagMul_def]; ring
/-- The constant-kernel product `constCoagMul` is commutative. -/
theorem constCoagMul_comm (a b : ℝ) :
    constCoagMul a b = constCoagMul b a := by simp only [constCoagMul_def]; ring
/-- Evaluating a planar binary tree `τ` on `ξ : ℝ` under `constCoagMul` yields
`(-(1 / 2)) ^ |τ| * ξ ^ (|τ| + 1)`. -/
theorem evalTree_constCoagMul (ξ : ℝ) (τ : BinaryTree Unit) :
    evalTree constCoagMul ξ τ = (-(1 / 2 : ℝ)) ^ τ.numNodes * ξ ^ (τ.numNodes + 1) := by
  induction τ with
  | nil => simp [evalTree_nil]
  | node u l r ihl ihr =>
    cases u; rw [evalTree_node, constCoagMul_def, ihl, ihr, BinaryTree.numNodes]; ring
/-- Evaluating `(B̂_∨^[n])(•)` at `ξ` under `constCoagMul` gives
`(-(1 / 2)) ^ n * ξ ^ (n + 1)`. -/
theorem gradedBranchOp_iterate_eval_constCoagMul (ξ : ℝ) (n : ℕ) :
    (∑ τ ∈ BinaryTree.treesOfNumNodesEq n,
      ((gradedBranchOp^[n]) (basisTree ℝ bullet)).coeff τ * evalTree constCoagMul ξ τ) =
      (-(1 / 2 : ℝ)) ^ n * ξ ^ (n + 1) := by
  have hsum_w : (∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ)) =
      (n.factorial : ℝ) := by exact_mod_cast sum_weightChar_treesOfNumNodesEq n
  trans ∑ τ ∈ BinaryTree.treesOfNumNodesEq n,
      (weightChar τ : ℝ) * ((n.factorial : ℝ)⁻¹ * ((-(1 / 2 : ℝ)) ^ n * ξ ^ (n + 1)))
  · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hnum := BinaryTree.mem_treesOfNumNodesEq.mp hτ
    rw [gradedBranchOp_iterate_bullet, branchOp_iterate_bullet, TreeSeries.coeff_smul,
      smul_eq_mul, coeff_weightedGradeSum, ite_eq_left_iff.mpr fun h ↦ absurd hnum h,
      evalTree_constCoagMul, hnum]; ring
  · rw [← Finset.sum_mul, hsum_w, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
/-- Explicit evaluations of `(B̂_∨^[n])(•)` under `constCoagMul` at `n = 1, 2, 3`. -/
theorem gradedBranchOp_eval_constCoagMul_low_grades (ξ : ℝ) :
    (∑ τ ∈ BinaryTree.treesOfNumNodesEq 1,
      ((gradedBranchOp^[1]) (basisTree ℝ bullet)).coeff τ * evalTree constCoagMul ξ τ) =
      -(1 / 2 : ℝ) * ξ ^ 2 ∧
    (∑ τ ∈ BinaryTree.treesOfNumNodesEq 2,
      ((gradedBranchOp^[2]) (basisTree ℝ bullet)).coeff τ * evalTree constCoagMul ξ τ) =
      (1 / 4 : ℝ) * ξ ^ 3 ∧
    (∑ τ ∈ BinaryTree.treesOfNumNodesEq 3,
      ((gradedBranchOp^[3]) (basisTree ℝ bullet)).coeff τ * evalTree constCoagMul ξ τ) =
      -(1 / 8 : ℝ) * ξ ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [gradedBranchOp_iterate_eval_constCoagMul]; ring)
/-- Closed-form solution `ξ * (1 + (1 / 2) * t * ξ)⁻¹` for `∂_t 𝔤 = -(1 / 2) * 𝔤 ^ 2`. -/
noncomputable def constKernelSol (ξ t : ℝ) : ℝ := ξ * (1 + (1 / 2 : ℝ) * t * ξ)⁻¹
/-- Explicit unfolding equation for `constKernelSol`. -/
theorem constKernelSol_def (ξ t : ℝ) :
    constKernelSol ξ t = ξ * (1 + (1 / 2 : ℝ) * t * ξ)⁻¹ := rfl
/-- At `t = 0`, `constKernelSol ξ 0` recovers the initial datum `ξ`. -/
@[simp] theorem constKernelSol_zero (ξ : ℝ) : constKernelSol ξ 0 = ξ := by
  rw [constKernelSol_def]; simp
/-- When `|t * ξ| < 2`, the constant-kernel exponential tree series converges to
`constKernelSol ξ t = ξ * (1 + (1 / 2) * t * ξ)⁻¹`. -/
theorem hasSum_constKernel_treeSeries {ξ t : ℝ} (h : |t * ξ| < 2) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) *
      ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) * evalTree constCoagMul ξ τ)
      (constKernelSol ξ t) ∧
    (∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) *
      ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) * evalTree constCoagMul ξ τ) =
      constKernelSol ξ t := by
  have hr : |-(1 / 2 : ℝ) * t * ξ| < 1 := by
    rw [show -(1 / 2 : ℝ) * t * ξ = -(1 / 2 : ℝ) * (t * ξ) by ring, abs_mul,
      show |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) by norm_num]; linarith
  have hgeom : HasSum (fun n : ℕ ↦ ξ * (-(1 / 2 : ℝ) * t * ξ) ^ n) (constKernelSol ξ t) := by
    rw [constKernelSol_def, show 1 + (1 / 2 : ℝ) * t * ξ = 1 - (-(1 / 2 : ℝ) * t * ξ) by ring]
    exact (hasSum_geometric_of_abs_lt_one hr).mul_left ξ
  have hterm : (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) *
      ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) * evalTree constCoagMul ξ τ) =
      fun n : ℕ ↦ ξ * (-(1 / 2 : ℝ) * t * ξ) ^ n := by
    ext n
    have hsum_w : (∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast sum_weightChar_treesOfNumNodesEq n
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinner : (∑ τ ∈ BinaryTree.treesOfNumNodesEq n,
        (weightChar τ : ℝ) * evalTree constCoagMul ξ τ) =
        (n.factorial : ℝ) * ((-(1 / 2 : ℝ)) ^ n * ξ ^ (n + 1)) := by
      rw [← hsum_w, Finset.sum_mul]; exact Finset.sum_congr rfl fun τ hτ ↦ by
        rw [evalTree_constCoagMul, BinaryTree.mem_treesOfNumNodesEq.mp hτ]
    rw [hinner]; field_simp [hfac]; ring
  rw [hterm]; exact ⟨hgeom, hgeom.tsum_eq⟩
/-- For `1 + (1 / 2) * t * ξ ≠ 0` (and globally on `ξ ≥ 0, t ≥ 0`), `constKernelSol ξ` solves
`∂_t 𝔤 = -(1 / 2) * 𝔤 ^ 2` with `𝔤(0) = ξ`. -/
theorem hasDerivAt_constKernelSol (ξ : ℝ) :
    constKernelSol ξ 0 = ξ ∧
    (∀ t : ℝ, 1 + (1 / 2 : ℝ) * t * ξ ≠ 0 →
      HasDerivAt (constKernelSol ξ) (-(1 / 2 : ℝ) * (constKernelSol ξ t) ^ 2) t) ∧
    (∀ t : ℝ, 0 ≤ ξ → 0 ≤ t → 1 + (1 / 2 : ℝ) * t * ξ ≠ 0 ∧
      HasDerivAt (constKernelSol ξ)
        (constCoagMul (constKernelSol ξ t) (constKernelSol ξ t)) t) := by
  have hd : ∀ t : ℝ, 1 + (1 / 2 : ℝ) * t * ξ ≠ 0 →
      HasDerivAt (constKernelSol ξ) (-(1 / 2 : ℝ) * (constKernelSol ξ t) ^ 2) t := fun t hne ↦ by
    have hu : HasDerivAt (fun τ : ℝ ↦ 1 + (1 / 2 : ℝ) * τ * ξ) ((1 / 2 : ℝ) * ξ) t :=
      ((hasDerivAt_const t (1 : ℝ)).add
        (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).mul_const ξ)).congr_deriv (by ring)
    exact ((hu.inv hne).const_mul ξ).congr_deriv (by rw [constKernelSol_def]; field_simp [hne])
  refine ⟨constKernelSol_zero ξ, hd, fun t hξ ht ↦ ?_⟩
  have hpos : 0 < 1 + (1 / 2 : ℝ) * t * ξ := by positivity
  refine ⟨hpos.ne', ?_⟩
  rw [constCoagMul_def, show -(1 / 2 : ℝ) * constKernelSol ξ t * constKernelSol ξ t =
    -(1 / 2 : ℝ) * (constKernelSol ξ t) ^ 2 by ring]
  exact hd t hpos.ne'

/-! ### Additive & multiplicative kernels, Burgers non-associativity, and rescaling -/

/-- Differentiation under the integral sign for the Bernstein transform at `s > 0`. -/
theorem deriv_generalTransform_bernsteinKernel {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg0 : IntegrableOn g (Set.Ioi 0))
    (hg1 : IntegrableOn (fun y : ℝ ↦ y * g y) (Set.Ioi 0)) :
    deriv (generalTransform bernsteinKernel g) s =
      ∫ y in Set.Ioi 0, y * Real.exp (-s * y) * g y := by
  have hmom := bernstein_iteratedDeriv_add_modifiedMoment (g := g) 1
    (fun j hj ↦ by interval_cases j <;> simpa using ‹_›) hs
  rw [pow_one, iteratedDeriv_one, modifiedMoment_succ] at hmom
  have hrhs : (∫ y in Set.Ioi 0, y ^ 1 * (1 - Real.exp (-s * y)) * g y) =
      (∫ y in Set.Ioi 0, y * g y) - ∫ y in Set.Ioi 0, y * Real.exp (-s * y) * g y := by
    rw [← integral_sub hg1 ((integrableOn_exp_neg_mul_Ioi s hs.le hg1).congr_fun
      (fun y _ ↦ by dsimp only; ring) measurableSet_Ioi)]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  have hpow : (∫ x in Set.Ioi (0 : ℝ), x ^ (0 + 1) * g x) = ∫ y in Set.Ioi 0, y * g y :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp
  rw [hrhs, hpow] at hmom; linarith
/-- For `K(y, z) = y + z` with unit first moment `∫_{y > 0} y g(y) = 1`, the Bernstein double
integral equals `𝔤 s * deriv 𝔤 s - 𝔤 s`. -/
theorem bernstein_additiveKernel_doubleIntegral {g : ℝ → ℝ} {s : ℝ}
    (hg0 : IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-s * y)) * g y) (Set.Ioi 0))
    (hg1 : IntegrableOn (fun y : ℝ ↦ y * g y) (Set.Ioi 0))
    (hg1_exp : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-s * y) * g y) (Set.Ioi 0))
    (hderiv : deriv (generalTransform bernsteinKernel g) s =
      ∫ y in Set.Ioi 0, y * Real.exp (-s * y) * g y)
    (hM1 : ∫ y in Set.Ioi 0, y * g y = 1) :
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
      transformedKernel bernsteinKernel s p.1 p.2 * (p.1 + p.2) * g p.1 * g p.2) =
      generalTransform bernsteinKernel g s * deriv (generalTransform bernsteinKernel g) s -
        generalTransform bernsteinKernel g s := by
  let φ₀ : ℝ → ℝ := fun y ↦ (1 - Real.exp (-s * y)) * g y
  let φ₁ : ℝ → ℝ := fun y ↦ y * (1 - Real.exp (-s * y)) * g y
  have hφ₁ : IntegrableOn φ₁ (Set.Ioi 0) :=
    (hg1.sub hg1_exp).congr_fun (fun y _ ↦ by dsimp [φ₁]; ring) measurableSet_Ioi
  have hφ₁_int : ∫ y in Set.Ioi 0, φ₁ y = 1 - deriv (generalTransform bernsteinKernel g) s := by
    rw [show φ₁ = fun y ↦ y * g y - y * Real.exp (-s * y) * g y by ext y; dsimp [φ₁]; ring,
      integral_sub hg1 hg1_exp, hM1, hderiv]
  have hφ₀_int : ∫ y in Set.Ioi 0, φ₀ y = generalTransform bernsteinKernel g s := by
    rw [generalTransform_eq]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [bernsteinKernel_eq]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦ transformedKernel bernsteinKernel s p.1 p.2 * (p.1 + p.2) * g p.1 * g p.2)
      (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (φ₁ p.1 * φ₀ p.2) + -(1 / 2 : ℝ) * (φ₀ p.1 * φ₁ p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := fun ⟨y, z⟩ _ ↦ by
    dsimp only; rw [transformedKernel_bernsteinKernel]; dsimp [φ₀, φ₁]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi_prod hcongr,
    prod_symm_doubleIntegral (-(1 / 2 : ℝ)) hφ₁ hg0, hφ₁_int, hφ₀_int]; ring
/-- Smoluchowski Bernstein identity for `K(y, z) = y + z` at `s > 0` with `M₁ = 1`. -/
theorem generalTransform_smoluchowskiRHS_additiveKernel {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg0 : IntegrableOn g (Set.Ioi 0)) (hg1 : IntegrableOn (fun y : ℝ ↦ y * g y) (Set.Ioi 0))
    (hM1 : ∫ y in Set.Ioi 0, y * g y = 1) :
    generalTransform bernsteinKernel (smoluchowskiRHS (fun y z ↦ y + z) g) s =
      generalTransform bernsteinKernel g s * deriv (generalTransform bernsteinKernel g) s -
        generalTransform bernsteinKernel g s := by
  have hg0_b := integrableOn_bernstein_mul_Ioi s hs.le hg0
  have hg1_exp : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-s * y) * g y) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi s hs.le hg1).congr_fun
      (fun y _ ↦ by dsimp only; ring) measurableSet_Ioi
  rw [generalTransform_smoluchowskiRHS_symm bernsteinKernel (fun y z ↦ y + z) g s
      (fun y z _ _ ↦ add_comm y z)
      (((integrableOn_bernstein_sum_mul_Ioi hs.le hg1 hg0).add
        (integrableOn_bernstein_sum_mul_Ioi hs.le hg0 hg1)).congr_fun
        (fun ⟨y, z⟩ _ ↦ by simp only [Pi.add_apply]; rw [bernsteinKernel_eq]; ring)
        measurableSet_Ioi_prod)
      (((integrableOn_prod_mul_Ioi (integrableOn_bernstein_mul_Ioi s hs.le hg1) hg0).add
        (integrableOn_prod_mul_Ioi hg0_b hg1)).congr_fun
        (fun ⟨y, z⟩ _ ↦ by simp only [Pi.add_apply]; rw [bernsteinKernel_eq]; ring)
        measurableSet_Ioi_prod),
    bernstein_additiveKernel_doubleIntegral hg0_b hg1 hg1_exp
      (deriv_generalTransform_bernsteinKernel hs hg0 hg1) hM1]
/-- Modified Bernstein kernel `h*(s, x) = x * (1 - e^{-s x})` for `K(y, z) = y * z`. -/
noncomputable def modBernsteinKernel (s x : ℝ) : ℝ := x * (1 - Real.exp (-s * x))
/-- Explicit unfolding equation for `modBernsteinKernel`. -/
theorem modBernsteinKernel_def (s x : ℝ) :
    modBernsteinKernel s x = x * (1 - Real.exp (-s * x)) := rfl
/-- The modified Bernstein transform of `g` agrees with the Bernstein transform of `x * g(x)`. -/
theorem generalTransform_modBernsteinKernel_eq (g : ℝ → ℝ) (s : ℝ) :
    generalTransform modBernsteinKernel g s =
      generalTransform bernsteinKernel (fun x ↦ x * g x) s := by
  rw [generalTransform_eq, generalTransform_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
    rw [modBernsteinKernel_def, bernsteinKernel_eq]; ring
/-- Pointwise factorization of `transformedKernel modBernsteinKernel s y z * (y * z)`. -/
theorem transformedKernel_modBernsteinKernel_mul (s y z : ℝ) :
    transformedKernel modBernsteinKernel s y z * (y * z) =
      (1 / 2 : ℝ) * (y ^ 2 * Real.exp (-s * y) * modBernsteinKernel s z +
        modBernsteinKernel s y * (z ^ 2 * Real.exp (-s * z))) := by
  rw [transformedKernel_eq, modBernsteinKernel_def, modBernsteinKernel_def,
    modBernsteinKernel_def, show -s * (y + z) = -s * y + -s * z by ring, Real.exp_add]; ring
/-- Differentiation under the integral sign for `generalTransform modBernsteinKernel g` at
`s > 0`: `deriv 𝔤* s = ∫_{y > 0} y² * e^{-s y} * g(y) dy`. -/
theorem deriv_generalTransform_modBernsteinKernel {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg1 : IntegrableOn (fun y : ℝ ↦ y * g y) (Set.Ioi 0))
    (hg2 : IntegrableOn (fun y : ℝ ↦ y ^ 2 * g y) (Set.Ioi 0)) :
    deriv (generalTransform modBernsteinKernel g) s =
      ∫ y in Set.Ioi 0, y ^ 2 * Real.exp (-s * y) * g y := by
  rw [show generalTransform modBernsteinKernel g =
      generalTransform bernsteinKernel (fun x ↦ x * g x) from
      funext (generalTransform_modBernsteinKernel_eq g),
    deriv_generalTransform_bernsteinKernel hs hg1
      (hg2.congr_fun (fun y _ ↦ by dsimp only; ring) measurableSet_Ioi)]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
/-- For `K(y, z) = y * z`, the symmetrized modified Bernstein double integral equals
`𝔤* s * deriv 𝔤* s`. -/
theorem modBernstein_multiplicativeKernel_doubleIntegral {g : ℝ → ℝ} {s : ℝ}
    (hg1_mod : IntegrableOn (fun y : ℝ ↦ modBernsteinKernel s y * g y) (Set.Ioi 0))
    (hg2_exp : IntegrableOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-s * y) * g y) (Set.Ioi 0))
    (hderiv : deriv (generalTransform modBernsteinKernel g) s =
      ∫ y in Set.Ioi 0, y ^ 2 * Real.exp (-s * y) * g y) :
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
      transformedKernel modBernsteinKernel s p.1 p.2 * (p.1 * p.2) * g p.1 * g p.2) =
      generalTransform modBernsteinKernel g s *
        deriv (generalTransform modBernsteinKernel g) s := by
  let ψ₁ : ℝ → ℝ := fun y ↦ y ^ 2 * Real.exp (-s * y) * g y
  let ψ₂ : ℝ → ℝ := fun y ↦ modBernsteinKernel s y * g y
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦
        transformedKernel modBernsteinKernel s p.1 p.2 * (p.1 * p.2) * g p.1 * g p.2)
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (ψ₁ p.1 * ψ₂ p.2) + (1 / 2 : ℝ) * (ψ₂ p.1 * ψ₁ p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := fun ⟨y, z⟩ _ ↦ by
    dsimp only; rw [transformedKernel_modBernsteinKernel_mul]; dsimp [ψ₁, ψ₂]; ring
  have hψ₂ : ∫ y in Set.Ioi 0, ψ₂ y = generalTransform modBernsteinKernel g s := by
    rw [generalTransform_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi_prod hcongr,
    prod_symm_doubleIntegral (1 / 2 : ℝ) hg2_exp hg1_mod, hψ₂,
    show ∫ y in Set.Ioi 0, ψ₁ y = deriv (generalTransform modBernsteinKernel g) s from
      hderiv.symm]; ring
/-- Smoluchowski modified Bernstein identity for `K(y, z) = y * z` at `s > 0`. -/
theorem generalTransform_smoluchowskiRHS_multiplicativeKernel {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg1 : IntegrableOn (fun y : ℝ ↦ y * g y) (Set.Ioi 0))
    (hg2 : IntegrableOn (fun y : ℝ ↦ y ^ 2 * g y) (Set.Ioi 0)) :
    generalTransform modBernsteinKernel (smoluchowskiRHS (fun y z ↦ y * z) g) s =
      generalTransform modBernsteinKernel g s *
        deriv (generalTransform modBernsteinKernel g) s := by
  rw [generalTransform_smoluchowskiRHS_symm modBernsteinKernel (fun y z ↦ y * z) g s
      (fun y z _ _ ↦ mul_comm y z)
      (((integrableOn_bernstein_sum_mul_Ioi hs.le hg2 hg1).add
        (integrableOn_bernstein_sum_mul_Ioi hs.le hg1 hg2)).congr_fun
        (fun ⟨y, z⟩ _ ↦ by simp only [Pi.add_apply]; rw [modBernsteinKernel_def]; ring)
        measurableSet_Ioi_prod)
      ((integrableOn_prod_mul_Ioi (integrableOn_bernstein_mul_Ioi s hs.le hg2) hg1).congr_fun
        (fun ⟨y, z⟩ _ ↦ by dsimp only; rw [modBernsteinKernel_def]; ring) measurableSet_Ioi_prod),
    modBernstein_multiplicativeKernel_doubleIntegral
      ((integrableOn_bernstein_mul_Ioi s hs.le hg1).congr_fun
        (fun y _ ↦ by rw [modBernsteinKernel_def]; ring) measurableSet_Ioi)
      ((integrableOn_exp_neg_mul_Ioi s hs.le hg2).congr_fun
        (fun y _ ↦ by dsimp only; ring) measurableSet_Ioi)
      (deriv_generalTransform_modBernsteinKernel hs hg1 hg2)]
/-- Non-associative inviscid Burgers product `(f ⋆ g)(s) = f(s) * ∂_s g(s)` on `ℝ → ℝ`. -/
noncomputable def burgersProd (f g : ℝ → ℝ) (s : ℝ) : ℝ := f s * deriv g s
/-- Explicit unfolding equation for `burgersProd`. -/
theorem burgersProd_def (f g : ℝ → ℝ) (s : ℝ) : burgersProd f g s = f s * deriv g s := rfl
/-- The inviscid Burgers product `burgersProd` is genuinely non-associative on `Real.exp`. -/
theorem burgersProd_exp_not_assoc :
    burgersProd (burgersProd Real.exp Real.exp) Real.exp ≠
      burgersProd Real.exp (burgersProd Real.exp Real.exp) := by
  intro h; have h0 := congrFun h 0
  have hprod : burgersProd Real.exp Real.exp = fun s ↦ Real.exp s * Real.exp s := by
    ext s; rw [burgersProd_def, Real.deriv_exp]
  have hd2 : deriv (fun s : ℝ ↦ Real.exp s * Real.exp s) 0 = 2 := by
    have hd := (Real.hasDerivAt_exp 0).mul (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at hd; norm_num at hd; exact hd.deriv
  rw [burgersProd_def, burgersProd_def, hprod, burgersProd_def, Real.deriv_exp, hd2,
    Real.exp_zero] at h0; norm_num at h0
/-- Exponential rescaling `h(s, t) = e^t * g(s, t)` mapping `∂_t g = g ∂_s g - g` to
`∂_t h = e^{-t} h ∂_s h`. -/
noncomputable def additiveExpRescale (g : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := Real.exp t * g s t
/-- If `g` solves `∂_t g = g ∂_s g - g`, then `h = additiveExpRescale g` satisfies
`∂_t h = e^{-t} * h * ∂_s h`. -/
theorem hasDerivAt_additiveExpRescale {g : ℝ → ℝ → ℝ} {s t : ℝ}
    (hg : HasDerivAt (fun τ ↦ g s τ) (g s t * deriv (fun σ ↦ g σ t) s - g s t) t) :
    HasDerivAt (fun τ ↦ additiveExpRescale g s τ)
      (Real.exp (-t) * additiveExpRescale g s t *
        deriv (fun σ ↦ additiveExpRescale g σ t) s) t := by
  have hds : deriv (fun σ ↦ additiveExpRescale g σ t) s =
      Real.exp t * deriv (fun σ ↦ g σ t) s := deriv_const_mul_field (Real.exp t)
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ((Real.hasDerivAt_exp t).mul hg).congr_deriv ?_
  rw [hds]; dsimp only [additiveExpRescale]
  linear_combination -(g s t * (Real.exp t * deriv (fun σ ↦ g σ t) s)) * hexp
/-- Time-rescaled transformation `h*(s, κ) = (1 - κ)⁻¹ * g(s, -log(1 - κ))` (`κ = 1 - e^{-t}`). -/
noncomputable def additiveToMultRescale (g : ℝ → ℝ → ℝ) (s κ : ℝ) : ℝ :=
  (1 - κ)⁻¹ * g s (-Real.log (1 - κ))
/-- At `κ = 0`, `additiveToMultRescale g s 0` coincides with `g s 0`. -/
@[simp] theorem additiveToMultRescale_zero (g : ℝ → ℝ → ℝ) (s : ℝ) :
    additiveToMultRescale g s 0 = g s 0 := by simp [additiveToMultRescale]
/-- For `κ < 1`, if `g` solves `∂_t g = g ∂_s g - g` at `t = -log(1 - κ)`, then
`h* = additiveToMultRescale g` satisfies `∂_κ h* = h* ∂_s h*`. -/
theorem hasDerivAt_additiveToMultRescale {g : ℝ → ℝ → ℝ} {s κ : ℝ} (hκ : κ < 1)
    (hg : HasDerivAt (fun τ ↦ g s τ) (g s (-Real.log (1 - κ)) *
      deriv (fun σ ↦ g σ (-Real.log (1 - κ))) s - g s (-Real.log (1 - κ)))
      (-Real.log (1 - κ))) :
    HasDerivAt (fun r ↦ additiveToMultRescale g s r)
      (additiveToMultRescale g s κ * deriv (fun σ ↦ additiveToMultRescale g σ κ) s) κ := by
  have h1κ : 1 - κ ≠ 0 := by linarith
  have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) κ :=
    ((hasDerivAt_const κ (1 : ℝ)).sub (hasDerivAt_id κ)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹) (((1 - κ) ^ 2)⁻¹) κ :=
    (hsub.inv h1κ).congr_deriv (by ring)
  have hlog : HasDerivAt (fun r : ℝ ↦ -Real.log (1 - r)) ((1 - κ)⁻¹) κ :=
    (hsub.log h1κ).neg.congr_deriv (by ring)
  have hds : deriv (fun σ ↦ additiveToMultRescale g σ κ) s =
      (1 - κ)⁻¹ * deriv (fun σ ↦ g σ (-Real.log (1 - κ))) s :=
    deriv_const_mul_field (1 - κ)⁻¹
  refine (hinv.mul (hg.comp κ hlog)).congr_deriv ?_
  dsimp only [Function.comp_apply, additiveToMultRescale] at hds ⊢
  rw [hds]; field_simp [h1κ]; ring

/-! ### Method of characteristics for `∂_t 𝔤 = 𝔤 ∂_s 𝔤` and concrete Bernstein instantiation -/

private theorem deriv_char_time_aux {ξ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {s t : ℝ}
    (hchar_t : (fun τ ↦ h s τ) =ᶠ[𝓝 t] (fun τ ↦ s + τ * ξ (h s τ)))
    (hξ : DifferentiableAt ℝ ξ (h s t)) (ht_diff : DifferentiableAt ℝ (fun τ ↦ h s τ) t)
    (hdenom : 1 - t * deriv ξ (h s t) ≠ 0) :
    deriv (fun τ ↦ h s τ) t = ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹ := by
  have hrhs := (hasDerivAt_const t s).add ((hasDerivAt_id t).mul (hξ.hasDerivAt.comp t
    ht_diff.hasDerivAt))
  have heq := ht_diff.hasDerivAt.unique (hrhs.congr_of_eventuallyEq hchar_t)
  dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id] at heq
  have hlin : (1 - t * deriv ξ (h s t)) * deriv (fun τ ↦ h s τ) t = ξ (h s t) := by linarith
  calc deriv (fun τ ↦ h s τ) t = (1 - t * deriv ξ (h s t))⁻¹ *
        ((1 - t * deriv ξ (h s t)) * deriv (fun τ ↦ h s τ) t) := by field_simp [hdenom]
    _ = ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹ := by rw [hlin, mul_comm]
/-- Method of characteristics for `∂_t 𝔤 = 𝔤 ∂_s 𝔤`: if `h(s, t) = s + t * ξ(h(s, t))` locally
with `h(s, 0) = s` and `1 - t * deriv ξ (h s t) ≠ 0`, then `g(s, t) = ξ(h(s, t))` solves
`∂_t g = g * ∂_s g` with `g(s, 0) = ξ(s)`. -/
theorem burgersCharacteristics_solution {ξ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {s t : ℝ}
    (h0 : h s 0 = s) (hchar_t : (fun τ ↦ h s τ) =ᶠ[𝓝 t] (fun τ ↦ s + τ * ξ (h s τ)))
    (hchar_s : (fun σ ↦ h σ t) =ᶠ[𝓝 s] (fun σ ↦ σ + t * ξ (h σ t)))
    (hξ : DifferentiableAt ℝ ξ (h s t)) (ht_diff : DifferentiableAt ℝ (fun τ ↦ h s τ) t)
    (hs_diff : DifferentiableAt ℝ (fun σ ↦ h σ t) s) (hdenom : 1 - t * deriv ξ (h s t) ≠ 0) :
    ξ (h s 0) = ξ s ∧ deriv (fun τ ↦ h s τ) t = ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹ ∧
    deriv (fun σ ↦ h σ t) s = (1 - t * deriv ξ (h s t))⁻¹ ∧
    HasDerivAt (fun τ ↦ ξ (h s τ)) (ξ (h s t) * deriv (fun σ ↦ ξ (h σ t)) s) t ∧
    deriv (fun τ ↦ ξ (h s τ)) t = ξ (h s t) * deriv (fun σ ↦ ξ (h σ t)) s := by
  have hdt := deriv_char_time_aux hchar_t hξ ht_diff hdenom
  have hds : deriv (fun σ ↦ h σ t) s = (1 - t * deriv ξ (h s t))⁻¹ := by
    have hrhs := (hasDerivAt_id s).add ((hξ.hasDerivAt.comp s hs_diff.hasDerivAt).const_mul t)
    have heq := hs_diff.hasDerivAt.unique (hrhs.congr_of_eventuallyEq hchar_s)
    have hlin : (1 - t * deriv ξ (h s t)) * deriv (fun σ ↦ h σ t) s = 1 := by linarith
    calc deriv (fun σ ↦ h σ t) s = (1 - t * deriv ξ (h s t))⁻¹ *
          ((1 - t * deriv ξ (h s t)) * deriv (fun σ ↦ h σ t) s) := by field_simp [hdenom]
      _ = (1 - t * deriv ξ (h s t))⁻¹ := by rw [hlin, mul_one]
  have hgs : deriv (fun σ ↦ ξ (h σ t)) s = deriv ξ (h s t) * deriv (fun σ ↦ h σ t) s :=
    (hξ.hasDerivAt.comp s hs_diff.hasDerivAt).deriv
  have hgt' : HasDerivAt (fun τ ↦ ξ (h s τ)) (ξ (h s t) * deriv (fun σ ↦ ξ (h σ t)) s) t :=
    (hξ.hasDerivAt.comp t ht_diff.hasDerivAt).congr_deriv (by rw [hdt, hgs, hds]; ring)
  exact ⟨congrArg ξ h0, hdt, hds, hgt', hgt'.deriv⟩
/-- Explicit Bernstein initial datum `ξ(s) = s / (1 + s)` corresponding to `g(x) = e^{-x}`. -/
noncomputable def expBernsteinInit (s : ℝ) : ℝ := s / (1 + s)
/-- Closed-form pre-gelation characteristic root `h(s, t)` of `h - t * h / (1 + h) = s`. -/
noncomputable def expBernsteinChar (s t : ℝ) : ℝ :=
  (-(1 - t - s) + Real.sqrt ((1 - t - s) ^ 2 + 4 * s)) / 2
/-- For `s > 0` and all `t : ℝ`, `expBernsteinChar s t` is positive and solves
`h(s, t) - t * expBernsteinInit (h(s, t)) = s`, with `h(s, 0) = s`. -/
theorem expBernsteinChar_fixedPoint {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 < expBernsteinChar s t ∧ expBernsteinChar s 0 = s ∧
    expBernsteinChar s t - t * expBernsteinInit (expBernsteinChar s t) = s ∧
    expBernsteinChar s t = s + t * expBernsteinInit (expBernsteinChar s t) := by
  let b : ℝ := 1 - t - s; let D : ℝ := b ^ 2 + 4 * s
  have hD_gt : b ^ 2 < D := by dsimp [D]; linarith
  have hb_lt : b < Real.sqrt D := (le_abs_self b).trans_lt <| by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hD_gt
  have hu_pos : 0 < expBernsteinChar s t := by change 0 < (-b + Real.sqrt D) / 2; linarith
  have h0 : expBernsteinChar s 0 = s := by
    rw [expBernsteinChar, sub_zero, show (1 - s) ^ 2 + 4 * s = (1 + s) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]; ring
  have hsq : (Real.sqrt D) ^ 2 = b ^ 2 + 4 * s := Real.sq_sqrt (le_trans (sq_nonneg b) hD_gt.le)
  have hquad : (expBernsteinChar s t) ^ 2 + b * expBernsteinChar s t - s = 0 := by
    change ((-b + Real.sqrt D) / 2) ^ 2 + b * ((-b + Real.sqrt D) / 2) - s = 0
    linear_combination (1 / 4 : ℝ) * hsq
  have h1u : 1 + expBernsteinChar s t ≠ 0 := by linarith
  have hfp : expBernsteinChar s t - t * expBernsteinInit (expBernsteinChar s t) = s := by
    rw [expBernsteinInit]; apply eq_of_sub_eq_zero
    have hmul : (expBernsteinChar s t - t * (expBernsteinChar s t / (1 + expBernsteinChar s t)) -
        s) * (1 + expBernsteinChar s t) = 0 := by field_simp [h1u]; linear_combination hquad
    exact (mul_eq_zero.mp hmul).resolve_right h1u
  exact ⟨hu_pos, h0, hfp, by linarith⟩
/-- Derivative formula `HasDerivAt expBernsteinInit (1 / (1 + u) ^ 2) u` for `1 + u ≠ 0`. -/
theorem hasDerivAt_expBernsteinInit {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt expBernsteinInit (1 / (1 + u) ^ 2) u :=
  ((hasDerivAt_id u).div ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)) hu).congr_deriv
    (by dsimp only [Pi.add_apply, id]; field_simp [hu]; ring)
private theorem differentiableAt_expBernsteinChar_time {s t : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun τ ↦ expBernsteinChar s τ) t :=
  ((by fun_prop : DifferentiableAt ℝ (fun τ : ℝ ↦ -(1 - τ - s)) t).add
    ((by fun_prop : DifferentiableAt ℝ (fun τ : ℝ ↦ (1 - τ - s) ^ 2 + 4 * s) t).sqrt
      (by positivity))).div_const 2
/-- Concrete non-vacuous instantiation of `burgersCharacteristics_solution` on
`expBernsteinInit(s) = s / (1 + s)` (`s > 0`, `t < 1`): all hypotheses hold jointly. -/
theorem expBernsteinChar_solves_burgers {s t : ℝ} (hs : 0 < s) (ht : t < 1) :
    expBernsteinInit s = generalTransform bernsteinKernel (fun x ↦ Real.exp (-x)) s ∧
    0 < 1 - t * deriv expBernsteinInit (expBernsteinChar s t) ∧
    expBernsteinInit (expBernsteinChar s 0) = expBernsteinInit s ∧
    deriv (fun τ ↦ expBernsteinInit (expBernsteinChar s τ)) t =
      expBernsteinInit (expBernsteinChar s t) *
        deriv (fun σ ↦ expBernsteinInit (expBernsteinChar σ t)) s := by
  have hfp := expBernsteinChar_fixedPoint hs t
  have h1u : 1 + expBernsteinChar s t ≠ 0 := by linarith [hfp.1]
  have hξ_hd := hasDerivAt_expBernsteinInit h1u
  have hjac_pos : 0 < 1 - t * deriv expBernsteinInit (expBernsteinChar s t) := by
    rw [hξ_hd.deriv]; have hsq_gt : 1 < (1 + expBernsteinChar s t) ^ 2 := by nlinarith [hfp.1]
    rw [show 1 - t * (1 / (1 + expBernsteinChar s t) ^ 2) =
      ((1 + expBernsteinChar s t) ^ 2 - t) / (1 + expBernsteinChar s t) ^ 2 by field_simp [h1u]]
    have hnum_pos : 0 < (1 + expBernsteinChar s t) ^ 2 - t := by linarith
    positivity
  have hs_diff : DifferentiableAt ℝ (fun σ ↦ expBernsteinChar σ t) s :=
    ((by fun_prop : DifferentiableAt ℝ (fun σ : ℝ ↦ -(1 - t - σ)) s).add
      ((by fun_prop : DifferentiableAt ℝ (fun σ : ℝ ↦ (1 - t - σ) ^ 2 + 4 * σ) s).sqrt
        (by positivity))).div_const 2
  have hsol := burgersCharacteristics_solution hfp.2.1
    (Eventually.of_forall fun τ ↦ (expBernsteinChar_fixedPoint hs τ).2.2.2)
    (by filter_upwards [isOpen_Ioi.mem_nhds hs] with σ hσ
        exact (expBernsteinChar_fixedPoint hσ t).2.2.2)
    hξ_hd.differentiableAt (differentiableAt_expBernsteinChar_time hs) hs_diff hjac_pos.ne'
  exact ⟨(generalTransform_bernstein_exp hs.le).symm, hjac_pos, hsol.1, hsol.2.2.2.2⟩

/-! ### Geometric series, Taylor match at `t = 0`, and counterexamples -/

/-- When `|t * deriv ξ (h s t)| < 1`, the characteristic time derivative expands as the
convergent geometric series `∑' k, ξ(h(s, t)) * t^k * (∂ξ(h(s, t)))^{k+1}`. -/
theorem hasSum_charDeriv_geometric (ξ : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (s t : ℝ)
    (hr : |t * deriv ξ (h s t)| < 1) :
    HasSum (fun k : ℕ ↦ ξ (h s t) * t ^ k * (deriv ξ (h s t)) ^ (k + 1))
      (ξ (h s t) * deriv ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹) ∧
    (∑' k : ℕ, ξ (h s t) * t ^ k * (deriv ξ (h s t)) ^ (k + 1)) =
      ξ (h s t) * deriv ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹ := by
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (ξ (h s t) * deriv ξ (h s t))
  rw [show (fun k : ℕ ↦ ξ (h s t) * deriv ξ (h s t) * (t * deriv ξ (h s t)) ^ k) =
      fun k : ℕ ↦ ξ (h s t) * t ^ k * (deriv ξ (h s t)) ^ (k + 1) by ext k; ring] at hgeom
  exact ⟨hgeom, hgeom.tsum_eq⟩
/-- First and second time derivatives at `t = 0` of `g(s, t) = ξ(h(s, t))` along a characteristic
`h(s, t) = s + t * ξ(h(s, t))`, matching `(ξ ⋆ ξ) ⋆ ξ + ξ ⋆ (ξ ⋆ ξ)` and the grade-2 trees. -/
theorem charSol_taylor_zero {ξ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {s : ℝ}
    (h0 : h s 0 = s) (hchar : ∀ᶠ t in 𝓝 (0 : ℝ), h s t = s + t * ξ (h s t))
    (hξ1 : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ ξ u) (hξ2 : DifferentiableAt ℝ (deriv ξ) s)
    (hh1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun τ ↦ h s τ) t) :
    deriv (fun t ↦ ξ (h s t)) 0 = burgersProd ξ ξ s ∧
    deriv (fun t ↦ deriv (fun τ ↦ ξ (h s τ)) t) 0 =
      burgersProd (burgersProd ξ ξ) ξ s + burgersProd ξ (burgersProd ξ ξ) s ∧
    deriv (fun t ↦ deriv (fun τ ↦ ξ (h s τ)) t) 0 =
      2 * ξ s * (deriv ξ s) ^ 2 + (ξ s) ^ 2 * deriv (deriv ξ) s ∧
    burgersProd (burgersProd ξ ξ) ξ s + burgersProd ξ (burgersProd ξ ξ) s =
      evalTree burgersProd ξ (vee △ bullet) s + evalTree burgersProd ξ (bullet △ vee) s := by
  have htend_h : Tendsto (fun τ ↦ h s τ) (𝓝 0) (𝓝 s) := by
    simpa [h0] using hh1.self_of_nhds.continuousAt.tendsto
  have htend_prod : Tendsto (fun t : ℝ ↦ 1 - t * deriv ξ (h s t)) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mul (hξ2.continuousAt.tendsto.comp htend_h))
  have hchar_nhds := hchar.eventually_nhds
  have hderiv_ev : (fun t ↦ deriv (fun τ ↦ ξ (h s τ)) t) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ deriv ξ (h s t) * ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹ := by
    filter_upwards [hchar_nhds, htend_h.eventually hξ1, hh1,
      htend_prod.eventually_ne one_ne_zero] with t hct hξt hht hdt
    have hcomp := (hξt.hasDerivAt.comp t hht.hasDerivAt).deriv
    change deriv (fun τ ↦ ξ (h s τ)) t = _ at hcomp
    rw [hcomp, deriv_char_time_aux hct hξt hht hdt]; ring
  have hd_h0 : HasDerivAt (fun τ ↦ h s τ) (ξ s) 0 := by
    have hd := deriv_char_time_aux hchar_nhds.self_of_nhds
      (h0.symm ▸ hξ1.self_of_nhds) hh1.self_of_nhds (by simp)
    rw [h0] at hd; simp only [zero_mul, sub_zero, inv_one, mul_one] at hd
    exact hd ▸ hh1.self_of_nhds.hasDerivAt
  have hd1 : deriv (fun t ↦ ξ (h s t)) 0 = burgersProd ξ ξ s := by
    have hev0 := hderiv_ev.self_of_nhds; dsimp only at hev0; rw [hev0, h0, burgersProd_def]; ring
  have hA : HasDerivAt (fun t ↦ deriv ξ (h s t)) (deriv (deriv ξ) s * ξ s) 0 :=
    (by rw [h0]; exact hξ2.hasDerivAt : HasDerivAt (deriv ξ) (deriv (deriv ξ) s) (h s 0)).comp 0
      hd_h0
  have hB : HasDerivAt (fun t ↦ ξ (h s t)) (deriv ξ s * ξ s) 0 :=
    (by rw [h0]; exact hξ1.self_of_nhds.hasDerivAt :
      HasDerivAt ξ (deriv ξ s) (h s 0)).comp 0 hd_h0
  have hC : HasDerivAt (fun t ↦ (1 - t * deriv ξ (h s t))⁻¹) (deriv ξ s) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).mul hA)).inv
      (by simp [h0])).congr_deriv (by dsimp [Pi.sub_apply, Pi.mul_apply, id]; simp [h0])
  have hΦ : HasDerivAt (fun t ↦ deriv ξ (h s t) * ξ (h s t) * (1 - t * deriv ξ (h s t))⁻¹)
      (2 * ξ s * (deriv ξ s) ^ 2 + (ξ s) ^ 2 * deriv (deriv ξ) s) 0 :=
    ((hA.mul hB).mul hC).congr_deriv (by dsimp [Pi.mul_apply]; rw [h0]; ring)
  have hd2_explicit : deriv (fun t ↦ deriv (fun τ ↦ ξ (h s τ)) t) 0 =
      2 * ξ s * (deriv ξ s) ^ 2 + (ξ s) ^ 2 * deriv (deriv ξ) s :=
    (hΦ.congr_of_eventuallyEq hderiv_ev).deriv
  have hd_burgers : deriv (burgersProd ξ ξ) s = (deriv ξ s) ^ 2 + ξ s * deriv (deriv ξ) s := by
    rw [show burgersProd ξ ξ = ξ * deriv ξ from by ext u; rfl,
      (hξ1.self_of_nhds.hasDerivAt.mul hξ2.hasDerivAt).deriv]; ring
  have hburgers_sum : burgersProd (burgersProd ξ ξ) ξ s + burgersProd ξ (burgersProd ξ ξ) s =
      2 * ξ s * (deriv ξ s) ^ 2 + (ξ s) ^ 2 * deriv (deriv ξ) s := by
    rw [burgersProd_def, burgersProd_def, burgersProd_def, hd_burgers]; ring
  exact ⟨hd1, hd2_explicit.trans hburgers_sum.symm, hd2_explicit,
    by simp only [evalTree_node, evalTree_vee, evalTree_bullet]⟩
private lemma secondDeriv_linear_check (s t : ℝ) (ht : |t| < 1 / 2) :
    s / (1 - 2 * t) = s + t * (2 * (s / (1 - 2 * t))) := by
  have hne : 1 - 2 * t ≠ 0 := by linarith [(abs_lt.mp ht).2]
  field_simp [hne]; ring
/-- Counterexample on `ξ(s) = 2 * s` with `h(s, t) = s / (1 - 2 * t)` (`|t| < 1/2`) at `s = 1`:
`∂_t²(ξ ∘ h)|_{t=0} = 16`, whereas the intermediate printed expansion evaluates to `24 ≠ 16`. -/
theorem charSol_secondDeriv_discrepancy :
    let ξ : ℝ → ℝ := fun s ↦ 2 * s
    let h : ℝ → ℝ → ℝ := fun s t ↦ s / (1 - 2 * t)
    (∀ s t : ℝ, |t| < 1 / 2 → h s t = s + t * ξ (h s t)) ∧
    deriv (fun t ↦ deriv (fun τ ↦ ξ (h 1 τ)) t) 0 = 16 ∧
    burgersProd (burgersProd ξ ξ) ξ 1 + burgersProd ξ (burgersProd ξ ξ) 1 = 16 ∧
    ξ (h 1 0) * (deriv ξ (h 1 0)) ^ 2 +
      (ξ (h 1 0)) ^ 2 * (deriv (deriv ξ) (h 1 0) + (deriv ξ (h 1 0)) ^ 2) = 24 ∧
    deriv (fun t ↦ deriv (fun τ ↦ ξ (h 1 τ)) t) 0 ≠
      ξ (h 1 0) * (deriv ξ (h 1 0)) ^ 2 +
        (ξ (h 1 0)) ^ 2 * (deriv (deriv ξ) (h 1 0) + (deriv ξ (h 1 0)) ^ 2) := by
  intro ξ h
  have hdξ : deriv ξ = fun _ ↦ 2 := by
    ext u; exact ((hasDerivAt_id u).const_mul (2 : ℝ)).deriv.trans (by ring)
  have hddξ : deriv (deriv ξ) = fun _ ↦ 0 := by
    rw [hdξ]; ext u; exact (hasDerivAt_const u (2 : ℝ)).deriv
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / 2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  have htaylor := charSol_taylor_zero (ξ := ξ) (h := h) (s := 1) (by simp [h])
    (hnhds.mono fun t ht ↦ secondDeriv_linear_check 1 t ht)
    (Eventually.of_forall fun _ ↦ by dsimp [ξ]; fun_prop) (by rw [hdξ]; fun_prop)
    (hnhds.mono fun t ht ↦ by
      have hne : 1 - 2 * t ≠ 0 := by linarith [(abs_lt.mp ht).2]
      dsimp [h]; fun_prop (disch := exact hne))
  have hdξ1 : deriv ξ 1 = 2 := by rw [hdξ]
  have hddξ1 : deriv (deriv ξ) 1 = 0 := by rw [hddξ]
  have htrue : deriv (fun t ↦ deriv (fun τ ↦ ξ (h 1 τ)) t) 0 = 16 := by
    rw [htaylor.2.2.1, hdξ1, hddξ1]; dsimp [ξ]; norm_num
  have hprinted : ξ (h 1 0) * (deriv ξ (h 1 0)) ^ 2 +
      (ξ (h 1 0)) ^ 2 * (deriv (deriv ξ) (h 1 0) + (deriv ξ (h 1 0)) ^ 2) = 24 := by
    rw [show h 1 0 = 1 by dsimp [h]; norm_num, hdξ1, hddξ1]; dsimp [ξ]; norm_num
  exact ⟨secondDeriv_linear_check, htrue, htaylor.2.1.symm.trans htrue, hprinted,
    by rw [htrue, hprinted]; norm_num⟩
/-- Counterexample on `expBernsteinInit(s) = s / (1 + s)` with `expBernsteinChar` at `s = 1`:
`∂_t²(ξ ∘ h)|_{t=0} = 0`, whereas the intermediate expression evaluates to `-1 / 64 ≠ 0`. -/
theorem expBernstein_secondDeriv_discrepancy :
    deriv (fun t ↦ deriv (fun τ ↦ expBernsteinInit (expBernsteinChar 1 τ)) t) 0 = 0 ∧
    expBernsteinInit (expBernsteinChar 1 0) *
        (deriv expBernsteinInit (expBernsteinChar 1 0)) ^ 2 +
      (expBernsteinInit (expBernsteinChar 1 0)) ^ 2 *
        (deriv (deriv expBernsteinInit) (expBernsteinChar 1 0) +
          (deriv expBernsteinInit (expBernsteinChar 1 0)) ^ 2) = -(1 / 64 : ℝ) ∧
    deriv (fun t ↦ deriv (fun τ ↦ expBernsteinInit (expBernsteinChar 1 τ)) t) 0 ≠
      expBernsteinInit (expBernsteinChar 1 0) *
        (deriv expBernsteinInit (expBernsteinChar 1 0)) ^ 2 +
      (expBernsteinInit (expBernsteinChar 1 0)) ^ 2 *
        (deriv (deriv expBernsteinInit) (expBernsteinChar 1 0) +
          (deriv expBernsteinInit (expBernsteinChar 1 0)) ^ 2) := by
  have h0 := (expBernsteinChar_fixedPoint zero_lt_one 0).2.1
  have hd1_ev : deriv expBernsteinInit =ᶠ[𝓝 (1 : ℝ)] fun u ↦ 1 / (1 + u) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with u (hu : 0 < u)
    exact (hasDerivAt_expBernsteinInit (by linarith)).deriv
  have hd2_at1 : HasDerivAt (fun u : ℝ ↦ 1 / (1 + u) ^ 2) (-(1 / 4 : ℝ)) 1 := by
    have hpow := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_id (1 : ℝ))).pow 2
    convert (hpow.inv (by norm_num)).const_mul (1 : ℝ) using 1 <;> [simp [one_div]; norm_num]
  have hd2_val : deriv (deriv expBernsteinInit) 1 = -(1 / 4 : ℝ) :=
    (hd2_at1.congr_of_eventuallyEq hd1_ev).deriv
  have htaylor := charSol_taylor_zero h0
    (Eventually.of_forall fun t ↦ (expBernsteinChar_fixedPoint zero_lt_one t).2.2.2)
    (by filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with u (hu : 0 < u)
        exact (hasDerivAt_expBernsteinInit (by linarith)).differentiableAt)
    (hd2_at1.congr_of_eventuallyEq hd1_ev).differentiableAt
    (Eventually.of_forall fun _ ↦ differentiableAt_expBernsteinChar_time zero_lt_one)
  have hd1_val : deriv expBernsteinInit 1 = 1 / 4 := by rw [hd1_ev.self_of_nhds]; norm_num
  have hξ_val : expBernsteinInit 1 = 1 / 2 := by rw [expBernsteinInit]; norm_num
  have htrue : deriv (fun t ↦ deriv (fun τ ↦ expBernsteinInit (expBernsteinChar 1 τ)) t) 0 = 0 :=
    by rw [htaylor.2.2.1, hξ_val, hd1_val, hd2_val]; norm_num
  have hprinted : expBernsteinInit (expBernsteinChar 1 0) *
        (deriv expBernsteinInit (expBernsteinChar 1 0)) ^ 2 +
      (expBernsteinInit (expBernsteinChar 1 0)) ^ 2 *
        (deriv (deriv expBernsteinInit) (expBernsteinChar 1 0) +
          (deriv expBernsteinInit (expBernsteinChar 1 0)) ^ 2) = -(1 / 64 : ℝ) := by
    rw [h0, hξ_val, hd1_val, hd2_val]; norm_num
  exact ⟨htrue, hprinted, by rw [htrue, hprinted]; norm_num⟩

end Papers.arxiv_2307_00029

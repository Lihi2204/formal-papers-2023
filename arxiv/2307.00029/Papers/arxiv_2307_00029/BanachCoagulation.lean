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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2307_00029.TreeAlgebra

/-!
# Smoluchowski Integral Transforms, Banach Tree Series, and Bernstein Moments

Formalizes the Smoluchowski integral transform identity, the Banach-space convergent exponential
tree series and local analytic Cauchy problem, and the weak Bernstein transform and separable
moment expansion from Sections 1, 3, and 4 of Simon J. A. Malham, *"Coagulation, non-associative
algebras and binary trees"*, `arXiv:2307.00029v1`, under standard Lean axioms.

* `smoluchowskiGain`, `smoluchowskiLoss`, `smoluchowskiRHS`, `generalTransform`,
  `transformedKernel`, `generalTransform_smoluchowskiRHS`: Smoluchowski operators, general
  transform, and symmetric double-integral coagulation identity (`coagtrees.tex:118-166`).
* `evalBanachTree`, `summable_expBanachTreeSeries`, `norm_tsum_expBanachTreeSeries_le`,
  `banachGradeTerm`, `banachTreeSol`, `hasDerivAt_banachTreeSol`, `banachTreeSol_eq_add_integral`,
  `norm_banachTreeSol_sub_truncated_le`: Banach tree series, local analytic ODE/integral solution
  on `(-1, 1)`, and `O(|dt|^{N+1})` truncation bound (`coagtrees.tex:754-797`, `1210-1245`).
* `measureBernstein`, `transformedKernel_bernsteinKernel`, `bernstein_sign_counterexample`,
  `bernstein_separable_moment_expansion`, `hasDerivAt_expBernstein_banachTreeSol`: Radon-measure
  Bernstein transform (`coagtrees.tex:798-829`), sign counterexample (`coagtrees.tex:812`, `822`,
  `1327` vs. `coagtrees.tex:143`, `834`) and repaired `-1/2` moment expansion, plus non-vacuous
  `BoundedContinuousFunction (Set.Ici 0) ℝ` instantiation on `ξ(s) = s / (1 + s)`.
-/

@[expose] public section

namespace Papers.arxiv_2307_00029

open MeasureTheory Filter Topology
open scoped BinaryTree ENNReal

/-! ### Section 1: Smoluchowski coagulation equation and general integral transform -/

/-- Gain integral `(1 / 2) ∫_{y ∈ (0, x]} K(x - y, y) g(x - y) g(y) dy` of coagulation. -/
noncomputable def smoluchowskiGain (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in Set.Ioc 0 x, K (x - y) y * g (x - y) * g y
/-- Loss term `g(x) ∫_{y > 0} K(x, y) g(y) dy` of the Smoluchowski coagulation operator. -/
noncomputable def smoluchowskiLoss (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x * ∫ y in Set.Ioi 0, K x y * g y
/-- Net right-hand side `smoluchowskiGain K g x - smoluchowskiLoss K g x`. -/
noncomputable def smoluchowskiRHS (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  smoluchowskiGain K g x - smoluchowskiLoss K g x
/-- Under Lebesgue measure, `smoluchowskiGain` agrees with integration over `[0, x]`. -/
theorem smoluchowskiGain_eq_Icc (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    smoluchowskiGain K g x =
      (1 / 2 : ℝ) * ∫ y in Set.Icc 0 x, K (x - y) y * g (x - y) * g y := by
  rw [smoluchowskiGain, integral_Icc_eq_integral_Ioc]
/-- General linear integral transform `(ℋ g)(s) = ∫_{x > 0} h(s, x) g(x) dx`. -/
noncomputable def generalTransform (h : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, h s x * g x
/-- Under Lebesgue measure, `generalTransform` over `(0, ∞)` agrees with `[0, ∞)`. -/
theorem generalTransform_eq_Ici (h : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ) :
    generalTransform h g s = ∫ x in Set.Ici 0, h s x * g x := by
  rw [generalTransform, integral_Ici_eq_integral_Ioi]
/-- Kernel `h(s, x) = e^{-s x}` of the Laplace transform. -/
noncomputable def laplaceKernel (s x : ℝ) : ℝ := Real.exp (-s * x)
/-- Kernel `h(s, x) = 1 - e^{-s x}` of the Bernstein transform. -/
noncomputable def bernsteinKernel (s x : ℝ) : ℝ := 1 - Real.exp (-s * x)
/-- Symmetrized kernel modifier `H(s, y, z) = (1 / 2) (h(s, y + z) - h(s, y) - h(s, z))`. -/
noncomputable def transformedKernel (h : ℝ → ℝ → ℝ) (s y z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (h s (y + z) - h s y - h s z)

/-- Applying the general integral transform with kernel `h` to `smoluchowskiRHS K g` for a
symmetric kernel `K` yields the symmetric double integral weighted by `transformedKernel h s`. -/
theorem generalTransform_smoluchowskiRHS (h K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ)
    (hK_symm : ∀ y z : ℝ, 0 < y → 0 < z → K y z = K z y)
    (hInt_sum : IntegrableOn (fun p : ℝ × ℝ ↦ h s (p.1 + p.2) * K p.1 p.2 * g p.1 * g p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hInt_left : IntegrableOn (fun p : ℝ × ℝ ↦ h s p.1 * K p.1 p.2 * g p.1 * g p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, h s x * smoluchowskiRHS K g x = ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
        g p.1 * (transformedKernel h s p.1 p.2 * K p.1 p.2) * g p.2 := by
  let Q : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
  let fSum : ℝ × ℝ → ℝ := fun p ↦ h s (p.1 + p.2) * K p.1 p.2 * g p.1 * g p.2
  let fLeft : ℝ × ℝ → ℝ := fun p ↦ h s p.1 * K p.1 p.2 * g p.1 * g p.2
  let fRight : ℝ × ℝ → ℝ := fun p ↦ h s p.2 * K p.1 p.2 * g p.1 * g p.2
  have hQ_meas : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodComm.trans ((MeasurableEquiv.shearAddRight ℝ).trans .prodComm)
  have he_mp : MeasurePreserving e volume volume := Measure.volume_eq_prod ℝ ℝ ▸
    Measure.measurePreserving_swap.comp
      ((measurePreserving_prod_add volume volume).comp Measure.measurePreserving_swap)
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have he_pre : e ⁻¹' T = Q := by
    ext ⟨z, y⟩; change (0 < y ∧ y < y + z) ↔ (0 < z ∧ 0 < y)
    exact ⟨fun ⟨hy, hyz⟩ ↦ ⟨by linarith, hy⟩, fun ⟨hz, hy⟩ ↦ ⟨hy, by linarith⟩⟩
  let G : ℝ × ℝ → ℝ := fun q ↦ h s q.1 * K (q.1 - q.2) q.2 * g (q.1 - q.2) * g q.2
  have hGe : G ∘ e = fSum := funext fun ⟨z, y⟩ ↦ by
    change G (y + z, y) = fSum (z, y); simp [G, fSum, add_comm]
  have hG_intOn : IntegrableOn G T volume := by
    rw [← he_mp.integrableOn_comp_preimage e.measurableEmbedding, he_pre, hGe]; exact hInt_sum
  have hG_eq : ∫ q in T, G q = ∫ p in Q, fSum p := by
    rw [← he_pre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding G T]
    exact congrArg (fun fn : ℝ × ℝ → ℝ ↦ ∫ x in e ⁻¹' T, fn x) hGe
  have hG_ind : Integrable (T.indicator G) (volume.prod volume) :=
    Measure.volume_eq_prod ℝ ℝ ▸ hG_intOn.integrable_indicator hT_meas
  have hSlice : (fun x : ℝ ↦ ∫ y : ℝ, T.indicator G (x, y)) = (Set.Ioi (0 : ℝ)).indicator
      (fun x ↦ h s x * ∫ y in Set.Ioc 0 x, K (x - y) y * g (x - y) * g y) := by
    ext x; by_cases hx : 0 < x
    · have hslice_x : (fun y : ℝ ↦ T.indicator G (x, y)) =
          (Set.Ioo 0 x).indicator (fun y ↦ h s x * (K (x - y) y * g (x - y) * g y)) := by
        ext y; by_cases hy : y ∈ Set.Ioo 0 x
        · rw [Set.indicator_of_mem (⟨hy.1, hy.2⟩ : (x, y) ∈ T), Set.indicator_of_mem hy]
          dsimp [G]; ring
        · rw [Set.indicator_of_notMem (fun h : (x, y) ∈ T ↦ hy ⟨h.1, h.2⟩),
            Set.indicator_of_notMem hy]
      rw [Set.indicator_of_mem (hx : x ∈ Set.Ioi (0 : ℝ)), hslice_x,
        integral_indicator measurableSet_Ioo, integral_const_mul, integral_Ioc_eq_integral_Ioo]
    · rw [Set.indicator_of_notMem (hx : x ∉ Set.Ioi (0 : ℝ)),
        show (fun y : ℝ ↦ T.indicator G (x, y)) = 0 from funext fun y ↦
          Set.indicator_of_notMem (fun h : (x, y) ∈ T ↦ hx (lt_trans h.1 h.2)) G, integral_zero']
  have hGain_eq : (fun x ↦ h s x * smoluchowskiGain K g x) = fun x ↦
      (1 / 2 : ℝ) * (h s x * ∫ y in Set.Ioc 0 x, K (x - y) y * g (x - y) * g y) :=
    funext fun _ ↦ by dsimp [smoluchowskiGain]; ring
  have hGain_int : IntegrableOn (fun x ↦ h s x * smoluchowskiGain K g x) (Set.Ioi 0) := by
    have h0 : IntegrableOn
        (fun x ↦ h s x * ∫ y in Set.Ioc 0 x, K (x - y) y * g (x - y) * g y) (Set.Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi, ← hSlice]; exact hG_ind.integral_prod_left
    exact hGain_eq ▸ h0.const_mul (1 / 2 : ℝ)
  have hGain_val : ∫ x in Set.Ioi 0, h s x * smoluchowskiGain K g x =
      (1 / 2 : ℝ) * ∫ p in Q, fSum p := by
    rw [hGain_eq, integral_const_mul, ← integral_indicator measurableSet_Ioi, ← hSlice,
      ← integral_prod (T.indicator G) hG_ind, ← Measure.volume_eq_prod ℝ ℝ,
      integral_indicator hT_meas, hG_eq]
  have hLeft_vp : IntegrableOn fLeft Q (volume.prod volume) :=
    Measure.volume_eq_prod ℝ ℝ ▸ hInt_left
  have hLoss_fun : (fun x ↦ h s x * smoluchowskiLoss K g x) =
      fun x ↦ ∫ y in Set.Ioi 0, fLeft (x, y) := funext fun x ↦ by
    dsimp [smoluchowskiLoss, fLeft]; rw [← mul_assoc, ← integral_const_mul]; congr 1 with y; ring
  have hLoss_int : IntegrableOn (fun x ↦ h s x * smoluchowskiLoss K g x) (Set.Ioi 0) := by
    rw [IntegrableOn, hLoss_fun]
    have hp : Integrable fLeft
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]; exact hLeft_vp.integrable
    exact hp.integral_prod_left
  have hLoss_val : ∫ x in Set.Ioi 0, h s x * smoluchowskiLoss K g x = ∫ p in Q, fLeft p := by
    rw [hLoss_fun, ← setIntegral_prod _ hLeft_vp, ← Measure.volume_eq_prod ℝ ℝ]
  have hSwap_eq : Set.EqOn (fLeft ∘ Prod.swap) fRight Q := fun ⟨y, z⟩ ⟨hy, hz⟩ ↦ by
    dsimp [fLeft, fRight, Prod.swap]; rw [hK_symm z y hz hy]; ring
  have hInt_right : IntegrableOn fRight Q :=
    ((Measure.volume_eq_prod ℝ ℝ).symm ▸ hLeft_vp.swap).congr_fun hSwap_eq hQ_meas
  have hRight_eq : ∫ p in Q, fRight p = ∫ p in Q, fLeft p := by
    rw [← setIntegral_congr_fun hQ_meas hSwap_eq, Measure.volume_eq_prod ℝ ℝ]
    exact setIntegral_prod_swap (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) fLeft
  have hSub12 : IntegrableOn (fun p ↦ (1 / 2 : ℝ) * fSum p - (1 / 2 : ℝ) * fLeft p) Q :=
    (hInt_sum.const_mul (1 / 2 : ℝ)).sub (hInt_left.const_mul (1 / 2 : ℝ))
  rw [show (fun x ↦ h s x * smoluchowskiRHS K g x) =
        fun x ↦ h s x * smoluchowskiGain K g x - h s x * smoluchowskiLoss K g x by
      ext x; dsimp [smoluchowskiRHS]; ring,
    integral_sub hGain_int hLoss_int, hGain_val, hLoss_val,
    show (1 / 2 : ℝ) * (∫ p in Q, fSum p) - ∫ p in Q, fLeft p =
      (1 / 2 : ℝ) * (∫ p in Q, fSum p) - (1 / 2 : ℝ) * (∫ p in Q, fLeft p) -
        (1 / 2 : ℝ) * ∫ p in Q, fRight p by rw [hRight_eq]; ring,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hInt_sum.const_mul _) (hInt_left.const_mul _),
    ← integral_sub hSub12 (hInt_right.const_mul _)]
  refine setIntegral_congr_fun hQ_meas fun ⟨y, z⟩ _ ↦ ?_
  dsimp [fSum, fLeft, fRight, transformedKernel]; ring

/-! ### Section 2: Convergent exponential tree series and Banach quadratic Cauchy problem -/

section BanachTreeSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation `ξ(τ)` of a planar binary tree `τ` on `ξ : E` under continuous bilinear map `B`. -/
def evalBanachTree (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (τ : BinaryTree Unit) : E :=
  evalTree (fun x y ↦ B x y) ξ τ
@[simp] theorem evalBanachTree_bullet (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) :
    evalBanachTree B ξ bullet = ξ := evalTree_bullet _ ξ
@[simp] theorem evalBanachTree_node (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (τ₁ τ₂ : BinaryTree Unit) :
    evalBanachTree B ξ (.node () τ₁ τ₂) =
      B (evalBanachTree B ξ τ₁) (evalBanachTree B ξ τ₂) := evalTree_node _ ξ τ₁ τ₂
@[simp] theorem evalBanachTree_vee (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) :
    evalBanachTree B ξ vee = B ξ ξ := evalTree_vee _ ξ
private def treeSigmaGradeEquiv :
    (Σ n : ℕ, {τ : BinaryTree Unit // τ ∈ BinaryTree.treesOfNumNodesEq n}) ≃ BinaryTree Unit :=
  { toFun := fun p ↦ p.2.1
    invFun := fun τ ↦ ⟨τ.numNodes, ⟨τ, BinaryTree.mem_treesOfNumNodesEq_numNodes τ⟩⟩
    left_inv := fun ⟨_, ⟨_, hτ⟩⟩ ↦ by cases BinaryTree.mem_treesOfNumNodesEq.mp hτ; rfl
    right_inv := fun _ ↦ rfl }
private theorem hasSum_finset_subtype {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (s : Finset α) (f : α → M) : HasSum (fun x : {a : α // a ∈ s} ↦ f x.1) (∑ a ∈ s, f a) :=
  s.sum_coe_sort f ▸ hasSum_fintype (fun x : {a : α // a ∈ s} ↦ f x.1)
private theorem sum_weightChar_real_treesOfNumNodesEq (n : ℕ) :
    (∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ)) = (n.factorial : ℝ) := by
  exact_mod_cast sum_weightChar_treesOfNumNodesEq n
private theorem hasSum_weightChar_div_factorial_geometric {c Λ : ℝ} (hc : 0 ≤ c) (hΛ₀ : 0 ≤ Λ)
    (hΛ₁ : Λ < 1) : HasSum (fun τ : BinaryTree Unit ↦
      ((weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ)) * (c * Λ ^ τ.numNodes))
      (c / (1 - Λ)) := by
  let g : BinaryTree Unit → ℝ := fun τ ↦
    ((weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ)) * (c * Λ ^ τ.numNodes)
  rw [← treeSigmaGradeEquiv.hasSum_iff]
  have hfiber : ∀ n : ℕ,
      HasSum (fun x : {τ // τ ∈ BinaryTree.treesOfNumNodesEq n} ↦ g x.1) (c * Λ ^ n) := fun n ↦ by
    have hsum_eq : ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, g τ = c * Λ ^ n := by
      rw [show ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, g τ = ∑ τ ∈ BinaryTree.treesOfNumNodesEq n,
          (weightChar τ : ℝ) * ((n.factorial : ℝ)⁻¹ * (c * Λ ^ n)) from
        Finset.sum_congr rfl fun τ hτ ↦ by
          dsimp only [g]; rw [BinaryTree.mem_treesOfNumNodesEq.mp hτ, div_eq_mul_inv, mul_assoc],
        ← Finset.sum_mul, sum_weightChar_real_treesOfNumNodesEq, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    exact hsum_eq ▸ hasSum_finset_subtype (BinaryTree.treesOfNumNodesEq n) g
  have hbase : HasSum (fun n : ℕ ↦ c * Λ ^ n) (c / (1 - Λ)) :=
    div_eq_mul_inv c (1 - Λ) ▸ (hasSum_geometric_of_lt_one hΛ₀ hΛ₁).mul_left c
  refine HasSum.sigma_of_hasSum hbase hfiber ((summable_sigma_of_nonneg fun ⟨_, ⟨_, _⟩⟩ ↦ by
    dsimp only [Function.comp_apply, treeSigmaGradeEquiv, g]; positivity).mpr
    ⟨fun n ↦ (hfiber n).summable, hbase.summable.congr fun n ↦ (hfiber n).tsum_eq.symm⟩)
/-- Unconditional norm convergence of the Banach tree series for `‖f̂_τ • ξ(τ)‖ ≤ c * Λ^{|τ|}`. -/
theorem summable_expBanachTreeSeries [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (ξ : E)
    (fHat : BinaryTree Unit → ℝ) {c Λ : ℝ} (hc : 0 ≤ c) (hΛ₀ : 0 ≤ Λ) (hΛ₁ : Λ < 1)
    (hbound : ∀ τ : BinaryTree Unit, ‖fHat τ • evalBanachTree B ξ τ‖ ≤ c * Λ ^ τ.numNodes) :
    Summable (fun τ : BinaryTree Unit ↦
      ((weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ)) • (fHat τ • evalBanachTree B ξ τ)) := by
  refine Summable.of_norm_bounded
    (hasSum_weightChar_div_factorial_geometric hc hΛ₀ hΛ₁).summable fun τ ↦ ?_
  have hw : 0 ≤ (weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hbound τ) hw
/-- Norm estimate `‖∑_τ (ω(τ) / |τ|!) f̂_τ ξ(τ)‖ ≤ c / (1 - Λ)` for convergent tree series. -/
theorem norm_tsum_expBanachTreeSeries_le (B : E →L[ℝ] E →L[ℝ] E) (ξ : E)
    (fHat : BinaryTree Unit → ℝ) {c Λ : ℝ} (hc : 0 ≤ c) (hΛ₀ : 0 ≤ Λ) (hΛ₁ : Λ < 1)
    (hbound : ∀ τ : BinaryTree Unit, ‖fHat τ • evalBanachTree B ξ τ‖ ≤ c * Λ ^ τ.numNodes) :
    ‖∑' τ : BinaryTree Unit, ((weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ)) •
        (fHat τ • evalBanachTree B ξ τ)‖ ≤ c / (1 - Λ) := by
  refine tsum_of_norm_bounded (hasSum_weightChar_div_factorial_geometric hc hΛ₀ hΛ₁) fun τ ↦ ?_
  have hw : 0 ≤ (weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hbound τ) hw
/-- Normalized grade-`n` coefficient `(1 / n!) ∑_{|τ| = n} ω(τ) • ξ(τ)`. -/
noncomputable def banachGradeTerm (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (n : ℕ) : E :=
  ((n.factorial : ℝ)⁻¹) •
    ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) • evalBanachTree B ξ τ
@[simp] theorem banachGradeTerm_zero (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) :
    banachGradeTerm B ξ 0 = ξ := by
  rw [banachGradeTerm, BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, weightChar_nil, Nat.cast_one, one_smul,
    evalBanachTree, evalTree_nil]
/-- Uniform tree bound `‖ξ(τ)‖ ≤ c` implies `‖banachGradeTerm B ξ n‖ ≤ c` for every grade `n`. -/
theorem norm_banachGradeTerm_le (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) {c : ℝ}
    (hbound : ∀ τ : BinaryTree Unit, ‖evalBanachTree B ξ τ‖ ≤ c) (n : ℕ) :
    ‖banachGradeTerm B ξ n‖ ≤ c := by
  rw [banachGradeTerm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n.factorial))]
  calc (n.factorial : ℝ)⁻¹ *
        ‖∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) • evalBanachTree B ξ τ‖
      ≤ (n.factorial : ℝ)⁻¹ * ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, (weightChar τ : ℝ) * c := by
        gcongr; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg (weightChar τ))]
        exact mul_le_mul_of_nonneg_left (hbound τ) (Nat.cast_nonneg _)
    _ = c := by rw [← Finset.sum_mul, sum_weightChar_real_treesOfNumNodesEq, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
/-- Recursive root-grafting convolution `(n + 1) • a_{n+1} = ∑_{i + j = n} B(a_i, a_j)`. -/
theorem banachGradeTerm_succ_recursion (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (n : ℕ) :
    ((n + 1 : ℝ)) • banachGradeTerm B ξ (n + 1) =
      ∑ ij ∈ Finset.antidiagonal n,
        B (banachGradeTerm B ξ ij.1) (banachGradeTerm B ξ ij.2) := by
  rw [banachGradeTerm, smul_smul,
    show ((n + 1 : ℝ)) * ((n + 1).factorial : ℝ)⁻¹ = (n.factorial : ℝ)⁻¹ by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul],
    sum_treesOfNumNodesEq_succ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
  have hij_eq : i + j = n := Finset.mem_antidiagonal.mp hij
  have hchoose_inv :
      (n.factorial : ℝ)⁻¹ * (n.choose i : ℝ) = (i.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹ := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hij_eq)
    rw [show n - i = j by omega] at hnat
    have hreal : (n.choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = (n.factorial : ℝ) :=
      by exact_mod_cast hnat
    have h0 : (i.factorial : ℝ) ≠ 0 ∧ (j.factorial : ℝ) ≠ 0 ∧ (n.factorial : ℝ) ≠ 0 :=
      ⟨by positivity, by positivity, by positivity⟩
    field_simp [h0.1, h0.2.1, h0.2.2]; linarith
  rw [banachGradeTerm, banachGradeTerm, map_smul, map_smul, smul_apply, map_sum B, sum_apply,
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₁ hτ₁ ↦ ?_
  rw [map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ hτ₂ ↦ ?_
  have hw : (weightChar (τ₁ △ τ₂) : ℝ) =
      (n.choose i : ℝ) * (weightChar τ₁ : ℝ) * (weightChar τ₂ : ℝ) := by
    rw [show τ₁ △ τ₂ = .node () τ₁ τ₂ from rfl, weightChar_node,
      BinaryTree.mem_treesOfNumNodesEq.mp hτ₁, BinaryTree.mem_treesOfNumNodesEq.mp hτ₂, hij_eq]
    push_cast; ring
  rw [show τ₁ △ τ₂ = .node () τ₁ τ₂ from rfl, evalBanachTree_node, hw, map_smul, map_smul,
    smul_apply]
  simp only [smul_smul]; congr 1
  linear_combination (weightChar τ₁ : ℝ) * (weightChar τ₂ : ℝ) * hchoose_inv
/-- Exponential binary tree series solution `𝔤(t) = ∑_τ (t^{|τ|} / |τ|!) ω(τ) ξ(τ)`. -/
noncomputable def banachTreeSol (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (t : ℝ) : E :=
  ∑' τ : BinaryTree Unit,
    (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) * (weightChar τ : ℝ)) • evalBanachTree B ξ τ
/-- Grade-`N` truncated tree series `𝔤̄_N(t) = ∑_{|τ| ≤ N} (t^{|τ|} / |τ|!) ω(τ) ξ(τ)`. -/
noncomputable def banachTruncatedSol (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (N : ℕ) (t : ℝ) : E :=
  ∑ τ ∈ (Finset.range (N + 1)).biUnion BinaryTree.treesOfNumNodesEq,
    (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) * (weightChar τ : ℝ)) • evalBanachTree B ξ τ
private theorem banachTruncatedSol_eq_sum_grade (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) (N : ℕ) (t : ℝ) :
    banachTruncatedSol B ξ N t =
      ∑ n ∈ Finset.range (N + 1), t ^ n • banachGradeTerm B ξ n := by
  rw [banachTruncatedSol, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [banachGradeTerm, smul_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun τ hτ ↦ by
      rw [BinaryTree.mem_treesOfNumNodesEq.mp hτ, smul_smul, div_eq_mul_inv]
  · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun τ hτi hτj ↦
      hij ((BinaryTree.mem_treesOfNumNodesEq.mp hτi).symm.trans
        (BinaryTree.mem_treesOfNumNodesEq.mp hτj))
@[simp] theorem banachTreeSol_zero (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) :
    banachTreeSol B ξ 0 = ξ := by
  rw [banachTreeSol, tsum_eq_single bullet]
  · rw [numNodes_bullet, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, weightChar_bullet,
      Nat.cast_one, mul_one, one_smul, evalBanachTree_bullet]
  · intro τ hτ; cases τ with
    | nil => exact absurd bullet_def.symm hτ
    | node _ _ _ => simp
/-- Power series `banachTreeSol B ξ t = ∑_{n ≥ 0} t^n • banachGradeTerm B ξ n` (`|t| < 1`). -/
theorem hasSum_banachTreeSol_and_eq_powerSeries [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (ξ : E)
    {c t : ℝ} (hc : 0 ≤ c) (hbound : ∀ τ : BinaryTree Unit, ‖evalBanachTree B ξ τ‖ ≤ c)
    (ht : |t| < 1) :
    Summable (fun τ : BinaryTree Unit ↦ (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) *
      (weightChar τ : ℝ)) • evalBanachTree B ξ τ) ∧
    HasSum (fun n : ℕ ↦ t ^ n • banachGradeTerm B ξ n) (banachTreeSol B ξ t) ∧
    banachTreeSol B ξ t = ∑' n : ℕ, t ^ n • banachGradeTerm B ξ n := by
  let term : BinaryTree Unit → E := fun τ ↦
    (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) * (weightChar τ : ℝ)) • evalBanachTree B ξ τ
  have hsumm : Summable term := by
    rw [show term = fun τ ↦ ((weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ)) •
        (t ^ τ.numNodes • evalBanachTree B ξ τ) by
      ext τ; dsimp only [term]; rw [smul_smul]; ring_nf]
    refine summable_expBanachTreeSeries B ξ (fun τ ↦ t ^ τ.numNodes) hc (abs_nonneg t) ht
      fun τ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound τ) (pow_nonneg (abs_nonneg t) _)
  have hfiber : ∀ n : ℕ, HasSum (fun x : {τ // τ ∈ BinaryTree.treesOfNumNodesEq n} ↦
      (term ∘ treeSigmaGradeEquiv) ⟨n, x⟩) (t ^ n • banachGradeTerm B ξ n) := fun n ↦ by
    have hsum : ∑ τ ∈ BinaryTree.treesOfNumNodesEq n, term τ = t ^ n • banachGradeTerm B ξ n := by
      rw [banachGradeTerm, smul_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun τ hτ ↦ by
        dsimp only [term]; rw [BinaryTree.mem_treesOfNumNodesEq.mp hτ, smul_smul, div_eq_mul_inv]
    exact hsum ▸ hasSum_finset_subtype (BinaryTree.treesOfNumNodesEq n) term
  have hpow := (treeSigmaGradeEquiv.hasSum_iff.mpr hsumm.hasSum).sigma hfiber
  exact ⟨hsumm, hpow, hpow.tsum_eq.symm⟩
private theorem bilinear_tsum_eq_tsum_antidiagonal [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E)
    (a b : ℕ → E) (ha : Summable fun i ↦ ‖a i‖) (hb : Summable fun j ↦ ‖b j‖) :
    B (∑' i : ℕ, a i) (∑' j : ℕ, b j) =
      ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, B (a ij.1) (b ij.2) := by
  have haE := Summable.of_norm ha; have hbE := Summable.of_norm hb
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ (‖B‖ * ‖a p.1‖) * ‖b p.2‖) :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨fun i ↦ hb.mul_left (‖B‖ * ‖a i‖), by
      simp_rw [tsum_mul_left]; exact (ha.mul_left ‖B‖).mul_right (∑' j : ℕ, ‖b j‖)⟩
  have hprod : Summable (fun p : ℕ × ℕ ↦ B (a p.1) (b p.2)) :=
    Summable.of_norm_bounded hprod_norm fun p ↦ by
      simpa only [mul_assoc] using B.le_opNorm₂ (a p.1) (b p.2)
  have hstep1 : B (∑' i : ℕ, a i) (∑' j : ℕ, b j) = ∑' p : ℕ × ℕ, B (a p.1) (b p.2) :=
    ((B.flip (∑' j : ℕ, b j)).map_tsum haE).trans
      ((tsum_congr fun i ↦ (B (a i)).map_tsum hbE).trans
        (hprod.tsum_prod' fun i ↦ (B (a i)).summable hbE).symm)
  let eAnti : (Σ n : ℕ, {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun ij ↦ ⟨ij.1 + ij.2, ⟨ij, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hij⟩⟩ ↦ by cases Finset.mem_antidiagonal.mp hij; rfl
      right_inv := fun _ ↦ rfl }
  rw [hstep1, ← ((eAnti.hasSum_iff.mpr hprod.hasSum).sigma fun n ↦
    hasSum_finset_subtype (Finset.antidiagonal n) (fun ij ↦ B (a ij.1) (b ij.2))).tsum_eq]
/-- Local analytic solution theorem: when `‖ξ(τ)‖ ≤ c`, `banachTreeSol B ξ` satisfies
`∂_t 𝔤(t) = B(𝔤(t), 𝔤(t))` for every `t ∈ (-1, 1)`. -/
theorem hasDerivAt_banachTreeSol [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) {c : ℝ}
    (hc : 0 ≤ c) (hbound : ∀ τ : BinaryTree Unit, ‖evalBanachTree B ξ τ‖ ≤ c)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (banachTreeSol B ξ) (B (banachTreeSol B ξ t) (banachTreeSol B ξ t)) t := by
  have ht_abs : |t| < 1 := abs_lt.mpr ht; let r : ℝ := (|t| + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have ht_in_r : t ∈ Set.Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith [abs_nonneg t])
  let g : ℕ → ℝ → E := fun m s ↦ s ^ (m + 1) • banachGradeTerm B ξ (m + 1)
  let g' : ℕ → ℝ → E := fun m s ↦ (((m + 1 : ℕ) : ℝ) * s ^ m) • banachGradeTerm B ξ (m + 1)
  let u : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * r ^ m * c
  have hu_summ : Summable u := by
    have h1 : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
    exact ((h1.add (summable_geometric_of_lt_one hr_pos.le hr_lt)).mul_right c).congr fun m ↦ by
      dsimp [u]; push_cast; ring
  have hg_deriv : ∀ m : ℕ, ∀ s ∈ Set.Ioo (-r) r, HasDerivAt (g m) (g' m s) s := fun m s _ ↦
    (hasDerivAt_pow (m + 1) s).smul_const (banachGradeTerm B ξ (m + 1))
  have hg'_bound : ∀ m : ℕ, ∀ s ∈ Set.Ioo (-r) r, ‖g' m s‖ ≤ u m := fun m s hs ↦ by
    dsimp only [g', u]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m + 1)), abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) (abs_lt.mpr hs).le m) (Nat.cast_nonneg _))
      (norm_banachGradeTerm_le B ξ hbound (m + 1)) (norm_nonneg _) (by positivity)
  have hg0 : Summable (fun m : ℕ ↦ g m 0) := summable_zero.congr fun m ↦ by simp [g]
  have htsum_deriv := (hasDerivAt_const t ξ).add (hasDerivAt_tsum_of_isPreconnected hu_summ
    isOpen_Ioo isPreconnected_Ioo hg_deriv hg'_bound ⟨by linarith, hr_pos⟩ hg0 ht_in_r)
  have hcongr : (fun s : ℝ ↦ ξ + ∑' m : ℕ, g m s) =ᶠ[𝓝 t] banachTreeSol B ξ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have h := hasSum_banachTreeSol_and_eq_powerSeries B ξ hc hbound (abs_lt.mpr hs)
    rw [h.2.2, h.2.1.summable.tsum_eq_zero_add, pow_zero, one_smul, banachGradeTerm_zero]
  have hshift : (fun m : ℕ ↦ g' m t) = fun m : ℕ ↦ ∑ ij ∈ Finset.antidiagonal m,
      B (t ^ ij.1 • banachGradeTerm B ξ ij.1) (t ^ ij.2 • banachGradeTerm B ξ ij.2) := by
    ext m; dsimp only [g']
    rw [show (((m + 1 : ℕ) : ℝ) * t ^ m) • banachGradeTerm B ξ (m + 1) =
        t ^ m • (((m + 1 : ℝ)) • banachGradeTerm B ξ (m + 1)) by
      rw [Nat.cast_add, Nat.cast_one, mul_comm, ← smul_smul],
      banachGradeTerm_succ_recursion, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
    rw [map_smul, map_smul, smul_apply, smul_smul, ← pow_add, add_comm j i,
      Finset.mem_antidiagonal.mp hij]
  have ha_norm : Summable (fun i : ℕ ↦ ‖t ^ i • banachGradeTerm B ξ i‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((summable_geometric_of_lt_one (abs_nonneg t) ht_abs).mul_right c)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (norm_banachGradeTerm_le B ξ hbound i)
      (pow_nonneg (abs_nonneg t) i)
  have hval : (0 : E) + ∑' m : ℕ, g' m t = B (banachTreeSol B ξ t) (banachTreeSol B ξ t) := by
    rw [zero_add, hshift, ← bilinear_tsum_eq_tsum_antidiagonal B _ _ ha_norm ha_norm,
      ← (hasSum_banachTreeSol_and_eq_powerSeries B ξ hc hbound ht_abs).2.2]
  exact hval ▸ htsum_deriv.congr_of_eventuallyEq hcongr.symm
/-- Integral equation form: for `t ∈ (-1, 1)`, `𝔤(t) = ξ + ∫_{0}^{t} B(𝔤(s), 𝔤(s)) ds`. -/
theorem banachTreeSol_eq_add_integral [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (ξ : E) {c : ℝ}
    (hc : 0 ≤ c) (hbound : ∀ τ : BinaryTree Unit, ‖evalBanachTree B ξ τ‖ ≤ c)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    banachTreeSol B ξ t =
      ξ + ∫ s in (0 : ℝ)..t, B (banachTreeSol B ξ s) (banachTreeSol B ξ s) := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦ by
    rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (banachTreeSol B ξ) (B (banachTreeSol B ξ s) (banachTreeSol B ξ s)) s :=
    fun s hs ↦ hasDerivAt_banachTreeSol B ξ hc hbound (hsub hs)
  have hcont_sol : ContinuousOn (banachTreeSol B ξ) (Set.uIcc (0 : ℝ) t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hcont_rhs := B.isBoundedBilinearMap.continuous.comp_continuousOn
    (hcont_sol.prodMk hcont_sol)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable,
    banachTreeSol_zero, add_sub_cancel]
/-- Local `O(|dt|^{N+1})` truncation error bound for `banachTruncatedSol` on `|dt| < 1`. -/
theorem norm_banachTreeSol_sub_truncated_le [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (ξ : E)
    {c dt : ℝ} (hc : 0 ≤ c) (hbound : ∀ τ : BinaryTree Unit, ‖evalBanachTree B ξ τ‖ ≤ c)
    (N : ℕ) (hdt : |dt| < 1) :
    ‖banachTreeSol B ξ dt - banachTruncatedSol B ξ N dt‖ ≤
      c * |dt| ^ (N + 1) / (1 - |dt|) := by
  obtain ⟨_, hpow, htsum⟩ := hasSum_banachTreeSol_and_eq_powerSeries B ξ hc hbound hdt
  rw [htsum, banachTruncatedSol_eq_sum_grade, ← hpow.summable.sum_add_tsum_nat_add (N + 1),
    add_sub_cancel_left]
  refine tsum_of_norm_bounded (div_eq_mul_inv (c * |dt| ^ (N + 1)) (1 - |dt|) ▸
    (hasSum_geometric_of_lt_one (abs_nonneg dt) hdt).mul_left (c * |dt| ^ (N + 1))) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow, add_comm k (N + 1), pow_add]
  exact (mul_le_mul_of_nonneg_left (norm_banachGradeTerm_le B ξ hbound (N + 1 + k))
    (by positivity)).trans_eq (by ring)

end BanachTreeSeries

/-! ### Section 3: Weak Bernstein transform, sign repair, moment expansion, and non-vacuity -/

/-- Bernstein transform `∫_{x > 0} (1 - e^{-s x}) dν(x)` of a measure `ν` on `(0, ∞)`. -/
noncomputable def measureBernstein (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, (1 - Real.exp (-s * x)) ∂ν
/-- Exact factorization `H(s, y, z) = -(1 / 2) (1 - e^{-s y}) (1 - e^{-s z})` for Bernstein. -/
theorem transformedKernel_bernsteinKernel (s y z : ℝ) :
    transformedKernel bernsteinKernel s y z =
      -(1 / 2 : ℝ) * (1 - Real.exp (-s * y)) * (1 - Real.exp (-s * z)) := by
  dsimp [transformedKernel, bernsteinKernel]
  rw [show -s * (y + z) = -s * y + -s * z by ring, Real.exp_add]; ring
/-- Unsigned kernel `(1 / 2) (1 - e^{-s y}) (1 - e^{-s z})` omitting the minus sign. -/
noncomputable def unsignedBernsteinKernel (s y z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.exp (-s * y)) * (1 - Real.exp (-s * z))
/-- Concrete positive Radon measure `e^{-x} dx` supported on `(0, ∞)`. -/
noncomputable def expMeasure : Measure ℝ :=
  volume.withDensity (fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0)
/-- Evaluation `(ℋ g)(s) = s / (1 + s)` of the Bernstein transform on `e^{-x}` for `0 ≤ s`. -/
theorem generalTransform_bernstein_exp {s : ℝ} (hs : 0 ≤ s) :
    generalTransform bernsteinKernel (fun x ↦ Real.exp (-x)) s = s / (1 + s) := by
  have ha : -(s + 1) < 0 := by linarith
  have h1s : 1 + s ≠ 0 := by linarith
  have hs1 : -(s + 1) ≠ 0 := by linarith
  rw [generalTransform, show (fun x : ℝ ↦ bernsteinKernel s x * Real.exp (-x)) =
      fun x : ℝ ↦ Real.exp (-x) - Real.exp (-(s + 1) * x) by
    ext x; dsimp [bernsteinKernel]
    rw [sub_mul, one_mul, ← Real.exp_add, show -s * x + -x = -(s + 1) * x by ring],
    integral_sub (integrableOn_exp_neg_Ioi 0) (integrableOn_exp_mul_Ioi ha 0),
    integral_exp_neg_Ioi_zero, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero,
    show -(1 : ℝ) / -(s + 1) = 1 / (1 + s) by field_simp [h1s, hs1]; ring]
  field_simp [h1s]; ring
/-- The Radon-measure Bernstein transform of `expMeasure` equals `s / (1 + s)` for `0 ≤ s`. -/
theorem measureBernstein_expMeasure {s : ℝ} (hs : 0 ≤ s) :
    measureBernstein expMeasure s = s / (1 + s) := by
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0
  have hρ_meas : Measurable ρ := Measurable.ite measurableSet_Ioi
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal measurable_const
  have hρ_top : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), ρ x < ∞ :=
    ae_of_all _ fun x ↦ by dsimp only [ρ]; split_ifs <;> simp
  rw [measureBernstein, expMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_meas hρ_top _ measurableSet_Ioi,
    ← generalTransform_bernstein_exp hs, generalTransform]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx; dsimp only [ρ]
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx0 hnot,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, bernsteinKernel, mul_comm]
/-- Counterexample witnessing the sign discrepancy on `expMeasure` (`g(x) = e^{-x}`, `K = 1`,
`s = 1`): the true double integral is `-1 / 8`, whereas the unsigned kernel gives `+1 / 8`. -/
theorem bernstein_sign_counterexample :
    measureBernstein expMeasure 1 = 1 / 2 ∧
    generalTransform bernsteinKernel (fun x ↦ Real.exp (-x)) 1 = 1 / 2 ∧
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, Real.exp (-p.1) *
      (transformedKernel bernsteinKernel 1 p.1 p.2 * 1) * Real.exp (-p.2)) = -(1 / 8 : ℝ) ∧
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, Real.exp (-p.1) *
      (unsignedBernsteinKernel 1 p.1 p.2 * 1) * Real.exp (-p.2)) = (1 / 8 : ℝ) ∧
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, Real.exp (-p.1) *
      (transformedKernel bernsteinKernel 1 p.1 p.2 * 1) * Real.exp (-p.2)) ≠
    (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, Real.exp (-p.1) *
      (unsignedBernsteinKernel 1 p.1 p.2 * 1) * Real.exp (-p.2)) := by
  have hmb : measureBernstein expMeasure 1 = 1 / 2 := by
    rw [measureBernstein_expMeasure zero_le_one]; norm_num
  have hgt : generalTransform bernsteinKernel (fun x ↦ Real.exp (-x)) 1 = 1 / 2 := by
    rw [generalTransform_bernstein_exp zero_le_one]; norm_num
  let J (H : ℝ → ℝ → ℝ → ℝ) : ℝ := ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
    Real.exp (-p.1) * (H 1 p.1 p.2 * 1) * Real.exp (-p.2)
  have hI : ∀ H c, (∀ y z, H 1 y z = c * (1 - Real.exp (-1 * y)) * (1 - Real.exp (-1 * z))) →
      J H = c * (1 / 4 : ℝ) := fun H c hH ↦ by
    rw [show J H = ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
        c * (((1 - Real.exp (-1 * p.1)) * Real.exp (-p.1)) *
          ((1 - Real.exp (-1 * p.2)) * Real.exp (-p.2))) by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun ⟨y, z⟩ _ ↦ ?_
      rw [hH]; ring,
      integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod_mul (fun y ↦ (1 - Real.exp (-1 * y)) * Real.exp (-y))
        (fun z ↦ (1 - Real.exp (-1 * z)) * Real.exp (-z)) (Set.Ioi 0) (Set.Ioi 0),
      show (∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-1 * y)) * Real.exp (-y)) = 1 / 2 from hgt]
    ring
  have htrue : J (transformedKernel bernsteinKernel) = -(1 / 8 : ℝ) := by
    rw [hI _ (-(1 / 2)) (transformedKernel_bernsteinKernel 1)]; norm_num
  have hunsigned : J unsignedBernsteinKernel = (1 / 8 : ℝ) := by
    rw [hI _ (1 / 2) (fun _ _ ↦ rfl)]; norm_num
  exact ⟨hmb, hgt, htrue, hunsigned, by change J _ ≠ J _; rw [htrue, hunsigned]; norm_num⟩
/-- Modified `k`-th cluster moment `M_k` (`0` at `k = 0`, `∫_{x > 0} x^k g(x) dx` for `k ≥ 1`). -/
noncomputable def modifiedMoment (g : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ∫ x in Set.Ioi 0, x ^ (k + 1) * g x
@[simp] theorem modifiedMoment_zero (g : ℝ → ℝ) : modifiedMoment g 0 = 0 := rfl
@[simp] theorem modifiedMoment_succ (g : ℝ → ℝ) (k : ℕ) :
    modifiedMoment g (k + 1) = ∫ x in Set.Ioi 0, x ^ (k + 1) * g x := rfl
private theorem integrableOn_bdd_mul_moment {g ψ : ℝ → ℝ} {k : ℕ}
    (hg : IntegrableOn (fun y : ℝ ↦ y ^ k * g y) (Set.Ioi 0)) (hψ_cont : Continuous ψ)
    (hψ_le : ∀ y : ℝ, 0 < y → |ψ y| ≤ 1) :
    IntegrableOn (fun y : ℝ ↦ ψ y * (y ^ k * g y)) (Set.Ioi 0) := by
  refine hg.norm.mono' (hψ_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hψ_le y hy)
private noncomputable def signedLaplaceMoment (g : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ y in Set.Ioi 0, ((-1 : ℝ) ^ k * Real.exp (-t * y)) * (y ^ k * g y)
private theorem hasDerivAt_signedLaplaceMoment {g : ℝ → ℝ} (k : ℕ)
    (hgk : IntegrableOn (fun y : ℝ ↦ y ^ k * g y) (Set.Ioi 0))
    (hgk1 : IntegrableOn (fun y : ℝ ↦ y ^ (k + 1) * g y) (Set.Ioi 0)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (signedLaplaceMoment g k) (signedLaplaceMoment g (k + 1) s) s := by
  have hmeas : ∀ j : ℕ, IntegrableOn (fun y : ℝ ↦ y ^ j * g y) (Set.Ioi 0) → ∀ t : ℝ,
      AEStronglyMeasurable (fun y : ℝ ↦ ((-1 : ℝ) ^ j * Real.exp (-t * y)) * (y ^ j * g y))
        (volume.restrict (Set.Ioi (0 : ℝ))) := fun j hj t ↦
    (by fun_prop : Continuous fun y : ℝ ↦ (-1 : ℝ) ^ j * Real.exp (-t * y))
      |>.aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hexp_bdd (j : ℕ) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
      ‖((-1 : ℝ) ^ j * Real.exp (-t * y)) * (y ^ j * g y)‖ ≤ ‖y ^ j * g y‖ := by
    rw [norm_mul, norm_mul, Real.norm_eq_abs ((-1 : ℝ) ^ j), abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioi (0 : ℝ))
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun t y ↦ ((-1 : ℝ) ^ k * Real.exp (-t * y)) * (y ^ k * g y))
    (F' := fun t y ↦ ((-1 : ℝ) ^ (k + 1) * Real.exp (-t * y)) * (y ^ (k + 1) * g y))
    (bound := fun y ↦ ‖y ^ (k + 1) * g y‖) (isOpen_Ioi.mem_nhds hs)
    (Eventually.of_forall (hmeas k hgk))
    (hgk.integrable.norm.mono' (hmeas k hgk s)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hexp_bdd k hs hy))
    (hmeas (k + 1) hgk1 s)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy t ht
        exact hexp_bdd (k + 1) ht hy) hgk1.integrable.norm
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ t _
        have h1 : HasDerivAt (fun r : ℝ ↦ -r * y) (-y) t := by
          simpa using (hasDerivAt_id t).neg.mul_const y
        convert ((h1.exp).const_mul ((-1 : ℝ) ^ k)).mul_const (y ^ k * g y) using 1
        rw [pow_succ (-1 : ℝ), pow_succ y]; ring)).2
private theorem iteratedDeriv_succ_bernstein_eq_neg_signed {g : ℝ → ℝ} (m : ℕ)
    (hg_int : ∀ j ≤ m + 1, IntegrableOn (fun y : ℝ ↦ y ^ j * g y) (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) : iteratedDeriv (m + 1) (generalTransform bernsteinKernel g) s =
      -signedLaplaceMoment g (m + 1) s := by
  induction m generalizing s with
  | zero =>
    have hg0 : IntegrableOn g (Set.Ioi 0) := by simpa using hg_int 0 (Nat.zero_le _)
    have hev : generalTransform bernsteinKernel g =ᶠ[𝓝 s]
        fun r ↦ (∫ y in Set.Ioi 0, g y) - signedLaplaceMoment g 0 r := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r (hr : 0 < r)
      have hexp_int := integrableOn_bdd_mul_moment (hg_int 0 (Nat.zero_le _))
        (by fun_prop : Continuous fun y : ℝ ↦ (-1 : ℝ) ^ 0 * Real.exp (-r * y)) fun y hy ↦ by
          rw [pow_zero, one_mul, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      rw [generalTransform, signedLaplaceMoment, ← integral_sub hg0 hexp_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [bernsteinKernel]; ring
    rw [iteratedDeriv_one, hev.deriv_eq]
    have hd := (hasDerivAt_const s (∫ y in Set.Ioi 0, g y)).sub
      (hasDerivAt_signedLaplaceMoment 0 (hg_int 0 (Nat.zero_le _))
        (hg_int 1 (Nat.succ_le_succ (Nat.zero_le _))) hs)
    rw [zero_sub] at hd; exact hd.deriv
  | succ n ih =>
    have hev : iteratedDeriv (n + 1) (generalTransform bernsteinKernel g) =ᶠ[𝓝 s]
        fun r ↦ -signedLaplaceMoment g (n + 1) r := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
      exact ih (fun j hj ↦ hg_int j (by omega)) hr
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_signedLaplaceMoment (n + 1)
      (hg_int (n + 1) (by omega)) (hg_int (n + 2) (by omega)) hs).neg.deriv
/-- Identity `(-1)^k ∂_s^k (ℋ g)(s) + M_k = ∫_{y > 0} y^k (1 - e^{-s y}) g(y) dy` at `s > 0`. -/
theorem bernstein_iteratedDeriv_add_modifiedMoment {g : ℝ → ℝ} (k : ℕ)
    (hg_int : ∀ j ≤ k, IntegrableOn (fun y : ℝ ↦ y ^ j * g y) (Set.Ioi 0)) {s : ℝ} (hs : 0 < s) :
    (-1 : ℝ) ^ k * iteratedDeriv k (generalTransform bernsteinKernel g) s + modifiedMoment g k =
      ∫ y in Set.Ioi 0, y ^ k * (1 - Real.exp (-s * y)) * g y := by
  cases k with
  | zero =>
    rw [pow_zero, one_mul, iteratedDeriv_zero, modifiedMoment_zero, add_zero, generalTransform]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [bernsteinKernel]; ring
  | succ m =>
    rw [iteratedDeriv_succ_bernstein_eq_neg_signed m hg_int hs, modifiedMoment_succ,
      signedLaplaceMoment, mul_neg, ← integral_const_mul, ← integral_neg]
    have h1 : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    have hint1 : IntegrableOn (fun y : ℝ ↦ -((-1 : ℝ) ^ (m + 1) * (((-1 : ℝ) ^ (m + 1) *
        Real.exp (-s * y)) * (y ^ (m + 1) * g y)))) (Set.Ioi 0) :=
      (integrableOn_bdd_mul_moment (hg_int (m + 1) le_rfl)
        (by fun_prop : Continuous fun y : ℝ ↦ -Real.exp (-s * y)) fun y hy ↦ by
          rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith))
        |>.congr_fun (fun y _ ↦ by
          dsimp only; linear_combination Real.exp (-s * y) * y ^ (m + 1) * g y * h1)
        measurableSet_Ioi
    rw [← integral_add hint1 (hg_int (m + 1) le_rfl)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    linear_combination -Real.exp (-s * y) * y ^ (m + 1) * g y * h1
/-- Repaired separable polynomial moment expansion for the Bernstein coagulation product at
`s > 0`: when `K(y, z) = ∑_{k, l < M} c_{k l} y^k z^l`, the weak Bernstein product equals `-1 / 2`
times the bilinear sum in `(-1)^k ∂_s^k 𝔤(s) + M_k`. -/
theorem bernstein_separable_moment_expansion (c : ℕ → ℕ → ℝ) (M : ℕ) (K : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (hK : ∀ y z : ℝ, K y z =
      ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M, c k l * y ^ k * z ^ l)
    (hg_int : ∀ k < M, IntegrableOn (fun y : ℝ ↦ y ^ k * g y) (Set.Ioi 0)) :
    ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
        g p.1 * (transformedKernel bernsteinKernel s p.1 p.2 * K p.1 p.2) * g p.2 =
      -(1 / 2 : ℝ) * ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M, c k l *
        ((-1 : ℝ) ^ k * iteratedDeriv k (generalTransform bernsteinKernel g) s +
          modifiedMoment g k) *
        ((-1 : ℝ) ^ l * iteratedDeriv l (generalTransform bernsteinKernel g) s +
          modifiedMoment g l) := by
  let φ : ℕ → ℝ → ℝ := fun k y ↦ y ^ k * (1 - Real.exp (-s * y)) * g y
  have hφ_int : ∀ k < M, IntegrableOn (φ k) (Set.Ioi 0) := fun k hk ↦
    (integrableOn_bdd_mul_moment (hg_int k hk)
      (by fun_prop : Continuous fun y : ℝ ↦ 1 - Real.exp (-s * y)) fun y hy ↦
        abs_le.mpr ⟨by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -s * y ≤ 0)],
          by linarith [Real.exp_pos (-s * y)]⟩).congr_fun
      (fun y _ ↦ by dsimp [φ]; ring) measurableSet_Ioi
  have hprod_int : ∀ k ∈ Finset.range M, ∀ l ∈ Finset.range M,
      IntegrableOn (fun p : ℝ × ℝ ↦ (-(1 / 2 : ℝ) * c k l) * (φ k p.1 * φ l p.2))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := fun k hk l hl ↦ by
    have hmul := (hφ_int k (Finset.mem_range.mp hk)).integrable.mul_prod
      (hφ_int l (Finset.mem_range.mp hl)).integrable
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at hmul
    exact hmul.const_mul (-(1 / 2 : ℝ) * c k l)
  rw [show (fun p : ℝ × ℝ ↦
        g p.1 * (transformedKernel bernsteinKernel s p.1 p.2 * K p.1 p.2) * g p.2) =
      fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (-(1 / 2 : ℝ) * c k l) * (φ k p.1 * φ l p.2) by
      ext ⟨y, z⟩; rw [transformedKernel_bernsteinKernel, hK y z, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by dsimp [φ]; ring,
    integral_finsetSum (Finset.range M) fun k hk ↦
      integrable_finsetSum (Finset.range M) fun l hl ↦ hprod_int k hk l hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum (Finset.range M) fun l hl ↦ hprod_int k hk l hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkM : k < M := Finset.mem_range.mp hk; have hlM : l < M := Finset.mem_range.mp hl
  rw [integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (φ k) (φ l) (Set.Ioi 0) (Set.Ioi 0),
    ← bernstein_iteratedDeriv_add_modifiedMoment k (fun j hj ↦ hg_int j (by omega)) hs,
    ← bernstein_iteratedDeriv_add_modifiedMoment l (fun j hj ↦ hg_int j (by omega)) hs]; ring

/-! ### Concrete infinite-dimensional Banach algebra instantiation on `[0, ∞)` -/

/-- Continuous bilinear product `B(f, g)(s) = -(1 / 2) f(s) g(s)` on
`BoundedContinuousFunction (Set.Ici 0) ℝ`. -/
noncomputable def bernsteinConstBilinear :
    BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ →L[ℝ]
      BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ →L[ℝ]
        BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ :=
  -(1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ (BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ)
@[simp] theorem bernsteinConstBilinear_apply
    (f g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ) (s : Set.Ici (0 : ℝ)) :
    bernsteinConstBilinear f g s = -(1 / 2 : ℝ) * f s * g s := by
  simp [bernsteinConstBilinear, mul_assoc]
/-- Concrete bounded continuous Bernstein initial datum `ξ(s) = s / (1 + s)` on `[0, ∞)`. -/
noncomputable def expBernsteinBCF : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s : Set.Ici (0 : ℝ) ↦ s.1 / (1 + s.1))
    (continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
      fun s ↦ by have hs0 : (0 : ℝ) ≤ s.1 := s.2; linarith) 1
    (fun s ↦ by
      have hs0 : (0 : ℝ) ≤ s.1 := s.2; have hpos : 0 < 1 + s.1 := by linarith
      rw [Real.norm_of_nonneg (div_nonneg hs0 hpos.le), div_le_one hpos]; linarith)
/-- Pointwise value `expBernsteinBCF s = s / (1 + s)` and agreement with Bernstein transforms. -/
theorem expBernsteinBCF_eq_transforms (s : Set.Ici (0 : ℝ)) :
    expBernsteinBCF s = s.1 / (1 + s.1) ∧
    expBernsteinBCF s = generalTransform bernsteinKernel (fun x ↦ Real.exp (-x)) s.1 ∧
    expBernsteinBCF s = measureBernstein expMeasure s.1 := by
  have happly : expBernsteinBCF s = s.1 / (1 + s.1) := by
    simp [expBernsteinBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  exact ⟨happly, happly.trans (generalTransform_bernstein_exp s.2).symm,
    happly.trans (measureBernstein_expMeasure s.2).symm⟩
/-- Every tree evaluation of `expBernsteinBCF` under `bernsteinConstBilinear` has norm `≤ 1`. -/
theorem norm_evalBanachTree_expBernsteinBCF_le_one (τ : BinaryTree Unit) :
    ‖evalBanachTree bernsteinConstBilinear expBernsteinBCF τ‖ ≤ 1 := by
  let f := evalBanachTree bernsteinConstBilinear expBernsteinBCF
  change ‖f τ‖ ≤ 1
  induction τ with
  | nil =>
    rw [show f .nil = expBernsteinBCF from evalTree_nil _ _]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  | node u l r ihl ihr =>
    cases u
    have hstep : f (.node () l r) = (-(1 / 2 : ℝ)) • (f l * f r) := evalBanachTree_node _ _ l r
    rw [hstep, norm_smul, show ‖(-(1 / 2 : ℝ))‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖f l * f r‖ ≤ (1 / 2 : ℝ) * (‖f l‖ * ‖f r‖) := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (1 / 2 : ℝ) * (1 * 1) := by gcongr
      _ ≤ 1 := by norm_num
/-- Non-vacuous infinite-dimensional instantiation of `banachTreeSol` on `expBernsteinBCF`. -/
theorem hasDerivAt_expBernstein_banachTreeSol {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    expBernsteinBCF ≠ 0 ∧
    HasDerivAt (banachTreeSol bernsteinConstBilinear expBernsteinBCF)
      (bernsteinConstBilinear (banachTreeSol bernsteinConstBilinear expBernsteinBCF t)
        (banachTreeSol bernsteinConstBilinear expBernsteinBCF t)) t ∧
    banachTreeSol bernsteinConstBilinear expBernsteinBCF t =
      expBernsteinBCF + ∫ s in (0 : ℝ)..t,
        bernsteinConstBilinear (banachTreeSol bernsteinConstBilinear expBernsteinBCF s)
          (banachTreeSol bernsteinConstBilinear expBernsteinBCF s) := by
  have hne : expBernsteinBCF ≠ 0 := fun h0 ↦ by
    have h1 := (expBernsteinBCF_eq_transforms ⟨1, zero_le_one⟩).1
    rw [h0] at h1; change (0 : ℝ) = (1 : ℝ) / (1 + 1) at h1; norm_num at h1
  exact ⟨hne,
    hasDerivAt_banachTreeSol bernsteinConstBilinear expBernsteinBCF zero_le_one
      norm_evalBanachTree_expBernsteinBCF_le_one ht,
    banachTreeSol_eq_add_integral bernsteinConstBilinear expBernsteinBCF zero_le_one
      norm_evalBanachTree_expBernsteinBCF_le_one ht⟩

end Papers.arxiv_2307_00029

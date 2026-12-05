module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2305_10810.AnalysisLemmas

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Resilient Distributed Optimization Algorithmic Framework and Standing Assumptions

Standing convexity/smoothness assumptions, aggregate regular objective, convergence/consensus
constants, $\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ framework, contraction/reduction
properties, and standard averaging operations from Kananart Kuwaranancharoen and Shreyas Sundaram,
*On the Geometric Convergence of Byzantine-Resilient Distributed Optimization Algorithms*
(`arXiv:2305.10810`).

## Main declarations

* **$\ell_\infty$ norm**: `linfNorm`, `linfNorm_nonneg`, `abs_apply_le_linfNorm`, `linfNorm_le_iff`,
  `linfNorm_le_norm`, `norm_le_sqrt_card_mul_linfNorm`, `linfNorm_sub_comm`, `linfNorm_add_le`,
  `linfNorm_smul`.
* **Cost functions & regular objective**: `IsStrongConvexLipschitz`, `SatisfiesAsmConvex`,
  `SatisfiesAsmConvexAll`, `regularObj`, `maxLip`, `minStrongConvex`,
  `isStrongConvexLipschitz_regularObj`, `gradient_regularObj`, `localMin`, `globalMin`,
  `sum_gradient_globalMin_eq_zero`, `exists_minimizerBall`.
* **Constants**: `convBeta`, `centerRadius`, `convRadius`, `consensusDiam`,
  `convRate_eq_convBeta_mul_sqrt`, `convRadius_eq_mul_normalizedRadius`,
  `consensusDiam_eq_mul_normalizedDiameter`.
* **Framework & reduction**: `IsRedGrafGradStep`, `IsAuxUpdate`, `HasStatesContraction`,
  `HasTypeIReduction`, `HasTypeIIReduction`, `HasReduction`, `lt_inv_one_sub_div_iff`,
  `HasReduction.convBeta_mul_sqrt_lt_one`.
* **Averaging & weights**: `IsFullAverage`, `IsCwAverage`, `IsSafePoint`, `HasWeightLowerBound`,
  `HasCwWeightLowerBound`, `SatisfiesAsmWeightMatrices`, `SatisfiesAsmCwWeightMatrices`.

## Source correspondence

From `contents/sec-{background,algorithmic,main_results}.tex`:
* `\label{prob: regular node}`: `regularObj`, `globalMin`, `isMinOn_globalMin`,
  `sum_gradient_globalMin_eq_zero`.
* `\label{alg: algorithm framework}`, `\label{eqn: gradient step}`: `IsRedGrafGradStep`,
  `IsAuxUpdate`.
* `\label{eqn: weight average}`, `\label{eqn: convex comb}`:
  `IsFullAverage`, `IsCwAverage`, `IsSafePoint`.
* `\label{asm: convex}`: `IsStrongConvexLipschitz`, `SatisfiesAsmConvex`, `SatisfiesAsmConvexAll`,
  `maxLip`, `minStrongConvex`, `localMin`, `exists_minimizerBall`.
* `\label{asm: weight matrices}`: `HasWeightLowerBound`, `HasCwWeightLowerBound`,
  `SatisfiesAsmWeightMatrices`, `SatisfiesAsmCwWeightMatrices`.
* `\label{def: contraction}`, `\label{def: x_c distance}`: `HasStatesContraction`, `centerRadius`.
* `\label{def: reduction}`: `HasTypeIReduction`, `HasTypeIIReduction`, `HasReduction`,
  `lt_inv_one_sub_div_iff`.
* `\label{def: beta}`, `\label{def: norm-cons}`: `convBeta`, `convRadius`,
  `consensusDiam`, `convRadius_eq_mul_normalizedRadius`, `consensusDiam_eq_mul_normalizedDiameter`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2305_10810

/-! ### Euclidean $\ell_\infty$ norm helper -/

section LinfNorm
variable {d : ℕ}

/-- Euclidean $\ell_\infty$ norm `‖v.ofLp‖` on `EuclideanSpace ℝ (Fin d)`. -/
def linfNorm (v : EuclideanSpace ℝ (Fin d)) : ℝ := ‖v.ofLp‖
/-- Definitional formula for `Papers.arxiv_2305_10810.linfNorm`. -/
theorem linfNorm_def (v : EuclideanSpace ℝ (Fin d)) : linfNorm v = ‖v.ofLp‖ := rfl
/-- The $\ell_\infty$ norm of the zero vector vanishes. -/
@[simp, grind =]
theorem linfNorm_zero : linfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [linfNorm_def]
/-- Negation preserves the $\ell_\infty$ norm. -/
@[simp, grind =]
theorem linfNorm_neg (v : EuclideanSpace ℝ (Fin d)) : linfNorm (-v) = linfNorm v := by
  simp [linfNorm_def]
/-- A vector in `EuclideanSpace ℝ (Fin d)` has zero $\ell_\infty$ norm iff it is zero. -/
@[simp, grind =]
theorem linfNorm_eq_zero {v : EuclideanSpace ℝ (Fin d)} : linfNorm v = 0 ↔ v = 0 := by
  simp [linfNorm_def, WithLp.ofLp_eq_zero]
/-- Scalar homogeneity of `Papers.arxiv_2305_10810.linfNorm`. -/
@[simp, grind =]
theorem linfNorm_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    linfNorm (c • v) = |c| * linfNorm v := by simp [linfNorm_def, norm_smul]
/-- Evaluation of `Papers.arxiv_2305_10810.linfNorm` on `WithLp.toLp 2`. -/
@[simp, grind =]
theorem linfNorm_toLp (v : Fin d → ℝ) : linfNorm (WithLp.toLp 2 v) = ‖v‖ := rfl
/-- Nonnegativity of `Papers.arxiv_2305_10810.linfNorm`. -/
theorem linfNorm_nonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ linfNorm v := norm_nonneg v.ofLp
/-- Each coordinate magnitude is bounded by the $\ell_\infty$ norm. -/
theorem abs_apply_le_linfNorm (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    |v ℓ| ≤ linfNorm v := by
  simpa [linfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm v.ofLp ℓ
/-- For `0 ≤ c`, `linfNorm v ≤ c` iff every coordinate satisfies `|v ℓ| ≤ c`. -/
theorem linfNorm_le_iff {v : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm v ≤ c ↔ ∀ ℓ : Fin d, |v ℓ| ≤ c := by
  simpa [linfNorm_def, Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg (x := v.ofLp) hc
/-- The $\ell_\infty$ norm is bounded above by the Euclidean $\ell_2$ norm. -/
theorem linfNorm_le_norm (v : EuclideanSpace ℝ (Fin d)) : linfNorm v ≤ ‖v‖ :=
  (linfNorm_le_iff (norm_nonneg v)).2 fun ℓ ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v ℓ
/-- The Euclidean $\ell_2$ norm is bounded above by `√d * linfNorm v`. -/
theorem norm_le_sqrt_card_mul_linfNorm (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ √(d : ℝ) * linfNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ (√(d : ℝ) * linfNorm v) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hle : ∀ ℓ : Fin d, v ℓ ^ 2 ≤ linfNorm v ^ 2 := fun ℓ ↦ by
      rw [← sq_abs (v ℓ)]
      exact sq_le_sq' (by linarith [abs_nonneg (v ℓ), abs_apply_le_linfNorm v ℓ])
        (abs_apply_le_linfNorm v ℓ)
    exact (Finset.sum_le_sum fun ℓ _ ↦ hle ℓ).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) (linfNorm_nonneg v))).1 hsq
/-- Symmetry of the $\ell_\infty$ distance `linfNorm (u - v) = linfNorm (v - u)`. -/
theorem linfNorm_sub_comm (u v : EuclideanSpace ℝ (Fin d)) :
    linfNorm (u - v) = linfNorm (v - u) := by rw [← linfNorm_neg (u - v), neg_sub]
/-- Triangle inequality for `Papers.arxiv_2305_10810.linfNorm`. -/
theorem linfNorm_add_le (u v : EuclideanSpace ℝ (Fin d)) :
    linfNorm (u + v) ≤ linfNorm u + linfNorm v := norm_add_le u.ofLp v.ofLp

end LinfNorm

/-! ### Local cost functions, convexity/smoothness assumptions, and aggregate objective -/

section CostFunctions

/-- Combined standing assumption on `f : EuclideanSpace ℝ (Fin d) → ℝ`: `0 < μ`, `0 < L`,
`μ`-strong convexity on `Set.univ`, and `L`-Lipschitz gradient `gradient f`. -/
def IsStrongConvexLipschitz {d : ℕ} (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)
/-- Definitional formula for `Papers.arxiv_2305_10810.IsStrongConvexLipschitz`. -/
theorem isStrongConvexLipschitz_def {d : ℕ} (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongConvexLipschitz μ L f =
      (0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)) :=
  rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.IsStrongConvexLipschitz`. -/
@[simp, grind =]
theorem isStrongConvexLipschitz_iff {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStrongConvexLipschitz μ L f ↔
      0 < μ ∧ 0 < L ∧ StrongConvexOn Set.univ μ f ∧
        TauCeti.HasLipschitzGrad L f (gradient f) := Iff.rfl

namespace IsStrongConvexLipschitz
section
variable {d : ℕ} {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Positivity of the strong-convexity constant `μ`. -/
theorem mu_pos (h : IsStrongConvexLipschitz μ L f) : 0 < μ := h.1
/-- Positivity of the gradient Lipschitz constant `L`. -/
theorem lip_pos (h : IsStrongConvexLipschitz μ L f) : 0 < L := h.2.1
/-- Strong convexity of `f` on `Set.univ`. -/
theorem strongConvexOn (h : IsStrongConvexLipschitz μ L f) : StrongConvexOn Set.univ μ f := h.2.2.1
/-- `L`-smoothness of `f` with gradient `gradient f`. -/
theorem hasLipschitzGrad (h : IsStrongConvexLipschitz μ L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) := h.2.2.2
/-- Global convexity of `f` on `Set.univ`. -/
theorem convexOn (h : IsStrongConvexLipschitz μ L f) : ConvexOn ℝ Set.univ f :=
  (h.strongConvexOn.strictConvexOn h.mu_pos).convexOn
/-- Fréchet differentiability of `f` with gradient `gradient f x` at every point. -/
theorem hasFDerivAt (h : IsStrongConvexLipschitz μ L f) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := h.hasLipschitzGrad.hasFDerivAt x
/-- Global `HasGradientAt` witness for `f` at every point. -/
theorem hasGradientAt (h : IsStrongConvexLipschitz μ L f) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt f (gradient f x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (h.hasFDerivAt x)
/-- Global `L`-Lipschitz gradient inequality for `gradient f`. -/
theorem lipschitz_grad (h : IsStrongConvexLipschitz μ L f) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := h.hasLipschitzGrad.lipschitz x y
/-- Global continuity of `f`. -/
theorem continuous (h : IsStrongConvexLipschitz μ L f) : Continuous f :=
  h.hasLipschitzGrad.continuous
/-- When `d ≠ 0`, the strong-convexity constant `μ` cannot exceed the smoothness constant `L`. -/
theorem le [NeZero d] (h : IsStrongConvexLipschitz μ L f) : μ ≤ L := by
  have hpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hne : e ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hpos⟩) h0
    simp [e] at hval
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨e, 0, hne⟩⟩
  exact h.strongConvexOn.le_of_hasLipschitzGrad h.hasLipschitzGrad
/-- Existence and uniqueness of the global minimizer of `f`. -/
theorem existsUnique_isMinOn (h : IsStrongConvexLipschitz μ L f) :
    ∃! xStar, IsMinOn f Set.univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn h.mu_pos h.strongConvexOn
/-- Fermat stationarity equivalence: `x` globally minimizes `f` iff `gradient f x = 0`. -/
theorem isMinOn_iff_gradient_eq_zero (h : IsStrongConvexLipschitz μ L f)
    (x : EuclideanSpace ℝ (Fin d)) : IsMinOn f Set.univ x ↔ gradient f x = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn h.convexOn h.hasGradientAt x
/-- Monotonicity in `(μ, L)` preserving `IsStrongConvexLipschitz`. -/
theorem mono (h : IsStrongConvexLipschitz μ L f) {μ' L' : ℝ} (hμ' : 0 < μ') (hμμ' : μ' ≤ μ)
    (hLL' : L ≤ L') : IsStrongConvexLipschitz μ' L' f :=
  ⟨hμ', h.lip_pos.trans_le hLL', h.strongConvexOn.mono hμμ', h.hasLipschitzGrad.mono hLL'⟩

end
end IsStrongConvexLipschitz

section AgentObjectives
variable {V : Type*} {d : ℕ}

/-- Standing convexity/smoothness assumption on `reg`. -/
def SatisfiesAsmConvex (reg : Finset V) (μ L : V → ℝ)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i ∈ reg, IsStrongConvexLipschitz (μ i) (L i) (f i)
/-- Definitional formula for `Papers.arxiv_2305_10810.SatisfiesAsmConvex`. -/
theorem satisfiesAsmConvex_def (reg : Finset V) (μ L : V → ℝ)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAsmConvex reg μ L f = ∀ i ∈ reg, IsStrongConvexLipschitz (μ i) (L i) (f i) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.SatisfiesAsmConvex`. -/
@[simp, grind =]
theorem satisfiesAsmConvex_iff {reg : Finset V} {μ L : V → ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesAsmConvex reg μ L f ↔ ∀ i ∈ reg, IsStrongConvexLipschitz (μ i) (L i) (f i) := Iff.rfl
/-- Monotonicity of `SatisfiesAsmConvex` under subset inclusion `reg₁ ⊆ reg₂`. -/
theorem SatisfiesAsmConvex.mono {reg₁ reg₂ : Finset V} {μ L : V → ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} (hsub : reg₁ ⊆ reg₂)
    (h : SatisfiesAsmConvex reg₂ μ L f) : SatisfiesAsmConvex reg₁ μ L f :=
  fun i hi ↦ h i (hsub hi)

/-- All-agents convexity/smoothness assumption across all `i : V`. -/
def SatisfiesAsmConvexAll (μ L : V → ℝ) (f : V → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i : V, IsStrongConvexLipschitz (μ i) (L i) (f i)
/-- Definitional formula for `Papers.arxiv_2305_10810.SatisfiesAsmConvexAll`. -/
theorem satisfiesAsmConvexAll_def (μ L : V → ℝ) (f : V → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAsmConvexAll μ L f = ∀ i : V, IsStrongConvexLipschitz (μ i) (L i) (f i) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.SatisfiesAsmConvexAll`. -/
@[simp, grind =]
theorem satisfiesAsmConvexAll_iff {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesAsmConvexAll μ L f ↔ ∀ i : V, IsStrongConvexLipschitz (μ i) (L i) (f i) := Iff.rfl
/-- Restricting `SatisfiesAsmConvexAll` to any regular agent subset `reg : Finset V`. -/
theorem SatisfiesAsmConvexAll.to_reg {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : SatisfiesAsmConvexAll μ L f) (reg : Finset V) : SatisfiesAsmConvex reg μ L f :=
  fun i _ ↦ h i
/-- Equivalence between `SatisfiesAsmConvexAll` and `SatisfiesAsmConvex Finset.univ`. -/
theorem satisfiesAsmConvexAll_iff_univ [Fintype V] {μ L : V → ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesAsmConvexAll μ L f ↔ SatisfiesAsmConvex Finset.univ μ L f := by
  simp [SatisfiesAsmConvexAll, SatisfiesAsmConvex]

/-- Regular-agent aggregate objective function `f(x) = (1 / |reg|) ∑ i ∈ reg, f i x`. -/
noncomputable def regularObj (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / (reg.card : ℝ)) * ∑ i ∈ reg, f i x
/-- Definitional formula for `Papers.arxiv_2305_10810.regularObj`. -/
theorem regularObj_def (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regularObj reg f x = (1 / (reg.card : ℝ)) * ∑ i ∈ reg, f i x := rfl
/-- The aggregate objective over an empty regular set vanishes. -/
@[simp, grind =]
theorem regularObj_empty (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regularObj (∅ : Finset V) f x = 0 := by simp [regularObj_def]

/-- Maximum gradient Lipschitz constant `L̃ = sup_{i ∈ reg} L i` over nonempty `reg`. -/
def maxLip (reg : Finset V) (hreg : reg.Nonempty) (L : V → ℝ) : ℝ := reg.sup' hreg L
/-- Definitional formula for `Papers.arxiv_2305_10810.maxLip`. -/
theorem maxLip_def (reg : Finset V) (hreg : reg.Nonempty) (L : V → ℝ) :
    maxLip reg hreg L = reg.sup' hreg L := rfl
/-- Minimum strong-convexity constant `μ̃ = inf_{i ∈ reg} μ i` over nonempty `reg`. -/
def minStrongConvex (reg : Finset V) (hreg : reg.Nonempty) (μ : V → ℝ) : ℝ := reg.inf' hreg μ
/-- Definitional formula for `Papers.arxiv_2305_10810.minStrongConvex`. -/
theorem minStrongConvex_def (reg : Finset V) (hreg : reg.Nonempty) (μ : V → ℝ) :
    minStrongConvex reg hreg μ = reg.inf' hreg μ := rfl

section RegParams
variable {reg : Finset V} (hreg : reg.Nonempty)

/-- Each regular agent's smoothness constant `L i` is at most `maxLip reg hreg L`. -/
theorem le_maxLip (L : V → ℝ) {i : V} (hi : i ∈ reg) : L i ≤ maxLip reg hreg L :=
  Finset.le_sup' L hi
/-- Characterization `maxLip reg hreg L ≤ c ↔ ∀ i ∈ reg, L i ≤ c`. -/
theorem maxLip_le_iff (L : V → ℝ) {c : ℝ} : maxLip reg hreg L ≤ c ↔ ∀ i ∈ reg, L i ≤ c := by
  rw [maxLip_def, Finset.sup'_le_iff]
/-- Positivity of `maxLip` when every `L i` on `reg` is positive. -/
theorem maxLip_pos {L : V → ℝ} (hL : ∀ i ∈ reg, 0 < L i) : 0 < maxLip reg hreg L :=
  let ⟨i₀, hi₀⟩ := hreg; (hL i₀ hi₀).trans_le (le_maxLip hreg L hi₀)
/-- `minStrongConvex reg hreg μ` is at most each regular agent's `μ i`. -/
theorem minStrongConvex_le (μ : V → ℝ) {i : V} (hi : i ∈ reg) : minStrongConvex reg hreg μ ≤ μ i :=
  Finset.inf'_le μ hi
/-- Characterization `c ≤ minStrongConvex reg hreg μ ↔ ∀ i ∈ reg, c ≤ μ i`. -/
theorem le_minStrongConvex_iff (μ : V → ℝ) {c : ℝ} :
    c ≤ minStrongConvex reg hreg μ ↔ ∀ i ∈ reg, c ≤ μ i := by
  rw [minStrongConvex_def, Finset.le_inf'_iff]
/-- Positivity of `minStrongConvex` when every `μ i` on `reg` is positive. -/
theorem minStrongConvex_pos {μ : V → ℝ} (hμ : ∀ i ∈ reg, 0 < μ i) :
    0 < minStrongConvex reg hreg μ := by rw [minStrongConvex_def, Finset.lt_inf'_iff]; exact hμ
/-- When `d ≠ 0` and `SatisfiesAsmConvex reg μ L f` holds on nonempty `reg`, `μ̃ ≤ L̃`. -/
theorem minStrongConvex_le_maxLip [NeZero d] {μ L : V → ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} (h : SatisfiesAsmConvex reg μ L f) :
    minStrongConvex reg hreg μ ≤ maxLip reg hreg L :=
  let ⟨i₀, hi₀⟩ := hreg
  (minStrongConvex_le hreg μ hi₀).trans ((h i₀ hi₀).le.trans (le_maxLip hreg L hi₀))

end RegParams

section AggregateObjAPI
variable {reg : Finset V} {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Fréchet derivative of `regularObj reg f` under `SatisfiesAsmConvex reg μ L f`. -/
theorem hasFDerivAt_regularObj (h : SatisfiesAsmConvex reg μ L f) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (regularObj reg f)
      (innerSL ℝ ((1 / (reg.card : ℝ)) • ∑ i ∈ reg, gradient (f i) x)) x := by
  have hsmul := (HasFDerivAt.fun_sum fun i hi ↦ (h i hi).hasFDerivAt x).fun_const_smul
    (1 / (reg.card : ℝ))
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / (reg.card : ℝ)) • ∑ i ∈ reg, f i z) =
      regularObj reg f := by ext z; simp [regularObj_def, smul_eq_mul]
  rw [hfun] at hsmul
  exact hsmul.congr_fderiv (by ext v; simp)
/-- `HasGradientAt` formula for `regularObj reg f` under `SatisfiesAsmConvex reg μ L f`. -/
theorem hasGradientAt_regularObj (h : SatisfiesAsmConvex reg μ L f)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (regularObj reg f)
      ((1 / (reg.card : ℝ)) • ∑ i ∈ reg, gradient (f i) x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_regularObj h x)
/-- Exact formula `gradient (regularObj reg f) x = (1 / |reg|) • ∑ i ∈ reg, gradient (f i) x`. -/
theorem gradient_regularObj (h : SatisfiesAsmConvex reg μ L f) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (regularObj reg f) x = (1 / (reg.card : ℝ)) • ∑ i ∈ reg, gradient (f i) x :=
  (hasGradientAt_regularObj h x).gradient

/-- Under `SatisfiesAsmConvex reg μ L f` and `hreg : reg.Nonempty`, `regularObj reg f` satisfies
`IsStrongConvexLipschitz (minStrongConvex reg hreg μ) (maxLip reg hreg L)`. -/
theorem isStrongConvexLipschitz_regularObj (hreg : reg.Nonempty)
    (h : SatisfiesAsmConvex reg μ L f) :
    IsStrongConvexLipschitz (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      (regularObj reg f) := by
  set μTilde := minStrongConvex reg hreg μ
  set LTilde := maxLip reg hreg L
  have hcard_pos : (0 : ℝ) < reg.card := Nat.cast_pos.2 hreg.card_pos
  have hsc : StrongConvexOn Set.univ μTilde (regularObj reg f) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcoord : ∀ i ∈ reg, f i (a • x + b • y) ≤
        a * f i x + b * f i y - a * b * (μTilde / 2 * ‖x - y‖ ^ 2) := fun i hi ↦ by
      have hi_sc := (h i hi).strongConvexOn.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hi_sc
      have hμi : μTilde / 2 * ‖x - y‖ ^ 2 ≤ μ i / 2 * ‖x - y‖ ^ 2 := by
        gcongr; exact minStrongConvex_le hreg μ hi
      nlinarith [mul_nonneg ha hb]
    have hsum := Finset.sum_le_sum hcoord
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, regularObj_def, smul_eq_mul] at hsum ⊢
    have hne : (reg.card : ℝ) ≠ 0 := hcard_pos.ne'
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hcard_pos.le)).trans_eq ?_
    field_simp
  refine ⟨minStrongConvex_pos hreg fun i hi ↦ (h i hi).mu_pos,
    maxLip_pos hreg fun i hi ↦ (h i hi).lip_pos, hsc,
    (maxLip_pos hreg fun i hi ↦ (h i hi).lip_pos).le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := hasFDerivAt_regularObj h x; rwa [← gradient_regularObj h x] at hfd
  · rw [gradient_regularObj h x, gradient_regularObj h y, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hcard_pos.le)]
    have hsum : ‖∑ i ∈ reg, (gradient (f i) x - gradient (f i) y)‖ ≤
        (reg.card : ℝ) * (LTilde * ‖x - y‖) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i hi ↦
        ((h i hi).lipschitz_grad x y).trans (mul_le_mul_of_nonneg_right (le_maxLip hreg L hi)
          (norm_nonneg _))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hcard_pos.le)).trans_eq
      (by field_simp [hcard_pos.ne'])

end AggregateObjAPI

/-- Canonical global minimizer `x_i^*` of `f i` when it exists, defaulting to `0` otherwise. -/
noncomputable def localMin (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (i : V) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn (f i) Set.univ xStar then h.choose else 0

/-- Canonical global minimizer `x^*` of `regularObj reg f` when it exists, defaulting to `0`. -/
noncomputable def globalMin (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn (regularObj reg f) Set.univ xStar
    then h.choose else 0

section MinimizersAPI
variable {reg : Finset V} {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}

/-- For every `i ∈ reg`, `localMin f i` globally minimizes `f i`. -/
theorem isMinOn_localMin (h : SatisfiesAsmConvex reg μ L f) {i : V} (hi : i ∈ reg) :
    IsMinOn (f i) Set.univ (localMin f i) := by
  classical
  have hex : ∃ xStar, IsMinOn (f i) Set.univ xStar := (h i hi).existsUnique_isMinOn.exists
  rw [localMin, dite_eq_left hex]; exact hex.choose_spec
/-- At the local minimizer `localMin f i` (`i ∈ reg`), `gradient (f i)` vanishes. -/
theorem gradient_localMin_eq_zero (h : SatisfiesAsmConvex reg μ L f) {i : V} (hi : i ∈ reg) :
    gradient (f i) (localMin f i) = 0 :=
  ((h i hi).isMinOn_iff_gradient_eq_zero (localMin f i)).1 (isMinOn_localMin h hi)
/-- Uniqueness of `localMin f i` among global minimizers of `f i` for `i ∈ reg`. -/
theorem eq_localMin_of_isMinOn (h : SatisfiesAsmConvex reg μ L f) {i : V} (hi : i ∈ reg)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsMinOn (f i) Set.univ x) : x = localMin f i :=
  (h i hi).existsUnique_isMinOn.unique hx (isMinOn_localMin h hi)
/-- Under `SatisfiesAsmConvex reg μ L f` and `hreg : reg.Nonempty`, `globalMin reg f` globally
minimizes `regularObj reg f`. -/
theorem isMinOn_globalMin (hreg : reg.Nonempty) (h : SatisfiesAsmConvex reg μ L f) :
    IsMinOn (regularObj reg f) Set.univ (globalMin reg f) := by
  classical
  have hex : ∃ xStar, IsMinOn (regularObj reg f) Set.univ xStar :=
    (isStrongConvexLipschitz_regularObj hreg h).existsUnique_isMinOn.exists
  rw [globalMin, dite_eq_left hex]; exact hex.choose_spec
/-- At `globalMin reg f`, the gradient of the regular aggregate objective vanishes. -/
theorem gradient_globalMin_eq_zero (hreg : reg.Nonempty) (h : SatisfiesAsmConvex reg μ L f) :
    gradient (regularObj reg f) (globalMin reg f) = 0 :=
  ((isStrongConvexLipschitz_regularObj hreg h).isMinOn_iff_gradient_eq_zero _).1
    (isMinOn_globalMin hreg h)
/-- At `globalMin reg f`, the sum of regular agents' local gradients vanishes. -/
theorem sum_gradient_globalMin_eq_zero (hreg : reg.Nonempty) (h : SatisfiesAsmConvex reg μ L f) :
    ∑ i ∈ reg, gradient (f i) (globalMin reg f) = 0 := by
  have hgrad := gradient_globalMin_eq_zero hreg h
  rw [gradient_regularObj h] at hgrad
  exact (smul_eq_zero_iff_right (one_div_ne_zero (Nat.cast_pos.2 hreg.card_pos).ne')).1 hgrad
/-- Uniqueness of `globalMin reg f` among global minimizers of `regularObj reg f`. -/
theorem eq_globalMin_of_isMinOn (hreg : reg.Nonempty) (h : SatisfiesAsmConvex reg μ L f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsMinOn (regularObj reg f) Set.univ x) :
    x = globalMin reg f :=
  (isStrongConvexLipschitz_regularObj hreg h).existsUnique_isMinOn.unique hx
    (isMinOn_globalMin hreg h)

end MinimizersAPI

/-- Any finite collection `{xStar i}_{i ∈ reg}` lies inside a closed ball `closedBall cStar rStar`
with `0 ≤ rStar`. -/
theorem exists_minimizerBall (reg : Finset V) (xStar : V → EuclideanSpace ℝ (Fin d)) :
    ∃ (cStar : EuclideanSpace ℝ (Fin d)) (rStar : ℝ),
      0 ≤ rStar ∧ ∀ i ∈ reg, xStar i ∈ Metric.closedBall cStar rStar := by
  refine ⟨0, ∑ i ∈ reg, ‖xStar i‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun i hi ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (xStar j)) hi

end AgentObjectives
end CostFunctions

/-! ### Convergence and consensus constants -/

section Constants

/-- Contraction factor component `β = √(1 - α * μ̃)`. -/
noncomputable def convBeta (α μTilde : ℝ) : ℝ := √(1 - α * μTilde)
/-- Definitional formula for `Papers.arxiv_2305_10810.convBeta`. -/
theorem convBeta_def (α μTilde : ℝ) : convBeta α μTilde = √(1 - α * μTilde) := rfl
/-- Nonnegativity of `Papers.arxiv_2305_10810.convBeta`. -/
theorem convBeta_nonneg (α μTilde : ℝ) : 0 ≤ convBeta α μTilde := Real.sqrt_nonneg _
/-- Squaring `convBeta α μTilde` recovers `1 - α * μTilde` whenever `α * μTilde ≤ 1`. -/
theorem convBeta_sq {α μTilde : ℝ} (h : α * μTilde ≤ 1) : convBeta α μTilde ^ 2 = 1 - α * μTilde :=
  Real.sq_sqrt (sub_nonneg.2 h)
/-- Strict upper bound `convBeta α μTilde < 1` whenever `0 < α` and `0 < μTilde`. -/
theorem convBeta_lt_one {α μTilde : ℝ} (hα : 0 < α) (hμ : 0 < μTilde) :
    convBeta α μTilde < 1 := by
  rw [convBeta_def, Real.sqrt_lt' zero_lt_one]; linarith [mul_pos hα hμ]

/-- Contraction center radius `r_c = sup_{i ∈ reg} ‖x_c - x_i^*‖`. -/
noncomputable def centerRadius {V : Type*} {d : ℕ} (reg : Finset V) (hreg : reg.Nonempty)
    (xc : EuclideanSpace ℝ (Fin d)) (xStar : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  reg.sup' hreg (fun i ↦ ‖xc - xStar i‖)
/-- Definitional formula for `Papers.arxiv_2305_10810.centerRadius`. -/
theorem centerRadius_def {V : Type*} {d : ℕ} (reg : Finset V) (hreg : reg.Nonempty)
    (xc : EuclideanSpace ℝ (Fin d)) (xStar : V → EuclideanSpace ℝ (Fin d)) :
    centerRadius reg hreg xc xStar = reg.sup' hreg (fun i ↦ ‖xc - xStar i‖) := rfl

section CenterRadiusAPI
variable {V : Type*} {d : ℕ} {reg : Finset V} (hreg : reg.Nonempty)
  (xc : EuclideanSpace ℝ (Fin d)) (xStar : V → EuclideanSpace ℝ (Fin d))

/-- Nonnegativity of `Papers.arxiv_2305_10810.centerRadius`. -/
theorem centerRadius_nonneg : 0 ≤ centerRadius reg hreg xc xStar :=
  let ⟨_, hi₀⟩ := hreg; (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖xc - xStar i‖) hi₀)
/-- Bound `‖xc - xStar i‖ ≤ centerRadius reg hreg xc xStar` for `i ∈ reg`. -/
theorem norm_sub_le_centerRadius {i : V} (hi : i ∈ reg) :
    ‖xc - xStar i‖ ≤ centerRadius reg hreg xc xStar := Finset.le_sup' (fun j ↦ ‖xc - xStar j‖) hi
/-- Reversed distance bound `‖xStar i - xc‖ ≤ centerRadius reg hreg xc xStar` for `i ∈ reg`. -/
theorem norm_sub_center_le_centerRadius {i : V} (hi : i ∈ reg) :
    ‖xStar i - xc‖ ≤ centerRadius reg hreg xc xStar := by
  rw [norm_sub_rev]; exact norm_sub_le_centerRadius hreg xc xStar hi
/-- Every `xStar i` (`i ∈ reg`) lies in `Metric.closedBall xc (centerRadius reg hreg xc xStar)`. -/
theorem mem_closedBall_centerRadius {i : V} (hi : i ∈ reg) :
    xStar i ∈ Metric.closedBall xc (centerRadius reg hreg xc xStar) := by
  rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_center_le_centerRadius hreg xc xStar hi
/-- Characterization `centerRadius reg hreg xc xStar ≤ r ↔ ∀ i ∈ reg, ‖xc - xStar i‖ ≤ r`. -/
theorem centerRadius_le_iff {r : ℝ} :
    centerRadius reg hreg xc xStar ≤ r ↔ ∀ i ∈ reg, ‖xc - xStar i‖ ≤ r := by
  rw [centerRadius_def, Finset.sup'_le_iff]

end CenterRadiusAPI

/-- Convergence radius `R^* = (r_c * √(α * L̃)) / (1 - β * √γ)`. -/
noncomputable def convRadius (rc α LTilde μTilde γ : ℝ) : ℝ :=
  (rc * √(α * LTilde)) / (1 - convBeta α μTilde * √γ)
/-- Definitional formula for `Papers.arxiv_2305_10810.convRadius`. -/
theorem convRadius_def (rc α LTilde μTilde γ : ℝ) :
    convRadius rc α LTilde μTilde γ = (rc * √(α * LTilde)) / (1 - convBeta α μTilde * √γ) := rfl
/-- Nonnegativity of `convRadius` when `0 ≤ rc` and `convBeta α μTilde * √γ < 1`. -/
theorem convRadius_nonneg {rc α LTilde μTilde γ : ℝ} (hrc : 0 ≤ rc)
    (hden : convBeta α μTilde * √γ < 1) : 0 ≤ convRadius rc α LTilde μTilde γ :=
  div_nonneg (mul_nonneg hrc (Real.sqrt_nonneg _)) (sub_pos.2 hden).le

/-- Approximate consensus diameter `D^*`. -/
noncomputable def consensusDiam (α ρ rc LTilde μTilde γ lam : ℝ) (d : ℕ) : ℝ :=
  (α * ρ * rc * LTilde * √(d : ℝ)) / (1 - lam) *
    (1 + √(α * γ * LTilde) / (1 - convBeta α μTilde * √γ))
/-- Definitional formula for `Papers.arxiv_2305_10810.consensusDiam`. -/
theorem consensusDiam_def (α ρ rc LTilde μTilde γ lam : ℝ) (d : ℕ) :
    consensusDiam α ρ rc LTilde μTilde γ lam d =
      (α * ρ * rc * LTilde * √(d : ℝ)) / (1 - lam) *
        (1 + √(α * γ * LTilde) / (1 - convBeta α μTilde * √γ)) := rfl
/-- Nonnegativity of `Papers.arxiv_2305_10810.consensusDiam`. -/
theorem consensusDiam_nonneg {α ρ rc LTilde μTilde γ lam : ℝ} {d : ℕ}
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hrc : 0 ≤ rc) (hL : 0 ≤ LTilde) (hlam : lam < 1)
    (hden : convBeta α μTilde * √γ < 1) : 0 ≤ consensusDiam α ρ rc LTilde μTilde γ lam d :=
  mul_nonneg (div_nonneg (by positivity) (sub_pos.2 hlam).le)
    (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (sub_pos.2 hden).le))

/-- `normalizedRate γ (α * μTilde)` coincides with `convBeta α μTilde * √γ`. -/
theorem convRate_eq_convBeta_mul_sqrt (α μTilde γ : ℝ) :
    normalizedRate γ (α * μTilde) = convBeta α μTilde * √γ := by
  rw [normalizedRate_def, convBeta_def, mul_comm]

/-- Nonnegativity of `normalizedRadius` when `normalizedRate γ tilAlph < 1`. -/
theorem normalizedRadius_nonneg {γ tilAlph : ℝ} (h : normalizedRate γ tilAlph < 1) :
    0 ≤ normalizedRadius γ tilAlph := by
  rw [normalizedRadius_def]; rw [normalizedRate_def] at h
  exact div_nonneg (Real.sqrt_nonneg _) (sub_pos.2 h).le

/-- Exact relation `R^* = r_c * √κ * R^*_normalized(γ, α̃)` (`κ = L̃ / μ̃`, `α̃ = α * μ̃`). -/
theorem convRadius_eq_mul_normalizedRadius {rc α LTilde μTilde γ : ℝ}
    (hL : 0 ≤ LTilde) (hμ : 0 < μTilde) :
    convRadius rc α LTilde μTilde γ =
      rc * √(LTilde / μTilde) * normalizedRadius γ (α * μTilde) := by
  have hprod : α * LTilde = (LTilde / μTilde) * (α * μTilde) := by field_simp [hμ.ne']
  rw [convRadius_def, normalizedRadius_def, convBeta_def, mul_comm (√(1 - α * μTilde)) (√γ),
    hprod, Real.sqrt_mul (div_nonneg hL hμ.le)]; ring

/-- Factorization `D^*_normalized(κ, γ, α̃) = κ * α̃ * (1 + √(κ * γ) * R^*_normalized(γ, α̃))`. -/
theorem normalizedDiameter_eq_mul_normalizedRadius (κ γ tilAlph : ℝ) :
    normalizedDiameter κ γ tilAlph =
      κ * tilAlph * (1 + √(κ * γ) * normalizedRadius γ tilAlph) :=
  normalizedDiameter_def κ γ tilAlph

/-- Nonnegativity of `Papers.arxiv_2305_10810.normalizedDiameter`. -/
theorem normalizedDiameter_nonneg {κ γ tilAlph : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ tilAlph)
    (h : normalizedRate γ tilAlph < 1) : 0 ≤ normalizedDiameter κ γ tilAlph := by
  rw [normalizedDiameter_def]
  exact mul_nonneg (mul_nonneg hκ ht)
    (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (normalizedRadius_nonneg h)))

/-- Exact relation `D^* = (ρ * r_c * √d / (1 - λ)) * D^*_normalized(L̃ / μ̃, γ, α * μ̃)`. -/
theorem consensusDiam_eq_mul_normalizedDiameter {α ρ rc LTilde μTilde γ lam : ℝ} {d : ℕ}
    (hL : 0 ≤ LTilde) (hγ : 0 ≤ γ) (hμ : 0 < μTilde) :
    consensusDiam α ρ rc LTilde μTilde γ lam d =
      (ρ * rc * √(d : ℝ) / (1 - lam)) * normalizedDiameter (LTilde / μTilde) γ (α * μTilde) := by
  have h1 : LTilde / μTilde * (α * μTilde) = α * LTilde := by field_simp [hμ.ne']
  have h2 : LTilde / μTilde * γ * (α * μTilde) = α * γ * LTilde := by field_simp [hμ.ne']
  rw [consensusDiam_def, normalizedDiameter_def, normalizedRadius_def, convBeta_def,
    mul_comm (√(1 - α * μTilde)) (√γ), h1, ← mul_div_assoc,
    ← Real.sqrt_mul (mul_nonneg (div_nonneg hL hμ.le) hγ), h2]; ring

/-- Alternative relation `D^* = (α * ρ * L̃ * √d / (1 - λ)) * (r_c + √γ * R^*)`. -/
theorem consensusDiam_eq_mul_add_convRadius {α ρ rc LTilde μTilde γ lam : ℝ} {d : ℕ}
    (hγ : 0 ≤ γ) :
    consensusDiam α ρ rc LTilde μTilde γ lam d =
      (α * ρ * LTilde * √(d : ℝ) / (1 - lam)) * (rc + √γ * convRadius rc α LTilde μTilde γ) := by
  have hprod : α * γ * LTilde = γ * (α * LTilde) := by ring
  rw [consensusDiam_def, convRadius_def, hprod, Real.sqrt_mul hγ]; ring

end Constants

/-! ### $\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ framework, contraction, and reduction -/

section AlgorithmicFramework
variable {V : Type*} {d : ℕ}

/-- Gradient-update step of $\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ on `reg`. -/
def IsRedGrafGradStep (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, ∀ i ∈ reg, x (k + 1) i = xTilde k i - α k • gradient (f i) (xTilde k i)
/-- Definitional formula for `Papers.arxiv_2305_10810.IsRedGrafGradStep`. -/
theorem isRedGrafGradStep_def (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsRedGrafGradStep reg f α x xTilde =
      (∀ k : ℕ, ∀ i ∈ reg, x (k + 1) i = xTilde k i - α k • gradient (f i) (xTilde k i)) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.IsRedGrafGradStep`. -/
@[simp, grind =]
theorem isRedGrafGradStep_iff {reg : Finset V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℕ → ℝ} {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} :
    IsRedGrafGradStep reg f α x xTilde ↔
      ∀ k : ℕ, ∀ i ∈ reg, x (k + 1) i = xTilde k i - α k • gradient (f i) (xTilde k i) := Iff.rfl

/-- Auxiliary-state update step `y (k + 1) i = yTilde k i` on `reg`. -/
def IsAuxUpdate (reg : Finset V) (y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, ∀ i ∈ reg, y (k + 1) i = yTilde k i
/-- Definitional formula for `Papers.arxiv_2305_10810.IsAuxUpdate`. -/
theorem isAuxUpdate_def (reg : Finset V) (y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsAuxUpdate reg y yTilde = (∀ k : ℕ, ∀ i ∈ reg, y (k + 1) i = yTilde k i) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.IsAuxUpdate`. -/
@[simp, grind =]
theorem isAuxUpdate_iff {reg : Finset V} {y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} :
    IsAuxUpdate reg y yTilde ↔ ∀ k : ℕ, ∀ i ∈ reg, y (k + 1) i = yTilde k i := Iff.rfl

/-- The `(xc, γ, c)`-states contraction property on `reg`. -/
def HasStatesContraction (reg : Finset V) (hreg : reg.Nonempty)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : Prop :=
  0 ≤ γ ∧ Filter.Tendsto c Filter.atTop (𝓝 0) ∧
    ∀ k : ℕ, ∀ i ∈ reg, ‖xTilde k i - xc‖ ≤ √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) + c k
/-- Definitional formula for `Papers.arxiv_2305_10810.HasStatesContraction`. -/
theorem hasStatesContraction_def (reg : Finset V) (hreg : reg.Nonempty)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : HasStatesContraction reg hreg x xTilde xc γ c =
      (0 ≤ γ ∧ Filter.Tendsto c Filter.atTop (𝓝 0) ∧ ∀ k : ℕ, ∀ i ∈ reg,
        ‖xTilde k i - xc‖ ≤ √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) + c k) := rfl
/-- Type-I reduction property: states contraction with `γ < 1` and `0 < α ≤ 1 / LTilde`. -/
def HasTypeIReduction (reg : Finset V) (hreg : reg.Nonempty) (LTilde α : ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : Prop :=
  HasStatesContraction reg hreg x xTilde xc γ c ∧ γ < 1 ∧ 0 < α ∧ α ≤ 1 / LTilde
/-- Definitional formula for `Papers.arxiv_2305_10810.HasTypeIReduction`. -/
theorem hasTypeIReduction_def (reg : Finset V) (hreg : reg.Nonempty) (LTilde α : ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : HasTypeIReduction reg hreg LTilde α x xTilde xc γ c =
      (HasStatesContraction reg hreg x xTilde xc γ c ∧ γ < 1 ∧ 0 < α ∧ α ≤ 1 / LTilde) := rfl
/-- Type-II reduction property: states contraction with `1 ≤ γ`, `γ * (1 - μTilde / LTilde) < 1`,
and `(1 / μTilde) * (1 - 1 / γ) < α ≤ 1 / LTilde`. -/
def HasTypeIIReduction (reg : Finset V) (hreg : reg.Nonempty) (μTilde LTilde α : ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : Prop :=
  HasStatesContraction reg hreg x xTilde xc γ c ∧ 1 ≤ γ ∧
    γ * (1 - μTilde / LTilde) < 1 ∧ (1 / μTilde) * (1 - 1 / γ) < α ∧ α ≤ 1 / LTilde
/-- Definitional formula for `Papers.arxiv_2305_10810.HasTypeIIReduction`. -/
theorem hasTypeIIReduction_def (reg : Finset V) (hreg : reg.Nonempty) (μTilde LTilde α : ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c =
      (HasStatesContraction reg hreg x xTilde xc γ c ∧ 1 ≤ γ ∧
        γ * (1 - μTilde / LTilde) < 1 ∧ (1 / μTilde) * (1 - 1 / γ) < α ∧ α ≤ 1 / LTilde) := rfl
/-- Combined Type-I or Type-II reduction property. -/
def HasReduction (reg : Finset V) (hreg : reg.Nonempty) (μTilde LTilde α : ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : Prop :=
  HasTypeIReduction reg hreg LTilde α x xTilde xc γ c ∨
    HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c
/-- Definitional formula for `Papers.arxiv_2305_10810.HasReduction`. -/
theorem hasReduction_def (reg : Finset V) (hreg : reg.Nonempty) (μTilde LTilde α : ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (xc : EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (c : ℕ → ℝ) : HasReduction reg hreg μTilde LTilde α x xTilde xc γ c =
      (HasTypeIReduction reg hreg LTilde α x xTilde xc γ c ∨
        HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c) := rfl

/-- Equivalence `γ * (1 - μ̃ / L̃) < 1 ↔ γ < 1 / (1 - μ̃ / L̃)` when `0 < μ̃ < L̃`. -/
theorem lt_inv_one_sub_div_iff {μTilde LTilde γ : ℝ} (hμ : 0 < μTilde) (hμL : μTilde < LTilde) :
    γ * (1 - μTilde / LTilde) < 1 ↔ γ < 1 / (1 - μTilde / LTilde) := by
  have hpos : 0 < 1 - μTilde / LTilde := sub_pos.2 ((div_lt_one (hμ.trans hμL)).2 hμL)
  exact (lt_div_iff₀ hpos).symm

section StatesContractionAPI
variable {reg : Finset V} {hreg : reg.Nonempty} {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
  {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}

/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasStatesContraction`. -/
@[simp, grind =]
theorem hasStatesContraction_iff :
    HasStatesContraction reg hreg x xTilde xc γ c ↔
      0 ≤ γ ∧ Filter.Tendsto c Filter.atTop (𝓝 0) ∧ ∀ k : ℕ, ∀ i ∈ reg,
        ‖xTilde k i - xc‖ ≤ √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) + c k := Iff.rfl
/-- Nonnegativity of the contraction factor `γ`. -/
theorem HasStatesContraction.gamma_nonneg (h : HasStatesContraction reg hreg x xTilde xc γ c) :
    0 ≤ γ := h.1
/-- Convergence `c k → 0` of the contraction perturbation sequence. -/
theorem HasStatesContraction.tendsto_zero (h : HasStatesContraction reg hreg x xTilde xc γ c) :
    Filter.Tendsto c Filter.atTop (𝓝 0) := h.2.1
/-- Pointwise contraction inequality for a regular agent `i ∈ reg` at step `k`. -/
theorem HasStatesContraction.bound (h : HasStatesContraction reg hreg x xTilde xc γ c) (k : ℕ)
    {i : V} (hi : i ∈ reg) :
    ‖xTilde k i - xc‖ ≤ √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) + c k := h.2.2 k i hi
/-- Supremum form of the states contraction inequality over `reg`. -/
theorem HasStatesContraction.sup'_bound (h : HasStatesContraction reg hreg x xTilde xc γ c)
    (k : ℕ) : reg.sup' hreg (fun i ↦ ‖xTilde k i - xc‖) ≤
      √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) + c k :=
  Finset.sup'_le hreg _ fun _ hi ↦ h.bound k hi

end StatesContractionAPI

section TypeIAPI
variable {reg : Finset V} {hreg : reg.Nonempty} {LTilde α : ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {c : ℕ → ℝ}

/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasTypeIReduction`. -/
@[simp, grind =]
theorem hasTypeIReduction_iff :
    HasTypeIReduction reg hreg LTilde α x xTilde xc γ c ↔
      HasStatesContraction reg hreg x xTilde xc γ c ∧ γ < 1 ∧ 0 < α ∧ α ≤ 1 / LTilde := Iff.rfl
/-- Extracting `HasStatesContraction` from `HasTypeIReduction`. -/
theorem HasTypeIReduction.hasStatesContraction
    (h : HasTypeIReduction reg hreg LTilde α x xTilde xc γ c) :
    HasStatesContraction reg hreg x xTilde xc γ c := h.1
/-- Under `HasTypeIReduction` and `0 < μTilde`, `convBeta α μTilde * √γ < 1`. -/
theorem HasTypeIReduction.convBeta_mul_sqrt_lt_one
    (h : HasTypeIReduction reg hreg LTilde α x xTilde xc γ c) {μTilde : ℝ} (hμ : 0 < μTilde) :
    convBeta α μTilde * √γ < 1 := by
  have hβ : convBeta α μTilde < 1 := convBeta_lt_one h.2.2.1 hμ
  have hγ : √γ < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using h.2.1)
  nlinarith [convBeta_nonneg α μTilde, Real.sqrt_nonneg γ]

end TypeIAPI

section TypeIIAndReductionAPI
variable {reg : Finset V} {hreg : reg.Nonempty} {μTilde LTilde α : ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {c : ℕ → ℝ}

/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasTypeIIReduction`. -/
@[simp, grind =]
theorem hasTypeIIReduction_iff :
    HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c ↔
      HasStatesContraction reg hreg x xTilde xc γ c ∧ 1 ≤ γ ∧
        γ * (1 - μTilde / LTilde) < 1 ∧ (1 / μTilde) * (1 - 1 / γ) < α ∧ α ≤ 1 / LTilde :=
  Iff.rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasReduction`. -/
@[simp, grind =]
theorem hasReduction_iff :
    HasReduction reg hreg μTilde LTilde α x xTilde xc γ c ↔
      HasTypeIReduction reg hreg LTilde α x xTilde xc γ c ∨
        HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c := Iff.rfl
/-- Extracting `HasStatesContraction` from `HasTypeIIReduction`. -/
theorem HasTypeIIReduction.hasStatesContraction
    (h : HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c) :
    HasStatesContraction reg hreg x xTilde xc γ c := h.1
/-- Step-size positivity `0 < α` from `HasTypeIIReduction` and `0 < μTilde`. -/
theorem HasTypeIIReduction.alpha_pos
    (h : HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c) (hμ : 0 < μTilde) :
    0 < α :=
  (mul_nonneg (one_div_nonneg.2 hμ.le) (sub_nonneg.2
    (div_le_one_of_le₀ h.2.1 (zero_le_one.trans h.2.1)))).trans_lt h.2.2.2.1
/-- Under `HasTypeIIReduction`, `0 < μTilde`, and `μTilde ≤ LTilde`,
`convBeta α μTilde * √γ < 1`. -/
theorem HasTypeIIReduction.convBeta_mul_sqrt_lt_one
    (h : HasTypeIIReduction reg hreg μTilde LTilde α x xTilde xc γ c)
    (hμ : 0 < μTilde) (hμL : μTilde ≤ LTilde) : convBeta α μTilde * √γ < 1 := by
  have hL_pos : 0 < LTilde := one_div_pos.1 ((h.alpha_pos hμ).trans_le h.2.2.2.2)
  have hαμ : α * μTilde ≤ 1 := (mul_le_mul_of_nonneg_right h.2.2.2.2 hμ.le).trans
    ((mul_le_mul_of_nonneg_left hμL (one_div_nonneg.2 hL_pos.le)).trans_eq
      (one_div_mul_cancel hL_pos.ne'))
  have hγ_pos : 0 < γ := zero_lt_one.trans_le h.2.1
  have h1 : 1 - 1 / γ < α * μTilde := by
    have hm := mul_lt_mul_of_pos_left h.2.2.2.1 hμ
    rwa [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul, mul_comm μTilde α] at hm
  have h2 : γ * (1 - α * μTilde) < 1 := by
    have hm := mul_lt_mul_of_pos_left (by linarith : 1 - α * μTilde < 1 / γ) hγ_pos
    rwa [mul_one_div_cancel hγ_pos.ne'] at hm
  exact (sq_lt_sq₀ (mul_nonneg (convBeta_nonneg _ _) (Real.sqrt_nonneg _)) zero_le_one).1
    (by rw [mul_pow, convBeta_sq hαμ, Real.sq_sqrt hγ_pos.le]; nlinarith)
/-- Extracting `HasStatesContraction` from `HasReduction`. -/
theorem HasReduction.hasStatesContraction
    (h : HasReduction reg hreg μTilde LTilde α x xTilde xc γ c) :
    HasStatesContraction reg hreg x xTilde xc γ c := h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)
/-- Step-size positivity `0 < α` from `HasReduction` and `0 < μTilde`. -/
theorem HasReduction.alpha_pos (h : HasReduction reg hreg μTilde LTilde α x xTilde xc γ c)
    (hμ : 0 < μTilde) : 0 < α := h.elim (fun h1 ↦ h1.2.2.1) (fun h2 ↦ h2.alpha_pos hμ)
/-- Step-size upper bound `α ≤ 1 / LTilde` from `HasReduction`. -/
theorem HasReduction.alpha_le_inv (h : HasReduction reg hreg μTilde LTilde α x xTilde xc γ c) :
    α ≤ 1 / LTilde := h.elim (fun h1 ↦ h1.2.2.2) (fun h2 ↦ h2.2.2.2.2)
/-- Under `HasReduction`, `0 < μTilde`, and `μTilde ≤ LTilde`, `convBeta α μTilde * √γ < 1`. -/
theorem HasReduction.convBeta_mul_sqrt_lt_one
    (h : HasReduction reg hreg μTilde LTilde α x xTilde xc γ c)
    (hμ : 0 < μTilde) (hμL : μTilde ≤ LTilde) : convBeta α μTilde * √γ < 1 :=
  h.elim (fun h1 ↦ h1.convBeta_mul_sqrt_lt_one hμ) (fun h2 ↦ h2.convBeta_mul_sqrt_lt_one hμ hμL)

end TypeIIAndReductionAPI
end AlgorithmicFramework

/-! ### Standard averaging operations and weight-matrix lower bounds -/

section AveragingOperations
variable {V : Type*}

section VectorAverages
variable {d : ℕ}

/-- Full-vector convex-combination averaging `full_average` on `S`. -/
def IsFullAverage (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (xTilde : EuclideanSpace ℝ (Fin d)) (w : V → ℝ) : Prop :=
  (∀ j ∈ S, 0 < w j) ∧ ∑ j ∈ S, w j = 1 ∧ xTilde = ∑ j ∈ S, w j • x j
/-- Definitional formula for `Papers.arxiv_2305_10810.IsFullAverage`. -/
theorem isFullAverage_def (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (xTilde : EuclideanSpace ℝ (Fin d)) (w : V → ℝ) :
    IsFullAverage S x xTilde w =
      ((∀ j ∈ S, 0 < w j) ∧ ∑ j ∈ S, w j = 1 ∧ xTilde = ∑ j ∈ S, w j • x j) := rfl

section FullAverageAPI
variable {S : Finset V} {x : V → EuclideanSpace ℝ (Fin d)}
  {xTilde : EuclideanSpace ℝ (Fin d)} {w : V → ℝ}
/-- Equivalence characterization of `Papers.arxiv_2305_10810.IsFullAverage`. -/
@[simp, grind =]
theorem isFullAverage_iff : IsFullAverage S x xTilde w ↔
    (∀ j ∈ S, 0 < w j) ∧ ∑ j ∈ S, w j = 1 ∧ xTilde = ∑ j ∈ S, w j • x j := Iff.rfl
/-- A full-average subset `S` must be nonempty because its weights sum to `1`. -/
theorem IsFullAverage.nonempty (h : IsFullAverage S x xTilde w) : S.Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hs := h.2.1; rw [hne, Finset.sum_empty] at hs; norm_num at hs
/-- Convex-hull norm contraction `‖xTilde - y‖ ≤ S.sup' hS (fun j ↦ ‖x j - y‖)`. -/
theorem IsFullAverage.norm_sub_le_sup' (h : IsFullAverage S x xTilde w) (hS : S.Nonempty)
    (y : EuclideanSpace ℝ (Fin d)) : ‖xTilde - y‖ ≤ S.sup' hS (fun j ↦ ‖x j - y‖) := by
  have hy : y = ∑ j ∈ S, w j • y := by rw [← Finset.sum_smul, h.2.1, one_smul]
  have hsub : xTilde - y = ∑ j ∈ S, w j • (x j - y) := by
    rw [h.2.2]; nth_rw 1 [hy]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (w j) (x j) y).symm
  rw [hsub]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, h.2.1, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (h.1 j hj).le]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ ‖x r - y‖) hj) (h.1 j hj).le
/-- Subset-lifted convex-hull norm bound for `IsFullAverage` when `S ⊆ reg`. -/
theorem IsFullAverage.norm_sub_le_sup'_of_subset (h : IsFullAverage S x xTilde w)
    {reg : Finset V} (hsub : S ⊆ reg) (hreg : reg.Nonempty) (y : EuclideanSpace ℝ (Fin d)) :
    ‖xTilde - y‖ ≤ reg.sup' hreg (fun j ↦ ‖x j - y‖) :=
  (h.norm_sub_le_sup' h.nonempty y).trans
    (Finset.sup'_le h.nonempty _ fun _ hj ↦ Finset.le_sup' (fun r ↦ ‖x r - y‖) (hsub hj))
end FullAverageAPI

/-- Coordinatewise convex-combination averaging `cw_average` on `S ℓ` for each `ℓ : Fin d`. -/
def IsCwAverage (S : Fin d → Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (xTilde : EuclideanSpace ℝ (Fin d)) (w : Fin d → V → ℝ) : Prop :=
  ∀ ℓ : Fin d, (∀ j ∈ S ℓ, 0 < w ℓ j) ∧ ∑ j ∈ S ℓ, w ℓ j = 1 ∧ xTilde ℓ = ∑ j ∈ S ℓ, w ℓ j * x j ℓ
/-- Definitional formula for `Papers.arxiv_2305_10810.IsCwAverage`. -/
theorem isCwAverage_def (S : Fin d → Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (xTilde : EuclideanSpace ℝ (Fin d)) (w : Fin d → V → ℝ) :
    IsCwAverage S x xTilde w = ∀ ℓ : Fin d, (∀ j ∈ S ℓ, 0 < w ℓ j) ∧
      ∑ j ∈ S ℓ, w ℓ j = 1 ∧ xTilde ℓ = ∑ j ∈ S ℓ, w ℓ j * x j ℓ := rfl

section CwAverageAPI
variable {S : Fin d → Finset V} {x : V → EuclideanSpace ℝ (Fin d)}
  {xTilde : EuclideanSpace ℝ (Fin d)} {w : Fin d → V → ℝ}
/-- Equivalence characterization of `Papers.arxiv_2305_10810.IsCwAverage`. -/
@[simp, grind =]
theorem isCwAverage_iff : IsCwAverage S x xTilde w ↔ ∀ ℓ : Fin d,
    (∀ j ∈ S ℓ, 0 < w ℓ j) ∧ ∑ j ∈ S ℓ, w ℓ j = 1 ∧ xTilde ℓ = ∑ j ∈ S ℓ, w ℓ j * x j ℓ := Iff.rfl
/-- Every coordinate subset `S ℓ` in `IsCwAverage` is nonempty. -/
theorem IsCwAverage.nonempty (h : IsCwAverage S x xTilde w) (ℓ : Fin d) : (S ℓ).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hs := (h ℓ).2.1; rw [hne, Finset.sum_empty] at hs; norm_num at hs
/-- Coordinatewise convex-hull distance bound `|xTilde ℓ - y ℓ| ≤ (S ℓ).sup' hS (|x · ℓ - y ℓ|)`. -/
theorem IsCwAverage.abs_sub_le_sup' (h : IsCwAverage S x xTilde w) (ℓ : Fin d)
    (hS : (S ℓ).Nonempty) (y : EuclideanSpace ℝ (Fin d)) :
    |xTilde ℓ - y ℓ| ≤ (S ℓ).sup' hS (fun j ↦ |x j ℓ - y ℓ|) := by
  have hy : y ℓ = ∑ j ∈ S ℓ, w ℓ j * y ℓ := by rw [← Finset.sum_mul, (h ℓ).2.1, one_mul]
  have hsub : xTilde ℓ - y ℓ = ∑ j ∈ S ℓ, w ℓ j * (x j ℓ - y ℓ) := by
    rw [(h ℓ).2.2]; nth_rw 1 [hy]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_sub (w ℓ j) (x j ℓ) (y ℓ)).symm
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, (h ℓ).2.1, one_mul])
  rw [abs_mul, abs_of_nonneg ((h ℓ).1 j hj).le]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ |x r ℓ - y ℓ|) hj) ((h ℓ).1 j hj).le
/-- Coordinatewise convex-hull interval containment for `IsCwAverage`. -/
theorem IsCwAverage.mem_Icc_inf'_sup' (h : IsCwAverage S x xTilde w) (ℓ : Fin d)
    (hS : (S ℓ).Nonempty) :
    xTilde ℓ ∈ Set.Icc ((S ℓ).inf' hS (fun j ↦ x j ℓ)) ((S ℓ).sup' hS (fun j ↦ x j ℓ)) := by
  refine ⟨?_, ?_⟩
  · calc (S ℓ).inf' hS (fun r ↦ x r ℓ)
        = ∑ j ∈ S ℓ, w ℓ j * (S ℓ).inf' hS (fun r ↦ x r ℓ) := by
            rw [← Finset.sum_mul, (h ℓ).2.1, one_mul]
      _ ≤ xTilde ℓ := by rw [(h ℓ).2.2]; exact Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le (fun r ↦ x r ℓ) hj) ((h ℓ).1 j hj).le
  · calc xTilde ℓ = ∑ j ∈ S ℓ, w ℓ j * x j ℓ := (h ℓ).2.2
      _ ≤ ∑ j ∈ S ℓ, w ℓ j * (S ℓ).sup' hS (fun r ↦ x r ℓ) := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ x r ℓ) hj) ((h ℓ).1 j hj).le
      _ = (S ℓ).sup' hS (fun r ↦ x r ℓ) := by rw [← Finset.sum_mul, (h ℓ).2.1, one_mul]
/-- Euclidean norm bound `‖xTilde - y‖ ≤ √d * reg.sup' hreg (fun j ↦ ‖x j - y‖)`. -/
theorem IsCwAverage.norm_sub_le_sqrt_card_mul_sup' (h : IsCwAverage S x xTilde w)
    {reg : Finset V} (hsub : ∀ ℓ : Fin d, S ℓ ⊆ reg) (hreg : reg.Nonempty)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖xTilde - y‖ ≤ √(d : ℝ) * reg.sup' hreg (fun j ↦ ‖x j - y‖) := by
  let M := reg.sup' hreg (fun j ↦ ‖x j - y‖)
  have hM : 0 ≤ M :=
    let ⟨_, hj₀⟩ := hreg; (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖x j - y‖) hj₀)
  have hlinf : linfNorm (xTilde - y) ≤ M := (linfNorm_le_iff hM).2 fun ℓ ↦
    (h.abs_sub_le_sup' ℓ (h.nonempty ℓ) y).trans <| Finset.sup'_le (h.nonempty ℓ) _ fun j hj ↦
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x j - y) ℓ :
        |x j ℓ - y ℓ| ≤ ‖x j - y‖).trans (Finset.le_sup' (fun r ↦ ‖x r - y‖) (hsub ℓ hj))
  exact (norm_le_sqrt_card_mul_linfNorm _).trans
    (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg _))
end CwAverageAPI

/-- Safe-point aggregation `safe_point`: `xTilde` is a full average over `S ∩ reg`. -/
def IsSafePoint [DecidableEq V] (S reg : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (xTilde : EuclideanSpace ℝ (Fin d)) (w : V → ℝ) : Prop := IsFullAverage (S ∩ reg) x xTilde w
/-- Definitional formula for `Papers.arxiv_2305_10810.IsSafePoint`. -/
theorem isSafePoint_def [DecidableEq V] (S reg : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (xTilde : EuclideanSpace ℝ (Fin d)) (w : V → ℝ) :
    IsSafePoint S reg x xTilde w = IsFullAverage (S ∩ reg) x xTilde w := rfl

section SafePointAPI
variable [DecidableEq V] {S reg : Finset V} {x : V → EuclideanSpace ℝ (Fin d)}
  {xTilde : EuclideanSpace ℝ (Fin d)} {w : V → ℝ}
/-- Equivalence characterization of `Papers.arxiv_2305_10810.IsSafePoint`. -/
@[simp, grind =]
theorem isSafePoint_iff : IsSafePoint S reg x xTilde w ↔ IsFullAverage (S ∩ reg) x xTilde w :=
  Iff.rfl
/-- Nonemptiness of `S ∩ reg` for any `IsSafePoint` witness. -/
theorem IsSafePoint.nonempty (h : IsSafePoint S reg x xTilde w) : (S ∩ reg).Nonempty :=
  IsFullAverage.nonempty h
/-- Norm contraction `‖xTilde - y‖ ≤ reg.sup' hreg (fun j ↦ ‖x j - y‖)` for `IsSafePoint`. -/
theorem IsSafePoint.norm_sub_le_sup' (h : IsSafePoint S reg x xTilde w) (hreg : reg.Nonempty)
    (y : EuclideanSpace ℝ (Fin d)) : ‖xTilde - y‖ ≤ reg.sup' hreg (fun j ↦ ‖x j - y‖) :=
  IsFullAverage.norm_sub_le_sup'_of_subset h Finset.inter_subset_right hreg y
end SafePointAPI
end VectorAverages

section WeightBounds

/-- Positive lower bound `0 < ω` on weights `w j` for all `j ∈ S`. -/
def HasWeightLowerBound (ω : ℝ) (S : Finset V) (w : V → ℝ) : Prop := 0 < ω ∧ ∀ j ∈ S, ω ≤ w j
/-- Definitional formula for `Papers.arxiv_2305_10810.HasWeightLowerBound`. -/
theorem hasWeightLowerBound_def (ω : ℝ) (S : Finset V) (w : V → ℝ) :
    HasWeightLowerBound ω S w = (0 < ω ∧ ∀ j ∈ S, ω ≤ w j) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasWeightLowerBound`. -/
@[simp, grind =]
theorem hasWeightLowerBound_iff {ω : ℝ} {S : Finset V} {w : V → ℝ} :
    HasWeightLowerBound ω S w ↔ 0 < ω ∧ ∀ j ∈ S, ω ≤ w j := Iff.rfl

/-- Positive lower bound `0 < ω` on coordinatewise weights `w ℓ j` for all `ℓ` and `j ∈ S ℓ`. -/
def HasCwWeightLowerBound {d : ℕ} (ω : ℝ) (S : Fin d → Finset V) (w : Fin d → V → ℝ) : Prop :=
  0 < ω ∧ ∀ ℓ : Fin d, ∀ j ∈ S ℓ, ω ≤ w ℓ j
/-- Definitional formula for `Papers.arxiv_2305_10810.HasCwWeightLowerBound`. -/
theorem hasCwWeightLowerBound_def {d : ℕ} (ω : ℝ) (S : Fin d → Finset V) (w : Fin d → V → ℝ) :
    HasCwWeightLowerBound ω S w = (0 < ω ∧ ∀ ℓ : Fin d, ∀ j ∈ S ℓ, ω ≤ w ℓ j) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasCwWeightLowerBound`. -/
@[simp, grind =]
theorem hasCwWeightLowerBound_iff {d : ℕ} {ω : ℝ} {S : Fin d → Finset V} {w : Fin d → V → ℝ} :
    HasCwWeightLowerBound ω S w ↔ 0 < ω ∧ ∀ ℓ : Fin d, ∀ j ∈ S ℓ, ω ≤ w ℓ j := Iff.rfl

/-- Uniform positive lower bound `ω > 0` on active weights `w k i j` across `k` and `i ∈ reg`. -/
def SatisfiesAsmWeightMatrices (ω : ℝ) (reg : Finset V) (S : ℕ → V → Finset V)
    (w : ℕ → V → V → ℝ) : Prop := 0 < ω ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ S k i, ω ≤ w k i j
/-- Definitional formula for `Papers.arxiv_2305_10810.SatisfiesAsmWeightMatrices`. -/
theorem satisfiesAsmWeightMatrices_def (ω : ℝ) (reg : Finset V) (S : ℕ → V → Finset V)
    (w : ℕ → V → V → ℝ) : SatisfiesAsmWeightMatrices ω reg S w =
      (0 < ω ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ S k i, ω ≤ w k i j) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.SatisfiesAsmWeightMatrices`. -/
@[simp, grind =]
theorem satisfiesAsmWeightMatrices_iff {ω : ℝ} {reg : Finset V} {S : ℕ → V → Finset V}
    {w : ℕ → V → V → ℝ} : SatisfiesAsmWeightMatrices ω reg S w ↔
      0 < ω ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ S k i, ω ≤ w k i j := Iff.rfl
/-- Extracting the per-step weight lower bound from `SatisfiesAsmWeightMatrices`. -/
theorem SatisfiesAsmWeightMatrices.at_step {ω : ℝ} {reg : Finset V} {S : ℕ → V → Finset V}
    {w : ℕ → V → V → ℝ} (h : SatisfiesAsmWeightMatrices ω reg S w) (k : ℕ) {i : V}
    (hi : i ∈ reg) : HasWeightLowerBound ω (S k i) (w k i) := ⟨h.1, h.2 k i hi⟩

/-- Uniform positive lower bound `ω > 0` on active coordinatewise weights `w k i ℓ j`. -/
def SatisfiesAsmCwWeightMatrices {d : ℕ} (ω : ℝ) (reg : Finset V)
    (S : ℕ → V → Fin d → Finset V) (w : ℕ → V → Fin d → V → ℝ) : Prop :=
  0 < ω ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ ℓ : Fin d, ∀ j ∈ S k i ℓ, ω ≤ w k i ℓ j
/-- Definitional formula for `Papers.arxiv_2305_10810.SatisfiesAsmCwWeightMatrices`. -/
theorem satisfiesAsmCwWeightMatrices_def {d : ℕ} (ω : ℝ) (reg : Finset V)
    (S : ℕ → V → Fin d → Finset V) (w : ℕ → V → Fin d → V → ℝ) :
    SatisfiesAsmCwWeightMatrices ω reg S w =
      (0 < ω ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ ℓ : Fin d, ∀ j ∈ S k i ℓ, ω ≤ w k i ℓ j) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.SatisfiesAsmCwWeightMatrices`. -/
@[simp, grind =]
theorem satisfiesAsmCwWeightMatrices_iff {d : ℕ} {ω : ℝ} {reg : Finset V}
    {S : ℕ → V → Fin d → Finset V} {w : ℕ → V → Fin d → V → ℝ} :
    SatisfiesAsmCwWeightMatrices ω reg S w ↔
      0 < ω ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ ℓ : Fin d, ∀ j ∈ S k i ℓ, ω ≤ w k i ℓ j := Iff.rfl
/-- Extracting the per-step coordinatewise weight bound from `SatisfiesAsmCwWeightMatrices`. -/
theorem SatisfiesAsmCwWeightMatrices.at_step {d : ℕ} {ω : ℝ} {reg : Finset V}
    {S : ℕ → V → Fin d → Finset V} {w : ℕ → V → Fin d → V → ℝ}
    (h : SatisfiesAsmCwWeightMatrices ω reg S w) (k : ℕ) {i : V} (hi : i ∈ reg) :
    HasCwWeightLowerBound ω (S k i) (w k i) := ⟨h.1, h.2 k i hi⟩

end WeightBounds
end AveragingOperations

end Papers.arxiv_2305_10810

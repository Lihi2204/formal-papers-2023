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

public import Papers.arxiv_2305_10810.Convergence
public import Papers.arxiv_2305_10810.GraphRobustness

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Mixing Dynamics, Gradient Bounds, and Approximate Consensus

Approximate consensus analysis for Byzantine-resilient distributed optimization algorithms in the
$\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ framework from Kananart Kuwaranancharoen and
Shreyas Sundaram, *On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
Algorithms* (`arXiv:2305.10810`), covering perturbed mixing dynamics (`HasMixingDynamics`,
`HasUniformPosWeights`), finite-time and asymptotic gradient bounds, threshold-rooted and
uniform-positive-weight consensus bounds, geometric consensus diameter theorems (`consensusDiam`),
and sharpness counterexamples without uniform positive weight lower bounds.

## Main declarations

* `Papers.arxiv_2305_10810.HasMixingDynamics`, `Papers.arxiv_2305_10810.hasMixingDynamics_def`,
  `Papers.arxiv_2305_10810.hasMixingDynamics_iff`,
  `Papers.arxiv_2305_10810.HasUniformPosWeights`,
  `Papers.arxiv_2305_10810.hasUniformPosWeights_def`,
  `Papers.arxiv_2305_10810.hasUniformPosWeights_iff`
* `Papers.arxiv_2305_10810.linfNorm_gradient_le_of_contraction`,
  `Papers.arxiv_2305_10810.sup'_linfNorm_gradient_le_of_contraction`,
  `Papers.arxiv_2305_10810.linfNorm_gradient_le_expanded`,
  `Papers.arxiv_2305_10810.isBoundedUnder_linfNorm_gradient_of_hasReduction`,
  `Papers.arxiv_2305_10810.limsup_linfNorm_gradient_le_of_hasReduction`
* `Papers.arxiv_2305_10810.exists_consensus_bound_of_thresholdRooted`,
  `Papers.arxiv_2305_10810.exists_limsup_consensus_of_thresholdRooted`,
  `Papers.arxiv_2305_10810.exists_consensus_bound_of_mixing`,
  `Papers.arxiv_2305_10810.exists_limsup_consensus_of_mixing`
* `Papers.arxiv_2305_10810.exists_limsup_consensusDiam_of_thresholdRooted`,
  `Papers.arxiv_2305_10810.exists_limsup_consensusDiam_of_hasReduction`,
  `Papers.arxiv_2305_10810.thm_consensus_of_thresholdRooted`,
  `Papers.arxiv_2305_10810.thm_consensus_bound_of_thresholdRooted`,
  `Papers.arxiv_2305_10810.thm_consensus`, `Papers.arxiv_2305_10810.thm_consensus_bound`
* `Papers.arxiv_2305_10810.exists_counterexample_prop_consensus_stronglyConvex`,
  `Papers.arxiv_2305_10810.exists_counterexample_prop_consensus_without_weight_lb`,
  `Papers.arxiv_2305_10810.exists_counterexample_thm_consensus_uniform_without_weight_lb`

## Source correspondence

* `contents/sec-main_results.tex`: `\label{def: mixing}`,
  `\label{eqn: cor approx consensus}`.
* `contents/appx-proof_cons.tex`: `\label{lem: grad bound}`,
  `\label{appx-prop: consensus}`.

## Formalization Notes

* Applying Cao–Morse–Anderson (2008) in `\label{def: mixing}`, and `\label{thm: consensus}`
  requires a uniform positive lower
  bound `ω > 0` on diagonal and active mixing weights (`thresholdGraph ω` repeated joint
  rootedness, or `HasUniformPosWeights`), as stated in `\label{asm: weight matrices}` for concrete
  algorithms. `exists_counterexample_prop_consensus_stronglyConvex` and
  `exists_counterexample_prop_consensus_without_weight_lb` refute the literal statements of
  `\label{prop: consensus}` and `\label{appx-prop: consensus}` when `ω > 0` is omitted, while
  `exists_counterexample_thm_consensus_uniform_without_weight_lb` refutes `\label{thm: consensus}`
  under `W`-only (topology-determined) constants `(ρ, λ)` independent of `(α, f)`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Asymptotics InnerProductSpace Matrix

namespace Papers.arxiv_2305_10810

/-! ### 1. Mixing dynamics and uniform positive weight bounds -/

section MixingDefinitions
variable {V : Type*} {d : ℕ}

/-- Uniform positive lower bound `ω > 0` on all diagonal entries and all nonzero entries of `W`. -/
def HasUniformPosWeights (reg : Finset V) (ω : ℝ)
    (W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ) : Prop :=
  0 < ω ∧ (∀ ℓ : Fin d, ∀ k : ℕ, ∀ i : {v : V // v ∈ reg}, ω ≤ W ℓ k i i) ∧
    (∀ ℓ : Fin d, ∀ k : ℕ, ∀ i j : {v : V // v ∈ reg}, W ℓ k i j = 0 ∨ ω ≤ W ℓ k i j)
/-- Definitional formula for `Papers.arxiv_2305_10810.HasUniformPosWeights`. -/
theorem hasUniformPosWeights_def (reg : Finset V) (ω : ℝ)
    (W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ) :
    HasUniformPosWeights reg ω W =
      (0 < ω ∧ (∀ ℓ : Fin d, ∀ k : ℕ, ∀ i : {v : V // v ∈ reg}, ω ≤ W ℓ k i i) ∧
        (∀ ℓ : Fin d, ∀ k : ℕ, ∀ i j : {v : V // v ∈ reg}, W ℓ k i j = 0 ∨ ω ≤ W ℓ k i j)) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasUniformPosWeights`. -/
@[simp, grind =] theorem hasUniformPosWeights_iff {reg : Finset V} {ω : ℝ}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ} :
    HasUniformPosWeights reg ω W ↔
      0 < ω ∧ (∀ ℓ : Fin d, ∀ k : ℕ, ∀ i : {v : V // v ∈ reg}, ω ≤ W ℓ k i i) ∧
        (∀ ℓ : Fin d, ∀ k : ℕ, ∀ i j : {v : V // v ∈ reg}, W ℓ k i j = 0 ∨ ω ≤ W ℓ k i j) := Iff.rfl

namespace HasUniformPosWeights
variable {reg : Finset V} {ω : ℝ}
  {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
/-- Positivity of the uniform weight lower bound `ω`. -/
theorem omega_pos (h : HasUniformPosWeights reg ω W) : 0 < ω := h.1
/-- Uniform positive lower bound on diagonal entries `W ℓ k i i`. -/
theorem diag_le (h : HasUniformPosWeights reg ω W) (ℓ : Fin d) (k : ℕ) (i : {v : V // v ∈ reg}) :
    ω ≤ W ℓ k i i := h.2.1 ℓ k i
/-- Every entry `W ℓ k i j` is either zero or at least `ω`. -/
theorem entry_zero_or_ge (h : HasUniformPosWeights reg ω W) (ℓ : Fin d) (k : ℕ)
    (i j : {v : V // v ∈ reg}) : W ℓ k i j = 0 ∨ ω ≤ W ℓ k i j := h.2.2 ℓ k i j
end HasUniformPosWeights

section WithDecidableEq
variable [DecidableEq V]

/-- The `({W ℓ k}, G)`-mixing dynamics property on a regular agent set `reg`: `0 ≤ G`, each `W ℓ k`
is row-stochastic on `{v // v ∈ reg}`, each coordinate evolves by perturbed mixing, each
`k ↦ stochasticGraph (W ℓ k)` is repeatedly jointly rooted, and for every `i ∈ reg` the gradient
`ℓ_∞`-norm sequence is eventually bounded above with `limsup ≤ G`. -/
def HasMixingDynamics (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ) (G : ℝ) : Prop :=
  0 ≤ G ∧ (∀ ℓ : Fin d, ∀ k : ℕ, W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg}) ∧
    (∀ k : ℕ, ∀ ℓ : Fin d, ∀ i : {v : V // v ∈ reg},
      x (k + 1) i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ x k j.1 ℓ)) i -
        α k * gradient (f i.1) (xTilde k i.1) ℓ) ∧
    (∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) ∧
    (∀ i ∈ reg, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) ∧
      Filter.limsup (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) Filter.atTop ≤ G)
/-- Definitional formula for `Papers.arxiv_2305_10810.HasMixingDynamics`. -/
theorem hasMixingDynamics_def (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ) (G : ℝ) :
    HasMixingDynamics reg f α x xTilde W G =
      (0 ≤ G ∧ (∀ ℓ : Fin d, ∀ k : ℕ, W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg}) ∧
        (∀ k : ℕ, ∀ ℓ : Fin d, ∀ i : {v : V // v ∈ reg},
          x (k + 1) i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ x k j.1 ℓ)) i -
            α k * gradient (f i.1) (xTilde k i.1) ℓ) ∧
        (∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) ∧
        (∀ i ∈ reg, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
            (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) ∧
          Filter.limsup (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) Filter.atTop ≤ G)) := rfl
/-- Equivalence characterization of `Papers.arxiv_2305_10810.HasMixingDynamics`. -/
@[simp, grind =] theorem hasMixingDynamics_iff {reg : Finset V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ} {G : ℝ} :
    HasMixingDynamics reg f α x xTilde W G ↔
      0 ≤ G ∧ (∀ ℓ : Fin d, ∀ k : ℕ, W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg}) ∧
        (∀ k : ℕ, ∀ ℓ : Fin d, ∀ i : {v : V // v ∈ reg},
          x (k + 1) i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ x k j.1 ℓ)) i -
            α k * gradient (f i.1) (xTilde k i.1) ℓ) ∧
        (∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) ∧
        (∀ i ∈ reg, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
            (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) ∧
          Filter.limsup (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) Filter.atTop ≤ G) :=
  Iff.rfl

namespace HasMixingDynamics
variable {reg : Finset V} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
  {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ} {G : ℝ}
/-- Nonnegativity of the asymptotic gradient bound `G`. -/
theorem gradBound_nonneg (h : HasMixingDynamics reg f α x xTilde W G) : 0 ≤ G := h.1
/-- Each mixing matrix `W ℓ k` is row-stochastic. -/
theorem rowStochastic (h : HasMixingDynamics reg f α x xTilde W G) (ℓ : Fin d) (k : ℕ) :
    W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg} := h.2.1 ℓ k
/-- Coordinatewise perturbed mixing update for each regular agent `i` at step `k`. -/
theorem step_eq (h : HasMixingDynamics reg f α x xTilde W G) (k : ℕ) (ℓ : Fin d)
    (i : {v : V // v ∈ reg}) :
    x (k + 1) i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ x k j.1 ℓ)) i -
      α k * gradient (f i.1) (xTilde k i.1) ℓ := h.2.2.1 k ℓ i
/-- Repeated joint rootedness of `k ↦ stochasticGraph (W ℓ k)` for each coordinate `ℓ`. -/
theorem repeatedlyJointlyRooted (h : HasMixingDynamics reg f α x xTilde W G) (ℓ : Fin d) :
    IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k)) := h.2.2.2.1 ℓ
/-- Eventual upper boundedness of `k ↦ linfNorm (gradient (f i) (xTilde k i))` for `i ∈ reg`. -/
theorem isBoundedUnder_grad (h : HasMixingDynamics reg f α x xTilde W G) {i : V} (hi : i ∈ reg) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) := (h.2.2.2.2 i hi).1
/-- Asymptotic `limsup` bound `limsup_k linfNorm (gradient (f i) (xTilde k i)) ≤ G` for `i ∈ reg`.
-/
theorem limsup_grad_le (h : HasMixingDynamics reg f α x xTilde W G) {i : V} (hi : i ∈ reg) :
    Filter.limsup (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) Filter.atTop ≤ G :=
  (h.2.2.2.2 i hi).2
end HasMixingDynamics
end WithDecidableEq
end MixingDefinitions

/-! ### 2. Gradient bounds from contraction and reduction -/

section GradientBound

private lemma limsup_le_of_linear_bound {g u v : ℕ → ℝ} {a b d₀ U V : ℝ}
    (hg_nn : ∀ k, 0 ≤ g k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ k, g k ≤ a * u k + b * v k + d₀)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hv_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v)
    (hu : Filter.limsup u Filter.atTop ≤ U) (hv : Filter.limsup v Filter.atTop ≤ V) :
    Filter.limsup g Filter.atTop ≤ a * U + b * V + d₀ := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall hg_nn)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev₁ := Filter.eventually_lt_of_limsup_lt
    (hu.trans_lt (lt_add_of_pos_right U (by positivity : 0 < (ε / 2) / (a + 1)))) hu_bdd
  have hev₂ := Filter.eventually_lt_of_limsup_lt
    (hv.trans_lt (lt_add_of_pos_right V (by positivity : 0 < (ε / 2) / (b + 1)))) hv_bdd
  have haε : a * ((ε / 2) / (a + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hbε : b * ((ε / 2) / (b + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine Filter.limsup_le_of_le hcobdd ((hev₁.and hev₂).mono fun k ⟨hk₁, hk₂⟩ ↦ ?_)
  linarith [hle k, mul_le_mul_of_nonneg_left hk₁.le ha, mul_le_mul_of_nonneg_left hk₂.le hb]

variable {V : Type*} {d : ℕ}

/-- Pointwise $\ell_\infty$ gradient bound from strong convexity/smoothness and states contraction.
-/
theorem linfNorm_gradient_le_of_contraction {reg : Finset V} (hreg : reg.Nonempty)
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f)
    (hcont : HasStatesContraction reg hreg x xTilde xc γ c) (k : ℕ) {i : V} (hi : i ∈ reg) :
    linfNorm (gradient (f i) (xTilde k i)) ≤
      maxLip reg hreg L * √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) +
        maxLip reg hreg L * c k + centerRadius reg hreg xc (localMin f) * maxLip reg hreg L := by
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  have hfi := satisfiesAsmConvex_iff.1 hconv i hi
  have hLTilde_nn : 0 ≤ LTilde :=
    (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
  have htri : ‖xTilde k i - localMin f i‖ ≤ ‖xTilde k i - xc‖ + ‖xc - localMin f i‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (xTilde k i - xc) (xc - localMin f i)
  have hdist : ‖xTilde k i - localMin f i‖ ≤
      √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) + c k + rc :=
    htri.trans (add_le_add (hcont.bound k hi) (norm_sub_le_centerRadius hreg xc (localMin f) hi))
  have hgrad_l2 : ‖gradient (f i) (xTilde k i)‖ ≤ LTilde * ‖xTilde k i - localMin f i‖ := by
    have hlip := hfi.lipschitz_grad (xTilde k i) (localMin f i)
    rw [gradient_localMin_eq_zero hconv hi, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right (le_maxLip hreg L hi) (norm_nonneg _))
  exact (linfNorm_le_norm _).trans (hgrad_l2.trans
    ((mul_le_mul_of_nonneg_left hdist hLTilde_nn).trans_eq (by ring)))

/-- Supremum form of `linfNorm_gradient_le_of_contraction` over all `i ∈ reg`. -/
theorem sup'_linfNorm_gradient_le_of_contraction {reg : Finset V} (hreg : reg.Nonempty)
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f)
    (hcont : HasStatesContraction reg hreg x xTilde xc γ c) (k : ℕ) :
    reg.sup' hreg (fun i ↦ linfNorm (gradient (f i) (xTilde k i))) ≤
      maxLip reg hreg L * √γ * reg.sup' hreg (fun j ↦ ‖x k j - xc‖) +
        maxLip reg hreg L * c k + centerRadius reg hreg xc (localMin f) * maxLip reg hreg L :=
  Finset.sup'_le hreg _ fun _ hi ↦ linfNorm_gradient_le_of_contraction hreg hconv hcont k hi

section ExpandedAndAsymptotic
variable [NeZero d] {reg : Finset V}
  {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
  {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
  {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}

/-- Unrolled finite-time $\ell_\infty$ gradient bound substituting the contraction state recursion
under `SatisfiesAsmConvex`, `IsRedGrafGradStep`, `HasStatesContraction`, and `0 < α ≤ 1 / LTilde`.
-/
theorem linfNorm_gradient_le_expanded (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hcont : HasStatesContraction reg hreg x xTilde xc γ c)
    (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L) (k : ℕ) {i : V} (hi : i ∈ reg) :
    linfNorm (gradient (f i) (xTilde k i)) ≤
      maxLip reg hreg L * √γ *
        ((convBeta α (minStrongConvex reg hreg μ) * √γ) ^ k * reg.sup' hreg (fun s ↦ ‖x 0 s - xc‖) +
          convBeta α (minStrongConvex reg hreg μ) *
            ∑ s ∈ Finset.range k,
              (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s * c (k - s - 1) +
          centerRadius reg hreg xc (localMin f) * √(α * maxLip reg hreg L) *
            ∑ s ∈ Finset.range k, (convBeta α (minStrongConvex reg hreg μ) * √γ) ^ s) +
        maxLip reg hreg L * c k + centerRadius reg hreg xc (localMin f) * maxLip reg hreg L := by
  have hL_nn : 0 ≤ maxLip reg hreg L * √γ :=
    mul_nonneg (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
      (Real.sqrt_nonneg _)
  exact (linfNorm_gradient_le_of_contraction hreg hconv hcont k hi).trans
    (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left
        (sup'_norm_sub_center_le_of_contraction hreg hconv hgrad hcont hα0 hαL k) hL_nn) _) _)

/-- Under `SatisfiesAsmConvex`, `IsRedGrafGradStep`, and `HasReduction`, each regular agent's
gradient $\ell_\infty$-norm `k ↦ linfNorm (gradient (f i) (xTilde k i))` (`i ∈ reg`) is bounded
above at infinity. -/
theorem isBoundedUnder_linfNorm_gradient_of_hasReduction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) {i : V} (hi : i ∈ reg) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) := by
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  have hL_nn : 0 ≤ LTilde :=
    (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
  obtain ⟨M₁, hM₁⟩ := isBoundedUnder_sup'_norm_sub_center_of_hasReduction hreg hconv hgrad hred
  obtain ⟨M₂, hM₂⟩ := hred.hasStatesContraction.tendsto_zero.isBoundedUnder_le
  rw [Filter.eventually_map] at hM₁ hM₂
  refine ⟨LTilde * √γ * M₁ + LTilde * M₂ + rc * LTilde,
    Filter.eventually_map.2 ((hM₁.and hM₂).mono fun k ⟨hk₁, hk₂⟩ ↦ ?_)⟩
  refine (linfNorm_gradient_le_of_contraction hreg hconv hred.hasStatesContraction k hi).trans ?_
  linarith [mul_le_mul_of_nonneg_left hk₁ (mul_nonneg hL_nn (Real.sqrt_nonneg γ)),
    mul_le_mul_of_nonneg_left hk₂ hL_nn]

/-- Asymptotic `limsup` bound on `linfNorm (gradient (f i) (xTilde k i))` (`i ∈ reg`) under
`SatisfiesAsmConvex`, `IsRedGrafGradStep`, and `HasReduction`. -/
theorem limsup_linfNorm_gradient_le_of_hasReduction (hreg : reg.Nonempty)
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c) {i : V} (hi : i ∈ reg) :
    Filter.limsup (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) Filter.atTop ≤
      centerRadius reg hreg xc (localMin f) * maxLip reg hreg L *
        (1 + √(α * γ * maxLip reg hreg L) /
          (1 - convBeta α (minStrongConvex reg hreg μ) * √γ)) := by
  set LTilde := maxLip reg hreg L
  have hL_nn : 0 ≤ LTilde :=
    (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
  have hsq : √γ * √(α * LTilde) = √(α * γ * LTilde) := by
    rw [← Real.sqrt_mul hred.hasStatesContraction.gamma_nonneg]; congr 1; ring
  refine (limsup_le_of_linear_bound (fun _ ↦ linfNorm_nonneg _)
    (mul_nonneg hL_nn (Real.sqrt_nonneg γ)) hL_nn
    (fun k ↦ linfNorm_gradient_le_of_contraction hreg hconv hred.hasStatesContraction k hi)
    (isBoundedUnder_sup'_norm_sub_center_of_hasReduction hreg hconv hgrad hred)
    hred.hasStatesContraction.tendsto_zero.isBoundedUnder_le
    (limsup_sup'_norm_sub_center_le_convRadius hreg hconv hgrad hred)
    hred.hasStatesContraction.tendsto_zero.limsup_eq.le).trans_eq ?_
  rw [convRadius_def]
  calc LTilde * √γ * (centerRadius reg hreg xc (localMin f) * √(α * LTilde) /
          (1 - convBeta α (minStrongConvex reg hreg μ) * √γ)) + LTilde * 0 +
          centerRadius reg hreg xc (localMin f) * LTilde
      = centerRadius reg hreg xc (localMin f) * LTilde *
          (1 + (√γ * √(α * LTilde)) /
            (1 - convBeta α (minStrongConvex reg hreg μ) * √γ)) := by ring
    _ = _ := by rw [hsq]

end ExpandedAndAsymptotic
end GradientBound

/-! ### 3. Approximate consensus under mixing dynamics -/

section ConsensusProposition

private lemma mixing_expand_vec {U : Type*} [Fintype U] [DecidableEq U]
    (W : ℕ → Matrix U U ℝ) (α : ℕ → ℝ) (z g : ℕ → U → ℝ)
    (hstep : ∀ k : ℕ, z (k + 1) = W k *ᵥ z k - α k • g k) (k : ℕ) :
    z k = transitionProd W 0 k *ᵥ z 0 -
      ∑ s ∈ Finset.range k, α s • (transitionProd W (s + 1) (k - s - 1) *ᵥ g s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k, ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec, show W k * transitionProd W 0 k =
      transitionProd W 0 (k + 1) by simp, Finset.sum_range_succ,
      show k + 1 - k - 1 = 0 by omega, transitionProd_zero, Matrix.one_mulVec, sub_sub]
    congr 1; rw [Matrix.mulVec_sum]; congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have := Finset.mem_range.1 hs
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, show k + 1 - s - 1 = (k - s - 1) + 1 by omega,
      transitionProd_succ, show s + 1 + (k - s - 1) = k by omega]

private lemma abs_sum_mul_le_of_l1 {U : Type*} [Fintype U] [Nonempty U] {a b : U → ℝ} {B M : ℝ}
    (ha : ∑ j : U, |a j| ≤ B) (hb : ∀ j : U, |b j| ≤ M) :
    |∑ j : U, a j * b j| ≤ B * M := by
  let j₀ : U := Classical.arbitrary U
  calc |∑ j : U, a j * b j|
      ≤ ∑ j : U, |a j| * |b j| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ (∑ j : U, |a j|) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
    _ ≤ B * M := mul_le_mul_of_nonneg_right ha ((abs_nonneg (b j₀)).trans (hb j₀))

private lemma vec_sub_ergodic_avg_abs_le {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {W : ℕ → Matrix U U ℝ} {q : ℕ → U → ℝ} {ρ' lam : ℝ}
    (hq_prod : ∀ s n, q (s + n) ᵥ* transitionProd W s n = q s)
    (hbound : ∀ s n i, ∑ j : U, |transitionProd W s n i j - q s j| ≤ ρ' * lam ^ n)
    {α : ℝ} (hα : 0 ≤ α) {z g : ℕ → U → ℝ} (hstep : ∀ k : ℕ, z (k + 1) = W k *ᵥ z k - α • g k)
    {M₀ : ℝ} {Mg : ℕ → ℝ} (hM₀ : ∀ j : U, |z 0 j| ≤ M₀) (hMg : ∀ s j, |g s j| ≤ Mg s)
    (k : ℕ) (i : U) :
    |z k i - dotProduct (q k) (z k)| ≤
      ρ' * lam ^ k * M₀ + α * ρ' * ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * Mg s := by
  have hexp := mixing_expand_vec W (fun _ ↦ α) z g hstep k
  have hdiff : z k i - dotProduct (q k) (z k) =
      (∑ j : U, (transitionProd W 0 k i j - q 0 j) * z 0 j) -
        ∑ s ∈ Finset.range k,
          α * ∑ j : U, (transitionProd W (s + 1) (k - s - 1) i j - q (s + 1) j) * g s j := by
    have hq_exp : dotProduct (q k) (z k) =
        dotProduct (q 0) (z 0) - ∑ s ∈ Finset.range k, α * dotProduct (q (s + 1)) (g s) := by
      rw [hexp, dotProduct_sub, Matrix.dotProduct_mulVec, show q k ᵥ* transitionProd W 0 k = q 0 by
        simpa using hq_prod 0 k, dotProduct_sum]; congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have := Finset.mem_range.1 hs
      rw [dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
        show q k ᵥ* transitionProd W (s + 1) (k - s - 1) = q (s + 1) by
          simpa [show s + 1 + (k - s - 1) = k by omega] using hq_prod (s + 1) (k - s - 1)]
    have hzi : z k i = (transitionProd W 0 k *ᵥ z 0) i -
        ∑ s ∈ Finset.range k, α * (transitionProd W (s + 1) (k - s - 1) *ᵥ g s) i := by
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hexp i
    rw [hzi, hq_exp, sub_sub_sub_comm]; congr 1
    · simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_sub]; congr 1
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have hs_le : |∑ s ∈ Finset.range k,
        α * ∑ j : U, (transitionProd W (s + 1) (k - s - 1) i j - q (s + 1) j) * g s j| ≤
      α * ρ' * ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * Mg s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    rw [abs_mul, abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left (abs_sum_mul_le_of_l1 (hbound (s + 1) (k - s - 1) i) (hMg s))
      hα).trans_eq (by ring)
  rw [hdiff]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_mul_le_of_l1 (hbound 0 k i) hM₀) hs_le)

private lemma isBoundedUnder_le_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g : ι → ℕ → ℝ} (hg : ∀ r ∈ s, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (g r)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ s.sup' hs (fun r ↦ g r k)) := by
  classical
  have hM : ∀ r : {x // x ∈ s}, ∃ M N, ∀ k ≥ N, g r.1 k ≤ M := fun r ↦ by
    rcases hg r.1 r.2 with ⟨M, hM⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM; exact ⟨M, hM⟩
  let M_ : {x // x ∈ s} → ℝ := fun r ↦ (hM r).choose
  let N_ : {x // x ∈ s} → ℕ := fun r ↦ (hM r).choose_spec.choose
  have hne : (Finset.univ : Finset {x // x ∈ s}).Nonempty :=
    ⟨⟨hs.choose, hs.choose_spec⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.sup' hne M_, Filter.eventually_map.2 (Filter.eventually_atTop.2
    ⟨Finset.univ.sup' hne N_, fun k hk ↦ Finset.sup'_le hs _ fun r hr ↦ ?_⟩)⟩
  let r' : {x // x ∈ s} := ⟨r, hr⟩
  have hN_le := (Finset.le_sup' N_ (Finset.mem_univ r')).trans hk
  exact ((hM r').choose_spec.choose_spec k hN_le).trans (Finset.le_sup' M_ (Finset.mem_univ r'))

private lemma limsup_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g : ι → ℕ → ℝ} {G : ℝ} (hnn : ∀ r ∈ s, ∀ k, 0 ≤ g r k)
    (hbdd : ∀ r ∈ s, Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (g r))
    (hlim : ∀ r ∈ s, Filter.limsup (g r) Filter.atTop ≤ G) :
    Filter.limsup (fun k ↦ s.sup' hs (fun r ↦ g r k)) Filter.atTop ≤ G := by
  classical
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ s.sup' hs (fun r ↦ g r k)) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun k ↦
        (hnn hs.choose hs.choose_spec k).trans (Finset.le_sup' (fun r ↦ g r k) hs.choose_spec))⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_all : ∀ᶠ k in Filter.atTop, ∀ r ∈ s, g r k ≤ G + ε :=
    Filter.eventually_all_finset s |>.2 fun r hr ↦
      (Filter.eventually_lt_of_limsup_lt
        ((hlim r hr).trans_lt (lt_add_of_pos_right G hε)) (hbdd r hr)).mono fun _ h ↦ h.le
  exact Filter.limsup_le_of_le hcobdd (hev_all.mono fun k hk ↦ Finset.sup'_le hs _ hk)

private lemma sum_pow_sub_one_le_inv_sub {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (k : ℕ) :
    ∑ s ∈ Finset.range k, lam ^ (k - s - 1) ≤ 1 / (1 - lam) := by
  have hrefl : ∑ s ∈ Finset.range k, lam ^ (k - s - 1) = ∑ s ∈ Finset.range k, lam ^ s := by
    rw [← Finset.sum_range_reflect (fun s ↦ lam ^ s) k]
    exact Finset.sum_congr rfl fun s hs ↦ by have := Finset.mem_range.1 hs; congr 1; omega
  rw [hrefl, le_div_iff₀ (sub_pos.2 hlam1)]
  nlinarith [geom_sum_mul lam k, pow_nonneg hlam0 k]

private lemma isBoundedUnder_le_geom_conv_range {a : ℕ → ℝ} {lam : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * a s) := by
  rcases ha_bdd with ⟨M₀, hM₀⟩
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM₀; rcases hM₀ with ⟨N, hN⟩
  let M : ℝ := max (max M₀ 0) (∑ j ∈ Finset.range N, a j)
  have hM0 : 0 ≤ M := (le_max_right M₀ 0).trans (le_max_left _ _)
  have haM : ∀ s : ℕ, a s ≤ M := fun s ↦ by
    by_cases hs : N ≤ s
    · exact (hN s hs).trans ((le_max_left M₀ 0).trans (le_max_left _ _))
    · push Not at hs
      exact (Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_range.2 hs)).trans
        (le_max_right _ _)
  refine ⟨M / (1 - lam), Filter.eventually_map.2 (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  exact ((Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (haM s)
    (pow_nonneg hlam0 _)).trans_eq (Finset.sum_mul _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_right (sum_pow_sub_one_le_inv_sub hlam0 hlam1 k) hM0).trans_eq (by ring))

private lemma limsup_geom_conv_range_le {a : ℕ → ℝ} {lam G : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a)
    (ha_lim : Filter.limsup a Filter.atTop ≤ G) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Filter.limsup (fun k : ℕ ↦ ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * a s) Filter.atTop ≤
      G / (1 - lam) := by
  have h1 : 0 < 1 - lam := sub_pos.2 hlam1
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * a s) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun k ↦
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hlam0 _) (ha_nn s))⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := (ε / 2) * (1 - lam)
  let b : ℕ → ℝ := fun s ↦ max (a s - (G + δ)) 0
  have hb0 : Filter.Tendsto b Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((Filter.eventually_lt_of_limsup_lt
      (ha_lim.trans_lt (lt_add_of_pos_right G (by positivity : 0 < δ))) ha_bdd).mono fun s hs ↦
      (max_eq_right (sub_nonpos.2 hs.le)).symm)
  let convB : ℕ → ℝ := fun k ↦ ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * b s
  have hconvB_shift : Filter.Tendsto (fun m : ℕ ↦ convB (m + 1)) Filter.atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ convB (m + 1)) = cauchyConv b (fun s ↦ lam ^ s) := by
      ext m; rw [cauchyConv_def]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [show m + 1 - s - 1 = m - s by omega, mul_comm]
    rw [heq]
    have hgeom := hasSum_geometric_of_lt_one hlam0 hlam1
    exact tendsto_cauchyConv_zero_of_nonneg hb0 (fun s ↦ pow_nonneg hlam0 s)
      (hgeom.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hconvB := (Filter.tendsto_add_atTop_iff_nat (f := convB) 1).1 hconvB_shift
  have hGδ : 0 ≤ G + δ := by
    have hG0 : 0 ≤ Filter.limsup a Filter.atTop :=
      Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall ha_nn) ha_bdd
    linarith [show 0 < δ by positivity]
  refine Filter.limsup_le_of_le hcobdd
    ((hconvB.eventually (Iic_mem_nhds (by positivity : 0 < ε / 2))).mono fun k hk ↦ ?_)
  have hstep : ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * a s ≤
      (∑ s ∈ Finset.range k, lam ^ (k - s - 1)) * (G + δ) + convB k := by
    have hle : ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * a s ≤
        ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * ((G + δ) + b s) :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (by dsimp only [b]; linarith [le_max_left (a s - (G + δ)) 0]) (pow_nonneg hlam0 _)
    exact hle.trans_eq (by simp only [convB, mul_add, Finset.sum_add_distrib, Finset.sum_mul])
  have hgeom := (mul_le_mul_of_nonneg_right (sum_pow_sub_one_le_inv_sub hlam0 hlam1 k)
    hGδ).trans_eq (show (1 / (1 - lam)) * (G + δ) = G / (1 - lam) + ε / 2 by
      dsimp only [δ]; field_simp [h1.ne'])
  linarith

private lemma thresholdRooted_of_hasUniformPosWeights {V : Type*} {d : ℕ} {reg : Finset V} {ω : ℝ}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
    (hpos : HasUniformPosWeights reg ω W)
    (hRJR : ∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) :
    ∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k)) := fun ℓ ↦ by
  have heq : (fun k ↦ stochasticGraph (W ℓ k)) = fun k ↦ thresholdGraph ω (W ℓ k) := by
    ext k i j; simp only [stochasticGraph_adj, thresholdGraph_adj]
    exact ⟨fun hne ↦ (hpos.entry_zero_or_ge ℓ k j i).resolve_left hne,
      fun hge ↦ (hpos.omega_pos.trans_le hge).ne'⟩
  exact heq ▸ hRJR ℓ

variable {V : Type*} [DecidableEq V] {d : ℕ}

private lemma consensus_bound_of_ergodic_data {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α G ρ' lam : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
    {q : Fin d → ℕ → {v : V // v ∈ reg} → ℝ}
    (hρ'_nn : 0 ≤ ρ') (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hq_prod : ∀ ℓ s n, q ℓ (s + n) ᵥ* transitionProd (W ℓ) s n = q ℓ s)
    (hbound : ∀ ℓ s n (i : {v : V // v ∈ reg}),
      ∑ j : {v : V // v ∈ reg}, |transitionProd (W ℓ) s n i j - q ℓ s j| ≤ ρ' * lam ^ n)
    (hα : 0 ≤ α) (hmix : HasMixingDynamics reg f (fun _ ↦ α) x xTilde W G) :
    (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg,
      ‖x k i - x k j‖ ≤ (2 * ρ') * √(d : ℝ) *
        (lam ^ k * reg.sup' hreg (fun r ↦ linfNorm (x 0 r)) +
          α * ∑ s ∈ Finset.range k,
            lam ^ (k - s - 1) * reg.sup' hreg (fun r ↦ linfNorm (gradient (f r) (xTilde s r))))) ∧
    (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
      (α * (2 * ρ') * G * √(d : ℝ)) / (1 - lam)) := by
  have : Nonempty ↥reg := ⟨⟨hreg.choose, hreg.choose_spec⟩⟩
  let M₀ : ℝ := reg.sup' hreg (fun r ↦ linfNorm (x 0 r))
  let Mg : ℕ → ℝ := fun s ↦ reg.sup' hreg (fun r ↦ linfNorm (gradient (f r) (xTilde s r)))
  have hM₀_nn : 0 ≤ M₀ :=
    (linfNorm_nonneg _).trans (Finset.le_sup' (fun r ↦ linfNorm (x 0 r)) hreg.choose_spec)
  have hMg_nn : ∀ s, 0 ≤ Mg s := fun s ↦ (linfNorm_nonneg _).trans
    (Finset.le_sup' (fun r ↦ linfNorm (gradient (f r) (xTilde s r))) hreg.choose_spec)
  let B : ℕ → ℝ := fun k ↦ ρ' * (lam ^ k * M₀ + α * ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * Mg s)
  have hB_nn : ∀ k, 0 ≤ B k := fun k ↦
    mul_nonneg hρ'_nn (add_nonneg (mul_nonneg (pow_nonneg hlam0.le k) hM₀_nn)
      (mul_nonneg hα (Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hlam0.le _) (hMg_nn s))))
  have hcoord : ∀ k ℓ (i : {v : V // v ∈ reg}),
      |x k i.1 ℓ - dotProduct (q ℓ k) (fun r : {v : V // v ∈ reg} ↦ x k r.1 ℓ)| ≤ B k :=
    fun k ℓ i ↦ (vec_sub_ergodic_avg_abs_le (M₀ := M₀) (Mg := Mg)
      (z := fun t r ↦ x t r.1 ℓ) (g := fun t r ↦ gradient (f r.1) (xTilde t r.1) ℓ)
      (hq_prod ℓ) (hbound ℓ) hα
      (fun t ↦ by ext r; simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
        hmix.step_eq t ℓ r)
      (fun r ↦ (abs_apply_le_linfNorm (x 0 r.1) ℓ).trans
        (Finset.le_sup' (fun v ↦ linfNorm (x 0 v)) r.2))
      (fun s r ↦ (abs_apply_le_linfNorm (gradient (f r.1) (xTilde s r.1)) ℓ).trans
        (Finset.le_sup' (fun v ↦ linfNorm (gradient (f v) (xTilde s v))) r.2)) k i).trans_eq
      (by simp only [B]; ring)
  have hfin : ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
      (2 * ρ') * √(d : ℝ) * (lam ^ k * M₀ + α * ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * Mg s) :=
    fun k i hi j hj ↦ by
      let xBar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
        (fun ℓ : Fin d ↦ dotProduct (q ℓ k) (fun r : {v : V // v ∈ reg} ↦ x k r.1 ℓ))
      have hsub : ∀ {u : V}, u ∈ reg → ‖x k u - xBar‖ ≤ √(d : ℝ) * B k := fun hu ↦
        (norm_le_sqrt_card_mul_linfNorm _).trans (mul_le_mul_of_nonneg_left
          ((linfNorm_le_iff (hB_nn k)).2 fun ℓ ↦ hcoord k ℓ ⟨_, hu⟩) (Real.sqrt_nonneg _))
      have htri : ‖x k i - x k j‖ ≤ ‖x k i - xBar‖ + ‖x k j - xBar‖ := by
        rw [← norm_sub_rev xBar (x k j)]
        simpa only [sub_add_sub_cancel] using norm_add_le (x k i - xBar) (xBar - x k j)
      exact (htri.trans (add_le_add (hsub hi) (hsub hj))).trans_eq (by simp only [B]; ring)
  refine ⟨hfin, fun i hi j hj ↦ ?_⟩
  have hMg_bdd := isBoundedUnder_le_sup' reg hreg fun r hr ↦ hmix.isBoundedUnder_grad hr
  have hMg_lim := limsup_sup'_le reg hreg (fun _ _ _ ↦ linfNorm_nonneg _)
    (fun r hr ↦ hmix.isBoundedUnder_grad hr) (fun r hr ↦ hmix.limsup_grad_le hr)
  have hterm1 : Filter.Tendsto (fun k : ℕ ↦ lam ^ k * M₀) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const M₀
  exact (limsup_le_of_linear_bound (a := (2 * ρ') * √(d : ℝ))
    (b := (2 * ρ') * √(d : ℝ) * α) (d₀ := 0) (fun _ ↦ norm_nonneg _)
    (by positivity) (by positivity) (fun k ↦ (hfin k i hi j hj).trans_eq (by ring))
    hterm1.isBoundedUnder_le (isBoundedUnder_le_geom_conv_range hMg_nn hMg_bdd hlam0.le hlam1)
    hterm1.limsup_eq.le (limsup_geom_conv_range_le hMg_nn hMg_bdd hMg_lim hlam0.le hlam1)).trans_eq
    (by ring)

/-- **Finite-time and asymptotic approximate consensus under mixing dynamics and threshold-rooted
weights**. -/
theorem exists_consensus_bound_of_thresholdRooted {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω G : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
    (hα : 0 ≤ α) (hmix : HasMixingDynamics reg f (fun _ ↦ α) x xTilde W G) (hω : 0 < ω)
    (hdiag : ∀ ℓ : Fin d, ∀ k : ℕ, ∀ i : {v : V // v ∈ reg}, ω ≤ W ℓ k i i)
    (hthr : ∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg,
        ‖x k i - x k j‖ ≤ ρ * √(d : ℝ) * (lam ^ k * reg.sup' hreg (fun r ↦ linfNorm (x 0 r)) +
          α * ∑ s ∈ Finset.range k,
            lam ^ (k - s - 1) * reg.sup' hreg (fun r ↦ linfNorm (gradient (f r) (xTilde s r))))) ∧
      (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
        (α * ρ * G * √(d : ℝ)) / (1 - lam)) := by
  have : Nonempty {v : V // v ∈ reg} := ⟨⟨hreg.choose, hreg.choose_spec⟩⟩
  obtain ⟨ρ', lam, q, hρ'_nn, hlam0, hlam1, _, _, _, hq_prod, hbound⟩ :=
    exists_ergodic_limit_fin_of_thresholdRooted hω hmix.rowStochastic hdiag hthr
  obtain ⟨hfin, hlim⟩ :=
    consensus_bound_of_ergodic_data hreg hρ'_nn hlam0 hlam1 hq_prod hbound hα hmix
  exact ⟨2 * ρ', lam, by positivity, hlam0, hlam1, hfin, hlim⟩

/-- **Asymptotic approximate consensus under mixing dynamics and threshold-rooted weights**. -/
theorem exists_limsup_consensus_of_thresholdRooted {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω G : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
    (hα : 0 ≤ α) (hmix : HasMixingDynamics reg f (fun _ ↦ α) x xTilde W G) (hω : 0 < ω)
    (hdiag : ∀ ℓ : Fin d, ∀ k : ℕ, ∀ i : {v : V // v ∈ reg}, ω ≤ W ℓ k i i)
    (hthr : ∀ ℓ : Fin d, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧ ∀ i ∈ reg, ∀ j ∈ reg,
      Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤ (α * ρ * G * √(d : ℝ)) / (1 - lam) :=
  let ⟨ρ, lam, hρ, h0, h1, _, hl⟩ :=
    exists_consensus_bound_of_thresholdRooted hreg hα hmix hω hdiag hthr
  ⟨ρ, lam, hρ, h0, h1, hl⟩

/-- **Finite-time and asymptotic approximate consensus under mixing dynamics with uniform positive
weights**. -/
theorem exists_consensus_bound_of_mixing {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω G : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
    (hα : 0 ≤ α) (hmix : HasMixingDynamics reg f (fun _ ↦ α) x xTilde W G)
    (hpos : HasUniformPosWeights reg ω W) :
    ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg,
        ‖x k i - x k j‖ ≤ ρ * √(d : ℝ) * (lam ^ k * reg.sup' hreg (fun r ↦ linfNorm (x 0 r)) +
          α * ∑ s ∈ Finset.range k,
            lam ^ (k - s - 1) * reg.sup' hreg (fun r ↦ linfNorm (gradient (f r) (xTilde s r))))) ∧
      (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
        (α * ρ * G * √(d : ℝ)) / (1 - lam)) :=
  exists_consensus_bound_of_thresholdRooted hreg hα hmix hpos.omega_pos hpos.diag_le
    (thresholdRooted_of_hasUniformPosWeights hpos hmix.repeatedlyJointlyRooted)

/-- **Asymptotic approximate consensus under mixing dynamics with uniform positive weights**. -/
theorem exists_limsup_consensus_of_mixing {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω G : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ}
    (hα : 0 ≤ α) (hmix : HasMixingDynamics reg f (fun _ ↦ α) x xTilde W G)
    (hpos : HasUniformPosWeights reg ω W) :
    ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧ ∀ i ∈ reg, ∀ j ∈ reg,
      Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤ (α * ρ * G * √(d : ℝ)) / (1 - lam) :=
  let ⟨ρ, lam, hρ, h0, h1, _, hl⟩ := exists_consensus_bound_of_mixing hreg hα hmix hpos
  ⟨ρ, lam, hρ, h0, h1, hl⟩

end ConsensusProposition

/-! ### 4. Approximate consensus under the reduction property -/

section ConsensusTheorem

private lemma digraphCompRange_mono {U : Type*} {G₁ G₂ : ℕ → Digraph U}
    (hle : ∀ k, G₁ k ≤ G₂ k) (s m : ℕ) :
    digraphCompRange G₁ s m ≤ digraphCompRange G₂ s m := by
  induction m with
  | zero => simpa only [digraphCompRange_zero] using hle s
  | succ m ih => simpa only [digraphCompRange_succ] using digraphComp_mono (hle (s + m + 1)) ih

private lemma isRepeatedlyJointlyRooted_mono {U : Type*} {G₁ G₂ : ℕ → Digraph U}
    (hle : ∀ k, G₁ k ≤ G₂ k) (h : IsRepeatedlyJointlyRooted G₁) :
    IsRepeatedlyJointlyRooted G₂ := by
  rcases isRepeatedlyJointlyRooted_iff.1 h with ⟨q, hq, hroot⟩
  exact isRepeatedlyJointlyRooted_iff.2 ⟨q, hq, fun k ↦
    isJointlyRooted_iff.2 ((isJointlyRooted_iff.1 (hroot k)).mono
      (digraphCompRange_mono hle (q * k) (q - 1)))⟩

private lemma exists_nonneg_bound_of_isBigO_pow {e : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (he : e =O[Filter.atTop] (fun k ↦ q ^ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, e k ≤ C * q ^ k := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.1 he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC₀
  let C : ℝ := max (max C₀ 0) (∑ j ∈ Finset.range N, |e j| / q ^ j)
  refine ⟨C, (le_max_right C₀ 0).trans (le_max_left _ _), fun k ↦ (le_abs_self (e k)).trans ?_⟩
  by_cases hk : N ≤ k
  · have h1 := hN k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.le k)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ 0).trans (le_max_left _ _)) (pow_nonneg hq.le k))
  · push Not at hk
    have hle : |e k| / q ^ k ≤ ∑ j ∈ Finset.range N, |e j| / q ^ j :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg hq.le j))
        (Finset.mem_range.2 hk)
    exact (div_le_iff₀ (pow_pos hq k)).1 (hle.trans (le_max_right _ _))

private lemma sum_pow_sub_mul_le_div_add_reflect {lam₀ lam G : ℝ} {Mg eg : ℕ → ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam_ge : lam₀ ≤ lam) (hlam1 : lam < 1) (hG : 0 ≤ G)
    (hMg_nn : ∀ s, 0 ≤ Mg s) (hMg_le : ∀ s, Mg s ≤ G + eg s) (k : ℕ) :
    ∑ s ∈ Finset.range k, lam₀ ^ (k - s - 1) * Mg s ≤
      G / (1 - lam) + ∑ s ∈ Finset.range k, lam ^ s * eg (k - 1 - s) := by
  have hlam : 0 ≤ lam := hlam₀.trans hlam_ge
  have hstep1 : ∑ s ∈ Finset.range k, lam₀ ^ (k - s - 1) * Mg s ≤
      ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * (G + eg s) :=
    Finset.sum_le_sum fun s _ ↦ mul_le_mul (pow_le_pow_left₀ hlam₀ hlam_ge _) (hMg_le s)
      (hMg_nn s) (pow_nonneg hlam _)
  have hrefl_eg : ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * eg s =
      ∑ s ∈ Finset.range k, lam ^ s * eg (k - 1 - s) := by
    rw [← Finset.sum_range_reflect (fun s ↦ lam ^ s * eg (k - 1 - s)) k]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have := Finset.mem_range.1 hs
      rw [Nat.sub_right_comm k s 1, show k - 1 - (k - 1 - s) = s by omega]
  have hgeom := (mul_le_mul_of_nonneg_right (sum_pow_sub_one_le_inv_sub hlam hlam1 k) hG).trans_eq
    (by ring : (1 / (1 - lam)) * G = G / (1 - lam))
  have hsplit : ∑ s ∈ Finset.range k, lam ^ (k - s - 1) * (G + eg s) =
      (∑ s ∈ Finset.range k, lam ^ (k - s - 1)) * G +
        ∑ s ∈ Finset.range k, lam ^ s * eg (k - 1 - s) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrefl_eg]
  linarith

variable {V : Type*} [DecidableEq V] {d : ℕ} [NeZero d] {reg : Finset V}
  {ω : ℝ} {W : Fin d → ℕ → Matrix ↥reg ↥reg ℝ}

private lemma hasMixingDynamics_of_reduction_thresholdRooted (hreg : reg.Nonempty)
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hstep : ∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
      (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ)
    (hω : 0 < ω) (hthr : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    HasMixingDynamics reg f (fun _ ↦ α) x xTilde W
      (centerRadius reg hreg xc (localMin f) * maxLip reg hreg L *
        (1 + √(α * γ * maxLip reg hreg L) /
          (1 - convBeta α (minStrongConvex reg hreg μ) * √γ))) := by
  have hL_nn : 0 ≤ maxLip reg hreg L :=
    (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
  have hr_lt := convBeta_mul_sqrt_lt_one_of_hasReduction hreg hconv hred
  have hG_nn : 0 ≤ centerRadius reg hreg xc (localMin f) * maxLip reg hreg L *
      (1 + √(α * γ * maxLip reg hreg L) / (1 - convBeta α (minStrongConvex reg hreg μ) * √γ)) :=
    mul_nonneg (mul_nonneg (centerRadius_nonneg hreg xc (localMin f)) hL_nn)
      (add_nonneg zero_le_one
        (div_nonneg (Real.sqrt_nonneg (α * γ * maxLip reg hreg L)) (sub_pos.2 hr_lt).le))
  exact hasMixingDynamics_iff.2 ⟨hG_nn, hW_stoch, hstep, fun ℓ ↦
    isRepeatedlyJointlyRooted_mono (fun k ↦ thresholdGraph_le_stochasticGraph hω (W ℓ k)) (hthr ℓ),
    fun _ hi ↦ ⟨isBoundedUnder_linfNorm_gradient_of_hasReduction hreg hconv hgrad hred hi,
      limsup_linfNorm_gradient_le_of_hasReduction hreg hconv hgrad hred hi⟩⟩

/-- **Asymptotic approximate consensus diameter bound (`W`-uniform threshold-rooted form)**:
given row-stochastic mixing matrices `W` with diagonal entries `≥ ω > 0` and repeatedly jointly
rooted `ω`-threshold digraphs, there exist topology-determined constants `ρ ≥ 0` and
`lam ∈ (0, 1)` (independent of `μ, L, f, α, x, xc, γ, c`) such that every strongly-convex
`HasReduction` trajectory evolving under `W` satisfies `limsup ‖x k i - x k j‖ ≤ consensusDiam`. -/
theorem exists_limsup_consensusDiam_of_thresholdRooted (hreg : reg.Nonempty)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hω : 0 < ω) (hdiag : ∀ ℓ k (i : ↥reg), ω ≤ W ℓ k i i)
    (hthr : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
      ∀ {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
        {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
        {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ},
        SatisfiesAsmConvex reg μ L f →
        IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde →
        HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
          α x xTilde xc γ c →
        (∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
          (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ) →
        ∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
          consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d := by
  have : Nonempty ↥reg := ⟨⟨hreg.choose, hreg.choose_spec⟩⟩
  obtain ⟨ρ', lam, q, hρ'_nn, hlam0, hlam1, _, _, _, hq_prod, hbound⟩ :=
    exists_ergodic_limit_fin_of_thresholdRooted hω hW_stoch hdiag hthr
  refine ⟨2 * ρ', lam, by positivity, hlam0, hlam1,
    fun {μ _ _ _ _ _ _ _ _} hconv hgrad hred hstep i hi j hj ↦ ?_⟩
  have hμ : 0 < minStrongConvex reg hreg μ :=
    minStrongConvex_pos hreg fun u hu ↦ (satisfiesAsmConvex_iff.1 hconv u hu).mu_pos
  have hmix := hasMixingDynamics_of_reduction_thresholdRooted hreg hconv hgrad hred
    hW_stoch hstep hω hthr
  obtain ⟨_, hlim⟩ := consensus_bound_of_ergodic_data hreg hρ'_nn hlam0 hlam1 hq_prod hbound
    (hred.alpha_pos hμ).le hmix
  exact (hlim i hi j hj).trans_eq (by rw [consensusDiam_def]; ring)

/-- **Asymptotic approximate consensus diameter bound (`W`-uniform `HasUniformPosWeights` form)**:
constants `ρ ≥ 0` and `lam ∈ (0, 1)` depend only on `W` (and `ω`), independently of `(μ, L, f, α)`
and trajectories. -/
theorem exists_limsup_consensusDiam_of_hasReduction (hreg : reg.Nonempty)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hRJR : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k)))
    (hpos : HasUniformPosWeights reg ω W) :
    ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
      ∀ {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
        {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
        {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ},
        SatisfiesAsmConvex reg μ L f →
        IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde →
        HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
          α x xTilde xc γ c →
        (∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
          (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ) →
        ∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
          consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d :=
  exists_limsup_consensusDiam_of_thresholdRooted hreg hW_stoch hpos.omega_pos hpos.diag_le
    (thresholdRooted_of_hasUniformPosWeights hpos hRJR)

/-- **Geometric approximate consensus theorem (`W`-uniform threshold-rooted Big-O form)**:
given row-stochastic mixing matrices `W` with diagonal entries `≥ ω > 0` and repeatedly jointly
rooted `ω`-threshold digraphs, there exist topology-determined constants `ρ ≥ 0` and
`lam₀ ∈ (0, 1)` (independent of `μ, L, f, α, x, xc, γ, c, ξ`) such that every strongly-convex
`HasReduction` trajectory evolving under `W` satisfies the asymptotic `consensusDiam` bound at
`(ρ, lam₀)`, and whenever `c =O[atTop] (ξ ^ ·)` (`0 < ξ < 1`, `ξ ≠ β * √γ`), for every
`lam ∈ [lam₀, 1)` with `lam ≠ max (β * √γ) ξ` it satisfies both the `consensusDiam` bound at
`(ρ, lam)` and the geometric convergence rate `consensusDiam + O((max (β * √γ) ξ lam) ^ k)`. -/
theorem thm_consensus_of_thresholdRooted (hreg : reg.Nonempty)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hω : 0 < ω) (hdiag : ∀ ℓ k (i : ↥reg), ω ≤ W ℓ k i i)
    (hthr : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    ∃ ρ lam₀ : ℝ, 0 ≤ ρ ∧ 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
        {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
        {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ},
        SatisfiesAsmConvex reg μ L f →
        IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde →
        HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
          α x xTilde xc γ c →
        (∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
          (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ) →
        (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
          consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam₀ d) ∧
        (∀ {ξ : ℝ}, c =O[Filter.atTop] (fun k ↦ ξ ^ k) → 0 < ξ → ξ < 1 →
          ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ →
          ∀ {lam : ℝ}, lam₀ ≤ lam → lam < 1 →
            lam ≠ max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ →
            (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
              consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d) ∧
            ∃ e : ℕ → ℝ,
              e =O[Filter.atTop]
                (fun k ↦ (max (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) lam) ^ k) ∧
              ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
                consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                  (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d + e k) := by
  have : Nonempty ↥reg := ⟨⟨hreg.choose, hreg.choose_spec⟩⟩
  obtain ⟨ρ', lam₀, q, hρ'_nn, hlam₀_pos, hlam₀_lt1, _, _, _, hq_prod, hbound⟩ :=
    exists_ergodic_limit_fin_of_thresholdRooted hω hW_stoch hdiag hthr
  let ρ : ℝ := 2 * ρ'
  have hρ_nn : 0 ≤ ρ := by positivity
  refine ⟨ρ, lam₀, hρ_nn, hlam₀_pos, hlam₀_lt1, fun {μ L f α x xTilde xc γ c}
      hconv hgrad hred hstep ↦ ?_⟩
  set μTilde := minStrongConvex reg hreg μ
  set LTilde := maxLip reg hreg L
  set rc := centerRadius reg hreg xc (localMin f)
  set r₀ := convBeta α μTilde * √γ
  set G := rc * LTilde * (1 + √(α * γ * LTilde) / (1 - r₀))
  have hμ : 0 < μTilde :=
    minStrongConvex_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).mu_pos
  have hL_pos : 0 < LTilde :=
    maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos
  have hα_pos : 0 < α := hred.alpha_pos hμ
  have hmix := hasMixingDynamics_of_reduction_thresholdRooted hreg hconv hgrad hred
    hW_stoch hstep hω hthr
  obtain ⟨hfin₀, hlim₀⟩ :=
    consensus_bound_of_ergodic_data hreg hρ'_nn hlam₀_pos hlam₀_lt1 hq_prod hbound hα_pos.le hmix
  have hdiam_eq : ∀ l : ℝ, (α * ρ * G * √(d : ℝ)) / (1 - l) =
      consensusDiam α ρ rc LTilde μTilde γ l d := fun l ↦ by
    dsimp only [G, r₀]; rw [consensusDiam_def]; ring
  refine ⟨fun i hi j hj ↦ (hlim₀ i hi j hj).trans_eq (hdiam_eq lam₀),
    fun {ξ} hc hξ0 hξ1 hne {lam} hlam_ge hlam_lt1 hlam_ne ↦ ?_⟩
  set r₁ := max r₀ ξ
  obtain ⟨_, e₁, _, he₁_bigO, he₁_sup⟩ :=
    exists_sup'_convRate_bigO_of_hasReduction hreg hconv hgrad hred hc hξ0 hξ1 hne
  have hr₁_pos : 0 < r₁ := hξ0.trans_le (le_max_right _ _)
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam_ge
  have hG_eq : LTilde * √γ * convRadius rc α LTilde μTilde γ + rc * LTilde = G := by
    have hsq : √γ * √(α * LTilde) = √(α * γ * LTilde) := by
      rw [← Real.sqrt_mul hred.hasStatesContraction.gamma_nonneg]; congr 1; ring
    dsimp only [G]; rw [convRadius_def, ← hsq]; ring
  have hlim : ∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
      consensusDiam α ρ rc LTilde μTilde γ lam d := fun i hi j hj ↦
    (hlim₀ i hi j hj).trans ((div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg hα_pos.le hρ_nn) hmix.gradBound_nonneg)
        (Real.sqrt_nonneg _))
      (sub_pos.2 hlam_lt1) (sub_le_sub_left hlam_ge 1)).trans_eq (hdiam_eq lam))
  let eg : ℕ → ℝ := fun s ↦ LTilde * √γ * e₁ s + LTilde * |c s|
  have hc_r₁ : (fun s ↦ |c s|) =O[Filter.atTop] (fun s ↦ r₁ ^ s) :=
    hc.norm_left.trans (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun s ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hξ0.le s),
        abs_of_nonneg (pow_nonneg hr₁_pos.le s)]
      exact pow_le_pow_left₀ hξ0.le (le_max_right r₀ ξ) s))
  have heg_bigO : eg =O[Filter.atTop] (fun s ↦ r₁ ^ s) :=
    (he₁_bigO.const_mul_left (LTilde * √γ)).add (hc_r₁.const_mul_left LTilde)
  let M₀ : ℝ := reg.sup' hreg (fun r ↦ linfNorm (x 0 r))
  have hM₀_nn : 0 ≤ M₀ :=
    (linfNorm_nonneg _).trans (Finset.le_sup' (fun r ↦ linfNorm (x 0 r)) hreg.choose_spec)
  let e : ℕ → ℝ := fun k ↦
    ρ * √(d : ℝ) * M₀ * lam ^ k +
      α * ρ * √(d : ℝ) * ∑ s ∈ Finset.range k, lam ^ s * eg (k - 1 - s)
  have he_part1 : (fun k : ℕ ↦ ρ * √(d : ℝ) * M₀ * lam ^ k) =O[Filter.atTop]
      (fun k ↦ (max r₁ lam) ^ k) :=
    Asymptotics.IsBigO.of_bound (ρ * √(d : ℝ) * M₀) (Filter.Eventually.of_forall fun k ↦ by
      have hC_nn : 0 ≤ ρ * √(d : ℝ) * M₀ := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hC_nn (pow_nonneg hlam_pos.le k)),
        abs_of_nonneg (pow_nonneg (le_max_of_le_right hlam_pos.le) k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_pos.le (le_max_right r₁ lam) k) hC_nn)
  have he_part2 :
      (fun k : ℕ ↦ α * ρ * √(d : ℝ) * ∑ s ∈ Finset.range k, lam ^ s * eg (k - 1 - s)) =O[atTop]
        (fun k ↦ (max r₁ lam) ^ k) := by
    simpa only [max_comm lam r₁] using
      (isBigO_geom_conv hlam_pos.le hr₁_pos hlam_ne heg_bigO).const_mul_left (α * ρ * √(d : ℝ))
  refine ⟨hlim, e, he_part1.add he_part2, fun k i hi j hj ↦ ?_⟩
  have hMg_le : ∀ s : ℕ,
      reg.sup' hreg (fun r ↦ linfNorm (gradient (f r) (xTilde s r))) ≤ G + eg s := fun s ↦ by
    linarith [sup'_linfNorm_gradient_le_of_contraction hreg hconv hred.hasStatesContraction s,
      mul_le_mul_of_nonneg_left (he₁_sup s) (mul_nonneg hL_pos.le (Real.sqrt_nonneg γ)),
      mul_le_mul_of_nonneg_left (le_abs_self (c s)) hL_pos.le]
  have hsum := sum_pow_sub_mul_le_div_add_reflect hlam₀_pos.le hlam_ge hlam_lt1
    hmix.gradBound_nonneg (fun s ↦ (linfNorm_nonneg _).trans
      (Finset.le_sup' (fun r ↦ linfNorm (gradient (f r) (xTilde s r))) hreg.choose_spec)) hMg_le k
  have h0_mono := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam₀_pos.le hlam_ge k) hM₀_nn
  refine ((hfin₀ k i hi j hj).trans (mul_le_mul_of_nonneg_left
    (add_le_add h0_mono (mul_le_mul_of_nonneg_left hsum hα_pos.le))
    (mul_nonneg hρ_nn (Real.sqrt_nonneg (d : ℝ))))).trans_eq ?_
  rw [← hdiam_eq lam]; dsimp only [e, M₀]; ring

/-- **Geometric approximate consensus theorem (`W`-uniform threshold-rooted explicit `C ≥ 0`
form)**: topology-determined `(ρ, lam₀)` independent of `(μ, L, f, α, x, xc, γ, c, ξ)`. -/
theorem thm_consensus_bound_of_thresholdRooted (hreg : reg.Nonempty)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hω : 0 < ω) (hdiag : ∀ ℓ k (i : ↥reg), ω ≤ W ℓ k i i)
    (hthr : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    ∃ ρ lam₀ : ℝ, 0 ≤ ρ ∧ 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
        {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
        {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ},
        SatisfiesAsmConvex reg μ L f →
        IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde →
        HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
          α x xTilde xc γ c →
        (∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
          (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ) →
        (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
          consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam₀ d) ∧
        (∀ {ξ : ℝ}, c =O[Filter.atTop] (fun k ↦ ξ ^ k) → 0 < ξ → ξ < 1 →
          ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ →
          ∀ {lam : ℝ}, lam₀ ≤ lam → lam < 1 →
            lam ≠ max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ →
            (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
              consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d) ∧
            ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
              consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d +
                C * (max (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) lam) ^ k) := by
  obtain ⟨ρ, lam₀, hρ, hlam0, hlam1, hall⟩ :=
    thm_consensus_of_thresholdRooted hreg hW_stoch hω hdiag hthr
  refine ⟨ρ, lam₀, hρ, hlam0, hlam1, fun hconv hgrad hred hstep ↦ ?_⟩
  obtain ⟨hlim₀, hrate⟩ := hall hconv hgrad hred hstep
  refine ⟨hlim₀, fun {_} hc hξ0 hξ1 hne {_} hlam_ge hlam_lt1 hlam_ne ↦ ?_⟩
  obtain ⟨hlim, e, he_bigO, he_le⟩ := hrate hc hξ0 hξ1 hne hlam_ge hlam_lt1 hlam_ne
  obtain ⟨C, hC0, hCe⟩ := exists_nonneg_bound_of_isBigO_pow
    ((hlam0.trans_le hlam_ge).trans_le (le_max_right _ _)) he_bigO
  exact ⟨hlim, C, hC0, fun k i hi j hj ↦ (he_le k i hi j hj).trans (add_le_add le_rfl (hCe k))⟩

/-- **Geometric approximate consensus theorem (`W`-uniform `HasUniformPosWeights` Big-O form)**:
topology-determined `(ρ, lam₀)` independent of `(μ, L, f, α, x, xc, γ, c, ξ)`. -/
theorem thm_consensus (hreg : reg.Nonempty)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hRJR : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k)))
    (hpos : HasUniformPosWeights reg ω W) :
    ∃ ρ lam₀ : ℝ, 0 ≤ ρ ∧ 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
        {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
        {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ},
        SatisfiesAsmConvex reg μ L f →
        IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde →
        HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
          α x xTilde xc γ c →
        (∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
          (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ) →
        (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
          consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam₀ d) ∧
        (∀ {ξ : ℝ}, c =O[Filter.atTop] (fun k ↦ ξ ^ k) → 0 < ξ → ξ < 1 →
          ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ →
          ∀ {lam : ℝ}, lam₀ ≤ lam → lam < 1 →
            lam ≠ max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ →
            (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
              consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d) ∧
            ∃ e : ℕ → ℝ,
              e =O[Filter.atTop]
                (fun k ↦ (max (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) lam) ^ k) ∧
              ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
                consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                  (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d + e k) :=
  thm_consensus_of_thresholdRooted hreg hW_stoch hpos.omega_pos hpos.diag_le
    (thresholdRooted_of_hasUniformPosWeights hpos hRJR)

/-- **Geometric approximate consensus theorem (`W`-uniform `HasUniformPosWeights` explicit `C ≥ 0`
form)**: topology-determined `(ρ, lam₀)` independent of `(μ, L, f, α, x, xc, γ, c, ξ)`. -/
theorem thm_consensus_bound (hreg : reg.Nonempty)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hRJR : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k)))
    (hpos : HasUniformPosWeights reg ω W) :
    ∃ ρ lam₀ : ℝ, 0 ≤ ρ ∧ 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
        {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
        {xc : EuclideanSpace ℝ (Fin d)} {γ : ℝ} {c : ℕ → ℝ},
        SatisfiesAsmConvex reg μ L f →
        IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde →
        HasReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
          α x xTilde xc γ c →
        (∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
          (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ) →
        (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
          consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
            (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam₀ d) ∧
        (∀ {ξ : ℝ}, c =O[Filter.atTop] (fun k ↦ ξ ^ k) → 0 < ξ → ξ < 1 →
          ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ →
          ∀ {lam : ℝ}, lam₀ ≤ lam → lam < 1 →
            lam ≠ max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ →
            (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
              consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d) ∧
            ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
              consensusDiam α ρ (centerRadius reg hreg xc (localMin f))
                (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ lam d +
                C * (max (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) lam) ^ k) :=
  thm_consensus_bound_of_thresholdRooted hreg hW_stoch hpos.omega_pos hpos.diag_le
    (thresholdRooted_of_hasUniformPosWeights hpos hRJR)

end ConsensusTheorem

/-! ### 5. Necessity of the uniform positive weight lower bound -/

section Counterexample

private lemma sum_univ_subtype_fin2 (g : Fin 2 → ℝ) :
    (∑ j : {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}, g j.1) = ∑ j : Fin 2, g j :=
  Finset.sum_bij (fun j _ ↦ j.1) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b _ ↦ ⟨⟨b, Finset.mem_univ b⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma isStrongConvexLipschitz_half_norm_sub_sq {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    IsStrongConvexLipschitz 1 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        gradient (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖u - a‖ ^ 2) z = z - a := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2
  have hfd : ∀ z, HasFDerivAt φ (innerSL ℝ (z - a)) z := fun z ↦ by
    have hcomp := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - a)).comp z
      ((hasFDerivAt_id z).sub_const a)
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
    · dsimp only [φ, Function.comp_def, id_eq]; ring
    · ext v; simp
  have hgrad : ∀ z, gradient φ z = z - a := fun z ↦
    (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hfd z)).gradient
  have hsc : StrongConvexOn Set.univ 1 φ :=
    (strongConvexOn_iff_inner_grad_sub_ge hfd).2 fun x₁ x₂ ↦ by
      rw [sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq, one_mul]
  have hsm : TauCeti.HasLipschitzGrad 1 φ (gradient φ) :=
    TauCeti.hasLipschitzGrad_iff.2 ⟨zero_le_one, fun z ↦ by rw [hgrad z]; exact hfd z,
      fun x₁ x₂ ↦ by rw [hgrad x₁, hgrad x₂, sub_sub_sub_cancel_right, one_mul]⟩
  exact ⟨isStrongConvexLipschitz_iff.2 ⟨zero_lt_one, zero_lt_one, hsc, hsm⟩, hgrad⟩

/-- **Strongly-convex $\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ counterexample without
`HasUniformPosWeights`**: on `V = Fin 2`, `d = 1`, `reg = Finset.univ`, `α = 1`, `μ = L = 1`,
`f 0 z = (1 / 2) * ‖z + e₀‖ ^ 2`, and `f 1 z = (1 / 2) * ‖z - e₀‖ ^ 2`, there exist strictly
positive row-stochastic mixing matrices `W` (`ε_k = 1 / (4 * 2^k)`) and stationary regular states
`x k 0 = -e₀`, `x k 1 = e₀` satisfying `SatisfiesAsmConvexAll`, `IsRedGrafGradStep`,
`HasTypeIIReduction` (`xc = 0`, `γ = 1`, `c = 0`), and `HasMixingDynamics` with `G = 0`, yet
`‖x k 0 - x k 1‖ = 2` for every `k : ℕ`. -/
theorem exists_counterexample_prop_consensus_stronglyConvex :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x xTilde : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (W : Fin 1 → ℕ → Matrix {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}
        {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))} ℝ),
      SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f ∧
      IsRedGrafGradStep (Finset.univ : Finset (Fin 2)) f (fun _ ↦ 1) x xTilde ∧
      HasTypeIIReduction (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
        (minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1))
        (maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1))
        1 x xTilde 0 1 (fun _ ↦ 0) ∧
      HasMixingDynamics (Finset.univ : Finset (Fin 2)) f (fun _ ↦ 1) x xTilde W 0 ∧
      (∀ ℓ k i j, 0 < W ℓ k i j) ∧ (∀ k : ℕ, ‖x k 0 - x k 1‖ = 2) ∧
      ¬ ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
        ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
          Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
            ((1 : ℝ) * ρ * 0 * √(1 : ℝ)) / (1 - lam) := by
  let U := {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hlinf_smul : ∀ r : ℝ, linfNorm (r • e₀) = |r| := fun r ↦ le_antisymm
    ((linfNorm_le_iff (abs_nonneg r)).2 fun ℓ ↦ by fin_cases ℓ; simp [e₀])
    (by have h := abs_apply_le_linfNorm (r • e₀) 0; simp only [e₀, PiLp.smul_apply,
          smul_eq_mul, mul_one] at h; exact h)
  have he₀_norm : ‖e₀‖ = 1 := le_antisymm
    (by have h := hlinf_smul 1; rw [one_smul, abs_one] at h
        simpa [h] using norm_le_sqrt_card_mul_linfNorm e₀)
    (by simpa [e₀, Real.norm_eq_abs] using PiLp.norm_apply_le e₀ 0)
  let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then -e₀ else e₀
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ (1 / 2 : ℝ) * ‖z - a i‖ ^ 2
  let ε : ℕ → ℝ := fun k ↦ 1 / (4 * (2 : ℝ) ^ k)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ 1 / 4 := fun k ↦ by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ i ↦ a i
  let xTilde : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k i ↦ if i = 0 then (-1 + 2 * ε k) • e₀ else (1 - 2 * ε k) • e₀
  let W : Fin 1 → ℕ → Matrix U U ℝ :=
    fun _ k ↦ Matrix.of fun i j : U ↦ if i.1 = j.1 then 1 - ε k else ε k
  have hconv_all : SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f :=
    satisfiesAsmConvexAll_iff.2 fun i ↦ (isStrongConvexLipschitz_half_norm_sub_sq (a i)).1
  have hgrad_eq : ∀ i z, gradient (f i) z = z - a i :=
    fun i z ↦ (isStrongConvexLipschitz_half_norm_sub_sq (a i)).2 z
  have hred_step : IsRedGrafGradStep (Finset.univ : Finset (Fin 2)) f (fun _ ↦ 1) x xTilde :=
    isRedGrafGradStep_iff.2 fun k i _ ↦ by
      rw [hgrad_eq i (xTilde k i), one_smul]; dsimp only [x]; abel
  have hx_norm : ∀ k (i : Fin 2), ‖x k i - 0‖ = 1 := fun k i ↦ by
    fin_cases i <;> simp [x, a, he₀_norm]
  have hcont : HasStatesContraction (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      x xTilde 0 1 (fun _ ↦ 0) := by
    refine hasStatesContraction_iff.2 ⟨zero_le_one, tendsto_const_nhds, fun k i _ ↦ ?_⟩
    have hsup1 : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
        (fun j ↦ ‖x k j - 0‖) = 1 := by simp_rw [hx_norm k]; simp
    rw [hsup1, Real.sqrt_one, one_mul, add_zero, sub_zero]
    fin_cases i
    · change ‖(-1 + 2 * ε k) • e₀‖ ≤ 1
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hε_pos k], by linarith [hε_le k]⟩
    · change ‖(1 - 2 * ε k) • e₀‖ ≤ 1
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hε_le k], by linarith [hε_pos k]⟩
  have htypeII : HasTypeIIReduction (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1))
      (maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1))
      1 x xTilde 0 1 (fun _ ↦ 0) := by
    rw [show minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1) = 1 by
        simp [minStrongConvex_def],
      show maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1) = 1 by
        simp [maxLip_def], hasTypeIIReduction_iff]
    exact ⟨hcont, le_rfl, by norm_num, by norm_num, by norm_num⟩
  have hW_pos : ∀ ℓ k (i j : U), 0 < W ℓ k i j := fun _ k i j ↦ by
    dsimp only [W]; rw [Matrix.of_apply]; split_ifs <;> linarith [hε_pos k, hε_le k]
  have hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ U := fun ℓ k ↦
    Matrix.mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ (hW_pos ℓ k i j).le, fun i ↦ by
      have hb := sum_univ_subtype_fin2 (fun j ↦ if i.1 = j then 1 - ε k else ε k)
      dsimp only [W]; simp_rw [Matrix.of_apply]; rw [hb, Fin.sum_univ_two]
      rcases i with ⟨i, _⟩; fin_cases i <;> simp⟩
  have hstep : ∀ k : ℕ, ∀ ℓ : Fin 1, ∀ i : U,
      x (k + 1) i.1 ℓ =
        (W ℓ k *ᵥ (fun j : U ↦ x k j.1 ℓ)) i - 1 * gradient (f i.1) (xTilde k i.1) ℓ := by
    intro k ℓ i; rw [hgrad_eq i.1 (xTilde k i.1), one_mul]
    have hmul : (W ℓ k *ᵥ (fun j : U ↦ x k j.1 ℓ)) i =
        ∑ j : Fin 2, (if i.1 = j then 1 - ε k else ε k) * (a j ℓ) := by
      simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply, x]
      exact sum_univ_subtype_fin2 (fun j ↦ (if i.1 = j then 1 - ε k else ε k) * (a j ℓ))
    rw [hmul, Fin.sum_univ_two]
    fin_cases ℓ; rcases i with ⟨i, _⟩; fin_cases i <;> simp [x, xTilde, a, e₀] <;> ring
  have hRJR : ∀ ℓ : Fin 1, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k)) := fun ℓ ↦
    isRepeatedlyJointlyRooted_of_forall_isRooted fun k ↦
      ⟨⟨0, Finset.mem_univ 0⟩, fun v ↦
        Relation.ReflTransGen.single (stochasticGraph_adj.mpr (hW_pos ℓ k v _).ne')⟩
  have hε_tendsto : Filter.Tendsto (fun k : ℕ ↦ 2 * ε k) Filter.atTop (𝓝 0) := by
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun k : ℕ ↦ 2 * ε k) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; dsimp only [ε]; rw [one_div, mul_inv, ← inv_pow, ← one_div]; ring
    rw [heq]; simpa using h2.const_mul (1 / 2 : ℝ)
  have hlinf_grad : ∀ k (i : Fin 2), linfNorm (gradient (f i) (xTilde k i)) = 2 * ε k :=
    fun k i ↦ by
      rw [hgrad_eq i (xTilde k i)]
      have hvec : xTilde k i - a i = (if i = 0 then 2 * ε k else -(2 * ε k)) • e₀ := by
        fin_cases i
        · change (-1 + 2 * ε k) • e₀ - -e₀ = (2 * ε k) • e₀
          rw [add_smul, neg_one_smul]; abel
        · change (1 - 2 * ε k) • e₀ - e₀ = -(2 * ε k) • e₀
          rw [sub_smul, one_smul, neg_smul]; abel
      rw [hvec, hlinf_smul]; split_ifs <;> simp [abs_of_pos (hε_pos k)]
  have hmix : HasMixingDynamics (Finset.univ : Finset (Fin 2)) f (fun _ ↦ 1) x xTilde W 0 := by
    refine hasMixingDynamics_iff.2 ⟨le_rfl, hW_stoch, hstep, hRJR, fun i _ ↦ ?_⟩
    simp_rw [fun k ↦ hlinf_grad k i]
    exact ⟨hε_tendsto.isBoundedUnder_le, hε_tendsto.limsup_eq.le⟩
  have hsep : ∀ k : ℕ, ‖x k 0 - x k 1‖ = 2 := fun k ↦ by
    have hdiff : x k 0 - x k 1 = (-2 : ℝ) • e₀ := by
      change -e₀ - e₀ = (-2 : ℝ) • e₀
      rw [show -e₀ - e₀ = (-1 : ℝ) • e₀ + (-1 : ℝ) • e₀ by simp [sub_eq_add_neg], ← add_smul]
      norm_num
    rw [hdiff, norm_smul, he₀_norm, Real.norm_eq_abs]; norm_num
  refine ⟨f, x, xTilde, W, hconv_all, hred_step, htypeII, hmix, hW_pos, hsep, ?_⟩
  rintro ⟨ρ, lam, _, _, _, hlim⟩
  have hle0 := hlim 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)
  simp only [mul_zero, zero_mul, zero_div, hsep] at hle0
  have hlim2 : Filter.limsup (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop = 2 := limsup_const (2 : ℝ)
  linarith

/-- **Sharpness counterexample without `HasUniformPosWeights`** (`1 / 2`-separation witness). -/
theorem exists_counterexample_prop_consensus_without_weight_lb :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x xTilde : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (W : Fin 1 → ℕ → Matrix {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}
        {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))} ℝ),
      HasMixingDynamics (Finset.univ : Finset (Fin 2)) f (fun _ ↦ 1) x xTilde W 0 ∧
      (∀ ℓ k i j, 0 < W ℓ k i j) ∧ (∀ k : ℕ, (1 / 2 : ℝ) ≤ ‖x k 0 - x k 1‖) ∧
      ¬ ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
        ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
          Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
            ((1 : ℝ) * ρ * 0 * √(1 : ℝ)) / (1 - lam) := by
  obtain ⟨f, x, xTilde, W, _, _, _, hmix, hW_pos, hsep, hnot⟩ :=
    exists_counterexample_prop_consensus_stronglyConvex
  exact ⟨f, x, xTilde, W, hmix, hW_pos, fun k ↦ by linarith [hsep k], hnot⟩

/-- **Sharpness counterexample for `W`-uniform consensus diameter (Theorem `\label{thm: consensus}`
/ Remark 3) without `HasUniformPosWeights`**: on `V = Fin 2`, `d = 1`, `reg = Finset.univ`, the
strictly positive row-stochastic mixing sequence `W k` (`ε_k = 1 / (4 * 2^k)`) has repeatedly
jointly rooted `stochasticGraph (W ℓ k)`, yet admits **no** topology-only constants
`ρ ≥ 0` and `lam ∈ (0, 1)` valid uniformly across strongly-convex `HasTypeIIReduction`
trajectories (`μ = L = 1`, `α ∈ (0, 1]`, `xc = 0`, `γ = 1`, `c = 0`): for any `(ρ, lam)`,
choosing small `α ∈ (0, 1]` yields `consensusDiam < 1` while `‖x k 0 - x k 1‖ → 2`. -/
theorem exists_counterexample_thm_consensus_uniform_without_weight_lb :
    ∃ (W : Fin 1 → ℕ → Matrix {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}
        {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))} ℝ),
      (∀ ℓ k, W ℓ k ∈
        Matrix.rowStochastic ℝ {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}) ∧
      (∀ ℓ k i j, 0 < W ℓ k i j) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) ∧
      ¬ ∃ ρ lam : ℝ, 0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧
        ∀ {μ L : Fin 2 → ℝ} {f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ} {α : ℝ}
          {x xTilde : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)}
          {xc : EuclideanSpace ℝ (Fin 1)} {γ : ℝ} {c : ℕ → ℝ},
          SatisfiesAsmConvexAll μ L f →
          IsRedGrafGradStep (Finset.univ : Finset (Fin 2)) f (fun _ ↦ α) x xTilde →
          HasTypeIIReduction (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
            (minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty μ)
            (maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty L)
            α x xTilde xc γ c →
          (∀ k ℓ (i : {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}),
            x (k + 1) i.1 ℓ =
              (W ℓ k *ᵥ
                (fun j : {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))} ↦ x k j.1 ℓ)) i -
              α * gradient (f i.1) (xTilde k i.1) ℓ) →
          ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
            Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
              consensusDiam α ρ
                (centerRadius (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty xc (localMin f))
                (maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty L)
                (minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty μ)
                γ lam 1 := by
  let U := {v : Fin 2 // v ∈ (Finset.univ : Finset (Fin 2))}
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := le_antisymm
    (by
      have hlinf : linfNorm e₀ ≤ 1 := (linfNorm_le_iff zero_le_one).2 fun ℓ ↦ by
        fin_cases ℓ; simp [e₀]
      simpa using (norm_le_sqrt_card_mul_linfNorm e₀).trans (by simpa using hlinf))
    (by simpa [e₀, Real.norm_eq_abs] using PiLp.norm_apply_le e₀ 0)
  let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then -e₀ else e₀
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ (1 / 2 : ℝ) * ‖z - a i‖ ^ 2
  let ε : ℕ → ℝ := fun k ↦ 1 / (4 * (2 : ℝ) ^ k)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ 1 / 4 := fun k ↦ by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let W : Fin 1 → ℕ → Matrix U U ℝ :=
    fun _ k ↦ Matrix.of fun i j : U ↦ if i.1 = j.1 then 1 - ε k else ε k
  have hW_pos : ∀ ℓ k (i j : U), 0 < W ℓ k i j := fun _ k i j ↦ by
    dsimp only [W]; rw [Matrix.of_apply]; split_ifs <;> linarith [hε_pos k, hε_le k]
  have hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ U := fun ℓ k ↦
    Matrix.mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ (hW_pos ℓ k i j).le, fun i ↦ by
      have hb := sum_univ_subtype_fin2 (fun j ↦ if i.1 = j then 1 - ε k else ε k)
      dsimp only [W]; simp_rw [Matrix.of_apply]; rw [hb, Fin.sum_univ_two]
      rcases i with ⟨i, _⟩; fin_cases i <;> simp⟩
  have hRJR : ∀ ℓ : Fin 1, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k)) := fun ℓ ↦
    isRepeatedlyJointlyRooted_of_forall_isRooted fun k ↦
      ⟨⟨0, Finset.mem_univ 0⟩, fun v ↦
        Relation.ReflTransGen.single (stochasticGraph_adj.mpr (hW_pos ℓ k v _).ne')⟩
  have hconv_all : SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f :=
    satisfiesAsmConvexAll_iff.2 fun i ↦ (isStrongConvexLipschitz_half_norm_sub_sq (a i)).1
  have hgrad_eq : ∀ i z, gradient (f i) z = z - a i :=
    fun i z ↦ (isStrongConvexLipschitz_half_norm_sub_sq (a i)).2 z
  have hloc : ∀ i : Fin 2, localMin f i = a i := fun i ↦
    (eq_localMin_of_isMinOn (hconv_all.to_reg (Finset.univ : Finset (Fin 2))) (Finset.mem_univ i)
      (fun z _ ↦ show f i (a i) ≤ f i z by
        dsimp only [f]; rw [sub_self, norm_zero, sq, mul_zero, mul_zero]; positivity)).symm
  have hrc : centerRadius (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty 0 (localMin f) = 1 :=
    by
      rw [centerRadius_def]; simp_rw [hloc]
      have hnorm : ∀ i : Fin 2, ‖(0 : EuclideanSpace ℝ (Fin 1)) - a i‖ = 1 := fun i ↦ by
        fin_cases i <;> simp [a, he₀_norm]
      simp_rw [hnorm]; simp
  refine ⟨W, hW_stoch, hW_pos, hRJR, ?_⟩
  rintro ⟨ρ, lam, hρ0, _, hlam1, hall⟩
  let M : ℝ := 3 * ρ / (1 - lam) + 1
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ 3 * ρ / (1 - lam) := div_nonneg (by positivity) (sub_pos.2 hlam1).le
    linarith
  have hM_pos : 0 < M := by linarith
  let α : ℝ := (1 / M) ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by
    have hinv : 1 / M ≤ 1 := (div_le_one hM_pos).2 hM_ge
    nlinarith [div_nonneg zero_le_one hM_pos.le]
  let s : ℕ → ℝ := Nat.rec 1 (fun k sk ↦ (1 - α) * (1 - 2 * ε k) * sk + α)
  have hs_mem : ∀ k, 0 ≤ s k ∧ s k ≤ 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ k ih =>
      change 0 ≤ (1 - α) * (1 - 2 * ε k) * s k + α ∧ (1 - α) * (1 - 2 * ε k) * s k + α ≤ 1
      have h1 : 0 ≤ 1 - α := sub_nonneg.2 hα_le
      have h2 : 0 ≤ 1 - 2 * ε k := by linarith [hε_le k]
      have h3 : (1 - 2 * ε k) * s k ≤ 1 := by nlinarith [hε_pos k, ih.1, ih.2]
      exact ⟨add_nonneg (mul_nonneg (mul_nonneg h1 h2) ih.1) hα_pos.le, by nlinarith⟩
  let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k i ↦ (if i = 0 then -s k else s k) • e₀
  let xTilde : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k i ↦ (if i = 0 then -((1 - 2 * ε k) * s k) else (1 - 2 * ε k) * s k) • e₀
  have hred_step : IsRedGrafGradStep (Finset.univ : Finset (Fin 2)) f (fun _ ↦ α) x xTilde :=
    isRedGrafGradStep_iff.2 fun k i _ ↦ by
      rw [hgrad_eq i (xTilde k i)]
      fin_cases i
      · change (-((1 - α) * (1 - 2 * ε k) * s k + α)) • e₀ =
          (-((1 - 2 * ε k) * s k)) • e₀ - α • ((-((1 - 2 * ε k) * s k)) • e₀ - -e₀)
        ext ℓ; fin_cases ℓ; simp [e₀]; ring
      · change ((1 - α) * (1 - 2 * ε k) * s k + α) • e₀ =
          ((1 - 2 * ε k) * s k) • e₀ - α • (((1 - 2 * ε k) * s k) • e₀ - e₀)
        ext ℓ; fin_cases ℓ; simp [e₀]; ring
  have hcont : HasStatesContraction (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      x xTilde 0 1 (fun _ ↦ 0) := by
    refine hasStatesContraction_iff.2 ⟨zero_le_one, tendsto_const_nhds, fun k i _ ↦ ?_⟩
    have hx_n : ∀ j : Fin 2, ‖x k j - 0‖ = s k := fun j ↦ by
      fin_cases j
      · change ‖(-s k) • e₀ - 0‖ = s k
        rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (hs_mem k).1]
      · change ‖(s k) • e₀ - 0‖ = s k
        rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (hs_mem k).1]
    have hsup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
        (fun j ↦ ‖x k j - 0‖) = s k := by simp_rw [hx_n]; simp
    rw [hsup, Real.sqrt_one, one_mul, add_zero, sub_zero]
    have hfac : 0 ≤ (1 - 2 * ε k) * s k := mul_nonneg (by linarith [hε_le k]) (hs_mem k).1
    have hle_s : (1 - 2 * ε k) * s k ≤ s k := by nlinarith [hε_pos k, (hs_mem k).1]
    fin_cases i
    · change ‖(-((1 - 2 * ε k) * s k)) • e₀‖ ≤ s k
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hfac]; exact hle_s
    · change ‖((1 - 2 * ε k) * s k) • e₀‖ ≤ s k
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hfac]; exact hle_s
  have htypeII : HasTypeIIReduction (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1))
      (maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1))
      α x xTilde 0 1 (fun _ ↦ 0) := by
    rw [show minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1) = 1 by
        simp [minStrongConvex_def],
      show maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1) = 1 by
        simp [maxLip_def], hasTypeIIReduction_iff]
    exact ⟨hcont, le_rfl, by norm_num, by linarith, by linarith⟩
  have hstep : ∀ k ℓ (i : U), x (k + 1) i.1 ℓ =
      (W ℓ k *ᵥ (fun j : U ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ := by
    intro k ℓ i
    have hmul : (W ℓ k *ᵥ (fun j : U ↦ x k j.1 ℓ)) i =
        ∑ j : Fin 2, (if i.1 = j then 1 - ε k else ε k) * (x k j ℓ) := by
      simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply]
      exact sum_univ_subtype_fin2 (fun j ↦ (if i.1 = j then 1 - ε k else ε k) * (x k j ℓ))
    have hrg := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v ℓ)
      (isRedGrafGradStep_iff.1 hred_step k i.1 (Finset.mem_univ i.1))
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hrg
    rw [hrg, hmul, Fin.sum_univ_two]
    fin_cases ℓ; rcases i with ⟨i, _⟩; fin_cases i <;> simp [x, xTilde, e₀] <;> ring
  have hlim_bound :=
    hall hconv_all hred_step htypeII hstep 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)
  have hμ1 : minStrongConvex (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1) = 1 :=
    by simp [minStrongConvex_def]
  have hL1 : maxLip (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (fun _ ↦ 1) = 1 := by
    simp [maxLip_def]
  rw [hrc, hμ1, hL1] at hlim_bound
  let b : ℕ → ℝ := fun k ↦ 1 - s k
  have hb_step : ∀ k, b (k + 1) ≤ (1 - α) * b k + 2 * ε k := fun k ↦ by
    have hrec : s (k + 1) = (1 - α) * (1 - 2 * ε k) * s k + α := rfl
    dsimp only [b]; rw [hrec]
    have hs_mul : 2 * ε k * s k ≤ 2 * ε k := by nlinarith [hε_pos k, (hs_mem k).2]
    have h1 : (1 - α) * (2 * ε k * s k) ≤ 2 * ε k := by nlinarith [hα_pos, hα_le, hε_pos k, hs_mul]
    nlinarith
  have hb_conv : ∀ k, b (k + 1) ≤
      cauchyConv (fun t ↦ 2 * ε t) (fun t ↦ (1 - α) ^ t) k := fun k ↦ by
    induction k with
    | zero =>
      rw [cauchyConv_def]
      simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero, mul_one]
      have hb0 : b 0 = 0 := by change 1 - 1 = 0; ring
      simpa [hb0] using hb_step 0
    | succ k ih =>
      refine (hb_step (k + 1)).trans ?_
      have h1 : (1 - α) * b (k + 1) ≤
          (1 - α) * cauchyConv (fun t ↦ 2 * ε t) (fun t ↦ (1 - α) ^ t) k :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hα_le)
      refine (add_le_add h1 le_rfl).trans_eq ?_
      rw [cauchyConv_def, cauchyConv_def, Finset.mul_sum]
      symm
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      rw [show k + 1 - t = (k - t) + 1 by omega, pow_succ]; ring
  have hε_tendsto : Filter.Tendsto (fun t : ℕ ↦ 2 * ε t) Filter.atTop (𝓝 0) := by
    have h2 : Filter.Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun t : ℕ ↦ 2 * ε t) = fun t : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
      ext t; dsimp only [ε]; rw [one_div, mul_inv, ← inv_pow, ← one_div]; ring
    rw [heq]; simpa using h2.const_mul (1 / 2 : ℝ)
  have hcc_tendsto :
      Filter.Tendsto (cauchyConv (fun t ↦ 2 * ε t) (fun t ↦ (1 - α) ^ t)) Filter.atTop (𝓝 0) :=
    tendsto_cauchyConv_zero_of_nonneg hε_tendsto (fun t ↦ pow_nonneg (sub_nonneg.2 hα_le) t)
      ((hasSum_geometric_of_lt_one (sub_nonneg.2 hα_le)
        (by linarith)).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hb_succ_tendsto : Filter.Tendsto (fun k ↦ b (k + 1)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sub_nonneg.2 (hs_mem (k + 1)).2) hb_conv hcc_tendsto
  have hs_tendsto : Filter.Tendsto s Filter.atTop (𝓝 1) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hb_succ_tendsto
    simpa only [b, sub_sub_cancel, sub_zero] using hsub
  have hdist_eq : ∀ k, ‖x k 0 - x k 1‖ = 2 * s k := fun k ↦ by
    have hdiff : x k 0 - x k 1 = (-(2 * s k)) • e₀ := by
      ext ℓ; fin_cases ℓ; simp [x, e₀]; ring
    rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (hs_mem k).1)]
  have hlim2 : Filter.limsup (fun k ↦ ‖x k 0 - x k 1‖) Filter.atTop = 2 := by
    simp_rw [hdist_eq]; simpa using (hs_tendsto.const_mul (2 : ℝ)).limsup_eq
  have hsqα : √α = 1 / M := Real.sqrt_sq (div_nonneg zero_le_one hM_pos.le)
  have hbeta_le : convBeta α 1 ≤ 1 := by
    rw [convBeta_def, mul_one]; exact Real.sqrt_le_one.2 (by linarith)
  have hbeta_nn : 0 ≤ convBeta α 1 := convBeta_nonneg α 1
  have h1sub_ge : α / 2 ≤ 1 - convBeta α 1 := by
    have hb2 : convBeta α 1 ^ 2 = 1 - α := by
      simpa [mul_one] using convBeta_sq (α := α) (μTilde := 1) (by linarith)
    nlinarith
  have h1sub_pos : 0 < 1 - convBeta α 1 := by linarith
  have hterm : α * (1 + √α / (1 - convBeta α 1)) ≤ 3 * √α := by
    have hdiv : α * (√α / (1 - convBeta α 1)) ≤ 2 * √α := by
      rw [show α * (√α / (1 - convBeta α 1)) = (α / (1 - convBeta α 1)) * √α by ring]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ h1sub_pos).2 (by linarith)) (Real.sqrt_nonneg α)
    have hα_le_sq : α ≤ √α := by
      have hsq : √α ≤ 1 := by rw [hsqα]; exact (div_le_one hM_pos).2 hM_ge
      nlinarith [Real.sq_sqrt hα_pos.le, Real.sqrt_nonneg α]
    linarith
  have hdiam_lt : consensusDiam α ρ 1 1 1 1 lam 1 < 1 := by
    rw [consensusDiam_def]; simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    have hle1 : (ρ / (1 - lam)) * (α * (1 + √α / (1 - convBeta α 1))) ≤
        (3 * ρ / (1 - lam)) * (1 / M) := by
      calc (ρ / (1 - lam)) * (α * (1 + √α / (1 - convBeta α 1)))
          ≤ (ρ / (1 - lam)) * (3 * √α) :=
            mul_le_mul_of_nonneg_left hterm (div_nonneg hρ0 (sub_pos.2 hlam1).le)
        _ = (3 * ρ / (1 - lam)) * (1 / M) := by rw [hsqα]; ring
    have hlt1 : (3 * ρ / (1 - lam)) * (1 / M) < 1 := by
      rw [mul_one_div, div_lt_one hM_pos]; dsimp only [M]; linarith
    have heq : α * ρ / (1 - lam) * (1 + √α / (1 - convBeta α 1)) =
        (ρ / (1 - lam)) * (α * (1 + √α / (1 - convBeta α 1))) := by ring
    linarith
  linarith

end Counterexample

end Papers.arxiv_2305_10810

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Shared Definitions for `arXiv:2309.14142v1` (ATG and R-ATG)

This module defines the shared Euclidean state and dual spaces, standing assumptions
(Assumptions 1–3), consensus/disagreement projections, network ADMM operators, and the
local and aggregate update laws of Algorithm 1 (ATG), Algorithm 2 (R-ATG), and their
disturbed counterparts from `arXiv:2309.14142v1`.
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

public section
noncomputable section

/-! ### 1. State Spaces, Directed Arcs, and Dual Spaces -/

/-- Stacked primal state space `ℝ^{N n}` equipped with the Euclidean `ℓ₂` norm. -/
abbrev StateSpace (N n : ℕ) := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))

/-- Directed communication arcs `(i, j)` of an undirected graph `G` on `Fin N`. -/
abbrev Arc {N : ℕ} (G : SimpleGraph (Fin N)) := { e : Fin N × Fin N // G.Adj e.1 e.2 }

/-- Per-arc dual vector space `ℝ^{2n} ≃ ℝ^n × ℝ^n` equipped with the Euclidean `ℓ₂` norm. -/
abbrev DualVec (n : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Stacked dual variable space `ℝ^{2 n d}` indexed by directed arcs of `G`. -/
abbrev DualSpace {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ) :=
  PiLp 2 (fun _ : Arc G ↦ DualVec n)

/-- Stacked agent-pair space `ℝ^{2 N n}` used for `(y_i, s_i)` and `(x_i, ∇f_i(x_i))`. -/
abbrev TotalVec (N n : ℕ) := PiLp 2 (fun _ : Fin N ↦ DualVec n)

/-- Reverse a directed arc `(i, j)` to `(j, i)` using symmetry of `G`. -/
def arcSwap {N : ℕ} {G : SimpleGraph (Fin N)} (e : Arc G) : Arc G :=
  ⟨(e.1.2, e.1.1), e.2.symm⟩

@[simp]
lemma arcSwap_fst {N : ℕ} {G : SimpleGraph (Fin N)} (e : Arc G) :
    (arcSwap e).1 = (e.1.2, e.1.1) := by rfl

@[simp]
lemma arcSwap_arcSwap {N : ℕ} {G : SimpleGraph (Fin N)} (e : Arc G) :
    arcSwap (arcSwap e) = e := by
  ext <;> rfl

lemma arcSwap_involutive {N : ℕ} {G : SimpleGraph (Fin N)} :
    Function.Involutive (arcSwap (G := G)) :=
  fun e ↦ arcSwap_arcSwap e

/-- Bijection between outgoing arcs of agent `i` and `G.neighborFinset i`. -/
lemma sum_arcs_out_eq_sum_neighborFinset {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {M : Type*} [AddCommMonoid M] (i : Fin N) (φ : Arc G → M) :
    ∑ e ∈ Finset.univ.filter (fun e : Arc G ↦ e.1.1 = i), φ e =
      ∑ j : G.neighborFinset i, φ ⟨(i, j.1), (G.mem_neighborFinset i j.1).1 j.2⟩ := by
  refine Finset.sum_bij (fun e he ↦ ⟨e.1.2, (G.mem_neighborFinset i e.1.2).2 ?_⟩) ?_ ?_ ?_ ?_
  · have hi : e.1.1 = i := (Finset.mem_filter.1 he).2
    simpa [hi] using e.2
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ he₁ e₂ he₂ h
    have h1 : e₁.1.1 = i := (Finset.mem_filter.1 he₁).2
    have h2 : e₂.1.1 = i := (Finset.mem_filter.1 he₂).2
    have h12 : e₁.1.2 = e₂.1.2 := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h12)
  · intro j _
    refine ⟨⟨(i, j.1), (G.mem_neighborFinset i j.1).1 j.2⟩, ?_, ?_⟩
    · simp
    · ext; rfl
  · intro e he
    have hi : e.1.1 = i := (Finset.mem_filter.1 he).2
    congr 1
    exact Subtype.ext (Prod.ext hi rfl)

/-- Cardinality of outgoing arcs of vertex `i` equals `G.degree i`. -/
lemma card_arcs_out {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (i : Fin N) :
    (Finset.univ.filter (fun e : Arc G ↦ e.1.1 = i)).card = G.degree i := by
  have h := sum_arcs_out_eq_sum_neighborFinset (G := G) i (fun _ ↦ (1 : ℕ))
  rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Finset.card_univ, Fintype.card_coe] at h
  exact h

/-! ### 2. Standing Problem Setup (Assumptions 1 & 2) and Unique Minimizer -/

/-- Aggregate objective `f(x) = ∑ i, f_i(x)` of problem (1). -/
def aggObj {N n : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N, f i x

lemma aggObj_def {N n : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    aggObj f x = ∑ i : Fin N, f i x := by rfl

/-- Aggregate gradient `∇f(x) = ∑ i, g_i(x)`. -/
def aggGrad {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin N, g i x

lemma aggGrad_def {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    aggGrad g x = ∑ i : Fin N, g i x := by rfl

/-- Assumption 2 (`ass:strong_and_lipschitz`): `f = ∑ f_i` is `μ`-strongly convex and each
`∇f_i = g_i` is `L`-Lipschitz continuous, with `μ > 0` and `L > 0`. -/
def IsProblemSetup {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ) (L : ℝ≥0) : Prop :=
  0 < μ ∧ 0 < (L : ℝ) ∧
    StrongConvexOn Set.univ μ (aggObj f) ∧
    (∀ i x, HasGradientAt (f i) (g i x) x) ∧
    (∀ i, LipschitzWith L (g i))

lemma isProblemSetup_def {N n : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ) (L : ℝ≥0) :
    IsProblemSetup f g μ L =
      (0 < μ ∧ 0 < (L : ℝ) ∧ StrongConvexOn Set.univ μ (aggObj f) ∧
        (∀ i x, HasGradientAt (f i) (g i x) x) ∧ (∀ i, LipschitzWith L (g i))) := by rfl

lemma IsProblemSetup.hasGradientAt_aggObj {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} (h : IsProblemSetup f g μ L) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (aggObj f) (aggGrad g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum : ∀ s : Finset (Fin N), HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y)
      (∑ i ∈ s, innerSL ℝ (g i x)) x := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa using hasFDerivAt_const (0 : ℝ) x
    · intro a s ha ih
      have ha' := (hasGradientAt_iff_hasFDerivAt_innerSL).1 (h.2.2.2.1 a x)
      simpa [Finset.sum_insert ha] using ha'.fun_add ih
  have hlin : (∑ i : Fin N, innerSL ℝ (g i x)) = innerSL ℝ (aggGrad g x) := by
    ext v
    simp [aggGrad, map_sum]
  have hall := hsum Finset.univ
  rw [hlin] at hall
  exact hall

/-- Existence and uniqueness of the minimizer `x⋆` under Assumption 2. -/
theorem IsProblemSetup.existsUnique_minimizer {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} (h : IsProblemSetup f g μ L) :
    ∃! xstar : EuclideanSpace ℝ (Fin n), IsMinOn (aggObj f) Set.univ xstar :=
  existsUnique_isMinOn_of_strongConvexOn h.1 h.2.2.1

/-- Strong monotonicity `μ ‖y - x‖^2 ≤ ⟪∇f(y) - ∇f(x), y - x⟫` under Assumption 2. -/
lemma IsProblemSetup.strong_monotone {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} (h : IsProblemSetup f g μ L) (x y : EuclideanSpace ℝ (Fin n)) :
    μ * ‖y - x‖ ^ 2 ≤ ⟪aggGrad g y - aggGrad g x, y - x⟫ :=
  (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ h.hasGradientAt_aggObj z)).1
    h.2.2.1 x (Set.mem_univ x) y (Set.mem_univ y)

/-- First-order optimality `∇f(x⋆) = 0` at the unique minimizer. -/
lemma IsProblemSetup.aggGrad_eq_zero_of_isMinOn {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} (h : IsProblemSetup f g μ L) {xstar : EuclideanSpace ℝ (Fin n)}
    (hx : IsMinOn (aggObj f) Set.univ xstar) :
    aggGrad g xstar = 0 := by
  have hconv : ConvexOn ℝ Set.univ (aggObj f) := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ h.hasGradientAt_aggObj z)]
    intro x _ y _
    exact le_trans (mul_nonneg (le_of_lt h.1) (sq_nonneg _)) (h.strong_monotone x y)
  exact (isMinOn_iff_gradient_eq_zero_of_convexOn hconv h.hasGradientAt_aggObj xstar).1 hx

/-- Lipschitz bound on `∇f`: `‖∇f(y) - ∇f(x)‖ ≤ N * L * ‖y - x‖`. -/
lemma IsProblemSetup.norm_aggGrad_sub_le {N n : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} (h : IsProblemSetup f g μ L) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖aggGrad g y - aggGrad g x‖ ≤ (N : ℝ) * (L : ℝ) * ‖y - x‖ := by
  rw [aggGrad_def, aggGrad_def, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin N, (g i y - g i x)‖
        ≤ ∑ i : Fin N, ‖g i y - g i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (L : ℝ) * ‖y - x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [dist_eq_norm] using (h.2.2.2.2 i).dist_le_mul y x
    _ = (N : ℝ) * (L : ℝ) * ‖y - x‖ := by simp [mul_assoc]

/-! ### 3. Consensus / Disagreement Decomposition -/

/-- Stacked consensus vector `1_{N,n} v ∈ ℝ^{Nn}`. -/
def consensusVec (N : ℕ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : StateSpace N n :=
  WithLp.toLp 2 (fun _ : Fin N ↦ v)

@[simp]
lemma consensusVec_apply (N : ℕ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    consensusVec N v i = v := by rfl

lemma consensusVec_zero (N n : ℕ) :
    consensusVec N (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  apply PiLp.ext; intro i; rfl

lemma consensusVec_add (N : ℕ) {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    consensusVec N (u + v) = consensusVec N u + consensusVec N v := by
  apply PiLp.ext; intro i; rfl

lemma consensusVec_smul (N : ℕ) {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    consensusVec N (c • v) = c • consensusVec N v := by
  apply PiLp.ext; intro i; rfl

/-- Average across agents `x̄ = (1 / N) ∑_i x_i`. -/
def avgVec {N n : ℕ} (x : StateSpace N n) : EuclideanSpace ℝ (Fin n) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, x i

lemma avgVec_def {N n : ℕ} (x : StateSpace N n) :
    avgVec x = ((N : ℝ)⁻¹) • ∑ i : Fin N, x i := by rfl

@[simp]
lemma avgVec_zero {N n : ℕ} : avgVec (0 : StateSpace N n) = 0 := by
  simp [avgVec]

lemma avgVec_add {N n : ℕ} (x y : StateSpace N n) :
    avgVec (x + y) = avgVec x + avgVec y := by
  simp [avgVec, Finset.sum_add_distrib, smul_add]

lemma avgVec_smul {N n : ℕ} (c : ℝ) (x : StateSpace N n) :
    avgVec (c • x) = c • avgVec x := by
  rw [avgVec_def, avgVec_def, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  rfl

@[simp]
lemma avgVec_consensusVec {N n : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin n)) :
    avgVec (consensusVec N v) = v := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [avgVec_def]
  simp only [consensusVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Consensus disagreement vector `x_⊥ = x - 1_{N,n} x̄`. -/
def disagreeVec {N n : ℕ} (x : StateSpace N n) : StateSpace N n :=
  x - consensusVec N (avgVec x)

lemma disagreeVec_def {N n : ℕ} (x : StateSpace N n) :
    disagreeVec x = x - consensusVec N (avgVec x) := by rfl

@[simp]
lemma disagreeVec_apply {N n : ℕ} (x : StateSpace N n) (i : Fin N) :
    disagreeVec x i = x i - avgVec x := by rfl

@[simp]
lemma disagreeVec_zero {N n : ℕ} : disagreeVec (0 : StateSpace N n) = 0 := by
  simp [disagreeVec, consensusVec_zero]

lemma sum_disagreeVec {N n : ℕ} [NeZero N] (x : StateSpace N n) :
    ∑ i : Fin N, disagreeVec x i = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [disagreeVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [avgVec_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul, sub_self]

@[simp]
lemma avgVec_disagreeVec {N n : ℕ} [NeZero N] (x : StateSpace N n) :
    avgVec (disagreeVec x) = 0 := by
  rw [avgVec_def, sum_disagreeVec, smul_zero]

lemma inner_consensusVec_disagreeVec {N n : ℕ} [NeZero N]
    (v : EuclideanSpace ℝ (Fin n)) (x : StateSpace N n) :
    ⟪consensusVec N v, disagreeVec x⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp only [consensusVec_apply]
  rw [← inner_sum]
  change ⟪v, ∑ i : Fin N, disagreeVec x i⟫ = 0
  rw [sum_disagreeVec, inner_zero_right]

lemma norm_sq_consensusVec {N n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖consensusVec N v‖ ^ 2 = (N : ℝ) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [consensusVec, Finset.sum_const, nsmul_eq_mul]

/-- Exact Pythagorean decomposition `‖x‖^2 = N ‖avgVec x‖^2 + ‖disagreeVec x‖^2`. -/
lemma norm_sq_eq_consensus_add_disagree {N n : ℕ} [NeZero N] (x : StateSpace N n) :
    ‖x‖ ^ 2 = (N : ℝ) * ‖avgVec x‖ ^ 2 + ‖disagreeVec x‖ ^ 2 := by
  have hdecomp : x = consensusVec N (avgVec x) + disagreeVec x := by
    simp [disagreeVec]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, inner_consensusVec_disagreeVec, norm_sq_consensusVec]
  ring

/-! ### 4. Stacked Gradient / Pair Operators and Network ADMM Operators -/

/-- Stacked gradient operator `G(x) = col(∇f_1(x_1), …, ∇f_N(x_N))`. -/
def stackGrad {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : StateSpace N n) : StateSpace N n :=
  WithLp.toLp 2 (fun i : Fin N ↦ g i (x i))

@[simp]
lemma stackGrad_apply {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : StateSpace N n) (i : Fin N) :
    stackGrad g x i = g i (x i) := by rfl

/-- Stacked pair operator `v(x) = col((x_1, ∇f_1(x_1)), …, (x_N, ∇f_N(x_N)))`. -/
def stackPair {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : StateSpace N n) : TotalVec N n :=
  WithLp.toLp 2 (fun i : Fin N ↦ WithLp.toLp 2 (x i, g i (x i)))

@[simp]
lemma stackPair_apply {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : StateSpace N n) (i : Fin N) :
    stackPair g x i = WithLp.toLp 2 (x i, g i (x i)) := by rfl

lemma lipschitzWith_stackGrad {N n : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) :
    LipschitzWith L (stackGrad g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    ← Real.sqrt_sq (NNReal.coe_nonneg L), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hg i).dist_le_mul (x i) (y i)
  rw [dist_eq_norm, dist_eq_norm] at hi
  simpa [stackGrad, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- Scaling weight `h_i = 1 / (1 + ρ d_i)` of agent `i` in `H` and `ℋ`. -/
def agentWeight {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (i : Fin N) : ℝ :=
  (1 + ρ * (G.degree i : ℝ))⁻¹

lemma agentWeight_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (i : Fin N) :
    agentWeight G ρ i = (1 + ρ * (G.degree i : ℝ))⁻¹ := by rfl

lemma agentWeight_pos {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (i : Fin N) :
    0 < agentWeight G ρ i := by
  unfold agentWeight
  positivity

lemma agentWeight_le_one {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin N) :
    agentWeight G ρ i ≤ 1 := by
  unfold agentWeight
  have h1 : (1 : ℝ) ≤ 1 + ρ * (G.degree i : ℝ) := by
    have : 0 ≤ ρ * (G.degree i : ℝ) := mul_nonneg hρ (Nat.cast_nonneg _)
    linarith
  exact inv_le_one_of_one_le₀ h1

/-- Block-diagonal scaling operator `H : ℝ^{Nn} → ℝ^{Nn}` with blocks `(1 + ρ d_i)⁻¹ I_n`. -/
def scaleOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    StateSpace N n →ₗ[ℝ] StateSpace N n where
  toFun x := WithLp.toLp 2 (fun i ↦ agentWeight G ρ i • x i)
  map_add' x y := by
    apply PiLp.ext; intro i; exact smul_add (agentWeight G ρ i) (x i) (y i)
  map_smul' c x := by
    apply PiLp.ext; intro i; exact smul_comm (agentWeight G ρ i) c (x i)

@[simp]
lemma scaleOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (x : StateSpace N n) (i : Fin N) :
    scaleOp G ρ x i = agentWeight G ρ i • x i := by rfl

/-- Block-diagonal scaling operator `ℋ : ℝ^{2Nn} → ℝ^{2Nn}` with blocks `(1 + ρ d_i)⁻¹ I_{2n}`. -/
def dualScaleOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    TotalVec N n →ₗ[ℝ] TotalVec N n where
  toFun v := WithLp.toLp 2 (fun i ↦ agentWeight G ρ i • v i)
  map_add' v w := by
    apply PiLp.ext; intro i; exact smul_add (agentWeight G ρ i) (v i) (w i)
  map_smul' c v := by
    apply PiLp.ext; intro i; exact smul_comm (agentWeight G ρ i) c (v i)

@[simp]
lemma dualScaleOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (v : TotalVec N n) (i : Fin N) :
    dualScaleOp G ρ v i = agentWeight G ρ i • v i := by rfl

/-- Permutation operator `P : ℝ^{2nd} → ℝ^{2nd}` swapping arc `(i, j)` with `(j, i)`. -/
def swapOp {N n : ℕ} (G : SimpleGraph (Fin N)) :
    DualSpace G n →ₗ[ℝ] DualSpace G n where
  toFun z := WithLp.toLp 2 (fun e ↦ z (arcSwap e))
  map_add' z w := by apply PiLp.ext; intro e; rfl
  map_smul' c z := by apply PiLp.ext; intro e; rfl

@[simp]
lemma swapOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) (z : DualSpace G n) (e : Arc G) :
    swapOp G z e = z (arcSwap e) := by rfl

@[simp]
lemma swapOp_swapOp {N n : ℕ} (G : SimpleGraph (Fin N)) (z : DualSpace G n) :
    swapOp G (swapOp G z) = z := by
  apply PiLp.ext; intro e; simp

/-- Incidence operator `A : ℝ^{2Nn} → ℝ^{2nd}` repeating agent `i`'s pair on outgoing arcs. -/
def incOp {N n : ℕ} (G : SimpleGraph (Fin N)) :
    TotalVec N n →ₗ[ℝ] DualSpace G n where
  toFun v := WithLp.toLp 2 (fun e ↦ v e.1.1)
  map_add' v w := by apply PiLp.ext; intro e; rfl
  map_smul' c v := by apply PiLp.ext; intro e; rfl

@[simp]
lemma incOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) (v : TotalVec N n) (e : Arc G) :
    incOp G v e = v e.1.1 := by rfl

/-- Adjoint incidence operator `Aᵀ : ℝ^{2nd} → ℝ^{2Nn}` summing outgoing arcs per agent. -/
def incAdjOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    DualSpace G n →ₗ[ℝ] TotalVec N n where
  toFun z := WithLp.toLp 2 (fun i ↦ ∑ e ∈ Finset.univ.filter (fun e : Arc G ↦ e.1.1 = i), z e)
  map_add' z w := by apply PiLp.ext; intro i; exact Finset.sum_add_distrib
  map_smul' c z := by apply PiLp.ext; intro i; exact (Finset.smul_sum (r := c)).symm

@[simp]
lemma incAdjOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : DualSpace G n) (i : Fin N) :
    incAdjOp G z i = ∑ e ∈ Finset.univ.filter (fun e : Arc G ↦ e.1.1 = i), z e := by rfl

/-- First-component adjoint incidence `A_xᵀ : ℝ^{2nd} → ℝ^{Nn}`. -/
def incXAdjOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    DualSpace G n →ₗ[ℝ] StateSpace N n where
  toFun z := WithLp.toLp 2 (fun i ↦ ((incAdjOp G z i).ofLp).1)
  map_add' z w := by apply PiLp.ext; intro i; simp [map_add, WithLp.ofLp_add]
  map_smul' c z := by apply PiLp.ext; intro i; simp [map_smul, WithLp.ofLp_smul]

@[simp]
lemma incXAdjOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : DualSpace G n) (i : Fin N) :
    incXAdjOp G z i = ((incAdjOp G z i).ofLp).1 := by rfl

/-- Second-component adjoint incidence `A_∇ᵀ : ℝ^{2nd} → ℝ^{Nn}`. -/
def incGAdjOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    DualSpace G n →ₗ[ℝ] StateSpace N n where
  toFun z := WithLp.toLp 2 (fun i ↦ ((incAdjOp G z i).ofLp).2)
  map_add' z w := by apply PiLp.ext; intro i; simp [map_add, WithLp.ofLp_add]
  map_smul' c z := by apply PiLp.ext; intro i; simp [map_smul, WithLp.ofLp_smul]

@[simp]
lemma incGAdjOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (z : DualSpace G n) (i : Fin N) :
    incGAdjOp G z i = ((incAdjOp G z i).ofLp).2 := by rfl

/-- ADMM operator `K = I + P - 2 ρ P A ℋ Aᵀ` on `DualSpace G n` (eq. (15b)). -/
def admmOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ) :
    DualSpace G n →ₗ[ℝ] DualSpace G n :=
  LinearMap.id + swapOp G -
    (2 * ρ) • ((swapOp G).comp ((incOp G).comp ((dualScaleOp G ρ).comp (incAdjOp G))))

lemma admmOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) (e : Arc G) :
    admmOp G ρ z e =
      z e + z (arcSwap e) - (2 * ρ) • (agentWeight G ρ e.1.2 • incAdjOp G z e.1.2) := by
  simp [admmOp]

/-! ### 5. Algorithm 1 (ATG): Local Form, Aggregate Form, and Equivalence -/

/-- Closed-form local `(y_i, s_i)` update of Algorithm 1 (eq. (14a)). -/
def atgLocalYS {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : StateSpace N n) (z : DualSpace G n) (i : Fin N) : DualVec n :=
  agentWeight G ρ i •
    (WithLp.toLp 2 (x i, g i (x i)) +
      ∑ j : G.neighborFinset i, z ⟨(i, j.1), (G.mem_neighborFinset i j.1).1 j.2⟩)

/-- Local message `m_{ij}` transmitted by agent `i` to neighbor `j` (eq. (15)). -/
def atgLocalMsg {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : StateSpace N n) (z : DualSpace G n) (e : Arc G) : DualVec n :=
  -z e + (2 * ρ) • atgLocalYS G g ρ x z e.1.1

/-- One synchronous iteration of Algorithm 1 (`algo:algo`, ATG) in local agent form. -/
def atgLocalStep {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (s : StateSpace N n × DualSpace G n) :
    StateSpace N n × DualSpace G n :=
  let x := s.1
  let z := s.2
  let xNext : StateSpace N n := WithLp.toLp 2 fun i ↦
    let ys := (atgLocalYS G g ρ x z i).ofLp
    x i + γ • (ys.1 - x i) - (γ * δ) • ys.2
  let zNext : DualSpace G n := WithLp.toLp 2 fun e ↦
    (1 - α) • z e + α • atgLocalMsg G g ρ x z (arcSwap e)
  (xNext, zNext)

/-- Aggregate form of Algorithm 1 (`eq:algo_aggregate_form`). -/
def atgAggStep {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (s : StateSpace N n × DualSpace G n) :
    StateSpace N n × DualSpace G n :=
  let x := s.1
  let z := s.2
  let xNext := x + γ • (scaleOp G ρ (x + incXAdjOp G z) - x) -
    (γ * δ) • scaleOp G ρ (stackGrad g x + incGAdjOp G z)
  let zNext := z - α • admmOp G ρ z +
    (2 * α * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g x)))
  (xNext, zNext)

lemma atgAggStep_fst {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (x : StateSpace N n) (z : DualSpace G n) :
    (atgAggStep G g γ δ α ρ (x, z)).1 =
      x + γ • (scaleOp G ρ (x + incXAdjOp G z) - x) -
        (γ * δ) • scaleOp G ρ (stackGrad g x + incGAdjOp G z) := by rfl

lemma atgAggStep_snd {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (x : StateSpace N n) (z : DualSpace G n) :
    (atgAggStep G g γ δ α ρ (x, z)).2 =
      z - α • admmOp G ρ z +
        (2 * α * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g x))) := by rfl

/-- Exact equivalence between the local agent formulation (`algo:algo`) and the aggregate
matrix formulation (`eq:algo_aggregate_form`) of ATG. -/
theorem atgLocalStep_eq_atgAggStep {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (s : StateSpace N n × DualSpace G n) :
    atgLocalStep G g γ δ α ρ s = atgAggStep G g γ δ α ρ s := by
  rcases s with ⟨x, z⟩
  have hys : ∀ i, atgLocalYS G g ρ x z i =
      dualScaleOp G ρ (stackPair g x + incAdjOp G z) i := by
    intro i
    simp [atgLocalYS, sum_arcs_out_eq_sum_neighborFinset]
  refine Prod.ext ?_ ?_
  · apply PiLp.ext; intro i; apply PiLp.ext; intro j
    simp only [atgLocalStep, atgAggStep, hys, dualScaleOp_apply, PiLp.add_apply,
      stackPair_apply, incAdjOp_apply, scaleOp_apply, incXAdjOp_apply, incGAdjOp_apply,
      stackGrad_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, WithLp.ofLp_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  · apply PiLp.ext; intro e
    simp only [atgLocalStep, atgAggStep, atgLocalMsg, hys, admmOp_apply, swapOp_apply,
      incOp_apply, dualScaleOp_apply, stackPair_apply, arcSwap_fst,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    module

/-- Trajectory of Algorithm 1 (ATG) starting from `(x^0, z^0)`. -/
def atgTraj {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    ℕ → StateSpace N n × DualSpace G n :=
  fun t ↦ (atgLocalStep G g γ δ α ρ)^[t] (x₀, z₀)

@[simp]
lemma atgTraj_zero {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    atgTraj G g γ δ α ρ x₀ z₀ 0 = (x₀, z₀) := by rfl

lemma atgTraj_succ {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    atgTraj G g γ δ α ρ x₀ z₀ (t + 1) =
      atgLocalStep G g γ δ α ρ (atgTraj G g γ δ α ρ x₀ z₀ t) := by
  simp [atgTraj, Function.iterate_succ_apply']

/-- Quadratic optimality of the closed-form ADMM primal update `atgLocalYS` for eq. (13a). -/
theorem atgLocalYS_isMinOn_quadratic {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (x : StateSpace N n) (z : DualSpace G n) (i : Fin N) (u : DualVec n) :
    let u₀ := atgLocalYS G g ρ x z i;
    let v_i : DualVec n := WithLp.toLp 2 (x i, g i (x i));
    let zsum : DualVec n := ∑ j : G.neighborFinset i,
      z ⟨(i, j.1), (G.mem_neighborFinset i j.1).1 j.2⟩;
    let obj : DualVec n → ℝ := fun w ↦
      (1 / 2 : ℝ) * ‖w - v_i‖ ^ 2 - ⟪w, zsum⟫ + (ρ * (G.degree i : ℝ) / 2) * ‖w‖ ^ 2;
    obj u₀ ≤ obj u := by
  intro u₀ v_i zsum obj
  have hden : 0 < 1 + ρ * (G.degree i : ℝ) := by positivity
  have hu₀ : (1 + ρ * (G.degree i : ℝ)) • u₀ = v_i + zsum := by
    simp [u₀, atgLocalYS, agentWeight, v_i, zsum, smul_smul, mul_inv_cancel₀ (ne_of_gt hden)]
  have hdiff : obj u - obj u₀ = ((1 + ρ * (G.degree i : ℝ)) / 2) * ‖u - u₀‖ ^ 2 := by
    dsimp only [obj]
    have h1 : ‖u - v_i‖ ^ 2 - ‖u₀ - v_i‖ ^ 2 =
        ‖u - u₀‖ ^ 2 + 2 * ⟪u - u₀, u₀ - v_i⟫ := by
      have hsub : u - v_i = (u - u₀) + (u₀ - v_i) := by abel
      conv_lhs => rw [hsub]
      rw [norm_add_sq_real]
      ring
    have h2 : ‖u‖ ^ 2 - ‖u₀‖ ^ 2 = ‖u - u₀‖ ^ 2 + 2 * ⟪u - u₀, u₀⟫ := by
      have hsub : u = (u - u₀) + u₀ := by abel
      conv_lhs => rw [hsub]
      rw [norm_add_sq_real]
      ring
    have h3 : ⟪u, zsum⟫ - ⟪u₀, zsum⟫ = ⟪u - u₀, zsum⟫ := by
      rw [inner_sub_left]
    have h4 : ⟪u - u₀, u₀ - v_i⟫ - ⟪u - u₀, zsum⟫ +
        (ρ * (G.degree i : ℝ)) * ⟪u - u₀, u₀⟫ = 0 := by
      have hcomb : (u₀ - v_i) - zsum + (ρ * (G.degree i : ℝ)) • u₀ = 0 := by
        have : (1 + ρ * (G.degree i : ℝ)) • u₀ = u₀ + (ρ * (G.degree i : ℝ)) • u₀ := by
          rw [add_smul, one_smul]
        rw [this] at hu₀
        calc
          (u₀ - v_i) - zsum + (ρ * (G.degree i : ℝ)) • u₀
              = (u₀ + (ρ * (G.degree i : ℝ)) • u₀) - (v_i + zsum) := by abel
          _ = 0 := sub_eq_zero.2 hu₀
      calc
        ⟪u - u₀, u₀ - v_i⟫ - ⟪u - u₀, zsum⟫ + (ρ * (G.degree i : ℝ)) * ⟪u - u₀, u₀⟫
            = ⟪u - u₀, (u₀ - v_i) - zsum + (ρ * (G.degree i : ℝ)) • u₀⟫ := by
                simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
        _ = 0 := by rw [hcomb, inner_zero_right]
    linear_combination (1 / 2 : ℝ) * h1 + (ρ * (G.degree i : ℝ) / 2) * h2 - h3 + h4
  have hnonneg : 0 ≤ ((1 + ρ * (G.degree i : ℝ)) / 2) * ‖u - u₀‖ ^ 2 := by positivity
  linarith

/-! ### 6. Assumption 3 (Network Imperfections) and Algorithm 2 (R-ATG) -/

/-- Essentially cyclic activation of agents `λ_i(t)` and directed links `ψ_{ij}(t)` over every
window `[t + 1, t + Tmax]` (first part of Assumption 3, `ass:imperfections`). -/
def IsEssentiallyCyclic {N : ℕ} (G : SimpleGraph (Fin N))
    (lam : ℕ → Fin N → Bool) (psi : ℕ → Arc G → Bool) (Tmax : ℕ) : Prop :=
  1 ≤ Tmax ∧
    ∀ t : ℕ,
      (∀ i : Fin N, ∃ τ ∈ Finset.Icc (t + 1) (t + Tmax), lam τ i = true) ∧
      (∀ e : Arc G, ∃ τ ∈ Finset.Icc (t + 1) (t + Tmax), psi τ e = true)

lemma isEssentiallyCyclic_def {N : ℕ} (G : SimpleGraph (Fin N))
    (lam : ℕ → Fin N → Bool) (psi : ℕ → Arc G → Bool) (Tmax : ℕ) :
    IsEssentiallyCyclic G lam psi Tmax =
      (1 ≤ Tmax ∧ ∀ t : ℕ,
        (∀ i : Fin N, ∃ τ ∈ Finset.Icc (t + 1) (t + Tmax), lam τ i = true) ∧
        (∀ e : Arc G, ∃ τ ∈ Finset.Icc (t + 1) (t + Tmax), psi τ e = true)) := by rfl

/-- Uniform Cesàro time average `lim_{T → ∞} (1 / T) ∑_{τ = t + 1}^{t + T} s(τ) = s_av`
uniformly in `t ∈ ℕ`. -/
def HasUniformTimeAvg (s : ℕ → ℝ) (s_av : ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ,
    |((T : ℝ)⁻¹) * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s τ) - s_av| < ε

lemma hasUniformTimeAvg_def (s : ℕ → ℝ) (s_av : ℝ) :
    HasUniformTimeAvg s s_av =
      (∀ ε > 0, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ,
        |((T : ℝ)⁻¹) * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s τ) - s_av| < ε) := by rfl

/-- Boolean indicator as a real number in `{0, 1}`. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

@[simp]
lemma boolInd_true : boolInd true = 1 := by rfl

@[simp]
lemma boolInd_false : boolInd false = 0 := by rfl

lemma boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by
  cases b <;> norm_num [boolInd]

lemma boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by
  cases b <;> norm_num [boolInd]

/-- Paper's Assumption 3 (`ass:imperfections`): essentially cyclic `λ_i` and `ψ_{ij} = λ_i β_{ij}`
with uniform time averages for `λ_i`. -/
def HasNetworkImperfections {N : ℕ} (G : SimpleGraph (Fin N))
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool) : Prop :=
  let psi : ℕ → Arc G → Bool := fun t e ↦ lam t e.1.1 && beta t e
  (∃ Tmax : ℕ, IsEssentiallyCyclic G lam psi Tmax) ∧
    (∀ i : Fin N, ∃ lam_av : ℝ, HasUniformTimeAvg (fun t ↦ boolInd (lam t i)) lam_av)

lemma hasNetworkImperfections_def {N : ℕ} (G : SimpleGraph (Fin N))
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool) :
    HasNetworkImperfections G lam beta =
      ((∃ Tmax : ℕ, IsEssentiallyCyclic G lam (fun t e ↦ lam t e.1.1 && beta t e) Tmax) ∧
        (∀ i : Fin N, ∃ lam_av : ℝ, HasUniformTimeAvg (fun t ↦ boolInd (lam t i)) lam_av)) := by
  rfl

/-- Strengthened uniform-average hypothesis on the link indicators `ψ_{ij} = λ_i β_{ij}` needed
for the sharp averaging repair of Lemma 5 and Theorems 3–4. -/
def HasUniformLinkAverages {N : ℕ} (G : SimpleGraph (Fin N))
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool) : Prop :=
  let psi : ℕ → Arc G → Bool := fun t e ↦ lam t e.1.1 && beta t e
  ∀ e : Arc G, ∃ psi_av : ℝ, HasUniformTimeAvg (fun t ↦ boolInd (psi t e)) psi_av

lemma hasUniformLinkAverages_def {N : ℕ} (G : SimpleGraph (Fin N))
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool) :
    HasUniformLinkAverages G lam beta =
      (∀ e : Arc G, ∃ psi_av : ℝ,
        HasUniformTimeAvg (fun t ↦ boolInd (lam t e.1.1 && beta t e)) psi_av) := by
  rfl

/-- Any `{0, 1}` sequence that equals `1` at least once in every window `[t + 1, t + Tmax]`
and has uniform time average `s_av` satisfies `1 / Tmax ≤ s_av ≤ 1`. -/
lemma hasUniformTimeAvg_bounds_of_cyclic {s : ℕ → Bool} {Tmax : ℕ} {s_av : ℝ}
    (hTmax : 1 ≤ Tmax)
    (hcyc : ∀ t : ℕ, ∃ τ ∈ Finset.Icc (t + 1) (t + Tmax), s τ = true)
    (havg : HasUniformTimeAvg (fun t ↦ boolInd (s t)) s_av) :
    (Tmax : ℝ)⁻¹ ≤ s_av ∧ s_av ≤ 1 := by
  constructor
  · by_contra hlt
    push Not at hlt
    set ε := ((Tmax : ℝ)⁻¹ - s_av) / 2 with hε_def
    have hε : 0 < ε := by linarith
    rcases havg ε hε with ⟨T₀, _, hT₀⟩
    set k := max T₀ 1
    have hkT : T₀ ≤ k * Tmax := by
      have : k ≤ k * Tmax := Nat.le_mul_of_pos_right k (by omega)
      exact le_trans (le_max_left _ _) this
    have hbound := hT₀ (k * Tmax) hkT 0
    have hsum_ge : (k : ℝ) ≤ ∑ τ ∈ Finset.Icc 1 (k * Tmax), boolInd (s τ) := by
      have hpart : ∀ m : ℕ, (m : ℝ) ≤ ∑ τ ∈ Finset.Icc 1 (m * Tmax), boolInd (s τ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hdisj : Disjoint (Finset.Icc 1 (m * Tmax))
              (Finset.Icc (m * Tmax + 1) ((m + 1) * Tmax)) := by
            rw [Finset.disjoint_left]
            intro a ha hb
            rw [Finset.mem_Icc] at ha hb
            omega
          have hunion : Finset.Icc 1 ((m + 1) * Tmax) =
              Finset.Icc 1 (m * Tmax) ∪ Finset.Icc (m * Tmax + 1) ((m + 1) * Tmax) := by
            ext a
            simp only [Finset.mem_Icc, Finset.mem_union]
            have hmul : (m + 1) * Tmax = m * Tmax + Tmax := by ring
            omega
          rw [hunion, Finset.sum_union hdisj, Nat.cast_succ]
          rcases hcyc (m * Tmax) with ⟨τ, hτ, hsτ⟩
          have hmul : (m + 1) * Tmax = m * Tmax + Tmax := by ring
          have hτ' : τ ∈ Finset.Icc (m * Tmax + 1) ((m + 1) * Tmax) := by
            simpa [hmul] using hτ
          have hwin : (1 : ℝ) ≤
              ∑ x ∈ Finset.Icc (m * Tmax + 1) ((m + 1) * Tmax), boolInd (s x) := by
            calc
              (1 : ℝ) = boolInd (s τ) := by simp [hsτ]
              _ ≤ ∑ x ∈ Finset.Icc (m * Tmax + 1) ((m + 1) * Tmax), boolInd (s x) :=
                  Finset.single_le_sum (fun x _ ↦ boolInd_nonneg (s x)) hτ'
          linarith
      exact hpart k
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    have hTmax_pos : (0 : ℝ) < (Tmax : ℝ) := Nat.cast_pos.2 (by omega)
    have havg_ge : (Tmax : ℝ)⁻¹ ≤
        (((k * Tmax : ℕ) : ℝ)⁻¹) * ∑ τ ∈ Finset.Icc 1 (k * Tmax), boolInd (s τ) := by
      rw [Nat.cast_mul, mul_inv]
      calc
        (Tmax : ℝ)⁻¹ = (k : ℝ)⁻¹ * (Tmax : ℝ)⁻¹ * (k : ℝ) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hTmax_pos]
        _ ≤ (k : ℝ)⁻¹ * (Tmax : ℝ)⁻¹ * ∑ τ ∈ Finset.Icc 1 (k * Tmax), boolInd (s τ) := by
          gcongr
    have habs : -ε < (((k * Tmax : ℕ) : ℝ)⁻¹) *
        (∑ τ ∈ Finset.Icc 1 (k * Tmax), boolInd (s τ)) - s_av ∧
        (((k * Tmax : ℕ) : ℝ)⁻¹) *
        (∑ τ ∈ Finset.Icc 1 (k * Tmax), boolInd (s τ)) - s_av < ε := by
      simpa using abs_lt.1 hbound
    linarith
  · by_contra hgt
    push Not at hgt
    set ε := (s_av - 1) / 2 with hε_def
    have hε : 0 < ε := by linarith
    rcases havg ε hε with ⟨T₀, hT₀_ge, hT₀⟩
    have hbound := hT₀ T₀ le_rfl 0
    have hsum_le : ∑ τ ∈ Finset.Icc 1 T₀, boolInd (s τ) ≤ (T₀ : ℝ) := by
      calc
        ∑ τ ∈ Finset.Icc 1 T₀, boolInd (s τ)
            ≤ ∑ _τ ∈ Finset.Icc 1 T₀, (1 : ℝ) :=
              Finset.sum_le_sum fun τ _ ↦ boolInd_le_one (s τ)
        _ = (T₀ : ℝ) := by simp
    have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.2 (by omega)
    have havg_le : ((T₀ : ℝ)⁻¹) * ∑ τ ∈ Finset.Icc 1 T₀, boolInd (s τ) ≤ 1 := by
      calc
        ((T₀ : ℝ)⁻¹) * ∑ τ ∈ Finset.Icc 1 T₀, boolInd (s τ)
            ≤ ((T₀ : ℝ)⁻¹) * (T₀ : ℝ) := by gcongr
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hT₀_pos)
    have habs := abs_lt.1 hbound
    simp only [Nat.zero_add] at habs
    linarith

/-- Diagonal agent activation operator `Λ(t) : ℝ^{Nn} → ℝ^{Nn}` (Section VI.A). -/
def agentActOp {N n : ℕ} (lam : Fin N → Bool) : StateSpace N n →ₗ[ℝ] StateSpace N n where
  toFun x := WithLp.toLp 2 (fun i ↦ boolInd (lam i) • x i)
  map_add' x y := by apply PiLp.ext; intro i; exact smul_add (boolInd (lam i)) (x i) (y i)
  map_smul' c x := by apply PiLp.ext; intro i; exact smul_comm (boolInd (lam i)) c (x i)

@[simp]
lemma agentActOp_apply {N n : ℕ} (lam : Fin N → Bool) (x : StateSpace N n) (i : Fin N) :
    agentActOp lam x i = boolInd (lam i) • x i := by rfl

/-- Diagonal link activation operator `Ψ(t) : ℝ^{2nd} → ℝ^{2nd}` (Section VI.A). -/
def linkActOp {N n : ℕ} (G : SimpleGraph (Fin N)) (psi : Arc G → Bool) :
    DualSpace G n →ₗ[ℝ] DualSpace G n where
  toFun z := WithLp.toLp 2 (fun e ↦ boolInd (psi e) • z e)
  map_add' z w := by apply PiLp.ext; intro e; exact smul_add (boolInd (psi e)) (z e) (w e)
  map_smul' c z := by apply PiLp.ext; intro e; exact smul_comm (boolInd (psi e)) c (z e)

@[simp]
lemma linkActOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) (psi : Arc G → Bool)
    (z : DualSpace G n) (e : Arc G) :
    linkActOp G psi z e = boolInd (psi e) • z e := by rfl

/-- One iteration of Algorithm 2 (`algo:ralgo`, R-ATG) in local agent form. -/
def ratgLocalStep {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : Fin N → Bool) (beta : Arc G → Bool)
    (s : StateSpace N n × DualSpace G n) : StateSpace N n × DualSpace G n :=
  let x := s.1
  let z := s.2
  let xNext : StateSpace N n := WithLp.toLp 2 fun i ↦
    if lam i then
      let ys := (atgLocalYS G g ρ x z i).ofLp
      x i + γ • (ys.1 - x i) - (γ * δ) • ys.2
    else
      x i
  let zNext : DualSpace G n := WithLp.toLp 2 fun e ↦
    if lam e.1.1 && beta e then
      (1 - α) • z e + α • atgLocalMsg G g ρ x z (arcSwap e)
    else
      z e
  (xNext, zNext)

/-- Aggregate form of Algorithm 2 (`eq:ralgo_aggregate`). -/
def ratgAggStep {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : Fin N → Bool) (beta : Arc G → Bool)
    (s : StateSpace N n × DualSpace G n) : StateSpace N n × DualSpace G n :=
  let x := s.1
  let z := s.2
  let psi : Arc G → Bool := fun e ↦ lam e.1.1 && beta e
  let xNext := x + γ • agentActOp lam (scaleOp G ρ (x + incXAdjOp G z) - x) -
    (γ * δ) • agentActOp lam (scaleOp G ρ (stackGrad g x + incGAdjOp G z))
  let zNext := z - α • linkActOp G psi (admmOp G ρ z -
    (2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g x))))
  (xNext, zNext)

lemma ratgAggStep_fst {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : Fin N → Bool) (beta : Arc G → Bool)
    (x : StateSpace N n) (z : DualSpace G n) :
    (ratgAggStep G g γ δ α ρ lam beta (x, z)).1 =
      x + γ • agentActOp lam (scaleOp G ρ (x + incXAdjOp G z) - x) -
        (γ * δ) • agentActOp lam (scaleOp G ρ (stackGrad g x + incGAdjOp G z)) := by rfl

lemma ratgAggStep_snd {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : Fin N → Bool) (beta : Arc G → Bool)
    (x : StateSpace N n) (z : DualSpace G n) :
    (ratgAggStep G g γ δ α ρ lam beta (x, z)).2 =
      z - α • linkActOp G (fun e ↦ lam e.1.1 && beta e) (admmOp G ρ z -
        (2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g x)))) := by rfl

/-- Exact equivalence between local (`algo:ralgo`) and aggregate (`eq:ralgo_aggregate`) R-ATG. -/
theorem ratgLocalStep_eq_ratgAggStep {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : Fin N → Bool) (beta : Arc G → Bool)
    (s : StateSpace N n × DualSpace G n) :
    ratgLocalStep G g γ δ α ρ lam beta s = ratgAggStep G g γ δ α ρ lam beta s := by
  rcases s with ⟨x, z⟩
  have hys : ∀ i, atgLocalYS G g ρ x z i =
      dualScaleOp G ρ (stackPair g x + incAdjOp G z) i := by
    intro i
    simp [atgLocalYS, sum_arcs_out_eq_sum_neighborFinset]
  refine Prod.ext ?_ ?_
  · apply PiLp.ext; intro i; apply PiLp.ext; intro j
    cases hli : lam i
    · simp [ratgLocalStep, ratgAggStep, hli]
    · simp only [ratgLocalStep, ratgAggStep, hli, hys, ↓reduceIte, boolInd_true, one_smul,
        agentActOp_apply, dualScaleOp_apply, PiLp.add_apply, stackPair_apply, incAdjOp_apply,
        scaleOp_apply, incXAdjOp_apply, incGAdjOp_apply, stackGrad_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_smul, WithLp.ofLp_add,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  · apply PiLp.ext; intro e
    cases hpsi : (lam e.1.1 && beta e)
    · simp only [ratgLocalStep, ratgAggStep, hpsi, Bool.false_eq_true, ↓reduceIte, boolInd_false,
        linkActOp_apply, PiLp.sub_apply, PiLp.smul_apply, zero_smul, smul_zero, sub_zero]
    · simp only [ratgLocalStep, ratgAggStep, hpsi, atgLocalMsg, hys, ↓reduceIte,
        boolInd_true, one_smul, linkActOp_apply, admmOp_apply, swapOp_apply, incOp_apply,
        dualScaleOp_apply, stackPair_apply, arcSwap_fst,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
      module

/-- Time-varying trajectory of Algorithm 2 (R-ATG) starting from `(x^0, z^0)`. -/
def ratgTraj {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    ℕ → StateSpace N n × DualSpace G n
  | 0 => (x₀, z₀)
  | t + 1 => ratgLocalStep G g γ δ α ρ (lam t) (beta t)
      (ratgTraj G g γ δ α ρ lam beta x₀ z₀ t)

@[simp]
lemma ratgTraj_zero {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    ratgTraj G g γ δ α ρ lam beta x₀ z₀ 0 = (x₀, z₀) := by rfl

lemma ratgTraj_succ {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    ratgTraj G g γ δ α ρ lam beta x₀ z₀ (t + 1) =
      ratgLocalStep G g γ δ α ρ (lam t) (beta t)
        (ratgTraj G g γ δ α ρ lam beta x₀ z₀ t) := by rfl

/-! ### 7. Disturbed R-ATG and Disturbed ATG (Section VII, eq. (56) & Remark 4) -/

/-- Additive error vector `e = (e_x, e_z) ∈ ℝ^{(N + 2d) n}` equipped with the Euclidean norm. -/
abbrev ErrSpace {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ) :=
  WithLp 2 (StateSpace N n × DualSpace G n)

/-- Disturbed R-ATG trajectory (`eq:algo_with_errrors_aggregate`) with additive errors `e_t`. -/
def ratgErrTraj {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (err : ℕ → ErrSpace G n) (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    ℕ → StateSpace N n × DualSpace G n
  | 0 => (x₀, z₀)
  | t + 1 =>
      let prev := ratgAggStep G g γ δ α ρ (lam t) (beta t)
        (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ t)
      (prev.1 + (err t).ofLp.1, prev.2 + (err t).ofLp.2)

@[simp]
lemma ratgErrTraj_zero {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (err : ℕ → ErrSpace G n) (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ 0 = (x₀, z₀) := by rfl

lemma ratgErrTraj_succ {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (err : ℕ → ErrSpace G n) (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ (t + 1) =
      let prev := ratgAggStep G g γ δ α ρ (lam t) (beta t)
        (ratgErrTraj G g γ δ α ρ lam beta err x₀ z₀ t)
      (prev.1 + (err t).ofLp.1, prev.2 + (err t).ofLp.2) := by rfl

/-- Disturbed ATG trajectory (Remark 4 in Section VII) with additive errors `e_t`. -/
def atgErrTraj {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (err : ℕ → ErrSpace G n) (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    ℕ → StateSpace N n × DualSpace G n
  | 0 => (x₀, z₀)
  | t + 1 =>
      let prev := atgAggStep G g γ δ α ρ (atgErrTraj G g γ δ α ρ err x₀ z₀ t)
      (prev.1 + (err t).ofLp.1, prev.2 + (err t).ofLp.2)

@[simp]
lemma atgErrTraj_zero {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (err : ℕ → ErrSpace G n) (x₀ : StateSpace N n) (z₀ : DualSpace G n) :
    atgErrTraj G g γ δ α ρ err x₀ z₀ 0 = (x₀, z₀) := by rfl

lemma atgErrTraj_succ {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α ρ : ℝ) (err : ℕ → ErrSpace G n) (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    atgErrTraj G g γ δ α ρ err x₀ z₀ (t + 1) =
      let prev := atgAggStep G g γ δ α ρ (atgErrTraj G g γ δ α ρ err x₀ z₀ t)
      (prev.1 + (err t).ofLp.1, prev.2 + (err t).ofLp.2) := by rfl

/-- `ℓ_∞` supremum norm `‖e‖_∞ = ⨆ t, ‖e_t‖` for bounded error sequences `e ∈ ℓ_∞`. -/
def seqSupNorm {E : Type*} [SeminormedAddCommGroup E] (e : ℕ → E) : ℝ :=
  ⨆ t : ℕ, ‖e t‖

lemma seqSupNorm_def {E : Type*} [SeminormedAddCommGroup E] (e : ℕ → E) :
    seqSupNorm e = ⨆ t : ℕ, ‖e t‖ := by rfl

lemma norm_le_seqSupNorm {E : Type*} [SeminormedAddCommGroup E] {e : ℕ → E}
    (hbdd : BddAbove (Set.range fun t ↦ ‖e t‖)) (t : ℕ) :
    ‖e t‖ ≤ seqSupNorm e :=
  le_ciSup hbdd t

lemma seqSupNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] {e : ℕ → E}
    (hbdd : BddAbove (Set.range fun t ↦ ‖e t‖)) :
    0 ≤ seqSupNorm e :=
  le_trans (norm_nonneg (e 0)) (norm_le_seqSupNorm hbdd 0)

end
end

end Papers.arxiv_2309_14142

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Christos Thrampoulidis, Mark
   Schmidt, "Fast Convergence of Random Reshuffling under Over-Parameterization and the
   Polyak-\L ojasiewicz Condition", arXiv:2304.00459 (v1), https://arxiv.org/abs/2304.00459.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GrowthConditions
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Core Definitions for Random Reshuffling, Incremental Gradient, and SGD

Standing smoothness, Polyak–Łojasiewicz, interpolation, and growth assumptions, maximum component
smoothness $L_{\max}$, and the IG, RR, and SGD iterates and uniform product measures.
All theorems in this file are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory

-- ## Standing Assumptions and Component Smoothness

/-- Assumption 1 (smoothness): `F` is `L`-smooth with gradient `G`. -/
public abbrev SmoothnessCondition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (F : E → ℝ) (G : E → E) : Prop :=
  TauCeti.HasLipschitzGrad L F G

/-- Assumption 2 (`μ`-PL): `F` satisfies the Polyak–Łojasiewicz inequality with constant `μ > 0`. -/
public abbrev PolyakLojasiewiczCondition {E : Type*} [SeminormedAddCommGroup E]
    (μ fStar : ℝ) (F : E → ℝ) (G : E → E) : Prop :=
  TauCeti.IsPolyakLojasiewicz μ fStar F G

/-- Assumption 3 (Interpolation): stationary points of `G` annihilate every component gradient. -/
public abbrev InterpolationCondition {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (g : Fin n → E → E) : Prop :=
  Optimization.IsInterpolatingFiniteSum g

/-- Assumption 4 (SGC): strong growth condition with parameter `ρ ≥ 1`. -/
public abbrev StrongGrowthCondition {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (ρ : ℝ) (g : Fin n → E → E) : Prop :=
  Optimization.HasStrongGrowth ρ g

/-- Assumption 5 (WGC): weak growth condition with parameter `α ≥ 0`. -/
public abbrev WeakGrowthCondition {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (α L fStar : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) : Prop :=
  Optimization.HasWeakGrowth α L fStar f g

/-- Assumption 6 (Relaxed / Noisy SGC): noisy strong growth condition with parameters `(ρ, σ)`. -/
public abbrev NoisyStrongGrowthCondition {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (ρ σ : ℝ) (g : Fin n → E → E) : Prop :=
  Optimization.HasNoisyStrongGrowth ρ σ g

/-- Assumption 7 (Relaxed / Noisy WGC): noisy weak growth condition with parameters `(α, σ)`. -/
public abbrev NoisyWeakGrowthCondition {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (α L fStar σ : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) : Prop :=
  Optimization.HasNoisyWeakGrowth α L fStar σ f g

/-- Maximum individual component smoothness constant $L_{\max} = \max_{i} L_i$. -/
noncomputable def componentLipMax {n : ℕ} (hn : 0 < n) (L_i : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L_i

/-- Definitional unfolding of `componentLipMax`. -/
theorem componentLipMax_def {n : ℕ} (hn : 0 < n) (L_i : Fin n → ℝ) :
    componentLipMax hn L_i =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L_i := by rfl

/-- Every component smoothness constant $L_i$ is bounded above by $L_{\max}$. -/
theorem le_componentLipMax {n : ℕ} (hn : 0 < n) (L_i : Fin n → ℝ) (i : Fin n) :
    L_i i ≤ componentLipMax hn L_i := by exact Finset.le_sup' L_i (Finset.mem_univ i)

/-- If every component smoothness constant is nonnegative, then $0 \le L_{\max}$. -/
theorem componentLipMax_nonneg {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ}
    (hnonneg : ∀ i, 0 ≤ L_i i) : 0 ≤ componentLipMax hn L_i :=
  (hnonneg ⟨0, hn⟩).trans (le_componentLipMax hn L_i ⟨0, hn⟩)

/-- If at least one component smoothness constant is strictly positive, then $0 < L_{\max}$. -/
theorem componentLipMax_pos {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {i₀ : Fin n}
    (hpos : 0 < L_i i₀) : 0 < componentLipMax hn L_i :=
  hpos.trans_le (le_componentLipMax hn L_i i₀)

/-- If every component smoothness constant is at most $M$, then $L_{\max} \le M$. -/
theorem componentLipMax_le {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {M : ℝ}
    (hM : ∀ i, L_i i ≤ M) : componentLipMax hn L_i ≤ M := by
  exact Finset.sup'_le _ _ fun i _ ↦ hM i

-- ## Inner-Epoch and Single-Epoch Operators

/-- Inner-epoch update sequence starting from $x_0 = x$ under permutation $\pi \in S_n$. -/
def rrInnerStep {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x : E) : ℕ → E
  | 0 => x
  | j + 1 =>
    if hj : j < n then rrInnerStep g η π x j - η • g (π ⟨j, hj⟩) (rrInnerStep g η π x j)
    else rrInnerStep g η π x j

/-- Base case $j = 0$ of `rrInnerStep`. -/
@[simp] theorem rrInnerStep_zero {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (x : E) : rrInnerStep g η π x 0 = x := by rfl

/-- Active inner-epoch transition for $j < n$. -/
@[simp] theorem rrInnerStep_succ_of_lt {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (x : E) {j : ℕ} (hj : j < n) :
    rrInnerStep g η π x (j + 1) =
      rrInnerStep g η π x j - η • g (π ⟨j, hj⟩) (rrInnerStep g η π x j) := by
  simp [rrInnerStep, hj]

/-- Stationary inner-epoch transition for $j \ge n$. -/
theorem rrInnerStep_succ_of_ge {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (x : E) {j : ℕ} (hj : n ≤ j) :
    rrInnerStep g η π x (j + 1) = rrInnerStep g η π x j := by simp [rrInnerStep, Nat.not_lt.mpr hj]

/-- Single-epoch operator applying $n$ sequential component steps in permutation order $\pi$. -/
def rrEpoch {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x : E) : E := rrInnerStep g η π x n

/-- Definitional unfolding of `rrEpoch`. -/
theorem rrEpoch_def {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x : E) : rrEpoch g η π x = rrInnerStep g η π x n := by rfl

-- ## Deterministic Incremental Gradient (IG)

/-- Deterministic Incremental Gradient (IG) iterate after $T$ epochs with fixed $\pi$. -/
def igIter {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x₀ : E) (T : ℕ) : E := (rrEpoch g η π)^[T] x₀

/-- Definitional unfolding of `igIter`. -/
theorem igIter_def {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x₀ : E) (T : ℕ) :
    igIter g η π x₀ T = (rrEpoch g η π)^[T] x₀ := by rfl

/-- At $T = 0$, the IG iterate equals the initial point $x_0$. -/
@[simp] theorem igIter_zero {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x₀ : E) : igIter g η π x₀ 0 = x₀ := by rfl

/-- One-epoch step of the IG sequence: $x_0^{T+1} = \mathrm{rrEpoch}(x_0^T)$. -/
@[simp] theorem igIter_succ {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x₀ : E) (T : ℕ) :
    igIter g η π x₀ (T + 1) = rrEpoch g η π (igIter g η π x₀ T) := by
  exact Function.iterate_succ_apply' (rrEpoch g η π) T x₀

-- ## Random Reshuffling (RR)

/-- Random Reshuffling (RR) iterate after $T$ epochs along permutation sequence $\omega$. -/
def rrRun {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ) (x₀ : E) :
    (T : ℕ) → (Fin T → Equiv.Perm (Fin n)) → E
  | 0, _ => x₀
  | T + 1, ω => rrEpoch g η (ω (Fin.last T)) (rrRun g η x₀ T (Fin.init ω))

/-- At $T = 0$, the RR trajectory equals the initial point $x_0$. -/
@[simp] theorem rrRun_zero {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (x₀ : E) (ω : Fin 0 → Equiv.Perm (Fin n)) : rrRun g η x₀ 0 ω = x₀ := by rfl

/-- One-epoch step of the RR trajectory peeling off the final permutation $\omega(T)$. -/
@[simp] theorem rrRun_succ {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (x₀ : E) (T : ℕ) (ω : Fin (T + 1) → Equiv.Perm (Fin n)) :
    rrRun g η x₀ (T + 1) ω = rrEpoch g η (ω (Fin.last T)) (rrRun g η x₀ T (Fin.init ω)) := by rfl

/-- Evaluating `rrRun` on an appended sequence `Fin.snoc ω π`. -/
theorem rrRun_snoc {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ) (x₀ : E)
    (T : ℕ) (ω : Fin T → Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)) :
    rrRun g η x₀ (T + 1) (Fin.snoc ω π) = rrEpoch g η π (rrRun g η x₀ T ω) := by simp [rrRun_succ]

/-- Product uniform probability measure on $T$-tuples of permutations. -/
noncomputable def rrProductMeasure (T n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (Fin T → Equiv.Perm (Fin n)) :=
  Measure.pi (fun _ : Fin T ↦ Equiv.Perm.uniformMeasure (Fin n))

/-- Definitional unfolding of `rrProductMeasure`. -/
theorem rrProductMeasure_def (T n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    rrProductMeasure T n =
      Measure.pi (fun _ : Fin T ↦ Equiv.Perm.uniformMeasure (Fin n)) := by rfl

-- ## Stochastic Gradient Descent (SGD)

/-- Single Stochastic Gradient Descent (SGD) step: $x_{k+1} = x_k - \eta g_i(x_k)$. -/
def sgdStep {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ) (i : Fin n)
    (x : E) : E := x - η • g i x

/-- Definitional unfolding of `sgdStep`. -/
theorem sgdStep_def {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (i : Fin n) (x : E) : sgdStep g η i x = x - η • g i x := by rfl

/-- Stochastic Gradient Descent (SGD) iterate after $K$ steps along sample sequence $\xi$. -/
def sgdRun {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ) (x₀ : E) :
    (K : ℕ) → (Fin K → Fin n) → E
  | 0, _ => x₀
  | K + 1, ξ => sgdStep g η (ξ (Fin.last K)) (sgdRun g η x₀ K (Fin.init ξ))

/-- At $K = 0$, the SGD trajectory equals the initial point $x_0$. -/
@[simp] theorem sgdRun_zero {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (x₀ : E) (ξ : Fin 0 → Fin n) : sgdRun g η x₀ 0 ξ = x₀ := by rfl

/-- One-step transition of the SGD trajectory peeling off the final index $\xi(K)$. -/
@[simp] theorem sgdRun_succ {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ)
    (x₀ : E) (K : ℕ) (ξ : Fin (K + 1) → Fin n) :
    sgdRun g η x₀ (K + 1) ξ = sgdStep g η (ξ (Fin.last K)) (sgdRun g η x₀ K (Fin.init ξ)) := by rfl

/-- Evaluating `sgdRun` on an appended index sequence `Fin.snoc ξ i`. -/
theorem sgdRun_snoc {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ} (g : Fin n → E → E) (η : ℝ) (x₀ : E)
    (K : ℕ) (ξ : Fin K → Fin n) (i : Fin n) :
    sgdRun g η x₀ (K + 1) (Fin.snoc ξ i) = sgdStep g η i (sgdRun g η x₀ K ξ) := by
  simp [sgdRun_succ]

/-- Uniform probability measure on component indices `Fin n`. -/
noncomputable def sgdUniformIndex (n : ℕ) [MeasurableSpace (Fin n)] : Measure (Fin n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))

/-- Definitional unfolding of `sgdUniformIndex`. -/
theorem sgdUniformIndex_def (n : ℕ) [MeasurableSpace (Fin n)] :
    sgdUniformIndex n = ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) := by rfl

/-- Product uniform probability measure on $K$-tuples of component indices. -/
noncomputable def sgdProductMeasure (K n : ℕ) [MeasurableSpace (Fin n)] :
    Measure (Fin K → Fin n) :=
  Measure.pi (fun _ : Fin K ↦ sgdUniformIndex n)

/-- Definitional unfolding of `sgdProductMeasure`. -/
theorem sgdProductMeasure_def (K n : ℕ) [MeasurableSpace (Fin n)] :
    sgdProductMeasure K n = Measure.pi (fun _ : Fin K ↦ sgdUniformIndex n) := by rfl

end Papers.arxiv_2304_00459

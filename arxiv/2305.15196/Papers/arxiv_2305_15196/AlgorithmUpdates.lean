module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2305_15196.TrainingObjective

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Feature-Aligned N-BEATS Parameter Carriers and Algorithm 1 Updates

Canonical Euclidean parameter carriers, `PiLp 2` coordinate-gradient identity, and Algorithm 1
alternating updates from Lee, Jeon, Kang, and Park, *Feature-aligned
N-BEATS with Sinkhorn divergence* (`arXiv:2305.15196v1`), Section 3.3 and Appendix A.

## Main declarations

* `stackLayerDim`, `ExtractorStackIdx`, `ExtractorStackParams`, `ExtractorParams`,
  `JointStackParams`, `NbeatsJointParams`: canonical `EuclideanSpace ℝ` and `PiLp 2` carriers.
* `extractorStackToANNChain`, `extractorToANNChain`, `jointToExtractor`, `jointToWDown`,
  `jointToWUp`, `jointWithExtractor`: parameter conversions and projections.
* `gradient_ofLp_eq`: block-coordinate gradient identity on `PiLp 2`.
* `algAlignmentUpdate`, `algForecastUpdate`, `algNbeatsAccumulatedForecast`,
  `parameterizedNbeatsForecast_one_eq_sum_stackFeatureMap`, `nbeatsAlignmentObj`,
  `algNbeatsAlignmentUpdate`, `nbeatsSampleForecastLoss`, `algNbeatsForecastUpdate`,
  `algNbeatsStep`: generic and N-BEATS-instantiated Algorithm 1 updates.
* `exists_nontrivial_featureAligned_nbeats`, `exists_nontrivial_nbeatsI_and_alg_witness`:
  non-degenerate witnesses for Sinkhorn alignment and differentiable `N-BEATS-I` Algorithm 1 steps.

## Formalization notes

* `algNbeatsAccumulatedForecast` exposes the literal per-stack single-block accumulation
  `∑_m ξ^m_↓(g^m(x))` of Algorithm 1 (`iclr2024_final.tex:318`), bridged to
  `parameterizedNbeatsForecast 1` at `L = 1` by
  `parameterizedNbeatsForecast_one_eq_sum_stackFeatureMap`, whereas `algNbeatsForecastUpdate`
  uses the full `L`-block predictor `parameterizedNbeatsForecast L` from Eq. (2.2)–(2.3).
* `algAlignmentUpdate` and `algForecastUpdate` preserve the literal `+ η • gradient` update sign
  written in Algorithm 1 (`iclr2024_final.tex:323,325`).
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory TauCeti BigOperators Filter
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Canonical Euclidean N-BEATS parameter carriers -/

/-- Layer width at position `j : Fin (hidden.length + 2)` (`0 ↦ α`, `k + 1 ↦ hidden[k]`,
`hidden.length + 1 ↦ γ`). -/
@[expose, nolint defsWithUnderscore]
def stackLayerDim (α γ : ℕ) (hidden : List ℕ) (j : Fin (hidden.length + 2)) : ℕ :=
  (α :: hidden).getD j.val γ

@[simp] theorem stackLayerDim_zero (α γ : ℕ) (hidden : List ℕ) :
    stackLayerDim α γ hidden 0 = α := by simp [stackLayerDim]

@[simp] theorem stackLayerDim_succ_lt (α γ : ℕ) (hidden : List ℕ) {j : ℕ} (hj : j < hidden.length) :
    stackLayerDim α γ hidden ⟨j + 1, by omega⟩ = hidden[j] := by
  simp [stackLayerDim, List.getElem?_eq_getElem hj]

@[simp] theorem stackLayerDim_last (α γ : ℕ) (hidden : List ℕ) :
    stackLayerDim α γ hidden (Fin.last (hidden.length + 1)) = γ := by simp [stackLayerDim]

/-- Index type for affine weights and biases in a single extractor `ANNChain α γ`. -/
@[nolint defsWithUnderscore]
abbrev ExtractorStackIdx (α γ : ℕ) (hidden : List ℕ) : Type :=
  Σ j : Fin (hidden.length + 1),
    (Fin (stackLayerDim α γ hidden j.succ) × Fin (stackLayerDim α γ hidden j.castSucc)) ⊕
      Fin (stackLayerDim α γ hidden j.succ)

/-- Canonical Euclidean parameter space for a single extractor stack `ϕ_m`. -/
@[nolint defsWithUnderscore]
abbrev ExtractorStackParams (α γ : ℕ) (hidden : List ℕ) : Type :=
  EuclideanSpace ℝ (ExtractorStackIdx α γ hidden)

/-- Canonical `PiLp 2` product parameter space for all `M` extractor stacks `Φ = {ϕ_m}`. -/
@[nolint defsWithUnderscore]
abbrev ExtractorParams (α γ M : ℕ) (hidden : Fin M → List ℕ) : Type :=
  PiLp 2 (fun m : Fin M ↦ ExtractorStackParams α γ (hidden m))

/-- Canonical Euclidean parameter space for a single stack `(ϕ_m, θ_{m,↓}, θ_{m,↑})`. -/
@[nolint defsWithUnderscore]
abbrev JointStackParams (α γ γDown γUp : ℕ) (hidden : List ℕ) : Type :=
  EuclideanSpace ℝ (ExtractorStackIdx α γ hidden ⊕ (Fin γDown × Fin γ) ⊕ (Fin γUp × Fin γ))

/-- Canonical `PiLp 2` joint parameter space `(Φ, Θ_↓, Θ_↑)` across `M` stacks. -/
@[nolint defsWithUnderscore]
abbrev NbeatsJointParams (α γ M : ℕ) (γDown γUp : Fin M → ℕ) (hidden : Fin M → List ℕ) : Type :=
  PiLp 2 (fun m : Fin M ↦ JointStackParams α γ (γDown m) (γUp m) (hidden m))

/-- Drop the first affine layer from a single-stack parameter vector. -/
@[nolint defsWithUnderscore]
def extractorStackTail {α d γ : ℕ} {rest : List ℕ}
    (p : ExtractorStackParams α γ (d :: rest)) : ExtractorStackParams d γ rest :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | ⟨j, Sum.inl (r, c)⟩ => p ⟨j.succ, Sum.inl (r, c)⟩
    | ⟨j, Sum.inr r⟩ => p ⟨j.succ, Sum.inr r⟩

theorem extractorStackTail_def {α d γ : ℕ} {rest : List ℕ}
    (p : ExtractorStackParams α γ (d :: rest)) :
    extractorStackTail p = WithLp.toLp 2 (fun idx ↦ match idx with
      | ⟨j, Sum.inl (r, c)⟩ => p ⟨j.succ, Sum.inl (r, c)⟩
      | ⟨j, Sum.inr r⟩ => p ⟨j.succ, Sum.inr r⟩) := by rfl

@[simp] theorem extractorStackTail_apply_inl {α d γ : ℕ} {rest : List ℕ}
    (p : ExtractorStackParams α γ (d :: rest)) (j : Fin (rest.length + 1))
    (r : Fin (stackLayerDim d γ rest j.succ)) (c : Fin (stackLayerDim d γ rest j.castSucc)) :
    extractorStackTail p ⟨j, Sum.inl (r, c)⟩ = p ⟨j.succ, Sum.inl (r, c)⟩ := by rfl

@[simp] theorem extractorStackTail_apply_inr {α d γ : ℕ} {rest : List ℕ}
    (p : ExtractorStackParams α γ (d :: rest)) (j : Fin (rest.length + 1))
    (r : Fin (stackLayerDim d γ rest j.succ)) :
    extractorStackTail p ⟨j, Sum.inr r⟩ = p ⟨j.succ, Sum.inr r⟩ := by rfl

/-- Decode a single-stack Euclidean parameter vector `p` into a `NeuralNetwork.ANNChain α γ`. -/
@[nolint defsWithUnderscore]
def extractorStackToANNChain {α γ : ℕ} :
    {hidden : List ℕ} → ExtractorStackParams α γ hidden → NeuralNetwork.ANNChain α γ
  | [], p => NeuralNetwork.ANNChain.single
      ({ weight := Matrix.of fun r c ↦ p ⟨0, Sum.inl (r, c)⟩
         bias := fun r ↦ p ⟨0, Sum.inr r⟩ } : NeuralNetwork.AffineLayer α γ)
  | d :: _, p => NeuralNetwork.ANNChain.cons
      ({ weight := Matrix.of fun r c ↦ p ⟨⟨0, Nat.zero_lt_succ _⟩, Sum.inl (r, c)⟩
         bias := fun r ↦ p ⟨⟨0, Nat.zero_lt_succ _⟩, Sum.inr r⟩ } :
        NeuralNetwork.AffineLayer α d)
      (extractorStackToANNChain (extractorStackTail p))

@[simp] theorem extractorStackToANNChain_nil {α γ : ℕ} (p : ExtractorStackParams α γ []) :
    extractorStackToANNChain p = NeuralNetwork.ANNChain.single
      ({ weight := Matrix.of fun r c ↦ p ⟨0, Sum.inl (r, c)⟩
         bias := fun r ↦ p ⟨0, Sum.inr r⟩ } : NeuralNetwork.AffineLayer α γ) := by rfl

@[simp] theorem extractorStackToANNChain_cons {α d γ : ℕ} {rest : List ℕ}
    (p : ExtractorStackParams α γ (d :: rest)) :
    extractorStackToANNChain p = NeuralNetwork.ANNChain.cons
      ({ weight := Matrix.of fun r c ↦ p ⟨⟨0, Nat.zero_lt_succ _⟩, Sum.inl (r, c)⟩
         bias := fun r ↦ p ⟨⟨0, Nat.zero_lt_succ _⟩, Sum.inr r⟩ } :
        NeuralNetwork.AffineLayer α d)
      (extractorStackToANNChain (extractorStackTail p)) := by rfl

section ParamMaps
variable {α γ M : ℕ} {γDown γUp : Fin M → ℕ} {hidden : Fin M → List ℕ}

/-- Decode stack-wise extractor parameters `Φ : ExtractorParams α γ M hidden` into `ANNChain`s. -/
@[nolint defsWithUnderscore]
def extractorToANNChain (Φ : ExtractorParams α γ M hidden) (m : Fin M) :
    NeuralNetwork.ANNChain α γ := extractorStackToANNChain (Φ.ofLp m)

theorem extractorToANNChain_def (Φ : ExtractorParams α γ M hidden) :
    extractorToANNChain Φ = fun m ↦ extractorStackToANNChain (Φ.ofLp m) := by rfl

@[simp] theorem extractorToANNChain_apply (Φ : ExtractorParams α γ M hidden) (m : Fin M) :
    extractorToANNChain Φ m = extractorStackToANNChain (Φ.ofLp m) := by rfl

/-- Project joint parameters `(Φ, Θ_↓, Θ_↑)` onto the extractor component `Φ`. -/
@[nolint defsWithUnderscore]
def jointToExtractor (p : NbeatsJointParams α γ M γDown γUp hidden) :
    ExtractorParams α γ M hidden :=
  WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun i ↦ (p.ofLp m) (Sum.inl i)

theorem jointToExtractor_def (p : NbeatsJointParams α γ M γDown γUp hidden) :
    jointToExtractor p =
      WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun i ↦ (p.ofLp m) (Sum.inl i) := by rfl

@[simp] theorem jointToExtractor_apply (p : NbeatsJointParams α γ M γDown γUp hidden)
    (m : Fin M) (i : ExtractorStackIdx α γ (hidden m)) :
    ((jointToExtractor p).ofLp m) i = (p.ofLp m) (Sum.inl i) := by rfl

/-- Project joint parameters `(Φ, Θ_↓, Θ_↑)` onto forecast basis matrices `Θ_↓`. -/
@[nolint defsWithUnderscore]
def jointToWDown (p : NbeatsJointParams α γ M γDown γUp hidden) (m : Fin M) :
    Matrix (Fin (γDown m)) (Fin γ) ℝ :=
  Matrix.of fun i j ↦ (p.ofLp m) (Sum.inr (Sum.inl (i, j)))

theorem jointToWDown_def (p : NbeatsJointParams α γ M γDown γUp hidden) :
    jointToWDown p =
      fun m ↦ Matrix.of fun i j ↦ (p.ofLp m) (Sum.inr (Sum.inl (i, j))) := by rfl

@[simp] theorem jointToWDown_apply (p : NbeatsJointParams α γ M γDown γUp hidden)
    (m : Fin M) (i : Fin (γDown m)) (j : Fin γ) :
    jointToWDown p m i j = (p.ofLp m) (Sum.inr (Sum.inl (i, j))) := by rfl

/-- Project joint parameters `(Φ, Θ_↓, Θ_↑)` onto backcast basis matrices `Θ_↑`. -/
@[nolint defsWithUnderscore]
def jointToWUp (p : NbeatsJointParams α γ M γDown γUp hidden) (m : Fin M) :
    Matrix (Fin (γUp m)) (Fin γ) ℝ :=
  Matrix.of fun i j ↦ (p.ofLp m) (Sum.inr (Sum.inr (i, j)))

theorem jointToWUp_def (p : NbeatsJointParams α γ M γDown γUp hidden) :
    jointToWUp p =
      fun m ↦ Matrix.of fun i j ↦ (p.ofLp m) (Sum.inr (Sum.inr (i, j))) := by rfl

@[simp] theorem jointToWUp_apply (p : NbeatsJointParams α γ M γDown γUp hidden)
    (m : Fin M) (i : Fin (γUp m)) (j : Fin γ) :
    jointToWUp p m i j = (p.ofLp m) (Sum.inr (Sum.inr (i, j))) := by rfl

/-- Replace the extractor parameters of `p` with `Φ` while keeping `Θ_↓` and `Θ_↑` fixed. -/
@[nolint defsWithUnderscore]
def jointWithExtractor (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) : NbeatsJointParams α γ M γDown γUp hidden :=
  WithLp.toLp 2 fun m ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ (Φ.ofLp m) i) (fun r ↦ (p.ofLp m) (Sum.inr r)))

theorem jointWithExtractor_def (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) :
    jointWithExtractor p Φ = WithLp.toLp 2 fun m ↦ WithLp.toLp 2
      (Sum.elim (fun i ↦ (Φ.ofLp m) i) (fun r ↦ (p.ofLp m) (Sum.inr r))) := by rfl

@[simp] theorem jointWithExtractor_apply_inl (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) (m : Fin M) (i : ExtractorStackIdx α γ (hidden m)) :
    ((jointWithExtractor p Φ).ofLp m) (Sum.inl i) = (Φ.ofLp m) i := by rfl

@[simp] theorem jointWithExtractor_apply_inr (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) (m : Fin M)
    (r : (Fin (γDown m) × Fin γ) ⊕ (Fin (γUp m) × Fin γ)) :
    ((jointWithExtractor p Φ).ofLp m) (Sum.inr r) = (p.ofLp m) (Sum.inr r) := by rfl

@[simp] theorem jointToExtractor_jointWithExtractor (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) : jointToExtractor (jointWithExtractor p Φ) = Φ := by
  ext m i; simp

@[simp] theorem jointToWDown_jointWithExtractor (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) :
    jointToWDown (jointWithExtractor p Φ) = jointToWDown p := by ext m i j; simp

@[simp] theorem jointToWUp_jointWithExtractor (p : NbeatsJointParams α γ M γDown γUp hidden)
    (Φ : ExtractorParams α γ M hidden) :
    jointToWUp (jointWithExtractor p Φ) = jointToWUp p := by ext m i j; simp

@[simp] theorem jointWithExtractor_jointToExtractor
    (p : NbeatsJointParams α γ M γDown γUp hidden) :
    jointWithExtractor p (jointToExtractor p) = p := by
  ext m idx; rcases idx with i | r <;> simp

end ParamMaps

/-! ### `PiLp 2` coordinate gradient theorem -/

/-- Block-coordinate gradient identity on `PiLp 2`: if `F : PiLp 2 E → ℝ` is differentiable at
`x`, then `(gradient F x).ofLp m` equals the partial gradient of
`u ↦ F (WithLp.toLp 2 (Function.update x.ofLp m u))` at `x.ofLp m`. -/
theorem gradient_ofLp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {F : PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hF : DifferentiableAt ℝ F x) (m : ι) :
    (gradient F x).ofLp m =
      gradient (fun u ↦ F (WithLp.toLp 2 (Function.update x.ofLp m u))) (x.ofLp m) := by
  let inclLm : E m →ₗ[ℝ] PiLp 2 E :=
    { toFun := fun v ↦ WithLp.toLp 2 (Pi.single m v)
      map_add' := fun u v ↦ by
        ext i; by_cases hi : i = m
        · subst hi; simp
        · simp [hi]
      map_smul' := fun c v ↦ by
        ext i; by_cases hi : i = m
        · subst hi; simp
        · simp [hi] }
  have hincl_cont : Continuous inclLm :=
    (PiLp.continuous_toLp 2 E).comp (continuous_pi fun i ↦ by
      by_cases hi : i = m
      · subst hi
        have hs : (fun v : E i ↦ Pi.single i v i) = id := funext fun v ↦ Pi.single_eq_same i v
        rw [hs]; exact continuous_id
      · simpa [inclLm, hi] using (continuous_const : Continuous fun _ : E m ↦ (0 : E i)))
  let incl : E m →L[ℝ] PiLp 2 E := ⟨inclLm, hincl_cont⟩
  let φ : E m → PiLp 2 E := fun u ↦ WithLp.toLp 2 (Function.update x.ofLp m u)
  have hφ_eq : ∀ u : E m, φ u = (x - incl (x.ofLp m)) + incl u := fun u ↦ by
    ext i; by_cases hi : i = m
    · subst hi; simp [φ, incl, inclLm]
    · simp [φ, incl, inclLm, hi]
  have hφ_fderiv : HasFDerivAt φ incl (x.ofLp m) := by
    simpa [funext hφ_eq] using incl.hasFDerivAt.const_add (x - incl (x.ofLp m))
  have hφ_at : φ (x.ofLp m) = x := by
    ext i; by_cases hi : i = m
    · subst hi; simp [φ]
    · simp [φ, hi]
  have hcomp : HasFDerivAt (fun u ↦ F (φ u))
      ((InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient F x)).comp incl) (x.ofLp m) := by
    have hF' : HasFDerivAt F (InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient F x))
        (φ (x.ofLp m)) := by rw [hφ_at]; exact hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt
    exact hF'.comp (x.ofLp m) hφ_fderiv
  have hdual : (InnerProductSpace.toDual ℝ (PiLp 2 E) (gradient F x)).comp incl =
      InnerProductSpace.toDual ℝ (E m) ((gradient F x).ofLp m) := by
    ext v; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply]; rw [PiLp.inner_apply]
    have hterm : ∀ i : ι, inner ℝ ((gradient F x).ofLp i) ((incl v).ofLp i) =
        if i = m then inner ℝ ((gradient F x).ofLp m) v else 0 := fun i ↦ by
      by_cases hi : i = m
      · subst hi; simp [incl, inclLm]
      · simp [incl, inclLm, hi]
    simp [hterm]
  rw [hdual] at hcomp; exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient.symm

/-! ### Algorithm 1: generic and N-BEATS gradient updates -/

/-- Stage-1 extractor gradient update `Φ ← Φ + η ∇_Φ (λ · alignObj Φ)`. -/
@[nolint defsWithUnderscore]
noncomputable def algAlignmentUpdate {ParamΦ : Type*} [NormedAddCommGroup ParamΦ]
    [InnerProductSpace ℝ ParamΦ] [CompleteSpace ParamΦ]
    (η lam : ℝ) (alignObj : ParamΦ → ℝ) (Φ : ParamΦ) : ParamΦ :=
  Φ + η • gradient (fun p ↦ lam * alignObj p) Φ

@[simp] theorem algAlignmentUpdate_apply {ParamΦ : Type*} [NormedAddCommGroup ParamΦ]
    [InnerProductSpace ℝ ParamΦ] [CompleteSpace ParamΦ]
    (η lam : ℝ) (alignObj : ParamΦ → ℝ) (Φ : ParamΦ) :
    algAlignmentUpdate η lam alignObj Φ =
      Φ + η • gradient (fun p ↦ lam * alignObj p) Φ := by rfl

/-- When `alignObj` is differentiable at `Φ`, `algAlignmentUpdate` scales by `η * lam`. -/
theorem algAlignmentUpdate_eq_smul_gradient {ParamΦ : Type*} [NormedAddCommGroup ParamΦ]
    [InnerProductSpace ℝ ParamΦ] [CompleteSpace ParamΦ]
    (η lam : ℝ) (alignObj : ParamΦ → ℝ) (Φ : ParamΦ) (hdiff : DifferentiableAt ℝ alignObj Φ) :
    algAlignmentUpdate η lam alignObj Φ = Φ + (η * lam) • gradient alignObj Φ := by
  rw [algAlignmentUpdate_apply]
  have h1 : HasGradientAt (fun p ↦ lam * alignObj p) (lam • gradient alignObj Φ) Φ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).const_smul lam
  rw [h1.gradient, smul_smul]

private theorem gradient_finset_sum {ι F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (s : Finset ι) (f : ι → F → ℝ) (x : F) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_diff := hf a (Finset.mem_insert_self a s)
      have hs_diff : ∀ i ∈ s, DifferentiableAt ℝ (f i) x :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
        ext y; rw [Finset.sum_insert ha]; rfl
      rw [hfun, TauCeti.gradient_add ha_diff (DifferentiableAt.fun_sum hs_diff), ih hs_diff,
        Finset.sum_insert ha]

/-- Stage-2 joint parameter gradient update
`params ← params + η ∇_params ((K · B)⁻¹ ∑_{k,b} sampleLoss k b params)`. -/
@[nolint defsWithUnderscore]
noncomputable def algForecastUpdate {K B : ℕ} {ParamJoint : Type*}
    [NormedAddCommGroup ParamJoint] [InnerProductSpace ℝ ParamJoint] [CompleteSpace ParamJoint]
    (η : ℝ) (sampleLoss : Fin K → Fin B → ParamJoint → ℝ) (params : ParamJoint) : ParamJoint :=
  params + η • gradient (fun p ↦ ((K : ℝ) * (B : ℝ))⁻¹ *
    ∑ k : Fin K, ∑ b : Fin B, sampleLoss k b p) params

@[simp] theorem algForecastUpdate_apply {K B : ℕ} {ParamJoint : Type*}
    [NormedAddCommGroup ParamJoint] [InnerProductSpace ℝ ParamJoint] [CompleteSpace ParamJoint]
    (η : ℝ) (sampleLoss : Fin K → Fin B → ParamJoint → ℝ) (params : ParamJoint) :
    algForecastUpdate η sampleLoss params = params + η • gradient (fun p ↦
      ((K : ℝ) * (B : ℝ))⁻¹ * ∑ k : Fin K, ∑ b : Fin B, sampleLoss k b p) params := by rfl

/-- Linearity of `algForecastUpdate` across mini-batch sample gradients. -/
theorem algForecastUpdate_eq_avg_sum_gradient {K B : ℕ} {ParamJoint : Type*}
    [NormedAddCommGroup ParamJoint] [InnerProductSpace ℝ ParamJoint] [CompleteSpace ParamJoint]
    (η : ℝ) (sampleLoss : Fin K → Fin B → ParamJoint → ℝ) (params : ParamJoint)
    (hdiff : ∀ k b, DifferentiableAt ℝ (sampleLoss k b) params) :
    algForecastUpdate η sampleLoss params = params + (η / ((K : ℝ) * (B : ℝ))) •
      ∑ k : Fin K, ∑ b : Fin B, gradient (sampleLoss k b) params := by
  rw [algForecastUpdate_apply]
  set c : ℝ := ((K : ℝ) * (B : ℝ))⁻¹
  have hsmul : (fun p ↦ c * ∑ k : Fin K, ∑ b : Fin B, sampleLoss k b p) =
      c • fun p ↦ ∑ k : Fin K, ∑ b : Fin B, sampleLoss k b p := rfl
  rw [hsmul, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    gradient_finset_sum Finset.univ _ params
      (fun k _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hdiff k b)]
  have hb_grad : ∀ k : Fin K, gradient (fun p ↦ ∑ b : Fin B, sampleLoss k b p) params =
      ∑ b : Fin B, gradient (sampleLoss k b) params :=
    fun k ↦ gradient_finset_sum Finset.univ (sampleLoss k) params fun b _ ↦ hdiff k b
  simp_rw [hb_grad, smul_smul, c, ← div_eq_mul_inv]

/-- Equivalence between `algForecastUpdate` and the gradient step on empirical forecasting risk. -/
theorem algForecastUpdate_eq_gradient_forecastingRisk {α β K B : ℕ} {ParamJoint : Type*}
    [NormedAddCommGroup ParamJoint] [InnerProductSpace ℝ ParamJoint] [CompleteSpace ParamJoint]
    (hK : 1 ≤ K) (hB : 1 ≤ B) (η : ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (pred : ParamJoint → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β))
    (sampleLoss : Fin K → Fin B → ParamJoint → ℝ)
    (hloss : ∀ k b p, sampleLoss k b p = l (pred p (batches k b).1) (batches k b).2)
    (params : ParamJoint) :
    algForecastUpdate η sampleLoss params = params + η • gradient (fun p ↦
      forecastingRisk (fun k ↦ empiricalJointMeasure (batches k)) l (pred p)) params := by
  rw [algForecastUpdate_apply]
  have hfun : (fun p ↦ ((K : ℝ) * (B : ℝ))⁻¹ * ∑ k : Fin K, ∑ b : Fin B, sampleLoss k b p) =
      fun p ↦ forecastingRisk (fun k ↦ empiricalJointMeasure (batches k)) l (pred p) := by
    ext p; simp_rw [hloss]
    exact (forecastingRisk_empiricalJointMeasure hK hB batches l (pred p)).symm
  rw [hfun]

/-- Per-stack accumulated forecast `∑ m, basisLinearOp (VDown m) (WDown m) (g^m_{Φ, Θ_↑}(x))`
from Algorithm 1 (`iclr2024_final.tex:318`). -/
@[nolint defsWithUnderscore]
noncomputable def algNbeatsAccumulatedForecast {α β γ M : ℕ} {γDown γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin β) :=
  ∑ m : Fin M, basisLinearOp (VDown m) (WDown m) (parameterizedStackFeatureMap L net VUp WUp m x)

theorem algNbeatsAccumulatedForecast_def {α β γ M : ℕ} {γDown γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (x : EuclideanSpace ℝ (Fin α)) :
    algNbeatsAccumulatedForecast L net VDown WDown VUp WUp x = ∑ m : Fin M,
      basisLinearOp (VDown m) (WDown m)
        (parameterizedStackFeatureMap L net VUp WUp m x) := by rfl

/-- For single-block stacks (`L = 1`), `parameterizedNbeatsForecast` coincides with
`algNbeatsAccumulatedForecast`, matching Algorithm 1 (`iclr2024_final.tex:318`). -/
theorem parameterizedNbeatsForecast_one_eq_sum_stackFeatureMap {α β γ M : ℕ}
    {γDown γUp : Fin M → ℕ} (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (x : EuclideanSpace ℝ (Fin α)) :
    parameterizedNbeatsForecast 1 net VDown WDown VUp WUp x =
      algNbeatsAccumulatedForecast 1 net VDown WDown VUp WUp x := by
  rw [parameterizedNbeatsForecast_def, nbeatsForecast_one_eq_sum_stackFeatureMap,
    algNbeatsAccumulatedForecast_def]
  simp only [parameterizedStackFeatureMap_def]

section NbeatsAlg
variable {α β γ M K B : ℕ} {γDown γUp : Fin M → ℕ} {hidden : Fin M → List ℕ}
  {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}

/-- N-BEATS empirical alignment objective evaluated on `Φ : ExtractorParams α γ M hidden`. -/
@[nolint defsWithUnderscore]
noncomputable def nbeatsAlignmentObj (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (Φ : ExtractorParams α γ M hidden) : ℝ :=
  empiricalAlignmentLoss hK L ε σ (fun m ↦ annChainReluEval (extractorToANNChain Φ m))
    (fun m ↦ basisLinearOp (VUp m) (WUp m)) batches

theorem nbeatsAlignmentObj_def (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (Φ : ExtractorParams α γ M hidden) :
    nbeatsAlignmentObj hK L ε σ VUp WUp batches Φ =
      empiricalAlignmentLoss hK L ε σ (fun m ↦ annChainReluEval (extractorToANNChain Φ m))
        (fun m ↦ basisLinearOp (VUp m) (WUp m)) batches := by rfl

/-- Stage-1 N-BEATS extractor parameter update in Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def algNbeatsAlignmentUpdate (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (η lam : ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (Φ : ExtractorParams α γ M hidden) : ExtractorParams α γ M hidden :=
  algAlignmentUpdate η lam (nbeatsAlignmentObj hK L ε σ VUp WUp batches) Φ

theorem algNbeatsAlignmentUpdate_def (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (η lam : ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (Φ : ExtractorParams α γ M hidden) :
    algNbeatsAlignmentUpdate hK L ε η lam σ VUp WUp batches Φ =
      algAlignmentUpdate η lam (nbeatsAlignmentObj hK L ε σ VUp WUp batches) Φ := by rfl

/-- Stack-wise Stage-1 update rule matching Algorithm 1 (`iclr2024_final.tex:323`). -/
theorem algNbeatsAlignmentUpdate_stack (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (η lam : ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (Φ : ExtractorParams α γ M hidden)
    (hdiff : DifferentiableAt ℝ (fun p ↦ lam * nbeatsAlignmentObj hK L ε σ VUp WUp batches p) Φ)
    (m : Fin M) :
    (algNbeatsAlignmentUpdate hK L ε η lam σ VUp WUp batches Φ).ofLp m =
      Φ.ofLp m + η • gradient (fun u ↦ lam * nbeatsAlignmentObj hK L ε σ VUp WUp batches
        (WithLp.toLp 2 (Function.update Φ.ofLp m u))) (Φ.ofLp m) := by
  rw [algNbeatsAlignmentUpdate_def, algAlignmentUpdate_apply, PiLp.add_apply, PiLp.smul_apply,
    gradient_ofLp_eq hdiff m]

/-- Pointwise sample forecasting loss `l(𝔉(x_b^{(k)}; p), y_b^{(k)})` for joint parameter `p`. -/
@[nolint defsWithUnderscore]
noncomputable def nbeatsSampleForecastLoss (L : ℕ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (k : Fin K) (b : Fin B) (p : NbeatsJointParams α γ M γDown γUp hidden) : ℝ :=
  l (parameterizedNbeatsForecast L (extractorToANNChain (jointToExtractor p))
      VDown (jointToWDown p) VUp (jointToWUp p) (batches k b).1) (batches k b).2

theorem nbeatsSampleForecastLoss_def (L : ℕ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (k : Fin K) (b : Fin B) (p : NbeatsJointParams α γ M γDown γUp hidden) :
    nbeatsSampleForecastLoss L VDown VUp batches l k b p =
      l (parameterizedNbeatsForecast L (extractorToANNChain (jointToExtractor p))
          VDown (jointToWDown p) VUp (jointToWUp p) (batches k b).1) (batches k b).2 := by rfl

/-- Stage-2 N-BEATS joint parameter update in Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def algNbeatsForecastUpdate (L : ℕ) (η : ℝ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (p : NbeatsJointParams α γ M γDown γUp hidden) : NbeatsJointParams α γ M γDown γUp hidden :=
  algForecastUpdate η (nbeatsSampleForecastLoss L VDown VUp batches l) p

theorem algNbeatsForecastUpdate_def (L : ℕ) (η : ℝ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (p : NbeatsJointParams α γ M γDown γUp hidden) :
    algNbeatsForecastUpdate L η VDown VUp batches l p =
      algForecastUpdate η (nbeatsSampleForecastLoss L VDown VUp batches l) p := by rfl

/-- Stack-wise Stage-2 update rule matching Algorithm 1 (`iclr2024_final.tex:325`). -/
theorem algNbeatsForecastUpdate_stack (L : ℕ) (η : ℝ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (p : NbeatsJointParams α γ M γDown γUp hidden)
    (hdiff : ∀ k b, DifferentiableAt ℝ (nbeatsSampleForecastLoss L VDown VUp batches l k b) p)
    (m : Fin M) :
    (algNbeatsForecastUpdate L η VDown VUp batches l p).ofLp m =
      p.ofLp m + (η / ((K : ℝ) * (B : ℝ))) • ∑ k : Fin K, ∑ b : Fin B,
        gradient (fun u ↦ nbeatsSampleForecastLoss L VDown VUp batches l k b
          (WithLp.toLp 2 (Function.update p.ofLp m u))) (p.ofLp m) := by
  rw [algNbeatsForecastUpdate_def, algForecastUpdate_eq_avg_sum_gradient η _ p hdiff,
    PiLp.add_apply, PiLp.smul_apply]
  congr 2
  let evalm : NbeatsJointParams α γ M γDown γUp hidden →+
      JointStackParams α γ (γDown m) (γUp m) (hidden m) :=
    { toFun := fun q ↦ q.ofLp m, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change evalm (∑ k : Fin K, ∑ b : Fin B,
    gradient (nbeatsSampleForecastLoss L VDown VUp batches l k b) p) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun b _ ↦ gradient_ofLp_eq (hdiff k b) m

/-- Equivalence between `algNbeatsForecastUpdate` and the gradient step on forecasting risk. -/
theorem algNbeatsForecastUpdate_eq_gradient_forecastingRisk (hK : 1 ≤ K) (hB : 1 ≤ B) (L : ℕ)
    (η : ℝ) (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (p : NbeatsJointParams α γ M γDown γUp hidden) :
    algNbeatsForecastUpdate L η VDown VUp batches l p =
      p + η • gradient (fun q ↦ forecastingRisk (fun k ↦ empiricalJointMeasure (batches k)) l
        (parameterizedNbeatsForecast L (extractorToANNChain (jointToExtractor q))
          VDown (jointToWDown q) VUp (jointToWUp q))) p :=
  algForecastUpdate_eq_gradient_forecastingRisk hK hB η batches l
    (fun q ↦ parameterizedNbeatsForecast L (extractorToANNChain (jointToExtractor q))
      VDown (jointToWDown q) VUp (jointToWUp q))
    (nbeatsSampleForecastLoss L VDown VUp batches l) (fun _ _ _ ↦ rfl) p

/-- Full two-stage alternating Algorithm 1 step. -/
@[nolint defsWithUnderscore]
noncomputable def algNbeatsStep (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (η lam : ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (p : NbeatsJointParams α γ M γDown γUp hidden) : NbeatsJointParams α γ M γDown γUp hidden :=
  let Φ' := algNbeatsAlignmentUpdate hK L ε η lam σ VUp (jointToWUp p) batches (jointToExtractor p)
  algNbeatsForecastUpdate L η VDown VUp batches l (jointWithExtractor p Φ')

theorem algNbeatsStep_def (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (η lam : ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (p : NbeatsJointParams α γ M γDown γUp hidden) :
    algNbeatsStep hK L ε η lam σ VDown VUp batches l p =
      algNbeatsForecastUpdate L η VDown VUp batches l (jointWithExtractor p
        (algNbeatsAlignmentUpdate hK L ε η lam σ VUp (jointToWUp p) batches
          (jointToExtractor p))) := by rfl

end NbeatsAlg

/-! ### Non-degenerate witnesses -/

/-- Concrete non-degenerate `M = 2`-stack, `L = 2`-block, `K = 2`-domain Feature-aligned N-BEATS
instance on `ℝ² → ℝ¹` with `γ = 2` and `softmax` normalization. -/
theorem exists_nontrivial_featureAligned_nbeats :
    ∃ (net : Fin 2 → NeuralNetwork.ANNChain 2 2)
      (VDown : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (WDown : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (VUp WUp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      (∀ k, IsProbabilityMeasure (P k)) ∧ (∀ k, MemLp id 2 (P k).fst) ∧
      (∀ m : Fin 2, 0 < stackFeatureLipConst 2 1 (fun n ↦ annChainLipBound (net n))
        (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) m) ∧
      0 < (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
        (fun p ↦ quadEntropicWasserstein 1 (P p.1).fst (P p.2).fst) ∧
      (∀ m : Fin 2, annChainReluEval (net m) (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0) ∧
      parameterizedNbeatsForecast 2 net VDown WDown VUp WUp
        (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 ∧
      parameterizedSinkhornAlignmentLoss (by decide) 2 1 (softmaxNormalizer (by decide : 2 ≤ 2))
          net VUp WUp P ≤
        stackAlignmentBoundConst 2 1 (fun n ↦ annChainLipBound (net n))
            (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) *
          (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
            (fun p ↦ quadEntropicWasserstein 1 (P p.1).fst (P p.2).fst) ∧
      parameterizedTotalTrainingObjective (by decide) 2 1 1 P smapeLoss
          (softmaxNormalizer (by decide : 2 ≤ 2)) net VDown WDown VUp WUp ≤
        forecastingRisk P smapeLoss (parameterizedNbeatsForecast 2 net VDown WDown VUp WUp) +
          1 * (stackAlignmentBoundConst 2 1 (fun n ↦ annChainLipBound (net n))
              (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) *
            (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
              (fun p ↦ quadEntropicWasserstein 1 (P p.1).fst (P p.2).fst)) := by
  let net : Fin 2 → NeuralNetwork.ANNChain 2 2 := fun _ ↦ NeuralNetwork.ANNChain.single ⟨1, 0⟩
  let VDown : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let WDown : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0
  let VUp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let WUp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let x1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ if k = 0 then Measure.dirac (x0, 0) else Measure.dirac (x1, 0)
  have hprob : ∀ k : Fin 2, IsProbabilityMeasure (P k) := fun k ↦ by
    by_cases hk : k = 0 <;> simp only [P, hk, ↓reduceIte] <;> infer_instance
  have hfst : ∀ k : Fin 2, (P k).fst = if k = 0 then Measure.dirac x0 else Measure.dirac x1 :=
    fun k ↦ by ext s hs; fin_cases k <;> simp [P, Measure.fst_apply hs,
      Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs] <;> rfl
  have hmom : ∀ k : Fin 2, MemLp id 2 (P k).fst := fun k ↦ by
    rw [hfst k]; split_ifs <;> exact memLp_two_id_dirac _
  have hIdPos : 0 < matrixEuclideanOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [matrixEuclideanOpNorm_def, pos_iff_ne_zero]; intro h0
    have hle := ContinuousLinearMap.le_opNNNorm
      (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap x1
    rw [h0, zero_mul, nonpos_iff_eq_zero, nnNorm_eq_zero] at hle
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hle; simp [x1] at hc
  have hx1_ann : ∀ m : Fin 2, annChainReluEval (net m) x1 = x1 := fun m ↦ by
    ext i; fin_cases i <;> simp [net, x1, NeuralNetwork.relu_def]
  have h0_ann : ∀ m : Fin 2, annChainReluEval (net m) 0 = 0 := fun m ↦ by
    ext i; simp [net, NeuralNetwork.relu_def]
  have hres_x1 : ∀ m : Fin 2,
      residualOp (annChainReluEval (net m)) (basisLinearOp (VUp m) (WUp m)) x1 = 0 := fun m ↦ by
    rw [residualOp_apply, hx1_ann m, basisLinearOp_apply]; simp [VUp, WUp]
  have hres_0 : ∀ m : Fin 2,
      residualOp (annChainReluEval (net m)) (basisLinearOp (VUp m) (WUp m)) 0 = 0 := fun m ↦ by
    rw [residualOp_apply, h0_ann m, basisLinearOp_apply]; simp
  refine ⟨net, VDown, WDown, VUp, WUp, P, hprob, hmom, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; exact stackFeatureLipConst_pos 2 _ m zero_lt_one (by simpa [net] using hIdPos)
  · refine lt_of_lt_of_le ?_ (Finset.le_sup'
      (f := fun p : Fin 2 × Fin 2 ↦ quadEntropicWasserstein 1 (P p.1).fst (P p.2).fst)
      (mem_distinctDomainPairs_iff (p := (0, 1)).mpr (by decide)))
    rw [quadEntropicWasserstein_def, hfst 0, hfst 1]
    simp [MeasureTheory.entropicTransportCost_dirac_dirac measurable_quadTransportCost, x0, x1]
  · intro m hzero; rw [hx1_ann m] at hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero; simp [x1] at h0
  · intro hzero
    have hpred : parameterizedNbeatsForecast 2 net VDown WDown VUp WUp x1 =
        basisLinearOp (VDown 0) (WDown 0) x1 := by
      rw [parameterizedNbeatsForecast_def, nbeatsForecast_def, Fin.sum_univ_two]
      have hstack0 : stackInput 2 (fun m ↦ annChainReluEval (net m))
          (fun m ↦ basisLinearOp (VUp m) (WUp m)) 0 x1 = x1 :=
        stackInput_zero 2 _ _ (by decide) x1
      have hstack1 : stackInput 2 (fun m ↦ annChainReluEval (net m))
          (fun m ↦ basisLinearOp (VUp m) (WUp m)) 1 x1 = 0 := by
        rw [show (1 : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, stackInput_succ,
          show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hstack0,
          Function.iterate_succ_apply', Function.iterate_one, hres_x1 0, hres_0 0]
      rw [hstack0, hstack1, stackForecast_def, stackForecast_def, Finset.sum_range_succ,
        Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Function.iterate_zero_apply, Function.iterate_one, hx1_ann, h0_ann, hres_x1,
        hres_0, basisLinearOp_apply, map_zero, add_zero]
    rw [hpred] at hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp [basisLinearOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, VDown, WDown, x1] at h0
  · exact parameterizedSinkhornAlignmentLoss_softmax_le (by decide) 2 1 (by decide)
      net VUp WUp P hmom
  · exact parameterizedTotalTrainingObjective_softmax_le (by decide) 2 1 (by decide)
      zero_le_one P smapeLoss net VDown WDown VUp WUp hmom

private lemma differentiableAt_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {x : E} (hf : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (f y)) x :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm :
    (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).differentiableAt.comp x (differentiableAt_pi.mpr hf)

private lemma differentiableAt_basisLinearOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dOut dBasis γ : ℕ} (V : Matrix (Fin dOut) (Fin dBasis) ℝ)
    {W : E → Matrix (Fin dBasis) (Fin γ) ℝ} {z : E → EuclideanSpace ℝ (Fin γ)} {x : E}
    (hW : ∀ i j, DifferentiableAt ℝ (fun y ↦ W y i j) x) (hz : DifferentiableAt ℝ z x) :
    DifferentiableAt ℝ (fun y ↦ basisLinearOp V (W y) (z y)) x := by
  have hc : ∀ j : Fin γ, DifferentiableAt ℝ (fun y ↦ PiLp.proj 2 (fun _ : Fin γ ↦ ℝ) j (z y)) x :=
    fun j ↦ (PiLp.proj 2 (fun _ : Fin γ ↦ ℝ) j).differentiableAt.comp x hz
  rw [show (fun y ↦ basisLinearOp V (W y) (z y)) = fun y ↦ WithLp.toLp 2
      (fun i ↦ ∑ j : Fin γ, (∑ k : Fin dBasis, V i k * W y k j) * z y j) by
    ext y i; simp [basisLinearOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]]
  exact differentiableAt_toLp fun i ↦ DifferentiableAt.fun_sum fun j _ ↦
    (DifferentiableAt.fun_sum fun k _ ↦ (hW k j).const_mul (V i k)).mul (hc j)

private lemma differentiableAt_fcLayer_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dIn dOut : ℕ} {W : E → Matrix (Fin dOut) (Fin dIn) ℝ} {b : E → Fin dOut → ℝ}
    {z : E → EuclideanSpace ℝ (Fin dIn)} {x : E}
    (hW : ∀ r c, DifferentiableAt ℝ (fun y ↦ W y r c) x)
    (hb : ∀ r, DifferentiableAt ℝ (fun y ↦ b y r) x) (hz : DifferentiableAt ℝ z x)
    (hpos : ∀ r, 0 < (W x).mulVec (z x).ofLp r + b x r) :
    DifferentiableAt ℝ (fun y ↦ fcLayer { weight := W y, bias := b y } (z y)) x := by
  have hc : ∀ c : Fin dIn,
      DifferentiableAt ℝ (fun y ↦ PiLp.proj 2 (fun _ : Fin dIn ↦ ℝ) c (z y)) x :=
    fun c ↦ (PiLp.proj 2 (fun _ : Fin dIn ↦ ℝ) c).differentiableAt.comp x hz
  have hpre : ∀ r : Fin dOut,
      DifferentiableAt ℝ (fun y ↦ ((W y).mulVec (z y).ofLp) r + b y r) x := fun r ↦ by
    rw [show (fun y ↦ ((W y).mulVec (z y).ofLp) r + b y r) =
        fun y ↦ (∑ c : Fin dIn, W y r c * z y c) + b y r by
      ext y; simp [Matrix.mulVec, dotProduct]]
    exact (DifferentiableAt.fun_sum fun c _ ↦ (hW r c).mul (hc c)).add (hb r)
  rw [show (fun y ↦ fcLayer { weight := W y, bias := b y } (z y)) =
      fun y ↦ WithLp.toLp 2 (fun r ↦ NeuralNetwork.relu (((W y).mulVec (z y).ofLp) r + b y r)) by
    ext y r; simp [fcLayer_apply]]
  exact differentiableAt_toLp fun r ↦ (hpre r).congr_of_eventuallyEq <|
    ((hpre r).continuousAt.eventually (Ioi_mem_nhds (hpos r))).mono fun _ hy ↦
      NeuralNetwork.relu_eq_self_of_nonneg hy.le

private abbrev nbeatsIγB : Fin 2 → ℕ | ⟨0, _⟩ => 2 | ⟨_ + 1, _⟩ => 3

private noncomputable def nbeatsIV : ∀ m : Fin 2, Matrix (Fin 2) (Fin (nbeatsIγB m)) ℝ
  | ⟨0, _⟩ => trendBasisMatrix 2 2
  | ⟨_ + 1, _⟩ => seasonalityBasisMatrix 2 1

private noncomputable def nbeatsIBatches :
    Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun k _ ↦
  if k = 0 then (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0)
  else (WithLp.toLp 2 (fun j ↦ if j = 0 then (2 : ℝ) else 1), 0)

private noncomputable def nbeatsIP0 : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []) :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl ⟨_, Sum.inl (r, c)⟩ => if r.val = c.val then (1 : ℝ) else 0
    | Sum.inl ⟨_, Sum.inr _⟩ => (1 : ℝ)
    | Sum.inr (Sum.inl (i, j)) => if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0
    | Sum.inr (Sum.inr (i, j)) => if i.val = 0 ∧ j.val = 0 then (1 / 8 : ℝ) else 0

private def nbeatsILayer (q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []))
    (n : Fin 2) : NeuralNetwork.AffineLayer 2 2 :=
  { weight := Matrix.of fun a b ↦ (q.ofLp n) (Sum.inl ⟨0, Sum.inl (a, b)⟩)
    bias := fun a ↦ (q.ofLp n) (Sum.inl ⟨0, Sum.inr a⟩) }

private noncomputable def nbeatsIPreact
    (q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ [])) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ
  | ⟨0, _⟩, x, r => ((nbeatsILayer q 0).weight.mulVec x.ofLp) r + (nbeatsILayer q 0).bias r
  | ⟨_ + 1, _⟩, x, r =>
      let x' := x - basisLinearOp (nbeatsIV 0) (jointToWUp q 0) (fcLayer (nbeatsILayer q 0) x)
      ((nbeatsILayer q 1).weight.mulVec x'.ofLp) r + (nbeatsILayer q 1).bias r

private lemma nbeatsIPred_eq (q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []))
    (x : EuclideanSpace ℝ (Fin 2)) :
    parameterizedNbeatsForecast 1 (extractorToANNChain (jointToExtractor q))
        nbeatsIV (jointToWDown q) nbeatsIV (jointToWUp q) x =
      basisLinearOp (nbeatsIV 0) (jointToWDown q 0) (fcLayer (nbeatsILayer q 0) x) +
      basisLinearOp (nbeatsIV 1) (jointToWDown q 1) (fcLayer (nbeatsILayer q 1)
        (x - basisLinearOp (nbeatsIV 0) (jointToWUp q 0) (fcLayer (nbeatsILayer q 0) x))) := by
  rw [parameterizedNbeatsForecast_def, nbeatsForecast_def, Fin.sum_univ_two, stackForecast_one,
    stackForecast_one, show (1 : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, stackInput_succ,
    show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, stackInput_zero 1 _ _ (by decide),
    Function.iterate_one, residualOp_apply]
  simp only [extractorToANNChain_apply, extractorStackToANNChain_nil, annChainReluEval_single,
    jointToExtractor_apply]
  rfl

private lemma nbeatsI_coord_diff (m : Fin 2)
    (idx : ExtractorStackIdx 2 2 ((fun _ : Fin 2 ↦ []) m) ⊕
      (Fin (nbeatsIγB m) × Fin 2) ⊕ (Fin (nbeatsIγB m) × Fin 2))
    (q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ [])) :
    DifferentiableAt ℝ (fun p : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []) ↦
      (p.ofLp m) idx) q :=
  ((EuclideanSpace.proj (𝕜 := ℝ) idx).comp
    (PiLp.proj 2 (fun n ↦ JointStackParams 2 2 (nbeatsIγB n) (nbeatsIγB n) []) m)).differentiableAt

private lemma nbeatsI_fc0_diff {q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ [])}
    {x : EuclideanSpace ℝ (Fin 2)} (hpos : ∀ r, 0 < nbeatsIPreact q 0 x r) :
    DifferentiableAt ℝ (fun p ↦ fcLayer (nbeatsILayer p 0) x) q :=
  differentiableAt_fcLayer_pos (fun _ _ ↦ nbeatsI_coord_diff 0 _ q)
    (fun _ ↦ nbeatsI_coord_diff 0 _ q) (differentiableAt_const x) hpos

private lemma nbeatsI_res0_diff {q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ [])}
    {x : EuclideanSpace ℝ (Fin 2)} (hpos : ∀ r, 0 < nbeatsIPreact q 0 x r) :
    DifferentiableAt ℝ (fun p ↦
      x - basisLinearOp (nbeatsIV 0) (jointToWUp p 0) (fcLayer (nbeatsILayer p 0) x)) q :=
  (differentiableAt_const x).sub
    (differentiableAt_basisLinearOp (nbeatsIV 0) (fun _ _ ↦ nbeatsI_coord_diff 0 _ q)
      (nbeatsI_fc0_diff hpos))

private lemma nbeatsI_pred_diff {q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ [])}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ r, 0 < nbeatsIPreact q 0 x r) (h1 : ∀ r, 0 < nbeatsIPreact q 1 x r) :
    DifferentiableAt ℝ (fun p ↦ parameterizedNbeatsForecast 1
      (extractorToANNChain (jointToExtractor p)) nbeatsIV (jointToWDown p)
      nbeatsIV (jointToWUp p) x) q := by
  have hpeq : (fun p ↦ parameterizedNbeatsForecast 1 (extractorToANNChain (jointToExtractor p))
      nbeatsIV (jointToWDown p) nbeatsIV (jointToWUp p) x) = fun p ↦
      basisLinearOp (nbeatsIV 0) (jointToWDown p 0) (fcLayer (nbeatsILayer p 0) x) +
      basisLinearOp (nbeatsIV 1) (jointToWDown p 1) (fcLayer (nbeatsILayer p 1)
        (x - basisLinearOp (nbeatsIV 0) (jointToWUp p 0) (fcLayer (nbeatsILayer p 0) x))) :=
    funext fun p ↦ nbeatsIPred_eq p x
  rw [hpeq]
  exact (differentiableAt_basisLinearOp (nbeatsIV 0) (fun _ _ ↦ nbeatsI_coord_diff 0 _ q)
      (nbeatsI_fc0_diff h0)).add
    (differentiableAt_basisLinearOp (nbeatsIV 1) (fun _ _ ↦ nbeatsI_coord_diff 1 _ q)
      (differentiableAt_fcLayer_pos (fun _ _ ↦ nbeatsI_coord_diff 1 _ q)
        (fun _ ↦ nbeatsI_coord_diff 1 _ q) (nbeatsI_res0_diff h0) h1))

private lemma nbeatsI_diff_of_prepos
    {q : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ [])}
    (hpos : ∀ k r, 0 < nbeatsIPreact q 0 (nbeatsIBatches k 0).1 r ∧
      0 < nbeatsIPreact q 1 (nbeatsIBatches k 0).1 r) (k : Fin 2) (b : Fin 1) :
    DifferentiableAt ℝ (nbeatsSampleForecastLoss 1 nbeatsIV nbeatsIV nbeatsIBatches
      (fun yh y ↦ ‖yh - y‖ ^ 2) k b) q := by
  have hb0 : b = 0 := Subsingleton.elim b 0; subst hb0
  have hpd := nbeatsI_pred_diff (fun r ↦ (hpos k r).1) (fun r ↦ (hpos k r).2)
  have hleq : nbeatsSampleForecastLoss 1 nbeatsIV nbeatsIV nbeatsIBatches
      (fun yh y ↦ ‖yh - y‖ ^ 2) k 0 =
      fun p : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []) ↦ ∑ i : Fin 2,
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i (parameterizedNbeatsForecast 1
          (extractorToANNChain (jointToExtractor p)) nbeatsIV (jointToWDown p)
          nbeatsIV (jointToWUp p) (nbeatsIBatches k 0).1) - (nbeatsIBatches k 0).2 i) ^ 2 := by
    ext p; simp only [nbeatsSampleForecastLoss_def, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply,
      PiLp.proj_apply, Real.norm_eq_abs, sq_abs]
  rw [hleq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).differentiableAt.comp q hpd).sub_const _).pow 2

private lemma nbeatsI_fc0_x0 :
    fcLayer (nbeatsILayer nbeatsIP0 0) (nbeatsIBatches 0 0).1 =
      WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
  ext i; fin_cases i <;>
    simp only [fcLayer_apply, nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, PiLp.toLp_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_one, add_zero, zero_add, NeuralNetwork.relu_def] <;> norm_num

private lemma nbeatsI_fc0_x1 :
    fcLayer (nbeatsILayer nbeatsIP0 0) (nbeatsIBatches 1 0).1 =
      WithLp.toLp 2 (fun j ↦ if j = 0 then (3 : ℝ) else 2) := by
  ext i; fin_cases i <;>
    simp only [fcLayer_apply, nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, PiLp.toLp_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero, one_ne_zero.symm, mul_one, add_zero, NeuralNetwork.relu_def] <;> norm_num

private lemma nbeatsI_wup0 (v : EuclideanSpace ℝ (Fin 2)) :
    basisLinearOp (nbeatsIV 0) (jointToWUp nbeatsIP0 0) v = WithLp.toLp 2 (fun _ ↦ v 0 / 8) := by
  rw [basisLinearOp_apply]; ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, nbeatsIV]
  fin_cases i <;>
    simp [Fin.sum_univ_two, trendBasisMatrix_apply, nbeatsIP0] <;> ring

private lemma nbeatsI_wdown (m : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    basisLinearOp (nbeatsIV m) (jointToWDown nbeatsIP0 m) v = WithLp.toLp 2 (fun _ ↦ v 0) := by
  rw [basisLinearOp_apply]; ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply]
  fin_cases m <;> dsimp only [nbeatsIV] <;> fin_cases i
  · simp [Fin.sum_univ_two, trendBasisMatrix_apply, nbeatsIP0]
  · simp [Fin.sum_univ_two, trendBasisMatrix_apply, nbeatsIP0]
  · simp [Fin.sum_univ_three, seasonalityBasisMatrix_zero_col, nbeatsIP0]
  · simp [Fin.sum_univ_three, seasonalityBasisMatrix_zero_col, nbeatsIP0]

private lemma nbeatsI_pre0_pos :
    ∀ k r, 0 < nbeatsIPreact nbeatsIP0 0 (nbeatsIBatches k 0).1 r ∧
      0 < nbeatsIPreact nbeatsIP0 1 (nbeatsIBatches k 0).1 r := by
  intro k r; constructor
  · fin_cases k <;> fin_cases r <;>
      simp only [nbeatsIPreact, nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, PiLp.toLp_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        zero_ne_one, one_ne_zero] <;> norm_num
  · fin_cases k
    · change 0 < nbeatsIPreact nbeatsIP0 1 (nbeatsIBatches 0 0).1 r
      dsimp only [nbeatsIPreact]; rw [nbeatsI_fc0_x0, nbeatsI_wup0]
      fin_cases r <;>
        simp only [nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, PiLp.sub_apply, PiLp.toLp_apply, Fin.val_zero,
          Fin.val_one, ↓reduceIte, one_ne_zero, one_ne_zero.symm] <;> norm_num
    · change 0 < nbeatsIPreact nbeatsIP0 1 (nbeatsIBatches 1 0).1 r
      dsimp only [nbeatsIPreact]; rw [nbeatsI_fc0_x1, nbeatsI_wup0]
      fin_cases r <;>
        simp only [nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, PiLp.sub_apply, PiLp.toLp_apply, Fin.val_zero,
          Fin.val_one, ↓reduceIte, one_ne_zero, one_ne_zero.symm] <;> norm_num

private lemma nbeatsI_align_pos :
    0 < empiricalAlignmentLoss (by decide : 2 ≤ 2) 1 1 (softmaxNormalizer (by decide : 2 ≤ 2))
      (fun m ↦ annChainReluEval (extractorToANNChain (jointToExtractor nbeatsIP0) m))
      (fun m ↦ basisLinearOp (nbeatsIV m) (jointToWUp nbeatsIP0 m)) nbeatsIBatches := by
  let σ := softmaxNormalizer (by decide : 2 ≤ 2)
  let ψ := fun n ↦ annChainReluEval (extractorToANNChain (jointToExtractor nbeatsIP0) n)
  let ξ := fun n ↦ basisLinearOp (nbeatsIV n) (jointToWUp nbeatsIP0 n)
  have hσ_ne : σ (fcLayer (nbeatsILayer nbeatsIP0 0) (nbeatsIBatches 0 0).1) ≠
      σ (fcLayer (nbeatsILayer nbeatsIP0 0) (nbeatsIBatches 1 0).1) := by
    rw [nbeatsI_fc0_x0, nbeatsI_fc0_x1]; intro h
    have hc := congrArg (fun z : openUnitBox 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [σ, coe_softmaxNormalizer, softmaxVec_apply, Fin.sum_univ_two, ↓reduceIte, h10] at hc
    have hd : Real.exp 2 / (Real.exp 2 + Real.exp 2) = 1 / 2 := by
      have hp : 0 < Real.exp 2 := Real.exp_pos 2; field_simp [hp.ne']; ring
    rw [hd] at hc
    have hp2 : 0 < Real.exp 3 + Real.exp 2 := by positivity
    have hm : Real.exp 3 + Real.exp 2 = 2 * Real.exp 3 := by
      have := congrArg (fun t ↦ 2 * (Real.exp 3 + Real.exp 2) * t) hc
      field_simp [hp2.ne'] at this; linarith
    linarith [Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 3)]
  have hem : ∀ m k, empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches k b).1) m =
      Measure.dirac (σ (stackFeatureMap 1 ψ ξ m (nbeatsIBatches k 0).1)) := fun m k ↦ by
    rw [empiricalFeatureMeasure_def]; simp [normalizedStackFeature_apply]
  have hsf0 : ∀ k, stackFeatureMap 1 ψ ξ 0 (nbeatsIBatches k 0).1 =
      fcLayer (nbeatsILayer nbeatsIP0 0) (nbeatsIBatches k 0).1 := fun k ↦ by
    rw [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, stackFeatureMap_zero 1 ψ ξ (by decide)]
    simp only [ψ, extractorToANNChain_apply, extractorStackToANNChain_nil,
      annChainReluEval_single, jointToExtractor_apply]; rfl
  have h01 : 0 < quadSinkhornDivergence 1
      (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches 0 b).1) 0)
      (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches 1 b).1) 0) := by
    rw [hem 0 0, hem 0 1, hsf0 0, hsf0 1]
    simp only [quadSinkhornDivergence_def,
      MeasureTheory.sinkhornDivergence_dirac_dirac measurable_quadTransportCost,
      quadTransportCost_apply, dist_self, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero,
      ENNReal.toReal_zero, zero_div, sub_zero, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact sq_pos_of_pos (dist_pos.mpr hσ_ne)
  rw [empiricalAlignmentLoss_def, Fin.sum_univ_two]
  change 0 < (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
      (fun p ↦ quadSinkhornDivergence 1
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.1 b).1) 0)
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.2 b).1) 0)) +
    (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
      (fun p ↦ quadSinkhornDivergence 1
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.1 b).1) 1)
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.2 b).1) 1))
  have ht0 : 0 < (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
      (fun p ↦ quadSinkhornDivergence 1
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.1 b).1) 0)
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.2 b).1) 0)) :=
    lt_of_lt_of_le h01 (Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦ quadSinkhornDivergence 1
      (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.1 b).1) 0)
      (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches p.2 b).1) 0))
      (mem_distinctDomainPairs_iff (p := (0, 1)).mpr (by decide)))
  obtain ⟨p, hp⟩ := distinctDomainPairs_nonempty (by decide : 2 ≤ 2)
  have ht1 : 0 ≤ (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
      (fun q ↦ quadSinkhornDivergence 1
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches q.1 b).1) 1)
        (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches q.2 b).1) 1)) := by
    refine le_trans ?_ (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 ↦ quadSinkhornDivergence 1
      (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches q.1 b).1) 1)
      (empiricalFeatureMeasure 1 σ ψ ξ (fun b ↦ (nbeatsIBatches q.2 b).1) 1)) hp)
    rw [hem 1 p.1, hem 1 p.2, quadSinkhornDivergence_def,
      MeasureTheory.sinkhornDivergence_dirac_dirac measurable_quadTransportCost]
    simp [quadTransportCost_apply]
  exact add_pos_of_pos_of_nonneg ht0 ht1

/-- Non-degenerate interpretable `N-BEATS-I` (`trendBasisMatrix 2 2`, `seasonalityBasisMatrix 2 1`)
witness with strictly positive ReLU pre-activations certifying differentiability of every sample
loss, strictly positive `forecastingRisk` and `empiricalAlignmentLoss`, and nonzero Algorithm 1
parameter updates (`algNbeatsForecastUpdate` and `algNbeatsStep`). -/
theorem exists_nontrivial_nbeatsI_and_alg_witness :
    let γB : Fin 2 → ℕ := fun m ↦ match m with | ⟨0, _⟩ => 2 | ⟨_ + 1, _⟩ => 3
    ∃ (VDown VUp : ∀ m : Fin 2, Matrix (Fin 2) (Fin (γB m)) ℝ)
      (batches : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (η : ℝ) (p₀ : NbeatsJointParams 2 2 2 γB γB (fun _ ↦ [])),
      let l : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun yh y ↦ ‖yh - y‖ ^ 2
      let σ := softmaxNormalizer (by decide : 2 ≤ 2)
      let pred := fun q ↦ parameterizedNbeatsForecast 1
        (extractorToANNChain (jointToExtractor q)) VDown (jointToWDown q) VUp (jointToWUp q)
      VDown 0 = trendBasisMatrix 2 2 ∧ VUp 0 = trendBasisMatrix 2 2 ∧
      VDown 1 = seasonalityBasisMatrix 2 1 ∧ VUp 1 = seasonalityBasisMatrix 2 1 ∧ 0 < η ∧
      (∀ k b, DifferentiableAt ℝ (nbeatsSampleForecastLoss 1 VDown VUp batches l k b) p₀) ∧
      0 < forecastingRisk (fun k ↦ empiricalJointMeasure (batches k)) l (pred p₀) ∧
      0 < empiricalAlignmentLoss (by decide : 2 ≤ 2) 1 1 σ
        (fun m ↦ annChainReluEval (extractorToANNChain (jointToExtractor p₀) m))
        (fun m ↦ basisLinearOp (VUp m) (jointToWUp p₀ m)) batches ∧
      algNbeatsForecastUpdate 1 η VDown VUp batches l p₀ ≠ p₀ ∧
      algNbeatsStep (by decide : 2 ≤ 2) 1 1 η 1 σ VDown VUp batches l p₀ ≠ p₀ := by
  let l : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun yh y ↦ ‖yh - y‖ ^ 2
  let σ := softmaxNormalizer (by decide : 2 ≤ 2)
  let x0 := (nbeatsIBatches 0 0).1
  let x1 := (nbeatsIBatches 1 0).1
  let pred : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦
    parameterizedNbeatsForecast 1 (extractorToANNChain (jointToExtractor q))
      nbeatsIV (jointToWDown q) nbeatsIV (jointToWUp q)
  let risk := fun q ↦ forecastingRisk (fun k ↦ empiricalJointMeasure (nbeatsIBatches k)) l (pred q)
  have hpred0 : pred nbeatsIP0 x0 = WithLp.toLp 2 (fun _ ↦ (15 / 4 : ℝ)) := by
    simp only [pred, nbeatsIPred_eq, x0, nbeatsI_fc0_x0, nbeatsI_wdown, nbeatsI_wup0]
    ext i; fin_cases i <;>
      simp only [fcLayer_apply, nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply,
        Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one, NeuralNetwork.relu_def] <;> norm_num
  have hpred1 : pred nbeatsIP0 x1 = WithLp.toLp 2 (fun _ ↦ (45 / 8 : ℝ)) := by
    simp only [pred, nbeatsIPred_eq, x1, nbeatsI_fc0_x1, nbeatsI_wdown, nbeatsI_wup0]
    ext i; fin_cases i <;>
      simp only [fcLayer_apply, nbeatsILayer, nbeatsIP0, nbeatsIBatches, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply,
        Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, one_ne_zero.symm,
        NeuralNetwork.relu_def] <;> norm_num
  have hrisk_pos : 0 < risk nbeatsIP0 := by
    dsimp only [risk]
    rw [forecastingRisk_empiricalJointMeasure (by decide) (by decide), Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, show (nbeatsIBatches 0 0).1 = x0 from rfl,
      show (nbeatsIBatches 1 0).1 = x1 from rfl, hpred0, hpred1]
    simp only [nbeatsIBatches, Fin.one_eq_zero_iff, ↓reduceIte, l, sub_zero,
      PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    norm_num
  let v : NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []) :=
    WithLp.toLp 2 (Pi.single (0 : Fin 2)
      (WithLp.toLp 2 (Pi.single (Sum.inr (Sum.inl ((⟨0, by decide⟩ : Fin (nbeatsIγB 0)),
        (0 : Fin 2)))) (1 : ℝ))))
  let E00 : Matrix (Fin (nbeatsIγB 0)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (1 : ℝ) else 0
  let δ q x := basisLinearOp (nbeatsIV 0) E00 (fcLayer (nbeatsILayer q 0) x)
  let dirD q := inner ℝ (pred q x0) (δ q x0) + inner ℝ (pred q x1) (δ q x1)
  have hpred_line : ∀ q (t : ℝ) x, pred (q + t • v) x = pred q x + t • δ q x := fun q t x ↦ by
    have hL0 : nbeatsILayer (q + t • v) 0 = nbeatsILayer q 0 := by
      ext i j <;> simp [nbeatsILayer, v]
    have hL1 : nbeatsILayer (q + t • v) 1 = nbeatsILayer q 1 := by
      ext i j <;> simp [nbeatsILayer, v]
    have hWU : jointToWUp (q + t • v) = jointToWUp q := by ext m i j; fin_cases m <;> simp [v]
    have hD1 : jointToWDown (q + t • v) 1 = jointToWDown q 1 := by ext i j; simp [v]
    have hD0 : jointToWDown (q + t • v) 0 = jointToWDown q 0 + t • E00 := by
      ext i j
      simp only [jointToWDown_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, v, E00, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff]
    simp only [pred]; rw [nbeatsIPred_eq, nbeatsIPred_eq, hL0, hL1, hWU, hD1, hD0]
    have hlin : basisLinearOp (nbeatsIV 0) (jointToWDown q 0 + t • E00)
          (fcLayer (nbeatsILayer q 0) x) =
        basisLinearOp (nbeatsIV 0) (jointToWDown q 0) (fcLayer (nbeatsILayer q 0) x) +
          t • δ q x := by
      dsimp only [δ]; simp only [basisLinearOp_apply, Matrix.mul_add, Matrix.mul_smul, map_add,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hlin, add_right_comm]
  have hinner_grad : ∀ q, (∀ k r, 0 < nbeatsIPreact q 0 (nbeatsIBatches k 0).1 r ∧
      0 < nbeatsIPreact q 1 (nbeatsIBatches k 0).1 r) → inner ℝ (gradient risk q) v = dirD q := by
    intro q hpos
    have hrisk_diff : DifferentiableAt ℝ risk q := by
      rw [show risk = fun p ↦ ((2 : ℕ) * (1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin 2, ∑ b : Fin 1,
          nbeatsSampleForecastLoss 1 nbeatsIV nbeatsIV nbeatsIBatches l k b p by
        ext p; exact forecastingRisk_empiricalJointMeasure (by decide)
          (by decide) nbeatsIBatches l _]
      exact (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        nbeatsI_diff_of_prepos hpos k b).const_mul _
    have hderiv : HasDerivAt (fun t : ℝ ↦ risk (q + t • v)) (dirD q) 0 := by
      have hfn : (fun t : ℝ ↦ risk (q + t • v)) = fun t : ℝ ↦ (1 / 2 : ℝ) *
          ((‖pred q x0‖ ^ 2 + 2 * inner ℝ (pred q x0) (δ q x0) * t + ‖δ q x0‖ ^ 2 * t ^ 2) +
           (‖pred q x1‖ ^ 2 + 2 * inner ℝ (pred q x1) (δ q x1) * t + ‖δ q x1‖ ^ 2 * t ^ 2)) := by
        ext t; simp only [risk]
        have h02 : (nbeatsIBatches 0 0).2 = 0 := rfl
        have h12 : (nbeatsIBatches 1 0).2 = 0 := rfl
        have h11 : (nbeatsIBatches 1 0).1 = x1 := rfl
        rw [forecastingRisk_empiricalJointMeasure (by decide) (by decide), Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.sum_univ_one, show (nbeatsIBatches 0 0).1 = x0 from rfl,
          h11, h02, h12]
        simp only [l, sub_zero]
        rw [hpred_line, hpred_line, norm_add_sq_real, norm_add_sq_real, inner_smul_right,
          inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        norm_num; ring
      rw [hfn]
      have hd : ∀ x, HasDerivAt (fun t : ℝ ↦ ‖pred q x‖ ^ 2 + 2 * inner ℝ (pred q x) (δ q x) * t +
          ‖δ q x‖ ^ 2 * t ^ 2) (2 * inner ℝ (pred q x) (δ q x)) 0 := fun x ↦ by
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ (pred q x) (δ q x))).const_add
          (‖pred q x‖ ^ 2)
        have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖δ q x‖ ^ 2)
        exact (h1.add h2).congr_deriv (by simp)
      exact (((hd x0).add (hd x1)).const_mul (1 / 2 : ℝ)).congr_deriv (by simp [dirD]; ring)
    have hl : HasDerivAt (fun t : ℝ ↦ q + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hcomp : HasDerivAt (fun t : ℝ ↦ risk (q + t • v)) (fderiv ℝ risk q v) 0 := by
      have hq0 : q + (0 : ℝ) • v = q := by simp
      have hfd : HasFDerivAt risk (fderiv ℝ risk q) (q + (0 : ℝ) • v) := by
        rw [hq0]; exact hrisk_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hl
    rw [inner_gradient_left]; exact hcomp.unique hderiv
  have hdir_p0 : 0 < dirD nbeatsIP0 := by
    have hE00 : E00 = jointToWDown nbeatsIP0 0 := by
      ext i j; simp [E00, jointToWDown_apply, nbeatsIP0]
    have hδ0 : δ nbeatsIP0 x0 = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
      dsimp only [δ]; rw [hE00, nbeatsI_wdown]; simp [x0, nbeatsI_fc0_x0]
    have hδ1 : δ nbeatsIP0 x1 = WithLp.toLp 2 (fun _ ↦ (3 : ℝ)) := by
      dsimp only [δ]; rw [hE00, nbeatsI_wdown]; simp [x1, nbeatsI_fc0_x1]
    simp only [dirD, hpred0, hpred1, hδ0, hδ1, PiLp.inner_apply, Fin.sum_univ_two, PiLp.toLp_apply,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hwt : ∀ m a b,
      DifferentiableAt ℝ (fun q ↦ (nbeatsILayer q m).weight a b) nbeatsIP0 := fun m a b ↦
    nbeatsI_coord_diff m (Sum.inl ⟨0, Sum.inl (a, b)⟩) nbeatsIP0
  have hbi : ∀ m a,
      DifferentiableAt ℝ (fun q ↦ (nbeatsILayer q m).bias a) nbeatsIP0 := fun m a ↦
    nbeatsI_coord_diff m (Sum.inl ⟨0, Sum.inr a⟩) nbeatsIP0
  have hpre_diff : ∀ k m r, DifferentiableAt ℝ
      (fun q ↦ nbeatsIPreact q m (nbeatsIBatches k 0).1 r) nbeatsIP0 := fun k m r ↦ by
    fin_cases m
    · change DifferentiableAt ℝ (fun q ↦ nbeatsIPreact q 0 (nbeatsIBatches k 0).1 r) nbeatsIP0
      rw [show (fun q ↦ nbeatsIPreact q 0 (nbeatsIBatches k 0).1 r) = fun q ↦
          (∑ c : Fin 2, (nbeatsILayer q 0).weight r c * (nbeatsIBatches k 0).1 c) +
            (nbeatsILayer q 0).bias r by ext q; simp [nbeatsIPreact, Matrix.mulVec, dotProduct]]
      exact (DifferentiableAt.fun_sum fun c _ ↦ (hwt 0 r c).mul_const _).add (hbi 0 r)
    · change DifferentiableAt ℝ (fun q ↦ nbeatsIPreact q 1 (nbeatsIBatches k 0).1 r) nbeatsIP0
      have hres := nbeatsI_res0_diff (fun s ↦ (nbeatsI_pre0_pos k s).1)
      rw [show (fun q ↦ nbeatsIPreact q 1 (nbeatsIBatches k 0).1 r) = fun q ↦
          (∑ c : Fin 2, (nbeatsILayer q 1).weight r c * PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) c
            ((nbeatsIBatches k 0).1 - basisLinearOp (nbeatsIV 0) (jointToWUp q 0)
              (fcLayer (nbeatsILayer q 0) (nbeatsIBatches k 0).1))) +
            (nbeatsILayer q 1).bias r by ext q; simp [nbeatsIPreact, Matrix.mulVec, dotProduct]]
      exact (DifferentiableAt.fun_sum fun c _ ↦ (hwt 1 r c).mul
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) c).differentiableAt.comp nbeatsIP0 hres)).add
        (hbi 1 r)
  have hdir_diff : DifferentiableAt ℝ dirD nbeatsIP0 := by
    have hp0 := nbeatsI_pred_diff (fun r ↦ (nbeatsI_pre0_pos 0 r).1)
      (fun r ↦ (nbeatsI_pre0_pos 0 r).2)
    have hp1 := nbeatsI_pred_diff (fun r ↦ (nbeatsI_pre0_pos 1 r).1)
      (fun r ↦ (nbeatsI_pre0_pos 1 r).2)
    have hδ0 := differentiableAt_basisLinearOp (W := fun _ ↦ E00) (nbeatsIV 0)
      (fun _ _ ↦ differentiableAt_const _)
      (nbeatsI_fc0_diff (fun r ↦ (nbeatsI_pre0_pos 0 r).1))
    have hδ1 := differentiableAt_basisLinearOp (W := fun _ ↦ E00) (nbeatsIV 0)
      (fun _ _ ↦ differentiableAt_const _)
      (nbeatsI_fc0_diff (fun r ↦ (nbeatsI_pre0_pos 1 r).1))
    exact (DifferentiableAt.inner ℝ hp0 hδ0).add (DifferentiableAt.inner ℝ hp1 hδ1)
  let G₀ := gradient (fun p ↦ (1 : ℝ) * nbeatsAlignmentObj (by decide : 2 ≤ 2) 1 1 σ nbeatsIV
    (jointToWUp nbeatsIP0) nbeatsIBatches p) (jointToExtractor nbeatsIP0)
  let pMid : ℝ → NbeatsJointParams 2 2 2 nbeatsIγB nbeatsIγB (fun _ ↦ []) :=
    fun t ↦ jointWithExtractor nbeatsIP0 (jointToExtractor nbeatsIP0 + t • G₀)
  have hpMid_cont : Continuous pMid :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun idx ↦ by
        rcases idx with i | r
        · exact (PiLp.continuous_apply 2 _ i).comp ((PiLp.continuous_apply 2 _ m).comp
            (continuous_const.add (continuous_id.smul continuous_const)))
        · exact continuous_const))
  have hpMid0 : pMid 0 = nbeatsIP0 := by simp [pMid]
  have hpre_ev : ∀ k m r, ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < nbeatsIPreact (pMid t) m (nbeatsIBatches k 0).1 r := fun k m r ↦ by
    have hp : ContinuousAt (fun q ↦ nbeatsIPreact q m (nbeatsIBatches k 0).1 r) (pMid 0) := by
      rw [hpMid0]; exact (hpre_diff k m r).continuousAt
    exact continuousAt_const.eventually_lt (hp.comp hpMid_cont.continuousAt) (by
      rw [hpMid0]; fin_cases m
      · exact (nbeatsI_pre0_pos k r).1
      · exact (nbeatsI_pre0_pos k r).2)
  have hdir_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < dirD (pMid t) := by
    have hd : ContinuousAt dirD (pMid 0) := by rw [hpMid0]; exact hdir_diff.continuousAt
    exact continuousAt_const.eventually_lt (hd.comp hpMid_cont.continuousAt)
      (by rw [hpMid0]; exact hdir_p0)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ k r, 0 < nbeatsIPreact (pMid t) 0 (nbeatsIBatches k 0).1 r ∧
        0 < nbeatsIPreact (pMid t) 1 (nbeatsIBatches k 0).1 r) ∧ 0 < dirD (pMid t) :=
    ((eventually_all.2 fun k ↦ eventually_all.2 fun r ↦
      (hpre_ev k 0 r).and (hpre_ev k 1 r)).and hdir_ev).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hmid, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨nbeatsIV, nbeatsIV, nbeatsIBatches, η, nbeatsIP0, rfl, rfl, rfl, rfl, hη,
    nbeatsI_diff_of_prepos nbeatsI_pre0_pos, hrisk_pos, nbeatsI_align_pos, ?_, ?_⟩
  · intro h_eq
    change algNbeatsForecastUpdate 1 η nbeatsIV nbeatsIV nbeatsIBatches l nbeatsIP0 =
      nbeatsIP0 at h_eq
    rw [algNbeatsForecastUpdate_eq_gradient_forecastingRisk
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)] at h_eq
    have hv := congrArg (fun q ↦ inner ℝ q v) h_eq
    rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      hinner_grad nbeatsIP0 nbeatsI_pre0_pos] at hv
    linarith [mul_pos hη hdir_p0]
  · intro h_eq
    change algNbeatsStep (by decide : 2 ≤ 2) 1 1 η 1 σ nbeatsIV nbeatsIV nbeatsIBatches l
      nbeatsIP0 = nbeatsIP0 at h_eq
    have hstep : algNbeatsStep (by decide : 2 ≤ 2) 1 1 η 1 σ nbeatsIV nbeatsIV nbeatsIBatches l
        nbeatsIP0 = pMid η + η • gradient risk (pMid η) := by
      rw [algNbeatsStep_def, algNbeatsForecastUpdate_eq_gradient_forecastingRisk
        (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)]; rfl
    rw [hstep] at h_eq
    have hv := congrArg (fun q ↦ inner ℝ q v) h_eq
    have hmid_in : inner ℝ (pMid η) v = inner ℝ nbeatsIP0 v := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, v, RCLike.inner_apply, conj_trivial]
      congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_ <;>
        rcases idx with i | r <;> simp [pMid]
    rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, hmid_in,
      hinner_grad (pMid η) hmid.1] at hv
    linarith [mul_pos hη hmid.2]

end Papers.arxiv_2305_15196

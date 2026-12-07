module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v2), https://arxiv.org/abs/2303.05607v2, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.MPCAndNLP
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Active KKT Sensitivity Operators, Linear Predictor, SQP Corrector, and Policy Loss

Core Euclidean-space operators and structures for predictor–corrector sensitivity-based data
augmentation in `arXiv:2303.05607v2`:

1. **Reduced active primal-dual carriers**: `PrimalDual`, `ActiveIndex`, `ActiveState`,
   accessors `stateW`, `stateLam`, `stateMuA`, `stateMu`, zero-extended embedding `toPrimalDual`,
   restriction `ofPrimalDual`, and Lipschitz/linearity properties.
2. **Compact active KKT system & sensitivity operators**: `compactKKTMap`, KKT Jacobian matrix
   `kktMatrix`, parameter sensitivity matrix `paramSensitivityMatrix`, sensitivity matrix
   `sensitivityMatrix` (`H_i = -M_i⁻¹ N_i`), linear predictor `linearPredictor`, corrector
   residual `correctorResidual`, and SQP/Newton corrector step `newtonCorrectorStep`.
3. **Policy approximator, cover, and local KKT sublevel sets**: `ParametricPolicy`,
   `SampleRegionCover`, empirical least-squares loss `ParametricPolicy.empiricalLSE`, and
   localized KKT sublevel sets `localKKTSublevelSet` with radius `localKKTRadius`.

## Main declarations

- `Papers.arxiv_2303_05607.PrimalDual`, `Papers.arxiv_2303_05607.ActiveIndex`,
  `Papers.arxiv_2303_05607.ActiveState`, `Papers.arxiv_2303_05607.stateW`,
  `Papers.arxiv_2303_05607.stateLam`, `Papers.arxiv_2303_05607.stateMuA`,
  `Papers.arxiv_2303_05607.stateMu`, `Papers.arxiv_2303_05607.toPrimalDual`,
  `Papers.arxiv_2303_05607.ofPrimalDual`.
- `Papers.arxiv_2303_05607.compactKKTMap`, `Papers.arxiv_2303_05607.kktMatrix`,
  `Papers.arxiv_2303_05607.paramSensitivityMatrix`,
  `Papers.arxiv_2303_05607.sensitivityMatrix`, `Papers.arxiv_2303_05607.linearPredictor`,
  `Papers.arxiv_2303_05607.correctorResidual`,
  `Papers.arxiv_2303_05607.newtonCorrectorStep`.
- `Papers.arxiv_2303_05607.ParametricPolicy`, `Papers.arxiv_2303_05607.SampleRegionCover`,
  `Papers.arxiv_2303_05607.localKKTSublevelSet`,
  `Papers.arxiv_2303_05607.localKKTRadius`.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v2`,
lines 183–449):
- `\label{Eq:KKTcompact}`: `PrimalDual`, `ActiveIndex`, `ActiveState`, `compactKKTMap`.
- `\label{Eq:SensitivityUpdate1}`: `kktMatrix`, `paramSensitivityMatrix`, `sensitivityMatrix`,
  `linearPredictor`.
- `\label{Eq:LSE}`, `\label{asm:RichParametrization}`:
  `ParametricPolicy`, `ParametricPolicy.empiricalLSE`, `SampleRegionCover`.
- `\label{Eq:NewtonCorrector}`, `\label{Eq:Errorbound}`:
  `correctorResidual`, `newtonCorrectorStep`, `localKKTSublevelSet`, `localKKTRadius`.

## Formalization notes

See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`) for mathematical notes on
statement conditions in `arXiv:2303.05607v2`.
-/

@[expose] public section

namespace Papers.arxiv_2303_05607

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Reduced Active Primal-Dual Carriers -/

/-- Full primal-dual vector `(w, λ, μ) ∈ ℝ^{n_w} × ℝ^{n_c} × ℝ^{n_g}`. -/
abbrev PrimalDual (n_w n_c n_g : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n_w) × (Fin n_c → ℝ) × (Fin n_g → ℝ)

/-- Index sum type `Fin n_w ⊕ Fin n_c ⊕ {j // j ∈ A}` for the reduced active primal-dual
vector `[w, λ, μ_A]ᵀ`. -/
abbrev ActiveIndex (n_w n_c : ℕ) {n_g : ℕ} (A : Finset (Fin n_g)) : Type :=
  Fin n_w ⊕ Fin n_c ⊕ {j : Fin n_g // j ∈ A}

/-- Reduced active primal-dual Euclidean space `EuclideanSpace ℝ (ActiveIndex n_w n_c A)`. -/
abbrev ActiveState (n_w n_c : ℕ) {n_g : ℕ} (A : Finset (Fin n_g)) : Type :=
  EuclideanSpace ℝ (ActiveIndex n_w n_c A)

section ActiveStateAccessors
variable {n_w n_c n_g : ℕ} {A : Finset (Fin n_g)}

/-- Primal component `w` of a reduced active primal-dual vector `s`. -/
def stateW (s : ActiveState n_w n_c A) : EuclideanSpace ℝ (Fin n_w) :=
  WithLp.toLp 2 fun r ↦ s.ofLp (Sum.inl r)

theorem stateW_def (s : ActiveState n_w n_c A) :
    stateW s = WithLp.toLp 2 fun r ↦ s.ofLp (Sum.inl r) := rfl

@[simp, grind =]
theorem stateW_apply (s : ActiveState n_w n_c A) (r : Fin n_w) :
    (stateW s).ofLp r = s.ofLp (Sum.inl r) := rfl

/-- Equality multiplier component `λ` of a reduced active primal-dual vector `s`. -/
def stateLam (s : ActiveState n_w n_c A) : Fin n_c → ℝ :=
  fun i ↦ s.ofLp (Sum.inr (Sum.inl i))

theorem stateLam_def (s : ActiveState n_w n_c A) :
    stateLam s = fun i ↦ s.ofLp (Sum.inr (Sum.inl i)) := rfl

@[simp, grind =]
theorem stateLam_apply (s : ActiveState n_w n_c A) (i : Fin n_c) :
    stateLam s i = s.ofLp (Sum.inr (Sum.inl i)) := rfl

/-- Active inequality multiplier component `μ_A` of a reduced active primal-dual vector `s`. -/
def stateMuA (s : ActiveState n_w n_c A) : {j : Fin n_g // j ∈ A} → ℝ :=
  fun j ↦ s.ofLp (Sum.inr (Sum.inr j))

theorem stateMuA_def (s : ActiveState n_w n_c A) :
    stateMuA s = fun j ↦ s.ofLp (Sum.inr (Sum.inr j)) := rfl

@[simp, grind =]
theorem stateMuA_apply (s : ActiveState n_w n_c A) (j : {j : Fin n_g // j ∈ A}) :
    stateMuA s j = s.ofLp (Sum.inr (Sum.inr j)) := rfl

/-- Zero-extended full inequality multiplier vector `μ : Fin n_g → ℝ` (`μ_j = 0` for `j ∉ A`). -/
def stateMu (s : ActiveState n_w n_c A) : Fin n_g → ℝ :=
  fun j ↦ if hj : j ∈ A then s.ofLp (Sum.inr (Sum.inr ⟨j, hj⟩)) else 0

theorem stateMu_def (s : ActiveState n_w n_c A) :
    stateMu s = fun j ↦ if hj : j ∈ A then s.ofLp (Sum.inr (Sum.inr ⟨j, hj⟩)) else 0 := rfl

@[simp, grind =] theorem stateMu_mem (s : ActiveState n_w n_c A) {j : Fin n_g} (hj : j ∈ A) :
    stateMu s j = s.ofLp (Sum.inr (Sum.inr ⟨j, hj⟩)) := dite_eq_left hj

@[simp, grind =] theorem stateMu_notMem (s : ActiveState n_w n_c A) {j : Fin n_g} (hj : j ∉ A) :
    stateMu s j = 0 := dite_eq_right fun h ↦ absurd h hj

/-- Zero-extended full primal-dual embedding `ActiveState n_w n_c A → PrimalDual n_w n_c n_g`. -/
def toPrimalDual (s : ActiveState n_w n_c A) : PrimalDual n_w n_c n_g :=
  (stateW s, stateLam s, stateMu s)

theorem toPrimalDual_def (s : ActiveState n_w n_c A) :
    toPrimalDual s = (stateW s, stateLam s, stateMu s) := rfl

@[simp, grind =] theorem toPrimalDual_fst (s : ActiveState n_w n_c A) :
    (toPrimalDual s).1 = stateW s := rfl

@[simp, grind =] theorem toPrimalDual_snd_fst (s : ActiveState n_w n_c A) :
    (toPrimalDual s).2.1 = stateLam s := rfl

@[simp, grind =] theorem toPrimalDual_snd_snd (s : ActiveState n_w n_c A) :
    (toPrimalDual s).2.2 = stateMu s := rfl

/-- Packing `(w, λ, μ)` into `ActiveState n_w n_c A` by restricting `μ` to `A`. -/
def ofPrimalDual (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) : ActiveState n_w n_c A :=
  WithLp.toLp 2 (Sum.elim w.ofLp (Sum.elim lam fun j : {j : Fin n_g // j ∈ A} ↦ mu j.1))

theorem ofPrimalDual_def (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) :
    ofPrimalDual A w lam mu =
      WithLp.toLp 2 (Sum.elim w.ofLp (Sum.elim lam fun j : {j : Fin n_g // j ∈ A} ↦ mu j.1)) :=
  rfl

@[simp, grind =] theorem stateW_ofPrimalDual (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) : stateW (ofPrimalDual A w lam mu) = w := by ext r; rfl

@[simp, grind =] theorem stateLam_ofPrimalDual (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) :
    stateLam (ofPrimalDual A w lam mu) = lam := rfl

@[simp, grind =] theorem stateMuA_ofPrimalDual (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) :
    stateMuA (ofPrimalDual A w lam mu) = fun j : {j : Fin n_g // j ∈ A} ↦ mu j.1 := rfl

@[grind =] theorem stateMu_ofPrimalDual_mem (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) {j : Fin n_g} (hj : j ∈ A) :
    stateMu (ofPrimalDual A w lam mu) j = mu j := by rw [stateMu_mem _ hj]; rfl

@[grind =] theorem stateMu_ofPrimalDual_notMem (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) {j : Fin n_g}
    (hj : j ∉ A) : stateMu (ofPrimalDual A w lam mu) j = 0 := stateMu_notMem _ hj

@[simp, grind =] theorem stateW_zero : stateW (0 : ActiveState n_w n_c A) = 0 := by ext r; rfl

@[simp, grind =] theorem stateW_add (s₁ s₂ : ActiveState n_w n_c A) :
    stateW (s₁ + s₂) = stateW s₁ + stateW s₂ := by ext r; rfl

@[simp, grind =] theorem stateW_sub (s₁ s₂ : ActiveState n_w n_c A) :
    stateW (s₁ - s₂) = stateW s₁ - stateW s₂ := by ext r; rfl

@[simp, grind =] theorem stateW_neg (s : ActiveState n_w n_c A) :
    stateW (-s) = -stateW s := by ext r; rfl

@[simp, grind =] theorem stateW_smul (c : ℝ) (s : ActiveState n_w n_c A) :
    stateW (c • s) = c • stateW s := by ext r; rfl

@[simp, grind =] theorem stateLam_zero : stateLam (0 : ActiveState n_w n_c A) = 0 := rfl

@[simp, grind =] theorem stateLam_add (s₁ s₂ : ActiveState n_w n_c A) :
    stateLam (s₁ + s₂) = stateLam s₁ + stateLam s₂ := rfl

@[simp, grind =] theorem stateLam_sub (s₁ s₂ : ActiveState n_w n_c A) :
    stateLam (s₁ - s₂) = stateLam s₁ - stateLam s₂ := rfl

@[simp, grind =] theorem stateLam_neg (s : ActiveState n_w n_c A) :
    stateLam (-s) = -stateLam s := rfl

@[simp, grind =] theorem stateLam_smul (c : ℝ) (s : ActiveState n_w n_c A) :
    stateLam (c • s) = c • stateLam s := rfl

@[simp, grind =] theorem stateMuA_zero : stateMuA (0 : ActiveState n_w n_c A) = 0 := rfl

@[simp, grind =] theorem stateMuA_add (s₁ s₂ : ActiveState n_w n_c A) :
    stateMuA (s₁ + s₂) = stateMuA s₁ + stateMuA s₂ := rfl

@[simp, grind =] theorem stateMuA_sub (s₁ s₂ : ActiveState n_w n_c A) :
    stateMuA (s₁ - s₂) = stateMuA s₁ - stateMuA s₂ := rfl

@[simp, grind =] theorem stateMuA_neg (s : ActiveState n_w n_c A) :
    stateMuA (-s) = -stateMuA s := rfl

@[simp, grind =] theorem stateMuA_smul (c : ℝ) (s : ActiveState n_w n_c A) :
    stateMuA (c • s) = c • stateMuA s := rfl

@[simp, grind =] theorem stateMu_zero : stateMu (0 : ActiveState n_w n_c A) = 0 := by
  ext j; by_cases hj : j ∈ A <;> simp [hj]

@[simp, grind =] theorem stateMu_add (s₁ s₂ : ActiveState n_w n_c A) :
    stateMu (s₁ + s₂) = stateMu s₁ + stateMu s₂ := by
  ext j; by_cases hj : j ∈ A <;> simp [hj]

@[simp, grind =] theorem stateMu_sub (s₁ s₂ : ActiveState n_w n_c A) :
    stateMu (s₁ - s₂) = stateMu s₁ - stateMu s₂ := by
  ext j; by_cases hj : j ∈ A <;> simp [hj]

@[simp, grind =] theorem stateMu_neg (s : ActiveState n_w n_c A) :
    stateMu (-s) = -stateMu s := by
  ext j; by_cases hj : j ∈ A <;> simp [hj]

@[simp, grind =] theorem stateMu_smul (c : ℝ) (s : ActiveState n_w n_c A) :
    stateMu (c • s) = c • stateMu s := by
  ext j; by_cases hj : j ∈ A <;> simp [hj]

@[simp, grind =]
theorem ofPrimalDual_zero (A : Finset (Fin n_g)) :
    ofPrimalDual A (0 : EuclideanSpace ℝ (Fin n_w)) (0 : Fin n_c → ℝ) (0 : Fin n_g → ℝ) = 0 := by
  ext k; rcases k with r | (i | j) <;> rfl

@[simp, grind =]
theorem ofPrimalDual_add (A : Finset (Fin n_g)) (w₁ w₂ : EuclideanSpace ℝ (Fin n_w))
    (lam₁ lam₂ : Fin n_c → ℝ) (mu₁ mu₂ : Fin n_g → ℝ) :
    ofPrimalDual A (w₁ + w₂) (lam₁ + lam₂) (mu₁ + mu₂) =
      ofPrimalDual A w₁ lam₁ mu₁ + ofPrimalDual A w₂ lam₂ mu₂ := by
  ext k; rcases k with r | (i | j) <;> rfl

@[simp, grind =]
theorem ofPrimalDual_sub (A : Finset (Fin n_g)) (w₁ w₂ : EuclideanSpace ℝ (Fin n_w))
    (lam₁ lam₂ : Fin n_c → ℝ) (mu₁ mu₂ : Fin n_g → ℝ) :
    ofPrimalDual A (w₁ - w₂) (lam₁ - lam₂) (mu₁ - mu₂) =
      ofPrimalDual A w₁ lam₁ mu₁ - ofPrimalDual A w₂ lam₂ mu₂ := by
  ext k; rcases k with r | (i | j) <;> rfl

@[simp, grind =]
theorem toPrimalDual_ofPrimalDual (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) (hzero : ∀ j ∉ A, mu j = 0) :
    toPrimalDual (ofPrimalDual A w lam mu) = (w, lam, mu) := by
  ext j
  · rfl
  · rfl
  · by_cases hj : j ∈ A
    · exact stateMu_ofPrimalDual_mem A w lam mu hj
    · change stateMu (ofPrimalDual A w lam mu) j = mu j
      rw [stateMu_notMem _ hj, hzero j hj]

@[simp, grind =]
theorem ofPrimalDual_toPrimalDual (s : ActiveState n_w n_c A) :
    ofPrimalDual A (stateW s) (stateLam s) (stateMu s) = s := by
  ext k
  rcases k with r | (i | j)
  · rfl
  · rfl
  · change stateMu s j.1 = s.ofLp (Sum.inr (Sum.inr j))
    exact stateMu_mem s j.2

/-- `toPrimalDual` is `1`-Lipschitz (`‖toPrimalDual s₁ - toPrimalDual s₂‖ ≤ ‖s₁ - s₂‖`). -/
theorem norm_toPrimalDual_sub_le (s₁ s₂ : ActiveState n_w n_c A) :
    ‖toPrimalDual s₁ - toPrimalDual s₂‖ ≤ ‖s₁ - s₂‖ := by
  have hw : ‖stateW s₁ - stateW s₂‖ ≤ ‖s₁ - s₂‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, stateW_apply]
    have hinj : Function.Injective (Sum.inl : Fin n_w → ActiveIndex n_w n_c A) :=
      Sum.inl_injective
    calc ∑ r : Fin n_w, (s₁.ofLp (Sum.inl r) - s₂.ofLp (Sum.inl r)) ^ 2
        = ∑ k ∈ Finset.univ.image (Sum.inl : Fin n_w → ActiveIndex n_w n_c A),
            (s₁.ofLp k - s₂.ofLp k) ^ 2 := by
          rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
      _ ≤ ∑ k : ActiveIndex n_w n_c A, (s₁.ofLp k - s₂.ofLp k) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hlam : ‖stateLam s₁ - stateLam s₂‖ ≤ ‖s₁ - s₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s₁ - s₂) (Sum.inr (Sum.inl i))
  have hmu : ‖stateMu s₁ - stateMu s₂‖ ≤ ‖s₁ - s₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
    by_cases hj : j ∈ A
    · simpa [hj, Real.norm_eq_abs] using
        PiLp.norm_apply_le (s₁ - s₂) (Sum.inr (Sum.inr ⟨j, hj⟩))
    · simp [hj]
  change max ‖stateW s₁ - stateW s₂‖ (max ‖stateLam s₁ - stateLam s₂‖ ‖stateMu s₁ - stateMu s₂‖) ≤
    ‖s₁ - s₂‖
  exact max_le hw (max_le hlam hmu)

/-- Extensionality for `ActiveState n_w n_c A` via `stateW`, `stateLam`, and `stateMuA`. -/
theorem activeState_ext {s₁ s₂ : ActiveState n_w n_c A}
    (hw : stateW s₁ = stateW s₂) (hlam : stateLam s₁ = stateLam s₂)
    (hmu : stateMuA s₁ = stateMuA s₂) : s₁ = s₂ := by
  ext k
  rcases k with r | (i | j)
  · exact congr_arg (fun v : EuclideanSpace ℝ (Fin n_w) ↦ v.ofLp r) hw
  · exact congr_fun hlam i
  · exact congr_fun hmu j

@[simp, grind =]
theorem ofPrimalDual_apply_w (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) (r : Fin n_w) :
    (ofPrimalDual A w lam mu).ofLp (Sum.inl r) = w.ofLp r := rfl

@[simp, grind =]
theorem ofPrimalDual_apply_eq (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) (i : Fin n_c) :
    (ofPrimalDual A w lam mu).ofLp (Sum.inr (Sum.inl i)) = lam i := rfl

@[simp, grind =]
theorem ofPrimalDual_apply_ineq (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) (j : {j : Fin n_g // j ∈ A}) :
    (ofPrimalDual A w lam mu).ofLp (Sum.inr (Sum.inr j)) = mu j.1 := rfl

@[simp, grind =]
theorem ofPrimalDual_neg (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) :
    ofPrimalDual A (-w) (-lam) (-mu) = -ofPrimalDual A w lam mu :=
  PiLp.ext fun k ↦ by rcases k with r | (i | j) <;> rfl

@[simp, grind =]
theorem ofPrimalDual_smul (A : Finset (Fin n_g)) (c : ℝ) (w : EuclideanSpace ℝ (Fin n_w))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) :
    ofPrimalDual A (c • w) (c • lam) (c • mu) = c • ofPrimalDual A w lam mu :=
  PiLp.ext fun k ↦ by rcases k with r | (i | j) <;> rfl

/-- Decomposition of `s : ActiveState n_w n_c A` into primal part `[w; 0; 0]` plus dual part
`[0; λ; μ]`. -/
theorem activeState_eq_ofPrimalDual_add (s : ActiveState n_w n_c A) :
    s = ofPrimalDual A (stateW s) 0 0 + ofPrimalDual A 0 (stateLam s) (stateMu s) := by
  refine PiLp.ext fun k ↦ ?_
  rcases k with r | (i | j)
  · simp
  · simp
  · simp

end ActiveStateAccessors

/-! ### 2. Compact Active KKT Map, Sensitivity Matrices, Predictor, and Corrector -/

section CompactKKTAndSensitivities

/-- Coordinate directional derivative `∂f/∂w_r (w)` on `EuclideanSpace ℝ (Fin n_w)`. -/
noncomputable def coordDerivW {n_w : ℕ} (f : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (r : Fin n_w) : ℝ :=
  fderiv ℝ f w (EuclideanSpace.single r 1)

theorem coordDerivW_def {n_w : ℕ} (f : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (r : Fin n_w) :
    coordDerivW f w r = fderiv ℝ f w (EuclideanSpace.single r 1) := rfl

/-- Coordinate directional derivative `coordDerivW f w r` equals `(∇ f w).ofLp r`. -/
theorem coordDerivW_eq_gradient_apply {n_w : ℕ} (f : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (r : Fin n_w) :
    coordDerivW f w r = (∇ f w).ofLp r := by
  rw [coordDerivW_def]
  have hdual : fderiv ℝ f w (EuclideanSpace.single r (1 : ℝ)) =
      ⟪∇ f w, EuclideanSpace.single r (1 : ℝ)⟫_ℝ := by
    change fderiv ℝ f w (EuclideanSpace.single r 1) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_w)) (∇ f w)
        (EuclideanSpace.single r 1)
    simp [gradient]
  rw [hdual, EuclideanSpace.inner_single_right, one_mul]
  rfl

/-- Second coordinate derivative `∂²f/(∂w_s ∂w_r) (w)` on `EuclideanSpace ℝ (Fin n_w)`. -/
noncomputable def coordSecondDerivW {n_w : ℕ} (f : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (r s : Fin n_w) : ℝ :=
  fderiv ℝ (fun y ↦ coordDerivW f y r) w (EuclideanSpace.single s 1)

theorem coordSecondDerivW_def {n_w : ℕ} (f : EuclideanSpace ℝ (Fin n_w) → ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (r s : Fin n_w) :
    coordSecondDerivW f w r s =
      fderiv ℝ (fun y ↦ coordDerivW f y r) w (EuclideanSpace.single s 1) := rfl

/-- Coordinate directional derivative `∂f/∂p_q (p)` on `EuclideanSpace ℝ (Fin n_p)`. -/
noncomputable def coordDerivP {n_p : ℕ} (f : EuclideanSpace ℝ (Fin n_p) → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (q : Fin n_p) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single q 1)

theorem coordDerivP_def {n_p : ℕ} (f : EuclideanSpace ℝ (Fin n_p) → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (q : Fin n_p) :
    coordDerivP f p q = fderiv ℝ f p (EuclideanSpace.single q 1) := rfl

/-- Coordinate directional derivative `coordDerivP f p q` equals `(∇ f p).ofLp q`. -/
theorem coordDerivP_eq_gradient_apply {n_p : ℕ} (f : EuclideanSpace ℝ (Fin n_p) → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (q : Fin n_p) :
    coordDerivP f p q = (∇ f p).ofLp q := by
  rw [coordDerivP_def]
  have hdual : fderiv ℝ f p (EuclideanSpace.single q (1 : ℝ)) =
      ⟪∇ f p, EuclideanSpace.single q (1 : ℝ)⟫_ℝ := by
    change fderiv ℝ f p (EuclideanSpace.single q 1) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_p)) (∇ f p)
        (EuclideanSpace.single q 1)
    simp [gradient]
  rw [hdual, EuclideanSpace.inner_single_right, one_mul]
  rfl

variable {n_w n_p n_c n_g : ℕ}

/-- Coordinate of `ParametricNLP.lagrangianGrad P w lam mu p` equals `coordDerivW` of
`P.lagrangian`. -/
@[grind =]
theorem lagrangianGrad_ofLp_eq_coordDerivW (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) :
    (ParametricNLP.lagrangianGrad P w lam mu p).ofLp r =
      coordDerivW (fun x ↦ P.lagrangian x p lam mu) w r := by
  rw [coordDerivW_eq_gradient_apply, ParametricNLP.lagrangianGrad_def]

/-- Coordinate of `∇_w L(w, p, λ, μ)` equals `coordDerivW` of `P.lagrangian`. -/
theorem gradient_lagrangian_ofLp_eq_coordDerivW (P : ParametricNLP n_w n_p n_c n_g)
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p))
    (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ) (r : Fin n_w) :
    (∇ (fun x ↦ P.lagrangian x p lam mu) w).ofLp r =
      coordDerivW (fun x ↦ P.lagrangian x p lam mu) w r :=
  (coordDerivW_eq_gradient_apply (fun x ↦ P.lagrangian x p lam mu) w r).symm

/-- Compact active KKT residual map `φ_A(s, p) = [∇_w L(w, p, λ, μ), c(w, p), g_A(w, p)]ᵀ`
(`Eq:KKTcompact`). -/
noncomputable def compactKKTMap (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (s : ActiveState n_w n_c A)
    (p : EuclideanSpace ℝ (Fin n_p)) : ActiveState n_w n_c A :=
  WithLp.toLp 2
    (Sum.elim
      (fun r : Fin n_w ↦
        (∇ (fun x ↦ P.lagrangian x p (stateLam s) (stateMu s)) (stateW s)).ofLp r)
      (Sum.elim
        (fun i : Fin n_c ↦ P.eqCon i (stateW s) p)
        (fun j : {j : Fin n_g // j ∈ A} ↦ P.ineqCon j.1 (stateW s) p)))

theorem compactKKTMap_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g)) :
    compactKKTMap P A = fun s p ↦ WithLp.toLp 2
      (Sum.elim
        (fun r : Fin n_w ↦
          (∇ (fun x ↦ P.lagrangian x p (stateLam s) (stateMu s)) (stateW s)).ofLp r)
        (Sum.elim
          (fun i : Fin n_c ↦ P.eqCon i (stateW s) p)
          (fun j : {j : Fin n_g // j ∈ A} ↦ P.ineqCon j.1 (stateW s) p))) := rfl

@[simp, grind =]
theorem compactKKTMap_apply_w (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) :
    (compactKKTMap P A s p).ofLp (Sum.inl r) =
      (∇ (fun x ↦ P.lagrangian x p (stateLam s) (stateMu s)) (stateW s)).ofLp r := rfl

@[simp, grind =]
theorem compactKKTMap_apply_eq (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p)) (i : Fin n_c) :
    (compactKKTMap P A s p).ofLp (Sum.inr (Sum.inl i)) = P.eqCon i (stateW s) p := rfl

@[simp, grind =]
theorem compactKKTMap_apply_ineq (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (j : {j : Fin n_g // j ∈ A}) :
    (compactKKTMap P A s p).ofLp (Sum.inr (Sum.inr j)) = P.ineqCon j.1 (stateW s) p := rfl

/-- Componentwise vanishing characterization of `compactKKTMap P A s p = 0`. -/
theorem compactKKTMap_eq_zero_iff (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p)) :
    compactKKTMap P A s p = 0 ↔
      ∇ (fun x ↦ P.lagrangian x p (stateLam s) (stateMu s)) (stateW s) = 0 ∧
        (∀ i, P.eqCon i (stateW s) p = 0) ∧
        (∀ j ∈ A, P.ineqCon j (stateW s) p = 0) := by
  rw [PiLp.ext_iff]
  simp only [PiLp.zero_apply]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
    · ext r; exact h (Sum.inl r)
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr ⟨j, hj⟩))
  · rintro ⟨hgrad, heq, hineq⟩ k
    rcases k with r | (i | ⟨j, hj⟩)
    · simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n_w) ↦ v.ofLp r) hgrad
    · exact heq i
    · exact hineq j hj

/-- When all inequalities are active (`A = Finset.univ`) with unit multipliers (`μ = 1`),
`toPrimalDual (compactKKTMap P Finset.univ s p)` equals the full KKT residual map
`Optimization.ParametricNLP.kktResidualMap P (toPrimalDual s) p`. -/
theorem compactKKTMap_eq_kktResidualMap_of_inactive_zero (P : ParametricNLP n_w n_p n_c n_g)
    (s : ActiveState n_w n_c (Finset.univ : Finset (Fin n_g)))
    (p : EuclideanSpace ℝ (Fin n_p)) (hMu : ∀ j : Fin n_g, stateMu s j = 1) :
    toPrimalDual (compactKKTMap P Finset.univ s p) =
      Optimization.ParametricNLP.kktResidualMap P (toPrimalDual s) p := by
  ext j
  · rfl
  · rfl
  · change stateMu (compactKKTMap P Finset.univ s p) j =
      stateMu s j * P.ineqCon j (stateW s) p
    rw [stateMu_mem _ (Finset.mem_univ j), hMu j, one_mul]
    rfl

/-- Zero-residual equivalence between `compactKKTMap P A s p = 0` and
`Optimization.ParametricNLP.kktResidualMap P (toPrimalDual s) p = 0` when active inequality
multipliers on `A` are nonzero (inactive multipliers vanish identically under `toPrimalDual`). -/
theorem compactKKTMap_eq_zero_iff_kktResidualMap_eq_zero (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (s : ActiveState n_w n_c A)
    (p : EuclideanSpace ℝ (Fin n_p)) (hMu : ∀ j ∈ A, stateMu s j ≠ 0) :
    compactKKTMap P A s p = 0 ↔
      Optimization.ParametricNLP.kktResidualMap P (toPrimalDual s) p = 0 := by
  rw [compactKKTMap_eq_zero_iff, Optimization.ParametricNLP.kktResidualMap_eq_zero_iff,
    ← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_w))).symm.map_eq_zero_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩)
  · by_cases hj : j ∈ A
    · simp [h j hj]
    · simp [stateMu_notMem s hj]
  · exact (mul_eq_zero.mp (h j)).resolve_left (hMu j hj)

/-- Symmetric KKT Jacobian matrix `M = ∂φ_A/∂s = [[∇²_{ww} L, ∇_w c, ∇_w g_A], [∇_w cᵀ, 0, 0],
[∇_w g_Aᵀ, 0, 0]]`. -/
noncomputable def kktMatrix (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    Matrix (ActiveIndex n_w n_c A) (ActiveIndex n_w n_c A) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl r, Sum.inl s => coordSecondDerivW (fun y ↦ P.lagrangian y p lam mu) w r s
    | Sum.inl r, Sum.inr (Sum.inl i) => coordDerivW (fun y ↦ P.eqCon i y p) w r
    | Sum.inl r, Sum.inr (Sum.inr j) => coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r
    | Sum.inr (Sum.inl i), Sum.inl s => coordDerivW (fun y ↦ P.eqCon i y p) w s
    | Sum.inr (Sum.inr j), Sum.inl s => coordDerivW (fun y ↦ P.ineqCon j.1 y p) w s
    | Sum.inr _, Sum.inr _ => 0

theorem kktMatrix_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    kktMatrix P A w lam mu p = Matrix.of fun row col ↦
      match row, col with
      | Sum.inl r, Sum.inl s => coordSecondDerivW (fun y ↦ P.lagrangian y p lam mu) w r s
      | Sum.inl r, Sum.inr (Sum.inl i) => coordDerivW (fun y ↦ P.eqCon i y p) w r
      | Sum.inl r, Sum.inr (Sum.inr j) => coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r
      | Sum.inr (Sum.inl i), Sum.inl s => coordDerivW (fun y ↦ P.eqCon i y p) w s
      | Sum.inr (Sum.inr j), Sum.inl s => coordDerivW (fun y ↦ P.ineqCon j.1 y p) w s
      | Sum.inr _, Sum.inr _ => 0 := rfl

@[simp, grind =]
theorem kktMatrix_ww (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (r s : Fin n_w) :
    kktMatrix P A w lam mu p (Sum.inl r) (Sum.inl s) =
      coordSecondDerivW (fun y ↦ P.lagrangian y p lam mu) w r s := rfl

@[simp, grind =]
theorem kktMatrix_w_eq (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) (i : Fin n_c) :
    kktMatrix P A w lam mu p (Sum.inl r) (Sum.inr (Sum.inl i)) =
      coordDerivW (fun y ↦ P.eqCon i y p) w r := rfl

@[simp, grind =]
theorem kktMatrix_w_ineq (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) (j : {j : Fin n_g // j ∈ A}) :
    kktMatrix P A w lam mu p (Sum.inl r) (Sum.inr (Sum.inr j)) =
      coordDerivW (fun y ↦ P.ineqCon j.1 y p) w r := rfl

@[simp, grind =]
theorem kktMatrix_eq_w (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (i : Fin n_c) (s : Fin n_w) :
    kktMatrix P A w lam mu p (Sum.inr (Sum.inl i)) (Sum.inl s) =
      coordDerivW (fun y ↦ P.eqCon i y p) w s := rfl

@[simp, grind =]
theorem kktMatrix_ineq_w (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (j : {j : Fin n_g // j ∈ A}) (s : Fin n_w) :
    kktMatrix P A w lam mu p (Sum.inr (Sum.inr j)) (Sum.inl s) =
      coordDerivW (fun y ↦ P.ineqCon j.1 y p) w s := rfl

@[simp, grind =]
theorem kktMatrix_dual_dual (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p))
    (k₁ k₂ : Fin n_c ⊕ {j : Fin n_g // j ∈ A}) :
    kktMatrix P A w lam mu p (Sum.inr k₁) (Sum.inr k₂) = 0 := by
  rcases k₁ with i₁ | j₁ <;> rcases k₂ with i₂ | j₂ <;> rfl

/-- Parameter sensitivity Jacobian matrix `N = ∂φ_A/∂p = [∇²_{wp} L; ∇_p cᵀ; ∇_p g_Aᵀ]`. -/
noncomputable def paramSensitivityMatrix (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) :
    Matrix (ActiveIndex n_w n_c A) (Fin n_p) ℝ :=
  Matrix.of fun row q ↦
    match row with
    | Sum.inl r => coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.lagrangian x y lam mu) w r) p q
    | Sum.inr (Sum.inl i) => coordDerivP (fun y ↦ P.eqCon i w y) p q
    | Sum.inr (Sum.inr j) => coordDerivP (fun y ↦ P.ineqCon j.1 w y) p q

theorem paramSensitivityMatrix_def (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) :
    paramSensitivityMatrix P A w lam mu p = Matrix.of fun row q ↦
      match row with
      | Sum.inl r => coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.lagrangian x y lam mu) w r) p q
      | Sum.inr (Sum.inl i) => coordDerivP (fun y ↦ P.eqCon i w y) p q
      | Sum.inr (Sum.inr j) => coordDerivP (fun y ↦ P.ineqCon j.1 w y) p q := rfl

@[simp, grind =]
theorem paramSensitivityMatrix_w (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) (q : Fin n_p) :
    paramSensitivityMatrix P A w lam mu p (Sum.inl r) q =
      coordDerivP (fun y ↦ coordDerivW (fun x ↦ P.lagrangian x y lam mu) w r) p q := rfl

@[simp, grind =]
theorem paramSensitivityMatrix_eq (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) (i : Fin n_c) (q : Fin n_p) :
    paramSensitivityMatrix P A w lam mu p (Sum.inr (Sum.inl i)) q =
      coordDerivP (fun y ↦ P.eqCon i w y) p q := rfl

@[simp, grind =]
theorem paramSensitivityMatrix_ineq (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p))
    (j : {j : Fin n_g // j ∈ A}) (q : Fin n_p) :
    paramSensitivityMatrix P A w lam mu p (Sum.inr (Sum.inr j)) q =
      coordDerivP (fun y ↦ P.ineqCon j.1 w y) p q := rfl

/-- First-order sensitivity matrix `H = -[∂φ_A/∂s]⁻¹ (∂φ_A/∂p)`. -/
noncomputable def sensitivityMatrix (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p : EuclideanSpace ℝ (Fin n_p)) :
    Matrix (ActiveIndex n_w n_c A) (Fin n_p) ℝ :=
  -((kktMatrix P A w lam mu p)⁻¹ * paramSensitivityMatrix P A w lam mu p)

theorem sensitivityMatrix_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    sensitivityMatrix P A w lam mu p =
      -((kktMatrix P A w lam mu p)⁻¹ * paramSensitivityMatrix P A w lam mu p) := rfl

/-- First-order sensitivity linear predictor `ŝ_A(p + Δp) = s_A^*(p) + H Δp`
(`Eq:SensitivityUpdate1`). -/
noncomputable def linearPredictor (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p Δp : EuclideanSpace ℝ (Fin n_p)) : ActiveState n_w n_c A :=
  ofPrimalDual A w lam mu + (sensitivityMatrix P A w lam mu p).toEuclideanLin Δp

theorem linearPredictor_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p Δp : EuclideanSpace ℝ (Fin n_p)) :
    linearPredictor P A w lam mu p Δp =
      ofPrimalDual A w lam mu + (sensitivityMatrix P A w lam mu p).toEuclideanLin Δp := rfl

@[simp, grind =]
theorem linearPredictor_zero (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p : EuclideanSpace ℝ (Fin n_p)) :
    linearPredictor P A w lam mu p 0 = ofPrimalDual A w lam mu := by
  simp [linearPredictor_def]

/-- Increment formula `linearPredictor P A w lam mu p Δp - ofPrimalDual A w lam mu = H Δp`. -/
@[simp, grind =]
theorem linearPredictor_sub_ofPrimalDual (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ)
    (mu : Fin n_g → ℝ) (p Δp : EuclideanSpace ℝ (Fin n_p)) :
    linearPredictor P A w lam mu p Δp - ofPrimalDual A w lam mu =
      (sensitivityMatrix P A w lam mu p).toEuclideanLin Δp := by
  rw [linearPredictor_def, add_sub_cancel_left]

/-- Right-hand side vector `Q(w, p) = [∇_w J(w, p); c(w, p); g_A(w, p)]` in the SQP/Newton
corrector update (`Eq:NewtonCorrector`, `key`). -/
noncomputable def correctorResidual (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (p : EuclideanSpace ℝ (Fin n_p)) : ActiveState n_w n_c A :=
  WithLp.toLp 2
    (Sum.elim
      (fun r : Fin n_w ↦ (∇ (fun x ↦ P.obj x p) w).ofLp r)
      (Sum.elim
        (fun i : Fin n_c ↦ P.eqCon i w p)
        (fun j : {j : Fin n_g // j ∈ A} ↦ P.ineqCon j.1 w p)))

theorem correctorResidual_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) :
    correctorResidual P A w p = WithLp.toLp 2
      (Sum.elim
        (fun r : Fin n_w ↦ (∇ (fun x ↦ P.obj x p) w).ofLp r)
        (Sum.elim
          (fun i : Fin n_c ↦ P.eqCon i w p)
          (fun j : {j : Fin n_g // j ∈ A} ↦ P.ineqCon j.1 w p))) := rfl

@[simp, grind =]
theorem correctorResidual_apply_w (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) (r : Fin n_w) :
    (correctorResidual P A w p).ofLp (Sum.inl r) = (∇ (fun x ↦ P.obj x p) w).ofLp r := rfl

@[simp, grind =]
theorem correctorResidual_apply_eq (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (p : EuclideanSpace ℝ (Fin n_p)) (i : Fin n_c) :
    (correctorResidual P A w p).ofLp (Sum.inr (Sum.inl i)) = P.eqCon i w p := rfl

@[simp, grind =]
theorem correctorResidual_apply_ineq (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (w : EuclideanSpace ℝ (Fin n_w))
    (p : EuclideanSpace ℝ (Fin n_p)) (j : {j : Fin n_g // j ∈ A}) :
    (correctorResidual P A w p).ofLp (Sum.inr (Sum.inr j)) = P.ineqCon j.1 w p := rfl

/-- SQP/Newton corrector update `s^+ = [w; 0; 0] - M(s, p)⁻¹ Q(w, p)` (`Eq:NewtonCorrector`,
`key`). -/
noncomputable def newtonCorrectorStep (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (s : ActiveState n_w n_c A)
    (p : EuclideanSpace ℝ (Fin n_p)) : ActiveState n_w n_c A :=
  ofPrimalDual A (stateW s) 0 0 -
    (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p)⁻¹.toEuclideanLin
      (correctorResidual P A (stateW s) p)

theorem newtonCorrectorStep_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p)) :
    newtonCorrectorStep P A s p =
      ofPrimalDual A (stateW s) 0 0 -
        (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p)⁻¹.toEuclideanLin
          (correctorResidual P A (stateW s) p) := rfl

end CompactKKTAndSensitivities

/-! ### 3. Parametric Policy, Sample Region Cover, and Local KKT Sublevel Sets -/

/-- Parameterized policy function approximator `π(p; θ)` together with the injective coordinate
embedding extracting the control action `u ∈ ℝ^{n_u}` from the primal NLP vector `w ∈ ℝ^{n_w}`. -/
@[ext]
structure ParametricPolicy (n_w n_p n_u n_theta : ℕ) where
  /-- Policy map `(p, θ) ↦ π(p; θ)`. -/
  eval : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin n_theta) →
    EuclideanSpace ℝ (Fin n_u)
  /-- Coordinate slice embedding `u` inside `w`. -/
  actionSlice : Fin n_u → Fin n_w
  /-- Injectivity of the coordinate slice `u ⊂ w`. -/
  injective_actionSlice : Function.Injective actionSlice

namespace ParametricPolicy

section Basic
variable {n_w n_p n_u n_theta : ℕ}

/-- Extract the control vector `u ∈ ℝ^{n_u}` from the primal decision vector `w ∈ ℝ^{n_w}`. -/
def extractAction (π : ParametricPolicy n_w n_p n_u n_theta)
    (w : EuclideanSpace ℝ (Fin n_w)) : EuclideanSpace ℝ (Fin n_u) :=
  WithLp.toLp 2 fun k ↦ w.ofLp (π.actionSlice k)

theorem extractAction_def (π : ParametricPolicy n_w n_p n_u n_theta)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    π.extractAction w = WithLp.toLp 2 fun k ↦ w.ofLp (π.actionSlice k) := rfl

@[simp, grind =]
theorem extractAction_apply (π : ParametricPolicy n_w n_p n_u n_theta)
    (w : EuclideanSpace ℝ (Fin n_w)) (k : Fin n_u) :
    (π.extractAction w).ofLp k = w.ofLp (π.actionSlice k) := rfl

/-- Action extraction is nonexpansive: `‖π.extractAction w₁ - π.extractAction w₂‖ ≤ ‖w₁ - w₂‖`. -/
theorem norm_extractAction_sub_le (π : ParametricPolicy n_w n_p n_u n_theta)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n_w)) :
    ‖π.extractAction w₁ - π.extractAction w₂‖ ≤ ‖w₁ - w₂‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, extractAction_apply]
  calc ∑ k : Fin n_u, (w₁.ofLp (π.actionSlice k) - w₂.ofLp (π.actionSlice k)) ^ 2
      = ∑ r ∈ Finset.univ.image π.actionSlice, (w₁.ofLp r - w₂.ofLp r) ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h ↦ π.injective_actionSlice h)]
    _ ≤ ∑ r : Fin n_w, (w₁.ofLp r - w₂.ofLp r) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Extract the control vector `u` directly from a reduced active primal-dual vector `s`. -/
def extractActiveAction {n_c n_g : ℕ} {A : Finset (Fin n_g)}
    (π : ParametricPolicy n_w n_p n_u n_theta) (s : ActiveState n_w n_c A) :
    EuclideanSpace ℝ (Fin n_u) :=
  π.extractAction (stateW s)

theorem extractActiveAction_def {n_c n_g : ℕ} {A : Finset (Fin n_g)}
    (π : ParametricPolicy n_w n_p n_u n_theta) (s : ActiveState n_w n_c A) :
    π.extractActiveAction s = π.extractAction (stateW s) := rfl

/-- Action extraction from `ActiveState` is nonexpansive:
`‖π.extractActiveAction s₁ - π.extractActiveAction s₂‖ ≤ ‖s₁ - s₂‖`. -/
theorem norm_extractActiveAction_sub_le {n_c n_g : ℕ} {A : Finset (Fin n_g)}
    (π : ParametricPolicy n_w n_p n_u n_theta) (s₁ s₂ : ActiveState n_w n_c A) :
    ‖π.extractActiveAction s₁ - π.extractActiveAction s₂‖ ≤ ‖s₁ - s₂‖ := by
  rw [extractActiveAction_def, extractActiveAction_def]
  exact (π.norm_extractAction_sub_le (stateW s₁) (stateW s₂)).trans
    ((le_max_left _ _).trans (norm_toPrimalDual_sub_le s₁ s₂))

/-- Empirical least-squares training loss `∑_{k=1}^{K} ‖π(p_k; θ) - u_hat(p_k)‖²` (`Eq:LSE`). -/
noncomputable def empiricalLSE (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ}
    (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (targets : Fin K → EuclideanSpace ℝ (Fin n_u))
    (θ : EuclideanSpace ℝ (Fin n_theta)) : ℝ :=
  ∑ k : Fin K, ‖π.eval (samples k) θ - targets k‖ ^ 2

theorem empiricalLSE_def (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ}
    (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (targets : Fin K → EuclideanSpace ℝ (Fin n_u))
    (θ : EuclideanSpace ℝ (Fin n_theta)) :
    π.empiricalLSE samples targets θ =
      ∑ k : Fin K, ‖π.eval (samples k) θ - targets k‖ ^ 2 := rfl

/-- Nonnegativity of `empiricalLSE`. -/
theorem empiricalLSE_nonneg (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ}
    (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (targets : Fin K → EuclideanSpace ℝ (Fin n_u))
    (θ : EuclideanSpace ℝ (Fin n_theta)) :
    0 ≤ π.empiricalLSE samples targets θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact interpolation characterization `empiricalLSE = 0 ↔ ∀ k, π(p_k; θ) = target_k`. -/
theorem empiricalLSE_eq_zero_iff (π : ParametricPolicy n_w n_p n_u n_theta) {K : ℕ}
    (samples : Fin K → EuclideanSpace ℝ (Fin n_p))
    (targets : Fin K → EuclideanSpace ℝ (Fin n_u))
    (θ : EuclideanSpace ℝ (Fin n_theta)) :
    π.empiricalLSE samples targets θ = 0 ↔
      ∀ k : Fin K, π.eval (samples k) θ = targets k := by
  rw [empiricalLSE_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end Basic
end ParametricPolicy

/-- Cover of the feasible parameter space `P` by `N_s` neighborhoods `p_i + ΔP_i` around exact
base samples `{p_i}_{i=1}^{N_s}` (`asm:inexactManifold`). -/
@[ext]
structure SampleRegionCover (n_p N_s : ℕ) where
  /-- Feasible parameter space `P ⊆ ℝ^{n_p}`. -/
  paramSet : Set (EuclideanSpace ℝ (Fin n_p))
  /-- Exact NLP sample points `{p_i}_{i=1}^{N_s}`. -/
  basePoints : Fin N_s → EuclideanSpace ℝ (Fin n_p)
  /-- Perturbation neighborhoods `ΔP_i` around each `p_i`. -/
  regions : Fin N_s → Set (EuclideanSpace ℝ (Fin n_p))
  /-- Each base sample lies in `P`. -/
  base_mem : ∀ i, basePoints i ∈ paramSet
  /-- Zero perturbation lies in each `ΔP_i`. -/
  zero_mem_region : ∀ i, (0 : EuclideanSpace ℝ (Fin n_p)) ∈ regions i
  /-- Union of `p_i + ΔP_i` covers `P`. -/
  cover : paramSet ⊆ ⋃ i : Fin N_s, (fun Δp ↦ basePoints i + Δp) '' regions i

namespace SampleRegionCover

section Basic
variable {n_p N_s : ℕ}

/-- Radius `R_i := sup_{Δp ∈ ΔP_i} ‖Δp‖` of the `i`-th perturbation neighborhood. -/
noncomputable def regionRadius (C : SampleRegionCover n_p N_s) (i : Fin N_s) : ℝ :=
  sSup ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i)

theorem regionRadius_def (C : SampleRegionCover n_p N_s) (i : Fin N_s) :
    C.regionRadius i = sSup ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i) :=
  rfl

/-- Nonnegativity of `C.regionRadius i` when `C.regions i` is bounded. -/
theorem regionRadius_nonneg (C : SampleRegionCover n_p N_s) (i : Fin N_s)
    (hbdd : BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i)) :
    0 ≤ C.regionRadius i := by
  rw [regionRadius_def]
  have hmem : (0 : ℝ) ∈ (fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i :=
    ⟨0, C.zero_mem_region i, norm_zero⟩
  exact le_csSup hbdd hmem

/-- Every perturbation `Δp ∈ C.regions i` satisfies `‖Δp‖ ≤ C.regionRadius i` when bounded. -/
theorem norm_le_regionRadius (C : SampleRegionCover n_p N_s) {i : Fin N_s}
    (hbdd : BddAbove ((fun Δp : EuclideanSpace ℝ (Fin n_p) ↦ ‖Δp‖) '' C.regions i))
    {Δp : EuclideanSpace ℝ (Fin n_p)} (hΔp : Δp ∈ C.regions i) :
    ‖Δp‖ ≤ C.regionRadius i :=
  le_csSup hbdd ⟨Δp, hΔp, rfl⟩

/-- Decomposition of `p ∈ C.paramSet` as `C.basePoints i + Δp` with `Δp ∈ C.regions i`. -/
theorem exists_region_of_mem_paramSet (C : SampleRegionCover n_p N_s)
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet) :
    ∃ (i : Fin N_s) (Δp : EuclideanSpace ℝ (Fin n_p)),
      Δp ∈ C.regions i ∧ p = C.basePoints i + Δp := by
  obtain ⟨S, ⟨i, rfl⟩, Δp, hΔp, rfl⟩ := C.cover hp
  exact ⟨i, Δp, hΔp, rfl⟩

end Basic
end SampleRegionCover

section LocalKKTSublevel
variable {n_w n_p n_c n_g : ℕ}

/-- Localized KKT sublevel set `{s ∈ closedBall sCenter δ | ‖φ_A(s, p)‖ ≤ ε_tol}` around an
isolated KKT branch (`Eq:Errorbound`). -/
def localKKTSublevelSet (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sCenter : ActiveState n_w n_c A) (δ ε_tol : ℝ) :
    Set (ActiveState n_w n_c A) :=
  {s ∈ Metric.closedBall sCenter δ | ‖compactKKTMap P A s p‖ ≤ ε_tol}

theorem localKKTSublevelSet_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sCenter : ActiveState n_w n_c A) (δ ε_tol : ℝ) :
    localKKTSublevelSet P A p sCenter δ ε_tol =
      {s ∈ Metric.closedBall sCenter δ | ‖compactKKTMap P A s p‖ ≤ ε_tol} := rfl

@[simp, grind =]
theorem mem_localKKTSublevelSet_iff (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (sCenter s : ActiveState n_w n_c A) (δ ε_tol : ℝ) :
    s ∈ localKKTSublevelSet P A p sCenter δ ε_tol ↔
      s ∈ Metric.closedBall sCenter δ ∧ ‖compactKKTMap P A s p‖ ≤ ε_tol := Iff.rfl

/-- An exact KKT branch point `sStar ∈ closedBall sCenter δ` with `compactKKTMap P A sStar p = 0`
belongs to `localKKTSublevelSet P A p sCenter δ ε_tol` for every `0 ≤ ε_tol`. -/
theorem self_mem_localKKTSublevelSet (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    {sStar sCenter : ActiveState n_w n_c A} {δ ε_tol : ℝ}
    (hball : sStar ∈ Metric.closedBall sCenter δ)
    (hzero : compactKKTMap P A sStar p = 0) (hε : 0 ≤ ε_tol) :
    sStar ∈ localKKTSublevelSet P A p sCenter δ ε_tol :=
  ⟨hball, by simpa [hzero] using hε⟩

/-- Maximum distance `r_loc(p) := sup_{s ∈ S_loc(p)} ‖s - s^*(p)‖` from `sStar` to the boundary
of `localKKTSublevelSet`. -/
noncomputable def localKKTRadius (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sStar sCenter : ActiveState n_w n_c A)
    (δ ε_tol : ℝ) : ℝ :=
  sSup ((fun s ↦ ‖s - sStar‖) '' localKKTSublevelSet P A p sCenter δ ε_tol)

theorem localKKTRadius_def (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sStar sCenter : ActiveState n_w n_c A)
    (δ ε_tol : ℝ) :
    localKKTRadius P A p sStar sCenter δ ε_tol =
      sSup ((fun s ↦ ‖s - sStar‖) '' localKKTSublevelSet P A p sCenter δ ε_tol) := rfl

/-- Boundedness of the distance image on `localKKTSublevelSet`. -/
theorem bddAbove_dist_localKKTSublevelSet (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (sStar sCenter : ActiveState n_w n_c A) (δ ε_tol : ℝ) :
    BddAbove ((fun s ↦ ‖s - sStar‖) '' localKKTSublevelSet P A p sCenter δ ε_tol) := by
  refine ⟨max δ 0 + ‖sCenter - sStar‖, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  have h1 : ‖s - sCenter‖ ≤ max δ 0 :=
    (Metric.mem_closedBall.mp hs.1).trans (le_max_left δ 0)
  have htri : ‖s - sStar‖ ≤ ‖s - sCenter‖ + ‖sCenter - sStar‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (s - sCenter) (sCenter - sStar)
  linarith

/-- Any element `s ∈ localKKTSublevelSet` satisfies `‖s - sStar‖ ≤ localKKTRadius`. -/
theorem norm_sub_le_localKKTRadius (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    {sStar sCenter s : ActiveState n_w n_c A} {δ ε_tol : ℝ}
    (hs : s ∈ localKKTSublevelSet P A p sCenter δ ε_tol) :
    ‖s - sStar‖ ≤ localKKTRadius P A p sStar sCenter δ ε_tol :=
  le_csSup (bddAbove_dist_localKKTSublevelSet P A p sStar sCenter δ ε_tol) ⟨s, hs, rfl⟩

/-- Nonnegativity of `localKKTRadius` whenever `sStar` belongs to `localKKTSublevelSet`. -/
theorem localKKTRadius_nonneg (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    {sStar sCenter : ActiveState n_w n_c A} {δ ε_tol : ℝ}
    (hmem : sStar ∈ localKKTSublevelSet P A p sCenter δ ε_tol) :
    0 ≤ localKKTRadius P A p sStar sCenter δ ε_tol := by
  simpa using norm_sub_le_localKKTRadius P A p (sStar := sStar) hmem

end LocalKKTSublevel

end Papers.arxiv_2303_05607

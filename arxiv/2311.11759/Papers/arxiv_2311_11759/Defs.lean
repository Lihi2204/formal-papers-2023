module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Unveiling
   the Unseen Potential of Graph Learning through MLPs: Effective Graph Learners Using
   Propagation-Embracing MLPs", arXiv:2311.11759 (v1), https://arxiv.org/abs/2311.11759v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Propagation Operators and Knowledge-Distillation Objectives for P&D

Core definitions and basic algebraic identities for Section 3.1, Section 3.2, Section 4, and
Section 6.4 of Yong-Min Shin and Won-Yong Shin, *Unveiling the Unseen Potential of Graph Learning
through MLPs: Effective Graph Learners Using Propagation-Embracing MLPs* (`arXiv:2311.11759v1`),
built on canonical finite simple graphs `SimpleGraph V`, symmetric normalized adjacency
`SimpleGraph.normSymmAdjMatrix`, normalized Laplacian `SimpleGraph.normLapMatrix`, discrete softmax
`Finset.softmax`, and discrete Kullback–Leibler divergence `InformationTheory.discreteKLDiv`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11759.oneHotLabelMatrix`, `Papers.arxiv_2311_11759.softmaxRows`,
  `Papers.arxiv_2311_11759.crossEntropyVec`, `Papers.arxiv_2311_11759.klDivRows`,
  `Papers.arxiv_2311_11759.distillLoss`: one-hot label matrix, row-wise softmax transformation,
  cross-entropy, row-summed discrete KL divergence, and mixed GNN-to-MLP distillation loss.
- `Papers.arxiv_2311_11759.normSymmAdjMatrix_eq_invSqrtDeg_mul_adj_mul_invSqrtDeg`: matrix
  factorization `G.normSymmAdjMatrix = G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix`
  for graphs without isolated vertices.
- `Papers.arxiv_2311_11759.ppnpOperator`, `Papers.arxiv_2311_11759.ppnpProp`: personalized
  PageRank propagation `\Pi_{\mathrm{PPR}}(H; \tilde{A})`.
- `Papers.arxiv_2311_11759.invKdOperator`, `Papers.arxiv_2311_11759.invKdProp`,
  `Papers.arxiv_2311_11759.invKdLoss`: InvKD skip-connected inverse-propagation operator
  `2 I - \gamma \tilde{A}` and loss.
- `Papers.arxiv_2311_11759.pdStepMatrix`, `Papers.arxiv_2311_11759.pdStep`,
  `Papers.arxiv_2311_11759.pdProp`, `Papers.arxiv_2311_11759.pdLoss`: recursive P&D
  propagation `\bar{\Pi}` and loss.
- `Papers.arxiv_2311_11759.pdFixStep`, `Papers.arxiv_2311_11759.pdFixProp`,
  `Papers.arxiv_2311_11759.pdFixLoss`: training-node clamped propagation
  `\bar{\Pi}_{\mathrm{fix}}` and loss.
- `Papers.arxiv_2311_11759.convLoss`: alternative graph-convolution distillation loss
  (`\mathcal{L}_{\mathrm{conv}}`, Section 6.4).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.11759v1`):
- Section 3.1–3.2: `oneHotLabelMatrix`,
  `softmaxRows`, `crossEntropyVec`, `klDivRows`, `distillLoss`, `distillLoss_zero_alpha`.
- Section 4.1: `ppnpOperator`,
  `ppnpProp`, `invKdOperator`, `invKdProp`, `invKdLoss`.
- Section 4.2: `pdStepMatrix`, `pdStep`, `pdProp`, `pdProp_eq_pow`, `pdLoss`,
  `pdFixStep`, `pdFixProp`, `pdFixProp_mem_train`, `pdFixProp_eq_pdProp_of_empty`, `pdFixLoss`.
- Section 6.4 (`Replacing \Pi^{-1} with Alternative Operations`): `convLoss`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory Matrix

namespace Papers.arxiv_2311_11759

/-! ### 1. One-Hot Labels, Softmax Rows, and Distillation Losses (Sections 3.1–3.2) -/

/-- One-hot ground-truth label matrix assigning `1` to `(i, y i)` and `0` to `(i, c)` for
`c ≠ y i`. -/
def oneHotLabelMatrix {V Y : Type*} [DecidableEq Y] (y : V → Y) : Matrix V Y ℝ :=
  Matrix.of fun i c ↦ if y i = c then 1 else 0

/-- Definitional expansion of `oneHotLabelMatrix`. -/
theorem oneHotLabelMatrix_def {V Y : Type*} [DecidableEq Y] (y : V → Y) :
    oneHotLabelMatrix y = Matrix.of fun i c ↦ if y i = c then 1 else 0 := by rfl

@[simp]
theorem oneHotLabelMatrix_apply {V Y : Type*} [DecidableEq Y] (y : V → Y) (i : V) (c : Y) :
    oneHotLabelMatrix y i c = if y i = c then 1 else 0 := by rfl

section RowOperations

variable {V Y : Type*} [Fintype Y]

/-- Row-wise softmax transformation mapping a logit matrix `H : Matrix V Y ℝ` to class probability
rows `(Finset.univ : Finset Y).softmax (H i)`. -/
def softmaxRows (H : Matrix V Y ℝ) : Matrix V Y ℝ :=
  Matrix.of fun i c ↦ (Finset.univ : Finset Y).softmax (H i) c

/-- Definitional expansion of `softmaxRows`. -/
theorem softmaxRows_def (H : Matrix V Y ℝ) :
    softmaxRows H = Matrix.of fun i c ↦ (Finset.univ : Finset Y).softmax (H i) c := by rfl

@[simp]
theorem softmaxRows_apply (H : Matrix V Y ℝ) (i : V) (c : Y) :
    softmaxRows H i c = (Finset.univ : Finset Y).softmax (H i) c := by rfl

/-- Every row of `softmaxRows H` is a simplex probability distribution on `Y` when `Y` is
nonempty. -/
theorem isSimplexWeightOn_softmaxRows [Nonempty Y] (H : Matrix V Y ℝ) (i : V) :
    (Finset.univ : Finset Y).IsSimplexWeightOn (softmaxRows H i) :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (H i)

/-- Cross-entropy `-∑ c, yRow c * Real.log (p c)` between predicted class probabilities `p` and
target distribution `yRow` on `Y`. -/
def crossEntropyVec (p yRow : Y → ℝ) : ℝ :=
  -∑ c : Y, yRow c * Real.log (p c)

/-- Definitional expansion of `crossEntropyVec`. -/
theorem crossEntropyVec_def (p yRow : Y → ℝ) :
    crossEntropyVec p yRow = -∑ c : Y, yRow c * Real.log (p c) := by rfl

/-- Cross-entropy against a one-hot ground-truth row `oneHotLabelMatrix y i` equals the negative
log-likelihood `-Real.log (p (y i))`. -/
@[simp]
theorem crossEntropyVec_oneHotLabelMatrix [DecidableEq Y] (p : Y → ℝ) (y : V → Y) (i : V) :
    crossEntropyVec p (oneHotLabelMatrix y i) = -Real.log (p (y i)) := by
  simp [crossEntropyVec_def]

/-- Discrete KL divergence from a one-hot row `oneHotLabelMatrix y i` to `p` coincides with
`crossEntropyVec p (oneHotLabelMatrix y i)`. -/
theorem discreteKLDiv_oneHotLabelMatrix_eq_crossEntropyVec [DecidableEq Y] (p : Y → ℝ)
    (y : V → Y) (i : V) :
    discreteKLDiv (oneHotLabelMatrix y i) p = crossEntropyVec p (oneHotLabelMatrix y i) := by
  rw [discreteKLDiv_eq_sum, crossEntropyVec_oneHotLabelMatrix]
  have hsum : ∑ c : Y, oneHotLabelMatrix y i c * Real.log (oneHotLabelMatrix y i c / p c) =
      Real.log (1 / p (y i)) := by
    simp [oneHotLabelMatrix_apply]
  rw [hsum, one_div, Real.log_inv]

end RowOperations

section Losses

variable {V Y : Type*} [Fintype V] [Fintype Y]

/-- Sum of row-wise discrete Kullback–Leibler divergences
`∑ i : V, InformationTheory.discreteKLDiv (P i) (Q i)` across all vertices `i : V`. -/
def klDivRows (P Q : Matrix V Y ℝ) : ℝ :=
  ∑ i : V, discreteKLDiv (P i) (Q i)

/-- Definitional expansion of `klDivRows`. -/
theorem klDivRows_def (P Q : Matrix V Y ℝ) :
    klDivRows P Q = ∑ i : V, discreteKLDiv (P i) (Q i) := by rfl

/-- Explicit entrywise sum expansion of `klDivRows`. -/
theorem klDivRows_eq_sum (P Q : Matrix V Y ℝ) :
    klDivRows P Q = ∑ i : V, ∑ c : Y, P i c * Real.log (P i c / Q i c) := by
  rw [klDivRows_def]
  exact Finset.sum_congr rfl fun i _ ↦ discreteKLDiv_eq_sum (P i) (Q i)

/-- `klDivRows P P = 0` for every matrix `P`. -/
@[simp]
theorem klDivRows_self (P : Matrix V Y ℝ) : klDivRows P P = 0 := by
  simp [klDivRows_def]

/-- Gibbs' nonnegativity for `klDivRows P Q` when every row of `P` and `Q` lies on the probability
simplex with `supp(P i) ⊆ supp(Q i)`. -/
theorem klDivRows_nonneg {P Q : Matrix V Y ℝ}
    (hP : ∀ i : V, (Finset.univ : Finset Y).IsSimplexWeightOn (P i))
    (hQ : ∀ i : V, (Finset.univ : Finset Y).IsSimplexWeightOn (Q i))
    (hsupp : ∀ i : V, ∀ c : Y, Q i c = 0 → P i c = 0) :
    0 ≤ klDivRows P Q := by
  rw [klDivRows_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases Finset.isSimplexWeightOn_iff.mp (hP i) with ⟨hP₀, hP₁⟩
  rcases Finset.isSimplexWeightOn_iff.mp (hQ i) with ⟨hQ₀, hQ₁⟩
  exact discreteKLDiv_nonneg (fun c ↦ hP₀ c (Finset.mem_univ c))
    (fun c ↦ hQ₀ c (Finset.mem_univ c)) hP₁ hQ₁ (hsupp i)

/-- Mixed GNN-to-MLP distillation loss
`α * ∑ i ∈ V_T, crossEntropyVec (Ps i) (Y_oh i) + (1 - α) * ∑ i, discreteKLDiv (Ps i) (Pt i)`. -/
def distillLoss (V_T : Finset V) (α : ℝ) (Ps Pt Y_oh : Matrix V Y ℝ) : ℝ :=
  α * ∑ i ∈ V_T, crossEntropyVec (Ps i) (Y_oh i) +
    (1 - α) * ∑ i : V, discreteKLDiv (Ps i) (Pt i)

/-- Definitional expansion of `distillLoss`. -/
theorem distillLoss_def (V_T : Finset V) (α : ℝ) (Ps Pt Y_oh : Matrix V Y ℝ) :
    distillLoss V_T α Ps Pt Y_oh =
      α * ∑ i ∈ V_T, crossEntropyVec (Ps i) (Y_oh i) +
        (1 - α) * ∑ i : V, discreteKLDiv (Ps i) (Pt i) := by rfl

/-- Setting `α = 0` in `distillLoss` reduces the objective to `klDivRows Ps Pt`. -/
@[simp]
theorem distillLoss_zero_alpha (V_T : Finset V) (Ps Pt Y_oh : Matrix V Y ℝ) :
    distillLoss V_T 0 Ps Pt Y_oh = klDivRows Ps Pt := by
  simp [distillLoss_def, klDivRows_def]

end Losses

/-! ### 2. PPNP, InvKD, and P&D Propagation Operators (Sections 4 & 6.4) -/

section Propagation

variable {V Y : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On any finite simple graph without isolated vertices (`∀ v, 0 < G.degree v`), the symmetric
normalized adjacency matrix `G.normSymmAdjMatrix` equals `D^{-1/2} A D^{-1/2}`. -/
theorem normSymmAdjMatrix_eq_invSqrtDeg_mul_adj_mul_invSqrtDeg
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normSymmAdjMatrix = G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix := by
  ext u v
  rw [G.invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    simp [(hdeg u).ne']
  · by_cases hadj : G.Adj u v
    · rw [G.normSymmAdjMatrix_apply_of_adj hadj, SimpleGraph.adjMatrix_apply,
        Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
      simp [hadj]
    · rw [G.normSymmAdjMatrix_apply_of_ne_not_adj huv hadj]
      simp [SimpleGraph.adjMatrix_apply, hadj]

/-- Personalized PageRank propagation matrix `(1 - γ) • (1 - γ • G.normSymmAdjMatrix)⁻¹`. -/
def ppnpOperator (γ : ℝ) : Matrix V V ℝ :=
  (1 - γ) • (1 - γ • G.normSymmAdjMatrix)⁻¹

/-- Definitional expansion of `ppnpOperator`. -/
theorem ppnpOperator_def (γ : ℝ) :
    ppnpOperator G γ = (1 - γ) • (1 - γ • G.normSymmAdjMatrix)⁻¹ := by rfl

/-- Personalized PageRank propagation `\Pi_{\mathrm{PPR}}(H; \tilde{A}) = ppnpOperator G γ * H`. -/
def ppnpProp (γ : ℝ) (H : Matrix V Y ℝ) : Matrix V Y ℝ :=
  ppnpOperator G γ * H

/-- Definitional expansion of `ppnpProp`. -/
theorem ppnpProp_def (γ : ℝ) (H : Matrix V Y ℝ) :
    ppnpProp G γ H = ppnpOperator G γ * H := by rfl

/-- InvKD inverse-propagation matrix `2 • 1 - γ • G.normSymmAdjMatrix` with skip connection. -/
def invKdOperator (γ : ℝ) : Matrix V V ℝ :=
  (2 : ℝ) • (1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix

/-- Definitional expansion of `invKdOperator`. -/
theorem invKdOperator_def (γ : ℝ) :
    invKdOperator G γ = (2 : ℝ) • (1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix := by rfl

/-- Symmetry of `invKdOperator G γ`. -/
theorem isSymm_invKdOperator (γ : ℝ) : (invKdOperator G γ).IsSymm := by
  rw [invKdOperator_def]
  exact (Matrix.isSymm_one.smul (2 : ℝ)).sub (G.isSymm_normSymmAdjMatrix.smul γ)

/-- InvKD transformed student prediction `(2 I - \gamma \tilde{A}) P^s`. -/
def invKdProp (γ : ℝ) (Ps : Matrix V Y ℝ) : Matrix V Y ℝ :=
  invKdOperator G γ * Ps

/-- Definitional expansion of `invKdProp`. -/
theorem invKdProp_def (γ : ℝ) (Ps : Matrix V Y ℝ) :
    invKdProp G γ Ps = invKdOperator G γ * Ps := by rfl

/-- InvKD distillation objective `\mathrm{KL}((2 I - \gamma \tilde{A}) P^s, P^t)`. -/
def invKdLoss [Fintype Y] (γ : ℝ) (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivRows (invKdProp G γ Ps) Pt

/-- Definitional expansion of `invKdLoss`. -/
theorem invKdLoss_def [Fintype Y] (γ : ℝ) (Ps Pt : Matrix V Y ℝ) :
    invKdLoss G γ Ps Pt = klDivRows (invKdProp G γ Ps) Pt := by rfl

/-- Single-step P&D propagation matrix `\gamma \tilde{A} + (1 - \gamma) I`. -/
def pdStepMatrix (γ : ℝ) : Matrix V V ℝ :=
  γ • G.normSymmAdjMatrix + (1 - γ) • (1 : Matrix V V ℝ)

/-- Definitional expansion of `pdStepMatrix`. -/
theorem pdStepMatrix_def (γ : ℝ) :
    pdStepMatrix G γ = γ • G.normSymmAdjMatrix + (1 - γ) • (1 : Matrix V V ℝ) := by rfl

/-- Symmetry of `pdStepMatrix G γ`. -/
theorem isSymm_pdStepMatrix (γ : ℝ) : (pdStepMatrix G γ).IsSymm := by
  rw [pdStepMatrix_def]
  exact (G.isSymm_normSymmAdjMatrix.smul γ).add (Matrix.isSymm_one.smul (1 - γ))

/-- One iteration of P&D propagation `\gamma \tilde{A} P + (1 - \gamma) P`. -/
def pdStep (γ : ℝ) (P : Matrix V Y ℝ) : Matrix V Y ℝ :=
  pdStepMatrix G γ * P

/-- Definitional expansion of `pdStep`. -/
theorem pdStep_def (γ : ℝ) (P : Matrix V Y ℝ) :
    pdStep G γ P = pdStepMatrix G γ * P := by rfl

/-- Entrywise expansion of one P&D propagation step. -/
theorem pdStep_apply (γ : ℝ) (P : Matrix V Y ℝ) (i : V) (c : Y) :
    pdStep G γ P i c =
      (1 - γ) * P i c + γ * ∑ j : V, G.normSymmAdjMatrix i j * P j c := by
  rw [pdStep_def, pdStepMatrix_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, Matrix.mul_apply, add_comm]

/-- `T`-step recursive P&D propagation `\bar{\Pi}(P; \tilde{A})` starting at `P_1 = P`. -/
def pdProp (γ : ℝ) : ℕ → Matrix V Y ℝ → Matrix V Y ℝ
  | 0, P => P
  | T + 1, P => pdStep G γ (pdProp γ T P)

@[simp]
theorem pdProp_zero (γ : ℝ) (P : Matrix V Y ℝ) :
    pdProp G γ 0 P = P := by rfl

@[simp]
theorem pdProp_succ (γ : ℝ) (T : ℕ) (P : Matrix V Y ℝ) :
    pdProp G γ (T + 1) P = pdStep G γ (pdProp G γ T P) := by rfl

/-- One iteration (`T = 1`) of `pdProp` coincides with `pdStep`. -/
theorem pdProp_one (γ : ℝ) (P : Matrix V Y ℝ) :
    pdProp G γ 1 P = pdStep G γ P := by rfl

/-- Closed-form matrix power representation `pdProp G γ T P = (pdStepMatrix G γ) ^ T * P`. -/
theorem pdProp_eq_pow (γ : ℝ) (T : ℕ) (P : Matrix V Y ℝ) :
    pdProp G γ T P = (pdStepMatrix G γ) ^ T * P := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pdProp_succ, pdStep_def, ih, pow_succ', Matrix.mul_assoc]

/-- P&D distillation objective `\mathrm{KL}(P^s, \bar{\Pi}(P^t; \tilde{A}))`. -/
def pdLoss [Fintype Y] (γ : ℝ) (T : ℕ) (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivRows Ps (pdProp G γ T Pt)

/-- Definitional expansion of `pdLoss`. -/
theorem pdLoss_def [Fintype Y] (γ : ℝ) (T : ℕ) (Ps Pt : Matrix V Y ℝ) :
    pdLoss G γ T Ps Pt = klDivRows Ps (pdProp G γ T Pt) := by rfl

/-- One iteration of P&D-fix propagation: applies `pdStep G γ P` and clamps rows `j ∈ V_T` back
to the initial teacher prediction `P₀`. -/
def pdFixStep (γ : ℝ) (V_T : Finset V) (P₀ P : Matrix V Y ℝ) : Matrix V Y ℝ :=
  Matrix.of fun i c ↦ if i ∈ V_T then P₀ i c else pdStep G γ P i c

/-- Definitional expansion of `pdFixStep`. -/
theorem pdFixStep_def (γ : ℝ) (V_T : Finset V) (P₀ P : Matrix V Y ℝ) :
    pdFixStep G γ V_T P₀ P =
      Matrix.of fun i c ↦ if i ∈ V_T then P₀ i c else pdStep G γ P i c := by rfl

@[simp]
theorem pdFixStep_apply (γ : ℝ) (V_T : Finset V) (P₀ P : Matrix V Y ℝ) (i : V) (c : Y) :
    pdFixStep G γ V_T P₀ P i c = if i ∈ V_T then P₀ i c else pdStep G γ P i c := by rfl

/-- `T`-step recursive P&D-fix propagation `\bar{\Pi}_{\mathrm{fix}}(P; \tilde{A})`. -/
def pdFixProp (γ : ℝ) (V_T : Finset V) : ℕ → Matrix V Y ℝ → Matrix V Y ℝ
  | 0, P₀ => P₀
  | T + 1, P₀ => pdFixStep G γ V_T P₀ (pdFixProp γ V_T T P₀)

@[simp]
theorem pdFixProp_zero (γ : ℝ) (V_T : Finset V) (P₀ : Matrix V Y ℝ) :
    pdFixProp G γ V_T 0 P₀ = P₀ := by rfl

@[simp]
theorem pdFixProp_succ (γ : ℝ) (V_T : Finset V) (T : ℕ) (P₀ : Matrix V Y ℝ) :
    pdFixProp G γ V_T (T + 1) P₀ = pdFixStep G γ V_T P₀ (pdFixProp G γ V_T T P₀) := by rfl

/-- Every training node `j ∈ V_T` retains its initial row `P₀ j` at every P&D-fix iteration. -/
theorem pdFixProp_mem_train (γ : ℝ) (V_T : Finset V) (T : ℕ) (P₀ : Matrix V Y ℝ)
    {j : V} (hj : j ∈ V_T) :
    pdFixProp G γ V_T T P₀ j = P₀ j := by
  cases T with
  | zero => rfl
  | succ T =>
    ext c
    simp [hj]

/-- When `V_T = ∅`, P&D-fix coincides identically with P&D. -/
theorem pdFixProp_eq_pdProp_of_empty (γ : ℝ) (T : ℕ) (P₀ : Matrix V Y ℝ) :
    pdFixProp G γ ∅ T P₀ = pdProp G γ T P₀ := by
  induction T with
  | zero => rfl
  | succ T ih =>
    ext i c
    simp [ih]

/-- P&D-fix distillation objective `\mathrm{KL}(P^s, \bar{\Pi}_{\mathrm{fix}}(P^t; \tilde{A}))`. -/
def pdFixLoss [Fintype Y] (γ : ℝ) (V_T : Finset V) (T : ℕ) (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivRows Ps (pdFixProp G γ V_T T Pt)

/-- Definitional expansion of `pdFixLoss`. -/
theorem pdFixLoss_def [Fintype Y] (γ : ℝ) (V_T : Finset V) (T : ℕ) (Ps Pt : Matrix V Y ℝ) :
    pdFixLoss G γ V_T T Ps Pt = klDivRows Ps (pdFixProp G γ V_T T Pt) := by rfl

/-- When `V_T = ∅`, `pdFixLoss` coincides with `pdLoss`. -/
@[simp]
theorem pdFixLoss_empty [Fintype Y] (γ : ℝ) (T : ℕ) (Ps Pt : Matrix V Y ℝ) :
    pdFixLoss G γ ∅ T Ps Pt = pdLoss G γ T Ps Pt := by
  rw [pdFixLoss_def, pdLoss_def, pdFixProp_eq_pdProp_of_empty]

/-- Alternative convolution distillation loss
`\mathcal{L}_{\mathrm{conv}} = \mathrm{KL}(\tilde{A} P^s, P^t)`. -/
def convLoss [Fintype Y] (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivRows (G.normSymmAdjMatrix * Ps) Pt

/-- Definitional expansion of `convLoss`. -/
theorem convLoss_def [Fintype Y] (Ps Pt : Matrix V Y ℝ) :
    convLoss G Ps Pt = klDivRows (G.normSymmAdjMatrix * Ps) Pt := by rfl

end Propagation

end Papers.arxiv_2311_11759

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjia Quan, "Enhancing Ethereum's Security
   with LUMEN, a Novel Zero-Knowledge Protocol Generating Transparent and Efficient zk-SNARKs",
   arXiv:2312.14159 (v1), https://arxiv.org/abs/2312.14159. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Rat
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2312_14159.Defs
public import PaperLib.Algebra.Field.Finite.SubgroupLagrange

/-!
# LUMEN Polynomial Interactive Oracle Proof (PIOP) Protocol

This module formalizes Section 5 (`\section{PIOP Protocol}\label{5}`, lines 337–488) of
`arXiv:2312.14159v1`:

1. **Offline Phase (Section 5.1, lines 341–388)**:
   - Preparatory polynomials $Q(x)$ (`offlinePolyQ`), $h''(x)$ (`offlinePolyHDoublePrime`),
     $f(x)$ (`offlinePolyF`), scalar/matrix universal relations (`offlineUniversalRelation`,
     `offlineUniversalMatrixRelation`, `offlineUniversalRelation_subst`), relation encoders
     `encoderQ1`–`encoderQ4`, Lagrange relations `offlineLagrangeLHS`/`RHS`, `offlineP123_combined`,
     `offlineP3Expansion`, and `offlineProverTask`.
2. **Online Phase — Rounds 1–3 (Section 5.2, lines 391–472)**:
   - Round 1 (`onlineR1HatR`, `onlineR1HatS`, `onlineR1HatT`), Round 2 (`onlineR2HatG`,
     `onlineR2HatH`, `onlineR2HatF`, `onlineR2HatF_eq`, `onlineR2B1Prime`, `onlineR2B2Prime`), and
     Round 3 (`onlineR3HatP`, `eval_onlineR3HatP_of_mem`, `eval_onlineR3HatP_eq_eps_form_iff`,
     `onlineR3HatP_alpha_eps_discrepancy_counterexample`, `onlineR3R1`, `onlineR3Eq1`,
     `onlineR3Eq2`, `onlineR3AuxPolyT`, `onlineR3QuotientR2`, `vanishingPoly_dvd_iff_eval_eq_zero`,
     `vanishingPoly_mul_onlineR3QuotientR2`, `degree_onlineR3QuotientR2_le`).
3. **Decision Phase and Genuine Section 5 LUMEN PIOP (Section 5.3, lines 473–488)**:
   - Decision checks `decisionCheck1`, `decisionCheck1_simplify_sum`, `decisionCheck2`, and
     `decisionCheck2_eq_zero_iff`.
   - Public instance `LumenPIOPPublicInstance`, prover secrets `LumenPIOPProverSecrets`, Section 5.1
     universal relation `IsUniversalRelationWitness` with non-vacuity witness
     `lumenPIOP_universalRelation_nonempty`, Section 5.2 prover `lumenPIOPHonestProver`, Section 5.3
     verifier `lumenPIOPVerifier`, and coupled `InteractiveOracleProof` `lumenPIOPProtocol`.

## Main declarations

- Section 5.1: `offlinePolyQ`, `offlinePolyHDoublePrime`, `offlinePolyF`,
  `offlineUniversalRelation`, `offlineUniversalMatrixRelation`, `encoderQ1`–`encoderQ4`,
  `IsUniversalRelationWitness`, `lumenPIOP_universalRelation_nonempty`
- Section 5.2: `onlineR1HatR`, `onlineR1HatS`, `onlineR1HatT`, `onlineR2HatG`, `onlineR2HatH`,
  `onlineR2HatF`, `onlineR2B1Prime`, `onlineR2B2Prime`, `onlineR3HatP`, `eval_onlineR3HatP_of_mem`,
  `onlineR3AuxPolyT`, `onlineR3QuotientR2`, `vanishingPoly_dvd_iff_eval_eq_zero`,
  `degree_onlineR3QuotientR2_le`
- Section 5.3: `decisionCheck1`, `decisionCheck2`, `LumenPIOPPublicInstance`,
  `LumenPIOPProverSecrets`, `lumenPIOPHonestProver`, `lumenPIOPVerifier`, `lumenPIOPProtocol`

## Formalization notes

- Section 5.2.3 (lines 434 and 440): $\hat{p}(x)$ uses weight $h'(m) + \alpha h''(m)$ in line 434
  and line 451, while line 440 writes $\epsilon$ (`eval_onlineR3HatP_eq_eps_form_iff`,
  `onlineR3HatP_alpha_eps_discrepancy_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2312_14159

open Field.SubgroupLagrange Finset Matrix Polynomial

/-! ### Section 5.1: PIOP Offline Phase -/

section OfflinePhase

variable {R : Type*} [CommRing R]

/-- The product polynomial $Q(x) = \prod_{k \in K} \left(P_1(k + 1) - P_2(k^2 - x)\right)$ in the
offline phase (Section 5.1, line 352). -/
noncomputable def offlinePolyQ (K : Finset R) (P₁ P₂ : R[X]) : R[X] :=
  ∏ k ∈ K, (C (P₁.eval (k + 1)) - P₂.comp (C (k ^ 2) - X))

@[simp]
theorem eval_offlinePolyQ (K : Finset R) (P₁ P₂ : R[X]) (x : R) :
    (offlinePolyQ K P₁ P₂).eval x =
      ∏ k ∈ K, (P₁.eval (k + 1) - P₂.eval (k ^ 2 - x)) := by
  simp [offlinePolyQ, eval_prod]

/-- The polynomial $h''(x) = 1 - Q(x) \cdot h(x) + k \cdot h'(x)$ in the offline phase
(Section 5.1, line 351). -/
noncomputable def offlinePolyHDoublePrime (Q h hPrime : R[X]) (k : R) : R[X] :=
  1 - Q * h + C k * hPrime

theorem offlinePolyHDoublePrime_def (Q h hPrime : R[X]) (k : R) :
    offlinePolyHDoublePrime Q h hPrime k = 1 - Q * h + C k * hPrime :=
  rfl

@[simp]
theorem eval_offlinePolyHDoublePrime (Q h hPrime : R[X]) (k x : R) :
    (offlinePolyHDoublePrime Q h hPrime k).eval x =
      1 - Q.eval x * h.eval x + k * hPrime.eval x := by
  simp [offlinePolyHDoublePrime]

/-- The polynomial $f(x) = \left(\sum_{k \in K} h(k)\right) Q(x) + h'(x) \cdot n$ in the offline
phase (Section 5.1, line 350). -/
noncomputable def offlinePolyF (K : Finset R) (h Q hPrime : R[X]) (n : R) : R[X] :=
  C (∑ k ∈ K, h.eval k) * Q + C n * hPrime

@[simp]
theorem eval_offlinePolyF (K : Finset R) (h Q hPrime : R[X]) (n x : R) :
    (offlinePolyF K h Q hPrime n).eval x =
      (∑ k ∈ K, h.eval k) * Q.eval x + n * hPrime.eval x := by
  simp [offlinePolyF, eval_finsetSum]

/-- The universal relation expression in the offline phase (Section 5.1, line 356):
$$M_1 \cdot h'(x) - h(x) \cdot h''(x) + \sum_{k \in K} (Q(x) - h(k) \cdot M_2) \cdot h'(k).$$ -/
noncomputable def offlineUniversalRelation
    (K : Finset R) (M₁ M₂ : R) (h hPrime hDoublePrime Q : R[X]) (x : R) : R :=
  M₁ * hPrime.eval x - h.eval x * hDoublePrime.eval x +
    ∑ k ∈ K, (Q.eval x - h.eval k * M₂) * hPrime.eval k

/-- Matrix-valued universal relation on $M_1, M_2 \in R^{n \times n}$ in the offline phase
(Section 5.1, lines 348–356), embedding scalar polynomial evaluations via the $n \times n$
identity matrix:
$$h'(x) \cdot M_1 - (h(x) h''(x)) \cdot I_n
  + \sum_{k \in K} h'(k) \cdot \left(Q(x) \cdot I_n - h(k) \cdot M_2\right).$$ -/
noncomputable def offlineUniversalMatrixRelation {Idx : Type*} [DecidableEq Idx]
    (K : Finset R) (M₁ M₂ : Matrix Idx Idx R) (h hPrime hDoublePrime Q : R[X]) (x : R) :
    Matrix Idx Idx R :=
  hPrime.eval x • M₁ - (h.eval x * hDoublePrime.eval x) • (1 : Matrix Idx Idx R) +
    ∑ k ∈ K, hPrime.eval k • (Q.eval x • (1 : Matrix Idx Idx R) - h.eval k • M₂)

theorem offlineUniversalMatrixRelation_def {Idx : Type*} [DecidableEq Idx]
    (K : Finset R) (M₁ M₂ : Matrix Idx Idx R) (h hPrime hDoublePrime Q : R[X]) (x : R) :
    offlineUniversalMatrixRelation K M₁ M₂ h hPrime hDoublePrime Q x =
      hPrime.eval x • M₁ - (h.eval x * hDoublePrime.eval x) • (1 : Matrix Idx Idx R) +
        ∑ k ∈ K, hPrime.eval k • (Q.eval x • (1 : Matrix Idx Idx R) - h.eval k • M₂) :=
  rfl

/-- Diagonal entries of `offlineUniversalMatrixRelation` agree with the scalar
`offlineUniversalRelation` applied to the diagonal entries $M_1(i, i), M_2(i, i)$. -/
theorem offlineUniversalMatrixRelation_diag {Idx : Type*} [DecidableEq Idx]
    (K : Finset R) (M₁ M₂ : Matrix Idx Idx R) (h hPrime hDoublePrime Q : R[X])
    (x : R) (i : Idx) :
    offlineUniversalMatrixRelation K M₁ M₂ h hPrime hDoublePrime Q x i i =
      offlineUniversalRelation K (M₁ i i) (M₂ i i) h hPrime hDoublePrime Q x := by
  simp only [offlineUniversalMatrixRelation, offlineUniversalRelation, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
     Matrix.sum_apply]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Expanded form of `offlineUniversalRelation` after substituting
$h''(x) = 1 - Q(x) h(x) + k_0 h'(x)$ (Section 5.1, lines 351 and 356). -/
theorem offlineUniversalRelation_subst
    (K : Finset R) (M₁ M₂ k₀ : R) (h hPrime Q : R[X]) (x : R) :
    offlineUniversalRelation K M₁ M₂ h hPrime (offlinePolyHDoublePrime Q h hPrime k₀) Q x =
      (M₁ - k₀ * h.eval x) * hPrime.eval x - h.eval x +
        Q.eval x * (h.eval x ^ 2 + ∑ k ∈ K, hPrime.eval k) -
        M₂ * (∑ k ∈ K, h.eval k * hPrime.eval k) := by
  simp only [offlineUniversalRelation, eval_offlinePolyHDoublePrime]
  have hsum :
      ∑ k ∈ K, (Q.eval x - h.eval k * M₂) * hPrime.eval k =
        Q.eval x * (∑ k ∈ K, hPrime.eval k) - M₂ * (∑ k ∈ K, h.eval k * hPrime.eval k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- Encoder polynomial $Q_1(x)$ on matrix $M_1 \in R^{\mathrm{Idx} \times \mathrm{Idx}}$
(Section 5.1, line 362):
$$Q_1(x) = Q(x - \alpha) + \sum_{k \in K} M_1^{\mathrm{row}(k),\mathrm{col}(k)} T P_1(x, 1)
  + n \cdot P_3(x, \alpha).$$ -/
def encoderQ1 {Idx : Type*} (K : Finset R) (Q : R → R) (M₁ : Matrix Idx Idx R)
    (row col : R → Idx) (T : R) (P₁ P₃ : R → R → R) (n α x : R) : R :=
  Q (x - α) + (∑ k ∈ K, M₁ (row k) (col k) * T * P₁ x 1) + n * P₃ x α

/-- Encoder polynomial $Q_2(x)$ on matrix $M_2 \in R^{\mathrm{Idx} \times \mathrm{Idx}}$
(Section 5.1, line 363):
$$Q_2(x) = Q(x + \alpha) + \sum_{k \in K} M_2^{\mathrm{row}(k),\mathrm{col}(k)}
  \left(P_2(x, 1) - Q_1(x)\right).$$ -/
def encoderQ2 {Idx : Type*} (K : Finset R) (Q : R → R) (M₂ : Matrix Idx Idx R)
    (row col : R → Idx) (P₂ : R → R → R) (Q₁ : R → R) (α x : R) : R :=
  Q (x + α) + ∑ k ∈ K, M₂ (row k) (col k) * (P₂ x 1 - Q₁ x)

/-- Encoder polynomial $Q_3(x) = x \cdot P_1(x, \alpha) - A(x) Q_1(x - P_1(v, 1))$
(Section 5.1, line 364). -/
def encoderQ3 (P₁ : R → R → R) (A Q₁ : R → R) (α v x : R) : R :=
  x * P₁ x α - A x * Q₁ (x - P₁ v 1)

/-- Encoder polynomial $Q_4(x) = x \cdot P_2(x, \alpha) - B(x) \cdot Q_2(x - p_2(k))$
(Section 5.1, line 365). -/
def encoderQ4 (P₂ : R → R → R) (B Q₂ p₂ : R → R) (α k x : R) : R :=
  x * P₂ x α - B x * Q₂ (x - p₂ k)

/-- First Lagrange relation expression in the offline phase (Section 5.1, line 370):
$$M_1 \cdot h''(x) \cdot h(x) + \sum_{k \in K} \left(p_1(k + 1) + M_2 p_2(k - 1)^\alpha
  + h'(k) \cdot h''(k)\right).$$ -/
def offlineLagrangeLHS (K : Finset R) (M₁ M₂ : R) (h hPrime hDoublePrime p₁ p₂ : R → R)
    (α : ℕ) (x : R) : R :=
  M₁ * hDoublePrime x * h x +
    ∑ k ∈ K, (p₁ (k + 1) + M₂ * (p₂ (k - 1)) ^ α + hPrime k * hDoublePrime k)

/-- Second Lagrange relation expression in the offline phase (Section 5.1, line 371):
$$\sum_{k \in K} \left((h'(k) + h''(k) \cdot M_1) \cdot \Lambda(x, \alpha) \cdot h'(k)
  + P_1(x, \alpha) \cdot (M_2 \cdot h(k) + P_1(x, \alpha))\right).$$ -/
def offlineLagrangeRHS (K : Finset R) (M₁ M₂ : R) (h hPrime hDoublePrime : R → R)
    (Λ P₁ : R → R → R) (α x : R) : R :=
  ∑ k ∈ K, ((hPrime k + hDoublePrime k * M₁) * Λ x α * hPrime k +
    P₁ x α * (M₂ * h k + P₁ x α))

/-- Combining $H'(x) \cdot P_1(x, \alpha) = P_2(x, \alpha) \cdot M_2 + P_3(x, 1)$ (line 376) with
$P_3(x, 1) = M_2 \cdot P_2(x, \alpha) + P_1(\alpha, y)$ (line 380) yields
$H'(x) \cdot P_1(x, \alpha) = 2 M_2 \cdot P_2(x, \alpha) + P_1(\alpha, y)$. -/
theorem offlineP123_combined (HPrime : R → R) (P₁ P₂ P₃ : R → R → R) (M₂ α x y : R)
    (h1 : HPrime x * P₁ x α = P₂ x α * M₂ + P₃ x 1)
    (h2 : P₃ x 1 = M₂ * P₂ x α + P₁ α y) :
    HPrime x * P₁ x α = 2 * M₂ * P₂ x α + P₁ α y := by
  rw [h1, h2]
  ring

/-- Expansion of $P_3(x, 1)$ in terms of $h_1, h_2, Q(x), P_4(y)$ (Section 5.1, line 381):
$$\sum_{k \in K} \left(h_1(k) \cdot v' - h_2(k) \cdot u'\right) \cdot Q(x) + P_4(y).$$ -/
def offlineP3Expansion (K : Finset R) (h₁ h₂ Q P₄ : R → R) (vPrime uPrime x y : R) : R :=
  (∑ k ∈ K, (h₁ k * vPrime - h₂ k * uPrime) * Q x) + P₄ y

/-- Final offline prover task expression (Section 5.1, line 386):
$$\sum_{k \in R_{\mathrm{set}}} \left((h'(k + m) - m \cdot h(k)) \cdot M_2
  + \Lambda(x, \alpha) \cdot h''(k - m) \cdot (P_2(x \alpha) - n)\right).$$ -/
noncomputable def offlineProverTask {F : Type*} [Field F] (H : Subgroup Fˣ) [Fintype H]
    (RSet : Finset F) (h hPrime hDoublePrime P₂ : F → F) (m n M₂ α x : F) : F :=
  ∑ k ∈ RSet, ((hPrime (k + m) - m * h k) * M₂ +
    subgroupBivariateLagrange H x α * hDoublePrime (k - m) * (P₂ (x * α) - n))

end OfflinePhase

/-! ### Section 5.2: PIOP Online Phase (Rounds 1, 2, and 3) -/

section OnlinePhase

variable {F : Type*} [Field F]

/-- Round 1 prover function $\hat{r}(x)$ (Section 5.2.1, line 401):
$$\hat{r}(x) = a_1 Q(x) + a_2 \sum_{i=1}^\alpha p_2(i) \cdot (x^{-i} - f(i)).$$ -/
def onlineR1HatR (α : ℕ) (a₁ a₂ : F) (Q : F → F) (p₂ f : ℕ → F) (x : F) : F :=
  a₁ * Q x + a₂ * ∑ i ∈ Finset.Icc 1 α, p₂ i * ((x ^ i)⁻¹ - f i)

theorem onlineR1HatR_def (α : ℕ) (a₁ a₂ : F) (Q : F → F) (p₂ f : ℕ → F) (x : F) :
    onlineR1HatR α a₁ a₂ Q p₂ f x =
      a₁ * Q x + a₂ * ∑ i ∈ Finset.Icc 1 α, p₂ i * ((x ^ i)⁻¹ - f i) :=
  rfl

/-- Round 1 prover function $\hat{s}(x)$ (Section 5.2.1, line 402):
$$\hat{s}(x) = a_3 \left(h'(x) - \sum_{k \in K} p_1(k) \cdot x^\alpha\right)
  + a_4 q(m + n^k).$$ -/
def onlineR1HatS (K : Finset F) (α : ℕ) (a₃ a₄ : F) (hPrime p₁ q : F → F)
    (m n : F) (kExp : ℕ) (x : F) : F :=
  a₃ * (hPrime x - ∑ k ∈ K, p₁ k * x ^ α) + a₄ * q (m + n ^ kExp)

/-- Round 1 prover function $\hat{t}(x)$ (Section 5.2.1, line 403):
$$\hat{t}(x) = h''(x - a_4) + \hat{r}(x) \cdot \hat{s}(x) \cdot a_6.$$ -/
def onlineR1HatT (a₄ a₆ : F) (hDoublePrime hatR hatS : F → F) (x : F) : F :=
  hDoublePrime (x - a₄) + hatR x * hatS x * a₆

/-- Round 2 verifier query polynomial $\hat{g}(x)$ (Section 5.2.2, line 413):
$$\hat{g}(x) = b_1(a_1 x^2 - a_3 x + a_5) \cdot \hat{r}(x + \varepsilon) + p_1(x, \tau).$$ -/
def onlineR2HatG (a₁ a₃ a₅ ε τ : F) (b₁ hatR : F → F) (p₁ : F → F → F) (x : F) : F :=
  b₁ (a₁ * x ^ 2 - a₃ * x + a₅) * hatR (x + ε) + p₁ x τ

/-- Round 2 verifier query polynomial $\hat{h}(x)$ (Section 5.2.2, line 414):
$$\hat{h}(x) = b_2(a_2 x^3 - a_4 x^2 + a_6) \cdot p_2(\varepsilon, x) - \alpha \hat{g}(x).$$ -/
def onlineR2HatH (a₂ a₄ a₆ ε α : F) (b₂ hatG : F → F) (p₂ : F → F → F) (x : F) : F :=
  b₂ (a₂ * x ^ 3 - a₄ * x ^ 2 + a₆) * p₂ ε x - α * hatG x

/-- Round 2 combined polynomial $\hat{f}(x) = \hat{g}(x) + \alpha \cdot \hat{h}(x)$
(Section 5.2.2, line 415). -/
def onlineR2HatF (α : F) (hatG hatH : F → F) (x : F) : F :=
  hatG x + α * hatH x

/-- Substituting $\hat{h}(x)$ into $\hat{f}(x) = \hat{g}(x) + \alpha \hat{h}(x)$ (lines 414–415)
yields the closed-form decomposition
$$\hat{f}(x) = (1 - \alpha^2) \hat{g}(x)
  + \alpha \cdot b_2(a_2 x^3 - a_4 x^2 + a_6) \cdot p_2(\varepsilon, x).$$ -/
theorem onlineR2HatF_eq (a₂ a₄ a₆ ε α : F) (b₂ hatG : F → F) (p₂ : F → F → F) (x : F) :
    onlineR2HatF α hatG (onlineR2HatH a₂ a₄ a₆ ε α b₂ hatG p₂) x =
      (1 - α ^ 2) * hatG x + α * b₂ (a₂ * x ^ 3 - a₄ * x ^ 2 + a₆) * p₂ ε x := by
  simp only [onlineR2HatF, onlineR2HatH]
  ring

/-- Updated masking polynomial
$b_1'(x) = b_1(x) \cdot A(x) + \sum_{k \in K} \hat{t}(k) p_1(x + \tau)$
(Section 5.2.2, line 421). -/
def onlineR2B1Prime (K : Finset F) (b₁ A hatT p₁ : F → F) (τ x : F) : F :=
  b₁ x * A x + ∑ k ∈ K, hatT k * p₁ (x + τ)

/-- Updated masking polynomial $b_2'(X) = (b_2(X) \cdot (B(X) - Q(X - \phi))) \bmod (X^n - 1)$
(Section 5.2.2, line 422, where $\phi$ is the third challenge sampled in line 411). -/
noncomputable def onlineR2B2Prime (b₂ B Q : F[X]) (φ : F) (n : ℕ) : F[X] :=
  (b₂ * (B - Q.comp (X - C φ))) %ₘ cyclotomicModulus n

/-- Round 3 sum-check claim $\sum_{m \in M} \hat{f}(m) = P_1(x, \tau, \epsilon)$
(Section 5.2.3, line 429). -/
def onlineR3SumCheck (M : Finset F) (hatF : F → F) (P₁ : F → F → F → F) (x τ ε : F) : Prop :=
  ∑ m ∈ M, hatF m = P₁ x τ ε

/-- Round 3 matrix-indexed polynomial $\hat{p}(X) \in \mathbb{F}[X]$ over a multiplicative
subgroup $\mathbb{M} \le \mathbb{F}^\times$ and index subgroup $\mathbb{H} \le \mathbb{F}^\times$
(Section 5.2.3, line 434):
$$\hat{p}(X) = \sum_{m \in \mathbb{M}} \left(h'(m) + \alpha \cdot h''(m)\right)
  \cdot \Delta_{\mathrm{row}(m)}^{\mathbb{H}}(x) \cdot \Delta_{\mathrm{col}(m)}^{\mathbb{H}}(x)
  \cdot \Delta_m^{\mathbb{M}}(X).$$ -/
noncomputable def onlineR3HatP
    (H MSub : Subgroup Fˣ) [Fintype H] [Fintype MSub]
    (hPrime hDoublePrime : F → F) (row col : Fˣ → Fˣ) (α x : F) : F[X] :=
  ∑ m ∈ subgroupNodes MSub,
    C ((hPrime (m : F) + α * hDoublePrime (m : F)) *
        (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x) *
      subgroupLagrangeBasis MSub m

/-- **Round 3 Evaluation Collapse of $\hat{p}(X)$** (Section 5.2.3, lines 434–440): for every
$m \in \mathbb{M}$, evaluating $\hat{p}(X)$ at $X = m$ collapses the sum over $\mathbb{M}$ via the
Lagrange Kronecker delta property $\Delta_{m'}^{\mathbb{M}}(m) = \delta_{m', m}$ to
$$\hat{p}(m) = \left(h'(m) + \alpha \cdot h''(m)\right)
  \cdot \Delta_{\mathrm{row}(m)}^{\mathbb{H}}(x)
  \cdot \Delta_{\mathrm{col}(m)}^{\mathbb{H}}(x).$$ -/
theorem eval_onlineR3HatP_of_mem
    (H MSub : Subgroup Fˣ) [Fintype H] [Fintype MSub]
    (hPrime hDoublePrime : F → F) (row col : Fˣ → Fˣ) (α x : F)
    {m : Fˣ} (hm : m ∈ MSub) :
    (onlineR3HatP H MSub hPrime hDoublePrime row col α x).eval (m : F) =
      (hPrime (m : F) + α * hDoublePrime (m : F)) *
        (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x := by
  classical
  have hmem : m ∈ subgroupNodes MSub := mem_subgroupNodes.mpr hm
  rw [onlineR3HatP, eval_finsetSum, ← Finset.add_sum_erase _ _ hmem]
  simp only [eval_mul, eval_C, eval_subgroupLagrangeBasis_self MSub hm, mul_one]
  suffices hzero :
      ∑ m' ∈ (subgroupNodes MSub).erase m,
        (hPrime (m' : F) + α * hDoublePrime (m' : F)) *
          (subgroupLagrangeBasis H (row m')).eval x * (subgroupLagrangeBasis H (col m')).eval x *
          (subgroupLagrangeBasis MSub m').eval (m : F) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun m' hm' ↦ ?_
  rcases Finset.mem_erase.mp hm' with ⟨hne, _⟩
  rw [eval_subgroupLagrangeBasis_of_ne MSub hne hm, mul_zero]

/-- Characterization of when $\hat{p}(m)$ matches the $\epsilon$-weighted expression printed in
line 440: for $m \in \mathbb{M}$, the two expressions agree if and only if
$(\alpha - \epsilon) \cdot h''(m) \cdot \Delta_{\mathrm{row}(m)}^{\mathbb{H}}(x) \cdot
\Delta_{\mathrm{col}(m)}^{\mathbb{H}}(x) = 0$. -/
theorem eval_onlineR3HatP_eq_eps_form_iff
    (H MSub : Subgroup Fˣ) [Fintype H] [Fintype MSub]
    (hPrime hDoublePrime : F → F) (row col : Fˣ → Fˣ) (α ε x : F)
    {m : Fˣ} (hm : m ∈ MSub) :
    (onlineR3HatP H MSub hPrime hDoublePrime row col α x).eval (m : F) =
      (hPrime (m : F) + ε * hDoublePrime (m : F)) *
        (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x ↔
      (α - ε) * hDoublePrime (m : F) *
        (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x =
          0 := by
  rw [eval_onlineR3HatP_of_mem H MSub hPrime hDoublePrime row col α x hm]
  constructor
  · intro h
    calc
      (α - ε) * hDoublePrime (m : F) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x =
        (hPrime (m : F) + α * hDoublePrime (m : F)) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x -
        (hPrime (m : F) + ε * hDoublePrime (m : F)) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x := by
            ring
      _ = 0 := sub_eq_zero.mpr h
  · intro h
    calc
      (hPrime (m : F) + α * hDoublePrime (m : F)) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x =
        (hPrime (m : F) + ε * hDoublePrime (m : F)) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x +
        (α - ε) * hDoublePrime (m : F) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x := by
            ring
      _ = (hPrime (m : F) + ε * hDoublePrime (m : F)) *
          (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x := by
        rw [h, add_zero]

/-- **Counterexample to Unconditional $\alpha$–$\epsilon$ Interchange in $\hat{p}(m)$**
(Section 5.2.3, lines 434 and 440; see `README.md`, `## Formalization Notes` Item 4): on the trivial
subgroup $\mathbb{H} = \mathbb{M} = \{1\} \le \mathbb{Q}^\times$ with $h'(1) = 0$, $h''(1) = 1$,
$\mathrm{row}(m) = \mathrm{col}(m) = 1$, $\alpha = 1$, $\epsilon = 2$, and $x = 1$, we have
$\hat{p}(1) = 1 \neq 2 = (h'(1) + \epsilon h''(1)) \Delta_1(1) \Delta_1(1)$. -/
theorem onlineR3HatP_alpha_eps_discrepancy_counterexample :
    (onlineR3HatP (⊥ : Subgroup ℚˣ) (⊥ : Subgroup ℚˣ) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 1) 1 ((1 : ℚˣ) : ℚ)).eval ((1 : ℚˣ) : ℚ) ≠
      ((0 : ℚ) + 2 * 1) *
        (subgroupLagrangeBasis (⊥ : Subgroup ℚˣ) 1).eval ((1 : ℚˣ) : ℚ) *
        (subgroupLagrangeBasis (⊥ : Subgroup ℚˣ) 1).eval ((1 : ℚˣ) : ℚ) := by
  have h1 : (1 : ℚˣ) ∈ (⊥ : Subgroup ℚˣ) := Subgroup.one_mem ⊥
  rw [eval_onlineR3HatP_of_mem ⊥ ⊥ _ _ _ _ 1 ((1 : ℚˣ) : ℚ) h1,
    eval_subgroupLagrangeBasis_self ⊥ h1]
  norm_num

/-- Round 3 rational relation $r_1(x) = \frac{\tau |M| r_3(x)}{x^\sigma}$
(Section 5.2.3, line 445). -/
def onlineR3R1 (τ cardM : F) (r₃ : F → F) (σ : ℕ) (x : F) : F :=
  (τ * cardM * r₃ x) / (x ^ σ)

/-- Round 3 first consistency relation at $m \in \mathbb{M}$ (Section 5.2.3, lines 450–451). -/
noncomputable def onlineR3Eq1 (H : Subgroup Fˣ) [Fintype H]
    (r₁ hPrime hDoublePrime Q₃ : F → F) (row col : Fˣ → Fˣ)
    (n x y α Q₄M₁ Q₄M₂ : F) (m : Fˣ) : Prop :=
  n ^ 2 * r₁ (m : F) * (x - Q₄M₁) * (y - Q₃ (m : F)) =
    (hPrime (m : F) + α * hDoublePrime (m : F)) * Q₄M₂ * Q₃ (m : F) *
      (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x

/-- Round 3 second consistency relation at $m \in \mathbb{M}$ (Section 5.2.3, lines 456–457). -/
noncomputable def onlineR3Eq2 (H : Subgroup Fˣ) [Fintype H]
    (r₃ Q₂ Q₃ Q₄ : F → F) (row col : Fˣ → Fˣ)
    (n x y ε τ cardM₁ Q₁M₁ Q₁M₂ : F) (m : Fˣ) : Prop :=
  ((m : F) * r₃ (m : F) + ε / cardM₁) * n ^ 2 *
      (x * y + Q₂ (m : F) - x * Q₃ (m : F) - y * Q₄ (m : F)) -
    (Q₁M₁ + τ * Q₁M₂) *
      (subgroupLagrangeBasis H (row m)).eval x * (subgroupLagrangeBasis H (col m)).eval x = 0

/-- Round 3 auxiliary polynomial $T(X) \in \mathbb{F}[X]$ (Section 5.2.3, lines 462–464):
$$T(X) = |M| \cdot n^4 \cdot \left(x^4 + Q_2(X) - x^3 Q_3(X) - x^2 Q_4(X)\right)
  - \left(Q_1(X) + \alpha C_s(X)\right) Z_{\mathbb{H}}(x) Z_{\mathbb{H}}(y)
  + r_3(X) \cdot n^2 \cdot \left(x y X + Q_2'(X) - x^3 Q_3'(X) - x^2 Q_4'(X)\right).$$ -/
noncomputable def onlineR3AuxPolyT (H : Subgroup Fˣ) [Fintype H]
    (Q₁ Q₂ Q₃ Q₄ Cs r₃ : F[X]) (cardM n α x y : F) : F[X] :=
  C (cardM * n ^ 4) * (C (x ^ 4) + Q₂ - C (x ^ 3) * Q₃ - C (x ^ 2) * Q₄) -
    (Q₁ + C α * Cs) * C ((vanishingPoly H).eval x * (vanishingPoly H).eval y) +
    r₃ * C (n ^ 2) *
      (C (x * y) * X + Q₂.derivative - C (x ^ 3) * Q₃.derivative - C (x ^ 2) * Q₄.derivative)

/-- Round 3 quotient polynomial $r_2(X) := T(X) / Z_{\mathbb{M}}(X)$
(Section 5.2.3, line 470). -/
noncomputable def onlineR3QuotientR2 (MSub : Subgroup Fˣ) [Fintype MSub] (T : F[X]) : F[X] :=
  T / vanishingPoly MSub

/-- Divisibility criterion for the subgroup vanishing polynomial $Z_{\mathbb{M}}(X)$:
$Z_{\mathbb{M}}(X)$ divides $T(X)$ in $\mathbb{F}[X]$ if and only if $T(m) = 0$ for every
$m \in \mathbb{M}$. -/
theorem vanishingPoly_dvd_iff_eval_eq_zero (MSub : Subgroup Fˣ) [Fintype MSub] (T : F[X]) :
    vanishingPoly MSub ∣ T ↔ ∀ m ∈ MSub, T.eval (m : F) = 0 := by
  rw [← nodal_subgroupNodes_eq_vanishingPoly, Lagrange.nodal]
  constructor
  · intro hdvd m hm
    have hfactor : X - C (m : F) ∣ ∏ h ∈ subgroupNodes MSub, (X - C (h : F)) :=
      Finset.dvd_prod_of_mem _ (mem_subgroupNodes.mpr hm)
    exact dvd_iff_isRoot.mp (dvd_trans hfactor hdvd)
  · intro hroots
    have hpairwise :
        ((subgroupNodes MSub : Set Fˣ)).Pairwise fun a b ↦
          IsCoprime (X - C (a : F)) (X - C (b : F)) := by
      intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (Ne.isUnit (sub_ne_zero.mpr (Units.ext.mt hab)))
    exact Finset.prod_dvd_of_coprime hpairwise fun m hm ↦
      dvd_iff_isRoot.mpr (hroots m (mem_subgroupNodes.mp hm))

/-- When $Z_{\mathbb{M}}(X)$ divides $T(X)$, the quotient polynomial
$r_2(X) = T(X) / Z_{\mathbb{M}}(X)$ satisfies $Z_{\mathbb{M}}(X) \cdot r_2(X) = T(X)$. -/
theorem vanishingPoly_mul_onlineR3QuotientR2
    (MSub : Subgroup Fˣ) [Fintype MSub] {T : F[X]} (hdvd : vanishingPoly MSub ∣ T) :
    vanishingPoly MSub * onlineR3QuotientR2 MSub T = T := by
  rcases hdvd with ⟨q, rfl⟩
  rw [onlineR3QuotientR2]
  have hne : vanishingPoly MSub ≠ 0 := by
    rw [← nodal_subgroupNodes_eq_vanishingPoly]
    exact Lagrange.nodal_ne_zero
  rw [mul_div_cancel_left₀ q hne]

/-- Degree bound for the Round 3 quotient polynomial $r_2(X) = T(X) / Z_{\mathbb{M}}(X)$
(Section 5.2.3, line 470): if $Z_{\mathbb{M}}(X) \mid T(X)$, $|\mathbb{M}| \ge 2$, and
$\deg T \le 2 |\mathbb{M}| - 2$, then $\deg r_2 \le |\mathbb{M}| - 2$. -/
theorem degree_onlineR3QuotientR2_le
    (MSub : Subgroup Fˣ) [Fintype MSub] {T : F[X]}
    (hdvd : vanishingPoly MSub ∣ T) (hcard : 2 ≤ Fintype.card MSub)
    (hdeg : T.natDegree ≤ 2 * Fintype.card MSub - 2) :
    (onlineR3QuotientR2 MSub T).natDegree ≤ Fintype.card MSub - 2 := by
  by_cases hT : T = 0
  · simp [hT, onlineR3QuotientR2]
  · have hmul := vanishingPoly_mul_onlineR3QuotientR2 MSub hdvd
    have hr2_ne : onlineR3QuotientR2 MSub T ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hT hmul.symm
    have hZ_ne : vanishingPoly MSub ≠ 0 := by
      rw [← nodal_subgroupNodes_eq_vanishingPoly]
      exact Lagrange.nodal_ne_zero
    have hZ_deg : (vanishingPoly MSub).natDegree = Fintype.card MSub := by
      rw [vanishingPoly_def, ← C_1]
      exact Polynomial.natDegree_X_pow_sub_C (R := F) (1 : F)
    have hsum : (vanishingPoly MSub).natDegree + (onlineR3QuotientR2 MSub T).natDegree =
        T.natDegree := by
      rw [← Polynomial.natDegree_mul hZ_ne hr2_ne, hmul]
    omega

end OnlinePhase

/-! ### Section 5.3: PIOP Decision Phase and Concrete LUMEN PIOP Instance -/

section DecisionPhase

variable {F : Type*} [Field F] (H : Subgroup Fˣ) [Fintype H]

/-- First decision phase polynomial check (Section 5.3, lines 478–480):
$$x \hat{s}(x) + \left(\hat{a}(x) \hat{r}(x) + \sum_{h \in \mathbb{H}} x^\alpha \Delta_h(x)\right)
  \left(\Lambda_{\mathbb{H}}(x, 1) + (\hat{b}(x) Z_{\mathbb{H}}(x) + 2 \hat{t}(x)) Q(\sigma)\right)
  + (\hat{b}(x) \Delta_{h_0}(x) + 1) \alpha \Lambda_{\mathbb{H}}(\tau, \epsilon)
  - Q_3'(x) \hat{p}(x).$$ -/
noncomputable def decisionCheck1
    (hatS hatA hatR hatB hatT Q Q₃Prime hatP : F → F)
    (h₀ : Fˣ) (α : ℕ) (σ τ ε x : F) : F :=
  x * hatS x +
    (hatA x * hatR x + ∑ h ∈ subgroupNodes H, x ^ α * (subgroupLagrangeBasis H h).eval x) *
      (subgroupBivariateLagrange H x 1 +
        (hatB x * (vanishingPoly H).eval x + 2 * hatT x) * Q σ) +
    (hatB x * (subgroupLagrangeBasis H h₀).eval x + 1) * (α : F) * subgroupBivariateLagrange H τ ε -
    Q₃Prime x * hatP x

/-- By the subgroup Lagrange partition of unity $\sum_{h \in \mathbb{H}} \Delta_h(x) = 1$, the sum
$\sum_{h \in \mathbb{H}} x^\alpha \cdot \Delta_h(x)$ in `decisionCheck1` simplifies identically to
$x^\alpha$. -/
theorem decisionCheck1_simplify_sum
    (hatS hatA hatR hatB hatT Q Q₃Prime hatP : F → F)
    (h₀ : Fˣ) (α : ℕ) (σ τ ε x : F) :
    decisionCheck1 H hatS hatA hatR hatB hatT Q Q₃Prime hatP h₀ α σ τ ε x =
      x * hatS x +
        (hatA x * hatR x + x ^ α) *
          (subgroupBivariateLagrange H x 1 +
            (hatB x * (vanishingPoly H).eval x + 2 * hatT x) * Q σ) +
        (hatB x * (subgroupLagrangeBasis H h₀).eval x +
          1) * (α : F) * subgroupBivariateLagrange H τ ε -
        Q₃Prime x * hatP x := by
  unfold decisionCheck1
  rw [← Finset.mul_sum, sum_eval_subgroupLagrangeBasis, mul_one]

/-- Second decision phase polynomial check (Section 5.3, lines 484–486):
$$\sigma (\tau^2 + 3\epsilon + 2)(x^3 y + Q_2(x) + x^3 Q_3(x) + x Q_4(x))
  - r_3(x) n^2 (x^2 Q_2'(x) + x Q_3'(x) + y Q_4'(x))
  - (Q_1(x) - \epsilon Q_1(x)) Z_{\mathbb{H}}(x) \Delta_{\mathrm{row}(m)}^{\mathbb{H}}(x)
  + r_2(x) \Delta_{\mathrm{col}(m)}^{\mathbb{H}}(x).$$ -/
noncomputable def decisionCheck2
    (Q₁ Q₂ Q₃ Q₄ Q₂Prime Q₃Prime Q₄Prime r₂ r₃ : F → F)
    (row col : Fˣ → Fˣ) (m : Fˣ) (n σ τ ε x y : F) : F :=
  σ * (τ ^ 2 + 3 * ε + 2) * (x ^ 3 * y + Q₂ x + x ^ 3 * Q₃ x + x * Q₄ x) -
    r₃ x * n ^ 2 * (x ^ 2 * Q₂Prime x + x * Q₃Prime x + y * Q₄Prime x) -
    (Q₁ x - ε * Q₁ x) * (vanishingPoly H).eval x * (subgroupLagrangeBasis H (row m)).eval x +
    r₂ x * (subgroupLagrangeBasis H (col m)).eval x

/-- Algebraic characterization of the second decision phase check `decisionCheck2 = 0`:
$r_2(x) \Delta_{\mathrm{col}(m)}^{\mathbb{H}}(x)$ balances the remaining challenge-weighted terms,
with $Q_1(x) - \epsilon Q_1(x) = (1 - \epsilon) Q_1(x)$. -/
theorem decisionCheck2_eq_zero_iff
    (Q₁ Q₂ Q₃ Q₄ Q₂Prime Q₃Prime Q₄Prime r₂ r₃ : F → F)
    (row col : Fˣ → Fˣ) (m : Fˣ) (n σ τ ε x y : F) :
    decisionCheck2 H Q₁ Q₂ Q₃ Q₄ Q₂Prime Q₃Prime Q₄Prime r₂ r₃ row col m n σ τ ε x y = 0 ↔
      r₂ x * (subgroupLagrangeBasis H (col m)).eval x =
        (1 - ε) * Q₁ x * (vanishingPoly H).eval x * (subgroupLagrangeBasis H (row m)).eval x +
          r₃ x * n ^ 2 * (x ^ 2 * Q₂Prime x + x * Q₃Prime x + y * Q₄Prime x) -
          σ * (τ ^ 2 + 3 * ε + 2) * (x ^ 3 * y + Q₂ x + x ^ 3 * Q₃ x + x * Q₄ x) := by
  constructor
  · intro h
    calc
      r₂ x * (subgroupLagrangeBasis H (col m)).eval x =
        decisionCheck2 H Q₁ Q₂ Q₃ Q₄ Q₂Prime Q₃Prime Q₄Prime r₂ r₃ row col m n σ τ ε x y +
          ((1 - ε) * Q₁ x * (vanishingPoly H).eval x * (subgroupLagrangeBasis H (row m)).eval x +
            r₃ x * n ^ 2 * (x ^ 2 * Q₂Prime x + x * Q₃Prime x + y * Q₄Prime x) -
            σ * (τ ^ 2 + 3 * ε + 2) * (x ^ 3 * y + Q₂ x + x ^ 3 * Q₃ x + x * Q₄ x)) := by
        unfold decisionCheck2
        ring
      _ = (1 - ε) * Q₁ x * (vanishingPoly H).eval x * (subgroupLagrangeBasis H (row m)).eval x +
          r₃ x * n ^ 2 * (x ^ 2 * Q₂Prime x + x * Q₃Prime x + y * Q₄Prime x) -
          σ * (τ ^ 2 + 3 * ε + 2) * (x ^ 3 * y + Q₂ x + x ^ 3 * Q₃ x + x * Q₄ x) := by
        rw [h, zero_add]
  · intro h
    unfold decisionCheck2
    rw [h]
    ring

end DecisionPhase

section Section5PIOP

/-- Public instance parameters for the Section 5 LUMEN PIOP (`main.tex`, lines 345–488). -/
structure LumenPIOPPublicInstance (F : Type*) [Field F] (α m n : ℕ) where
  /-- Index multiplicative subgroup $\mathbb{H} \le F^\times$. -/
  H : Subgroup Fˣ
  /-- Matrix-index multiplicative subgroup $\mathbb{M} \le F^\times$. -/
  MSub : Subgroup Fˣ
  /-- Finite type instance for $\mathbb{H}$. -/
  [fintypeH : Fintype H]
  /-- Finite type instance for $\mathbb{M}$. -/
  [fintypeMSub : Fintype MSub]
  /-- First $n \times n$ matrix $M_1$. -/
  M₁ : Matrix (Fin n) (Fin n) F
  /-- Second $n \times n$ matrix $M_2$. -/
  M₂ : Matrix (Fin n) (Fin n) F
  /-- Entrywise matrix norm bound $k$. -/
  k : ℝ
  /-- Base offline polynomial $h(X)$. -/
  h : F[X]
  /-- Auxiliary offline polynomial $h'(X)$. -/
  hPrime : F[X]
  /-- Derived offline polynomial $h''(X)$. -/
  hDoublePrime : F[X]
  /-- First universal-relation polynomial map $P_1$. -/
  P₁ : F → F
  /-- Second universal-relation polynomial map $P_2$. -/
  P₂ : F → F
  /-- First encoder polynomial $Q_1(X)$. -/
  Q₁ : F[X]
  /-- Second encoder polynomial $Q_2(X)$. -/
  Q₂ : F[X]
  /-- Third encoder polynomial $Q_3(X)$. -/
  Q₃ : F[X]
  /-- Fourth encoder polynomial $Q_4(X)$. -/
  Q₄ : F[X]
  /-- Auxiliary commitment polynomial $C_s(X)$. -/
  Cs : F[X]
  /-- First preprocessing oracle function $A$. -/
  A : F → F
  /-- Second preprocessing oracle function $B$. -/
  B : F → F
  /-- Witness masking polynomial evaluation $p_1$. -/
  p₁ : F → F
  /-- Witness polynomial evaluation $p_2$. -/
  p₂ : F → F
  /-- Auxiliary commitment polynomial evaluation $q$. -/
  q : F → F
  /-- Row index selector $\mathrm{row} : F^\times \to F^\times$. -/
  row : Fˣ → Fˣ
  /-- Column index selector $\mathrm{col} : F^\times \to F^\times$. -/
  col : Fˣ → Fˣ
  /-- Base subgroup element $h_0 \in F^\times$. -/
  h₀ : Fˣ
  /-- Base matrix-index element $m_0 \in F^\times$. -/
  m₀ : Fˣ
  /-- Finite evaluation domain $K \subseteq F$. -/
  KSet : Finset F
  /-- Verifier challenge $\sigma$. -/
  σ : F
  /-- Verifier challenge $\tau$. -/
  τ : F
  /-- Verifier challenge $\epsilon$. -/
  ε : F
  /-- Evaluation point $y$. -/
  y : F

/-- Prover auxiliary polynomials and sampled scalars for Section 5.2 (`main.tex`, lines 399–480). -/
@[ext]
structure LumenPIOPProverSecrets (F : Type*) [Field F] where
  /-- Round 3 prover polynomial $r_3(X)$. -/
  r₃ : F[X]
  /-- Round 1 scalar $a_1$. -/
  a₁ : F
  /-- Round 1 scalar $a_2$. -/
  a₂ : F
  /-- Round 1 scalar $a_3$. -/
  a₃ : F
  /-- Round 1 scalar $a_4$. -/
  a₄ : F
  /-- Round 1 scalar $a_5$. -/
  a₅ : F
  /-- Round 1 scalar $a_6$. -/
  a₆ : F
  /-- Round 1 masking oracle $b_1$. -/
  b₁ : F → F
  /-- Round 1 masking oracle $b_2$. -/
  b₂ : F → F
  /-- Decision phase prover polynomial $\hat{a}$. -/
  hatA : F → F
  /-- Decision phase prover polynomial $\hat{b}$. -/
  hatB : F → F
  /-- Auxiliary trivariate polynomial $P_{13}$. -/
  P₁₃ : F → F → F → F

/-- Prover transcript at challenge $x_0$, bundling $(\hat{s}(x_0), r_2(x_0))$ with the Round 1
and Round 3 oracle evaluations queried in Section 5.3. -/
@[ext]
structure LumenPIOPTranscript (F : Type*) where
  /-- Prover response pair $(\hat{s}(x_0), r_2(x_0))$. -/
  response : F × F
  /-- Evaluation $\hat{a}(x_0)$. -/
  hatAVal : F
  /-- Evaluation $\hat{r}(x_0)$. -/
  hatRVal : F
  /-- Evaluation $\hat{b}(x_0)$. -/
  hatBVal : F
  /-- Evaluation $\hat{t}(x_0)$. -/
  hatTVal : F
  /-- Evaluation $r_3(x_0)$. -/
  r₃Val : F

/-- Pointwise evaluation of $Q(x) = \prod_{k \in K} (P_1(k + 1) - P_2(k^2 - x))$ on `inst`. -/
def lumenOfflineQEval {F : Type*} [Field F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (x : F) : F :=
  ∏ k ∈ inst.KSet, (inst.P₁ (k + 1) - inst.P₂ (k ^ 2 - x))

theorem lumenOfflineQEval_def {F : Type*} [Field F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (x : F) :
    lumenOfflineQEval inst x =
      ∏ k ∈ inst.KSet, (inst.P₁ (k + 1) - inst.P₂ (k ^ 2 - x)) :=
  rfl

/-- Genuine Section 5.1 universal relation (`main.tex`, lines 345–356). -/
def IsUniversalRelationWitness {F : Type*} [Field F] [Norm F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) : Prop :=
  ∃ (Q : F[X]) (k₀ : ℕ),
    0 < k₀ ∧ inst.k = (k₀ : ℝ) ∧
    (∀ x : F, Q.eval x = lumenOfflineQEval inst x) ∧
    inst.hDoublePrime = offlinePolyHDoublePrime Q inst.h inst.hPrime (k₀ : F) ∧
    (∀ x₀ : F,
      offlineUniversalMatrixRelation inst.KSet inst.M₁ inst.M₂
        inst.h inst.hPrime inst.hDoublePrime Q x₀ = 0) ∧
    inst.h.natDegree < α ∧ inst.hPrime.natDegree < α ∧ inst.hDoublePrime.natDegree < α ∧
    (∀ i j : Fin n, ‖inst.M₁ i j‖ ≤ inst.k ∧ ‖inst.M₂ i j‖ ≤ inst.k)

/-- Honest Section 5.2 prover response pair $(\hat{s}(x_0), r_2(x_0))$ at challenge $x_0 \in F$
(`main.tex`, lines 402 and 462–470). -/
noncomputable def lumenPIOPHonestProver {F : Type*} [Field F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (sec : LumenPIOPProverSecrets F) (x₀ : F) :
    F × F :=
  let _ := inst.fintypeH
  let _ := inst.fintypeMSub
  let hatSVal :=
    onlineR1HatS inst.KSet α sec.a₃ sec.a₄ (fun z ↦ inst.hPrime.eval z) inst.p₁ inst.q
      (inst.m₀ : F) (n : F) m x₀
  let T :=
    onlineR3AuxPolyT inst.H inst.Q₁ inst.Q₂ inst.Q₃ inst.Q₄ inst.Cs sec.r₃
      (Fintype.card inst.MSub : F) (n : F) (α : F) x₀ inst.y
  (hatSVal, (onlineR3QuotientR2 inst.MSub T).eval x₀)

/-- Full Section 5.2 honest prover transcript at $x_0 \in F$ (`main.tex`, lines 401–470). -/
noncomputable def lumenPIOPHonestTranscript {F : Type*} [Field F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (sec : LumenPIOPProverSecrets F) (x₀ : F) :
    LumenPIOPTranscript F :=
  let QFn := lumenOfflineQEval inst
  let fFn := fun z ↦ (∑ k ∈ inst.KSet, inst.h.eval k) * QFn z + inst.hPrime.eval z * (n : F)
  let hatRFn := fun z ↦
    onlineR1HatR α sec.a₁ sec.a₂ QFn (fun i ↦ inst.p₂ (i : F)) (fun i ↦ fFn (i : F)) z
  let hatSFn := fun z ↦
    onlineR1HatS inst.KSet α sec.a₃ sec.a₄ (fun w ↦ inst.hPrime.eval w) inst.p₁ inst.q
      (inst.m₀ : F) (n : F) m z
  let hatTFn := fun z ↦
    onlineR1HatT sec.a₄ sec.a₆ (fun w ↦ inst.hDoublePrime.eval w) hatRFn hatSFn z
  { response := lumenPIOPHonestProver inst sec x₀, hatAVal := sec.hatA x₀
    hatRVal := hatRFn x₀, hatBVal := sec.hatB x₀, hatTVal := hatTFn x₀
    r₃Val := sec.r₃.eval x₀ }

theorem lumenPIOPHonestTranscript_hatRVal {F : Type*} [Field F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (sec : LumenPIOPProverSecrets F) (x₀ : F) :
    (lumenPIOPHonestTranscript inst sec x₀).hatRVal =
      onlineR1HatR α sec.a₁ sec.a₂ (lumenOfflineQEval inst) (fun i ↦ inst.p₂ (i : F))
        (fun i ↦ (∑ k ∈ inst.KSet, inst.h.eval k) * lumenOfflineQEval inst (i : F) +
          inst.hPrime.eval (i : F) * (n : F)) x₀ :=
  rfl

/-- Section 5.3 Decision Phase vanishing predicate (`decisionCheck1 = 0 ∧ decisionCheck2 = 0`)
at challenge $x_0 \in F$ (`main.tex`, lines 478–486). -/
@[reducible] noncomputable def lumenPIOPDecisionChecks {F : Type*} [Field F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (x₀ : F) (tr : LumenPIOPTranscript F) : Prop :=
  let _ := inst.fintypeH
  let _ := inst.fintypeMSub
  let hatP :=
    onlineR3HatP inst.H inst.MSub (fun z ↦ inst.hPrime.eval z)
      (fun z ↦ inst.hDoublePrime.eval z) inst.row inst.col (α : F) x₀
  decisionCheck1 inst.H (fun _ ↦ tr.response.1) (fun _ ↦ tr.hatAVal) (fun _ ↦ tr.hatRVal)
      (fun _ ↦ tr.hatBVal) (fun _ ↦ tr.hatTVal) (lumenOfflineQEval inst)
      (fun z ↦ inst.Q₃.derivative.eval z) (fun z ↦ hatP.eval z)
      inst.h₀ α inst.σ inst.τ inst.ε x₀ = 0 ∧
    decisionCheck2 inst.H (fun z ↦ inst.Q₁.eval z) (fun z ↦ inst.Q₂.eval z)
      (fun z ↦ inst.Q₃.eval z) (fun z ↦ inst.Q₄.eval z) (fun z ↦ inst.Q₂.derivative.eval z)
      (fun z ↦ inst.Q₃.derivative.eval z) (fun z ↦ inst.Q₄.derivative.eval z)
      (fun _ ↦ tr.response.2) (fun _ ↦ tr.r₃Val)
      inst.row inst.col inst.m₀ (n : F) inst.σ inst.τ inst.ε x₀ inst.y = 0

/-- Section 5.3 Decision Phase verifier (`main.tex`, lines 478–486). -/
noncomputable def lumenPIOPVerifier {F : Type*} [Field F] [DecidableEq F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (x₀ : F) (tr : LumenPIOPTranscript F) : Bool :=
  decide (lumenPIOPDecisionChecks inst x₀ tr)

/-- Characterization of acceptance by `lumenPIOPVerifier`. -/
theorem lumenPIOPVerifier_eq_true_iff {F : Type*} [Field F] [DecidableEq F] {α m n : ℕ}
    (inst : LumenPIOPPublicInstance F α m n) (x₀ : F) (tr : LumenPIOPTranscript F) :
    lumenPIOPVerifier inst x₀ tr = true ↔ lumenPIOPDecisionChecks inst x₀ tr := by
  simp [lumenPIOPVerifier]

/-- Concrete Section 5 LUMEN PIOP (`main.tex`, lines 345–488), coupling `IsUniversalRelationWitness`
with `lumenPIOPHonestTranscript` and `lumenPIOPVerifier`. -/
noncomputable def lumenPIOPProtocol (F : Type*) [Field F] [Norm F] [DecidableEq F]
    (α m n : ℕ) :
    InteractiveOracleProof (LumenPIOPPublicInstance F α m n) (LumenPIOPProverSecrets F) F
      (LumenPIOPTranscript F) where
  relation inst _ := IsUniversalRelationWitness inst
  prover := lumenPIOPHonestTranscript
  verifier := lumenPIOPVerifier

@[simp]
theorem lumenPIOPProtocol_relation {F : Type*} [Field F] [Norm F] [DecidableEq F]
    (α m n : ℕ) (inst : LumenPIOPPublicInstance F α m n) (sec : LumenPIOPProverSecrets F) :
    (lumenPIOPProtocol F α m n).relation inst sec = IsUniversalRelationWitness inst :=
  rfl

@[simp]
theorem lumenPIOPProtocol_prover {F : Type*} [Field F] [Norm F] [DecidableEq F]
    (α m n : ℕ) (inst : LumenPIOPPublicInstance F α m n) (sec : LumenPIOPProverSecrets F)
    (x₀ : F) :
    (lumenPIOPProtocol F α m n).prover inst sec x₀ = lumenPIOPHonestTranscript inst sec x₀ :=
  rfl

@[simp]
theorem lumenPIOPProtocol_verifier {F : Type*} [Field F] [Norm F] [DecidableEq F]
    (α m n : ℕ) (inst : LumenPIOPPublicInstance F α m n) (x₀ : F)
    (tr : LumenPIOPTranscript F) :
    (lumenPIOPProtocol F α m n).verifier inst x₀ tr = lumenPIOPVerifier inst x₀ tr :=
  rfl

/-- Non-vacuity witness for `IsUniversalRelationWitness` over $\mathbb{Q}$ with
$\alpha = m = n = 2$, order-$2$ subgroup $\{1, -1\} \le \mathbb{Q}^\times$, non-diagonal nonzero
matrices $M_1, M_2$, norm bound $k = 4$, $K = \{0, 1\}$, and nonzero polynomials $h, h', h''$. -/
theorem lumenPIOP_universalRelation_nonempty :
    ∃ (inst : LumenPIOPPublicInstance ℚ 2 2 2),
      let _ := inst.fintypeH
      let _ := inst.fintypeMSub
      1 < Fintype.card inst.H ∧ 1 < Fintype.card inst.MSub ∧
        inst.M₁ ≠ 0 ∧ inst.M₂ ≠ 0 ∧ inst.h ≠ 0 ∧ inst.hPrime ≠ 0 ∧
        inst.hDoublePrime ≠ 0 ∧ IsUniversalRelationWitness inst := by
  let H : Subgroup ℚˣ :=
    { carrier := {1, -1}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := by simp
      inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hneNeg : (-1 : ℚˣ) ≠ 1 := by decide
  let e : H ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = 1)
      invFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hneNeg]
      right_inv := fun b ↦ by cases b <;> simp [hneNeg] }
  let instFintypeH : Fintype H := Fintype.ofEquiv Bool e.symm
  have hcardH : @Fintype.card H instFintypeH = 2 := by
    rw [Fintype.card_congr e, Fintype.card_bool]
  let M₁ : Matrix (Fin 2) (Fin 2) ℚ := !![4, 4; 0, 4]
  let M₂ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
  let inst : LumenPIOPPublicInstance ℚ 2 2 2 :=
    { H := H, fintypeH := instFintypeH, MSub := H, fintypeMSub := instFintypeH
      M₁ := M₁, M₂ := M₂, k := 4, h := C 2, hPrime := C 1, hDoublePrime := C (5 / 3)
      P₁ := fun z ↦ -(2 / 3) * z + 10 / 3, P₂ := fun _ ↦ 1
      Q₁ := 0, Q₂ := 0, Q₃ := 0, Q₄ := 0, Cs := 0
      A := fun _ ↦ 0, B := fun _ ↦ 0, p₁ := fun _ ↦ 0, p₂ := fun _ ↦ 0, q := fun _ ↦ 0
      row := fun _ ↦ 1, col := fun _ ↦ 1, h₀ := 1, m₀ := 1, KSet := {(0 : ℚ), 1}
      σ := 1, τ := 1, ε := 1, y := 1 }
  have h01 : (0 : ℚ) ∉ ({(1 : ℚ)} : Finset ℚ) := by norm_num
  have hM₁ : inst.M₁ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h0
    norm_num [inst, M₁] at h00
  have hM₂ : inst.M₂ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h0
    norm_num [inst, M₂] at h00
  refine ⟨inst, by change 1 < @Fintype.card H instFintypeH; omega,
    by change 1 < @Fintype.card H instFintypeH; omega, hM₁, hM₂,
    C_ne_zero.mpr (by norm_num), C_ne_zero.mpr (by norm_num), C_ne_zero.mpr (by norm_num),
    ⟨C (5 / 3), 4, by decide, by norm_num [inst], ?_, ?_, ?_, by simp [inst], by simp [inst],
      by simp [inst], ?_⟩⟩
  · intro x
    simp only [eval_C, lumenOfflineQEval, inst, Finset.prod_insert h01, Finset.prod_singleton]
    norm_num
  · simp only [offlinePolyHDoublePrime, inst, ← C_1, ← C_mul, ← C_sub, ← C_add]
    congr 1; norm_num
  · intro x₀; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [offlineUniversalMatrixRelation, inst, M₁, M₂, Finset.sum_insert h01] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inst, M₁, M₂, ← Rat.norm_cast_real]

local instance instFactPrimeFiveProto : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenProto : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Local canonical integer-representative norm `x ↦ (x.val : ℝ)` on `ZMod p` for finite-field
witnesses. -/
local instance instNormZModProto (p : ℕ) : Norm (ZMod p) := ⟨fun x ↦ (x.val : ℝ)⟩

/-- Finite-field standing-hypothesis non-vacuity witness for `IsUniversalRelationWitness` over
$\mathbb{F}_5$ (`ZMod 5`) with $\alpha = m = n = 2$, order-$2$ subgroup
$\mathbb{H} = \mathbb{M} = \{1, -1\} \le \mathbb{F}_5^\times$, `(Fintype.card H : ZMod 5) ≠ 0`,
nonzero matrices $M_1, M_2$, norm bound $k = 4$, $K = \{0, 1\}$, and nonzero $h, h', h''$. -/
theorem lumenPIOP_universalRelation_finiteField_nonempty :
    ∃ (inst : LumenPIOPPublicInstance (ZMod 5) 2 2 2),
      let _ := inst.fintypeH
      let _ := inst.fintypeMSub
      1 < Fintype.card inst.H ∧ 2 ≤ Fintype.card inst.MSub ∧
        (Fintype.card inst.H : ZMod 5) ≠ 0 ∧
        inst.M₁ ≠ 0 ∧ inst.M₂ ≠ 0 ∧ inst.h ≠ 0 ∧ inst.hPrime ≠ 0 ∧
        inst.hDoublePrime ≠ 0 ∧ IsUniversalRelationWitness inst := by
  let H : Subgroup (ZMod 5)ˣ :=
    { carrier := {1, -1}, mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := by simp, inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hneNeg : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
  let e : H ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = 1)
      invFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hneNeg]
      right_inv := fun b ↦ by cases b <;> simp [hneNeg] }
  let instFintypeH : Fintype H := Fintype.ofEquiv Bool e.symm
  have hcardH : @Fintype.card H instFintypeH = 2 := by
    rw [Fintype.card_congr e, Fintype.card_bool]
  let M₁ : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 4; 0, 1]
  let M₂ : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 2; 0, 1]
  let inst : LumenPIOPPublicInstance (ZMod 5) 2 2 2 :=
    { H := H, fintypeH := instFintypeH, MSub := H, fintypeMSub := instFintypeH
      M₁ := M₁, M₂ := M₂, k := 4, h := C 1, hPrime := C 1, hDoublePrime := C 3
      P₁ := fun z ↦ z, P₂ := fun _ ↦ 0
      Q₁ := 0, Q₂ := 0, Q₃ := 0, Q₄ := 0, Cs := 0
      A := fun _ ↦ 0, B := fun _ ↦ 0, p₁ := fun _ ↦ 0, p₂ := fun _ ↦ 0, q := fun _ ↦ 0
      row := fun _ ↦ 1, col := fun _ ↦ 1, h₀ := 1, m₀ := 1, KSet := {(0 : ZMod 5), 1}
      σ := 1, τ := 1, ε := 2, y := 1 }
  have h01 : (0 : ZMod 5) ∉ ({(1 : ZMod 5)} : Finset (ZMod 5)) := by decide
  have hM₁ : inst.M₁ ≠ 0 := fun h0 ↦ by
    have h00 : M₁ 0 0 = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 0) h0
    dsimp [M₁] at h00; revert h00; decide
  have hM₂ : inst.M₂ ≠ 0 := fun h0 ↦ by
    have h00 : M₂ 0 0 = 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 0) h0
    dsimp [M₂] at h00; revert h00; decide
  have hVal4 : ∀ x : ZMod 5, (x.val : ℝ) ≤ 4 := fun x ↦ by
    exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt x)
  refine ⟨inst, by change 1 < @Fintype.card H instFintypeH; omega,
    by change 2 ≤ @Fintype.card H instFintypeH; omega, ?_, hM₁, hM₂,
    C_ne_zero.mpr (by decide), C_ne_zero.mpr (by decide), C_ne_zero.mpr (by decide),
    ⟨(2 : (ZMod 5)[X]), 4, by decide, by norm_num [inst], ?_, ?_, ?_, by simp [inst],
      by simp [inst], by simp [inst], fun i j ↦ ⟨hVal4 _, hVal4 _⟩⟩⟩
  · change ((@Fintype.card H instFintypeH : ℕ) : ZMod 5) ≠ 0; rw [hcardH]; decide
  · intro x
    change (C (2 : ZMod 5)).eval x =
      ∏ k ∈ ({(0 : ZMod 5), 1} : Finset (ZMod 5)), (inst.P₁ (k + 1) - inst.P₂ (k ^ 2 - x))
    rw [Finset.prod_insert h01, Finset.prod_singleton, eval_C]
    dsimp [inst]; ring
  · change (C (3 : ZMod 5) : (ZMod 5)[X]) = 1 - C (2 : ZMod 5) * C 1 + C ((4 : ℕ) : ZMod 5) * C 1
    simp only [← C_1, ← C_mul, ← C_sub, ← C_add]
    exact congrArg C (by decide)
  · intro x₀; ext i j
    change (C (1 : ZMod 5)).eval x₀ * M₁ i j -
        ((C (1 : ZMod 5)).eval x₀ * (C (3 : ZMod 5)).eval x₀) *
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j +
        ∑ k ∈ ({(0 : ZMod 5), 1} : Finset (ZMod 5)), (C (1 : ZMod 5)).eval k *
          ((C (2 : ZMod 5)).eval x₀ * (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j -
            (C (1 : ZMod 5)).eval k * M₂ i j) = 0
    rw [Finset.sum_insert h01, Finset.sum_singleton]
    simp only [eval_C, map_one, eval_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [M₁, M₂] <;> ring

end Section5PIOP

end Papers.arxiv_2312_14159

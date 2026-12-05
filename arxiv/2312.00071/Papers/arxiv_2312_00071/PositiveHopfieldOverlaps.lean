module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.DualDerivatives
public import Papers.arxiv_2312_00071.BinaryOverlapBounds

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Positive Hopfield Replica Overlaps, `Φ` Operators, and Exact Gaussian Tilt (Sec. 3.1.2)

Under standard Lean axioms, this module formalizes Section 3.1.2 (`hopflrdt.tex:1440–1601`) and
the negative-`γSq` sign-adjusted counterpart (`hopflrdt.tex:2048`) of Stojnic (*Studying Hopfield
models via fully lifted random duality theory*, `arXiv:2312.00071v1`), building on the binary
cascade operators (`barXOpt`, `zetaBinSeq`, `phiOpBin`, `ovlpPKernel`, `ovlpPFormula`, and their
normalization and `[0, 1]` bounds) exported by `BinaryCascadeOperators`, the `r = 2` binary
overlap bounds exported by `BinaryOverlapBounds`, and the `p_k`/`q_k`/`c_k` derivatives exported
by `DualDerivatives`:

1. **Discrete finite-system overlap definitions (`eq:thm3eq2`–`eq:thm3eq5`)**:
   `discreteD0`, `discreteA`, `discreteC`, `discreteZ`, `discreteZetaSeq` (with
   `discreteZetaSeq_pos`), `discretePhiOp` (with `discretePhiOp_one`), `discreteGamma0` (with
   `discreteGamma0_sum_eq_one`), `discreteGamma01`, `discreteGamma02`, `discreteGammaK`,
   `discreteOverlapX`, and `discreteOverlapY`.
2. **Spherical/joint single-coordinate cascade and `r = 3` (`eq:thm3eq6`–`eq:ovlpeq2`)**:
   `barYOpt`, `zetaSphSeq`, `phiOpBinProd`, `phiOpSph`, repaired `ovlpQKernel`/`ovlpQFormula`,
   literal `ovlpQRawKernel`/`ovlpQRawPaper`, and `r = 3` (`d = 2`) overlap identities
   (`ovlpPFormula_r3_p2`, `ovlpPFormula_r3_p3`, `ovlpQFormula_r3_q2`, `ovlpQFormula_r3_q3`,
   `eq:thm3eq7`–`eq:thm3eq8a1`).
3. **Exact Gaussian tilt theorem (`eq:ovlpeq2` ↔ `∂barψ_{rd}/∂p = 0`)**:
   1D quadratic-Gaussian tilt moments across `θ > 0` and `θ < 0`, inductive `d`-level closed form
   `ovlpQFormula_eq_thetaSeq`, and exact stationarity equivalences
   `barPsiRdPDeriv_eq_zero_iff_ovlpQFormula` (`s = 1`) and
   `barPsiRdPDeriv_neg_eq_zero_iff_ovlpQFormula` (`s = -1`).
4. **Erratum #2 (`erratum_eq_ovlpeq2_counterexample`)**:
   explicit genuine-carrier counterexample showing literal `eq:ovlpeq2` (`ovlpQRawPaper`)
   evaluates `q̂_3` to `1 / 16` whereas repaired `ovlpQFormula` evaluates to `4 / 25`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Discrete finite-system overlap definitions (`eq:thm3eq2`–`eq:thm3eq5`) -/

/-- Discrete bilinear observable `D_0^{(i₁, i₂)}` (`eq:thm3eq2`). -/
@[expose] def discreteD0 {d m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, y i * (∑ k : Fin (d + 1), b k * u k i) +
    ∑ j : Fin n, (∑ k : Fin (d + 1), c k * h k j) * x j

lemma discreteD0_def {d m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (b c : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) :
    discreteD0 x y b c u h = ∑ i : Fin m, y i * (∑ k : Fin (d + 1), b k * u k i) +
      ∑ j : Fin n, (∑ k : Fin (d + 1), c k * h k j) * x j := rfl

/-- Discrete Boltzmann weight `A^{(i₁, i₂)} = exp(β D_0^{(i₁, i₂)})` (`eq:thm3eq2`). -/
@[expose] def discreteA {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) : ℝ :=
  Real.exp (β * discreteD0 (x_set i₁) (y_set i₂) b c u h)

lemma discreteA_def {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) :
    discreteA x_set y_set b c u h β i₁ i₂ =
      Real.exp (β * discreteD0 (x_set i₁) (y_set i₂) b c u h) := rfl

/-- Inner partition sum `C^{(i₁)} = ∑_{i₂} A^{(i₁, i₂)}` (`eq:thm3eq2`). -/
@[expose] def discreteC {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ) (i₁ : Fin l₁) : ℝ :=
  ∑ i₂ : Fin l₂, discreteA x_set y_set b c u h β i₁ i₂

lemma discreteC_def {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ) (i₁ : Fin l₁) :
    discreteC x_set y_set b c u h β i₁ =
      ∑ i₂ : Fin l₂, discreteA x_set y_set b c u h β i₁ i₂ := rfl

/-- Discrete signed partition function `Z_{(s)} = ∑_{i₁} (C^{(i₁)})^s` (`eq:thm3eq2`). -/
@[expose] def discreteZ {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) : ℝ :=
  ∑ i₁ : Fin l₁, (discreteC x_set y_set b c u h β i₁) ^ s

lemma discreteZ_def {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) :
    discreteZ x_set y_set b c u h β s =
      ∑ i₁ : Fin l₁, (discreteC x_set y_set b c u h β i₁) ^ s := rfl

/-- Measure-theoretic Parisi partition cascade `ζ_k` (`eq:rthlev2genanal7a`–`7b`),
with `μ 0, ..., μ (k-1)` ordered innermost-to-outermost and `m_seq = ![m_0, ..., m_k]`. -/
@[expose] def discreteZetaSeq {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ}, (Fin k → Measure Ω) → (Fin (k + 1) → ℝ) → ((Fin k → Ω) → ℝ) → ℝ
  | 0, _, _, Z => Z Fin.elim0
  | k + 1, μ, m_seq, Z => ∫ v : Ω,
      (discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v))) ^ (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc)
      ∂(μ (Fin.last k))

lemma discreteZetaSeq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Fin 0 → Measure Ω)
    (m_seq : Fin 1 → ℝ) (Z : (Fin 0 → Ω) → ℝ) : discreteZetaSeq μ m_seq Z = Z Fin.elim0 := rfl

lemma discreteZetaSeq_succ {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Fin (k + 1) → Measure Ω) (m_seq : Fin (k + 2) → ℝ) (Z : (Fin (k + 1) → Ω) → ℝ) :
    discreteZetaSeq μ m_seq Z = ∫ v : Ω,
      (discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v))) ^ (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc)
      ∂(μ (Fin.last k)) := rfl

/-- Boltzmann–Gibbs level expectation operator `Φ_{U_{k+1}}(F)` (`eq:thm3eq3`). -/
@[expose] def discretePhiOp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Fin (k + 1) → Measure Ω) (m_seq : Fin (k + 2) → ℝ)
    (Z : (Fin (k + 1) → Ω) → ℝ) (F : Ω → ℝ) : ℝ :=
  ∫ v : Ω, ((discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
      (fun w ↦ Z (Fin.snoc w v))) ^ (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc) /
      discreteZetaSeq μ m_seq Z) * F v ∂(μ (Fin.last k))

lemma discretePhiOp_def {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Fin (k + 1) → Measure Ω) (m_seq : Fin (k + 2) → ℝ)
    (Z : (Fin (k + 1) → Ω) → ℝ) (F : Ω → ℝ) :
    discretePhiOp μ m_seq Z F = ∫ v : Ω,
      ((discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v))) ^ (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc) /
        discreteZetaSeq μ m_seq Z) * F v ∂(μ (Fin.last k)) := rfl

/-- Iterated `discretePhiOp` over `k` levels (`Φ_{U_k} ∘ ... ∘ Φ_{U_1}`). -/
@[expose] def discretePhiOpIter {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ}, (Fin k → Measure Ω) → (Fin (k + 1) → ℝ) →
      ((Fin k → Ω) → ℝ) → ((Fin k → Ω) → ℝ) → ℝ
  | 0, _, _, _, F => F Fin.elim0
  | k + 1, μ, m_seq, Z, F => discretePhiOp μ m_seq Z fun v ↦
      discretePhiOpIter (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v)) (fun w ↦ F (Fin.snoc w v))

lemma discretePhiOpIter_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Fin 0 → Measure Ω)
    (m_seq : Fin 1 → ℝ) (Z F : (Fin 0 → Ω) → ℝ) :
    discretePhiOpIter μ m_seq Z F = F Fin.elim0 := rfl

lemma discretePhiOpIter_succ {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Fin (k + 1) → Measure Ω) (m_seq : Fin (k + 2) → ℝ) (Z F : (Fin (k + 1) → Ω) → ℝ) :
    discretePhiOpIter μ m_seq Z F = discretePhiOp μ m_seq Z fun v ↦
      discretePhiOpIter (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v)) (fun w ↦ F (Fin.snoc w v)) := rfl

/-- Level-wise integrability predicate for `discreteZetaSeq`. -/
@[expose] def DiscreteZetaIntegrable {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ}, (Fin k → Measure Ω) → (Fin (k + 1) → ℝ) → ((Fin k → Ω) → ℝ) → Prop
  | 0, _, _, _ => True
  | k + 1, μ, m_seq, Z =>
      (∀ v, DiscreteZetaIntegrable (fun i : Fin k ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v))) ∧
      Integrable (fun v : Ω ↦ (discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc)
        (fun i ↦ m_seq i.castSucc) (fun w ↦ Z (Fin.snoc w v))) ^
        (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc)) (μ (Fin.last k))

/-- Positivity of `discreteZetaSeq` when `0 < Z` everywhere and each level is integrable. -/
theorem discreteZetaSeq_pos {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (m_seq : Fin (k + 1) → ℝ) {Z : (Fin k → Ω) → ℝ},
      (∀ w, 0 < Z w) → DiscreteZetaIntegrable μ m_seq Z → 0 < discreteZetaSeq μ m_seq Z
  | 0, _, _, _, _, hZ, _ => by rw [discreteZetaSeq_zero]; exact hZ _
  | k + 1, μ, _, m_seq, Z, hZ, hint => by
      rw [discreteZetaSeq_succ]
      have hpos : ∀ v : Ω, 0 < (discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc)
          (fun i ↦ m_seq i.castSucc) (fun w ↦ Z (Fin.snoc w v))) ^
          (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc) := fun v ↦
        Real.rpow_pos_of_pos (discreteZetaSeq_pos (fun i ↦ μ i.castSucc)
          (fun i ↦ m_seq i.castSucc) (fun w ↦ hZ (Fin.snoc w v)) (hint.1 v)) _
      have hsupp : Function.support (fun v : Ω ↦ (discreteZetaSeq (fun i : Fin k ↦ μ i.castSucc)
          (fun i ↦ m_seq i.castSucc) (fun w ↦ Z (Fin.snoc w v))) ^
          (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc)) = Set.univ := by
        ext v; simp [(hpos v).ne']
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun v ↦ (hpos v).le) hint.2, hsupp,
        measure_univ]
      exact zero_lt_one

/-- Normalization `Φ_{U_k}(1) = 1` (`eq:thm3eq3`) whenever `ζ_k ≠ 0`. -/
theorem discretePhiOp_one {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Fin (k + 1) → Measure Ω) (m_seq : Fin (k + 2) → ℝ) (Z : (Fin (k + 1) → Ω) → ℝ)
    (hZ_ne : discreteZetaSeq μ m_seq Z ≠ 0) :
    discretePhiOp μ m_seq Z (fun _ ↦ 1) = 1 := by
  rw [discretePhiOp_def]; simp_rw [mul_one, MeasureTheory.integral_div]
  rw [← discreteZetaSeq_succ μ m_seq Z, div_self hZ_ne]

/-- Base Gibbs weight `γ_0(i₁, i₂) = ((C^{(i₁)})^s / Z_{(s)}) * (A^{(i₁, i₂)} / C^{(i₁)})`
(`eq:thm3eq4`). -/
@[expose] def discreteGamma0 {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) : ℝ :=
  ((discreteC x_set y_set b c u h β i₁) ^ s / discreteZ x_set y_set b c u h β s) *
    (discreteA x_set y_set b c u h β i₁ i₂ / discreteC x_set y_set b c u h β i₁)

lemma discreteGamma0_def {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) :
    discreteGamma0 x_set y_set b c u h β s i₁ i₂ =
      ((discreteC x_set y_set b c u h β i₁) ^ s / discreteZ x_set y_set b c u h β s) *
        (discreteA x_set y_set b c u h β i₁ i₂ / discreteC x_set y_set b c u h β i₁) := rfl

/-- Probability normalization `∑_{i₁} ∑_{i₂} γ_0(i₁, i₂) = 1` (`eq:thm3eq4`). -/
theorem discreteGamma0_sum_eq_one {d m n l₁ l₂ : ℕ}
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ)
    (β s : ℝ) (hZ : discreteZ x_set y_set b c u h β s ≠ 0)
    (hC : ∀ i₁ : Fin l₁, discreteC x_set y_set b c u h β i₁ ≠ 0) :
    ∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, discreteGamma0 x_set y_set b c u h β s i₁ i₂ = 1 := by
  simp_rw [discreteGamma0_def, ← Finset.mul_sum, ← Finset.sum_div, ← discreteC_def,
    div_self (hC _), mul_one]
  rw [← Finset.sum_div, ← discreteZ_def, div_self hZ]

/-- Single-replica annealed weight `γ_{01}^{(r)}(i₁, i₂)` (`eq:thm3eq4`). -/
@[expose] def discreteGamma01 {r m n l₁ l₂ : ℕ}
    (μ : Fin r → Measure ((Fin m → ℝ) × (Fin n → ℝ))) (m_seq : Fin (r + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (r + 1) → ℝ) (u_out : (Fin m → ℝ) × (Fin n → ℝ)) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) : ℝ :=
  discretePhiOpIter μ m_seq
    (fun v ↦ let all := Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) v u_out
      discreteZ x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s)
    (fun v ↦ let all := Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) v u_out
      discreteGamma0 x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s i₁ i₂)

/-- Two-replica inner overlap weight `γ_{02}^{(r)}(i₁, i₂, p₂)` (`eq:thm3eq4`). -/
@[expose] def discreteGamma02 {r m n l₁ l₂ : ℕ}
    (μ : Fin r → Measure ((Fin m → ℝ) × (Fin n → ℝ))) (m_seq : Fin (r + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (r + 1) → ℝ) (u_out : (Fin m → ℝ) × (Fin n → ℝ)) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ p₂ : Fin l₂) : ℝ :=
  discretePhiOpIter μ m_seq
    (fun v ↦ let all := Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) v u_out
      discreteZ x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s)
    (fun v ↦ let all := Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) v u_out
      discreteGamma0 x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s i₁ i₂ *
        discreteGamma0 x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s i₁ p₂)

/-- Two-replica `k₁`-level overlap weight `γ_{k₁+1}^{(r)}(i₁, i₂, p₁, p₂)` (`eq:thm3eq4`). -/
@[expose] def discreteGammaK {k₁ r_out m n l₁ l₂ : ℕ}
    (μ_in : Fin k₁ → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_out : Fin r_out → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (u_out : (Fin m → ℝ) × (Fin n → ℝ)) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) (p₁ : Fin l₁) (p₂ : Fin l₂) : ℝ :=
  let pack (v_out : Fin r_out → (Fin m → ℝ) × (Fin n → ℝ))
      (v_in : Fin k₁ → (Fin m → ℝ) × (Fin n → ℝ)) :
      Fin (k₁ + r_out + 1) → (Fin m → ℝ) × (Fin n → ℝ) :=
    Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (Fin.append v_in v_out) u_out
  let Z_full (v_out) (v_in) := let all := pack v_out v_in
    discreteZ x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s
  discretePhiOpIter μ_out m_out (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_full v_out))
    (fun v_out ↦
      discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦ let all := pack v_out v_in
        discreteGamma0 x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s i₁ i₂) *
      discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦ let all := pack v_out v_in
        discreteGamma0 x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s p₁ p₂))

lemma discreteGammaK_def {k₁ r_out m n l₁ l₂ : ℕ}
    (μ_in : Fin k₁ → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_out : Fin r_out → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (u_out : (Fin m → ℝ) × (Fin n → ℝ)) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) (p₁ : Fin l₁) (p₂ : Fin l₂) :
    discreteGammaK μ_in μ_out m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ =
      let pack (v_out : Fin r_out → (Fin m → ℝ) × (Fin n → ℝ))
          (v_in : Fin k₁ → (Fin m → ℝ) × (Fin n → ℝ)) :
          Fin (k₁ + r_out + 1) → (Fin m → ℝ) × (Fin n → ℝ) :=
        Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (Fin.append v_in v_out) u_out
      let Z_full (v_out) (v_in) := let all := pack v_out v_in
        discreteZ x_set y_set b c (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s
      discretePhiOpIter μ_out m_out (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_full v_out))
        (fun v_out ↦
          discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦ let all := pack v_out v_in
            discreteGamma0 x_set y_set b c
              (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s i₁ i₂) *
          discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦ let all := pack v_out v_in
            discreteGamma0 x_set y_set b c
              (fun k ↦ (all k).1) (fun k ↦ (all k).2) β s p₁ p₂)) := rfl

/-- Finite-system `x`-overlap `q̂_{k₁}` (`eq:thm3eq5`). -/
@[expose] def discreteOverlapX {k₁ r_out m n l₁ l₂ : ℕ}
    (μ_in : Fin k₁ → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_out : Fin r_out → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_end : Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) : ℝ :=
  ∫ u_out, ∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, ∑ p₁ : Fin l₁, ∑ p₂ : Fin l₂,
    discreteGammaK μ_in μ_out m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ *
      (∑ j : Fin n, x_set i₁ j * x_set p₁ j) ∂μ_end

lemma discreteOverlapX_def {k₁ r_out m n l₁ l₂ : ℕ}
    (μ_in : Fin k₁ → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_out : Fin r_out → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_end : Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) :
    discreteOverlapX μ_in μ_out μ_end m_in m_out x_set y_set b c β s =
      ∫ u_out, ∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, ∑ p₁ : Fin l₁, ∑ p₂ : Fin l₂,
        discreteGammaK μ_in μ_out m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ *
          (∑ j : Fin n, x_set i₁ j * x_set p₁ j) ∂μ_end := rfl

/-- Finite-system `y`-overlap `p̂_{k₁}` (`eq:thm3eq5`). -/
@[expose] def discreteOverlapY {k₁ r_out m n l₁ l₂ : ℕ}
    (μ_in : Fin k₁ → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_out : Fin r_out → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_end : Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) : ℝ :=
  ∫ u_out, ∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, ∑ p₁ : Fin l₁, ∑ p₂ : Fin l₂,
    discreteGammaK μ_in μ_out m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ *
      (∑ i : Fin m, y_set i₂ i * y_set p₂ i) ∂μ_end

lemma discreteOverlapY_def {k₁ r_out m n l₁ l₂ : ℕ}
    (μ_in : Fin k₁ → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_out : Fin r_out → Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (μ_end : Measure ((Fin m → ℝ) × (Fin n → ℝ)))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) :
    discreteOverlapY μ_in μ_out μ_end m_in m_out x_set y_set b c β s =
      ∫ u_out, ∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, ∑ p₁ : Fin l₁, ∑ p₂ : Fin l₂,
        discreteGammaK μ_in μ_out m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ *
          (∑ i : Fin m, y_set i₂ i * y_set p₂ i) ∂μ_end := rfl

/-! ### 2. Spherical/joint cascade and overlap formulas (`eq:thm3eq6`–`eq:ovlpeq2`) -/

/-- Optimal single-coordinate spherical component `ȳ_1 = u_comb / (2 * γ_{sq})`
(`eq:thm3eq6`). -/
@[expose] def barYOpt (γSq u_comb : ℝ) : ℝ := u_comb / (2 * γSq)

@[simp] lemma barYOpt_def (γSq u_comb : ℝ) : barYOpt γSq u_comb = u_comb / (2 * γSq) := rfl

/-- Single-coordinate spherical cascade partition sequence `ζ^{(sph)}`
(`eq:rthlev2genanal7bb1`). -/
@[expose] def zetaSphSeq : ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → ℝ → ℝ
  | 0, _, c, γSq, u_comb => Real.exp (c 0 * (u_comb ^ 2 / (4 * γSq) + γSq))
  | d + 1, p, c, γSq, u_comb => ∫ z : ℝ,
      (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
        (u_comb + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1)

lemma zetaSphSeq_zero (p c : Fin 2 → ℝ) (γSq u_comb : ℝ) :
    zetaSphSeq 0 p c γSq u_comb = Real.exp (c 0 * (u_comb ^ 2 / (4 * γSq) + γSq)) := rfl

lemma zetaSphSeq_succ (d : ℕ) (p c : Fin (d + 3) → ℝ) (γSq u_comb : ℝ) :
    zetaSphSeq (d + 1) p c γSq u_comb = ∫ z : ℝ,
      (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
        (u_comb + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1) :=
  rfl

/-- Joint `(u, h)` single-coordinate binary expectation operator `Φ_{U}^{(bin)}` over
`gaussianReal 0 1 × gaussianReal 0 1`, faithful to literal `eq:ovlpeq2` (`hopflrdt.tex:1590`). -/
@[expose] def phiOpBinProd :
    ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) →
      ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ
  | 0, _, _, _, u_comb, h_comb, F => F u_comb h_comb
  | d + 1, p, q, c, u_comb, h_comb, F => ∫ z : ℝ × ℝ,
      ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z.2)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h_comb) *
        phiOpBinProd d (fun i ↦ p i.castSucc) (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (u_comb + sflBk p (Fin.last d).castSucc * z.1)
          (h_comb + sflCk q (Fin.last d).castSucc * z.2) F
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

lemma phiOpBinProd_zero (p q c : Fin 2 → ℝ) (u_comb h_comb : ℝ) (F : ℝ → ℝ → ℝ) :
    phiOpBinProd 0 p q c u_comb h_comb F = F u_comb h_comb := rfl

lemma phiOpBinProd_succ (d : ℕ) (p q c : Fin (d + 3) → ℝ) (u_comb h_comb : ℝ) (F : ℝ → ℝ → ℝ) :
    phiOpBinProd (d + 1) p q c u_comb h_comb F = ∫ z : ℝ × ℝ,
      ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z.2)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h_comb) *
        phiOpBinProd d (fun i ↦ p i.castSucc) (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (u_comb + sflBk p (Fin.last d).castSucc * z.1)
          (h_comb + sflCk q (Fin.last d).castSucc * z.2) F
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-- Spherical single-coordinate level expectation operator `Φ_{U}^{(sph)}` (`eq:thm3eq3b1`). -/
@[expose] def phiOpSph : ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, _, u_comb, F => F u_comb
  | d + 1, p, c, γSq, u_comb, F => ∫ z : ℝ,
      ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u_comb + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaSphSeq (d + 1) p c γSq u_comb) *
        phiOpSph d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u_comb + sflBk p (Fin.last d).castSucc * z) F ∂(gaussianReal 0 1)

lemma phiOpSph_zero (p c : Fin 2 → ℝ) (γSq u_comb : ℝ) (F : ℝ → ℝ) :
    phiOpSph 0 p c γSq u_comb F = F u_comb := rfl

lemma phiOpSph_succ (d : ℕ) (p c : Fin (d + 3) → ℝ) (γSq u_comb : ℝ) (F : ℝ → ℝ) :
    phiOpSph (d + 1) p c γSq u_comb F = ∫ z : ℝ,
      ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u_comb + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaSphSeq (d + 1) p c γSq u_comb) *
        phiOpSph d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u_comb + sflBk p (Fin.last d).castSucc * z) F ∂(gaussianReal 0 1) := rfl

/-- Recursive inner kernel for repaired `ovlpQFormula` (`eq:ovlpeq2` with `Φ^{(sph)}`). -/
@[expose] def ovlpQKernel :
    ∀ {d : ℕ}, (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → Fin d → ℝ → ℝ
  | 0, _, _, _, j, _ => Fin.elim0 j
  | d + 1, p, c, γSq, j, u_comb =>
      Fin.lastCases ((phiOpSph (d + 1) p c γSq u_comb (barYOpt γSq)) ^ 2)
        (fun i : Fin d ↦ ∫ z : ℝ,
          ((zetaSphSeq d (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq
              (u_comb + sflBk p (Fin.last d).castSucc * z)) ^
            (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
            zetaSphSeq (d + 1) p c γSq u_comb) *
            ovlpQKernel (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq i
              (u_comb + sflBk p (Fin.last d).castSucc * z) ∂(gaussianReal 0 1)) j

lemma ovlpQKernel_last (d : ℕ) (p c : Fin (d + 3) → ℝ) (γSq u_comb : ℝ) :
    ovlpQKernel p c γSq (Fin.last d) u_comb =
      (phiOpSph (d + 1) p c γSq u_comb (barYOpt γSq)) ^ 2 := by
  rw [ovlpQKernel, Fin.lastCases_last]

lemma ovlpQKernel_castSucc (d : ℕ) (p c : Fin (d + 3) → ℝ) (γSq : ℝ) (i : Fin d)
    (u_comb : ℝ) :
    ovlpQKernel p c γSq i.castSucc u_comb = ∫ z : ℝ,
      ((zetaSphSeq d (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq
          (u_comb + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaSphSeq (d + 1) p c γSq u_comb) *
        ovlpQKernel (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq i
          (u_comb + sflBk p (Fin.last d).castSucc * z) ∂(gaussianReal 0 1) := by
  rw [ovlpQKernel, Fin.lastCases_castSucc]

/-- Repaired asymptotic spherical overlap formula `q̂_{j+2}` (`eq:ovlpeq2` with `Φ^{(sph)}`). -/
@[expose] def ovlpQFormula (α : ℝ) (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (j : Fin d) : ℝ :=
  α * ∫ u_out : ℝ, ovlpQKernel p c γSq j (sflBk p (Fin.last d) * u_out) ∂(gaussianReal 0 1)

lemma ovlpQFormula_def (α : ℝ) (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (j : Fin d) :
    ovlpQFormula α d p c γSq j =
      α * ∫ u_out : ℝ, ovlpQKernel p c γSq j (sflBk p (Fin.last d) * u_out) ∂(gaussianReal 0 1) :=
  rfl

/-- Recursive inner kernel for literal `eq:ovlpeq2` using `phiOpBinProd` on `barYOpt`. -/
@[expose] def ovlpQRawKernel :
    ∀ {d : ℕ}, (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) →
      ℝ → Fin d → ℝ → ℝ → ℝ
  | 0, _, _, _, _, j, _, _ => Fin.elim0 j
  | d + 1, p, q, c, γSq, j, u_comb, h_comb =>
      Fin.lastCases ((phiOpBinProd (d + 1) p q c u_comb h_comb (fun u _ ↦ barYOpt γSq u)) ^ 2)
        (fun i : Fin d ↦ ∫ z : ℝ × ℝ,
          ((zetaBinSeq d (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc)
              (h_comb + sflCk q (Fin.last d).castSucc * z.2)) ^
            (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
            zetaBinSeq (d + 1) q c h_comb) *
            ovlpQRawKernel (fun k ↦ p k.castSucc) (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc)
              γSq i (u_comb + sflBk p (Fin.last d).castSucc * z.1)
              (h_comb + sflCk q (Fin.last d).castSucc * z.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) j

/-- Literal paper formula for `q̂_{j+2}` (`eq:ovlpeq2`, `hopflrdt.tex:1590–1596`) using
`Φ^{(bin)}` on `ȳ_1`. -/
@[expose] def ovlpQRawPaper (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq : ℝ)
    (j : Fin d) : ℝ :=
  α * ∫ z_out : ℝ × ℝ, ovlpQRawKernel p q c γSq j
    (sflBk p (Fin.last d) * z_out.1) (sflCk q (Fin.last d) * z_out.2)
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

lemma ovlpQRawPaper_def (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq : ℝ) (j : Fin d) :
    ovlpQRawPaper α d p q c γSq j = α * ∫ z_out : ℝ × ℝ, ovlpQRawKernel p q c γSq j
      (sflBk p (Fin.last d) * z_out.1) (sflCk q (Fin.last d) * z_out.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-! ### 2a. Explicit `r = 3` (`d = 2`) overlap identities (`eq:thm3eq7`–`eq:thm3eq8a1`) -/

/-- Explicit `r = 3` (`d = 2`) formula for `p̂_2` (`eq:thm3eq7`, `hopflrdt.tex:1519–1528`). -/
theorem ovlpPFormula_r3_p2 (q c : Fin 4 → ℝ) :
    ovlpPFormula 2 q c 0 = ∫ z₄ : ℝ, ∫ z₃ : ℝ,
      ((zetaBinSeq 1 (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (sflCk q (Fin.last 2) * z₄ + sflCk q (Fin.last 1).castSucc * z₃)) ^
        (c 2 / c 1) / zetaBinSeq 2 q c (sflCk q (Fin.last 2) * z₄)) *
        (phiOpBin 1 (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (sflCk q (Fin.last 2) * z₄ + sflCk q (Fin.last 1).castSucc * z₃) barXOpt) ^ 2
      ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
  rw [ovlpPFormula_def]; rfl

/-- Explicit `r = 3` (`d = 2`) formula for `p̂_3` (`eq:thm3eq8`, `hopflrdt.tex:1530–1539`). -/
theorem ovlpPFormula_r3_p3 (q c : Fin 4 → ℝ) :
    ovlpPFormula 2 q c 1 =
      ∫ z₄ : ℝ, (phiOpBin 2 q c (sflCk q (Fin.last 2) * z₄) barXOpt) ^ 2 ∂(gaussianReal 0 1) := by
  rw [ovlpPFormula_def]; rfl

/-- Explicit `r = 3` (`d = 2`) integral for `q̂_2` (`eq:thm3eq7a1`, repaired `Φ^{(sph)}`). -/
theorem ovlpQFormula_r3_q2 (α : ℝ) (p c : Fin 4 → ℝ) (γSq : ℝ) :
    ovlpQFormula α 2 p c γSq 0 = α * ∫ u₄ : ℝ, ∫ u₃ : ℝ,
      ((zetaSphSeq 1 (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (sflBk p (Fin.last 2) * u₄ + sflBk p (Fin.last 1).castSucc * u₃)) ^
        (c 2 / c 1) / zetaSphSeq 2 p c γSq (sflBk p (Fin.last 2) * u₄)) *
        (phiOpSph 1 (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (sflBk p (Fin.last 2) * u₄ + sflBk p (Fin.last 1).castSucc * u₃)
          (barYOpt γSq)) ^ 2 ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
  rw [ovlpQFormula_def]; congr 1

/-- Explicit `r = 3` (`d = 2`) integral for `q̂_3` (`eq:thm3eq8a1`, repaired `Φ^{(sph)}`). -/
theorem ovlpQFormula_r3_q3 (α : ℝ) (p c : Fin 4 → ℝ) (γSq : ℝ) :
    ovlpQFormula α 2 p c γSq 1 = α * ∫ u₄ : ℝ,
      (phiOpSph 2 p c γSq (sflBk p (Fin.last 2) * u₄) (barYOpt γSq)) ^ 2 ∂(gaussianReal 0 1) := by
  rw [ovlpQFormula_def]; congr 1

/-! ### 3. Exact Gaussian tilt theorem (`eq:ovlpeq2` ↔ `∂barψ_{rd}/∂p = 0`) -/

private lemma integrable_id_gauss (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z) (gaussianReal μ v) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma integrable_sq_gauss (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal μ v) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private lemma tilt_mean_eq (u a θ c : ℝ) (hsub : θ - c * a ^ 2 ≠ 0) :
    u + a * (c * a * u / (θ - c * a ^ 2)) = u * (θ / (θ - c * a ^ 2)) := by
  rw [mul_div_assoc', ← mul_div_assoc, eq_comm, div_eq_iff hsub, add_mul, div_mul_cancel₀ _ hsub]
  ring

private lemma gaussianTilt_exp_mul (u a θ c : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) (f : ℝ → ℝ) :
    ∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) * f z ∂(gaussianReal 0 1) =
      (√(θ / (θ - c * a ^ 2)) * Real.exp (c * u ^ 2 / (2 * (θ - c * a ^ 2)))) *
        ∫ z : ℝ, f z ∂(gaussianReal (c * a * u / (θ - c * a ^ 2))
          (θ / (θ - c * a ^ 2)).toNNReal) := by
  set θ' : ℝ := θ - c * a ^ 2
  have hθ'_ne : θ' ≠ 0 := by intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hv_pos : 0 < θ / θ' := by rw [← inv_div θ' θ]; exact inv_pos.mpr hpos
  set v : ℝ≥0 := (θ / θ').toNNReal
  have hv_val : (v : ℝ) = θ / θ' := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  set μ : ℝ := c * a * u / θ'
  set C : ℝ := √(θ / θ') * Real.exp (c * u ^ 2 / (2 * θ'))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul hv_ne, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : √(2 * π * (v : ℝ)) = √(2 * π) * √(θ / θ') := by
    rw [hv_val]; exact Real.sqrt_mul (by positivity) (θ / θ')
  have hsqrt_ne1 : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsqrt_ne2 : √(θ / θ') ≠ 0 := Real.sqrt_ne_zero'.mpr hv_pos
  have hsub_ne : θ - c * a ^ 2 ≠ 0 := hθ'_ne
  have hexp : -(z ^ 2) / 2 + c * (u + a * z) ^ 2 / (2 * θ) =
      c * u ^ 2 / (2 * θ') + -((z - μ) ^ 2) / (2 * (v : ℝ)) := by
    rw [hv_val]; dsimp only [μ, θ']; field_simp [hθ, hsub_ne]; ring
  calc (√(2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2) * (Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) * f z)
      = (√(2 * π))⁻¹ * (Real.exp (-(z ^ 2) / 2 + c * (u + a * z) ^ 2 / (2 * θ)) * f z) := by
        rw [Real.exp_add]; ring
    _ = (√(2 * π))⁻¹ *
          (Real.exp (c * u ^ 2 / (2 * θ') + -((z - μ) ^ 2) / (2 * (v : ℝ))) * f z) := by
        rw [hexp]
    _ = C * ((√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-((z - μ) ^ 2) / (2 * (v : ℝ))) * f z) := by
        rw [Real.exp_add, hsqrt]; dsimp only [C]; field_simp [hsqrt_ne1, hsqrt_ne2]

/-- 1D quadratic-Gaussian tilt normalizing integral (`θ > 0` and `θ < 0`). -/
theorem integral_gaussianTilt_one (u a θ c : ℝ) (hθ : θ ≠ 0) (hpos : 0 < (θ - c * a ^ 2) / θ) :
    ∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) ∂(gaussianReal 0 1) =
      √(θ / (θ - c * a ^ 2)) * Real.exp (c * u ^ 2 / (2 * (θ - c * a ^ 2))) := by
  have h := gaussianTilt_exp_mul u a θ c hθ hpos (fun _ ↦ 1)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  exact h

private lemma div_integral_gaussianTilt (u a θ c : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) (f : ℝ → ℝ) :
    (∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) * f z ∂(gaussianReal 0 1)) /
      (∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) ∂(gaussianReal 0 1)) =
      ∫ z : ℝ, f z ∂(gaussianReal (c * a * u / (θ - c * a ^ 2))
        (θ / (θ - c * a ^ 2)).toNNReal) := by
  have hv_pos : 0 < θ / (θ - c * a ^ 2) := by
    rw [← inv_div (θ - c * a ^ 2) θ]; exact inv_pos.mpr hpos
  have hC_ne : √(θ / (θ - c * a ^ 2)) * Real.exp (c * u ^ 2 / (2 * (θ - c * a ^ 2))) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr hv_pos) (Real.exp_ne_zero _)
  rw [gaussianTilt_exp_mul u a θ c hθ hpos f, integral_gaussianTilt_one u a θ c hθ hpos,
    mul_div_cancel_left₀ _ hC_ne]

private lemma integrable_add_mul_sq_gaussianReal (u a μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ (u + a * z) ^ 2) (gaussianReal μ v) := by
  have hfn : (fun z : ℝ ↦ (u + a * z) ^ 2) =
      fun z ↦ (u ^ 2 + (2 * u * a) * z) + a ^ 2 * z ^ 2 := by ext z; ring
  rw [hfn]
  exact ((integrable_const _).add ((integrable_id_gauss μ v).const_mul _)).add
    ((integrable_sq_gauss μ v).const_mul _)

private lemma integral_add_mul_sq_gaussianReal (u a μ : ℝ) (v : ℝ≥0) :
    ∫ z : ℝ, (u + a * z) ^ 2 ∂(gaussianReal μ v) = (u + a * μ) ^ 2 + a ^ 2 * (v : ℝ) := by
  have hfn : (fun z : ℝ ↦ (u + a * z) ^ 2) =
      fun z ↦ (u ^ 2 + (2 * u * a) * z) + a ^ 2 * z ^ 2 := by ext z; ring
  rw [hfn, integral_add (f := fun z ↦ u ^ 2 + (2 * u * a) * z) (g := fun z ↦ a ^ 2 * z ^ 2)
      ((integrable_const _).add ((integrable_id_gauss μ v).const_mul _))
      ((integrable_sq_gauss μ v).const_mul _),
    integral_add (f := fun _ ↦ u ^ 2) (g := fun z ↦ (2 * u * a) * z)
      (integrable_const _) ((integrable_id_gauss μ v).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]
  ring

/-- 1D quadratic-Gaussian tilt first moment (`θ > 0` and `θ < 0`). -/
theorem div_integral_gaussianTilt_linear (u a θ c : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) :
    (∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) * (u + a * z) ∂(gaussianReal 0 1)) /
      (∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) ∂(gaussianReal 0 1)) =
      u * (θ / (θ - c * a ^ 2)) := by
  have hsub_ne : θ - c * a ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  let v : ℝ≥0 := (θ / (θ - c * a ^ 2)).toNNReal
  let μ : ℝ := c * a * u / (θ - c * a ^ 2)
  rw [div_integral_gaussianTilt u a θ c hθ hpos]
  change ∫ z : ℝ, (u + a * z) ∂(gaussianReal μ v) = _
  rw [integral_add (f := fun _ ↦ u) (g := fun z ↦ a * z) (integrable_const u)
      ((integrable_id_gauss μ v).const_mul a),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal]
  exact tilt_mean_eq u a θ c hsub_ne

/-- 1D quadratic-Gaussian tilt second moment (`θ > 0` and `θ < 0`). -/
theorem div_integral_gaussianTilt_sq (u a θ c : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) :
    (∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) * (u + a * z) ^ 2 ∂(gaussianReal 0 1)) /
      (∫ z : ℝ, Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) ∂(gaussianReal 0 1)) =
      (u * (θ / (θ - c * a ^ 2))) ^ 2 + a ^ 2 * (θ / (θ - c * a ^ 2)) := by
  have hsub_ne : θ - c * a ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hv_nn : 0 ≤ θ / (θ - c * a ^ 2) := by
    rw [← inv_div (θ - c * a ^ 2) θ]; exact (inv_pos.mpr hpos).le
  rw [div_integral_gaussianTilt u a θ c hθ hpos]
  change ∫ z : ℝ, (u + a * z) ^ 2 ∂(gaussianReal _ _) = _
  rw [integral_add_mul_sq_gaussianReal, Real.coe_toNNReal _ hv_nn, tilt_mean_eq u a θ c hsub_ne]

private lemma antitone_castSucc {d : ℕ} {p : Fin (d + 3) → ℝ} (hp : Antitone p) :
    Antitone (fun i : Fin (d + 2) ↦ p i.castSucc) :=
  fun _ _ hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)

private lemma sflRdtInnerB_shift {d : ℕ} (p : Fin (d + 3) → ℝ) :
    (fun i : Fin d ↦ sflRdtInnerB p i.succ) =
      sflRdtInnerB (fun i : Fin (d + 2) ↦ p i.castSucc) := by
  ext i; change ProbabilityTheory.sflRdtB p (Fin.rev i.succ).castSucc =
    ProbabilityTheory.sflRdtB (fun i ↦ p i.castSucc) (Fin.rev i).castSucc
  rw [Fin.rev_succ, ProbabilityTheory.sflRdtB_def, ProbabilityTheory.sflRdtB_def]; rfl

private lemma sflRdtInnerExp_shift {d : ℕ} (c : Fin (d + 3) → ℝ) :
    (fun i : Fin d ↦ sflRdtInnerExp c i.succ) =
      sflRdtInnerExp (fun i : Fin (d + 2) ↦ c i.castSucc) := by
  ext i; change c (Fin.rev i.succ).castSucc.succ = c ((Fin.rev i).castSucc.succ).castSucc
  rw [Fin.rev_succ]; rfl

private lemma thetaSeq_step_last {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ) (hp : Antitone p) :
    thetaSeq θ₁ p c (Fin.last (d + 1)) =
      thetaSeq θ₁ p c (Fin.last d).castSucc -
        c (Fin.last d).succ.castSucc * sflBk p (Fin.last d).castSucc ^ 2 := by
  have hs := thetaSeq_step θ₁ p c (Fin.last d)
  rw [Fin.succ_last] at hs
  have hsq : sflBk p (Fin.last d).castSucc ^ 2 =
      p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
    rw [show sflBk p (Fin.last d).castSucc = ProbabilityTheory.sflRdtB p _ from rfl,
      ProbabilityTheory.sflRdtB_def]
    exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
  rw [hsq, show c (Fin.last d).succ.castSucc = c (Fin.last d).castSucc.succ from rfl, hs]

private lemma thetaSeq_eq_parisiThetaSeq_antitone :
    ∀ {d : ℕ} (θ₁ : ℝ) {p c : Fin (d + 2) → ℝ}, Antitone p →
      thetaSeq θ₁ p c (Fin.last d) = parisiThetaSeq θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)
  | 0, θ₁, _, _, _ => by simp [parisiThetaSeq_zero]
  | d + 1, θ₁, p, c, hp => by
      let p' : Fin (d + 2) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hb0_sq : sflRdtInnerB p 0 ^ 2 =
          p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
        change ProbabilityTheory.sflRdtB p (Fin.rev (0 : Fin (d + 1))).castSucc ^ 2 = _
        rw [Fin.rev_zero, ProbabilityTheory.sflRdtB_def]
        exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
      have hc0 : sflRdtInnerExp c 0 = c (Fin.last d).castSucc.succ := by
        change c (Fin.rev (0 : Fin (d + 1))).castSucc.succ = _; rw [Fin.rev_zero]
      have ih := thetaSeq_eq_parisiThetaSeq_antitone θ₁ (p := p') (c := c') (antitone_castSucc hp)
      rw [parisiThetaSeq_succ, sflRdtInnerB_shift, sflRdtInnerExp_shift, ← ih, hc0, hb0_sq,
        ← thetaSeq_succ θ₁ p c (Fin.last d), ← Fin.succ_last d, thetaSeq_step]

private lemma parisiThetaAdmissible_shift {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ)
    (hp : Antitone p) (hadm : ParisiThetaAdmissible θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)) :
    ParisiThetaAdmissible θ₁ (sflRdtInnerB fun i ↦ p i.castSucc)
        (sflRdtInnerExp fun i ↦ c i.castSucc) ∧
      0 < thetaSeq θ₁ p c (Fin.last (d + 1)) / thetaSeq θ₁ p c (Fin.last d).castSucc ∧
      thetaSeq θ₁ p c (Fin.last d).castSucc ≠ 0 ∧ thetaSeq θ₁ p c (Fin.last (d + 1)) ≠ 0 := by
  let p' : Fin (d + 2) → ℝ := fun i ↦ p i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hadm_full := hadm
  rw [parisiThetaAdmissible_succ, sflRdtInnerB_shift, sflRdtInnerExp_shift] at hadm
  have h1 := thetaSeq_eq_parisiThetaSeq_antitone θ₁ (c := c) hp
  have h2 := thetaSeq_eq_parisiThetaSeq_antitone θ₁ (c := c') (antitone_castSucc hp)
  rw [← thetaSeq_succ θ₁ p c (Fin.last d)] at h2
  exact ⟨hadm.1, by rw [h1, h2]; exact hadm.2,
    by rw [h2]; exact parisiThetaSeq_ne_zero_of_admissible hadm.1,
    by rw [h1]; exact parisiThetaSeq_ne_zero_of_admissible hadm_full⟩

private lemma theta_zero_ne_of_admissible :
    ∀ {d : ℕ} {θ₁ : ℝ} {p c : Fin (d + 2) → ℝ},
      Antitone p → ParisiThetaAdmissible θ₁ (sflRdtInnerB p) (sflRdtInnerExp c) → θ₁ ≠ 0
  | 0, _, _, _, _, hadm => by simpa [parisiThetaAdmissible_zero] using hadm
  | _ + 1, _, p, _, hp, hadm =>
      theta_zero_ne_of_admissible (antitone_castSucc hp)
        (parisiThetaAdmissible_shift _ p _ hp hadm).1

private lemma zetaSphSeq_eq_mul_exp :
    ∀ (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)),
      ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, zetaSphSeq d p c γSq u =
        K * Real.exp (c (Fin.last d).castSucc * u ^ 2 / (2 * thetaSeq (2 * γSq) p c (Fin.last d)))
  | 0, p, c, γSq, _, _, _, _ => by
      have hθ0 : thetaSeq (2 * γSq) p c (Fin.last 0) = 2 * γSq := thetaSeq_zero _ _ _
      refine ⟨Real.exp (c 0 * γSq), Real.exp_pos _, fun u ↦ ?_⟩
      rw [zetaSphSeq_zero, hθ0, show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, ← Real.exp_add]
      congr 1; ring
  | d + 1, p, c, γSq, hp, hc0, hc_in, hadm => by
      obtain ⟨hadm', hratio, hθ_in_ne, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
      obtain ⟨K', hK'_pos, ih⟩ := zetaSphSeq_eq_mul_exp d (fun i ↦ p i.castSucc)
        (fun i ↦ c i.castSucc) γSq (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm'
      set θ_in : ℝ := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
      set c_in : ℝ := c (Fin.last d).castSucc.castSucc
      set c_out : ℝ := c (Fin.last d).succ.castSucc
      set a : ℝ := sflBk p (Fin.last d).castSucc
      have hc_in_ne : c_in ≠ 0 := by
        cases d with
        | zero => simpa [c_in] using hc0
        | succ d' => exact hc_in (Fin.last d').castSucc
      have hstep := thetaSeq_step_last (2 * γSq) p c hp
      have hratio' : 0 < (θ_in - c_out * a ^ 2) / θ_in := by rw [← hstep]; exact hratio
      have hsqrt_pos : 0 < √(θ_in / (θ_in - c_out * a ^ 2)) := Real.sqrt_pos.mpr
        (by rw [← inv_div (θ_in - c_out * a ^ 2) θ_in]; exact inv_pos.mpr hratio')
      refine ⟨K' ^ (c_out / c_in) * √(θ_in / (θ_in - c_out * a ^ 2)),
        mul_pos (Real.rpow_pos_of_pos hK'_pos _) hsqrt_pos, fun u ↦ ?_⟩
      rw [zetaSphSeq_succ]
      change ∫ z : ℝ, (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + a * z)) ^ (c_out / c_in) ∂(gaussianReal 0 1) = _
      have hrew (z : ℝ) : (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + a * z)) ^ (c_out / c_in) =
          K' ^ (c_out / c_in) * Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) := by
        rw [ih (u + a * z), show thetaSeq (2 * γSq) (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc)
            (Fin.last d) = θ_in from (thetaSeq_succ _ _ _ _).symm,
          Real.mul_rpow hK'_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; field_simp [hc_in_ne]
      simp_rw [hrew, integral_const_mul]
      rw [integral_gaussianTilt_one u a θ_in c_out hθ_in_ne hratio',
        show c (Fin.last (d + 1)).castSucc = c_out from rfl, hstep]
      ring

private lemma zetaSphSeq_step_rpow {d : ℕ} (p c : Fin (d + 3) → ℝ) (γSq : ℝ) (hp : Antitone p)
    (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin (d + 1), c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB fun i ↦ p i.castSucc)
      (sflRdtInnerExp fun i ↦ c i.castSucc)) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ w : ℝ,
      (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq w) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) =
      K' ^ (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) *
        Real.exp (c (Fin.last d).succ.castSucc * w ^ 2 /
          (2 * thetaSeq (2 * γSq) p c (Fin.last d).castSucc)) := by
  obtain ⟨K', hK'_pos, hzeta'⟩ := zetaSphSeq_eq_mul_exp d (fun i ↦ p i.castSucc)
    (fun i ↦ c i.castSucc) γSq (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm
  have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
    cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
  refine ⟨K', hK'_pos, fun w ↦ ?_⟩
  rw [hzeta' w, ← thetaSeq_succ (2 * γSq) p c (Fin.last d),
    Real.mul_rpow hK'_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; field_simp [hc_in_ne]

private lemma phiOpSph_step_eq_gaussianTilt {d : ℕ} (p c : Fin (d + 3) → ℝ) (γSq u : ℝ)
    (hp : Antitone p) (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin (d + 1), c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c))
    (f : ℝ → ℝ) :
    (∫ z : ℝ, ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
        (u + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaSphSeq (d + 1) p c γSq u) * f z ∂(gaussianReal 0 1)) =
      ∫ z : ℝ, f z ∂(gaussianReal
        (c (Fin.last d).succ.castSucc * sflBk p (Fin.last d).castSucc * u /
          (thetaSeq (2 * γSq) p c (Fin.last d).castSucc -
            c (Fin.last d).succ.castSucc * sflBk p (Fin.last d).castSucc ^ 2))
        (thetaSeq (2 * γSq) p c (Fin.last d).castSucc /
          (thetaSeq (2 * γSq) p c (Fin.last d).castSucc -
            c (Fin.last d).succ.castSucc * sflBk p (Fin.last d).castSucc ^ 2)).toNNReal) := by
  obtain ⟨hadm', hratio, hθ_in_ne, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
  obtain ⟨K', hK'_pos, hrpow⟩ := zetaSphSeq_step_rpow p c γSq hp hc0 hc_in hadm'
  set θ_in : ℝ := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
  set c_in : ℝ := c (Fin.last d).castSucc.castSucc
  set c_out : ℝ := c (Fin.last d).succ.castSucc
  set a : ℝ := sflBk p (Fin.last d).castSucc
  have hratio' : 0 < (θ_in - c_out * a ^ 2) / θ_in := by
    rw [← thetaSeq_step_last (2 * γSq) p c hp]; exact hratio
  have hK_rpow_ne : K' ^ (c_out / c_in) ≠ 0 := (Real.rpow_pos_of_pos hK'_pos _).ne'
  have hden : zetaSphSeq (d + 1) p c γSq u = K' ^ (c_out / c_in) *
      ∫ w : ℝ, Real.exp (c_out * (u + a * w) ^ 2 / (2 * θ_in)) ∂(gaussianReal 0 1) := by
    rw [zetaSphSeq_succ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ hrpow _)
  have hint (z : ℝ) : ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
      (u + a * z)) ^ (c_out / c_in) / zetaSphSeq (d + 1) p c γSq u) * f z =
      (∫ w : ℝ, Real.exp (c_out * (u + a * w) ^ 2 / (2 * θ_in)) ∂(gaussianReal 0 1))⁻¹ *
        (Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) * f z) := by
    rw [show (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq (u + a * z)) ^
        (c_out / c_in) = K' ^ (c_out / c_in) *
        Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) from hrpow _, hden]
    field_simp [hK_rpow_ne]
  simp_rw [hint, integral_const_mul, ← div_eq_inv_mul]
  exact div_integral_gaussianTilt u a θ_in c_out hθ_in_ne hratio' f

private lemma phiOpSph_const_mul : ∀ (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq u a : ℝ) (F : ℝ → ℝ),
    phiOpSph d p c γSq u (fun x ↦ a * F x) = a * phiOpSph d p c γSq u F
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, p, c, γSq, u, a, F => by
      rw [phiOpSph_succ, phiOpSph_succ]
      simp_rw [phiOpSph_const_mul d _ _ γSq _ a F, mul_left_comm _ a, integral_const_mul]

private lemma phiOpSph_id_eq :
    ∀ (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq u : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)),
      phiOpSph d p c γSq u (fun x ↦ x) = u * ((2 * γSq) / thetaSeq (2 * γSq) p c (Fin.last d))
  | 0, p, c, γSq, u, _, _, _, hadm => by
      have hθ0 : thetaSeq (2 * γSq) p c (Fin.last 0) = 2 * γSq := thetaSeq_zero _ _ _
      have hne : 2 * γSq ≠ 0 := by simpa [parisiThetaAdmissible_zero] using hadm
      rw [phiOpSph_zero, hθ0, div_self hne, mul_one]
  | d + 1, p, c, γSq, u, hp, hc0, hc_in, hadm => by
      obtain ⟨hadm', _, hθ_in_ne, hθ_out_ne⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
      have ih := fun w ↦ phiOpSph_id_eq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc)
        γSq w (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm'
      rw [phiOpSph_succ]
      simp_rw [ih, ← thetaSeq_succ (2 * γSq) p c (Fin.last d),
        phiOpSph_step_eq_gaussianTilt p c γSq u hp hc0 hc_in hadm]
      set θ_in : ℝ := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
      set c_out : ℝ := c (Fin.last d).succ.castSucc
      set a : ℝ := sflBk p (Fin.last d).castSucc
      set θ_out : ℝ := θ_in - c_out * a ^ 2
      have hstep : θ_out = thetaSeq (2 * γSq) p c (Fin.last (d + 1)) :=
        (thetaSeq_step_last (2 * γSq) p c hp).symm
      rw [← hstep] at hθ_out_ne
      have hfn (z : ℝ) : (u + a * z) * (2 * γSq / θ_in) =
          (2 * γSq / θ_in) * u + ((2 * γSq / θ_in) * a) * z := by ring
      simp_rw [hfn]
      rw [integral_add (f := fun _ ↦ (2 * γSq / θ_in) * u)
          (g := fun z ↦ ((2 * γSq / θ_in) * a) * z) (integrable_const _)
          ((integrable_id_gauss (c_out * a * u / θ_out) _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal]
      rw [← hstep]; field_simp [hθ_in_ne, hθ_out_ne]; ring

private lemma phiOpSph_barYOpt_eq {d : ℕ} (p c : Fin (d + 2) → ℝ) (γSq u : ℝ) (hp : Antitone p)
    (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    phiOpSph d p c γSq u (barYOpt γSq) = u / thetaSeq (2 * γSq) p c (Fin.last d) := by
  have hγ : γSq ≠ 0 := right_ne_zero_of_mul (theta_zero_ne_of_admissible hp hadm)
  rw [show barYOpt γSq = fun x ↦ (2 * γSq)⁻¹ * x from
      funext fun x ↦ by rw [barYOpt_def, div_eq_inv_mul],
    phiOpSph_const_mul, phiOpSph_id_eq d p c γSq u hp hc0 hc_in hadm]
  field_simp [hγ]

private lemma ovlpQKernel_eq :
    ∀ {d : ℕ} (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c))
      (j : Fin d) (u : ℝ),
      ovlpQKernel p c γSq j u =
        u ^ 2 / (thetaSeq (2 * γSq) p c (Fin.last d)) ^ 2 +
          ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
            (p m.castSucc.castSucc - p m.castSucc.succ) /
              (thetaSeq (2 * γSq) p c m.castSucc * thetaSeq (2 * γSq) p c m.succ)
  | 0, _, _, _, _, _, _, _, j, _ => Fin.elim0 j
  | d + 1, p, c, γSq, hp, hc0, hc_in, hadm, j, u => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · rw [ovlpQKernel, Fin.lastCases_last, phiOpSph_barYOpt_eq p c γSq u hp hc0 hc_in hadm,
          div_pow, Finset.filter_eq_empty_iff.mpr fun m _ ↦ not_lt.mpr (Fin.le_last m),
          Finset.sum_empty, add_zero]
      · obtain ⟨hadm', hratio, hθ_in_ne, hθ_out_ne⟩ :=
          parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
        have ih := fun w ↦ ovlpQKernel_eq (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc)
          γSq (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm' i w
        set θ_in : ℝ := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
        set c_out : ℝ := c (Fin.last d).succ.castSucc
        set a : ℝ := sflBk p (Fin.last d).castSucc
        set S_in : ℝ := ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ i < m),
          (p m.castSucc.castSucc.castSucc - p m.castSucc.succ.castSucc) /
            (thetaSeq (2 * γSq) p c m.castSucc.castSucc * thetaSeq (2 * γSq) p c m.succ.castSucc)
        have hS_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ i < m),
            (p m.castSucc.castSucc.castSucc - p m.castSucc.succ.castSucc) /
              (thetaSeq (2 * γSq) (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) m.castSucc *
                thetaSeq (2 * γSq) (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) m.succ)) =
            S_in := Finset.sum_congr rfl fun m _ ↦ by
          rw [← thetaSeq_succ (2 * γSq) p c m.castSucc, ← thetaSeq_succ (2 * γSq) p c m.succ]
        change ovlpQKernel p c γSq i.castSucc u = _
        rw [ovlpQKernel, Fin.lastCases_castSucc]
        simp_rw [ih, ← thetaSeq_succ (2 * γSq) p c (Fin.last d), hS_eq,
          phiOpSph_step_eq_gaussianTilt p c γSq u hp hc0 hc_in hadm]
        rw [integral_add (f := fun z ↦ (u + a * z) ^ 2 / θ_in ^ 2) (g := fun _ ↦ S_in)
            ((integrable_add_mul_sq_gaussianReal u a _ _).div_const _) (integrable_const _),
          integral_div, integral_add_mul_sq_gaussianReal, integral_const, probReal_univ, one_smul]
        have hsum_split : (∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦ i.castSucc < m),
            (p m.castSucc.castSucc - p m.castSucc.succ) /
              (thetaSeq (2 * γSq) p c m.castSucc * thetaSeq (2 * γSq) p c m.succ)) =
            S_in + (p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ) /
              (θ_in * thetaSeq (2 * γSq) p c (Fin.last (d + 1))) := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc]
          congr 1
          · dsimp only [S_in]
            simp only [Finset.sum_filter, Fin.castSucc_lt_castSucc_iff, Fin.succ_castSucc]
          · simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.succ_last]; rfl
        have ha_sq : a ^ 2 = p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
          dsimp only [a]; rw [show sflBk p (Fin.last d).castSucc = ProbabilityTheory.sflRdtB p _
            from rfl, ProbabilityTheory.sflRdtB_def]
          exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
        have hstep : θ_in - c_out * a ^ 2 = thetaSeq (2 * γSq) p c (Fin.last (d + 1)) :=
          (thetaSeq_step_last (2 * γSq) p c hp).symm
        rw [hsum_split, ← ha_sq, hstep]
        set θ_out : ℝ := thetaSeq (2 * γSq) p c (Fin.last (d + 1))
        have hv_nn : 0 ≤ θ_in / θ_out := by
          rw [← inv_div θ_out θ_in]; exact (inv_pos.mpr hratio).le
        have hlin : u + a * (c_out * a * u / θ_out) = u * (θ_in / θ_out) := by
          rw [← hstep]; exact tilt_mean_eq u a θ_in c_out (by rw [hstep]; exact hθ_out_ne)
        rw [Real.coe_toNNReal _ hv_nn, hlin]
        field_simp [hθ_in_ne, hθ_out_ne]; ring

/-- **Exact Gaussian tilt closed-form theorem (`eq:ovlpeq2` repaired)**: across both `γSq > 0`
(under `ParisiThetaAdmissible`) and negative `-γSq` (`hopflrdt.tex:2048`), `ovlpQFormula` equals
`α * (p_r / Θ_r^2 + ∑_{m > j} (p_m - p_{m+1}) / (Θ_m Θ_{m+1}))`. -/
theorem ovlpQFormula_eq_thetaSeq {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ}
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (j : Fin d) :
    ovlpQFormula α d p c γSq j =
      α * (p (Fin.castSucc (Fin.last d)) / (thetaSeq (2 * γSq) p c (Fin.last d)) ^ 2 +
        ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
          (p m.castSucc.castSucc - p m.castSucc.succ) /
            (thetaSeq (2 * γSq) p c m.castSucc * thetaSeq (2 * γSq) p c m.succ)) := by
  have hc0 : c 0 ≠ 0 := by rw [h.2.2.2.2.2.2.1]; exact one_ne_zero
  have hc_in : ∀ k : Fin d, c k.castSucc.succ ≠ 0 := fun k ↦ (h.c_inner_pos k).ne'
  rw [ovlpQFormula_def]
  simp_rw [ovlpQKernel_eq p c γSq h.2.2.1 hc0 hc_in hadm j]
  set θ_d := thetaSeq (2 * γSq) p c (Fin.last d)
  set S := ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
    (p m.castSucc.castSucc - p m.castSucc.succ) /
      (thetaSeq (2 * γSq) p c m.castSucc * thetaSeq (2 * γSq) p c m.succ)
  have hfn : (fun u_out : ℝ ↦ (sflBk p (Fin.last d) * u_out) ^ 2 / θ_d ^ 2 + S) =
      fun u_out ↦ (sflBk p (Fin.last d) ^ 2 / θ_d ^ 2) * u_out ^ 2 + S := by ext u; ring
  rw [hfn, integral_add (f := fun u_out ↦ (sflBk p (Fin.last d) ^ 2 / θ_d ^ 2) * u_out ^ 2)
      (g := fun _ ↦ S) ((integrable_sq_gauss 0 1).const_mul _) (integrable_const S),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_sq_gaussianReal]
  have hb_sq : sflBk p (Fin.last d) ^ 2 = p (Fin.castSucc (Fin.last d)) := by
    rw [show sflBk p (Fin.last d) = ProbabilityTheory.sflRdtB p _ from rfl,
      ProbabilityTheory.sflRdtB_sq h (Fin.last d), Fin.succ_last, h.2.1, sub_zero]
  rw [hb_sq]; simp

/-- Exact `r = 3` (`d = 2`) closed forms for `q̂_2` and `q̂_3` (`eq:thm3eq7a1`–`eq:thm3eq8a1`). -/
theorem ovlpQFormula_r3_closed (α : ℝ) {p q c : Fin 4 → ℝ}
    (h : HasSflRdtAdmissibleParams 2 p q c) {γSq : ℝ}
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    let θ₁ := 2 * γSq - c 1 * (p 0 - p 1)
    let θ₂ := θ₁ - c 2 * (p 1 - p 2)
    ovlpQFormula α 2 p c γSq 0 = α * (p 2 / θ₂ ^ 2 + (p 1 - p 2) / (θ₁ * θ₂)) ∧
      ovlpQFormula α 2 p c γSq 1 = α * (p 2 / θ₂ ^ 2) := by
  have h0 := ovlpQFormula_eq_thetaSeq α h hadm 0
  have h1 := ovlpQFormula_eq_thetaSeq α h hadm 1
  have ht1 : thetaSeq (2 * γSq) p c 1 = 2 * γSq - c 1 * (p 0 - p 1) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, thetaSeq_step,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, thetaSeq_zero]; rfl
  have ht2 : thetaSeq (2 * γSq) p c (Fin.last 2) =
      (2 * γSq - c 1 * (p 0 - p 1)) - c 2 * (p 1 - p 2) := by
    rw [show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, thetaSeq_step,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, ht1]; rfl
  rw [show Finset.univ.filter (fun m : Fin 2 ↦ (0 : Fin 2) < m) = {1} from by
        ext m; fin_cases m <;> simp, Finset.sum_singleton,
    show (Fin.last 2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
    show (1 : Fin 2).succ = Fin.last 2 from rfl, ht1, ht2] at h0
  rw [show Finset.univ.filter (fun m : Fin 2 ↦ (1 : Fin 2) < m) = ∅ from by
        ext m; fin_cases m <;> simp, Finset.sum_empty, add_zero,
    show (Fin.last 2 : Fin 3).castSucc = (2 : Fin 4) from rfl, ht2] at h1
  exact ⟨h0, h1⟩

/-- Exact link between `∂barψ_{rd}/∂p_{j+1}` (`barPsiRdPDeriv`) and `ovlpQFormula`. -/
theorem barPsiRdPDeriv_eq_ovlpQFormula_sub {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ}
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (j : Fin d) :
    barPsiRdPDeriv α p q c γSq 1 j =
      ((c j.castSucc.succ - c j.succ.succ) / 2) *
        (ovlpQFormula α d p c γSq j - q j.castSucc.succ) := by
  rw [barPsiRdPDeriv_def, one_mul, ovlpQFormula_eq_thetaSeq α h hadm j]

/-- Positive-model (`s = 1`) stationarity equivalence: for `c_{j+1} ≠ c_{j+2}`,
`∂barψ_{rd}/∂p_{j+1} = 0 ↔ q_{j+1} = ovlpQFormula α d p c γSq j` (`hopflrdt.tex:1599–1600`). -/
theorem barPsiRdPDeriv_eq_zero_iff_ovlpQFormula {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ}
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (j : Fin d)
    (hc_ne : c j.castSucc.succ ≠ c j.succ.succ) :
    barPsiRdPDeriv α p q c γSq 1 j = 0 ↔ q j.castSucc.succ = ovlpQFormula α d p c γSq j := by
  rw [barPsiRdPDeriv_eq_ovlpQFormula_sub α h hadm j, mul_eq_zero]
  have hpre : (c j.castSucc.succ - c j.succ.succ) / 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hc_ne) two_ne_zero
  simp only [hpre, false_or, sub_eq_zero]
  exact eq_comm

/-- Negative-model (`s = -1`, `hopflrdt.tex:2048`) stationarity equivalence: for `0 < γSq` and
`c_{j+1} ≠ c_{j+2}`, `∂barψ_{rd}/∂p_{j+1} = 0 ↔ q_{j+1} = ovlpQFormula α d p c (-γSq) j`. -/
theorem barPsiRdPDeriv_neg_eq_zero_iff_ovlpQFormula {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ} (hγ : 0 < γSq) (j : Fin d)
    (hc_ne : c j.castSucc.succ ≠ c j.succ.succ) :
    barPsiRdPDeriv α p q c γSq (-1) j = 0 ↔
      q j.castSucc.succ = ovlpQFormula α d p c (-γSq) j := by
  have hadm : ParisiThetaAdmissible (2 * (-γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) :=
    (parisiThetaSeq_neg_of_neg (sflRdtInnerB p) (sflRdtInnerExp c) (by linarith)
      (fun i ↦ (ProbabilityTheory.sflRdtInnerExp_pos h i).le)).1
  have hsym : barPsiRdPDeriv α p q c γSq (-1) j = barPsiRdPDeriv α p q c (-γSq) 1 j := by
    rw [barPsiRdPDeriv_def, barPsiRdPDeriv_def,
      show (-1 : ℝ) * (2 * γSq) = 1 * (2 * (-γSq)) by ring]
  rw [hsym]
  exact barPsiRdPDeriv_eq_zero_iff_ovlpQFormula α h hadm j hc_ne

/-! ### 4. Erratum #2 (`erratum_eq_ovlpeq2_counterexample`) -/

private lemma phiOpBinProd_step_fst {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ) (g : ℝ → ℝ) :
    ∫ z : ℝ × ℝ, ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h + sflCk q (Fin.last d).castSucc * z.2)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h) * g z.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ z₁ : ℝ, g z₁ ∂(gaussianReal 0 1) := by
  let w : ℝ → ℝ := fun z₂ ↦ (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
    (h + sflCk q (Fin.last d).castSucc * z₂)) ^
    (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) / zetaBinSeq (d + 1) q c h
  rw [show (fun z : ℝ × ℝ ↦ w z.2 * g z.1) = fun z ↦ g z.1 * w z.2 from
      funext fun z ↦ mul_comm _ _,
    integral_prod_mul (f := g) (g := w)]
  have hZ_ne : zetaBinSeq (d + 1) q c h ≠ 0 :=
    ((zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h).ne'
  have hw_one : ∫ z₂ : ℝ, w z₂ ∂(gaussianReal 0 1) = 1 := by
    dsimp only [w]; rw [integral_div, ← zetaBinSeq_succ d q c h, div_self hZ_ne]
  rw [hw_one, mul_one]

private lemma phiOpBinProd_fst_eq :
    ∀ (d : ℕ) (p q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (u h : ℝ), phiOpBinProd d p q c u h (fun u' _ ↦ u') = u
  | 0, _, _, _, _, _, u, _ => rfl
  | d + 1, p, q, c, hc0, hc_in, u, h => by
      have ih := fun u' h' ↦ phiOpBinProd_fst_eq d (fun i ↦ p i.castSucc) (fun i ↦ q i.castSucc)
        (fun i ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc) u' h'
      rw [phiOpBinProd_succ]; simp_rw [ih]
      rw [phiOpBinProd_step_fst q c hc0 hc_in h (fun z₁ ↦ u + sflBk p (Fin.last d).castSucc * z₁),
        integral_add (f := fun _ ↦ u) (g := fun z₁ ↦ sflBk p (Fin.last d).castSucc * z₁)
          (integrable_const u) ((integrable_id_gauss 0 1).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
        mul_zero, add_zero]

private lemma ovlpQRawKernel_eq :
    ∀ {d : ℕ} (p q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (γSq : ℝ) (j : Fin d) (u h : ℝ),
      ovlpQRawKernel p q c γSq j u h =
        (u ^ 2 + ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m), sflBk p m.castSucc ^ 2) /
          (2 * γSq) ^ 2
  | 0, _, _, _, _, _, _, j, _, _ => Fin.elim0 j
  | d + 1, p, q, c, hc0, hc_in, γSq, j, u, h => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · have hlin : ∀ (d' : ℕ) (p' q' c' : Fin (d' + 2) → ℝ) (u' h' a : ℝ) (F : ℝ → ℝ → ℝ),
            phiOpBinProd d' p' q' c' u' h' (fun x y ↦ a * F x y) =
              a * phiOpBinProd d' p' q' c' u' h' F := by
          intro d'; induction d' with
          | zero => intros; rfl
          | succ d' ih =>
              intro p' q' c' u' h' a F; rw [phiOpBinProd_succ, phiOpBinProd_succ]
              simp_rw [ih _ _ _ _ _ a F, mul_left_comm _ a, integral_const_mul]
        have hby : (fun u' (_ : ℝ) ↦ barYOpt γSq u') = fun u' _ ↦ (2 * γSq)⁻¹ * u' := by
          ext u' _; rw [barYOpt_def, div_eq_inv_mul]
        rw [ovlpQRawKernel, Fin.lastCases_last, hby, hlin (d + 1) p q c u h (2 * γSq)⁻¹ _,
          phiOpBinProd_fst_eq (d + 1) p q c hc0 hc_in u h,
          Finset.filter_eq_empty_iff.mpr fun m _ ↦ not_lt.mpr (Fin.le_last m),
          Finset.sum_empty, add_zero]
        ring
      · have ih := fun u' h' ↦ ovlpQRawKernel_eq (fun k ↦ p k.castSucc) (fun k ↦ q k.castSucc)
          (fun k ↦ c k.castSucc) hc0 (fun k ↦ hc_in k.castSucc) γSq i u' h'
        set b : ℝ := sflBk p (Fin.last d).castSucc
        set S_in : ℝ :=
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ i < k), sflBk p k.castSucc.castSucc ^ 2
        have hS_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ i < m),
            sflBk (fun k ↦ p k.castSucc) m.castSucc ^ 2) = S_in :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [show sflBk (fun j ↦ p j.castSucc) k.castSucc =
                ProbabilityTheory.sflRdtB (fun j ↦ p j.castSucc) k.castSucc from rfl,
              show sflBk p k.castSucc.castSucc = ProbabilityTheory.sflRdtB p k.castSucc.castSucc
                from rfl, ProbabilityTheory.sflRdtB_def, ProbabilityTheory.sflRdtB_def]; rfl
        change ovlpQRawKernel p q c γSq i.castSucc u h = _
        rw [ovlpQRawKernel, Fin.lastCases_castSucc]; simp_rw [ih, hS_eq]
        rw [phiOpBinProd_step_fst q c hc0 hc_in h
            (fun z₁ ↦ ((u + b * z₁) ^ 2 + S_in) / (2 * γSq) ^ 2),
          integral_div, integral_add (f := fun z₁ ↦ (u + b * z₁) ^ 2) (g := fun _ ↦ S_in)
            (integrable_add_mul_sq_gaussianReal u b 0 1) (integrable_const _),
          integral_add_mul_sq_gaussianReal, integral_const, probReal_univ, one_smul]
        have hsum_split : (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ i.castSucc < k),
            sflBk p k.castSucc ^ 2) = S_in + b ^ 2 := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc]
          congr 1
          · dsimp only [S_in]; simp only [Finset.sum_filter, Fin.castSucc_lt_castSucc_iff]
          · simp [Fin.castSucc_lt_last, b]
        rw [hsum_split]; simp only [NNReal.coe_one, mul_one, mul_zero, add_zero]; ring

private lemma sum_tail_sub_eq :
    ∀ {d : ℕ} (f : Fin (d + 2) → ℝ) (j : Fin d),
      (f (Fin.last d).castSucc - f (Fin.last d).succ) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
          (f m.castSucc.castSucc - f m.castSucc.succ) =
        f j.castSucc.succ - f (Fin.last d).succ
  | 0, _, j => Fin.elim0 j
  | d + 1, f, j => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · rw [Finset.filter_eq_empty_iff.mpr fun m _ ↦ not_lt.mpr (Fin.le_last m),
          Finset.sum_empty, add_zero]; rfl
      · rw [Finset.sum_filter, Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]
        have ih := sum_tail_sub_eq (fun x : Fin (d + 2) ↦ f x.castSucc) i
        simp only [Finset.sum_filter, Fin.succ_castSucc, Fin.succ_last] at ih ⊢
        linarith [ih]

private lemma sum_tail_sflBk_sq {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (j : Fin d) :
    sflBk p (Fin.last d) ^ 2 +
      ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m), sflBk p m.castSucc ^ 2 =
      p j.castSucc.succ := by
  have hsq (k : Fin (d + 1)) : sflBk p k ^ 2 = p k.castSucc - p k.succ := by
    rw [show sflBk p k = ProbabilityTheory.sflRdtB p k from rfl, ProbabilityTheory.sflRdtB_sq h k]
  simp_rw [hsq]
  rw [sum_tail_sub_eq p j, Fin.succ_last, h.2.1, sub_zero]

/-- Closed-form collapse of the literal paper formula `ovlpQRawPaper` (`eq:ovlpeq2`):
because `Φ^{(bin)}` decouples `(u, h)`,
`ovlpQRawPaper α d p q c γSq j = α * p_{j+2} / (2 γSq)^2`. -/
theorem ovlpQRawPaper_eq {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq : ℝ) (j : Fin d) :
    ovlpQRawPaper α d p q c γSq j = α * p j.castSucc.succ / (2 * γSq) ^ 2 := by
  have hc0 : 0 < c 0 := by rw [h.2.2.2.2.2.2.1]; exact zero_lt_one
  rw [ovlpQRawPaper_def]
  simp_rw [ovlpQRawKernel_eq p q c hc0 h.c_inner_pos γSq j]
  set S := ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m), sflBk p m.castSucc ^ 2
  rw [show (fun z_out : ℝ × ℝ ↦ ((sflBk p (Fin.last d) * z_out.1) ^ 2 + S) / (2 * γSq) ^ 2) =
        fun z_out ↦ (((0 + sflBk p (Fin.last d) * z_out.1) ^ 2 + S) / (2 * γSq) ^ 2) * (1 : ℝ)
      from funext fun _ ↦ by simp only [zero_add, mul_one],
    integral_prod_mul (f := fun z₁ ↦ ((0 + sflBk p (Fin.last d) * z₁) ^ 2 + S) / (2 * γSq) ^ 2)
      (g := fun _ ↦ (1 : ℝ)),
    integral_const, probReal_univ, one_smul, mul_one, integral_div,
    integral_add (f := fun z₁ ↦ (0 + sflBk p (Fin.last d) * z₁) ^ 2) (g := fun _ ↦ S)
      (integrable_add_mul_sq_gaussianReal 0 (sflBk p (Fin.last d)) 0 1) (integrable_const S),
    integral_add_mul_sq_gaussianReal, integral_const, probReal_univ, one_smul]
  simp only [NNReal.coe_one, mul_zero, zero_add, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [sum_tail_sflBk_sq h j]; ring

/-- **Erratum #2 (`hopflrdt.tex:1590–1596`, `eq:ovlpeq2`)**: using `Φ^{(bin)}` instead of
`Φ^{(sph)}` in `eq:ovlpeq2` (`ovlpQRawPaper`) evaluates `q̂_3` to `1 / 16` at the genuine
admissible parameter point `d = 2, α = 1, γSq = 1, p = ![1, 1/2, 1/4, 0], q = ![1, 0, 0, 0],
c = ![1, 1, 1, 0], j = 1`, whereas the repaired spherical formula `ovlpQFormula` evaluates to
`4 / 25`. -/
theorem erratum_eq_ovlpeq2_counterexample :
    let p : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 0]
    let q : Fin 4 → ℝ := ![1, 0, 0, 0]
    let c : Fin 4 → ℝ := ![1, 1, 1, 0]
    HasSflRdtAdmissibleParams 2 p q c ∧
      ParisiThetaAdmissible 2 (sflRdtInnerB p) (sflRdtInnerExp c) ∧
      ovlpQRawPaper 1 2 p q c 1 1 = 1 / 16 ∧
      ovlpQFormula 1 2 p c 1 1 = 4 / 25 ∧
      ovlpQRawPaper 1 2 p q c 1 1 ≠ ovlpQFormula 1 2 p c 1 1 := by
  intro p q c
  have hp_anti : Antitone p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [p]
  have hq_anti : Antitone q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [q]
  have hadm : HasSflRdtAdmissibleParams 2 p q c := by
    refine ⟨rfl, rfl, hp_anti, rfl, rfl, hq_anti, rfl, rfl, fun k ↦ ?_⟩
    fin_cases k <;> norm_num [c]
  have hsum_lt : ∑ i : Fin 2, sflRdtInnerExp c i * sflRdtInnerB p i ^ 2 < 2 := by
    have hb0 : sflRdtInnerB p 0 ^ 2 = 1 / 4 := by
      change ProbabilityTheory.sflRdtB p (Fin.rev (0 : Fin 2)).castSucc ^ 2 = 1 / 4
      rw [ProbabilityTheory.sflRdtB_sq hadm]; norm_num [p]
    have hb1 : sflRdtInnerB p 1 ^ 2 = 1 / 2 := by
      change ProbabilityTheory.sflRdtB p (Fin.rev (1 : Fin 2)).castSucc ^ 2 = 1 / 2
      rw [ProbabilityTheory.sflRdtB_sq hadm]; norm_num [p]
    rw [Fin.sum_univ_two, show sflRdtInnerExp c 0 = 1 from rfl,
      show sflRdtInnerExp c 1 = 1 from rfl, hb0, hb1]; norm_num
  have htheta : ParisiThetaAdmissible 2 (sflRdtInnerB p) (sflRdtInnerExp c) :=
    (parisiThetaSeq_pos_of_sum_lt (sflRdtInnerB p) (sflRdtInnerExp c) two_pos
      (fun i ↦ (ProbabilityTheory.sflRdtInnerExp_pos hadm i).le) hsum_lt).1
  have hraw : ovlpQRawPaper 1 2 p q c 1 1 = 1 / 16 := by
    rw [ovlpQRawPaper_eq 1 hadm 1 1]; norm_num [p]
  have hrep : ovlpQFormula 1 2 p c 1 1 = 4 / 25 := by
    rw [(ovlpQFormula_r3_closed 1 hadm (by simpa only [mul_one] using htheta)).2]
    norm_num [p, c]
  exact ⟨hadm, htheta, hraw, hrep, by rw [hraw, hrep]; norm_num⟩

end Papers.arxiv_2312_00071

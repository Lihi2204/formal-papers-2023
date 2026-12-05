module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhu Wang, Shuaishuai Guo, Yiqin Deng,
   Haixia Zhang, Yuguang Fang, "Privacy-Preserving Task-Oriented Semantic Communications Against
   Model Inversion Attacks", arXiv:2312.03252 (v1), https://arxiv.org/abs/2312.03252. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03252.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variational Information Bottleneck Upper Bound

Formalization of Section III.B and Appendix A (`\label{VIBLoss}`, `\label{RVIBLoss}`, Eqs. (16)–(17)
and (28)–(34)) of Wang, Guo, Deng, Zhang, and Fang, *Privacy-Preserving Task-Oriented Semantic
Communications Against Model Inversion Attacks* (`arXiv:2312.03252v1`).

## Main declarations

- `Papers.arxiv_2312_03252.measureMutualInfo_le_variationalKL`: measure-theoretic variational
  upper bound $I(\hat{Z}; S) \le D(P_{(S,\hat{Z})} \Vert P_S \otimes Q_{\hat{Z}})$ on arbitrary
  measurable spaces via `InformationTheory.mutualInfo_le_klDiv_fst_prod`.
- `Papers.arxiv_2312_03252.measureVariationalKL_eq_mutualInfo_add_klDiv`: exact variational gap
  decomposition $D(P_{(S,\hat{Z})} \Vert P_S \otimes Q) = I(\hat{Z}; S) + D(P_{\hat{Z}} \Vert Q)$
  (Eq. (29)).
- `Papers.arxiv_2312_03252.DiscreteVIBModel`: finite-alphabet joint source-label distribution
  $p(s, y)$, encoder-channel transition kernel $p_\theta(\hat{z} \mid s)$ under the Markov chain
  $Y - S - \hat{Z}$, variational marginal $q(\hat{z})$, and variational inference decoder
  $q_\phi(y \mid \hat{z})$.
- `Papers.arxiv_2312_03252.DiscreteVIBModel.mutualInfoZS_le_expectedCondKL`: Appendix A upper
  bound $I(\hat{Z}; S) \le \mathbb{E}_{p(s,y)}[D_{\mathrm{KL}}(p_\theta(\cdot \mid s) \Vert q)]$
  (Eq. (30)).
- `Papers.arxiv_2312_03252.DiscreteVIBModel.expectedLogVariational_le_mutualInfoZY`: Appendix A
  lower bound $\mathbb{E}_{p(s,y)}\mathbb{E}_{p_\theta(\hat{z} \mid s)}[\log q_\phi(y \mid \hat{z})]
  \le I(\hat{Z}; Y)$ (Eq. (33)).
- `Papers.arxiv_2312_03252.DiscreteVIBModel.ibLoss_le_vibLoss`: main Appendix A theorem
  $\mathcal{L}_{\mathrm{IB}} \le \overline{\mathcal{L}}_{\mathrm{VIB}}$ for all $\beta \ge 0$
  (Eq. (34)).
- `Papers.arxiv_2312_03252.empiricalVIBLoss`: Monte Carlo variational IB estimator (Eq. (17)).

## Source correspondence

- `Main.tex` (`\label{IZS}`–`\label{izsub}`, Eqs. (28)–(30)): `measureMutualInfo_le_variationalKL`,
  `measureVariationalKL_eq_mutualInfo_add_klDiv`, `DiscreteVIBModel.mutualInfoZS_le_expectedCondKL`.
- `Main.tex` (`\label{izy}`–`\label{izyvlb}`, Eqs. (31)–(33)):
  `DiscreteVIBModel.expectedLogVariational_le_mutualInfoZY`.
- `Main.tex` (`\label{VIBLoss}`, Eq. (16); `\label{ibvub}`, Eq. (34); `\label{RVIBLoss}`, Eq. (17)):
  `DiscreteVIBModel.vibLoss`, `DiscreteVIBModel.ibLoss_le_vibLoss`, `empiricalVIBLoss`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03252

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

/-! ### Measure-theoretic variational upper bound on mutual information -/

/-- **Measure-theoretic variational upper bound on $I(\hat{Z}; S)$** (Eqs. (28)–(30)): for any
joint probability measure `ρSZ` on `𝒮 × 𝒵` and any variational marginal probability measure `Q` on
`𝒵`, `InformationTheory.mutualInfo ρSZ ≤ InformationTheory.klDiv ρSZ (ρSZ.fst.prod Q)`. -/
theorem measureMutualInfo_le_variationalKL {𝒮 𝒵 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒵]
    (ρSZ : Measure (𝒮 × 𝒵)) (Q : Measure 𝒵) [IsProbabilityMeasure ρSZ] [IsProbabilityMeasure Q] :
    InformationTheory.mutualInfo ρSZ ≤ InformationTheory.klDiv ρSZ (ρSZ.fst.prod Q) :=
  InformationTheory.mutualInfo_le_klDiv_fst_prod ρSZ Q

/-- Exact variational gap decomposition $D(P_{(S,\hat{Z})} \Vert P_S \otimes Q) =
I(\hat{Z}; S) + D(P_{\hat{Z}} \Vert Q)$ (Eq. (29)). -/
theorem measureVariationalKL_eq_mutualInfo_add_klDiv {𝒮 𝒵 : Type*} [MeasurableSpace 𝒮]
    [MeasurableSpace 𝒵] (ρSZ : Measure (𝒮 × 𝒵)) (Q : Measure 𝒵)
    [IsProbabilityMeasure ρSZ] [IsProbabilityMeasure Q] :
    InformationTheory.klDiv ρSZ (ρSZ.fst.prod Q) =
      InformationTheory.mutualInfo ρSZ + InformationTheory.klDiv ρSZ.snd Q :=
  InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρSZ Q

/-! ### Elementary discrete KL and entropy helpers -/

/-- Pointwise Gibbs inequality: `p - q ≤ p * Real.log (p / q)` for `0 ≤ p` and `0 < q`. -/
private lemma sub_le_mul_log_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hneg : -(p * Real.log (q / p)) ≤ p * Real.log (p / q) := by
      rw [← mul_neg, ← Real.log_inv, inv_div]
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hmul_eq : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    linarith

/-- Discrete Gibbs inequality: if `0 ≤ p i`, `0 < q i`, and `∑ i, p i = ∑ i, q i`, then
`0 ≤ ∑ i, p i * Real.log (p i / q i)`. -/
private lemma sum_mul_log_div_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hsum : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have h1 : (∑ i, p i) - (∑ i, q i) ≤ ∑ i, p i * Real.log (p i / q i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sub_le_mul_log_div (hp i) (hq i)
  linarith

/-- Nonnegativity of discrete Shannon entropy `-∑ y, p y * Real.log (p y)` for a probability
distribution `0 ≤ p y ≤ 1`. -/
private lemma neg_sum_mul_log_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∀ y, p y ≤ 1) :
    0 ≤ -∑ y, p y * Real.log (p y) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  rcases eq_or_lt_of_le (hp0 y) with h0 | hpos
  · simp [← h0]
  · have hlog : Real.log (p y) ≤ 0 := Real.log_nonpos hpos.le (hp1 y)
    nlinarith

/-! ### Finite-alphabet Variational Information Bottleneck model (Appendix A) -/

/-- Finite-alphabet Variational Information Bottleneck probability model satisfying the Markov
chain $Y - S - \hat{Z}$ (`p(s, y, z) = p(s, y) p_\theta(z \mid s)`), with variational marginal
$q(\hat{z})$ and variational conditional classifier $q_\phi(y \mid \hat{z})$. -/
structure DiscreteVIBModel (𝒮 𝒴 𝒵 : Type*) [Fintype 𝒮] [Fintype 𝒴] [Fintype 𝒵] where
  /-- Joint source-label probability mass `p(s, y)`. -/
  pSY : 𝒮 → 𝒴 → ℝ
  /-- Encoder-channel transition probability `p_θ(z | s)`. -/
  pZGivenS : 𝒮 → 𝒵 → ℝ
  /-- Variational latent marginal `q(z)`. -/
  qZ : 𝒵 → ℝ
  /-- Variational inference decoder `q_φ(y | z)`. -/
  qYGivenZ : 𝒵 → 𝒴 → ℝ
  pSY_nonneg : ∀ s y, 0 ≤ pSY s y
  pSY_sum : ∑ s, ∑ y, pSY s y = 1
  pZGivenS_nonneg : ∀ s z, 0 ≤ pZGivenS s z
  pZGivenS_sum : ∀ s, ∑ z, pZGivenS s z = 1
  qZ_pos : ∀ z, 0 < qZ z
  qZ_sum : ∑ z, qZ z = 1
  qYGivenZ_pos : ∀ z y, 0 < qYGivenZ z y
  qYGivenZ_sum : ∀ z, ∑ y, qYGivenZ z y = 1

namespace DiscreteVIBModel

variable {𝒮 𝒴 𝒵 : Type*} [Fintype 𝒮] [Fintype 𝒴] [Fintype 𝒵] (M : DiscreteVIBModel 𝒮 𝒴 𝒵)

/-- Source marginal `p(s) = ∑ y, p(s, y)`. -/
def pS (s : 𝒮) : ℝ := ∑ y, M.pSY s y

/-- Label marginal `p(y) = ∑ s, p(s, y)`. -/
def pY (y : 𝒴) : ℝ := ∑ s, M.pSY s y

/-- Joint `(S, Y, ZHat)` distribution `p(s, y, z) = p(s, y) * p_θ(z | s)`. -/
def pSYZ (s : 𝒮) (y : 𝒴) (z : 𝒵) : ℝ := M.pSY s y * M.pZGivenS s z

/-- Joint `(S, ZHat)` distribution `p(s, z) = p(s) * p_θ(z | s)`. -/
def pSZ (s : 𝒮) (z : 𝒵) : ℝ := M.pS s * M.pZGivenS s z

/-- Latent marginal `p(z) = ∑ s, p(s, z)`. -/
def pZ (z : 𝒵) : ℝ := ∑ s, M.pSZ s z

/-- Joint `(ZHat, Y)` distribution `p(z, y) = ∑ s, p(s, y, z)`. -/
def pZY (z : 𝒵) (y : 𝒴) : ℝ := ∑ s, M.pSYZ s y z

lemma pS_nonneg (s : 𝒮) : 0 ≤ M.pS s :=
  Finset.sum_nonneg fun y _ ↦ M.pSY_nonneg s y

lemma pS_sum : ∑ s, M.pS s = 1 := M.pSY_sum

lemma pS_le_one (s : 𝒮) : M.pS s ≤ 1 := by
  calc
    M.pS s ≤ ∑ s', M.pS s' :=
      Finset.single_le_sum (fun s' _ ↦ M.pS_nonneg s') (Finset.mem_univ s)
    _ = 1 := M.pS_sum

lemma pY_nonneg (y : 𝒴) : 0 ≤ M.pY y :=
  Finset.sum_nonneg fun s _ ↦ M.pSY_nonneg s y

lemma pY_sum : ∑ y, M.pY y = 1 := by
  rw [← M.pSY_sum, Finset.sum_comm]
  rfl

lemma pY_le_one (y : 𝒴) : M.pY y ≤ 1 := by
  calc
    M.pY y ≤ ∑ y', M.pY y' :=
      Finset.single_le_sum (fun y' _ ↦ M.pY_nonneg y') (Finset.mem_univ y)
    _ = 1 := M.pY_sum

lemma pSZ_nonneg (s : 𝒮) (z : 𝒵) : 0 ≤ M.pSZ s z :=
  mul_nonneg (M.pS_nonneg s) (M.pZGivenS_nonneg s z)

lemma pZ_nonneg (z : 𝒵) : 0 ≤ M.pZ z :=
  Finset.sum_nonneg fun s _ ↦ M.pSZ_nonneg s z

lemma pZ_sum : ∑ z, M.pZ z = 1 := by
  simp only [pZ, pSZ]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.pZGivenS_sum, mul_one, M.pS_sum]

lemma pZY_nonneg (z : 𝒵) (y : 𝒴) : 0 ≤ M.pZY z y :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.pSY_nonneg s y) (M.pZGivenS_nonneg s z)

lemma sum_y_pZY (z : 𝒵) : ∑ y, M.pZY z y = M.pZ z := by
  simp only [pZY, pSYZ, pZ, pSZ, pS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul]

lemma sum_z_pZY (y : 𝒴) : ∑ z, M.pZY z y = M.pY y := by
  simp only [pZY, pSYZ, pY]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, M.pZGivenS_sum, mul_one]

/-- Mutual information $I(\hat{Z}; S)$ (Eq. (28)). -/
noncomputable def mutualInfoZS : ℝ :=
  ∑ s, ∑ z, M.pSZ s z * Real.log (M.pSZ s z / (M.pS s * M.pZ z))

/-- Mutual information $I(\hat{Z}; Y)$ (Eq. (31)). -/
noncomputable def mutualInfoZY : ℝ :=
  ∑ z, ∑ y, M.pZY z y * Real.log (M.pZY z y / (M.pZ z * M.pY y))

/-- Exact Information Bottleneck loss $\mathcal{L}_{\mathrm{IB}} = -I(\hat{Z}; Y) +
\beta I(\hat{Z}; S)$ (Eq. (4)). -/
noncomputable def ibLoss (β : ℝ) : ℝ :=
  -M.mutualInfoZY + β * M.mutualInfoZS

/-- Expected conditional KL term $\mathbb{E}_{p(s,y)}[D_{\mathrm{KL}}(p_\theta(\cdot \mid s)
\Vert q)]$ (Eq. (30)). -/
noncomputable def expectedCondKL : ℝ :=
  ∑ s, ∑ y, M.pSY s y * (∑ z, M.pZGivenS s z * Real.log (M.pZGivenS s z / M.qZ z))

/-- Expected variational log-likelihood $\mathbb{E}_{p(s,y)}\mathbb{E}_{p_\theta(\hat{z} \mid s)}
[\log q_\phi(y \mid \hat{z})]$ (Eq. (33)). -/
noncomputable def expectedLogVariational : ℝ :=
  ∑ s, ∑ y, M.pSY s y * (∑ z, M.pZGivenS s z * Real.log (M.qYGivenZ z y))

/-- Tractable variational Information Bottleneck upper bound $\overline{\mathcal{L}}_{\mathrm{VIB}}$
(Eq. (16) / Eq. (34)). -/
noncomputable def vibLoss (β : ℝ) : ℝ :=
  ∑ s, ∑ y, M.pSY s y *
    ((∑ z, M.pZGivenS s z * (-Real.log (M.qYGivenZ z y))) +
      β * (∑ z, M.pZGivenS s z * Real.log (M.pZGivenS s z / M.qZ z)))

/-- Algebraic expansion `vibLoss β = -expectedLogVariational + β * expectedCondKL`. -/
theorem vibLoss_eq_sub_add (β : ℝ) :
    M.vibLoss β = -M.expectedLogVariational + β * M.expectedCondKL := by
  simp only [vibLoss, expectedLogVariational, expectedCondKL, mul_add, Finset.sum_add_distrib,
    mul_neg, Finset.sum_neg_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ by ring

/-- **Appendix A Upper Bound on $I(\hat{Z}; S)$** (Eqs. (28)–(30)):
`mutualInfoZS ≤ expectedCondKL`, because
`expectedCondKL - mutualInfoZS = D_KL(p_Z || q_Z) ≥ 0`. -/
theorem mutualInfoZS_le_expectedCondKL :
    M.mutualInfoZS ≤ M.expectedCondKL := by
  have hexp : M.expectedCondKL =
      ∑ s, ∑ z, M.pSZ s z * Real.log (M.pZGivenS s z / M.qZ z) := by
    simp only [expectedCondKL, pSZ, pS]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.sum_mul, Finset.mul_sum]
  have hsplit : ∀ s z,
      M.pSZ s z * Real.log (M.pZGivenS s z / M.qZ z) =
        M.pSZ s z * Real.log (M.pSZ s z / (M.pS s * M.pZ z)) +
          M.pSZ s z * Real.log (M.pZ z / M.qZ z) := by
    intro s z
    by_cases hsz : M.pSZ s z = 0
    · simp [hsz]
    · have hsz_pos : 0 < M.pSZ s z := lt_of_le_of_ne (M.pSZ_nonneg s z) (Ne.symm hsz)
      have hs_pos : 0 < M.pS s := lt_of_le_of_ne (M.pS_nonneg s) fun h0 ↦
        hsz (by simp [pSZ, ← h0])
      have hzs_pos : 0 < M.pZGivenS s z := lt_of_le_of_ne (M.pZGivenS_nonneg s z) fun h0 ↦
        hsz (by simp [pSZ, ← h0])
      have hz_pos : 0 < M.pZ z := lt_of_lt_of_le hsz_pos
        (Finset.single_le_sum (fun s' _ ↦ M.pSZ_nonneg s' z) (Finset.mem_univ s))
      have hratio : M.pZGivenS s z / M.qZ z =
          (M.pSZ s z / (M.pS s * M.pZ z)) * (M.pZ z / M.qZ z) := by
        simp only [pSZ]
        field_simp [hs_pos.ne', hz_pos.ne', (M.qZ_pos z).ne']
      rw [hratio, Real.log_mul (div_pos hsz_pos (mul_pos hs_pos hz_pos)).ne'
        (div_pos hz_pos (M.qZ_pos z)).ne', mul_add]
  have hkl_nonneg : 0 ≤ ∑ z, M.pZ z * Real.log (M.pZ z / M.qZ z) :=
    sum_mul_log_div_nonneg M.pZ_nonneg M.qZ_pos (M.pZ_sum.trans M.qZ_sum.symm)
  have hdiff : M.expectedCondKL - M.mutualInfoZS =
      ∑ z, M.pZ z * Real.log (M.pZ z / M.qZ z) := by
    rw [hexp, mutualInfoZS]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ s, ∑ z, M.pSZ s z * Real.log (M.pZ z / M.qZ z)) =
        ∑ z, M.pZ z * Real.log (M.pZ z / M.qZ z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_mul, pZ]
    linarith
  linarith

/-- **Appendix A Lower Bound on $I(\hat{Z}; Y)$** (Eqs. (31)–(33)):
`expectedLogVariational ≤ mutualInfoZY`, using nonnegativity of label entropy $H(Y) \ge 0$ and
conditional KL divergence $\mathbb{E}_{p(\hat{z})}[D_{\mathrm{KL}}(p(\cdot \mid \hat{z}) \Vert
q_\phi(\cdot \mid \hat{z}))] \ge 0$. -/
theorem expectedLogVariational_le_mutualInfoZY :
    M.expectedLogVariational ≤ M.mutualInfoZY := by
  have hexp : M.expectedLogVariational =
      ∑ z, ∑ y, M.pZY z y * Real.log (M.qYGivenZ z y) := by
    simp only [expectedLogVariational, pZY, pSYZ]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner : (∑ s : 𝒮, M.pSY s y * ∑ z : 𝒵, M.pZGivenS s z * Real.log (M.qYGivenZ z y)) =
        ∑ s : 𝒮, ∑ z : 𝒵, (M.pSY s y * M.pZGivenS s z) * Real.log (M.qYGivenZ z y) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]
  have hsplit : ∀ z y,
      M.pZY z y * Real.log (M.pZY z y / (M.pZ z * M.pY y)) =
        M.pZY z y * Real.log (M.qYGivenZ z y) +
          M.pZY z y * Real.log (M.pZY z y / (M.pZ z * M.qYGivenZ z y)) -
          M.pZY z y * Real.log (M.pY y) := by
    intro z y
    by_cases hzy : M.pZY z y = 0
    · simp [hzy]
    · have hzy_pos : 0 < M.pZY z y := lt_of_le_of_ne (M.pZY_nonneg z y) (Ne.symm hzy)
      have hz_pos : 0 < M.pZ z := by
        rw [← M.sum_y_pZY z]
        exact lt_of_lt_of_le hzy_pos
          (Finset.single_le_sum (fun y' _ ↦ M.pZY_nonneg z y') (Finset.mem_univ y))
      have hy_pos : 0 < M.pY y := by
        rw [← M.sum_z_pZY y]
        exact lt_of_lt_of_le hzy_pos
          (Finset.single_le_sum (fun z' _ ↦ M.pZY_nonneg z' y) (Finset.mem_univ z))
      have hratio : M.pZY z y / (M.pZ z * M.pY y) =
          M.qYGivenZ z y * (M.pZY z y / (M.pZ z * M.qYGivenZ z y)) / M.pY y := by
        field_simp [hz_pos.ne', hy_pos.ne', (M.qYGivenZ_pos z y).ne']
      rw [hratio,
        Real.log_div (mul_pos (M.qYGivenZ_pos z y)
          (div_pos hzy_pos (mul_pos hz_pos (M.qYGivenZ_pos z y)))).ne' hy_pos.ne',
        Real.log_mul (M.qYGivenZ_pos z y).ne'
          (div_pos hzy_pos (mul_pos hz_pos (M.qYGivenZ_pos z y))).ne']
      ring
  have hent_nonneg : 0 ≤ -∑ y, M.pY y * Real.log (M.pY y) :=
    neg_sum_mul_log_nonneg M.pY_nonneg M.pY_le_one
  have hcondkl_nonneg :
      0 ≤ ∑ z, ∑ y, M.pZY z y * Real.log (M.pZY z y / (M.pZ z * M.qYGivenZ z y)) := by
    refine Finset.sum_nonneg fun z _ ↦ ?_
    by_cases hz0 : M.pZ z = 0
    · have h0 : ∀ y, M.pZY z y = 0 := fun y ↦
        le_antisymm (by
          calc
            M.pZY z y ≤ ∑ y', M.pZY z y' :=
              Finset.single_le_sum (fun y' _ ↦ M.pZY_nonneg z y') (Finset.mem_univ y)
            _ = M.pZ z := M.sum_y_pZY z
            _ = 0 := hz0) (M.pZY_nonneg z y)
      simp [h0]
    · have hz_pos : 0 < M.pZ z := lt_of_le_of_ne (M.pZ_nonneg z) (Ne.symm hz0)
      refine sum_mul_log_div_nonneg (fun y ↦ M.pZY_nonneg z y)
        (fun y ↦ mul_pos hz_pos (M.qYGivenZ_pos z y)) ?_
      rw [M.sum_y_pZY z, ← Finset.mul_sum, M.qYGivenZ_sum, mul_one]
  have hent_eq :
      (∑ z, ∑ y, M.pZY z y * Real.log (M.pY y)) = ∑ y, M.pY y * Real.log (M.pY y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, M.sum_z_pZY y]
  have hdiff : M.mutualInfoZY - M.expectedLogVariational =
      (∑ z, ∑ y, M.pZY z y * Real.log (M.pZY z y / (M.pZ z * M.qYGivenZ z y))) +
        (-∑ y, M.pY y * Real.log (M.pY y)) := by
    rw [mutualInfoZY, hexp]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hent_eq]
  linarith

/-- **Main Appendix A Variational Upper Bound** (Eq. (34)): for every tradeoff weight `β ≥ 0`,
the tractable variational IB objective upper-bounds the true IB objective:
`M.ibLoss β ≤ M.vibLoss β`. -/
theorem ibLoss_le_vibLoss {β : ℝ} (hβ : 0 ≤ β) :
    M.ibLoss β ≤ M.vibLoss β := by
  rw [ibLoss, M.vibLoss_eq_sub_add]
  have h1 := M.expectedLogVariational_le_mutualInfoZY
  have h2 := mul_le_mul_of_nonneg_left M.mutualInfoZS_le_expectedCondKL hβ
  linarith

end DiscreteVIBModel

/-! ### Monte Carlo empirical VIB estimator (Eq. (17)) and non-vacuity witness -/

/-- Monte Carlo empirical variational IB estimator (Eq. (17), `Main.tex:498`) over `M` data pairs
`{(s_m, y_m)}_{m=1}^M` and `N` channel realizations per pair (`M > 0`, `N > 0`). -/
noncomputable def empiricalVIBLoss (M N : ℕ) (β : ℝ)
    (qYGivenZ : Fin M → Fin N → ℝ) (pZGivenS : Fin M → Fin M → ℝ) : ℝ :=
  (∑ m : Fin M,
    (-(∑ n : Fin N, Real.log (qYGivenZ m n)) / (N : ℝ) +
      β * Real.log (pZGivenS m m /
        ((∑ j ∈ Finset.univ.erase m, pZGivenS m j) / ((M - 1 : ℕ) : ℝ))))) / (M : ℝ)

/-- Intended-domain non-vacuity witness for `DiscreteVIBModel` on `Bool × Bool × Bool`, verifying
joint satisfiability of all simplex axioms and strict gap `ibLoss 1 < vibLoss 1`. -/
theorem exists_discreteVIBModel_witness :
    ∃ M : DiscreteVIBModel Bool Bool Bool, M.ibLoss 1 < M.vibLoss 1 := by
  let M : DiscreteVIBModel Bool Bool Bool :=
    { pSY := fun s y ↦ if s = y then 1 / 2 else 0
      pZGivenS := fun s z ↦ if s = z then 1 else 0
      qZ := fun _ ↦ 1 / 2
      qYGivenZ := fun _ _ ↦ 1 / 2
      pSY_nonneg := fun s y ↦ by split_ifs <;> norm_num
      pSY_sum := by simp
      pZGivenS_nonneg := fun s z ↦ by split_ifs <;> norm_num
      pZGivenS_sum := fun s ↦ by cases s <;> simp
      qZ_pos := fun _ ↦ by norm_num
      qZ_sum := by simp
      qYGivenZ_pos := fun _ _ ↦ by norm_num
      qYGivenZ_sum := fun _ ↦ by simp }
  refine ⟨M, ?_⟩
  have hdiff : M.vibLoss 1 - M.ibLoss 1 =
      (M.expectedCondKL - M.mutualInfoZS) + (M.mutualInfoZY - M.expectedLogVariational) := by
    rw [M.vibLoss_eq_sub_add, DiscreteVIBModel.ibLoss]
    ring
  have h1 : M.mutualInfoZS ≤ M.expectedCondKL := M.mutualInfoZS_le_expectedCondKL
  have h2 : M.expectedLogVariational < M.mutualInfoZY := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hzy : M.mutualInfoZY = Real.log 2 := by
      simp only [DiscreteVIBModel.mutualInfoZY, DiscreteVIBModel.pZY,
        DiscreteVIBModel.pSYZ, DiscreteVIBModel.pZ, DiscreteVIBModel.pSZ,
        DiscreteVIBModel.pS, DiscreteVIBModel.pY, Fintype.sum_bool, M]
      norm_num
      ring
    have hexp : M.expectedLogVariational = -Real.log 2 := by
      simp only [DiscreteVIBModel.expectedLogVariational, Fintype.sum_bool, M]
      norm_num
      rw [one_div, Real.log_inv]
      ring
    linarith
  linarith

end Papers.arxiv_2312_03252

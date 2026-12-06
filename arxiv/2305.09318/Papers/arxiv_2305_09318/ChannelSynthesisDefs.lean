module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v1),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import Papers.arxiv_2305_09318.TotalVariation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditioned Block Channels, Codebook Ensembles, and Empirical Information Quantities

Definitions and basic evaluation lemmas for conditioned memoryless channels, local random
codebook ensembles $\mathcal{C}^{(n)}$, empirical conditional mutual information
$I_{\widetilde{P}}(U; V \mid W)$, maximum single-letter information variance, and conditioned
block information density from Section III (Lemma 2, lines 358–366) and Section IV
of Niu–Gündüz–Bai–Han (`arXiv:2305.09318v1`).

## Main declarations

- `Papers.arxiv_2305_09318.localTargetMarginal`,
  `Papers.arxiv_2305_09318.localBlockInputPMF`,
  `Papers.arxiv_2305_09318.localBlockChannel`,
  `Papers.arxiv_2305_09318.localBlockTargetPMF`,
  `Papers.arxiv_2305_09318.channelJointPMF_localBlockInputPMF_apply`,
  `Papers.arxiv_2305_09318.channelOutputPMF_localBlockInputPMF`.
- `Papers.arxiv_2305_09318.localSynthesizedOutputPMF`,
  `Papers.arxiv_2305_09318.toReal_localSynthesizedOutputPMF_apply`,
  `Papers.arxiv_2305_09318.localCodebookEnsemble`,
  `Papers.arxiv_2305_09318.localSynthesisExpectedTV`,
  `Papers.arxiv_2305_09318.empiricalCondMutualInfo`,
  `Papers.arxiv_2305_09318.maxLocalInfoVariance`,
  `Papers.arxiv_2305_09318.localBlockInfoDensity`,
  `Papers.arxiv_2305_09318.avgCondMutualInfo`,
  `Papers.arxiv_2305_09318.condMutualInfoVariance`.

## Source correspondence

In `main.tex`:
- Section III, Lemma 2 (lines 358–366): `localTargetMarginal` through
  `localBlockInfoDensity`.
- Section IV, Equations (2)–(3) (lines 447–481):
  `avgCondMutualInfo`, `condMutualInfoVariance`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Conditioned block input, channel, target output, and synthesized codebook laws -/

section SetupAndDefinitions
variable {U V W : Type*}

/-- Conditioned single-letter target output marginal
$P_{V \mid W}(\cdot \mid w_0) =
  \sum_{u \in U} P_{U \mid W}(u \mid w_0) P_{V \mid U W}(\cdot \mid u, w_0)$
at side-information symbol `w₀ : W`. -/
@[nolint defsWithUnderscore]
def localTargetMarginal (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w₀ : W) : PMF V :=
  channelOutputPMF (P_U w₀) (W_V w₀)

/-- Definitional unfolding of `localTargetMarginal`. -/
lemma localTargetMarginal_def (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w₀ : W) :
    localTargetMarginal P_U W_V w₀ = channelOutputPMF (P_U w₀) (W_V w₀) := by rfl

/-- Conditioned $n$-letter product input distribution
$P_{U^n \mid W^n = w^n}(u^n) = \prod_{i=0}^{n-1} P_{U \mid W}(u_i \mid w_i)$ for a side-information
sequence `w : Fin n → W`. -/
@[nolint defsWithUnderscore]
def localBlockInputPMF {n : ℕ} (P_U : W → PMF U) (w : Fin n → W) : PMF (Fin n → U) :=
  PMF.pi fun i : Fin n ↦ P_U (w i)

/-- Definitional unfolding of `localBlockInputPMF`. -/
lemma localBlockInputPMF_def {n : ℕ} (P_U : W → PMF U) (w : Fin n → W) :
    localBlockInputPMF P_U w = PMF.pi fun i : Fin n ↦ P_U (w i) := by rfl

/-- Pointwise evaluation of `localBlockInputPMF`. -/
@[simp, grind =]
theorem localBlockInputPMF_apply {n : ℕ} (P_U : W → PMF U) (w : Fin n → W) (u : Fin n → U) :
    localBlockInputPMF P_U w u = ∏ i : Fin n, P_U (w i) (u i) := PMF.pi_apply _ _

/-- Conditioned $n$-letter memoryless channel
$P_{V^n \mid U^n, W^n = u^n, w^n}(v^n) = \prod_{i=0}^{n-1} P_{V \mid U W}(v_i \mid u_i, w_i)$
conditioned on side-information sequence `w : Fin n → W`. -/
@[nolint defsWithUnderscore]
def localBlockChannel {n : ℕ} (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    DiscreteChannel (Fin n → U) (Fin n → V) :=
  fun u ↦ PMF.pi fun i : Fin n ↦ W_V (w i) (u i)

/-- Definitional unfolding of `localBlockChannel`. -/
lemma localBlockChannel_def {n : ℕ} (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    localBlockChannel W_V w = fun u ↦ PMF.pi fun i : Fin n ↦ W_V (w i) (u i) := by rfl

/-- Pointwise evaluation of `localBlockChannel`. -/
@[simp, grind =]
theorem localBlockChannel_apply {n : ℕ} (W_V : W → DiscreteChannel U V) (w : Fin n → W)
    (u : Fin n → U) (v : Fin n → V) :
    localBlockChannel W_V w u v = ∏ i : Fin n, W_V (w i) (u i) (v i) := PMF.pi_apply _ _

/-- Conditioned $n$-letter target output product distribution
$P_{V^n \mid W^n = w^n}(v^n) = \prod_{i=0}^{n-1} P_{V \mid W}(v_i \mid w_i)$ for side-information
sequence `w : Fin n → W`. -/
@[nolint defsWithUnderscore]
def localBlockTargetPMF {n : ℕ} (P_U : W → PMF U) (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) : PMF (Fin n → V) :=
  PMF.pi fun i : Fin n ↦ localTargetMarginal P_U W_V (w i)

/-- Definitional unfolding of `localBlockTargetPMF`. -/
lemma localBlockTargetPMF_def {n : ℕ} (P_U : W → PMF U) (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) :
    localBlockTargetPMF P_U W_V w =
      PMF.pi fun i : Fin n ↦ localTargetMarginal P_U W_V (w i) := by rfl

/-- Pointwise evaluation of `localBlockTargetPMF`. -/
@[simp, grind =]
theorem localBlockTargetPMF_apply {n : ℕ} (P_U : W → PMF U) (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) (v : Fin n → V) :
    localBlockTargetPMF P_U W_V w v = ∏ i : Fin n, localTargetMarginal P_U W_V (w i) (v i) :=
  PMF.pi_apply _ _

/-- Coordinatewise product factorization of the conditioned block joint distribution
`channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w)`. -/
theorem channelJointPMF_localBlockInputPMF_apply {n : ℕ} (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) (u : Fin n → U) (v : Fin n → V) :
    channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w) (u, v) =
      PMF.pi (fun i : Fin n ↦ channelJointPMF (P_U (w i)) (W_V (w i))) (fun i ↦ (u i, v i)) := by
  rw [channelJointPMF_apply, localBlockInputPMF_apply, localBlockChannel_apply, PMF.pi_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    (channelJointPMF_apply (P_U (w i)) (W_V (w i)) (u i) (v i)).symm

/-- Passing the conditioned block input distribution `localBlockInputPMF P_U w` through the
conditioned memoryless block channel `localBlockChannel W_V w` yields the conditioned block target
output distribution `localBlockTargetPMF P_U W_V w`. -/
@[simp, grind =]
theorem channelOutputPMF_localBlockInputPMF [Finite U] {n : ℕ} (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    channelOutputPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w) =
      localBlockTargetPMF P_U W_V w := by
  let _ : Fintype U := Fintype.ofFinite U
  ext v; rw [channelOutputPMF_apply_fintype, localBlockTargetPMF_apply]
  have hprod : ∀ u : Fin n → U,
      localBlockInputPMF P_U w u * localBlockChannel W_V w u v =
        ∏ i : Fin n, (P_U (w i) (u i) * W_V (w i) (u i) (v i)) := fun u ↦ by
    rw [localBlockInputPMF_apply, localBlockChannel_apply, Finset.prod_mul_distrib]
  simp_rw [hprod, localTargetMarginal_def, channelOutputPMF_apply_fintype]
  exact (Fintype.prod_sum fun (i : Fin n) (u_i : U) ↦ P_U (w i) u_i * W_V (w i) u_i (v i)).symm

/-- Synthesized block output distribution $\mathbf{Q}_{V^n \mid W^n = w^n}(c)$ obtained by passing a
uniformly randomly selected codeword `c J` (`J ~ PMF.uniformFintype (Fin M)`) from codebook
`c : Fin M → (Fin n → U)` through `localBlockChannel W_V w`. -/
@[nolint defsWithUnderscore]
def localSynthesizedOutputPMF {n M : ℕ} [NeZero M] (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) (c : Fin M → (Fin n → U)) : PMF (Fin n → V) :=
  (PMF.uniformFintype (Fin M)).bind (fun j ↦ localBlockChannel W_V w (c j))

/-- Definitional unfolding of `localSynthesizedOutputPMF`. -/
lemma localSynthesizedOutputPMF_def {n M : ℕ} [NeZero M] (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) (c : Fin M → (Fin n → U)) :
    localSynthesizedOutputPMF W_V w c =
      (PMF.uniformFintype (Fin M)).bind (fun j ↦ localBlockChannel W_V w (c j)) := by rfl

/-- Real-valued pointwise evaluation of `localSynthesizedOutputPMF W_V w c` as the empirical average
of the codeword channel output laws over `j : Fin M`. -/
theorem toReal_localSynthesizedOutputPMF_apply {n M : ℕ} [NeZero M]
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) (c : Fin M → (Fin n → U)) (v : Fin n → V) :
    (localSynthesizedOutputPMF W_V w c v).toReal =
      (M : ℝ)⁻¹ * ∑ j : Fin M, (localBlockChannel W_V w (c j) v).toReal := by
  rw [localSynthesizedOutputPMF_def, PMF.bind_apply, tsum_fintype]
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      PMF.uniformFintype (Fin M) j * localBlockChannel W_V w (c j) v ≠ ⊤ := fun j _ ↦
    ENNReal.mul_ne_top ((PMF.uniformFintype (Fin M)).apply_ne_top j)
      ((localBlockChannel W_V w (c j)).apply_ne_top v)
  rw [ENNReal.toReal_sum hne]
  have hterm : ∀ j : Fin M,
      (PMF.uniformFintype (Fin M) j * localBlockChannel W_V w (c j) v).toReal =
        (M : ℝ)⁻¹ * (localBlockChannel W_V w (c j) v).toReal := fun j ↦ by
    rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Random codebook ensemble
$\mathcal{C}^{(n)} \sim \prod_{j \in \mathrm{Fin}\,M} P_{U^n \mid W^n = w^n}$
generating `M` independent codewords according to `localBlockInputPMF P_U w`. -/
@[nolint defsWithUnderscore]
def localCodebookEnsemble {n M : ℕ} (P_U : W → PMF U) (w : Fin n → W) :
    PMF (Fin M → (Fin n → U)) :=
  PMF.pi fun _ : Fin M ↦ localBlockInputPMF P_U w

/-- Definitional unfolding of `localCodebookEnsemble`. -/
lemma localCodebookEnsemble_def {n M : ℕ} (P_U : W → PMF U) (w : Fin n → W) :
    localCodebookEnsemble (M := M) P_U w = PMF.pi fun _ : Fin M ↦ localBlockInputPMF P_U w := by rfl

/-- Pointwise evaluation of `localCodebookEnsemble`. -/
@[simp, grind =]
theorem localCodebookEnsemble_apply {n M : ℕ} (P_U : W → PMF U) (w : Fin n → W)
    (c : Fin M → (Fin n → U)) :
    localCodebookEnsemble P_U w c = ∏ j : Fin M, localBlockInputPMF P_U w (c j) :=
  PMF.pi_apply _ _

/-- Expected total variation distance
$\mathbb{E}_{\mathcal{C}^{(n)}}
  [d_{\mathrm{TV}}(P_{V^n \mid W^n = w^n}, \mathbf{Q}_{V^n \mid W^n = w^n})]$
between the conditioned target output distribution `localBlockTargetPMF P_U W_V w` and the
synthesized codebook output distribution `localSynthesizedOutputPMF W_V w c` under
`c ~ localCodebookEnsemble P_U w`. -/
@[nolint defsWithUnderscore]
def localSynthesisExpectedTV [Fintype U] [Fintype V] {n M : ℕ} [NeZero M] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) : ℝ :=
  ∑ c : Fin M → (Fin n → U),
    (localCodebookEnsemble P_U w c).toReal *
      pmfTVDist (localBlockTargetPMF P_U W_V w) (localSynthesizedOutputPMF W_V w c)

/-- Definitional unfolding of `localSynthesisExpectedTV`. -/
lemma localSynthesisExpectedTV_def [Fintype U] [Fintype V] {n M : ℕ} [NeZero M] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    localSynthesisExpectedTV (M := M) P_U W_V w =
      ∑ c : Fin M → (Fin n → U),
        (localCodebookEnsemble P_U w c).toReal *
          pmfTVDist (localBlockTargetPMF P_U W_V w) (localSynthesizedOutputPMF W_V w c) := by
  rfl

/-- Nonnegativity of `localSynthesisExpectedTV`. -/
theorem localSynthesisExpectedTV_nonneg [Fintype U] [Fintype V] {n M : ℕ} [NeZero M]
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    0 ≤ localSynthesisExpectedTV (M := M) P_U W_V w :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _)

/-- Uniform upper bound `localSynthesisExpectedTV P_U W_V w ≤ 1`. -/
theorem localSynthesisExpectedTV_le_one [Fintype U] [Fintype V] {n M : ℕ} [NeZero M]
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    localSynthesisExpectedTV (M := M) P_U W_V w ≤ 1 := by
  rw [localSynthesisExpectedTV_def]
  calc ∑ c : Fin M → (Fin n → U),
        (localCodebookEnsemble P_U w c).toReal *
          pmfTVDist (localBlockTargetPMF P_U W_V w) (localSynthesizedOutputPMF W_V w c)
      ≤ ∑ c : Fin M → (Fin n → U), (localCodebookEnsemble (M := M) P_U w c).toReal * 1 :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (pmfTVDist_le_one _ _) ENNReal.toReal_nonneg
    _ = 1 := by
        simp only [mul_one]; exact (localCodebookEnsemble (M := M) P_U w).sum_toReal_eq_one

/-- Empirical conditional mutual information
$I_{\widetilde{P}}(U; V \mid W) =
  \frac{1}{n} \sum_{i=0}^{n-1} I(P_{U \mid W = w_i}, P_{V \mid U, W = w_i})$
associated with the empirical distribution $\hat{P}_{w^n}$ of `w : Fin n → W`. -/
@[nolint defsWithUnderscore]
def empiricalCondMutualInfo [Fintype U] [Fintype V] {n : ℕ} (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i))

/-- Definitional unfolding of `empiricalCondMutualInfo`. -/
lemma empiricalCondMutualInfo_def [Fintype U] [Fintype V] {n : ℕ} (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    empiricalCondMutualInfo P_U W_V w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i)) := by rfl

/-- Nonnegativity of `empiricalCondMutualInfo`. -/
theorem empiricalCondMutualInfo_nonneg [Fintype U] [Fintype V] {n : ℕ} (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    0 ≤ empiricalCondMutualInfo P_U W_V w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ channelMutualInfo_nonneg (P_U (w i)) (W_V (w i)))

/-- For positive blocklength `0 < n`, `(n : ℝ) * empiricalCondMutualInfo P_U W_V w` recovers the
coordinate mutual information sum
$\sum_{i=0}^{n-1} I(P_{U \mid W = w_i}, P_{V \mid U, W = w_i})$. -/
theorem mul_empiricalCondMutualInfo [Fintype U] [Fintype V] {n : ℕ} (hn : 0 < n) (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    (n : ℝ) * empiricalCondMutualInfo P_U W_V w =
      ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i)) := by
  rw [empiricalCondMutualInfo_def, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Uniform single-letter information variance bound
$\sum_{w_0 \in W} V(P_{U \mid W = w_0}, P_{V \mid U, W = w_0})$ across all conditioning letters
`w₀ : W`. -/
@[nolint defsWithUnderscore]
def maxLocalInfoVariance [Fintype U] [Fintype V] [Fintype W] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) : ℝ :=
  ∑ w₀ : W, channelInfoVariance (P_U w₀) (W_V w₀)

/-- Definitional unfolding of `maxLocalInfoVariance`. -/
lemma maxLocalInfoVariance_def [Fintype U] [Fintype V] [Fintype W] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) :
    maxLocalInfoVariance P_U W_V = ∑ w₀ : W, channelInfoVariance (P_U w₀) (W_V w₀) := by rfl

/-- Nonnegativity of `maxLocalInfoVariance`. -/
theorem maxLocalInfoVariance_nonneg [Fintype U] [Fintype V] [Fintype W] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) : 0 ≤ maxLocalInfoVariance P_U W_V :=
  Finset.sum_nonneg fun w₀ _ ↦ channelInfoVariance_nonneg (P_U w₀) (W_V w₀)

/-- Every conditioning letter `w₀ : W` has single-letter information variance at most
`maxLocalInfoVariance P_U W_V`. -/
theorem channelInfoVariance_le_maxLocalInfoVariance [Fintype U] [Fintype V] [Fintype W]
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w₀ : W) :
    channelInfoVariance (P_U w₀) (W_V w₀) ≤ maxLocalInfoVariance P_U W_V :=
  Finset.single_le_sum (f := fun w' : W ↦ channelInfoVariance (P_U w') (W_V w'))
    (fun w' _ ↦ channelInfoVariance_nonneg (P_U w') (W_V w')) (Finset.mem_univ w₀)

/-- Conditioned $n$-letter block information density
$\iota_{w^n}(u^n, v^n) = \sum_{i=0}^{n-1} \iota_{P_U(w_i), W_V(w_i)}(u_i, v_i)$. -/
@[nolint defsWithUnderscore]
def localBlockInfoDensity {n : ℕ} (P_U : W → PMF U) (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) (u : Fin n → U) (v : Fin n → V) : ℝ :=
  ∑ i : Fin n, channelInfoDensity (P_U (w i)) (W_V (w i)) (u i, v i)

/-- Definitional unfolding of `localBlockInfoDensity`. -/
lemma localBlockInfoDensity_def {n : ℕ} (P_U : W → PMF U) (W_V : W → DiscreteChannel U V)
    (w : Fin n → W) (u : Fin n → U) (v : Fin n → V) :
    localBlockInfoDensity P_U W_V w u v =
      ∑ i : Fin n, channelInfoDensity (P_U (w i)) (W_V (w i)) (u i, v i) := by rfl

/-- Single-letter conditional mutual information
$I(U; V \mid W) = \sum_{w_0 \in W} P_W(w_0) I(P_{U \mid W = w_0}, P_{V \mid U, W = w_0})$
under a side-information distribution `P_W : PMF W`. -/
@[nolint defsWithUnderscore]
def avgCondMutualInfo [Fintype U] [Fintype V] [Fintype W] (P_W : PMF W) (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) : ℝ :=
  ∑ w₀ : W, (P_W w₀).toReal * channelMutualInfo (P_U w₀) (W_V w₀)

/-- Definitional unfolding of `avgCondMutualInfo`. -/
lemma avgCondMutualInfo_def [Fintype U] [Fintype V] [Fintype W] (P_W : PMF W) (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) :
    avgCondMutualInfo P_W P_U W_V =
      ∑ w₀ : W, (P_W w₀).toReal * channelMutualInfo (P_U w₀) (W_V w₀) := by rfl

/-- Nonnegativity of `avgCondMutualInfo`. -/
theorem avgCondMutualInfo_nonneg [Fintype U] [Fintype V] [Fintype W] (P_W : PMF W)
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) : 0 ≤ avgCondMutualInfo P_W P_U W_V :=
  Finset.sum_nonneg fun w₀ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (channelMutualInfo_nonneg (P_U w₀) (W_V w₀))

/-- Variance of the single-letter conditioned mutual information
$w_0 \mapsto I(P_{U \mid W = w_0}, P_{V \mid U, W = w_0})$ under `w₀ ~ P_W`. -/
@[nolint defsWithUnderscore]
def condMutualInfoVariance [Fintype U] [Fintype V] [Fintype W] (P_W : PMF W) (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) : ℝ :=
  ∑ w₀ : W, (P_W w₀).toReal *
    (channelMutualInfo (P_U w₀) (W_V w₀) - avgCondMutualInfo P_W P_U W_V) ^ 2

/-- Definitional unfolding of `condMutualInfoVariance`. -/
lemma condMutualInfoVariance_def [Fintype U] [Fintype V] [Fintype W] (P_W : PMF W)
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) :
    condMutualInfoVariance P_W P_U W_V =
      ∑ w₀ : W, (P_W w₀).toReal *
        (channelMutualInfo (P_U w₀) (W_V w₀) - avgCondMutualInfo P_W P_U W_V) ^ 2 := by rfl

/-- Nonnegativity of `condMutualInfoVariance`. -/
theorem condMutualInfoVariance_nonneg [Fintype U] [Fintype V] [Fintype W] (P_W : PMF W)
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) : 0 ≤ condMutualInfoVariance P_W P_U W_V :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

end SetupAndDefinitions

end Papers.arxiv_2305_09318
end

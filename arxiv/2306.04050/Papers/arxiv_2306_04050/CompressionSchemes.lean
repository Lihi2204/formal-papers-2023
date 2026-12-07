module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Shekhara Kaushik Valmeekam, Krishna
   Narayanan, Dileep Kalathil, Jean-Francois Chamberland, Srinivas Shakkottai, "LLMZip: Lossless
   Text Compression using Large Language Models", arXiv:2306.04050 (v2),
   https://arxiv.org/abs/2306.04050. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding
public import Papers.arxiv_2306_04050.EntropyBounds
public import Papers.arxiv_2306_04050.RankCoding

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.Exactness
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Token-by-Token Compression, Arithmetic Coding, and Joint Bernoulli Witness

Formalization of the lossless compression schemes from Section 3.2 (Equations (7)–(8)) and a
concrete non-degenerate joint stochastic witness for *LLMZip: Lossless Text Compression using Large
Language Models* (`arXiv:2306.04050v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.04050».compressionRatio`,
  `Papers.«arxiv-2306.04050».compressionRatio_nonneg`, and
  `Papers.«arxiv-2306.04050».compressionRatio_of_pos`: bits-per-character compression ratio
  $\rho = N_b / N_c$.
- `Papers.«arxiv-2306.04050».tbytCodebook`, `Papers.«arxiv-2306.04050».tbytEncode`,
  `Papers.«arxiv-2306.04050».tbytEncode_injective`, `Papers.«arxiv-2306.04050».length_tbytEncode`,
  `Papers.«arxiv-2306.04050».rhoTbyT`, `Papers.«arxiv-2306.04050».crossEntropyPerChar_le_rhoTbyT`,
  `Papers.«arxiv-2306.04050».rhoTbyT_lt_crossEntropyPerChar_add_div`, and
  `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_le_liminf_ereal_rhoTbyT`: sequential
  token-by-token Kraft ceiling codebook (`LLaMA+TbyT`), global injectivity, finite-horizon
  sandwich bounds, and asymptotic lower bound $H(\mathbf{S}) \le \liminf \rho_{\mathrm{TbyT}}$.
- `Papers.«arxiv-2306.04050».acBlockCode`, `Papers.«arxiv-2306.04050».length_acBlockCode_lt`,
  `Papers.«arxiv-2306.04050».rhoACBlock`,
  `Papers.«arxiv-2306.04050».rhoACBlock_lt_crossEntropyPerChar_add_two_div`, and
  `Papers.«arxiv-2306.04050».ae_processEntropyRateBits_le_liminf_ereal_rhoAC`: dyadic block
  arithmetic coding (`LLaMA+AC`), $2 / N_c$ finite-horizon overhead bound, and asymptotic lower
  bound $H(\mathbf{S}) \le \liminf \rho_{\mathrm{AC}}$.
- `Papers.«arxiv-2306.04050».uniformBoolMeasure`, `Papers.«arxiv-2306.04050».boolThreeTokenPMF`,
  `Papers.«arxiv-2306.04050».pathLaw_boolThreeTokenizer`, and
  `Papers.«arxiv-2306.04050».boolThreeJointWitness`: concrete joint witness on the fair Bernoulli
  shift under `boolThreeTokenizer`, establishing $H(\mathbf{S}) = 1$, $H(\mathbf{X}) = 3/2$,
  $\mathbb{E}[B] = 3/2$, and exact compression-ratio attainment.
-/

public section

open Filter Finset Function InformationTheory MeasureTheory PaperLib.InformationTheory
open ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2306_04050

section CompressionRatio

/-- Compression ratio $\rho = N_b / N_c$ measured in bits per character. -/
noncomputable def compressionRatio (numBits numChars : ℕ) : ℝ :=
  (numBits : ℝ) / (numChars : ℝ)

/-- Definitional unfolding of `compressionRatio`. -/
lemma compressionRatio_def (numBits numChars : ℕ) :
    compressionRatio numBits numChars = (numBits : ℝ) / (numChars : ℝ) := by rw [compressionRatio]

/-- The compression ratio `compressionRatio numBits numChars` is always nonnegative. -/
theorem compressionRatio_nonneg (numBits numChars : ℕ) :
    0 ≤ compressionRatio numBits numChars :=
  div_nonneg (Nat.cast_nonneg numBits) (Nat.cast_nonneg numChars)

/-- When both `numBits` and `numChars` are positive, `compressionRatio numBits numChars > 0`. -/
theorem compressionRatio_of_pos {numBits numChars : ℕ} (hb : 0 < numBits) (hc : 0 < numChars) :
    0 < compressionRatio numBits numChars :=
  div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hc)

end CompressionRatio

section TokenByTokenCompression

private lemma hcardBool : 2 ≤ Fintype.card Bool := by simp

/-- Binary Shannon ceiling code length `shannonCodeLength 2 p x` equals
`⌈-Real.logb 2 (p x).toReal⌉₊` whenever `p x ≠ 0`. -/
theorem shannonCodeLength_two_eq_ceil_neg_logb {X : Type*} {p : PMF X} {x : X} (hx : p x ≠ 0) :
    shannonCodeLength 2 p x = ⌈-Real.logb 2 (p x).toReal⌉₊ := by
  rw [shannonCodeLength_of_ne_zero 2 hx, Real.logb, neg_div]
  simp only [Nat.cast_ofNat]

/-- Context-dependent binary prefix-free codebook for `LLaMA+TbyT` realizing codeword lengths
`shannonCodeLength 2 (q ctx) x = ⌈-Real.logb 2 (q ctx x).toReal⌉₊` via Kraft's theorem. -/
noncomputable def tbytCodebook {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (ctx : List X) : X → List Bool :=
  Classical.choose (exists_isPrefixFreeCode_shannon_bounds (A := Bool) hcardBool (hq ctx))

/-- At every context `ctx`, `tbytCodebook q hq ctx` is an injective prefix-free binary code. -/
theorem tbytCodebook_isPrefixFreeCode {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (ctx : List X) :
    IsPrefixFreeCode (tbytCodebook q hq ctx) :=
  (Classical.choose_spec
    (exists_isPrefixFreeCode_shannon_bounds (A := Bool) hcardBool (hq ctx))).1

/-- Every codeword of `tbytCodebook q hq ctx` has length `shannonCodeLength 2 (q ctx) x`. -/
theorem length_tbytCodebook_eq {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (ctx : List X) (x : X) :
    (tbytCodebook q hq ctx x).length = shannonCodeLength 2 (q ctx) x :=
  (Classical.choose_spec
    (exists_isPrefixFreeCode_shannon_bounds (A := Bool) hcardBool (hq ctx))).2.1 x

/-- Sequential token-by-token binary encoder (`LLaMA+TbyT`) concatenating codewords from
`tbytCodebook q hq` along the evolving token history. -/
noncomputable def tbytEncode {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (xs : List X) : List Bool :=
  seqIterEncode (tbytCodebook q hq) xs

/-- Definitional unfolding of `tbytEncode`. -/
lemma tbytEncode_def {X : Type*} [Fintype X] (q : CausalSource X) (hq : ∀ ctx x, q ctx x ≠ 0)
    (xs : List X) :
    tbytEncode q hq xs = seqIterEncode (tbytCodebook q hq) xs := by rw [tbytEncode]

/-- Global injectivity of `tbytEncode q hq` over any finite alphabet `X` with
`2 ≤ Fintype.card X`. -/
theorem tbytEncode_injective {X : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X)
    (q : CausalSource X) (hq : ∀ ctx x, q ctx x ≠ 0) :
    Function.Injective (tbytEncode q hq) := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact seqIterEncode_injective (tbytCodebook_isPrefixFreeCode q hq)

private lemma length_seqIterEncode_eq_sum {X : Type*} (dc : List X → X → List Bool)
    (xs : List X) :
    (seqIterEncode dc xs).length =
      ∑ i : Fin xs.length, (dc (seqPrefix (fun j : Fin xs.length ↦ xs[j]) i) xs[i]).length := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [length_seqIterEncode_append_singleton, ih]
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    let g : Fin (xs.length + 1) → ℕ := fun i ↦
      (dc (seqPrefix (fun j : Fin (xs ++ [x]).length ↦ (xs ++ [x])[j]) (i.cast hlen.symm))
        (xs ++ [x])[i.cast hlen.symm]).length
    have hreindex :
        (∑ i : Fin (xs ++ [x]).length,
          (dc (seqPrefix (fun j : Fin (xs ++ [x]).length ↦ (xs ++ [x])[j]) i)
            (xs ++ [x])[i]).length) = ∑ i : Fin (xs.length + 1), g i := by
      refine Finset.sum_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
        (fun i _ ↦ ⟨i.cast hlen.symm, Finset.mem_univ _, by ext; simp⟩) (fun i _ ↦ ?_)
      have hcast_i : (i.cast hlen).cast hlen.symm = i := by ext; simp
      simp only [g, hcast_i]
    rw [hreindex, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      have hget : (xs ++ [x])[j.castSucc.cast hlen.symm] = xs[j] := by
        simp [List.getElem_append_left j.isLt]
      have hpre :
          seqPrefix (fun k : Fin (xs ++ [x]).length ↦ (xs ++ [x])[k]) (j.castSucc.cast hlen.symm) =
            seqPrefix (fun k : Fin xs.length ↦ xs[k]) j := by
        rw [seqPrefix_def, seqPrefix_def]
        congr 1
        funext r
        simp [List.getElem_append_left (r.isLt.trans j.isLt)]
      rw [hget, hpre]
    · dsimp only [g]
      have hget : (xs ++ [x])[Fin.last xs.length |>.cast hlen.symm] = x := by simp
      have hpre :
          seqPrefix (fun k : Fin (xs ++ [x]).length ↦ (xs ++ [x])[k])
            (Fin.last xs.length |>.cast hlen.symm) = xs := by
        rw [seqPrefix_def]
        apply List.ext_getElem (by simp)
        intro j _ hj₂
        simp
      rw [hget, hpre]

/-- Total encoded bit length of `tbytEncode q hq xs` equals the sum of Shannon ceiling lengths
along the prefixes of `xs`. -/
theorem length_tbytEncode {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (xs : List X) :
    (tbytEncode q hq xs).length =
      ∑ i : Fin xs.length,
        shannonCodeLength 2 (q (seqPrefix (fun j : Fin xs.length ↦ xs[j]) i)) xs[i] := by
  rw [tbytEncode_def, length_seqIterEncode_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact length_tbytCodebook_eq q hq _ _

/-- Token-by-token compression ratio $\rho_{\mathrm{LLaMA+TbyT}}$ (Equation (7) of the paper). -/
noncomputable def rhoTbyT {X : Type*} (q : CausalSource X) {n : ℕ} (x : Fin n → X)
    (numChars : ℕ) : ℝ :=
  (∑ i : Fin n, (shannonCodeLength 2 (q (seqPrefix x i)) (x i) : ℝ)) / (numChars : ℝ)

/-- Definitional unfolding of `rhoTbyT`. -/
lemma rhoTbyT_def {X : Type*} (q : CausalSource X) {n : ℕ} (x : Fin n → X) (numChars : ℕ) :
    rhoTbyT q x numChars =
      (∑ i : Fin n, (shannonCodeLength 2 (q (seqPrefix x i)) (x i) : ℝ)) / (numChars : ℝ) := by
  rw [rhoTbyT]

/-- `rhoTbyT q x numChars` coincides with `compressionRatio` of the encoded bit string
`tbytEncode q hq (List.ofFn x)`. -/
theorem rhoTbyT_eq_compressionRatio {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) {n : ℕ} (x : Fin n → X) {numChars : ℕ} (_hchars : 0 < numChars) :
    rhoTbyT q x numChars = compressionRatio (tbytEncode q hq (List.ofFn x)).length numChars := by
  rw [rhoTbyT_def, compressionRatio_def, length_tbytEncode, Nat.cast_sum]
  congr 1
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  refine Finset.sum_bij (fun i _ ↦ i.cast hlen.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hlen.symm h)
    (fun i _ ↦ ⟨i.cast hlen, Finset.mem_univ _, by ext; simp⟩) (fun i _ ↦ ?_)
  have hget : (List.ofFn x)[i.cast hlen.symm] = x i := by simp
  have hpre : seqPrefix (fun j : Fin (List.ofFn x).length ↦ (List.ofFn x)[j]) (i.cast hlen.symm) =
      seqPrefix x i := by
    rw [seqPrefix_def, seqPrefix_def]
    congr 1
    funext r
    simp
  rw [hget, hpre]

/-- Finite-horizon lower bound: normalized cross-entropy per character is at most
`rhoTbyT q x numChars`. -/
theorem crossEntropyPerChar_le_rhoTbyT {X : Type*} (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) {n : ℕ} (x : Fin n → X) {numChars : ℕ} (_hchars : 0 < numChars) :
    (∑ i : Fin n, -Real.logb 2 (q (seqPrefix x i) (x i)).toReal) / (numChars : ℝ) ≤
      rhoTbyT q x numChars := by
  rw [rhoTbyT_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg numChars)
  rw [shannonCodeLength_two_eq_ceil_neg_logb (hq (seqPrefix x i) (x i))]
  exact Nat.le_ceil _

/-- Finite-horizon upper bound: `rhoTbyT q x numChars` exceeds normalized cross-entropy per
character by strictly less than `n / numChars` whenever `0 < n` and `0 < numChars`. -/
theorem rhoTbyT_lt_crossEntropyPerChar_add_div {X : Type*} (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) {n : ℕ} (hn : 0 < n) (x : Fin n → X) {numChars : ℕ}
    (hchars : 0 < numChars) :
    rhoTbyT q x numChars <
      (∑ i : Fin n, -Real.logb 2 (q (seqPrefix x i) (x i)).toReal) / (numChars : ℝ) +
        (n : ℝ) / (numChars : ℝ) := by
  have hchars_pos : (0 : ℝ) < (numChars : ℝ) := Nat.cast_pos.mpr hchars
  rw [rhoTbyT_def, ← add_div]
  refine div_lt_div_of_pos_right ?_ hchars_pos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_lt :
      ∑ i : Fin n, (shannonCodeLength 2 (q (seqPrefix x i)) (x i) : ℝ) <
        ∑ i : Fin n, (-Real.logb 2 (q (seqPrefix x i) (x i)).toReal + 1) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
    have hp_pos : 0 < (q (seqPrefix x i) (x i)).toReal :=
      ENNReal.toReal_pos (hq _ _) ((q _).apply_ne_top _)
    have hp_le1 : (q (seqPrefix x i) (x i)).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top ((q _).coe_le_one _)
    have hnn : 0 ≤ -Real.logb 2 (q (seqPrefix x i) (x i)).toReal :=
      neg_nonneg.mpr (Real.logb_nonpos one_lt_two hp_pos.le hp_le1)
    rw [shannonCodeLength_two_eq_ceil_neg_logb (hq _ _)]
    exact Nat.ceil_lt_add_one hnn
  simpa [Finset.sum_add_distrib] using hsum_lt

/-- When `n ≤ numChars` and `0 < numChars` (in particular for `numChars = tok.hittingTime s n`),
`rhoTbyT q x numChars` exceeds normalized cross-entropy per character by at most `1` bit/char. -/
theorem rhoTbyT_le_crossEntropyPerChar_add_one {X : Type*} (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) {n : ℕ} (x : Fin n → X) {numChars : ℕ}
    (hchars : 0 < numChars) (hle : n ≤ numChars) :
    rhoTbyT q x numChars ≤
      (∑ i : Fin n, -Real.logb 2 (q (seqPrefix x i) (x i)).toReal) / (numChars : ℝ) + 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [rhoTbyT_def]
  · have hlt := rhoTbyT_lt_crossEntropyPerChar_add_div q hq hn x hchars
    have hdiv_le : (n : ℝ) / (numChars : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hchars)).mpr (Nat.cast_le.mpr hle)
    linarith

private lemma ereal_div_tendsto_le_liminf {a eb : ℝ} (heb : 0 < eb) {c b : ℕ → ℝ}
    (hlim : (a : EReal) ≤ Filter.liminf (fun n : ℕ ↦ (c n : EReal)) atTop)
    (hb : Tendsto b atTop (𝓝 eb)) :
    ((a / eb : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((c n / b n : ℝ) : EReal)) atTop := by
  rw [le_liminf_iff]
  intro z hz
  cases z with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hz (not_lt_of_ge le_top)
  | coe r =>
    have hr : r < a / eb := EReal.coe_lt_coe_iff.mp hz
    let m : ℝ := (r + a / eb) / 2
    have hrm : r < m := by dsimp only [m]; linarith
    have hma : m < a / eb := by dsimp only [m]; linarith
    have hmeb : m * eb < a := (lt_div_iff₀ heb).mp hma
    have hc_ev : ∀ᶠ n : ℕ in atTop, m * eb < c n := by
      have hlt_e : ((m * eb : ℝ) : EReal) < Filter.liminf (fun n : ℕ ↦ (c n : EReal)) atTop :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hmeb) hlim
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_e] with n hn
      exact EReal.coe_lt_coe_iff.mp hn
    have hb_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < b n := hb.eventually (Ioi_mem_nhds heb)
    have hrb_ev : ∀ᶠ n : ℕ in atTop, r * b n < m * eb := by
      have ht : Tendsto (fun n : ℕ ↦ r * b n) atTop (𝓝 (r * eb)) := hb.const_mul r
      have hreb : r * eb < m * eb := mul_lt_mul_of_pos_right hrm heb
      exact ht.eventually (Iio_mem_nhds hreb)
    filter_upwards [hc_ev, hb_pos_ev, hrb_ev] with n hcn hbn hrbn
    have hlt : r < c n / b n := (lt_div_iff₀ hbn).mpr (lt_trans hrbn hcn)
    exact EReal.coe_lt_coe_iff.mpr hlt

private lemma pos_of_ae_tendsto_hittingTime {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β) (S : ℕ → Ω → α) {eb : ℝ}
    (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb)) :
    0 < eb := by
  have hB' : ∀ᵐ ω ∂μ, ω ∈ omegaB tok S eb :=
    hB.mono fun ω hω ↦ (mem_omegaB_iff tok S eb ω).mpr hω
  exact lt_of_lt_of_le zero_lt_one (one_le_of_ae_mem_omegaB tok S hB')

/-- **Asymptotic Lower Bound for Token-by-Token Compression (extended-real `liminf` form)**:
for any full-support causal LLM predictor `q : CausalSource β` on tokens, $H(\mathbf{S})$ is
almost surely bounded above in `EReal` by $\liminf_{N_T \to \infty} \rho_{\mathrm{TbyT}}$. -/
theorem ae_processEntropyRateBits_le_liminf_ereal_rhoTbyT {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hq : ∀ ctx x, q ctx x ≠ 0) :
    ∀ᵐ ω ∂μ, (processEntropyRateBits μ S : EReal) ≤
      Filter.liminf (fun n : ℕ ↦
        ((rhoTbyT q (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
          (tok.hittingTime (fun k ↦ S k ω) n) : ℝ) : EReal)) atTop := by
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := pos_of_ae_tendsto_hittingTime tok S hB
  have hck := q.ae_processEntropyRateBits_le_liminf_ereal_crossEntropyRateBits
    (measurable_tokenProcess tok hS) hErgX hq
  filter_upwards [hck, hB] with ω hω hωB
  rw [h1]
  have hlim_div := ereal_div_tendsto_le_liminf heb_pos hω hωB
  refine hlim_div.trans (Filter.liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := by omega
  have hhit_pos : 0 < tok.hittingTime (fun k ↦ S k ω) n :=
    lt_of_lt_of_le hn_pos (tok.i_le_hittingTime (fun k ↦ S k ω) n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhit_ne : (tok.hittingTime (fun k ↦ S k ω) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hdiv_eq :
      q.crossEntropyRateBits (prefixProj β n (fun i ↦ tokenProcess tok S i ω)) /
        ((tok.hittingTime (fun k ↦ S k ω) n : ℝ) / (n : ℝ)) =
      (∑ i : Fin n, -Real.logb 2
        (q (seqPrefix (prefixProj β n (fun j ↦ tokenProcess tok S j ω)) i)
          (prefixProj β n (fun j ↦ tokenProcess tok S j ω) i)).toReal) /
        (tok.hittingTime (fun k ↦ S k ω) n : ℝ) := by
    rw [CausalSource.crossEntropyRateBits_def]
    field_simp
  rw [EReal.coe_le_coe_iff, hdiv_eq]
  exact crossEntropyPerChar_le_rhoTbyT q hq _ hhit_pos

/-- **Asymptotic Lower Bound for Token-by-Token Compression (real `liminf` form)**:
under almost-sure coboundedness of the finite-horizon `rhoTbyT` sequence, $H(\mathbf{S})$ is
almost surely at most the real $\liminf_{N_T \to \infty} \rho_{\mathrm{TbyT}}$. -/
theorem ae_processEntropyRateBits_le_liminf_rhoTbyT {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hq : ∀ ctx x, q ctx x ≠ 0)
    (hcobdd : ∀ᵐ ω ∂μ, Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ rhoTbyT q (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
        (tok.hittingTime (fun k ↦ S k ω) n))) :
    ∀ᵐ ω ∂μ, processEntropyRateBits μ S ≤
      Filter.liminf (fun n : ℕ ↦
        rhoTbyT q (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
          (tok.hittingTime (fun k ↦ S k ω) n)) atTop := by
  filter_upwards [ae_processEntropyRateBits_le_liminf_ereal_rhoTbyT tok hinj hS hErgS hErgX hB q hq,
    hcobdd] with ω hω hω_cobdd
  refine le_of_forall_lt fun r hr ↦ ?_
  set m : ℝ := (r + processEntropyRateBits μ S) / 2
  have hm_lt : m < processEntropyRateBits μ S := by dsimp [m]; linarith
  have hr_lt_m : r < m := by dsimp [m]; linarith
  have hm_e : (m : EReal) < Filter.liminf (fun n : ℕ ↦
      ((rhoTbyT q (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
        (tok.hittingTime (fun k ↦ S k ω) n) : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hm_lt) hω
  have hm_le : m ≤ Filter.liminf (fun n : ℕ ↦
      rhoTbyT q (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
        (tok.hittingTime (fun k ↦ S k ω) n)) atTop := by
    refine Filter.le_liminf_of_le hω_cobdd ?_
    filter_upwards [Filter.eventually_lt_of_lt_liminf hm_e] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le
  exact hr_lt_m.trans_le hm_le

end TokenByTokenCompression

section ArithmeticCodingCompression

private lemma seqPMF_full_support {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) (x : Fin n → X) :
    q.seqPMF n x ≠ 0 :=
  (q.seqPMF_ne_zero_iff n x).mpr fun _ ↦ hq _ _

/-- Dyadic prefix-free binary block code (`LLaMA+AC`) for `n`-token trajectories generated by
Shannon–Fano–Elias interval coding on `q.seqPMF n`. -/
noncomputable def acBlockCode {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) : (Fin n → X) → List Bool :=
  Classical.choose (exists_isPrefixFreeCode_dyadic_bounds (seqPMF_full_support q hq n))

/-- For every block length `n`, `acBlockCode q hq n` is an injective prefix-free binary code. -/
theorem acBlockCode_isPrefixFreeCode {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) :
    IsPrefixFreeCode (acBlockCode q hq n) :=
  (Classical.choose_spec (exists_isPrefixFreeCode_dyadic_bounds (seqPMF_full_support q hq n))).1

/-- Pointwise arithmetic-coding codeword length bound:
`|(acBlockCode q hq n x)| < ∑_{i=0}^{n-1} -log_2 q(x_i | x_{<i}) + 2`. -/
theorem length_acBlockCode_lt {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) (x : Fin n → X) :
    ((acBlockCode q hq n x).length : ℝ) <
      (∑ i : Fin n, -Real.logb 2 (q (seqPrefix x i) (x i)).toReal) + 2 := by
  have hpt := (Classical.choose_spec
    (exists_isPrefixFreeCode_dyadic_bounds (seqPMF_full_support q hq n))).2.2.1 x
  have hpos : ∀ i : Fin n, 0 < (q (seqPrefix x i) (x i)).toReal := fun i ↦
    ENNReal.toReal_pos (hq _ _) ((q _).apply_ne_top _)
  rw [q.toReal_seqPMF_apply, Real.logb_prod _ _ fun i _ ↦ (hpos i).ne'] at hpt
  rw [acBlockCode]
  simpa only [Finset.sum_neg_distrib] using hpt

/-- Block arithmetic-coding compression ratio $\rho_{\mathrm{LLM+AC}}$ (Equation (8)). -/
noncomputable def rhoACBlock {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) (x : Fin n → X) (numChars : ℕ) : ℝ :=
  compressionRatio (acBlockCode q hq n x).length numChars

/-- Definitional unfolding of `rhoACBlock`. -/
lemma rhoACBlock_def {X : Type*} [Fintype X] (q : CausalSource X) (hq : ∀ ctx x, q ctx x ≠ 0)
    (n : ℕ) (x : Fin n → X) (numChars : ℕ) :
    rhoACBlock q hq n x numChars = compressionRatio (acBlockCode q hq n x).length numChars := by
  rw [rhoACBlock]

/-- Finite-horizon upper bound for arithmetic coding: `rhoACBlock q hq n x numChars` exceeds
normalized cross-entropy per character by strictly less than `2 / numChars` bits/character. -/
theorem rhoACBlock_lt_crossEntropyPerChar_add_two_div {X : Type*} [Fintype X] (q : CausalSource X)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) (x : Fin n → X) {numChars : ℕ} (hchars : 0 < numChars) :
    rhoACBlock q hq n x numChars <
      (∑ i : Fin n, -Real.logb 2 (q (seqPrefix x i) (x i)).toReal) / (numChars : ℝ) +
        2 / (numChars : ℝ) := by
  rw [rhoACBlock_def, compressionRatio_def, ← add_div]
  exact div_lt_div_of_pos_right (length_acBlockCode_lt q hq n x) (Nat.cast_pos.mpr hchars)

private noncomputable def acLikelihoodRatio {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] (μ : Measure Ω) (X : ℕ → Ω → β) (q : CausalSource β)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) ^ (acBlockCode q hq n (prefixProj β n (fun i ↦ X i ω))).length /
    (prefixLaw μ X n).real {prefixProj β n (fun i ↦ X i ω)}

private lemma acLikelihoodRatio_eq_sum_indicator {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] (μ : Measure Ω) (X : ℕ → Ω → β) (q : CausalSource β)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) (ω : Ω) :
    acLikelihoodRatio μ X q hq n ω =
      ∑ x : Fin n → β,
        ({ω' : Ω | prefixProj β n (fun i ↦ X i ω') = x}).indicator
          (fun _ ↦ (1 / 2 : ℝ) ^ (acBlockCode q hq n x).length /
            (prefixLaw μ X n).real {x}) ω := by
  classical
  let w : Fin n → β := prefixProj β n (fun i ↦ X i ω)
  rw [Finset.sum_eq_single w]
  · simp [acLikelihoodRatio, w]
  · intro x _ hxw
    rw [Set.indicator_of_notMem]
    simpa [Set.mem_ofPred_eq, w] using hxw.symm
  · intro hw
    exact absurd (Finset.mem_univ w) hw

private lemma integrable_acLikelihoodRatio {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Ω → β} (hX : ∀ k, Measurable (X k)) (q : CausalSource β)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) :
    Integrable (acLikelihoodRatio μ X q hq n) μ := by
  have hproj : Measurable (fun ω ↦ prefixProj β n (fun i ↦ X i ω)) :=
    (measurable_prefixProj n).comp (Measurable.of_eval hX)
  have heq : acLikelihoodRatio μ X q hq n = fun ω ↦ ∑ x : Fin n → β,
      ((fun ω' ↦ prefixProj β n (fun i ↦ X i ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (1 / 2 : ℝ) ^ (acBlockCode q hq n x).length /
          (prefixLaw μ X n).real {x}) ω :=
    funext (acLikelihoodRatio_eq_sum_indicator μ X q hq n)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun x _ ↦
    (integrable_const _).indicator (hproj (measurableSet_singleton x))

private lemma integral_acLikelihoodRatio_le_one {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → β} (hX : ∀ k, Measurable (X k)) (q : CausalSource β)
    (hq : ∀ ctx x, q ctx x ≠ 0) (n : ℕ) :
    ∫ ω, acLikelihoodRatio μ X q hq n ω ∂μ ≤ 1 := by
  have hproj : Measurable (fun ω ↦ prefixProj β n (fun i ↦ X i ω)) :=
    (measurable_prefixProj n).comp (Measurable.of_eval hX)
  have heq : acLikelihoodRatio μ X q hq n = fun ω ↦ ∑ x : Fin n → β,
      ((fun ω' ↦ prefixProj β n (fun i ↦ X i ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (1 / 2 : ℝ) ^ (acBlockCode q hq n x).length /
          (prefixLaw μ X n).real {x}) ω :=
    funext (acLikelihoodRatio_eq_sum_indicator μ X q hq n)
  rw [heq]
  change ∫ ω, ∑ x : Fin n → β,
      ((fun ω' ↦ prefixProj β n (fun i ↦ X i ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (1 / 2 : ℝ) ^ (acBlockCode q hq n x).length /
          (prefixLaw μ X n).real {x}) ω ∂μ ≤ 1
  rw [integral_finsetSum Finset.univ fun x _ ↦
    (integrable_const _).indicator (hproj (measurableSet_singleton x))]
  have hmeas_eval : AEMeasurable (fun ω k ↦ X k ω) μ := (Measurable.of_eval hX).aemeasurable
  have hterm : ∀ x : Fin n → β,
      (∫ ω, ((fun ω' ↦ prefixProj β n (fun i ↦ X i ω')) ⁻¹' {x}).indicator
        (fun _ ↦ (1 / 2 : ℝ) ^ (acBlockCode q hq n x).length /
          (prefixLaw μ X n).real {x}) ω ∂μ) ≤
        (1 / 2 : ℝ) ^ (acBlockCode q hq n x).length := by
    intro x
    rw [integral_indicator_const _ (hproj (measurableSet_singleton x)), smul_eq_mul]
    have hreal : μ.real ((fun ω' ↦ prefixProj β n (fun i ↦ X i ω')) ⁻¹' {x}) =
        (prefixLaw μ X n).real {x} := by
      rw [Measure.real, Measure.real, ← map_prefixProj_pathLaw μ hmeas_eval n,
        Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton x), pathLaw_def,
        Measure.map_apply (Measurable.of_eval hX)
          (measurable_prefixProj n (measurableSet_singleton x))]
      rfl
    rw [hreal]
    by_cases hx : (prefixLaw μ X n).real {x} = 0
    · rw [hx, zero_mul]
      positivity
    · rw [mul_div_cancel₀ _ hx]
  have hkraft := (acBlockCode_isPrefixFreeCode q hq n).sum_one_div_card_pow_length_le_one
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hkraft
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans hkraft

private lemma ae_eventually_acLikelihoodRatio_lt_sq {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → β} (hX : ∀ k, Measurable (X k)) (q : CausalSource β)
    (hq : ∀ ctx x, q ctx x ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, acLikelihoodRatio μ X q hq n ω < (n : ℝ) ^ 2 := by
  let S : ℕ → Set Ω := fun n ↦
    if n = 0 then ∅ else {ω : Ω | (n : ℝ) ^ 2 ≤ acLikelihoodRatio μ X q hq n ω}
  have hS_le : ∀ n : ℕ, μ (S n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [S, hn]
    · have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun ω ↦
          div_nonneg (by positivity) measureReal_nonneg)
        (integrable_acLikelihoodRatio μ hX q hq n) ((n : ℝ) ^ 2)
      have hint_le : (n : ℝ) ^ 2 * μ.real {ω : Ω | (n : ℝ) ^ 2 ≤ acLikelihoodRatio μ X q hq n ω} ≤
          1 := hmarkov.trans (integral_acLikelihoodRatio_le_one hX q hq n)
      have hreal_le : μ.real (S n) ≤ 1 / (n : ℝ) ^ 2 := by
        simpa [S, hn, one_div, mul_comm] using (le_div_iff₀' hn_pos).mpr hint_le
      have hof : μ (S n) = ENNReal.ofReal (μ.real (S n)) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (S n))]
      rw [hof]
      exact ENNReal.ofReal_le_ofReal hreal_le
  have hsum_real : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsum_ne_top : (∑' n : ℕ, μ (S n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hS_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hnS hn1
  have hn0 : n ≠ 0 := by omega
  have hnot : ¬ (n : ℝ) ^ 2 ≤ acLikelihoodRatio μ X q hq n ω := by
    simpa [S, hn0] using hnS
  exact lt_of_not_ge hnot

/-- **Asymptotic Lower Bound for Arithmetic Coding (extended-real `liminf` form)**:
for any full-support causal LLM predictor `q : CausalSource β` on tokens, $H(\mathbf{S})$ is
almost surely bounded above in `EReal` by $\liminf_{N_T \to \infty} \rho_{\mathrm{LLM+AC}}$. -/
theorem ae_processEntropyRateBits_le_liminf_ereal_rhoAC {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tok : SequentialTokenizer α β)
    (hinj : tok.RestrictedInjective) {S : ℕ → Ω → α} (hS : ∀ k, Measurable (S k))
    (hErgS : Ergodic (shift α) (pathLaw μ S))
    (hErgX : Ergodic (shift β) (pathLaw μ (tokenProcess tok S)))
    {eb : ℝ} (hB : ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ ↦ (tok.hittingTime (fun k ↦ S k ω) i : ℝ) / i)
      atTop (𝓝 eb))
    (q : CausalSource β) (hq : ∀ ctx x, q ctx x ≠ 0) :
    ∀ᵐ ω ∂μ, (processEntropyRateBits μ S : EReal) ≤
      Filter.liminf (fun n : ℕ ↦
        ((rhoACBlock q hq n (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
          (tok.hittingTime (fun k ↦ S k ω) n) : ℝ) : EReal)) atTop := by
  have hX_meas : ∀ i, Measurable (tokenProcess tok S i) := measurable_tokenProcess tok hS
  have h1 := processEntropyRateBits_char_eq_div tok hinj hS hErgS hErgX hB
  have heb_pos : 0 < eb := pos_of_ae_tendsto_hittingTime tok S hB
  filter_upwards [ae_tendsto_neg_logb_prefixLaw_div hX_meas hErgX, ae_prefixLaw_pos hX_meas,
    ae_eventually_acLikelihoodRatio_lt_sq hX_meas q hq, hB] with ω hSMB hpos hratio hωB
  rw [h1]
  let u : ℕ → ℝ := fun n ↦
    (-(1 / (n : ℝ)) * Real.logb 2
      ((prefixLaw μ (tokenProcess tok S) n).real {fun i : Fin n ↦ tokenProcess tok S i.1 ω}) -
      2 * Real.logb 2 (n : ℝ) / (n : ℝ)) /
      ((tok.hittingTime (fun k ↦ S k ω) n : ℝ) / (n : ℝ))
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlogb_div : Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n : ℕ ↦ (2 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 ((2 / Real.log 2) * 0)) := hlog_div.const_mul (2 / Real.log 2)
    rw [mul_zero] at hconst
    refine hconst.congr fun n ↦ ?_
    rw [Real.logb]
    ring
  have hu_tend : Tendsto u atTop
      (𝓝 ((processEntropyRateBits μ (tokenProcess tok S) - 0) / eb)) :=
    (hSMB.sub hlogb_div).div hωB heb_pos.ne'
  rw [sub_zero] at hu_tend
  have hlim_u : ((processEntropyRateBits μ (tokenProcess tok S) / eb : ℝ) : EReal) =
      Filter.liminf (fun n : ℕ ↦ (u n : EReal)) atTop :=
    (Tendsto.liminf_eq (EReal.tendsto_coe.mpr hu_tend)).symm
  rw [hlim_u]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [hratio, eventually_ge_atTop 2] with n hn_rat hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hhit_pos_nat : 0 < tok.hittingTime (fun k ↦ S k ω) n :=
    lt_of_lt_of_le (by omega) (tok.i_le_hittingTime (fun k ↦ S k ω) n)
  have hhit_pos : (0 : ℝ) < (tok.hittingTime (fun k ↦ S k ω) n : ℝ) :=
    Nat.cast_pos.mpr hhit_pos_nat
  have hproj_eq : prefixProj β n (fun i ↦ tokenProcess tok S i ω) =
      fun i : Fin n ↦ tokenProcess tok S i.1 ω := by
    ext i
    exact prefixProj_apply n (fun j ↦ tokenProcess tok S j ω) i
  have hp_pos : 0 < (prefixLaw μ (tokenProcess tok S) n).real
      {prefixProj β n (fun i ↦ tokenProcess tok S i ω)} := by
    rw [hproj_eq]
    exact hpos n
  let L : ℕ := (acBlockCode q hq n (prefixProj β n (fun i ↦ tokenProcess tok S i ω))).length
  have hpow_lt : (1 / 2 : ℝ) ^ L <
      (n : ℝ) ^ 2 * (prefixLaw μ (tokenProcess tok S) n).real
        {prefixProj β n (fun i ↦ tokenProcess tok S i ω)} :=
    (div_lt_iff₀ hp_pos).mp hn_rat
  have hlog_lt : Real.logb 2 ((1 / 2 : ℝ) ^ L) <
      Real.logb 2 ((n : ℝ) ^ 2 * (prefixLaw μ (tokenProcess tok S) n).real
        {prefixProj β n (fun i ↦ tokenProcess tok S i ω)}) :=
    Real.logb_lt_logb one_lt_two (by positivity) hpow_lt
  have hlhs : Real.logb 2 ((1 / 2 : ℝ) ^ L) = -(L : ℝ) := by
    rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    ring
  have hrhs : Real.logb 2 ((n : ℝ) ^ 2 * (prefixLaw μ (tokenProcess tok S) n).real
      {prefixProj β n (fun i ↦ tokenProcess tok S i ω)}) =
      2 * Real.logb 2 (n : ℝ) +
        Real.logb 2 ((prefixLaw μ (tokenProcess tok S) n).real
          {prefixProj β n (fun i ↦ tokenProcess tok S i ω)}) := by
    rw [Real.logb_mul (sq_pos_of_pos hn_pos).ne' hp_pos.ne', Real.logb_pow]
    push_cast
    ring
  rw [hlhs, hrhs, hproj_eq] at hlog_lt
  have hrate_le :
      -(1 / (n : ℝ)) * Real.logb 2
        ((prefixLaw μ (tokenProcess tok S) n).real {fun i : Fin n ↦ tokenProcess tok S i.1 ω}) -
      2 * Real.logb 2 (n : ℝ) / (n : ℝ) ≤ (L : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hmul : (-(1 / (n : ℝ)) * Real.logb 2
        ((prefixLaw μ (tokenProcess tok S) n).real {fun i : Fin n ↦ tokenProcess tok S i.1 ω}) -
      2 * Real.logb 2 (n : ℝ) / (n : ℝ)) * (n : ℝ) =
      -Real.logb 2 ((prefixLaw μ (tokenProcess tok S) n).real
        {fun i : Fin n ↦ tokenProcess tok S i.1 ω}) - 2 * Real.logb 2 (n : ℝ) := by
      field_simp
    linarith
  have hb_pos : 0 < (tok.hittingTime (fun k ↦ S k ω) n : ℝ) / (n : ℝ) :=
    div_pos hhit_pos hn_pos
  have hdiv_le : u n ≤ ((L : ℝ) / (n : ℝ)) /
      ((tok.hittingTime (fun k ↦ S k ω) n : ℝ) / (n : ℝ)) :=
    div_le_div_of_nonneg_right hrate_le hb_pos.le
  have hsimp : ((L : ℝ) / (n : ℝ)) /
      ((tok.hittingTime (fun k ↦ S k ω) n : ℝ) / (n : ℝ)) =
      rhoACBlock q hq n (prefixProj β n (fun i ↦ tokenProcess tok S i ω))
        (tok.hittingTime (fun k ↦ S k ω) n) := by
    rw [rhoACBlock_def, compressionRatio_def]
    dsimp only [L]
    field_simp [hn_ne, hhit_pos.ne']
  rw [EReal.coe_le_coe_iff, ← hsimp]
  exact hdiv_le

end ArithmeticCodingCompression

section JointWitness

/-- Fair coin-flip Bernoulli product measure on infinite Boolean sequences `ℕ → Bool`. -/
noncomputable def uniformBoolMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)

private instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  rw [uniformBoolMeasure]
  infer_instance

private noncomputable def boolThreeTokenWeights : Fin 3 → ℝ≥0∞
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 1 / 4

private lemma boolThreeTokenWeights_sum : ∑ i : Fin 3, boolThreeTokenWeights i = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [boolThreeTokenWeights]
  have hne : (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 ≠ ∞ := by simp
  rw [← ENNReal.toReal_eq_toReal_iff' hne ENNReal.one_ne_top]
  simp only [ENNReal.toReal_add (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞) (by simp : (1 / 4 : ℝ≥0∞) ≠ ∞),
    ENNReal.toReal_add (by simp : (1 / 2 : ℝ≥0∞) + 1 / 4 ≠ ∞) (by simp : (1 / 4 : ℝ≥0∞) ≠ ∞),
    ENNReal.toReal_div, ENNReal.toReal_one]
  norm_num

/-- Stationary token probability mass function `(1/2, 1/4, 1/4)` induced by pushing forward
`uniformBoolMeasure` through `boolThreeTokenizer`. -/
noncomputable def boolThreeTokenPMF : PMF (Fin 3) :=
  PMF.ofFintype boolThreeTokenWeights boolThreeTokenWeights_sum

/-- Probability of token `0` under `boolThreeTokenPMF` is `1 / 2`. -/
@[simp] theorem toReal_boolThreeTokenPMF_zero : (boolThreeTokenPMF 0).toReal = 1 / 2 := by
  change ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2
  rw [ENNReal.toReal_div]
  norm_num

/-- Probability of token `1` under `boolThreeTokenPMF` is `1 / 4`. -/
@[simp] theorem toReal_boolThreeTokenPMF_one : (boolThreeTokenPMF 1).toReal = 1 / 4 := by
  change ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4
  rw [ENNReal.toReal_div]
  norm_num

/-- Probability of token `2` under `boolThreeTokenPMF` is `1 / 4`. -/
@[simp] theorem toReal_boolThreeTokenPMF_two : (boolThreeTokenPMF 2).toReal = 1 / 4 := by
  change ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4
  rw [ENNReal.toReal_div]
  norm_num

/-- Every token `t : Fin 3` has strictly nonzero probability under `boolThreeTokenPMF`. -/
theorem boolThreeTokenPMF_ne_zero (t : Fin 3) : boolThreeTokenPMF t ≠ 0 := by
  fin_cases t <;> simp [boolThreeTokenPMF, boolThreeTokenWeights]

private def tokenWord : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true, false]
  | 2 => [true, true]

private lemma boolThreeTokenPMF_eq_half_pow (t : Fin 3) :
    boolThreeTokenPMF t = (1 / 2 : ℝ≥0∞) ^ (tokenWord t).length := by
  fin_cases t
  · simp [boolThreeTokenPMF, boolThreeTokenWeights, tokenWord]
  · simp only [boolThreeTokenPMF, PMF.ofFintype_apply, boolThreeTokenWeights, tokenWord,
      List.length_cons, List.length_nil]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one]
    norm_num
  · simp only [boolThreeTokenPMF, PMF.ofFintype_apply, boolThreeTokenWeights, tokenWord,
      List.length_cons, List.length_nil]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one]
    norm_num

private lemma boolThreeTokenizer_emit_tokenWord_append (t : Fin 3) (v : List Bool) :
    boolThreeTokenizer.emit (tokenWord t ++ v) = t :: boolThreeTokenizer.emit v := by
  fin_cases t <;> simp [tokenWord]

private lemma boolThreeTokenizer_emit_flatten (ts : List (Fin 3)) :
    boolThreeTokenizer.emit (ts.map tokenWord).flatten = ts := by
  induction ts with
  | nil => simp [boolThreeTokenizer.emit_nil]
  | cons t ts ih =>
    simp [boolThreeTokenizer_emit_tokenWord_append, ih]

private lemma boolThreeTokenizer_emit_flatten_append_true (ts : List (Fin 3)) :
    boolThreeTokenizer.emit ((ts.map tokenWord).flatten ++ [true]) = ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp [List.append_assoc, boolThreeTokenizer_emit_tokenWord_append, ih]

private lemma boolThreeTokenizer_isHittingPrefix_flatten (ts : List (Fin 3)) :
    boolThreeTokenizer.IsHittingPrefix (ts.map tokenWord).flatten := by
  induction ts using List.reverseRecOn with
  | nil => simp
  | append_singleton ts t _ =>
    rw [boolThreeTokenizer.isHittingPrefix_iff]
    right
    rw [boolThreeTokenizer_emit_flatten (ts ++ [t]), List.length_append, List.length_singleton]
    simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    have hdrop :
        ((ts.map tokenWord).flatten ++ tokenWord t).dropLast =
          (ts.map tokenWord).flatten ++ (tokenWord t).dropLast :=
      List.dropLast_append_of_ne_nil (by fin_cases t <;> simp [tokenWord])
    rw [hdrop]
    have hemit_drop :
        boolThreeTokenizer.emit ((ts.map tokenWord).flatten ++ (tokenWord t).dropLast) = ts := by
      fin_cases t
      · simp [tokenWord, boolThreeTokenizer_emit_flatten]
      · simpa [tokenWord] using boolThreeTokenizer_emit_flatten_append_true ts
      · simpa [tokenWord] using boolThreeTokenizer_emit_flatten_append_true ts
    rw [hemit_drop]
    exact Nat.lt_succ_self ts.length

private lemma boolThreeTokenizer_charPrefix_hittingTime_eq (ω : ℕ → Bool) (N : ℕ) :
    charPrefix ω (boolThreeTokenizer.hittingTime ω N) =
      ((List.ofFn (fun j : Fin N ↦ boolThreeTokenizer.infTokenize ω j.1)).map
        tokenWord).flatten := by
  let ts : List (Fin 3) := List.ofFn (fun j : Fin N ↦ boolThreeTokenizer.infTokenize ω j.1)
  have heq :
      boolThreeTokenizer.emit (charPrefix ω (boolThreeTokenizer.hittingTime ω N)) =
        boolThreeTokenizer.emit (ts.map tokenWord).flatten := by
    rw [← boolThreeTokenizer.list_ofFn_infTokenize_eq_emit_hittingTime ω N,
      boolThreeTokenizer_emit_flatten]
  exact (boolThreeTokenizer.restrictedInjective_def).mp boolThreeTokenizer_restrictedInjective
    (boolThreeTokenizer.hittingTime_isHittingPrefix ω N)
    (boolThreeTokenizer_isHittingPrefix_flatten ts) heq

private lemma boolThreeTokenizer_prefix_event_eq (N : ℕ) (w : Fin N → Fin 3) :
    let u : List Bool := ((List.ofFn w).map tokenWord).flatten
    {ω : ℕ → Bool | ∀ j : Fin N,
        tokenProcess boolThreeTokenizer (fun k (ω' : ℕ → Bool) ↦ ω' k) j.1 ω = w j} =
      {ω : ℕ → Bool | ∀ k : Fin u.length, ω k.1 = u[k.1]} := by
  dsimp only
  set u : List Bool := ((List.ofFn w).map tokenWord).flatten
  ext ω
  simp only [Set.mem_ofPred_eq, tokenProcess_apply]
  constructor
  · intro htok
    have hof : List.ofFn (fun j : Fin N ↦ boolThreeTokenizer.infTokenize ω j.1) = List.ofFn w := by
      congr 1
      funext j
      exact htok j
    have hchar : charPrefix ω (boolThreeTokenizer.hittingTime ω N) = u := by
      rw [boolThreeTokenizer_charPrefix_hittingTime_eq, hof]
    have hlen_hit : boolThreeTokenizer.hittingTime ω N = u.length := by
      have := congrArg List.length hchar
      simpa using this
    rw [hlen_hit] at hchar
    intro k
    have hk := congrArg (fun l : List Bool ↦ l[k.1]?) hchar
    have hlen_c : (charPrefix ω u.length).length = u.length := charPrefix_length ω u.length
    rw [List.getElem?_eq_getElem (hlen_c.symm ▸ k.isLt),
      List.getElem?_eq_getElem k.isLt, Option.some.injEq, charPrefix_getElem] at hk
    exact hk
  · intro hchar j
    have hpref : charPrefix ω u.length = u := by
      apply List.ext_getElem (by simp)
      intro k _ hk
      rw [charPrefix_getElem]
      exact hchar ⟨k, hk⟩
    have hemit_u : boolThreeTokenizer.emit u = List.ofFn w :=
      boolThreeTokenizer_emit_flatten (List.ofFn w)
    have hlen_emit : (boolThreeTokenizer.emit (charPrefix ω u.length)).length = N := by
      rw [hpref, hemit_u, List.length_ofFn]
    have hj_lt : j.1 < (boolThreeTokenizer.emit (charPrefix ω u.length)).length := by
      rw [hlen_emit]
      exact j.isLt
    rw [boolThreeTokenizer.infTokenize_eq_getElem_of_lt_length ω hj_lt]
    simp [hpref, hemit_u]

private lemma pathLaw_boolThreeTokenizer_prefix (N : ℕ) (w : Fin N → Fin 3) :
    (pathLaw uniformBoolMeasure
      (tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k)))
      {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} =
      ∏ j : Fin N, boolThreeTokenPMF (w j) := by
  let X := tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k)
  have hX_meas : ∀ j, Measurable (X j) :=
    measurable_tokenProcess boolThreeTokenizer fun k ↦ measurable_pi_apply k
  have hcyl_meas : MeasurableSet {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} := by
    have heq : {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} =
        Set.univ.pi (fun k : ℕ ↦ if hk : k < N then {w ⟨k, hk⟩} else Set.univ) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine ⟨fun h k ↦ ?_, fun h j ↦ ?_⟩
      · by_cases hk : k < N
        · simp [hk, h ⟨k, hk⟩]
        · simp [hk]
      · have hj := h j.1
        simpa [j.isLt] using hj
    rw [heq]
    refine MeasurableSet.univ_pi fun k ↦ ?_
    by_cases hk : k < N <;> simp [hk]
  rw [pathLaw_def, Measure.map_apply (Measurable.of_eval hX_meas) hcyl_meas]
  change uniformBoolMeasure
    {ω : ℕ → Bool | ∀ j : Fin N, X j.1 ω = w j} = ∏ j : Fin N, boolThreeTokenPMF (w j)
  rw [boolThreeTokenizer_prefix_event_eq N w]
  set u : List Bool := ((List.ofFn w).map tokenWord).flatten
  have hpi : {ω : ℕ → Bool | ∀ k : Fin u.length, ω k.1 = u[k.1]} =
      (Finset.range u.length : Set ℕ).pi
        (fun k : ℕ ↦ if hk : k < u.length then {u[k]} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
    · rw [dite_eq_left hk, Set.mem_singleton_iff]
      exact h ⟨k, hk⟩
    · have hk := h k.1 k.isLt
      rwa [dite_eq_left k.isLt, Set.mem_singleton_iff] at hk
  rw [hpi, uniformBoolMeasure,
    Measure.infinitePi_pi (fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
      (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Fin.prod_univ_eq_prod_range]
  have hfac : ∀ k : Fin u.length,
      uniformOn (Set.univ : Set Bool) (if hk : k.1 < u.length then {u[k.1]} else Set.univ) =
        1 / 2 := fun k ↦ by
    rw [dite_eq_left k.isLt, uniformOn_univ, Measure.count_singleton]
    norm_num
  simp_rw [hfac, Finset.prod_const, Finset.card_fin]
  have hulen : u.length = ∑ j : Fin N, (tokenWord (w j)).length := by
    simp [u, List.length_flatten, Function.comp_def, List.sum_ofFn]
  rw [hulen, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (boolThreeTokenPMF_eq_half_pow (w j)).symm

private lemma sum_piFinset_prod {α : Type*} :
    ∀ (N : ℕ) (A : Fin N → Finset α) (f : Fin N → α → ℝ≥0∞),
      ∑ w ∈ Fintype.piFinset A, ∏ j : Fin N, f j (w j) =
        ∏ j : Fin N, ∑ a ∈ A j, f j a
  | 0, _, _ => by simp
  | N + 1, A, f => by
    classical
    have hbij : ∑ w ∈ Fintype.piFinset A, ∏ j : Fin (N + 1), f j (w j) =
        ∑ p ∈ A 0 ×ˢ Fintype.piFinset (fun j : Fin N ↦ A j.succ),
          f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j) := by
      refine Finset.sum_bij (fun w _ ↦ (w 0, fun j : Fin N ↦ w j.succ))
        (fun w hw ↦ Finset.mem_product.mpr ⟨(Fintype.mem_piFinset.mp hw) 0,
          Fintype.mem_piFinset.mpr fun j ↦ (Fintype.mem_piFinset.mp hw) j.succ⟩)
        (fun w₁ _ w₂ _ h ↦ ?_)
        (fun p hp ↦ ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr fun j ↦
          Fin.cases (Finset.mem_product.mp hp).1
            (fun r ↦ (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r) j,
          by ext <;> simp⟩)
        (fun w _ ↦ Fin.prod_univ_succ fun j : Fin (N + 1) ↦ f j (w j))
      ext j
      refine Fin.cases ?_ ?_ j
      · exact congrArg Prod.fst h
      · intro r
        exact congrFun (congrArg Prod.snd h) r
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Fin.prod_univ_succ,
      sum_piFinset_prod N (fun j : Fin N ↦ A j.succ) (fun j ↦ f j.succ)]

/-- **Exact Path Law of `boolThreeTokenizer` on the Fair Bernoulli Shift**: applying
`boolThreeTokenizer` to `uniformBoolMeasure` produces an i.i.d. `Fin 3` token process with
marginal distribution `boolThreeTokenPMF = (1/2, 1/4, 1/4)`. -/
theorem pathLaw_boolThreeTokenizer :
    pathLaw uniformBoolMeasure
      (tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k)) =
      Measure.infinitePi fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure := by
  classical
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure) fun s t _ ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsN : ∀ i ∈ s, i < N := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let A : Fin N → Finset (Fin 3) := fun j ↦ if j.1 ∈ s then (t j.1).toFinset else Finset.univ
  have hdecomp : Set.pi (s : Set ℕ) t =
      ⋃ w ∈ Fintype.piFinset A, {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} := by
    ext y
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq,
      Fintype.mem_piFinset]
    constructor
    · intro hy
      refine ⟨fun j : Fin N ↦ y j.1, fun j ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [A]
      split_ifs with hjs
      · exact Set.mem_toFinset.mpr (hy j.1 hjs)
      · exact Finset.mem_univ _
    · rintro ⟨w, hw, hy⟩ i hi
      have hwi := hw ⟨i, hsN i hi⟩
      dsimp only [A] at hwi
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)), Set.mem_toFinset] at hwi
      rw [hy ⟨i, hsN i hi⟩]
      exact hwi
  have hdisj :
      ((Fintype.piFinset A : Finset (Fin N → Fin 3)) : Set (Fin N → Fin 3)).PairwiseDisjoint
        fun w ↦ {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    funext j
    exact (hy₁ j).symm.trans (hy₂ j)
  have hmeas_cyl : ∀ w ∈ Fintype.piFinset A,
      MeasurableSet {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} := by
    intro w _
    have heq : {y : ℕ → Fin 3 | ∀ j : Fin N, y j.1 = w j} =
        Set.univ.pi (fun k : ℕ ↦ if hk : k < N then {w ⟨k, hk⟩} else Set.univ) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine ⟨fun h k ↦ ?_, fun h j ↦ ?_⟩
      · by_cases hk : k < N
        · simp [hk, h ⟨k, hk⟩]
        · simp [hk]
      · have hj := h j.1
        simpa [j.isLt] using hj
    rw [heq]
    refine MeasurableSet.univ_pi fun k ↦ ?_
    by_cases hk : k < N <;> simp [hk]
  rw [hdecomp, measure_biUnion_finset hdisj hmeas_cyl]
  simp_rw [pathLaw_boolThreeTokenizer_prefix N]
  rw [sum_piFinset_prod]
  have hterm : ∀ j : Fin N,
      (∑ a ∈ A j, boolThreeTokenPMF a) =
        if j.1 ∈ s then boolThreeTokenPMF.toMeasure (t j.1) else 1 := by
    intro j
    dsimp only [A]
    split_ifs with hjs
    · rw [PMF.toMeasure_apply_fintype boolThreeTokenPMF (t j.1)]
      have hsub : ∑ a ∈ (t j.1).toFinset, (t j.1).indicator (⇑boolThreeTokenPMF) a =
          ∑ a, (t j.1).indicator (⇑boolThreeTokenPMF) a := by
        refine Finset.sum_subset (Finset.subset_univ (t j.1).toFinset) fun a _ ha ↦ ?_
        simp only [Set.mem_toFinset] at ha
        exact Set.indicator_of_notMem ha _
      rw [← hsub]
      exact Finset.sum_congr rfl fun a ha ↦
        (Set.indicator_of_mem (Set.mem_toFinset.mp ha) (⇑boolThreeTokenPMF)).symm
    · dsimp only [boolThreeTokenPMF]
      simp only [PMF.ofFintype_apply]
      exact boolThreeTokenWeights_sum
  simp_rw [hterm]
  have hsplit : (∏ j : Fin N, if j.1 ∈ s then boolThreeTokenPMF.toMeasure (t j.1) else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ∈ s),
        boolThreeTokenPMF.toMeasure (t j.1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N ↦ j.1 ∈ s)]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ∈ s),
        if j.1 ∈ s then boolThreeTokenPMF.toMeasure (t j.1) else 1) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ∈ s),
          boolThreeTokenPMF.toMeasure (t j.1) :=
      Finset.prod_congr rfl fun j hj ↦
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hj).2)
    have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 ∈ s),
        if j.1 ∈ s then boolThreeTokenPMF.toMeasure (t j.1) else 1) = 1 :=
      Finset.prod_eq_one fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hj).2 h)
    rw [h1, h2, mul_one]
  rw [hsplit]
  refine Finset.prod_bij (fun (j : Fin N) _ ↦ j.1)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, hsN i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The induced `Fin 3` token process of `boolThreeTokenizer` on `uniformBoolMeasure` is
ergodic under the one-sided shift `shift (Fin 3)`. -/
theorem ergodic_tokenProcess_boolThreeTokenizer :
    Ergodic (shift (Fin 3))
      (pathLaw uniformBoolMeasure
        (tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k))) := by
  rw [pathLaw_boolThreeTokenizer]
  exact (Measure.isExact_shift_infinitePi_const boolThreeTokenPMF.toMeasure).ergodic

/-- The induced `Fin 3` token process of `boolThreeTokenizer` on `uniformBoolMeasure` has
base-$2$ entropy rate `3 / 2` bits per token. -/
theorem processEntropyRateBits_tokenProcess_boolThreeTokenizer :
    processEntropyRateBits uniformBoolMeasure
      (tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k)) = 3 / 2 := by
  let μX := Measure.infinitePi fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure
  have hpath : pathLaw μX (fun k y ↦ y k) = μX := pathLaw_coord μX
  have hmp : MeasurePreserving (shift (Fin 3)) μX μX := by
    have hshift : shift (Fin 3) = fun y i ↦ y (i + 1) := funext fun y ↦ funext (shift_apply y)
    refine ⟨measurable_shift, ?_⟩
    rw [hshift]
    exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective 1)
  have hP : ∀ S ∈ (coordFinpartition (Fin 3)).parts, MeasurableSet S := fun _ hS ↦
    measurableSet_of_mem_coordFinpartition (Fin 3) hS
  have htend := hmp.tendsto_partitionEntropy_div hP
  have hconst : ∀ n : ℕ, 1 ≤ n →
      partitionEntropy μX ((coordFinpartition (Fin 3)).dynamicalRefinement (shift (Fin 3)) n) /
        (n : ℝ) = Real.log 2 * (3 / 2 : ℝ) := by
    intro n hn
    rw [dynamicalRefinement_coordFinpartition]
    have hpart_ent : partitionEntropy μX (Finpartition.ofFibers (prefixProj (Fin 3) n)) =
        ∑ w : Fin n → Fin 3, Real.negMulLog (μX.real (prefixProj (Fin 3) n ⁻¹' {w})) := by
      have hparts : (Finpartition.ofFibers (prefixProj (Fin 3) n)).parts =
          (Finset.univ.image fun w : Fin n → Fin 3 ↦ prefixProj (Fin 3) n ⁻¹' {w}).erase ∅ := by
        ext B
        simp only [Finpartition.mem_ofFibers_parts, Finset.mem_erase, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨Set.nonempty_iff_ne_empty.mp ⟨x, rfl⟩, prefixProj (Fin 3) n x, rfl⟩
        · rintro ⟨hB, w, rfl⟩
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
          exact ⟨x, by simpa using hx ▸ rfl⟩
      rw [partitionEntropy_def, hparts]
      have hdisj :
          ((Finset.univ : Finset (Fin n → Fin 3)) : Set (Fin n → Fin 3)).PairwiseDisjoint
            fun w ↦ prefixProj (Fin 3) n ⁻¹' {w} :=
        fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage _
      have heq : (Finset.univ.image fun w : Fin n → Fin 3 ↦ prefixProj (Fin 3) n ⁻¹' {w}).erase ∅ =
          (Finset.univ.filter fun w : Fin n → Fin 3 ↦ prefixProj (Fin 3) n ⁻¹' {w} ≠ ∅).image
            fun w ↦ prefixProj (Fin 3) n ⁻¹' {w} := by
        ext B
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        exact ⟨fun ⟨hB, w, h⟩ ↦ ⟨w, h ▸ hB, h⟩, fun ⟨w, hne, h⟩ ↦ ⟨h ▸ hne, w, h⟩⟩
      have hinj : Set.InjOn (fun w : Fin n → Fin 3 ↦ prefixProj (Fin 3) n ⁻¹' {w})
          ↑(Finset.univ.filter fun w : Fin n → Fin 3 ↦ prefixProj (Fin 3) n ⁻¹' {w} ≠ ∅) := by
        intro w₁ h₁ w₂ h₂ h12
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
        by_contra hne
        have hd : Disjoint (prefixProj (Fin 3) n ⁻¹' {w₁}) (prefixProj (Fin 3) n ⁻¹' {w₂}) :=
          hdisj (Finset.mem_coe.mpr (Finset.mem_univ w₁))
            (Finset.mem_coe.mpr (Finset.mem_univ w₂)) hne
        rw [show prefixProj (Fin 3) n ⁻¹' {w₁} = prefixProj (Fin 3) n ⁻¹' {w₂} from h12] at hd
        exact h₂ (Set.bot_eq_empty ▸ disjoint_self.mp hd)
      rw [heq, Finset.sum_image hinj,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun w : Fin n → Fin 3 ↦ prefixProj (Fin 3) n ⁻¹' {w} ≠ ∅),
        Finset.sum_eq_zero (s := Finset.univ.filter
          (fun w : Fin n → Fin 3 ↦ ¬prefixProj (Fin 3) n ⁻¹' {w} ≠ ∅))
          fun w hw ↦ by rw [Classical.not_not.mp (Finset.mem_filter.mp hw).2]; simp,
        add_zero]
    have hcyl : ∀ w : Fin n → Fin 3,
        μX.real (prefixProj (Fin 3) n ⁻¹' {w}) =
          ((PMF.pi fun _ : Fin n ↦ boolThreeTokenPMF) w).toReal := by
      intro w
      have hpre : prefixProj (Fin 3) n ⁻¹' {w} =
          (Finset.range n : Set ℕ).pi fun j ↦ if h : j < n then {w ⟨j, h⟩} else Set.univ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
          Finset.mem_range]
        exact ⟨fun hw j hj ↦ by
            rw [dite_eq_left hj, Set.mem_singleton_iff]
            exact congrFun hw ⟨j, hj⟩,
          fun hw ↦ funext fun i ↦ by
            have hi := hw i.val i.isLt
            rwa [dite_eq_left i.isLt, Set.mem_singleton_iff] at hi⟩
      rw [Measure.real_def, hpre,
        Measure.infinitePi_pi (fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure)
          (fun _ _ ↦ MeasurableSet.of_discrete),
        ← Fin.prod_univ_eq_prod_range,
        Finset.prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt],
        ENNReal.toReal_prod, PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hpart_ent' : partitionEntropy μX (Finpartition.ofFibers (prefixProj (Fin 3) n)) =
        ∑ w : Fin n → Fin 3,
          Real.negMulLog ((PMF.pi fun _ : Fin n ↦ boolThreeTokenPMF) w).toReal := by
      rw [hpart_ent]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hcyl w]
    rw [hpart_ent']
    have hpi_ent := pmfEntropyBase_pi 2 (fun _ : Fin n ↦ boolThreeTokenPMF)
    rw [pmfEntropyBase_def, pmfEntropyBase_def] at hpi_ent
    simp only [Nat.cast_ofNat, ← Finset.sum_div] at hpi_ent
    have hsum_ent : (∑ w : Fin n → Fin 3,
        Real.negMulLog ((PMF.pi fun _ : Fin n ↦ boolThreeTokenPMF) w).toReal) =
        (n : ℝ) * ∑ t : Fin 3, Real.negMulLog (boolThreeTokenPMF t).toReal := by
      have hdiv := (div_left_inj₀ (Real.log_pos one_lt_two).ne').mp hpi_ent
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hdiv
      exact hdiv
    have hsingle : ∑ t : Fin 3, Real.negMulLog (boolThreeTokenPMF t).toReal =
        Real.log 2 * (3 / 2 : ℝ) := by
      simp only [Fin.sum_univ_three, Real.negMulLog_def, toReal_boolThreeTokenPMF_zero,
        toReal_boolThreeTokenPMF_one, toReal_boolThreeTokenPMF_two]
      have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.log_rpow (by norm_num)]
      have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hlog2, hlog4]
      ring
    rw [hsum_ent, hsingle]
    exact mul_div_cancel_left₀ (Real.log 2 * (3 / 2 : ℝ))
      (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))
  have hent : processEntropyRateBits uniformBoolMeasure
      (tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k)) =
      processEntropyRate μX (fun k y ↦ y k) / Real.log 2 := by
    rw [processEntropyRateBits_def, processEntropyRate_def, processEntropyRate_def,
      pathLaw_boolThreeTokenizer, hpath]
  have hent_nat : processEntropyRate μX (fun k y ↦ y k) = Real.log 2 * (3 / 2 : ℝ) := by
    rw [processEntropyRate_def, hpath]
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hconst n hn).symm))
  rw [hent, hent_nat, mul_div_cancel_left₀ _ (Real.log_pos one_lt_two).ne']

private lemma boolThreeTokenizer_hittingTime_eq_sum (ω : ℕ → Bool) (i : ℕ) :
    boolThreeTokenizer.hittingTime ω i =
      ∑ r ∈ Finset.range i,
        (tokenWord
          (tokenProcess boolThreeTokenizer (fun k (ω' : ℕ → Bool) ↦ ω' k) r ω)).length := by
  have hchar := boolThreeTokenizer_charPrefix_hittingTime_eq ω i
  have hlen := congrArg List.length hchar
  rw [charPrefix_length, List.length_flatten, List.map_map, Function.comp_def,
    List.map_ofFn, List.sum_ofFn] at hlen
  simp only [Function.comp_apply] at hlen
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    (tokenWord (boolThreeTokenizer.infTokenize ω r)).length) i] at hlen
  simp_rw [tokenProcess_def]
  exact hlen

/-- Strong law of large numbers for normalized hitting times of `boolThreeTokenizer` under
`uniformBoolMeasure`: `boolThreeTokenizer.hittingTime ω i / i → 3 / 2` almost surely. -/
theorem ae_tendsto_hittingTime_boolThreeTokenizer :
    ∀ᵐ ω ∂uniformBoolMeasure,
      Tendsto (fun i : ℕ ↦ (boolThreeTokenizer.hittingTime ω i : ℝ) / (i : ℝ))
        atTop (𝓝 (3 / 2 : ℝ)) := by
  let X := tokenProcess boolThreeTokenizer (fun k (ω : ℕ → Bool) ↦ ω k)
  have hX_meas : ∀ k, Measurable (X k) :=
    measurable_tokenProcess boolThreeTokenizer fun k ↦ measurable_pi_apply k
  have hpath_meas : Measurable (fun ω : ℕ → Bool ↦ fun j : ℕ ↦ X j ω) :=
    Measurable.of_eval hX_meas
  have hprobX : IsProbabilityMeasure (pathLaw uniformBoolMeasure X) := by
    rw [pathLaw_boolThreeTokenizer]
    infer_instance
  let g₀ : Fin 3 → ℝ := fun t ↦ ((tokenWord t).length : ℝ)
  let g : (ℕ → Fin 3) → ℝ := fun y ↦ g₀ (y 0)
  have hg₀_meas : Measurable g₀ := measurable_from_top
  have hg_meas : Measurable g := hg₀_meas.comp (measurable_pi_apply 0)
  have hg_int : Integrable g (pathLaw uniformBoolMeasure X) := by
    rw [pathLaw_boolThreeTokenizer]
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rcases h : y 0 with ⟨_ | _ | _ | _, hlt⟩
    · simp [tokenWord]
    · simp [tokenWord]
    · simp [tokenWord]
    · omega
  have hint_eq : (∫ y : ℕ → Fin 3, g y ∂(pathLaw uniformBoolMeasure X)) = 3 / 2 := by
    rw [pathLaw_boolThreeTokenizer]
    have hmap0 :
        (Measure.infinitePi fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure).map
          (fun y : ℕ → Fin 3 ↦ y 0) = boolThreeTokenPMF.toMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure) 0
    have hint_map :
        (∫ y : ℕ → Fin 3, g₀ (y 0)
          ∂(Measure.infinitePi fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure)) =
          ∫ t : Fin 3, g₀ t ∂boolThreeTokenPMF.toMeasure := by
      conv_rhs => rw [← hmap0]
      exact (integral_map (measurable_pi_apply 0).aemeasurable hg₀_meas.aestronglyMeasurable).symm
    change (∫ y : ℕ → Fin 3, g₀ (y 0)
      ∂(Measure.infinitePi fun _ : ℕ ↦ boolThreeTokenPMF.toMeasure)) = 3 / 2
    rw [hint_map, integral_fintype (f := g₀) Integrable.of_finite, Fin.sum_univ_three]
    have hm0 : boolThreeTokenPMF.toMeasure.real {0} = 1 / 2 := by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact toReal_boolThreeTokenPMF_zero
    have hm1 : boolThreeTokenPMF.toMeasure.real {1} = 1 / 4 := by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact toReal_boolThreeTokenPMF_one
    have hm2 : boolThreeTokenPMF.toMeasure.real {2} = 1 / 4 := by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact toReal_boolThreeTokenPMF_two
    simp only [smul_eq_mul, hm0, hm1, hm2, g₀, tokenWord, List.length_cons, List.length_nil]
    norm_num
  have hbirk : ∀ᵐ ω ∂uniformBoolMeasure,
      Tendsto (fun i : ℕ ↦ birkhoffAverage ℝ (shift (Fin 3)) g i (fun j ↦ X j ω))
        atTop (𝓝 (∫ y : ℕ → Fin 3, g y ∂(pathLaw uniformBoolMeasure X))) :=
    ae_of_ae_map hpath_meas.aemeasurable
      (ergodic_tokenProcess_boolThreeTokenizer.ae_tendsto_birkhoffAverage_integral hg_int)
  filter_upwards [hbirk] with ω hω
  rw [hint_eq] at hω
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [birkhoffAverage, smul_eq_mul, birkhoffSum]
  have hsum : (∑ r ∈ Finset.range i, g ((shift (Fin 3))^[r] (fun j ↦ X j ω))) =
      (boolThreeTokenizer.hittingTime ω i : ℝ) := by
    have hterm : ∀ r ∈ Finset.range i,
        g ((shift (Fin 3))^[r] (fun j ↦ X j ω)) = ((tokenWord (X r ω)).length : ℝ) := by
      intro r _
      dsimp only [g, g₀]
      rw [shift_iterate_apply, zero_add]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← boolThreeTokenizer_hittingTime_eq_sum ω i]
  rw [hsum]
  field_simp

/-- **Concrete Non-Degenerate Joint Witness**: on `(ℕ → Bool, uniformBoolMeasure)` with
`S k ω = ω k` and `boolThreeTokenizer : SequentialTokenizer Bool (Fin 3)`, all standing hypotheses
of Theorem 1, Theorem 2, Token-by-Token compression, and Arithmetic Coding hold unconditionally,
with $H(\mathbf{S}) = 1$, $H(\mathbf{X}) = 3/2$, $\mathbb{E}[B] = 3/2$, and exact compression
ratio $1$ bit/character under the true stationary token predictor `boolThreeTokenPMF`. -/
theorem boolThreeJointWitness :
    let S : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    let q : CausalSource (Fin 3) := fun _ ↦ boolThreeTokenPMF
    boolThreeTokenizer.RestrictedInjective ∧
    Ergodic (shift Bool) (pathLaw uniformBoolMeasure S) ∧
    Ergodic (shift (Fin 3)) (pathLaw uniformBoolMeasure (tokenProcess boolThreeTokenizer S)) ∧
    processEntropyRateBits uniformBoolMeasure S = 1 ∧
    processEntropyRateBits uniformBoolMeasure (tokenProcess boolThreeTokenizer S) = 3 / 2 ∧
    (∀ᵐ ω ∂uniformBoolMeasure,
      Tendsto (fun i : ℕ ↦ (boolThreeTokenizer.hittingTime ω i : ℝ) / (i : ℝ))
        atTop (𝓝 (3 / 2 : ℝ))) ∧
    processEntropyRateBits uniformBoolMeasure S =
      processEntropyRateBits uniformBoolMeasure (tokenProcess boolThreeTokenizer S) /
        (3 / 2 : ℝ) ∧
    (∀ (n : ℕ) (ω : ℕ → Bool), 1 ≤ n →
      rhoTbyT q (prefixProj (Fin 3) n (fun i ↦ tokenProcess boolThreeTokenizer S i ω))
        (boolThreeTokenizer.hittingTime ω n) = 1) := by
  dsimp only
  let S : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let q : CausalSource (Fin 3) := fun _ ↦ boolThreeTokenPMF
  have hErgS : Ergodic (shift Bool) (pathLaw uniformBoolMeasure S) := by
    rw [pathLaw_coord uniformBoolMeasure]
    exact (Measure.isExact_shift_infinitePi_const (uniformOn (Set.univ : Set Bool))).ergodic
  have hHS : processEntropyRateBits uniformBoolMeasure S = 1 :=
    processEntropyRateBits_uniformBoolShift
  have hHX :
      processEntropyRateBits uniformBoolMeasure (tokenProcess boolThreeTokenizer S) = 3 / 2 :=
    processEntropyRateBits_tokenProcess_boolThreeTokenizer
  refine ⟨boolThreeTokenizer_restrictedInjective, hErgS,
    ergodic_tokenProcess_boolThreeTokenizer, hHS, hHX,
    ae_tendsto_hittingTime_boolThreeTokenizer, ?_, ?_⟩
  · rw [hHS, hHX]
    norm_num
  · intro n ω hn
    have hhit_pos : 0 < boolThreeTokenizer.hittingTime ω n :=
      lt_of_lt_of_le (by omega) (boolThreeTokenizer.i_le_hittingTime ω n)
    rw [rhoTbyT_def]
    have hterm : ∀ i : Fin n,
        (shannonCodeLength 2 (q (seqPrefix
          (prefixProj (Fin 3) n (fun j ↦ tokenProcess boolThreeTokenizer S j ω)) i))
          (prefixProj (Fin 3) n (fun j ↦ tokenProcess boolThreeTokenizer S j ω) i) : ℝ) =
          ((tokenWord (tokenProcess boolThreeTokenizer S i.1 ω)).length : ℝ) := by
      intro i
      dsimp only [q]
      rw [prefixProj_apply]
      generalize ht : tokenProcess boolThreeTokenizer S i.1 ω = t
      fin_cases t
      · dsimp only
        change (shannonCodeLength 2 boolThreeTokenPMF 0 : ℝ) = ((tokenWord 0).length : ℝ)
        rw [shannonCodeLength_two_eq_ceil_neg_logb (boolThreeTokenPMF_ne_zero 0),
          toReal_boolThreeTokenPMF_zero]
        have h1 : -Real.logb 2 (1 / 2 : ℝ) = 1 := by
          rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two, neg_neg]
        rw [h1, Nat.ceil_one]
        simp [tokenWord]
      · dsimp only
        change (shannonCodeLength 2 boolThreeTokenPMF 1 : ℝ) = ((tokenWord 1).length : ℝ)
        rw [shannonCodeLength_two_eq_ceil_neg_logb (boolThreeTokenPMF_ne_zero 1),
          toReal_boolThreeTokenPMF_one]
        have h2 : -Real.logb 2 (1 / 4 : ℝ) = 2 := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            Real.logb_rpow zero_lt_two (by norm_num), neg_neg]
        rw [h2]
        simp [tokenWord]
      · dsimp only
        change (shannonCodeLength 2 boolThreeTokenPMF 2 : ℝ) = ((tokenWord 2).length : ℝ)
        rw [shannonCodeLength_two_eq_ceil_neg_logb (boolThreeTokenPMF_ne_zero 2),
          toReal_boolThreeTokenPMF_two]
        have h2 : -Real.logb 2 (1 / 4 : ℝ) = 2 := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            Real.logb_rpow zero_lt_two (by norm_num), neg_neg]
        rw [h2]
        simp [tokenWord]
    have hsum_eq :
        (∑ i : Fin n, (shannonCodeLength 2 (q (seqPrefix
          (prefixProj (Fin 3) n (fun j ↦ tokenProcess boolThreeTokenizer S j ω)) i))
          (prefixProj (Fin 3) n (fun j ↦ tokenProcess boolThreeTokenizer S j ω) i) : ℝ)) =
          (boolThreeTokenizer.hittingTime ω n : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        Fin.sum_univ_eq_sum_range (fun r ↦
          ((tokenWord (tokenProcess boolThreeTokenizer S r ω)).length : ℝ)) n,
        ← Nat.cast_sum, ← boolThreeTokenizer_hittingTime_eq_sum ω n]
    rw [hsum_eq]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))

end JointWitness

end Papers.arxiv_2306_04050

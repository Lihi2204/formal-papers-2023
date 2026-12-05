module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Ryabko, "Reduction of the secret key length in the perfect cipher by data compression and
randomisation", arXiv:2307.09735 (v1), https://arxiv.org/abs/2307.09735v1. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord
public import PaperLib.InformationTheory.Coding.DirectAccess.TrimmedCode
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2307_09735.Cipher
public import Papers.arxiv_2307_09735.TrimmedCode

import Mathlib.Tactic.FinCases
import Papers.arxiv_2307_09735.EntropyBounds

/-!
# Theorem 1: Perfect Secrecy of the Compression-and-Randomisation ($C\&R$) Cipher

Formalization of Theorem 1 and its proof (Section 3, lines 166–198), together with
the trimmed-code and block-message specializations (Section 2.2, lines 142–150) and concrete
non-vacuity benchmark, of Boris Ryabko, *"Reduction of the secret key length in the perfect cipher
by data compression and randomisation"*, `arXiv:2307.09735v1`.

Building directly on the canonical discrete-channel carriers `InformationTheory.DiscreteChannel`,
`InformationTheory.channelJointPMF`, and `InformationTheory.channelOutputPMF`
(`PaperLib.InformationTheory.ChannelCapacity.Defs`) together with `PMF.uniformFintype`,
`PMF.pi`, and `PMF.fiberCond` (`PaperLib.InformationTheory.Entropy.Shannon`), we follow the
paper's proof line-by-line:
1. **Shannon's perfect-secrecy criterion (`channelPosteriorPMF`, `shannon_posterior_of_forward`,
   `shannon_perfect_secrecy_iff`)**: For any discrete encryption channel `W : DiscreteChannel M E`
   and prior `p : PMF M`, posterior secrecy $P(m \mid e) = P(m)$ is equivalent to forward
   uniformity $P(e \mid m) = P(e)$ (for $P(m) \ne 0$ and $P(e) \ne 0$).
2. **Conditional uniformity (`ciphertextCondPMF_apply`, `ciphertextCondPMF_eq_prod_bernoulli`)**:
   Under independent fair $\mathrm{Bernoulli}(1/2)$ secret-key and random bits,
   $P(e \mid m) = \prod_{i=1}^s P\{k_i = x_i \oplus e_i\} \prod_{j=s+1}^l P\{r_j = e_j\} = 2^{-l}$.
3. **Marginal uniformity (`ciphertextPMF_eq_sum`, `ciphertextPMF_eq_sum_prod_bernoulli`,
   `ciphertextPMF_apply`)**: $P(e) = \sum_{m \in M} P(m) P(e \mid m) = 2^{-l}$.
4. **Theorem 1 (`posteriorMessagePMF_apply`, `posteriorMessagePMF_eq_self`,
   `compressionRandomisation_perfect_secrecy_and_decryption`,
   `compressionRandomisation_maxCodeLength_perfect_secrecy`,
   `trimmedCodeFintype_compressionRandomisation_perfect_secrecy`,
   `trimmedCodeFintype_block_compressionRandomisation_perfect_secrecy`)**:
   $P(e \mid m) = P(e) = 2^{-l}$ and $P(m \mid e) = P(m)$ for all $m \in M$ and $e \in \{0,1\}^l$.

## Main declarations

- `Papers.arxiv_2307_09735.channelPosteriorPMF`
- `Papers.arxiv_2307_09735.shannon_posterior_of_forward`
- `Papers.arxiv_2307_09735.shannon_perfect_secrecy_iff`
- `Papers.arxiv_2307_09735.ciphertextCondPMF`
- `Papers.arxiv_2307_09735.ciphertextCondPMF_eq_prod_bernoulli`
- `Papers.arxiv_2307_09735.ciphertextCondPMF_apply`
- `Papers.arxiv_2307_09735.jointPMF`
- `Papers.arxiv_2307_09735.ciphertextPMF`
- `Papers.arxiv_2307_09735.ciphertextPMF_eq_sum`
- `Papers.arxiv_2307_09735.ciphertextPMF_apply`
- `Papers.arxiv_2307_09735.ciphertextCondPMF_eq_ciphertextPMF`
- `Papers.arxiv_2307_09735.posteriorMessagePMF`
- `Papers.arxiv_2307_09735.posteriorMessagePMF_apply`
- `Papers.arxiv_2307_09735.posteriorMessagePMF_eq_self`
- `Papers.arxiv_2307_09735.compressionRandomisation_perfect_secrecy_and_decryption`
- `Papers.arxiv_2307_09735.compressionRandomisation_maxCodeLength_perfect_secrecy`
- `Papers.arxiv_2307_09735.trimmedCodeFintype_compressionRandomisation_perfect_secrecy`
- `Papers.arxiv_2307_09735.trimmedCodeFintype_block_compressionRandomisation_perfect_secrecy`
- `Papers.arxiv_2307_09735.exists_fin_three_compressionCipher_benchmark`

## Source correspondence

In `main.tex` (`arXiv:2307.09735v1`, Section 3 & Section 2.2):
- `\label{t1}` (Section 3, Theorem 1 and proof lines 166–198): `channelPosteriorPMF`,
  `channelPosteriorPMF_def`, `channelPosteriorPMF_apply`, `shannon_posterior_of_forward`,
  `shannon_perfect_secrecy_iff`, `uniformFintype_bool_apply`, `uniformFintype_fin_bool_apply`,
  `uniformFintype_pi_bool`, `ciphertextCondPMF`, `ciphertextCondPMF_def`,
  `ciphertextCondPMF_apply`, `ciphertextCondPMF_eq_uniformFintype`,
  `ciphertextCondPMF_eq_prod_bernoulli`, `jointPMF`, `jointPMF_def`, `jointPMF_apply_eq_mul`,
  `jointPMF_apply`, `ciphertextPMF`, `ciphertextPMF_def`, `ciphertextPMF_eq_bind`,
  `ciphertextPMF_eq_sum`, `ciphertextPMF_eq_sum_prod_bernoulli`, `ciphertextPMF_apply`,
  `ciphertextPMF_eq_uniformFintype`, `ciphertextPMF_ne_zero`, `jointPMF_map_snd_ne_zero`,
  `ciphertextCondPMF_eq_ciphertextPMF`, `jointPMF_eq_mul_marginals`, `posteriorMessagePMF`,
  `posteriorMessagePMF_def`, `posteriorMessagePMF_eq_div`, `posteriorMessagePMF_apply`,
  `posteriorMessagePMF_eq_self`, `compressionRandomisation_perfect_secrecy_and_decryption`,
  `compressionRandomisation_maxCodeLength_perfect_secrecy`,
  `trimmedCodeFintype_compressionRandomisation_perfect_secrecy`,
  `trimmedCodeFintype_block_compressionRandomisation_perfect_secrecy`,
  `exists_fin_three_compressionCipher_benchmark`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_09735

open InformationTheory
open scoped BigOperators ENNReal

/-! ### 1. Shannon's Perfect-Secrecy Criterion $P(m \mid e) = P(m) \iff P(e \mid m) = P(e)$ -/

section ShannonCriterion

variable {M E : Type*}

/-- Posterior message distribution $P(\cdot \mid e)$ given a ciphertext `e` with positive marginal
probability `he : channelOutputPMF p W e ≠ 0`, defined via `PMF.fiberCond` on the canonical
`InformationTheory.channelJointPMF`. -/
def channelPosteriorPMF (p : PMF M) (W : DiscreteChannel M E) (e : E)
    (he : channelOutputPMF p W e ≠ 0) : PMF M :=
  ((channelJointPMF p W).fiberCond Prod.snd e
    (by rwa [map_snd_channelJointPMF])).map Prod.fst

/-- Definitional unfolding of `channelPosteriorPMF`. -/
lemma channelPosteriorPMF_def (p : PMF M) (W : DiscreteChannel M E) (e : E)
    (he : channelOutputPMF p W e ≠ 0) :
    channelPosteriorPMF p W e he =
      ((channelJointPMF p W).fiberCond Prod.snd e
        (by rwa [map_snd_channelJointPMF])).map Prod.fst := by
  rw [channelPosteriorPMF]

/-- Bayes' rule for an arbitrary discrete encryption channel:
$P(m \mid e) = P(m) P(e \mid m) P(e)^{-1}$. -/
theorem channelPosteriorPMF_apply (p : PMF M) (W : DiscreteChannel M E) (e : E)
    (he : channelOutputPMF p W e ≠ 0) (m : M) :
    channelPosteriorPMF p W e he m =
      p m * W m e * (channelOutputPMF p W e)⁻¹ := by
  classical
  rw [channelPosteriorPMF_def, PMF.map_apply,
    tsum_eq_single (m, e) (fun x hx ↦ by
      by_cases hm : m = x.1
      · have hne : x.2 ≠ e := fun hne ↦ hx (Prod.ext hm.symm hne)
        rw [ite_eq_left hm, PMF.fiberCond_apply,
          Set.indicator_of_notMem (by simp [Set.mem_preimage, hne]), zero_mul]
      · exact ite_eq_right hm)]
  rw [ite_eq_left rfl, PMF.fiberCond_apply, Set.indicator_of_mem (by simp),
    channelJointPMF_apply, map_snd_channelJointPMF]

/-- Forward implication of Shannon's perfect-secrecy criterion: if $P(e \mid m) = P(e)$ (with
$P(e) \ne 0$), then $P(m \mid e) = P(m)$ for every message `m : M`. -/
theorem shannon_posterior_of_forward (p : PMF M) (W : DiscreteChannel M E) {e : E}
    (he : channelOutputPMF p W e ≠ 0) {m : M}
    (hfwd : W m e = channelOutputPMF p W e) :
    channelPosteriorPMF p W e he m = p m := by
  rw [channelPosteriorPMF_apply, hfwd, mul_assoc,
    ENNReal.mul_inv_cancel he ((channelOutputPMF p W).apply_ne_top e), mul_one]

/-- **Shannon's perfect-secrecy equivalence** (Theorem 1 proof, lines 181–185): for any message
`m` with $P(m) \ne 0$ and any ciphertext `e` with $P(e) \ne 0$, posterior perfect secrecy
$P(m \mid e) = P(m)$ holds if and only if $P(e \mid m) = P(e)$. -/
theorem shannon_perfect_secrecy_iff (p : PMF M) (W : DiscreteChannel M E) {e : E}
    (he : channelOutputPMF p W e ≠ 0) {m : M} (hm : p m ≠ 0) :
    channelPosteriorPMF p W e he m = p m ↔ W m e = channelOutputPMF p W e := by
  refine ⟨fun hpost ↦ ?_, shannon_posterior_of_forward p W he⟩
  have htop_e : channelOutputPMF p W e ≠ ∞ := (channelOutputPMF p W).apply_ne_top e
  have htop_m : p m ≠ ∞ := p.apply_ne_top m
  rw [channelPosteriorPMF_apply] at hpost
  have hmul : p m * W m e = p m * channelOutputPMF p W e := by
    have := congrArg (· * channelOutputPMF p W e) hpost
    rw [mul_assoc, ENNReal.inv_mul_cancel he htop_e, mul_one] at this
    exact this
  exact (ENNReal.mul_right_inj hm htop_m).mp hmul

end ShannonCriterion

/-! ### 2. Probabilistic Model and Proof of Theorem 1 -/

section Theorem1

variable {M : Type*}

/-- Under the fair $\mathrm{Bernoulli}(1/2)$ distribution `PMF.uniformFintype Bool`, each bit
$b \in \{0, 1\}$ has probability $2^{-1}$. -/
lemma uniformFintype_bool_apply (b : Bool) :
    PMF.uniformFintype Bool b = (2 : ℝ≥0∞)⁻¹ := by
  simp [PMF.uniformFintype_apply]

/-- Under the uniform distribution on $l$-bit binary words `Fin l → Bool`, every word $w$ has
probability $2^{-l}$. -/
lemma uniformFintype_fin_bool_apply (l : ℕ) (w : Fin l → Bool) :
    PMF.uniformFintype (Fin l → Bool) w = ((2 : ℝ≥0∞) ^ l)⁻¹ := by
  rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The i.i.d. product of $l$ fair $\mathrm{Bernoulli}(1/2)$ bits `PMF.uniformFintype Bool`
coincides with the uniform distribution `PMF.uniformFintype (Fin l → Bool)` on $l$-bit words. -/
theorem uniformFintype_pi_bool (l : ℕ) :
    PMF.pi (fun _ : Fin l ↦ PMF.uniformFintype Bool) = PMF.uniformFintype (Fin l → Bool) := by
  ext w
  rw [PMF.pi_apply, uniformFintype_fin_bool_apply]
  simp [ENNReal.inv_pow]

/-- Auxiliary complementary bit vector collecting the unused random and key bits
(`r i` for `i < (φ m).length` and `k i` for `(φ m).length ≤ i`), used to form a self-inverse
bijection with `encryptWord`. -/
private def unusedBits (φ : M → List Bool) (l : ℕ) (m : M) (k r : Fin l → Bool) :
    Fin l → Bool :=
  fun i ↦ if i.1 < (φ m).length then r i else k i

/-- Self-inverse equivalence on `(Fin l → Bool) × (Fin l → Bool)` pairing the encrypted word
`encryptWord φ l m k r` with the complementary unused bits `unusedBits φ l m k r`. -/
private def encryptPairEquiv (φ : M → List Bool) (l : ℕ) (m : M) :
    ((Fin l → Bool) × (Fin l → Bool)) ≃ ((Fin l → Bool) × (Fin l → Bool)) where
  toFun p := (encryptWord φ l m p.1 p.2, unusedBits φ l m p.1 p.2)
  invFun q :=
    (fun i ↦ if h : i.1 < (φ m).length then (φ m)[i.1] ^^ q.1 i else q.2 i,
     fun i ↦ if i.1 < (φ m).length then q.2 i else q.1 i)
  left_inv := fun ⟨k, r⟩ ↦ by
    ext i <;> by_cases hi : i.1 < (φ m).length <;> simp [encryptWord_apply, unusedBits, hi]
  right_inv := fun ⟨e, u⟩ ↦ by
    ext i <;> by_cases hi : i.1 < (φ m).length <;> simp [encryptWord_apply, unusedBits, hi]

/-- Conditional ciphertext distribution $P(e \mid m)$ as a `DiscreteChannel M (Fin l → Bool)`:
distribution of `encryptWord φ l m k r` when the secret key `k` and random vector `r` are drawn
independently and uniformly from `{0, 1}^l`. -/
def ciphertextCondPMF (φ : M → List Bool) (l : ℕ) : DiscreteChannel M (Fin l → Bool) :=
  fun m ↦
    (PMF.uniformFintype (Fin l → Bool)).bind fun k ↦
      (PMF.uniformFintype (Fin l → Bool)).map fun r ↦ encryptWord φ l m k r

/-- Definitional unfolding of `ciphertextCondPMF`. -/
lemma ciphertextCondPMF_def (φ : M → List Bool) (l : ℕ) (m : M) :
    ciphertextCondPMF φ l m =
      (PMF.uniformFintype (Fin l → Bool)).bind fun k ↦
        (PMF.uniformFintype (Fin l → Bool)).map fun r ↦ encryptWord φ l m k r := by
  rw [ciphertextCondPMF]

/-- For every message `m : M` and every $l$-bit encrypted word `e : Fin l → Bool`, the conditional
probability `ciphertextCondPMF φ l m e` equals $2^{-l}$. -/
@[simp, grind =]
theorem ciphertextCondPMF_apply (φ : M → List Bool) (l : ℕ) (m : M) (e : Fin l → Bool) :
    ciphertextCondPMF φ l m e = ((2 : ℝ≥0∞) ^ l)⁻¹ := by
  classical
  let c : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ l)⁻¹
  rw [ciphertextCondPMF_def, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ k : Fin l → Bool,
      PMF.uniformFintype (Fin l → Bool) k *
        ((PMF.uniformFintype (Fin l → Bool)).map (fun r ↦ encryptWord φ l m k r) e) =
        ∑ r : Fin l → Bool, if e = encryptWord φ l m k r then c * c else 0 := fun k ↦ by
    rw [PMF.map_apply, tsum_fintype, uniformFintype_fin_bool_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [uniformFintype_fin_bool_apply]
    split_ifs <;> [rfl; exact mul_zero c]
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type',
    ← (encryptPairEquiv φ l m).symm.sum_comp
      (fun p : (Fin l → Bool) × (Fin l → Bool) ↦
        if e = encryptWord φ l m p.1 p.2 then c * c else 0)]
  have hcomp : ∀ q : (Fin l → Bool) × (Fin l → Bool),
      encryptWord φ l m ((encryptPairEquiv φ l m).symm q).1
        ((encryptPairEquiv φ l m).symm q).2 = q.1 := fun q ↦
    congrArg Prod.fst ((encryptPairEquiv φ l m).apply_symm_apply q)
  simp_rw [hcomp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2_ne_zero : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have h2_ne_top : (2 : ℝ≥0∞) ^ l ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  dsimp [c]
  rw [← mul_assoc, ENNReal.mul_inv_cancel h2_ne_zero h2_ne_top, one_mul]

/-- The conditional ciphertext distribution $P(\cdot \mid m)$ is the uniform distribution on
$\{0, 1\}^l$ for every message $m \in M$. -/
theorem ciphertextCondPMF_eq_uniformFintype (φ : M → List Bool) (l : ℕ) (m : M) :
    ciphertextCondPMF φ l m = PMF.uniformFintype (Fin l → Bool) := by
  ext e
  rw [ciphertextCondPMF_apply, uniformFintype_fin_bool_apply]

/-- Coordinatewise Bernoulli product decomposition of the conditional ciphertext probability:
$$P(e \mid m) = \prod_{i=1}^{s} P\{k_i = x_i \oplus e_i\}
  \left(\prod_{j=s+1}^{l} P\{r_j = e_j\}\right),$$
where $s = |\phi(m)|$ and $k_i, r_j \sim \mathrm{Bernoulli}(1/2)$. -/
theorem ciphertextCondPMF_eq_prod_bernoulli (φ : M → List Bool) (l : ℕ) (m : M)
    (e : Fin l → Bool) :
    ciphertextCondPMF φ l m e =
      (∏ i : Fin l, if h : i.1 < (φ m).length then
          PMF.uniformFintype Bool ((φ m)[i.1] ^^ e i) else 1) *
        (∏ j : Fin l, if (φ m).length ≤ j.1 then
          PMF.uniformFintype Bool (e j) else 1) := by
  rw [ciphertextCondPMF_apply, ← Finset.prod_mul_distrib]
  have hfactor : ∀ i : Fin l,
      (if h : i.1 < (φ m).length then PMF.uniformFintype Bool ((φ m)[i.1] ^^ e i) else 1) *
        (if (φ m).length ≤ i.1 then PMF.uniformFintype Bool (e i) else 1) = (2 : ℝ≥0∞)⁻¹ :=
    fun i ↦ by
      by_cases hi : i.1 < (φ m).length
      · have hnot : ¬ (φ m).length ≤ i.1 := not_le.mpr hi
        simp [hi, hnot]
      · have hle : (φ m).length ≤ i.1 := not_lt.mp hi
        simp [hi, hle]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

/-- Joint message-ciphertext distribution $P(m, e)$ under prior message distribution `p : PMF M`
and the $C\&R$ encryption channel `ciphertextCondPMF φ l`, defined directly via
`InformationTheory.channelJointPMF`. -/
def jointPMF (p : PMF M) (φ : M → List Bool) (l : ℕ) : PMF (M × (Fin l → Bool)) :=
  channelJointPMF p (ciphertextCondPMF φ l)

/-- Definitional unfolding of `jointPMF`. -/
lemma jointPMF_def (p : PMF M) (φ : M → List Bool) (l : ℕ) :
    jointPMF p φ l = channelJointPMF p (ciphertextCondPMF φ l) := by
  rw [jointPMF]

/-- Pointwise factorization $P(m, e) = P(m)\, P(e \mid m)$ of the joint message-ciphertext
distribution. -/
theorem jointPMF_apply_eq_mul (p : PMF M) (φ : M → List Bool) (l : ℕ) (m : M)
    (e : Fin l → Bool) :
    jointPMF p φ l (m, e) = p m * ciphertextCondPMF φ l m e := by
  rw [jointPMF_def]
  exact channelJointPMF_apply p (ciphertextCondPMF φ l) m e

/-- Pointwise evaluation $P(m, e) = P(m) \cdot 2^{-l}$ of the joint message-ciphertext
distribution. -/
@[simp, grind =]
theorem jointPMF_apply (p : PMF M) (φ : M → List Bool) (l : ℕ) (m : M) (e : Fin l → Bool) :
    jointPMF p φ l (m, e) = p m * ((2 : ℝ≥0∞) ^ l)⁻¹ := by
  rw [jointPMF_apply_eq_mul, ciphertextCondPMF_apply]

/-- Marginal ciphertext distribution $P(e)$, defined directly via
`InformationTheory.channelOutputPMF`. -/
def ciphertextPMF (p : PMF M) (φ : M → List Bool) (l : ℕ) : PMF (Fin l → Bool) :=
  channelOutputPMF p (ciphertextCondPMF φ l)

/-- Definitional unfolding of `ciphertextPMF`. -/
lemma ciphertextPMF_def (p : PMF M) (φ : M → List Bool) (l : ℕ) :
    ciphertextPMF p φ l = channelOutputPMF p (ciphertextCondPMF φ l) := by
  rw [ciphertextPMF]

/-- Monad-bind form of `ciphertextPMF p φ l`. -/
theorem ciphertextPMF_eq_bind (p : PMF M) (φ : M → List Bool) (l : ℕ) :
    ciphertextPMF p φ l = p.bind (ciphertextCondPMF φ l) := by
  rw [ciphertextPMF_def, channelOutputPMF_def]

/-- `ciphertextPMF p φ l` equals the second marginal `(jointPMF p φ l).map Prod.snd`. -/
theorem map_snd_jointPMF (p : PMF M) (φ : M → List Bool) (l : ℕ) :
    (jointPMF p φ l).map Prod.snd = ciphertextPMF p φ l := by
  rw [jointPMF_def, ciphertextPMF_def]
  exact map_snd_channelJointPMF p (ciphertextCondPMF φ l)

/-- Finite-source sum expansion $P(e) = \sum_{m \in M} P(m)\, P(e \mid m)$ of the marginal
ciphertext probability. -/
theorem ciphertextPMF_eq_sum [Fintype M] (p : PMF M) (φ : M → List Bool) (l : ℕ)
    (e : Fin l → Bool) :
    ciphertextPMF p φ l e = ∑ m : M, p m * ciphertextCondPMF φ l m e := by
  rw [ciphertextPMF_def]
  exact channelOutputPMF_apply_fintype p (ciphertextCondPMF φ l) e

/-- Expansion of the marginal ciphertext probability as the prior-weighted sum of coordinatewise
Bernoulli products:
$$P(e) = \sum_{m \in M} P(m) \left(\prod_{i=1}^{|\phi(m)|} P\{k_i = x_i \oplus e_i\}
  \prod_{j=|\phi(m)|+1}^{l} P\{r_j = e_j\}\right).$$ -/
theorem ciphertextPMF_eq_sum_prod_bernoulli [Fintype M] (p : PMF M) (φ : M → List Bool) (l : ℕ)
    (e : Fin l → Bool) :
    ciphertextPMF p φ l e =
      ∑ m : M, p m *
        ((∏ i : Fin l, if h : i.1 < (φ m).length then
            PMF.uniformFintype Bool ((φ m)[i.1] ^^ e i) else 1) *
          (∏ j : Fin l, if (φ m).length ≤ j.1 then
            PMF.uniformFintype Bool (e j) else 1)) := by
  rw [ciphertextPMF_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ciphertextCondPMF_eq_prod_bernoulli]

/-- Every $l$-bit ciphertext word $e \in \{0, 1\}^l$ has marginal probability
$P(e) = \sum_{m \in M} P(m) 2^{-l} = 2^{-l}$. -/
@[simp, grind =]
theorem ciphertextPMF_apply (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool) :
    ciphertextPMF p φ l e = ((2 : ℝ≥0∞) ^ l)⁻¹ := by
  rw [ciphertextPMF_eq_bind, PMF.bind_apply]
  simp_rw [ciphertextCondPMF_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- The marginal ciphertext distribution `ciphertextPMF p φ l` is the uniform distribution on
$\{0, 1\}^l$. -/
theorem ciphertextPMF_eq_uniformFintype (p : PMF M) (φ : M → List Bool) (l : ℕ) :
    ciphertextPMF p φ l = PMF.uniformFintype (Fin l → Bool) := by
  ext e
  rw [ciphertextPMF_apply, uniformFintype_fin_bool_apply]

/-- Every $l$-bit ciphertext word $e \in \{0, 1\}^l$ has strictly positive marginal probability
$P(e) = 2^{-l} \ne 0$. -/
theorem ciphertextPMF_ne_zero (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool) :
    ciphertextPMF p φ l e ≠ 0 := by
  rw [ciphertextPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))

/-- Every $l$-bit ciphertext word $e \in \{0, 1\}^l$ has strictly positive second-marginal mass
under `jointPMF p φ l`. -/
lemma jointPMF_map_snd_ne_zero (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool) :
    (jointPMF p φ l).map Prod.snd e ≠ 0 := by
  rw [map_snd_jointPMF]
  exact ciphertextPMF_ne_zero p φ l e

/-- Shannon's forward secrecy criterion $P(e \mid m) = P(e)$: for all $m \in M$ and
$e \in \{0, 1\}^l$, the conditional probability $P(e \mid m)$ equals the marginal probability
$P(e)$. -/
theorem ciphertextCondPMF_eq_ciphertextPMF (p : PMF M) (φ : M → List Bool) (l : ℕ) (m : M)
    (e : Fin l → Bool) :
    ciphertextCondPMF φ l m e = ciphertextPMF p φ l e := by
  rw [ciphertextCondPMF_apply, ciphertextPMF_apply]

/-- Stochastic independence of the message and ciphertext under the $C\&R$ cipher:
$P(m, e) = P(m)\, P(e)$ for all $m \in M$ and $e \in \{0, 1\}^l$. -/
theorem jointPMF_eq_mul_marginals (p : PMF M) (φ : M → List Bool) (l : ℕ) (m : M)
    (e : Fin l → Bool) :
    jointPMF p φ l (m, e) = p m * ciphertextPMF p φ l e := by
  rw [jointPMF_apply, ciphertextPMF_apply]

/-- Posterior message distribution $P(m \mid e)$: the conditional distribution of the message
$m \in M$ given an observed encrypted word $e \in \{0, 1\}^l$, defined via `channelPosteriorPMF`
on the $C\&R$ encryption channel. -/
def posteriorMessagePMF (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool) : PMF M :=
  channelPosteriorPMF p (ciphertextCondPMF φ l) e (by
    rw [← ciphertextPMF_def]
    exact ciphertextPMF_ne_zero p φ l e)

/-- Definitional unfolding of `posteriorMessagePMF`. -/
lemma posteriorMessagePMF_def (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool) :
    posteriorMessagePMF p φ l e =
      ((jointPMF p φ l).fiberCond Prod.snd e
        (jointPMF_map_snd_ne_zero p φ l e)).map Prod.fst := by
  rw [posteriorMessagePMF, channelPosteriorPMF_def]
  rfl

/-- Bayes' rule for `posteriorMessagePMF`: $P(m \mid e) = P(m, e) \cdot P(e)^{-1}$ for all
$m \in M$ and $e \in \{0, 1\}^l$. -/
theorem posteriorMessagePMF_eq_div (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool)
    (m : M) :
    posteriorMessagePMF p φ l e m = jointPMF p φ l (m, e) * (ciphertextPMF p φ l e)⁻¹ := by
  rw [posteriorMessagePMF, channelPosteriorPMF_apply, jointPMF_apply_eq_mul, ciphertextPMF_def]

/-- **Theorem 1: Perfect secrecy of the $C\&R$ cipher (pointwise form)**:
$P(m \mid e) = P(m)$ for all $m \in M$ and all encrypted words $e \in \{0, 1\}^l$, proved via
Shannon's criterion from `ciphertextCondPMF_eq_ciphertextPMF`. -/
@[simp, grind =]
theorem posteriorMessagePMF_apply (p : PMF M) (φ : M → List Bool) (l : ℕ) (e : Fin l → Bool)
    (m : M) :
    posteriorMessagePMF p φ l e m = p m := by
  rw [posteriorMessagePMF]
  refine shannon_posterior_of_forward p (ciphertextCondPMF φ l) _ ?_
  rw [← ciphertextPMF_def]
  exact ciphertextCondPMF_eq_ciphertextPMF p φ l m e

/-- **Theorem 1: Perfect secrecy of the $C\&R$ cipher (`PMF` equality form)**:
for every observed ciphertext word $e \in \{0, 1\}^l$, the posterior message distribution
`posteriorMessagePMF p φ l e` equals the prior distribution `p`. -/
theorem posteriorMessagePMF_eq_self (p : PMF M) (φ : M → List Bool) (l : ℕ)
    (e : Fin l → Bool) :
    posteriorMessagePMF p φ l e = p := by
  ext m
  exact posteriorMessagePMF_apply p φ l e m

/-- Combined perfect secrecy and decryption correctness of the $C\&R$ cipher for any message space
$M$, any prior distribution $p : \mathrm{PMF}\,M$, any injective prefix-free compressor
$\phi : M \to \mathrm{List}\,\mathrm{Bool}$, and any block length $l$ satisfying
$|\phi(m)| \le l$ for all $m \in M$:
1. Bob's prefix-stopping decoder `decryptWord` deterministically recovers every message $m \in M$
   for all keys $k$ and random bit vectors $r$;
2. Shannon's forward criterion $P(e \mid m) = P(e) = 2^{-l}$ holds for all $m \in M$ and
   $e \in \{0, 1\}^l$;
3. Posterior perfect secrecy $P(m \mid e) = P(m)$ holds for all $m \in M$ and
   $e \in \{0, 1\}^l$. -/
theorem compressionRandomisation_perfect_secrecy_and_decryption (p : PMF M)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) {l : ℕ} (hlen : ∀ m : M, (φ m).length ≤ l) :
    (∀ (m : M) (k r : Fin l → Bool), decryptWord φ (encryptWord φ l m k r) k = some m) ∧
      (∀ (m : M) (e : Fin l → Bool),
        ciphertextCondPMF φ l m e = ciphertextPMF p φ l e ∧
          ciphertextPMF p φ l e = ((2 : ℝ≥0∞) ^ l)⁻¹) ∧
      (∀ (m : M) (e : Fin l → Bool), posteriorMessagePMF p φ l e m = p m) :=
  ⟨fun m k r ↦ decryptWord_encryptWord hφ (hlen m) k r,
   fun m e ↦ ⟨ciphertextCondPMF_eq_ciphertextPMF p φ l m e, ciphertextPMF_apply p φ l e⟩,
   fun m e ↦ posteriorMessagePMF_apply p φ l e m⟩

/-- Canonical specialization of the $C\&R$ cipher to $l = \max_{u \in M} |\phi(u)|$
(`maxCodeLength φ`) on a finite message space `M`: for any prior `p : PMF M` and any injective
prefix-free compressor `φ : M → List Bool`, prefix-stopping decryption recovers every message
deterministically, Shannon's forward criterion $P(e \mid m) = P(e) = 2^{-l}$ holds, and posterior
perfect secrecy $P(m \mid e) = P(m)$ holds for all $m \in M$ and
$e \in \{0, 1\}^{\mathrm{maxCodeLength}(\phi)}$. -/
theorem compressionRandomisation_maxCodeLength_perfect_secrecy [Fintype M] (p : PMF M)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    (∀ (m : M) (k r : Fin (maxCodeLength φ) → Bool),
      decryptWord φ (encryptWord φ (maxCodeLength φ) m k r) k = some m) ∧
      (∀ (m : M) (e : Fin (maxCodeLength φ) → Bool),
        ciphertextCondPMF φ (maxCodeLength φ) m e = ciphertextPMF p φ (maxCodeLength φ) e ∧
          ciphertextPMF p φ (maxCodeLength φ) e = ((2 : ℝ≥0∞) ^ maxCodeLength φ)⁻¹) ∧
      (∀ (m : M) (e : Fin (maxCodeLength φ) → Bool),
        posteriorMessagePMF p φ (maxCodeLength φ) e m = p m) :=
  compressionRandomisation_perfect_secrecy_and_decryption p hφ (length_le_maxCodeLength φ)

/-- Combining the trimmed code transformation $\phi^{\mathrm{tr}}$ (`trimmedCodeFintype φ`) with
the $C\&R$ cipher at $l = \mathrm{maxCodeLength}(\phi^{\mathrm{tr}})$ yields a perfect cipher with
deterministic prefix-stopping decryption, exact maximum encrypted word length
$l = \lceil \log_2 |M| \rceil + 1$, and expected secret key length consumed bounded between
$H_2(p)$ and $L(p, |\phi|) + 1$. -/
theorem trimmedCodeFintype_compressionRandomisation_perfect_secrecy [Fintype M] (p : PMF M)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    let φtr := trimmedCodeFintype φ
    let l := maxCodeLength φtr
    IsPrefixFreeCode φtr ∧
      l = Nat.clog 2 (Fintype.card M) + 1 ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (secretKeyBitsUsed φtr) ∧
      expectedCodeLength p (secretKeyBitsUsed φtr) ≤
        expectedCodeLength p (secretKeyBitsUsed φ) + 1 ∧
      (∀ (m : M) (k r : Fin l → Bool), decryptWord φtr (encryptWord φtr l m k r) k = some m) ∧
      (∀ (m : M) (e : Fin l → Bool), posteriorMessagePMF p φtr l e m = p m) := by
  have : Nonempty M := ⟨p.support_nonempty.choose⟩
  have hφtr : IsPrefixFreeCode (trimmedCodeFintype φ) := isPrefixFreeCode_trimmedCodeFintype hφ
  have hfun : trimmedCodeFintype φ = trimmedCode (Fintype.equivFin M) φ := by
    funext m; exact trimmedCodeFintype_def φ m
  have hexp_le : expectedCodeLength p (secretKeyBitsUsed (trimmedCodeFintype φ)) ≤
      expectedCodeLength p (secretKeyBitsUsed φ) + 1 := by
    rw [expected_secretKeyBitsUsed_eq_expectedCodeLength,
      expected_secretKeyBitsUsed_eq_expectedCodeLength, hfun]
    exact expectedCodeLength_trimmedCode_le (Fintype.equivFin M) p φ
  refine ⟨hφtr, maxCodeLength_trimmedCodeFintype_eq hφ,
    pmfEntropyBase_le_expected_secretKeyBitsUsed p hφtr, hexp_le,
    fun m k r ↦ decryptWord_encryptWord_maxCodeLength hφtr m k r,
    fun m e ↦ posteriorMessagePMF_apply p (trimmedCodeFintype φ) _ e m⟩

/-- Block-message specialization (Section 2.2, lines 142–150 & Section 3): for block messages
$M = A^n$ over a nonempty finite alphabet `A`, using the trimmed compressor $\phi^{\mathrm{tr}}$
yields exact maximum codeword length $l = \lceil n \log_2 |A| \rceil + 1$ (known in advance
without evaluating $\max_{u \in A^n} |\phi(u)|$), deterministic prefix-stopping decryption, and
exact perfect secrecy $P(m \mid e) = P(m)$. -/
theorem trimmedCodeFintype_block_compressionRandomisation_perfect_secrecy {A : Type*} [Fintype A]
    [Nonempty A] (n : ℕ) (p : PMF (Fin n → A)) {φ : (Fin n → A) → List Bool}
    (hφ : IsPrefixFreeCode φ) :
    let φtr := trimmedCodeFintype φ
    let l := ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ + 1
    IsPrefixFreeCode φtr ∧
      maxCodeLength φtr = l ∧
      (∀ (m : Fin n → A) (k r : Fin l → Bool),
        decryptWord φtr (encryptWord φtr l m k r) k = some m) ∧
      (∀ (m : Fin n → A) (e : Fin l → Bool), posteriorMessagePMF p φtr l e m = p m) := by
  have hφtr : IsPrefixFreeCode (trimmedCodeFintype φ) := isPrefixFreeCode_trimmedCodeFintype hφ
  have hmax : maxCodeLength (trimmedCodeFintype φ) =
      ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ + 1 :=
    maxCodeLength_trimmedCodeFintype_block_eq_ceil_mul_log n hφ
  have hlen : ∀ m : Fin n → A,
      (trimmedCodeFintype φ m).length ≤
        ⌈(n : ℝ) * (Real.log (Fintype.card A) / Real.log 2)⌉₊ + 1 := fun m ↦
    hmax ▸ length_le_maxCodeLength (trimmedCodeFintype φ) m
  exact ⟨hφtr, hmax,
    fun m k r ↦ decryptWord_encryptWord hφtr (hlen m) k r,
    fun m e ↦ posteriorMessagePMF_apply p (trimmedCodeFintype φ) _ e m⟩

end Theorem1

/-! ### 3. Concrete Non-Vacuity Benchmark: Variable-Length Key Reduction with Perfect Secrecy -/

section Benchmark

/-- Concrete 3-message benchmark (`Fin 3`) with dyadic prior $p = (1/2, 1/4, 1/4)$, variable-length
prefix-free compressor $\phi(0) = [0], \phi(1) = [1, 0], \phi(2) = [1, 1]$, and padding length
$l = 2$, simultaneously witnessing:
1. `IsPrefixFreeCode φ` and `∀ m, (φ m).length ≤ 2`;
2. Strict secret-key reduction below the block length $l = 2$, attaining the Shannon entropy lower
   bound $H_2(p) = L(p, |\phi|) = 3/2 < 2$;
3. Exact prefix-stopping decryption `decryptWord φ (encryptWord φ 2 m k r) k = some m`;
4. Exact perfect secrecy `posteriorMessagePMF p φ 2 e m = p m` for all $m \in \mathrm{Fin}\,3$ and
   $e \in \{0, 1\}^2$. -/
theorem exists_fin_three_compressionCipher_benchmark :
    ∃ (p : PMF (Fin 3)) (φ : Fin 3 → List Bool),
      IsPrefixFreeCode φ ∧
        (∀ m : Fin 3, (φ m).length ≤ 2) ∧
        expectedCodeLength p (secretKeyBitsUsed φ) = pmfEntropyBase 2 p ∧
        expectedCodeLength p (secretKeyBitsUsed φ) = 3 / 2 ∧
        expectedCodeLength p (secretKeyBitsUsed φ) < (2 : ℝ) ∧
        (∀ (m : Fin 3) (k r : Fin 2 → Bool), decryptWord φ (encryptWord φ 2 m k r) k = some m) ∧
        (∀ (m : Fin 3) (e : Fin 2 → Bool), posteriorMessagePMF p φ 2 e m = p m) := by
  let w : Fin 3 → ℝ≥0∞ := ![2⁻¹, 4⁻¹, 4⁻¹]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w]
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
    rw [add_assoc, ← h22, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
      ENNReal.inv_two_add_inv_two]
  let p : PMF (Fin 3) := PMF.ofFintype w hw_sum
  let φ : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  have hφ : IsPrefixFreeCode φ := isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp [φ] at ht ⊢
  have hlen : ∀ m : Fin 3, (φ m).length ≤ 2 := fun m ↦ by fin_cases m <;> decide
  have hp0 : (p 0).toReal = 1 / 2 := by simp [p, w]
  have hp1 : (p 1).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  have hp2 : (p 2).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  have hent : pmfEntropyBase 2 p = 3 / 2 := by
    rw [pmfEntropyBase_def, Fin.sum_univ_three, hp0, hp1, hp2]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h2ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Real.negMulLog_def, hlog2, hlog4, Nat.cast_ofNat]; field_simp [h2ne]; ring
  have hexp : expectedCodeLength p (secretKeyBitsUsed φ) = 3 / 2 := by
    rw [expectedCodeLength_def, Fin.sum_univ_three, hp0, hp1, hp2]
    simp [secretKeyBitsUsed_apply, φ]
    norm_num
  refine ⟨p, φ, hφ, hlen, hexp.trans hent.symm, hexp, by linarith,
    fun m k r ↦ decryptWord_encryptWord hφ (hlen m) k r,
    fun m e ↦ posteriorMessagePMF_apply p φ 2 e m⟩

end Benchmark

end Papers.arxiv_2307_09735

end

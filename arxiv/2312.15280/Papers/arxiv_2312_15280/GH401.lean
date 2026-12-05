module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholamzadeh, Behrooz Khadem, "A
   Hybrid Image Encryption Scheme based on Chaos and a DPA-Resistant Sbox", arXiv:2312.15280,
   https://arxiv.org/abs/2312.15280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import Papers.arxiv_2312_15280.IEAHF

import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The GH401 Hybrid Image Encryption Scheme

This module formalizes the proposed GH401 hybrid image encryption scheme from Section 5 and the
Appendix of `arXiv:2312.15280` (`paper.md:210-351, 444-465`), together with its invertibility,
resolution of IEAHF's uniform-image structural traps, key-masking pixel uniformity, secure-channel
bandwidth savings, and key-space lower bounds (Table 8).

Because the paper cites the DPA-resistant JAYAR substitution box from Khadem & Rajavzade [29]
without printing its 256-entry lookup table inline, the substitution layer is formalized
parametrically over any bijective S-box `sbox : Equiv.Perm (ZMod 256)` and wired directly to
upstream `Cslib.Crypto.SPN.spnSubstituteEquiv` and `Cslib.Crypto.SPN.spnKeyMixEquiv`.

## Main definitions

* `Papers.arxiv_2312_15280.gh401PermShift`: §5-2-1 permutation plus round-index shift
  $R_i = P(s_i) + \mathrm{round}$ (`paper.md:294`).
* `Papers.arxiv_2312_15280.gh401BlockEquiv`, `gh401BlockDiffuse`: §5-2-2 affine-shifted
  Fibonacci $Q^{10}$ diffusion $B \mapsto (B + J) Q^{10} + J$ (`paper.md:241-248, 297-317`).
* `Papers.arxiv_2312_15280.pixelSubstitute`, `pixelKeyMix`: S-box substitution (§5-2-3) and
  even-stream round-key mixing (§5-2-4).
* `Papers.arxiv_2312_15280.GH401RoundKey`, `gh401Round`, `gh401Encrypt`, `gh401Cipher`: full
  GH401 multi-round cipher and canonical `Cslib.Crypto.Cipher` instantiation.
* `Papers.arxiv_2312_15280.ieahfTransmissionSize`, `gh401TransmissionSize`: secure-channel
  key-transfer sizes (§4-3, §5-2-5).
* `Papers.arxiv_2312_15280.ieahfKeySpace`, `gh401NewKeySpace`, `gh401KeySpace`: key-space sizes
  (Appendix / Table 8, `paper.md:446-465`).

## Main results

* `Papers.arxiv_2312_15280.gh401Cipher_correct`: exact decryption correctness under
  `Cslib.Crypto.Cipher.Correct`.
* `Papers.arxiv_2312_15280.gh401BlockEquiv_zero`, `gh401CoreRound_blackImage_round1`,
  `gh401CoreRound_blackImage_round1_npcr`: elimination of the black-image fixed point (100% pixel
  change in Round 1, Figure 7).
* `Papers.arxiv_2312_15280.gh401BlockEquiv_escapes_even`,
  `gh401CoreRound_midGrayImage_round1_not_mem`: elimination of the even-ideal and $\{0, 128\}$
  multi-round traps.
* `Papers.arxiv_2312_15280.gh401Round_uniform_subkey_marginal`: uniform pixel marginals (entropy
  8 bits, $\chi^2 = 0$) under uniform round subkeys.
* `Papers.arxiv_2312_15280.gh401TransmissionSize_lt_ieahf`: strict bandwidth reduction.
* `Papers.arxiv_2312_15280.ieahfKeySpace_bounds`, `gh401KeySpace_one_bounds`,
  `gh401KeySpace_gt_nist`, `ieahfKeySpace_lt_gh401KeySpace`: Table 8 key-space bounds.
* `Papers.arxiv_2312_15280.gh401_nondegenerate_witness`: concrete 4-round witness on $4 \times 4$
  images with a non-identity affine S-box and non-identity pixel permutation.
-/

public section

namespace Papers.arxiv_2312_15280

open Cslib.Probability.PMF

/-! ### Modified Chaos Permutation and Affine Fibonacci Diffusion (§5-2-1 & §5-2-2) -/

/-- Section 5-2-1 (`paper.md:290-295`): pixel permutation combined with round-index addition
$R_i = P(s_i) + \mathrm{round} \pmod{256}$. -/
def gh401PermShift {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N)) (roundIdx : ℕ) :
    Equiv.Perm (GrayImage M N) where
  toFun img p := img (σ p) + (roundIdx : ZMod 256)
  invFun img p := img (σ.symm p) - (roundIdx : ZMod 256)
  left_inv img := by ext p; simp
  right_inv img := by ext p; simp

/-- Forward evaluation of `gh401PermShift`. -/
@[simp] theorem gh401PermShift_apply {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (roundIdx : ℕ) (img : GrayImage M N) (p : Fin M × Fin N) :
    gh401PermShift σ roundIdx img p = img (σ p) + (roundIdx : ZMod 256) := by rfl

/-- Inverse evaluation of `gh401PermShift`. -/
@[simp] theorem gh401PermShift_symm_apply {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (roundIdx : ℕ) (img : GrayImage M N) (p : Fin M × Fin N) :
    (gh401PermShift σ roundIdx).symm img p = img (σ.symm p) - (roundIdx : ZMod 256) := by rfl

/-- Section 5-2-2 (`paper.md:241-248, 297-317`): affine-shifted $2 \times 2$ Fibonacci $Q^{10}$
block map $B \mapsto (B + J) Q^{10} + J \pmod{256}$, with explicit inverse
$C \mapsto (C - J) (Q^{10})^{-1} - J \pmod{256}$. -/
def gh401BlockEquiv : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod 256)) where
  toFun B := (B + constBlock 1) * fibQ10 + constBlock 1
  invFun C := (C - constBlock 1) * fibQ10Inv - constBlock 1
  left_inv B := by simp [Matrix.mul_assoc]
  right_inv C := by simp [Matrix.mul_assoc]

/-- Forward action of `gh401BlockEquiv`. -/
@[simp] theorem gh401BlockEquiv_apply (B : Matrix (Fin 2) (Fin 2) (ZMod 256)) :
    gh401BlockEquiv B = (B + constBlock 1) * fibQ10 + constBlock 1 := by rfl

/-- Inverse action of `gh401BlockEquiv`. -/
@[simp] theorem gh401BlockEquiv_symm_apply (C : Matrix (Fin 2) (Fin 2) (ZMod 256)) :
    gh401BlockEquiv.symm C = (C - constBlock 1) * fibQ10Inv - constBlock 1 := by rfl

/-- Lifts `gh401BlockEquiv` to all $2 \times 2$ sub-blocks of a `(2 * m) × (2 * n)` image. -/
def gh401BlockDiffuse (m n : ℕ) : Equiv.Perm (GrayImage (2 * m) (2 * n)) :=
  blockApply gh401BlockEquiv

/-- Core modified chaos + affine $Q^{10}$ diffusion round of GH401 (§5-2-1 and §5-2-2). -/
def gh401CoreRound {m n : ℕ} (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (roundIdx : ℕ) :
    Equiv.Perm (GrayImage (2 * m) (2 * n)) :=
  (gh401PermShift σ roundIdx).trans (gh401BlockDiffuse m n)

/-! ### Elimination of IEAHF's Black-Image and Ideal Traps (§5-2-1, §5-2-2, Fig. 7) -/

/-- Figure 7 (`paper.md:253, 299-301`): even without the round-index shift, the affine $Q^{10}$
diffusion maps the all-zero $2 \times 2$ block to
$\begin{pmatrix} 145 & 90 \\ 145 & 90 \end{pmatrix} \neq 0$. -/
theorem gh401BlockEquiv_zero (r c : Fin 2) :
    gh401BlockEquiv 0 r c = match c with
      | 0 => (145 : ZMod 256)
      | 1 => (90 : ZMod 256) := by
  rw [gh401BlockEquiv_apply, zero_add, Matrix.add_apply, constBlock_mul_fibQ10, constBlock_apply]
  fin_cases c <;> decide

/-- The affine $Q^{10}$ block map does not fix the zero block. -/
theorem gh401BlockEquiv_zero_ne_zero : gh401BlockEquiv 0 ≠ 0 := by
  intro h
  have h00 : gh401BlockEquiv 0 0 0 = 0 := congrFun (congrFun h 0) 0
  rw [gh401BlockEquiv_zero] at h00
  exact absurd h00 (by decide)

/-- General constant-image formula for `gh401CoreRound`: every even column becomes
`144 * (c + roundIdx + 1) + 1` and every odd column becomes `89 * (c + roundIdx + 1) + 1`. -/
theorem gh401CoreRound_constImage {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (roundIdx : ℕ) (c : ZMod 256)
    (i : Fin (2 * m)) (j : Fin (2 * n)) :
    gh401CoreRound σ roundIdx (constImage c) (i, j) =
      if j.val % 2 = 0 then
        144 * (c + (roundIdx : ZMod 256) + 1) + 1
      else
        89 * (c + (roundIdx : ZMod 256) + 1) + 1 := by
  have hshift : gh401PermShift σ roundIdx (constImage c) =
      constImage (c + (roundIdx : ZMod 256)) := by
    ext p
    simp
  have hadd : constBlock (c + (roundIdx : ZMod 256)) + constBlock 1 =
      constBlock (c + (roundIdx : ZMod 256) + 1) := by
    ext r col
    simp
  have hstep : gh401CoreRound σ roundIdx (constImage c) (i, j) =
      (constBlock (c + (roundIdx : ZMod 256) + 1) * fibQ10) (halfEquiv m i).2 (halfEquiv n j).2 +
        1 := by
    simp only [gh401CoreRound, Equiv.trans_apply, hshift, gh401BlockDiffuse, blockApply_apply,
      blockCoordEquiv_apply, blockView_constImage, gh401BlockEquiv_apply, hadd, Matrix.add_apply,
      constBlock_apply]
  rw [hstep, constBlock_mul_fibQ10]
  have hmod : (halfEquiv n j).2.val = j.val % 2 := halfEquiv_snd_val j
  rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
  · have hfin : (halfEquiv n j).2 = 0 := Fin.ext (by rw [hmod, h0]; rfl)
    simp [h0, hfin]
  · have hfin : (halfEquiv n j).2 = 1 := Fin.ext (by rw [hmod, h1]; rfl)
    simp [h1, hfin]

/-- In Round 1 (`roundIdx = 1`), `gh401CoreRound` maps the all-black image to even columns `33` and
odd columns `179`. -/
theorem gh401CoreRound_blackImage_round1 {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (i : Fin (2 * m)) (j : Fin (2 * n)) :
    gh401CoreRound σ 1 blackImage (i, j) = if j.val % 2 = 0 then (33 : ZMod 256) else 179 := by
  rw [blackImage_eq_constImage, gh401CoreRound_constImage]
  split_ifs <;> decide

/-- Unlike IEAHF, Round 1 of `gh401CoreRound` strictly changes the all-black image for every
nonempty even dimension. -/
theorem gh401CoreRound_blackImage_round1_ne {m n : ℕ} [NeZero m] [NeZero n]
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    gh401CoreRound σ 1 blackImage ≠ blackImage := by
  intro h
  let i0 : Fin (2 * m) := ⟨0, by have := NeZero.ne m; omega⟩
  let j0 : Fin (2 * n) := ⟨0, by have := NeZero.ne n; omega⟩
  have hp := congrFun h (i0, j0)
  rw [gh401CoreRound_blackImage_round1, blackImage_apply] at hp
  have hj0 : j0.val % 2 = 0 := rfl
  simp only [hj0, ite_true] at hp
  exact absurd hp (by decide)

/-- Every single pixel of the black image changes in Round 1 of `gh401CoreRound` (`npcr = 1`,
i.e., 100% pixel change rate vs 0% for IEAHF). -/
theorem gh401CoreRound_blackImage_round1_npcr {m n : ℕ} [NeZero m] [NeZero n]
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    npcr (blackImage (M := 2 * m) (N := 2 * n)) (gh401CoreRound σ 1 blackImage) = 1 := by
  rw [npcr_eq_div, hammingDist_eq_card_filter]
  have hall : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦
      blackImage p ≠ gh401CoreRound σ 1 blackImage p) = Finset.univ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, blackImage_apply,
      gh401CoreRound_blackImage_round1]
    split_ifs <;> decide
  rw [hall, Finset.card_univ]
  have hN : (Fintype.card (Fin (2 * m) × Fin (2 * n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact div_self hN

/-- Escape from the even ideal $2 \mathbb{Z}/256\mathbb{Z}$: for ANY block `B` whose entries are
all even, column 0 of `gh401BlockEquiv B` is odd (not divisible by 2 in `ZMod 256`), breaking
IEAHF's $2^k$-ideal invariance. -/
theorem gh401BlockEquiv_escapes_even {B : Matrix (Fin 2) (Fin 2) (ZMod 256)}
    (heven : ∀ r c, ∃ y : ZMod 256, B r c = 2 * y) (r : Fin 2) :
    ¬ ∃ y : ZMod 256, gh401BlockEquiv B r 0 = 2 * y := by
  obtain ⟨y0, hy0⟩ := heven r 0
  obtain ⟨y1, hy1⟩ := heven r 1
  rintro ⟨y, hy⟩
  rw [gh401BlockEquiv_apply, Matrix.add_apply, mul_fibQ10_apply] at hy
  simp only [Matrix.add_apply, constBlock_apply, hy0, hy1] at hy
  have h2z : (2 : ZMod 256) * (y - (y0 * 89 + y1 * 55 + 72)) = 1 := by
    have h144 : (144 : ZMod 256) = 2 * 72 := by decide
    linear_combination hy.symm + h144
  have h0 : (128 : ZMod 256) * ((2 : ZMod 256) * (y - (y0 * 89 + y1 * 55 + 72))) = 128 := by
    rw [h2z, mul_one]
  have hzero : (128 : ZMod 256) * (2 : ZMod 256) = 0 := by decide
  rw [← mul_assoc, hzero, zero_mul] at h0
  exact absurd h0 (by decide)

/-- In Round 1 (`roundIdx = 1`), `gh401CoreRound` maps the constant-128 image to even columns `33`
and odd columns `51`. -/
theorem gh401CoreRound_midGrayImage_round1 {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (i : Fin (2 * m)) (j : Fin (2 * n)) :
    gh401CoreRound σ 1 midGrayImage (i, j) = if j.val % 2 = 0 then (33 : ZMod 256) else 51 := by
  rw [midGrayImage_eq_constImage, gh401CoreRound_constImage]
  split_ifs <;> decide

/-- Breaking IEAHF's `{0, 128}` trap: in Round 1 of `gh401CoreRound`, NO pixel of the encrypted
constant-128 image remains in `{0, 128}`. -/
theorem gh401CoreRound_midGrayImage_round1_not_mem {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (p : Fin (2 * m) × Fin (2 * n)) :
    gh401CoreRound σ 1 midGrayImage p ≠ 0 ∧ gh401CoreRound σ 1 midGrayImage p ≠ 128 := by
  rcases p with ⟨i, j⟩
  rw [gh401CoreRound_midGrayImage_round1]
  split_ifs <;> constructor <;> decide

/-! ### S-Box Substitution, Even-Stream Key Mixing, and Full GH401 Cipher (§5-2-3 & §5-2-4) -/

/-- Pixelwise substitution layer applying a bijective S-box `sbox : Equiv.Perm (ZMod 256)` to every
pixel (§5-2-3, `paper.md:256-258`). -/
def pixelSubstitute {M N : ℕ} (sbox : Equiv.Perm (ZMod 256)) :
    Equiv.Perm (GrayImage M N) where
  toFun img p := sbox (img p)
  invFun img p := sbox.symm (img p)
  left_inv img := by ext p; simp
  right_inv img := by ext p; simp

/-- Forward evaluation of `pixelSubstitute`. -/
@[simp] theorem pixelSubstitute_apply {M N : ℕ} (sbox : Equiv.Perm (ZMod 256))
    (img : GrayImage M N) (p : Fin M × Fin N) :
    pixelSubstitute sbox img p = sbox (img p) := by rfl

/-- Bridge connecting `pixelSubstitute` directly to upstream
`Cslib.Crypto.SPN.spnSubstituteEquiv`. -/
theorem pixelSubstitute_eq_spnSubstituteEquiv {M N : ℕ} (sbox : Equiv.Perm (ZMod 256))
    (img : GrayImage M N) :
    grayImageToSPNState M N (pixelSubstitute sbox img) =
      Cslib.Crypto.SPN.spnSubstituteEquiv (fun _ ↦ sbox) (grayImageToSPNState M N img) := by
  ext k
  simp [Cslib.Crypto.SPN.spnSubstituteEquiv_apply]

/-- Pixelwise additive round-key mixing layer (§5-2-4, `paper.md:260-262`). -/
def pixelKeyMix {M N : ℕ} (subkey : GrayImage M N) :
    Equiv.Perm (GrayImage M N) where
  toFun img p := img p + subkey p
  invFun img p := img p - subkey p
  left_inv img := by ext p; simp
  right_inv img := by ext p; simp

/-- Forward evaluation of `pixelKeyMix`. -/
@[simp] theorem pixelKeyMix_apply {M N : ℕ} (subkey img : GrayImage M N) (p : Fin M × Fin N) :
    pixelKeyMix subkey img p = img p + subkey p := by rfl

/-- Bridge connecting `pixelKeyMix` directly to upstream `Cslib.Crypto.SPN.spnKeyMixEquiv`. -/
theorem pixelKeyMix_eq_spnKeyMixEquiv {M N : ℕ} (subkey img : GrayImage M N) :
    grayImageToSPNState M N (pixelKeyMix subkey img) =
      Cslib.Crypto.SPN.spnKeyMixEquiv (grayImageToSPNState M N subkey)
        (grayImageToSPNState M N img) := by
  ext k
  simp [Cslib.Crypto.SPN.spnKeyMixEquiv_apply]

/-- Round key for one round of GH401 on a `(2 * m) × (2 * n)` grayscale image, bundling the
odd-stream chaotic permutation (`perm`), the round index (`roundIdx`), and the even-stream additive
subkey (`subkey`). -/
@[ext] structure GH401RoundKey (m n : ℕ) where
  /-- Pixel permutation derived by sorting odd hyperchaotic streams $x_1, x_3, x_5$. -/
  perm : Equiv.Perm (Fin (2 * m) × Fin (2 * n))
  /-- Round counter (`1 .. n`) added in §5-2-1 (`paper.md:294`). -/
  roundIdx : ℕ
  /-- Additive round subkey derived from even hyperchaotic streams $x_2, x_4, x_6$ (§5-2-4). -/
  subkey : GrayImage (2 * m) (2 * n)

/-- One full round of GH401 (§5-1, §5-2): modified permutation with round shift, affine $Q^{10}$
block diffusion, bijective S-box substitution, and round-key mixing. -/
def gh401Round {m n : ℕ} (sbox : Equiv.Perm (ZMod 256)) (rk : GH401RoundKey m n) :
    Equiv.Perm (GrayImage (2 * m) (2 * n)) :=
  ((gh401CoreRound rk.perm rk.roundIdx).trans (pixelSubstitute sbox)).trans
    (pixelKeyMix rk.subkey)

/-- Evaluation formula for one round of GH401. -/
theorem gh401Round_apply {m n : ℕ} (sbox : Equiv.Perm (ZMod 256)) (rk : GH401RoundKey m n)
    (img : GrayImage (2 * m) (2 * n)) (p : Fin (2 * m) × Fin (2 * n)) :
    gh401Round sbox rk img p =
      sbox (gh401CoreRound rk.perm rk.roundIdx img p) + rk.subkey p := by
  rfl

/-- Multi-round GH401 encryption iterating `gh401Round` across a round-key schedule. -/
def gh401Encrypt {m n : ℕ} (sbox : Equiv.Perm (ZMod 256)) :
    List (GH401RoundKey m n) → Equiv.Perm (GrayImage (2 * m) (2 * n))
  | [] => Equiv.refl _
  | rk :: rest => (gh401Round sbox rk).trans (gh401Encrypt sbox rest)

/-- Zero-round GH401 is the identity permutation. -/
@[simp] theorem gh401Encrypt_nil {m n : ℕ} (sbox : Equiv.Perm (ZMod 256)) :
    gh401Encrypt (m := m) (n := n) sbox [] = Equiv.refl _ := by rfl

/-- Inductive step of `gh401Encrypt`. -/
@[simp] theorem gh401Encrypt_cons {m n : ℕ} (sbox : Equiv.Perm (ZMod 256))
    (rk : GH401RoundKey m n) (rest : List (GH401RoundKey m n))
    (img : GrayImage (2 * m) (2 * n)) :
    gh401Encrypt sbox (rk :: rest) img = gh401Encrypt sbox rest (gh401Round sbox rk img) := by
  rfl

/-- Proposed GH401 hybrid image encryption scheme instantiated as a canonical
`Cslib.Crypto.Cipher`. -/
def gh401Cipher (m n : ℕ) (sbox : Equiv.Perm (ZMod 256)) :
    Cslib.Crypto.Cipher
      (List (GH401RoundKey m n))
      (GrayImage (2 * m) (2 * n))
      (GrayImage (2 * m) (2 * n)) where
  encrypt sched img := pure (gh401Encrypt sbox sched img)
  decrypt sched c := some ((gh401Encrypt sbox sched).symm c)

/-- Exact decryption correctness of `gh401Cipher` in the sense of `Cslib.Crypto.Cipher.Correct`:
for every round-key schedule and every image, decryption recovers the exact plaintext. -/
theorem gh401Cipher_correct (m n : ℕ) (sbox : Equiv.Perm (ZMod 256)) :
    Cslib.Crypto.Cipher.Correct (gh401Cipher m n sbox) := by
  intro sched img c hc
  have hce : c = gh401Encrypt sbox sched img := by
    simpa [gh401Cipher] using hc
  subst hce
  simp [gh401Cipher]

/-- Pixel-marginal uniformity under a uniform round subkey: for ANY plaintext image `img`
(including black, white, or mid-gray), any bijective S-box `sbox`, any permutation `σ`, any
`roundIdx`, and any pixel coordinate `p`, pushing forward the uniform distribution on round subkeys
through `gh401Round` at pixel `p` yields `uniformOfFintype (ZMod 256)`. -/
theorem gh401Round_uniform_subkey_marginal {m n : ℕ}
    (sbox : Equiv.Perm (ZMod 256)) (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n)))
    (roundIdx : ℕ) (img : GrayImage (2 * m) (2 * n)) (p : Fin (2 * m) × Fin (2 * n)) :
    (uniformOfFintype (GrayImage (2 * m) (2 * n))).map
        (fun k ↦ gh401Round sbox ⟨σ, roundIdx, k⟩ img p) =
      uniformOfFintype (ZMod 256) := by
  refine uniformOfFintype_map_of_shift fun δ ↦ ?_
  refine ⟨pixelKeyMix (constImage δ), fun k ↦ ?_⟩
  simp only [gh401Round_apply, pixelKeyMix_apply, constImage_apply]
  ring

/-- Under a uniform round subkey, every ciphertext pixel marginal of `gh401Round` attains the ideal
Shannon entropy of `8` bits and Pearson chi-square divergence `0`. -/
theorem gh401Round_uniform_subkey_entropy_and_chiSquare {m n : ℕ}
    (sbox : Equiv.Perm (ZMod 256)) (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n)))
    (roundIdx : ℕ) (img : GrayImage (2 * m) (2 * n)) (p : Fin (2 * m) × Fin (2 * n)) :
    let dist := (uniformOfFintype (GrayImage (2 * m) (2 * n))).map
      (fun k ↦ gh401Round sbox ⟨σ, roundIdx, k⟩ img p)
    Cslib.Probability.PMF.entropy dist = 8 ∧
    Cslib.Probability.PMF.chiSquare dist (uniformOfFintype (ZMod 256)) = 0 := by
  dsimp only
  rw [gh401Round_uniform_subkey_marginal]
  constructor
  · rw [entropy_uniform, ZMod.card, Nat.cast_ofNat]
    have h : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  · exact chiSquare_self _

/-! ### Key-Transmission Bandwidth Comparison (§4-3 & §5-2-5) -/

/-- Secure-channel transmission size of IEAHF (`paper.md:208`): sending the $n$-round permutation
array $SS$ requires `n * M * N` entries. -/
def ieahfTransmissionSize (n M N : ℕ) : ℕ := n * M * N

/-- Secure-channel transmission size of GH401 (`paper.md:350`): sending the 13 scalar parameters
$(n, r, e, d, c, b, a, x_6, x_5, x_4, x_3, x_2, x_1)$ plus the 16-byte even-stream key requires
`29` units, independent of image dimensions and round count. -/
def gh401TransmissionSize : ℕ := 13 + 16

/-- Section 4-3 (`paper.md:208`): for a $256 \times 256$ image with $n = 4$ rounds, IEAHF's $SS$
array has `262,144` entries. -/
theorem ieahfTransmissionSize_256_4 : ieahfTransmissionSize 4 256 256 = 262144 := by decide

/-- Section 4-3 (`paper.md:208`): for a $256 \times 256$ image with $n = 20$ rounds, IEAHF's $SS$
array has `1,310,720` entries. -/
theorem ieahfTransmissionSize_256_20 : ieahfTransmissionSize 20 256 256 = 1310720 := by decide

/-- Strict bandwidth improvement of GH401 over IEAHF whenever `29 < n * M * N`. -/
theorem gh401TransmissionSize_lt_ieahf {n M N : ℕ} (h : 29 < n * M * N) :
    gh401TransmissionSize < ieahfTransmissionSize n M N :=
  h

/-- For any $256 \times 256$ image and any round count `n ≥ 1`, GH401 transmits strictly fewer
secure-channel units than IEAHF. -/
theorem gh401TransmissionSize_lt_ieahf_256 {n : ℕ} (hn : 1 ≤ n) :
    gh401TransmissionSize < ieahfTransmissionSize n 256 256 := by
  have h : 29 < n * 256 * 256 := by omega
  exact gh401TransmissionSize_lt_ieahf h

/-! ### Key-Space Size Analysis (§5-2-4, Appendix / Table 8) -/

/-- IEAHF key space (`paper.md:456`, Table 8): six 16-digit chaotic initial values give
$(10^{16})^6 = 10^{96}$ keys. -/
def ieahfKeySpace : ℕ := 10 ^ 96

/-- New even-stream key space added in GH401 (§5-2-4, `paper.md:262`): $2^{16 \times 8} = 2^{128}$
keys. -/
def gh401NewKeySpace : ℕ := 2 ^ (16 * 8)

/-- Total GH401 key space (Appendix / Table 8, `paper.md:448, 455`): $n \cdot 2^{128} \cdot 10^{96}$
for round count $n$. -/
def gh401KeySpace (n : ℕ) : ℕ := n * gh401NewKeySpace * ieahfKeySpace

/-- Table 8 (`paper.md:456`): tight binary exponent enclosure $2^{318} < 10^{96} < 2^{319}$,
confirming the approximation $10^{96} \approx 2^{319}$. -/
theorem ieahfKeySpace_bounds : 2 ^ 318 < ieahfKeySpace ∧ ieahfKeySpace < 2 ^ 319 := by
  rw [ieahfKeySpace]
  constructor
  · have hbase : 2 ^ 53 < 10 ^ 16 := by norm_num
    have hpow := Nat.pow_lt_pow_left hbase (by omega : 6 ≠ 0)
    have h1 : (2 ^ 53) ^ 6 = 2 ^ 318 := by rw [← pow_mul]
    have h2 : (10 ^ 16) ^ 6 = 10 ^ 96 := by rw [← pow_mul]
    omega
  · have hbase : (10 ^ 32) ^ 3 < 2 * (2 ^ 106) ^ 3 := by norm_num
    have h1 : (10 ^ 32) ^ 3 = 10 ^ 96 := by rw [← pow_mul]
    have h2 : 2 * (2 ^ 106) ^ 3 = 2 ^ 319 := by
      rw [← pow_mul, ← pow_succ']
    omega

/-- Table 8 (`paper.md:455`): tight binary exponent enclosure
$2^{446} < 2^{128} \cdot 10^{96} < 2^{447}$, confirming $n \cdot 2^{128} \cdot 10^{96} \approx
n \cdot 2^{447}$. -/
theorem gh401KeySpace_one_bounds : 2 ^ 446 < gh401KeySpace 1 ∧ gh401KeySpace 1 < 2 ^ 447 := by
  obtain ⟨hlo, hhi⟩ := ieahfKeySpace_bounds
  rw [gh401KeySpace, gh401NewKeySpace, one_mul]
  have h128 : 16 * 8 = 128 := by norm_num
  rw [h128]
  constructor
  · have hmul : 2 ^ 128 * 2 ^ 318 < 2 ^ 128 * ieahfKeySpace :=
      Nat.mul_lt_mul_of_pos_left hlo (by positivity)
    have hpow : 2 ^ 128 * 2 ^ 318 = 2 ^ 446 := by rw [← pow_add]
    omega
  · have hmul : 2 ^ 128 * ieahfKeySpace < 2 ^ 128 * 2 ^ 319 :=
      Nat.mul_lt_mul_of_pos_left hhi (by positivity)
    have hpow : 2 ^ 128 * 2 ^ 319 = 2 ^ 447 := by rw [← pow_add]
    omega

/-- Appendix (`paper.md:448`): for every `n ≥ 1`, the GH401 key space strictly exceeds the NIST
$2^{128}$ threshold. -/
theorem gh401KeySpace_gt_nist {n : ℕ} (hn : 1 ≤ n) : 2 ^ 128 < gh401KeySpace n := by
  rw [gh401KeySpace, gh401NewKeySpace, ieahfKeySpace]
  have h128 : 16 * 8 = 128 := by norm_num
  rw [h128]
  have h10 : 1 < 10 ^ 96 := Nat.one_lt_pow (by omega) (by omega)
  have hpos : 0 < 2 ^ 128 := Nat.pos_of_ne_zero (by positivity)
  have hmul : 1 < n * 10 ^ 96 := by nlinarith
  calc 2 ^ 128 = 2 ^ 128 * 1 := (mul_one _).symm
    _ < 2 ^ 128 * (n * 10 ^ 96) := Nat.mul_lt_mul_of_pos_left hmul hpos
    _ = n * 2 ^ 128 * 10 ^ 96 := by ring

/-- Appendix (`paper.md:448`): for every `n ≥ 1`, the GH401 key space strictly exceeds the
classical $2^{100}$ brute-force threshold. -/
theorem gh401KeySpace_gt_classical {n : ℕ} (hn : 1 ≤ n) : 2 ^ 100 < gh401KeySpace n :=
  lt_trans (Nat.pow_lt_pow_right (by omega) (by omega)) (gh401KeySpace_gt_nist hn)

/-- Table 8 (`paper.md:455-456`): for every `n ≥ 1`, GH401 has a strictly larger key space than
Hosny et al.'s IEAHF scheme. -/
theorem ieahfKeySpace_lt_gh401KeySpace {n : ℕ} (hn : 1 ≤ n) :
    ieahfKeySpace < gh401KeySpace n := by
  rw [gh401KeySpace, gh401NewKeySpace]
  have hpos : 0 < ieahfKeySpace := by
    rw [ieahfKeySpace]
    positivity
  have hgt : 1 < n * 2 ^ (16 * 8) := by
    have h2 : 1 < 2 ^ (16 * 8) := Nat.one_lt_pow (by omega) (by omega)
    nlinarith
  calc ieahfKeySpace = 1 * ieahfKeySpace := (one_mul _).symm
    _ < (n * 2 ^ (16 * 8)) * ieahfKeySpace := Nat.mul_lt_mul_of_pos_right hgt hpos

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Concrete affine bijective S-box $x \mapsto 5x + 7 \pmod{256}$ (since $5 \cdot 205 \equiv 1
\pmod{256}$), used to instantiate non-degenerate GH401 witnesses. -/
private def sampleAffineSBox : Equiv.Perm (ZMod 256) where
  toFun x := 5 * x + 7
  invFun y := 205 * (y - 7)
  left_inv x := by
    have h : (205 : ZMod 256) * 5 = 1 := by decide
    calc 205 * (5 * x + 7 - 7) = (205 * 5) * x := by ring
      _ = x := by rw [h, one_mul]
  right_inv y := by
    have h : (5 : ZMod 256) * 205 = 1 := by decide
    calc 5 * (205 * (y - 7)) + 7 = (5 * 205) * (y - 7) + 7 := by ring
      _ = y := by rw [h, one_mul]; ring

/-- Helper computing one GH401 round on a column-parity image `fun (_, j) ↦ if j % 2 = 0 then a
else b` whenever the permutation `σ` preserves column parity and the subkey is constant. -/
private theorem gh401Round_colParity {m n : ℕ}
    (sbox : Equiv.Perm (ZMod 256))
    {σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))}
    (hσ : ∀ p, (σ p).2.val % 2 = p.2.val % 2)
    (roundIdx : ℕ) (k0 a b : ZMod 256) :
    gh401Round sbox ⟨σ, roundIdx, constImage k0⟩
        (fun p ↦ if p.2.val % 2 = 0 then a else b) =
      fun p ↦
        if p.2.val % 2 = 0 then
          sbox ((a + (roundIdx : ZMod 256) + 1) * 89 +
            (b + (roundIdx : ZMod 256) + 1) * 55 + 1) + k0
        else
          sbox ((a + (roundIdx : ZMod 256) + 1) * 55 +
            (b + (roundIdx : ZMod 256) + 1) * 34 + 1) + k0 := by
  ext ⟨i, j⟩
  rw [gh401Round_apply]
  dsimp only
  rw [constImage_apply]
  have hcore : gh401CoreRound σ roundIdx (fun p ↦ if p.2.val % 2 = 0 then a else b) (i, j) =
      if j.val % 2 = 0 then
        (a + (roundIdx : ZMod 256) + 1) * 89 + (b + (roundIdx : ZMod 256) + 1) * 55 + 1
      else
        (a + (roundIdx : ZMod 256) + 1) * 55 + (b + (roundIdx : ZMod 256) + 1) * 34 + 1 := by
    simp only [gh401CoreRound, Equiv.trans_apply, gh401BlockDiffuse, blockApply_apply,
      blockCoordEquiv_apply, gh401BlockEquiv_apply, Matrix.add_apply, mul_fibQ10_apply,
      constBlock_apply, blockView_apply, gh401PermShift_apply, hσ]
    have h0 : ((halfEquiv n).symm ((halfEquiv n j).1, 0)).val % 2 = 0 := by
      have h := halfEquiv_snd_val ((halfEquiv n).symm ((halfEquiv n j).1, 0))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    have h1 : ((halfEquiv n).symm ((halfEquiv n j).1, 1)).val % 2 = 1 := by
      have h := halfEquiv_snd_val ((halfEquiv n).symm ((halfEquiv n j).1, 1))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    simp only [h0, ite_true, h1, Nat.one_ne_zero, ite_false]
    have hmod : (halfEquiv n j).2.val = j.val % 2 := halfEquiv_snd_val j
    rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
    · have hfin : (halfEquiv n j).2 = 0 := Fin.ext (by rw [hmod, hj0]; rfl)
      simp [hj0, hfin]
    · have hfin : (halfEquiv n j).2 = 1 := Fin.ext (by rw [hmod, hj1]; rfl)
      simp [hj1, hfin]
  rw [hcore]
  split_ifs <;> rfl

/-- Non-degenerate intended-domain witness for GH401: on a $4 \times 4$ image (`m = 2, n = 2`) with
a non-identity affine S-box, a non-identity pixel swap permutation, and a 4-round schedule matching
Table 9 (`paper.md:469`), GH401 is nontrivial (`sbox ≠ 1`, `perm ≠ 1`, encrypts the black image to
a nonzero ciphertext) and decrypts back to the exact plaintext. -/
theorem gh401_nondegenerate_witness :
    ∃ (sbox : Equiv.Perm (ZMod 256)) (sched : List (GH401RoundKey 2 2)),
      sbox ≠ Equiv.refl _ ∧
      sched.length = 4 ∧
      (∀ rk ∈ sched, rk.perm ≠ Equiv.refl _) ∧
      gh401Encrypt sbox sched blackImage ≠ blackImage ∧
      (gh401Encrypt sbox sched).symm (gh401Encrypt sbox sched blackImage) = blackImage := by
  let p0 : Fin (2 * 2) × Fin (2 * 2) := (0, 0)
  let p1 : Fin (2 * 2) × Fin (2 * 2) := (1, 0)
  have hp01 : p0 ≠ p1 := by decide
  let σ : Equiv.Perm (Fin (2 * 2) × Fin (2 * 2)) := Equiv.swap p0 p1
  have hσ : σ ≠ Equiv.refl _ := by
    intro h
    have h0 := Equiv.congr_fun h p0
    simp only [σ, Equiv.swap_apply_left, Equiv.refl_apply] at h0
    exact hp01.symm h0
  have hσ_col : ∀ p : Fin (2 * 2) × Fin (2 * 2), (σ p).2.val % 2 = p.2.val % 2 := by
    intro p
    by_cases h0 : p = p0
    · subst h0; simp [σ, p0, p1]
    · by_cases h1 : p = p1
      · subst h1; simp [σ, p0, p1]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1]
  let sched : List (GH401RoundKey 2 2) :=
    [⟨σ, 1, constImage 11⟩, ⟨σ, 2, constImage 22⟩, ⟨σ, 3, constImage 33⟩, ⟨σ, 4, constImage 44⟩]
  refine ⟨sampleAffineSBox, sched, ?_, rfl, ?_, ?_, Equiv.symm_apply_apply _ _⟩
  · intro h
    have h0 := Equiv.congr_fun h (0 : ZMod 256)
    change (5 : ZMod 256) * 0 + 7 = 0 at h0
    exact absurd h0 (by decide)
  · intro rk hrk
    simp only [sched, List.mem_cons, List.not_mem_nil, or_false] at hrk
    rcases hrk with rfl | rfl | rfl | rfl <;> exact hσ
  · intro h
    have hblk : (blackImage (M := 2 * 2) (N := 2 * 2)) =
        fun p ↦ if p.2.val % 2 = 0 then (0 : ZMod 256) else 0 := by
      ext p; simp
    have hsbox : ∀ x : ZMod 256, sampleAffineSBox x = 5 * x + 7 := fun _ ↦ rfl
    have heval := congrFun h p0
    rw [hblk] at heval
    simp only [sched, gh401Encrypt_cons, gh401Encrypt_nil, Equiv.refl_apply,
      gh401Round_colParity sampleAffineSBox hσ_col, hsbox] at heval
    have hp0_mod : p0.2.val % 2 = 0 := rfl
    simp only [hp0_mod, ite_true] at heval
    exact absurd heval (by decide)

end Papers.arxiv_2312_15280

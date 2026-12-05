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

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import Papers.arxiv_2312_15280.FibonacciQMatrix
public import Papers.arxiv_2312_15280.Metrics

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEAHF Image Encryption Scheme and Formal Cryptanalysis

This module formalizes Hosny et al.'s IEAHF image encryption scheme (Algorithm 1,
`paper.md:105-134`) and proves the structural cryptanalysis results established in Section 4 of
`arXiv:2312.15280` (`paper.md:136-200, 218-238`, Tables 1–4, 10–12, Figures 1–5):

1. **Black-image fixed-point failure** (§4-1, Fig. 1): for every image dimension $(2m) \times (2n)$
   and every permutation schedule of any number of rounds, the all-black image is mapped identically
   to itself, yielding entropy $0$, maximal Pearson $\chi^2 = 255 \cdot 4mn$ ($16{,}711{,}680$ for
   $256 \times 256$), and $\mathrm{NPCR} = 0$.
2. **Uniform- and white-image Round-1 collapse** (§4-1, Fig. 2–3, Tables 1 & 3): for every
   permutation, Round 1 maps the all-white image to alternating $(112, 167)$ columns, giving exact
   entropy $1$ bit, exact $\chi^2 = 127 \cdot 4mn$ ($8{,}323{,}072$ for $256 \times 256$), vertical
   correlation $1$, and horizontal/diagonal correlation $-1$.
3. **All-rounds $2^k$-ideal invariance and constant-128 trap** (§4-1, Fig. 4–5, Table 4): every
   round preserves multiples of $2^k$ in $\mathbb{Z}/256\mathbb{Z}$, bounding ciphertext entropy by
   $8 - k$ for arbitrarily many rounds. In particular, the constant-128 image stays inside
   $\{0, 128\}$ with entropy $\le 1$ and $\chi^2 \ge 127 \cdot 4mn$ for all round counts.
4. **Differential-attack low-NPCR bounds** (§4-1, Tables 2 & 10): right multiplication by $Q^{10}$
   mixes only pixels within the same 2-pixel block row, so each round at most doubles the Hamming
   weight. A 1-pixel change from the black image yields $\mathrm{NPCR} \le 2^r / (4mn)$ after $r$
   rounds ($\le 1/16384$ for 2 rounds on $256 \times 256$), and a 1-pixel change from any constant
   image (including white) yields $\mathrm{NPCR} \le 2 / (4mn)$ in Round 1 regardless of the
   permutations used.

## Main definitions

* `Papers.arxiv_2312_15280.blockCoordEquiv`, `blockView`, `blockApply`: $2 \times 2$ block
  partitioning of even-dimensional grayscale images.
* `Papers.arxiv_2312_15280.imagePermute`, `ieahfBlockDiffuse`, `ieahfRound`, `ieahfEncrypt`,
  `ieahfCipher`: Algorithm 1 layers and canonical `Cslib.Crypto.Cipher` instance.
* `Papers.arxiv_2312_15280.ieahfInitialX1`: Step 3 initial-key map (`paper.md:118`).

## Main results

* `Papers.arxiv_2312_15280.ieahfCipher_correct`
* `Papers.arxiv_2312_15280.ieahfEncrypt_blackImage`, `ieahfEncrypt_blackImage_entropy`,
  `ieahfEncrypt_blackImage_chiSquare_256`
* `Papers.arxiv_2312_15280.ieahfRound_whiteImage_entropy`,
  `ieahfRound_whiteImage_chiSquare_256`, `ieahfRound_whiteImage_vertical_corr`,
  `ieahfRound_whiteImage_horizontal_corr`, `ieahfRound_whiteImage_diagonal_corr`
* `Papers.arxiv_2312_15280.ieahfEncrypt_twoPow_entropy_le`,
  `ieahfEncrypt_midGrayImage_mem`, `ieahfEncrypt_midGrayImage_entropy_le_one`,
  `ieahfEncrypt_midGrayImage_chiSquare_ge`
* `Papers.arxiv_2312_15280.ieahfEncrypt_black_singlePixel_npcr_le`,
  `ieahfRound_const_singlePixel_npcr_le`
-/

public section

namespace Papers.arxiv_2312_15280

/-! ### $2 \times 2$ Sub-Block Decomposition -/

/-- Decomposes an index in `Fin (2 * k)` into its block index `i / 2 : Fin k` and intra-block
offset `i % 2 : Fin 2`. -/
def halfEquiv (k : ℕ) : Fin (2 * k) ≃ Fin k × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    change 2 * (i.val / 2) + i.val % 2 = i.val
    omega
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext
      change (2 * p.1.val + p.2.val) / 2 = p.1.val
      omega
    · apply Fin.ext
      change (2 * p.1.val + p.2.val) % 2 = p.2.val
      omega

/-- Second coordinate of `halfEquiv` is the parity `i.val % 2`. -/
@[simp] theorem halfEquiv_snd_val {k : ℕ} (i : Fin (2 * k)) :
    (halfEquiv k i).2.val = i.val % 2 := by rfl

/-- Coordinate equivalence partitioning a `(2 * m) × (2 * n)` pixel grid into `m × n` disjoint
$2 \times 2$ sub-blocks (Algorithm 1, Step 7, `paper.md:125`). -/
def blockCoordEquiv (m n : ℕ) :
    (Fin (2 * m) × Fin (2 * n)) ≃ (Fin m × Fin n) × (Fin 2 × Fin 2) where
  toFun p :=
    let r := halfEquiv m p.1
    let c := halfEquiv n p.2
    ((r.1, c.1), (r.2, c.2))
  invFun q := ((halfEquiv m).symm (q.1.1, q.2.1), (halfEquiv n).symm (q.1.2, q.2.2))
  left_inv p := by simp
  right_inv q := by simp

/-- Forward coordinate formula for `blockCoordEquiv`. -/
theorem blockCoordEquiv_apply {m n : ℕ} (i : Fin (2 * m)) (j : Fin (2 * n)) :
    blockCoordEquiv m n (i, j) =
      (((halfEquiv m i).1, (halfEquiv n j).1), ((halfEquiv m i).2, (halfEquiv n j).2)) := by
  rfl

/-- Extracts the `(a, b)`-th $2 \times 2$ sub-block of an even-dimensional grayscale image. -/
def blockView {m n : ℕ} (img : GrayImage (2 * m) (2 * n)) (b : Fin m × Fin n) :
    Matrix (Fin 2) (Fin 2) (ZMod 256) :=
  Matrix.of fun r c ↦ img ((halfEquiv m).symm (b.1, r), (halfEquiv n).symm (b.2, c))

/-- Entry formula for `blockView`. -/
@[simp] theorem blockView_apply {m n : ℕ} (img : GrayImage (2 * m) (2 * n))
    (b : Fin m × Fin n) (r c : Fin 2) :
    blockView img b r c = img ((halfEquiv m).symm (b.1, r), (halfEquiv n).symm (b.2, c)) := by
  rfl

/-- Every block of a constant image is the constant $2 \times 2$ block `constBlock c`. -/
@[simp] theorem blockView_constImage {m n : ℕ} (c : ZMod 256) (b : Fin m × Fin n) :
    blockView (constImage c : GrayImage (2 * m) (2 * n)) b = constBlock c := by
  ext r c'
  simp

/-- Lifts a permutation `f` of $2 \times 2$ blocks to a permutation of `(2 * m) × (2 * n)` images
acting independently on every $2 \times 2$ sub-block. -/
def blockApply {m n : ℕ} (f : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod 256))) :
    Equiv.Perm (GrayImage (2 * m) (2 * n)) where
  toFun img p :=
    let q := blockCoordEquiv m n p
    f (blockView img q.1) q.2.1 q.2.2
  invFun img p :=
    let q := blockCoordEquiv m n p
    f.symm (blockView img q.1) q.2.1 q.2.2
  left_inv img := by
    ext p
    dsimp only
    have hbv : blockView (fun p' ↦
        let q := blockCoordEquiv m n p'
        f (blockView img q.1) q.2.1 q.2.2) (blockCoordEquiv m n p).1 =
        f (blockView img (blockCoordEquiv m n p).1) := by
      ext r c
      simp [blockView, blockCoordEquiv]
    rw [hbv, Equiv.symm_apply_apply]
    simp [blockView, blockCoordEquiv]
  right_inv img := by
    ext p
    dsimp only
    have hbv : blockView (fun p' ↦
        let q := blockCoordEquiv m n p'
        f.symm (blockView img q.1) q.2.1 q.2.2) (blockCoordEquiv m n p).1 =
        f.symm (blockView img (blockCoordEquiv m n p).1) := by
      ext r c
      simp [blockView, blockCoordEquiv]
    rw [hbv, Equiv.apply_symm_apply]
    simp [blockView, blockCoordEquiv]

/-- Reading a block after `blockApply f` applies `f` directly to that block. -/
@[simp] theorem blockView_blockApply {m n : ℕ}
    (f : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod 256)))
    (img : GrayImage (2 * m) (2 * n)) (b : Fin m × Fin n) :
    blockView (blockApply f img) b = f (blockView img b) := by
  ext r c
  simp [blockView, blockApply, blockCoordEquiv]

/-- Entry evaluation of `blockApply f` at pixel `p`. -/
theorem blockApply_apply {m n : ℕ}
    (f : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod 256)))
    (img : GrayImage (2 * m) (2 * n)) (p : Fin (2 * m) × Fin (2 * n)) :
    blockApply f img p =
      f (blockView img (blockCoordEquiv m n p).1)
        (blockCoordEquiv m n p).2.1 (blockCoordEquiv m n p).2.2 := by
  rfl

/-- Inverse of `blockApply f` is `blockApply f.symm`. -/
@[simp] theorem blockApply_symm {m n : ℕ}
    (f : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod 256))) :
    (blockApply (m := m) (n := n) f).symm = blockApply f.symm := by
  ext img p
  rfl

/-! ### IEAHF Algorithm 1 Formalization -/

/-- Pixel permutation layer (Algorithm 1, Step 6, `paper.md:124`): $R_i = P(S_i)$. -/
def imagePermute {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N)) :
    Equiv.Perm (GrayImage M N) where
  toFun img p := img (σ p)
  invFun img p := img (σ.symm p)
  left_inv img := by ext p; simp
  right_inv img := by ext p; simp

/-- Forward evaluation of `imagePermute`. -/
@[simp] theorem imagePermute_apply {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (img : GrayImage M N) (p : Fin M × Fin N) :
    imagePermute σ img p = img (σ p) := by rfl

/-- Inverse evaluation of `imagePermute`. -/
@[simp] theorem imagePermute_symm_apply {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (img : GrayImage M N) (p : Fin M × Fin N) :
    (imagePermute σ).symm img p = img (σ.symm p) := by rfl

/-- Constant images are fixed points of every pixel permutation. -/
@[simp] theorem imagePermute_constImage {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (c : ZMod 256) :
    imagePermute σ (constImage c) = constImage c := by
  ext p
  simp

/-- Equivalence between `GrayImage M N` and `Cslib.Crypto.SPN.SPNState (M * N) (ZMod 256)` via
grid flattening (`finProdFinEquiv`). -/
def grayImageToSPNState (M N : ℕ) :
    GrayImage M N ≃ Cslib.Crypto.SPN.SPNState (M * N) (ZMod 256) :=
  Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 256))

/-- Evaluation of `grayImageToSPNState`. -/
@[simp] theorem grayImageToSPNState_apply {M N : ℕ} (img : GrayImage M N) (k : Fin (M * N)) :
    grayImageToSPNState M N img k = img (finProdFinEquiv.symm k) := by rfl

/-- Bridge connecting `imagePermute` directly to upstream `Cslib.Crypto.SPN.spnPermuteEquiv`. -/
theorem imagePermute_eq_spnPermuteEquiv {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (img : GrayImage M N) :
    grayImageToSPNState M N (imagePermute σ img) =
      Cslib.Crypto.SPN.spnPermuteEquiv
        (finProdFinEquiv.symm.trans (σ.symm.trans finProdFinEquiv))
        (grayImageToSPNState M N img) := by
  ext k
  simp [grayImageToSPNState, Cslib.Crypto.SPN.spnPermuteEquiv_apply]

/-- Algorithm 1, Step 8 (`paper.md:131`): right-multiply each $2 \times 2$ block by $Q^{10}$
modulo $256$. -/
def ieahfBlockDiffuse (m n : ℕ) : Equiv.Perm (GrayImage (2 * m) (2 * n)) :=
  blockApply fibQ10MulEquiv

/-- One round of Hosny et al.'s IEAHF scheme (Algorithm 1, Steps 6–8, `paper.md:124-131`):
permute pixels by `σ`, then diffuse each $2 \times 2$ block by $Q^{10} \pmod{256}$. -/
def ieahfRound {m n : ℕ} (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    Equiv.Perm (GrayImage (2 * m) (2 * n)) :=
  (imagePermute σ).trans (ieahfBlockDiffuse m n)

/-- Multi-round IEAHF encryption (Algorithm 1, Steps 9–10, `paper.md:132-133`), iterating
`ieahfRound` over a schedule of round permutations. -/
def ieahfEncrypt {m n : ℕ} :
    List (Equiv.Perm (Fin (2 * m) × Fin (2 * n))) → Equiv.Perm (GrayImage (2 * m) (2 * n))
  | [] => Equiv.refl _
  | σ :: rest => (ieahfRound σ).trans (ieahfEncrypt rest)

/-- Zero-round IEAHF is the identity permutation. -/
@[simp] theorem ieahfEncrypt_nil {m n : ℕ} :
    ieahfEncrypt (m := m) (n := n) [] = Equiv.refl _ := by rfl

/-- Inductive step of `ieahfEncrypt`. -/
@[simp] theorem ieahfEncrypt_cons {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n)))
    (rest : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n))))
    (img : GrayImage (2 * m) (2 * n)) :
    ieahfEncrypt (σ :: rest) img = ieahfEncrypt rest (ieahfRound σ img) := by rfl

/-- Hosny et al.'s IEAHF scheme instantiated as a canonical `Cslib.Crypto.Cipher`. -/
def ieahfCipher (m n : ℕ) :
    Cslib.Crypto.Cipher
      (List (Equiv.Perm (Fin (2 * m) × Fin (2 * n))))
      (GrayImage (2 * m) (2 * n))
      (GrayImage (2 * m) (2 * n)) where
  encrypt sched img := pure (ieahfEncrypt sched img)
  decrypt sched c := some ((ieahfEncrypt sched).symm c)

/-- Decryption correctness of `ieahfCipher` in the sense of `Cslib.Crypto.Cipher.Correct`. -/
theorem ieahfCipher_correct (m n : ℕ) : Cslib.Crypto.Cipher.Correct (ieahfCipher m n) := by
  intro sched img c hc
  have hce : c = ieahfEncrypt sched img := by
    simpa [ieahfCipher] using hc
  subst hce
  simp [ieahfCipher]

/-- Algorithm 1, Step 3 (`paper.md:118`): initial hyperchaotic condition
$x_1 = \frac{\sum P(i) + MN}{2^{23} + MN}$. -/
noncomputable def ieahfInitialX1 {M N : ℕ} (img : GrayImage M N) : ℝ :=
  ((∑ p : Fin M × Fin N, ((img p).val : ℝ)) + (M * N : ℝ)) / ((2 : ℝ) ^ 23 + (M * N : ℝ))

/-- On the all-black image, Step 3 produces the fixed dimension-only constant
$MN / (2^{23} + MN)$. -/
theorem ieahfInitialX1_blackImage (M N : ℕ) :
    ieahfInitialX1 (blackImage (M := M) (N := N)) = (M * N : ℝ) / ((2 : ℝ) ^ 23 + (M * N : ℝ)) := by
  simp [ieahfInitialX1]

/-! ### Cryptanalysis 1: Black-Image Fixed-Point Failure (§4-1, Fig. 1, Tables 11–12) -/

/-- A single round of IEAHF leaves the all-black image identically zero, for any permutation. -/
@[simp] theorem ieahfRound_blackImage {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    ieahfRound σ blackImage = blackImage := by
  ext p
  rw [blackImage_eq_constImage]
  simp [ieahfRound, ieahfBlockDiffuse, blockApply_apply]

/-- Section 4-1, Figure 1 (`paper.md:182-185`): for every image dimension $(2m) \times (2n)$ and
every permutation schedule of arbitrarily many rounds, IEAHF leaves the all-black image completely
unchanged. -/
theorem ieahfEncrypt_blackImage {m n : ℕ}
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) :
    ieahfEncrypt sched blackImage = blackImage := by
  induction sched with
  | nil => rfl
  | cons σ rest ih =>
    rw [ieahfEncrypt_cons, ieahfRound_blackImage, ih]

/-- For every round schedule, the IEAHF ciphertext of the black image has Shannon entropy `0`
(Table 11, `paper.md:511`). -/
theorem ieahfEncrypt_blackImage_entropy {m n : ℕ} [NeZero m] [NeZero n]
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) :
    imageEntropy (ieahfEncrypt sched (blackImage (M := 2 * m) (N := 2 * n))) = 0 := by
  rw [ieahfEncrypt_blackImage, blackImage_eq_constImage, imageEntropy_const]

/-- For every round schedule, the IEAHF ciphertext of the black image has maximal Pearson
chi-square statistic `255 * (4 * m * n)`. -/
theorem ieahfEncrypt_blackImage_chiSquare {m n : ℕ} [NeZero m] [NeZero n]
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) :
    pearsonChiSquare (ieahfEncrypt sched (blackImage (M := 2 * m) (N := 2 * n))) =
      255 * (4 * (m : ℝ) * (n : ℝ)) := by
  rw [ieahfEncrypt_blackImage, blackImage_eq_constImage, pearsonChiSquare_const]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For a $256 \times 256$ black image, IEAHF produces $\chi^2 = 16{,}711{,}680$ across all rounds
(exact match with Table 12, `paper.md:533`). -/
theorem ieahfEncrypt_blackImage_chiSquare_256
    (sched : List (Equiv.Perm (Fin (2 * 128) × Fin (2 * 128)))) :
    pearsonChiSquare (ieahfEncrypt sched (blackImage (M := 2 * 128) (N := 2 * 128))) =
      16711680 := by
  rw [ieahfEncrypt_blackImage_chiSquare]
  norm_num

/-- NPCR between the black plaintext and its IEAHF ciphertext is `0` for all round schedules. -/
theorem ieahfEncrypt_blackImage_npcr {m n : ℕ}
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) :
    npcr (blackImage (M := 2 * m) (N := 2 * n)) (ieahfEncrypt sched blackImage) = 0 := by
  rw [ieahfEncrypt_blackImage, npcr_self]

/-! ### Cryptanalysis 2: Uniform- and White-Image Round-1 Collapse (§4-1, Tables 1 & 3) -/

/-- Round 1 of IEAHF on any constant image `constImage c` is completely independent of the
permutation `σ`: even columns take value `144 * c` and odd columns take value `89 * c`. -/
theorem ieahfRound_constImage {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (c : ZMod 256)
    (i : Fin (2 * m)) (j : Fin (2 * n)) :
    ieahfRound σ (constImage c) (i, j) = if j.val % 2 = 0 then 144 * c else 89 * c := by
  have hstep : ieahfRound σ (constImage c) (i, j) =
      (constBlock c * fibQ10) (halfEquiv m i).2 (halfEquiv n j).2 := by
    simp [ieahfRound, ieahfBlockDiffuse, blockApply_apply, blockCoordEquiv_apply]
  rw [hstep, constBlock_mul_fibQ10]
  have hmod : (halfEquiv n j).2.val = j.val % 2 := rfl
  rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
  · have hfin : (halfEquiv n j).2 = 0 := Fin.ext (by rw [hmod, h0]; rfl)
    simp [h0, hfin]
  · have hfin : (halfEquiv n j).2 = 1 := Fin.ext (by rw [hmod, h1]; rfl)
    simp [h1, hfin]

/-- Round 1 of IEAHF on the all-white image maps every even column to `112` and every odd column
to `167`, regardless of the permutation `σ` (Figure 2, `paper.md:187-192`). -/
theorem ieahfRound_whiteImage {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n)))
    (i : Fin (2 * m)) (j : Fin (2 * n)) :
    ieahfRound σ whiteImage (i, j) = if j.val % 2 = 0 then (112 : ZMod 256) else 167 := by
  rw [whiteImage_eq_constImage, ieahfRound_constImage]
  split_ifs <;> decide

private theorem card_even_cols (m n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦ p.2.val % 2 = 0).card =
      Fintype.card (Fin (2 * m) × Fin (2 * n)) := by
  have hcard : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦ p.2.val % 2 = 0).card =
      (2 * m) * n := by
    let e : Fin (2 * m) × Fin n ↪ Fin (2 * m) × Fin (2 * n) :=
      ⟨fun q ↦ (q.1, ⟨2 * q.2.val, by omega⟩), by
        intro q₁ q₂ h
        have h1 : q₁.1 = q₂.1 := congrArg (fun x : Fin (2 * m) × Fin (2 * n) ↦ x.1) h
        have h2 : 2 * q₁.2.val = 2 * q₂.2.val :=
          congrArg (fun x : Fin (2 * m) × Fin (2 * n) ↦ x.2.val) h
        exact Prod.ext h1 (Fin.ext (by omega))⟩
    have hset : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦ p.2.val % 2 = 0) =
        Finset.univ.map e := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hj
        refine ⟨(i, ⟨j.val / 2, by omega⟩), ?_⟩
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change 2 * (j.val / 2) = j.val
          omega
      · rintro ⟨⟨i', k⟩, h⟩
        have hj : j.val = 2 * k.val :=
          congrArg (fun x : Fin (2 * m) × Fin (2 * n) ↦ x.2.val) h.symm
        omega
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

private theorem card_odd_cols (m n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦ p.2.val % 2 ≠ 0).card =
      Fintype.card (Fin (2 * m) × Fin (2 * n)) := by
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * n)))) (p := fun p ↦ p.2.val % 2 = 0)
  have heven := card_even_cols m n
  rw [Finset.card_univ] at hcompl
  simp only [ne_eq]
  omega

/-- Exact histogram counts for Round 1 of IEAHF on the white image: half the pixels equal `112`
and half equal `167`. -/
theorem ieahfRound_whiteImage_counts {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    2 * pixelCount (ieahfRound σ whiteImage) 112 = Fintype.card (Fin (2 * m) × Fin (2 * n)) ∧
    2 * pixelCount (ieahfRound σ whiteImage) 167 = Fintype.card (Fin (2 * m) × Fin (2 * n)) := by
  have h112 : pixelCount (ieahfRound σ whiteImage) 112 =
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦ p.2.val % 2 = 0).card := by
    rw [pixelCount_eq_card_filter]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ieahfRound_whiteImage]
    split_ifs with h
    · simp [h]
    · simp [h, show (167 : ZMod 256) ≠ 112 by decide]
  have h167 : pixelCount (ieahfRound σ whiteImage) 167 =
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * n) ↦ p.2.val % 2 ≠ 0).card := by
    rw [pixelCount_eq_card_filter]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ieahfRound_whiteImage]
    split_ifs with h
    · simp [h, show (112 : ZMod 256) ≠ 167 by decide]
    · simp [h]
  rw [h112, h167]
  exact ⟨card_even_cols m n, card_odd_cols m n⟩

/-- Table 1, Round 1 (`paper.md:142`): Round 1 of IEAHF on the all-white image has exact Shannon
entropy `1` bit for every even image dimension and every permutation. -/
theorem ieahfRound_whiteImage_entropy {m n : ℕ} [NeZero m] [NeZero n]
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    imageEntropy (ieahfRound σ whiteImage) = 1 := by
  obtain ⟨h112, h167⟩ := ieahfRound_whiteImage_counts σ
  exact imageEntropy_eq_one_of_balanced_two (by decide) h112 h167

/-- Table 1, Round 1 (`paper.md:142`): Round 1 of IEAHF on the all-white image has exact Pearson
chi-square statistic `127 * (4 * m * n)`. -/
theorem ieahfRound_whiteImage_chiSquare {m n : ℕ} [NeZero m] [NeZero n]
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    pearsonChiSquare (ieahfRound σ whiteImage) = 127 * (4 * (m : ℝ) * (n : ℝ)) := by
  obtain ⟨h112, h167⟩ := ieahfRound_whiteImage_counts σ
  rw [pearsonChiSquare_balanced_two (by decide) h112 h167]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For a $256 \times 256$ white image, Round 1 of IEAHF produces $\chi^2 = 8{,}323{,}072$
(exact match with Table 1, Round 1, `paper.md:142`). -/
theorem ieahfRound_whiteImage_chiSquare_256
    (σ : Equiv.Perm (Fin (2 * 128) × Fin (2 * 128))) :
    pearsonChiSquare (ieahfRound σ whiteImage) = 8323072 := by
  rw [ieahfRound_whiteImage_chiSquare]
  norm_num

/-- Vertical adjacent pixel pairs `(x, y)` of a `(2 * m) × (2 * n)` image, indexed by
`Fin ((2 * m - 1) * (2 * n))`. -/
noncomputable def verticalPairs {m n : ℕ} (img : GrayImage (2 * m) (2 * n)) :
    (Fin ((2 * m - 1) * (2 * n)) → ℝ) × (Fin ((2 * m - 1) * (2 * n)) → ℝ) :=
  (fun k ↦
    let rc := finProdFinEquiv.symm k
    ((img (⟨rc.1.val, by omega⟩, rc.2)).val : ℝ),
   fun k ↦
    let rc := finProdFinEquiv.symm k
    ((img (⟨rc.1.val + 1, by omega⟩, rc.2)).val : ℝ))

/-- Horizontal adjacent pixel pairs `(x, y)` of a `(2 * m) × (2 * n)` image, indexed by
`Fin ((2 * m) * (2 * n - 1))`. -/
noncomputable def horizontalPairs {m n : ℕ} (img : GrayImage (2 * m) (2 * n)) :
    (Fin ((2 * m) * (2 * n - 1)) → ℝ) × (Fin ((2 * m) * (2 * n - 1)) → ℝ) :=
  (fun k ↦
    let rc := finProdFinEquiv.symm k
    ((img (rc.1, ⟨rc.2.val, by omega⟩)).val : ℝ),
   fun k ↦
    let rc := finProdFinEquiv.symm k
    ((img (rc.1, ⟨rc.2.val + 1, by omega⟩)).val : ℝ))

/-- Diagonal adjacent pixel pairs `(x, y)` of a `(2 * m) × (2 * n)` image, indexed by
`Fin ((2 * m - 1) * (2 * n - 1))`. -/
noncomputable def diagonalPairs {m n : ℕ} (img : GrayImage (2 * m) (2 * n)) :
    (Fin ((2 * m - 1) * (2 * n - 1)) → ℝ) × (Fin ((2 * m - 1) * (2 * n - 1)) → ℝ) :=
  (fun k ↦
    let rc := finProdFinEquiv.symm k
    ((img (⟨rc.1.val, by omega⟩, ⟨rc.2.val, by omega⟩)).val : ℝ),
   fun k ↦
    let rc := finProdFinEquiv.symm k
    ((img (⟨rc.1.val + 1, by omega⟩, ⟨rc.2.val + 1, by omega⟩)).val : ℝ))

private theorem val_112_real : ((112 : ZMod 256).val : ℝ) = 112 := by
  have h : (112 : ZMod 256).val = 112 := by decide
  rw [h]
  norm_num

private theorem val_167_real : ((167 : ZMod 256).val : ℝ) = 167 := by
  have h : (167 : ZMod 256).val = 167 := by decide
  rw [h]
  norm_num

/-- Table 3, Round 1 (`paper.md:172`): vertical adjacent-pixel correlation of Round 1 IEAHF on the
white image is identically `1` for every `m ≥ 1`, `n ≥ 1`. -/
theorem ieahfRound_whiteImage_vertical_corr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    let xy := verticalPairs (ieahfRound σ whiteImage)
    sampleCorr xy.1 xy.2 = 1 := by
  dsimp only
  have heq : (verticalPairs (ieahfRound σ whiteImage)).2 =
      (verticalPairs (ieahfRound σ whiteImage)).1 := by
    ext k
    simp [verticalPairs, ieahfRound_whiteImage]
  rw [heq]
  apply sampleCorr_self
  let i₀ : Fin ((2 * m - 1) * (2 * n)) := finProdFinEquiv (⟨0, by omega⟩, ⟨0, by omega⟩)
  let i₁ : Fin ((2 * m - 1) * (2 * n)) := finProdFinEquiv (⟨0, by omega⟩, ⟨1, by omega⟩)
  refine sampleVariance_pos_of_ne (i₀ := i₀) (i₁ := i₁) ?_
  simp only [verticalPairs, i₀, i₁, Equiv.symm_apply_apply, ieahfRound_whiteImage,
    Nat.zero_mod, ite_true, Nat.one_mod, Nat.one_ne_zero, ite_false, val_112_real, val_167_real]
  norm_num

/-- Table 3, Round 1 (`paper.md:172`): horizontal adjacent-pixel correlation of Round 1 IEAHF on
the white image is `-1` (magnitude `1`) for every `m ≥ 1`, `n ≥ 2`. -/
theorem ieahfRound_whiteImage_horizontal_corr {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    let xy := horizontalPairs (ieahfRound σ whiteImage)
    sampleCorr xy.1 xy.2 = -1 := by
  dsimp only
  have hanti : (horizontalPairs (ieahfRound σ whiteImage)).2 =
      fun k ↦ (279 : ℝ) - (horizontalPairs (ieahfRound σ whiteImage)).1 k := by
    ext k
    simp only [horizontalPairs, ieahfRound_whiteImage]
    rcases Nat.mod_two_eq_zero_or_one (finProdFinEquiv.symm k).2.val with h0 | h1
    · have hsucc : ((finProdFinEquiv.symm k).2.val + 1) % 2 = 1 := by omega
      simp only [h0, hsucc, ite_true, Nat.one_ne_zero, ite_false, val_112_real, val_167_real]
      norm_num
    · have hsucc : ((finProdFinEquiv.symm k).2.val + 1) % 2 = 0 := by omega
      simp only [h1, hsucc, Nat.one_ne_zero, ite_false, ite_true, val_112_real, val_167_real]
      norm_num
  rw [hanti]
  refine sampleCorr_const_sub (Nat.mul_pos (by omega) (by omega)) 279 ?_
  let i₀ : Fin ((2 * m) * (2 * n - 1)) := finProdFinEquiv (⟨0, by omega⟩, ⟨0, by omega⟩)
  let i₁ : Fin ((2 * m) * (2 * n - 1)) := finProdFinEquiv (⟨0, by omega⟩, ⟨1, by omega⟩)
  refine sampleVariance_pos_of_ne (i₀ := i₀) (i₁ := i₁) ?_
  simp only [horizontalPairs, i₀, i₁, Equiv.symm_apply_apply, ieahfRound_whiteImage,
    Nat.zero_mod, ite_true, Nat.one_mod, Nat.one_ne_zero, ite_false, val_112_real, val_167_real]
  norm_num

/-- Table 3, Round 1 (`paper.md:172`): diagonal adjacent-pixel correlation of Round 1 IEAHF on the
white image is `-1` (magnitude `1`) for every `m ≥ 1`, `n ≥ 2`. -/
theorem ieahfRound_whiteImage_diagonal_corr {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) :
    let xy := diagonalPairs (ieahfRound σ whiteImage)
    sampleCorr xy.1 xy.2 = -1 := by
  dsimp only
  have hanti : (diagonalPairs (ieahfRound σ whiteImage)).2 =
      fun k ↦ (279 : ℝ) - (diagonalPairs (ieahfRound σ whiteImage)).1 k := by
    ext k
    simp only [diagonalPairs, ieahfRound_whiteImage]
    rcases Nat.mod_two_eq_zero_or_one (finProdFinEquiv.symm k).2.val with h0 | h1
    · have hsucc : ((finProdFinEquiv.symm k).2.val + 1) % 2 = 1 := by omega
      simp only [h0, hsucc, ite_true, Nat.one_ne_zero, ite_false, val_112_real, val_167_real]
      norm_num
    · have hsucc : ((finProdFinEquiv.symm k).2.val + 1) % 2 = 0 := by omega
      simp only [h1, hsucc, Nat.one_ne_zero, ite_false, ite_true, val_112_real, val_167_real]
      norm_num
  rw [hanti]
  refine sampleCorr_const_sub (Nat.mul_pos (by omega) (by omega)) 279 ?_
  let i₀ : Fin ((2 * m - 1) * (2 * n - 1)) := finProdFinEquiv (⟨0, by omega⟩, ⟨0, by omega⟩)
  let i₁ : Fin ((2 * m - 1) * (2 * n - 1)) := finProdFinEquiv (⟨0, by omega⟩, ⟨1, by omega⟩)
  refine sampleVariance_pos_of_ne (i₀ := i₀) (i₁ := i₁) ?_
  simp only [diagonalPairs, i₀, i₁, Equiv.symm_apply_apply, ieahfRound_whiteImage,
    Nat.zero_mod, ite_true, Nat.one_mod, Nat.one_ne_zero, ite_false, val_112_real, val_167_real]
  norm_num

/-! ### Cryptanalysis 3: Ideal Invariance and Constant-128 Multi-Round Trap (§4-1, Table 4) -/

/-- Every ideal $d \cdot (\mathbb{Z}/256\mathbb{Z})$ is preserved by a single round of IEAHF, for
any pixel permutation `σ`. -/
theorem ieahfRound_preserves_mul {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (d : ZMod 256)
    {img : GrayImage (2 * m) (2 * n)} (h : ∀ p, ∃ y, img p = d * y) :
    ∀ p, ∃ y, ieahfRound σ img p = d * y := by
  intro p
  simp only [ieahfRound, Equiv.trans_apply, ieahfBlockDiffuse, blockApply_apply,
    fibQ10MulEquiv_apply, mul_fibQ10_apply]
  have h0 := h (σ ((halfEquiv m).symm ((blockCoordEquiv m n p).1.1, (blockCoordEquiv m n p).2.1),
    (halfEquiv n).symm ((blockCoordEquiv m n p).1.2, 0)))
  have h1 := h (σ ((halfEquiv m).symm ((blockCoordEquiv m n p).1.1, (blockCoordEquiv m n p).2.1),
    (halfEquiv n).symm ((blockCoordEquiv m n p).1.2, 1)))
  obtain ⟨y0, hy0⟩ := h0
  obtain ⟨y1, hy1⟩ := h1
  generalize (blockCoordEquiv m n p).2.2 = col
  fin_cases col
  · refine ⟨y0 * 89 + y1 * 55, ?_⟩
    simp only [blockView_apply, imagePermute_apply, hy0, hy1]
    ring
  · refine ⟨y0 * 55 + y1 * 34, ?_⟩
    simp only [blockView_apply, imagePermute_apply, hy0, hy1]
    ring

/-- Every ideal $d \cdot (\mathbb{Z}/256\mathbb{Z})$ is invariant under arbitrarily many rounds of
IEAHF, regardless of the permutation schedule. -/
theorem ieahfEncrypt_preserves_mul {m n : ℕ}
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) (d : ZMod 256)
    {img : GrayImage (2 * m) (2 * n)} (h : ∀ p, ∃ y, img p = d * y) :
    ∀ p, ∃ y, ieahfEncrypt sched img p = d * y := by
  induction sched generalizing img with
  | nil => exact h
  | cons σ rest ih =>
    intro p
    rw [ieahfEncrypt_cons]
    exact ih (ieahfRound_preserves_mul σ d h) p

/-- All-rounds entropy ceiling for images in the ideal $2^k (\mathbb{Z}/256\mathbb{Z})$:
for any `k ≤ 8`, if every plaintext pixel is divisible by `2 ^ k`, then for EVERY permutation
schedule of ANY length, the IEAHF ciphertext has Shannon entropy at most `8 - k` bits. -/
theorem ieahfEncrypt_twoPow_entropy_le {m n : ℕ} [NeZero m] [NeZero n]
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) (k : ℕ) (hk : k ≤ 8)
    {img : GrayImage (2 * m) (2 * n)} (h : ∀ p, ∃ y, img p = (2 ^ k : ZMod 256) * y) :
    imageEntropy (ieahfEncrypt sched img) ≤ (8 - k : ℕ) := by
  have hinv := ieahfEncrypt_preserves_mul sched (2 ^ k : ZMod 256) h
  let S : Finset (ZMod 256) :=
    (Finset.univ : Finset (Fin (2 ^ (8 - k)))).image fun y ↦ (2 ^ k : ZMod 256) * (y.val : ZMod 256)
  have hmem : ∀ p, ieahfEncrypt sched img p ∈ S := by
    intro p
    obtain ⟨y, hy⟩ := hinv p
    refine Finset.mem_image.mpr ?_
    refine ⟨⟨y.val % 2 ^ (8 - k), Nat.mod_lt _ (by positivity)⟩, Finset.mem_univ _, ?_⟩
    rw [hy]
    have hpow : 2 ^ k * 2 ^ (8 - k) = 256 := by
      rw [← pow_add, Nat.add_sub_of_le hk]; norm_num
    have hdiv : 256 ∣ 2 ^ k * (2 ^ (8 - k) * (y.val / 2 ^ (8 - k))) :=
      ⟨y.val / 2 ^ (8 - k), by rw [← mul_assoc, hpow]⟩
    have h0 : ((2 ^ k * (2 ^ (8 - k) * (y.val / 2 ^ (8 - k))) : ℕ) : ZMod 256) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 256).mpr hdiv
    have hnat : ((2 ^ k * y.val : ℕ) : ZMod 256) =
        ((2 ^ k * (y.val % 2 ^ (8 - k)) : ℕ) : ZMod 256) := by
      calc ((2 ^ k * y.val : ℕ) : ZMod 256)
          = ((2 ^ k * (2 ^ (8 - k) * (y.val / 2 ^ (8 - k)) +
              y.val % 2 ^ (8 - k)) : ℕ) : ZMod 256) := by
            rw [Nat.div_add_mod]
        _ = ((2 ^ k * (2 ^ (8 - k) * (y.val / 2 ^ (8 - k))) : ℕ) : ZMod 256) +
              ((2 ^ k * (y.val % 2 ^ (8 - k)) : ℕ) : ZMod 256) := by
            rw [mul_add, Nat.cast_add]
        _ = ((2 ^ k * (y.val % 2 ^ (8 - k)) : ℕ) : ZMod 256) := by
            rw [h0, zero_add]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hnat.symm
  have hcard_le : S.card ≤ 2 ^ (8 - k) :=
    (Finset.card_image_le).trans (by simp)
  have hcard_pos : 0 < S.card := by
    have p0 : Fin (2 * m) × Fin (2 * n) := (⟨0, by have := NeZero.ne m; omega⟩,
      ⟨0, by have := NeZero.ne n; omega⟩)
    exact Finset.card_pos.mpr ⟨ieahfEncrypt sched img p0, hmem p0⟩
  calc imageEntropy (ieahfEncrypt sched img)
      ≤ Real.logb 2 (S.card : ℝ) := imageEntropy_le_logb_card hmem
    _ ≤ Real.logb 2 ((2 ^ (8 - k) : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hcard_pos)
          (by exact_mod_cast hcard_le)
    _ = ((8 - k : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Section 4-1, Figures 4–5 and Table 4 (`paper.md:218-238`): for EVERY permutation schedule of
arbitrarily many rounds (including 20 or 30 rounds), every pixel of the IEAHF ciphertext of the
constant-128 image remains inside `{0, 128}`. -/
theorem ieahfEncrypt_midGrayImage_mem {m n : ℕ}
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) (p : Fin (2 * m) × Fin (2 * n)) :
    ieahfEncrypt sched midGrayImage p = 0 ∨ ieahfEncrypt sched midGrayImage p = 128 := by
  have hinit : ∀ q : Fin (2 * m) × Fin (2 * n), ∃ y, midGrayImage q = (128 : ZMod 256) * y :=
    fun _ ↦ ⟨1, by simp⟩
  obtain ⟨y, hy⟩ := ieahfEncrypt_preserves_mul sched 128 hinit p
  rw [hy]
  rcases Nat.mod_two_eq_zero_or_one y.val with h0 | h1
  · left
    have hdiv : 256 ∣ 128 * y.val := ⟨y.val / 2, by omega⟩
    have hcast : ((128 * y.val : ℕ) : ZMod 256) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 256).mpr hdiv
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hcast
  · right
    have hdiv : 256 ∣ 128 * (y.val - 1) := ⟨y.val / 2, by omega⟩
    have hsub : 128 * y.val = 128 * (y.val - 1) + 128 := by omega
    have hcast : ((128 * y.val : ℕ) : ZMod 256) = 128 := by
      rw [hsub, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ 256).mpr hdiv, zero_add]
      rfl
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hcast

/-- Table 4 (`paper.md:225-232`): for EVERY permutation schedule of arbitrarily many rounds, the
IEAHF ciphertext of the constant-128 image has Shannon entropy at most `1` bit (never approaching
the ideal 8 bits). -/
theorem ieahfEncrypt_midGrayImage_entropy_le_one {m n : ℕ} [NeZero m] [NeZero n]
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) :
    imageEntropy (ieahfEncrypt sched (midGrayImage (M := 2 * m) (N := 2 * n))) ≤ 1 := by
  have h := ieahfEncrypt_twoPow_entropy_le sched 7 (by omega)
    (img := midGrayImage (M := 2 * m) (N := 2 * n))
    (fun _ ↦ ⟨1, by rw [midGrayImage_apply]; decide⟩)
  simpa using h

/-- For EVERY permutation schedule of arbitrarily many rounds, the IEAHF ciphertext of the
constant-128 image has Pearson chi-square statistic at least `127 * (4 * m * n)`
(at least `8,323,072` for a $256 \times 256$ image). -/
theorem ieahfEncrypt_midGrayImage_chiSquare_ge {m n : ℕ} [NeZero m] [NeZero n]
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) :
    127 * (4 * (m : ℝ) * (n : ℝ)) ≤
      pearsonChiSquare (ieahfEncrypt sched (midGrayImage (M := 2 * m) (N := 2 * n))) := by
  have h := pearsonChiSquare_ge_of_mem_pair (a := (0 : ZMod 256)) (b := 128) (by decide)
    (ieahfEncrypt_midGrayImage_mem sched)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (m : ℝ) * (2 * (n : ℝ)) = 4 * (m : ℝ) * (n : ℝ) by ring] using h

/-! ### Cryptanalysis 4: Differential-Attack Low-NPCR Bounds (Tables 2 & 10) -/

/-- Flips a pixel horizontally to its partner within the same $2 \times 2$ block row. -/
private def rowPartner {m n : ℕ} (p : Fin (2 * m) × Fin (2 * n)) :
    Fin (2 * m) × Fin (2 * n) :=
  (p.1, ⟨if p.2.val % 2 = 0 then p.2.val + 1 else p.2.val - 1, by split_ifs <;> omega⟩)

private theorem rowPartner_self {m n : ℕ} (p : Fin (2 * m) × Fin (2 * n)) :
    rowPartner (rowPartner p) = p := by
  rcases p with ⟨i, j⟩
  apply Prod.ext
  · rfl
  · apply Fin.ext
    dsimp [rowPartner]
    split_ifs <;> omega

private theorem ieahfBlockDiffuse_zero_of_row_zero {m n : ℕ}
    (img : GrayImage (2 * m) (2 * n)) (p : Fin (2 * m) × Fin (2 * n))
    (h1 : img p = 0) (h2 : img (rowPartner p) = 0) :
    ieahfBlockDiffuse m n img p = 0 := by
  rcases p with ⟨i, j⟩
  simp only [ieahfBlockDiffuse, blockApply_apply, fibQ10MulEquiv_apply, mul_fibQ10_apply,
    blockView_apply, blockCoordEquiv_apply]
  have hi : (halfEquiv m).symm ((halfEquiv m i).1, (halfEquiv m i).2) = i :=
    (halfEquiv m).symm_apply_apply i
  have h2' : img (i, (rowPartner (i, j)).2) = 0 := h2
  rw [hi]
  rcases Nat.mod_two_eq_zero_or_one j.val with hj0 | hj1
  · have hcol0 : (halfEquiv n).symm ((halfEquiv n j).1, 0) = j := Fin.ext (by
      change 2 * (j.val / 2) + 0 = j.val
      omega)
    have hcol1 : (halfEquiv n).symm ((halfEquiv n j).1, 1) = (rowPartner (i, j)).2 := Fin.ext (by
      change 2 * (j.val / 2) + 1 = if j.val % 2 = 0 then j.val + 1 else j.val - 1
      rw [hj0]
      simp only [ite_true]
      omega)
    rw [hcol0, hcol1, h1, h2']
    generalize (halfEquiv n j).2 = col
    fin_cases col <;> simp
  · have hcol0 : (halfEquiv n).symm ((halfEquiv n j).1, 0) = (rowPartner (i, j)).2 := Fin.ext (by
      change 2 * (j.val / 2) + 0 = if j.val % 2 = 0 then j.val + 1 else j.val - 1
      rw [hj1]
      simp only [Nat.one_ne_zero, ite_false]
      omega)
    have hcol1 : (halfEquiv n).symm ((halfEquiv n j).1, 1) = j := Fin.ext (by
      change 2 * (j.val / 2) + 1 = j.val
      omega)
    rw [hcol0, hcol1, h1, h2']
    generalize (halfEquiv n j).2 = col
    fin_cases col <;> simp

/-- Linearity of `ieahfBlockDiffuse`: right multiplication by $Q^{10}$ commutes with pixelwise
subtraction. -/
theorem ieahfBlockDiffuse_sub {m n : ℕ} (img₁ img₂ : GrayImage (2 * m) (2 * n)) :
    ieahfBlockDiffuse m n (fun p ↦ img₁ p - img₂ p) =
      fun p ↦ ieahfBlockDiffuse m n img₁ p - ieahfBlockDiffuse m n img₂ p := by
  ext p
  simp only [ieahfBlockDiffuse, blockApply_apply, fibQ10MulEquiv_apply, mul_fibQ10_apply,
    blockView_apply]
  generalize (blockCoordEquiv m n p).2.2 = col
  fin_cases col <;> ring

/-- One application of $Q^{10}$ block diffusion at most doubles the Hamming weight (since each
nonzero pixel can affect only its own 2-pixel block row). -/
theorem ieahfBlockDiffuse_hammingWeight_le {m n : ℕ} (img : GrayImage (2 * m) (2 * n)) :
    hammingWeight (ieahfBlockDiffuse m n img) ≤ 2 * hammingWeight img := by
  let S : Finset (Fin (2 * m) × Fin (2 * n)) := Finset.univ.filter fun p ↦ img p ≠ 0
  have hsub : (Finset.univ.filter fun p ↦ ieahfBlockDiffuse m n img p ≠ 0) ⊆
      S ∪ S.image rowPartner := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : img p = 0
    · by_cases h2 : img (rowPartner p) = 0
      · exact absurd (ieahfBlockDiffuse_zero_of_row_zero img p h1 h2) hp
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨rowPartner p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
            rowPartner_self p⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  rw [hammingWeight_eq_card_filter, hammingWeight_eq_card_filter]
  calc (Finset.univ.filter fun p ↦ ieahfBlockDiffuse m n img p ≠ 0).card
      ≤ (S ∪ S.image rowPartner).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image rowPartner).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by omega

/-- Pixel permutation preserves Hamming weight. -/
theorem hammingWeight_imagePermute {M N : ℕ} (σ : Equiv.Perm (Fin M × Fin N))
    (img : GrayImage M N) :
    hammingWeight (imagePermute σ img) = hammingWeight img :=
  hammingWeight_comp_equiv img σ

/-- A single round of IEAHF at most doubles the Hamming weight. -/
theorem ieahfRound_hammingWeight_le {m n : ℕ}
    (σ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (img : GrayImage (2 * m) (2 * n)) :
    hammingWeight (ieahfRound σ img) ≤ 2 * hammingWeight img := by
  rw [ieahfRound, Equiv.trans_apply]
  exact (ieahfBlockDiffuse_hammingWeight_le _).trans (by rw [hammingWeight_imagePermute])

/-- Multi-round Hamming-weight growth bound: `r` rounds of IEAHF multiply the number of nonzero
pixels by at most `2 ^ r`, for any permutation schedule. -/
theorem ieahfEncrypt_hammingWeight_le {m n : ℕ}
    (sched : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n)))) (img : GrayImage (2 * m) (2 * n)) :
    hammingWeight (ieahfEncrypt sched img) ≤ 2 ^ sched.length * hammingWeight img := by
  induction sched generalizing img with
  | nil => simp
  | cons σ rest ih =>
    rw [ieahfEncrypt_cons, List.length_cons, pow_succ]
    calc hammingWeight (ieahfEncrypt rest (ieahfRound σ img))
        ≤ 2 ^ rest.length * hammingWeight (ieahfRound σ img) := ih _
      _ ≤ 2 ^ rest.length * (2 * hammingWeight img) :=
          Nat.mul_le_mul_left _ (ieahfRound_hammingWeight_le σ img)
      _ = 2 ^ rest.length * 2 * hammingWeight img := by ring

/-- Table 10 (`paper.md:479`): differential attack bound on the black image. If `img₂` differs from
`blackImage` in a single pixel, then after `r = sched₂.length` rounds of IEAHF (even with
different key-dependent schedules `sched₁`, `sched₂`), $\mathrm{NPCR} \le 2^r / (4mn)$. For
$r = 2$ on a $256 \times 256$ image, this gives $\mathrm{NPCR} \le 4 / 65536 \approx 0.0061\%$. -/
theorem ieahfEncrypt_black_singlePixel_npcr_le {m n : ℕ}
    (sched₁ sched₂ : List (Equiv.Perm (Fin (2 * m) × Fin (2 * n))))
    {img₂ : GrayImage (2 * m) (2 * n)} (hdiff : hammingDist blackImage img₂ = 1) :
    npcr (ieahfEncrypt sched₁ blackImage) (ieahfEncrypt sched₂ img₂) ≤
      (2 ^ sched₂.length : ℝ) / (4 * (m : ℝ) * (n : ℝ)) := by
  rw [ieahfEncrypt_blackImage, npcr_eq_div, blackImage_eq_constImage, hammingDist_const_zero]
  have hw1 : hammingWeight img₂ = 1 := by
    rwa [blackImage_eq_constImage, hammingDist_const_zero] at hdiff
  have hw := ieahfEncrypt_hammingWeight_le sched₂ img₂
  rw [hw1, mul_one] at hw
  have hcard : (Fintype.card (Fin (2 * m) × Fin (2 * n)) : ℝ) = 4 * (m : ℝ) * (n : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)

/-- Table 2, Round 1 (`paper.md:157`): differential attack bound on ANY constant image (including
the white image `c = 255`). If `img₂` differs from `constImage c` in a single pixel, then for ANY
two permutations `σ₁, σ₂` (even completely different key-dependent permutations), Round-1 IEAHF
ciphertexts differ in at most `2` pixels, so $\mathrm{NPCR} \le 2 / (4mn)$ ($\le 0.00305\%$ for
$256 \times 256$). -/
theorem ieahfRound_const_singlePixel_npcr_le {m n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin (2 * m) × Fin (2 * n))) (c : ZMod 256)
    {img₂ : GrayImage (2 * m) (2 * n)} (hdiff : hammingDist (constImage c) img₂ = 1) :
    npcr (ieahfRound σ₁ (constImage c)) (ieahfRound σ₂ img₂) ≤
      2 / (4 * (m : ℝ) * (n : ℝ)) := by
  have hdist : hammingDist (ieahfRound σ₁ (constImage c)) (ieahfRound σ₂ img₂) ≤ 2 := by
    have hperm : ieahfRound σ₁ (constImage c) = ieahfBlockDiffuse m n (constImage c) := by
      simp [ieahfRound]
    have hsub : hammingDist (ieahfRound σ₁ (constImage c)) (ieahfRound σ₂ img₂) =
        hammingWeight (ieahfBlockDiffuse m n (fun p ↦ imagePermute σ₂ img₂ p - c)) := by
      rw [hammingDist_eq_hammingWeight_sub, hperm, ieahfRound, Equiv.trans_apply]
      have hlin := ieahfBlockDiffuse_sub (imagePermute σ₂ img₂) (constImage c)
      simpa only [constImage_apply] using congrArg hammingWeight hlin.symm
    have hw_perm : hammingWeight (fun p ↦ imagePermute σ₂ img₂ p - c) =
        hammingDist (constImage c) img₂ := by
      have h1 : (fun p ↦ imagePermute σ₂ img₂ p - c) =
          imagePermute σ₂ (fun p ↦ img₂ p - c) := rfl
      rw [h1, hammingWeight_imagePermute, hammingDist_eq_hammingWeight_sub]
      simp only [constImage_apply]
    rw [hsub]
    calc hammingWeight (ieahfBlockDiffuse m n (fun p ↦ imagePermute σ₂ img₂ p - c))
        ≤ 2 * hammingWeight (fun p ↦ imagePermute σ₂ img₂ p - c) :=
          ieahfBlockDiffuse_hammingWeight_le _
      _ = 2 * hammingDist (constImage c) img₂ := by rw [hw_perm]
      _ = 2 := by rw [hdiff, mul_one]
  rw [npcr_eq_div]
  have hcard : (Fintype.card (Fin (2 * m) × Fin (2 * n)) : ℝ) = 4 * (m : ℝ) * (n : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdist) (by positivity)

end Papers.arxiv_2312_15280

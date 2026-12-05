module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Nokhwal, Manoj Chandrasekharan, Ankit
   Chaudhary, "Secure Information Embedding in Images with Hybrid Firefly Algorithm",
   arXiv:2312.13519, https://arxiv.org/abs/2312.13519. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13519.Metrics
public import Papers.arxiv_2312_13519.HybridFirefly

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-LSB Steganographic Embedding, Extraction, and Distortion Guarantees (§4.1–§4.2)

Formalizes the 8-bit 1-LSB pixel substitution embedding and extraction stages from Sections 4.1
and 4.2 (`sec:embedding`, `ssec:extration`, `main.tex:508-546`) of Sahil Nokhwal, Manoj
Chandrasekharan, and Ankit Chaudhary, *"Secure Information Embedding in Images with Hybrid
Firefly Algorithm"* (`arXiv:2312.13519`), strictly under standard Lean axioms.

## Main definitions

- `Pixel`, `Image8`, `Image8.toReal`: 8-bit pixels (`BitVec 8`), 2D `m × n` 8-bit images, and
  their real-valued intensity embeddings (`main.tex:514`).
- `extractLSB`, `embedLSB`: 1-LSB bit extraction and substitution on an 8-bit pixel
  (`main.tex:533`).
- `embedBits`, `extractBits`: image-level 1-LSB embedding and extraction along an injective
  pixel placement `order : Fin L ↪ Fin m × Fin n` (`main.tex:532-545`).
- `hammingLSBDist`: number of target pixels whose cover LSB differs from the payload bit.

## Main results

- `extractLSB_embedLSB`, `embedLSB_extractLSB`, `embedLSB_abs_diff_le_one`,
  `embedLSB_sq_error`: pixel-level round-trip exactness and `±1` distortion bound.
- `extractBits_embedBits`, `cipher_extract_embed_roundtrip`: exact bit-for-bit recovery of
  encrypted and decrypted payloads along a shared injective placement `order`.
- `capacity_le_pixels`: capacity bound `L ≤ m * n`.
- `literalSSE_embedBits_eq_hamming`, `literalSSE_embedBits_le_len`, `imageMSE_embedBits_le`,
  `imageMSE_embedBits_le_one`, `psnr_embedBits_ge`, `psnr_embedBits_8bit_gt_48`: exact SSE
  formula, MSE ≤ 1, and `PSNR > 48 dB` for 8-bit 1-LSB steganography.
- `nonvacuity_hfa_steganography_pipeline`: concrete non-degenerate joint witness inhabiting
  the full HFA + 1-LSB + SSIM/PSNR pipeline simultaneously.
-/

public section

namespace Papers.arxiv_2312_13519

/-- An 8-bit image pixel intensity (`0..255`, `main.tex:514`). -/
abbrev Pixel := BitVec 8

/-- A 2D `m × n` 8-bit image (`main.tex:514, 539`). -/
abbrev Image8 (m n : ℕ) := Fin m × Fin n → Pixel

/-- Real-valued pixel intensity view of an 8-bit image for MSE, PSNR, UQI, and SSIM. -/
def Image8.toReal {m n : ℕ} (img : Image8 m n) : Fin m × Fin n → ℝ :=
  fun p ↦ ((img p).toNat : ℝ)

/-- Coordinate evaluation of `Image8.toReal`. -/
theorem Image8.toReal_apply {m n : ℕ} (img : Image8 m n) (p : Fin m × Fin n) :
    img.toReal p = ((img p).toNat : ℝ) := by
  unfold Image8.toReal
  rfl

section PixelLSB

/-- Extract the least significant bit (1-LSB) of an 8-bit pixel (`main.tex:533`). -/
def extractLSB (p : Pixel) : Bool :=
  p.getLsbD 0

/-- Replace the least significant bit of an 8-bit pixel `p` with bit `b`, preserving bits 1..7
(`main.tex:533`). -/
def embedLSB (p : Pixel) (b : Bool) : Pixel :=
  BitVec.ofNat 8 ((p.toNat / 2) * 2 + if b then 1 else 0)

private theorem extractLSB_eq_decide_mod (p : Pixel) :
    extractLSB p = decide (p.toNat % 2 = 1) := by
  unfold extractLSB
  rw [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  cases h : p.toNat % 2 <;> simp

private theorem embedLSB_toNat (p : Pixel) (b : Bool) :
    (embedLSB p b).toNat = (p.toNat / 2) * 2 + if b then 1 else 0 := by
  unfold embedLSB
  rw [BitVec.toNat_ofNat]
  have hp : p.toNat < 256 := p.isLt
  cases b <;> simp <;> omega

/-- Extracting the 1-LSB immediately after `embedLSB p b` recovers `b`. -/
@[simp]
theorem extractLSB_embedLSB (p : Pixel) (b : Bool) :
    extractLSB (embedLSB p b) = b := by
  rw [extractLSB_eq_decide_mod, embedLSB_toNat]
  cases b <;> simp

/-- Re-embedding a pixel's own 1-LSB leaves the pixel unchanged. -/
@[simp]
theorem embedLSB_extractLSB (p : Pixel) :
    embedLSB p (extractLSB p) = p := by
  apply BitVec.eq_of_toNat_eq
  rw [embedLSB_toNat, extractLSB_eq_decide_mod]
  by_cases h : p.toNat % 2 = 1 <;> simp [h] <;> omega

/-- If `b` matches `extractLSB p`, `embedLSB p b` leaves `p` unchanged. -/
theorem embedLSB_eq_self_of_eq {p : Pixel} {b : Bool} (h : extractLSB p = b) :
    embedLSB p b = p := by
  rw [← h, embedLSB_extractLSB]

/-- Exact squared pixel error of 1-LSB substitution: `0` if the LSB already matches `b`,
otherwise `1`. -/
theorem embedLSB_sq_error (p : Pixel) (b : Bool) :
    ((p.toNat : ℝ) - ((embedLSB p b).toNat : ℝ)) ^ 2 =
      if extractLSB p = b then 0 else 1 := by
  rw [embedLSB_toNat, extractLSB_eq_decide_mod]
  by_cases hmod : p.toNat % 2 = 1
  · cases b
    · simp only [hmod, decide_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      have hcast : (p.toNat : ℝ) = ((p.toNat / 2 * 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show p.toNat = (p.toNat / 2) * 2 + 1 by omega)
      rw [hcast]
      ring
    · simp only [hmod, decide_true, ↓reduceIte]
      have hcast : (p.toNat : ℝ) = ((p.toNat / 2 * 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show p.toNat = (p.toNat / 2) * 2 + 1 by omega)
      rw [hcast]
      ring
  · cases b
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hcast : (p.toNat : ℝ) = ((p.toNat / 2 * 2 : ℕ) : ℝ) := by
        exact_mod_cast (show p.toNat = (p.toNat / 2) * 2 by omega)
      rw [hcast]
      ring
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcast : (p.toNat : ℝ) = ((p.toNat / 2 * 2 : ℕ) : ℝ) := by
        exact_mod_cast (show p.toNat = (p.toNat / 2) * 2 by omega)
      have hcast1 : ((p.toNat / 2 * 2 + 1 : ℕ) : ℝ) = ((p.toNat / 2 * 2 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast, hcast1]
      ring

/-- Every 1-LSB pixel substitution alters the pixel value by at most `1`. -/
theorem embedLSB_abs_diff_le_one (p : Pixel) (b : Bool) :
    |((embedLSB p b).toNat : ℝ) - (p.toNat : ℝ)| ≤ 1 := by
  have hsq : (((embedLSB p b).toNat : ℝ) - (p.toNat : ℝ)) ^ 2 ≤ 1 := by
    have h := embedLSB_sq_error p b
    have hsym : (((embedLSB p b).toNat : ℝ) - (p.toNat : ℝ)) ^ 2 =
        ((p.toNat : ℝ) - ((embedLSB p b).toNat : ℝ)) ^ 2 := by ring
    rw [hsym, h]
    split_ifs <;> norm_num
  nlinarith [sq_abs (((embedLSB p b).toNat : ℝ) - (p.toNat : ℝ)),
    abs_nonneg (((embedLSB p b).toNat : ℝ) - (p.toNat : ℝ))]

end PixelLSB

section ImageEmbedding

/-- Embed a bitstream `bits : Fin L → Bool` into `cover` via 1-LSB substitution at the distinct
pixel positions selected by `order : Fin L ↪ Fin m × Fin n` (`main.tex:532-533`). -/
def embedBits {m n L : ℕ} (cover : Image8 m n) (order : Fin L ↪ Fin m × Fin n)
    (bits : Fin L → Bool) : Image8 m n :=
  fun p ↦
    if h : ∃ k : Fin L, order k = p then
      embedLSB (cover p) (bits (Fin.find (fun k : Fin L ↦ order k = p) h))
    else
      cover p

/-- Extract `L` bits from a steganographic image along the placement sequence `order`
(`main.tex:543`). -/
def extractBits {m n L : ℕ} (stego : Image8 m n) (order : Fin L ↪ Fin m × Fin n) :
    Fin L → Bool :=
  fun k ↦ extractLSB (stego (order k))

/-- Number of embedded positions whose original cover LSB differs from the payload bit. -/
def hammingLSBDist {m n L : ℕ} (cover : Image8 m n) (order : Fin L ↪ Fin m × Fin n)
    (bits : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun k : Fin L ↦ extractLSB (cover (order k)) ≠ bits k)).card

/-- At selected position `order k`, `embedBits` substitutes bit `bits k` into the LSB. -/
theorem embedBits_apply_order {m n L : ℕ} (cover : Image8 m n)
    (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) (k : Fin L) :
    embedBits cover order bits (order k) = embedLSB (cover (order k)) (bits k) := by
  unfold embedBits
  split_ifs with h
  · have hspec : order (Fin.find (fun j : Fin L ↦ order j = order k) h) = order k :=
      Fin.find_spec h
    rw [order.injective hspec]
  · exact False.elim (h ⟨k, rfl⟩)

/-- Any pixel outside `Set.range order` is left completely unchanged by `embedBits`. -/
theorem embedBits_apply_not_mem_range {m n L : ℕ} (cover : Image8 m n)
    (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) {p : Fin m × Fin n}
    (hp : p ∉ Set.range order) :
    embedBits cover order bits p = cover p := by
  unfold embedBits
  split_ifs with h
  · exact False.elim (hp h)
  · rfl

/-- Exact lossless bit recovery: `extractBits` along the same injective placement `order`
recovers the embedded bitstream bit-for-bit (`main.tex:532-545`). -/
theorem extractBits_embedBits {m n L : ℕ} (cover : Image8 m n)
    (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) :
    extractBits (embedBits cover order bits) order = bits := by
  funext k
  unfold extractBits
  rw [embedBits_apply_order, extractLSB_embedLSB]

/-- End-to-end encryption + 1-LSB embedding + extraction + decryption round-trip for any
bijective cipher `cipher` (abstracting Blowfish in `main.tex:512, 544`). -/
theorem cipher_extract_embed_roundtrip {m n L : ℕ} (cover : Image8 m n)
    (order : Fin L ↪ Fin m × Fin n) (cipher : (Fin L → Bool) ≃ (Fin L → Bool))
    (msg : Fin L → Bool) :
    cipher.symm (extractBits (embedBits cover order (cipher msg)) order) = msg := by
  rw [extractBits_embedBits, cipher.symm_apply_apply]

/-- Capacity bound: an injective 1-LSB embedding into an `m × n` image carries at most `m * n`
bits. -/
theorem capacity_le_pixels {m n L : ℕ} (order : Fin L ↪ Fin m × Fin n) : L ≤ m * n := by
  have h := Fintype.card_le_of_injective order order.injective
  simpa [Fintype.card_prod] using h

/-- Exact literal SSE (Eq. 8) of 1-LSB embedding equals the Hamming distance between `bits` and
the original cover LSBs along `order`. -/
theorem literalSSE_embedBits_eq_hamming {m n L : ℕ} (cover : Image8 m n)
    (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) :
    literalSSE cover.toReal (embedBits cover order bits).toReal =
      (hammingLSBDist cover order bits : ℝ) := by
  rw [literalSSE_eq_sum_prod]
  let imgSet : Finset (Fin m × Fin n) := Finset.univ.map order
  have hzero : ∀ p ∈ Finset.univ, p ∉ imgSet →
      (cover.toReal p - (embedBits cover order bits).toReal p) ^ 2 = 0 := by
    intro p _ hp
    have hnot : p ∉ Set.range order := by
      rintro ⟨k, rfl⟩
      exact hp (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    rw [Image8.toReal_apply, Image8.toReal_apply, embedBits_apply_not_mem_range _ _ _ hnot,
      sub_self, sq, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ imgSet) hzero, Finset.sum_map]
  have hterm :
      ∑ k : Fin L, (cover.toReal (order k) - (embedBits cover order bits).toReal (order k)) ^ 2 =
        ∑ k : Fin L, if extractLSB (cover (order k)) = bits k then (0 : ℝ) else 1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Image8.toReal_apply, Image8.toReal_apply, embedBits_apply_order]
    exact embedLSB_sq_error (cover (order k)) (bits k)
  rw [hterm]
  unfold hammingLSBDist
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : extractLSB (cover (order k)) = bits k <;> simp [h]

/-- Literal SSE (Eq. 8) of 1-LSB embedding is bounded above by the payload length `L`. -/
theorem literalSSE_embedBits_le_len {m n L : ℕ} (cover : Image8 m n)
    (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) :
    literalSSE cover.toReal (embedBits cover order bits).toReal ≤ (L : ℝ) := by
  rw [literalSSE_embedBits_eq_hamming]
  have hcard : hammingLSBDist cover order bits ≤ L := by
    unfold hammingLSBDist
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hcard

/-- Normalized `imageMSE` of 1-LSB embedding is at most `L / (m * n)`. -/
theorem imageMSE_embedBits_le {m n L : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cover : Image8 m n) (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) :
    imageMSE cover.toReal (embedBits cover order bits).toReal ≤ (L : ℝ) / (m * n : ℝ) := by
  have hmn : (0 : ℝ) < (m * n : ℝ) := by positivity
  rw [le_div_iff₀ hmn, mul_comm, ← literalSSE_eq_mul_imageMSE hm hn]
  exact literalSSE_embedBits_le_len cover order bits

/-- Normalized `imageMSE` of 1-LSB embedding is always at most `1`. -/
theorem imageMSE_embedBits_le_one {m n L : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cover : Image8 m n) (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool) :
    imageMSE cover.toReal (embedBits cover order bits).toReal ≤ 1 := by
  have h1 := imageMSE_embedBits_le hm hn cover order bits
  have hcap : (L : ℝ) ≤ (m * n : ℝ) := by exact_mod_cast capacity_le_pixels order
  have hmn : (0 : ℝ) < (m * n : ℝ) := by positivity
  exact h1.trans ((div_le_one hmn).mpr hcap)

/-- Whenever 1-LSB embedding alters at least one pixel, normalized PSNR is at least
`20 * log₁₀(MAX_C)`. -/
theorem psnr_embedBits_ge {m n L : ℕ} (hm : 0 < m) (hn : 0 < n) {maxC : ℝ}
    (cover : Image8 m n) (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool)
    (hpos : 0 < imageMSE cover.toReal (embedBits cover order bits).toReal) :
    20 * Real.logb 10 maxC ≤
      psnr maxC (imageMSE cover.toReal (embedBits cover order bits).toReal) :=
  psnr_ge_of_mse_le_one hpos (imageMSE_embedBits_le_one hm hn cover order bits)

/-- Quantitative 8-bit 1-LSB distortion guarantee: for `MAX_C = 255` and any non-identical
1-LSB stego image, normalized PSNR strictly exceeds `48 dB`. -/
theorem psnr_embedBits_8bit_gt_48 {m n L : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cover : Image8 m n) (order : Fin L ↪ Fin m × Fin n) (bits : Fin L → Bool)
    (hpos : 0 < imageMSE cover.toReal (embedBits cover order bits).toReal) :
    48 < psnr 255 (imageMSE cover.toReal (embedBits cover order bits).toReal) := by
  have hge := psnr_embedBits_ge hm hn (maxC := 255) cover order bits hpos
  have hpow : (10 : ℝ) ^ (12 : ℕ) < (255 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog : (12 : ℝ) < 5 * Real.logb 10 255 := by
    have hlt := Real.logb_lt_logb (b := 10) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt
    norm_num at hlt
    linarith
  linarith

end ImageEmbedding

section NonVacuity

/-- Concrete non-degenerate joint witness simultaneously inhabiting the HFA state, Firefly/DE
parameters, non-constant 2×2 8-bit cover image, 2-bit 1-LSB embedding/extraction, SSIM, PSNR,
and elitist HFA global-best monotonicity. -/
theorem nonvacuity_hfa_steganography_pipeline :
    ∃ (cover : Image8 2 2) (order : Fin 2 ↪ Fin 2 × Fin 2) (msg : Fin 2 → Bool)
      (faP : FireflyParams) (deP : DEParams)
      (s : HFAState 2 2 2) (inp : HFAStepInput 2 2 2)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      extractBits (embedBits cover order msg) order = msg ∧
      0 < imageMSE cover.toReal (embedBits cover order msg).toReal ∧
      48 < psnr 255 (imageMSE cover.toReal (embedBits cover order msg).toReal) ∧
      (-1 < ssim 6.5025 58.5225 (embedBits cover order msg).toReal cover.toReal ∧
        ssim 6.5025 58.5225 (embedBits cover order msg).toReal cover.toReal ≤ 1) ∧
      f (hfaStep f faP deP inp s).globalBest ≤ f s.globalBest := by
  let cover : Image8 2 2 := fun p ↦
    match p with
    | (0, 0) => BitVec.ofNat 8 100
    | (0, 1) => BitVec.ofNat 8 150
    | (1, 0) => BitVec.ofNat 8 200
    | (1, 1) => BitVec.ofNat 8 250
  let order : Fin 2 ↪ Fin 2 × Fin 2 :=
    ⟨fun k ↦ (k, k), fun a b hab ↦ (Prod.mk.inj hab).1⟩
  let msg : Fin 2 → Bool := fun k ↦ k = 0
  let faP : FireflyParams := ⟨1, 1 / 4, 1 / 5⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let s : HFAState 2 2 2 := ⟨fun _ ↦ x₀, fun _ ↦ x₁, x₀⟩
  let inp : HFAStepInput 2 2 2 :=
    ⟨fun _ _ ↦ 0, fun _ ↦ (0, 0, 1), fun _ _ ↦ 1 / 2, fun _ ↦ 0, Equiv.refl _⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hmse_pos : 0 < imageMSE cover.toReal (embedBits cover order msg).toReal := by
    have hne : cover.toReal ≠ (embedBits cover order msg).toReal := by
      intro heq
      have h0 := congrFun heq (0, 0)
      have hord : order 0 = (0, 0) := rfl
      rw [← hord, Image8.toReal_apply, Image8.toReal_apply, embedBits_apply_order] at h0
      have hlsb : extractLSB (cover (0, 0)) = false := by
        unfold extractLSB cover
        decide
      have hbit : msg 0 = true := rfl
      have h1 : extractLSB (embedLSB (cover (0, 0)) (msg 0)) = true := by
        rw [extractLSB_embedLSB, hbit]
      have h2 : (cover (0, 0)).toNat = (embedLSB (cover (0, 0)) (msg 0)).toNat := by
        exact_mod_cast h0
      have h3 : cover (0, 0) = embedLSB (cover (0, 0)) (msg 0) := BitVec.eq_of_toNat_eq h2
      rw [← h3, hlsb] at h1
      cases h1
    have hne0 : imageMSE cover.toReal (embedBits cover order msg).toReal ≠ 0 := by
      intro h0
      exact hne ((imageMSE_eq_zero_iff (by norm_num) (by norm_num) _ _).mp h0)
    exact lt_of_le_of_ne (imageMSE_nonneg _ _) (Ne.symm hne0)
  refine ⟨cover, order, msg, faP, defaultDEParams, s, inp, f,
    extractBits_embedBits cover order msg,
    hmse_pos,
    psnr_embedBits_8bit_gt_48 (by norm_num) (by norm_num) cover order msg hmse_pos,
    ssim_mem_Ioc (by norm_num) (by norm_num) _ _,
    hfaStep_globalBest_le f faP defaultDEParams inp s⟩

end NonVacuity

end Papers.arxiv_2312_13519

end

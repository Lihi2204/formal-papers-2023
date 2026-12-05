module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang, Ru
   Huang, "Falcon: Accelerating Homomorphically Encrypted Convolutions for Efficient Private
   Mobile Network Inference", arXiv:2308.13189, https://arxiv.org/abs/2308.13189. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Falcon: Core Convolution, Protocol, and Channel Packing Definitions

Core mathematical definitions for the Lean 4 formalization of
Tianshi Xu, Meng Li, Runsheng Wang, and Ru Huang, *"Falcon: Accelerating Homomorphically
Encrypted Convolutions for Efficient Private Mobile Network Inference"* (`arXiv:2308.13189`,
compiled `main.tex`).

## Main definitions

* `Papers.arxiv_2308_13189.ConvDims`: valid 2D strided convolution spatial geometry
  (`H, W, R, s, H', W'`, Section 2.2, `main.tex:254-286`).
* `Papers.arxiv_2308_13189.stdConv`, `Papers.arxiv_2308_13189.dwConv`,
  `Papers.arxiv_2308_13189.groupConv`: 2D standard, depthwise, and group convolutions over any
  commutative ring (Sections 2.2, 2.4, 4.4).
* `Papers.arxiv_2308_13189.im2colInput`, `Papers.arxiv_2308_13189.im2colWeight`,
  `Papers.arxiv_2308_13189.padDepthwiseFilter`: `im2col` matrix-multiplication representation
  (`main.tex:275-278`) and zero-channel padding restoring depthwise to standard convolution
  (`main.tex:600-601`).
* `Papers.arxiv_2308_13189.LinearHE`, `Papers.arxiv_2308_13189.twoPartyLinear`: algebraic
  specification of linearly homomorphic encryption and the additive secret-sharing 2PC linear
  layer protocol (Section 2.3, `main.tex:288-311`).
* `Papers.arxiv_2308_13189.paddedFilter`, `Papers.arxiv_2308_13189.IsValidChannelPacking`,
  `Papers.arxiv_2308_13189.falconOffset`, `Papers.arxiv_2308_13189.falconPackedSlots`,
  `Papers.arxiv_2308_13189.sliceOffset`: Problem 4.1 (`\label{problem:gp}`, `main.tex:700-715`)
  and Falcon's closed-form channel offsets (`main.tex:838-844, 855-864, 872`).

## Main results

* `Papers.arxiv_2308_13189.stdConv_eq_im2col_mul`: 2D standard convolution equals matrix
  multiplication after `im2col` (`main.tex:275-278`).
* `Papers.arxiv_2308_13189.stdConv_padDepthwiseFilter`: zero-padded standard convolution agrees
  with depthwise convolution (`main.tex:600-601`).
* `Papers.arxiv_2308_13189.groupConv_one_eq_dwConv`: group convolution with group size `G = 1`
  reduces to depthwise convolution (`main.tex:279-280, 334-335`).
* `Papers.arxiv_2308_13189.twoPartyLinear_correct`: additive secret-sharing + linearly HE
  protocol reconstructs `(xS + xC) * w` (`main.tex:294-311`).
* `Papers.arxiv_2308_13189.two_mul_falconPackedSlots`: closed-form slot identity
  `2 * falconPackedSlots Cx Cw = Cw * (Cx + 2) - 2` (`main.tex:872, 927`).
-/

public section

namespace Papers.arxiv_2308_13189

/-! ### 1. Spatial Convolution Geometry and 2D Convolutions (Sections 2.2, 2.4) -/

/-- Valid 2D strided convolution spatial parameters `(H, W, R, s, H', W')`:
input height `H`, input width `W`, square kernel size `R ≥ 1`, positive stride `s ≥ 1`,
and output dimensions `H', W'` such that every output coordinate accesses in-bounds input pixels.
Matches Section 2.2 (`main.tex:254-286`). -/
@[ext]
structure ConvDims where
  /-- Input feature-map height `H`. -/
  H : ℕ
  /-- Input feature-map width `W`. -/
  W : ℕ
  /-- Square convolution kernel size `R` (denoted `h` in `main.tex:838`). -/
  R : ℕ
  /-- Convolution stride `s`. -/
  s : ℕ
  /-- Output feature-map height `H'`. -/
  H' : ℕ
  /-- Output feature-map width `W'`. -/
  W' : ℕ
  /-- The kernel size is positive (`R ≥ 1`). -/
  hR_pos : 0 < R
  /-- The stride is positive (`s ≥ 1`). -/
  hs_pos : 0 < s
  /-- The kernel fits vertically inside the input (`R ≤ H`). -/
  hRH : R ≤ H
  /-- The kernel fits horizontally inside the input (`R ≤ W`). -/
  hRW : R ≤ W
  /-- Every output row window `[i' * s, i' * s + R)` stays within `[0, H)`. -/
  hH'_valid : ∀ i' : Fin H', i'.val * s + R ≤ H
  /-- Every output column window `[j' * s, j' * s + R)` stays within `[0, W)`. -/
  hW'_valid : ∀ j' : Fin W', j'.val * s + R ≤ W

namespace ConvDims

/-- Input spatial area `H * W` of a single channel. -/
@[expose] def area (d : ConvDims) : ℕ := d.H * d.W

/-- Intra-channel kernel reversal offset `O = W * (R - 1) + (R - 1)` (`main.tex:838`). -/
@[expose] def kernelOffset (d : ConvDims) : ℕ := d.W * (d.R - 1) + (d.R - 1)

/-- The input height `H` is positive. -/
theorem hH_pos (d : ConvDims) : 0 < d.H := lt_of_lt_of_le d.hR_pos d.hRH

/-- The input width `W` is positive. -/
theorem hW_pos (d : ConvDims) : 0 < d.W := lt_of_lt_of_le d.hR_pos d.hRW

/-- The single-channel input spatial area `H * W` is positive. -/
theorem area_pos (d : ConvDims) : 0 < d.area := Nat.mul_pos d.hH_pos d.hW_pos

/-- The kernel reversal offset `O = W * (R - 1) + (R - 1)` is strictly less than `H * W`. -/
theorem kernelOffset_lt_area (d : ConvDims) : d.kernelOffset < d.area := by
  have h2 : d.R - 1 < d.W := by have := d.hR_pos; have := d.hRW; omega
  have h3 : d.W * (d.R - 1) + (d.R - 1) < d.W * (d.R - 1) + d.W := Nat.add_lt_add_left h2 _
  have h4 : d.W * (d.R - 1) + d.W = d.W * d.R := by
    have : d.R - 1 + 1 = d.R := Nat.sub_add_cancel d.hR_pos
    calc
      d.W * (d.R - 1) + d.W = d.W * (d.R - 1 + 1) := by ring
      _ = d.W * d.R := by rw [this]
  have h5 : d.W * d.R ≤ d.W * d.H := Nat.mul_le_mul_left d.W d.hRH
  calc
    d.kernelOffset = d.W * (d.R - 1) + (d.R - 1) := rfl
    _ < d.W * (d.R - 1) + d.W := h3
    _ = d.W * d.R := h4
    _ ≤ d.W * d.H := h5
    _ = d.area := Nat.mul_comm d.W d.H

/-- Every flattened kernel index `l * W + l'` is bounded above by `O = d.kernelOffset`. -/
theorem kernel_index_le_offset (d : ConvDims) (l : Fin d.R) (l' : Fin d.R) :
    l.val * d.W + l'.val ≤ d.kernelOffset := by
  have hl : l.val ≤ d.R - 1 := by omega
  have hl' : l'.val ≤ d.R - 1 := by omega
  have hmul : l.val * d.W ≤ (d.R - 1) * d.W := Nat.mul_le_mul_right d.W hl
  calc
    l.val * d.W + l'.val ≤ (d.R - 1) * d.W + (d.R - 1) := Nat.add_le_add hmul hl'
    _ = d.kernelOffset := by simp only [kernelOffset, mul_comm]

/-- Every output extraction spatial index `O + i' * s * W + j' * s` lies strictly below `H * W`. -/
theorem output_spatial_lt_area (d : ConvDims) (i' : Fin d.H') (j' : Fin d.W') :
    d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s < d.area := by
  have hi : i'.val * d.s + d.R ≤ d.H := d.hH'_valid i'
  have hj : j'.val * d.s + d.R ≤ d.W := d.hW'_valid j'
  have hR : 1 ≤ d.R := d.hR_pos
  have hi' : i'.val * d.s + (d.R - 1) ≤ d.H - 1 := by omega
  have hj' : j'.val * d.s + (d.R - 1) < d.W := by omega
  have h1 : (i'.val * d.s + (d.R - 1)) * d.W ≤ (d.H - 1) * d.W := Nat.mul_le_mul_right d.W hi'
  have h2 : (d.H - 1) * d.W + d.W = d.H * d.W := by
    have hH : 1 ≤ d.H := d.hH_pos
    calc
      (d.H - 1) * d.W + d.W = (d.H - 1 + 1) * d.W := by ring
      _ = d.H * d.W := by rw [Nat.sub_add_cancel hH]
  calc
    d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s
        = (i'.val * d.s + (d.R - 1)) * d.W + (j'.val * d.s + (d.R - 1)) := by
          simp only [kernelOffset]; ring
    _ < (i'.val * d.s + (d.R - 1)) * d.W + d.W := Nat.add_lt_add_left hj' _
    _ ≤ (d.H - 1) * d.W + d.W := Nat.add_le_add_right h1 d.W
    _ = d.area := h2

/-- Row index `i' * s + l` inside `Fin d.H`. -/
@[expose] def inRow (d : ConvDims) (i' : Fin d.H') (l : Fin d.R) : Fin d.H :=
  ⟨i'.val * d.s + l.val, by have := d.hH'_valid i'; omega⟩

/-- Column index `j' * s + l'` inside `Fin d.W`. -/
@[expose] def inCol (d : ConvDims) (j' : Fin d.W') (l' : Fin d.R) : Fin d.W :=
  ⟨j'.val * d.s + l'.val, by have := d.hW'_valid j'; omega⟩

@[simp]
theorem inRow_val (d : ConvDims) (i' : Fin d.H') (l : Fin d.R) :
    (d.inRow i' l).val = i'.val * d.s + l.val := rfl

@[simp]
theorem inCol_val (d : ConvDims) (j' : Fin d.W') (l' : Fin d.R) :
    (d.inCol j' l').val = j'.val * d.s + l'.val := rfl

end ConvDims

/-- Standard 2D multi-channel convolution (`main.tex:271-278, 326-330`):
`(stdConv d X W) k i' j' = ∑ c, ∑ l, ∑ l', X c (i'*s + l) (j'*s + l') * W k c l l'`. -/
def stdConv {R : Type*} [CommRing R] {C K : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin K → Fin C → Fin d.R → Fin d.R → R) :
    Fin K → Fin d.H' → Fin d.W' → R :=
  fun k i' j' ↦
    ∑ c : Fin C, ∑ l : Fin d.R, ∑ l' : Fin d.R,
      X c (d.inRow i' l) (d.inCol j' l') * W k c l l'

/-- Depthwise 2D convolution (`main.tex:279-283, 334-335`):
a single `R × R` filter `W c` is convolved independently with input channel `X c`. -/
def dwConv {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R) :
    Fin C → Fin d.H' → Fin d.W' → R :=
  fun k i' j' ↦
    ∑ l : Fin d.R, ∑ l' : Fin d.R,
      X k (d.inRow i' l) (d.inCol j' l') * W k l l'

/-- Group 2D convolution with `M` mutually exclusive groups of `G` input and `G` output channels
(`C = K = M * G`, Sections 2.4 & 4.4, `main.tex:278-280, 331-335, 938-947`).
Output channel `(g, r)` convolves the `G` input channels of group `g` with filter `(g, r)`. -/
def groupConv {R : Type*} [CommRing R] {M G : ℕ} (d : ConvDims)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R) :
    Fin M → Fin G → Fin d.H' → Fin d.W' → R :=
  fun g r i' j' ↦
    ∑ c : Fin G, ∑ l : Fin d.R, ∑ l' : Fin d.R,
      X g c (d.inRow i' l) (d.inCol j' l') * W g r c l l'

/-- Pointwise evaluation formula for `dwConv`. -/
theorem dwConv_apply {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R)
    (k : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    dwConv d X W k i' j' =
      ∑ l : Fin d.R, ∑ l' : Fin d.R, X k (d.inRow i' l) (d.inCol j' l') * W k l l' := by rfl

/-- Pointwise evaluation formula for `groupConv`. -/
theorem groupConv_apply {R : Type*} [CommRing R] {M G : ℕ} (d : ConvDims)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R)
    (g : Fin M) (r : Fin G) (i' : Fin d.H') (j' : Fin d.W') :
    groupConv d X W g r i' j' =
      ∑ c : Fin G, ∑ l : Fin d.R, ∑ l' : Fin d.R,
        X g c (d.inRow i' l) (d.inCol j' l') * W g r c l l' := by rfl

/-- Zero-channel padding of a depthwise weight tensor `W` into a standard `C × C × R × R`
weight tensor (`main.tex:600-601, 683`): off-diagonal channels `k ≠ c` are zero. -/
def padDepthwiseFilter {R : Type*} [Zero R] {C : ℕ} {d : ConvDims}
    (W : Fin C → Fin d.R → Fin d.R → R) :
    Fin C → Fin C → Fin d.R → Fin d.R → R :=
  fun k c l l' ↦ if k = c then W k l l' else 0

/-- Converting a depthwise convolution back to a standard convolution via zero-channel padding
preserves exact output values (`main.tex:600-601`). -/
theorem stdConv_padDepthwiseFilter {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R) :
    stdConv d X (padDepthwiseFilter W) = dwConv d X W := by
  funext k i' j'
  simp only [stdConv, dwConv, padDepthwiseFilter]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
  · intro c _ hck
    have hkc : k ≠ c := hck.symm
    simp only [hkc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Group convolution with group size `G = 1` reduces identically to depthwise convolution
(`main.tex:279-280, 334-335`). -/
theorem groupConv_one_eq_dwConv {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R)
    (k : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    groupConv (G := 1) d (fun c _ ↦ X c) (fun c _ _ ↦ W c) k 0 i' j' =
      dwConv d X W k i' j' := by
  simp only [groupConv, dwConv, Fin.sum_univ_one]

/-- `im2col` input matrix `X' ∈ R^{(H' × W') × (C × R × R)}` (`main.tex:275-278`). -/
def im2colInput {R : Type*} {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R) :
    Matrix (Fin d.H' × Fin d.W') (Fin C × Fin d.R × Fin d.R) R :=
  Matrix.of fun ij cll ↦ X cll.1 (d.inRow ij.1 cll.2.1) (d.inCol ij.2 cll.2.2)

/-- `im2col` weight matrix `W' ∈ R^{(C × R × R) × K}` (`main.tex:275-278`). -/
def im2colWeight {R : Type*} {C K : ℕ} (d : ConvDims)
    (W : Fin K → Fin C → Fin d.R → Fin d.R → R) :
    Matrix (Fin C × Fin d.R × Fin d.R) (Fin K) R :=
  Matrix.of fun cll k ↦ W k cll.1 cll.2.1 cll.2.2

/-- Standard 2D convolution is computed identically by matrix multiplication after `im2col`
(`main.tex:275-278`). -/
theorem stdConv_eq_im2col_mul {R : Type*} [CommRing R] {C K : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin K → Fin C → Fin d.R → Fin d.R → R)
    (k : Fin K) (i' : Fin d.H') (j' : Fin d.W') :
    (im2colInput d X * im2colWeight d W) (i', j') k = stdConv d X W k i' j' := by
  simp only [Matrix.mul_apply, im2colInput, im2colWeight, Matrix.of_apply, stdConv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-! ### 2. Additive Secret Sharing and HE-Based 2PC Linear Protocol (Section 2.3) -/

/-- Algebraic specification of a linearly homomorphic encryption interface over a plaintext ring
`P` and ciphertext type `CT`, supporting ciphertext-plaintext addition `⊞`, subtraction `⊟`, and
multiplication `⊠` (`main.tex:249-252, 301-311`). -/
structure LinearHE (P CT : Type*) [CommRing P] where
  /-- Encryption of a plaintext element. -/
  enc : P → CT
  /-- Decryption of a ciphertext element. -/
  dec : CT → P
  /-- Homomorphic addition of a ciphertext and a plaintext (`⊞`). -/
  addPlain : CT → P → CT
  /-- Homomorphic subtraction of a plaintext from a ciphertext (`⊟`). -/
  subPlain : CT → P → CT
  /-- Homomorphic multiplication of a ciphertext by a plaintext (`⊠`). -/
  mulPlain : CT → P → CT
  /-- Decryption inverts encryption. -/
  dec_enc : ∀ x, dec (enc x) = x
  /-- Homomorphic plaintext addition correctness. -/
  dec_addPlain : ∀ c p, dec (addPlain c p) = dec c + p
  /-- Homomorphic plaintext subtraction correctness. -/
  dec_subPlain : ∀ c p, dec (subPlain c p) = dec c - p
  /-- Homomorphic plaintext multiplication correctness. -/
  dec_mulPlain : ∀ c p, dec (mulPlain c p) = dec c * p

/-- Two-party HE-based linear layer evaluation (`main.tex:307-311`):
given additive input shares `(xS, xC)`, server weight `w`, and server blinding mask `s`,
returns the server share `yS = s` and client share `yC = Dec(((Enc(xC) ⊞ xS) ⊠ w) ⊟ s)`. -/
def twoPartyLinear {P CT : Type*} [CommRing P] (he : LinearHE P CT)
    (xS xC w s : P) : P × P :=
  let ctY := he.mulPlain (he.addPlain (he.enc xC) xS) w
  let ctOut := he.subPlain ctY s
  (s, he.dec ctOut)

/-- Correctness of the HE-based 2PC linear layer protocol (`main.tex:307-311`):
the output additive shares `(yS, yC)` reconstruct `(xS + xC) * w`. -/
theorem twoPartyLinear_correct {P CT : Type*} [CommRing P] (he : LinearHE P CT)
    (xS xC w s : P) :
    (twoPartyLinear he xS xC w s).1 + (twoPartyLinear he xS xC w s).2 = (xS + xC) * w := by
  simp only [twoPartyLinear, he.dec_subPlain, he.dec_mulPlain, he.dec_addPlain, he.dec_enc]
  ring

/-! ### 3. Problem 4.1 (`problem:gp`) and Falcon Channel Offsets (Section 4.2) -/

/-- The `i`-th zero-padded depthwise filter channel pattern `0^(C-1-i) W_i 0^(i)`
(`main.tex:700-702`), represented over `Option (Fin C)` where `none` is a zero channel and
`some i` is the non-zero filter channel `W_i`. -/
@[expose] def paddedFilter (C : ℕ) (i : Fin C) : List (Option (Fin C)) :=
  List.replicate (C - 1 - i.val) none ++ [some i] ++ List.replicate i.val none

/-- Every zero-padded filter pattern `paddedFilter C i` has length `C`. -/
theorem paddedFilter_length (C : ℕ) (i : Fin C) : (paddedFilter C i).length = C := by
  simp only [paddedFilter, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- Cons-form decomposition of `paddedFilter C i` into leading zeros, `some i`, and trailing
zeros. -/
theorem paddedFilter_eq_replicate_cons (C : ℕ) (i : Fin C) :
    paddedFilter C i =
      List.replicate (C - 1 - i.val) none ++ some i :: List.replicate i.val none := by
  simp [paddedFilter]

/-- Reversed form of `paddedFilter C i` (swapping leading and trailing zero counts). -/
theorem paddedFilter_reverse (C : ℕ) (i : Fin C) :
    (paddedFilter C i).reverse =
      List.replicate i.val none ++ some i :: List.replicate (C - 1 - i.val) none := by
  simp [paddedFilter, List.reverse_append, List.reverse_replicate]

/-- Elementwise characterization of `paddedFilter C i`: slot `k < C` equals `some i` if and only
if `k = C - 1 - i`, and `none` otherwise. -/
theorem paddedFilter_getElem (C : ℕ) (i : Fin C) (k : ℕ) (hk : k < (paddedFilter C i).length) :
    (paddedFilter C i)[k] = if k = C - 1 - i.val then some i else none := by
  have hkC : k < C := by rwa [paddedFilter_length] at hk
  simp only [paddedFilter]
  by_cases hlt : k < C - 1 - i.val
  · have hne : k ≠ C - 1 - i.val := by omega
    simp only [hne, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  · by_cases heq : k = C - 1 - i.val
    · simp only [heq, ↓reduceIte]
      rw [List.getElem_append_left (by simp)]
      rw [List.getElem_append_right (by simp)]
      simp
    · simp only [heq, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp

/-- Feasibility predicate for Problem 4.1 (`\label{problem:gp}`, `main.tex:708-715`):
a channel packing `P` is valid for `C` depthwise filters if every padded filter pattern
`paddedFilter C i` appears as a contiguous substring (`List.IsInfix`, `<:+:`) of `P`. -/
def IsValidChannelPacking (C : ℕ) (P : List (Option (Fin C))) : Prop :=
  ∀ i : Fin C, paddedFilter C i <:+: P

/-- Characterization of `IsValidChannelPacking`. -/
theorem isValidChannelPacking_iff (C : ℕ) (P : List (Option (Fin C))) :
    IsValidChannelPacking C P ↔ ∀ i : Fin C, paddedFilter C i <:+: P := by
  rfl

/-- Falcon's closed-form channel-level offset function `offset(c')` (`main.tex:838-844`):
for `c' ≥ Cw / 2`, `offset(c') = (Cx + 2) * (Cw - 1 - c')`;
for `c' < Cw / 2`, `offset(c') = Cx + c' * (Cx + 1)`. -/
@[expose] def falconOffset (Cx Cw c' : ℕ) : ℕ :=
  if Cw / 2 ≤ c' then (Cx + 2) * (Cw - 1 - c')
  else Cx + c' * (Cx + 1)

/-- Upper-half branch of `falconOffset` (`c' ≥ Cw / 2`). -/
theorem falconOffset_of_ge {Cx Cw c' : ℕ} (h : Cw / 2 ≤ c') :
    falconOffset Cx Cw c' = (Cx + 2) * (Cw - 1 - c') := by
  simp only [falconOffset, h, ↓reduceIte]

/-- Lower-half branch of `falconOffset` (`c' < Cw / 2`). -/
theorem falconOffset_of_lt {Cx Cw c' : ℕ} (h : c' < Cw / 2) :
    falconOffset Cx Cw c' = Cx + c' * (Cx + 1) := by
  have hnot : ¬ Cw / 2 ≤ c' := Nat.not_le.mpr h
  simp only [falconOffset, hnot, ↓reduceIte]

/-- Number of channel slots occupied by Falcon's zero-aware greedy packing of `Cw` filters
with `Cx` input channels per input polynomial (`main.tex:872`):
`Cx + 1 + (Cw / 2 - 1) * (Cx + 2)`. -/
@[expose] def falconPackedSlots (Cx Cw : ℕ) : ℕ :=
  Cx + 1 + (Cw / 2 - 1) * (Cx + 2)

/-- `falconPackedSlots Cx Cw` is always positive. -/
theorem falconPackedSlots_pos (Cx Cw : ℕ) : 0 < falconPackedSlots Cx Cw := by
  simp [falconPackedSlots]

/-- `falconPackedSlots Cx Cw` always contains at least `Cx` channel slots. -/
theorem le_falconPackedSlots (Cx Cw : ℕ) : Cx ≤ falconPackedSlots Cx Cw := by
  simp only [falconPackedSlots]
  omega

/-- Evaluation of `falconPackedSlots Cx Cw` for even `Cw = m + m`. -/
theorem falconPackedSlots_even (Cx m : ℕ) :
    falconPackedSlots Cx (m + m) = Cx + 1 + (m - 1) * (Cx + 2) := by
  have hhalf : (m + m) / 2 = m := by omega
  simp only [falconPackedSlots, hhalf]

/-- Exact closed-form algebraic identity `2 * falconPackedSlots Cx Cw = Cw * (Cx + 2) - 2`
for even `Cw ≥ 2` (`main.tex:872, 927`). -/
theorem two_mul_falconPackedSlots {Cx Cw : ℕ} (heven : Even Cw) (hCw : 2 ≤ Cw) :
    2 * falconPackedSlots Cx Cw = Cw * (Cx + 2) - 2 := by
  rcases heven with ⟨m, rfl⟩
  cases m with
  | zero => omega
  | succ k =>
    rw [falconPackedSlots_even, Nat.add_sub_cancel]
    have hlin : 2 * (Cx + 1 + k * (Cx + 2)) + 2 = (k + 1 + (k + 1)) * (Cx + 2) := by ring
    omega

/-- Exact channel-slot span identity `2 * falconPackedSlots Cx Cw + 2 = Cw * (Cx + 2)`
for even `Cw ≥ 2`. -/
theorem two_mul_falconPackedSlots_add_two {Cx Cw : ℕ} (heven : Even Cw) (hCw : 2 ≤ Cw) :
    2 * falconPackedSlots Cx Cw + 2 = Cw * (Cx + 2) := by
  have h := two_mul_falconPackedSlots (Cx := Cx) heven hCw
  have hge : 2 ≤ Cw * (Cx + 2) := by
    have : 2 * 2 ≤ Cw * (Cx + 2) := Nat.mul_le_mul hCw (by omega)
    omega
  omega

/-- Relative channel offset for multi-polynomial slicing (`Cx = k * Cw`, `main.tex:855-864`):
slice `p` removes the `(Cx + 2) * (p * (Cw / 2))` leading zero channels from the full
`Cx`-channel packing `falconOffset Cx Cx`. -/
@[expose] def sliceOffset (Cx Cw p c' : ℕ) : ℕ :=
  falconOffset Cx Cx c' - (Cx + 2) * (p * (Cw / 2))

/-- Additive shift-recovery identity for `sliceOffset` when the leading-zero shift does not exceed
`falconOffset Cx Cx c'`. -/
theorem sliceOffset_add_shift_of_le {Cx Cw p c' : ℕ}
    (h : (Cx + 2) * (p * (Cw / 2)) ≤ falconOffset Cx Cx c') :
    (Cx + 2) * (p * (Cw / 2)) + sliceOffset Cx Cw p c' = falconOffset Cx Cx c' := by
  simp only [sliceOffset]
  omega

/-- Pair index `t ∈ [0, Cx / 2)` of channel `c' < Cx` in Falcon's symmetric pairing
`(Cx - 1 - t, t)` (`main.tex:818-819`). -/
@[expose] def pairIndex (Cx c' : ℕ) : ℕ :=
  if Cx / 2 ≤ c' then Cx - 1 - c' else c'

/-- Upper-half branch of `pairIndex`. -/
theorem pairIndex_of_ge {Cx c' : ℕ} (h : Cx / 2 ≤ c') : pairIndex Cx c' = Cx - 1 - c' := by
  simp only [pairIndex, h, ↓reduceIte]

/-- Lower-half branch of `pairIndex`. -/
theorem pairIndex_of_lt {Cx c' : ℕ} (h : c' < Cx / 2) : pairIndex Cx c' = c' := by
  have hnot : ¬ Cx / 2 ≤ c' := Nat.not_le.mpr h
  simp only [pairIndex, hnot, ↓reduceIte]

/-- Slice index `p ∈ [0, k)` owning channel `c' < Cx` when `Cx = k * Cw` (`main.tex:855-864`). -/
@[expose] def sliceOf (Cx Cw c' : ℕ) : ℕ :=
  pairIndex Cx c' / (Cw / 2)

/-- Evaluation of `sliceOf Cx Cw c'` for even `Cw = m + m`. -/
theorem sliceOf_even (Cx m c' : ℕ) : sliceOf Cx (m + m) c' = pairIndex Cx c' / m := by
  have hhalf : (m + m) / 2 = m := by omega
  simp only [sliceOf, hhalf]

end Papers.arxiv_2308_13189

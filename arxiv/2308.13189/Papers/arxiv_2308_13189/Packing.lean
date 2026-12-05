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

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2308_13189.Defs
public import Papers.arxiv_2308_13189.Superstring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Falcon: Polynomial and Negacyclic Ring Packing Correctness for Depthwise Convolution

Formalization of the polynomial coefficient encodings `π^i_{dwconv}` and `π^w_{dwconv}`,
their exactness in both `Polynomial R` (`R[X]`) and the RLWE negacyclic ring
`Cslib.Negacyclic R N` (`R[X] / (X^N + 1)`, bridged to `AdjoinRoot (X^N + 1)` via
`Cslib.Crypto.negacyclicEquiv`), the omitted substring-sufficiency proof (`main.tex:703-705`),
leading-zero removal (`main.tex:819-820`), and multi-polynomial slicing (`main.tex:855-864`) of
`arXiv:2308.13189`.

## Main definitions

* `Papers.arxiv_2308_13189.encodeInputPoly`, `Papers.arxiv_2308_13189.encodeWeightPoly`,
  `Papers.arxiv_2308_13189.encodeWeightByPacking`,
  `Papers.arxiv_2308_13189.encodeSliceWeightPoly`: polynomial encodings over `Polynomial R`.
* `Papers.arxiv_2308_13189.negacyclicMonomial`,
  `Papers.arxiv_2308_13189.encodeInputNegacyclic`,
  `Papers.arxiv_2308_13189.encodeWeightNegacyclic`,
  `Papers.arxiv_2308_13189.encodeSliceWeightNegacyclic`: negacyclic encodings in
  `Cslib.Negacyclic R N`.

## Main results

* `Papers.arxiv_2308_13189.channel_packing_poly_correct`: any valid solution `P` to Problem 4.1
  (`IsValidChannelPacking C P`) computes exact 2D depthwise convolution (`main.tex:703-705`).
* `Papers.arxiv_2308_13189.drop_leading_zeros_poly_correct`: removing leading zero channels from
  a valid channel packing preserves exact convolution extraction (`main.tex:819-820`).
* `Papers.arxiv_2308_13189.falcon_dwconv_poly_correct`: exact 2D depthwise convolution extraction
  in `Polynomial R` for Falcon's closed-form `falconOffset` (`main.tex:833-849`).
* `Papers.arxiv_2308_13189.falcon_dwconv_negacyclic_correct`: exact 2D depthwise convolution in
  `Cslib.Negacyclic R N` under the sharp Section 4.3 degree constraint
  `falconPackedSlots C C * d.area ≤ N`, proving negacyclic wraparound never collides with any
  extracted output slot (`main.tex:833-849, 927`).
* `Papers.arxiv_2308_13189.falcon_dwconv_adjoinRoot_correct`: corresponding quotient-ring
  statement in `AdjoinRoot ((X : R[X]) ^ N + 1)` via `Cslib.Crypto.negacyclicEquiv`.
* `Papers.arxiv_2308_13189.falcon_dwconv_slice_poly_correct` and
  `Papers.arxiv_2308_13189.falcon_dwconv_slice_negacyclic_correct`: multi-polynomial slicing
  (`Cx = k * Cw`, `main.tex:855-864`) in both `Polynomial R` and `Cslib.Negacyclic R N`.
* `Papers.arxiv_2308_13189.simplified_degree_bound_insufficient`: formalization-note
  counterexample showing `max (Cx * H * W) (Cw * R * R) ≤ N` (`main.tex:831-832`) is insufficient
  in `Cslib.Negacyclic ℤ N`.
-/

public section

namespace Papers.arxiv_2308_13189

open Cslib

/-! ### 1. Master Spatial-and-Channel Index Matching Lemmas -/

/-- Flattened single-channel spatial index `i * W + j < H * W`. -/
theorem spatial_lt_area (d : ConvDims) (i : Fin d.H) (j : Fin d.W) :
    i.val * d.W + j.val < d.area := by
  have hi : i.val ≤ d.H - 1 := by omega
  have hmul : i.val * d.W ≤ (d.H - 1) * d.W := Nat.mul_le_mul_right d.W hi
  have hH : 1 ≤ d.H := d.hH_pos
  have h1 : (d.H - 1) * d.W + d.W = d.H * d.W := by
    calc
      (d.H - 1) * d.W + d.W = (d.H - 1 + 1) * d.W := by ring
      _ = d.H * d.W := by rw [Nat.sub_add_cancel hH]
  have hj : j.val < d.W := j.isLt
  have harea : d.area = d.H * d.W := rfl
  omega

/-- Injectivity of the flattened 2D index `(i, j) ↦ i * W + j`. -/
private lemma spatial_inj (d : ConvDims) {i₁ i₂ : Fin d.H} {j₁ j₂ : Fin d.W}
    (h : i₁.val * d.W + j₁.val = i₂.val * d.W + j₂.val) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hW : 0 < d.W := d.hW_pos
  have hdiv1 : (i₁.val * d.W + j₁.val) / d.W = i₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
  have hdiv2 : (i₂.val * d.W + j₂.val) / d.W = i₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
  have hi : i₁ = i₂ := Fin.ext (by rw [← hdiv1, ← hdiv2, h])
  subst hi
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Injectivity of the flattened 3D input index `(c, i, j) ↦ c * H * W + i * W + j`. -/
private lemma input_index_inj (d : ConvDims) {C : ℕ}
    {c₁ c₂ : Fin C} {i₁ i₂ : Fin d.H} {j₁ j₂ : Fin d.W}
    (h : c₁.val * d.area + i₁.val * d.W + j₁.val = c₂.val * d.area + i₂.val * d.W + j₂.val) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have hA : 0 < d.area := d.area_pos
  have h1 : i₁.val * d.W + j₁.val < d.area := spatial_lt_area d i₁ j₁
  have h2 : i₂.val * d.W + j₂.val < d.area := spatial_lt_area d i₂ j₂
  have hdiv1 : (c₁.val * d.area + (i₁.val * d.W + j₁.val)) / d.area = c₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt h1, Nat.add_zero]
  have hdiv2 : (c₂.val * d.area + (i₂.val * d.W + j₂.val)) / d.area = c₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt h2, Nat.add_zero]
  have heq' : c₁.val * d.area + (i₁.val * d.W + j₁.val) =
      c₂.val * d.area + (i₂.val * d.W + j₂.val) := by omega
  have hc : c₁ = c₂ := Fin.ext (by rw [← hdiv1, ← hdiv2, heq'])
  subst hc
  have hsp : i₁.val * d.W + j₁.val = i₂.val * d.W + j₂.val := by omega
  exact ⟨rfl, spatial_inj d hsp⟩

/-- Master spatial-and-channel exponent matching equivalence: a product monomial from input slot
`(c, i, j)` and weight slot `(offU, l, l')` lands at output exponent
`targetChan * H * W + O + i' * s * W + j' * s` if and only if
`c + offU = targetChan`, `i = i' * s + l`, and `j = j' * s + l'`. -/
theorem index_match_iff (d : ConvDims) {C : ℕ}
    (c : Fin C) (i : Fin d.H) (j : Fin d.W)
    (offU targetChan : ℕ) (l l' : Fin d.R) (i' : Fin d.H') (j' : Fin d.W') :
    (c.val * d.area + i.val * d.W + j.val) +
        (offU * d.area + d.kernelOffset - l.val * d.W - l'.val) =
      targetChan * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s ↔
    c.val + offU = targetChan ∧ i = d.inRow i' l ∧ j = d.inCol j' l' := by
  have hle : l.val * d.W + l'.val ≤ d.kernelOffset := d.kernel_index_le_offset l l'
  have hsub : offU * d.area + d.kernelOffset - l.val * d.W - l'.val + (l.val * d.W + l'.val) =
      offU * d.area + d.kernelOffset := by omega
  constructor
  · intro heq
    have heq1 : (c.val + offU) * d.area + (i.val * d.W + j.val) + d.kernelOffset =
        targetChan * d.area + ((d.inRow i' l).val * d.W + (d.inCol j' l').val) +
          d.kernelOffset := by
      have hadd := congrArg (· + (l.val * d.W + l'.val)) heq
      have hrow : (d.inRow i' l).val * d.W = i'.val * d.s * d.W + l.val * d.W := by
        simp only [ConvDims.inRow_val]; ring
      have hcol : (d.inCol j' l').val = j'.val * d.s + l'.val := d.inCol_val j' l'
      have hdist : (c.val + offU) * d.area = c.val * d.area + offU * d.area := by ring
      omega
    have heq2 : (c.val + offU) * d.area + (i.val * d.W + j.val) =
        targetChan * d.area + ((d.inRow i' l).val * d.W + (d.inCol j' l').val) := by omega
    have hA : 0 < d.area := d.area_pos
    have hs1 : i.val * d.W + j.val < d.area := spatial_lt_area d i j
    have hs2 : (d.inRow i' l).val * d.W + (d.inCol j' l').val < d.area :=
      spatial_lt_area d (d.inRow i' l) (d.inCol j' l')
    have hdiv1 : ((c.val + offU) * d.area + (i.val * d.W + j.val)) / d.area = c.val + offU := by
      rw [Nat.mul_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt hs1, Nat.add_zero]
    have hdiv2 : (targetChan * d.area +
        ((d.inRow i' l).val * d.W + (d.inCol j' l').val)) / d.area = targetChan := by
      rw [Nat.mul_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt hs2, Nat.add_zero]
    have hch : c.val + offU = targetChan := by rw [← hdiv1, ← hdiv2, heq2]
    have hsp : i.val * d.W + j.val = (d.inRow i' l).val * d.W + (d.inCol j' l').val := by
      rw [hch] at heq2; omega
    exact ⟨hch, spatial_inj d hsp⟩
  · rintro ⟨hch, rfl, rfl⟩
    have hrow : (d.inRow i' l).val * d.W = i'.val * d.s * d.W + l.val * d.W := by
      simp only [ConvDims.inRow_val]; ring
    have hcol : (d.inCol j' l').val = j'.val * d.s + l'.val := d.inCol_val j' l'
    have hdist : (c.val + offU) * d.area = c.val * d.area + offU * d.area := by ring
    have hdist2 : c.val * d.area + offU * d.area = targetChan * d.area := by
      rw [← hdist, hch]
    omega

/-- Collapse a 6-fold indicator sum with `(u, l, l')` outer and `(c, i, j)` inner to the unique
matching `(u0, c0, inRow i' l, inCol j' l')`. -/
private lemma collapse_six_sum {R : Type*} [CommRing R] {C : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ConvDims)
    (f : Fin C → Fin d.H → Fin d.W → ι → Fin d.R → Fin d.R → R)
    (u0 : ι) (c0 : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    (∑ u : ι, ∑ l : Fin d.R, ∑ l' : Fin d.R, ∑ c : Fin C, ∑ i : Fin d.H, ∑ j : Fin d.W,
      if u = u0 ∧ c = c0 ∧ i = d.inRow i' l ∧ j = d.inCol j' l' then f c i j u l l' else 0) =
    ∑ l : Fin d.R, ∑ l' : Fin d.R, f c0 (d.inRow i' l) (d.inCol j' l') u0 l l' := by
  rw [Finset.sum_eq_single u0]
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_eq_single c0]
    · rw [Finset.sum_eq_single (d.inRow i' l)]
      · rw [Finset.sum_eq_single (d.inCol j' l')]
        · simp only [and_self, ↓reduceIte]
        · intro j _ hj; simp only [hj, and_false, ↓reduceIte]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [hi, false_and, and_false, ↓reduceIte]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro c _ hc
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [hc, false_and, and_false, ↓reduceIte]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · intro u _ hu
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun l' _ ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [hu, false_and, ↓reduceIte]
  · intro hu; exact absurd (Finset.mem_univ _) hu

/-! ### 2. Polynomial Encodings and Substring Sufficiency (`main.tex:703-705, 819-849`) -/

/-- Input tensor polynomial coefficient encoding `π^i_{dwconv}(X) ∈ R[X]` (`main.tex:834`):
places `X[c, i, j]` at monomial degree `c * H * W + i * W + j`. -/
noncomputable def encodeInputPoly {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R) : Polynomial R :=
  ∑ c : Fin C, ∑ i : Fin d.H, ∑ j : Fin d.W,
    Polynomial.monomial (c.val * d.area + i.val * d.W + j.val) (X c i j)

/-- Coefficient readout for `encodeInputPoly` (`main.tex:834`):
`x̂[c * H * W + i * W + j] = X[c, i, j]`. -/
theorem encodeInputPoly_coeff {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R) (c : Fin C) (i : Fin d.H) (j : Fin d.W) :
    (encodeInputPoly d X).coeff (c.val * d.area + i.val * d.W + j.val) = X c i j := by
  simp only [encodeInputPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : c.val * d.area + i.val * d.W + j'.val ≠
            c.val * d.area + i.val * d.W + j.val := by
          intro h; exact hj' (input_index_inj d h).2.2
        simp only [hne, ↓reduceIte]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne : c.val * d.area + i'.val * d.W + j'.val ≠
          c.val * d.area + i.val * d.W + j.val := by
        intro h; exact hi' (input_index_inj d h).2.1
      simp only [hne, ↓reduceIte]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : c'.val * d.area + i'.val * d.W + j'.val ≠
        c.val * d.area + i.val * d.W + j.val := by
      intro h; exact hc' (input_index_inj d h).1
    simp only [hne, ↓reduceIte]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- General weight polynomial encoding from any channel-offset family `off : ι → ℕ` and filter
table `W : ι → Fin d.R → Fin d.R → R`. -/
noncomputable def encodeWeightByOffsets {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (d : ConvDims) (off : ι → ℕ) (W : ι → Fin d.R → Fin d.R → R) : Polynomial R :=
  ∑ u : ι, ∑ l : Fin d.R, ∑ l' : Fin d.R,
    Polynomial.monomial (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) (W u l l')

/-- Product coefficient expansion of `encodeInputPoly d X * encodeWeightByOffsets d off W` at
arbitrary degree `D`. -/
theorem encodeInputPoly_mul_encodeWeightByOffsets_coeff {R : Type*} [CommRing R] {C : ℕ}
    {ι : Type*} [Fintype ι] (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (off : ι → ℕ) (W : ι → Fin d.R → Fin d.R → R) (D : ℕ) :
    (encodeInputPoly d X * encodeWeightByOffsets d off W).coeff D =
      ∑ u : ι, ∑ l : Fin d.R, ∑ l' : Fin d.R,
        ∑ c : Fin C, ∑ i : Fin d.H, ∑ j : Fin d.W,
          if (c.val * d.area + i.val * d.W + j.val) +
              (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) = D
          then X c i j * W u l l' else 0 := by
  simp only [encodeInputPoly, encodeWeightByOffsets]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul, Polynomial.monomial_mul_monomial,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]

/-- Master polynomial convolution extraction lemma: whenever `(u, c) = (u0, c0)` is the unique
pair with `c + off u = targetChan`, multiplying `encodeInputPoly d X` by
`encodeWeightByOffsets d off W` extracts the 2D convolution of `X c0` with `W u0`. -/
private theorem poly_mul_extract_of_unique {R : Type*} [CommRing R] {C : ℕ} {ι : Type*}
    [Fintype ι] (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (off : ι → ℕ) (W : ι → Fin d.R → Fin d.R → R)
    (u0 : ι) (c0 : Fin C)
    (huniq : ∀ (u : ι) (c : Fin C), c.val + off u = c0.val + off u0 → u = u0 ∧ c = c0)
    (i' : Fin d.H') (j' : Fin d.W') :
    (encodeInputPoly d X * encodeWeightByOffsets d off W).coeff
        ((off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) =
      ∑ l : Fin d.R, ∑ l' : Fin d.R,
        X c0 (d.inRow i' l) (d.inCol j' l') * W u0 l l' := by
  classical
  rw [encodeInputPoly_mul_encodeWeightByOffsets_coeff]
  rw [← collapse_six_sum d (fun c i j u l l' ↦ X c i j * W u l l') u0 c0 i' j']
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff :
      ((c.val * d.area + i.val * d.W + j.val) +
          (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) =
        (off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) ↔
      (u = u0 ∧ c = c0 ∧ i = d.inRow i' l ∧ j = d.inCol j' l') := by
    rw [index_match_iff]
    constructor
    · rintro ⟨hch, hi, hj⟩
      have ⟨hu, hc⟩ := huniq u c (by omega)
      exact ⟨hu, hc, hi, hj⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, rfl, rfl⟩
  by_cases h : u = u0 ∧ c = c0 ∧ i = d.inRow i' l ∧ j = d.inCol j' l'
  · have h1 := hiff.mpr h
    simp only [h1, ↓reduceIte]
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp
  · have h1 : ¬((c.val * d.area + i.val * d.W + j.val) +
        (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) =
      (off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) :=
      fun hc ↦ h (hiff.mp hc)
    simp only [h1, ↓reduceIte]
    simp only [h, ↓reduceIte]

/-- Weight polynomial determined by an arbitrary channel packing `P : List (Option (Fin C))`
(`main.tex:703-705`): each non-empty slot `P[p] = some c'` places filter `W c'` at channel offset
`p`, while zero slots (`none`) contribute `0`. -/
noncomputable def encodeWeightByPacking {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (P : List (Option (Fin C))) (W : Fin C → Fin d.R → Fin d.R → R) : Polynomial R :=
  encodeWeightByOffsets d (fun p : Fin P.length ↦ p.val)
    (fun p l l' ↦ match P[p] with | none => 0 | some c' => W c' l l')

/-- **Substring Sufficiency Theorem (Paper's Omitted Proof, `main.tex:703-705`)**:
for ANY channel packing `P` solving Problem 4.1 (`IsValidChannelPacking C P`), every channel
`k' : Fin C` has a witness position `pos < P.length` (the filter position inside an occurrence of
`paddedFilter C k' <:+: P`) such that polynomial multiplication
`encodeInputPoly d X * encodeWeightByPacking d P W` extracts exact 2D depthwise convolution
`dwConv d X W k' i' j'` for all `i', j'`. -/
theorem channel_packing_poly_correct {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (P : List (Option (Fin C))) (hP : IsValidChannelPacking C P)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R) (k' : Fin C) :
    ∃ pos : Fin P.length, P[pos] = some k' ∧
      ∀ (i' : Fin d.H') (j' : Fin d.W'),
        (encodeInputPoly d X * encodeWeightByPacking d P W).coeff
            ((pos.val + k'.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) =
          dwConv d X W k' i' j' := by
  rcases (isValidChannelPacking_iff C P).mp hP k' with ⟨l1, l2, hl⟩
  have hlen : l1.length + C + l2.length = P.length := by
    have h := congrArg List.length hl
    simp only [List.length_append, paddedFilter_length] at h
    omega
  let pos : Fin P.length := ⟨l1.length + (C - 1 - k'.val), by omega⟩
  have hpos_eq : P[pos] = some k' := by
    have hget : P[pos.val] =
        (l1 ++ paddedFilter C k' ++ l2)[l1.length + (C - 1 - k'.val)]'(by
          rw [hl]; exact pos.isLt) := by
      simp [hl, pos]
    rw [Fin.getElem_fin, hget]
    rw [List.getElem_append_left (by simp [paddedFilter_length]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [paddedFilter_getElem]
    simp
  have hclear : ∀ (p : Fin P.length) (c : Fin C),
      c.val + p.val = k'.val + pos.val → p ≠ pos → P[p] = none := by
    intro p c hsum hne
    have hget : P[p.val] = (l1 ++ paddedFilter C k' ++ l2)[p.val]'(by
        rw [hl]; exact p.isLt) := by
      simp [hl]
    rw [Fin.getElem_fin, hget]
    have hp_ge : l1.length ≤ p.val := by
      have : pos.val = l1.length + (C - 1 - k'.val) := rfl
      omega
    have hp_lt : p.val < l1.length + C := by
      have : pos.val = l1.length + (C - 1 - k'.val) := rfl
      omega
    rw [List.getElem_append_left (by simp [paddedFilter_length]; omega)]
    rw [List.getElem_append_right hp_ge]
    rw [paddedFilter_getElem]
    have hval_ne : p.val ≠ pos.val := fun h ↦ hne (Fin.ext h)
    have hpos_def : pos.val = l1.length + (C - 1 - k'.val) := rfl
    have hne_idx : p.val - l1.length ≠ C - 1 - k'.val := by omega
    simp only [hne_idx, ↓reduceIte]
  refine ⟨pos, hpos_eq, fun i' j' ↦ ?_⟩
  simp only [encodeInputPoly, encodeWeightByPacking, encodeWeightByOffsets]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul, Polynomial.monomial_mul_monomial,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [dwConv_apply, ← collapse_six_sum d (fun c i j _ l l' ↦ X c i j * W k' l l') pos k' i' j']
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [index_match_iff]
  by_cases hp : p = pos
  · subst hp
    simp only [hpos_eq, true_and]
    have hch : (c.val + pos.val = pos.val + k'.val) ↔ c = k' := by
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; omega
    simp only [hch]
  · simp only [hp, false_and, ↓reduceIte]
    split_ifs with hcond
    · have hnone := hclear p c (by omega) hp
      simp only [hnone, mul_zero]
    · rfl

/-- **Leading-Zero Removal Invariance (`main.tex:819-820`)**:
removing `z` leading zero channels (`List.replicate z none`) from a packing `P` shifts the weight
polynomial by `X^(z * H * W)`, so every valid packing `P = 0^(z) ++ P'` retains exact 2D depthwise
convolution extraction on `P'` with output positions shifted down by `z`. -/
theorem drop_leading_zeros_poly_correct {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims)
    (z : ℕ) (P' : List (Option (Fin C)))
    (hP : IsValidChannelPacking C (List.replicate z none ++ P'))
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R) (k' : Fin C) :
    ∃ pos' : Fin P'.length, P'[pos'] = some k' ∧
      ∀ (i' : Fin d.H') (j' : Fin d.W'),
        (encodeInputPoly d X * encodeWeightByPacking d P' W).coeff
            ((pos'.val + k'.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) =
          dwConv d X W k' i' j' := by
  set P := List.replicate z none ++ P'
  rcases channel_packing_poly_correct d P hP X W k' with ⟨pos, hpos_some, hcorr⟩
  have hz_le : z ≤ pos.val := by
    by_contra hlt
    have hlt' : pos.val < z := by omega
    have hnone : P[pos] = none := by
      simp only [P, Fin.getElem_fin]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    rw [hnone] at hpos_some
    exact absurd hpos_some (by simp)
  have hlenP : P.length = z + P'.length := by simp [P]
  let pos' : Fin P'.length := ⟨pos.val - z, by omega⟩
  have hpos'_some : P'[pos'] = some k' := by
    have hget : P[pos] = P'[pos'] := by
      simp only [P, Fin.getElem_fin]
      rw [List.getElem_append_right (by simp; omega)]
      simp [pos']
    rwa [← hget]
  have hshift : encodeWeightByPacking d P W =
      Polynomial.X ^ (z * d.area) * encodeWeightByPacking d P' W := by
    simp only [encodeWeightByPacking, encodeWeightByOffsets]
    rw [Finset.mul_sum]
    let e : Fin (z + P'.length) ≃ Fin P.length := finCongr hlenP.symm
    rw [← Equiv.sum_comp e]
    rw [Fin.sum_univ_add]
    have hhead : ∑ a : Fin z, ∑ l : Fin d.R, ∑ l' : Fin d.R,
        Polynomial.monomial ((e (Fin.castAdd P'.length a)).val * d.area +
          d.kernelOffset - l.val * d.W - l'.val)
          (match P[e (Fin.castAdd P'.length a)] with | none => (0 : R) | some c' => W c' l l') =
        0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun l _ ↦
        Finset.sum_eq_zero fun l' _ ↦ ?_
      have hnone : P[e (Fin.castAdd P'.length a)] = none := by
        simp only [P, Fin.getElem_fin]
        rw [List.getElem_append_left (by simp [e])]
        simp
      simp only [hnone, Polynomial.monomial_zero_right]
    rw [hhead, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hget_b : P[e (Fin.natAdd z b)] = P'[b] := by
      simp only [P, Fin.getElem_fin]
      rw [List.getElem_append_right (by simp [e])]
      simp [e]
    rw [hget_b, Polynomial.X_pow_mul_monomial]
    congr 2
    have hle : l.val * d.W + l'.val ≤ d.kernelOffset := d.kernel_index_le_offset l l'
    have he : (e (Fin.natAdd z b)).val = z + b.val := by simp [e]
    rw [he]
    have hdist : (z + b.val) * d.area = z * d.area + b.val * d.area := by ring
    omega
  refine ⟨pos', hpos'_some, fun i' j' ↦ ?_⟩
  have h1 := hcorr i' j'
  rw [hshift, mul_left_comm] at h1
  have hidx : (pos.val + k'.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s =
      ((pos'.val + k'.val) * d.area + d.kernelOffset +
        i'.val * d.s * d.W + j'.val * d.s) + z * d.area := by
    have hpos_eq : pos.val = z + pos'.val := by simp [pos']; omega
    rw [hpos_eq]
    ring
  rw [hidx, Polynomial.coeff_X_pow_mul] at h1
  exact h1

/-! ### 3. Falcon Closed-Form Polynomial Packing (`main.tex:831-854`) -/

/-- Falcon's closed-form weight polynomial encoding `π^w_{dwconv}(W) ∈ R[X]` (`main.tex:835-844`):
places `W[c', l, l']` at degree `falconOffset Cx Cw c' * H * W + O - l * W - l'`. -/
noncomputable def encodeWeightPoly {R : Type*} [CommRing R] {Cw : ℕ} (d : ConvDims) (Cx : ℕ)
    (W : Fin Cw → Fin d.R → Fin d.R → R) : Polynomial R :=
  encodeWeightByOffsets d (fun c' : Fin Cw ↦ falconOffset Cx Cw c'.val) W

/-- **Falcon 2D Depthwise Convolution Correctness in `Polynomial R` (`main.tex:833-849`)**:
for even `C ≥ 2`, multiplying `π^i_{dwconv}(X)` and `π^w_{dwconv}(W)` directly yields
`Y[k', i', j'] = (x̂ * ŵ)[(offset(k') + k') * H * W + O + i' * s * W + j' * s]`. -/
theorem falcon_dwconv_poly_correct {R : Type*} [CommRing R] {C : ℕ} (hEven : Even C)
    (hC : 2 ≤ C) (d : ConvDims)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R)
    (k' : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    (encodeInputPoly d X * encodeWeightPoly d C W).coeff
        ((falconOffset C C k'.val + k'.val) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s) =
      dwConv d X W k' i' j' := by
  rw [dwConv_apply]
  refine poly_mul_extract_of_unique d X (fun c' : Fin C ↦ falconOffset C C c'.val) W k' k' ?_ i' j'
  intro c' c hsum
  exact falconOffset_no_collision hEven hC c c' k' (by omega)

/-! ### 4. Negacyclic Ring `Cslib.Negacyclic R N` (`R[X] / (X^N + 1)`) Correctness -/

/-- Basis monomial `a · X^k` inside `Cslib.Negacyclic R N`. -/
def negacyclicMonomial {R : Type*} [Zero R] (N : ℕ) (k : Fin N) (a : R) : Negacyclic R N :=
  Negacyclic.ofCoeffs fun i ↦ if i = k then a else 0

/-- Multiplication law for basis monomials in `Cslib.Negacyclic R N`:
`(r₁ X^a) * (r₂ X^b) mod (X^N + 1)` has coefficient `r₁ * r₂` at `k` if `a + b = k`,
`-(r₁ * r₂)` if `a + b = N + k`, and `0` otherwise. -/
theorem negacyclicMonomial_mul_coeffs {R : Type*} [CommRing R] {N : ℕ}
    (a b k : Fin N) (r₁ r₂ : R) :
    (negacyclicMonomial N a r₁ * negacyclicMonomial N b r₂).coeffs k =
      if a.val + b.val = k.val then r₁ * r₂
      else if a.val + b.val = N + k.val then -(r₁ * r₂)
      else 0 := by
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, negacyclicMonomial]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, rotMatrix, Matrix.of_apply]
    by_cases hbk : b.val ≤ k.val
    · simp only [hbk, ↓reduceDIte]
      have hno_wrap : a.val + b.val ≠ N + k.val := by omega
      have hiff : (⟨k.val - b.val, by omega⟩ : Fin N) = a ↔ a.val + b.val = k.val := by
        simp only [Fin.ext_iff]; omega
      simp only [hiff, hno_wrap, ↓reduceIte]
      split_ifs <;> simp
    · simp only [hbk, ↓reduceDIte]
      have hno_direct : a.val + b.val ≠ k.val := by omega
      have hiff : (⟨N + k.val - b.val, by omega⟩ : Fin N) = a ↔ a.val + b.val = N + k.val := by
        simp only [Fin.ext_iff]; omega
      simp only [hiff, hno_direct, ↓reduceIte]
      split_ifs <;> simp
  · intro j _ hjb
    simp only [hjb, ↓reduceIte, mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Input tensor encoding in `Cslib.Negacyclic R N` (`R[X] / (X^N + 1)`, `main.tex:834`). -/
def encodeInputNegacyclic {R : Type*} [CommRing R] {C : ℕ} (d : ConvDims) (N : ℕ)
    (hN : C * d.area ≤ N) (X : Fin C → Fin d.H → Fin d.W → R) : Negacyclic R N :=
  ∑ c : Fin C, ∑ i : Fin d.H, ∑ j : Fin d.W,
    negacyclicMonomial N ⟨c.val * d.area + i.val * d.W + j.val, by
      have hsp := spatial_lt_area d i j
      have hc : (c.val + 1) * d.area ≤ C * d.area := Nat.mul_le_mul_right _ c.isLt
      have hdist : (c.val + 1) * d.area = c.val * d.area + d.area := by ring
      omega⟩ (X c i j)

/-- General weight encoding in `Cslib.Negacyclic R N` from a channel-offset family `off : ι → ℕ`
whose highest monomial index `off u * H * W + O` fits below `N`. -/
def encodeWeightNegacyclicByOffsets {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (d : ConvDims) (N : ℕ) (off : ι → ℕ)
    (hoff : ∀ u : ι, off u * d.area + d.kernelOffset < N)
    (W : ι → Fin d.R → Fin d.R → R) : Negacyclic R N :=
  ∑ u : ι, ∑ l : Fin d.R, ∑ l' : Fin d.R,
    negacyclicMonomial N ⟨off u * d.area + d.kernelOffset - l.val * d.W - l'.val, by
      have hu := hoff u
      omega⟩ (W u l l')

/-- Product coefficient expansion of
`encodeInputNegacyclic d N hN_in X * encodeWeightNegacyclicByOffsets d N off hoff W` at index
`k : Fin N` whenever all monomial degree sums stay strictly below `N + k.val` (eliminating
negacyclic wraparound mod `X^N + 1`). -/
theorem encodeInputNegacyclic_mul_encodeWeightNegacyclicByOffsets_coeffs {R : Type*} [CommRing R]
    {C : ℕ} {ι : Type*} [Fintype ι] (d : ConvDims) (N : ℕ)
    (hN_in : C * d.area ≤ N)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (off : ι → ℕ) (hoff : ∀ u : ι, off u * d.area + d.kernelOffset < N)
    (W : ι → Fin d.R → Fin d.R → R) (k : Fin N)
    (hnowrap : ∀ (u : ι), C * d.area - 1 + (off u * d.area + d.kernelOffset) < N + k.val) :
    (encodeInputNegacyclic d N hN_in X *
      encodeWeightNegacyclicByOffsets d N off hoff W).coeffs k =
      ∑ u : ι, ∑ l : Fin d.R, ∑ l' : Fin d.R,
        ∑ c : Fin C, ∑ i : Fin d.H, ∑ j : Fin d.W,
          if (c.val * d.area + i.val * d.W + j.val) +
              (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) = k.val
          then X c i j * W u l l' else 0 := by
  simp only [encodeInputNegacyclic, encodeWeightNegacyclicByOffsets]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [negacyclicMonomial_mul_coeffs]
  have hsp := spatial_lt_area d i j
  have hc_bound : c.val * d.area + i.val * d.W + j.val ≤ C * d.area - 1 := by
    have hc : (c.val + 1) * d.area ≤ C * d.area := Nat.mul_le_mul_right _ c.isLt
    have hdist : (c.val + 1) * d.area = c.val * d.area + d.area := by ring
    omega
  have hw_bound : off u * d.area + d.kernelOffset - l.val * d.W - l'.val ≤
      off u * d.area + d.kernelOffset := by omega
  have hnw := hnowrap u
  have hne_wrap : (c.val * d.area + i.val * d.W + j.val) +
      (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) ≠ N + k.val := by omega
  simp only [hne_wrap, ↓reduceIte]

/-- Master negacyclic extraction lemma: when all monomial degree sums are strictly less than
`N + targetDeg`, negacyclic wraparound mod `X^N + 1` cannot touch `targetDeg`, so the extracted
coefficient equals the exact convolution sum. -/
private theorem negacyclic_mul_extract_of_unique {R : Type*} [CommRing R] {C : ℕ} {ι : Type*}
    [Fintype ι] (d : ConvDims) (N : ℕ)
    (hN_in : C * d.area ≤ N)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (off : ι → ℕ) (hoff : ∀ u : ι, off u * d.area + d.kernelOffset < N)
    (W : ι → Fin d.R → Fin d.R → R)
    (u0 : ι) (c0 : Fin C)
    (huniq : ∀ (u : ι) (c : Fin C), c.val + off u = c0.val + off u0 → u = u0 ∧ c = c0)
    (i' : Fin d.H') (j' : Fin d.W')
    (htarget_lt : (off u0 + c0.val) * d.area + d.kernelOffset +
        i'.val * d.s * d.W + j'.val * d.s < N)
    (hnowrap : ∀ (u : ι),
        C * d.area - 1 + (off u * d.area + d.kernelOffset) <
        N + ((off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s)) :
    (encodeInputNegacyclic d N hN_in X *
      encodeWeightNegacyclicByOffsets d N off hoff W).coeffs
        ⟨(off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s,
          htarget_lt⟩ =
      ∑ l : Fin d.R, ∑ l' : Fin d.R,
        X c0 (d.inRow i' l) (d.inCol j' l') * W u0 l l' := by
  classical
  rw [encodeInputNegacyclic_mul_encodeWeightNegacyclicByOffsets_coeffs d N hN_in X off hoff W
    ⟨_, htarget_lt⟩ hnowrap]
  rw [← collapse_six_sum d (fun c i j u l l' ↦ X c i j * W u l l') u0 c0 i' j']
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff :
      ((c.val * d.area + i.val * d.W + j.val) +
          (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) =
        (off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) ↔
      (u = u0 ∧ c = c0 ∧ i = d.inRow i' l ∧ j = d.inCol j' l') := by
    rw [index_match_iff]
    constructor
    · rintro ⟨hch, hi, hj⟩
      have ⟨hu, hc⟩ := huniq u c (by omega)
      exact ⟨hu, hc, hi, hj⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, rfl, rfl⟩
  by_cases h : u = u0 ∧ c = c0 ∧ i = d.inRow i' l ∧ j = d.inCol j' l'
  · have h1 := hiff.mpr h
    simp only [h1, ↓reduceIte]
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp
  · have h1 : ¬((c.val * d.area + i.val * d.W + j.val) +
        (off u * d.area + d.kernelOffset - l.val * d.W - l'.val) =
      (off u0 + c0.val) * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s) :=
      fun hc ↦ h (hiff.mp hc)
    simp only [h1, ↓reduceIte]
    simp only [h, ↓reduceIte]

/-- Sharp slot bound on `falconOffset C C c'` for wraparound analysis:
`falconOffset C C c' + C / 2 ≤ falconPackedSlots C C`. -/
theorem falconOffset_add_half_le_slots {C : ℕ} (hEven : Even C) (hC : 2 ≤ C) (c' : Fin C) :
    falconOffset C C c'.val + C / 2 ≤ falconPackedSlots C C := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [falconPackedSlots_even, hhalf]
  by_cases hge : m ≤ c'.val
  · rw [falconOffset_of_ge (by omega)]
    have hstep : m + m - 1 - c'.val ≤ m - 1 := by omega
    have hmul : (m + m + 2) * (m + m - 1 - c'.val) ≤ (m + m + 2) * (m - 1) :=
      Nat.mul_le_mul_left _ hstep
    have hcomm : (m - 1) * (m + m + 2) = (m + m + 2) * (m - 1) := Nat.mul_comm _ _
    omega
  · rw [falconOffset_of_lt (by omega)]
    have hc : c'.val ≤ m - 1 := by omega
    have hmul : c'.val * (m + m + 1) ≤ (m - 1) * (m + m + 1) := Nat.mul_le_mul_right _ hc
    have hlin : (m - 1) * (m + m + 2) = (m - 1) * (m + m + 1) + (m - 1) := by ring
    omega

/-- Lower bound on any output channel index: `C - 1 ≤ falconOffset C C k' + k'`. -/
theorem sub_one_le_falconOffset_add_self {C : ℕ} (hEven : Even C) (hC : 2 ≤ C) (k' : Fin C) :
    C - 1 ≤ falconOffset C C k'.val + k'.val := by
  have h := sub_le_falconOffset hEven hC k'
  omega

/-- Falcon weight encoding in `Cslib.Negacyclic R N` (`main.tex:835-844, 927`). -/
def encodeWeightNegacyclic {R : Type*} [CommRing R] {C : ℕ} (hEven : Even C) (hC : 2 ≤ C)
    (d : ConvDims) (N : ℕ) (hN : falconPackedSlots C C * d.area ≤ N)
    (W : Fin C → Fin d.R → Fin d.R → R) : Negacyclic R N :=
  encodeWeightNegacyclicByOffsets d N (fun c' : Fin C ↦ falconOffset C C c'.val) (by
    intro c'
    have hlt := falconOffset_lt_slots hEven hC c'
    have hko := d.kernelOffset_lt_area
    have hmul : (falconOffset C C c'.val + 1) * d.area ≤ falconPackedSlots C C * d.area :=
      Nat.mul_le_mul_right _ hlt
    have hdist : (falconOffset C C c'.val + 1) * d.area =
        falconOffset C C c'.val * d.area + d.area := by ring
    omega) W

/-- Helper: `C * d.area ≤ N` follows from `falconPackedSlots C C * d.area ≤ N`. -/
theorem input_fits_of_slots_le {C : ℕ} (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots C C * d.area ≤ N) : C * d.area ≤ N :=
  le_trans (Nat.mul_le_mul_right _ (le_falconPackedSlots C C)) hN

/-- Helper: every extracted output degree fits below `N` under `falconPackedSlots C C * d.area ≤ N`.
-/
theorem falcon_output_index_lt {C : ℕ} (hEven : Even C) (hC : 2 ≤ C) (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots C C * d.area ≤ N) (k' : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    (falconOffset C C k'.val + k'.val) * d.area + d.kernelOffset +
      i'.val * d.s * d.W + j'.val * d.s < N := by
  have hslot := falconOffset_add_self_lt_slots hEven hC k'
  have hsp := d.output_spatial_lt_area i' j'
  have hmul : (falconOffset C C k'.val + k'.val + 1) * d.area ≤ falconPackedSlots C C * d.area :=
    Nat.mul_le_mul_right _ hslot
  have hdist : (falconOffset C C k'.val + k'.val + 1) * d.area =
      (falconOffset C C k'.val + k'.val) * d.area + d.area := by ring
  omega

/-- **Falcon 2D Depthwise Convolution Correctness in the Negacyclic Ring `Cslib.Negacyclic R N`
(`R[X] / (X^N + 1)`, `main.tex:833-849, 927`)**:
under the exact Section 4.3 packing degree bound `falconPackedSlots C C * d.area ≤ N`,
multiplying the negacyclic ciphertexts `encodeInputNegacyclic` and `encodeWeightNegacyclic`
computes `dwConv d X W k' i' j'` exactly, with negacyclic wraparound strictly avoiding all
extracted output coefficients. -/
theorem falcon_dwconv_negacyclic_correct {R : Type*} [CommRing R] {C : ℕ} (hEven : Even C)
    (hC : 2 ≤ C) (d : ConvDims) (N : ℕ) (hN : falconPackedSlots C C * d.area ≤ N)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R)
    (k' : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    (encodeInputNegacyclic d N (input_fits_of_slots_le d N hN) X *
      encodeWeightNegacyclic hEven hC d N hN W).coeffs
        ⟨(falconOffset C C k'.val + k'.val) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s,
          falcon_output_index_lt hEven hC d N hN k' i' j'⟩ =
      dwConv d X W k' i' j' := by
  rw [dwConv_apply]
  refine negacyclic_mul_extract_of_unique d N _ X _ _ W k' k'
    (fun c' c hsum ↦ falconOffset_no_collision hEven hC c c' k' (by omega)) i' j' _ ?_
  intro u
  have hu := falconOffset_add_half_le_slots hEven hC u
  have hk := sub_one_le_falconOffset_add_self hEven hC k'
  have hA := d.area_pos
  have hhalf : 1 ≤ C / 2 := by omega
  have h1 : (C + falconOffset C C u.val) * d.area ≤
      (falconPackedSlots C C + (C - 1)) * d.area := by
    refine Nat.mul_le_mul_right d.area ?_
    omega
  have h2 : (falconPackedSlots C C + (C - 1)) * d.area ≤
      N + (falconOffset C C k'.val + k'.val) * d.area := by
    have hmul : (C - 1) * d.area ≤ (falconOffset C C k'.val + k'.val) * d.area :=
      Nat.mul_le_mul_right d.area hk
    have hdist : (falconPackedSlots C C + (C - 1)) * d.area =
        falconPackedSlots C C * d.area + (C - 1) * d.area := by ring
    omega
  have hdist2 : (C + falconOffset C C u.val) * d.area =
      C * d.area + falconOffset C C u.val * d.area := by ring
  have hCpos : 1 ≤ C * d.area := Nat.mul_pos (by omega) hA
  omega

/-- **Quotient-Ring `AdjoinRoot (X^N + 1)` Corollary via `Cslib.Crypto.negacyclicEquiv`**:
under `Cslib.Crypto.negacyclicEquiv : Negacyclic R N ≃ₐ[R] AdjoinRoot ((X : R[X]) ^ N + 1)`,
the product of encoded input and weight polynomials in `R[X] / (X^N + 1)` pulls back to the
exact negacyclic product whose extracted coefficient equals `dwConv d X W k' i' j'`. -/
theorem falcon_dwconv_adjoinRoot_correct {R : Type*} [CommRing R] [Nontrivial R] {C : ℕ}
    (hEven : Even C) (hC : 2 ≤ C) (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots C C * d.area ≤ N)
    (X : Fin C → Fin d.H → Fin d.W → R)
    (W : Fin C → Fin d.R → Fin d.R → R)
    (k' : Fin C) (i' : Fin d.H') (j' : Fin d.W') :
    have hN0 : N ≠ 0 := by
      have h1 : 0 < falconPackedSlots C C := falconPackedSlots_pos C C
      have h2 := Nat.mul_pos h1 d.area_pos
      omega
    ((Cslib.Crypto.negacyclicEquiv (R := R) hN0).symm
      (Cslib.Crypto.negacyclicEquiv hN0
          (encodeInputNegacyclic d N (input_fits_of_slots_le d N hN) X) *
        Cslib.Crypto.negacyclicEquiv hN0
          (encodeWeightNegacyclic hEven hC d N hN W))).coeffs
        ⟨(falconOffset C C k'.val + k'.val) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s,
          falcon_output_index_lt hEven hC d N hN k' i' j'⟩ =
      dwConv d X W k' i' j' := by
  intro hN0
  rw [← map_mul, AlgEquiv.symm_apply_apply]
  exact falcon_dwconv_negacyclic_correct hEven hC d N hN X W k' i' j'

/-! ### 5. Multi-Polynomial Slicing (`Cx = k * Cw`, `main.tex:855-864`) -/

/-- Channels belonging to slice `p` (`sliceOf Cx Cw c' = p`). -/
private def SliceChan (Cx Cw p : ℕ) : Type :=
  { c' : Fin Cx // sliceOf Cx Cw c'.val = p }

private instance (Cx Cw p : ℕ) : Fintype (SliceChan Cx Cw p) :=
  Subtype.fintype (fun c' : Fin Cx ↦ sliceOf Cx Cw c'.val = p)

private lemma even_mul_of_even {k Cw : ℕ} (heven : Even Cw) : Even (k * Cw) := by
  rcases heven with ⟨m, rfl⟩
  exact ⟨k * m, by ring⟩

private lemma half_mul_even {Cx k m : ℕ} (hCx : Cx = k * (m + m)) : Cx / 2 = k * m := by
  have h1 : Cx = 2 * (k * m) := by rw [hCx]; ring
  rw [h1, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact subtraction-free formula for `sliceOffset` inside slice `p`:
`falconOffset Cx Cx c' = (Cx + 2) * (p * (Cw / 2)) + sliceOffset Cx Cw p c'`. -/
private lemma sliceOffset_add_shift {Cx Cw k p : ℕ} (hEven : Even Cw) (hCw : 2 ≤ Cw)
    (hCx : Cx = k * Cw) (c' : Fin Cx) (hslice : sliceOf Cx Cw c'.val = p) :
    (Cx + 2) * (p * (Cw / 2)) + sliceOffset Cx Cw p c'.val = falconOffset Cx Cx c'.val := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hCw_half : (m + m) / 2 = m := by omega
  have hCx_half : Cx / 2 = k * m := half_mul_even hCx
  have hdiv_le : p * m ≤ pairIndex Cx c'.val := by
    have hs : pairIndex Cx c'.val / m = p := by
      rwa [sliceOf_even] at hslice
    rw [← hs]
    exact Nat.div_mul_le_self (pairIndex Cx c'.val) m
  have hle : (Cx + 2) * (p * m) ≤ falconOffset Cx Cx c'.val := by
    by_cases hge : Cx / 2 ≤ c'.val
    · rw [falconOffset_of_ge hge]
      rw [pairIndex_of_ge hge] at hdiv_le
      exact Nat.mul_le_mul_left (Cx + 2) hdiv_le
    · rw [falconOffset_of_lt (by omega)]
      rw [pairIndex_of_lt (by omega)] at hdiv_le
      have hrew : Cx + c'.val * (Cx + 1) = (Cx + 2) * c'.val + (Cx - c'.val) := by
        have hc : c'.val ≤ Cx := by omega
        zify [hc]; ring
      have hmul : (Cx + 2) * (p * m) ≤ (Cx + 2) * c'.val := Nat.mul_le_mul_left _ hdiv_le
      omega
  have hle' : (Cx + 2) * (p * ((m + m) / 2)) ≤ falconOffset Cx Cx c'.val := by
    rwa [hCw_half]
  exact sliceOffset_add_shift_of_le hle'

/-- Upper bound on `sliceOffset Cx Cw p c' + c'` for channels in slice `p`. -/
theorem sliceOffset_add_self_lt_slots {Cx Cw k p : ℕ} (hEven : Even Cw) (hCw : 2 ≤ Cw)
    (hCx : Cx = k * Cw) (c' : Fin Cx) (hslice : sliceOf Cx Cw c'.val = p) :
    sliceOffset Cx Cw p c'.val + c'.val < falconPackedSlots Cx Cw := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hCw_half : (m + m) / 2 = m := by omega
  have hCx_half : Cx / 2 = k * m := half_mul_even hCx
  have hhs : pairIndex Cx c'.val / m = p := by
    rwa [sliceOf_even] at hslice
  set t := pairIndex Cx c'.val
  have hpm_add : (p + 1) * m = p * m + m := by ring
  have ht_lt : t < p * m + m := by
    have := Nat.lt_mul_div_succ t hm
    rw [hhs] at this
    have hcomm : m * (p + 1) = (p + 1) * m := Nat.mul_comm _ _
    omega
  have ht_ge : p * m ≤ t := by
    rw [← hhs]; exact Nat.div_mul_le_self t m
  have hshift := sliceOffset_add_shift (k := k) ⟨m, rfl⟩ hCw hCx c' hslice
  rw [hCw_half] at hshift
  rw [falconPackedSlots_even]
  by_cases hge : Cx / 2 ≤ c'.val
  · rw [falconOffset_of_ge hge] at hshift
    have ht_eq : t = Cx - 1 - c'.val := pairIndex_of_ge hge
    rw [← ht_eq] at hshift
    have hrem_le : t - p * m ≤ m - 1 := by omega
    have hmul : (Cx + 2) * (t - p * m) ≤ (Cx + 2) * (m - 1) := Nat.mul_le_mul_left _ hrem_le
    have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * t := by
      have : p * m + (t - p * m) = t := by omega
      calc
        (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * (p * m + (t - p * m)) := by ring
        _ = (Cx + 2) * t := by rw [this]
    have hcomm : (m - 1) * (Cx + 2) = (Cx + 2) * (m - 1) := Nat.mul_comm _ _
    omega
  · rw [falconOffset_of_lt (by omega)] at hshift
    have ht_eq : t = c'.val := pairIndex_of_lt (by omega)
    have hrew : Cx + c'.val * (Cx + 1) + c'.val = (Cx + 2) * c'.val + Cx := by ring
    have hrem_le : c'.val - p * m ≤ m - 1 := by omega
    have hmul : (Cx + 2) * (c'.val - p * m) ≤ (Cx + 2) * (m - 1) := Nat.mul_le_mul_left _ hrem_le
    have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (c'.val - p * m) = (Cx + 2) * c'.val := by
      have : p * m + (c'.val - p * m) = c'.val := by omega
      calc
        (Cx + 2) * (p * m) + (Cx + 2) * (c'.val - p * m) =
            (Cx + 2) * (p * m + (c'.val - p * m)) := by ring
        _ = (Cx + 2) * c'.val := by rw [this]
    have hcomm : (m - 1) * (Cx + 2) = (Cx + 2) * (m - 1) := Nat.mul_comm _ _
    omega

/-- Sharp wraparound bound for slice `p`:
`sliceOffset Cx Cw p c' + (p + 1) * (Cw / 2) ≤ falconPackedSlots Cx Cw`. -/
private lemma sliceOffset_wrap_bound {Cx Cw k p : ℕ} (hEven : Even Cw) (hCw : 2 ≤ Cw)
    (hCx : Cx = k * Cw) (c' : Fin Cx) (hslice : sliceOf Cx Cw c'.val = p) :
    sliceOffset Cx Cw p c'.val + (p + 1) * (Cw / 2) ≤ falconPackedSlots Cx Cw := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hCw_half : (m + m) / 2 = m := by omega
  have hCx_half : Cx / 2 = k * m := half_mul_even hCx
  have hhs : pairIndex Cx c'.val / m = p := by
    rwa [sliceOf_even] at hslice
  set t := pairIndex Cx c'.val
  have hpm_add : (p + 1) * m = p * m + m := by ring
  have ht_lt : t < p * m + m := by
    have := Nat.lt_mul_div_succ t hm
    rw [hhs] at this
    have hcomm : m * (p + 1) = (p + 1) * m := Nat.mul_comm _ _
    omega
  have ht_ge : p * m ≤ t := by
    rw [← hhs]; exact Nat.div_mul_le_self t m
  have hshift := sliceOffset_add_shift (k := k) ⟨m, rfl⟩ hCw hCx c' hslice
  rw [hCw_half] at hshift
  rw [falconPackedSlots_even, hCw_half]
  by_cases hge : Cx / 2 ≤ c'.val
  · rw [falconOffset_of_ge hge] at hshift
    have ht_eq : t = Cx - 1 - c'.val := pairIndex_of_ge hge
    rw [← ht_eq] at hshift
    have hrem_le : t - p * m ≤ m - 1 := by omega
    have hmul : (Cx + 2) * (t - p * m) ≤ (Cx + 2) * (m - 1) := Nat.mul_le_mul_left _ hrem_le
    have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * t := by
      have : p * m + (t - p * m) = t := by omega
      calc
        (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * (p * m + (t - p * m)) := by ring
        _ = (Cx + 2) * t := by rw [this]
    have hp1 : (p + 1) * m ≤ Cx := by
      have hCx2m : Cx = 2 * (k * m) := by rw [hCx]; ring
      have ht_km : t < k * m := by omega
      have hpm : p * m < k * m := lt_of_le_of_lt ht_ge ht_km
      have hp_lt : p < k := Nat.lt_of_mul_lt_mul_right hpm
      have h1 : (p + 1) * m ≤ k * m := Nat.mul_le_mul_right m hp_lt
      omega
    have hcomm : (m - 1) * (Cx + 2) = (Cx + 2) * (m - 1) := Nat.mul_comm _ _
    omega
  · rw [falconOffset_of_lt (by omega)] at hshift
    have ht_eq : t = c'.val := pairIndex_of_lt (by omega)
    have hrew : Cx + c'.val * (Cx + 1) + c'.val = (Cx + 2) * c'.val + Cx := by ring
    have hrem_le : c'.val - p * m ≤ m - 1 := by omega
    have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (c'.val - p * m) = (Cx + 2) * c'.val := by
      have : p * m + (c'.val - p * m) = c'.val := by omega
      calc
        (Cx + 2) * (p * m) + (Cx + 2) * (c'.val - p * m) =
            (Cx + 2) * (p * m + (c'.val - p * m)) := by ring
        _ = (Cx + 2) * c'.val := by rw [this]
    have hgap : (m - 1 - (c'.val - p * m)) * 1 ≤ (m - 1 - (c'.val - p * m)) * (Cx + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have hgap_split : (Cx + 2) * (c'.val - p * m) + (m - 1 - (c'.val - p * m)) * (Cx + 2) =
        (m - 1) * (Cx + 2) := by
      have : (c'.val - p * m) + (m - 1 - (c'.val - p * m)) = m - 1 := by omega
      calc
        (Cx + 2) * (c'.val - p * m) + (m - 1 - (c'.val - p * m)) * (Cx + 2)
            = ((c'.val - p * m) + (m - 1 - (c'.val - p * m))) * (Cx + 2) := by ring
        _ = (m - 1) * (Cx + 2) := by rw [this]
    omega

/-- Lower bound on any output channel index in slice `p`:
`Cx - 1 - p * (Cw / 2) ≤ sliceOffset Cx Cw p k' + k'`. -/
private lemma sliceOffset_output_lower {Cx Cw k p : ℕ} (hEven : Even Cw) (hCw : 2 ≤ Cw)
    (hCx : Cx = k * Cw) (k' : Fin Cx) (hslice : sliceOf Cx Cw k'.val = p) :
    Cx - 1 - p * (Cw / 2) ≤ sliceOffset Cx Cw p k'.val + k'.val := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hCw_half : (m + m) / 2 = m := by omega
  have hCx_half : Cx / 2 = k * m := half_mul_even hCx
  have hhs : pairIndex Cx k'.val / m = p := by
    rwa [sliceOf_even] at hslice
  set t := pairIndex Cx k'.val
  have ht_ge : p * m ≤ t := by
    rw [← hhs]; exact Nat.div_mul_le_self t m
  have hshift := sliceOffset_add_shift (k := k) ⟨m, rfl⟩ hCw hCx k' hslice
  rw [hCw_half] at hshift
  rw [hCw_half]
  by_cases hge : Cx / 2 ≤ k'.val
  · rw [falconOffset_of_ge hge] at hshift
    have ht_eq : t = Cx - 1 - k'.val := pairIndex_of_ge hge
    rw [← ht_eq] at hshift
    have h1 : (Cx + 2) * (p * m) + (t - p * m) ≤ (Cx + 2) * t := by
      have hmul : 1 * (t - p * m) ≤ (Cx + 2) * (t - p * m) := Nat.mul_le_mul_right _ (by omega)
      have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * t := by
        have : p * m + (t - p * m) = t := by omega
        calc
          (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) =
              (Cx + 2) * (p * m + (t - p * m)) := by ring
          _ = (Cx + 2) * t := by rw [this]
      omega
    omega
  · rw [falconOffset_of_lt (by omega)] at hshift
    have ht_eq : t = k'.val := pairIndex_of_lt (by omega)
    have hrew : Cx + k'.val * (Cx + 1) + k'.val = (Cx + 2) * k'.val + Cx := by ring
    have hmul : (Cx + 2) * (p * m) ≤ (Cx + 2) * k'.val := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Slice-`p` weight polynomial in `Polynomial R` (`Cx = k * Cw`, `main.tex:855-864`), after
dividing the full `Cx`-channel weight packing into `k` slices and removing leading zeros. -/
noncomputable def encodeSliceWeightPoly {R : Type*} [CommRing R] {Cx : ℕ} (d : ConvDims)
    (Cw p : ℕ) (W : Fin Cx → Fin d.R → Fin d.R → R) : Polynomial R :=
  encodeWeightByOffsets d (fun u : SliceChan Cx Cw p ↦ sliceOffset Cx Cw p u.val.val)
    (fun u ↦ W u.val)

/-- **Multi-Polynomial Slicing Correctness in `Polynomial R` (`main.tex:855-864`)**:
for `Cx = k * Cw` (`Even Cw`, `2 ≤ Cw`, `1 ≤ k`), multiplying `encodeInputPoly d X` by slice
`p = sliceOf Cx Cw k'`'s weight polynomial extracts `dwConv d X W k' i' j'`. -/
theorem falcon_dwconv_slice_poly_correct {R : Type*} [CommRing R] {Cx Cw k : ℕ}
    (hEven : Even Cw) (hCw : 2 ≤ Cw) (hk : 1 ≤ k) (hCx : Cx = k * Cw)
    (d : ConvDims)
    (X : Fin Cx → Fin d.H → Fin d.W → R)
    (W : Fin Cx → Fin d.R → Fin d.R → R)
    (k' : Fin Cx) (i' : Fin d.H') (j' : Fin d.W') :
    let p := sliceOf Cx Cw k'.val
    (encodeInputPoly d X * encodeSliceWeightPoly d Cw p W).coeff
        ((sliceOffset Cx Cw p k'.val + k'.val) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s) =
      dwConv d X W k' i' j' := by
  intro p
  rw [dwConv_apply]
  let u0 : SliceChan Cx Cw p := ⟨k', rfl⟩
  refine poly_mul_extract_of_unique d X
    (fun u : SliceChan Cx Cw p ↦ sliceOffset Cx Cw p u.val.val)
    (fun u ↦ W u.val) u0 k' ?_ i' j'
  intro u c hsum
  dsimp only [u0] at hsum
  have h1 := sliceOffset_add_shift hEven hCw hCx u.val u.property
  have h2 := sliceOffset_add_shift (p := p) hEven hCw hCx k' rfl
  have hcoll : falconOffset Cx Cx u.val.val + c.val = falconOffset Cx Cx k'.val + k'.val := by
    omega
  have hEvenCx : Even Cx := by rw [hCx]; exact even_mul_of_even hEven
  have hCx2 : 2 ≤ Cx := by
    have : 1 * 2 ≤ k * Cw := Nat.mul_le_mul hk hCw
    omega
  have ⟨huk, hck⟩ := falconOffset_no_collision hEvenCx hCx2 c u.val k' hcoll
  exact ⟨Subtype.ext huk, hck⟩

/-- Slice-`p` weight encoding in `Cslib.Negacyclic R N` (`main.tex:855-864, 927`). -/
def encodeSliceWeightNegacyclic {R : Type*} [CommRing R] {Cx Cw k : ℕ}
    (hEven : Even Cw) (hCw : 2 ≤ Cw) (hCx : Cx = k * Cw)
    (d : ConvDims) (N : ℕ) (hN : falconPackedSlots Cx Cw * d.area ≤ N) (p : ℕ)
    (W : Fin Cx → Fin d.R → Fin d.R → R) : Negacyclic R N :=
  encodeWeightNegacyclicByOffsets d N
    (fun u : SliceChan Cx Cw p ↦ sliceOffset Cx Cw p u.val.val) (by
      intro u
      have hlt : sliceOffset Cx Cw p u.val.val < falconPackedSlots Cx Cw :=
        lt_of_le_of_lt (Nat.le_add_right _ _)
          (sliceOffset_add_self_lt_slots hEven hCw hCx u.val u.property)
      have hko := d.kernelOffset_lt_area
      have hmul : (sliceOffset Cx Cw p u.val.val + 1) * d.area ≤
          falconPackedSlots Cx Cw * d.area := Nat.mul_le_mul_right _ hlt
      have hdist : (sliceOffset Cx Cw p u.val.val + 1) * d.area =
          sliceOffset Cx Cw p u.val.val * d.area + d.area := by ring
      omega) (fun u ↦ W u.val)

/-- Input fits in degree `N` whenever `falconPackedSlots Cx Cw * d.area ≤ N`. -/
theorem slice_input_fits {Cx Cw : ℕ} (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots Cx Cw * d.area ≤ N) : Cx * d.area ≤ N :=
  le_trans (Nat.mul_le_mul_right _ (le_falconPackedSlots Cx Cw)) hN

/-- Slice output index fits below `N` under `falconPackedSlots Cx Cw * d.area ≤ N`. -/
theorem slice_output_index_lt {Cx Cw k : ℕ} (hEven : Even Cw) (hCw : 2 ≤ Cw)
    (hCx : Cx = k * Cw) (d : ConvDims) (N : ℕ) (hN : falconPackedSlots Cx Cw * d.area ≤ N)
    (k' : Fin Cx) (i' : Fin d.H') (j' : Fin d.W') :
    let p := sliceOf Cx Cw k'.val
    (sliceOffset Cx Cw p k'.val + k'.val) * d.area + d.kernelOffset +
      i'.val * d.s * d.W + j'.val * d.s < N := by
  intro p
  have hslot := sliceOffset_add_self_lt_slots hEven hCw hCx k' rfl
  have hsp := d.output_spatial_lt_area i' j'
  have hmul : (sliceOffset Cx Cw p k'.val + k'.val + 1) * d.area ≤
      falconPackedSlots Cx Cw * d.area := Nat.mul_le_mul_right _ hslot
  have hdist : (sliceOffset Cx Cw p k'.val + k'.val + 1) * d.area =
      (sliceOffset Cx Cw p k'.val + k'.val) * d.area + d.area := by ring
  omega

/-- **Multi-Polynomial Slicing Correctness in `Cslib.Negacyclic R N` (`main.tex:855-864, 927`)**:
for `Cx = k * Cw` (`Even Cw`, `2 ≤ Cw`, `1 ≤ k`) and any degree `N` satisfying the exact
Section 4.3 constraint `falconPackedSlots Cx Cw * d.area ≤ N`, negacyclic multiplication of
`encodeInputNegacyclic` with slice `p = sliceOf Cx Cw k'`'s weight polynomial extracts
`dwConv d X W k' i' j'` with zero wraparound collision. -/
theorem falcon_dwconv_slice_negacyclic_correct {R : Type*} [CommRing R] {Cx Cw k : ℕ}
    (hEven : Even Cw) (hCw : 2 ≤ Cw) (hk : 1 ≤ k) (hCx : Cx = k * Cw)
    (d : ConvDims) (N : ℕ) (hN : falconPackedSlots Cx Cw * d.area ≤ N)
    (X : Fin Cx → Fin d.H → Fin d.W → R)
    (W : Fin Cx → Fin d.R → Fin d.R → R)
    (k' : Fin Cx) (i' : Fin d.H') (j' : Fin d.W') :
    let p := sliceOf Cx Cw k'.val
    (encodeInputNegacyclic d N (slice_input_fits d N hN) X *
      encodeSliceWeightNegacyclic hEven hCw hCx d N hN p W).coeffs
        ⟨(sliceOffset Cx Cw p k'.val + k'.val) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s,
          slice_output_index_lt hEven hCw hCx d N hN k' i' j'⟩ =
      dwConv d X W k' i' j' := by
  intro p
  rw [dwConv_apply]
  let u0 : SliceChan Cx Cw p := ⟨k', rfl⟩
  refine negacyclic_mul_extract_of_unique d N _ X _ _ _ u0 k' ?_ i' j' _ ?_
  · intro u c hsum
    dsimp only [u0] at hsum
    have h1 := sliceOffset_add_shift hEven hCw hCx u.val u.property
    have h2 := sliceOffset_add_shift (p := p) hEven hCw hCx k' rfl
    have hcoll : falconOffset Cx Cx u.val.val + c.val = falconOffset Cx Cx k'.val + k'.val := by
      omega
    have hEvenCx : Even Cx := by rw [hCx]; exact even_mul_of_even hEven
    have hCx2 : 2 ≤ Cx := by
      have : 1 * 2 ≤ k * Cw := Nat.mul_le_mul hk hCw
      omega
    have ⟨huk, hck⟩ := falconOffset_no_collision hEvenCx hCx2 c u.val k' hcoll
    exact ⟨Subtype.ext huk, hck⟩
  · intro u
    dsimp only [u0]
    have hu := sliceOffset_wrap_bound hEven hCw hCx u.val u.property
    have hk_lo := sliceOffset_output_lower (p := p) hEven hCw hCx k' rfl
    have hA := d.area_pos
    have hhalf : 1 ≤ Cw / 2 := by omega
    have hpm : p * (Cw / 2) + 1 ≤ (p + 1) * (Cw / 2) := by
      have : (p + 1) * (Cw / 2) = p * (Cw / 2) + Cw / 2 := by ring
      omega
    have hCx2 : 2 ≤ Cx := by
      have : 1 * 2 ≤ k * Cw := Nat.mul_le_mul hk hCw
      omega
    have hp_lt_k : p < k := by
      have hm_ex : ∃ m, Cw = m + m := hEven
      rcases hm_ex with ⟨m, hCw_m⟩
      have hCw_half : Cw / 2 = m := by omega
      have hCx_half : Cx / 2 = k * m := half_mul_even (by rw [hCx, hCw_m])
      have hCx_eq : Cx = 2 * (k * m) := by rw [hCx, hCw_m]; ring
      have ht_lt : pairIndex Cx k'.val < k * m := by
        by_cases hge : Cx / 2 ≤ k'.val
        · rw [pairIndex_of_ge hge]; omega
        · rw [pairIndex_of_lt (by omega)]; omega
      change pairIndex Cx k'.val / (Cw / 2) < k
      rw [hCw_half, Nat.div_lt_iff_lt_mul (by omega)]
      exact ht_lt
    have hpm_lt : p * (Cw / 2) < Cx := by
      have hm_ex : ∃ m, Cw = m + m := hEven
      rcases hm_ex with ⟨m, hCw_m⟩
      have hCw_half : Cw / 2 = m := by omega
      have hCx_eq : Cx = 2 * (k * m) := by rw [hCx, hCw_m]; ring
      rw [hCw_half]
      have : p * m < k * m := Nat.mul_lt_mul_of_pos_right hp_lt_k (by omega)
      omega
    have h1 : (Cx + sliceOffset Cx Cw p u.val.val) * d.area ≤
        (falconPackedSlots Cx Cw + (Cx - 1 - p * (Cw / 2))) * d.area := by
      refine Nat.mul_le_mul_right d.area ?_
      omega
    have h2 : (falconPackedSlots Cx Cw + (Cx - 1 - p * (Cw / 2))) * d.area ≤
        N + (sliceOffset Cx Cw p k'.val + k'.val) * d.area := by
      have hmul : (Cx - 1 - p * (Cw / 2)) * d.area ≤
          (sliceOffset Cx Cw p k'.val + k'.val) * d.area := Nat.mul_le_mul_right d.area hk_lo
      have hdist : (falconPackedSlots Cx Cw + (Cx - 1 - p * (Cw / 2))) * d.area =
          falconPackedSlots Cx Cw * d.area + (Cx - 1 - p * (Cw / 2)) * d.area := by ring
      omega
    have hdist2 : (Cx + sliceOffset Cx Cw p u.val.val) * d.area =
        Cx * d.area + sliceOffset Cx Cw p u.val.val * d.area := by ring
    have hCpos : 1 ≤ Cx * d.area := Nat.mul_pos (by omega) hA
    omega

/-! ### 6. Formalization Note: Insufficiency of `max(Cx*H*W, Cw*R*R) ≤ N` (`main.tex:831-832`) -/

/-- Counterexample witness for `## Formalization Notes` (`main.tex:831-832`):
the simplified condition `max (Cx * H * W) (Cw * R * R) ≤ N` holds for `Cx = Cw = 4`, `H = W = 2`,
`R = 1`, `N = 16`, yet the weight monomial degree `falconOffset 4 4 1 * (H * W) = 36` exceeds `N`
(and the required Section 4.3 slot bound is `falconPackedSlots 4 4 * (H * W) = 44 ≤ N`). -/
theorem simplified_degree_bound_insufficient :
    let Cx := 4
    let Cw := 4
    let H := 2
    let W := 2
    let R := 1
    let N := 16
    Even Cw ∧ Cx = Cw ∧ max (Cx * H * W) (Cw * R * R) ≤ N ∧
      N ≤ falconOffset Cx Cw 1 * (H * W) ∧
      N < falconPackedSlots Cx Cw * (H * W) := by
  refine ⟨⟨2, rfl⟩, rfl, ?_, ?_, ?_⟩ <;> decide

end Papers.arxiv_2308_13189

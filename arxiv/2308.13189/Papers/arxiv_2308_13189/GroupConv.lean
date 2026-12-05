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

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2308_13189.Defs
public import Papers.arxiv_2308_13189.Packing
public import Papers.arxiv_2308_13189.Superstring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Falcon: Extension of Zero-Aware Greedy Packing to Group Convolutions

Formalization of Section 4.4 (`main.tex:935-947`) of Tianshi Xu, Meng Li, Runsheng Wang, and Ru
Huang, *"Falcon: Accelerating Homomorphically Encrypted Convolutions for Efficient Private Mobile
Network Inference"* (`arXiv:2308.13189`). Each group of `G` channels acts as a macro-unit packed
across `M = C / G` groups via `falconOffset M M`, while intra-group channels use Cheetah's reversed
channel ordering `G - 1 - c`.

## Main definitions

* `Papers.arxiv_2308_13189.flattenGroupInput`: flattens `Fin M → Fin G → Fin H → Fin W → R` to
  `Fin (M * G) → Fin H → Fin W → R`.
* `Papers.arxiv_2308_13189.encodeGroupInputPoly`,
  `Papers.arxiv_2308_13189.encodeGroupWeightPoly`: polynomial encodings over `Polynomial R`.
* `Papers.arxiv_2308_13189.encodeGroupInputNegacyclic`,
  `Papers.arxiv_2308_13189.encodeGroupWeightNegacyclic`: negacyclic encodings in
  `Cslib.Negacyclic R N`.

## Main results

* `Papers.arxiv_2308_13189.falcon_groupConv_poly_correct`: exact 2D group convolution extraction
  in `Polynomial R` (`main.tex:935-947`).
* `Papers.arxiv_2308_13189.falcon_groupConv_negacyclic_correct`: exact 2D group convolution
  extraction in `Cslib.Negacyclic R N` under `falconPackedSlots M M * (G * d.area) ≤ N`, with zero
  negacyclic wraparound interference (`main.tex:935-947`).
-/

public section

namespace Papers.arxiv_2308_13189

open Cslib

/-- Flattened group-input tensor `X : Fin M → Fin G → Fin d.H → Fin d.W → R` indexed over
`Fin (M * G)` by `(g, c) ↦ g * G + c`. -/
def flattenGroupInput {R : Type*} {M G : ℕ} {d : ConvDims}
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R) : Fin (M * G) → Fin d.H → Fin d.W → R :=
  fun gc ↦
    have hG : 0 < G := by
      by_contra h0
      have hG0 : G = 0 := by omega
      have hmul0 : M * G = 0 := by rw [hG0, mul_zero]
      have hlt := gc.isLt
      omega
    X ⟨gc.val / G, (Nat.div_lt_iff_lt_mul hG).mpr gc.isLt⟩ ⟨gc.val % G, Nat.mod_lt _ hG⟩

/-- Group convolution input polynomial in `Polynomial R` (`main.tex:939-946`):
places `X g c i j` at degree `(g * G + c) * H * W + i * W + j`. -/
noncomputable def encodeGroupInputPoly {R : Type*} [CommRing R] {M G : ℕ} (d : ConvDims)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R) : Polynomial R :=
  encodeInputPoly d (flattenGroupInput X)

/-- Group convolution weight polynomial for output intra-group filter `r : Fin G` across all `M`
groups (`main.tex:939-946`): packs group `g` at macro-slot `falconOffset M M g` using Cheetah's
reversed intra-group channel order `G - 1 - c`. -/
noncomputable def encodeGroupWeightPoly {R : Type*} [CommRing R] {M G : ℕ} (d : ConvDims)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R) (r : Fin G) : Polynomial R :=
  encodeWeightByOffsets d
    (fun gc : Fin M × Fin G ↦ falconOffset M M gc.1.val * G + (G - 1 - gc.2.val))
    (fun gc ↦ W gc.1 r gc.2)

/-- Group-level channel matching lemma: when `M` is even (`M ≥ 2`) and `G ≥ 1`,
`(g' * G + c') + (falconOffset M M g'' * G + (G - 1 - c'')) =
(falconOffset M M g + g) * G + (G - 1)` forces `g' = g`, `g'' = g`, and `c' = c''`. -/
private lemma group_channel_match {M G : ℕ} (hEven : Even M) (hM : 2 ≤ M) (hG : 1 ≤ G)
    (g' g'' g : Fin M) (c' c'' : Fin G)
    (heq : (g'.val * G + c'.val) + (falconOffset M M g''.val * G + (G - 1 - c''.val)) =
      (falconOffset M M g.val + g.val) * G + (G - 1)) :
    g'' = g ∧ g' = g ∧ c' = c'' := by
  have h1 : (g'.val + falconOffset M M g''.val) * G + c'.val + (G - 1) =
      (falconOffset M M g.val + g.val) * G + c''.val + (G - 1) := by
    have hc'' : c''.val ≤ G - 1 := by omega
    have hdist : (g'.val + falconOffset M M g''.val) * G =
        g'.val * G + falconOffset M M g''.val * G := by ring
    omega
  have h2 : (g'.val + falconOffset M M g''.val) * G + c'.val =
      (falconOffset M M g.val + g.val) * G + c''.val := by omega
  have hdiv1 : ((g'.val + falconOffset M M g''.val) * G + c'.val) / G =
      g'.val + falconOffset M M g''.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt c'.isLt, Nat.add_zero]
  have hdiv2 : ((falconOffset M M g.val + g.val) * G + c''.val) / G =
      falconOffset M M g.val + g.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt c''.isLt, Nat.add_zero]
  have hgrp : falconOffset M M g''.val + g'.val = falconOffset M M g.val + g.val := by
    have := hdiv1.symm.trans ((congrArg (· / G) h2).trans hdiv2)
    omega
  have ⟨hg'', hg'⟩ := falconOffset_no_collision hEven hM g' g'' g hgrp
  have hcc : c' = c'' := Fin.ext (by
    have : g'.val + falconOffset M M g''.val = falconOffset M M g.val + g.val := by omega
    rw [this] at h2
    omega)
  exact ⟨hg'', hg', hcc⟩

/-- Collapse the group-convolution 6-fold indicator sum to `groupConv`. -/
private lemma collapse_group_six_sum {R : Type*} [CommRing R] {M G : ℕ} (d : ConvDims)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R)
    (g : Fin M) (r : Fin G) (i' : Fin d.H') (j' : Fin d.W') :
    (∑ gc_w : Fin M × Fin G, ∑ l : Fin d.R, ∑ l' : Fin d.R,
      ∑ gc_in : Fin (M * G), ∑ i : Fin d.H, ∑ j : Fin d.W,
        if gc_w.1 = g ∧ gc_in.val = g.val * G + gc_w.2.val ∧
            i = d.inRow i' l ∧ j = d.inCol j' l'
        then X g gc_w.2 i j * W g r gc_w.2 l l' else 0) =
    groupConv d X W g r i' j' := by
  rw [groupConv_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun l' _ ↦ ?_
    let target_in : Fin (M * G) := ⟨g.val * G + c.val, by
      have hmul : (g.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G g.isLt
      have hdist : (g.val + 1) * G = g.val * G + G := by ring
      omega⟩
    rw [Finset.sum_eq_single target_in]
    · rw [Finset.sum_eq_single (d.inRow i' l)]
      · rw [Finset.sum_eq_single (d.inCol j' l')]
        · simp [target_in]
        · intro j _ hj; simp only [hj, and_false, ↓reduceIte]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [hi, false_and, and_false, ↓reduceIte]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro gc_in _ hne
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hval_ne : gc_in.val ≠ g.val * G + c.val := fun h ↦ hne (Fin.ext h)
      simp only [hval_ne, false_and, and_false, ↓reduceIte]
    · intro ht; exact absurd (Finset.mem_univ target_in) ht
  · intro g' _ hg'
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun l' _ ↦ Finset.sum_eq_zero fun gc_in _ ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [hg', false_and, ↓reduceIte]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Shared term-simplification lemma for group convolution channel+spatial matching. -/
private lemma group_term_rewrite {R : Type*} [CommRing R] {M G : ℕ}
    (hEven : Even M) (hM : 2 ≤ M) (hG : 1 ≤ G) (d : ConvDims)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R)
    (g : Fin M) (r : Fin G) (i' : Fin d.H') (j' : Fin d.W')
    (gc_w : Fin M × Fin G) (l l' : Fin d.R)
    (gc_in : Fin (M * G)) (i : Fin d.H) (j : Fin d.W) :
    (if (gc_in.val * d.area + i.val * d.W + j.val) +
          ((falconOffset M M gc_w.1.val * G + (G - 1 - gc_w.2.val)) * d.area +
            d.kernelOffset - l.val * d.W - l'.val) =
        ((falconOffset M M g.val + g.val) * G + (G - 1)) * d.area +
          d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s
      then flattenGroupInput X gc_in i j * W gc_w.1 r gc_w.2 l l' else 0) =
    (if gc_w.1 = g ∧ gc_in.val = g.val * G + gc_w.2.val ∧
          i = d.inRow i' l ∧ j = d.inCol j' l'
      then X g gc_w.2 i j * W g r gc_w.2 l l' else 0) := by
  simp only [index_match_iff]
  set T := (falconOffset M M g.val + g.val) * G + (G - 1)
  let g_in : Fin M := ⟨gc_in.val / G, (Nat.div_lt_iff_lt_mul hG).mpr gc_in.isLt⟩
  let c_in : Fin G := ⟨gc_in.val % G, Nat.mod_lt _ hG⟩
  have hdivmod : g_in.val * G + c_in.val = gc_in.val := by
    simpa [g_in, c_in, Nat.mul_comm] using Nat.div_add_mod gc_in.val G
  have hiff :
      (gc_in.val + (falconOffset M M gc_w.1.val * G + (G - 1 - gc_w.2.val)) = T ∧
        i = d.inRow i' l ∧ j = d.inCol j' l') ↔
      (gc_w.1 = g ∧ gc_in.val = g.val * G + gc_w.2.val ∧
        i = d.inRow i' l ∧ j = d.inCol j' l') := by
    constructor
    · rintro ⟨hch, hi, hj⟩
      have hch' : (g_in.val * G + c_in.val) +
          (falconOffset M M gc_w.1.val * G + (G - 1 - gc_w.2.val)) = T := by
        rwa [hdivmod]
      have ⟨hgw, hgin, hcc⟩ := group_channel_match hEven hM hG g_in gc_w.1 g c_in gc_w.2 hch'
      refine ⟨hgw, ?_, hi, hj⟩
      rw [← hdivmod, hgin, hcc]
    · rintro ⟨hgw, hgc, hi, hj⟩
      refine ⟨?_, hi, hj⟩
      rw [hgc, hgw]
      have hdist : (falconOffset M M g.val + g.val) * G =
          falconOffset M M g.val * G + g.val * G := by ring
      have hc : gc_w.2.val ≤ G - 1 := by omega
      omega
  by_cases hcond : gc_w.1 = g ∧ gc_in.val = g.val * G + gc_w.2.val ∧
      i = d.inRow i' l ∧ j = d.inCol j' l'
  · have hcond1 := hiff.mpr hcond
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond1), ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    rcases hcond with ⟨hgw, hgc, _, _⟩
    have hflat : flattenGroupInput X gc_in i j = X g gc_w.2 i j := by
      simp only [flattenGroupInput]
      have hdiv : gc_in.val / G = g.val := by
        rw [hgc, Nat.mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt gc_w.2.isLt, Nat.add_zero]
      have hmod : gc_in.val % G = gc_w.2.val := by
        rw [hgc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt gc_w.2.isLt]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
    rw [hflat, hgw]
  · have hcond1 : ¬(gc_in.val + (falconOffset M M gc_w.1.val * G + (G - 1 - gc_w.2.val)) = T ∧
        i = d.inRow i' l ∧ j = d.inCol j' l') := fun h ↦ hcond (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond1),
      ite_eq_right_of_eq_false _ _ (eq_false hcond)]

/-- **Group Convolution Correctness in `Polynomial R` (Section 4.4, `main.tex:935-947`)**:
for even `M ≥ 2` groups of size `G ≥ 1`, multiplying `encodeGroupInputPoly d X` by
`encodeGroupWeightPoly d W r` extracts `groupConv d X W g r i' j'` at degree
`((falconOffset M M g + g) * G + (G - 1)) * H * W + O + i' * s * W + j' * s`. -/
theorem falcon_groupConv_poly_correct {R : Type*} [CommRing R] {M G : ℕ}
    (hEven : Even M) (hM : 2 ≤ M) (hG : 1 ≤ G) (d : ConvDims)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R)
    (g : Fin M) (r : Fin G) (i' : Fin d.H') (j' : Fin d.W') :
    (encodeGroupInputPoly d X * encodeGroupWeightPoly d W r).coeff
        (((falconOffset M M g.val + g.val) * G + (G - 1)) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s) =
      groupConv d X W g r i' j' := by
  simp only [encodeGroupInputPoly, encodeGroupWeightPoly]
  rw [encodeInputPoly_mul_encodeWeightByOffsets_coeff]
  rw [← collapse_group_six_sum d X W g r i' j']
  refine Finset.sum_congr rfl fun gc_w _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun gc_in _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact group_term_rewrite hEven hM hG d X W g r i' j' gc_w l l' gc_in i j

/-- Helper: `(M * G) * d.area ≤ N` follows from `falconPackedSlots M M * (G * d.area) ≤ N`. -/
theorem group_input_fits {M G : ℕ} (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots M M * (G * d.area) ≤ N) : (M * G) * d.area ≤ N := by
  have hle : M ≤ falconPackedSlots M M := le_falconPackedSlots M M
  have h1 : M * (G * d.area) ≤ falconPackedSlots M M * (G * d.area) :=
    Nat.mul_le_mul_right _ hle
  have hassoc : (M * G) * d.area = M * (G * d.area) := Nat.mul_assoc M G d.area
  omega

/-- Group convolution input encoding in `Cslib.Negacyclic R N`. -/
def encodeGroupInputNegacyclic {R : Type*} [CommRing R] {M G : ℕ} (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots M M * (G * d.area) ≤ N)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R) : Negacyclic R N :=
  encodeInputNegacyclic d N (group_input_fits d N hN) (flattenGroupInput X)

/-- Group convolution weight encoding in `Cslib.Negacyclic R N` for intra-group filter `r : Fin G`.
-/
def encodeGroupWeightNegacyclic {R : Type*} [CommRing R] {M G : ℕ}
    (hEven : Even M) (hM : 2 ≤ M) (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots M M * (G * d.area) ≤ N)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R) (r : Fin G) : Negacyclic R N :=
  encodeWeightNegacyclicByOffsets d N
    (fun gc : Fin M × Fin G ↦ falconOffset M M gc.1.val * G + (G - 1 - gc.2.val)) (by
      intro gc
      have hslot := falconOffset_lt_slots hEven hM gc.1
      have hko := d.kernelOffset_lt_area
      have hch : falconOffset M M gc.1.val * G + (G - 1 - gc.2.val) + 1 ≤
          falconPackedSlots M M * G := by
        have h1 : (falconOffset M M gc.1.val + 1) * G ≤ falconPackedSlots M M * G :=
          Nat.mul_le_mul_right G hslot
        have hdist : (falconOffset M M gc.1.val + 1) * G = falconOffset M M gc.1.val * G + G := by
          ring
        have hGpos : 1 ≤ G := by have := gc.2.isLt; omega
        omega
      have hmul : (falconOffset M M gc.1.val * G + (G - 1 - gc.2.val) + 1) * d.area ≤
          (falconPackedSlots M M * G) * d.area := Nat.mul_le_mul_right d.area hch
      have hdist : (falconOffset M M gc.1.val * G + (G - 1 - gc.2.val) + 1) * d.area =
          (falconOffset M M gc.1.val * G + (G - 1 - gc.2.val)) * d.area + d.area := by ring
      have hassoc : (falconPackedSlots M M * G) * d.area =
          falconPackedSlots M M * (G * d.area) := Nat.mul_assoc _ _ _
      omega) (fun gc ↦ W gc.1 r gc.2)

/-- Group convolution output degree fits below `N` under
`falconPackedSlots M M * (G * d.area) ≤ N`. -/
theorem group_output_index_lt {M G : ℕ} (hEven : Even M) (hM : 2 ≤ M) (hG : 1 ≤ G)
    (d : ConvDims) (N : ℕ) (hN : falconPackedSlots M M * (G * d.area) ≤ N)
    (g : Fin M) (i' : Fin d.H') (j' : Fin d.W') :
    ((falconOffset M M g.val + g.val) * G + (G - 1)) * d.area + d.kernelOffset +
      i'.val * d.s * d.W + j'.val * d.s < N := by
  have hslot := falconOffset_add_self_lt_slots hEven hM g
  have hsp := d.output_spatial_lt_area i' j'
  have hch : (falconOffset M M g.val + g.val) * G + (G - 1) + 1 ≤ falconPackedSlots M M * G := by
    have h1 : (falconOffset M M g.val + g.val + 1) * G ≤ falconPackedSlots M M * G :=
      Nat.mul_le_mul_right G hslot
    have hdist : (falconOffset M M g.val + g.val + 1) * G =
        (falconOffset M M g.val + g.val) * G + G := by ring
    omega
  have hmul : ((falconOffset M M g.val + g.val) * G + (G - 1) + 1) * d.area ≤
      (falconPackedSlots M M * G) * d.area := Nat.mul_le_mul_right d.area hch
  have hdist : ((falconOffset M M g.val + g.val) * G + (G - 1) + 1) * d.area =
      ((falconOffset M M g.val + g.val) * G + (G - 1)) * d.area + d.area := by ring
  have hassoc : (falconPackedSlots M M * G) * d.area =
      falconPackedSlots M M * (G * d.area) := Nat.mul_assoc _ _ _
  omega

/-- **Group Convolution Correctness in `Cslib.Negacyclic R N` (Section 4.4, `main.tex:935-947`)**:
for even `M ≥ 2` groups of size `G ≥ 1` and degree `N ≥ falconPackedSlots M M * (G * d.area)`,
negacyclic polynomial multiplication computes `groupConv d X W g r i' j'` with zero wraparound
collision. -/
theorem falcon_groupConv_negacyclic_correct {R : Type*} [CommRing R] {M G : ℕ}
    (hEven : Even M) (hM : 2 ≤ M) (hG : 1 ≤ G) (d : ConvDims) (N : ℕ)
    (hN : falconPackedSlots M M * (G * d.area) ≤ N)
    (X : Fin M → Fin G → Fin d.H → Fin d.W → R)
    (W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → R)
    (g : Fin M) (r : Fin G) (i' : Fin d.H') (j' : Fin d.W') :
    (encodeGroupInputNegacyclic d N hN X *
      encodeGroupWeightNegacyclic hEven hM d N hN W r).coeffs
        ⟨((falconOffset M M g.val + g.val) * G + (G - 1)) * d.area + d.kernelOffset +
          i'.val * d.s * d.W + j'.val * d.s,
          group_output_index_lt hEven hM hG d N hN g i' j'⟩ =
      groupConv d X W g r i' j' := by
  simp only [encodeGroupInputNegacyclic, encodeGroupWeightNegacyclic]
  rw [encodeInputNegacyclic_mul_encodeWeightNegacyclicByOffsets_coeffs]
  · rw [← collapse_group_six_sum d X W g r i' j']
    refine Finset.sum_congr rfl fun gc_w _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun gc_in _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact group_term_rewrite hEven hM hG d X W g r i' j' gc_w l l' gc_in i j
  · intro gc_w
    set T := (falconOffset M M g.val + g.val) * G + (G - 1)
    have hu := falconOffset_add_half_le_slots hEven hM gc_w.1
    have hg_lo := sub_one_le_falconOffset_add_self hEven hM g
    have hhalf : 1 ≤ M / 2 := by omega
    have hle1 : falconOffset M M gc_w.1.val * G + (G - 1 - gc_w.2.val) ≤
        falconOffset M M gc_w.1.val * G + (G - 1) := by omega
    have hle2 := Nat.mul_le_mul_right d.area hle1
    have hch_le : M * G + (falconOffset M M gc_w.1.val * G + (G - 1)) ≤
        falconPackedSlots M M * G + T := by
      have hM1 : M + falconOffset M M gc_w.1.val ≤
          falconPackedSlots M M + (falconOffset M M g.val + g.val) := by omega
      have hmul := Nat.mul_le_mul_right G hM1
      have hL : (M + falconOffset M M gc_w.1.val) * G =
          M * G + falconOffset M M gc_w.1.val * G := by ring
      have hR : (falconPackedSlots M M + (falconOffset M M g.val + g.val)) * G =
          falconPackedSlots M M * G + (falconOffset M M g.val + g.val) * G := by ring
      omega
    have hmul_area := Nat.mul_le_mul_right d.area hch_le
    have hL2 : (M * G + (falconOffset M M gc_w.1.val * G + (G - 1))) * d.area =
        M * G * d.area + (falconOffset M M gc_w.1.val * G + (G - 1)) * d.area := by ring
    have hR2 : (falconPackedSlots M M * G + T) * d.area =
        falconPackedSlots M M * (G * d.area) + T * d.area := by ring
    have hMG_pos : 1 ≤ M * G * d.area :=
      Nat.mul_pos (Nat.mul_pos (by omega) hG) d.area_pos
    change M * G * d.area - 1 +
      ((falconOffset M M gc_w.1.val * G + (G - 1 - gc_w.2.val)) * d.area + d.kernelOffset) <
      N + (T * d.area + d.kernelOffset + i'.val * d.s * d.W + j'.val * d.s)
    omega

/-- Non-degenerate intended-domain witness for Section 4.4 group convolution (`M = 4` groups of
`G = 2` channels, `H = W = 4`, `R = 3`, `s = 1`, `N = 352 = 11 * 2 * 16`) over `ℤ`. -/
theorem falcon_groupConv_nonvacuity :
    let d : ConvDims :=
      { H := 4, W := 4, R := 3, s := 1, H' := 2, W' := 2,
        hR_pos := by omega, hs_pos := by omega, hRH := by omega, hRW := by omega,
        hH'_valid := fun i' ↦ by omega, hW'_valid := fun j' ↦ by omega }
    let M := 4
    let G := 2
    let N := 352
    let X : Fin M → Fin G → Fin d.H → Fin d.W → ℤ :=
      fun g c i j ↦ (g.val + 1 : ℤ) * (c.val + 2 : ℤ) + i.val + 3 * j.val
    let W : Fin M → Fin G → Fin G → Fin d.R → Fin d.R → ℤ :=
      fun g r c l l' ↦ (g.val + r.val + c.val + 1 : ℤ) + l.val + l'.val
    let hEven : Even M := ⟨2, rfl⟩
    let hM : 2 ≤ M := by omega
    let hG : 1 ≤ G := by omega
    let hN : falconPackedSlots M M * (G * d.area) ≤ N := by decide
    (encodeGroupInputNegacyclic d N hN X *
      encodeGroupWeightNegacyclic hEven hM d N hN W ⟨1, by decide⟩).coeffs
        ⟨((falconOffset M M 2 + 2) * G + (G - 1)) * d.area + d.kernelOffset +
          1 * d.s * d.W + 1 * d.s,
          group_output_index_lt hEven hM hG d N hN ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩⟩ =
      groupConv d X W ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
    groupConv d X W ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ≠ 0 := by
  intro d M G N X W hEven hM hG hN
  refine ⟨falcon_groupConv_negacyclic_correct hEven hM hG d N hN X W
    ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩, ?_⟩
  rw [groupConv_apply]
  simp only [d, X, W]
  decide

end Papers.arxiv_2308_13189

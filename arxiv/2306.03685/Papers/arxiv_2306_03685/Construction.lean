module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Explicit Construction of `(s, k)`-Clash-Free Permutations and Periodic Planar Packings

This module develops the general bi-infinite `(a, b)` periodic planar rectangle-packing disjointness
and torus-projection machinery, and formalizes the explicit `(s, k)`-clash-free permutation
construction and lattice proof of Theorem `thm:existence` from `arXiv:2306.03685`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_03685.intPrefixSum`, `Papers.arxiv_2306_03685.planarCorner`,
  `Papers.arxiv_2306_03685.planarRect`: bi-infinite prefix sums and lower-left corners / cell sets
  of the `(a, b)` planar `s × k` rectangle packing.
- `Papers.arxiv_2306_03685.planarCorner_rect_disjoint`,
  `Papers.arxiv_2306_03685.planarCorner_rect_disjoint_periodic`,
  `Papers.arxiv_2306_03685.pairwiseDisjoint_planarRect`: pairwise disjointness of the `s × k`
  rectangles in `ℤ × ℤ` for general (and periodic) positive gap sequences `a, b`.
- `Papers.arxiv_2306_03685.isClashFree_of_planarCorner`,
  `Papers.arxiv_2306_03685.isClashFree_of_planarCorner_periodic`: general periodic `(a, b)`
  lattice-projection bridge showing that any permutation whose graph lifts to `planarCorner a b s k`
  is `(s, k)`-clash-free on `ZMod n`.
- `Papers.arxiv_2306_03685.coordEquiv`, `Papers.arxiv_2306_03685.exists_unique_coord`:
  unique coordinate decomposition `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s ≃ ZMod n`.
- `Papers.arxiv_2306_03685.constructionMap`, `Papers.arxiv_2306_03685.constructionPerm`:
  explicit permutation `((α * d_k + i) * s + j) ↦ j * k - i - α * d_s * d_k` on `ZMod n`.
- `Papers.arxiv_2306_03685.thm_existence`, `Papers.arxiv_2306_03685.le_sigma_of_dvd`:
  existence of an `(s, k)`-clash-free permutation whenever `d_s * d_k ∣ n`, `r < k`, and `r < s`.

## Source correspondence

- `main.tex` (`sec:construction`, lines 344–462):
  Theorem `thm:existence`, coordinate decomposition, explicit permutation `π`, gap parameters
  `a, b`, lattice `L`, and planar-to-toroidal rectangle packing.
- `main.tex` (`sec:morestructure`, lines 588–603):
  general bi-infinite `(a, b)` planar rectangle packing and lattice periodicity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### General Bi-Infinite `(a, b)` Planar Rectangle Packing and Torus Bridge -/

/-- Bi-infinite prefix sum of an integer sequence `f : ℤ → ℤ`, normalized by
`intPrefixSum f 0 = 0` and `intPrefixSum f (z + 1) = intPrefixSum f z + f z` for all `z : ℤ`. -/
@[expose] def intPrefixSum (f : ℤ → ℤ) (z : ℤ) : ℤ :=
  if 0 ≤ z then
    ∑ t ∈ Finset.range z.toNat, f (t : ℤ)
  else
    -∑ t ∈ Finset.range (-z).toNat, f (z + (t : ℤ))

/-- Definitional unfolding of `intPrefixSum`. -/
theorem intPrefixSum_def (f : ℤ → ℤ) (z : ℤ) :
    intPrefixSum f z =
      if 0 ≤ z then
        ∑ t ∈ Finset.range z.toNat, f (t : ℤ)
      else
        -∑ t ∈ Finset.range (-z).toNat, f (z + (t : ℤ)) := rfl

/-- Evaluation of `intPrefixSum` at `0`. -/
@[simp]
theorem intPrefixSum_zero (f : ℤ → ℤ) : intPrefixSum f 0 = 0 := by
  simp [intPrefixSum]

/-- On non-negative integers `m : ℕ`, `intPrefixSum f m` is `∑ t ∈ Finset.range m, f t`. -/
@[simp]
theorem intPrefixSum_natCast (f : ℤ → ℤ) (m : ℕ) :
    intPrefixSum f (m : ℤ) = ∑ t ∈ Finset.range m, f (t : ℤ) := by
  rw [intPrefixSum_def]
  split_ifs with h
  · simp
  · exact absurd (Int.natCast_nonneg m) h

/-- One-step recurrence `intPrefixSum f (z + 1) = intPrefixSum f z + f z`. -/
@[simp]
theorem intPrefixSum_add_one (f : ℤ → ℤ) (z : ℤ) :
    intPrefixSum f (z + 1) = intPrefixSum f z + f z := by
  rw [intPrefixSum_def, intPrefixSum_def]
  split_ifs with h1 h2
  · have hto : (z + 1).toNat = z.toNat + 1 := by omega
    rw [hto, Finset.sum_range_succ, Int.toNat_of_nonneg h2]
  · have hzm1 : z = -1 := by omega
    subst hzm1
    simp
  · omega
  · have hto : (-z).toNat = (-(z + 1)).toNat + 1 := by omega
    rw [hto, Finset.sum_range_succ']
    have hshift :
        ∑ x ∈ Finset.range (-(z + 1)).toNat, f (z + ((x + 1 : ℕ) : ℤ)) =
          ∑ x ∈ Finset.range (-(z + 1)).toNat, f (z + 1 + (x : ℤ)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast
      ring_nf
    rw [hshift]
    simp only [Nat.cast_zero, add_zero]
    omega

/-- Shifting `intPrefixSum` by a non-negative integer `k : ℕ`. -/
theorem intPrefixSum_add_natCast (f : ℤ → ℤ) (u : ℤ) (k : ℕ) :
    intPrefixSum f (u + (k : ℤ)) = intPrefixSum f u + ∑ t ∈ Finset.range k, f (u + (t : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show u + ((k + 1 : ℕ) : ℤ) = (u + (k : ℤ)) + 1 by push_cast; ring,
      intPrefixSum_add_one, ih, Finset.sum_range_succ]
    ring

/-- Difference `intPrefixSum f v - intPrefixSum f u` for `u ≤ v`. -/
theorem intPrefixSum_sub_of_le (f : ℤ → ℤ) {u v : ℤ} (huv : u ≤ v) :
    intPrefixSum f v - intPrefixSum f u =
      ∑ t ∈ Finset.range (v - u).toNat, f (u + (t : ℤ)) := by
  have hv : v = u + ((v - u).toNat : ℤ) := by omega
  conv_lhs => rw [hv, intPrefixSum_add_natCast]
  ring

private theorem sum_range_periodic (f : ℤ → ℤ) (d : ℕ) (hper : ∀ t : ℤ, f (t + d) = f t)
    (m : ℤ) : ∑ t ∈ Finset.range d, f (m + (t : ℤ)) = ∑ t ∈ Finset.range d, f (t : ℤ) := by
  induction m using Int.induction_on with
  | zero => simp only [zero_add]
  | succ k ih =>
    have h1 :
        (∑ t ∈ Finset.range d, f ((k + 1 : ℤ) + (t : ℤ))) + f (k : ℤ) =
          ∑ t ∈ Finset.range (d + 1), f ((k : ℤ) + (t : ℤ)) := by
      rw [Finset.sum_range_succ']
      have hcon :
          ∑ x ∈ Finset.range d, f ((k : ℤ) + ((x + 1 : ℕ) : ℤ)) =
            ∑ t ∈ Finset.range d, f ((k + 1 : ℤ) + (t : ℤ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        push_cast
        ring_nf
      rw [hcon, Nat.cast_zero, add_zero]
    have h2 :
        ∑ t ∈ Finset.range (d + 1), f ((k : ℤ) + (t : ℤ)) =
          (∑ t ∈ Finset.range d, f ((k : ℤ) + (t : ℤ))) + f (k : ℤ) := by
      rw [Finset.sum_range_succ, hper (k : ℤ)]
    linarith
  | pred k ih =>
    have h1 :
        (∑ t ∈ Finset.range d, f ((-(k : ℤ) : ℤ) + (t : ℤ))) + f (-(k : ℤ) - 1) =
          ∑ t ∈ Finset.range (d + 1), f ((-(k : ℤ) - 1) + (t : ℤ)) := by
      rw [Finset.sum_range_succ']
      have hcon :
          ∑ x ∈ Finset.range d, f ((-(k : ℤ) - 1) + ((x + 1 : ℕ) : ℤ)) =
            ∑ t ∈ Finset.range d, f ((-(k : ℤ) : ℤ) + (t : ℤ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        push_cast
        ring_nf
      rw [hcon, Nat.cast_zero, add_zero]
    have h2 :
        ∑ t ∈ Finset.range (d + 1), f ((-(k : ℤ) - 1) + (t : ℤ)) =
          (∑ t ∈ Finset.range d, f ((-(k : ℤ) - 1) + (t : ℤ))) + f (-(k : ℤ) - 1) := by
      rw [Finset.sum_range_succ, hper (-(k : ℤ) - 1)]
    linarith

/-- Periodicity of `intPrefixSum` when `f` is periodic of period `d`. -/
theorem intPrefixSum_periodic_add (f : ℤ → ℤ) (d : ℕ) (hper : ∀ t : ℤ, f (t + d) = f t)
    (q r : ℤ) :
    intPrefixSum f (q * d + r) = q * (∑ t ∈ Finset.range d, f (t : ℤ)) + intPrefixSum f r := by
  have hstep : ∀ m : ℤ,
      intPrefixSum f (m + d) = intPrefixSum f m + ∑ t ∈ Finset.range d, f (t : ℤ) := by
    intro m
    rw [intPrefixSum_add_natCast, sum_range_periodic f d hper m]
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * d + r = (k * d + r) + d by ring, hstep, ih]
    ring
  | pred k ih =>
    have hs := hstep ((-(k : ℤ) - 1) * d + r)
    rw [show (-(k : ℤ) - 1) * d + r + d = -(k : ℤ) * d + r by ring, ih] at hs
    linarith

private theorem intPrefixSum_sub_ge_of_one_le (f : ℤ → ℤ) (hf : ∀ t : ℤ, 1 ≤ f t)
    {u v : ℤ} (huv : u ≤ v) : v - u ≤ intPrefixSum f v - intPrefixSum f u := by
  rw [intPrefixSum_sub_of_le f huv]
  have hsum : ∑ _t ∈ Finset.range (v - u).toNat, (1 : ℤ) ≤
      ∑ t ∈ Finset.range (v - u).toNat, f (u + (t : ℤ)) :=
    Finset.sum_le_sum fun t _ ↦ hf _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (by omega)]
    at hsum
  exact hsum

/-- Lower-left corner `(I * s + ∑_{t < J} a_t, J * k - ∑_{t < I} b_t)` in `ℤ × ℤ` of the
`(I, J)`-th `s × k` rectangle in the bi-infinite `(a, b)` planar packing. -/
@[expose] def planarCorner (a b : ℤ → ℤ) (s k : ℕ) (I J : ℤ) : ℤ × ℤ :=
  (I * (s : ℤ) + intPrefixSum a J, J * (k : ℤ) - intPrefixSum b I)

/-- Definitional unfolding of `planarCorner`. -/
theorem planarCorner_def (a b : ℤ → ℤ) (s k : ℕ) (I J : ℤ) :
    planarCorner a b s k I J =
      (I * (s : ℤ) + intPrefixSum a J, J * (k : ℤ) - intPrefixSum b I) := rfl

/-- First coordinate of `planarCorner`. -/
@[simp]
theorem planarCorner_fst (a b : ℤ → ℤ) (s k : ℕ) (I J : ℤ) :
    (planarCorner a b s k I J).1 = I * (s : ℤ) + intPrefixSum a J := rfl

/-- Second coordinate of `planarCorner`. -/
@[simp]
theorem planarCorner_snd (a b : ℤ → ℤ) (s k : ℕ) (I J : ℤ) :
    (planarCorner a b s k I J).2 = J * (k : ℤ) - intPrefixSum b I := rfl

/-- Evaluation of `planarCorner` at non-negative integer indices `(ℓ, m) : ℕ × ℕ`. -/
theorem planarCorner_natCast (a b : ℤ → ℤ) (s k ℓ m : ℕ) :
    planarCorner a b s k ℓ m =
      ((ℓ : ℤ) * s + ∑ t ∈ Finset.range m, a (t : ℤ),
        (m : ℤ) * k - ∑ t ∈ Finset.range ℓ, b (t : ℤ)) := by
  simp [planarCorner]

/-- Lattice shift identity for `planarCorner` when `a` is `d_s`-periodic and `b` is
`d_k`-periodic. -/
theorem planarCorner_periodic_shift (a b : ℤ → ℤ) (s k d_s d_k : ℕ)
    (hper_a : ∀ t : ℤ, a (t + d_s) = a t) (hper_b : ∀ t : ℤ, b (t + d_k) = b t)
    (α β I J : ℤ) :
    planarCorner a b s k (I + α * d_k) (J + β * d_s) =
      ((planarCorner a b s k I J).1 + α * ((d_k : ℤ) * s) +
          β * (∑ t ∈ Finset.range d_s, a (t : ℤ)),
        (planarCorner a b s k I J).2 - α * (∑ t ∈ Finset.range d_k, b (t : ℤ)) +
          β * ((d_s : ℤ) * k)) := by
  ext <;> simp only [planarCorner_fst, planarCorner_snd]
  · rw [add_comm J (β * d_s), intPrefixSum_periodic_add a d_s hper_a β J]
    ring
  · rw [add_comm I (α * d_k), intPrefixSum_periodic_add b d_k hper_b α I]
    ring

private theorem planarCorner_rect_disjoint_wlog (a b : ℤ → ℤ) (s k : ℕ)
    (ha : ∀ t : ℤ, 1 ≤ a t) (hb : ∀ t : ℤ, 1 ≤ b t)
    {I₁ J₁ I₂ J₂ : ℤ} (hJ : J₁ ≤ J₂) (hne : (I₁, J₁) ≠ (I₂, J₂))
    {dx₁ dy₁ dx₂ dy₂ : ℤ}
    (hdx₁ : 0 ≤ dx₁) (hdx₁' : dx₁ < s) (_hdy₁ : 0 ≤ dy₁) (hdy₁' : dy₁ < k)
    (hdx₂ : 0 ≤ dx₂) (hdx₂' : dx₂ < s) (hdy₂ : 0 ≤ dy₂) (_hdy₂' : dy₂ < k)
    (hx : (planarCorner a b s k I₁ J₁).1 + dx₁ = (planarCorner a b s k I₂ J₂).1 + dx₂)
    (hy : (planarCorner a b s k I₁ J₁).2 + dy₁ = (planarCorner a b s k I₂ J₂).2 + dy₂) :
    False := by
  simp only [planarCorner_fst, planarCorner_snd] at hx hy
  have hΔa := intPrefixSum_sub_ge_of_one_le a ha hJ
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  rcases lt_trichotomy I₁ I₂ with hIlt | rfl | hIgt
  · have hmul : (s : ℤ) ≤ (I₂ - I₁) * (s : ℤ) := by nlinarith
    have hdiff : dx₁ - dx₂ = (I₂ - I₁) * (s : ℤ) + (intPrefixSum a J₂ - intPrefixSum a J₁) := by
      linarith
    omega
  · have hJlt : J₁ < J₂ := by
      rcases eq_or_lt_of_le hJ with rfl | hlt
      · exact absurd rfl hne
      · exact hlt
    have hmul : (k : ℤ) ≤ (J₂ - J₁) * (k : ℤ) := by nlinarith
    have hdiff : dy₁ - dy₂ = (J₂ - J₁) * (k : ℤ) := by linarith
    omega
  · rcases eq_or_lt_of_le hJ with rfl | hJlt
    · have hmul : (I₂ - I₁) * (s : ℤ) ≤ -(s : ℤ) := by nlinarith
      have hdiff : dx₁ - dx₂ = (I₂ - I₁) * (s : ℤ) := by linarith
      omega
    · have hΔb := intPrefixSum_sub_ge_of_one_le b hb (le_of_lt hIgt)
      have hmul : (k : ℤ) ≤ (J₂ - J₁) * (k : ℤ) := by nlinarith
      have hdiff :
          dy₁ - dy₂ = (J₂ - J₁) * (k : ℤ) + (intPrefixSum b I₁ - intPrefixSum b I₂) := by
        linarith
      omega

/-- General planar `(a, b)` rectangle-packing disjointness: for any bi-infinite sequences
`a, b : ℤ → ℤ` with `1 ≤ a t` and `1 ≤ b t`, the `s × k` rectangles anchored at
`planarCorner a b s k I J` for `(I, J) : ℤ × ℤ` are pairwise disjoint in `ℤ × ℤ`. -/
theorem planarCorner_rect_disjoint (a b : ℤ → ℤ) (s k : ℕ)
    (ha : ∀ t : ℤ, 1 ≤ a t) (hb : ∀ t : ℤ, 1 ≤ b t)
    {I₁ J₁ I₂ J₂ : ℤ} (hne : (I₁, J₁) ≠ (I₂, J₂))
    {dx₁ dy₁ dx₂ dy₂ : ℤ}
    (hdx₁ : 0 ≤ dx₁) (hdx₁' : dx₁ < s) (hdy₁ : 0 ≤ dy₁) (hdy₁' : dy₁ < k)
    (hdx₂ : 0 ≤ dx₂) (hdx₂' : dx₂ < s) (hdy₂ : 0 ≤ dy₂) (hdy₂' : dy₂ < k) :
    ((planarCorner a b s k I₁ J₁).1 + dx₁, (planarCorner a b s k I₁ J₁).2 + dy₁) ≠
      ((planarCorner a b s k I₂ J₂).1 + dx₂, (planarCorner a b s k I₂ J₂).2 + dy₂) := by
  intro heq
  have hx : (planarCorner a b s k I₁ J₁).1 + dx₁ = (planarCorner a b s k I₂ J₂).1 + dx₂ :=
    congrArg Prod.fst heq
  have hy : (planarCorner a b s k I₁ J₁).2 + dy₁ = (planarCorner a b s k I₂ J₂).2 + dy₂ :=
    congrArg Prod.snd heq
  rcases le_total J₁ J₂ with hJ | hJ
  · exact planarCorner_rect_disjoint_wlog a b s k ha hb hJ hne
      hdx₁ hdx₁' hdy₁ hdy₁' hdx₂ hdx₂' hdy₂ hdy₂' hx hy
  · exact planarCorner_rect_disjoint_wlog a b s k ha hb hJ (Ne.symm hne)
      hdx₂ hdx₂' hdy₂ hdy₂' hdx₁ hdx₁' hdy₁ hdy₁' hx.symm hy.symm

private theorem periodic_forall_of_range {f : ℤ → ℤ} {d : ℕ} (hd : 0 < d)
    (hper : ∀ t : ℤ, f (t + d) = f t) {P : ℤ → Prop}
    (hP : ∀ t ∈ Finset.range d, P (f (t : ℤ))) : ∀ t : ℤ, P (f t) := by
  intro t
  have hmod_nonneg : 0 ≤ t % (d : ℤ) := Int.emod_nonneg t (by omega)
  have hmod_lt : t % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos t (by omega)
  have hnat : (t % (d : ℤ)).toNat ∈ Finset.range d := by
    rw [Finset.mem_range]
    omega
  have h1 := hP _ hnat
  rw [Int.toNat_of_nonneg hmod_nonneg] at h1
  have hper_eq : ∀ q : ℤ, f (q * d + t % (d : ℤ)) = f (t % (d : ℤ)) := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * d + t % (d : ℤ) = (k * d + t % (d : ℤ)) + d by ring, hper, ih]
    | pred k ih =>
      have hs := hper ((-(k : ℤ) - 1) * d + t % (d : ℤ))
      rw [show (-(k : ℤ) - 1) * d + t % (d : ℤ) + d = -(k : ℤ) * d + t % (d : ℤ) by ring, ih] at hs
      exact hs.symm
  have hdiv : (t / (d : ℤ)) * d + t % (d : ℤ) = t := by
    linarith [Int.mul_ediv_add_emod t (d : ℤ)]
  have h2 := hper_eq (t / (d : ℤ))
  rw [hdiv] at h2
  rw [h2]
  exact h1

/-- Periodic version of `planarCorner_rect_disjoint`: for any periodic sequences `a, b : ℤ → ℤ`
of periods `d_s, d_k` satisfying `1 ≤ a_t < s` and `1 ≤ b_t < k`, the `s × k` rectangles anchored
at `planarCorner a b s k I J` are pairwise disjoint in `ℤ × ℤ`. -/
theorem planarCorner_rect_disjoint_periodic (a b : ℤ → ℤ) (s k d_s d_k : ℕ)
    (hd_s : 0 < d_s) (hd_k : 0 < d_k)
    (hper_a : ∀ t : ℤ, a (t + d_s) = a t) (hper_b : ∀ t : ℤ, b (t + d_k) = b t)
    (ha : ∀ t ∈ Finset.range d_s, 1 ≤ a (t : ℤ) ∧ a (t : ℤ) < s)
    (hb : ∀ t ∈ Finset.range d_k, 1 ≤ b (t : ℤ) ∧ b (t : ℤ) < k)
    {I₁ J₁ I₂ J₂ : ℤ} (hne : (I₁, J₁) ≠ (I₂, J₂))
    {dx₁ dy₁ dx₂ dy₂ : ℤ}
    (hdx₁ : 0 ≤ dx₁) (hdx₁' : dx₁ < s) (hdy₁ : 0 ≤ dy₁) (hdy₁' : dy₁ < k)
    (hdx₂ : 0 ≤ dx₂) (hdx₂' : dx₂ < s) (hdy₂ : 0 ≤ dy₂) (hdy₂' : dy₂ < k) :
    ((planarCorner a b s k I₁ J₁).1 + dx₁, (planarCorner a b s k I₁ J₁).2 + dy₁) ≠
      ((planarCorner a b s k I₂ J₂).1 + dx₂, (planarCorner a b s k I₂ J₂).2 + dy₂) :=
  planarCorner_rect_disjoint a b s k
    (periodic_forall_of_range hd_s hper_a fun t ht ↦ (ha t ht).1)
    (periodic_forall_of_range hd_k hper_b fun t ht ↦ (hb t ht).1)
    hne hdx₁ hdx₁' hdy₁ hdy₁' hdx₂ hdx₂' hdy₂ hdy₂'

/-- Finite cell set in `ℤ × ℤ` of the `(I, J)`-th `s × k` rectangle anchored at
`planarCorner a b s k I J`. -/
@[expose] def planarRect (a b : ℤ → ℤ) (s k : ℕ) (I J : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.range s) ×ˢ (Finset.range k)).image fun p : ℕ × ℕ ↦
    ((planarCorner a b s k I J).1 + (p.1 : ℤ), (planarCorner a b s k I J).2 + (p.2 : ℤ))

/-- Definitional unfolding of `planarRect`. -/
theorem planarRect_def (a b : ℤ → ℤ) (s k : ℕ) (I J : ℤ) :
    planarRect a b s k I J =
      ((Finset.range s) ×ˢ (Finset.range k)).image fun p : ℕ × ℕ ↦
        ((planarCorner a b s k I J).1 + (p.1 : ℤ), (planarCorner a b s k I J).2 + (p.2 : ℤ)) :=
  rfl

/-- Membership characterization for `planarRect`. -/
@[simp, grind =]
theorem mem_planarRect_iff {a b : ℤ → ℤ} {s k : ℕ} {I J : ℤ} {c : ℤ × ℤ} :
    c ∈ planarRect a b s k I J ↔
      ∃ dx < s, ∃ dy < k,
        c = ((planarCorner a b s k I J).1 + (dx : ℤ),
          (planarCorner a b s k I J).2 + (dy : ℤ)) := by
  simp only [planarRect, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨dx, dy, ⟨hdx, hdy⟩, rfl⟩; exact ⟨dx, hdx, dy, hdy, rfl⟩
  · rintro ⟨dx, hdx, dy, hdy, rfl⟩; exact ⟨dx, dy, ⟨hdx, hdy⟩, rfl⟩

/-- Pairwise disjointness of `planarRect a b s k I J` over `(I, J) : ℤ × ℤ` for general
sequences `a, b : ℤ → ℤ` with `1 ≤ a t` and `1 ≤ b t`. -/
theorem pairwiseDisjoint_planarRect (a b : ℤ → ℤ) (s k : ℕ)
    (ha : ∀ t : ℤ, 1 ≤ a t) (hb : ∀ t : ℤ, 1 ≤ b t) :
    Pairwise (fun p q : ℤ × ℤ ↦
      Disjoint (planarRect a b s k p.1 p.2) (planarRect a b s k q.1 q.2)) := by
  rintro ⟨I₁, J₁⟩ ⟨I₂, J₂⟩ hne
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rcases mem_planarRect_iff.mp hc₁ with ⟨dx₁, hdx₁, dy₁, hdy₁, rfl⟩
  rcases mem_planarRect_iff.mp hc₂ with ⟨dx₂, hdx₂, dy₂, hdy₂, heq⟩
  exact planarCorner_rect_disjoint a b s k ha hb hne
    (Int.natCast_nonneg dx₁) (Int.ofNat_lt.mpr hdx₁)
    (Int.natCast_nonneg dy₁) (Int.ofNat_lt.mpr hdy₁)
    (Int.natCast_nonneg dx₂) (Int.ofNat_lt.mpr hdx₂)
    (Int.natCast_nonneg dy₂) (Int.ofNat_lt.mpr hdy₂) heq

/-- Pairwise disjointness of `planarRect a b s k I J` over `(I, J) : ℤ × ℤ` for periodic
sequences `a, b : ℤ → ℤ` with `1 ≤ a_t < s` and `1 ≤ b_t < k`. -/
theorem pairwiseDisjoint_planarRect_periodic (a b : ℤ → ℤ) (s k d_s d_k : ℕ)
    (hd_s : 0 < d_s) (hd_k : 0 < d_k)
    (hper_a : ∀ t : ℤ, a (t + d_s) = a t) (hper_b : ∀ t : ℤ, b (t + d_k) = b t)
    (ha : ∀ t ∈ Finset.range d_s, 1 ≤ a (t : ℤ) ∧ a (t : ℤ) < s)
    (hb : ∀ t ∈ Finset.range d_k, 1 ≤ b (t : ℤ) ∧ b (t : ℤ) < k) :
    Pairwise (fun p q : ℤ × ℤ ↦
      Disjoint (planarRect a b s k p.1 p.2) (planarRect a b s k q.1 q.2)) :=
  pairwiseDisjoint_planarRect a b s k
    (periodic_forall_of_range hd_s hper_a fun t ht ↦ (ha t ht).1)
    (periodic_forall_of_range hd_k hper_b fun t ht ↦ (hb t ht).1)

/-- General lattice-projection bridge: if `a, b : ℤ → ℤ` are periodic of periods `d_s, d_k` with
`1 ≤ a t`, `1 ≤ b t`, `(d_s * d_k) ∣ σ_a`, `(d_s * d_k) ∣ σ_b`, and `σ_a * σ_b = d_s * d_k * r`
where `s * k + r = n`, then any permutation `π : Equiv.Perm (ZMod n)` whose graph `(x, π x)`
lifts to `planarCorner a b s k I J` modulo `n` is `(s, k)`-clash-free. -/
theorem isClashFree_of_planarCorner {n s k r d_s d_k : ℕ} [NeZero n]
    (hd_s_pos : 0 < d_s) (hd_k_pos : 0 < d_k)
    (hd_s : d_s ∣ s) (hd_k : d_k ∣ k) (hnskr : s * k + r = n)
    (a b : ℤ → ℤ)
    (hper_a : ∀ t : ℤ, a (t + d_s) = a t) (hper_b : ∀ t : ℤ, b (t + d_k) = b t)
    (ha : ∀ t : ℤ, 1 ≤ a t) (hb : ∀ t : ℤ, 1 ≤ b t)
    (hdvd_a : (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_s, a (t : ℤ))
    (hdvd_b : (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_k, b (t : ℤ))
    (hmul : (∑ t ∈ Finset.range d_s, a (t : ℤ)) * (∑ t ∈ Finset.range d_k, b (t : ℤ)) =
      (d_s * d_k * r : ℤ))
    (π : Equiv.Perm (ZMod n))
    (hcov : ∀ x : ZMod n, ∃ I J : ℤ,
      x = ((planarCorner a b s k I J).1 : ZMod n) ∧
      π x = ((planarCorner a b s k I J).2 : ZMod n)) :
    IsClashFree n s k π := by
  rw [isClashFree_iff_pairwiseDisjoint_rectCells]
  intro x₁ x₂ hxne
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rcases mem_rectCells_iff.mp hc₁ with ⟨dx₁, hdx₁, dy₁, hdy₁, rfl⟩
  rcases mem_rectCells_iff.mp hc₂ with ⟨dx₂, hdx₂, dy₂, hdy₂, heq⟩
  have hx_mod : x₁ + (dx₁ : ZMod n) = x₂ + (dx₂ : ZMod n) := congrArg Prod.fst heq
  have hy_mod : π x₁ + (dy₁ : ZMod n) = π x₂ + (dy₂ : ZMod n) := congrArg Prod.snd heq
  obtain ⟨I₁, J₁, hx₁, hpx₁⟩ := hcov x₁
  obtain ⟨I₂, J₂, hx₂, hpx₂⟩ := hcov x₂
  set X₁ : ℤ := (planarCorner a b s k I₁ J₁).1
  set Y₁ : ℤ := (planarCorner a b s k I₁ J₁).2
  set X₂ : ℤ := (planarCorner a b s k I₂ J₂).1
  set Y₂ : ℤ := (planarCorner a b s k I₂ J₂).2
  have hdx_zmod : ((X₂ + (dx₂ : ℤ) - (X₁ + (dx₁ : ℤ)) : ℤ) : ZMod n) = 0 := by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    rw [← hx₁, ← hx₂, hx_mod, sub_self]
  have hdy_zmod : ((Y₂ + (dy₂ : ℤ) - (Y₁ + (dy₁ : ℤ)) : ℤ) : ZMod n) = 0 := by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    rw [← hpx₁, ← hpx₂, hy_mod, sub_self]
  obtain ⟨p, hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hdx_zmod
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hdy_zmod
  obtain ⟨a', ha'⟩ := hdvd_a
  obtain ⟨b', hb'⟩ := hdvd_b
  have hdk_mul : (k / d_k : ℤ) * (d_k : ℤ) = (k : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hd_k
  have hds_mul : (s / d_s : ℤ) * (d_s : ℤ) = (s : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hd_s
  have hdsdk_ne : (d_s : ℤ) * (d_k : ℤ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd_s_pos.ne') (Nat.cast_ne_zero.mpr hd_k_pos.ne')
  have hab_prod : a' * b' * ((d_s : ℤ) * (d_k : ℤ)) = (r : ℤ) := by
    have h1 : ((d_s : ℤ) * (d_k : ℤ)) * (a' * b' * ((d_s : ℤ) * (d_k : ℤ))) =
        ((d_s : ℤ) * (d_k : ℤ)) * (r : ℤ) := by
      calc
        ((d_s : ℤ) * (d_k : ℤ)) * (a' * b' * ((d_s : ℤ) * (d_k : ℤ)))
          = ((d_s : ℤ) * (d_k : ℤ) * a') * ((d_s : ℤ) * (d_k : ℤ) * b') := by ring
        _ = (∑ t ∈ Finset.range d_s, a (t : ℤ)) * (∑ t ∈ Finset.range d_k, b (t : ℤ)) := by
          rw [← ha', ← hb']
        _ = ((d_s : ℤ) * (d_k : ℤ)) * (r : ℤ) := by exact_mod_cast hmul
    exact mul_left_cancel₀ hdsdk_ne h1
  let α : ℤ := p * (k / d_k : ℤ) - q * a'
  let β : ℤ := p * b' + q * (s / d_s : ℤ)
  let I₂' : ℤ := I₂ - α * (d_k : ℤ)
  let J₂' : ℤ := J₂ - β * (d_s : ℤ)
  have hshift := planarCorner_periodic_shift a b s k d_s d_k hper_a hper_b α β I₂' J₂'
  rw [show I₂' + α * (d_k : ℤ) = I₂ by ring, show J₂' + β * (d_s : ℤ) = J₂ by ring] at hshift
  have hX2 : X₂ = (planarCorner a b s k I₂' J₂').1 + p * (n : ℤ) := by
    have hf := congrArg Prod.fst hshift
    dsimp only at hf
    rw [ha'] at hf
    have hn_z : (n : ℤ) = (s : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast hnskr.symm
    calc
      X₂ = (planarCorner a b s k I₂' J₂').1 + α * ((d_k : ℤ) * (s : ℤ)) +
          β * ((d_s : ℤ) * (d_k : ℤ) * a') := hf
      _ = (planarCorner a b s k I₂' J₂').1 +
          p * (((k / d_k : ℤ) * (d_k : ℤ)) * (s : ℤ) + a' * b' * ((d_s : ℤ) * (d_k : ℤ))) +
          q * a' * (d_k : ℤ) * ((s / d_s : ℤ) * (d_s : ℤ) - (s : ℤ)) := by
        dsimp only [α, β]
        ring
      _ = (planarCorner a b s k I₂' J₂').1 + p * (n : ℤ) := by
        rw [hdk_mul, hab_prod, hds_mul, sub_self, mul_zero, add_zero, mul_comm (k : ℤ) (s : ℤ),
          ← hn_z]
  have hY2 : Y₂ = (planarCorner a b s k I₂' J₂').2 + q * (n : ℤ) := by
    have hs := congrArg Prod.snd hshift
    dsimp only at hs
    rw [hb'] at hs
    have hn_z : (n : ℤ) = (s : ℤ) * (k : ℤ) + (r : ℤ) := by exact_mod_cast hnskr.symm
    calc
      Y₂ = (planarCorner a b s k I₂' J₂').2 - α * ((d_s : ℤ) * (d_k : ℤ) * b') +
          β * ((d_s : ℤ) * (k : ℤ)) := hs
      _ = (planarCorner a b s k I₂' J₂').2 +
          q * (a' * b' * ((d_s : ℤ) * (d_k : ℤ)) + ((s / d_s : ℤ) * (d_s : ℤ)) * (k : ℤ)) +
          p * b' * (d_s : ℤ) * ((k : ℤ) - (k / d_k : ℤ) * (d_k : ℤ)) := by
        dsimp only [α, β]
        ring
      _ = (planarCorner a b s k I₂' J₂').2 + q * (n : ℤ) := by
        rw [hab_prod, hds_mul, hdk_mul, sub_self, mul_zero, add_zero, add_comm (r : ℤ), ← hn_z]
  have hne' : (I₁, J₁) ≠ (I₂', J₂') := by
    intro heq'
    have hX12 : X₁ = (planarCorner a b s k I₂' J₂').1 := by
      dsimp only [X₁]
      rw [(Prod.mk.inj heq').1, (Prod.mk.inj heq').2]
    apply hxne
    rw [hx₁, hx₂, hX2, ← hX12]
    simp
  have hx_eq : X₁ + (dx₁ : ℤ) = (planarCorner a b s k I₂' J₂').1 + (dx₂ : ℤ) := by linarith
  have hy_eq : Y₁ + (dy₁ : ℤ) = (planarCorner a b s k I₂' J₂').2 + (dy₂ : ℤ) := by linarith
  exact planarCorner_rect_disjoint a b s k ha hb hne'
    (Int.natCast_nonneg dx₁) (Int.ofNat_lt.mpr hdx₁)
    (Int.natCast_nonneg dy₁) (Int.ofNat_lt.mpr hdy₁)
    (Int.natCast_nonneg dx₂) (Int.ofNat_lt.mpr hdx₂)
    (Int.natCast_nonneg dy₂) (Int.ofNat_lt.mpr hdy₂)
    (Prod.ext hx_eq hy_eq)

/-- Periodic variant of `isClashFree_of_planarCorner` requiring `1 ≤ a_t < s` and `1 ≤ b_t < k`
only on `Finset.range d_s` and `Finset.range d_k`. -/
theorem isClashFree_of_planarCorner_periodic {n s k r d_s d_k : ℕ} [NeZero n]
    (hd_s_pos : 0 < d_s) (hd_k_pos : 0 < d_k)
    (hd_s : d_s ∣ s) (hd_k : d_k ∣ k) (hnskr : s * k + r = n)
    (a b : ℤ → ℤ)
    (hper_a : ∀ t : ℤ, a (t + d_s) = a t) (hper_b : ∀ t : ℤ, b (t + d_k) = b t)
    (ha : ∀ t ∈ Finset.range d_s, 1 ≤ a (t : ℤ) ∧ a (t : ℤ) < s)
    (hb : ∀ t ∈ Finset.range d_k, 1 ≤ b (t : ℤ) ∧ b (t : ℤ) < k)
    (hdvd_a : (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_s, a (t : ℤ))
    (hdvd_b : (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_k, b (t : ℤ))
    (hmul : (∑ t ∈ Finset.range d_s, a (t : ℤ)) * (∑ t ∈ Finset.range d_k, b (t : ℤ)) =
      (d_s * d_k * r : ℤ))
    (π : Equiv.Perm (ZMod n))
    (hcov : ∀ x : ZMod n, ∃ I J : ℤ,
      x = ((planarCorner a b s k I J).1 : ZMod n) ∧
      π x = ((planarCorner a b s k I J).2 : ZMod n)) :
    IsClashFree n s k π :=
  isClashFree_of_planarCorner hd_s_pos hd_k_pos hd_s hd_k hnskr a b hper_a hper_b
    (periodic_forall_of_range hd_s_pos hper_a fun t ht ↦ (ha t ht).1)
    (periodic_forall_of_range hd_k_pos hper_b fun t ht ↦ (hb t ht).1)
    hdvd_a hdvd_b hmul π hcov

/-! ### Unique Coordinate Decomposition and Explicit Permutation -/

private theorem eq_of_dvd_sub_of_lt {x y m : ℕ} (hx : x < m) (hy : y < m)
    (hdvd : (m : ℤ) ∣ (x : ℤ) - (y : ℤ)) : x = y := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m : ℤ) * q ≤ -(m : ℤ) := by nlinarith
      omega
    · have hle : (m : ℤ) ≤ (m : ℤ) * q := by nlinarith
      omega
  rcases hq0 with rfl
  rw [mul_zero] at hq
  omega

private theorem coordFun_injective {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    Function.Injective
      (fun p : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)) ×
          Fin (Nat.gcd n k) × Fin (Nat.gcd n ((n - 1) / k)) ↦
        (((p.1.val * Nat.gcd n k + p.2.1.val) * ((n - 1) / k) + p.2.2.val : ℕ) : ZMod n)) := by
  set s := (n - 1) / k
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  have hn_pos : 0 < n := NeZero.pos n
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  rintro ⟨α, i, j⟩ ⟨α', i', j'⟩ heq
  dsimp only at heq
  have hds_n : d_s ∣ n := Nat.gcd_dvd_left n s
  have hds_s : d_s ∣ s := Nat.gcd_dvd_right n s
  have hj_eq : j = j' := by
    have hcast := congrArg (ZMod.castHom hds_n (ZMod d_s)) heq
    simp only [map_natCast] at hcast
    have hs0 : (s : ZMod d_s) = 0 := (ZMod.natCast_eq_zero_iff s d_s).mpr hds_s
    rw [Nat.cast_add, Nat.cast_mul, hs0, mul_zero, zero_add] at hcast
    rw [Nat.cast_add, Nat.cast_mul, hs0, mul_zero, zero_add] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt j'.isLt] at hv
    exact Fin.ext hv
  rcases hj_eq with rfl
  have heq_mul :
      (((α.val * d_k + i.val) * s : ℕ) : ZMod n) =
        (((α'.val * d_k + i'.val) * s : ℕ) : ZMod n) := by
    push_cast at heq ⊢
    exact add_right_cancel heq
  set f : ℕ := α.val * d_k + i.val
  set f' : ℕ := α'.val * d_k + i'.val
  have hf_eq : f = f' := by
    have hdvd_n : (n : ℤ) ∣ ((f : ℤ) - (f' : ℤ)) * (s : ℤ) := by
      have hz0 : ((((f : ℤ) - (f' : ℤ)) * (s : ℤ) : ℤ) : ZMod n) = 0 := by
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        have h1 : ((f : ZMod n) * (s : ZMod n)) = ((f' : ZMod n) * (s : ZMod n)) := by
          exact_mod_cast heq_mul
        rw [sub_mul, h1, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz0
    have hn_mul : (n / d_s) * d_s = n := Nat.div_mul_cancel hds_n
    have hs_mul : (s / d_s) * d_s = s := Nat.div_mul_cancel hds_s
    have hdvd_nds : ((n / d_s : ℕ) : ℤ) ∣ ((f : ℤ) - (f' : ℤ)) * ((s / d_s : ℕ) : ℤ) := by
      have h1 : (d_s : ℤ) * ((n / d_s : ℕ) : ℤ) ∣
          (d_s : ℤ) * (((f : ℤ) - (f' : ℤ)) * ((s / d_s : ℕ) : ℤ)) := by
        have hl : (d_s : ℤ) * ((n / d_s : ℕ) : ℤ) = (n : ℤ) := by
          calc
            (d_s : ℤ) * ((n / d_s : ℕ) : ℤ) = ((d_s * (n / d_s) : ℕ) : ℤ) := by push_cast; rfl
            _ = (((n / d_s) * d_s : ℕ) : ℤ) := by rw [mul_comm]
            _ = (n : ℤ) := by rw [hn_mul]
        have hr : (d_s : ℤ) * (((f : ℤ) - (f' : ℤ)) * ((s / d_s : ℕ) : ℤ)) =
            ((f : ℤ) - (f' : ℤ)) * (s : ℤ) := by
          calc
            (d_s : ℤ) * (((f : ℤ) - (f' : ℤ)) * ((s / d_s : ℕ) : ℤ))
              = ((f : ℤ) - (f' : ℤ)) * (((s / d_s : ℕ) * d_s : ℕ) : ℤ) := by push_cast; ring
            _ = ((f : ℤ) - (f' : ℤ)) * (s : ℤ) := by rw [hs_mul]
        rwa [hl, hr]
      exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hds_pos.ne') h1
    have hcop : Nat.Coprime (n / d_s) (s / d_s) := Nat.coprime_div_gcd_div_gcd hds_pos
    have hdvd_sub : ((n / d_s : ℕ) : ℤ) ∣ (f : ℤ) - (f' : ℤ) :=
      Int.dvd_of_dvd_mul_left_of_gcd_one hdvd_nds (by exact_mod_cast hcop)
    have hm_full : d_s * d_k * (n / (d_s * d_k)) = n := Nat.mul_div_cancel' hdvd
    have hmul_eq : (n / (d_s * d_k)) * d_k = n / d_s := by
      conv_rhs => rw [← hm_full, mul_assoc, Nat.mul_div_cancel_left _ hds_pos]
      ring
    have hf_lt : f < n / d_s := by
      have h1 : α.val * d_k + i.val < (α.val + 1) * d_k := by
        rw [add_mul, one_mul]
        exact Nat.add_lt_add_left i.isLt _
      have h2 : (α.val + 1) * d_k ≤ (n / (d_s * d_k)) * d_k :=
        Nat.mul_le_mul_right d_k α.isLt
      omega
    have hf'_lt : f' < n / d_s := by
      have h1 : α'.val * d_k + i'.val < (α'.val + 1) * d_k := by
        rw [add_mul, one_mul]
        exact Nat.add_lt_add_left i'.isLt _
      have h2 : (α'.val + 1) * d_k ≤ (n / (d_s * d_k)) * d_k :=
        Nat.mul_le_mul_right d_k α'.isLt
      omega
    exact eq_of_dvd_sub_of_lt hf_lt hf'_lt hdvd_sub
  have hi_eq : i = i' := by
    apply Fin.ext
    have hmod := congrArg (· % d_k) hf_eq
    dsimp only [f, f'] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at hmod
    exact hmod
  rcases hi_eq with rfl
  have hα_eq : α = α' := by
    apply Fin.ext
    have hmul_eq : α.val * d_k = α'.val * d_k := Nat.add_right_cancel hf_eq
    exact Nat.mul_right_cancel hdk_pos hmul_eq
  rcases hα_eq with rfl
  rfl

/-- Explicit equivalence between `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s` and `ZMod n`
sending `(α, i, j)` to `((α * d_k + i) * s + j : ZMod n)`, where `s = (n - 1) / k`,
`d_s = Nat.gcd n s`, and `d_k = Nat.gcd n k`. -/
noncomputable def coordEquiv {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n ((n - 1) / k)) ≃ ZMod n :=
  Equiv.ofBijective
    (fun p : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)) ×
        Fin (Nat.gcd n k) × Fin (Nat.gcd n ((n - 1) / k)) ↦
      (((p.1.val * Nat.gcd n k + p.2.1.val) * ((n - 1) / k) + p.2.2.val : ℕ) : ZMod n))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨coordFun_injective hdvd, by
        simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
        rw [mul_comm (Nat.gcd n k) (Nat.gcd n ((n - 1) / k)), Nat.div_mul_cancel hdvd]⟩)

/-- Evaluation of `coordEquiv`. -/
@[simp]
theorem coordEquiv_apply {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n)
    (α : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)))
    (i : Fin (Nat.gcd n k)) (j : Fin (Nat.gcd n ((n - 1) / k))) :
    coordEquiv hdvd (α, i, j) =
      (((α.val * Nat.gcd n k + i.val) * ((n - 1) / k) + j.val : ℕ) : ZMod n) :=
  Equiv.ofBijective_apply _ _ (α, i, j)

/-- Every element `x : ZMod n` has a unique representation `((α * d_k + i) * s + j : ZMod n)`
with `α < n / (d_s * d_k)`, `i < d_k`, and `j < d_s`. -/
theorem exists_unique_coord {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) (x : ZMod n) :
    ∃! p : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)) ×
        Fin (Nat.gcd n k) × Fin (Nat.gcd n ((n - 1) / k)),
      x = (((p.1.val * Nat.gcd n k + p.2.1.val) * ((n - 1) / k) + p.2.2.val : ℕ) : ZMod n) := by
  refine ⟨(coordEquiv hdvd).symm x, ?_, ?_⟩
  · exact ((coordEquiv hdvd).apply_symm_apply x).symm
  · intro p hp
    exact (coordEquiv hdvd).injective (hp.symm.trans ((coordEquiv hdvd).apply_symm_apply x).symm)

/-- Coordinate formula `(α, i, j) ↦ j * k - i - α * d_s * d_k` in `ZMod n`. -/
@[expose] def constructionMap {n k : ℕ}
    (α : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)))
    (i : Fin (Nat.gcd n k)) (j : Fin (Nat.gcd n ((n - 1) / k))) : ZMod n :=
  (j.val * k : ZMod n) - (i.val : ZMod n) -
    (α.val * Nat.gcd n ((n - 1) / k) * Nat.gcd n k : ZMod n)

/-- Definitional unfolding of `constructionMap`. -/
theorem constructionMap_def {n k : ℕ}
    (α : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)))
    (i : Fin (Nat.gcd n k)) (j : Fin (Nat.gcd n ((n - 1) / k))) :
    constructionMap α i j =
      (j.val * k : ZMod n) - (i.val : ZMod n) -
        (α.val * Nat.gcd n ((n - 1) / k) * Nat.gcd n k : ZMod n) :=
  rfl

/-- Evaluation of `constructionMap`. -/
@[simp]
theorem constructionMap_apply {n k : ℕ}
    (α : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)))
    (i : Fin (Nat.gcd n k)) (j : Fin (Nat.gcd n ((n - 1) / k))) :
    constructionMap α i j =
      (j.val * k : ZMod n) - (i.val : ZMod n) -
        (α.val * Nat.gcd n ((n - 1) / k) * Nat.gcd n k : ZMod n) :=
  rfl

/-- Injectivity of `constructionMap` on `Fin (n / (d_s * d_k)) × Fin d_k × Fin d_s`. -/
theorem constructionMap_injective {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    Function.Injective
      (fun p : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)) ×
          Fin (Nat.gcd n k) × Fin (Nat.gcd n ((n - 1) / k)) ↦
        constructionMap p.1 p.2.1 p.2.2) := by
  set s := (n - 1) / k
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  have hn_pos : 0 < n := NeZero.pos n
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdk_n : d_k ∣ n := Nat.gcd_dvd_left n k
  have hdk_k : d_k ∣ k := Nat.gcd_dvd_right n k
  rintro ⟨α, i, j⟩ ⟨α', i', j'⟩ heq
  simp only [constructionMap] at heq
  have hi_eq : i = i' := by
    have hcast := congrArg (ZMod.castHom hdk_n (ZMod d_k)) heq
    simp only [map_sub, map_mul, map_natCast] at hcast
    have hk0 : (k : ZMod d_k) = 0 := (ZMod.natCast_eq_zero_iff k d_k).mpr hdk_k
    have hdk0 : (d_k : ZMod d_k) = 0 := ZMod.natCast_self d_k
    rw [hk0, hdk0, mul_zero, mul_zero, zero_sub, sub_zero,
      mul_zero, mul_zero, zero_sub, sub_zero, neg_inj] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt i'.isLt] at hv
    exact Fin.ext hv
  rcases hi_eq with rfl
  have hdvd_n :
      (n : ℤ) ∣ ((j.val : ℤ) - (j'.val : ℤ)) * (k : ℤ) -
        ((α.val : ℤ) - (α'.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ)) := by
    have hz0 :
        ((((j.val : ℤ) - (j'.val : ℤ)) * (k : ℤ) -
          ((α.val : ℤ) - (α'.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ)) : ℤ) : ZMod n) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have h1 :
          ((j.val : ZMod n) * (k : ZMod n) - (i.val : ZMod n) -
              (α.val : ZMod n) * (d_s : ZMod n) * (d_k : ZMod n)) =
            ((j'.val : ZMod n) * (k : ZMod n) - (i.val : ZMod n) -
              (α'.val : ZMod n) * (d_s : ZMod n) * (d_k : ZMod n)) := heq
      calc
        ((j.val : ZMod n) - (j'.val : ZMod n)) * (k : ZMod n) -
            ((α.val : ZMod n) - (α'.val : ZMod n)) * ((d_s : ZMod n) * (d_k : ZMod n))
          = ((j.val : ZMod n) * (k : ZMod n) - (i.val : ZMod n) -
              (α.val : ZMod n) * (d_s : ZMod n) * (d_k : ZMod n)) -
            ((j'.val : ZMod n) * (k : ZMod n) - (i.val : ZMod n) -
              (α'.val : ZMod n) * (d_s : ZMod n) * (d_k : ZMod n)) := by ring
        _ = 0 := sub_eq_zero.mpr h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz0
  have hn_mul : (n / d_k) * d_k = n := Nat.div_mul_cancel hdk_n
  have hk_mul : (k / d_k) * d_k = k := Nat.div_mul_cancel hdk_k
  have hdvd_ndk :
      ((n / d_k : ℕ) : ℤ) ∣ ((j.val : ℤ) - (j'.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
        ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ) := by
    have h1 :
        (d_k : ℤ) * ((n / d_k : ℕ) : ℤ) ∣
          (d_k : ℤ) * (((j.val : ℤ) - (j'.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
            ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ)) := by
      have hl : (d_k : ℤ) * ((n / d_k : ℕ) : ℤ) = (n : ℤ) := by
        calc
          (d_k : ℤ) * ((n / d_k : ℕ) : ℤ) = ((d_k * (n / d_k) : ℕ) : ℤ) := by push_cast; rfl
          _ = (((n / d_k) * d_k : ℕ) : ℤ) := by rw [mul_comm]
          _ = (n : ℤ) := by rw [hn_mul]
      have hr :
          (d_k : ℤ) * (((j.val : ℤ) - (j'.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
            ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ)) =
            ((j.val : ℤ) - (j'.val : ℤ)) * (k : ℤ) -
              ((α.val : ℤ) - (α'.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ)) := by
        calc
          (d_k : ℤ) * (((j.val : ℤ) - (j'.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
              ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ))
            = ((j.val : ℤ) - (j'.val : ℤ)) * (((k / d_k : ℕ) * d_k : ℕ) : ℤ) -
                ((α.val : ℤ) - (α'.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ)) := by push_cast; ring
          _ = ((j.val : ℤ) - (j'.val : ℤ)) * (k : ℤ) -
                ((α.val : ℤ) - (α'.val : ℤ)) * ((d_s : ℤ) * (d_k : ℤ)) := by rw [hk_mul]
      rwa [hl, hr]
    exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hdk_pos.ne') h1
  have hm_full : d_s * d_k * (n / (d_s * d_k)) = n := Nat.mul_div_cancel' hdvd
  have hds_ndk : d_s ∣ n / d_k := by
    refine ⟨n / (d_s * d_k), ?_⟩
    conv_lhs => rw [← hm_full, mul_comm d_s d_k, mul_assoc, Nat.mul_div_cancel_left _ hdk_pos]
    rw [mul_comm d_k d_s]
  have hj_eq : j = j' := by
    have hds_mul :
        (d_s : ℤ) ∣ ((j.val : ℤ) - (j'.val : ℤ)) * ((k / d_k : ℕ) : ℤ) := by
      have h1 : (d_s : ℤ) ∣ ((j.val : ℤ) - (j'.val : ℤ)) * ((k / d_k : ℕ) : ℤ) -
          ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ) :=
        dvd_trans (by exact_mod_cast hds_ndk) hdvd_ndk
      have h2 : (d_s : ℤ) ∣ ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ) := dvd_mul_left _ _
      simpa using dvd_add h1 h2
    have hcop_nk : Nat.Coprime (n / d_k) (k / d_k) := Nat.coprime_div_gcd_div_gcd hdk_pos
    have hcop_sk : Nat.Coprime d_s (k / d_k) := hcop_nk.coprime_dvd_left hds_ndk
    have hds_sub : (d_s : ℤ) ∣ (j.val : ℤ) - (j'.val : ℤ) :=
      Int.dvd_of_dvd_mul_left_of_gcd_one hds_mul (by exact_mod_cast hcop_sk)
    exact Fin.ext (eq_of_dvd_sub_of_lt j.isLt j'.isLt hds_sub)
  rcases hj_eq with rfl
  have hα_eq : α = α' := by
    rw [sub_self, zero_mul, zero_sub, dvd_neg] at hdvd_ndk
    have hndk_mul : (n / (d_s * d_k)) * d_s = n / d_k := by
      conv_rhs => rw [← hm_full, mul_comm d_s d_k, mul_assoc, Nat.mul_div_cancel_left _ hdk_pos]
      ring
    have hdvd_m : ((n / (d_s * d_k) : ℕ) : ℤ) ∣ (α.val : ℤ) - (α'.val : ℤ) := by
      have h1 :
          (d_s : ℤ) * ((n / (d_s * d_k) : ℕ) : ℤ) ∣
            (d_s : ℤ) * ((α.val : ℤ) - (α'.val : ℤ)) := by
        have hl : (d_s : ℤ) * ((n / (d_s * d_k) : ℕ) : ℤ) = ((n / d_k : ℕ) : ℤ) := by
          calc
            (d_s : ℤ) * ((n / (d_s * d_k) : ℕ) : ℤ) =
                ((d_s * (n / (d_s * d_k)) : ℕ) : ℤ) := by push_cast; rfl
            _ = (((n / (d_s * d_k)) * d_s : ℕ) : ℤ) := by rw [mul_comm]
            _ = ((n / d_k : ℕ) : ℤ) := by rw [hndk_mul]
        have hr : (d_s : ℤ) * ((α.val : ℤ) - (α'.val : ℤ)) =
            ((α.val : ℤ) - (α'.val : ℤ)) * (d_s : ℤ) := mul_comm _ _
        rwa [hl, hr]
      exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hds_pos.ne') h1
    exact Fin.ext (eq_of_dvd_sub_of_lt α.isLt α'.isLt hdvd_m)
  rcases hα_eq with rfl
  rfl

/-- The explicit permutation `constructionPerm : Equiv.Perm (ZMod n)` mapping
`((α * d_k + i) * s + j : ZMod n)` to `(j * k - i - α * d_s * d_k : ZMod n)`. -/
noncomputable def constructionPerm {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) : Equiv.Perm (ZMod n) :=
  (coordEquiv hdvd).symm.trans
    (Equiv.ofBijective
      (fun p : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)) ×
          Fin (Nat.gcd n k) × Fin (Nat.gcd n ((n - 1) / k)) ↦
        constructionMap p.1 p.2.1 p.2.2)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨constructionMap_injective hdvd, by
          simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
          rw [mul_comm (Nat.gcd n k) (Nat.gcd n ((n - 1) / k)), Nat.div_mul_cancel hdvd]⟩))

/-- Evaluation of `constructionPerm` on `coordEquiv (α, i, j)`. -/
theorem constructionPerm_coordEquiv {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n)
    (α : Fin (n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k)))
    (i : Fin (Nat.gcd n k)) (j : Fin (Nat.gcd n ((n - 1) / k))) :
    constructionPerm hdvd (coordEquiv hdvd (α, i, j)) = constructionMap α i j := by
  dsimp only [constructionPerm]
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]

/-- Evaluation of `constructionPerm` on natural-number coordinates `(α, i, j)` within range. -/
theorem constructionPerm_apply_nat {n k : ℕ} [NeZero n]
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n)
    {α i j : ℕ} (hα : α < n / (Nat.gcd n ((n - 1) / k) * Nat.gcd n k))
    (hi : i < Nat.gcd n k) (hj : j < Nat.gcd n ((n - 1) / k)) :
    constructionPerm hdvd
        (((α * Nat.gcd n k + i) * ((n - 1) / k) + j : ℕ) : ZMod n) =
      (j * k : ZMod n) - (i : ZMod n) -
        (α * Nat.gcd n ((n - 1) / k) * Nat.gcd n k : ZMod n) :=
  constructionPerm_coordEquiv hdvd ⟨α, hα⟩ ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Gap Parameters, Lattice Identities, and Theorem `thm:existence` -/

/-- Parameter arithmetic and gap bounds `0 < a < s` and `0 < b < k` for `a = r - (d_s - 1)` and
`b = d_s * d_k - (d_k - 1)`. -/
theorem construction_gap_bounds {n k : ℕ} (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    let s := (n - 1) / k
    let r := n - s * k
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let a := r - (d_s - 1)
    let b := d_s * d_k - (d_k - 1)
    s * k + r = n ∧ 1 ≤ r ∧ d_s * d_k ∣ r ∧ (0 < a ∧ a < s) ∧ (0 < b ∧ b < k) := by
  intro s r d_s d_k a b
  have hk : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    simp at hrk
  have hdiv : k * s + (n - 1) % k = n - 1 := Nat.div_add_mod (n - 1) k
  have hsk_le : s * k ≤ n - 1 := by
    rw [mul_comm]
    omega
  have hnskr : s * k + r = n := by omega
  have hr_pos : 1 ≤ r := by omega
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s (by omega)
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k (by omega)
  have hdvd_sk : d_s * d_k ∣ s * k :=
    mul_dvd_mul (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k)
  have hdvd_r : d_s * d_k ∣ r := Nat.dvd_sub hdvd hdvd_sk
  have hdsdk_le_r : d_s * d_k ≤ r := Nat.le_of_dvd hr_pos hdvd_r
  have hds_le_dsdk : d_s ≤ d_s * d_k := Nat.le_mul_of_pos_right d_s hdk_pos
  have hdk_le_dsdk : d_k ≤ d_s * d_k := Nat.le_mul_of_pos_left d_k hds_pos
  have hrk' : r < k := hrk
  have hrs' : r < s := hrs
  have ha_pos : 0 < a := by omega
  have ha_lt : a < s := by omega
  have hb_pos : 0 < b := by omega
  have hb_lt : b < k := by omega
  exact ⟨hnskr, hr_pos, hdvd_r, ⟨ha_pos, ha_lt⟩, ⟨hb_pos, hb_lt⟩⟩

private theorem div_k_mul_add_rem {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n - 1) / k * k + (n - (n - 1) / k * k) = n := by
  have hdiv : k * ((n - 1) / k) + (n - 1) % k = n - 1 := Nat.div_add_mod (n - 1) k
  rw [mul_comm] at hdiv
  omega

/-- First generator `u = (d_k * s, -d_s * d_k)` of the block lattice `L` in `ℤ × ℤ`. -/
@[expose] def latticeU (n k : ℕ) : ℤ × ℤ :=
  let s := (n - 1) / k
  let d_s := Nat.gcd n s
  let d_k := Nat.gcd n k
  ((d_k * s : ℤ), -(d_s * d_k : ℤ))

/-- Second generator `v = (r, d_s * k)` of the block lattice `L` in `ℤ × ℤ`. -/
@[expose] def latticeV (n k : ℕ) : ℤ × ℤ :=
  let s := (n - 1) / k
  let r := n - s * k
  let d_s := Nat.gcd n s
  ((r : ℤ), (d_s * k : ℤ))

/-- First lattice periodicity identity `((k / d_k) * u + v) = (n, 0)` for
`u = latticeU n k` and `v = latticeV n k`. -/
theorem lattice_periodicity_fst {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    let d_k := Nat.gcd n k
    let u := latticeU n k
    let v := latticeV n k
    ((k / d_k : ℤ) * u.1 + v.1, (k / d_k : ℤ) * u.2 + v.2) = ((n : ℤ), 0) := by
  intro d_k u v
  set s := (n - 1) / k
  set r := n - s * k
  set d_s := Nat.gcd n s
  have hnskr : s * k + r = n := div_k_mul_add_rem hk hkn
  have hdk_mul : (k / d_k : ℤ) * (d_k : ℤ) = (k : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
  ext <;> dsimp only [u, v, latticeU, latticeV]
  · calc
      (k / d_k : ℤ) * ((d_k : ℤ) * (s : ℤ)) + (r : ℤ)
        = ((k / d_k : ℤ) * (d_k : ℤ)) * (s : ℤ) + (r : ℤ) := by ring
      _ = (k : ℤ) * (s : ℤ) + (r : ℤ) := by rw [hdk_mul]
      _ = (n : ℤ) := by exact_mod_cast (by linarith : k * s + r = n)
  · calc
      (k / d_k : ℤ) * -((d_s : ℤ) * (d_k : ℤ)) + (d_s : ℤ) * (k : ℤ)
        = -(d_s : ℤ) * ((k / d_k : ℤ) * (d_k : ℤ)) + (d_s : ℤ) * (k : ℤ) := by ring
      _ = -(d_s : ℤ) * (k : ℤ) + (d_s : ℤ) * (k : ℤ) := by rw [hdk_mul]
      _ = 0 := by ring

/-- Second lattice periodicity identity `(-(r / (d_s * d_k)) * u + (s / d_s) * v) = (0, n)` for
`u = latticeU n k` and `v = latticeV n k`. -/
theorem lattice_periodicity_snd {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    let s := (n - 1) / k
    let r := n - s * k
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let u := latticeU n k
    let v := latticeV n k
    (-((r / (d_s * d_k) : ℤ)) * u.1 + (s / d_s : ℤ) * v.1,
      -((r / (d_s * d_k) : ℤ)) * u.2 + (s / d_s : ℤ) * v.2) = (0, (n : ℤ)) := by
  intro s r d_s d_k u v
  have hnskr : s * k + r = n := div_k_mul_add_rem hk hkn
  have hds_mul : (s / d_s : ℤ) * (d_s : ℤ) = (s : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right n s)
  have hdvd_sk : d_s * d_k ∣ s * k :=
    mul_dvd_mul (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k)
  have hdvd_r : d_s * d_k ∣ r := Nat.dvd_sub hdvd hdvd_sk
  have hr_mul : (r / (d_s * d_k) : ℤ) * ((d_s : ℤ) * (d_k : ℤ)) = (r : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd_r
  ext <;> dsimp only [u, v, latticeU, latticeV]
  · calc
      -(r / (d_s * d_k) : ℤ) * ((d_k : ℤ) * (s : ℤ)) + (s / d_s : ℤ) * (r : ℤ)
        = -(r / (d_s * d_k) : ℤ) * ((d_k : ℤ) * ((s / d_s : ℤ) * (d_s : ℤ))) +
            (s / d_s : ℤ) * (r : ℤ) := by rw [hds_mul]
      _ = -(s / d_s : ℤ) * ((r / (d_s * d_k) : ℤ) * ((d_s : ℤ) * (d_k : ℤ))) +
            (s / d_s : ℤ) * (r : ℤ) := by ring
      _ = -(s / d_s : ℤ) * (r : ℤ) + (s / d_s : ℤ) * (r : ℤ) := by rw [hr_mul]
      _ = 0 := by ring
  · calc
      -(r / (d_s * d_k) : ℤ) * -((d_s : ℤ) * (d_k : ℤ)) + (s / d_s : ℤ) * ((d_s : ℤ) * (k : ℤ))
        = (r / (d_s * d_k) : ℤ) * ((d_s : ℤ) * (d_k : ℤ)) +
            ((s / d_s : ℤ) * (d_s : ℤ)) * (k : ℤ) := by ring
      _ = (r : ℤ) + (s : ℤ) * (k : ℤ) := by rw [hr_mul, hds_mul]
      _ = (n : ℤ) := by exact_mod_cast (by linarith : r + s * k = n)

private def constructionGapA (d_s a : ℕ) (t : ℤ) : ℤ :=
  if t % (d_s : ℤ) = ((d_s - 1 : ℕ) : ℤ) then (a : ℤ) else 1

private def constructionGapB (d_k b : ℕ) (t : ℤ) : ℤ :=
  if t % (d_k : ℤ) = ((d_k - 1 : ℕ) : ℤ) then (b : ℤ) else 1

private theorem constructionGapA_periodic (d_s a : ℕ) (t : ℤ) :
    constructionGapA d_s a (t + d_s) = constructionGapA d_s a t := by
  simp [constructionGapA]

private theorem constructionGapB_periodic (d_k b : ℕ) (t : ℤ) :
    constructionGapB d_k b (t + d_k) = constructionGapB d_k b t := by
  simp [constructionGapB]

private theorem sum_range_constructionGapA_lt {d_s a j : ℕ} (hj : j < d_s) :
    ∑ t ∈ Finset.range j, constructionGapA d_s a (t : ℤ) = (j : ℤ) := by
  have h1 : ∀ t ∈ Finset.range j, constructionGapA d_s a (t : ℤ) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hlt_ds : t < d_s := lt_trans ht hj
    have hlt_pred : t < d_s - 1 := by omega
    rw [constructionGapA, Int.emod_eq_of_lt (Int.natCast_nonneg t) (Int.ofNat_lt.mpr hlt_ds)]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem sum_range_constructionGapA_full {d_s a : ℕ} (hd_s : 0 < d_s) :
    ∑ t ∈ Finset.range d_s, constructionGapA d_s a (t : ℤ) = ((d_s - 1 + a : ℕ) : ℤ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_s.ne'
  rw [Finset.sum_range_succ, sum_range_constructionGapA_lt (Nat.lt_succ_self d')]
  have hlast : constructionGapA (d' + 1) a (d' : ℤ) = (a : ℤ) := by
    rw [constructionGapA,
      Int.emod_eq_of_lt (Int.natCast_nonneg d') (Int.ofNat_lt.mpr (Nat.lt_succ_self d'))]
    simp
  rw [hlast]
  omega

private theorem sum_range_constructionGapB_lt {d_k b i : ℕ} (hi : i < d_k) :
    ∑ t ∈ Finset.range i, constructionGapB d_k b (t : ℤ) = (i : ℤ) := by
  have h1 : ∀ t ∈ Finset.range i, constructionGapB d_k b (t : ℤ) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hlt_dk : t < d_k := lt_trans ht hi
    have hlt_pred : t < d_k - 1 := by omega
    rw [constructionGapB, Int.emod_eq_of_lt (Int.natCast_nonneg t) (Int.ofNat_lt.mpr hlt_dk)]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem sum_range_constructionGapB_full {d_k b : ℕ} (hd_k : 0 < d_k) :
    ∑ t ∈ Finset.range d_k, constructionGapB d_k b (t : ℤ) = ((d_k - 1 + b : ℕ) : ℤ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_k.ne'
  rw [Finset.sum_range_succ, sum_range_constructionGapB_lt (Nat.lt_succ_self d')]
  have hlast : constructionGapB (d' + 1) b (d' : ℤ) = (b : ℤ) := by
    rw [constructionGapB,
      Int.emod_eq_of_lt (Int.natCast_nonneg d') (Int.ofNat_lt.mpr (Nat.lt_succ_self d'))]
    simp
  rw [hlast]
  omega

/-- Planar non-overlap of the `s × k` rectangles anchored at the lattice block points
`P = {α • u + β • v + (i * s + j, j * k - i) | α, β : ℤ, 0 ≤ i < d_k, 0 ≤ j < d_s}`. -/
theorem construction_lattice_rectangles_disjoint {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    let s := (n - 1) / k
    let d_s := Nat.gcd n s
    let d_k := Nat.gcd n k
    let u := latticeU n k
    let v := latticeV n k
    ∀ {α₁ β₁ α₂ β₂ : ℤ} {i₁ i₂ j₁ j₂ : ℕ},
      i₁ < d_k → j₁ < d_s → i₂ < d_k → j₂ < d_s →
      (α₁, β₁, i₁, j₁) ≠ (α₂, β₂, i₂, j₂) →
      ∀ {dx₁ dy₁ dx₂ dy₂ : ℤ},
        0 ≤ dx₁ → dx₁ < s → 0 ≤ dy₁ → dy₁ < k →
        0 ≤ dx₂ → dx₂ < s → 0 ≤ dy₂ → dy₂ < k →
        (α₁ * u.1 + β₁ * v.1 + ((i₁ * s + j₁ : ℕ) : ℤ) + dx₁,
          α₁ * u.2 + β₁ * v.2 + ((j₁ * k : ℤ) - (i₁ : ℤ)) + dy₁) ≠
        (α₂ * u.1 + β₂ * v.1 + ((i₂ * s + j₂ : ℕ) : ℤ) + dx₂,
          α₂ * u.2 + β₂ * v.2 + ((j₂ * k : ℤ) - (i₂ : ℤ)) + dy₂) := by
  intro s d_s d_k u v α₁ β₁ α₂ β₂ i₁ i₂ j₁ j₂ hi₁ hj₁ hi₂ hj₂ hne
    dx₁ dy₁ dx₂ dy₂ hdx₁ hdx₁' hdy₁ hdy₁' hdx₂ hdx₂' hdy₂ hdy₂'
  set r := n - s * k
  have hn_pos : 0 < n := lt_of_lt_of_le hk hkn.le
  obtain ⟨_, hr_pos, hdvd_r, ⟨ha_pos, _⟩, ⟨hb_pos, _⟩⟩ :=
    construction_gap_bounds hkn hrk hrs hdvd
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdsdk_le_r : d_s * d_k ≤ r := Nat.le_of_dvd hr_pos hdvd_r
  have hds_le_r : d_s ≤ r := le_trans (Nat.le_mul_of_pos_right d_s hdk_pos) hdsdk_le_r
  set a := r - (d_s - 1)
  set b := d_s * d_k - (d_k - 1)
  have har : ((d_s - 1 + a : ℕ) : ℤ) = (r : ℤ) := by omega
  have hbdk : ((d_k - 1 + b : ℕ) : ℤ) = ((d_s * d_k : ℕ) : ℤ) := by
    have hdk_le : d_k - 1 ≤ d_s * d_k :=
      le_trans (Nat.sub_le d_k 1) (Nat.le_mul_of_pos_left d_k hds_pos)
    omega
  set aSeq := constructionGapA d_s a
  set bSeq := constructionGapB d_k b
  have ha_ge : ∀ t : ℤ, 1 ≤ aSeq t := by
    intro t
    dsimp only [aSeq, constructionGapA]
    split_ifs <;> omega
  have hb_ge : ∀ t : ℤ, 1 ≤ bSeq t := by
    intro t
    dsimp only [bSeq, constructionGapB]
    split_ifs <;> omega
  have hcorner : ∀ (α β : ℤ) (i j : ℕ), i < d_k → j < d_s →
      planarCorner aSeq bSeq s k ((i : ℤ) + α * d_k) ((j : ℤ) + β * d_s) =
        (α * u.1 + β * v.1 + ((i * s + j : ℕ) : ℤ),
          α * u.2 + β * v.2 + ((j * k : ℤ) - (i : ℤ))) := by
    intro α β i j hi hj
    rw [planarCorner_periodic_shift aSeq bSeq s k d_s d_k
      (constructionGapA_periodic d_s a) (constructionGapB_periodic d_k b) α β i j]
    simp only [planarCorner_fst, planarCorner_snd, intPrefixSum_natCast, aSeq, bSeq,
      sum_range_constructionGapA_lt hj, sum_range_constructionGapB_lt hi,
      sum_range_constructionGapA_full hds_pos, sum_range_constructionGapB_full hdk_pos, har, hbdk]
    have hu : u = ((d_k * s : ℤ), -(d_s * d_k : ℤ)) := rfl
    have hv : v = ((r : ℤ), (d_s * k : ℤ)) := rfl
    ext <;> rw [hu, hv] <;> push_cast <;> ring
  have hIJ_ne : ((i₁ : ℤ) + α₁ * d_k, (j₁ : ℤ) + β₁ * d_s) ≠
      ((i₂ : ℤ) + α₂ * d_k, (j₂ : ℤ) + β₂ * d_s) := by
    intro hpair
    have hI : (i₁ : ℤ) + α₁ * d_k = (i₂ : ℤ) + α₂ * d_k := congrArg Prod.fst hpair
    have hJ : (j₁ : ℤ) + β₁ * d_s = (j₂ : ℤ) + β₂ * d_s := congrArg Prod.snd hpair
    have hi_eq : i₁ = i₂ := by
      have hm := congrArg (· % (d_k : ℤ)) hI
      rw [mul_comm α₁ (d_k : ℤ), mul_comm α₂ (d_k : ℤ),
        Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg i₁) (Int.ofNat_lt.mpr hi₁),
        Int.emod_eq_of_lt (Int.natCast_nonneg i₂) (Int.ofNat_lt.mpr hi₂)] at hm
      exact Int.ofNat.inj hm
    have hj_eq : j₁ = j₂ := by
      have hm := congrArg (· % (d_s : ℤ)) hJ
      rw [mul_comm β₁ (d_s : ℤ), mul_comm β₂ (d_s : ℤ),
        Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg j₁) (Int.ofNat_lt.mpr hj₁),
        Int.emod_eq_of_lt (Int.natCast_nonneg j₂) (Int.ofNat_lt.mpr hj₂)] at hm
      exact Int.ofNat.inj hm
    rcases hi_eq with rfl
    rcases hj_eq with rfl
    have hα_eq : α₁ = α₂ := by
      have hmul : α₁ * (d_k : ℤ) = α₂ * (d_k : ℤ) := by omega
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hdk_pos.ne') hmul
    have hβ_eq : β₁ = β₂ := by
      have hmul : β₁ * (d_s : ℤ) = β₂ * (d_s : ℤ) := by omega
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hds_pos.ne') hmul
    rcases hα_eq with rfl
    rcases hβ_eq with rfl
    exact hne rfl
  have hc1 := hcorner α₁ β₁ i₁ j₁ hi₁ hj₁
  have hc2 := hcorner α₂ β₂ i₂ j₂ hi₂ hj₂
  have h1_fst : α₁ * u.1 + β₁ * v.1 + ((i₁ * s + j₁ : ℕ) : ℤ) =
      (planarCorner aSeq bSeq s k ((i₁ : ℤ) + α₁ * d_k) ((j₁ : ℤ) + β₁ * d_s)).1 :=
    (congrArg Prod.fst hc1).symm
  have h1_snd : α₁ * u.2 + β₁ * v.2 + ((j₁ * k : ℤ) - (i₁ : ℤ)) =
      (planarCorner aSeq bSeq s k ((i₁ : ℤ) + α₁ * d_k) ((j₁ : ℤ) + β₁ * d_s)).2 :=
    (congrArg Prod.snd hc1).symm
  have h2_fst : α₂ * u.1 + β₂ * v.1 + ((i₂ * s + j₂ : ℕ) : ℤ) =
      (planarCorner aSeq bSeq s k ((i₂ : ℤ) + α₂ * d_k) ((j₂ : ℤ) + β₂ * d_s)).1 :=
    (congrArg Prod.fst hc2).symm
  have h2_snd : α₂ * u.2 + β₂ * v.2 + ((j₂ * k : ℤ) - (i₂ : ℤ)) =
      (planarCorner aSeq bSeq s k ((i₂ : ℤ) + α₂ * d_k) ((j₂ : ℤ) + β₂ * d_s)).2 :=
    (congrArg Prod.snd hc2).symm
  rw [h1_fst, h1_snd, h2_fst, h2_snd]
  exact planarCorner_rect_disjoint aSeq bSeq s k ha_ge hb_ge hIJ_ne
    hdx₁ hdx₁' hdy₁ hdy₁' hdx₂ hdx₂' hdy₂ hdy₂'

/-- The explicit permutation `constructionPerm` is `(s, k)`-clash-free on `ZMod n`. -/
theorem isClashFree_constructionPerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    have : NeZero n := ⟨by omega⟩
    IsClashFree n ((n - 1) / k) k (constructionPerm hdvd) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hk hkn.le
  set s := (n - 1) / k
  set r := n - s * k
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  obtain ⟨hnskr, hr_pos, hdvd_r, ⟨ha_pos, _⟩, ⟨hb_pos, _⟩⟩ :=
    construction_gap_bounds hkn hrk hrs hdvd
  have hds_pos : 0 < d_s := Nat.gcd_pos_of_pos_left s hn_pos
  have hdk_pos : 0 < d_k := Nat.gcd_pos_of_pos_left k hn_pos
  have hdsdk_le_r : d_s * d_k ≤ r := Nat.le_of_dvd hr_pos hdvd_r
  have hds_le_r : d_s ≤ r := le_trans (Nat.le_mul_of_pos_right d_s hdk_pos) hdsdk_le_r
  set a := r - (d_s - 1)
  set b := d_s * d_k - (d_k - 1)
  have har : ((d_s - 1 + a : ℕ) : ℤ) = (r : ℤ) := by omega
  have hbdk : ((d_k - 1 + b : ℕ) : ℤ) = ((d_s * d_k : ℕ) : ℤ) := by
    have hdk_le : d_k - 1 ≤ d_s * d_k :=
      le_trans (Nat.sub_le d_k 1) (Nat.le_mul_of_pos_left d_k hds_pos)
    omega
  set aSeq := constructionGapA d_s a
  set bSeq := constructionGapB d_k b
  have ha_ge : ∀ t : ℤ, 1 ≤ aSeq t := by
    intro t
    dsimp only [aSeq, constructionGapA]
    split_ifs <;> omega
  have hb_ge : ∀ t : ℤ, 1 ≤ bSeq t := by
    intro t
    dsimp only [bSeq, constructionGapB]
    split_ifs <;> omega
  have hsum_a : ∑ t ∈ Finset.range d_s, aSeq (t : ℤ) = (r : ℤ) := by
    rw [sum_range_constructionGapA_full hds_pos, har]
  have hsum_b : ∑ t ∈ Finset.range d_k, bSeq (t : ℤ) = ((d_s * d_k : ℕ) : ℤ) := by
    rw [sum_range_constructionGapB_full hdk_pos, hbdk]
  have hdvd_a : (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_s, aSeq (t : ℤ) := by
    rw [hsum_a]
    exact_mod_cast hdvd_r
  have hdvd_b : (d_s * d_k : ℤ) ∣ ∑ t ∈ Finset.range d_k, bSeq (t : ℤ) := by
    rw [hsum_b]
    exact dvd_rfl
  have hmul : (∑ t ∈ Finset.range d_s, aSeq (t : ℤ)) *
      (∑ t ∈ Finset.range d_k, bSeq (t : ℤ)) = (d_s * d_k * r : ℤ) := by
    rw [hsum_a, hsum_b]
    push_cast
    ring
  refine isClashFree_of_planarCorner hds_pos hdk_pos
    (Nat.gcd_dvd_right n s) (Nat.gcd_dvd_right n k) hnskr
    aSeq bSeq (constructionGapA_periodic d_s a) (constructionGapB_periodic d_k b)
    ha_ge hb_ge hdvd_a hdvd_b hmul (constructionPerm hdvd) ?_
  intro x
  obtain ⟨⟨α, i, j⟩, rfl⟩ := (coordEquiv hdvd).surjective x
  refine ⟨((i.val : ℤ) + (α.val : ℤ) * d_k), (j.val : ℤ), ?_, ?_⟩
  · rw [coordEquiv_apply, planarCorner_fst, intPrefixSum_natCast,
      sum_range_constructionGapA_lt j.isLt]
    push_cast
    ring
  · rw [constructionPerm_coordEquiv, constructionMap_apply, planarCorner_snd,
      add_comm (i.val : ℤ) ((α.val : ℤ) * d_k),
      intPrefixSum_periodic_add bSeq d_k (constructionGapB_periodic d_k b) (α.val : ℤ) (i.val : ℤ),
      intPrefixSum_natCast, sum_range_constructionGapB_lt i.isLt, hsum_b]
    push_cast
    ring

/-- Existence of `(s, k)`-clash-free permutations: when `1 ≤ k < n`, `s = (n - 1) / k`,
`r = n - s * k` satisfies `r < k` and `r < s`, and `gcd(n, s) * gcd(n, k) ∣ n`, there exists
an `(s, k)`-clash-free permutation of `ZMod n`. -/
theorem thm_existence {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨constructionPerm hdvd, isClashFree_constructionPerm hk hkn hrk hrs hdvd⟩

/-- Lower bound `(n - 1) / k ≤ sigma n k` under the hypotheses of `thm_existence` and `2 ≤ k`. -/
theorem le_sigma_of_dvd {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    (n - 1) / k ≤ sigma n k := by
  obtain ⟨π, hπ⟩ := thm_existence (by omega) hkn hrk hrs hdvd
  exact le_sigma_of_isClashFree hk hkn hπ

end Papers.arxiv_2306_03685

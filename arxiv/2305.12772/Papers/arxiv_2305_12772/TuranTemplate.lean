module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2305_12772.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Residue-Class Parts and the Turán-Like Gallai Template

Formalization of the balanced `r`-partite Turán-like `3`-colouring template `T(r, n)` in
`arXiv:2305.12772v1`, together with exact minimum-degree formulas, tightness at `r + 1` for the
main minimum-degree threshold, and the asymptotic non-forcing witness:

1. **Balanced residue-class parts (`card_residueClass_fin`, `card_residueClass_fin_bounds`,
   `ceil_div_le_self`, `ceil_div_nat_eq`)**: exact cardinality `(n + (r - 1 - k)) / r` of each
   modulo-`r` fibre in `Fin n` and ceiling/floor bounds.
2. **Turán-like template (`turanTemplate`, `isGallai_turanTemplate`)**: `ColouringTemplate.triple
   (turanGraph n r) (turanGraph n r)ᶜ (turanGraph n r)ᶜ` on `Fin n` and its Gallai property.
3. **Minimum degrees, tightness, and non-forcing (`minDegree_turanTemplate_zero`,
   `minDegree_turanTemplate_zero_eq_floor`, `minDegree_turanTemplate_one`,
   `minDegree_turanTemplate_two`, `minDegree_turanTemplate_succ_zero_gt`,
   `minDegree_turanTemplate_one_gt_div_succ`, `turanTemplate_succ_tightness`,
   `not_isMinDegreeForcingTriple_of_lt`)**: exact minimum degrees in all three colours, tightness
   of the `(r + 1)`-partite construction at parameter `r`, and refutation of
   `IsMinDegreeForcingTriple` below `(1 - 1 / r, 1 / r, 1 / r)`.

## Main declarations

* `Papers.arxiv_2305_12772.card_residueClass_fin`,
  `Papers.arxiv_2305_12772.card_residueClass_fin_bounds`
* `Papers.arxiv_2305_12772.ceil_div_le_self`, `Papers.arxiv_2305_12772.ceil_div_nat_eq`
* `Papers.arxiv_2305_12772.turanTemplate`, `Papers.arxiv_2305_12772.isGallai_turanTemplate`
* `Papers.arxiv_2305_12772.minDegree_turanTemplate_zero`,
  `Papers.arxiv_2305_12772.minDegree_turanTemplate_zero_eq_floor`,
  `Papers.arxiv_2305_12772.minDegree_turanTemplate_one`,
  `Papers.arxiv_2305_12772.minDegree_turanTemplate_two`
* `Papers.arxiv_2305_12772.minDegree_turanTemplate_succ_zero_gt`,
  `Papers.arxiv_2305_12772.minDegree_turanTemplate_one_gt_div_succ`,
  `Papers.arxiv_2305_12772.turanTemplate_succ_tightness`
* `Papers.arxiv_2305_12772.not_isMinDegreeForcingTriple_of_lt`

## Source correspondence

* `main.tex` (`arXiv:2305.12772v1`):
  - Section 1, Turán-like construction (`main.tex`, lines 121–126): `card_residueClass_fin`,
    `turanTemplate`, `isGallai_turanTemplate`, `minDegree_turanTemplate_zero`,
    `minDegree_turanTemplate_zero_eq_floor`, `minDegree_turanTemplate_one`,
    `minDegree_turanTemplate_two`, `minDegree_turanTemplate_succ_zero_gt`,
    `minDegree_turanTemplate_one_gt_div_succ`, `turanTemplate_succ_tightness`.
  - Section 3 (, `main.tex`, line 1206):
    `not_isMinDegreeForcingTriple_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

private lemma minDegree_congr {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) : G.minDegree = H.minDegree := by
  subst h; congr!

/-! ### 1. Balanced Residue-Class Parts -/

private lemma mul_add_lt_iff_lt_div {n r k t : ℕ} (hk : k < r) :
    t * r + k < n ↔ t < (n + (r - 1 - k)) / r := by
  rw [Nat.lt_iff_add_one_le, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega),
    Nat.add_one_mul]
  omega

/-- Exact cardinality of the residue class `{u : Fin n | u.val % r = k}` for `k < r`. -/
theorem card_residueClass_fin {n r k : ℕ} (hk : k < r) :
    #(Finset.univ.filter fun u : Fin n ↦ u.val % r = k) = (n + (r - 1 - k)) / r := by
  have hr : 0 < r := by omega
  rw [← Finset.card_range ((n + (r - 1 - k)) / r)]
  symm
  refine Finset.card_bij (fun t ht ↦
      (⟨t * r + k, (mul_add_lt_iff_lt_div hk).mpr (Finset.mem_range.mp ht)⟩ : Fin n)) ?_ ?_ ?_
  · intro t _; simp [Nat.mod_eq_of_lt hk]
  · intro t₁ _ t₂ _ heq
    have hval : t₁ * r + k = t₂ * r + k := congrArg Fin.val heq
    exact Nat.eq_of_mul_eq_mul_right hr (by omega)
  · intro u hu
    have humod : u.val % r = k := (Finset.mem_filter.mp hu).2
    have hdiv_eq : (u.val / r) * r + k = u.val := by
      rw [Nat.mul_comm, ← humod]; exact Nat.div_add_mod u.val r
    exact ⟨u.val / r, Finset.mem_range.mpr ((mul_add_lt_iff_lt_div hk).mp
      (hdiv_eq.symm ▸ u.isLt)), Fin.ext hdiv_eq⟩

/-- Floor and ceiling bounds on residue-class cardinalities `(n + (r - 1 - k)) / r` for `k < r`. -/
lemma card_residueClass_fin_bounds {n r k : ℕ} (hk : k < r) :
    n / r ≤ (n + (r - 1 - k)) / r ∧ (n + (r - 1 - k)) / r ≤ (n + r - 1) / r :=
  ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩

/-- Upper bound `(n + r - 1) / r ≤ n` for `0 < r`. -/
lemma ceil_div_le_self {n r : ℕ} (hr : 0 < r) : (n + r - 1) / r ≤ n := by
  have h1 : (n + r - 1) / r ≤ ((r - 1) + n * r) / r :=
    Nat.div_le_div_right (by have := Nat.le_mul_of_pos_right n hr; omega)
  have hr_div : (r - 1) / r = 0 := Nat.div_eq_of_lt (Nat.sub_lt hr zero_lt_one)
  rwa [Nat.add_mul_div_right _ _ hr, hr_div, zero_add] at h1

/-- Exact identity `⌈(n : ℝ) / r⌉₊ = (n + r - 1) / r` for `0 < r`. -/
lemma ceil_div_nat_eq {n r : ℕ} (hr : 0 < r) :
    Nat.ceil ((n : ℝ) / r) = (n + r - 1) / r := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  set q := (n + r - 1) / r
  apply le_antisymm
  · refine Nat.ceil_le.mpr ((div_le_iff₀ hrR).mpr ?_)
    have hdiv : r * q + (n + r - 1) % r = n + r - 1 := Nat.div_add_mod (n + r - 1) r
    have hmod : (n + r - 1) % r < r := Nat.mod_lt _ hr
    exact_mod_cast (show n ≤ q * r by rw [mul_comm q r]; omega)
  · by_cases hq : q = 0
    · omega
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      have hlt : (q - 1 : ℕ) < Nat.ceil ((n : ℝ) / r) := by
        refine Nat.lt_ceil.mpr ((lt_div_iff₀ hrR).mpr ?_)
        have hmul_le : r * q ≤ n + r - 1 := Nat.mul_div_le (n + r - 1) r
        have h1 : (q - 1) * r + r = r * q := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos, Nat.mul_comm]
        exact_mod_cast (show (q - 1) * r < n by omega)
      omega

/-! ### 2. The Turán-Like Template and Minimum-Degree Formulas -/

/-- The Turán-like `3`-colouring template on `Fin n` in which colour `1` (index `0`) is the
canonical balanced `r`-partite Turán graph `turanGraph n r` and colours `2` and `3` (indices `1`
and `2`) are its complement `(turanGraph n r)ᶜ`. -/
def turanTemplate (r n : ℕ) : ColouringTemplate (Fin n) 3 :=
  ColouringTemplate.triple (turanGraph n r) (turanGraph n r)ᶜ (turanGraph n r)ᶜ

/-- Definitional equation for `turanTemplate`. -/
lemma turanTemplate_def (r n : ℕ) : turanTemplate r n =
    ColouringTemplate.triple (turanGraph n r) (turanGraph n r)ᶜ (turanGraph n r)ᶜ := by rfl

@[simp, grind =] lemma turanTemplate_zero (r n : ℕ) : turanTemplate r n 0 = turanGraph n r := by
  simp [turanTemplate_def]

@[simp, grind =] lemma turanTemplate_one (r n : ℕ) : turanTemplate r n 1 = (turanGraph n r)ᶜ := by
  simp [turanTemplate_def]

@[simp, grind =] lemma turanTemplate_two (r n : ℕ) : turanTemplate r n 2 = (turanGraph n r)ᶜ := by
  simp [turanTemplate_def]

/-- Decidability of adjacency for every colour class of `turanTemplate r n`. -/
instance instDecidableRelTuranTemplate (r n : ℕ) (i : Fin 3) :
    DecidableRel (turanTemplate r n i).Adj := by
  rw [turanTemplate_def]; infer_instance

/-- Every Turán-like template `turanTemplate r n` is Gallai (contains no rainbow triangle). -/
theorem isGallai_turanTemplate (r n : ℕ) : (turanTemplate r n).IsGallai := by
  rw [ColouringTemplate.isGallai_three_iff]; rintro ⟨u, v, w, h0, h1, h2⟩
  simp only [turanTemplate_zero, turanTemplate_one, turanTemplate_two, turanGraph_adj,
    compl_adj, not_not] at h0 h1 h2
  exact h0 (h2.2.trans h1.2.symm)

private lemma degree_turanGraph_eq {r n : ℕ} (hr : 0 < r) (u : Fin n) :
    (turanGraph n r).degree u = n - (n + (r - 1 - u.val % r)) / r := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcompl : (turanGraph n r).neighborFinset u =
      (Finset.univ.filter fun v : Fin n ↦ v.val % r = u.val % r)ᶜ := by
    ext v; simp [SimpleGraph.mem_neighborFinset, turanGraph_adj, eq_comm]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_residueClass_fin (Nat.mod_lt u.val hr)]

private lemma degree_compl_turanGraph_eq {r n : ℕ} (hr : 0 < r) (u : Fin n) :
    ((turanGraph n r)ᶜ).degree u = (n + (r - 1 - u.val % r)) / r - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have herase : ((turanGraph n r)ᶜ).neighborFinset u =
      (Finset.univ.filter fun v : Fin n ↦ v.val % r = u.val % r).erase u := by
    ext v; simp [SimpleGraph.mem_neighborFinset, compl_adj, turanGraph_adj, eq_comm]
  rw [herase, Finset.card_erase_of_mem (by simp), card_residueClass_fin (Nat.mod_lt u.val hr)]

/-- Exact minimum degree of colour `1` (index `0`) in `turanTemplate r n`: for `0 < r` and `0 < n`,
`δ(T_1(r, n)) = n - (n + r - 1) / r` (that is, `n - ⌈n / r⌉`). -/
theorem minDegree_turanTemplate_zero {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    ((turanTemplate r n) 0).minDegree = n - (n + r - 1) / r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [minDegree_congr (turanTemplate_zero r n)]; apply le_antisymm
  · let u₀ : Fin n := ⟨0, hn⟩
    have hle := (turanGraph n r).minDegree_le_degree u₀; rw [degree_turanGraph_eq hr u₀] at hle
    have h0 : (n + (r - 1 - u₀.val % r)) / r = (n + r - 1) / r := by
      simp [u₀, Nat.add_sub_assoc hr]
    omega
  · obtain ⟨u, hu⟩ := (turanGraph n r).exists_minimal_degree_vertex
    rw [hu, degree_turanGraph_eq hr u]
    have hb := (card_residueClass_fin_bounds (n := n) (Nat.mod_lt u.val hr)).2; omega

/-- Floor-form minimum degree of colour `1` in `turanTemplate r n`: for `0 < r` and `0 < n`,
`((turanTemplate r n) 0).minDegree = ⌊(1 - 1 / r) n⌋₊`. -/
theorem minDegree_turanTemplate_zero_eq_floor {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    ((turanTemplate r n) 0).minDegree = Nat.floor ((1 - (1 : ℝ) / r) * n) := by
  rw [minDegree_turanTemplate_zero hr hn]
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hceil_le : (n + r - 1) / r ≤ n := ceil_div_le_self hr
  have halg : (1 - (1 : ℝ) / r) * n = (n : ℝ) - (n : ℝ) / r := by ring
  symm; refine (Nat.floor_eq_iff ?_).mpr ⟨?_, ?_⟩
  · have hle1 : (1 : ℝ) / r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) (le_of_lt hrR)
    exact mul_nonneg (by linarith) (Nat.cast_nonneg n)
  · have hdiv_le : (n : ℝ) / r ≤ ((n + r - 1) / r : ℕ) := by
      rw [← ceil_div_nat_eq (n := n) hr]; exact Nat.le_ceil _
    rw [Nat.cast_sub hceil_le]; linarith
  · have hpos : 0 < (n + r - 1) / r := Nat.div_pos (by omega) hr
    have hlt_ceil : (((n + r - 1) / r - 1 : ℕ) : ℝ) < (n : ℝ) / r :=
      Nat.lt_ceil.mp (by rw [ceil_div_nat_eq hr]; omega)
    have hcast : ((n - (n + r - 1) / r : ℕ) : ℝ) + 1 =
        (n : ℝ) - (((n + r - 1) / r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hceil_le, Nat.cast_sub (by omega)]; push_cast; ring
    linarith

/-- Exact minimum degree of colour `2` (index `1`) in `turanTemplate r n`: for `0 < r` and `r ≤ n`,
`δ(T_2(r, n)) = n / r - 1`. -/
theorem minDegree_turanTemplate_one {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    ((turanTemplate r n) 1).minDegree = n / r - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [minDegree_congr (turanTemplate_one r n)]; apply le_antisymm
  · let u₁ : Fin n := ⟨r - 1, by omega⟩
    have hle := ((turanGraph n r)ᶜ).minDegree_le_degree u₁
    rw [degree_compl_turanGraph_eq hr u₁] at hle
    have hmod : u₁.val % r = r - 1 := Nat.mod_eq_of_lt (Nat.sub_lt hr zero_lt_one)
    rwa [hmod, Nat.sub_self, add_zero] at hle
  · obtain ⟨u, hu⟩ := ((turanGraph n r)ᶜ).exists_minimal_degree_vertex
    rw [hu, degree_compl_turanGraph_eq hr u]
    have hb := (card_residueClass_fin_bounds (n := n) (Nat.mod_lt u.val hr)).1; omega

/-- Exact minimum degree of colour `3` (index `2`) in `turanTemplate r n`: for `0 < r` and `r ≤ n`,
`δ(T_3(r, n)) = n / r - 1`. -/
theorem minDegree_turanTemplate_two {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    ((turanTemplate r n) 2).minDegree = n / r - 1 := by
  rw [minDegree_congr ((turanTemplate_two r n).trans (turanTemplate_one r n).symm)]
  exact minDegree_turanTemplate_one hr hn

/-! ### 3. Tightness at `r + 1` and Asymptotic Non-Forcing -/

/-- Strict lower bound on colour `1` in `turanTemplate (r + 1) n`: whenever `0 < r` and `r * r < n`,
`δ(T_1(r + 1, n)) > (1 - 1 / r) n`. -/
theorem minDegree_turanTemplate_succ_zero_gt {r n : ℕ} (hr : 0 < r) (hn : r * r < n) :
    (1 - (1 : ℝ) / r) * n < ((turanTemplate (r + 1) n) 0).minDegree := by
  rw [minDegree_turanTemplate_zero (by omega) (by omega)]
  set q := (n + r) / (r + 1)
  change (1 - (1 : ℝ) / r) * n < ((n - q : ℕ) : ℝ)
  have hmul : (r + 1) * q ≤ n + r := Nat.mul_div_le (n + r) (r + 1)
  have hrq_lt : r * q < n := by
    refine Nat.lt_of_mul_lt_mul_left (a := r + 1) ?_
    calc (r + 1) * (r * q) = r * ((r + 1) * q) := by ring
      _ ≤ r * (n + r) := Nat.mul_le_mul_left r hmul
      _ = r * n + r * r := by ring
      _ < r * n + n := by omega
      _ = (r + 1) * n := by ring
  have hq_le_n : q ≤ n := by have := Nat.mul_le_mul_right q hr; omega
  have hq_div : (q : ℝ) < (n : ℝ) / r := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hr), show (q : ℝ) * r = ((r * q : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast hrq_lt
  rw [Nat.cast_sub hq_le_n]
  linarith [show (1 - (1 : ℝ) / r) * n = (n : ℝ) - (n : ℝ) / r by ring]

/-- Jump comparison for `turanTemplate r n`: when `0 < r` and `2 * r * (r + 1) ≤ n`, the minimum
degree in colours `2` and `3` strictly exceeds `n / (r + 1)`. -/
theorem minDegree_turanTemplate_one_gt_div_succ {r n : ℕ} (hr : 0 < r)
    (hn : 2 * r * (r + 1) ≤ n) :
    (n : ℝ) / (r + 1) < ((turanTemplate r n) 1).minDegree := by
  rw [minDegree_turanTemplate_one hr (by nlinarith)]
  set q := n / r
  have hdiv_mod : r * q + n % r = n := Nat.div_add_mod n r
  have hmod_lt : n % r < r := Nat.mod_lt n hr
  have hq_ge : 2 * r + 2 ≤ q := by nlinarith
  have hmul_expand : (q - 1) * (r + 1) + (r + 1) = r * q + q := by
    calc (q - 1) * (r + 1) + (r + 1) = ((q - 1) + 1) * (r + 1) :=
          (Nat.add_one_mul (q - 1) (r + 1)).symm
      _ = q * (r + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = r * q + q := by ring
  rw [div_lt_iff₀ (by positivity)]
  exact_mod_cast (show n < (q - 1) * (r + 1) by omega)

/-- Tightness of `turanTemplate (r + 1) n` for the main minimum-degree bound: for `1 ≤ r`,
`r * r < n`, and `2 * (r + 1) ≤ n`, `turanTemplate (r + 1) n` is Gallai, satisfies the hypotheses
of the main theorem at `r`, and achieves `δ(T_2) = δ(T_3) = n / (r + 1) - 1` (within `< 4` of
`2 n / (r + 1)`). -/
theorem turanTemplate_succ_tightness {r n : ℕ} (hr : 1 ≤ r) (hn_deg : r * r < n)
    (hn_pos : 2 * (r + 1) ≤ n) :
    (turanTemplate (r + 1) n).IsGallai ∧
      (1 - (1 : ℝ) / r) * n < ((turanTemplate (r + 1) n) 0).minDegree ∧
      0 < ((turanTemplate (r + 1) n) 2).minDegree ∧
      ((turanTemplate (r + 1) n) 2).minDegree ≤ ((turanTemplate (r + 1) n) 1).minDegree ∧
      ((turanTemplate (r + 1) n) 1).minDegree = n / (r + 1) - 1 ∧
      ((turanTemplate (r + 1) n) 2).minDegree = n / (r + 1) - 1 ∧
      2 * (n : ℝ) / (r + 1) - 4 <
        (((turanTemplate (r + 1) n) 1).minDegree +
          ((turanTemplate (r + 1) n) 2).minDegree : ℝ) := by
  have hr1_pos : 0 < r + 1 := by omega
  have hr1_le : r + 1 ≤ n := by omega
  have h1 := minDegree_turanTemplate_one hr1_pos hr1_le
  have h2 := minDegree_turanTemplate_two hr1_pos hr1_le
  have hdiv_ge2 : 2 ≤ n / (r + 1) := (Nat.le_div_iff_mul_le hr1_pos).mpr hn_pos
  refine ⟨isGallai_turanTemplate (r + 1) n,
    minDegree_turanTemplate_succ_zero_gt hr hn_deg, by rw [h2]; omega, by rw [h1, h2], h1, h2, ?_⟩
  rw [h1, h2, mul_div_assoc]
  have hmod_lt : n % (r + 1) < r + 1 := Nat.mod_lt n hr1_pos
  have hdiv_mod := Nat.div_add_mod n (r + 1)
  have hq_gt : (n : ℝ) / (r + 1) - 1 < (n / (r + 1) : ℕ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    exact_mod_cast (show n < (n / (r + 1) + 1) * (r + 1) by nlinarith)
  have hsub_cast : ((n / (r + 1) - 1 : ℕ) : ℝ) = (n / (r + 1) : ℕ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hsub_cast]
  linarith

/-- Asymptotic non-forcing criterion witnessed by `turanTemplate r`: if `2 ≤ r`, `δ₁ < 1 - 1 / r`,
`δ₂ < 1 / r`, and `δ₃ < 1 / r`, then `(δ₁, δ₂, δ₃)` is not a minimum-degree forcing triple. -/
theorem not_isMinDegreeForcingTriple_of_lt {r : ℕ} (hr : 2 ≤ r) {δ₁ δ₂ δ₃ : ℝ}
    (h1 : δ₁ < 1 - (1 : ℝ) / r) (h2 : δ₂ < (1 : ℝ) / r) (h3 : δ₃ < (1 : ℝ) / r) :
    ¬ IsMinDegreeForcingTriple δ₁ δ₂ δ₃ := by
  rw [isMinDegreeForcingTriple_iff]
  rintro ⟨_, _, N₀, hforce⟩
  have hr_pos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  let ε : ℝ := min ((1 : ℝ) / r - δ₂) ((1 : ℝ) / r - δ₃)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (N₀ : ℝ) ((1 : ℝ) / (ε * r) + 2))
  have hK_ge2 : 2 ≤ K := by
    have : (1 : ℝ) / (ε * r) + 2 < K := lt_of_le_of_lt (le_max_right _ _) hK
    have hpos : (0 : ℝ) < 1 / (ε * r) := by positivity
    exact_mod_cast le_of_lt (show (2 : ℝ) < K by linarith)
  let n : ℕ := K * r
  have hn_ge : N₀ ≤ n := le_trans
    (le_of_lt (by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hK))
    (Nat.le_mul_of_pos_right K hr_pos)
  have hn_pos : 0 < n := Nat.mul_pos (by omega) hr_pos
  have hr_le_n : r ≤ n := Nat.le_mul_of_pos_left r (by omega)
  have hεK : 1 < (K : ℝ) * (ε * r) := (div_lt_iff₀ (by positivity)).mp
    (by have := lt_of_le_of_lt (le_max_right _ _) hK; linarith)
  have hd0 : δ₁ * n < ((turanTemplate r n) 0).minDegree := by
    rw [minDegree_turanTemplate_zero hr_pos hn_pos]
    have hdiv : (n + r - 1) / r = K := by
      have hr_div : (r - 1) / r = 0 := Nat.div_eq_of_lt (Nat.sub_lt hr_pos zero_lt_one)
      rw [show n + r - 1 = (r - 1) + K * r by dsimp [n]; omega, Nat.add_mul_div_right _ _ hr_pos,
        hr_div, zero_add]
    rw [hdiv, Nat.cast_sub (Nat.le_mul_of_pos_right K hr_pos)]
    have hn_cast : (n : ℝ) = (K : ℝ) * r := by exact_mod_cast rfl
    rw [show (n : ℝ) - K = (1 - (1 : ℝ) / r) * n by rw [hn_cast]; field_simp]
    exact mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hn_pos)
  have hK_div : n / r = K := Nat.mul_div_cancel K hr_pos
  have hd_small : ∀ {δ : ℝ}, (1 : ℝ) / r - δ ≥ ε → δ * n < ((K - 1 : ℕ) : ℝ) := by
    intro δ hδ
    rw [Nat.cast_sub (by omega), Nat.cast_one, show (n : ℝ) = (K : ℝ) * r by exact_mod_cast rfl]
    have hmul_le : (K : ℝ) * (ε * r) ≤ (K : ℝ) * (((1 : ℝ) / r - δ) * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ (le_of_lt hrR)) (Nat.cast_nonneg K)
    rw [show ((1 : ℝ) / r - δ) * r = 1 - δ * r by field_simp] at hmul_le
    nlinarith
  have hd1 : δ₂ * n < ((turanTemplate r n) 1).minDegree := by
    rw [minDegree_turanTemplate_one hr_pos hr_le_n, hK_div]; exact hd_small (min_le_left _ _)
  have hd2 : δ₃ * n < ((turanTemplate r n) 2).minDegree := by
    rw [minDegree_turanTemplate_two hr_pos hr_le_n, hK_div]; exact hd_small (min_le_right _ _)
  exact ((ColouringTemplate.isGallai_iff _).mp (isGallai_turanTemplate r n))
    (hforce hn_ge (turanTemplate r n) hd0 hd1 hd2)

end Papers.arxiv_2305_12772

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, "Local differences determined by convex sets", arXiv:2304.00888 (v1),
https://arxiv.org/abs/2304.00888. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.PlanarIncidence.ConvexTranslate
public import Papers.arxiv_2304_00888.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Incidence Bounds, Rich-Difference Graph Constructions, and Section 3 Remarks

Formalizes Theorem `\ref{thm:largei}`, the restricted-graph difference bound `\eqref{graphs}`,
the `[RNW]` rich-difference remark, and the Section 3 concluding remarks (`\S 3.1` local sumsets
`E_i(S)` and `\S 3.2` recursive `D_{\{2,3,4\}}(S) = n + O(1)` construction) from
Krishnendu Bhowmick, Miriam Patry, and Oliver Roche-Newton,
*Local differences determined by convex sets* (`arXiv:2304.00888v1`).

## Main declarations

* `Papers.arxiv_2304_00888.IsAddConvex.exists_const_rpow_le_card_localDiffUpTo`,
  `Papers.arxiv_2304_00888.exists_const_rpow_le_minLocalDiff`,
  `Papers.arxiv_2304_00888.exists_const_rpow_le_minLocalDiff_of_rpow_le`:
  Theorem `\ref{thm:largei}` (`|D_i(S)| ≫ i^{3/2}` and `D_i(n) ≫ i^{3/2}` for `2 ≤ n` and `i ≤ n`,
  and the `n^{2/3 + ε} ≤ i ≤ n` superlinear regime).
* `Papers.arxiv_2304_00888.not_exists_const_rpow_le_minLocalDiff_unbounded`,
  `Papers.arxiv_2304_00888.minLocalDiff_one_one`: explicit counterexamples showing why
  `thm:largei` requires `i ≤ n` (and `2 ≤ n` when `i = 1`).
* `Papers.arxiv_2304_00888.IsAddConvex.exists_const_le_card_graphDiffSet`,
  `Papers.arxiv_2304_00888.IsAddConvex.exists_const_le_card_indexPairDiffSet`:
  restricted-graph difference bound `\eqref{graphs}` (`|{s_x - s_y : (x, y) ∈ G}| ≫ (|G|/n)^{3/2}`).
* `Papers.arxiv_2304_00888.exists_isAddConvex_card_indexPairDiffSet_eq_one`: `[RNW]`
  sparse-graph sharpness (`#S = 2m`, `#G = m`, `#D_G(S) = 1`).
* `Papers.arxiv_2304_00888.localBlockFinset`,
  `Papers.arxiv_2304_00888.sum_card_add_sub_le_card_localSumUpTo`,
  `Papers.arxiv_2304_00888.IsAddConvex.exists_const_mul_rpow_half_le_card_localSumUpTo`:
  Section 3.1 disjoint-block reduction for `E_i(S)` and unconditional `|E_i(S)| ≫ n i^{1/2}`
  via Elekes–Nathanson–Ruzsa (`Finset.IsAddConvex.mul_rpow_three_halves_le_card_add`).
* `Papers.arxiv_2304_00888.sec32Alpha`, `Papers.arxiv_2304_00888.sec32Finset`,
  `Papers.arxiv_2304_00888.isAddConvex_sec32Finset`,
  `Papers.arxiv_2304_00888.card_localDiffSet_234_sec32Finset_le`:
  Section 3.2 geometric-recurrence construction `s_n = s_{n-2} + s_{n-3} - s_{n-6}` proving
  `D_{\{2,3,4\}}(n) ≤ n + 3` for all `n : ℕ`.

## Source correspondence

* Section 1 (`\label{thm:largei}`, line 271) & Section 2 (lines 463–516, `\eqref{ST}`,
  `\eqref{graphs}`): `IsAddConvex.exists_const_rpow_le_card_localDiffUpTo`,
  `exists_const_rpow_le_minLocalDiff`,
  `exists_const_rpow_le_minLocalDiff_of_rpow_le`,
  `IsAddConvex.exists_const_le_card_graphDiffSet`,
  `IsAddConvex.exists_const_le_card_indexPairDiffSet`,
  `exists_isAddConvex_card_indexPairDiffSet_eq_one`.
* Section 3.1 (`E_i(S)`): `localBlockFinset`,
  `sum_card_add_sub_le_card_localSumUpTo`,
  `IsAddConvex.exists_const_mul_rpow_half_le_card_localSumUpTo`.
* Section 3.2 (`s_n = s_{n-2} + s_{n-3} - s_{n-6}`, `D_{\{2,3,4\}}(S)`):
  `sec32Alpha`, `sec32Finset`, `isAddConvex_sec32Finset`,
  `card_localDiffSet_234_sec32Finset_le`.

## Formalization Notes

* In `arXiv:2304.00888v1`, Theorem `\ref{thm:largei}` states `D_i(n) ≫ i^{3/2}` for all
  `i ∈ ℕ` without bounding `i ≤ n`. When `i ≥ n` (and `n ≥ 1`), `D_i(n) = D_{n-1}(n) ≤ n^2`
  remains bounded in `i`, so no uniform constant `C > 0` works for all `n` and `i`
  (`Finset.not_exists_const_rpow_le_minLocalDiff_unbounded`); moreover at `n = 1, i = 1`,
  `D_1(1) = 0 < C · 1^{3/2}`. Adding `2 ≤ n` and `i ≤ n` recovers the bound.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2304_00888

open Finset

/-! ### Restricted-Graph Difference Bound `\eqref{graphs}` and Theorem `\ref{thm:largei}` -/

section IncidenceBounds

private lemma rpow_two_thirds_cube_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_three_halves_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma szemeredi_graphs_algebra {n g d : ℝ} (hn : 1 ≤ n) (hg : 2 * n < g) (_hgn2 : g ≤ n ^ 2)
    (hd : 0 ≤ d)
    (hST : g * n ≤ 4 * (2 * n * d) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (2 / 3 : ℝ) +
      4 * (2 * n * d) + n ^ 2) :
    (1 / 256 : ℝ) * (g / n) ^ (3 / 2 : ℝ) ≤ d := by
  have hn_pos : 0 < n := by linarith
  have hg_pos : 0 < g := by linarith
  have hn2_le : n ^ 2 ≤ (1 / 2 : ℝ) * (g * n) := by nlinarith
  have h2_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
  have hprod_rpow : (2 * n * d) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (2 / 3 : ℝ) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * n ^ 2 * d ^ (2 / 3 : ℝ) := by
    have hmul : (2 * n * d) ^ (2 / 3 : ℝ) * (n ^ 2) ^ (2 / 3 : ℝ) =
        (2 * n * d * n ^ 2) ^ (2 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hn3 : (2 * n * d * n ^ 2) = 2 * n ^ 3 * d := by ring
    rw [hmul, hn3, Real.mul_rpow (by positivity) hd, Real.mul_rpow (by norm_num) (by positivity)]
    have hn3r : (n ^ 3) ^ (2 / 3 : ℝ) = n ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hn3r]
  rw [mul_assoc 4, hprod_rpow] at hST
  have h8 : (1 / 2 : ℝ) * (g * n) ≤ 8 * n ^ 2 * d ^ (2 / 3 : ℝ) + 8 * n * d := by
    have h1 : 4 * ((2 : ℝ) ^ (2 / 3 : ℝ) * n ^ 2 * d ^ (2 / 3 : ℝ)) ≤
        8 * n ^ 2 * d ^ (2 / 3 : ℝ) := by
      have hdr : 0 ≤ d ^ (2 / 3 : ℝ) := Real.rpow_nonneg hd _
      have hcoef : 4 * ((2 : ℝ) ^ (2 / 3 : ℝ) * (n ^ 2 * d ^ (2 / 3 : ℝ))) ≤
          4 * (2 * (n ^ 2 * d ^ (2 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by norm_num)
      linarith
    linarith
  by_cases hlin : (1 / 4 : ℝ) * (g * n) ≤ 8 * n * d
  · have hd_ge : g / 32 ≤ d := by
      have : n * (g / 32) ≤ n * d := by linarith
      exact le_of_mul_le_mul_left this hn_pos
    have hgn_le : (g / n) ^ (3 / 2 : ℝ) ≤ g := by
      have hcube : ((g / n) ^ (3 / 2 : ℝ)) ^ 2 ≤ g ^ 2 := by
        rw [rpow_three_halves_sq_eq (by positivity), div_pow, div_le_iff₀ (pow_pos hn_pos 3)]
        have hn2_le3 : n ^ 2 ≤ n ^ 3 := by nlinarith
        nlinarith [sq_nonneg g]
      by_contra hgt; push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt hg_pos.le (by decide : 2 ≠ 0)
      linarith
    linarith
  · push Not at hlin
    have hdom : (1 / 4 : ℝ) * (g * n) ≤ 8 * n ^ 2 * d ^ (2 / 3 : ℝ) := by linarith
    have hdiv : g / (32 * n) ≤ d ^ (2 / 3 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hgn_le : g * n ≤ (d ^ (2 / 3 : ℝ) * (32 * n)) * n := by linarith
      exact le_of_mul_le_mul_right hgn_le hn_pos
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ g / (32 * n)) hdiv 3
    rw [rpow_two_thirds_cube_eq hd] at hcube
    have hsq : ((1 / 256 : ℝ) * (g / n) ^ (3 / 2 : ℝ)) ^ 2 ≤ d ^ 2 := by
      rw [mul_pow, rpow_three_halves_sq_eq (by positivity)]
      have h32 : (g / (32 * n)) ^ 3 = (1 / 32768 : ℝ) * (g / n) ^ 3 := by ring
      rw [h32] at hcube
      have hgn_nn : 0 ≤ (1 / 32768 : ℝ) * (g / n) ^ 3 := by positivity
      calc ((1 / 256 : ℝ) ^ 2 * (g / n) ^ 3)
          = (1 / 2 : ℝ) * ((1 / 32768 : ℝ) * (g / n) ^ 3) := by ring
        _ ≤ 1 * ((1 / 32768 : ℝ) * (g / n) ^ 3) :=
            mul_le_mul_of_nonneg_right (by norm_num) hgn_nn
        _ ≤ d ^ 2 := by linarith
    by_contra hgt; push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt hd (by decide : 2 ≠ 0)
    linarith

private lemma orderEmbOfFin_Icc_image_eq {f : ℝ → ℝ} (hf_mono : StrictMono f) {S : Finset ℝ}
    {n : ℕ} (hS : S = (Finset.Icc 1 n).image (fun k : ℕ ↦ f k)) (_hcard : #S = n)
    (k : Fin #S) : S.orderEmbOfFin rfl k = f ((k.1 + 1 : ℕ) : ℝ) := by
  let g : Fin #S → ℝ := fun r ↦ f ((r.1 + 1 : ℕ) : ℝ)
  have hg : StrictMono g := fun a b hab ↦
    hf_mono (Nat.cast_lt.mpr (Nat.add_lt_add_right hab 1))
  have hg_mem : ∀ r : Fin #S, g r ∈ S := fun r ↦ by
    rw [hS]
    exact mem_image.mpr ⟨r.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have heq : S.orderEmbOfFin rfl = OrderEmbedding.ofStrictMono g hg :=
    (orderEmbOfFin_unique' rfl hg_mem).symm
  rw [heq]; rfl

/-- **Restricted-graph difference bound `\eqref{graphs}` (`Fin #S × Fin #S` form)**:
for every additively convex finite set `S ⊆ ℝ` with `#S ≥ 1` and every
`G : Finset (Fin #S × Fin #S)`, `1 / 256 * (#G / #S) ^ (3 / 2) ≤ #(graphDiffSet S G)`. -/
theorem IsAddConvex.exists_const_le_card_graphDiffSet :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℝ), S.IsAddConvex → 1 ≤ #S →
      ∀ (G : Finset (Fin #S × Fin #S)),
        C * ((#G : ℝ) / (#S : ℝ)) ^ (3 / 2 : ℝ) ≤ (#(graphDiffSet S G) : ℝ) := by
  refine ⟨1 / 256, by norm_num, fun S hS hn G ↦ ?_⟩
  let n : ℕ := #S
  let d : ℕ := #(graphDiffSet S G)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hG0 : #G = 0
  · rw [hG0, Nat.cast_zero, zero_div, Real.zero_rpow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  have hG_pos : 1 ≤ #G := Nat.pos_of_ne_zero hG0
  by_cases hG2n : #G ≤ 2 * n
  · obtain ⟨p₀, hp₀⟩ := card_pos.mp hG_pos
    have hd_pos : 1 ≤ d :=
      card_pos.mpr ⟨_, mem_graphDiffSet_iff.mpr ⟨p₀.1, p₀.2, hp₀, rfl⟩⟩
    have hgn : (#G : ℝ) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by exact_mod_cast hG2n)
    have hrpow : ((#G : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 := by
      calc ((#G : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hgn (by norm_num)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  · push Not at hG2n
    obtain ⟨f, hf_conv, hf_mono, hS_eq⟩ := isAddConvex_iff_exists_strictConvexOn_strictMono.mp hS
    have hS_order : ∀ k : Fin #S, S.orderEmbOfFin rfl k = f ((k.1 + 1 : ℕ) : ℝ) :=
      orderEmbOfFin_Icc_image_eq hf_mono hS_eq rfl
    let X : Finset ℝ := (Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)).image (Int.cast : ℤ → ℝ)
    have hX_card : #X ≤ 2 * n := by
      rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]
      omega
    let J : Finset ℝ := (Finset.Icc 1 n).image (Nat.cast : ℕ → ℝ)
    have hJ_card : #J = n := by
      rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
    let P : Finset (ℝ × ℝ) := X ×ˢ graphDiffSet S G
    let T : Finset (ℝ × ℝ) := J ×ˢ S
    have hinc_ge : #G * n ≤ convexTranslateIncidences f P T := by
      classical
      rw [convexTranslateIncidences_def]
      let φ : (Fin #S × Fin #S) × ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun pj ↦
        (((((pj.1.1.1 : ℤ) + 1 - (pj.2 : ℤ) : ℤ) : ℝ),
            S.orderEmbOfFin rfl pj.1.1 - S.orderEmbOfFin rfl pj.1.2),
          ((pj.2 : ℝ), S.orderEmbOfFin rfl pj.1.2))
      have hφ_inj : Set.InjOn φ (↑(G ×ˢ Finset.Icc 1 n) : Set _) := by
        rintro ⟨⟨x₁, y₁⟩, j₁⟩ h₁ ⟨⟨x₂, y₂⟩, j₂⟩ h₂ heq
        simp only [φ, Prod.mk.injEq] at heq
        obtain ⟨⟨hx_eq, _⟩, hj_eq, hy_eq⟩ := heq
        have hj : j₁ = j₂ := Nat.cast_injective hj_eq
        have hy : y₁ = y₂ := (S.orderEmbOfFin rfl).injective hy_eq
        have hx_int : (x₁.1 : ℤ) + 1 - (j₁ : ℤ) = (x₂.1 : ℤ) + 1 - (j₂ : ℤ) :=
          Int.cast_injective hx_eq
        have hx : x₁ = x₂ := Fin.ext (by omega)
        rw [hx, hy, hj]
      have hφ_sub : (G ×ˢ Finset.Icc 1 n).image φ ⊆
          (P ×ˢ T).filter fun pu ↦ pu.1 ∈ Real.convexTranslateCurve f pu.2 := by
        intro pu hpu
        obtain ⟨⟨⟨x, y⟩, j⟩, hmem, rfl⟩ := mem_image.mp hpu
        rw [mem_product, mem_Icc] at hmem
        have hX_mem : (((x.1 : ℤ) + 1 - (j : ℤ) : ℤ) : ℝ) ∈ X :=
          mem_image.mpr ⟨(x.1 : ℤ) + 1 - (j : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        have hD_mem : S.orderEmbOfFin rfl x - S.orderEmbOfFin rfl y ∈ graphDiffSet S G :=
          mem_graphDiffSet_iff.mpr ⟨x, y, hmem.1, rfl⟩
        have hJ_mem : (j : ℝ) ∈ J := mem_image.mpr ⟨j, mem_Icc.mpr hmem.2, rfl⟩
        have hS_mem : S.orderEmbOfFin rfl y ∈ S := orderEmbOfFin_mem S rfl y
        refine mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨hX_mem, hD_mem⟩, mem_product.mpr ⟨hJ_mem, hS_mem⟩⟩, ?_⟩
        rw [Real.mem_convexTranslateCurve_iff]
        dsimp only [φ]
        rw [hS_order x, hS_order y]
        have harg : ((((x.1 : ℤ) + 1 - (j : ℤ) : ℤ) : ℝ) + (j : ℝ)) = ((x.1 + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [harg]
      calc #G * n = #G * #(Finset.Icc 1 n) := by rw [Nat.card_Icc, show n + 1 - 1 = n by omega]
        _ = #(G ×ˢ Finset.Icc 1 n) := (card_product _ _).symm
        _ = #((G ×ˢ Finset.Icc 1 n).image φ) := (card_image_of_injOn hφ_inj).symm
        _ ≤ _ := card_le_card hφ_sub
    have hST := convexTranslateIncidences_le_szemerediTrotter hf_conv P T
    have hP_le : (P.card : ℝ) ≤ 2 * (n : ℝ) * (d : ℝ) := by
      have : P.card ≤ 2 * n * d := by
        rw [card_product]
        exact Nat.mul_le_mul_right d hX_card
      exact_mod_cast this
    have hT_eq : (T.card : ℝ) = (n : ℝ) ^ 2 := by
      have : T.card = n * n := by rw [card_product, hJ_card]
      rw [this]; push_cast; ring
    have hP_nn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have hinc_real : (#G : ℝ) * (n : ℝ) ≤ (convexTranslateIncidences f P T : ℝ) := by
      exact_mod_cast hinc_ge
    have hST' : (#G : ℝ) * (n : ℝ) ≤
        4 * (2 * (n : ℝ) * (d : ℝ)) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) +
          4 * (2 * (n : ℝ) * (d : ℝ)) + (n : ℝ) ^ 2 := by
      have hp1 : (P.card : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (n : ℝ) * (d : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hP_nn hP_le (by norm_num)
      have htn : (0 : ℝ) ≤ ((T.card : ℝ) ^ (2 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hmul : 4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (T.card : ℝ) ^ (2 / 3 : ℝ) ≤
          4 * (2 * (n : ℝ) * (d : ℝ)) ^ (2 / 3 : ℝ) * (T.card : ℝ) ^ (2 / 3 : ℝ) := by
        nlinarith
      rw [hT_eq] at hmul hST
      linarith
    have hG_le_n2 : (#G : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hcard_le : #G ≤ Fintype.card (Fin #S × Fin #S) := card_le_univ G
      rw [Fintype.card_prod, Fintype.card_fin] at hcard_le
      have hcast : (#G : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast (show #G ≤ n * n from hcard_le)
      linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
    exact szemeredi_graphs_algebra (by exact_mod_cast hn) (by exact_mod_cast hG2n) hG_le_n2
      (Nat.cast_nonneg d) hST'

/-- **Restricted-graph difference bound `\eqref{graphs}` (1-based `G ⊆ [n] × [n]` form)**:
for every additively convex finite set `S ⊆ ℝ` with `#S ≥ 1` and every
`G ⊆ Finset.Icc 1 #S ×ˢ Finset.Icc 1 #S`,
`C * (#G / #S) ^ (3 / 2) ≤ #(indexPairDiffSet S G)`. -/
theorem IsAddConvex.exists_const_le_card_indexPairDiffSet :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℝ), S.IsAddConvex → 1 ≤ #S →
      ∀ (G : Finset (ℕ × ℕ)), G ⊆ Finset.Icc 1 #S ×ˢ Finset.Icc 1 #S →
        C * ((#G : ℝ) / (#S : ℝ)) ^ (3 / 2 : ℝ) ≤ (#(indexPairDiffSet S G) : ℝ) := by
  obtain ⟨C, hC, hgraph⟩ := IsAddConvex.exists_const_le_card_graphDiffSet
  refine ⟨C, hC, fun S hS hn G hG ↦ ?_⟩
  rw [indexPairDiffSet_eq_graphDiffSet]
  simpa [card_indexPairToFinGraph_of_subset hG] using hgraph S hS hn (indexPairToFinGraph S G)

/-- **Theorem `\ref{thm:largei}` (cardinal form)**: there exists an absolute constant `C > 0`
such that every additively convex finite set `S ⊆ ℝ` with `2 ≤ #S` and every `i ≤ #S` satisfy
`C * i ^ (3 / 2) ≤ |D_i(S)|`. -/
theorem IsAddConvex.exists_const_rpow_le_card_localDiffUpTo :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℝ), S.IsAddConvex → 2 ≤ #S → ∀ i : ℕ, i ≤ #S →
      C * (i : ℝ) ^ (3 / 2 : ℝ) ≤ (#(localDiffUpTo i S) : ℝ) := by
  obtain ⟨C₀, hC₀, hgraph⟩ := IsAddConvex.exists_const_le_card_graphDiffSet
  refine ⟨C₀ / 16, by positivity, fun S hS hn i hi ↦ ?_⟩
  have hS_pos : 1 ≤ #S := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  · let j : ℕ := min i (#S / 2)
    have hj_pos : 1 ≤ j := by dsimp [j]; omega
    have hj_le : j ≤ #S / 2 := Nat.min_le_right i (#S / 2)
    have hj_i : j ≤ i := Nat.min_le_left i (#S / 2)
    have hi_le_3j : i ≤ 3 * j := by
      dsimp [j]
      by_cases hij : i ≤ #S / 2
      · rw [min_eq_left hij]; omega
      · rw [min_eq_right (le_of_not_ge hij)]; omega
    let G : Finset (Fin #S × Fin #S) :=
      (Finset.univ : Finset (Fin #S × Fin #S)).filter fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ j
    have hD_eq : localDiffUpTo j S = graphDiffSet S G := by
      rw [localDiffUpTo_eq_localDiffSet, localDiffSet_eq_graphDiffSet]
      congr 1; ext p
      simp only [G, mem_filter, mem_univ, true_and, mem_Icc]
      exact and_congr_right fun hp ↦ ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨by omega, hle⟩⟩
    have hG_ge : (#S - j) * j ≤ #G := by
      let pairs := Finset.range (#S - j) ×ˢ Finset.Icc 1 j
      let embed : ℕ × ℕ → Fin #S × Fin #S := fun q ↦
        if h : q.1 + q.2 < #S then (⟨q.1 + q.2, h⟩, ⟨q.1, by omega⟩) else (⟨0, hS_pos⟩, ⟨0, hS_pos⟩)
      have hemb_inj : Set.InjOn embed (↑pairs : Set (ℕ × ℕ)) := by
        rintro ⟨y₁, d₁⟩ h₁ ⟨y₂, d₂⟩ h₂ heq
        rw [mem_coe, mem_product, mem_range, mem_Icc] at h₁ h₂
        have hy₁ : y₁ + d₁ < #S := by omega
        have hy₂ : y₂ + d₂ < #S := by omega
        simp only [embed, hy₁, hy₂, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
        ext <;> dsimp <;> omega
      have hemb_sub : pairs.image embed ⊆ G := by
        intro p hp
        obtain ⟨⟨y, d⟩, hmem, rfl⟩ := mem_image.mp hp
        rw [mem_product, mem_range, mem_Icc] at hmem
        have hyd : y + d < #S := by omega
        simp only [embed, hyd, ↓reduceDIte, G, mem_filter, mem_univ, true_and, Fin.lt_def]
        omega
      calc (#S - j) * j = #pairs := by simp [pairs, card_product, Nat.card_Icc]
        _ = #(pairs.image embed) := (card_image_of_injOn hemb_inj).symm
        _ ≤ #G := card_le_card hemb_sub
    have hG_ge_half : (#S : ℝ) * (j : ℝ) / 2 ≤ (#G : ℝ) := by
      have h1 : #S * j ≤ 2 * #G := by
        have : #S ≤ 2 * (#S - j) := by omega
        calc #S * j ≤ 2 * (#S - j) * j := Nat.mul_le_mul_right j this
          _ = 2 * ((#S - j) * j) := by ring
          _ ≤ 2 * #G := Nat.mul_le_mul_left 2 hG_ge
      have h1r : (#S : ℝ) * (j : ℝ) ≤ 2 * (#G : ℝ) := by exact_mod_cast h1
      linarith
    have hbound_j := hgraph S hS hS_pos G
    rw [← hD_eq] at hbound_j
    have hmono : (#(localDiffUpTo j S) : ℝ) ≤ (#(localDiffUpTo i S) : ℝ) := by
      exact_mod_cast card_le_card (localDiffUpTo_mono_left hj_i S)
    have hratio : (j : ℝ) / 2 ≤ (#G : ℝ) / (#S : ℝ) := by
      have hn_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS_pos
      rw [div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    have hrpow_ratio : ((j : ℝ) / 2) ^ (3 / 2 : ℝ) ≤ ((#G : ℝ) / (#S : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hratio (by norm_num)
    have hstep1 : ((i : ℝ) / 6) ^ (3 / 2 : ℝ) ≤ ((j : ℝ) / 2) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hi3j : (i : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hi_le_3j
      linarith
    have h6 : (1 / 16 : ℝ) ≤ (1 / 6 : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (1 / 16 : ℝ) ^ 2 ≤ ((1 / 6 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [rpow_three_halves_sq_eq (by positivity)]; norm_num
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by positivity) _) (by decide : 2 ≠ 0)]
    have hi6 : (1 / 16 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ) ≤ ((i : ℝ) / 6) ^ (3 / 2 : ℝ) := by
      calc (1 / 16 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ)
          ≤ (1 / 6 : ℝ) ^ (3 / 2 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ((i : ℝ) / 6) ^ (3 / 2 : ℝ) := by
            rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
              show (1 / 6 : ℝ) * (i : ℝ) = (i : ℝ) / 6 by ring]
    calc (C₀ / 16) * (i : ℝ) ^ (3 / 2 : ℝ)
        = C₀ * ((1 / 16 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ)) := by ring
      _ ≤ C₀ * ((i : ℝ) / 6) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hi6 hC₀.le
      _ ≤ C₀ * ((j : ℝ) / 2) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hstep1 hC₀.le
      _ ≤ C₀ * ((#G : ℝ) / (#S : ℝ)) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow_ratio hC₀.le
      _ ≤ (#(localDiffUpTo j S) : ℝ) := hbound_j
      _ ≤ (#(localDiffUpTo i S) : ℝ) := hmono

/-- **Theorem `\ref{thm:largei}` (extremal form)**: there exists an absolute constant `C > 0`
such that `C * i ^ (3 / 2) ≤ D_i(n)` for all `n ≥ 2` and `i ≤ n`. -/
theorem exists_const_rpow_le_minLocalDiff :
    ∃ C : ℝ, 0 < C ∧ ∀ (n i : ℕ), 2 ≤ n → i ≤ n →
      C * (i : ℝ) ^ (3 / 2 : ℝ) ≤ (minLocalDiff i n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := IsAddConvex.exists_const_rpow_le_card_localDiffUpTo
  refine ⟨C, hC, fun n i hn hi ↦ ?_⟩
  obtain ⟨S, ⟨hc, hS⟩, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiff i n
  rw [← hEq]
  exact hbound S hS (hc ▸ hn) i (hc ▸ hi)

/-- Superlinear corollary from line 271: for any `ε : ℝ`, if `2 ≤ n` and
`n ^ (2 / 3 + ε) ≤ i ≤ n`, then `D_i(n) ≥ C * n ^ (1 + (3 / 2) ε)`. -/
theorem exists_const_rpow_le_minLocalDiff_of_rpow_le {ε : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n i : ℕ), 2 ≤ n → (n : ℝ) ^ (2 / 3 + ε : ℝ) ≤ (i : ℝ) → i ≤ n →
      C * (n : ℝ) ^ (1 + (3 / 2) * ε : ℝ) ≤ (minLocalDiff i n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_rpow_le_minLocalDiff
  refine ⟨C, hC, fun n i hn hlo hhi ↦ ?_⟩
  have h1 : ((n : ℝ) ^ (2 / 3 + ε : ℝ)) ^ (3 / 2 : ℝ) ≤ (i : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlo (by norm_num)
  have heq : ((n : ℝ) ^ (2 / 3 + ε : ℝ)) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 + (3 / 2) * ε : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [heq] at h1
  exact (mul_le_mul_of_nonneg_left h1 hC.le).trans (hbound n i hn hhi)

/-- Sharpness of `n ≥ 2` in Theorem `\ref{thm:largei}`: at `n = 1` and `i = 1`, `D_1(1) = 0`. -/
theorem minLocalDiff_one_one : minLocalDiff 1 1 = 0 := by simp [minLocalDiff_one]

/-- Disproof of the unbounded-`i` quantifier in `arXiv:2304.00888v1` Theorem `\ref{thm:largei}`:
for every `C > 0` and every `n : ℕ` there exists `i : ℕ` with `D_i(n) < C * i ^ (3 / 2)`. -/
theorem not_exists_const_rpow_le_minLocalDiff_unbounded :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (n i : ℕ), C * (i : ℝ) ^ (3 / 2 : ℝ) ≤ (minLocalDiff i n : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  let n : ℕ := 2
  have hupper : ∀ i : ℕ, minLocalDiff i n ≤ n ^ 2 := fun i ↦ by
    refine (minLocalDiff_le_of_mem ⟨card_geomTwoFinset n, isAddConvex_geomTwoFinset n⟩).trans ?_
    classical
    rw [localDiffUpTo_def]
    calc #(((Finset.univ : Finset (Fin #(geomTwoFinset n) × Fin #(geomTwoFinset n))).filter
            (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)).image
            (fun p ↦ (geomTwoFinset n).orderEmbOfFin rfl p.1 -
              (geomTwoFinset n).orderEmbOfFin rfl p.2))
        ≤ #((Finset.univ : Finset (Fin #(geomTwoFinset n) × Fin #(geomTwoFinset n))).filter
            (fun p ↦ p.2 < p.1 ∧ (p.1 : ℕ) - (p.2 : ℕ) ≤ i)) := card_image_le
      _ ≤ #(Finset.univ : Finset (Fin #(geomTwoFinset n) × Fin #(geomTwoFinset n))) :=
          card_filter_le _ _
      _ = n ^ 2 := by simp [card_geomTwoFinset, sq]
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 : ℝ) / C + 4)
  let i : ℕ := (k + 1) ^ 2
  have hi_bound := hbound n i
  have hle : (minLocalDiff i n : ℝ) ≤ 4 := by
    have : minLocalDiff i n ≤ 4 := (hupper i).trans_eq (by decide)
    exact_mod_cast this
  have hrpow : (i : ℝ) ^ (3 / 2 : ℝ) = ((k : ℝ) + 1) ^ 3 := by
    have hi_cast : (i : ℝ) = ((k : ℝ) + 1) ^ 2 := by dsimp [i]; push_cast; ring
    rw [hi_cast, ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrpow] at hi_bound
  have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith
  have hk_cube : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hlarge : 4 < C * ((k : ℝ) + 1) ^ 3 := by
    calc (4 : ℝ) < C * (4 / C) + C * 4 := by
          rw [mul_div_cancel₀ _ hC.ne']; linarith
      _ = C * (4 / C + 4) := by ring
      _ < C * (k : ℝ) := mul_lt_mul_of_pos_left hk hC
      _ < C * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) hC
      _ ≤ C * ((k : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left hk_cube hC.le
  linarith

end IncidenceBounds

/-! ### `[RNW]` Sparse-Graph Sharpness Construction (Line 516) -/

section RNWConstruction

private def rnwGap (m : ℕ) : ℕ → ℕ
  | k => if h1 : k < m then 2 * m + k
    else if h2 : k < 2 * m - 1 then
      have : 2 * (k - m) < k := by omega
      have : 2 * (k - m) + 1 < k := by omega
      rnwGap m (2 * (k - m)) + rnwGap m (2 * (k - m) + 1)
    else 0

private lemma rnwGap_lt {m k : ℕ} (hk : k < m) : rnwGap m k = 2 * m + k := by
  rw [rnwGap]; simp [hk]

private lemma rnwGap_ge {m r : ℕ} (hr : r + 1 < m) :
    rnwGap m (m + r) = rnwGap m (2 * r) + rnwGap m (2 * r + 1) := by
  have hk1 : ¬ (m + r < m) := by omega
  have hk2 : m + r < 2 * m - 1 := by omega
  conv_lhs => rw [rnwGap]
  simp [hk1, hk2]

private lemma rnwGap_pos {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 * m - 1) : 0 < rnwGap m k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h1 : k < m
    · rw [rnwGap_lt h1]; omega
    · obtain ⟨r, rfl⟩ : ∃ r, k = m + r := ⟨k - m, by omega⟩
      have hr : r + 1 < m := by omega
      rw [rnwGap_ge hr]
      have h2r := ih (2 * r) (by omega) (by omega)
      omega

private lemma rnwGap_strictMono {m : ℕ} (hm : 1 ≤ m) :
    ∀ k₁ k₂, k₁ < k₂ → k₂ < 2 * m - 1 → rnwGap m k₁ < rnwGap m k₂ := by
  have hstep : ∀ k, k + 1 < 2 * m - 1 → rnwGap m k < rnwGap m (k + 1) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h1 : k + 1 < m
      · rw [rnwGap_lt (by omega), rnwGap_lt h1]; omega
      · by_cases h2 : k < m
        · have hk_eq : k + 1 = m := by omega
          have hm2 : 2 ≤ m := by omega
          rw [rnwGap_lt h2, hk_eq, show m = m + 0 by omega, rnwGap_ge (r := 0) (by omega),
            rnwGap_lt (by omega), rnwGap_lt (by omega)]
          omega
        · obtain ⟨r, rfl⟩ : ∃ r, k = m + r := ⟨k - m, by omega⟩
          have hr1 : r + 1 < m := by omega
          have hr2 : r + 2 < m := by omega
          rw [show m + r + 1 = m + (r + 1) by omega, rnwGap_ge hr1, rnwGap_ge hr2]
          have hA : rnwGap m (2 * r) < rnwGap m (2 * r + 1) := ih (2 * r) (by omega) (by omega)
          have hB : rnwGap m (2 * r + 1) < rnwGap m (2 * (r + 1)) :=
            ih (2 * r + 1) (by omega) (by omega)
          have hC : rnwGap m (2 * (r + 1)) < rnwGap m (2 * (r + 1) + 1) :=
            ih (2 * (r + 1)) (by omega) (by omega)
          omega
  intro k₁ k₂ hlt hk₂
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + 1 + d := ⟨k₂ - k₁ - 1, by omega⟩
  induction d with
  | zero => exact hstep k₁ hk₂
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (k₁ + 1 + d) hk₂)

private def rnwSeq (m k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (rnwGap m j : ℝ)

private lemma rnwSeq_strictMono {m : ℕ} (hm : 1 ≤ m) :
    ∀ i j, i < j → j < 2 * m → rnwSeq m i < rnwSeq m j := by
  have hstep : ∀ k, k + 1 < 2 * m → rnwSeq m k < rnwSeq m (k + 1) := fun k hk ↦ by
    dsimp only [rnwSeq]
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < (rnwGap m k : ℝ) := Nat.cast_pos.mpr (rnwGap_pos hm (by omega))
    linarith
  intro i j hij hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => exact hstep i hj
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (i + 1 + d) hj)

/-- **`[RNW]` sparse-graph sharpness construction (line 516)**: for every `m ≥ 1` there exist a
convex set `S ⊆ ℝ` of size `2m` and a 1-indexed pair set `G ⊆ [2m] × [2m]` of size `m` such
that `|{s_x - s_y : (x, y) ∈ G}| = 1`. -/
theorem exists_isAddConvex_card_indexPairDiffSet_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ (S : Finset ℝ) (G : Finset (ℕ × ℕ)),
      S.IsAddConvex ∧ #S = 2 * m ∧ G ⊆ Finset.Icc 1 #S ×ˢ Finset.Icc 1 #S ∧
      #G = m ∧ #(indexPairDiffSet S G) = 1 := by
  classical
  let S : Finset ℝ := (Finset.range (2 * m)).image (rnwSeq m)
  let G : Finset (ℕ × ℕ) := (Finset.range m).image fun r ↦ (m + r + 1, 2 * r + 1)
  have hS_inj : Set.InjOn (rnwSeq m) (↑(Finset.range (2 * m)) : Set ℕ) := by
    intro a ha b hb hab
    rw [mem_coe, mem_range] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (rnwSeq_strictMono hm a b h hb).ne
    · rfl
    · exact absurd hab.symm (rnwSeq_strictMono hm b a h ha).ne
  have hS_card : #S = 2 * m := by
    rw [card_image_of_injOn hS_inj, card_range]
  have hS_conv : S.IsAddConvex := by
    rw [isAddConvex_image_range_iff (fun i j hij hj ↦ rnwSeq_strictMono hm i j hij hj)]
    intro i hi
    dsimp only [rnwSeq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := i + 1), Finset.sum_range_succ]
    have hlt := rnwGap_strictMono hm i (i + 1) (Nat.lt_succ_self i) (by omega)
    have hltr : (rnwGap m i : ℝ) < (rnwGap m (i + 1) : ℝ) := by exact_mod_cast hlt
    linarith
  have hG_sub : G ⊆ Finset.Icc 1 #S ×ˢ Finset.Icc 1 #S := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
    rw [mem_range] at hr
    rw [mem_product, mem_Icc, mem_Icc, hS_card]
    omega
  have hG_inj : Function.Injective (fun r : ℕ ↦ (m + r + 1, 2 * r + 1)) := by
    intro r₁ r₂ heq
    have hfst := (Prod.mk.inj heq).1
    omega
  have hG_card : #G = m := by
    rw [card_image_of_injective _ hG_inj, card_range]
  have hconst : ∀ r < m, rnwSeq m (m + r) - rnwSeq m (2 * r) = rnwSeq m m - rnwSeq m 0 := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep : rnwSeq m (m + (r + 1)) - rnwSeq m (2 * (r + 1)) =
          rnwSeq m (m + r) - rnwSeq m (2 * r) := by
        dsimp only [rnwSeq]
        rw [show m + (r + 1) = (m + r) + 1 by omega, Finset.sum_range_succ,
          show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have hgap :
            (rnwGap m (m + r) : ℝ) = (rnwGap m (2 * r) : ℝ) + (rnwGap m (2 * r + 1) : ℝ) := by
          exact_mod_cast rnwGap_ge (r := r) (by omega)
        linarith
      exact hstep.trans (ih (by omega))
  let emb : Fin #S → ℝ := fun k ↦ rnwSeq m k.1
  have hemb_strict : StrictMono emb := fun a b hab ↦
    rnwSeq_strictMono hm a.1 b.1 hab (by rw [← hS_card]; exact b.2)
  have hS_order : ∀ k : Fin #S, S.orderEmbOfFin rfl k = rnwSeq m k.1 := fun k ↦ by
    have heq : S.orderEmbOfFin rfl = OrderEmbedding.ofStrictMono emb hemb_strict := by
      refine (orderEmbOfFin_unique' rfl fun r ↦ ?_).symm
      exact mem_image.mpr ⟨r.1, mem_range.mpr (by rw [← hS_card]; exact r.2), rfl⟩
    rw [heq]; rfl
  have hdiff_eq : indexPairDiffSet S G = {rnwSeq m m - rnwSeq m 0} := by
    ext z
    rw [mem_indexPairDiffSet_iff, mem_singleton]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      obtain ⟨r, hr, hpair⟩ := mem_image.mp hxy
      rw [mem_range] at hr
      rw [Prod.mk.injEq] at hpair
      rw [hS_order x, hS_order y, show x.1 = m + r by omega, show y.1 = 2 * r by omega]
      exact hconst r hr
    · rintro rfl
      refine ⟨⟨m, by omega⟩, ⟨0, by omega⟩, mem_image.mpr ⟨0, mem_range.mpr hm, rfl⟩, ?_⟩
      rw [hS_order, hS_order]
  refine ⟨S, G, hS_conv, hS_card, hG_sub, hG_card, ?_⟩
  rw [hdiff_eq, card_singleton]

end RNWConstruction

/-! ### Section 3.1: Local Sum Operator `E_i(S)` Block Reduction and Unconditional Bound -/

section Section31LocalSums

/-- Consecutive `i`-element block `B_j = {s_{j i}, ..., s_{(j+1) i - 1}}` of a finite set
`S ⊆ ℝ` (`B_j = ∅` when `(j + 1) * i > #S`). -/
noncomputable def localBlockFinset (S : Finset ℝ) (i j : ℕ) : Finset ℝ := by
  classical
  exact if h : (j + 1) * i ≤ #S then
    (Finset.univ : Finset (Fin i)).image fun r ↦
      S.orderEmbOfFin rfl ⟨j * i + r.1, by nlinarith [r.2]⟩
  else ∅

/-- Definitional equality unfolding `Finset.localBlockFinset`. -/
theorem localBlockFinset_def (S : Finset ℝ) (i j : ℕ) :
    localBlockFinset S i j =
      if h : (j + 1) * i ≤ #S then
        (Finset.univ : Finset (Fin i)).image fun r ↦
          S.orderEmbOfFin rfl ⟨j * i + r.1, by nlinarith [r.2]⟩
      else ∅ := by
  classical
  simp [localBlockFinset]

private lemma localBlockFinset_of_le {S : Finset ℝ} {i j : ℕ} (h : (j + 1) * i ≤ #S) :
    localBlockFinset S i j =
      (Finset.univ : Finset (Fin i)).image fun r ↦
        S.orderEmbOfFin rfl ⟨j * i + r.1, by nlinarith [r.2]⟩ := by
  classical
  simp [localBlockFinset, h]

private lemma card_localBlockFinset {S : Finset ℝ} {i j : ℕ} (h : (j + 1) * i ≤ #S) :
    #(localBlockFinset S i j) = i := by
  classical
  rw [localBlockFinset_of_le h, card_image_of_injective]
  · simp
  · intro a b hab
    have := (S.orderEmbOfFin rfl).injective hab
    exact Fin.ext (by simp only [Fin.ext_iff] at this; omega)

private lemma isAddConvex_localBlockFinset {S : Finset ℝ} (hS : S.IsAddConvex) {i j : ℕ}
    (h : (j + 1) * i ≤ #S) : (localBlockFinset S i j).IsAddConvex := by
  classical
  rw [localBlockFinset_of_le h, isAddConvex_image_univ_iff]
  · intro k hk
    exact hS (j * i + k) (by nlinarith)
  · intro a b hab
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- **Section 3.1 disjoint-block reduction**: partitioning any finite set `S ⊆ ℝ` into
`t = #S / i` disjoint consecutive blocks `B_j = localBlockFinset S i j` satisfies
`∑ j < #S / i, (#(B_j + B_j) - i) ≤ #E_i(S)`. -/
theorem sum_card_add_sub_le_card_localSumUpTo (S : Finset ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (#S / i),
      (#(localBlockFinset S i j + localBlockFinset S i j) - i) ≤ #(localSumUpTo i S) := by
  classical
  let off : ℕ → Finset ℝ := fun j ↦
    (localBlockFinset S i j + localBlockFinset S i j) \
      (localBlockFinset S i j).image (fun x ↦ 2 * x)
  have hsub_sum : ∀ j ∈ Finset.range (#S / i), off j ⊆ localSumUpTo i S := by
    intro j hj z hz
    rw [mem_range] at hj
    have hjb : (j + 1) * i ≤ #S := by
      have : j + 1 ≤ #S / i := hj
      calc (j + 1) * i ≤ (#S / i) * i := Nat.mul_le_mul_right i this
        _ ≤ #S := Nat.div_mul_le_self #S i
    rw [mem_sdiff] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz.1
    have hne : a ≠ b := fun hab ↦ hz.2 (mem_image.mpr ⟨b, hb, by rw [hab]; ring⟩)
    rw [localBlockFinset_of_le hjb, mem_image] at ha hb
    obtain ⟨ra, _, rfl⟩ := ha
    obtain ⟨rb, _, rfl⟩ := hb
    rcases lt_trichotomy ra rb with hlt | rfl | hgt
    · refine mem_localSumUpTo_iff.mpr
        ⟨⟨j * i + rb.1, by nlinarith [rb.2]⟩, ⟨j * i + ra.1, by nlinarith [ra.2]⟩,
          Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, add_comm _ _⟩
    · exact absurd rfl hne
    · refine mem_localSumUpTo_iff.mpr
        ⟨⟨j * i + ra.1, by nlinarith [ra.2]⟩, ⟨j * i + rb.1, by nlinarith [rb.2]⟩,
          Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (#S / i)) : Set ℕ) off := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [mem_coe, mem_range] at hj₁ hj₂
    have hjb₁ : (j₁ + 1) * i ≤ #S := (Nat.mul_le_mul_right i hj₁).trans (Nat.div_mul_le_self _ _)
    have hjb₂ : (j₂ + 1) * i ≤ #S := (Nat.mul_le_mul_right i hj₂).trans (Nat.div_mul_le_self _ _)
    have hlt_ord : ∀ u v, u < v → (u + 1) * i ≤ #S → (v + 1) * i ≤ #S →
        Disjoint (off u) (off v) := by
      intro u v huv hub hvb
      rw [disjoint_left]
      intro z hzu hzv
      have hzu1 := (mem_sdiff.mp hzu).1
      have hzv1 := (mem_sdiff.mp hzv).1
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_add.mp hzu1
      obtain ⟨a₂, ha₂, b₂, hb₂, hsum⟩ := mem_add.mp hzv1
      rw [localBlockFinset_of_le hub, mem_image] at ha₁ hb₁
      rw [localBlockFinset_of_le hvb, mem_image] at ha₂ hb₂
      obtain ⟨ra₁, _, rfl⟩ := ha₁; obtain ⟨rb₁, _, rfl⟩ := hb₁
      obtain ⟨ra₂, _, rfl⟩ := ha₂; obtain ⟨rb₂, _, rfl⟩ := hb₂
      have h1 : S.orderEmbOfFin rfl ⟨u * i + ra₁.1, by nlinarith [ra₁.2]⟩ <
          S.orderEmbOfFin rfl ⟨v * i + ra₂.1, by nlinarith [ra₂.2]⟩ :=
        (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by
          have : u * i + ra₁.1 < (u + 1) * i := by nlinarith [ra₁.2]
          have : (u + 1) * i ≤ v * i := Nat.mul_le_mul_right i (by omega)
          omega))
      have h2 : S.orderEmbOfFin rfl ⟨u * i + rb₁.1, by nlinarith [rb₁.2]⟩ <
          S.orderEmbOfFin rfl ⟨v * i + rb₂.1, by nlinarith [rb₂.2]⟩ :=
        (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by
          have : u * i + rb₁.1 < (u + 1) * i := by nlinarith [rb₁.2]
          have : (u + 1) * i ≤ v * i := Nat.mul_le_mul_right i (by omega)
          omega))
      linarith
    rcases lt_trichotomy j₁ j₂ with h | rfl | h
    · exact hlt_ord j₁ j₂ h hjb₁ hjb₂
    · exact absurd rfl hne
    · exact (hlt_ord j₂ j₁ h hjb₂ hjb₁).symm
  calc ∑ j ∈ Finset.range (#S / i), (#(localBlockFinset S i j + localBlockFinset S i j) - i)
      ≤ ∑ j ∈ Finset.range (#S / i), #(off j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mem_range] at hj
        have hjb : (j + 1) * i ≤ #S := (Nat.mul_le_mul_right i hj).trans (Nat.div_mul_le_self _ _)
        have hdiag : #((localBlockFinset S i j).image fun x ↦ 2 * x) ≤ i :=
          card_image_le.trans (card_localBlockFinset hjb).le
        have hsdiff : #(localBlockFinset S i j + localBlockFinset S i j) ≤
            #(off j) + #((localBlockFinset S i j).image fun x ↦ 2 * x) := by
          simpa [off] using card_le_card_sdiff_add_card
        omega
    _ = #((Finset.range (#S / i)).biUnion off) := (card_biUnion hdisj).symm
    _ ≤ #(localSumUpTo i S) := card_le_card (biUnion_subset.mpr hsub_sum)

/-- **Section 3.1 unconditional bound for `E_i(S)`**: there exists an absolute constant `C > 0`
such that every additively convex finite set `S ⊆ ℝ` with `2 ≤ #S` and every `1 ≤ i ≤ #S`
satisfy `C * #S * i ^ (1 / 2) ≤ #E_i(S)` (derived from the disjoint-block reduction and the
Elekes–Nathanson–Ruzsa sumset theorem `Finset.IsAddConvex.mul_rpow_three_halves_le_card_add`). -/
theorem IsAddConvex.exists_const_mul_rpow_half_le_card_localSumUpTo :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℝ), S.IsAddConvex → 2 ≤ #S →
      ∀ i : ℕ, 1 ≤ i → i ≤ #S →
        C * (#S : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) ≤ (#(localSumUpTo i S) : ℝ) := by
  refine ⟨1 / 16384, by norm_num, fun S hS hn i hi1 hin ↦ ?_⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
  have hn_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast (by omega : 0 < #S)
  by_cases hi512 : i < 512 ^ 2
  · have hstep1 : #S - 1 ≤ #(localSumUpTo 1 S) := by
      let f : Fin (#S - 1) → ℝ := fun k ↦
        S.orderEmbOfFin rfl ⟨k.1 + 1, by omega⟩ + S.orderEmbOfFin rfl ⟨k.1, by omega⟩
      have hf : StrictMono f := fun a b hab ↦ add_lt_add
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
        ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab))
      have hsub : Finset.univ.image f ⊆ localSumUpTo 1 S := by
        intro z hz
        obtain ⟨k, _, rfl⟩ := mem_image.mp hz
        exact mem_localSumUpTo_iff.mpr ⟨⟨k.1 + 1, by omega⟩, ⟨k.1, by omega⟩,
          Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
      calc #S - 1 = #(Finset.univ : Finset (Fin (#S - 1))) := by simp
        _ = #(Finset.univ.image f) := (card_image_of_injective _ hf.injective).symm
        _ ≤ #(localSumUpTo 1 S) := card_le_card hsub
    have hE_le : #(localSumUpTo 1 S) ≤ #(localSumUpTo i S) :=
      card_le_card (localSumUpTo_mono_left hi1 S)
    have hE_real : (#S : ℝ) / 2 ≤ (#(localSumUpTo i S) : ℝ) := by
      have h2n : #S ≤ 2 * #(localSumUpTo i S) := by omega
      have h2r : (#S : ℝ) ≤ 2 * (#(localSumUpTo i S) : ℝ) := by exact_mod_cast h2n
      linarith
    have hi_sqrt : (i : ℝ) ^ (1 / 2 : ℝ) ≤ 512 := by
      have hi_le : (i : ℝ) ≤ (512 : ℝ) ^ 2 := by exact_mod_cast hi512.le
      calc (i : ℝ) ^ (1 / 2 : ℝ) ≤ ((512 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hi_pos.le hi_le (by norm_num)
        _ = 512 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith
  · push Not at hi512
    have hred := sum_card_add_sub_le_card_localSumUpTo S i
    have hi_ge : (512 : ℝ) ≤ (i : ℝ) ^ (1 / 2 : ℝ) := by
      have hi_le : (512 : ℝ) ^ 2 ≤ (i : ℝ) := by exact_mod_cast hi512
      calc (512 : ℝ) = ((512 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (i : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hi_le (by norm_num)
    have ht1 : 1 ≤ #S / i := Nat.div_pos hin hi1
    have hblock_term : ∀ j ∈ Finset.range (#S / i),
        (1 / 512 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ) ≤
          (#(localBlockFinset S i j + localBlockFinset S i j) - i : ℕ) := by
      intro j hj
      rw [mem_range] at hj
      have hjb : (j + 1) * i ≤ #S := (Nat.mul_le_mul_right i hj).trans (Nat.div_mul_le_self _ _)
      have hconv := isAddConvex_localBlockFinset hS hjb
      have hen := hconv.mul_rpow_three_halves_le_card_add
      rw [card_localBlockFinset hjb] at hen
      have hi32 : (i : ℝ) ^ (3 / 2 : ℝ) = (i : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hi_pos, Real.rpow_one]
      have hii : (i : ℝ) ≤ (1 / 512 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hi32]; nlinarith
      have hsum_ge : i ≤ #(localBlockFinset S i j + localBlockFinset S i j) := by
        by_contra hlt; push Not at hlt
        have hlt_r : (#(localBlockFinset S i j + localBlockFinset S i j) : ℝ) < (i : ℝ) := by
          exact_mod_cast hlt
        linarith
      rw [Nat.cast_sub hsum_ge]
      linarith
    have hsum_cast : (∑ j ∈ Finset.range (#S / i),
          ((#(localBlockFinset S i j + localBlockFinset S i j) - i : ℕ) : ℝ)) ≤
        (#(localSumUpTo i S) : ℝ) := by
      exact_mod_cast hred
    have hsum_ge := Finset.sum_le_sum hblock_term
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsum_ge
    have ht_real : (#S : ℝ) / (2 * (i : ℝ)) ≤ ((#S / i : ℕ) : ℝ) := by
      have hdiv_mod : #S < (#S / i + 1) * i := by
        have := Nat.lt_div_mul_add (a := #S) hi1
        linarith
      have h1 : #S ≤ 2 * (#S / i) * i := by
        calc #S ≤ (#S / i + 1) * i := hdiv_mod.le
          _ ≤ (2 * (#S / i)) * i := Nat.mul_le_mul_right i (by omega)
          _ = 2 * (#S / i) * i := by ring
      have h1r : (#S : ℝ) ≤ 2 * ((#S / i : ℕ) : ℝ) * (i : ℝ) := by exact_mod_cast h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hi32_pos : 0 ≤ (i : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hi_pos.le _
    have hchain : (1 / 1024 : ℝ) * (#S : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) ≤
        ((#S / i : ℕ) : ℝ) * ((1 / 512 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ)) := by
      have h1 : (#S : ℝ) / (2 * (i : ℝ)) * ((1 / 512 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ)) ≤
          ((#S / i : ℕ) : ℝ) * ((1 / 512 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right ht_real (by positivity)
      have hi32 : (i : ℝ) ^ (3 / 2 : ℝ) = (i : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hi_pos, Real.rpow_one]
      have heq : (#S : ℝ) / (2 * (i : ℝ)) * ((1 / 512 : ℝ) * (i : ℝ) ^ (3 / 2 : ℝ)) =
          (1 / 1024 : ℝ) * (#S : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hi32]; field_simp [hi_pos.ne']; norm_num
      linarith
    have hE_ge : (1 / 1024 : ℝ) * (#S : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) ≤ (#(localSumUpTo i S) : ℝ) :=
      hchain.trans (hsum_ge.trans hsum_cast)
    have hnn : 0 ≤ (#S : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith

end Section31LocalSums

/-! ### Section 3.2: Sequence `s_n = s_{n-2} + s_{n-3} - s_{n-6}` and `D_{\{2,3,4\}}(S)` -/

section Section32Construction

/-- Characteristic root `α ∈ (1, 2)` of `x ^ 5 + x ^ 4 - x ^ 2 - x - 1 = 0`, satisfying
`α ^ 6 - α ^ 4 - α ^ 3 + 1 = 0` so that the geometric progression `s_k = α ^ k` obeys
`s_n = s_{n - 2} + s_{n - 3} - s_{n - 6}`. -/
noncomputable def sec32Alpha : ℝ :=
  Classical.choose
    (intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      (by fun_prop : Continuous (fun x : ℝ ↦ x ^ 5 + x ^ 4 - x ^ 2 - x - 1)).continuousOn
      (show (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 5 + 1 ^ 4 - 1 ^ 2 - 1 - 1)
        ((2 : ℝ) ^ 5 + 2 ^ 4 - 2 ^ 2 - 2 - 1) by norm_num))

/-- Bounds `1 < sec32Alpha < 2` and the characteristic polynomial identity
`sec32Alpha ^ 5 + sec32Alpha ^ 4 - sec32Alpha ^ 2 - sec32Alpha - 1 = 0`. -/
theorem sec32Alpha_spec :
    1 < sec32Alpha ∧ sec32Alpha < 2 ∧
      sec32Alpha ^ 5 + sec32Alpha ^ 4 - sec32Alpha ^ 2 - sec32Alpha - 1 = 0 := by
  have hmem := Classical.choose_spec
    (intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      (by fun_prop : Continuous (fun x : ℝ ↦ x ^ 5 + x ^ 4 - x ^ 2 - x - 1)).continuousOn
      (show (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 5 + 1 ^ 4 - 1 ^ 2 - 1 - 1)
        ((2 : ℝ) ^ 5 + 2 ^ 4 - 2 ^ 2 - 2 - 1) by norm_num))
  change sec32Alpha ∈ Set.Icc (1 : ℝ) 2 ∧
    sec32Alpha ^ 5 + sec32Alpha ^ 4 - sec32Alpha ^ 2 - sec32Alpha - 1 = 0 at hmem
  have hne1 : sec32Alpha ≠ 1 := fun h ↦ by
    have hp := hmem.2
    rw [h] at hp; norm_num at hp
  have hne2 : sec32Alpha ≠ 2 := fun h ↦ by
    have hp := hmem.2
    rw [h] at hp; norm_num at hp
  exact ⟨lt_of_le_of_ne hmem.1.1 hne1.symm, lt_of_le_of_ne hmem.1.2 hne2, hmem.2⟩

private lemma sec32Alpha_pow_six_eq :
    sec32Alpha ^ 6 = sec32Alpha ^ 4 + sec32Alpha ^ 3 - 1 := by
  have h := sec32Alpha_spec.2.2
  have hmul : (sec32Alpha - 1) * (sec32Alpha ^ 5 + sec32Alpha ^ 4 - sec32Alpha ^ 2 -
      sec32Alpha - 1) = sec32Alpha ^ 6 - sec32Alpha ^ 4 - sec32Alpha ^ 3 + 1 := by ring
  rw [h, mul_zero] at hmul
  linarith

private lemma sec32Alpha_pow_strictMono : StrictMono (fun k : ℕ ↦ sec32Alpha ^ k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := sec32Alpha_spec.1
    calc sec32Alpha ^ k = sec32Alpha ^ k * 1 := (mul_one _).symm
      _ < sec32Alpha ^ k * sec32Alpha := mul_lt_mul_of_pos_left h1 (pow_pos (by linarith) k)
      _ = sec32Alpha ^ (k + 1) := (pow_succ _ _).symm

/-- `Finset.sec32Finset n` is the `n`-element geometric progression `{α^0, α^1, ..., α^{n-1}}`,
which strictly satisfies `s_{k+6} = s_{k+4} + s_{k+3} - s_k`. -/
noncomputable def sec32Finset (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun k : ℕ ↦ sec32Alpha ^ k)

/-- Definitional equality unfolding `Finset.sec32Finset`. -/
theorem sec32Finset_def (n : ℕ) :
    sec32Finset n = (Finset.range n).image (fun k : ℕ ↦ sec32Alpha ^ k) := rfl

/-- `Finset.sec32Finset n` has cardinality `n`. -/
@[simp]
theorem card_sec32Finset (n : ℕ) : #(sec32Finset n) = n := by
  rw [sec32Finset, card_image_of_injective _ sec32Alpha_pow_strictMono.injective, card_range]

/-- The defining recurrence `s_{k + 6} = s_{k + 4} + s_{k + 3} - s_k` of Section 3.2. -/
theorem sec32Seq_step (k : ℕ) :
    sec32Alpha ^ (k + 6) = sec32Alpha ^ (k + 4) + sec32Alpha ^ (k + 3) - sec32Alpha ^ k := by
  calc sec32Alpha ^ (k + 6) = sec32Alpha ^ k * sec32Alpha ^ 6 := by rw [pow_add]
    _ = sec32Alpha ^ k * (sec32Alpha ^ 4 + sec32Alpha ^ 3 - 1) := by rw [sec32Alpha_pow_six_eq]
    _ = sec32Alpha ^ k * sec32Alpha ^ 4 + sec32Alpha ^ k * sec32Alpha ^ 3 -
          sec32Alpha ^ k := by ring
    _ = sec32Alpha ^ (k + 4) + sec32Alpha ^ (k + 3) - sec32Alpha ^ k := by rw [pow_add, pow_add]

/-- `Finset.sec32Finset n` is additively convex for every `n : ℕ`. -/
theorem isAddConvex_sec32Finset (n : ℕ) : (sec32Finset n).IsAddConvex := by
  rw [sec32Finset, isAddConvex_image_range_iff fun i j hij _ ↦ sec32Alpha_pow_strictMono hij]
  intro i _
  have hα := sec32Alpha_spec.1
  have hpos : 0 < sec32Alpha ^ i * (sec32Alpha - 1) ^ 2 :=
    mul_pos (pow_pos (by linarith) i) (sq_pos_of_ne_zero (by linarith))
  have h1 : sec32Alpha ^ (i + 1) = sec32Alpha ^ i * sec32Alpha := pow_succ sec32Alpha i
  have h2 : sec32Alpha ^ (i + 2) = sec32Alpha ^ i * sec32Alpha ^ 2 := by
    rw [pow_add]
  dsimp only
  rw [h1, h2]
  linarith

private lemma sec32_lag3_eq (k : ℕ) :
    sec32Alpha ^ (k + 3) - sec32Alpha ^ k = sec32Alpha ^ (k + 4) * (sec32Alpha ^ 2 - 1) := by
  have h6 : sec32Alpha ^ 6 - sec32Alpha ^ 4 - sec32Alpha ^ 3 + 1 = 0 := by
    linarith [sec32Alpha_pow_six_eq]
  have hid : sec32Alpha ^ 3 - 1 - sec32Alpha ^ 4 * (sec32Alpha ^ 2 - 1) =
      -(sec32Alpha ^ 6 - sec32Alpha ^ 4 - sec32Alpha ^ 3 + 1) := by ring
  have h0 : sec32Alpha ^ 3 - 1 = sec32Alpha ^ 4 * (sec32Alpha ^ 2 - 1) := by linarith
  calc sec32Alpha ^ (k + 3) - sec32Alpha ^ k
      = sec32Alpha ^ k * (sec32Alpha ^ 3 - 1) := by rw [pow_add]; ring
    _ = sec32Alpha ^ k * (sec32Alpha ^ 4 * (sec32Alpha ^ 2 - 1)) := by rw [h0]
    _ = sec32Alpha ^ (k + 4) * (sec32Alpha ^ 2 - 1) := by rw [pow_add]; ring

private lemma sec32_lag4_eq (k : ℕ) :
    sec32Alpha ^ (k + 4) - sec32Alpha ^ k = sec32Alpha ^ (k + 7) * (sec32Alpha ^ 2 - 1) := by
  have h6 : sec32Alpha ^ 6 - sec32Alpha ^ 4 - sec32Alpha ^ 3 + 1 = 0 := by
    linarith [sec32Alpha_pow_six_eq]
  have hid : sec32Alpha ^ 4 - 1 - sec32Alpha ^ 3 * (sec32Alpha ^ 3 - 1) =
      -(sec32Alpha ^ 6 - sec32Alpha ^ 4 - sec32Alpha ^ 3 + 1) := by ring
  have h3 := sec32_lag3_eq 0
  simp only [zero_add, pow_zero] at h3
  have h0 : sec32Alpha ^ 4 - 1 = sec32Alpha ^ 7 * (sec32Alpha ^ 2 - 1) := by
    have hmul : sec32Alpha ^ 4 - 1 = sec32Alpha ^ 3 * (sec32Alpha ^ 3 - 1) := by linarith
    rw [hmul, h3]
    ring
  calc sec32Alpha ^ (k + 4) - sec32Alpha ^ k
      = sec32Alpha ^ k * (sec32Alpha ^ 4 - 1) := by rw [pow_add]; ring
    _ = sec32Alpha ^ k * (sec32Alpha ^ 7 * (sec32Alpha ^ 2 - 1)) := by rw [h0]
    _ = sec32Alpha ^ (k + 7) * (sec32Alpha ^ 2 - 1) := by rw [pow_add]; ring

/-- **Section 3.2 upper bound on `D_{\{2,3,4\}}(S)`**: for every `n : ℕ`, the convex set
`sec32Finset n` of cardinality `n` satisfies `|D_{\{2,3,4\}}(sec32Finset n)| ≤ n + 3`.
Hence `D_{\{2,3,4\}}(n) ≤ n + 3 = n + O(1)`. -/
theorem card_localDiffSet_234_sec32Finset_le (n : ℕ) :
    #(localDiffSet ({2, 3, 4} : Finset ℕ) (sec32Finset n)) ≤ n + 3 := by
  classical
  let targets : Finset ℝ := (Finset.range (n + 3)).image fun m : ℕ ↦
    sec32Alpha ^ m * (sec32Alpha ^ 2 - 1)
  have hsub : localDiffSet ({2, 3, 4} : Finset ℕ) (sec32Finset n) ⊆ targets := by
    intro z hz
    rw [sec32Finset, mem_localDiffSet_image_range_iff
      (fun i j hij _ ↦ sec32Alpha_pow_strictMono hij)] at hz
    obtain ⟨x, y, _, hxn, hxymem, rfl⟩ := hz
    simp only [mem_insert, mem_singleton] at hxymem
    rcases hxymem with h2 | h3 | h4
    · obtain rfl : x = y + 2 := by omega
      refine mem_image.mpr ⟨y, mem_range.mpr (by omega), ?_⟩
      change sec32Alpha ^ y * (sec32Alpha ^ 2 - 1) = sec32Alpha ^ (y + 2) - sec32Alpha ^ y
      rw [pow_add]; ring
    · obtain rfl : x = y + 3 := by omega
      refine mem_image.mpr ⟨y + 4, mem_range.mpr (by omega), ?_⟩
      exact (sec32_lag3_eq y).symm
    · obtain rfl : x = y + 4 := by omega
      refine mem_image.mpr ⟨y + 7, mem_range.mpr (by omega), ?_⟩
      exact (sec32_lag4_eq y).symm
  calc #(localDiffSet ({2, 3, 4} : Finset ℕ) (sec32Finset n))
      ≤ #targets := card_le_card hsub
    _ ≤ #(Finset.range (n + 3)) := card_image_le
    _ = n + 3 := card_range (n + 3)

/-- Extremal Section 3.2 bound `D_{\{2,3,4\}}(n) ≤ n + 3` for all `n : ℕ`. -/
theorem minLocalDiffSet_234_le (n : ℕ) :
    minLocalDiffSet ({2, 3, 4} : Finset ℕ) n ≤ n + 3 :=
  (minLocalDiffSet_le_of_mem ⟨card_sec32Finset n, isAddConvex_sec32Finset n⟩).trans
    (card_localDiffSet_234_sec32Finset_le n)

end Section32Construction

end Papers.arxiv_2304_00888

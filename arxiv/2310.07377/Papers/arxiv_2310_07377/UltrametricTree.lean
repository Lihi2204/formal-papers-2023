module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Silversmith, "Cross‐ratio degrees and
   triangulations", arXiv:2310.07377 (v2), https://arxiv.org/abs/2310.07377v2, DOI:
   https://doi.org/10.1112/blms.13148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Sign

/-!
# Ultrametric Residue Maps, Buneman Split Trees, and Two-Component Specialization Collapse

Non-archimedean specialization infrastructure over `HahnSeries ℚ ℂ`
($\mathbb{C}\llbracket\mathbb{Q}\rrbracket$) supporting the boundary degeneration proof of the
recursive cross-ratio degree identity:

* Residue reduction `hahnRes` and $\mathrm{GL}_2(\mathbb{C})$-equivariance (`hahnRes_gl_C_smul`).
* Cross-ratio specialization (`hahnRes_crossRatio_of_pairwise_ne`), anharmonic orbits
  (`anharmonicRel`, `crossRatio_perm_anharmonicRel`), ultrametric separation
  (`ultrametric_separation`), and the $4$-tuple residue dichotomy (`four_tuple_residue_cases`).
* Finite partitions (`IsPartition`, `fiberPartition`), residue partition trees (`pointPartition`,
  `partitionTree`), the Buneman split property (`buneman_split`), and the tree bound
  $\sum_{\pi \in P} (|\pi| - 2) \le |I| - 2$ (`buneman_sum_card_sub_two_le`).
* Separated $4$-subsets (`separatedBy`, `separatedSubset`, `disjoint_separatedSubset_of_ne`) and
  two-component specialization collapse (`ultrametric_specialization_dichotomy`).

## Main declarations

* `Papers.arxiv_2310_07377.hahnRes`, `hahnRes_gl_C_smul`, `hahnRes_pgl_C_smul`
* `Papers.arxiv_2310_07377.hahnRes_crossRatio_of_pairwise_ne`, `anharmonicRel`,
  `crossRatio_perm_anharmonicRel`, `ultrametric_separation`, `four_tuple_residue_cases`
* `Papers.arxiv_2310_07377.IsPartition`, `fiberPartition`, `pointPartition`, `partitionTree`,
  `buneman_split`, `buneman_sum_card_sub_two_le`, `separatedBy`, `separatedSubset`,
  `disjoint_separatedSubset_of_ne`, `ultrametric_specialization_dichotomy`

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`, Section 2, Lemma 2.2: boundary degeneration infrastructure over
  $\mathbb{C}\llbracket\mathbb{Q}\rrbracket$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377
open Matrix
open scoped MatrixGroups OnePoint

/-- Classical decidable equality on `HahnSeries ℚ ℂ` for Möbius and cross-ratio operations. -/
noncomputable local instance instDecidableEqHahnSeriesUT : DecidableEq (HahnSeries ℚ ℂ) :=
  Classical.decEq _
/-- Classical decidable equality on `OnePoint ℂ` for residue fiber partitions. -/
noncomputable local instance instDecidableEqOnePointComplexUT : DecidableEq (OnePoint ℂ) :=
  Classical.decEq _

universe u
/-! ### 1. Non-archimedean order helpers and residue map `hahnRes` -/
section HahnResidue

private lemma hahn_orderTop_add_of_lt {x y : HahnSeries ℚ ℂ} (h : x.orderTop < y.orderTop) :
    (x + y).orderTop = x.orderTop := by
  refine le_antisymm ?_ ((le_min le_rfl h.le).trans HahnSeries.min_orderTop_le_orderTop_add)
  have hle := HahnSeries.min_orderTop_le_orderTop_add (x := x + y) (y := -y)
  rw [add_neg_cancel_right, HahnSeries.orderTop_neg] at hle
  exact (min_le_iff.mp hle).resolve_right (not_le_of_gt h)
private lemma hahn_orderTop_sub_of_lt {x y : HahnSeries ℚ ℂ} (h : x.orderTop < y.orderTop) :
    (x - y).orderTop = x.orderTop := by
  rw [sub_eq_add_neg]; exact hahn_orderTop_add_of_lt (by simpa [HahnSeries.orderTop_neg] using h)
private lemma hahn_orderTop_sub_of_gt {x y : HahnSeries ℚ ℂ} (h : y.orderTop < x.orderTop) :
    (x - y).orderTop = y.orderTop := by
  rw [← HahnSeries.orderTop_neg (x := x - y), neg_sub]; exact hahn_orderTop_sub_of_lt h
private lemma hahn_nonneg_add {x y : HahnSeries ℚ ℂ} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    0 ≤ (x + y).orderTop := (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add
private lemma hahn_nonneg_sub {x y : HahnSeries ℚ ℂ} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    0 ≤ (x - y).orderTop := by
  rw [sub_eq_add_neg]; exact hahn_nonneg_add hx (by simpa [HahnSeries.orderTop_neg] using hy)
private lemma hahn_nonneg_mul {x y : HahnSeries ℚ ℂ} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    0 ≤ (x * y).orderTop := by rw [HahnSeries.orderTop_mul]; exact add_nonneg hx hy
private lemma hahn_ne_zero_of_lt_zero {x : HahnSeries ℚ ℂ} (hx : x.orderTop < 0) : x ≠ 0 := by
  rintro rfl; simp at hx
private lemma hahn_order_inv {x : HahnSeries ℚ ℂ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have hmul : x.orderTop + x⁻¹.orderTop = 0 := by
    rw [← HahnSeries.orderTop_mul, mul_inv_cancel₀ hx, HahnSeries.orderTop_one]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hx),
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hmul
  exact eq_neg_of_add_eq_zero_right hmul
private lemma hahn_orderTop_inv_pos_of_neg {x : HahnSeries ℚ ℂ} (hx : x.orderTop < 0) :
    0 < x⁻¹.orderTop := by
  have hx0 := hahn_ne_zero_of_lt_zero hx
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hx0), hahn_order_inv hx0,
    ← WithTop.coe_zero, WithTop.coe_lt_coe]; exact neg_pos.mpr hx
private lemma hahn_orderTop_inv_neg_of_pos {x : HahnSeries ℚ ℂ}
    (hx0 : x ≠ 0) (hx : 0 < x.orderTop) : x⁻¹.orderTop < 0 := by
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hx0), hahn_order_inv hx0,
    ← WithTop.coe_zero, WithTop.coe_lt_coe]; exact neg_lt_zero.mpr hx
private lemma hahn_orderTop_inv_eq_zero {x : HahnSeries ℚ ℂ} (hx : x.orderTop = 0) :
    x⁻¹.orderTop = 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hmul : x.orderTop + x⁻¹.orderTop = 0 := by
    rw [← HahnSeries.orderTop_mul, mul_inv_cancel₀ hx0, HahnSeries.orderTop_one]
  simpa [hx] using hmul
private lemma hahn_coeff_zero_inv {x : HahnSeries ℚ ℂ} (hx : x.orderTop = 0) :
    x⁻¹.coeff 0 = (x.coeff 0)⁻¹ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : (x * x⁻¹).coeff 0 = 1 := by rw [mul_inv_cancel₀ hx0]; simp
  rw [HahnSeries.coeff_zero_mul_of_nonneg hx.ge (hahn_orderTop_inv_eq_zero hx).ge] at h1
  exact eq_inv_of_mul_eq_one_right h1
private lemma hahn_div_nonneg {x y : HahnSeries ℚ ℂ}
    (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) (hy0 : y.coeff 0 ≠ 0) :
    0 ≤ (x / y).orderTop ∧ (x / y).coeff 0 = x.coeff 0 / y.coeff 0 := by
  have hy_ord := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg hy).mpr hy0
  have hinv := hahn_orderTop_inv_eq_zero hy_ord
  exact ⟨by rw [div_eq_mul_inv, HahnSeries.orderTop_mul, hinv, add_zero]; exact hx, by
    rw [div_eq_mul_inv, HahnSeries.coeff_zero_mul_of_nonneg hx hinv.ge,
      hahn_coeff_zero_inv hy_ord, div_eq_mul_inv]⟩
private lemma hahn_div_lt_zero {x y : HahnSeries ℚ ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.order < y.order) : (x / y).orderTop < 0 := by
  rw [div_eq_mul_inv, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hx,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hy), hahn_order_inv hy,
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; linarith
private lemma hahn_div_lt_zero_of_neg_nonneg {x y : HahnSeries ℚ ℂ}
    (hx : x.orderTop < 0) (hy0 : y ≠ 0) (hy : 0 ≤ y.orderTop) : (x / y).orderTop < 0 := by
  have hx0 := hahn_ne_zero_of_lt_zero hx
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0, ← WithTop.coe_zero, WithTop.coe_le_coe] at hy
  exact hahn_div_lt_zero hx0 hy0 (lt_of_lt_of_le hx hy)
private lemma hahn_crossRatio_orderTop_neg {a b c d : HahnSeries ℚ ℂ}
    (ha : 0 < a.orderTop) (hb : 0 ≤ b.orderTop) (hc : c.orderTop < 0) (hd : d.orderTop < 0)
    (hdc : d ≠ c) (hba : b ≠ a) :
    ((d - a) * (b - c) / ((d - c) * (b - a))).orderTop < 0 := by
  have hd0 := hahn_ne_zero_of_lt_zero hd; have hc0 := hahn_ne_zero_of_lt_zero hc
  have hda_eq := hahn_orderTop_sub_of_lt (hd.trans ha)
  have hbc_eq := hahn_orderTop_sub_of_gt (hc.trans_le hb)
  have hda_ne := hahn_ne_zero_of_lt_zero (hda_eq.symm ▸ hd)
  have hbc_ne := hahn_ne_zero_of_lt_zero (hbc_eq.symm ▸ hc)
  have hdc_ne : d - c ≠ 0 := sub_ne_zero.mpr hdc; have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hba_ge : 0 ≤ (b - a).order := by
    have h0 := hahn_nonneg_sub hb ha.le
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hba_ne, ← WithTop.coe_zero,
      WithTop.coe_le_coe] at h0
  have hmin : min d.order c.order ≤ (d - c).order := by
    have hle := HahnSeries.min_orderTop_le_orderTop_add (x := d) (y := -c)
    rwa [← sub_eq_add_neg, HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero hd0,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hc0,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hdc_ne,
      ← WithTop.coe_min, WithTop.coe_le_coe] at hle
  have hda_ord : (d - a).order = d.order := WithTop.coe_injective <| by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hda_ne,
      HahnSeries.order_eq_orderTop_of_ne_zero hd0, hda_eq]
  have hbc_ord : (b - c).order = c.order := WithTop.coe_injective <| by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hbc_ne,
      HahnSeries.order_eq_orderTop_of_ne_zero hc0, hbc_eq]
  refine hahn_div_lt_zero (mul_ne_zero hda_ne hbc_ne) (mul_ne_zero hdc_ne hba_ne) ?_
  rw [HahnSeries.order_mul hda_ne hbc_ne, HahnSeries.order_mul hdc_ne hba_ne, hda_ord, hbc_ord]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hd
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hc
  rcases le_total d.order c.order with hle | hle
  · rw [min_eq_left hle] at hmin; linarith
  · rw [min_eq_right hle] at hmin; linarith
private lemma hahn_nonneg_lin (r s : ℂ) {x : HahnSeries ℚ ℂ} (hx : 0 ≤ x.orderTop) :
    0 ≤ (HahnSeries.C r * x + HahnSeries.C s).orderTop ∧
      (HahnSeries.C r * x + HahnSeries.C s).coeff 0 = r * x.coeff 0 + s :=
  ⟨hahn_nonneg_add (hahn_nonneg_mul (HahnSeries.C_mem_nonnegSubring r) hx)
    (HahnSeries.C_mem_nonnegSubring s), by simp⟩

/-- The ultrametric residue reduction map `OnePoint (HahnSeries ℚ ℂ) → OnePoint ℂ`, sending `∞` and
series of strictly negative order to `∞`, and series of non-negative order to their constant
coefficient. -/
noncomputable def hahnRes : OnePoint (HahnSeries ℚ ℂ) → OnePoint ℂ
  | ∞ => ∞
  | (x : HahnSeries ℚ ℂ) =>
      @ite _ (0 ≤ x.orderTop) (Classical.propDecidable _) (x.coeff 0 : OnePoint ℂ) ∞

/-- Definitional unfolding of `hahnRes` on finite points. -/
theorem hahnRes_coe (x : HahnSeries ℚ ℂ) : hahnRes (x : OnePoint (HahnSeries ℚ ℂ)) =
    @ite _ (0 ≤ x.orderTop) (Classical.propDecidable _) (x.coeff 0 : OnePoint ℂ) ∞ := rfl

/-- The residue of `∞` is `∞`. -/
@[simp, grind =]
theorem hahnRes_infty : hahnRes (∞ : OnePoint (HahnSeries ℚ ℂ)) = ∞ := rfl

/-- For a Hahn series of non-negative order, `hahnRes` returns its constant term. -/
theorem hahnRes_coe_of_nonneg {x : HahnSeries ℚ ℂ} (hx : 0 ≤ x.orderTop) :
    hahnRes (x : OnePoint (HahnSeries ℚ ℂ)) = (x.coeff 0 : OnePoint ℂ) := by
  rw [hahnRes_coe, ite_eq_left hx]

/-- For a Hahn series of strictly negative order, `hahnRes` returns `∞`. -/
theorem hahnRes_coe_of_neg {x : HahnSeries ℚ ℂ} (hx : x.orderTop < 0) :
    hahnRes (x : OnePoint (HahnSeries ℚ ℂ)) = ∞ := by
  rw [hahnRes_coe, ite_eq_right (not_le_of_gt hx)]

/-- The residue of `0` is `0`. -/
@[simp, grind =]
theorem hahnRes_zero : hahnRes ((0 : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) = (0 : ℂ) := by
  rw [hahnRes_coe_of_nonneg (by simp)]; simp

/-- The residue of `1` is `1`. -/
@[simp, grind =]
theorem hahnRes_one : hahnRes ((1 : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) = (1 : ℂ) := by
  rw [hahnRes_coe_of_nonneg (by simp)]; simp

/-- The residue of a constant Hahn series `HahnSeries.single 0 z` is `z`. -/
@[simp]
theorem hahnRes_single_zero (z : ℂ) :
    hahnRes ((HahnSeries.single 0 z : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) =
      (z : OnePoint ℂ) := by
  rw [hahnRes_coe_of_nonneg (HahnSeries.single_mem_nonnegSubring le_rfl z)]
  simp

/-- The residue of a constant Hahn series `HahnSeries.C z` is `z`. -/
@[grind =]
theorem hahnRes_C (z : ℂ) :
    hahnRes ((HahnSeries.C z : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) = (z : OnePoint ℂ) := by
  rw [HahnSeries.C_apply, hahnRes_single_zero]

/-- The residue of a monomial `HahnSeries.single q z` with `0 < q` is `0`. -/
@[simp]
theorem hahnRes_single_pos {q : ℚ} (hq : 0 < q) (z : ℂ) :
    hahnRes ((HahnSeries.single q z : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)) = (0 : ℂ) := by
  rw [hahnRes_coe_of_nonneg (HahnSeries.single_mem_nonnegSubring hq.le z),
    HahnSeries.coeff_single_of_ne hq.ne]

/-- Characterization of finite values of `hahnRes`. -/
theorem hahnRes_eq_coe_iff {x : HahnSeries ℚ ℂ} {z : ℂ} :
    hahnRes (x : OnePoint (HahnSeries ℚ ℂ)) = (z : OnePoint ℂ) ↔
      0 ≤ x.orderTop ∧ x.coeff 0 = z := by rw [hahnRes_coe]; split_ifs with hx <;> simp [hx]

/-- `hahnRes x = 0` holds if and only if `0 < x.orderTop`. -/
theorem hahnRes_eq_zero_iff {x : HahnSeries ℚ ℂ} :
    hahnRes (x : OnePoint (HahnSeries ℚ ℂ)) = (0 : ℂ) ↔ 0 < x.orderTop := by
  rw [hahnRes_eq_coe_iff]
  exact ⟨fun ⟨h0, hc⟩ ↦ (HahnSeries.orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg h0).mpr hc,
    fun h ↦ ⟨h.le, (HahnSeries.orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg h.le).mp h⟩⟩

/-- `hahnRes x = ∞` holds if and only if `x.orderTop < 0`. -/
theorem hahnRes_eq_infty_iff {x : HahnSeries ℚ ℂ} :
    hahnRes (x : OnePoint (HahnSeries ℚ ℂ)) = ∞ ↔ x.orderTop < 0 := by
  rw [hahnRes_coe]; split_ifs with hx <;> simp [not_lt_of_ge, lt_of_not_ge, hx]

/-- `hahnRes` is equivariant with respect to the action of `GL (Fin 2) ℂ` embedded via
`HahnSeries.C`. -/
theorem hahnRes_gl_C_smul
    (M : GL (Fin 2) ℂ) (p : OnePoint (HahnSeries ℚ ℂ)) :
    hahnRes ((Matrix.GeneralLinearGroup.map (HahnSeries.C (Γ := ℚ) (R := ℂ)) M) • p) =
      M • hahnRes p := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using M.det_ne_zero
  have hM (i j : Fin 2) :
      (Matrix.GeneralLinearGroup.map (HahnSeries.C (Γ := ℚ) (R := ℂ)) M) i j =
        HahnSeries.C (M i j) := rfl
  cases p with
  | infty =>
    rw [hahnRes_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite, hM 1 0, hM 0 0]
    by_cases hc : M 1 0 = 0
    · rw [ite_eq_left (by simp [hc]), ite_eq_left hc, hahnRes_infty]
    · rw [ite_eq_right (by simpa [map_eq_zero] using hc), ite_eq_right hc,
        ← map_div₀ HahnSeries.C, hahnRes_C]
  | coe x =>
    by_cases hx : 0 ≤ x.orderTop
    · rw [hahnRes_coe_of_nonneg hx, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite,
        hM 0 0, hM 0 1, hM 1 0, hM 1 1]
      obtain ⟨hnum_ord, hnum_c0⟩ := hahn_nonneg_lin (M 0 0) (M 0 1) hx
      obtain ⟨hden_ord, hden_c0⟩ := hahn_nonneg_lin (M 1 0) (M 1 1) hx
      by_cases hcz : M 1 0 * x.coeff 0 + M 1 1 = 0
      · rw [ite_eq_left hcz]
        have haz : M 0 0 * x.coeff 0 + M 0 1 ≠ 0 :=
          fun h0 ↦ hdet (by linear_combination M 0 0 * hcz - M 1 0 * h0)
        have hnum_eq0 := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg
          hnum_ord).mpr (hnum_c0.symm ▸ haz)
        by_cases hden0 : HahnSeries.C (M 1 0) * x + HahnSeries.C (M 1 1) = 0
        · rw [ite_eq_left hden0, hahnRes_infty]
        · rw [ite_eq_right hden0]; refine hahnRes_coe_of_neg ?_
          rw [div_eq_mul_inv, HahnSeries.orderTop_mul, hnum_eq0, zero_add]
          exact hahn_orderTop_inv_neg_of_pos hden0
            ((HahnSeries.orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg hden_ord).mpr
              (hden_c0.trans hcz))
      · have hden_c0_ne : (HahnSeries.C (M 1 0) * x + HahnSeries.C (M 1 1)).coeff 0 ≠ 0 :=
          hden_c0.symm ▸ hcz
        rw [ite_eq_right (fun h0 ↦ hden_c0_ne (by rw [h0]; simp)), ite_eq_right hcz]
        obtain ⟨hq_ord, hq_c0⟩ := hahn_div_nonneg hnum_ord hden_ord hden_c0_ne
        rw [hahnRes_coe_of_nonneg hq_ord, hq_c0, hnum_c0, hden_c0]
    · have hxneg := lt_of_not_ge hx; have hx0 := hahn_ne_zero_of_lt_zero hxneg
      have hinv_pos := hahn_orderTop_inv_pos_of_neg hxneg
      have hinv_c0 := (HahnSeries.orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg
        hinv_pos.le).mp hinv_pos
      rw [hahnRes_coe_of_neg hxneg, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite,
        hM 0 0, hM 0 1, hM 1 0, hM 1 1]
      obtain ⟨hnum'_ord, hnum'_c0⟩ := hahn_nonneg_lin (M 0 1) (M 0 0) hinv_pos.le
      obtain ⟨hden'_ord, hden'_c0⟩ := hahn_nonneg_lin (M 1 1) (M 1 0) hinv_pos.le
      rw [hinv_c0, mul_zero, zero_add] at hnum'_c0 hden'_c0
      have hlin_mul (r s : ℂ) : HahnSeries.C r * x + HahnSeries.C s =
          (HahnSeries.C s * x⁻¹ + HahnSeries.C r) * x := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one, add_comm]
      by_cases hc : M 1 0 = 0
      · rw [ite_eq_left hc]
        have ha : M 0 0 ≠ 0 := fun h0 ↦ hdet (by simp [h0, hc])
        have hCd : (HahnSeries.C (M 1 1) : HahnSeries ℚ ℂ) ≠ 0 := by
          simpa [map_eq_zero] using (fun h0 ↦ hdet (by simp [h0, hc]) : M 1 1 ≠ 0)
        rw [show HahnSeries.C (M 1 0) * x + HahnSeries.C (M 1 1) = HahnSeries.C (M 1 1) by
          simp [hc], ite_eq_right hCd, hlin_mul]
        have hnum'_eq0 := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg
          hnum'_ord).mpr (hnum'_c0.symm ▸ ha)
        exact hahnRes_coe_of_neg (hahn_div_lt_zero_of_neg_nonneg
          (by rw [HahnSeries.orderTop_mul, hnum'_eq0, zero_add]; exact hxneg)
          hCd (HahnSeries.C_mem_nonnegSubring _))
      · have hden'_c0_ne : (HahnSeries.C (M 1 1) * x⁻¹ + HahnSeries.C (M 1 0)).coeff 0 ≠ 0 :=
          hden'_c0.symm ▸ hc
        have hden_ne : HahnSeries.C (M 1 0) * x + HahnSeries.C (M 1 1) ≠ 0 := by
          rw [hlin_mul]; exact mul_ne_zero (fun h0 ↦ hden'_c0_ne (by rw [h0]; simp)) hx0
        rw [ite_eq_right hden_ne, ite_eq_right hc, hlin_mul, hlin_mul, mul_div_mul_right _ _ hx0]
        obtain ⟨hq_ord, hq_c0⟩ := hahn_div_nonneg hnum'_ord hden'_ord hden'_c0_ne
        rw [hahnRes_coe_of_nonneg hq_ord, hq_c0, hnum'_c0, hden'_c0]

/-- `hahnRes` is equivariant with respect to the action of `PGL(2, ℂ)` embedded via
`HahnSeries.C`. -/
theorem hahnRes_pgl_C_smul
    (g : PGL(2, ℂ)) (p : OnePoint (HahnSeries ℚ ℂ)) :
    hahnRes ((Matrix.ProjGenLinGroup.map (HahnSeries.C (Γ := ℚ) (R := ℂ)) g) • p) =
      g • hahnRes p := by
  obtain ⟨M, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g; simpa using hahnRes_gl_C_smul M p

end HahnResidue

/-! ### 2. Cross-ratio specialization, anharmonic orbit, separation, and 4-tuple dichotomy -/

section CrossRatioResidue

private theorem hahnRes_crossRatio_zero_one_infty
    {a b c : OnePoint (HahnSeries ℚ ℂ)}
    (ha : hahnRes a = (0 : ℂ)) (hb : hahnRes b = (1 : ℂ)) (hc : hahnRes c = ∞)
    (d : OnePoint (HahnSeries ℚ ℂ)) :
    hahnRes (OnePoint.crossRatio a b c d) = hahnRes d := by
  cases a with
  | infty => simp at ha
  | coe a' =>
    cases b with
    | infty => simp at hb
    | coe b' =>
      have ha_pos := hahnRes_eq_zero_iff.mp ha; have ha_c0 := (hahnRes_eq_coe_iff.mp ha).2
      obtain ⟨hb_ord, hb_c0⟩ := hahnRes_eq_coe_iff.mp hb
      have hba_ord := hahn_nonneg_sub hb_ord ha_pos.le
      have hba_c0 : (b' - a').coeff 0 = 1 := by simp [hb_c0, ha_c0]
      have hab' : a' ≠ b' := fun h ↦ by simp [h] at hba_c0
      have hba_ne : b' - a' ≠ 0 := sub_ne_zero.mpr hab'.symm
      cases c with
      | infty =>
        cases d with
        | infty => simp
        | coe d' =>
          rw [OnePoint.crossRatio_coe_coe_infty_coe hab']
          by_cases hd : 0 ≤ d'.orderTop
          · obtain ⟨hq_ord, hq_c0⟩ :=
              hahn_div_nonneg (hahn_nonneg_sub hd ha_pos.le) hba_ord (by simp [hba_c0])
            rw [hahnRes_coe_of_nonneg hq_ord, hahnRes_coe_of_nonneg hd, hq_c0, hba_c0, div_one]
            simp [ha_c0]
          · have hd_neg := lt_of_not_ge hd
            have hda_neg : (d' - a').orderTop < 0 := by
              rw [hahn_orderTop_sub_of_lt (hd_neg.trans ha_pos)]; exact hd_neg
            rw [hahnRes_coe_of_neg (hahn_div_lt_zero_of_neg_nonneg hda_neg hba_ne hba_ord),
              hahnRes_coe_of_neg hd_neg]
      | coe c' =>
        have hc_neg := hahnRes_eq_infty_iff.mp hc; have hc0 := hahn_ne_zero_of_lt_zero hc_neg
        have hac' : a' ≠ c' := fun h ↦ not_lt_of_ge ha_pos.le (h ▸ hc_neg)
        have hbc' : b' ≠ c' := fun h ↦ not_lt_of_ge hb_ord (h ▸ hc_neg)
        cases d with
        | infty =>
          rw [OnePoint.crossRatio_coe_coe_coe_infty hab' hac' hbc', hahnRes_infty]
          have hbc_neg : (b' - c').orderTop < 0 := by
            rw [hahn_orderTop_sub_of_gt (hc_neg.trans_le hb_ord)]; exact hc_neg
          exact hahnRes_coe_of_neg (hahn_div_lt_zero_of_neg_nonneg hbc_neg hba_ne hba_ord)
        | coe d' =>
          by_cases hdc' : d' = c'
          · subst hdc'
            rw [OnePoint.crossRatio_fourth_eq_third, hahnRes_infty, hahnRes_coe_of_neg hc_neg]
          · rw [OnePoint.crossRatio_coe hab' hac' hbc' hdc']
            by_cases hd : 0 ≤ d'.orderTop
            · have hcinv_pos := hahn_orderTop_inv_pos_of_neg hc_neg
              have hcinv_c0 := (HahnSeries.orderTop_pos_iff_coeff_zero_eq_zero_of_nonneg
                hcinv_pos.le).mp hcinv_pos
              have hsub_c (y : HahnSeries ℚ ℂ) (hy : 0 ≤ y.orderTop) :
                  0 ≤ (y * c'⁻¹ - 1).orderTop ∧ (y * c'⁻¹ - 1).coeff 0 = -1 ∧
                    y - c' = (y * c'⁻¹ - 1) * c' :=
                ⟨hahn_nonneg_sub (hahn_nonneg_mul hy hcinv_pos.le) HahnSeries.orderTop_one.ge,
                 by simp [HahnSeries.coeff_zero_mul_of_nonneg hy hcinv_pos.le, hcinv_c0],
                 by simp [sub_mul, mul_assoc, inv_mul_cancel₀ hc0]⟩
              obtain ⟨hbc'_ord, hbc'_c0, hbc'_eq⟩ := hsub_c b' hb_ord
              obtain ⟨hdc'_ord, hdc'_c0, hdc'_eq⟩ := hsub_c d' hd
              rw [show (d' - a') * (b' - c') / ((d' - c') * (b' - a')) =
                  (d' - a') * (b' * c'⁻¹ - 1) / ((d' * c'⁻¹ - 1) * (b' - a')) by
                rw [hbc'_eq, hdc'_eq]; field_simp [hc0]]
              have hda_ord := hahn_nonneg_sub hd ha_pos.le
              have hnum_c0 : ((d' - a') * (b' * c'⁻¹ - 1)).coeff 0 = -d'.coeff 0 := by
                rw [HahnSeries.coeff_zero_mul_of_nonneg hda_ord hbc'_ord, hbc'_c0]; simp [ha_c0]
              have hden_c0 : ((d' * c'⁻¹ - 1) * (b' - a')).coeff 0 = -1 := by
                rw [HahnSeries.coeff_zero_mul_of_nonneg hdc'_ord hba_ord, hdc'_c0, hba_c0, mul_one]
              obtain ⟨hq_ord, hq_c0⟩ := hahn_div_nonneg (hahn_nonneg_mul hda_ord hbc'_ord)
                (hahn_nonneg_mul hdc'_ord hba_ord)
                (by rw [hden_c0]; exact neg_ne_zero.mpr one_ne_zero)
              rw [hahnRes_coe_of_nonneg hq_ord, hahnRes_coe_of_nonneg hd, hq_c0, hnum_c0, hden_c0,
                div_neg, div_one, neg_neg]
            · have hd_neg := lt_of_not_ge hd
              rw [hahnRes_coe_of_neg
                (hahn_crossRatio_orderTop_neg ha_pos hb_ord hc_neg hd_neg hdc' hab'.symm),
                hahnRes_coe_of_neg hd_neg]

/-- Cross-ratio residue compatibility: whenever `a`, `b`, `c` have pairwise distinct residues,
`hahnRes` commutes with `OnePoint.crossRatio a b c d` for every `d`. -/
theorem hahnRes_crossRatio_of_pairwise_ne
    {a b c : OnePoint (HahnSeries ℚ ℂ)}
    (hab : hahnRes a ≠ hahnRes b) (hac : hahnRes a ≠ hahnRes c)
    (hbc : hahnRes b ≠ hahnRes c) (d : OnePoint (HahnSeries ℚ ℂ)) :
    hahnRes (OnePoint.crossRatio a b c d) =
      OnePoint.crossRatio (hahnRes a) (hahnRes b) (hahnRes c) (hahnRes d) := by
  obtain ⟨M₀, h0, h1, hinf⟩ := OnePoint.exists_smul_zero_one_infty_eq hab hac hbc
  let M : GL (Fin 2) ℂ := M₀⁻¹
  let M' := Matrix.GeneralLinearGroup.map (HahnSeries.C (Γ := ℚ) (R := ℂ)) M
  have ha' : hahnRes (M' • a) = (0 : ℂ) := by rw [hahnRes_gl_C_smul, ← h0, inv_smul_smul]
  have hb' : hahnRes (M' • b) = (1 : ℂ) := by rw [hahnRes_gl_C_smul, ← h1, inv_smul_smul]
  have hc' : hahnRes (M' • c) = ∞ := by rw [hahnRes_gl_C_smul, ← hinf, inv_smul_smul]
  calc hahnRes (OnePoint.crossRatio a b c d)
      = hahnRes (OnePoint.crossRatio (M' • a) (M' • b) (M' • c) (M' • d)) := by
        rw [OnePoint.crossRatio_gl_smul]
    _ = hahnRes (M' • d) := hahnRes_crossRatio_zero_one_infty ha' hb' hc' (M' • d)
    _ = M • hahnRes d := hahnRes_gl_C_smul M d
    _ = OnePoint.crossRatio (M • hahnRes a) (M • hahnRes b) (M • hahnRes c) (M • hahnRes d) := by
        rw [← hahnRes_gl_C_smul M a, ← hahnRes_gl_C_smul M b, ← hahnRes_gl_C_smul M c,
          ha', hb', hc', OnePoint.crossRatio_zero_one_infty]
    _ = OnePoint.crossRatio (hahnRes a) (hahnRes b) (hahnRes c) (hahnRes d) := by
        rw [OnePoint.crossRatio_gl_smul]

/-- The anharmonic orbit relation on `ℂ`: `w` belongs to the $S_3$-orbit of `z` under the
cross-ratio transformations. -/
def anharmonicRel (w z : ℂ) : Prop :=
  w = z ∨ w = 1 - z ∨ w = z⁻¹ ∨ w = 1 - z⁻¹ ∨ w = (1 - z)⁻¹ ∨ w = z / (z - 1)

/-- Definitional unfolding of `anharmonicRel`. -/
theorem anharmonicRel_def (w z : ℂ) :
    anharmonicRel w z ↔
      w = z ∨ w = 1 - z ∨ w = z⁻¹ ∨ w = 1 - z⁻¹ ∨ w = (1 - z)⁻¹ ∨ w = z / (z - 1) := Iff.rfl

private def anharmonicRelField {K : Type*} [Field K] (w z : K) : Prop :=
  w = z ∨ w = 1 - z ∨ w = z⁻¹ ∨ w = 1 - z⁻¹ ∨ w = (1 - z)⁻¹ ∨ w = z / (z - 1)
private lemma anharmonicRelField_ne_zero_one {K : Type*} [Field K] {w z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (h : anharmonicRelField w z) : w ≠ 0 ∧ w ≠ 1 := by
  have hz1' := sub_ne_zero.mpr hz1.symm; have hz1'' := sub_ne_zero.mpr hz1
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hz0, hz1⟩
  · exact ⟨hz1', fun h ↦ hz0 (by linear_combination -h)⟩
  · exact ⟨inv_ne_zero hz0, fun h ↦ hz1 (inv_eq_one.mp h)⟩
  · exact ⟨fun h ↦ hz1 (inv_eq_one.mp (by linear_combination -h)),
      fun h ↦ inv_ne_zero hz0 (by linear_combination -h)⟩
  · exact ⟨inv_ne_zero hz1', fun h ↦ hz0 (by linear_combination -(inv_eq_one.mp h))⟩
  · exact ⟨div_ne_zero hz0 hz1'',
      fun h ↦ one_ne_zero (by rw [div_eq_one_iff_eq hz1''] at h; linear_combination h)⟩
private lemma anharmonicRelField_one_sub {K : Type*} [Field K] {w z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (h : anharmonicRelField w z) : anharmonicRelField (1 - w) z := by
  have h1 := sub_ne_zero.mpr hz1.symm; have h2 := sub_ne_zero.mpr hz1
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr <| Or.inl rfl
  · exact Or.inl (by ring)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
  · exact Or.inr <| Or.inr <| Or.inl (by ring)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (by field_simp [h1, h2]; ring)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (by field_simp [h1, h2]; ring)
private lemma anharmonicRelField_inv {K : Type*} [Field K] {w z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (h : anharmonicRelField w z) : anharmonicRelField w⁻¹ z := by
  have h2 := sub_ne_zero.mpr hz1
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr <| Or.inr <| Or.inl rfl
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
  · exact Or.inl (inv_inv z)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (by field_simp [hz0, h2])
  · exact Or.inr <| Or.inl (inv_inv (1 - z))
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (by field_simp [hz0, h2])
private lemma anharmonicRelField_div_sub_one {K : Type*} [Field K] {w z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (h : anharmonicRelField w z) :
    anharmonicRelField (w / (w - 1)) z := by
  have hw := (anharmonicRelField_ne_zero_one hz0 hz1 h).2
  rw [show w / (w - 1) = 1 - (1 - w)⁻¹ by
    field_simp [sub_ne_zero.mpr hw, sub_ne_zero.mpr hw.symm]; ring]
  exact anharmonicRelField_one_sub hz0 hz1
    (anharmonicRelField_inv hz0 hz1 (anharmonicRelField_one_sub hz0 hz1 h))
private theorem crossRatio_perm_anharmonicRelField {K : Type*} [Field K] [DecidableEq K]
    (q : Fin 4 → OnePoint K) {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hq : OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) = (z : OnePoint K))
    (σ : Equiv.Perm (Fin 4)) :
    ∃ w : K, OnePoint.crossRatio (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)) = (w : OnePoint K) ∧
      anharmonicRelField w z := by
  refine Equiv.Perm.swap_induction_on' σ ⟨z, hq, Or.inl rfl⟩ ?_
  intro τ i j hij ⟨w, hτ, hw⟩
  obtain ⟨hw0, hw1⟩ := anharmonicRelField_ne_zero_one hz0 hz1 hw
  wlog hlt : i < j generalizing i j
  · rw [Equiv.swap_comm]; exact this j i hij.symm ((lt_or_gt_of_ne hij).resolve_left hlt)
  fin_cases i <;> fin_cases j <;> try exact absurd hlt (by decide)
  · exact ⟨1 - w, by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
      OnePoint.crossRatio_swap_first_second hτ, anharmonicRelField_one_sub hz0 hz1 hw⟩
  · exact ⟨w⁻¹, by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
      OnePoint.crossRatio_swap_first_third hτ hw0, anharmonicRelField_inv hz0 hz1 hw⟩
  · exact ⟨w / (w - 1), by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
      OnePoint.crossRatio_swap_first_fourth hτ hw1, anharmonicRelField_div_sub_one hz0 hz1 hw⟩
  · exact ⟨w / (w - 1), by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
      OnePoint.crossRatio_swap_second_third hτ hw1, anharmonicRelField_div_sub_one hz0 hz1 hw⟩
  · exact ⟨w⁻¹, by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
      OnePoint.crossRatio_swap_second_fourth hτ hw0, anharmonicRelField_inv hz0 hz1 hw⟩
  · exact ⟨1 - w, by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
      OnePoint.crossRatio_swap_third_fourth hτ hw0 hw1, anharmonicRelField_one_sub hz0 hz1 hw⟩

/-- Permuting four points of `OnePoint ℂ` whose cross ratio is `z ∈ ℂ \ {0, 1}` produces a finite
cross ratio in the anharmonic orbit of `z`. -/
theorem crossRatio_perm_anharmonicRel (q : Fin 4 → OnePoint ℂ) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hq : OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) = (z : OnePoint ℂ))
    (σ : Equiv.Perm (Fin 4)) :
    ∃ w : ℂ, OnePoint.crossRatio (q (σ 0)) (q (σ 1)) (q (σ 2)) (q (σ 3)) = (w : OnePoint ℂ) ∧
      anharmonicRel w z := crossRatio_perm_anharmonicRelField q hz0 hz1 hq σ

private lemma hahnRes_anharmonicRelField {t u : HahnSeries ℚ ℂ} {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ht : hahnRes (t : OnePoint (HahnSeries ℚ ℂ)) = (z : OnePoint ℂ))
    (hu : anharmonicRelField u t) :
    ∃ w : ℂ, hahnRes (u : OnePoint (HahnSeries ℚ ℂ)) = (w : OnePoint ℂ) ∧ anharmonicRel w z := by
  obtain ⟨ht_ord, ht_c0⟩ := hahnRes_eq_coe_iff.mp ht
  have ht_eq0 := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg ht_ord).mpr
    (ht_c0.symm ▸ hz0)
  have h1t_ord := hahn_nonneg_sub HahnSeries.orderTop_one.ge ht_ord
  have h1t_c0 : (1 - t).coeff 0 = 1 - z := by simp [ht_c0]
  have htinv_ord := hahn_orderTop_inv_eq_zero ht_eq0
  have htinv_c0 : t⁻¹.coeff 0 = z⁻¹ := by rw [hahn_coeff_zero_inv ht_eq0, ht_c0]
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨z, ht, Or.inl rfl⟩
  · exact ⟨1 - z, by rw [hahnRes_coe_of_nonneg h1t_ord, h1t_c0], Or.inr (Or.inl rfl)⟩
  · exact ⟨z⁻¹, by rw [hahnRes_coe_of_nonneg htinv_ord.ge, htinv_c0], Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨1 - z⁻¹, by
      rw [hahnRes_coe_of_nonneg (hahn_nonneg_sub HahnSeries.orderTop_one.ge htinv_ord.ge)]
      simp [htinv_c0], Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · have h1t_eq0 := (HahnSeries.orderTop_eq_zero_iff_coeff_zero_ne_zero_of_nonneg h1t_ord).mpr
      (by rw [h1t_c0]; exact sub_ne_zero.mpr hz1.symm)
    exact ⟨(1 - z)⁻¹, by rw [hahnRes_coe_of_nonneg (hahn_orderTop_inv_eq_zero h1t_eq0).ge,
      hahn_coeff_zero_inv h1t_eq0, h1t_c0], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · have ht1_ord := hahn_nonneg_sub ht_ord HahnSeries.orderTop_one.ge
    have ht1_c0 : (t - 1).coeff 0 = z - 1 := by simp [ht_c0]
    obtain ⟨hq_ord, hq_c0⟩ :=
      hahn_div_nonneg ht_ord ht1_ord (by rw [ht1_c0]; exact sub_ne_zero.mpr hz1)
    exact ⟨z / (z - 1), by rw [hahnRes_coe_of_nonneg hq_ord, hq_c0, ht_c0, ht1_c0],
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
private theorem hahnRes_crossRatio_eq_infty_of_eq_eq_ne
    {a c d b : OnePoint (HahnSeries ℚ ℂ)}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (hdb : d ≠ b)
    (h1 : hahnRes a = hahnRes c) (h2 : hahnRes d = hahnRes b) (hne : hahnRes a ≠ hahnRes d) :
    hahnRes (OnePoint.crossRatio a c d b) = ∞ := by
  have haux : ∀ {a₁ c₁ d₁ b₁ : OnePoint (HahnSeries ℚ ℂ)},
      a₁ ≠ c₁ → a₁ ≠ d₁ → c₁ ≠ d₁ → d₁ ≠ b₁ →
      hahnRes a₁ = (0 : ℂ) → hahnRes c₁ = (0 : ℂ) → hahnRes d₁ = ∞ → hahnRes b₁ = ∞ →
      hahnRes (OnePoint.crossRatio a₁ c₁ d₁ b₁) = ∞ := by
    intro a₁ c₁ d₁ b₁ hac₁ had₁ hcd₁ hdb₁ ha₁ hc₁ hd₁ hb₁
    cases a₁ with
    | infty => simp at ha₁
    | coe a' => cases c₁ with
      | infty => simp at hc₁
      | coe c' =>
        have ha_pos := hahnRes_eq_zero_iff.mp ha₁; have hc_pos := hahnRes_eq_zero_iff.mp hc₁
        have hac' : a' ≠ c' := fun h ↦ hac₁ (congrArg _ h)
        have hca_ne : c' - a' ≠ 0 := sub_ne_zero.mpr hac'.symm
        have hca_nonneg := hahn_nonneg_sub hc_pos.le ha_pos.le
        cases d₁ with
        | infty => cases b₁ with
          | infty => exact absurd rfl hdb₁
          | coe b' =>
            have hb_neg := hahnRes_eq_infty_iff.mp hb₁
            rw [OnePoint.crossRatio_coe_coe_infty_coe hac']
            exact hahnRes_coe_of_neg (hahn_div_lt_zero_of_neg_nonneg
              (by rw [hahn_orderTop_sub_of_lt (hb_neg.trans ha_pos)]; exact hb_neg)
              hca_ne hca_nonneg)
        | coe d' =>
          have hd_neg := hahnRes_eq_infty_iff.mp hd₁
          have had' : a' ≠ d' := fun h ↦ had₁ (congrArg _ h)
          have hcd' : c' ≠ d' := fun h ↦ hcd₁ (congrArg _ h)
          cases b₁ with
          | infty =>
            rw [OnePoint.crossRatio_coe_coe_coe_infty hac' had' hcd']
            exact hahnRes_coe_of_neg (hahn_div_lt_zero_of_neg_nonneg
              (by rw [hahn_orderTop_sub_of_gt (hd_neg.trans hc_pos)]; exact hd_neg)
              hca_ne hca_nonneg)
          | coe b' =>
            have hb_neg := hahnRes_eq_infty_iff.mp hb₁
            have hbd' : b' ≠ d' := fun h ↦ hdb₁ (congrArg _ h).symm
            rw [OnePoint.crossRatio_coe hac' had' hcd' hbd']
            exact hahnRes_coe_of_neg
              (hahn_crossRatio_orderTop_neg ha_pos hc_pos.le hd_neg hb_neg hbd' hac'.symm)
  obtain ⟨M₀, -, h0, hinf⟩ := OnePoint.exists_smul_zero_infty_eq hne
  let M' := Matrix.GeneralLinearGroup.map (HahnSeries.C (Γ := ℚ) (R := ℂ)) (M₀⁻¹ : GL (Fin 2) ℂ)
  rw [← OnePoint.crossRatio_gl_smul M']
  exact haux ((MulAction.injective M').ne hac) ((MulAction.injective M').ne had)
    ((MulAction.injective M').ne hcd) ((MulAction.injective M').ne hdb)
    (by rw [hahnRes_gl_C_smul, ← h0, inv_smul_smul])
    (by rw [hahnRes_gl_C_smul, ← h1, ← h0, inv_smul_smul])
    (by rw [hahnRes_gl_C_smul, ← hinf, inv_smul_smul])
    (by rw [hahnRes_gl_C_smul, ← h2, ← hinf, inv_smul_smul])
private lemma ultrametric_separation_aux
    {a b c d : OnePoint (HahnSeries ℚ ℂ)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hres : hahnRes (OnePoint.crossRatio a c d b) = (0 : ℂ))
    (h_ab : hahnRes a ≠ hahnRes b) (h_cd : hahnRes c ≠ hahnRes d)
    (h_ac : hahnRes a = hahnRes c) : False := by
  obtain ⟨t, ht⟩ : ∃ t : HahnSeries ℚ ℂ, OnePoint.crossRatio a c d b = (t : OnePoint _) := by
    cases h : OnePoint.crossRatio a c d b with
    | infty => rw [h, hahnRes_infty] at hres; exact absurd hres (by simp)
    | coe t => exact ⟨t, rfl⟩
  have ht0 : t ≠ 0 := by rintro rfl; exact hab (OnePoint.crossRatio_eq_zero_iff.mp ht).2.symm
  have ht_pos := hahnRes_eq_zero_iff.mp (ht ▸ hres)
  by_cases h_bd : hahnRes b = hahnRes d
  · have hinf := hahnRes_crossRatio_eq_infty_of_eq_eq_ne hac had hcd hbd.symm
      h_ac h_bd.symm (h_bd ▸ h_ab)
    rw [hinf] at hres; exact OnePoint.infty_ne_coe (0 : ℂ) hres
  · have hres_swap : hahnRes (OnePoint.crossRatio a b d c) = ∞ := by
      rw [OnePoint.crossRatio_swap_second_fourth ht ht0]
      exact hahnRes_coe_of_neg (hahn_orderTop_inv_neg_of_pos ht0 ht_pos)
    have h_ad : hahnRes a ≠ hahnRes d := h_ac.symm ▸ h_cd
    rw [hahnRes_crossRatio_of_pairwise_ne h_ab h_ad h_bd] at hres_swap
    rcases OnePoint.crossRatio_eq_infty_iff.mp hres_swap with hnot | hcd_eq
    · exact hnot ⟨h_ab, h_ad, h_bd⟩
    · exact h_cd hcd_eq

/-- Ultrametric separation lemma: if four distinct points satisfy
`hahnRes (crossRatio a c d b) = 0`, then under every Möbius transformation
`g : PGL(2, HahnSeries ℚ ℂ)`, either `g • a` and `g • b` have the same residue or `g • c` and
`g • d` have the same residue. -/
theorem ultrametric_separation
    {a b c d : OnePoint (HahnSeries ℚ ℂ)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hres : hahnRes (OnePoint.crossRatio a c d b) = (0 : ℂ)) (g : PGL(2, HahnSeries ℚ ℂ)) :
    hahnRes (g • a) = hahnRes (g • b) ∨ hahnRes (g • c) = hahnRes (g • d) := by
  set a' := g • a; set b' := g • b; set c' := g • c; set d' := g • d
  have hab' := (MulAction.injective g).ne hab; have hac' := (MulAction.injective g).ne hac
  have had' := (MulAction.injective g).ne had; have hbc' := (MulAction.injective g).ne hbc
  have hbd' := (MulAction.injective g).ne hbd; have hcd' := (MulAction.injective g).ne hcd
  have hres' : hahnRes (OnePoint.crossRatio a' c' d' b') = (0 : ℂ) := by
    simpa [a', b', c', d'] using hres
  by_contra hboth; push Not at hboth; obtain ⟨h_ab, h_cd⟩ := hboth
  by_cases h_ac : hahnRes a' = hahnRes c'
  · exact ultrametric_separation_aux hab' hac' had' hbd' hcd' hres' h_ab h_cd h_ac
  · by_cases h_ad : hahnRes a' = hahnRes d'
    · obtain ⟨t, ht⟩ : ∃ t : HahnSeries ℚ ℂ,
          OnePoint.crossRatio a' c' d' b' = (t : OnePoint _) := by
        cases h : OnePoint.crossRatio a' c' d' b' with
        | infty => rw [h, hahnRes_infty] at hres'; exact absurd hres' (by simp)
        | coe t => exact ⟨t, rfl⟩
      have ht_pos := hahnRes_eq_zero_iff.mp (ht ▸ hres')
      have ht_c0 := (hahnRes_eq_coe_iff.mp (ht ▸ hres')).2
      have ht1 : t ≠ 1 := fun h ↦ by rw [h] at ht_c0; simp at ht_c0
      have hres_swap : hahnRes (OnePoint.crossRatio a' d' c' b') = (0 : ℂ) := by
        rw [OnePoint.crossRatio_swap_second_third ht ht1]
        have ht1_ord := hahn_nonneg_sub ht_pos.le HahnSeries.orderTop_one.ge
        have ht1_c0 : (t - 1).coeff 0 = -1 := by simp [ht_c0]
        obtain ⟨hq_ord, hq_c0⟩ := hahn_div_nonneg ht_pos.le ht1_ord (by simp [ht1_c0])
        rw [hahnRes_coe_of_nonneg hq_ord, hq_c0, ht_c0, zero_div]
      exact ultrametric_separation_aux hab' had' hac' hbc' hcd'.symm
        hres_swap h_ab h_cd.symm h_ad
    · rw [hahnRes_crossRatio_of_pairwise_ne h_ac h_ad h_cd] at hres'
      exact h_ab (OnePoint.crossRatio_eq_zero_iff.mp hres').2.symm

/-- Four-tuple residue dichotomy: if four distinct points have cross ratio specializing to
`z ∈ ℂ \ {0, 1}`, then after any `PGL(2, HahnSeries ℚ ℂ)` normalization, their residues are either
all distinct or at least three coincide. -/
theorem four_tuple_residue_cases
    {a b c d : OnePoint (HahnSeries ℚ ℂ)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hres : hahnRes (OnePoint.crossRatio a b c d) = (z : OnePoint ℂ))
    (g : PGL(2, HahnSeries ℚ ℂ)) :
    let r : Fin 4 → OnePoint ℂ :=
      ![hahnRes (g • a), hahnRes (g • b), hahnRes (g • c), hahnRes (g • d)]
    Function.Injective r ∨ ∃ v : OnePoint ℂ, 3 ≤ (Finset.univ.filter (fun k ↦ r k = v)).card := by
  intro r; by_contra h; push Not at h; obtain ⟨hnotinj, hlt3⟩ := h
  rw [Function.Injective] at hnotinj; push Not at hnotinj; obtain ⟨i, j, hrij, hij⟩ := hnotinj
  set q : Fin 4 → OnePoint (HahnSeries ℚ ℂ) := ![g • a, g • b, g • c, g • d]
  have hq_inj : Function.Injective q := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [q, hab, hac, had, hbc, hbd, hcd,
      hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] at hxy ⊢
  have hr_eq : ∀ k : Fin 4, r k = hahnRes (q k) := fun k ↦ by fin_cases k <;> rfl
  have hcr_q : hahnRes (OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3)) = (z : OnePoint ℂ) := by
    simpa [q] using hres
  obtain ⟨t, ht⟩ : ∃ t : HahnSeries ℚ ℂ,
      OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) = (t : OnePoint _) := by
    cases hq0 : OnePoint.crossRatio (q 0) (q 1) (q 2) (q 3) with
    | infty => rw [hq0, hahnRes_infty] at hcr_q; exact absurd hcr_q (by simp)
    | coe t => exact ⟨t, rfl⟩
  have ht_res : hahnRes (t : OnePoint (HahnSeries ℚ ℂ)) = (z : OnePoint ℂ) := ht ▸ hcr_q
  have ht0 : t ≠ 0 := fun h0 ↦ hz0 (by simpa [h0] using ht_res.symm)
  have ht1 : t ≠ 1 := fun h1 ↦ hz1 (by simpa [h1] using ht_res.symm)
  obtain ⟨k, l, hkl, hkl_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij] :
      (({i, j} : Finset (Fin 4))ᶜ).card = 2)
  have hki : k ≠ i ∧ k ≠ j := by
    simpa [not_or] using (hkl_eq.symm ▸ (by simp) : k ∈ ({i, j} : Finset (Fin 4))ᶜ)
  have hli : l ≠ i ∧ l ≠ j := by
    simpa [not_or] using (hkl_eq.symm ▸ (by simp) : l ∈ ({i, j} : Finset (Fin 4))ᶜ)
  have hne_i : ∀ m : Fin 4, m ≠ i → m ≠ j → r m ≠ r i := fun m hmi hmj heq ↦ by
    have h3 : ({i, j, m} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun s ↦ r s = r i) := fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp [hrij, heq]
    have hcard : ({i, j, m} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hmi.symm]), Finset.card_pair hmj.symm]
    exact (not_le_of_gt (hlt3 (r i))) (hcard ▸ Finset.card_le_card h3)
  have hrk := hne_i k hki.1 hki.2; have hrl := hne_i l hli.1 hli.2
  have permRes (a₀ a₁ a₂ a₃ : Fin 4) (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
      (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
      ∃ w : ℂ, hahnRes (OnePoint.crossRatio (q a₀) (q a₁) (q a₂) (q a₃)) = (w : OnePoint ℂ) ∧
        anharmonicRelField w z := by
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![a₀, a₁, a₂, a₃]
      (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> simp [h01, h02, h03, h12, h13, h23,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hxy ⊢)
    obtain ⟨u, hu_cr, hu_rel⟩ := crossRatio_perm_anharmonicRelField q ht0 ht1 ht σ
    obtain ⟨w, hw_res, hw_rel⟩ := hahnRes_anharmonicRelField hz0 hz1 ht_res hu_rel
    change OnePoint.crossRatio (q a₀) (q a₁) (q a₂) (q a₃) = (u : OnePoint _) at hu_cr
    exact ⟨w, hu_cr ▸ hw_res, hw_rel⟩
  by_cases hrkl : r k = r l
  · obtain ⟨w, hw_res, _⟩ := permRes i j k l hij hki.1.symm hli.1.symm hki.2.symm hli.2.symm hkl
    have hinf := hahnRes_crossRatio_eq_infty_of_eq_eq_ne
      (hq_inj.ne hij) (hq_inj.ne hki.1.symm) (hq_inj.ne hki.2.symm) (hq_inj.ne hkl)
      (by simpa [← hr_eq] using hrij) (by simpa [← hr_eq] using hrkl)
      (by simpa [← hr_eq] using hrk.symm)
    rw [hw_res] at hinf; exact OnePoint.coe_ne_infty w hinf
  · obtain ⟨w, hw_res, hw_rel⟩ := permRes i k l j hki.1.symm hli.1.symm hij hkl hki.2 hli.2
    have hcr0 : hahnRes (OnePoint.crossRatio (q i) (q k) (q l) (q j)) = (0 : ℂ) := by
      rw [hahnRes_crossRatio_of_pairwise_ne (by simpa [← hr_eq] using hrk.symm)
        (by simpa [← hr_eq] using hrl.symm) (by simpa [← hr_eq] using hrkl),
        ← hr_eq i, ← hr_eq k, ← hr_eq l, ← hr_eq j, ← hrij]
      exact OnePoint.crossRatio_fourth_eq_first hrk.symm hrl.symm hrkl
    rw [hw_res] at hcr0
    exact (anharmonicRelField_ne_zero_one hz0 hz1 hw_rel).1 (OnePoint.coe_eq_coe.mp hcr0)

end CrossRatioResidue

/-! ### 3. Finite partitions, Buneman tree bound, and separation predicates -/

section FinitePartitions

/-- A finite collection `π` of subsets of `I` is a partition if all blocks are nonempty, pairwise
disjoint, and cover `Finset.univ`. -/
def IsPartition {I : Type*} [Fintype I] [DecidableEq I] (π : Finset (Finset I)) : Prop :=
  (∀ B ∈ π, B.Nonempty) ∧ (π : Set (Finset I)).PairwiseDisjoint id ∧ π.biUnion id = Finset.univ

/-- Definitional unfolding of `IsPartition`. -/
theorem isPartition_def {I : Type*} [Fintype I] [DecidableEq I] (π : Finset (Finset I)) :
    IsPartition π ↔
      (∀ B ∈ π, B.Nonempty) ∧ (π : Set (Finset I)).PairwiseDisjoint id ∧
        π.biUnion id = Finset.univ := Iff.rfl

private lemma IsPartition.exists_mem {I : Type*} [Fintype I] [DecidableEq I]
    {π : Finset (Finset I)} (hπ : IsPartition π) (i : I) : ∃ B ∈ π, i ∈ B := by
  simpa using (hπ.2.2 ▸ Finset.mem_univ i : i ∈ π.biUnion id)
private lemma IsPartition.eq_of_mem_of_mem {I : Type*} [Fintype I] [DecidableEq I]
    {π : Finset (Finset I)} (hπ : IsPartition π) {B₁ B₂ : Finset I}
    (hB₁ : B₁ ∈ π) (hB₂ : B₂ ∈ π) {i : I} (hi₁ : i ∈ B₁) (hi₂ : i ∈ B₂) : B₁ = B₂ := by
  by_contra hne; exact Finset.disjoint_left.mp (hπ.2.1 hB₁ hB₂ hne) hi₁ hi₂
private lemma IsPartition.sum_card {I : Type*} [Fintype I] [DecidableEq I]
    {π : Finset (Finset I)} (hπ : IsPartition π) : ∑ B ∈ π, B.card = Fintype.card I := by
  simpa [hπ.2.2] using (Finset.card_biUnion hπ.2.1).symm
private lemma IsPartition.card_le {I : Type*} [Fintype I] [DecidableEq I]
    {π : Finset (Finset I)} (hπ : IsPartition π) : π.card ≤ Fintype.card I :=
  calc π.card = ∑ _B ∈ π, 1 := by simp
    _ ≤ ∑ B ∈ π, B.card := Finset.sum_le_sum fun B hB ↦ (hπ.1 B hB).card_pos
    _ = Fintype.card I := hπ.sum_card
private lemma IsPartition.card_add_card_sub_one_le {I : Type*} [Fintype I] [DecidableEq I]
    {π : Finset (Finset I)} (hπ : IsPartition π) {B₀ : Finset I} (hB₀ : B₀ ∈ π) :
    B₀.card + (π.card - 1) ≤ Fintype.card I := by
  have hsum := hπ.sum_card; rw [← Finset.add_sum_erase _ _ hB₀] at hsum
  have herase : π.card - 1 ≤ ∑ B ∈ π.erase B₀, B.card :=
    calc π.card - 1 = (π.erase B₀).card := (Finset.card_erase_of_mem hB₀).symm
      _ = ∑ _B ∈ π.erase B₀, 1 := by simp
      _ ≤ ∑ B ∈ π.erase B₀, B.card :=
        Finset.sum_le_sum fun B hB ↦ (hπ.1 B (Finset.mem_of_mem_erase hB)).card_pos
  omega

/-- The partition of `I` into nonempty fibers of `f : I → α`. -/
def fiberPartition {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α] (f : I → α) :
    Finset (Finset I) :=
  (Finset.univ.image f).image (fun y ↦ Finset.univ.filter (fun i ↦ f i = y))

/-- Definitional unfolding of `fiberPartition`. -/
theorem fiberPartition_def {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α] (f : I → α) :
    fiberPartition f =
      (Finset.univ.image f).image (fun y ↦ Finset.univ.filter (fun i ↦ f i = y)) := rfl

/-- Membership characterization for `fiberPartition`. -/
theorem mem_fiberPartition_iff {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    (f : I → α) {B : Finset I} :
    B ∈ fiberPartition f ↔ ∃ i : I, B = Finset.univ.filter (fun j ↦ f j = f i) := by
  simp [fiberPartition, eq_comm]

/-- The fibers of any map `f : I → α` form a partition of `I`. -/
theorem isPartition_fiberPartition {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    (f : I → α) : IsPartition (fiberPartition f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB; obtain ⟨i, rfl⟩ := (mem_fiberPartition_iff f).mp hB; exact ⟨i, by simp⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨i₁, rfl⟩ := (mem_fiberPartition_iff f).mp hB₁
    obtain ⟨i₂, rfl⟩ := (mem_fiberPartition_iff f).mp hB₂
    change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj₁ hj₂
    simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hfi : f i₁ = f i₂ := hj₁.symm.trans hj₂
    exact hne (by ext k; simp [hfi])
  · ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨_, (mem_fiberPartition_iff f).mpr ⟨i, rfl⟩, by simp⟩

/-- The number of blocks in `fiberPartition f` equals the cardinality of the image of `f`. -/
theorem card_fiberPartition_eq {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    (f : I → α) : (fiberPartition f).card = (Finset.univ.image f).card := by
  rw [fiberPartition]
  refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ _ h ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy₁
  have hi : i ∈ Finset.univ.filter (fun j ↦ f j = y₂) := h ▸ (by simp)
  simpa using hi

/-- Two functions induce the same `fiberPartition` iff they have the same kernel relation. -/
theorem fiberPartition_eq_iff {I α β : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    [DecidableEq β] (f : I → α) (g : I → β) :
    fiberPartition f = fiberPartition g ↔ ∀ i j : I, f i = f j ↔ g i = g j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have heq : Finset.univ.filter (fun k ↦ f k = f i) = Finset.univ.filter (fun k ↦ g k = g i) :=
      (isPartition_fiberPartition g).eq_of_mem_of_mem (i := i)
        (h ▸ (mem_fiberPartition_iff f).mpr ⟨i, rfl⟩) ((mem_fiberPartition_iff g).mpr ⟨i, rfl⟩)
        (by simp) (by simp)
    simpa [eq_comm] using Finset.ext_iff.mp heq j
  · ext B; simp only [mem_fiberPartition_iff]
    exact ⟨fun ⟨i, hB⟩ ↦ ⟨i, by rw [hB]; ext j; simp [h j i]⟩,
      fun ⟨i, hB⟩ ↦ ⟨i, by rw [hB]; ext j; simp [h j i]⟩⟩

/-- Postcomposing with an injective function does not change `fiberPartition`. -/
theorem fiberPartition_comp_of_injective {I α β : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq α] [DecidableEq β] (f : I → α) {h : α → β} (hh : Function.Injective h) :
    fiberPartition (h ∘ f) = fiberPartition f := by
  rw [fiberPartition_eq_iff]; intro i j; exact hh.eq_iff

/-- **Buneman tree bound**: any collection `P` of partitions of `I` with at least `3` blocks each
satisfying the pairwise Buneman split property satisfies `∑ π ∈ P, (π.card - 2) ≤ card I - 2`. -/
theorem buneman_sum_card_sub_two_le {I : Type u} [Fintype I] [DecidableEq I]
    (P : Finset (Finset (Finset I)))
    (hpart : ∀ π ∈ P, IsPartition π ∧ 3 ≤ π.card)
    (hsplit : ∀ π₁ ∈ P, ∀ π₂ ∈ P, π₁ ≠ π₂ → ∃ B₁ ∈ π₁, ∃ B₂ ∈ π₂, B₁ ∪ B₂ = Finset.univ) :
    ∑ π ∈ P, (π.card - 2) ≤ Fintype.card I - 2 := by
  induction hm : P.card using Nat.strong_induction_on generalizing I P with
  | ind m ih =>
    rcases m with _ | m'
    · rw [Finset.card_eq_zero.mp hm]; simp
    · by_cases hm0 : m' = 0
      · subst hm0; obtain ⟨π, rfl⟩ := Finset.card_eq_one.mp hm
        simpa using Nat.sub_le_sub_right (hpart π (by simp)).1.card_le 2
      · let pairs : Finset (Σ _ : Finset (Finset I), Finset I) := P.sigma id
        have hpairs_ne : pairs.Nonempty := by
          obtain ⟨π, hπ⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by have := (hpart π hπ).2; omega : 0 < π.card)
          exact ⟨⟨π, B⟩, Finset.mem_sigma.mpr ⟨hπ, hB⟩⟩
        obtain ⟨⟨π₀, B₀⟩, hmem₀, hmax₀⟩ :=
          Finset.exists_max_image pairs (fun x ↦ x.2.card) hpairs_ne
        obtain ⟨hπ₀, hB₀⟩ := Finset.mem_sigma.mp hmem₀
        dsimp only [id] at hπ₀ hB₀ hmax₀
        obtain ⟨hpart₀, hcard₀⟩ := hpart π₀ hπ₀
        have hcover : ∀ π ∈ P.erase π₀, ∃ C ∈ π, B₀ ∪ C = Finset.univ := by
          intro π hπ; obtain ⟨hπ_ne, hπ_mem⟩ := Finset.mem_erase.mp hπ
          obtain ⟨A₀, hA₀, C, hC, hAC⟩ := hsplit π₀ hπ₀ π hπ_mem hπ_ne.symm
          have hC_le : C.card ≤ B₀.card := hmax₀ ⟨π, C⟩ (Finset.mem_sigma.mpr ⟨hπ_mem, hC⟩)
          by_cases hAB : A₀ = B₀
          · exact ⟨C, hC, hAB ▸ hAC⟩
          · obtain ⟨D₀, hD₀_mem⟩ := Finset.card_pos.mp (by
              have := Finset.card_erase_of_mem hA₀
              have := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hAB, hB₀⟩)
              omega : 0 < ((π₀.erase A₀).erase B₀).card)
            obtain ⟨hD₀_neB, hD₀_1⟩ := Finset.mem_erase.mp hD₀_mem
            obtain ⟨hD₀_neA, hD₀⟩ := Finset.mem_erase.mp hD₀_1
            have hsub : ∀ E ∈ π₀, E ≠ A₀ → E ⊆ C := fun E hE hEA x hx ↦
              (Finset.mem_union.mp (hAC ▸ Finset.mem_univ x)).resolve_left
                (Finset.disjoint_left.mp (hpart₀.2.1 hE hA₀ hEA) hx)
            have hcard_le := Finset.card_le_card
              (Finset.union_subset (hsub B₀ hB₀ (Ne.symm hAB)) (hsub D₀ hD₀ hD₀_neA))
            have hBD : Disjoint B₀ D₀ := hpart₀.2.1 hB₀ hD₀ hD₀_neB.symm
            rw [Finset.card_union_of_disjoint hBD] at hcard_le
            have := (hpart₀.1 D₀ hD₀).card_pos; omega
        obtain ⟨D₀, hD₀_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB₀]; omega)
        obtain ⟨hD₀_ne, hD₀⟩ := Finset.mem_erase.mp hD₀_mem
        obtain ⟨x₀, hx₀_in⟩ := hpart₀.1 D₀ hD₀
        have hx₀ : x₀ ∉ B₀ := Finset.disjoint_left.mp (hpart₀.2.1 hD₀ hB₀ hD₀_ne) hx₀_in
        let proj : I → Option B₀ := fun i ↦ if hi : i ∈ B₀ then some ⟨i, hi⟩ else none
        have hproj_surj : Function.Surjective proj := fun y ↦ by
          cases y with
          | none => exact ⟨x₀, by simp [proj, hx₀]⟩
          | some b => exact ⟨b.1, by simp [proj, b.2]⟩
        let push : Finset (Finset I) → Finset (Finset (Option B₀)) :=
          fun π ↦ π.image (fun B ↦ B.image proj)
        have hrecover : ∀ π ∈ P.erase π₀, ∀ B ∈ π,
            Finset.univ.filter (fun i ↦ proj i ∈ B.image proj) = B := by
          intro π hπ B hB; obtain ⟨C, hC, hBC⟩ := hcover π hπ
          have hpart_π := (hpart π (Finset.mem_of_mem_erase hπ)).1
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨?_, fun hi ↦ ⟨i, hi, rfl⟩⟩; rintro ⟨j, hjB, hji⟩
          by_cases hi : i ∈ B₀
          · by_cases hj : j ∈ B₀
            · exact (by simpa [proj, hi, hj, Subtype.ext_iff] using hji : j = i) ▸ hjB
            · simp [proj, hi, hj] at hji
          · have hj : j ∉ B₀ := fun hj ↦ by simp [proj, hi, hj] at hji
            exact (hpart_π.eq_of_mem_of_mem hB hC hjB
              ((Finset.mem_union.mp (hBC ▸ Finset.mem_univ j)).resolve_left hj)) ▸
              ((Finset.mem_union.mp (hBC ▸ Finset.mem_univ i)).resolve_left hi)
        have hpush_part : ∀ π ∈ P.erase π₀, IsPartition (push π) ∧ (push π).card = π.card := by
          intro π hπ; have hpart_π := (hpart π (Finset.mem_of_mem_erase hπ)).1
          have hinj : Set.InjOn (fun B : Finset I ↦ B.image proj) (π : Set (Finset I)) :=
            fun B₁ hB₁ B₂ hB₂ heq ↦ by
              dsimp only at heq; rw [← hrecover π hπ B₁ hB₁, ← hrecover π hπ B₂ hB₂, heq]
          refine ⟨⟨?_, ?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
          · intro E hE; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hE
            exact (hpart_π.1 B hB).image proj
          · intro E₁ hE₁ E₂ hE₂ hne
            obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hE₁
            obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hE₂
            change Disjoint _ _; rw [Finset.disjoint_left]; intro y hy₁ hy₂
            dsimp only [id] at hy₁ hy₂; obtain ⟨i, hi₁, rfl⟩ := Finset.mem_image.mp hy₁
            have hi₂ : i ∈ B₂ := by
              rw [← hrecover π hπ B₂ hB₂]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy₂⟩
            exact hne (congrArg _ (hpart_π.eq_of_mem_of_mem hB₁ hB₂ hi₁ hi₂))
          · ext y; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
            obtain ⟨i, rfl⟩ := hproj_surj y; obtain ⟨B, hB, hiB⟩ := hpart_π.exists_mem i
            exact ⟨B.image proj, Finset.mem_image_of_mem _ hB, Finset.mem_image_of_mem proj hiB⟩
        have hpush_inj : Set.InjOn push (P.erase π₀ : Set (Finset (Finset I))) := by
          intro π₁ hπ₁ π₂ hπ₂ heq
          have hrec (π : Finset (Finset I)) (hπ : π ∈ P.erase π₀) :
              (push π).image (fun E ↦ Finset.univ.filter (fun i ↦ proj i ∈ E)) = π := by
            ext B; simp only [Finset.mem_image, push]
            exact ⟨fun ⟨_, ⟨B', hB', rfl⟩, h⟩ ↦ h ▸ (hrecover π hπ B' hB').symm ▸ hB',
              fun hB ↦ ⟨B.image proj, ⟨B, hB, rfl⟩, hrecover π hπ B hB⟩⟩
          rw [← hrec π₁ hπ₁, ← hrec π₂ hπ₂, heq]
        let P' : Finset (Finset (Finset (Option B₀))) := (P.erase π₀).image push
        have hIH := ih P'.card (by
            rw [Finset.card_image_of_injOn hpush_inj, Finset.card_erase_of_mem hπ₀, hm]; omega) P'
          (fun π' hπ' ↦ by
            obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hπ'
            exact ⟨(hpush_part π hπ).1,
              (hpush_part π hπ).2.symm ▸ (hpart π (Finset.mem_of_mem_erase hπ)).2⟩)
          (fun π₁' hπ₁' π₂' hπ₂' hne ↦ by
            obtain ⟨π₁, hπ₁, rfl⟩ := Finset.mem_image.mp hπ₁'
            obtain ⟨π₂, hπ₂, rfl⟩ := Finset.mem_image.mp hπ₂'
            obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := hsplit π₁ (Finset.mem_of_mem_erase hπ₁)
              π₂ (Finset.mem_of_mem_erase hπ₂) (fun h ↦ hne (congrArg push h))
            refine ⟨B₁.image proj, Finset.mem_image_of_mem _ hB₁,
              B₂.image proj, Finset.mem_image_of_mem _ hB₂, ?_⟩
            rw [← Finset.image_union, hB12]; ext y; simpa using hproj_surj y) rfl
        have hsum_eq : ∑ π ∈ P.erase π₀, (π.card - 2) = ∑ π' ∈ P', (π'.card - 2) := by
          rw [Finset.sum_image hpush_inj]
          exact Finset.sum_congr rfl fun π hπ ↦ by rw [(hpush_part π hπ).2]
        have hcard_opt : Fintype.card (Option B₀) = B₀.card + 1 := by
          rw [Fintype.card_option, Fintype.card_coe]
        have := (hpart₀.1 B₀ hB₀).card_pos; have := hpart₀.card_add_card_sub_one_le hB₀
        rw [← Finset.add_sum_erase _ _ hπ₀, hsum_eq]; rw [hcard_opt] at hIH; omega

/-- A subset `S : Finset I` is separated by a partition `π` if every block of `π` meets `S` in at
most one element. -/
def separatedBy {I : Type*} [DecidableEq I] (π : Finset (Finset I)) (S : Finset I) : Prop :=
  ∀ B ∈ π, (S ∩ B).card ≤ 1

/-- Definitional unfolding of `separatedBy`. -/
theorem separatedBy_def {I : Type*} [DecidableEq I] (π : Finset (Finset I)) (S : Finset I) :
    separatedBy π S ↔ ∀ B ∈ π, (S ∩ B).card ≤ 1 := Iff.rfl

instance instDecidableSeparatedBy {I : Type*} [DecidableEq I]
    (π : Finset (Finset I)) (S : Finset I) : Decidable (separatedBy π S) :=
  inferInstanceAs (Decidable (∀ B ∈ π, (S ∩ B).card ≤ 1))

/-- The subfamily of elements of `U'` separated by a partition `π`. -/
def separatedSubset {I : Type*} [DecidableEq I] (U' π : Finset (Finset I)) : Finset (Finset I) :=
  U'.filter (separatedBy π)

/-- Definitional unfolding of `separatedSubset`. -/
theorem separatedSubset_def {I : Type*} [DecidableEq I] (U' π : Finset (Finset I)) :
    separatedSubset U' π = U'.filter (separatedBy π) := rfl

/-- Membership characterization for `separatedSubset`. -/
@[simp, grind =]
theorem mem_separatedSubset_iff {I : Type*} [DecidableEq I] {U' π : Finset (Finset I)}
    {S : Finset I} : S ∈ separatedSubset U' π ↔ S ∈ U' ∧ separatedBy π S := by
  simp [separatedSubset]

end FinitePartitions

/-! ### 4. Residue partition trees and the Buneman split property -/

section PartitionTree

/-- The residue partition of `I` determined by normalizing `(p a, p b, p c)` to `(0, 1, ∞)`. -/
noncomputable def pointPartition {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) (a b c : I) : Finset (Finset I) :=
  fiberPartition (fun i ↦ hahnRes (OnePoint.crossRatio (p a) (p b) (p c) (p i)))

/-- Definitional unfolding of `pointPartition`. -/
theorem pointPartition_def {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) (a b c : I) : pointPartition p a b c =
      fiberPartition (fun i ↦ hahnRes (OnePoint.crossRatio (p a) (p b) (p c) (p i))) := rfl

/-- Every `pointPartition p a b c` is a partition of `I`. -/
theorem isPartition_pointPartition {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) (a b c : I) : IsPartition (pointPartition p a b c) :=
  isPartition_fiberPartition _

/-- If `g : PGL(2, HahnSeries ℚ ℂ)` separates the residues of `p a`, `p b`, `p c`, then
`pointPartition p a b c` coincides with the residue fiber partition of `g • p`. -/
theorem pointPartition_eq_fiberPartition_of_pairwise_ne {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) (g : PGL(2, HahnSeries ℚ ℂ)) {a b c : I}
    (hab : hahnRes (g • p a) ≠ hahnRes (g • p b)) (hac : hahnRes (g • p a) ≠ hahnRes (g • p c))
    (hbc : hahnRes (g • p b) ≠ hahnRes (g • p c)) :
    pointPartition p a b c = fiberPartition (fun i ↦ hahnRes (g • p i)) := by
  have heq : (fun i ↦ hahnRes (OnePoint.crossRatio (p a) (p b) (p c) (p i))) =
      (OnePoint.crossRatio (hahnRes (g • p a)) (hahnRes (g • p b)) (hahnRes (g • p c))) ∘
        (fun i ↦ hahnRes (g • p i)) := by
    ext i; simp only [Function.comp_apply]
    rw [← OnePoint.crossRatio_smul g, hahnRes_crossRatio_of_pairwise_ne hab hac hbc]
  rw [pointPartition, heq]
  exact fiberPartition_comp_of_injective _ (OnePoint.crossRatio_bijective ⟨hab, hac, hbc⟩).injective

/-- The finite collection of all residue partitions `pointPartition p a b c` over triples of
pairwise distinct indices `a, b, c : I`. -/
noncomputable def partitionTree {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) : Finset (Finset (Finset I)) :=
  ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter
    (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).image
    (fun t ↦ pointPartition p t.1 t.2.1 t.2.2)

/-- Definitional unfolding of `partitionTree`. -/
theorem partitionTree_def {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) :
    partitionTree p = ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter
      (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).image
      (fun t ↦ pointPartition p t.1 t.2.1 t.2.2) := rfl

/-- Membership characterization for `partitionTree`. -/
theorem mem_partitionTree_iff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → OnePoint (HahnSeries ℚ ℂ)) {π : Finset (Finset I)} :
    π ∈ partitionTree p ↔
      ∃ a b c : I, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ π = pointPartition p a b c := by
  simp only [partitionTree, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨a, b, c, ⟨h1, h2, h3⟩, h⟩ ↦ ⟨a, b, c, h1, h2, h3, h.symm⟩,
    fun ⟨a, b, c, h1, h2, h3, h⟩ ↦ ⟨a, b, c, ⟨h1, h2, h3⟩, h.symm⟩⟩

/-- Every member of `partitionTree p` is a partition of `I`. -/
theorem isPartition_of_mem_partitionTree {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} {π : Finset (Finset I)} (hπ : π ∈ partitionTree p) :
    IsPartition π := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := (mem_partitionTree_iff p).mp hπ
  exact isPartition_pointPartition p a b c

/-- For injective `p`, every partition in `partitionTree p` has at least `3` blocks. -/
theorem three_le_card_of_mem_partitionTree {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} (hp : Function.Injective p)
    {π : Finset (Finset I)} (hπ : π ∈ partitionTree p) : 3 ≤ π.card := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := (mem_partitionTree_iff p).mp hπ
  rw [pointPartition, card_fiberPartition_eq]
  set f : I → OnePoint ℂ := fun i ↦ hahnRes (OnePoint.crossRatio (p a) (p b) (p c) (p i))
  have hsub : ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ)) ⊆
      Finset.univ.image f := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by
        simp [f, OnePoint.crossRatio_fourth_eq_first (hp.ne hab) (hp.ne hac) (hp.ne hbc)]⟩
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by
        simp [f, OnePoint.crossRatio_fourth_eq_second (hp.ne hab) (hp.ne hac) (hp.ne hbc)]⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, by simp [f]⟩
  have h3 : ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ)).card = 3 :=
    by rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
  exact h3 ▸ Finset.card_le_card hsub

private lemma pointPartition_eq_fiberPartition_pgl {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} (hp : Function.Injective p)
    {π : Finset (Finset I)} (hπ : π ∈ partitionTree p) :
    ∃ g : PGL(2, HahnSeries ℚ ℂ), π = fiberPartition (fun i ↦ hahnRes (g • p i)) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := (mem_partitionTree_iff p).mp hπ
  obtain ⟨g, ha, hb, hc⟩ :=
    OnePoint.exists_pgl_smul_eq_zero_one_infty (hp.ne hab) (hp.ne hac) (hp.ne hbc)
  exact ⟨g, by rw [pointPartition]; congr 1; ext i; rw [OnePoint.crossRatio_eq_smul (p i) ha hb hc]⟩

private lemma buneman_split_dir {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} (hp : Function.Injective p)
    (g₁ g₂ : PGL(2, HahnSeries ℚ ℂ))
    (hcard₁ : 3 ≤ (fiberPartition (fun i ↦ hahnRes (g₁ • p i))).card) {u v : I}
    (h1 : hahnRes (g₁ • p u) = hahnRes (g₁ • p v))
    (h2 : hahnRes (g₂ • p u) ≠ hahnRes (g₂ • p v)) :
    ∃ B₁ ∈ fiberPartition (fun i ↦ hahnRes (g₁ • p i)),
      ∃ B₂ ∈ fiberPartition (fun i ↦ hahnRes (g₂ • p i)), B₁ ∪ B₂ = Finset.univ := by
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  set f₁ : I → OnePoint ℂ := fun i ↦ hahnRes (g₁ • p i)
  set f₂ : I → OnePoint ℂ := fun i ↦ hahnRes (g₂ • p i)
  have h1' : f₁ u = f₁ v := h1; have hpart₁ := isPartition_fiberPartition f₁
  set B₁ : Finset I := Finset.univ.filter (fun i ↦ f₁ i = f₁ u)
  have hB₁ : B₁ ∈ fiberPartition f₁ := (mem_fiberPartition_iff f₁).mpr ⟨u, rfl⟩
  have huv : u ≠ v := fun h ↦ h2 (congrArg f₂ h)
  have hsep : ∀ {c d : I}, f₁ c ≠ f₁ u → f₁ d ≠ f₁ u → f₁ c ≠ f₁ d → f₂ c = f₂ d :=
    fun {c d} hcu hdu hcd ↦ by
      have hres : hahnRes (OnePoint.crossRatio (p u) (p c) (p d) (p v)) = (0 : ℂ) := by
        rw [← OnePoint.crossRatio_smul g₁, hahnRes_crossRatio_of_pairwise_ne hcu.symm hdu.symm hcd]
        change OnePoint.crossRatio (f₁ u) (f₁ c) (f₁ d) (f₁ v) = (0 : ℂ)
        rw [← h1']; exact OnePoint.crossRatio_fourth_eq_first hcu.symm hdu.symm hcd
      exact (ultrametric_separation (hp.ne huv)
        (hp.ne fun h ↦ hcu (congrArg f₁ h.symm)) (hp.ne fun h ↦ hdu (congrArg f₁ h.symm))
        (hp.ne fun h ↦ hcu (h1'.trans (congrArg f₁ h)).symm)
        (hp.ne fun h ↦ hdu (h1'.trans (congrArg f₁ h)).symm)
        (hp.ne fun h ↦ hcd (congrArg f₁ h)) hres g₂).resolve_left h2
  have hconst : ∀ {c d : I}, c ∉ B₁ → d ∉ B₁ → f₂ c = f₂ d := fun {c d} hc hd ↦ by
    have hcu : f₁ c ≠ f₁ u := by simpa [B₁] using hc
    have hdu : f₁ d ≠ f₁ u := by simpa [B₁] using hd
    by_cases hcd : f₁ c = f₁ d
    · set Bc : Finset I := Finset.univ.filter (fun i ↦ f₁ i = f₁ c)
      have hBc : Bc ∈ fiberPartition f₁ := (mem_fiberPartition_iff f₁).mpr ⟨c, rfl⟩
      have hBc_ne : Bc ≠ B₁ := fun h ↦
        hcu (by have : c ∈ B₁ := h ▸ (by simp [Bc]); simpa [B₁] using this)
      obtain ⟨E, hE_mem⟩ := Finset.card_pos.mp (by
        have := Finset.card_erase_of_mem hB₁
        have := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hBc_ne, hBc⟩)
        omega : 0 < (((fiberPartition f₁).erase B₁).erase Bc).card)
      obtain ⟨hE_neBc, hE_1⟩ := Finset.mem_erase.mp hE_mem
      obtain ⟨hE_neB₁, hE⟩ := Finset.mem_erase.mp hE_1
      obtain ⟨e, he⟩ := hpart₁.1 E hE
      have heu : f₁ e ≠ f₁ u :=
        fun h ↦ hE_neB₁ (hpart₁.eq_of_mem_of_mem hE hB₁ he (by simp [B₁, h]))
      have hec : f₁ e ≠ f₁ c :=
        fun h ↦ hE_neBc (hpart₁.eq_of_mem_of_mem hE hBc he (by simp [Bc, h]))
      exact (hsep hcu heu hec.symm).trans (hsep hdu heu (hcd ▸ hec).symm).symm
    · exact hsep hcu hdu hcd
  obtain ⟨C₀, hC₀_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB₁]; omega)
  obtain ⟨hC₀_ne, hC₀⟩ := Finset.mem_erase.mp hC₀_mem
  obtain ⟨c₀, hc₀_in⟩ := hpart₁.1 C₀ hC₀
  have hc₀ : c₀ ∉ B₁ := Finset.disjoint_left.mp (hpart₁.2.1 hC₀ hB₁ hC₀_ne) hc₀_in
  refine ⟨B₁, hB₁, Finset.univ.filter (fun i ↦ f₂ i = f₂ c₀),
    (mem_fiberPartition_iff f₂).mpr ⟨c₀, rfl⟩, ?_⟩
  ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hi : i ∈ B₁
  · exact Or.inl hi
  · exact Or.inr (by simp [hconst hi hc₀])

/-- **Buneman split property**: any two distinct partitions in `partitionTree p` admit blocks whose
union is `Finset.univ`. -/
theorem buneman_split {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} (hp : Function.Injective p)
    {π₁ π₂ : Finset (Finset I)} (hπ₁ : π₁ ∈ partitionTree p) (hπ₂ : π₂ ∈ partitionTree p)
    (hne : π₁ ≠ π₂) : ∃ B₁ ∈ π₁, ∃ B₂ ∈ π₂, B₁ ∪ B₂ = Finset.univ := by
  have hcard₁ := three_le_card_of_mem_partitionTree hp hπ₁
  have hcard₂ := three_le_card_of_mem_partitionTree hp hπ₂
  obtain ⟨g₁, rfl⟩ := pointPartition_eq_fiberPartition_pgl hp hπ₁
  obtain ⟨g₂, rfl⟩ := pointPartition_eq_fiberPartition_pgl hp hπ₂
  rw [ne_eq, fiberPartition_eq_iff] at hne; push Not at hne
  obtain ⟨u, v, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hne
  · exact buneman_split_dir hp g₁ g₂ hcard₁ h1 h2
  · obtain ⟨B₂, hB₂, B₁, hB₁, hU⟩ := buneman_split_dir hp g₂ g₁ hcard₂ h2 h1
    exact ⟨B₁, hB₁, B₂, hB₂, by rwa [Finset.union_comm]⟩

/-- Distinct partitions in `partitionTree p` separate disjoint collections of `4`-element
subsets. -/
theorem disjoint_separatedSubset_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} (hp : Function.Injective p)
    {π₁ π₂ : Finset (Finset I)} (hπ₁ : π₁ ∈ partitionTree p) (hπ₂ : π₂ ∈ partitionTree p)
    (hne : π₁ ≠ π₂) {U' : Finset (Finset I)} (hU' : ∀ S ∈ U', S.card = 4) :
    Disjoint (separatedSubset U' π₁) (separatedSubset U' π₂) := by
  rw [Finset.disjoint_left]; intro S hS₁ hS₂
  obtain ⟨hSU, hsep₁⟩ := mem_separatedSubset_iff.mp hS₁
  obtain ⟨-, hsep₂⟩ := mem_separatedSubset_iff.mp hS₂
  obtain ⟨B₁, hB₁, B₂, hB₂, hU⟩ := buneman_split hp hπ₁ hπ₂ hne
  have hcard : S.card ≤ (S ∩ B₁).card + (S ∩ B₂).card :=
    calc S.card = ((S ∩ B₁) ∪ (S ∩ B₂)).card := by
          rw [← Finset.inter_union_distrib_left, hU, Finset.inter_univ]
      _ ≤ (S ∩ B₁).card + (S ∩ B₂).card := Finset.card_union_le _ _
  have := hsep₁ B₁ hB₁; have := hsep₂ B₂ hB₂; have := hU' S hSU; omega

end PartitionTree

/-! ### 5. Two-component specialization collapse theorem -/

section SpecializationCollapse

private lemma fiberPartition_card_le_compl_add_one {I α : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq α] (f : I → α) {B₀ : Finset I} (hB₀ : B₀ ∈ fiberPartition f) :
    (fiberPartition f).card ≤ B₀ᶜ.card + 1 := by
  have := (isPartition_fiberPartition f).card_add_card_sub_one_le hB₀
  have : B₀.card + B₀ᶜ.card = Fintype.card I := by
    rw [Finset.card_compl]; have := Finset.card_le_univ B₀; omega
  omega
private lemma fiberPartition_card_eq_iff_injOn_compl {I α : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq α] (f : I → α) {B₀ : Finset I} (hB₀ : B₀ ∈ fiberPartition f)
    (hcard : (fiberPartition f).card = B₀ᶜ.card + 1) :
    (∀ B ∈ (fiberPartition f).erase B₀, B.card = 1) ∧ Set.InjOn f (B₀ᶜ : Set I) := by
  have hpart := isPartition_fiberPartition f
  have hcompl : B₀.card + B₀ᶜ.card = Fintype.card I := by
    rw [Finset.card_compl]; have := Finset.card_le_univ B₀; omega
  have hsum : ∑ B ∈ (fiberPartition f).erase B₀, B.card = B₀ᶜ.card := by
    have hs := hpart.sum_card; rw [← Finset.add_sum_erase _ _ hB₀] at hs; omega
  have herase_card : ((fiberPartition f).erase B₀).card = B₀ᶜ.card := by
    rw [Finset.card_erase_of_mem hB₀]; omega
  have hall_one : ∀ B ∈ (fiberPartition f).erase B₀, B.card = 1 := fun B hB ↦ by
    by_contra hne
    have := (hpart.1 B (Finset.mem_of_mem_erase hB)).card_pos
    have : (((fiberPartition f).erase B₀).erase B).card ≤
        ∑ C ∈ ((fiberPartition f).erase B₀).erase B, C.card :=
      calc (((fiberPartition f).erase B₀).erase B).card
          = ∑ _C ∈ ((fiberPartition f).erase B₀).erase B, 1 := by simp
        _ ≤ ∑ C ∈ ((fiberPartition f).erase B₀).erase B, C.card := Finset.sum_le_sum fun C hC ↦
            (hpart.1 C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))).card_pos
    have := Finset.add_sum_erase ((fiberPartition f).erase B₀) Finset.card hB
    have := Finset.card_erase_of_mem hB; omega
  refine ⟨hall_one, fun x hx y _ hxy ↦ ?_⟩
  have hx' : x ∉ B₀ := hx; set Bx : Finset I := Finset.univ.filter (fun i ↦ f i = f x)
  have hBx_ne : Bx ≠ B₀ := fun h ↦ hx' (h ▸ (by simp [Bx]))
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
    (hall_one Bx (Finset.mem_erase.mpr ⟨hBx_ne, (mem_fiberPartition_iff f).mpr ⟨x, rfl⟩⟩))
  have hxBx : x ∈ Bx := by simp [Bx]
  have hyBx : y ∈ Bx := by simp [Bx, hxy.symm]
  rw [hz, Finset.mem_singleton] at hxBx hyBx; exact hxBx.trans hyBx.symm
private lemma card_inter_add_compl {I : Type*} [Fintype I] [DecidableEq I] (S A : Finset I) :
    (S ∩ A).card + (S ∩ Aᶜ).card = S.card := by
  rw [← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right),
    ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
private lemma separatedSubset_eq_filter_of_singleton_others {I : Type*} [Fintype I] [DecidableEq I]
    {U' : Finset (Finset I)} (hU4 : ∀ S ∈ U', S.card = 4) {π : Finset (Finset I)} {B₀ : Finset I}
    (hB₀ : B₀ ∈ π) (hsing : ∀ B ∈ π.erase B₀, B.card = 1) :
    separatedSubset U' π = U'.filter (fun S ↦ 3 ≤ (S ∩ B₀ᶜ).card) := by
  ext S; simp only [mem_separatedSubset_iff, Finset.mem_filter]
  refine and_congr_right fun hS ↦ ?_
  have := (card_inter_add_compl S B₀).trans (hU4 S hS)
  refine ⟨fun hsep ↦ by have := hsep B₀ hB₀; omega, fun h3 B hB ↦ ?_⟩
  by_cases heq : B = B₀
  · subst heq; omega
  · exact (Finset.card_le_card Finset.inter_subset_right).trans
      (hsing B (Finset.mem_erase.mpr ⟨heq, hB⟩)).le

/-- **Two-component specialization collapse theorem**: if `p : I → OnePoint (HahnSeries ℚ ℂ)`
normalizes `{i₁, i₂, i₃, i₄} ∈ U` to `(0, t, 1, ∞)` (`t = HahnSeries.single 1 1`), every other
`S ∈ U \ {S₁}` has cross ratio specializing into `ℂ \ {0, 1}`, and each `π ∈ partitionTree p`
separates at most `π.card - 3` subsets of `U \ {S₁}`, then `partitionTree p` collapses to
`{π_top, π_bot}`, the zero-residue fiber `A₁` splits `I` into `A₁ ⊔ A₂` avoiding `2`-intersections
with every `S ∈ U \ {S₁}`, the `≥ 3`-intersection counts equal `A₁.card - 2` and `A₂.card - 2`,
and the residues on both components are injective and well-scaled. -/
theorem ultrametric_specialization_dichotomy
    {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → OnePoint (HahnSeries ℚ ℂ)} (hp : Function.Injective p)
    {i₁ i₂ i₃ i₄ : I} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hp1 : p i₁ = ((0 : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)))
    (hp2 : p i₂ = ((HahnSeries.single (1 : ℚ) (1 : ℂ) : HahnSeries ℚ ℂ) :
      OnePoint (HahnSeries ℚ ℂ)))
    (hp3 : p i₃ = ((1 : HahnSeries ℚ ℂ) : OnePoint (HahnSeries ℚ ℂ)))
    (hp4 : p i₄ = ∞)
    {U : Finset (Finset I)} (hU_card : U.card + 3 = Fintype.card I)
    (hU_four : ∀ S ∈ U, S.card = 4) (hS1_mem : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U)
    (hU_res : ∀ S ∈ U.erase ({i₁, i₂, i₃, i₄} : Finset I), ∀ e : Fin 4 ≃ S,
      ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧
        hahnRes (OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3))) =
          (z : OnePoint ℂ))
    (hU_bound : ∀ π ∈ partitionTree p,
      (separatedSubset (U.erase ({i₁, i₂, i₃, i₄} : Finset I)) π).card ≤ π.card - 3) :
    let S₁ : Finset I := {i₁, i₂, i₃, i₄}
    let U' : Finset (Finset I) := U.erase S₁
    let π_top : Finset (Finset I) := pointPartition p i₁ i₃ i₄
    let π_bot : Finset (Finset I) := pointPartition p i₁ i₂ i₄
    let A₁ : Finset I := Finset.univ.filter (fun i ↦ hahnRes (p i) = (0 : ℂ))
    let A₂ : Finset I := A₁ᶜ
    (partitionTree p = {π_top, π_bot} ∧ π_top ≠ π_bot) ∧
    (i₁ ∈ A₁ ∧ i₂ ∈ A₁ ∧ i₃ ∈ A₂ ∧ i₄ ∈ A₂) ∧
    (∀ S ∈ U', (S ∩ A₁).card ≠ 2) ∧
    ((U'.filter (fun S ↦ 3 ≤ (S ∩ A₁).card)).card = A₁.card - 2 ∧
      (U'.filter (fun S ↦ 3 ≤ (S ∩ A₂).card)).card = A₂.card - 2 ∧
      separatedSubset U' π_bot = U'.filter (fun S ↦ 3 ≤ (S ∩ A₁).card) ∧
      separatedSubset U' π_top = U'.filter (fun S ↦ 3 ≤ (S ∩ A₂).card)) ∧
    ((∀ j ∈ A₂, j ≠ i₄ →
        ∃ x : HahnSeries ℚ ℂ, p j = (x : OnePoint (HahnSeries ℚ ℂ)) ∧
          0 ≤ x.orderTop ∧ x.coeff 0 ≠ 0) ∧
      Set.InjOn (hahnRes ∘ p) (A₂ : Set I)) ∧
    ((∀ i ∈ A₁,
        ∃ u : HahnSeries ℚ ℂ,
          p i = ((HahnSeries.single (1 : ℚ) (1 : ℂ) * u : HahnSeries ℚ ℂ) :
            OnePoint (HahnSeries ℚ ℂ)) ∧
          0 ≤ u.orderTop ∧ (i ≠ i₁ → u.coeff 0 ≠ 0)) ∧
      Set.InjOn (fun i ↦ hahnRes (OnePoint.crossRatio (p i₁) (p i₂) (p i₄) (p i)))
        (A₁ : Set I)) := by
  intro S₁ U' π_top π_bot A₁ A₂
  set t : HahnSeries ℚ ℂ := HahnSeries.single (1 : ℚ) (1 : ℂ)
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ht_inv : t⁻¹ = HahnSeries.single (-1 : ℚ) (1 : ℂ) :=
    (eq_inv_of_mul_eq_one_left (by simp [t, HahnSeries.single_mul_single] :
      HahnSeries.single (-1 : ℚ) (1 : ℂ) * t = 1)).symm
  have hπ_top_eq : π_top = fiberPartition (fun i ↦ hahnRes (p i)) := by
    rw [show π_top = pointPartition p i₁ i₃ i₄ from rfl, pointPartition]
    congr 1; ext i; rw [hp1, hp3, hp4, OnePoint.crossRatio_zero_one_infty]
  set f_bot : I → OnePoint ℂ := fun i ↦ hahnRes (OnePoint.crossRatio (p i₁) (p i₂) (p i₄) (p i))
  have hπ_bot_eq : π_bot = fiberPartition f_bot := rfl
  have hr1 : hahnRes (p i₁) = (0 : ℂ) := by rw [hp1, hahnRes_zero]
  have hr2 : hahnRes (p i₂) = (0 : ℂ) := by rw [hp2, hahnRes_single_pos zero_lt_one]
  have hr3 : hahnRes (p i₃) = (1 : ℂ) := by rw [hp3, hahnRes_one]
  have hr4 : hahnRes (p i₄) = ∞ := by rw [hp4, hahnRes_infty]
  have hi1_A1 : i₁ ∈ A₁ := by simp [A₁, hr1]
  have hi2_A1 : i₂ ∈ A₁ := by simp [A₁, hr2]
  have hi3_A2 : i₃ ∈ A₂ := by simp [A₂, A₁, hr3]
  have hi4_A2 : i₄ ∈ A₂ := by simp [A₂, A₁, hr4]
  have hfb1 : f_bot i₁ = (0 : ℂ) := by
    simp [f_bot, OnePoint.crossRatio_fourth_eq_first (hp.ne h12) (hp.ne h14) (hp.ne h24)]
  have hfb2 : f_bot i₂ = (1 : ℂ) := by
    simp [f_bot, OnePoint.crossRatio_fourth_eq_second (hp.ne h12) (hp.ne h14) (hp.ne h24)]
  have hfb4 : f_bot i₄ = ∞ := by simp [f_bot]
  have hπ_top_mem : π_top ∈ partitionTree p :=
    (mem_partitionTree_iff p).mpr ⟨i₁, i₃, i₄, h13, h14, h34, rfl⟩
  have hπ_bot_mem : π_bot ∈ partitionTree p :=
    (mem_partitionTree_iff p).mpr ⟨i₁, i₂, i₄, h12, h14, h24, rfl⟩
  have hπ_ne : π_top ≠ π_bot := fun heq ↦ by
    rw [hπ_top_eq, hπ_bot_eq, fiberPartition_eq_iff] at heq
    have h12_bot := (heq i₁ i₂).mp (hr1.trans hr2.symm)
    rw [hfb1, hfb2] at h12_bot; exact zero_ne_one (OnePoint.coe_eq_coe.mp h12_bot)
  have hU'_four : ∀ S ∈ U', S.card = 4 := fun S hS ↦ hU_four S (Finset.mem_of_mem_erase hS)
  have hU'_cover : U' ⊆ (partitionTree p).biUnion (separatedSubset U') := fun S hS ↦ by
    let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hU'_four S hS)).symm
    obtain ⟨z, hz0, hz1, hz_res⟩ := hU_res S hS e
    have he_inj : Function.Injective (fun k : Fin 4 ↦ (e k).1) :=
      Subtype.val_injective.comp e.injective
    have h01 := he_inj.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := he_inj.ne (by decide : (0 : Fin 4) ≠ 2)
    have h12' := he_inj.ne (by decide : (1 : Fin 4) ≠ 2)
    refine Finset.mem_biUnion.mpr ⟨pointPartition p (e 0) (e 1) (e 2),
      (mem_partitionTree_iff p).mpr ⟨e 0, e 1, e 2, h01, h02, h12', rfl⟩,
      mem_separatedSubset_iff.mpr ⟨hS, ?_⟩⟩
    set f : I → OnePoint ℂ :=
      fun i ↦ hahnRes (OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p i))
    have hval : ∀ k : Fin 4, f (e k) = ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞, (z : ℂ)] k := by
      intro k; fin_cases k
      · simp [f, OnePoint.crossRatio_fourth_eq_first (hp.ne h01) (hp.ne h02) (hp.ne h12')]
      · simp [f, OnePoint.crossRatio_fourth_eq_second (hp.ne h01) (hp.ne h02) (hp.ne h12')]
      · simp [f]
      · exact hz_res
    intro B hB; obtain ⟨_, rfl⟩ := (mem_fiberPartition_iff f).mp hB
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx; obtain ⟨hyS, hyB⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxB hyB
    obtain ⟨kx, hkx⟩ := e.surjective ⟨x, hxS⟩; obtain ⟨ky, hky⟩ := e.surjective ⟨y, hyS⟩
    have hxy : f (e kx) = f (e ky) := by
      rw [show (e kx).1 = x by rw [hkx], show (e ky).1 = y by rw [hky]]; exact hxB.trans hyB.symm
    rw [hval kx, hval ky] at hxy
    have hkeq : kx = ky := by
      fin_cases kx <;> fin_cases ky <;> simp [hz0, hz1, hz0.symm, hz1.symm] at hxy ⊢
    calc x = (e kx).1 := by rw [hkx]
      _ = (e ky).1 := by rw [hkeq]
      _ = y := by rw [hky]
  have hU'_sum : U'.card = ∑ π ∈ partitionTree p, (separatedSubset U' π).card := by
    conv_lhs => rw [Finset.Subset.antisymm hU'_cover
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)]
    exact Finset.card_biUnion fun π₁ hπ₁ π₂ hπ₂ hne ↦
      disjoint_separatedSubset_of_ne hp hπ₁ hπ₂ hne hU'_four
  have h4_le_I : 4 ≤ Fintype.card I := (hU_four S₁ hS1_mem) ▸ Finset.card_le_univ S₁
  have hU'_card : U'.card = Fintype.card I - 4 := by
    have : U'.card = U.card - 1 := Finset.card_erase_of_mem hS1_mem; omega
  have htree_bound : ∑ π ∈ partitionTree p, (π.card - 2) ≤ Fintype.card I - 2 :=
    buneman_sum_card_sub_two_le (partitionTree p)
      (fun π hπ ↦ ⟨isPartition_of_mem_partitionTree hπ, three_le_card_of_mem_partitionTree hp hπ⟩)
      (fun π₁ hπ₁ π₂ hπ₂ hne ↦ buneman_split hp hπ₁ hπ₂ hne)
  have : (∑ π ∈ partitionTree p, (π.card - 3)) + (partitionTree p).card =
      ∑ π ∈ partitionTree p, (π.card - 2) :=
    calc (∑ π ∈ partitionTree p, (π.card - 3)) + (partitionTree p).card
        = ∑ π ∈ partitionTree p, ((π.card - 3) + 1) := by rw [Finset.sum_add_distrib]; simp
      _ = ∑ π ∈ partitionTree p, (π.card - 2) := Finset.sum_congr rfl fun π hπ ↦ by
          have := three_le_card_of_mem_partitionTree hp hπ; omega
  have : ∑ π ∈ partitionTree p, (separatedSubset U' π).card ≤
      ∑ π ∈ partitionTree p, (π.card - 3) := Finset.sum_le_sum fun π hπ ↦ hU_bound π hπ
  have hpair_sub : ({π_top, π_bot} : Finset (Finset (Finset I))) ⊆ partitionTree p := fun π hπ ↦ by
    rcases Finset.mem_insert.mp hπ with rfl | hπ
    · exact hπ_top_mem
    · exact (Finset.mem_singleton.mp hπ) ▸ hπ_bot_mem
  have : 2 ≤ (partitionTree p).card := by
    simpa [Finset.card_pair hπ_ne] using Finset.card_le_card hpair_sub
  have htree_eq : partitionTree p = {π_top, π_bot} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hπ_ne]; omega)).symm
  have : (separatedSubset U' π_top).card ≤ π_top.card - 3 := hU_bound π_top hπ_top_mem
  have : (separatedSubset U' π_bot).card ≤ π_bot.card - 3 := hU_bound π_bot hπ_bot_mem
  have := three_le_card_of_mem_partitionTree hp hπ_top_mem
  have := three_le_card_of_mem_partitionTree hp hπ_bot_mem
  rw [htree_eq, Finset.sum_pair hπ_ne] at hU'_sum htree_bound
  have hsep_top_eq : (separatedSubset U' π_top).card = π_top.card - 3 := by omega
  have hsep_bot_eq : (separatedSubset U' π_bot).card = π_bot.card - 3 := by omega
  have hA1_mem_top : A₁ ∈ π_top := hπ_top_eq ▸
    (mem_fiberPartition_iff (fun i ↦ hahnRes (p i))).mpr ⟨i₁, by simp [A₁, hr1]⟩
  have : π_top.card ≤ A₂.card + 1 := hπ_top_eq ▸
    fiberPartition_card_le_compl_add_one (fun i ↦ hahnRes (p i)) (hπ_top_eq ▸ hA1_mem_top)
  set B_inf : Finset I := Finset.univ.filter (fun i ↦ f_bot i = ∞)
  have hB_inf_mem_bot : B_inf ∈ π_bot :=
    (mem_fiberPartition_iff f_bot).mpr ⟨i₄, by simp [B_inf, hfb4]⟩
  have hA2_sub_Binf : A₂ ⊆ B_inf := fun i hi ↦ by
    simp only [A₂, A₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [B_inf, Finset.mem_filter, Finset.mem_univ, true_and, f_bot, hp1, hp2, hp4]
    cases hpi : p i with
    | infty => simp
    | coe x =>
      rw [OnePoint.crossRatio_coe_coe_infty_coe ht_ne.symm, sub_zero, sub_zero]
      have hx_le : x.orderTop ≤ 0 := by
        by_contra hlt; exact hi (by rw [hpi]; exact hahnRes_eq_zero_iff.mpr (lt_of_not_ge hlt))
      refine hahnRes_coe_of_neg ?_
      rw [div_eq_mul_inv, HahnSeries.orderTop_mul, ht_inv, HahnSeries.orderTop_single one_ne_zero]
      exact lt_of_le_of_lt (add_le_add hx_le le_rfl)
        (by rw [zero_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; norm_num)
  have : B_infᶜ.card ≤ A₁.card :=
    Finset.card_le_card (by rw [← compl_compl A₁]; exact Finset.compl_subset_compl.mpr hA2_sub_Binf)
  have : π_bot.card ≤ B_infᶜ.card + 1 :=
    hπ_bot_eq ▸ fiberPartition_card_le_compl_add_one f_bot hB_inf_mem_bot
  have : A₁.card + A₂.card = Fintype.card I := by
    rw [Finset.card_compl]; have := Finset.card_le_univ A₁; omega
  have htop_card_eq : π_top.card = A₂.card + 1 := by omega
  have hbot_card_eq : π_bot.card = A₁.card + 1 := by omega
  have hBinf_eq_A2 : B_inf = A₂ := by
    have : B_inf.card + B_infᶜ.card = Fintype.card I := by
      rw [Finset.card_compl]; have := Finset.card_le_univ B_inf; omega
    exact (Finset.eq_of_subset_of_card_le hA2_sub_Binf (by omega)).symm
  obtain ⟨htop_sing, hinj_A2_raw⟩ := fiberPartition_card_eq_iff_injOn_compl
    (fun i ↦ hahnRes (p i)) (hπ_top_eq ▸ hA1_mem_top) (hπ_top_eq ▸ htop_card_eq)
  have hinj_A2 : Set.InjOn (hahnRes ∘ p) (A₂ : Set I) := by
    rw [show (A₂ : Set I) = (A₁ : Set I)ᶜ by simp [A₂, Finset.coe_compl]]; exact hinj_A2_raw
  have hA2_mem_bot : A₂ ∈ π_bot := hBinf_eq_A2 ▸ hB_inf_mem_bot
  obtain ⟨hbot_sing, hinj_A1_raw⟩ := fiberPartition_card_eq_iff_injOn_compl
    f_bot hA2_mem_bot (by rw [compl_compl]; exact hbot_card_eq)
  have hinj_A1 : Set.InjOn f_bot (A₁ : Set I) := by simpa [A₂, Finset.coe_compl] using hinj_A1_raw
  have hsep_top_set : separatedSubset U' π_top = U'.filter (fun S ↦ 3 ≤ (S ∩ A₂).card) :=
    separatedSubset_eq_filter_of_singleton_others hU'_four hA1_mem_top
      (fun B hB ↦ htop_sing B (hπ_top_eq ▸ hB))
  have hsep_bot_set : separatedSubset U' π_bot = U'.filter (fun S ↦ 3 ≤ (S ∩ A₁).card) := by
    simpa [A₂, compl_compl] using
      separatedSubset_eq_filter_of_singleton_others hU'_four hA2_mem_bot hbot_sing
  have hno_two : ∀ S ∈ U', (S ∩ A₁).card ≠ 2 := fun S hS ↦ by
    have hSA : (S ∩ A₁).card + (S ∩ A₂).card = 4 :=
      (card_inter_add_compl S A₁).trans (hU'_four S hS)
    have hmem := hU'_cover hS
    rw [htree_eq, Finset.biUnion_insert, Finset.singleton_biUnion, hsep_top_set,
      hsep_bot_set] at hmem
    rcases Finset.mem_union.mp hmem with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hcoord_A2 : ∀ j ∈ A₂, j ≠ i₄ → ∃ x : HahnSeries ℚ ℂ,
      p j = (x : OnePoint (HahnSeries ℚ ℂ)) ∧ 0 ≤ x.orderTop ∧ x.coeff 0 ≠ 0 := fun j hj hj4 ↦ by
    have hne_inf : hahnRes (p j) ≠ ∞ := fun heq ↦
      hj4 (hinj_A2 hj hi4_A2 (by simpa [Function.comp_apply, hr4] using heq))
    have hne_zero : hahnRes (p j) ≠ (0 : ℂ) := by simpa [A₂, A₁] using hj
    cases hpj : p j with
    | infty => exact absurd (by rw [hpj, hahnRes_infty]) hne_inf
    | coe x =>
      rw [hpj] at hne_inf hne_zero
      have hx_ord : 0 ≤ x.orderTop := le_of_not_gt (mt hahnRes_eq_infty_iff.mpr hne_inf)
      exact ⟨x, rfl, hx_ord, fun hc0 ↦ hne_zero (by rw [hahnRes_coe_of_nonneg hx_ord, hc0])⟩
  have hcoord_A1 : ∀ i ∈ A₁, ∃ u : HahnSeries ℚ ℂ,
      p i = ((HahnSeries.single (1 : ℚ) (1 : ℂ) * u : HahnSeries ℚ ℂ) :
        OnePoint (HahnSeries ℚ ℂ)) ∧ 0 ≤ u.orderTop ∧ (i ≠ i₁ → u.coeff 0 ≠ 0) := fun i hi ↦ by
    have hri : hahnRes (p i) = (0 : ℂ) := by simpa [A₁] using hi
    cases hpi : p i with
    | infty => rw [hpi, hahnRes_infty] at hri; exact absurd hri (by simp)
    | coe x =>
      let u : HahnSeries ℚ ℂ := HahnSeries.single (-1 : ℚ) (1 : ℂ) * x
      have htu : t * u = x := by simp [u, ← mul_assoc, t, HahnSeries.single_mul_single]
      have hfb_i : f_bot i = hahnRes (u : OnePoint (HahnSeries ℚ ℂ)) := by
        simp only [f_bot, hp1, hp2, hp4, hpi]
        rw [OnePoint.crossRatio_coe_coe_infty_coe ht_ne.symm, sub_zero, sub_zero,
          div_eq_mul_inv, mul_comm, ht_inv]
      have hfb_ne_inf : f_bot i ≠ ∞ := fun hinf ↦ by
        have h1 : i ∈ B_inf := by simp [B_inf, hinf]
        rw [hBinf_eq_A2] at h1; exact (Finset.mem_compl.mp h1) hi
      have hu_ord : 0 ≤ u.orderTop :=
        le_of_not_gt (mt hahnRes_eq_infty_iff.mpr (hfb_i ▸ hfb_ne_inf))
      refine ⟨u, congrArg _ htu.symm, hu_ord, fun hi1 hu0 ↦ hi1 (hinj_A1 hi hi1_A1 ?_)⟩
      rw [hfb_i, hahnRes_coe_of_nonneg hu_ord, hu0, hfb1]
  exact ⟨⟨htree_eq, hπ_ne⟩, ⟨hi1_A1, hi2_A1, hi3_A2, hi4_A2⟩, hno_two,
    ⟨by rw [← hsep_bot_set, hsep_bot_eq, hbot_card_eq]; omega,
     by rw [← hsep_top_set, hsep_top_eq, htop_card_eq]; omega, hsep_bot_set, hsep_top_set⟩,
    ⟨hcoord_A2, hinj_A2⟩, ⟨hcoord_A1, hinj_A1⟩⟩

end SpecializationCollapse

end Papers.arxiv_2310_07377

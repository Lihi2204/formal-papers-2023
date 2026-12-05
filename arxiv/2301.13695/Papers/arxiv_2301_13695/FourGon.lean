module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.RegularPolygonSetup

/-!
# Regular `4`-gon Minkowski Norm and Regular Proper `6`-Coloring

Explicit gauge norm formula (`norm_regularFour_eq`, `norm_minkowski_regularFour_eq`) and regular
proper `6`-coloring (`exists_regularColoring_four_gon`) for the Minkowski plane whose unit ball is
the canonical regular `4`-gon `(Polygon.regular (2 * 2) 0 2 0).hull ℝ`.

## Main declarations

* `norm_regularFour_eq`
* `norm_minkowski_regularFour_eq`
* `exists_regularColoring_four_gon`

## Source correspondence

* `szines.tex`: Theorem 1 (`\label{theorem1}`, `k = 2` regular
  `4`-gon case, `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Regular 4-gon Norm Formula and Regular Proper 6-Coloring -/

section RegularFour

private lemma sqrt_two_mul_le_iff {a : ℝ} :
    a * (Real.sqrt 2 / 2) ≤ Real.sqrt 2 ↔ a ≤ 2 := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← mul_le_mul_iff_right₀ hsqrt2_pos]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor <;> intro h <;> nlinarith [hsq]

private lemma mem_hull_regularFour_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (regular 4 0 2 0).hull ℝ ↔ |x 0 + x 1| ≤ 2 ∧ |x 0 - x 1| ≤ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, mem_hull_regular_iff (k := 2) (by decide) two_pos x]
  have hangle0 : (2 * (((0 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 : ℕ)) =
      Real.pi / 4 := by simp; ring
  have hangle1 : (2 * (((1 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 : ℕ)) =
      Real.pi / 4 + Real.pi / 2 := by simp; ring
  have hangle2 : (2 * (((2 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 : ℕ)) =
      Real.pi / 4 + Real.pi := by simp; ring
  have hangle3 : (2 * (((3 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 : ℕ)) =
      (Real.pi / 4 + Real.pi / 2) + Real.pi := by simp; ring
  have hrhs : 2 * Real.cos (Real.pi / (2 * (2 : ℕ))) = Real.sqrt 2 := by
    rw [show Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
    ring
  have h0 : ⟪regUnitNormal 2 0, x⟫ ≤ 2 * Real.cos (Real.pi / (2 * (2 : ℕ))) ↔
      x 0 + x 1 ≤ 2 := by
    rw [inner_regUnitNormal_eq, hangle0, hrhs, Real.cos_pi_div_four, Real.sin_pi_div_four,
      show Real.sqrt 2 / 2 * x 0 + Real.sqrt 2 / 2 * x 1 =
        (x 0 + x 1) * (Real.sqrt 2 / 2) by ring]
    exact sqrt_two_mul_le_iff
  have h1 : ⟪regUnitNormal 2 1, x⟫ ≤ 2 * Real.cos (Real.pi / (2 * (2 : ℕ))) ↔
      -(x 0 - x 1) ≤ 2 := by
    rw [inner_regUnitNormal_eq, hangle1, hrhs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four,
      show -(Real.sqrt 2 / 2) * x 0 + Real.sqrt 2 / 2 * x 1 =
        -(x 0 - x 1) * (Real.sqrt 2 / 2) by ring]
    exact sqrt_two_mul_le_iff
  have h2 : ⟪regUnitNormal 2 2, x⟫ ≤ 2 * Real.cos (Real.pi / (2 * (2 : ℕ))) ↔
      -(x 0 + x 1) ≤ 2 := by
    rw [inner_regUnitNormal_eq, hangle2, hrhs, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_four, Real.sin_pi_div_four,
      show -(Real.sqrt 2 / 2) * x 0 + -(Real.sqrt 2 / 2) * x 1 =
        -(x 0 + x 1) * (Real.sqrt 2 / 2) by ring]
    exact sqrt_two_mul_le_iff
  have h3 : ⟪regUnitNormal 2 3, x⟫ ≤ 2 * Real.cos (Real.pi / (2 * (2 : ℕ))) ↔
      x 0 - x 1 ≤ 2 := by
    rw [inner_regUnitNormal_eq, hangle3, hrhs, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_four,
      Real.sin_pi_div_four,
      show -(-(Real.sqrt 2 / 2)) * x 0 + -(Real.sqrt 2 / 2) * x 1 =
        (x 0 - x 1) * (Real.sqrt 2 / 2) by ring]
    exact sqrt_two_mul_le_iff
  have hall :
      (∀ j : Fin (2 * 2), ⟪regUnitNormal 2 j, x⟫ ≤ 2 * Real.cos (Real.pi / (2 * (2 : ℕ)))) ↔
        (x 0 + x 1 ≤ 2 ∧ -(x 0 - x 1) ≤ 2 ∧ -(x 0 + x 1) ≤ 2 ∧ x 0 - x 1 ≤ 2) := by
    rw [← h0, ← h1, ← h2, ← h3]
    refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a0, a1, a2, a3⟩ j ↦ ?_⟩
    fin_cases j <;> assumption
  rw [hall, abs_le, abs_le]
  constructor
  · rintro ⟨hp, hm, hn, hp2⟩
    exact ⟨⟨by linarith, hp⟩, ⟨by linarith, hp2⟩⟩
  · rintro ⟨⟨hpa, hpb⟩, ⟨hma, hmb⟩⟩
    exact ⟨hpb, by linarith, by linarith, hmb⟩

/-- The Minkowski gauge of the regular `4`-gon `(Polygon.regular 4 0 2 0).hull ℝ` at `x` equals
`max (|x 0 + x 1| / 2) (|x 0 - x 1| / 2)`. -/
theorem norm_regularFour_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gauge ((regular 4 0 2 0).hull ℝ) x = max (|x 0 + x 1| / 2) (|x 0 - x 1| / 2) := by
  set n : ℝ := max (|x 0 + x 1| / 2) (|x 0 - x 1| / 2)
  have hn_nn : 0 ≤ n := le_max_of_le_left (div_nonneg (abs_nonneg _) zero_le_two)
  have hset : {r : ℝ | r ∈ Set.Ioi (0 : ℝ) ∧ r⁻¹ • x ∈ (regular 4 0 2 0).hull ℝ} =
      {r : ℝ | r ∈ Set.Ioi (0 : ℝ) ∧ n ≤ r} := by
    ext r
    refine and_congr_right fun hr ↦ ?_
    rw [Set.mem_Ioi] at hr
    rw [mem_hull_regularFour_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hr)]
    have h1 : r⁻¹ * |x 0 + x 1| ≤ 2 ↔ |x 0 + x 1| / 2 ≤ r := by
      rw [← mul_le_mul_iff_left₀ hr, mul_right_comm, inv_mul_cancel₀ hr.ne',
        one_mul, div_le_iff₀ two_pos, mul_comm]
    have h2 : r⁻¹ * |x 0 - x 1| ≤ 2 ↔ |x 0 - x 1| / 2 ≤ r := by
      rw [← mul_le_mul_iff_left₀ hr, mul_right_comm, inv_mul_cancel₀ hr.ne',
        one_mul, div_le_iff₀ two_pos, mul_comm]
    rw [h1, h2, max_le_iff]
  rw [gauge_def', hset]
  rcases eq_or_lt_of_le hn_nn with hn0 | hn_pos
  · rw [← hn0]
    have hIoi : {r : ℝ | r ∈ Set.Ioi (0 : ℝ) ∧ (0 : ℝ) ≤ r} = Set.Ioi (0 : ℝ) := by
      ext r
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩
    rw [hIoi, csInf_Ioi]
  · have hIci : {r : ℝ | r ∈ Set.Ioi (0 : ℝ) ∧ n ≤ r} = Set.Ici n := by
      ext r
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn_pos.trans_le h, h⟩⟩
    rw [hIci, csInf_Ici]

private noncomputable def fourGonGridColorFn
    {hK : IsCenteredSymmetricConvexBody ((regular (2 * 2) 0 2 0).hull ℝ)}
    (x : MinkowskiNormedSpace ((regular (2 * 2) 0 2 0).hull ℝ) hK) : Fin 6 :=
  let a : ℤ := ⌊(x.ofMinkowski 0 + x.ofMinkowski 1) / 2⌋
  let b : ℤ := ⌊(x.ofMinkowski 0 - x.ofMinkowski 1) / 2⌋
  ⟨((a % 3) + 3 * (b % 2)).toNat, by
    have ha0 : 0 ≤ a % 3 := Int.emod_nonneg _ (by norm_num)
    have ha3 : a % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hb0 : 0 ≤ b % 2 := Int.emod_nonneg _ (by norm_num)
    have hb2 : b % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

private lemma floor_eq_of_abs_sub_le_one {s t : ℝ} {m : ℤ} (hm : 2 ≤ m)
    (hst : |s - t| ≤ 1) (hmod : ⌊s⌋ % m = ⌊t⌋ % m) : ⌊s⌋ = ⌊t⌋ := by
  rw [abs_le] at hst
  have hs1 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
  have hs2 : s < ⌊s⌋ + 1 := Int.lt_floor_add_one s
  have ht1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have ht2 : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  have hdiff1 : (⌊s⌋ : ℝ) - ⌊t⌋ < 2 := by linarith
  have hdiff2 : (⌊t⌋ : ℝ) - ⌊s⌋ < 2 := by linarith
  have hd1 : ⌊s⌋ - ⌊t⌋ < 2 := by exact_mod_cast hdiff1
  have hd2 : ⌊t⌋ - ⌊s⌋ < 2 := by exact_mod_cast hdiff2
  have hdiv : m ∣ (⌊s⌋ - ⌊t⌋) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases hdiv with ⟨q, hq⟩
  rcases le_or_gt q (-1) with hq1 | hq1
  · have hmul : m * q ≤ -m := by nlinarith
    linarith
  · rcases eq_or_lt_of_le (by omega : 0 ≤ q) with rfl | hq2
    · linarith
    · have hmul : m ≤ m * q := by nlinarith
      linarith

private lemma add_emod_eq_ite {a p m : ℤ} (hm : 0 < m) (hp0 : 0 ≤ p) (hpm : p < m) :
    (a + p) % m = if a % m + p < m then a % m + p else a % m + p - m := by
  have ha0 : 0 ≤ a % m := Int.emod_nonneg _ hm.ne'
  have ham : a % m < m := Int.emod_lt_of_pos _ hm
  rw [Int.add_emod, Int.emod_eq_of_lt hp0 hpm]
  split_ifs with h
  · exact Int.emod_eq_of_lt (by omega) h
  · have hsub : (a % m + p - m) % m = a % m + p - m :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hmod_eq : (a % m + p) % m = (a % m + p - m) % m := by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
    rw [hmod_eq, hsub]

/-- Norm evaluation on `Convex.MinkowskiNormedSpace` for the regular `4`-gon
`(Polygon.regular (2 * 2) 0 2 0).hull ℝ`. -/
theorem norm_minkowski_regularFour_eq
    {hK : IsCenteredSymmetricConvexBody ((regular (2 * 2) 0 2 0).hull ℝ)}
    (x : MinkowskiNormedSpace ((regular (2 * 2) 0 2 0).hull ℝ) hK) :
    ‖x‖ = max (|x.ofMinkowski 0 + x.ofMinkowski 1| / 2)
      (|x.ofMinkowski 0 - x.ofMinkowski 1| / 2) := by
  rw [MinkowskiNormedSpace.norm_eq_gauge]
  exact norm_regularFour_eq x.ofMinkowski

/-- The Minkowski plane whose unit ball is the regular `4`-gon
`(Polygon.regular (2 * 2) 0 2 0).hull ℝ` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_four_gon :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * 2) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular (k := 2) (by decide) two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * 2) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular
              (k := 2) (by decide) two_pos 0) → Fin 6) := by
  let hK := isCenteredSymmetricConvexBody_hull_regular (k := 2) (by decide) two_pos 0
  let cFn := fourGonGridColorFn (hK := hK)
  have hc_valid : ∀ {x y : MinkowskiNormedSpace _ hK},
      (unitDistGraph _).Adj x y → cFn x ≠ cFn y := by
    intro x y hadj hcol
    rw [unitDistGraph_adj, dist_eq_norm, MinkowskiNormedSpace.norm_eq_gauge,
      MinkowskiNormedSpace.ofMinkowski_sub] at hadj
    change gauge ((regular 4 0 2 0).hull ℝ) (x.ofMinkowski - y.ofMinkowski) = 1 at hadj
    rw [norm_regularFour_eq] at hadj
    set u₁ : ℝ := (x.ofMinkowski 0 + x.ofMinkowski 1) / 2
    set u₂ : ℝ := (y.ofMinkowski 0 + y.ofMinkowski 1) / 2
    set v₁ : ℝ := (x.ofMinkowski 0 - x.ofMinkowski 1) / 2
    set v₂ : ℝ := (y.ofMinkowski 0 - y.ofMinkowski 1) / 2
    have hmax : max |u₁ - u₂| |v₁ - v₂| = 1 := by
      have hu : |((x.ofMinkowski - y.ofMinkowski) 0 + (x.ofMinkowski - y.ofMinkowski) 1)| / 2 =
          |u₁ - u₂| := by
        rw [PiLp.sub_apply, PiLp.sub_apply]
        have heq : (x.ofMinkowski 0 - y.ofMinkowski 0 + (x.ofMinkowski 1 - y.ofMinkowski 1)) =
            2 * (u₁ - u₂) := by dsimp [u₁, u₂]; ring
        rw [heq, abs_mul, abs_of_pos two_pos]
        ring
      have hv : |((x.ofMinkowski - y.ofMinkowski) 0 - (x.ofMinkowski - y.ofMinkowski) 1)| / 2 =
          |v₁ - v₂| := by
        rw [PiLp.sub_apply, PiLp.sub_apply]
        have heq : (x.ofMinkowski 0 - y.ofMinkowski 0 - (x.ofMinkowski 1 - y.ofMinkowski 1)) =
            2 * (v₁ - v₂) := by dsimp [v₁, v₂]; ring
        rw [heq, abs_mul, abs_of_pos two_pos]
        ring
      rwa [hu, hv] at hadj
    have hu_le : |u₁ - u₂| ≤ 1 := hmax ▸ le_max_left _ _
    have hv_le : |v₁ - v₂| ≤ 1 := hmax ▸ le_max_right _ _
    have hval := congrArg Fin.val hcol
    change ((⌊u₁⌋ % 3) + 3 * (⌊v₁⌋ % 2)).toNat = ((⌊u₂⌋ % 3) + 3 * (⌊v₂⌋ % 2)).toNat at hval
    have hax0 : 0 ≤ ⌊u₁⌋ % 3 := Int.emod_nonneg _ (by norm_num)
    have hax3 : ⌊u₁⌋ % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hay0 : 0 ≤ ⌊u₂⌋ % 3 := Int.emod_nonneg _ (by norm_num)
    have hay3 : ⌊u₂⌋ % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hbx0 : 0 ≤ ⌊v₁⌋ % 2 := Int.emod_nonneg _ (by norm_num)
    have hbx2 : ⌊v₁⌋ % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hby0 : 0 ≤ ⌊v₂⌋ % 2 := Int.emod_nonneg _ (by norm_num)
    have hby2 : ⌊v₂⌋ % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have ha_mod : ⌊u₁⌋ % 3 = ⌊u₂⌋ % 3 := by omega
    have hb_mod : ⌊v₁⌋ % 2 = ⌊v₂⌋ % 2 := by omega
    have ha_eq : ⌊u₁⌋ = ⌊u₂⌋ := floor_eq_of_abs_sub_le_one (by norm_num) hu_le ha_mod
    have hb_eq : ⌊v₁⌋ = ⌊v₂⌋ := floor_eq_of_abs_sub_le_one (by norm_num) hv_le hb_mod
    have hu_lt : |u₁ - u₂| < 1 := by
      rw [abs_lt]
      have hs1 : (⌊u₁⌋ : ℝ) ≤ u₁ := Int.floor_le u₁
      have hs2 : u₁ < ⌊u₁⌋ + 1 := Int.lt_floor_add_one u₁
      have ht1 : (⌊u₂⌋ : ℝ) ≤ u₂ := Int.floor_le u₂
      have ht2 : u₂ < ⌊u₂⌋ + 1 := Int.lt_floor_add_one u₂
      rw [ha_eq] at hs1 hs2
      exact ⟨by linarith, by linarith⟩
    have hv_lt : |v₁ - v₂| < 1 := by
      rw [abs_lt]
      have hs1 : (⌊v₁⌋ : ℝ) ≤ v₁ := Int.floor_le v₁
      have hs2 : v₁ < ⌊v₁⌋ + 1 := Int.lt_floor_add_one v₁
      have ht1 : (⌊v₂⌋ : ℝ) ≤ v₂ := Int.floor_le v₂
      have ht2 : v₂ < ⌊v₂⌋ + 1 := Int.lt_floor_add_one v₂
      rw [hb_eq] at hs1 hs2
      exact ⟨by linarith, by linarith⟩
    exact (max_lt hu_lt hv_lt).ne hmax
  refine ⟨Coloring.mk cFn hc_valid, ?_⟩
  rw [isRegularColoring_iff]
  intro i
  let p : ℤ := ((i : ℕ) % 3 : ℕ)
  let q : ℤ := ((i : ℕ) / 3 : ℕ)
  let w : MinkowskiNormedSpace _ hK :=
    MinkowskiNormedSpace.toMinkowski _ _ !₂[(p : ℝ) + (q : ℝ), (p : ℝ) - (q : ℝ)]
  have hshift_fn : ∀ x : MinkowskiNormedSpace _ hK,
      cFn (x + w) = i ↔ cFn x = 0 := by
    intro x
    have hu : ((x + w).ofMinkowski 0 + (x + w).ofMinkowski 1) / 2 =
        (x.ofMinkowski 0 + x.ofMinkowski 1) / 2 + (p : ℝ) := by
      simp only [MinkowskiNormedSpace.ofMinkowski_add, PiLp.add_apply,
        MinkowskiNormedSpace.ofMinkowski_toMinkowski, Matrix.cons_val_zero,
        Matrix.cons_val_one, w]
      ring
    have hv : ((x + w).ofMinkowski 0 - (x + w).ofMinkowski 1) / 2 =
        (x.ofMinkowski 0 - x.ofMinkowski 1) / 2 + (q : ℝ) := by
      simp only [MinkowskiNormedSpace.ofMinkowski_add, PiLp.add_apply,
        MinkowskiNormedSpace.ofMinkowski_toMinkowski, Matrix.cons_val_zero,
        Matrix.cons_val_one, w]
      ring
    have ha_shift : ⌊((x + w).ofMinkowski 0 + (x + w).ofMinkowski 1) / 2⌋ =
        ⌊(x.ofMinkowski 0 + x.ofMinkowski 1) / 2⌋ + p := by
      rw [hu, Int.floor_add_intCast]
    have hb_shift : ⌊((x + w).ofMinkowski 0 - (x + w).ofMinkowski 1) / 2⌋ =
        ⌊(x.ofMinkowski 0 - x.ofMinkowski 1) / 2⌋ + q := by
      rw [hv, Int.floor_add_intCast]
    simp only [Fin.ext_iff, cFn, fourGonGridColorFn, ha_shift, hb_shift, Fin.val_zero]
    set ax : ℤ := ⌊(x.ofMinkowski 0 + x.ofMinkowski 1) / 2⌋
    set bx : ℤ := ⌊(x.ofMinkowski 0 - x.ofMinkowski 1) / 2⌋
    have hp0 : 0 ≤ p ∧ p < 3 := by dsimp [p]; omega
    have hq0 : 0 ≤ q ∧ q < 2 := by dsimp [q]; have := i.isLt; omega
    have hax0 : 0 ≤ ax % 3 ∧ ax % 3 < 3 :=
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have hbx0 : 0 ≤ bx % 2 ∧ bx % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have haxp : (ax + p) % 3 = if ax % 3 + p < 3 then ax % 3 + p else ax % 3 + p - 3 :=
      add_emod_eq_ite (by norm_num) hp0.1 hp0.2
    have hbxq : (bx + q) % 2 = if bx % 2 + q < 2 then bx % 2 + q else bx % 2 + q - 2 :=
      add_emod_eq_ite (by norm_num) hq0.1 hq0.2
    have hi_decomp : (i : ℤ) = p + 3 * q := by dsimp [p, q]; omega
    omega
  refine ⟨w, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - w, ?_, sub_add_cancel y w⟩
    change cFn (y - w) = 0
    rw [← hshift_fn (y - w), sub_add_cancel]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    exact (hshift_fn x).mpr hx

end RegularFour

end Papers.arxiv_2301_13695

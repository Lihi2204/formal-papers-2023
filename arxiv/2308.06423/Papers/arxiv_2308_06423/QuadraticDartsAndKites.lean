module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusong Deng, Iwan Praton, "Equidissections
   of darts", arXiv:2308.06423, https://arxiv.org/abs/2308.06423. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06423.Defs

/-!
# Odd Equidissections of Quadratic-Irrational Darts and Kites

Formalization of Theorems 5 and 6 (together with the affine-equivalent dart corollary for
$D(\sqrt{2k+1}/2)$) from Section 2 of Yusong Deng and Iwan Praton, *Equidissections of darts*
(`main.tex`, `arXiv:2308.06423`).

## Main declarations

* `Papers.arxiv_2308_06423.theorem_five_nonconvex_kite_odd_radical`: for every $k \ge 1$, the
  equidissection spectrum of the nonconvex kite $Q(\sqrt{2k+1}/(4k+2))$ contains an odd integer
  (namely $8k^2 + 6k + 1$).
* `Papers.arxiv_2308_06423.corollary_five_dart_quadratic_odd_radical`: for every $k \ge 1$, the
  equidissection spectrum of the dart $D(\sqrt{2k+1}/2)$ contains an odd integer.
* `Papers.arxiv_2308_06423.theorem_six_kite_odd_radical`: for every odd integer $m > 1$, the
  equidissection spectrum of the kite $Q(\sqrt{m}/2)$ contains an odd integer.

## Source correspondence

* `main.tex` (`arXiv:2308.06423`):
  - Section 2, Theorem at lines 132--134 (proof lines 136--188, Figure 2 left):
    `Papers.arxiv_2308_06423.theorem_five_nonconvex_kite_odd_radical`,
    `Papers.arxiv_2308_06423.corollary_five_dart_quadratic_odd_radical`.
  - Section 2, Theorem at lines 192--194 (proof lines 198--200, Figure 2 right):
    `Papers.arxiv_2308_06423.theorem_six_kite_odd_radical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_06423

open MeasureTheory Module Set
open scoped EuclideanGeometry

section Helpers

private noncomputable def affFn (c₀ c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (c₀ • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0 +
    c₁ • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c₂

@[simp] private lemma affFn_apply (c₀ c₁ c₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    affFn c₀ c₁ c₂ p = c₀ * p 0 + c₁ * p 1 + c₂ := by simp [affFn]

private noncomputable def mkTri (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hne : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![p₀, p₁, p₂],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by
        simpa only [vsub_eq_sub, PiLp.sub_apply,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hne)⟩

@[simp] private lemma mkTri_zero (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (hne) :
    (mkTri p₀ p₁ p₂ hne).points 0 = p₀ := rfl
@[simp] private lemma mkTri_one (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (hne) :
    (mkTri p₀ p₁ p₂ hne).points 1 = p₁ := rfl
@[simp] private lemma mkTri_two (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (hne) :
    (mkTri p₀ p₁ p₂ hne).points 2 = p₂ := rfl

private lemma mkTri_volume_of_pos (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) :
    (mkTri p₀ p₁ p₂ hpos.ne').volume =
      2⁻¹ * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) := by
  rw [← (mkTri p₀ p₁ p₂ hpos.ne').abs_signedArea_toPolygon_eq_volume
      EuclideanGeometry.stdPlaneOrientation,
    Polygon.signedArea_three, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  simp only [Affine.Triangle.toPolygon, vsub_eq_sub, PiLp.sub_apply,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  exact congrArg (2⁻¹ * ·) (abs_of_pos hpos)

private lemma tri_affineMap_le_closedInterior_of_forall
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) {c : ℝ}
    (h : ∀ i : Fin 3, L (t.points i) ≤ c) : ∀ y ∈ t.closedInterior, L y ≤ c := by
  rw [← t.convexHull_eq_closedInterior]
  exact fun y hy ↦ (convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i)
    ((convex_Iic c).affine_preimage L)) hy

private lemma thm5_t2_subset {a b c d e : ℝ} (ha_pos : 0 < a) (ha_lt_half : a < 1 / 2)
    (hb_pos : 0 < b) (hbc : b < c) (hc_lt_one : c < 1) (hd_pos : 0 < d) (he_pos : 0 < e)
    (hde_line : a * d + (1 - a) * e = a) (hc_lt_a_div : c < a / (1 - a))
    (hde_sub : d - e = (d - a) / (1 - a)) (had : a < d)
    (hdet2_ne : (!₂[d, e] 0 - !₂[(0 : ℝ), b] 0) * (!₂[0, c] 1 - !₂[(0 : ℝ), b] 1) -
      (!₂[d, e] 1 - !₂[(0 : ℝ), b] 1) * (!₂[0, c] 0 - !₂[(0 : ℝ), b] 0) ≠ 0) :
    (mkTri !₂[0, b] !₂[d, e] !₂[0, c] hdet2_ne).closedInterior ⊆
      (Polygon.kiteDart a).enclosedRegion := by
  have h1a_pos : 0 < 1 - a := by linarith
  have hde_pos : 0 < d - e := by rw [hde_sub]; positivity
  have hz_den_pos : 0 < c + d - e := by linarith
  let z : ℝ := c * d / (c + d - e)
  have hz_lt_a : z < a := by
    dsimp [z]; rw [div_lt_iff₀ hz_den_pos]
    have h1 : c * (1 - a) < a := (lt_div_iff₀ h1a_pos).mp hc_lt_a_div
    have h2 : c * d < a * (c + (d - a) / (1 - a)) := by
      rw [← sub_pos]
      have : a * (c + (d - a) / (1 - a)) - c * d =
          (d - a) * (a - c * (1 - a)) / (1 - a) := by field_simp; ring
      rw [this]; positivity
    have hcde : c + d - e = c + (d - a) / (1 - a) := by linarith [hde_sub]
    rw [hcde]; exact h2
  let t₂ := mkTri !₂[0, b] !₂[d, e] !₂[0, c] hdet2_ne
  intro x hx
  obtain ⟨w, hw_sum, hw_mem, rfl⟩ := hx
  have hw0 : 0 ≤ w 0 := (hw_mem 0).1
  have hw1 : 0 ≤ w 1 := (hw_mem 1).1
  have hw2 : 0 ≤ w 2 := (hw_mem 2).1
  rw [Polygon.enclosedRegion_kiteDart_of_lt_half ha_pos ha_lt_half,
    Polygon.mem_kiteDartNonconvexRegion_iff]
  have hsum_apply : Finset.univ.affineCombination ℝ t₂.points w =
      w 0 • !₂[0, b] + w 1 • !₂[d, e] + w 2 • !₂[0, c] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
    simp [t₂]
  have hx0_eq : (Finset.univ.affineCombination ℝ t₂.points w) 0 = w 1 * d := by
    rw [hsum_apply]; simp
  have hx1_eq : (Finset.univ.affineCombination ℝ t₂.points w) 1 = w 0 * b + w 1 * e + w 2 * c := by
    rw [hsum_apply]; simp
  have hx0 : 0 ≤ (Finset.univ.affineCombination ℝ t₂.points w) 0 :=
    hx0_eq.ge.trans' (mul_nonneg hw1 hd_pos.le)
  have hx1 : 0 ≤ (Finset.univ.affineCombination ℝ t₂.points w) 1 :=
    hx1_eq.ge.trans' (add_nonneg (add_nonneg (mul_nonneg hw0 hb_pos.le)
      (mul_nonneg hw1 he_pos.le)) (mul_nonneg hw2 (hb_pos.trans hbc).le))
  refine ⟨hx0, hx1, ?_⟩
  have hw_sum' : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
  by_cases hdiag : (Finset.univ.affineCombination ℝ t₂.points w) 1 ≤
      (Finset.univ.affineCombination ℝ t₂.points w) 0
  · left
    rw [hx0_eq, hx1_eq]
    have hstep1 : a * (w 1 * d) + (1 - a) * (w 0 * b + w 1 * e + w 2 * c) =
        w 0 * ((1 - a) * b) + w 1 * a + w 2 * ((1 - a) * c) := by
      linear_combination w 1 * hde_line
    rw [hstep1]
    have h1ac : (1 - a) * c ≤ a := by
      simpa only [mul_comm] using (le_div_iff₀ h1a_pos).mp hc_lt_a_div.le
    have h1ab : (1 - a) * b ≤ a := by nlinarith only [hb_pos, hbc, h1a_pos, h1ac]
    nlinarith only [hw0, hw1, hw2, hw_sum', h1ab, h1ac, ha_pos]
  · right
    push Not at hdiag
    rw [hx0_eq, hx1_eq] at hdiag ⊢
    have hw2_eq : w 2 = 1 - w 0 - w 1 := by linarith
    have hbound_w1 : w 1 * (c + d - e) ≤ w 0 * (b - c) + c := by
      rw [hw2_eq] at hdiag; linarith
    have hlhs : a * (w 0 * b + w 1 * e + w 2 * c) + (1 - a) * (w 1 * d) =
        w 0 * (a * b) + w 1 * (a * e + (1 - a) * d) + w 2 * (a * c) := by ring
    rw [hlhs]
    have he_d : a * e + (1 - a) * d - a * c = (1 - 2 * a) * (d - e) + a * (1 - c) := by
      linear_combination hde_line
    rw [hw2_eq]
    have hrew : w 0 * (a * b) + w 1 * (a * e + (1 - a) * d) + (1 - w 0 - w 1) * (a * c) =
        a * c - w 0 * (a * (c - b)) + w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c)) := by
      linear_combination w 1 * he_d
    rw [hrew]
    have hkey : (c + d - e) * (a * c - w 0 * (a * (c - b)) +
        w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c))) ≤ (c + d - e) * a := by
      have hpos_coeff : 0 < (1 - 2 * a) * (d - e) + a * (1 - c) := by
        nlinarith only [ha_pos, ha_lt_half, hde_pos, hc_lt_one]
      have h1 : (c + d - e) * (a * c - w 0 * (a * (c - b)) +
          w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c))) ≤
          (c + d - e) * (a * c - w 0 * (a * (c - b))) +
            (w 0 * (b - c) + c) * ((1 - 2 * a) * (d - e) + a * (1 - c)) := by
        have hsplit : (c + d - e) * (a * c - w 0 * (a * (c - b)) +
            w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c))) =
            (c + d - e) * (a * c - w 0 * (a * (c - b))) +
              (w 1 * (c + d - e)) * ((1 - 2 * a) * (d - e) + a * (1 - c)) := by ring
        rw [hsplit]
        linarith [mul_le_mul_of_nonneg_right hbound_w1 hpos_coeff.le]
      have h2 : (c + d - e) * a - ((c + d - e) * (a * c) +
          c * ((1 - 2 * a) * (d - e) + a * (1 - c))) =
          a * (c + d - e) - c * d := by
        linear_combination c * hde_line
      have h3 : 0 ≤ a * (c + d - e) - c * d := by
        have : z * (c + d - e) = c * d := div_mul_cancel₀ _ hz_den_pos.ne'
        nlinarith only [hz_lt_a, hz_den_pos, this]
      have h4 : 0 ≤ w 0 * (c - b) *
          (a * (c + d - e) + ((1 - 2 * a) * (d - e) + a * (1 - c))) := by
        have hsum_pos : 0 < a * (c + d - e) + ((1 - 2 * a) * (d - e) + a * (1 - c)) :=
          add_pos (mul_pos ha_pos hz_den_pos) hpos_coeff
        exact mul_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hbc.le)) hsum_pos.le
      nlinarith only [h1, h2, h3, h4]
    exact le_of_mul_le_mul_left hkey hz_den_pos

private lemma thm5_t3_subset {a c d e : ℝ} (ha_pos : 0 < a) (ha_lt_half : a < 1 / 2)
    (hc_pos : 0 < c) (hc_lt_one : c < 1) (hd_pos : 0 < d) (he_pos : 0 < e)
    (hde_line : a * d + (1 - a) * e = a) (hc_lt_a_div : c < a / (1 - a))
    (hde_sub : d - e = (d - a) / (1 - a)) (had : a < d)
    (hdet3_ne : (!₂[d, e] 0 - !₂[(0 : ℝ), c] 0) * (!₂[a, a] 1 - !₂[(0 : ℝ), c] 1) -
      (!₂[d, e] 1 - !₂[(0 : ℝ), c] 1) * (!₂[a, a] 0 - !₂[(0 : ℝ), c] 0) ≠ 0) :
    (mkTri !₂[0, c] !₂[d, e] !₂[a, a] hdet3_ne).closedInterior ⊆
      (Polygon.kiteDart a).enclosedRegion := by
  have h1a_pos : 0 < 1 - a := by linarith
  have hde_pos : 0 < d - e := by rw [hde_sub]; positivity
  have hz_den_pos : 0 < c + d - e := by linarith
  let z : ℝ := c * d / (c + d - e)
  have hz_lt_a : z < a := by
    dsimp [z]; rw [div_lt_iff₀ hz_den_pos]
    have h1 : c * (1 - a) < a := (lt_div_iff₀ h1a_pos).mp hc_lt_a_div
    have h2 : c * d < a * (c + (d - a) / (1 - a)) := by
      rw [← sub_pos]
      have : a * (c + (d - a) / (1 - a)) - c * d =
          (d - a) * (a - c * (1 - a)) / (1 - a) := by field_simp; ring
      rw [this]; positivity
    have hcde : c + d - e = c + (d - a) / (1 - a) := by linarith [hde_sub]
    rw [hcde]; exact h2
  let t₃ := mkTri !₂[0, c] !₂[d, e] !₂[a, a] hdet3_ne
  intro x hx
  obtain ⟨w, hw_sum, hw_mem, rfl⟩ := hx
  have hw0 : 0 ≤ w 0 := (hw_mem 0).1
  have hw1 : 0 ≤ w 1 := (hw_mem 1).1
  have hw2 : 0 ≤ w 2 := (hw_mem 2).1
  rw [Polygon.enclosedRegion_kiteDart_of_lt_half ha_pos ha_lt_half,
    Polygon.mem_kiteDartNonconvexRegion_iff]
  have hsum_apply : Finset.univ.affineCombination ℝ t₃.points w =
      w 0 • !₂[0, c] + w 1 • !₂[d, e] + w 2 • !₂[a, a] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
    simp [t₃]
  have hx0_eq : (Finset.univ.affineCombination ℝ t₃.points w) 0 = w 1 * d + w 2 * a := by
    rw [hsum_apply]; simp
  have hx1_eq : (Finset.univ.affineCombination ℝ t₃.points w) 1 =
      w 0 * c + w 1 * e + w 2 * a := by
    rw [hsum_apply]; simp
  have hx0 : 0 ≤ (Finset.univ.affineCombination ℝ t₃.points w) 0 :=
    hx0_eq.ge.trans' (add_nonneg (mul_nonneg hw1 hd_pos.le) (mul_nonneg hw2 ha_pos.le))
  have hx1 : 0 ≤ (Finset.univ.affineCombination ℝ t₃.points w) 1 :=
    hx1_eq.ge.trans' (add_nonneg (add_nonneg (mul_nonneg hw0 hc_pos.le)
      (mul_nonneg hw1 he_pos.le)) (mul_nonneg hw2 ha_pos.le))
  refine ⟨hx0, hx1, ?_⟩
  have hw_sum' : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
  by_cases hdiag : (Finset.univ.affineCombination ℝ t₃.points w) 1 ≤
      (Finset.univ.affineCombination ℝ t₃.points w) 0
  · left
    rw [hx0_eq, hx1_eq]
    have hstep : a * (w 1 * d + w 2 * a) + (1 - a) * (w 0 * c + w 1 * e + w 2 * a) =
        w 0 * ((1 - a) * c) + (w 1 + w 2) * a := by
      linear_combination w 1 * hde_line
    rw [hstep]
    have h1ac : (1 - a) * c ≤ a := by
      simpa only [mul_comm] using (le_div_iff₀ h1a_pos).mp hc_lt_a_div.le
    nlinarith only [hw0, hw1, hw2, hw_sum', h1ac, ha_pos]
  · right
    push Not at hdiag
    rw [hx0_eq, hx1_eq] at hdiag ⊢
    have hw0_eq : w 0 = 1 - w 1 - w 2 := by linarith
    have hbound_w1 : w 1 * (c + d - e) ≤ (1 - w 2) * c := by
      rw [hw0_eq] at hdiag; linarith
    have hlhs : a * (w 0 * c + w 1 * e + w 2 * a) + (1 - a) * (w 1 * d + w 2 * a) =
        w 0 * (a * c) + w 1 * (a * e + (1 - a) * d) + w 2 * a := by ring
    rw [hlhs]
    have he_d : a * e + (1 - a) * d - a * c = (1 - 2 * a) * (d - e) + a * (1 - c) := by
      linear_combination hde_line
    rw [hw0_eq]
    have hrew : (1 - w 1 - w 2) * (a * c) + w 1 * (a * e + (1 - a) * d) + w 2 * a =
        (1 - w 2) * (a * c) + w 2 * a + w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c)) := by
      linear_combination w 1 * he_d
    rw [hrew]
    have hkey : (c + d - e) * ((1 - w 2) * (a * c) + w 2 * a +
        w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c))) ≤ (c + d - e) * a := by
      have hpos_coeff : 0 < (1 - 2 * a) * (d - e) + a * (1 - c) := by
        nlinarith only [ha_pos, ha_lt_half, hde_pos, hc_lt_one]
      have h1 : (c + d - e) * ((1 - w 2) * (a * c) + w 2 * a +
          w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c))) ≤
          (c + d - e) * ((1 - w 2) * (a * c) + w 2 * a) +
            ((1 - w 2) * c) * ((1 - 2 * a) * (d - e) + a * (1 - c)) := by
        have hsplit : (c + d - e) * ((1 - w 2) * (a * c) + w 2 * a +
            w 1 * ((1 - 2 * a) * (d - e) + a * (1 - c))) =
            (c + d - e) * ((1 - w 2) * (a * c) + w 2 * a) +
              (w 1 * (c + d - e)) * ((1 - 2 * a) * (d - e) + a * (1 - c)) := by ring
        rw [hsplit]
        linarith [mul_le_mul_of_nonneg_right hbound_w1 hpos_coeff.le]
      have h2 : (c + d - e) * a - ((c + d - e) * (a * c) +
          c * ((1 - 2 * a) * (d - e) + a * (1 - c))) =
          a * (c + d - e) - c * d := by
        linear_combination c * hde_line
      have h3 : 0 ≤ a * (c + d - e) - c * d := by
        have : z * (c + d - e) = c * d := div_mul_cancel₀ _ hz_den_pos.ne'
        nlinarith only [hz_lt_a, hz_den_pos, this]
      have h4 : (c + d - e) * ((1 - w 2) * (a * c) + w 2 * a) +
          ((1 - w 2) * c) * ((1 - 2 * a) * (d - e) + a * (1 - c)) =
          (c + d - e) * a - (1 - w 2) * (a * (c + d - e) - c * d) := by
        linear_combination -(1 - w 2) * h2
      have h5 : 0 ≤ (1 - w 2) * (a * (c + d - e) - c * d) :=
        mul_nonneg (sub_nonneg.mpr (hw_mem 2).2) h3
      linarith [h1, h4, h5]
    exact le_of_mul_le_mul_left hkey hz_den_pos

private lemma thm5_t0_subset {a b : ℝ} (ha_pos : 0 < a) (ha_lt_half : a < 1 / 2)
    (hb_pos : 0 < b) (hb_lt_a : b < a)
    (hdet0_ne : (!₂[(1 : ℝ), 0] 0 - !₂[(0 : ℝ), 0] 0) * (!₂[0, b] 1 - !₂[(0 : ℝ), 0] 1) -
      (!₂[(1 : ℝ), 0] 1 - !₂[(0 : ℝ), 0] 1) * (!₂[0, b] 0 - !₂[(0 : ℝ), 0] 0) ≠ 0) :
    (mkTri !₂[0, 0] !₂[1, 0] !₂[0, b] hdet0_ne).closedInterior ⊆
      (Polygon.kiteDart a).enclosedRegion := by
  refine Polygon.closedInterior_subset_kiteDart_of_bot_half ha_pos ha_lt_half _ fun j ↦ ?_
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkTri_zero, mkTri_one,
      mkTri_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact ⟨le_rfl, le_rfl, by simp [ha_pos.le]⟩
  · exact ⟨zero_le_one, le_rfl, by simp⟩
  · refine ⟨le_rfl, hb_pos.le, ?_⟩
    rw [mul_zero, zero_add]
    exact (mul_le_of_le_one_left hb_pos.le (by linarith)).trans hb_lt_a.le

private lemma thm5_t1_subset {a b d e : ℝ} (ha_pos : 0 < a) (ha_lt_half : a < 1 / 2)
    (hb_pos : 0 < b) (hb_lt_a : b < a) (hd_pos : 0 < d) (he_pos : 0 < e)
    (hde_line : a * d + (1 - a) * e = a)
    (hdet1_ne : (!₂[d, e] 0 - !₂[(1 : ℝ), 0] 0) * (!₂[0, b] 1 - !₂[(1 : ℝ), 0] 1) -
      (!₂[d, e] 1 - !₂[(1 : ℝ), 0] 1) * (!₂[0, b] 0 - !₂[(1 : ℝ), 0] 0) ≠ 0) :
    (mkTri !₂[1, 0] !₂[d, e] !₂[0, b] hdet1_ne).closedInterior ⊆
      (Polygon.kiteDart a).enclosedRegion := by
  refine Polygon.closedInterior_subset_kiteDart_of_bot_half ha_pos ha_lt_half _ fun j ↦ ?_
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkTri_zero, mkTri_one,
      mkTri_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact ⟨zero_le_one, le_rfl, by simp⟩
  · exact ⟨hd_pos.le, he_pos.le, hde_line.le⟩
  · refine ⟨le_rfl, hb_pos.le, ?_⟩
    rw [mul_zero, zero_add]
    exact (mul_le_of_le_one_left hb_pos.le (by linarith)).trans hb_lt_a.le

private lemma thm5_t4_subset {a c : ℝ} (ha_pos : 0 < a) (ha_lt_half : a < 1 / 2)
    (hc_pos : 0 < c) (hc_lt_one : c < 1)
    (hdet4_ne : (!₂[a, a] 0 - !₂[(0 : ℝ), c] 0) * (!₂[(0 : ℝ), 1] 1 - !₂[(0 : ℝ), c] 1) -
      (!₂[a, a] 1 - !₂[(0 : ℝ), c] 1) * (!₂[(0 : ℝ), 1] 0 - !₂[(0 : ℝ), c] 0) ≠ 0) :
    (mkTri !₂[0, c] !₂[a, a] !₂[0, 1] hdet4_ne).closedInterior ⊆
      (Polygon.kiteDart a).enclosedRegion := by
  refine Polygon.closedInterior_subset_kiteDart_of_top_tri ha_pos ha_lt_half.ne _ fun j ↦ ?_
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkTri_zero, mkTri_one,
      mkTri_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨le_rfl, hc_pos.le, ?_⟩
    rw [mul_zero, add_zero]
    exact mul_le_of_le_one_right ha_pos.le hc_lt_one.le
  · refine ⟨ha_pos.le, le_rfl, ?_⟩
    have hid : a * a + (1 - a) * a = a := by ring
    exact hid.le
  · exact ⟨le_rfl, zero_le_one, by simp⟩

end Helpers

/-! ### Theorem 5: Odd Equidissections of Nonconvex Kites $Q(\sqrt{2k+1}/(4k+2))$ -/

private lemma thm5_exists_dissection {k : ℕ} (hk : 1 ≤ k) :
    let a : ℝ := Real.sqrt (2 * k + 1) / (4 * k + 2)
    let m : ℕ := 2 * k + 1
    0 < a ∧ a ≠ 1 / 2 ∧
      ∃ tri : Fin 5 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        (Set.univ : Set (Fin 5)).PairwiseDisjoint (fun i ↦ interior (tri i).closedInterior) ∧
        (∀ i, (tri i).closedInterior ⊆ (Polygon.kiteDart a).enclosedRegion) ∧
        (tri 0).volume = a / m ∧
        (tri 1).volume = a * ((m : ℝ) ^ 2 - 3 * m + 1) / (m * (2 * m - 1)) ∧
        (tri 2).volume = a / (2 * m - 1) ∧
        (tri 3).volume = a * k / (m * (2 * m - 1)) ∧
        (tri 4).volume = a * k / m := by
  dsimp only
  obtain ⟨m, hm_nat⟩ : ∃ m : ℕ, m = 2 * k + 1 := ⟨_, rfl⟩
  have hm_ge_nat : 3 ≤ m := by omega
  have hm_ge : (3 : ℝ) ≤ m := by exact_mod_cast hm_ge_nat
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm_nat
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (m : ℝ) := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr hm_pos
  have hs_sq : s ^ 2 = (m : ℝ) := by rw [hs_def]; exact Real.sq_sqrt hm_pos.le
  have hs_gt_one : 1 < s := by nlinarith only [hs_pos, hs_sq, hm_ge]
  have hs_lt_m : s < (m : ℝ) := by nlinarith only [hs_pos, hs_sq, hm_ge]
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have h2m1_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have h2ms_pos : 0 < 2 * (m : ℝ) - s := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have h2m1_ne : 2 * (m : ℝ) - 1 ≠ 0 := h2m1_pos.ne'
  have h2ms_ne : 2 * (m : ℝ) - s ≠ 0 := h2ms_pos.ne'
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = s / (2 * (m : ℝ)) := ⟨_, rfl⟩
  have ha_eq_input : Real.sqrt (2 * k + 1) / (4 * k + 2) = a := by
    rw [ha_def, hs_def, hm_eq]; ring
  have ha_pos : 0 < a := by rw [ha_def]; positivity
  have ha_lt_half : a < 1 / 2 := by
    rw [ha_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ha_ne_half : a ≠ 1 / 2 := ha_lt_half.ne
  have h1a_pos : 0 < 1 - a := by linarith
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = s / ((m : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (m : ℝ) * (1 + s) / (((m : ℝ) - 1) * (2 * m - 1)) := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = a * (1 - d) / (1 - a) := ⟨_, rfl⟩
  have hb_pos : 0 < b := by rw [hb_def]; positivity
  have hc_pos : 0 < c := by rw [hc_def]; positivity
  have hbc : b < c := by
    rw [hb_def, hc_def, div_lt_div_iff₀ (by positivity) hm_pos]
    nlinarith only [hs_pos, hs_lt_m, hm_pos]
  have hc_lt_one : c < 1 := by rw [hc_def, div_lt_one hm_pos]; linarith
  have hden_d : (0 : ℝ) < ((m : ℝ) - 1) * (2 * m - 1) := by positivity
  have hd_sub_a : d - a = (2 * (m : ℝ) ^ 2 + (3 * m - 1) * s) /
      (2 * m * (m - 1) * (2 * m - 1)) := by
    rw [hd_def, ha_def, div_sub_div _ _ hden_d.ne' (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have had : a < d := by
    have h3m1 : 0 < 3 * (m : ℝ) - 1 := by linarith
    have : 0 < d - a := by rw [hd_sub_a]; positivity
    linarith
  have h1d_sub : 1 - d = (2 * (m : ℝ) ^ 2 - 4 * m + 1 - m * s) /
      (((m : ℝ) - 1) * (2 * m - 1)) := by
    rw [hd_def, one_sub_div hden_d.ne', div_eq_div_iff hden_d.ne' hden_d.ne']
    ring
  have hs_lt_m1 : s < (m : ℝ) - 1 := by
    have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := hm1_pos.le
    have hdiff : s ^ 2 < ((m : ℝ) - 1) ^ 2 := by
      rw [hs_sq]
      nlinarith only [hm_ge]
    nlinarith only [hs_pos, hm1_nonneg, hdiff]
  have hd_lt_one : d < 1 := by
    have hnum_pos : 0 < 2 * (m : ℝ) ^ 2 - 4 * m + 1 - m * s := by
      have h1 : (m : ℝ) * s < (m : ℝ) ^ 2 - m := by
        calc (m : ℝ) * s < m * (m - 1) := mul_lt_mul_of_pos_left hs_lt_m1 hm_pos
          _ = m ^ 2 - m := by ring
      have hm2_ge : 3 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge]
      linarith
    have : 0 < 1 - d := by rw [h1d_sub]; positivity
    linarith
  have he_pos : 0 < e := by rw [he_def]; positivity
  have he_lt_a : e < a := by
    rw [he_def, div_lt_iff₀ h1a_pos]; nlinarith only [ha_pos, hd_lt_one, had, h1a_pos]
  have hc_lt_a_div : c < a / (1 - a) := by
    rw [lt_div_iff₀ h1a_pos]
    have hms_sq : (2 * (m : ℝ)) ^ 2 < (((m : ℝ) + 1) * s) ^ 2 := by
      have hm3_ge : 0 < (m : ℝ) * ((m : ℝ) - 1) ^ 2 := mul_pos hm_pos (sq_pos_of_pos hm1_pos)
      have hsub : (((m : ℝ) + 1) * s) ^ 2 - (2 * (m : ℝ)) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
        rw [mul_pow, hs_sq]; ring
      linarith
    have hms : 2 * (m : ℝ) < ((m : ℝ) + 1) * s := by
      have hsum_pos : 0 < ((m : ℝ) + 1) * s + 2 * (m : ℝ) := by positivity
      have hdiff_mul : (((m : ℝ) + 1) * s - 2 * m) * (((m : ℝ) + 1) * s + 2 * m) =
          (((m : ℝ) + 1) * s) ^ 2 - (2 * m) ^ 2 := by ring
      have hdiff_pos : 0 < ((m : ℝ) + 1) * s - 2 * (m : ℝ) :=
        pos_of_mul_pos_left (by linarith) hsum_pos.le
      linarith
    rw [hc_def, ha_def]
    refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
    have hcm : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_div_cancel₀ _ hm_ne
    have h2ma : (2 * (m : ℝ)) * (s / (2 * (m : ℝ))) = s := mul_div_cancel₀ _ (by positivity)
    have hsm : (m : ℝ) * (s / m) = s := mul_div_cancel₀ _ hm_ne
    have hm_lt : (m : ℝ) * (2 - s / m) < m * s := by
      calc (m : ℝ) * (2 - s / m) = 2 * m - (m * (s / m)) := by ring
        _ = 2 * m - s := by rw [hsm]
        _ < m * s := by linarith
    calc (2 * (m : ℝ)) * (1 / m * (1 - s / (2 * m)))
        = 2 * (m * (1 / m)) - (1 / m) * ((2 * m) * (s / (2 * m))) := by ring
      _ = 2 - s / m := by rw [hcm, h2ma]; ring
      _ < s := lt_of_mul_lt_mul_left hm_lt hm_pos.le
      _ = (2 * (m : ℝ)) * (s / (2 * (m : ℝ))) := h2ma.symm
  have hb_lt_a : b < a := by
    rw [hb_def, ha_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2m_lt_m2 : 2 * (m : ℝ) < (m : ℝ) ^ 2 := by nlinarith only [hm_ge]
    exact mul_lt_mul_of_pos_left h2m_lt_m2 hs_pos
  have hd_rel : d * (((m : ℝ) - 1) * (2 * m - 1)) = (m : ℝ) * (1 + s) := by
    rw [hd_def]; exact div_mul_cancel₀ _ hden_d.ne'
  have he_rel : e * (2 * (m : ℝ) - s) = s * (1 - d) := by
    have h2ma : 1 - a = (2 * (m : ℝ) - s) / (2 * m) := by
      rw [ha_def, one_sub_div (by positivity)]
    have h1 : s / (2 * (m : ℝ)) * (1 - d) / ((2 * m - s) / (2 * m)) =
        s * (1 - d) / (2 * m - s) := by
      rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ (by positivity)]
    rw [he_def, h2ma, ha_def, h1, div_mul_cancel₀ _ h2ms_ne]
  have hdet0 : 0 < (!₂[(1 : ℝ), 0] 0 - !₂[(0 : ℝ), 0] 0) * (!₂[0, b] 1 - !₂[(0 : ℝ), 0] 1) -
      (!₂[(1 : ℝ), 0] 1 - !₂[(0 : ℝ), 0] 1) * (!₂[0, b] 0 - !₂[(0 : ℝ), 0] 0) := by
    simp [hb_pos]
  have hdet1_eq : (!₂[d, e] 0 - !₂[(1 : ℝ), 0] 0) * (!₂[0, b] 1 - !₂[(1 : ℝ), 0] 1) -
      (!₂[d, e] 1 - !₂[(1 : ℝ), 0] 1) * (!₂[0, b] 0 - !₂[(1 : ℝ), 0] 0) =
      2 * a * ((m : ℝ) ^ 2 - 3 * m + 1) / (m * (2 * m - 1)) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (2 * m - 1) * (2 * m - s) := by
      positivity
    apply mul_left_cancel₀ hden_pos.ne'
    have hbm : (m : ℝ) ^ 2 * b = s := by rw [hb_def]; exact mul_div_cancel₀ _ (by positivity)
    have h2ma : 2 * (m : ℝ) * a = s := by rw [ha_def]; exact mul_div_cancel₀ _ (by positivity)
    have hrhs_mul : ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1) * (2 * m - s)) *
        (2 * a * (m ^ 2 - 3 * m + 1) / (m * (2 * m - 1))) =
        s * (m - 1) * (2 * m - s) * (m ^ 2 - 3 * m + 1) := by
      have hdiv : ((m : ℝ) * (2 * m - 1)) *
          (2 * a * (m ^ 2 - 3 * m + 1) / (m * (2 * m - 1))) =
          2 * a * (m ^ 2 - 3 * m + 1) :=
        mul_div_cancel₀ _ (by positivity)
      calc ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1) * (2 * m - s)) *
            (2 * a * (m ^ 2 - 3 * m + 1) / (m * (2 * m - 1)))
          = (m * (m - 1) * (2 * m - s)) *
              ((m * (2 * m - 1)) * (2 * a * (m ^ 2 - 3 * m + 1) / (m * (2 * m - 1)))) := by ring
        _ = (m * (m - 1) * (2 * m - s)) * (2 * a * (m ^ 2 - 3 * m + 1)) := by rw [hdiv]
        _ = (2 * m * a) * (m - 1) * (2 * m - s) * (m ^ 2 - 3 * m + 1) := by ring
        _ = s * (m - 1) * (2 * m - s) * (m ^ 2 - 3 * m + 1) := by rw [h2ma]
    calc ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1) * (2 * m - s)) *
          ((d - 1) * (b - 0) - (e - 0) * (0 - 1))
        = (m - 1) * (2 * m - 1) * (2 * m - s) * (d - 1) * ((m : ℝ) ^ 2 * b) +
          (m : ℝ) ^ 2 * (m - 1) * (2 * m - 1) * (e * (2 * m - s)) := by ring
      _ = (m - 1) * (2 * m - 1) * (2 * m - s) * (d - 1) * s +
          (m : ℝ) ^ 2 * (m - 1) * (2 * m - 1) * (s * (1 - d)) := by rw [hbm, he_rel]
      _ = s * ((2 * m - s) - (m : ℝ) ^ 2) * (d * ((m - 1) * (2 * m - 1))) +
          s * ((m : ℝ) ^ 2 - (2 * m - s)) * ((m - 1) * (2 * m - 1)) := by ring
      _ = s * ((2 * m - s) - (m : ℝ) ^ 2) * (m * (1 + s)) +
          s * ((m : ℝ) ^ 2 - (2 * m - s)) * ((m - 1) * (2 * m - 1)) := by rw [hd_rel]
      _ = s * (m - 1) * (2 * m - s) * (m ^ 2 - 3 * m + 1) := by
          linear_combination -s * (m : ℝ) * hs_sq
      _ = ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1) * (2 * m - s)) *
            (2 * a * (m ^ 2 - 3 * m + 1) / (m * (2 * m - 1))) := hrhs_mul.symm
  have hdet1 : 0 < (!₂[d, e] 0 - !₂[(1 : ℝ), 0] 0) * (!₂[0, b] 1 - !₂[(1 : ℝ), 0] 1) -
      (!₂[d, e] 1 - !₂[(1 : ℝ), 0] 1) * (!₂[0, b] 0 - !₂[(1 : ℝ), 0] 0) := by
    rw [hdet1_eq]
    have hm2 : 0 < (m : ℝ) ^ 2 - 3 * m + 1 := by nlinarith only [hm_ge]
    positivity
  have hdet2_eq : (!₂[d, e] 0 - !₂[(0 : ℝ), b] 0) * (!₂[0, c] 1 - !₂[(0 : ℝ), b] 1) -
      (!₂[d, e] 1 - !₂[(0 : ℝ), b] 1) * (!₂[0, c] 0 - !₂[(0 : ℝ), b] 0) =
      2 * a / (2 * m - 1) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (2 * m - 1) := by positivity
    apply mul_left_cancel₀ hden_pos.ne'
    have hcm : (m : ℝ) * c = 1 := by rw [hc_def]; exact mul_div_cancel₀ _ hm_ne
    have hbm : (m : ℝ) ^ 2 * b = s := by rw [hb_def]; exact mul_div_cancel₀ _ (by positivity)
    have h2ma : 2 * (m : ℝ) * a = s := by rw [ha_def]; exact mul_div_cancel₀ _ (by positivity)
    have hrhs_mul : ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1)) * (2 * a / (2 * m - 1)) =
        s * m * (m - 1) := by
      have hdiv : (2 * (m : ℝ) - 1) * (2 * a / (2 * m - 1)) = 2 * a :=
        mul_div_cancel₀ _ h2m1_ne
      calc ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1)) * (2 * a / (2 * m - 1))
          = ((m : ℝ) ^ 2 * (m - 1)) * ((2 * m - 1) * (2 * a / (2 * m - 1))) := by ring
        _ = ((m : ℝ) ^ 2 * (m - 1)) * (2 * a) := by rw [hdiv]
        _ = (2 * m * a) * m * (m - 1) := by ring
        _ = s * m * (m - 1) := by rw [h2ma]
    calc ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1)) * ((d - 0) * (c - b) - (e - b) * (0 - 0))
        = (m - 1) * (2 * m - 1) * d * (m * (m * c) - (m : ℝ) ^ 2 * b) := by ring
      _ = (d * ((m - 1) * (2 * m - 1))) * (m - s) := by rw [hcm, hbm]; ring
      _ = ((m : ℝ) * (1 + s)) * (m - s) := by rw [hd_rel]
      _ = s * m * (m - 1) := by linear_combination -(m : ℝ) * hs_sq
      _ = ((m : ℝ) ^ 2 * (m - 1) * (2 * m - 1)) * (2 * a / (2 * m - 1)) := hrhs_mul.symm
  have hdet2 : 0 < (!₂[d, e] 0 - !₂[(0 : ℝ), b] 0) * (!₂[0, c] 1 - !₂[(0 : ℝ), b] 1) -
      (!₂[d, e] 1 - !₂[(0 : ℝ), b] 1) * (!₂[0, c] 0 - !₂[(0 : ℝ), b] 0) := by
    rw [hdet2_eq]; positivity
  have hdet3_eq : (!₂[d, e] 0 - !₂[(0 : ℝ), c] 0) * (!₂[a, a] 1 - !₂[(0 : ℝ), c] 1) -
      (!₂[d, e] 1 - !₂[(0 : ℝ), c] 1) * (!₂[a, a] 0 - !₂[(0 : ℝ), c] 0) =
      2 * a * k / (m * (2 * m - 1)) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) * (2 * m - 1) * (2 * m - s) := by
      positivity
    apply mul_left_cancel₀ hden_pos.ne'
    have hcm : (m : ℝ) * c = 1 := by rw [hc_def]; exact mul_div_cancel₀ _ hm_ne
    have h2ma : 2 * (m : ℝ) * a = s := by rw [ha_def]; exact mul_div_cancel₀ _ (by positivity)
    have hrhs_mul : ((m : ℝ) * (m - 1) * (2 * m - 1) * (2 * m - s)) *
        (2 * a * k / (m * (2 * m - 1))) = s * (m - 1) * (2 * m - s) * k / m := by
      have hdiv : ((m : ℝ) * (2 * m - 1)) * (2 * a * k / (m * (2 * m - 1))) = 2 * a * k :=
        mul_div_cancel₀ _ (by positivity)
      calc ((m : ℝ) * (m - 1) * (2 * m - 1) * (2 * m - s)) *
            (2 * a * k / (m * (2 * m - 1)))
          = ((m - 1) * (2 * m - s)) *
              ((m * (2 * m - 1)) * (2 * a * k / (m * (2 * m - 1)))) := by ring
        _ = ((m - 1) * (2 * m - s)) * (2 * a * k) := by rw [hdiv]
        _ = ((2 * m * a) * (m - 1) * (2 * m - s) * k) / m := by field_simp [hm_ne]
        _ = s * (m - 1) * (2 * m - s) * k / m := by rw [h2ma]
    apply mul_left_cancel₀ (show (2 : ℝ) * m ≠ 0 by positivity)
    have hrhs_mul2 : (2 * (m : ℝ)) *
        (((m : ℝ) * (m - 1) * (2 * m - 1) * (2 * m - s)) * (2 * a * k / (m * (2 * m - 1)))) =
        s * (m - 1) * (2 * m - s) * (m - 1) := by
      rw [hrhs_mul]
      have hmdiv : (m : ℝ) * (s * (m - 1) * (2 * m - s) * k / m) =
          s * (m - 1) * (2 * m - s) * k := mul_div_cancel₀ _ hm_ne
      calc (2 * (m : ℝ)) * (s * (m - 1) * (2 * m - s) * k / m)
          = 2 * ((m : ℝ) * (s * (m - 1) * (2 * m - s) * k / m)) := by ring
        _ = 2 * (s * (m - 1) * (2 * m - s) * k) := by rw [hmdiv]
        _ = s * (m - 1) * (2 * m - s) * (2 * k) := by ring
        _ = s * (m - 1) * (2 * m - s) * (m - 1) := by rw [hm_eq]; ring
    rw [hrhs_mul2]
    calc (2 * (m : ℝ)) * (((m : ℝ) * (m - 1) * (2 * m - 1) * (2 * m - s)) *
          ((d - 0) * (a - c) - (e - c) * (a - 0)))
        = (m - 1) * (2 * m - 1) * (2 * m - s) * d * (m * (2 * m * a) - 2 * m * (m * c)) -
          (m - 1) * (2 * m - 1) * (2 * m * a) * (m * (e * (2 * m - s)) -
            (m * c) * (2 * m - s)) := by ring
      _ = (m - 1) * (2 * m - 1) * (2 * m - s) * d * (m * s - 2 * m) -
          (m - 1) * (2 * m - 1) * s * (m * (s * (1 - d)) - (2 * m - s)) := by
            rw [hcm, h2ma, he_rel]; ring
      _ = ((2 * m - s) * (m * s - 2 * m) + s ^ 2 * m) * (d * ((m - 1) * (2 * m - 1))) -
          s * ((m * s - (2 * m - s)) * ((m - 1) * (2 * m - 1))) := by ring
      _ = ((2 * m - s) * (m * s - 2 * m) + s ^ 2 * m) * (m * (1 + s)) -
          s * ((m * s - (2 * m - s)) * ((m - 1) * (2 * m - 1))) := by rw [hd_rel]
      _ = s * (m - 1) * (2 * m - s) * (m - 1) := by
          linear_combination 4 * (m : ℝ) ^ 2 * hs_sq
  have hdet3 : 0 < (!₂[d, e] 0 - !₂[(0 : ℝ), c] 0) * (!₂[a, a] 1 - !₂[(0 : ℝ), c] 1) -
      (!₂[d, e] 1 - !₂[(0 : ℝ), c] 1) * (!₂[a, a] 0 - !₂[(0 : ℝ), c] 0) := by
    rw [hdet3_eq]; positivity
  have hdet4_eq : (!₂[a, a] 0 - !₂[(0 : ℝ), c] 0) * (!₂[(0 : ℝ), 1] 1 - !₂[(0 : ℝ), c] 1) -
      (!₂[a, a] 1 - !₂[(0 : ℝ), c] 1) * (!₂[(0 : ℝ), 1] 0 - !₂[(0 : ℝ), c] 0) =
      2 * a * k / m := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc_def, ha_def]; field_simp [hm_ne]
    rw [hm_eq]; ring
  have hdet4 : 0 < (!₂[a, a] 0 - !₂[(0 : ℝ), c] 0) * (!₂[(0 : ℝ), 1] 1 - !₂[(0 : ℝ), c] 1) -
      (!₂[a, a] 1 - !₂[(0 : ℝ), c] 1) * (!₂[(0 : ℝ), 1] 0 - !₂[(0 : ℝ), c] 0) := by
    rw [hdet4_eq]; positivity
  let t₀ := mkTri !₂[0, 0] !₂[1, 0] !₂[0, b] hdet0.ne'
  let t₁ := mkTri !₂[1, 0] !₂[d, e] !₂[0, b] hdet1.ne'
  let t₂ := mkTri !₂[0, b] !₂[d, e] !₂[0, c] hdet2.ne'
  let t₃ := mkTri !₂[0, c] !₂[d, e] !₂[a, a] hdet3.ne'
  let t₄ := mkTri !₂[0, c] !₂[a, a] !₂[0, 1] hdet4.ne'
  let tri : Fin 5 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ![t₀, t₁, t₂, t₃, t₄]
  have hL01_de : 0 < b * d + e - b := by
    have h1 : 0 < (d - 1) * (b - 0) - (e - 0) * (0 - 1) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hdet1
    linarith
  have hL12_10 : 0 < (e - b) * 1 - d * 0 + b * d := by linarith
  have hL12_aa : (e - b) * a - d * a + b * d < 0 := by
    have h1 : 0 < a / (1 - a) - b := by
      rw [sub_pos, lt_div_iff₀ h1a_pos]
      have h2 : b * (1 - a) < b := mul_lt_of_lt_one_right hb_pos (by linarith)
      linarith
    have h2 : (e - b) * a - d * a + b * d = -(d - a) * (a / (1 - a) - b) := by
      rw [he_def]; field_simp [h1a_pos.ne']; ring
    rw [h2]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr had)) h1
  have hL23_aa : (e - c) * a - d * a + c * d < 0 := by
    have h1 : 0 < a / (1 - a) - c := sub_pos.mpr hc_lt_a_div
    have h2 : (e - c) * a - d * a + c * d = -(d - a) * (a / (1 - a) - c) := by
      rw [he_def]; field_simp [h1a_pos.ne']; ring
    rw [h2]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr had)) h1
  have hL34_de : 0 < (a - c) * d - a * e + a * c := by
    have h1 : 0 < (d - 0) * (a - c) - (e - c) * (a - 0) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hdet3
    linarith
  have hdisj0_rest : ∀ u ∈ ({t₁, t₂, t₃, t₄} : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))),
      Disjoint (interior t₀.closedInterior) (interior u.closedInterior) := by
    intro u hu
    refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ u (affFn b 1 (-b)) 0
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₀, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith)
      ⟨0, by
        simp only [t₀, mkTri_zero, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith⟩
      (fun j ↦ ?_)
    rcases hu with rfl | rfl | rfl | rfl <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₁, t₂, t₃, t₄, mkTri_zero,
        mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      nlinarith only [hb_pos, hbc, hc_lt_one, ha_pos, hb_lt_a, hL01_de]
  have hdisj1_rest : ∀ u ∈ ({t₂, t₃, t₄} : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))),
      Disjoint (interior t₁.closedInterior) (interior u.closedInterior) := by
    intro u hu
    refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₁ u (affFn (-(e - b)) d (-b * d)) 0
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₁, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith)
      ⟨0, by
        simp only [t₁, mkTri_zero, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith⟩
      (fun j ↦ ?_)
    rcases hu with rfl | rfl | rfl <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₂, t₃, t₄, mkTri_zero, mkTri_one,
        mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      nlinarith only [ha_pos, had, hb_pos, hbc, hc_lt_one, hL12_aa]
  have hdisj2_rest : ∀ u ∈ ({t₃, t₄} : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))),
      Disjoint (interior t₂.closedInterior) (interior u.closedInterior) := by
    intro u hu
    refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₂ u (affFn (-(e - c)) d (-c * d)) 0
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₂, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          nlinarith only [ha_pos, had, hbc])
      ⟨0, by
        simp only [t₂, mkTri_zero, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith only [ha_pos, had, hbc]⟩
      (fun j ↦ ?_)
    rcases hu with rfl | rfl <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₃, t₄, mkTri_zero, mkTri_one,
        mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      nlinarith only [ha_pos, had, hc_lt_one, hL23_aa]
  have hdisj34 : Disjoint (interior t₃.closedInterior) (interior t₄.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₃ t₄ (affFn (-(a - c)) a (-a * c)) 0
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₃, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith)
      ⟨1, by
        simp only [t₃, mkTri_one, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith⟩
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t₄, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          nlinarith only [ha_pos, hc_lt_one])
  have hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior) := by
    have h01 := hdisj0_rest t₁ (Set.mem_insert _ _)
    have h02 := hdisj0_rest t₂ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h03 := hdisj0_rest t₃ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))
    have h04 := hdisj0_rest t₄ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ rfl)))
    have h12 := hdisj1_rest t₂ (Set.mem_insert _ _)
    have h13 := hdisj1_rest t₃ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h14 := hdisj1_rest t₄ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h23 := hdisj2_rest t₃ (Set.mem_insert _ _)
    have h24 := hdisj2_rest t₄ (Set.mem_insert_of_mem _ rfl)
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.onFun, tri,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact h14
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hij
    · exact h23
    · exact h24
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hij
    · exact hdisj34
    · exact h04.symm
    · exact h14.symm
    · exact h24.symm
    · exact hdisj34.symm
    · exact absurd rfl hij
  have hde_line : a * d + (1 - a) * e = a := by rw [he_def]; field_simp [h1a_pos.ne']; ring
  have hde_sub : d - e = (d - a) / (1 - a) := by rw [he_def]; field_simp [h1a_pos.ne']; ring
  have hd_pos : 0 < d := by linarith
  have hsub : ∀ i : Fin 5, (tri i).closedInterior ⊆ (Polygon.kiteDart a).enclosedRegion := by
    intro i; fin_cases i
    · exact thm5_t0_subset ha_pos ha_lt_half hb_pos hb_lt_a hdet0.ne'
    · exact thm5_t1_subset ha_pos ha_lt_half hb_pos hb_lt_a hd_pos he_pos hde_line hdet1.ne'
    · exact thm5_t2_subset ha_pos ha_lt_half hb_pos hbc hc_lt_one hd_pos he_pos hde_line
        hc_lt_a_div hde_sub had hdet2.ne'
    · exact thm5_t3_subset ha_pos ha_lt_half hc_pos hc_lt_one hd_pos he_pos hde_line
        hc_lt_a_div hde_sub had hdet3.ne'
    · exact thm5_t4_subset ha_pos ha_lt_half hc_pos hc_lt_one hdet4.ne'
  have hv₀ : t₀.volume = a / m := by
    rw [mkTri_volume_of_pos _ _ _ hdet0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hb_def, ha_def]; field_simp; ring
  have hv₁ : t₁.volume = a * ((m : ℝ) ^ 2 - 3 * m + 1) / (m * (2 * m - 1)) := by
    rw [mkTri_volume_of_pos _ _ _ hdet1, hdet1_eq]; ring
  have hv₂ : t₂.volume = a / (2 * m - 1) := by
    rw [mkTri_volume_of_pos _ _ _ hdet2, hdet2_eq]; ring
  have hv₃ : t₃.volume = a * k / (m * (2 * m - 1)) := by
    rw [mkTri_volume_of_pos _ _ _ hdet3, hdet3_eq]; ring
  have hv₄ : t₄.volume = a * k / m := by
    rw [mkTri_volume_of_pos _ _ _ hdet4, hdet4_eq]; ring
  rw [ha_eq_input]
  subst hm_nat
  exact ⟨ha_pos, ha_ne_half, tri, hdisj, hsub, hv₀, hv₁, hv₂, hv₃, hv₄⟩

/-- **Theorem 5 (Deng–Praton)**: For every integer $k \ge 1$, the equidissection spectrum of
$Q(\sqrt{2k+1}/(4k+2))$ contains an odd integer (specifically $8k^2 + 6k + 1$). -/
theorem theorem_five_nonconvex_kite_odd_radical {k : ℕ} (hk : 1 ≤ k) :
    ∃ u ∈ (Polygon.kiteDart (Real.sqrt (2 * k + 1) / (4 * k + 2))).equidissectionSpectrum,
      Odd u := by
  let a : ℝ := Real.sqrt (2 * k + 1) / (4 * k + 2)
  let m : ℕ := 2 * k + 1
  obtain ⟨ha_pos, ha_ne_half, tri, hdisj, hsub, hv₀, hv₁, hv₂, hv₃, hv₄⟩ :=
    thm5_exists_dissection hk
  have hm_ge : 3 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm_ge
    linarith
  have h2m1_ne : 2 * (m : ℝ) - 1 ≠ 0 := h2m1_pos.ne'
  have hm2 : 3 * m ≤ m ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right m hm_ge
  let w : Fin 5 → ℕ := ![2 * m - 1, m ^ 2 - 3 * m + 1, m, k, k * (2 * m - 1)]
  have hw_pos : ∀ i : Fin 5, 0 < w i := fun i ↦ by
    fin_cases i <;> dsimp [w]
    · omega
    · omega
    · omega
    · omega
    · exact Nat.mul_pos (by omega) (by omega)
  have hcast_m2 : ((m ^ 2 - 3 * m + 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 3 * m + 1 := by
    have h1 : (((m ^ 2 - 3 * m + 1 : ℕ) : ℤ) : ℝ) = (m : ℝ) ^ 2 - 3 * m + 1 := by
      zify [hm2]
    simpa only [Int.cast_natCast] using h1
  have hcast_2m : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    have h1 : (((2 * m - 1 : ℕ) : ℤ) : ℝ) = 2 * (m : ℝ) - 1 := by
      zify [show 1 ≤ 2 * m by omega]
    simpa only [Int.cast_natCast] using h1
  have hcast_k2m : ((k * (2 * m - 1) : ℕ) : ℝ) = (k : ℝ) * (2 * (m : ℝ) - 1) := by
    rw [Nat.cast_mul, hcast_2m]
  have hvol_scale : ∀ i : Fin 5, (tri i).volume =
      a / ((m : ℝ) * (2 * m - 1)) * (w i : ℝ) := by
    intro i; fin_cases i
    · dsimp [w]; rw [hv₀, hcast_2m]; dsimp [a, m]; field_simp
      exact (div_self (by positivity)).symm
    · dsimp [w]; rw [hv₁, hcast_m2]; dsimp [a, m]; field_simp
    · dsimp [w]; rw [hv₂]; dsimp [a, m]; field_simp
    · dsimp [w]; rw [hv₃]; dsimp [a, m]; field_simp
    · dsimp [w]; rw [hv₄, hcast_k2m]; dsimp [a, m]; field_simp
      exact (div_self (by positivity)).symm
  have hw_sum : ∑ i : Fin 5, w i = 8 * k ^ 2 + 6 * k + 1 := by
    have hsum_w : ∑ i : Fin 5, w i =
        (2 * m - 1) + (m ^ 2 - 3 * m + 1) + m + k + k * (2 * m - 1) := by
      simp [Fin.sum_univ_five, w, add_assoc]
    rw [hsum_w]
    zify [hm2, show 1 ≤ 2 * m by omega]
    have hm_z : (m : ℤ) = 2 * (k : ℤ) + 1 := by dsimp [m]
    rw [hm_z]; ring
  have hsum : ∑ i : Fin 5, (tri i).volume =
      MeasureTheory.volume.real (Polygon.kiteDart a).enclosedRegion := by
    rw [Polygon.measureReal_enclosedRegion_kiteDart ha_pos ha_ne_half]
    simp_rw [hvol_scale]
    rw [← Finset.mul_sum, ← Nat.cast_sum, hw_sum]
    have hprod : ((8 * k ^ 2 + 6 * k + 1 : ℕ) : ℝ) = (m : ℝ) * (2 * m - 1) := by
      dsimp [m]; push_cast; ring
    rw [hprod, div_mul_cancel₀ _ (mul_ne_zero hm_ne h2m1_ne)]
  have hratio : ∀ i j : Fin 5, (tri i).volume * (w j : ℝ) = (tri j).volume * (w i : ℝ) := by
    intro i j; rw [hvol_scale i, hvol_scale j]; ring
  have hmain := Polygon.lemma_one_of_sum_volume_eq (Polygon.isSimple_kiteDart ha_pos ha_ne_half)
    (by norm_num) tri hdisj hsub hsum w hw_pos hratio
  refine ⟨8 * k ^ 2 + 6 * k + 1, hw_sum ▸ hmain, ⟨4 * k ^ 2 + 3 * k, by ring⟩⟩

/-- **Corollary to Theorem 5 for quadratic-irrational darts**: For every integer $k \ge 1$, the
equidissection spectrum of the affine-corresponding dart
$D((4k + 1 + \sqrt{2k+1}) / (4k))$ contains an odd integer. -/
theorem corollary_five_dart_quadratic_odd_radical {k : ℕ} (hk : 1 ≤ k) :
    ∃ u ∈ (Polygon.dart
      ((4 * (k : ℝ) + 1 + Real.sqrt (2 * k + 1)) / (4 * k))).equidissectionSpectrum, Odd u := by
  let s : ℝ := Real.sqrt (2 * k + 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < 2 * k + 1 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm_pos
  have hs_sq : s ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt hm_pos.le
  let a₀ : ℝ := (4 * (k : ℝ) + 1 + s) / (4 * (k : ℝ))
  have ha_gt_one : 1 < a₀ := by
    dsimp [a₀]
    rw [one_lt_div (by positivity)]
    linarith
  have hconj : (a₀ - 1) / (2 * a₀ - 1) = s / (4 * k + 2) := by
    have ha₀_sub : a₀ - 1 = (1 + s) / (4 * (k : ℝ)) := by
      dsimp [a₀]; rw [div_sub_one (by positivity)]; ring
    have h2a₀_sub : 2 * a₀ - 1 = (2 * s * (s + 1)) / (4 * (k : ℝ)) := by
      apply mul_left_cancel₀ (show (4 * (k : ℝ)) ≠ 0 by positivity)
      have hmul_a : (4 * (k : ℝ)) * a₀ = 4 * k + 1 + s := by
        dsimp [a₀]; exact mul_div_cancel₀ _ (by positivity)
      have hmul_rhs : (4 * (k : ℝ)) * ((2 * s * (s + 1)) / (4 * k)) = 2 * s * (s + 1) :=
        mul_div_cancel₀ _ (by positivity)
      rw [hmul_rhs]
      calc (4 * (k : ℝ)) * (2 * a₀ - 1) = 2 * ((4 * (k : ℝ)) * a₀) - 4 * k := by ring
        _ = 2 * (4 * k + 1 + s) - 4 * k := by rw [hmul_a]
        _ = 2 * s * (s + 1) := by linear_combination -2 * hs_sq
    rw [ha₀_sub, h2a₀_sub, div_div_div_cancel_right₀ (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -2 * (s + 1) * hs_sq
  change ∃ u ∈ (Polygon.dart a₀).equidissectionSpectrum, Odd u
  rw [Polygon.equidissectionSpectrum_dart_eq_kiteDart ha_gt_one, hconj]
  exact theorem_five_nonconvex_kite_odd_radical hk

/-! ### Theorem 6: Odd Equidissections of Kites $Q(\sqrt{m}/2)$ -/

/-- **Theorem 6 (Deng–Praton)**: Suppose $m > 1$ is an odd integer. Then the equidissection
spectrum of the kite $Q(\sqrt{m}/2)$ contains an odd integer. -/
theorem theorem_six_kite_odd_radical {m : ℕ} (hm_gt : 1 < m) (hm_odd : Odd m) :
    ∃ w ∈ (Polygon.kiteDart (Real.sqrt m / 2)).equidissectionSpectrum, Odd w := by
  obtain ⟨k, rfl⟩ := hm_odd
  have hk : 1 ≤ k := by omega
  obtain ⟨n, hn_nat⟩ : ∃ n : ℕ, n = 2 * k + 1 := ⟨_, rfl⟩
  have hn_ge_nat : 3 ≤ n := by omega
  have hn_ge : (3 : ℝ) ≤ n := by exact_mod_cast hn_ge_nat
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_eq : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hn_nat
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := by rw [hs_def]; exact Real.sq_sqrt hn_pos.le
  have hs_gt_one : 1 < s := by nlinarith only [hs_pos, hs_sq, hn_ge]
  have hs_lt_n : s < (n : ℝ) := by nlinarith only [hs_pos, hs_sq, hn_ge]
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = s / (2 * (n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = s / 2 := ⟨_, rfl⟩
  have hb_eq_input : Real.sqrt ((2 * k + 1 : ℕ) : ℝ) / 2 = b := by
    rw [hb_def, hs_def, hn_nat]
  rw [hb_eq_input]
  have ha_pos : 0 < a := by rw [ha_def]; positivity
  have ha_lt_half : a < 1 / 2 := by
    rw [ha_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb_gt_half : 1 / 2 < b := by rw [hb_def]; linarith
  have hb_pos : 0 < b := by linarith
  have hba : b = (n : ℝ) * a := by rw [hb_def, ha_def]; field_simp [hn_pos.ne']
  have hab : a < b := by
    rw [hba]; exact lt_mul_of_one_lt_left ha_pos (by linarith)
  obtain ⟨u, hu_spec, hu_odd⟩ := theorem_five_nonconvex_kite_odd_radical hk
  have hu_eq : u ∈ (Polygon.kiteDart a).equidissectionSpectrum := by
    have : Real.sqrt (2 * k + 1) / (4 * k + 2) = a := by
      rw [ha_def, hs_def, hn_eq]; ring
    rwa [this] at hu_spec
  have hu_pos : 0 < u :=
    (Polygon.isSimple_kiteDart ha_pos ha_lt_half.ne).pos_of_mem_equidissectionSpectrum hu_eq
  obtain ⟨D₀, hD₀_eq, hD₀_card⟩ := Polygon.mem_equidissectionSpectrum_iff.mp hu_eq
  have hD₀_vol : ∀ t ∈ D₀, t.volume = a / (u : ℝ) := fun t ht ↦ by
    rw [hD₀_eq.volume_eq_div_card ht, hD₀_card,
      Polygon.measureReal_enclosedRegion_kiteDart ha_pos ha_lt_half.ne]
  have hdet_bot : 0 < (!₂[b, b] 0 - !₂[(1 : ℝ), 0] 0) * (!₂[a, a] 1 - !₂[(1 : ℝ), 0] 1) -
      (!₂[b, b] 1 - !₂[(1 : ℝ), 0] 1) * (!₂[a, a] 0 - !₂[(1 : ℝ), 0] 0) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hdet_top : 0 < (!₂[a, a] 0 - !₂[(0 : ℝ), 1] 0) * (!₂[b, b] 1 - !₂[(0 : ℝ), 1] 1) -
      (!₂[a, a] 1 - !₂[(0 : ℝ), 1] 1) * (!₂[b, b] 0 - !₂[(0 : ℝ), 1] 0) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  let wBot := mkTri !₂[1, 0] !₂[b, b] !₂[a, a] hdet_bot.ne'
  let wTop := mkTri !₂[0, 1] !₂[a, a] !₂[b, b] hdet_top.ne'
  have hwBot_vol : wBot.volume = ((u * k : ℕ) : ℝ) * (a / (u : ℝ)) := by
    rw [mkTri_volume_of_pos _ _ _ hdet_bot]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
    rw [hba, hn_eq]; push_cast; field_simp; ring
  have hwTop_vol : wTop.volume = ((u * k : ℕ) : ℝ) * (a / (u : ℝ)) := by
    rw [mkTri_volume_of_pos _ _ _ hdet_top]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
    rw [hba, hn_eq]; push_cast; field_simp; ring
  have huk_pos : 0 < u * k := Nat.mul_pos hu_pos hk
  obtain ⟨D₁, hD₁_card, hD₁_disj, hD₁_cov, hD₁_vol⟩ := wBot.exists_equidissection_of_pos huk_pos
  obtain ⟨D₂, hD₂_card, hD₂_disj, hD₂_cov, hD₂_vol⟩ := wTop.exists_equidissection_of_pos huk_pos
  have hD₁_eq : EuclideanGeometry.IsTriangleEquidissection wBot.closedInterior D₁ :=
    ⟨⟨hD₁_disj, hD₁_cov⟩, a / (u : ℝ), fun t ht ↦ by
      rw [hD₁_vol t ht, hwBot_vol, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr huk_pos.ne')]⟩
  have hD₂_eq : EuclideanGeometry.IsTriangleEquidissection wTop.closedInterior D₂ :=
    ⟨⟨hD₂_disj, hD₂_cov⟩, a / (u : ℝ), fun t ht ↦ by
      rw [hD₂_vol t ht, hwTop_vol, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr huk_pos.ne')]⟩
  let R : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![(Polygon.kiteDart a).enclosedRegion, wBot.closedInterior, wTop.closedInterior]
  let D : Fin 3 → Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := ![D₀, D₁, D₂]
  have hwBot_sub : wBot.closedInterior ⊆ (Polygon.kiteDart b).enclosedRegion := by
    refine Polygon.closedInterior_subset_kiteDart_of_convex hb_gt_half wBot fun j ↦ ?_
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wBot, mkTri_zero, mkTri_one,
        mkTri_two, Polygon.mem_kiteDartConvexRegion_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
    · exact ⟨hb_pos.le, hb_pos.le, by nlinarith only [hb_gt_half], by nlinarith only [hb_gt_half]⟩
    · exact ⟨ha_pos.le, ha_pos.le, by nlinarith only [ha_pos, hab], by nlinarith only [ha_pos, hab]⟩
  have hwTop_sub : wTop.closedInterior ⊆ (Polygon.kiteDart b).enclosedRegion := by
    refine Polygon.closedInterior_subset_kiteDart_of_convex hb_gt_half wTop fun j ↦ ?_
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wTop, mkTri_zero, mkTri_one,
        mkTri_two, Polygon.mem_kiteDartConvexRegion_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
    · exact ⟨ha_pos.le, ha_pos.le, by nlinarith only [ha_pos, hab], by nlinarith only [ha_pos, hab]⟩
    · exact ⟨hb_pos.le, hb_pos.le, by nlinarith only [hb_gt_half], by nlinarith only [hb_gt_half]⟩
  have hdisj01 : Disjoint (interior (Polygon.kiteDart a).enclosedRegion)
      (interior wBot.closedInterior) := by
    rw [Polygon.enclosedRegion_kiteDart_eq_union ha_pos ha_lt_half.ne]
    refine disjoint_left.mpr fun x hx0 hx1 ↦ ?_
    have hx_bot_le : x 1 ≤ x 0 := by
      have hsub := tri_affineMap_le_closedInterior_of_forall wBot (affFn (-1) 1 0) (c := 0)
        (fun j ↦ by
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wBot, mkTri_zero,
            mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
            linarith) x (interior_subset hx1)
      simp only [affFn_apply] at hsub; linarith
    have hx_bot_gt : a < a * x 0 + (1 - a) * x 1 := by
      have hlt := Convex.lt_of_mem_interior_of_affineMap_le (affFn (-a) (-(1 - a)) a) (c := 0)
        (tri_affineMap_le_closedInterior_of_forall wBot _ (c := 0) (fun j ↦ by
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wBot,
            mkTri_zero, mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> linarith))
        ⟨wBot.points 1, wBot.point_mem_closedInterior 1, by
          simp only [wBot, mkTri_one, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith⟩ hx1
      simp only [affFn_apply] at hlt; linarith
    have hx_mem : x ∈ Polygon.kiteDartNonconvexRegion a := by
      rw [← Polygon.enclosedRegion_kiteDart_of_lt_half ha_pos ha_lt_half,
        Polygon.enclosedRegion_kiteDart_eq_union ha_pos ha_lt_half.ne]
      exact interior_subset hx0
    rw [Polygon.mem_kiteDartNonconvexRegion_iff] at hx_mem
    rcases hx_mem.2.2 with h1 | h2
    · linarith
    · have : a * x 0 + (1 - a) * x 1 ≤ a * x 1 + (1 - a) * x 0 := by
        nlinarith only [ha_lt_half, hx_bot_le]
      linarith
  have hdisj02 : Disjoint (interior (Polygon.kiteDart a).enclosedRegion)
      (interior wTop.closedInterior) := by
    rw [Polygon.enclosedRegion_kiteDart_eq_union ha_pos ha_lt_half.ne]
    refine disjoint_left.mpr fun x hx0 hx2 ↦ ?_
    have hx_top_le : x 0 ≤ x 1 := by
      have hsub := tri_affineMap_le_closedInterior_of_forall wTop (affFn 1 (-1) 0) (c := 0)
        (fun j ↦ by
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wTop, mkTri_zero,
            mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
            linarith) x (interior_subset hx2)
      simp only [affFn_apply] at hsub; linarith
    have hx_top_gt : a < a * x 1 + (1 - a) * x 0 := by
      have hlt := Convex.lt_of_mem_interior_of_affineMap_le (affFn (-(1 - a)) (-a) a) (c := 0)
        (tri_affineMap_le_closedInterior_of_forall wTop _ (c := 0) (fun j ↦ by
          fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wTop,
            mkTri_zero, mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> linarith))
        ⟨wTop.points 2, wTop.point_mem_closedInterior 2, by
          simp only [wTop, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith⟩ hx2
      simp only [affFn_apply] at hlt; linarith
    have hx_mem : x ∈ Polygon.kiteDartNonconvexRegion a := by
      rw [← Polygon.enclosedRegion_kiteDart_of_lt_half ha_pos ha_lt_half,
        Polygon.enclosedRegion_kiteDart_eq_union ha_pos ha_lt_half.ne]
      exact interior_subset hx0
    rw [Polygon.mem_kiteDartNonconvexRegion_iff] at hx_mem
    rcases hx_mem.2.2 with h1 | h2
    · have : a * x 1 + (1 - a) * x 0 ≤ a * x 0 + (1 - a) * x 1 := by
        nlinarith only [ha_lt_half, hx_top_le]
      linarith
    · linarith
  have hdisj12 : Disjoint (interior wBot.closedInterior) (interior wTop.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      wBot wTop (affFn (-1) 1 0) 0
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wBot, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith)
      ⟨0, by
        simp only [wBot, mkTri_zero, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith⟩
      (fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wTop, mkTri_zero,
          mkTri_one, mkTri_two, affFn_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith)
  have hR_disj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (R i)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.onFun]
    · exact absurd rfl hij
    · exact hdisj01
    · exact hdisj02
    · exact hdisj01.symm
    · exact absurd rfl hij
    · exact hdisj12
    · exact hdisj02.symm
    · exact hdisj12.symm
    · exact absurd rfl hij
  have hD₁_vol_eq : ∀ t ∈ D₁, t.volume = a / (u : ℝ) := fun t ht ↦ by
    rw [hD₁_vol t ht, hwBot_vol,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr huk_pos.ne')]
  have hD₂_vol_eq : ∀ t ∈ D₂, t.volume = a / (u : ℝ) := fun t ht ↦ by
    rw [hD₂_vol t ht, hwTop_vol,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr huk_pos.ne')]
  have hD_all : ∀ i : Fin 3,
      EuclideanGeometry.IsTriangleEquidissection (R i) (D i) ∧ ∀ t ∈ D i, t.volume = a / u := by
    intro i; fin_cases i
    · exact ⟨hD₀_eq, hD₀_vol⟩
    · exact ⟨hD₁_eq, hD₁_vol_eq⟩
    · exact ⟨hD₂_eq, hD₂_vol_eq⟩
  have hR_cov : (⋃ i : Fin 3, R i) = (Polygon.kiteDart b).enclosedRegion := by
    classical
    let T_all : Finset (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) := Finset.univ.biUnion D
    have hT_sub : ∀ t ∈ T_all, t.closedInterior ⊆ (Polygon.kiteDart b).enclosedRegion := by
      intro t ht
      obtain ⟨i, _, htD⟩ := Finset.mem_biUnion.mp ht
      have hti : t.closedInterior ⊆ R i := (hD_all i).1.1.subset_of_mem htD
      fin_cases i
      · exact hti.trans (Polygon.enclosedRegion_kiteDart_mono ha_pos hab.le ha_lt_half.ne
          hb_gt_half.ne')
      · exact hti.trans hwBot_sub
      · exact hti.trans hwTop_sub
    have hT_disj : (T_all : Set (Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
        (fun t ↦ interior t.closedInterior) := fun t₁ ht₁ t₂ ht₂ hne ↦ by
      obtain ⟨i₁, _, ht₁D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁)
      obtain ⟨i₂, _, ht₂D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂)
      by_cases hieq : i₁ = i₂
      · subst hieq; exact (hD_all i₁).1.1.1 ht₁D ht₂D hne
      · exact (hR_disj (Set.mem_univ i₁) (Set.mem_univ i₂) hieq).mono
          (interior_mono ((hD_all i₁).1.1.subset_of_mem ht₁D))
          (interior_mono ((hD_all i₂).1.1.subset_of_mem ht₂D))
    have hcard_all : T_all.card = u * (2 * k + 1) := by
      have hpair : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint D :=
        fun i _ j _ hne ↦ Finset.disjoint_left.mpr fun t hti htj ↦ by
          obtain ⟨z, hz⟩ : (interior t.closedInterior).Nonempty :=
            t.convexHull_eq_closedInterior ▸ t.nonempty_interior_convexHull
          exact disjoint_left.mp (hR_disj (Set.mem_univ i) (Set.mem_univ j) hne)
            (interior_mono ((hD_all i).1.1.subset_of_mem hti) hz)
            (interior_mono ((hD_all j).1.1.subset_of_mem htj) hz)
      rw [Finset.card_biUnion hpair, Fin.sum_univ_three]
      simp [D, hD₀_card, hD₁_card, hD₂_card]; ring
    have hT_sum : ∑ t ∈ T_all, t.volume =
        MeasureTheory.volume.real (Polygon.kiteDart b).enclosedRegion := by
      have hconst : ∑ t ∈ T_all, t.volume = (T_all.card : ℝ) * (a / u) := by
        rw [Finset.sum_congr rfl fun t ht ↦ by
          obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp ht
          exact (hD_all i).2 t hti, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, hcard_all, Polygon.measureReal_enclosedRegion_kiteDart hb_pos hb_gt_half.ne']
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
      rw [hba, hn_eq]; field_simp
    have hT_all_dis :=
      (Polygon.isSimple_kiteDart hb_pos hb_gt_half.ne').isTriangleDissection_of_sum_volume_eq
        hT_sub hT_disj hT_sum
    rw [← hT_all_dis.2]
    ext z
    simp only [mem_iUnion, T_all, Finset.mem_biUnion, Finset.mem_univ, true_and, exists_prop]
    refine ⟨fun ⟨i, hzi⟩ ↦ ?_, fun ⟨t, ⟨i, htD⟩, hzt⟩ ↦ ⟨i, (hD_all i).1.1.subset_of_mem htD hzt⟩⟩
    rw [← (hD_all i).1.1.2] at hzi
    obtain ⟨t, htD, hzt⟩ := mem_iUnion₂.mp hzi
    exact ⟨t, ⟨i, htD⟩, hzt⟩
  obtain ⟨T_final, hT_eq, hT_card⟩ :=
    EuclideanGeometry.IsTriangleDissection.exists_equidissection_of_region_partition
      R hR_disj hR_cov (a / u) D hD_all
  have hcard_eq : ∑ i : Fin 3, (D i).card = u * (2 * k + 1) := by
    rw [Fin.sum_univ_three]; simp [D, hD₀_card, hD₁_card, hD₂_card]; ring
  refine ⟨u * (2 * k + 1), Polygon.mem_equidissectionSpectrum_iff.mpr ⟨T_final, hT_eq, ?_⟩, ?_⟩
  · rw [hT_card, hcard_eq]
  · exact hu_odd.mul ⟨k, rfl⟩

end Papers.arxiv_2308_06423

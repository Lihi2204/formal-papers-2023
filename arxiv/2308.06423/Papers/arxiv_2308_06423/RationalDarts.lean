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
# Odd Equidissections of Rational Darts $D(r / (2s))$

Formalization of Theorems 2, 3, and 4 (together with the $a = 11/10$ example and the $r \not\equiv s
\pmod 4$ corollary) from Section 2 of Yusong Deng and Iwan Praton, *Equidissections of darts*
(`main.tex`, `arXiv:2308.06423`).

## Main declarations

* `Papers.arxiv_2308_06423.theorem_two_dart_rational_ge`: for positive integers $r, s$ with
  $r > 2s$, every integer $r + 2k$ ($k \ge 0$) belongs to
  `Polygon.equidissectionSpectrum (Polygon.dart (r / (2 * s)))`.
* `Papers.arxiv_2308_06423.theorem_three_dart_even_s`: when $s$ is even in the rational dart
  setting, `Polygon.equidissectionSpectrum (Polygon.dart (r / (2 * s)))` contains an odd integer
  strictly smaller than $r$ (specifically $r - s$).
* `Papers.arxiv_2308_06423.theorem_four_dart_odd_s_factor`: when $s$ is odd and $r - s$ has an
  odd factor $t > r - 2s$, `Polygon.equidissectionSpectrum (Polygon.dart (r / (2 * s)))` contains
  an odd integer strictly smaller than $r$ (specifically $2(r - s) - t$).
* `Papers.arxiv_2308_06423.nine_mem_equidissectionSpectrum_dart_eleven_tenths` and
  `Papers.arxiv_2308_06423.corollary_four_dart_odd_s_not_mod_four`: concrete witness
  $9 \in S(D(11/10))$ and the congruence criterion $2s < r < 3s$, $r \not\equiv s \pmod 4$.

## Source correspondence

* `main.tex` (`arXiv:2308.06423`):
  - Section 2, Theorem at lines 42--44 (proof lines 46--76, Figure 1 left):
    `Papers.arxiv_2308_06423.theorem_two_dart_rational_ge`.
  - Section 2, Theorem at lines 80--82 (proof lines 84--90, Figure 1 right):
    `Papers.arxiv_2308_06423.theorem_three_dart_even_s`.
  - Section 2, Theorem at lines 94--96 (proof lines 98--118, Figure 1 right):
    `Papers.arxiv_2308_06423.theorem_four_dart_odd_s_factor`.
  - Section 2, lines 120--122:
    `Papers.arxiv_2308_06423.nine_mem_equidissectionSpectrum_dart_eleven_tenths`,
    `Papers.arxiv_2308_06423.corollary_four_dart_odd_s_not_mod_four`.

## Formalization Notes

* In `main.tex:75` (proof of Theorem 2), the formula for $q$ is printed as $q = r(t - r - 2s)/(2st)$
  instead of $q = r(t - r + 2s)/(2st)$ (while the subsequent area formulas $(r - 2s)(t - r)/(4st)$,
  $(r - 2s)(t - r + 2s)/(4st)$, and $(2r - 2s)(r - s)/(4st)$ match $q = r(t - r + 2s)/(2st)$ and
  $p = q + (r - 2s)/t$). At $t = r$ ($k = 0$), the first triangle degenerates to area $0$ and the
  remaining two triangles partition $D(a)$ with weights $s$ and $r - s$ summing to $r$.
-/

@[expose] public section

namespace Papers.arxiv_2308_06423

open MeasureTheory Module Set
open scoped EuclideanGeometry

section Helpers

private noncomputable def affFunctional (c₀ c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (c₀ • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0 +
    c₁ • EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c₂

@[simp] private lemma affFunctional_apply (c₀ c₁ c₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    affFunctional c₀ c₁ c₂ p = c₀ * p 0 + c₁ * p 1 + c₂ := by simp [affFunctional]

private lemma det2_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : x ≠ 0 := hx.ne'

private noncomputable def planeTri (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hne : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![p₀, p₁, p₂],
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      (by
        simpa only [vsub_eq_sub, PiLp.sub_apply,
          EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hne)⟩

@[simp] private lemma planeTri_zero (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (hne) :
    (planeTri p₀ p₁ p₂ hne).points 0 = p₀ := rfl
@[simp] private lemma planeTri_one (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (hne) :
    (planeTri p₀ p₁ p₂ hne).points 1 = p₁ := rfl
@[simp] private lemma planeTri_two (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (hne) :
    (planeTri p₀ p₁ p₂ hne).points 2 = p₂ := rfl

private lemma planeTri_volume_of_pos (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) :
    (planeTri p₀ p₁ p₂ hpos.ne').volume =
      2⁻¹ * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)) := by
  rw [← (planeTri p₀ p₁ p₂ hpos.ne').abs_signedArea_toPolygon_eq_volume
      EuclideanGeometry.stdPlaneOrientation,
    Polygon.signedArea_three, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  simp only [Affine.Triangle.toPolygon, vsub_eq_sub, PiLp.sub_apply,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  exact congrArg (2⁻¹ * ·) (abs_of_pos hpos)

private lemma one_lt_ratDart {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    (1 : ℝ) < (r : ℝ) / (2 * (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  rw [one_lt_div hs_pos]
  exact_mod_cast hrs

private lemma dart_slant_lower {a x y : ℝ} (ha : 1 < a) (hx : x ≤ a)
    (hxy : (a - 1) * y ≤ a * (x - 1)) : a * (y - 1) ≤ (a - 1) * x := by
  have hid : (a - 1) * (a * (y - 1) - (a - 1) * x) =
      (2 * a - 1) * (x - a) + a * ((a - 1) * y - a * (x - 1)) := by ring
  have hneg : (a - 1) * (a * (y - 1) - (a - 1) * x) ≤ 0 := by
    rw [hid]
    have h1 : (2 * a - 1) * (x - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : a * ((a - 1) * y - a * (x - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hle : a * (y - 1) - (a - 1) * x ≤ 0 := nonpos_of_mul_nonpos_right hneg (by linarith)
  linarith

private lemma pairwiseDisjoint_tri3
    {t₀ t₁ t₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h01 : Disjoint (interior t₀.closedInterior) (interior t₁.closedInterior))
    (h02 : Disjoint (interior t₀.closedInterior) (interior t₂.closedInterior))
    (h12 : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior)) :
    Set.PairwiseDisjoint Set.univ (fun i : Fin 3 ↦ interior (![t₀, t₁, t₂] i).closedInterior) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;> simp only [Function.onFun] at hij ⊢
  exacts [(hij rfl).elim, h01, h02, h01.symm, (hij rfl).elim, h12, h02.symm, h12.symm,
    (hij rfl).elim]

end Helpers

/-! ### Theorem 2: Odd Equidissections of Size $r + 2k$ ($k \ge 0$) -/

private lemma theorem_two_zero_case {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    r ∈ (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).equidissectionSpectrum := by
  have ha : (1 : ℝ) < (r : ℝ) / (2 * (s : ℝ)) := one_lt_ratDart hs hrs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hrs_real : (2 : ℝ) * s < r := by exact_mod_cast hrs
  let a : ℝ := (r : ℝ) / (2 * (s : ℝ))
  let p : ℝ := (2 * (r : ℝ) - 2 * s) / r
  have hp_gt : 1 < p := by
    dsimp [p]; rw [one_lt_div hr_pos]; linarith
  have hp_lt : p < a := by
    dsimp [p, a]; rw [div_lt_div_iff₀ hr_pos h2s_pos]
    nlinarith [sq_nonneg ((r : ℝ) - 2 * s)]
  have hdet0 : 0 < (!₂[(1 : ℝ), 0] 0 - !₂[(1 : ℝ), 1] 0) * (!₂[p, 1] 1 - !₂[(1 : ℝ), 1] 1) -
      (!₂[(1 : ℝ), 0] 1 - !₂[(1 : ℝ), 1] 1) * (!₂[p, 1] 0 - !₂[(1 : ℝ), 1] 0) := by
    simp; linarith
  have hdet1 : 0 < (!₂[p, (1 : ℝ)] 0 - !₂[(0 : ℝ), 1] 0) * (!₂[a, a] 1 - !₂[(0 : ℝ), 1] 1) -
      (!₂[p, (1 : ℝ)] 1 - !₂[(0 : ℝ), 1] 1) * (!₂[a, a] 0 - !₂[(0 : ℝ), 1] 0) := by
    simp; nlinarith
  let t₀ := planeTri !₂[1, 1] !₂[1, 0] !₂[p, 1] hdet0.ne'
  let t₁ := planeTri !₂[0, 1] !₂[p, 1] !₂[a, a] hdet1.ne'
  let tri : Fin 2 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ![t₀, t₁]
  have hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior) := by
    have hsep := Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₁ (affFunctional 0 1 (-1)) 0
      (fun k ↦ by fin_cases k <;> simp [t₀]) ⟨1, by simp [t₀]⟩
      (fun k ↦ by fin_cases k <;> simp [t₁]; linarith)
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;>
      simp only [Function.onFun, tri] at hij ⊢
    exacts [(hij rfl).elim, hsep, hsep.symm, (hij rfl).elim]
  have hline : a * (p - 1) = (a - 1) * 1 := by
    dsimp [a, p]; field_simp; ring
  have hsub : ∀ i : Fin 2, (tri i).closedInterior ⊆ (Polygon.dart a).enclosedRegion := by
    intro i; fin_cases i
    · refine Polygon.closedInterior_subset_dartRegion_of_bot ha t₀ fun k ↦ ?_
      fin_cases k
      · simp [t₀]; linarith
      · simp [t₀]; linarith
      · simp only [t₀]
        exact ⟨hp_gt.le, dart_slant_lower ha hp_lt.le hline.ge, hline.le⟩
    · refine Polygon.closedInterior_subset_dartRegion_of_top ha t₁ fun k ↦ ?_
      fin_cases k
      · simp [t₁]; linarith
      · dsimp [t₁, planeTri]
        exact ⟨le_rfl, dart_slant_lower ha hp_lt.le hline.ge, by linarith [hline]⟩
      · dsimp [t₁, planeTri]
        exact ⟨ha.le, (mul_comm a (a - 1)).le, (mul_comm a (a - 1)).le⟩
  have hv₀ : t₀.volume = ((r : ℝ) - 2 * s) / (2 * r) := by
    rw [planeTri_volume_of_pos _ _ _ hdet0]; simp [p]; field_simp; ring
  have hv₁ : t₁.volume = ((r : ℝ) - 2 * s) * (r - s) / (2 * s * r) := by
    rw [planeTri_volume_of_pos _ _ _ hdet1]; simp [a, p]; field_simp
  have hsum : ∑ i : Fin 2, (tri i).volume =
      MeasureTheory.volume.real (Polygon.dart a).enclosedRegion := by
    rw [Fin.sum_univ_two, Polygon.measureReal_enclosedRegion_dart ha]
    dsimp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hv₀, hv₁]; field_simp; ring
  let w : Fin 2 → ℕ := ![s, r - s]
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> dsimp [w] <;> omega
  have hratio : ∀ i j : Fin 2, (tri i).volume * (w j : ℝ) = (tri j).volume * (w i : ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, tri, Matrix.cons_val_zero, Matrix.cons_val_one,
        hv₀, hv₁, w] <;>
      rw [Nat.cast_sub (by omega : s ≤ r)] <;> field_simp
  have hmain := Polygon.lemma_one_of_sum_volume_eq (Polygon.isSimple_dart ha)
    (by norm_num) tri hdisj hsub hsum w hw_pos hratio
  have hw_sum : ∑ i : Fin 2, w i = r := by
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  rwa [hw_sum] at hmain

/-- **Theorem 2 (Deng–Praton)**: Let $a = r/(2s)$ where $r$ and $s$ are positive integers with
$r > 2s$. Then $r + 2k$ belongs to the equidissection spectrum of $D(a)$ for every $k \ge 0$ (in
particular when $\gcd(r, s) = 1$ and $r$ is odd). -/
theorem theorem_two_dart_rational_ge {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) (k : ℕ) :
    r + 2 * k ∈ (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).equidissectionSpectrum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using theorem_two_zero_case hs hrs
  have ha : (1 : ℝ) < (r : ℝ) / (2 * (s : ℝ)) := one_lt_ratDart hs hrs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hrs_real : (2 : ℝ) * s < r := by exact_mod_cast hrs
  let t : ℕ := r + 2 * k
  have ht_pos : (0 : ℝ) < t := by positivity
  have htr : (r : ℝ) + 2 ≤ t := by
    have : r + 2 ≤ t := by dsimp [t]; omega
    exact_mod_cast this
  let a : ℝ := (r : ℝ) / (2 * (s : ℝ))
  let q : ℝ := (r : ℝ) * (t - r + 2 * s) / (2 * s * t)
  let p : ℝ := q + ((r : ℝ) - 2 * s) / t
  have hq_sub : q - 1 = ((r : ℝ) - 2 * s) * (t - r) / (2 * s * t) := by
    dsimp [q]; rw [div_sub_one (by positivity)]; ring
  have hq_gt : 1 < q := by
    have : 0 < q - 1 := by
      rw [hq_sub]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  have hp_sub : p - 1 = ((r : ℝ) - 2 * s) * (t - r + 2 * s) / (2 * s * t) := by
    dsimp [p, q]
    rw [div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_one (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hp_gt : 1 < p := by
    have : 0 < p - 1 := by
      rw [hp_sub]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  have ha_sub_p : a - p = ((r : ℝ) - 2 * s) * (r - 2 * s) / (2 * s * t) := by
    dsimp [a, p, q]
    rw [div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hp_lt : p < a := by
    have : 0 < a - p := by
      rw [ha_sub_p]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  have hline : a * (p - 1) = (a - 1) * q := by
    dsimp [a, p, q]
    rw [div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_one (by positivity), div_sub_one (by positivity),
      div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hdet0 : 0 < (!₂[(1 : ℝ), 1] 0 - !₂[(0 : ℝ), 1] 0) * (!₂[p, q] 1 - !₂[(0 : ℝ), 1] 1) -
      (!₂[(1 : ℝ), 1] 1 - !₂[(0 : ℝ), 1] 1) * (!₂[p, q] 0 - !₂[(0 : ℝ), 1] 0) := by
    simp; linarith
  have hdet1 : 0 < (!₂[(1 : ℝ), 0] 0 - !₂[(1 : ℝ), 1] 0) * (!₂[p, q] 1 - !₂[(1 : ℝ), 1] 1) -
      (!₂[(1 : ℝ), 0] 1 - !₂[(1 : ℝ), 1] 1) * (!₂[p, q] 0 - !₂[(1 : ℝ), 1] 0) := by
    simp; linarith
  have hpa_eq : p * (a - 1) - (q - 1) * a =
      ((r : ℝ) - s) * ((r : ℝ) - 2 * s) / (s * t) := by
    dsimp [a, p, q]
    rw [div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_one (by positivity), div_sub_one (by positivity),
      div_mul_div_comm, div_mul_div_comm,
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hpa_pos : 0 < p * (a - 1) - (q - 1) * a := by
    rw [hpa_eq]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hdet2 : 0 < (!₂[p, q] 0 - !₂[(0 : ℝ), 1] 0) * (!₂[a, a] 1 - !₂[(0 : ℝ), 1] 1) -
      (!₂[p, q] 1 - !₂[(0 : ℝ), 1] 1) * (!₂[a, a] 0 - !₂[(0 : ℝ), 1] 0) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  let t₀ := planeTri !₂[0, 1] !₂[1, 1] !₂[p, q] hdet0.ne'
  let t₁ := planeTri !₂[1, 1] !₂[1, 0] !₂[p, q] hdet1.ne'
  let t₂ := planeTri !₂[0, 1] !₂[p, q] !₂[a, a] hdet2.ne'
  let tri : Fin 3 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ![t₀, t₁, t₂]
  have hdisj01 : Disjoint (interior t₀.closedInterior) (interior t₁.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₁ (affFunctional (q - 1) (-(p - 1)) (p - q)) 0
      (fun m ↦ by fin_cases m <;> simp [t₀] <;> linarith)
      ⟨0, by simp [t₀]; linarith⟩
      (fun m ↦ by fin_cases m <;> simp [t₁] <;> linarith)
  have hdisj02 : Disjoint (interior t₀.closedInterior) (interior t₂.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₂ (affFunctional (-(q - 1)) p (-p)) 0
      (fun m ↦ by fin_cases m <;> simp [t₀] <;> linarith)
      ⟨1, by simp [t₀]; linarith⟩
      (fun m ↦ by fin_cases m <;> simp [t₂] <;> linarith)
  have hdisj12 : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₁ t₂ (affFunctional (-(q - 1)) p (-p)) 0
      (fun m ↦ by fin_cases m <;> simp [t₁] <;> linarith)
      ⟨0, by simp [t₁]; linarith⟩
      (fun m ↦ by fin_cases m <;> simp [t₂] <;> linarith)
  have hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior) :=
    pairwiseDisjoint_tri3 hdisj01 hdisj02 hdisj12
  have hsub : ∀ i : Fin 3, (tri i).closedInterior ⊆ (Polygon.dart a).enclosedRegion := by
    intro i; fin_cases i
    · refine Polygon.closedInterior_subset_dartRegion_of_top ha t₀ fun m ↦ ?_
      fin_cases m
      · simp [t₀]; linarith
      · simp [t₀]; linarith
      · dsimp [t₀, planeTri]
        exact ⟨hq_gt.le, dart_slant_lower ha hp_lt.le hline.ge, hline.le⟩
    · refine Polygon.closedInterior_subset_dartRegion_of_bot ha t₁ fun m ↦ ?_
      fin_cases m
      · simp [t₁]; linarith
      · simp [t₁]; linarith
      · dsimp [t₁, planeTri]
        exact ⟨hp_gt.le, dart_slant_lower ha hp_lt.le hline.ge, hline.le⟩
    · refine Polygon.closedInterior_subset_dartRegion_of_top ha t₂ fun m ↦ ?_
      fin_cases m
      · simp [t₂]; linarith
      · dsimp [t₂, planeTri]
        exact ⟨hq_gt.le, dart_slant_lower ha hp_lt.le hline.ge, hline.le⟩
      · dsimp [t₂, planeTri]
        exact ⟨ha.le, (mul_comm a (a - 1)).le, (mul_comm a (a - 1)).le⟩
  have hv₀ : t₀.volume = ((r : ℝ) - 2 * s) * (t - r) / (4 * s * t) := by
    rw [planeTri_volume_of_pos _ _ _ hdet0]; simp [hq_sub]; ring
  have hv₁ : t₁.volume = ((r : ℝ) - 2 * s) * (t - r + 2 * s) / (4 * s * t) := by
    rw [planeTri_volume_of_pos _ _ _ hdet1]; simp [hp_sub]; ring
  have hv₂ : t₂.volume = ((r : ℝ) - 2 * s) * (2 * r - 2 * s) / (4 * s * t) := by
    rw [planeTri_volume_of_pos _ _ _ hdet2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [hpa_eq]; ring
  have hsum : ∑ i : Fin 3, (tri i).volume =
      MeasureTheory.volume.real (Polygon.dart a).enclosedRegion := by
    rw [Fin.sum_univ_three, Polygon.measureReal_enclosedRegion_dart ha]
    simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hv₀, hv₁, hv₂, div_sub_one (by positivity),
      div_add_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  let w : Fin 3 → ℕ := ![k, k + s, r - s]
  have hw0 : w 0 = k := rfl
  have hw1 : w 1 = k + s := rfl
  have hw2 : w 2 = r - s := rfl
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hw0, hw1, hw2] <;> omega
  have hvol : ∀ i : Fin 3, (tri i).volume = match i with
      | 0 => ((r : ℝ) - 2 * s) * (t - r) / (4 * s * t)
      | 1 => ((r : ℝ) - 2 * s) * (t - r + 2 * s) / (4 * s * t)
      | 2 => ((r : ℝ) - 2 * s) * (2 * r - 2 * s) / (4 * s * t) := fun i ↦ by
    fin_cases i <;> simp [tri, hv₀, hv₁, hv₂]
  have hw_val : ∀ i : Fin 3, w i = match i with
      | 0 => k
      | 1 => k + s
      | 2 => r - s := fun i ↦ by
    fin_cases i <;> rfl
  have hratio : ∀ i j : Fin 3, (tri i).volume * (w j : ℝ) = (tri j).volume * (w i : ℝ) := by
    have hcast_rs : ((r - s : ℕ) : ℝ) = (r : ℝ) - s := Nat.cast_sub (by omega)
    have hcast_ks : ((k + s : ℕ) : ℝ) = (k : ℝ) + s := Nat.cast_add k s
    intro i j
    rw [hvol i, hvol j, hw_val i, hw_val j]
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [hcast_rs, hcast_ks] <;>
      dsimp [t] <;>
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (by positivity) (by positivity)] <;>
      ring
  have hmain := Polygon.lemma_one_of_sum_volume_eq (Polygon.isSimple_dart ha)
    (by norm_num) tri hdisj hsub hsum w hw_pos hratio
  have hw_sum : ∑ i : Fin 3, w i = r + 2 * k := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2]; omega
  rwa [hw_sum] at hmain

/-- **Counterexample to printed $q$ in Theorem 2 (`main.tex`, line 75)**: At $r = 3, s = 1, t = 3$,
the printed formula $q_{\mathrm{printed}} = r(t - r - 2s)/(2st)$ evaluates to $-1 < 1$, violating
$q \ge 1$ and placing $(p, q_{\mathrm{printed}})$ outside $D(3/2)$. -/
theorem theorem_two_printed_q_counterexample :
    let r : ℝ := 3
    let s : ℝ := 1
    let t : ℝ := 3
    r * (t - r - 2 * s) / (2 * s * t) = -1 ∧ r * (t - r - 2 * s) / (2 * s * t) < 1 := by
  norm_num

/-! ### Theorem 3: Odd Equidissections Below $r$ When $s$ Is Even -/

/-- **Theorem 3 (Deng–Praton)**: Let $a = r/(2s)$ where $r$ and $s$ are positive integers with
$r$ odd, $r > 2s$, and $s$ even. Then the equidissection spectrum of $D(a)$ contains an odd integer
strictly less than $r$ (namely $r - s$). -/
theorem theorem_three_dart_even_s {r s : ℕ} (hs : 0 < s)
    (hr_odd : Odd r) (hrs : 2 * s < r) (hs_even : Even s) :
    ∃ m ∈ (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).equidissectionSpectrum, Odd m ∧ m < r := by
  have ha : (1 : ℝ) < (r : ℝ) / (2 * (s : ℝ)) := one_lt_ratDart hs hrs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hrs_real : (2 : ℝ) * s < r := by exact_mod_cast hrs
  let a : ℝ := (r : ℝ) / (2 * (s : ℝ))
  let p : ℝ := (3 * (r : ℝ) - 4 * s) / (2 * r - 2 * s)
  let q : ℝ := (r : ℝ) / (2 * r - 2 * s)
  have hden : (0 : ℝ) < 2 * r - 2 * s := by linarith
  have hp_sub : p - 1 = ((r : ℝ) - 2 * s) / (2 * r - 2 * s) := by
    dsimp [p]; rw [div_sub_one hden.ne']; congr 1; ring
  have hp_gt : 1 < p := by
    have : 0 < p - 1 := by rw [hp_sub]; exact div_pos (by linarith) hden
    linarith
  have hq_pos : 0 < q := div_pos hr_pos hden
  have hpq : p + q = 2 := by
    dsimp [p, q]; rw [div_add_div _ _ hden.ne' hden.ne', div_eq_iff (by positivity)]; ring
  have ha_sub_p : a - p = 2 * ((r : ℝ) - 2 * s) ^ 2 / (2 * s * (2 * r - 2 * s)) := by
    apply mul_left_cancel₀ (show (2 * (s : ℝ) * (2 * r - 2 * s)) ≠ 0 by positivity)
    have hmul_a : (2 * (s : ℝ)) * a = r := mul_div_cancel₀ _ (by positivity)
    have hmul_p : (2 * (r : ℝ) - 2 * s) * p = 3 * r - 4 * s := mul_div_cancel₀ _ hden.ne'
    have hmul_rhs : (2 * (s : ℝ) * (2 * r - 2 * s)) *
        (2 * ((r : ℝ) - 2 * s) ^ 2 / (2 * s * (2 * r - 2 * s))) = 2 * ((r : ℝ) - 2 * s) ^ 2 :=
      mul_div_cancel₀ _ (by positivity)
    calc (2 * (s : ℝ) * (2 * r - 2 * s)) * (a - p)
          = (2 * r - 2 * s) * ((2 * (s : ℝ)) * a) - 2 * s * ((2 * r - 2 * s) * p) := by ring
        _ = (2 * r - 2 * s) * r - 2 * s * (3 * r - 4 * s) := by rw [hmul_a, hmul_p]
        _ = 2 * ((r : ℝ) - 2 * s) ^ 2 := by ring
        _ = (2 * (s : ℝ) * (2 * r - 2 * s)) *
              (2 * ((r : ℝ) - 2 * s) ^ 2 / (2 * s * (2 * r - 2 * s))) := hmul_rhs.symm
  have hp_lt : p < a := by
    have : 0 < a - p := by
      rw [ha_sub_p]
      exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by positivity)
    linarith
  have hline : a * (p - 1) = (a - 1) * q := by
    dsimp [a, p, q]
    rw [div_sub_one hden.ne', div_sub_one (by positivity),
      div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hdet0 : 0 < (!₂[(1 : ℝ), 0] 0 - !₂[(1 : ℝ), 1] 0) * (!₂[p, q] 1 - !₂[(1 : ℝ), 1] 1) -
      (!₂[(1 : ℝ), 0] 1 - !₂[(1 : ℝ), 1] 1) * (!₂[p, q] 0 - !₂[(1 : ℝ), 1] 0) := by
    simp; linarith
  have hdet1 : 0 < (!₂[q, p] 0 - !₂[(1 : ℝ), 1] 0) * (!₂[(0 : ℝ), 1] 1 - !₂[(1 : ℝ), 1] 1) -
      (!₂[q, p] 1 - !₂[(1 : ℝ), 1] 1) * (!₂[(0 : ℝ), 1] 0 - !₂[(1 : ℝ), 1] 0) := by
    simp; linarith
  have hp_sub_q_pos : 0 < p - q := by
    have : p - q = (2 * (r : ℝ) - 4 * s) / (2 * r - 2 * s) := by
      dsimp [p, q]
      rw [div_sub_div _ _ hden.ne' hden.ne', div_eq_div_iff (by positivity) hden.ne']; ring
    rw [this]; exact div_pos (by linarith) hden
  have hdet2_id : (!₂[p, q] 0 - !₂[q, p] 0) * (!₂[a, a] 1 - !₂[q, p] 1) -
      (!₂[p, q] 1 - !₂[q, p] 1) * (!₂[a, a] 0 - !₂[q, p] 0) =
      2 * (p - q) * (a - 1) := by
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (p - q) * (a - p) - (q - p) * (a - q)
        = (p - q) * (2 * a - (p + q)) := by ring
      _ = (p - q) * (2 * a - 2) := by rw [hpq]
      _ = 2 * (p - q) * (a - 1) := by ring
  have hdet2 : 0 < (!₂[p, q] 0 - !₂[q, p] 0) * (!₂[a, a] 1 - !₂[q, p] 1) -
      (!₂[p, q] 1 - !₂[q, p] 1) * (!₂[a, a] 0 - !₂[q, p] 0) := by
    rw [hdet2_id]; exact mul_pos (mul_pos (by norm_num) hp_sub_q_pos) (by linarith)
  let t₀ := planeTri !₂[1, 1] !₂[1, 0] !₂[p, q] hdet0.ne'
  let t₁ := planeTri !₂[1, 1] !₂[q, p] !₂[0, 1] hdet1.ne'
  let t₂ := planeTri !₂[q, p] !₂[p, q] !₂[a, a] hdet2.ne'
  let tri : Fin 3 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ![t₀, t₁, t₂]
  have hdisj01 : Disjoint (interior t₀.closedInterior) (interior t₁.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₁ (affFunctional (-1) 1 0) 0
      (fun m ↦ by fin_cases m <;> simp [t₀]; linarith)
      ⟨1, by simp [t₀]⟩
      (fun m ↦ by fin_cases m <;> simp [t₁]; linarith)
  have hdisj02 : Disjoint (interior t₀.closedInterior) (interior t₂.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₂ (affFunctional 1 1 (-2)) 0
      (fun m ↦ by fin_cases m <;> simp [t₀] <;> linarith)
      ⟨1, by simp [t₀]⟩
      (fun m ↦ by fin_cases m <;> simp [t₂] <;> linarith)
  have hdisj12 : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₁ t₂ (affFunctional 1 1 (-2)) 0
      (fun m ↦ by fin_cases m <;> simp [t₁] <;> linarith)
      ⟨2, by simp [t₁]⟩
      (fun m ↦ by fin_cases m <;> simp [t₂] <;> linarith)
  have hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior) :=
    pairwiseDisjoint_tri3 hdisj01 hdisj02 hdisj12
  have hsub : ∀ i : Fin 3, (tri i).closedInterior ⊆ (Polygon.dart a).enclosedRegion := by
    intro i; fin_cases i
    · refine Polygon.closedInterior_subset_dartRegion_of_bot ha t₀ fun m ↦ ?_
      fin_cases m
      · simp [t₀]; linarith
      · simp [t₀]; linarith
      · dsimp [t₀, planeTri]
        exact ⟨hp_gt.le, dart_slant_lower ha hp_lt.le hline.ge, hline.le⟩
    · refine Polygon.closedInterior_subset_dartRegion_of_top ha t₁ fun m ↦ ?_
      fin_cases m
      · simp [t₁]; linarith
      · dsimp [t₁, planeTri]
        exact ⟨hp_gt.le, hline.le, dart_slant_lower ha hp_lt.le hline.ge⟩
      · simp [t₁]; linarith
    · refine Polygon.closedInterior_subset_dartRegion_of_affine_cut ha t₂
        (affFunctional 1 1 (-2)) (fun u hu0 hu1 ↦ by simp; linarith) fun m ↦ ?_
      fin_cases m
      · dsimp [t₂, planeTri]
        simp only [affFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, hline.le, dart_slant_lower ha hp_lt.le hline.ge⟩
      · dsimp [t₂, planeTri]
        simp only [affFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, dart_slant_lower ha hp_lt.le hline.ge, hline.le⟩
      · dsimp [t₂, planeTri]
        simp only [affFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith [ha], (mul_comm a (a - 1)).le, (mul_comm a (a - 1)).le⟩
  have hv₀ : t₀.volume = ((r : ℝ) - 2 * s) / (4 * r - 4 * s) := by
    rw [planeTri_volume_of_pos _ _ _ hdet0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp_sub]
    apply mul_left_cancel₀ hden.ne'
    have h1 : (2 * (r : ℝ) - 2 * s) * (((r : ℝ) - 2 * s) / (2 * r - 2 * s)) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ hden.ne'
    have h2 : (4 * (r : ℝ) - 4 * s) * (((r : ℝ) - 2 * s) / (4 * r - 4 * s)) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ (by linarith)
    calc (2 * (r : ℝ) - 2 * s) *
          (2⁻¹ * ((1 - 1) * (q - 1) - (0 - 1) * (((r : ℝ) - 2 * s) / (2 * r - 2 * s))))
        = 2⁻¹ * ((2 * (r : ℝ) - 2 * s) * (((r : ℝ) - 2 * s) / (2 * r - 2 * s))) := by ring
      _ = 2⁻¹ * ((r : ℝ) - 2 * s) := by rw [h1]
      _ = 2⁻¹ * ((4 * (r : ℝ) - 4 * s) * (((r : ℝ) - 2 * s) / (4 * r - 4 * s))) := by rw [h2]
      _ = (2 * (r : ℝ) - 2 * s) * (((r : ℝ) - 2 * s) / (4 * r - 4 * s)) := by ring
  have hv₁ : t₁.volume = ((r : ℝ) - 2 * s) / (4 * r - 4 * s) := by
    rw [planeTri_volume_of_pos _ _ _ hdet1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp_sub]
    apply mul_left_cancel₀ hden.ne'
    have h1 : (2 * (r : ℝ) - 2 * s) * (((r : ℝ) - 2 * s) / (2 * r - 2 * s)) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ hden.ne'
    have h2 : (4 * (r : ℝ) - 4 * s) * (((r : ℝ) - 2 * s) / (4 * r - 4 * s)) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ (by linarith)
    calc (2 * (r : ℝ) - 2 * s) *
          (2⁻¹ * ((q - 1) * (1 - 1) - (((r : ℝ) - 2 * s) / (2 * r - 2 * s)) * (0 - 1)))
        = 2⁻¹ * ((2 * (r : ℝ) - 2 * s) * (((r : ℝ) - 2 * s) / (2 * r - 2 * s))) := by ring
      _ = 2⁻¹ * ((r : ℝ) - 2 * s) := by rw [h1]
      _ = 2⁻¹ * ((4 * (r : ℝ) - 4 * s) * (((r : ℝ) - 2 * s) / (4 * r - 4 * s))) := by rw [h2]
      _ = (2 * (r : ℝ) - 2 * s) * (((r : ℝ) - 2 * s) / (4 * r - 4 * s)) := by ring
  have hv₂ : t₂.volume = ((r : ℝ) - 2 * s) * (2 * r - 4 * s) / ((4 * r - 4 * s) * s) := by
    have hp_sub_q : p - q = (2 * (r : ℝ) - 4 * s) / (2 * r - 2 * s) := by
      dsimp [p, q]
      rw [div_sub_div _ _ hden.ne' hden.ne', div_eq_div_iff (by positivity) hden.ne']; ring
    have ha_sub_1 : a - 1 = ((r : ℝ) - 2 * s) / (2 * s) := by
      dsimp [a]; rw [div_sub_one (by positivity)]
    have hmul_val : (p - q) * (a - 1) =
        (2 * (r : ℝ) - 4 * s) * (r - 2 * s) / ((2 * r - 2 * s) * (2 * s)) := by
      rw [hp_sub_q, ha_sub_1, div_mul_div_comm]
    rw [planeTri_volume_of_pos _ _ _ hdet2, hdet2_id, mul_assoc (2 : ℝ), hmul_val]
    apply mul_left_cancel₀ (show ((2 * (r : ℝ) - 2 * s) * (2 * s)) ≠ 0 by positivity)
    have h1 : ((2 * (r : ℝ) - 2 * s) * (2 * s)) *
        ((2 * (r : ℝ) - 4 * s) * (r - 2 * s) / ((2 * r - 2 * s) * (2 * s))) =
        (2 * (r : ℝ) - 4 * s) * (r - 2 * s) :=
      mul_div_cancel₀ _ (by positivity)
    have h2 : ((4 * (r : ℝ) - 4 * s) * s) *
        (((r : ℝ) - 2 * s) * (2 * r - 4 * s) / ((4 * r - 4 * s) * s)) =
        ((r : ℝ) - 2 * s) * (2 * r - 4 * s) :=
      mul_div_cancel₀ _ (mul_ne_zero (by linarith) (by positivity))
    calc ((2 * (r : ℝ) - 2 * s) * (2 * s)) *
          (2⁻¹ * (2 * ((2 * (r : ℝ) - 4 * s) * (r - 2 * s) / ((2 * r - 2 * s) * (2 * s)))))
        = ((2 * (r : ℝ) - 2 * s) * (2 * s)) *
            ((2 * (r : ℝ) - 4 * s) * (r - 2 * s) / ((2 * r - 2 * s) * (2 * s))) := by ring
      _ = (2 * (r : ℝ) - 4 * s) * (r - 2 * s) := h1
      _ = ((4 * (r : ℝ) - 4 * s) * s) *
            (((r : ℝ) - 2 * s) * (2 * r - 4 * s) / ((4 * r - 4 * s) * s)) := by
          rw [h2]; ring
      _ = ((2 * (r : ℝ) - 2 * s) * (2 * s)) *
            (((r : ℝ) - 2 * s) * (2 * r - 4 * s) / ((4 * r - 4 * s) * s)) := by ring
  have hsum : ∑ i : Fin 3, (tri i).volume =
      MeasureTheory.volume.real (Polygon.dart a).enclosedRegion := by
    have hden4 : (0 : ℝ) < 4 * r - 4 * s := by linarith
    rw [Fin.sum_univ_three, Polygon.measureReal_enclosedRegion_dart ha]
    simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hv₀, hv₁, hv₂, div_sub_one (by positivity),
      div_add_div _ _ hden4.ne' hden4.ne',
      div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  obtain ⟨u, hu_eq⟩ := hs_even
  let w : Fin 3 → ℕ := ![s / 2, s / 2, r - 2 * s]
  have hw0 : w 0 = s / 2 := rfl
  have hw1 : w 1 = s / 2 := rfl
  have hw2 : w 2 = r - 2 * s := rfl
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hw0, hw1, hw2] <;> omega
  have hvol : ∀ i : Fin 3, (tri i).volume = match i with
      | 0 => ((r : ℝ) - 2 * s) / (4 * r - 4 * s)
      | 1 => ((r : ℝ) - 2 * s) / (4 * r - 4 * s)
      | 2 => ((r : ℝ) - 2 * s) * (2 * r - 4 * s) / ((4 * r - 4 * s) * s) := fun i ↦ by
    fin_cases i <;> simp [tri, hv₀, hv₁, hv₂]
  have hw_val : ∀ i : Fin 3, w i = match i with
      | 0 => s / 2
      | 1 => s / 2
      | 2 => r - 2 * s := fun i ↦ by
    fin_cases i <;> rfl
  have hratio : ∀ i j : Fin 3, (tri i).volume * (w j : ℝ) = (tri j).volume * (w i : ℝ) := by
    have hs_div : s / 2 = u := by omega
    have hs_real : (s : ℝ) = 2 * (u : ℝ) := by exact_mod_cast (by omega : s = 2 * u)
    have hcast2s : ((r - 2 * s : ℕ) : ℝ) = (r : ℝ) - 2 * (s : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * s ≤ r), Nat.cast_mul, Nat.cast_ofNat]
    have hden_u : (0 : ℝ) < 4 * r - 4 * (2 * (u : ℝ)) := by linarith
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
    intro i j
    rw [hvol i, hvol j, hw_val i, hw_val j]
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [hs_div, hcast2s, hs_real] <;>
      rw [div_mul_eq_mul_div] <;>
      rw [div_mul_eq_mul_div] <;>
      rw [div_eq_div_iff (by positivity) (by positivity)] <;>
      ring
  have hmain := Polygon.lemma_one_of_sum_volume_eq (Polygon.isSimple_dart ha)
    (by norm_num) tri hdisj hsub hsum w hw_pos hratio
  have hw_sum : ∑ i : Fin 3, w i = r - s := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2]; omega
  refine ⟨r - s, hw_sum ▸ hmain, ?_, by omega⟩
  obtain ⟨v, rfl⟩ := hr_odd
  exact ⟨v - u, by omega⟩

/-! ### Theorem 4: Odd Equidissections Below $r$ When $s$ Is Odd -/

private lemma theorem_four_dissection {r s t : ℕ} (hs : 0 < s) (hrs : 2 * s < r)
    (ht_low : (r : ℝ) - 2 * s < t) (htr : t < r) :
    ∃ tri : Fin 3 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior) ∧
      (∀ i : Fin 3, (tri i).closedInterior ⊆
        (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).enclosedRegion) ∧
      (∑ i : Fin 3, (tri i).volume =
        MeasureTheory.volume.real
          (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).enclosedRegion) ∧
      (tri 0).volume = 2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((t - r + 2 * s) / t) ∧
      (tri 1).volume = 2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((r - t) / (2 * r - 2 * s - t)) ∧
      (tri 2).volume = 2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) *
        ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))) := by
  have ha : (1 : ℝ) < (r : ℝ) / (2 * (s : ℝ)) := one_lt_ratDart hs hrs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hrs_real : (2 : ℝ) * s < r := by exact_mod_cast hrs
  have ht_pos : (0 : ℝ) < t := by linarith
  have htr_real : (t : ℝ) < r := by exact_mod_cast htr
  have hden2 : (0 : ℝ) < 2 * r - 2 * s - t := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (r : ℝ) / (2 * (s : ℝ)) := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (r : ℝ) * (t - r + 2 * s) / (2 * s * t) := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = q + ((r : ℝ) - 2 * s) / t := ⟨_, rfl⟩
  obtain ⟨p', hp'_def⟩ : ∃ p' : ℝ,
      p' = (r : ℝ) * (r - t) / (2 * s * (2 * r - 2 * s - t)) := ⟨_, rfl⟩
  obtain ⟨q', hq'_def⟩ : ∃ q' : ℝ, q' = p' + ((r : ℝ) - 2 * s) / (2 * r - 2 * s - t) := ⟨_, rfl⟩
  rw [← ha_def] at ha ⊢
  have hqp : q < p := by
    have : (0 : ℝ) < ((r : ℝ) - 2 * s) / t := div_pos (by linarith) ht_pos
    linarith [hp_def]
  have hp'q' : p' < q' := by
    have : (0 : ℝ) < ((r : ℝ) - 2 * s) / (2 * r - 2 * s - t) := div_pos (by linarith) hden2
    linarith [hq'_def]
  have hp_sub : p - 1 = ((r : ℝ) - 2 * s) * (t - r + 2 * s) / (2 * s * t) := by
    rw [hp_def, hq_def, div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_one (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hp_gt : 1 < p := by
    have : 0 < p - 1 := by
      rw [hp_sub]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  have ha_sub_p : a - p = ((r : ℝ) - 2 * s) * (r - 2 * s) / (2 * s * t) := by
    rw [ha_def, hp_def, hq_def, div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hp_lt : p < a := by
    have : 0 < a - p := by
      rw [ha_sub_p]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  have hq'_sub : q' - 1 = ((r : ℝ) - 2 * s) * (r - t) / (2 * s * (2 * r - 2 * s - t)) := by
    rw [hq'_def, hp'_def, div_add_div _ _ (by positivity) hden2.ne',
      div_sub_one (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hq'_gt : 1 < q' := by
    have : 0 < q' - 1 := by
      rw [hq'_sub]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  have ha_sub_q' : a - q' = ((r : ℝ) - 2 * s) ^ 2 / (2 * s * (2 * r - 2 * s - t)) := by
    rw [ha_def, hq'_def, hp'_def, div_add_div _ _ (by positivity) hden2.ne',
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hq'_lt : q' < a := by
    have : 0 < a - q' := by
      rw [ha_sub_q']; exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
    linarith
  have hline1 : a * (p - 1) = (a - 1) * q := by
    have ha_sub1 : a - 1 = ((r : ℝ) - 2 * s) / (2 * s) := by
      rw [ha_def, div_sub_one (by positivity)]
    rw [ha_sub1, ha_def, hp_sub, hq_def, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hline2 : a * (q' - 1) = (a - 1) * p' := by
    have ha_sub1 : a - 1 = ((r : ℝ) - 2 * s) / (2 * s) := by
      rw [ha_def, div_sub_one (by positivity)]
    rw [ha_sub1, ha_def, hq'_sub, hp'_def, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = (r : ℝ) - t := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = (t : ℝ) - r + 2 * s := ⟨_, rfl⟩
  have hα_pos : 0 < α := by linarith [hα_def]
  have hβ_pos : 0 < β := by linarith [hβ_def]
  let L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := affFunctional α β (-(α + β))
  have hL_pq : L !₂[p, q] = 0 := by
    simp only [L, affFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα_def, hβ_def, hp_def, hq_def, div_add_div _ _ (by positivity) ht_pos.ne',
      mul_div, mul_div, div_add_div _ _ (by positivity) (by positivity),
      add_neg_eq_zero, div_eq_iff (by positivity)]
    ring
  have hL_p'q' : L !₂[p', q'] = 0 := by
    simp only [L, affFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα_def, hβ_def, hq'_def, hp'_def, div_add_div _ _ (by positivity) hden2.ne',
      mul_div, mul_div, div_add_div _ _ (by positivity) (by positivity),
      add_neg_eq_zero, div_eq_iff (by positivity)]
    ring
  have hp_sub_p' : p - p' =
      ((r : ℝ) - 2 * s) * (r - s) * (t - r + 2 * s) / (s * t * (2 * r - 2 * s - t)) := by
    rw [hp_def, hq_def, hp'_def, div_add_div _ _ (by positivity) ht_pos.ne',
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hp'_lt_p : p' < p := by
    have : 0 < p - p' := by
      rw [hp_sub_p']
      exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
    linarith
  have hdet0 : 0 < (!₂[(1 : ℝ), 0] 0 - !₂[(1 : ℝ), 1] 0) * (!₂[p, q] 1 - !₂[(1 : ℝ), 1] 1) -
      (!₂[(1 : ℝ), 0] 1 - !₂[(1 : ℝ), 1] 1) * (!₂[p, q] 0 - !₂[(1 : ℝ), 1] 0) := by
    simp; linarith
  have hdet1 : 0 < (!₂[p', q'] 0 - !₂[(1 : ℝ), 1] 0) * (!₂[(0 : ℝ), 1] 1 - !₂[(1 : ℝ), 1] 1) -
      (!₂[p', q'] 1 - !₂[(1 : ℝ), 1] 1) * (!₂[(0 : ℝ), 1] 0 - !₂[(1 : ℝ), 1] 0) := by
    simp; linarith
  have hL0 : α * p + β * q = α + β := by
    have := hL_pq; simp only [L, affFunctional_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this; linarith
  have hL1 : α * p' + β * q' = α + β := by
    have := hL_p'q'; simp only [L, affFunctional_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this; linarith
  have hβ_det : β * ((!₂[p, q] 0 - !₂[p', q'] 0) * (!₂[a, a] 1 - !₂[p', q'] 1) -
      (!₂[p, q] 1 - !₂[p', q'] 1) * (!₂[a, a] 0 - !₂[p', q'] 0)) =
      (p - p') * (α + β) * (a - 1) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(a - p') * hL0 - (p - a) * hL1
  have hdet2 : 0 < (!₂[p, q] 0 - !₂[p', q'] 0) * (!₂[a, a] 1 - !₂[p', q'] 1) -
      (!₂[p, q] 1 - !₂[p', q'] 1) * (!₂[a, a] 0 - !₂[p', q'] 0) := by
    have hpos_rhs : 0 < (p - p') * (α + β) * (a - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact pos_of_mul_pos_right (hβ_det.symm ▸ hpos_rhs) hβ_pos.le
  obtain ⟨t₀, ht₀_def⟩ : ∃ t₀, t₀ = planeTri !₂[1, 1] !₂[1, 0] !₂[p, q] hdet0.ne' := ⟨_, rfl⟩
  obtain ⟨t₁, ht₁_def⟩ : ∃ t₁, t₁ = planeTri !₂[1, 1] !₂[p', q'] !₂[0, 1] hdet1.ne' := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂_def⟩ : ∃ t₂, t₂ = planeTri !₂[p', q'] !₂[p, q] !₂[a, a] hdet2.ne' := ⟨_, rfl⟩
  let tri : Fin 3 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ![t₀, t₁, t₂]
  have hL0_eq : α * p + β * q + -(α + β) = 0 := by linarith
  have hL1_eq : α * p' + β * q' + -(α + β) = 0 := by linarith
  have hL_aa : 0 ≤ α * a + β * a + -(α + β) := by
    have : 0 < (α + β) * (a - 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hdisj01 : Disjoint (interior t₀.closedInterior) (interior t₁.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₁ (affFunctional (-1) 1 0) 0
      (fun m ↦ by fin_cases m <;> simp [ht₀_def]; linarith)
      ⟨1, by simp [ht₀_def]⟩
      (fun m ↦ by fin_cases m <;> simp [ht₁_def]; linarith)
  have hdisj02 : Disjoint (interior t₀.closedInterior) (interior t₂.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₀ t₂ L 0
      (fun m ↦ by fin_cases m <;> simp [ht₀_def, L] <;> linarith [hL0_eq])
      ⟨1, by simp [ht₀_def, L]; linarith [hα_def, hβ_def]⟩
      (fun m ↦ by fin_cases m <;> simp [ht₂_def, L] <;> linarith)
  have hdisj12 : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) :=
    Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
      t₁ t₂ L 0
      (fun m ↦ by fin_cases m <;> simp [ht₁_def, L] <;> linarith [hL1_eq])
      ⟨2, by simp [ht₁_def, L]; linarith [hα_def, hβ_def]⟩
      (fun m ↦ by fin_cases m <;> simp [ht₂_def, L] <;> linarith)
  have hdisj : Set.PairwiseDisjoint Set.univ (fun i ↦ interior (tri i).closedInterior) :=
    pairwiseDisjoint_tri3 hdisj01 hdisj02 hdisj12
  have hsub : ∀ i : Fin 3, (tri i).closedInterior ⊆ (Polygon.dart a).enclosedRegion := by
    intro i; fin_cases i
    · refine Polygon.closedInterior_subset_dartRegion_of_bot ha t₀ fun m ↦ ?_
      fin_cases m
      · simp [ht₀_def]; linarith
      · simp [ht₀_def]; linarith
      · rw [ht₀_def]; dsimp [planeTri]
        exact ⟨hp_gt.le, dart_slant_lower ha hp_lt.le hline1.ge, hline1.le⟩
    · refine Polygon.closedInterior_subset_dartRegion_of_top ha t₁ fun m ↦ ?_
      fin_cases m
      · simp [ht₁_def]; linarith
      · rw [ht₁_def]; dsimp [planeTri]
        exact ⟨hq'_gt.le, hline2.le, dart_slant_lower ha hq'_lt.le hline2.ge⟩
      · simp [ht₁_def]; linarith
    · refine Polygon.closedInterior_subset_dartRegion_of_affine_cut ha t₂
        L (fun u hu0 hu1 ↦ by
          simp only [L, affFunctional_apply]
          linarith [mul_lt_mul_of_pos_left hu0 hα_pos,
            mul_lt_mul_of_pos_left hu1 hβ_pos]) fun m ↦ ?_
      fin_cases m
      · rw [ht₂_def]; dsimp [planeTri]
        exact ⟨hL_p'q'.ge, hline2.le, dart_slant_lower ha hq'_lt.le hline2.ge⟩
      · rw [ht₂_def]; dsimp [planeTri]
        exact ⟨hL_pq.ge, dart_slant_lower ha hp_lt.le hline1.ge, hline1.le⟩
      · rw [ht₂_def]; dsimp [planeTri, L]
        simp only [affFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith [hL_aa], (mul_comm a (a - 1)).le, (mul_comm a (a - 1)).le⟩
  have hv₀ : t₀.volume =
      2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((t - r + 2 * s) / t) := by
    rw [ht₀_def, planeTri_volume_of_pos _ _ _ hdet0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hp_sub]; ring
  have hv₁ : t₁.volume =
      2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((r - t) / (2 * r - 2 * s - t)) := by
    rw [ht₁_def, planeTri_volume_of_pos _ _ _ hdet1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hq'_sub]
    apply mul_left_cancel₀ (show 2 * (s : ℝ) * (2 * r - 2 * s - t) ≠ 0 by positivity)
    have h1 : (2 * (s : ℝ) * (2 * r - 2 * s - t)) *
        (((r : ℝ) - 2 * s) * (r - t) / (2 * s * (2 * r - 2 * s - t))) =
        ((r : ℝ) - 2 * s) * (r - t) :=
      mul_div_cancel₀ _ (by positivity)
    have h2 : (2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s)) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ (by positivity)
    have h3 : (2 * (r : ℝ) - 2 * s - t) * ((r - t) / (2 * r - 2 * s - t)) = (r : ℝ) - t :=
      mul_div_cancel₀ _ (by positivity)
    calc (2 * (s : ℝ) * (2 * r - 2 * s - t)) *
          (2⁻¹ * ((p' - 1) * (1 - 1) -
            (((r : ℝ) - 2 * s) * (r - t) / (2 * s * (2 * r - 2 * s - t))) * (0 - 1)))
        = 2⁻¹ * ((2 * (s : ℝ) * (2 * r - 2 * s - t)) *
            (((r : ℝ) - 2 * s) * (r - t) / (2 * s * (2 * r - 2 * s - t)))) := by ring
      _ = 2⁻¹ * (((r : ℝ) - 2 * s) * (r - t)) := by rw [h1]
      _ = 2⁻¹ * ((2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s))) *
            ((2 * (r : ℝ) - 2 * s - t) * ((r - t) / (2 * r - 2 * s - t))) := by rw [h2, h3]; ring
      _ = (2 * (s : ℝ) * (2 * r - 2 * s - t)) *
            (2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((r - t) / (2 * r - 2 * s - t))) := by ring
  have hv₂ : t₂.volume =
      2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) *
        ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))) := by
    rw [ht₂_def, planeTri_volume_of_pos _ _ _ hdet2]
    apply mul_left_cancel₀ hβ_pos.ne'
    calc β * (2⁻¹ * ((!₂[p, q] 0 - !₂[p', q'] 0) * (!₂[a, a] 1 - !₂[p', q'] 1) -
          (!₂[p, q] 1 - !₂[p', q'] 1) * (!₂[a, a] 0 - !₂[p', q'] 0)))
        = 2⁻¹ * ((p - p') * (α + β) * (a - 1)) := by linear_combination 2⁻¹ * hβ_det
      _ = β * (2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) *
            ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t)))) := by
          rw [hp_sub_p', hα_def, hβ_def, ha_def, div_sub_one (by positivity)]
          apply mul_left_cancel₀
            (show (s : ℝ) * t * (2 * r - 2 * s - t) * (2 * s) ≠ 0 by positivity)
          have hL1 : ((s : ℝ) * t * (2 * r - 2 * s - t)) *
              (((r : ℝ) - 2 * s) * (r - s) * (t - r + 2 * s) /
                (s * t * (2 * r - 2 * s - t))) =
              ((r : ℝ) - 2 * s) * (r - s) * (t - r + 2 * s) :=
            mul_div_cancel₀ _ (by positivity)
          have hL2 : (2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s)) = (r : ℝ) - 2 * s :=
            mul_div_cancel₀ _ (by positivity)
          have hR1 : ((t : ℝ) * (2 * r - 2 * s - t)) *
              ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))) =
              (2 * r - 2 * s) * (r - 2 * s) :=
            mul_div_cancel₀ _ (by positivity)
          calc ((s : ℝ) * t * (2 * r - 2 * s - t) * (2 * s)) *
                (2⁻¹ * (((r : ℝ) - 2 * s) * (r - s) * (t - r + 2 * s) /
                  (s * t * (2 * r - 2 * s - t)) * (r - t + (t - r + 2 * s)) *
                  (((r : ℝ) - 2 * s) / (2 * s))))
              = 2⁻¹ * (((s : ℝ) * t * (2 * r - 2 * s - t)) *
                  (((r : ℝ) - 2 * s) * (r - s) * (t - r + 2 * s) /
                    (s * t * (2 * r - 2 * s - t)))) *
                (r - t + (t - r + 2 * s)) * ((2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s))) := by
                ring
            _ = 2⁻¹ * (((r : ℝ) - 2 * s) * (r - s) * (t - r + 2 * s)) *
                (r - t + (t - r + 2 * s)) * ((r : ℝ) - 2 * s) := by rw [hL1, hL2]
            _ = (s : ℝ) * ((t - r + 2 * s) * (2⁻¹ * ((r : ℝ) - 2 * s) *
                ((2 * r - 2 * s) * (r - 2 * s)))) := by ring
            _ = (s : ℝ) * ((t - r + 2 * s) * (2⁻¹ *
                ((2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s))) *
                (((t : ℝ) * (2 * r - 2 * s - t)) *
                  ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t)))))) := by
                rw [hL2, hR1]
            _ = ((s : ℝ) * t * (2 * r - 2 * s - t) * (2 * s)) *
                ((t - r + 2 * s) * (2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) *
                  ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))))) := by ring
  have hsum : ∑ i : Fin 3, (tri i).volume =
      MeasureTheory.volume.real (Polygon.dart a).enclosedRegion := by
    have htri0 : tri 0 = t₀ := rfl
    have htri1 : tri 1 = t₁ := rfl
    have htri2 : tri 2 = t₂ := rfl
    have hsum_inner : ((t : ℝ) - r + 2 * s) / t + (r - t) / (2 * r - 2 * s - t) +
        (2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t)) = 2 := by
      rw [div_add_div _ _ ht_pos.ne' hden2.ne',
        div_add_div _ _ (mul_ne_zero ht_pos.ne' hden2.ne') (mul_ne_zero ht_pos.ne' hden2.ne'),
        div_eq_iff (mul_ne_zero (mul_ne_zero ht_pos.ne' hden2.ne')
          (mul_ne_zero ht_pos.ne' hden2.ne'))]
      ring
    calc ∑ i : Fin 3, (tri i).volume
        = 2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) *
            (((t : ℝ) - r + 2 * s) / t + (r - t) / (2 * r - 2 * s - t) +
              (2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))) := by
          rw [Fin.sum_univ_three, htri0, htri1, htri2, hv₀, hv₁, hv₂]; ring
      _ = 2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * 2 := by rw [hsum_inner]
      _ = MeasureTheory.volume.real (Polygon.dart a).enclosedRegion := by
          rw [Polygon.measureReal_enclosedRegion_dart ha, ha_def, div_sub_one (by positivity)]; ring
  exact ⟨tri, hdisj, hsub, hsum, hv₀, hv₁, hv₂⟩

/-- Explicit spectrum membership $2(r - s) - t \in S(D(r/(2s)))$ for Theorem 4. -/
private lemma theorem_four_dart_mem {r s t : ℕ} (hs : 0 < s) (hr_odd : Odd r)
    (hrs : 2 * s < r) (hs_odd : Odd s) (ht_odd : Odd t) (ht_gt : r - 2 * s < t)
    (ht_dvd : t ∣ r - s) :
    2 * (r - s) - t ∈ (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).equidissectionSpectrum := by
  obtain ⟨c, hct⟩ := ht_dvd
  have hc_even : Even c := by
    by_contra hnc; rw [Nat.not_even_iff_odd] at hnc
    have hprod : Odd (t * c) := ht_odd.mul hnc
    rw [← hct] at hprod
    obtain ⟨u, rfl⟩ := hr_odd; obtain ⟨v, rfl⟩ := hs_odd
    obtain ⟨w, hw⟩ := hprod; omega
  have hc_ge : 2 ≤ c := by
    obtain ⟨k, rfl⟩ := hc_even
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hct; omega
    · omega
  have ht_lt_rs : t < r - s := by nlinarith
  have ha : (1 : ℝ) < (r : ℝ) / (2 * (s : ℝ)) := one_lt_ratDart hs hrs
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hrs_real : (2 : ℝ) * s < r := by exact_mod_cast hrs
  have htr_real : (t : ℝ) < r := by exact_mod_cast (by omega : t < r)
  have ht_low : (r : ℝ) - 2 * s < t := by
    have hcast : ((r - 2 * s : ℕ) : ℝ) < t := by exact_mod_cast ht_gt
    rwa [Nat.cast_sub (by omega : 2 * s ≤ r), Nat.cast_mul, Nat.cast_ofNat] at hcast
  have hden2 : (0 : ℝ) < 2 * r - 2 * s - t := by linarith
  obtain ⟨tri, hdisj, hsub, hsum, hv₀, hv₁, hv₂⟩ :=
    theorem_four_dissection hs hrs ht_low (by omega)
  have hct_real : (r : ℝ) - s = (t : ℝ) * c := by
    have hcast : ((r - s : ℕ) : ℝ) = ((t * c : ℕ) : ℝ) := congrArg Nat.cast hct
    rw [Nat.cast_sub (by omega : s ≤ r), Nat.cast_mul] at hcast
    exact hcast
  have hnum_pos_real : (0 : ℝ) < 3 * r - 4 * s - t - 2 * c * (r - 2 * s) := by
    have hprod_pos : (0 : ℝ) < (t - r + 2 * s) * (2 * r - 2 * s - t) :=
      mul_pos (by linarith) hden2
    have hid : (t - r + 2 * s) * (2 * r - 2 * s - t) =
        (t : ℝ) * (3 * r - 4 * s - t - 2 * c * (r - 2 * s)) := by
      linear_combination -2 * ((r : ℝ) - 2 * s) * hct_real
    by_contra hle; push Not at hle
    have hnonpos : (t : ℝ) * (3 * r - 4 * s - t - 2 * c * (r - 2 * s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
    linarith
  have hnum_pos : 2 * c * (r - 2 * s) < 3 * r - 4 * s - t := by
    have hnat_bound : 2 * c * (r - 2 * s) + 4 * s + t < 3 * r := by
      by_contra hle; push Not at hle
      have hcast : ((3 * r : ℕ) : ℝ) ≤ ((2 * c * (r - 2 * s) + 4 * s + t : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 2 * s ≤ r)] at hcast
      push_cast at hcast; linarith
    omega
  let x : ℕ := c * (r - 2 * s)
  have hx_bound : 2 * x + 4 * s + t < 3 * r := by
    have : 2 * c * (r - 2 * s) = 2 * x := by dsimp [x]; ring
    omega
  let w : Fin 3 → ℕ :=
    ![(3 * r - 4 * s - t - 2 * x) / 2, (r - t) / 2, x]
  have hw0 : w 0 = (3 * r - 4 * s - t - 2 * x) / 2 := rfl
  have hw1 : w 1 = (r - t) / 2 := rfl
  have hw2 : w 2 = x := rfl
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    have hx_pos : 0 < x := Nat.mul_pos (by omega) (by omega)
    obtain ⟨u, rfl⟩ := hr_odd; obtain ⟨v, rfl⟩ := ht_odd
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hw0, hw1, hw2] <;> omega
  have hvol_eq : ∀ i : Fin 3, (tri i).volume =
      (w i : ℝ) * (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t))) := by
    have hw0_real : (w 0 : ℝ) = ((3 * (r : ℝ) - 4 * s - t - 2 * c * (r - 2 * s)) / 2) := by
      have hnat0 : 2 * w 0 + 4 * s + t + 2 * x = 3 * r := by
        obtain ⟨u, rfl⟩ := hr_odd; obtain ⟨v, rfl⟩ := ht_odd
        rw [hw0]; omega
      have hc0 : ((2 * w 0 + 4 * s + t + 2 * x : ℕ) : ℝ) = ((3 * r : ℕ) : ℝ) :=
        congrArg Nat.cast hnat0
      have hx_cast : (x : ℝ) = (c : ℝ) * ((r : ℝ) - 2 * s) := by
        dsimp [x]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 * s ≤ r)]; push_cast; ring
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, hx_cast] at hc0
      push_cast at hc0 ⊢; linarith
    have hw1_real : (w 1 : ℝ) = ((r : ℝ) - t) / 2 := by
      have hnat1 : 2 * w 1 + t = r := by
        obtain ⟨u, rfl⟩ := hr_odd; obtain ⟨v, rfl⟩ := ht_odd
        rw [hw1]; omega
      have hc1 : ((2 * w 1 + t : ℕ) : ℝ) = (r : ℝ) := congrArg Nat.cast hnat1
      rw [Nat.cast_add, Nat.cast_mul] at hc1
      push_cast at hc1 ⊢; linarith
    have hw2_real : (w 2 : ℝ) = (c : ℝ) * ((r : ℝ) - 2 * s) := by
      rw [hw2]; dsimp [x]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 * s ≤ r)]; push_cast; ring
    have hmul2s : (2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s)) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ (by positivity)
    have hmul_den : (2 * (s : ℝ) * (2 * r - 2 * s - t)) *
        (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t))) = (r : ℝ) - 2 * s :=
      mul_div_cancel₀ _ (by positivity)
    intro i; fin_cases i
    · simp only [Fin.zero_eta, hv₀, hw0_real]
      apply mul_left_cancel₀ (show 2 * (s : ℝ) * t * (2 * r - 2 * s - t) ≠ 0 by positivity)
      have hmul_t : (t : ℝ) * (((t : ℝ) - r + 2 * s) / t) = (t : ℝ) - r + 2 * s :=
        mul_div_cancel₀ _ (by positivity)
      calc (2 * (s : ℝ) * t * (2 * r - 2 * s - t)) *
            (2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((t - r + 2 * s) / t))
          = 2⁻¹ * (2 * r - 2 * s - t) *
              ((2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s))) *
              ((t : ℝ) * (((t : ℝ) - r + 2 * s) / t)) := by ring
        _ = 2⁻¹ * (2 * r - 2 * s - t) * ((r : ℝ) - 2 * s) * ((t : ℝ) - r + 2 * s) := by
            rw [hmul2s, hmul_t]
        _ = 2⁻¹ * (t : ℝ) * (3 * r - 4 * s - t - 2 * c * (r - 2 * s)) * ((r : ℝ) - 2 * s) := by
            linear_combination -2⁻¹ * ((r : ℝ) - 2 * s) ^ 2 * (2 * hct_real)
        _ = 2⁻¹ * (t : ℝ) * (3 * r - 4 * s - t - 2 * c * (r - 2 * s)) *
              ((2 * (s : ℝ) * (2 * r - 2 * s - t)) *
                (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t)))) := by rw [hmul_den]
        _ = (2 * (s : ℝ) * t * (2 * r - 2 * s - t)) *
              (((3 * (r : ℝ) - 4 * s - t - 2 * c * (r - 2 * s)) / 2) *
                (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t)))) := by ring
    · simp only [Fin.mk_one, hv₁, hw1_real]
      apply mul_left_cancel₀ (show 2 * (s : ℝ) * t * (2 * r - 2 * s - t) ≠ 0 by positivity)
      have hmul_d2 : (2 * (r : ℝ) - 2 * s - t) * ((r - t) / (2 * r - 2 * s - t)) = (r : ℝ) - t :=
        mul_div_cancel₀ _ (by positivity)
      calc (2 * (s : ℝ) * t * (2 * r - 2 * s - t)) *
            (2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) * ((r - t) / (2 * r - 2 * s - t)))
          = 2⁻¹ * (t : ℝ) *
              ((2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s))) *
              ((2 * (r : ℝ) - 2 * s - t) * ((r - t) / (2 * r - 2 * s - t))) := by ring
        _ = 2⁻¹ * (t : ℝ) * ((r : ℝ) - 2 * s) * ((r : ℝ) - t) := by rw [hmul2s, hmul_d2]
        _ = 2⁻¹ * (t : ℝ) * ((r : ℝ) - t) *
              ((2 * (s : ℝ) * (2 * r - 2 * s - t)) *
                (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t)))) := by
            rw [hmul_den]; ring
        _ = (2 * (s : ℝ) * t * (2 * r - 2 * s - t)) *
              (((r : ℝ) - t) / 2 * (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t)))) := by ring
    · simp only [Fin.reduceFinMk, hv₂, hw2_real]
      apply mul_left_cancel₀ (show 2 * (s : ℝ) * t * (2 * r - 2 * s - t) ≠ 0 by positivity)
      have hmul_td2 : ((t : ℝ) * (2 * r - 2 * s - t)) *
          ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))) =
          (2 * r - 2 * s) * (r - 2 * s) :=
        mul_div_cancel₀ _ (by positivity)
      calc (2 * (s : ℝ) * t * (2 * r - 2 * s - t)) *
            (2⁻¹ * (((r : ℝ) - 2 * s) / (2 * s)) *
              ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t))))
          = 2⁻¹ * ((2 * (s : ℝ)) * (((r : ℝ) - 2 * s) / (2 * s))) *
              (((t : ℝ) * (2 * r - 2 * s - t)) *
                ((2 * r - 2 * s) * (r - 2 * s) / (t * (2 * r - 2 * s - t)))) := by ring
        _ = 2⁻¹ * ((r : ℝ) - 2 * s) * ((2 * r - 2 * s) * (r - 2 * s)) := by
            rw [hmul2s, hmul_td2]
        _ = (c : ℝ) * (t : ℝ) * ((r : ℝ) - 2 * s) ^ 2 := by
            linear_combination ((r : ℝ) - 2 * s) ^ 2 * hct_real
        _ = (c : ℝ) * (t : ℝ) * ((r : ℝ) - 2 * s) *
              ((2 * (s : ℝ) * (2 * r - 2 * s - t)) *
                (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t)))) := by rw [hmul_den]; ring
        _ = (2 * (s : ℝ) * t * (2 * r - 2 * s - t)) *
              ((c : ℝ) * ((r : ℝ) - 2 * s) *
                (((r : ℝ) - 2 * s) / (2 * s * (2 * r - 2 * s - t)))) := by ring
  have hratio : ∀ i j : Fin 3,
      (tri i).volume * (w j : ℝ) = (tri j).volume * (w i : ℝ) := fun i j ↦ by
    rw [hvol_eq i, hvol_eq j]; ring
  have hmain := Polygon.lemma_one_of_sum_volume_eq (Polygon.isSimple_dart ha)
    (by norm_num) tri hdisj hsub hsum w hw_pos hratio
  have hw_sum : ∑ i : Fin 3, w i = 2 * (r - s) - t := by
    obtain ⟨u, rfl⟩ := hr_odd; obtain ⟨v, rfl⟩ := ht_odd
    rw [Fin.sum_univ_three, hw0, hw1, hw2]; omega
  rwa [hw_sum] at hmain

/-- **Theorem 4 (Deng–Praton)**: Let $a = r/(2s)$ where $r$ and $s$ are positive integers with
$r$ odd, $r > 2s$, and $s$ odd. Suppose $r - s$ has an odd divisor $t > r - 2s$. Then the
equidissection spectrum of $D(a)$ contains an odd integer strictly less than $r$ (namely
$2(r - s) - t$). -/
theorem theorem_four_dart_odd_s_factor {r s : ℕ} (hs : 0 < s)
    (hr_odd : Odd r) (hrs : 2 * s < r) (hs_odd : Odd s)
    (hfac : ∃ t : ℕ, Odd t ∧ r - 2 * s < t ∧ t ∣ r - s) :
    ∃ m ∈ (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).equidissectionSpectrum, Odd m ∧ m < r := by
  obtain ⟨t, ht_odd, ht_gt, c, hct⟩ := hfac
  have hc_even : Even c := by
    by_contra hnc; rw [Nat.not_even_iff_odd] at hnc
    have hprod : Odd (t * c) := ht_odd.mul hnc
    rw [← hct] at hprod
    obtain ⟨u, rfl⟩ := hr_odd; obtain ⟨v, rfl⟩ := hs_odd
    obtain ⟨w, hw⟩ := hprod; omega
  have hc_ge : 2 ≤ c := by
    obtain ⟨k, rfl⟩ := hc_even
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hct; omega
    · omega
  have ht_lt_rs : t < r - s := by nlinarith
  refine ⟨2 * (r - s) - t,
    theorem_four_dart_mem hs hr_odd hrs hs_odd ht_odd ht_gt ⟨c, hct⟩, ?_, by omega⟩
  obtain ⟨v, rfl⟩ := ht_odd
  exact ⟨(r - s) - v - 1, by omega⟩

/-- **Concrete example ($a = 11/10$)**: $9$ belongs to the equidissection spectrum of
$D(11/10)$. -/
theorem nine_mem_equidissectionSpectrum_dart_eleven_tenths :
    9 ∈ (Polygon.dart (11 / 10)).equidissectionSpectrum := by
  have h4 := theorem_four_dart_mem (r := 11) (s := 5) (t := 3)
    (by norm_num) ⟨5, rfl⟩ (by norm_num) ⟨2, rfl⟩ ⟨1, rfl⟩ (by norm_num) ⟨2, rfl⟩
  have h11 : ((11 : ℕ) : ℝ) / (2 * ((5 : ℕ) : ℝ)) = 11 / 10 := by norm_num
  rw [h11] at h4
  exact h4

/-- **Congruence corollary**: If $r$ and $s$ are odd positive integers with $2s < r < 3s$ and
$r \not\equiv s \pmod 4$, then the equidissection spectrum of $D(r / (2s))$ contains an odd
integer strictly less than $r$. -/
theorem corollary_four_dart_odd_s_not_mod_four {r s : ℕ} (hs : 0 < s) (hr_odd : Odd r)
    (hs_odd : Odd s) (hrs_low : 2 * s < r) (hrs_high : r < 3 * s) (hmod : r % 4 ≠ s % 4) :
    ∃ m ∈ (Polygon.dart ((r : ℝ) / (2 * (s : ℝ)))).equidissectionSpectrum, Odd m ∧ m < r := by
  let g : ℕ := Nat.gcd r s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r hs
  have hg_odd : Odd g := Odd.of_dvd_nat hr_odd (Nat.gcd_dvd_left r s)
  let r' : ℕ := r / g
  let s' : ℕ := s / g
  have hr_eq : r = g * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)).symm
  have hs_eq : s = g * s' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)).symm
  have hs'_pos : 0 < s' := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hs_eq; omega
  have hr'_odd : Odd r' := Odd.of_dvd_nat hr_odd ⟨g, by rw [mul_comm]; exact hr_eq⟩
  have hs'_odd : Odd s' := Odd.of_dvd_nat hs_odd ⟨g, by rw [mul_comm]; exact hs_eq⟩
  have hrs'_low : 2 * s' < r' := by
    have : g * (2 * s') < g * r' := by
      calc g * (2 * s') = 2 * (g * s') := by ring
        _ = 2 * s := by rw [← hs_eq]
        _ < r := hrs_low
        _ = g * r' := hr_eq
    exact Nat.lt_of_mul_lt_mul_left this
  have hrs'_high : r' < 3 * s' := by
    have : g * r' < g * (3 * s') := by
      calc g * r' = r := hr_eq.symm
        _ < 3 * s := hrs_high
        _ = 3 * (g * s') := by rw [hs_eq]
        _ = g * (3 * s') := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hmod' : r' % 4 ≠ s' % 4 := by
    intro heq
    have h1 : (g * r') % 4 = (g * s') % 4 := by rw [Nat.mul_mod, heq, ← Nat.mul_mod]
    rw [← hr_eq, ← hs_eq] at h1; exact hmod h1
  have hsub_mod : (r' - s') % 4 = 2 := by
    obtain ⟨a, ha⟩ := hr'_odd
    obtain ⟨b, hb⟩ := hs'_odd
    omega
  let t : ℕ := (r' - s') / 2
  have h2t : r' - s' = 2 * t := by omega
  have ht_odd : Odd t := ⟨t / 2, by omega⟩
  have ht_gt : r' - 2 * s' < t := by omega
  have ha_eq : (r : ℝ) / (2 * (s : ℝ)) = (r' : ℝ) / (2 * (s' : ℝ)) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [hr_eq, hs_eq, Nat.cast_mul, Nat.cast_mul]; field_simp
  rw [ha_eq]
  obtain ⟨m, hm, hm_odd, hm_lt⟩ := theorem_four_dart_odd_s_factor hs'_pos
    hr'_odd hrs'_low hs'_odd ⟨t, ht_odd, ht_gt, ⟨2, by linarith⟩⟩
  exact ⟨m, hm, hm_odd, lt_of_lt_of_le hm_lt (Nat.div_le_self r g)⟩

end Papers.arxiv_2308_06423

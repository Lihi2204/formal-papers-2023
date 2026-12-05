module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.BilinearAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples 4/6 and 5 (Section 3 / Tables 5 and 3)

Formalizes Example 6 (text/Fig. 4: Example 4; LaTeX `example6`/`table5`) and Example 5 (Table 3)
of Krassimira Vlachkova, *Testing tensor product Bézier surfaces for coincidence: A comprehensive
solution* (`arXiv:2310.18337v1`), over `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Formalization Notes
- Example 6 / Table 5 (lines 900–960): text/Fig. 4 write Example 4; line 960 stray `)` at
  `p_{1,3}`.
- Example 5 / Table 3 (lines 1024, 1047, 1144): line 1024 prints `d_1 = -1` for `d_1 = 1` and
  claims `(k6)` has a unique solution (`bilinearVecMatrix` of `ex5S1` has rank 2 since all three
  vectors have `x = 0`); Fig. `nm-hexagon` cites Table 5 instead of Table 3; line 1144 repeats
  `p_{6,0}` at `p_{6,1}` instead of `(1/6, 7631/4860, -3151/7290)`.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

-- ## Helpers

private def coordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun v := v k; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] private lemma coordProj_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordProj k v = v k := rfl

private lemma ne_zero_of_coord_nz {v : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (h : v i ≠ 0) :
    v ≠ 0 := fun hv ↦ h (by rw [hv]; rfl)

private lemma c42 : Nat.choose 4 2 = 6 := by decide
private lemma c6 : Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 := by decide

private lemma linearIndependent_pair_of_det {u v : EuclideanSpace ℝ (Fin 3)} (a b : Fin 3)
    (hdet : u a * v b ≠ u b * v a) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h (k : Fin 3) := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
  fin_cases i
  exacts [(mul_eq_zero.mp (show (u a * v b - u b * v a) * c 0 = 0 by
      linear_combination v b * h a - v a * h b)).resolve_left (sub_ne_zero.mpr hdet),
    (mul_eq_zero.mp (show (u a * v b - u b * v a) * c 1 = 0 by
      linear_combination u a * h b - u b * h a)).resolve_left (sub_ne_zero.mpr hdet)]

private lemma rank_bilinearVecMatrix_eq_two_of_x_zero {ρ ρ10 ρ01 : EuclideanSpace ℝ (Fin 3)}
    (h0 : ρ 0 = 0) (h10 : ρ10 0 = 0) (h01 : ρ01 0 = 0) (hdet : ρ 1 * ρ10 2 ≠ ρ 2 * ρ10 1) :
    (bilinearVecMatrix ρ ρ10 ρ01).rank = 2 := by
  let M := bilinearVecMatrix ρ ρ10 ρ01
  have hΔ : ρ 1 * ρ10 2 - ρ 2 * ρ10 1 ≠ 0 := sub_ne_zero.mpr hdet
  have hcol2 : M.col 2 = ((ρ01 1 * ρ10 2 - ρ01 2 * ρ10 1) / (ρ 1 * ρ10 2 - ρ 2 * ρ10 1)) •
      M.col 0 + ((ρ 1 * ρ01 2 - ρ 2 * ρ01 1) / (ρ 1 * ρ10 2 - ρ 2 * ρ10 1)) • M.col 1 := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    rcases hi with rfl | rfl | rfl <;> simp only [M, Matrix.col_apply, bilinearVecMatrix_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    · simp only [h0, h10, h01, mul_zero, add_zero, zero_div]
    all_goals exact (eq_div_iff hΔ).mpr (by ring)
  have hspan : Submodule.span ℝ (Set.range M.col) =
      Submodule.span ℝ (Set.range ![M.col 0, M.col 1]) := le_antisymm
    (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ by
      fin_cases j
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact hcol2 ▸ Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
      hj ▸ by fin_cases j <;> exact Submodule.subset_span ⟨_, rfl⟩)
  have hli : LinearIndependent ℝ ![M.col 0, M.col 1] := Fintype.linearIndependent_iff.mpr
    fun c hc ↦ Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_det 1 2 hdet) c
      (PiLp.ext fun i ↦ by simpa [Fin.sum_univ_two, M, Matrix.col_apply] using congrFun hc i)
  rw [Matrix.rank_eq_finrank_span_cols, hspan]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm.trans (Fintype.card_fin 2)

private lemma curveDelta_deg2_coord (c : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    curveDelta c k = c 0 k - 2 * c 1 k + c 2 k := by
  change coordProj k _ = _; rw [curveDelta_def, Fin.sum_univ_three]; simp; ring

private lemma curveDelta1_deg2_coord (c : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    curveDelta1 c k = -2 * c 0 k + 2 * c 1 k := by
  change coordProj k _ = _; rw [curveDelta1_def, Fin.sum_univ_three]; simp; norm_num

private lemma curveDelta_deg4_coord (c : Fin 5 → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    curveDelta c k = c 0 k - 4 * c 1 k + 6 * c 2 k - 4 * c 3 k + c 4 k := by
  change coordProj k _ = _; rw [curveDelta_def, Fin.sum_univ_five]; simp [c42]; norm_num; ring

private lemma curveDelta1_deg4_coord (c : Fin 5 → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    curveDelta1 c k = -4 * c 0 k + 12 * c 1 k - 12 * c 2 k + 4 * c 3 k := by
  change coordProj k _ = _; rw [curveDelta1_def, Fin.sum_univ_five]; simp [c42]; norm_num; ring

private lemma curveDelta_deg6_coord (c : Fin 7 → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    curveDelta c k =
      c 0 k - 6 * c 1 k + 15 * c 2 k - 20 * c 3 k + 15 * c 4 k - 6 * c 5 k + c 6 k := by
  change coordProj k _ = _; rw [curveDelta_def, Fin.sum_univ_seven]; simp [c6]; norm_num; ring

private lemma evalCurve2_coord (c : Fin 3 → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (k : Fin 3) :
    Bezier.evalCurve 2 c t k =
      (1 - t) ^ 2 * c 0 k + 2 * t * (1 - t) * c 1 k + t ^ 2 * c 2 k := by
  change coordProj k _ = _; rw [Bezier.evalCurve_def, Fin.sum_univ_three]
  simp [Bezier.bernsteinEval_def]

private lemma evalCurve4_coord (c : Fin 5 → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (k : Fin 3) :
    Bezier.evalCurve 4 c t k = (1 - t) ^ 4 * c 0 k + 4 * t * (1 - t) ^ 3 * c 1 k +
      6 * t ^ 2 * (1 - t) ^ 2 * c 2 k + 4 * t ^ 3 * (1 - t) * c 3 k + t ^ 4 * c 4 k := by
  change coordProj k _ = _; rw [Bezier.evalCurve_def, Fin.sum_univ_five]
  simp [Bezier.bernsteinEval_def, c42]

private lemma evalCurve6_coord (c : Fin 7 → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (k : Fin 3) :
    Bezier.evalCurve 6 c t k = (1 - t) ^ 6 * c 0 k + 6 * t * (1 - t) ^ 5 * c 1 k +
      15 * t ^ 2 * (1 - t) ^ 4 * c 2 k + 20 * t ^ 3 * (1 - t) ^ 3 * c 3 k +
      15 * t ^ 4 * (1 - t) ^ 2 * c 4 k + 6 * t ^ 5 * (1 - t) * c 5 k + t ^ 6 * c 6 k := by
  change coordProj k _ = _; rw [Bezier.evalCurve_def, Fin.sum_univ_seven]
  simp [Bezier.bernsteinEval_def, c6]

private lemma isIrreducibleCurve_of_top_det {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3)
    (hdet : curveDelta c a * curveDelta1 c b ≠ curveDelta c b * curveDelta1 c a) :
    IsIrreducibleCurve c := by
  refine isIrreducibleCurve_of_top_pair_noncollinear hn c ⟨coordProj a, coordProj b, ?_⟩
  rwa [coordProj_apply, coordProj_apply, curveMonomialCoeff_last, curveMonomialCoeff_pred hn]

private lemma isIrreducibleCurve_of_coord_arith {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) (a₀ d : ℝ) (hd : d ≠ 0)
    (hc : ∀ i : Fin (n + 1), c i idx = a₀ + (i.1 : ℝ) * d) (hdelta : curveDelta c ≠ 0) :
    IsIrreducibleCurve c := by
  refine isIrreducibleCurve_of_coord_deg_one hn c hdelta ⟨coordProj idx, ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let cf : Fin (m + 1 + 1) → ℝ :=
    fun k ↦ if k.1 = 0 then a₀ else if k.1 = 1 then ((m + 1 : ℕ) : ℝ) * d else 0
  have hcf (k : Fin (m + 1 + 1)) : coordProj idx (curveMonomialCoeff c k) = cf k := by
    refine sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall
      (fun j ↦ coordProj idx (curveMonomialCoeff c j) - cf j) (fun t ↦ ?_) k)
    simp_rw [smul_sub, sum_sub_distrib, sub_eq_zero, smul_eq_mul]
    have hp := congrArg (((m + 1 : ℕ) : ℝ) * ·) (pow_eq_sum_bernstein (m + 1) 1 hn t).symm
    simp only [pow_one, Nat.choose_one_right, mul_sum] at hp
    rw [show (∑ j : Fin (m + 1 + 1), t ^ j.1 * coordProj idx (curveMonomialCoeff c j)) =
        coordProj idx (Bezier.evalCurve (m + 1) c t) by
      rw [evalCurve_eq_sum_monomial, map_sum]; simp only [map_smul, smul_eq_mul],
      Bezier.evalCurve_def, map_sum]
    simp_rw [map_smul, smul_eq_mul, coordProj_apply, hc, mul_add, sum_add_distrib, ← sum_mul,
      Bezier.sum_bernsteinEval, one_mul, show ∑ x : Fin (m + 1 + 1),
        Bezier.bernsteinEval (m + 1) x.1 t * ((x.1 : ℝ) * d) = d * (((m + 1 : ℕ) : ℝ) * t) by
        rw [← hp, mul_sum]; exact sum_congr rfl fun x _ ↦ by field_simp [hm0]]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [cf]; ring
  exact ⟨by rw [hcf ⟨1, by omega⟩]; simpa [cf] using mul_ne_zero hm0 hd, fun k hk ↦ by
    rw [hcf k]; simp only [cf, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, ↓reduceIte]⟩

private lemma div_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    a / b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ha hb.le, div_le_one_of_le₀ hab hb.le⟩

private lemma ivt_Icc_cases {lo₁ lo₂ hi₁ hi₂ : ℝ} (target : ℝ) (g : ℝ → ℝ)
    (h11 : lo₁ ≤ hi₁) (h12 : lo₁ ≤ hi₂) (h21 : lo₂ ≤ hi₁) (h22 : lo₂ ≤ hi₂)
    (hcont : ContinuousOn g (Set.Icc (max lo₁ lo₂) (min hi₁ hi₂)))
    (hlo₁ : lo₂ ≤ lo₁ → g lo₁ ≤ target) (hlo₂ : lo₁ ≤ lo₂ → g lo₂ ≤ target)
    (hhi₁ : hi₁ ≤ hi₂ → target ≤ g hi₁) (hhi₂ : hi₂ ≤ hi₁ → target ≤ g hi₂) :
    ∃ x ∈ Set.Icc (max lo₁ lo₂) (min hi₁ hi₂), g x = target :=
  intermediate_value_Icc (max_le (le_min h11 h12) (le_min h21 h22)) hcont
    ⟨(le_total lo₁ lo₂).elim (fun h ↦ (max_eq_right h).symm ▸ hlo₂ h)
      (fun h ↦ (max_eq_left h).symm ▸ hlo₁ h), (le_total hi₁ hi₂).elim
        (fun h ↦ (min_eq_left h).symm ▸ hhi₁ h) (fun h ↦ (min_eq_right h).symm ▸ hhi₂ h)⟩

private lemma ivt_Icc_min (hi target : ℝ) (g : ℝ → ℝ) (h0 : 0 ≤ min 1 hi)
    (hcont : ContinuousOn g (Set.Icc 0 (min 1 hi))) (hg0 : g 0 ≤ target)
    (h1 : 1 ≤ hi → target ≤ g 1) (h2 : hi ≤ 1 → target ≤ g hi) :
    ∃ x ∈ Set.Icc 0 (min 1 hi), g x = target :=
  intermediate_value_Icc h0 hcont ⟨hg0, (le_total 1 hi).elim
    (fun h ↦ (min_eq_left h).symm ▸ h1 h) (fun h ↦ (min_eq_right h).symm ▸ h2 h)⟩

private lemma evalTPB_mem_inter_of_shared {n m : ℕ}
    {S₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    {S₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3)}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ} (hrep : reparamTPBBilinear S₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ = S₂)
    {uv : ℝ × ℝ} (hmem : uv ∈ bilinearSharedDomain a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    evalTPB S₁ uv.1 uv.2 ∈ tpbLocus S₁ ∩ tpbLocus S₂ := by
  rcases (mem_bilinearSharedDomain_iff _ _ _ _ _ _ _ _ _).mp hmem with ⟨hu, hv, s, hs, t, ht, he⟩
  exact ⟨evalTPB_mem_tpbLocus S₁ hu hv, by
    rw [← hrep, tpbLocus_reparamTPBBilinear]; exact ⟨s, hs, t, ht, by dsimp only; rw [he]⟩⟩

private abbrev InEx5Hex (x y : ℝ) : Prop :=
  x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ 1 ≤ 5 * x + 3 * y ∧
    7 * x - 3 * y ≤ 5 ∧ -1 ≤ 5 * x - 3 * y ∧ x + y ≤ 5 / 3

private lemma mem_ex5Hex_reparam {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hA : InEx5Hex a₁ a₂) (hB : InEx5Hex b₁ b₂) (hC : InEx5Hex c₁ c₂) (hD : InEx5Hex d₁ d₂) :
    let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a b; InEx5Hex uv.1 uv.2 := by
  have lb (k₁ k₂ k₀ : ℝ) (h : ∀ x y, InEx5Hex x y → k₀ ≤ k₁ * x + k₂ * y) :
      k₀ ≤ k₁ * (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a b).1 +
        k₂ * (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a b).2 := by
    rw [← sub_nonneg, show k₁ * (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a b).1 +
        k₂ * (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a b).2 - k₀ =
        (1 - a) * (1 - b) * (k₁ * a₁ + k₂ * a₂ - k₀) + (1 - a) * b * (k₁ * d₁ + k₂ * d₂ - k₀) +
          a * b * (k₁ * c₁ + k₂ * c₂ - k₀) + a * (1 - b) * (k₁ * b₁ + k₂ * b₂ - k₀) by
      rw [bilinearReparam_apply]; dsimp only; ring]
    have _ := ha.1; have _ := hb.1; have _ := sub_nonneg.mpr ha.2; have _ := sub_nonneg.mpr hb.2
    have _ := sub_nonneg.mpr (h _ _ hA); have _ := sub_nonneg.mpr (h _ _ hB)
    have _ := sub_nonneg.mpr (h _ _ hC); have _ := sub_nonneg.mpr (h _ _ hD); positivity
  exact ⟨⟨by linarith [lb 1 0 0 fun _ _ h ↦ by linarith [h.1.1]],
      by linarith [lb (-1) 0 (-1) fun _ _ h ↦ by linarith [h.1.2]]⟩,
    ⟨by linarith [lb 0 1 0 fun _ _ h ↦ by linarith [h.2.1.1]],
      by linarith [lb 0 (-1) (-1) fun _ _ h ↦ by linarith [h.2.1.2]]⟩,
    lb 5 3 1 fun _ _ h ↦ h.2.2.1,
    by linarith [lb (-7) 3 (-5) fun _ _ h ↦ by linarith [h.2.2.2.1]],
    by linarith [lb 5 (-3) (-1) fun _ _ h ↦ by linarith [h.2.2.2.2.1]],
    by linarith [lb (-1) (-1) (-5 / 3) fun _ _ h ↦ by linarith [h.2.2.2.2.2]]⟩

-- ## Table 5 / Example 6 (Example 4 in text)

/-- Control points of degree-`(2, 2)` surface `S₁` from Table 5 (Example 4 / `example6`). -/
noncomputable def ex6S1 : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 0 0 0, pt3 1 0 1, pt3 2 0 (3 / 4)],
     ![pt3 0 (7 / 10) (-1 / 2), pt3 1 1 0, pt3 2 1 (6 / 5)],
     ![pt3 0 2 (-4 / 5), pt3 1 1 1, pt3 2 2 (3 / 4)] ]

/-- Definitional unfolding of `ex6S1`. -/
lemma ex6S1_def : ex6S1 = ![ ![pt3 0 0 0, pt3 1 0 1, pt3 2 0 (3 / 4)],
    ![pt3 0 (7 / 10) (-1 / 2), pt3 1 1 0, pt3 2 1 (6 / 5)],
    ![pt3 0 2 (-4 / 5), pt3 1 1 1, pt3 2 2 (3 / 4)] ] := by rfl

/-- Control points of degree-`(4, 4)` surface `S₂` from Table 5 (Example 4 / `example6`). -/
noncomputable def ex6S2 : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 (2/3) (-86/45) (95/36), pt3 (25/24) (-35/18) (409/180), pt3 (17/12) (-121/90)
    (5951/5760), pt3 (43/24) (-10109/11520) (8609/23040), pt3 (13/6) (-1123/2304) (5957/23040)],
    ![pt3 (3/4) (-85/108) (2027/2160), pt3 (37/32) (-93/160) (9631/11520), pt3 (25/16)
    (-5743/17280) (9151/17280), pt3 (63/32) (-23423/138240) (116701/276480), pt3 (19/8) (53/7680)
    (23203/46080)], ![pt3 (5/6) (1051/2430) (-1273/38880), pt3 (61/48) (87029/155520)
    (89543/311040), pt3 (41/24) (427381/933120) (1410439/1866240), pt3 (103/48) (3137/7680)
    (5157/5120), pt3 (31/12) (1151/2560) (154297/138240)], ![pt3 (11/12) (317/240) (101/2160),
    pt3 (133/96) (5191/4320) (22847/34560), pt3 (89/48) (108571/103680) (18113/13824),
    pt3 (223/96) (5179/5120) (150163/92160), pt3 (67/24) (259/256) (12917/7680)], ![pt3 1 (83/45)
    (63/80), pt3 (3/2) (947/576) (5461/5760), pt3 2 (12431/5760) (18029/34560), pt3 (5/2)
    (4631/1920) (2587/3840), pt3 3 (741/320) (621/640)] ]

/-- Definitional unfolding of `ex6S2`. -/
lemma ex6S2_def : ex6S2 = ![ ![pt3 (2/3) (-86/45) (95/36), pt3 (25/24) (-35/18) (409/180),
    pt3 (17/12) (-121/90) (5951/5760), pt3 (43/24) (-10109/11520) (8609/23040), pt3 (13/6)
    (-1123/2304) (5957/23040)], ![pt3 (3/4) (-85/108) (2027/2160), pt3 (37/32) (-93/160)
    (9631/11520), pt3 (25/16) (-5743/17280) (9151/17280), pt3 (63/32) (-23423/138240)
    (116701/276480), pt3 (19/8) (53/7680) (23203/46080)], ![pt3 (5/6) (1051/2430) (-1273/38880),
    pt3 (61/48) (87029/155520) (89543/311040), pt3 (41/24) (427381/933120) (1410439/1866240),
    pt3 (103/48) (3137/7680) (5157/5120), pt3 (31/12) (1151/2560) (154297/138240)], ![pt3 (11/12)
    (317/240) (101/2160), pt3 (133/96) (5191/4320) (22847/34560), pt3 (89/48) (108571/103680)
    (18113/13824), pt3 (223/96) (5179/5120) (150163/92160), pt3 (67/24) (259/256) (12917/7680)],
    ![pt3 1 (83/45) (63/80), pt3 (3/2) (947/576) (5461/5760), pt3 2 (12431/5760) (18029/34560),
    pt3 (5/2) (4631/1920) (2587/3840), pt3 3 (741/320) (621/640)] ] := by rfl

/-- Control points of shared trapezoid subpatch `S` from Table 5 (Example 4 / `example6`). -/
noncomputable def ex6S : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 (17/21) 0 (4267/7056), pt3 (31/28) 0 (10609/14112), pt3 (59/42) 0 (34927/42336),
    pt3 (143/84) 0 (277/336), pt3 2 0 (3/4)], ![pt3 (71/84) (1051/2352) (11633/35280),
    pt3 (127/112) (2227/4704) (71797/141120), pt3 (239/168) (6931/14112) (143093/211680),
    pt3 (575/336) (1/2) (5587/6720), pt3 2 (1/2) (39/40)], ![pt3 (37/42) (4537/5292) (9115/42336),
    pt3 (65/56) (1163/1323) (182957/423360), pt3 (121/84) (28897/31752) (817367/1270080),
    pt3 (289/168) (479/504) (8563/10080), pt3 2 1 (21/20)], ![pt3 (11/12) (109/90) (103/392),
    pt3 (19/16) (6127/5040) (4673/9408), pt3 (35/24) (4783/3780) (24463/35280), pt3 (83/48)
    (457/336) (5731/6720), pt3 2 (3/2) (39/40)], ![pt3 (20/21) (662/441) (991/2205), pt3 (17/14)
    (1313/882) (5867/8820), pt3 (31/21) (2074/1323) (41659/52920), pt3 (73/42) (73/42) (137/168),
    pt3 2 2 (3/4)] ]

/-- Definitional unfolding of `ex6S`. -/
lemma ex6S_def : ex6S = ![ ![pt3 (17/21) 0 (4267/7056), pt3 (31/28) 0 (10609/14112), pt3 (59/42) 0
    (34927/42336), pt3 (143/84) 0 (277/336), pt3 2 0 (3/4)], ![pt3 (71/84) (1051/2352)
    (11633/35280), pt3 (127/112) (2227/4704) (71797/141120), pt3 (239/168) (6931/14112)
    (143093/211680), pt3 (575/336) (1/2) (5587/6720), pt3 2 (1/2) (39/40)], ![pt3 (37/42)
    (4537/5292) (9115/42336), pt3 (65/56) (1163/1323) (182957/423360), pt3 (121/84) (28897/31752)
    (817367/1270080), pt3 (289/168) (479/504) (8563/10080), pt3 2 1 (21/20)], ![pt3 (11/12)
    (109/90) (103/392), pt3 (19/16) (6127/5040) (4673/9408), pt3 (35/24) (4783/3780)
    (24463/35280), pt3 (83/48) (457/336) (5731/6720), pt3 2 (3/2) (39/40)], ![pt3 (20/21)
    (662/441) (991/2205), pt3 (17/14) (1313/882) (5867/8820), pt3 (31/21) (2074/1323)
    (41659/52920), pt3 (73/42) (73/42) (137/168), pt3 2 2 (3/4)] ] := by rfl

/-- Exact value of `tpbRho ex6S1`. -/
theorem ex6S1_tpbRho : tpbRho ex6S1 = pt3 0 (13 / 5) (-47 / 10) := by
  ext k; fin_cases k <;> change coordProj _ _ = _ <;> rw [tpbRho_def] <;>
    simp [Fin.sum_univ_three, ex6S1] <;> norm_num

/-- Exact value of `tpbRho10 ex6S1`. -/
theorem ex6S1_tpbRho10 : tpbRho10 ex6S1 = pt3 0 (-3 / 10) (39 / 20) := by
  ext k; fin_cases k <;> change coordProj _ _ = _ <;> rw [tpbRho10_def] <;>
    simp [Fin.sum_univ_three, ex6S1] <;> norm_num

/-- Exact value of `tpbRho01 ex6S1`. -/
theorem ex6S1_tpbRho01 : tpbRho01 ex6S1 = pt3 0 (-8 / 5) (9 / 5) := by
  ext k; fin_cases k <;> change coordProj _ _ = _ <;> rw [tpbRho01_def] <;>
    simp [Fin.sum_univ_three, ex6S1] <;> norm_num

/-- `bilinearVecMatrix` of `ex6S1` has rank 2. -/
theorem ex6S1_bilinearVecMatrix_rank :
    (bilinearVecMatrix (tpbRho ex6S1) (tpbRho10 ex6S1) (tpbRho01 ex6S1)).rank = 2 :=
  rank_bilinearVecMatrix_eq_two_of_x_zero (by rw [ex6S1_tpbRho, pt3_zero])
    (by rw [ex6S1_tpbRho10, pt3_zero]) (by rw [ex6S1_tpbRho01, pt3_zero])
    (by rw [ex6S1_tpbRho, ex6S1_tpbRho10]; norm_num)

/-- The pair `{tpbRho ex6S1, tpbRho10 ex6S1}` is linearly independent. -/
theorem ex6S1_linearIndependent_pair : LinearIndependent ℝ ![tpbRho ex6S1, tpbRho10 ex6S1] :=
  linearIndependent_pair_of_det 1 2 (by rw [ex6S1_tpbRho, ex6S1_tpbRho10]; norm_num)

/-- The triple `{tpbRho ex6S1, tpbRho10 ex6S1, tpbRho01 ex6S1}` is linearly dependent. -/
theorem ex6S1_not_linearIndependent :
    ¬ LinearIndependent ℝ ![tpbRho ex6S1, tpbRho10 ex6S1, tpbRho01 ex6S1] :=
  (rank_bilinearVecMatrix_eq_three_iff _ _ _).not.mp
    (by rw [ex6S1_bilinearVecMatrix_rank]; decide)

/-- Example 6: `ex6S2` is the bilinear reparameterization of `ex6S1` on
`((-1, 1/3), (4/3, 1/2), (3/4, 3/2), (-1/4, 13/12))`. -/
theorem ex6_reparamTPBBilinear_eq :
    reparamTPBBilinear ex6S1 (-1) (1 / 3) (4 / 3) (1 / 2) (3 / 4) (3 / 2) (-1 / 4) (13 / 12) =
      ex6S2 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBBilinear, bilinearReparam_apply]
  ext idx; change coordProj idx (evalTPB ex6S1 _ _) = coordProj idx (evalTPB ex6S2 s t)
  simp only [coordProj_apply, evalTPB_eq_evalCurve, evalCurve2_coord, evalCurve4_coord, ex6S1,
    ex6S2]; fin_cases idx <;> (norm_num; ring)

/-- Non-collinearity of the first Example 6 quadrilateral. -/
theorem ex6_quadNonCollinear :
    QuadNonCollinear (-1) (1 / 3) (4 / 3) (1 / 2) (3 / 4) (3 / 2) (-1 / 4) (13 / 12) :=
  (quadNonCollinear_iff_exists_det_ne_zero _ _ _ _ _ _ _ _).mpr ⟨0, 1, by norm_num⟩

/-- First Example 6 solution to system `(k6)` for `(ex6S1, ex6S2)`. -/
theorem ex6_bilinearSysK6 :
    BilinearSysK6 ex6S1 ex6S2 (49 / 324) (81 / 256) (25 / 144) (49 / 144)
      (-1) (1 / 3) (4 / 3) (1 / 2) (3 / 4) (3 / 2) (-1 / 4) (13 / 12) := by
  convert bilinearSysK6_of_bilinearReparam (n := 2) (m := 2) (by decide) (by decide)
    (p₂ := ex6S2) (fun s t ↦ by rw [← ex6_reparamTPBBilinear_eq, evalTPB_reparamTPBBilinear])
    <;> norm_num

/-- Second Example 6 solution to system `(k6)` for `(ex6S1, ex6S2)`. -/
theorem ex6_alt_bilinearSysK6 :
    BilinearSysK6 ex6S1 ex6S2 (49 / 324) (81 / 256) (25 / 144) (49 / 144)
      (34 / 71) (271 / 183) (75 / 284) (-181 / 549) (-291 / 284) (15 / 122)
      (-277 / 568) (329 / 366) := by
  have hsys := (bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ex6_bilinearSysK6
  rw [bilinearSysK6_iff]; refine ⟨hsys.1, fun k ↦ ?_, fun k ↦ by fin_cases k <;> norm_num⟩
  rw [← hsys.2.1 k]; simp only [ex6S1_tpbRho, ex6S1_tpbRho10, ex6S1_tpbRho01]
  fin_cases k <;> ext idx <;> fin_cases idx <;> simp <;> norm_num

/-- The second `(k6)` solution does not reproduce `ex6S2`. -/
theorem ex6_alt_reparamTPBBilinear_ne :
    reparamTPBBilinear ex6S1 (34 / 71) (271 / 183) (75 / 284) (-181 / 549)
      (-291 / 284) (15 / 122) (-277 / 568) (329 / 366) ≠ ex6S2 := fun h ↦ by
  have h0 := congrArg (fun p : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3) ↦ evalTPB p 0 0 0) h
  rw [evalTPB_reparamTPBBilinear, bilinearReparam_apply] at h0
  simp only [evalTPB_eq_evalCurve, evalCurve2_coord, evalCurve4_coord, ex6S1, ex6S2] at h0
  norm_num at h0

/-- `ex6S1` is irreducible. -/
theorem ex6S1_irreducible : IsIrreducibleTPB ex6S1 := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_of_top_det (by decide) _ 1 2 ?_ <;>
      rw [curveDelta_deg2_coord, curveDelta_deg2_coord,
        curveDelta1_deg2_coord, curveDelta1_deg2_coord] <;> simp only [ex6S1] <;> norm_num
  · refine isIrreducibleCurve_of_coord_arith (by decide) _ 0 0 1 one_ne_zero
      (fun j ↦ by fin_cases i <;> fin_cases j <;> simp [ex6S1]) (ne_zero_of_coord_nz (i := 2)
        (by fin_cases i <;> rw [curveDelta_deg2_coord] <;> simp only [ex6S1] <;> norm_num))

/-- `ex6S2` is irreducible. -/
theorem ex6S2_irreducible : IsIrreducibleTPB ex6S2 := by
  have hx (i j : Fin 5) :
      ex6S2 i j 0 = (2 / 3 + (i.1 : ℝ) / 12) + (j.1 : ℝ) * (3 / 8 + (i.1 : ℝ) / 32) := by
    fin_cases i <;> fin_cases j <;> simp only [ex6S2] <;> norm_num
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · refine isIrreducibleCurve_of_coord_arith (by decide) _ 0 (2 / 3 + (j.1 : ℝ) * (3 / 8))
      (1 / 12 + (j.1 : ℝ) / 32) (by positivity) (fun i ↦ by rw [hx]; ring)
      (ne_zero_of_coord_nz (i := 1)
        (by fin_cases j <;> rw [curveDelta_deg4_coord] <;> simp only [ex6S2] <;> norm_num))
  · refine isIrreducibleCurve_of_coord_arith (by decide) _ 0 (2 / 3 + (i.1 : ℝ) / 12)
      (3 / 8 + (i.1 : ℝ) / 32) (by positivity) (hx i) (ne_zero_of_coord_nz (i := 1)
        (by fin_cases i <;> rw [curveDelta_deg4_coord] <;> simp only [ex6S2] <;> norm_num))

/-- Example 6: `ex6S1` and `ex6S2` have coincidence. -/
theorem ex6_haveCoincidence : HaveCoincidence ex6S1 ex6S2 :=
  haveCoincidence_of_gridEq_reparamTPBBilinear
    (by rw [ex6_reparamTPBBilinear_eq]; exact gridEqUpToSymm_refl ex6S2)

/-- Example 6: shared trapezoid `ex6S` (`((0, 17/42), (1, 10/21), (1, 1), (0, 1))`). -/
theorem ex6S_reparamTPBBilinear_eq :
    reparamTPBBilinear ex6S1 0 (17 / 42) 1 (10 / 21) 1 1 0 1 = ex6S := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBBilinear, bilinearReparam_apply]
  ext idx; change coordProj idx (evalTPB ex6S1 _ _) = coordProj idx (evalTPB ex6S s t)
  simp only [coordProj_apply, evalTPB_eq_evalCurve, evalCurve2_coord, evalCurve4_coord,
    ex6S1, ex6S]; fin_cases idx <;> (norm_num; ring)

/-- The shared trapezoid surface `ex6S` is degree-elevated and hence not irreducible. -/
theorem ex6S_not_irreducible : ¬ IsIrreducibleTPB ex6S := fun h ↦ by
  have hd : curveDelta (fun i ↦ ex6S i 4) = 0 := by
    ext idx; change coordProj idx (curveDelta (fun i ↦ ex6S i 4)) = 0
    rw [coordProj_apply, curveDelta_deg4_coord]; fin_cases idx <;> simp only [ex6S] <;> norm_num
  exact ((isIrreducibleTPB_iff ex6S).mp h).1 4 |>.curveDelta_ne_zero hd

/-- Example 6: exact characterization of the shared trapezoid domain in `[0, 1]²`. -/
theorem ex6_bilinearSharedDomain_eq :
    bilinearSharedDomain (-1) (1 / 3) (4 / 3) (1 / 2) (3 / 4) (3 / 2) (-1 / 4) (13 / 12) =
      { uv : ℝ × ℝ | uv.1 ∈ Set.Icc 0 1 ∧ uv.2 ∈ Set.Icc 0 1 ∧
        17 / 42 + uv.1 / 14 ≤ uv.2 } := by
  ext ⟨u₀, v₀⟩; rw [mem_bilinearSharedDomain_iff, Set.mem_ofPred_eq]; dsimp only; constructor
  · rintro ⟨hu, hv, s, hs, t, ht, heq⟩
    rw [bilinearReparam_apply, Prod.ext_iff] at heq; dsimp only at heq
    exact ⟨hu, hv, by nlinarith [mul_nonneg (by linarith [hs.1] : 0 ≤ 39 / 4 + 29 / 6 * s) ht.1,
      (by rw [← heq.1, ← heq.2]; ring : 14 * v₀ - u₀ - 17 / 3 = (39 / 4 + 29 / 6 * s) * t)]⟩
  · rintro ⟨hu, hv, htrap⟩; refine ⟨hu, hv, ?_⟩
    let sOf (t : ℝ) := (u₀ + 1 - 3 / 4 * t) / (7 / 3 - 4 / 3 * t)
    let g (t : ℝ) := (bilinearReparam (-1) (1 / 3) (4 / 3) (1 / 2)
      (3 / 4) (3 / 2) (-1 / 4) (13 / 12) (sOf t) t).2
    have hden : ∀ t ∈ Set.Icc (0 : ℝ) (min 1 (12 / 7 * (4 / 3 - u₀))),
        (7 / 3 : ℝ) - 4 / 3 * t ≠ 0 := fun t ht ↦ by linarith [ht.2.trans (min_le_left 1 _)]
    have ⟨t, ht, hgt⟩ := ivt_Icc_min (12 / 7 * (4 / 3 - u₀)) v₀ g
      (le_min zero_le_one (by linarith [hu.2]))
      (by simp only [g, bilinearReparam_apply, sOf]; fun_prop (disch := exact hden))
      (by rw [show g 0 = 17 / 42 + u₀ / 14 by simp only [g, bilinearReparam_apply, sOf]; ring]
          exact htrap)
      (fun _ ↦ by
        have : g 1 = 19 / 16 + 5 / 12 * u₀ := by simp only [g, bilinearReparam_apply, sOf]; ring
        linarith [hu.1, hv.2])
      (fun h ↦ by
        have hs1 : sOf (12 / 7 * (4 / 3 - u₀)) = 1 :=
          (div_eq_one_iff_eq (by linarith)).mpr (by ring)
        dsimp only [g]; rw [hs1, bilinearReparam_apply]; dsimp only; linarith [hv.2, hu.2])
    refine ⟨sOf t, div_mem_Icc (by linarith [hu.1, ht.2.trans (min_le_left 1 _)])
      (by linarith [ht.2.trans (min_le_right 1 _)]) (by linarith [ht.2.trans (min_le_left 1 _)]),
      t, ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, Prod.ext ?_ hgt⟩
    rw [show (bilinearReparam (-1) (1 / 3) (4 / 3) (1 / 2) (3 / 4) (3 / 2) (-1 / 4) (13 / 12)
        (sOf t) t).1 = -1 + 3 / 4 * t + (7 / 3 - 4 / 3 * t) * sOf t by
      rw [bilinearReparam_apply]; ring]
    dsimp only [sOf]; rw [mul_div_cancel₀ _ (hden t ht)]; ring

/-- Example 6: `tpbLocus ex6S ⊆ tpbLocus ex6S1 ∩ tpbLocus ex6S2`. -/
theorem ex6S_locus_subset : tpbLocus ex6S ⊆ tpbLocus ex6S1 ∩ tpbLocus ex6S2 := by
  rintro x hx; rw [← ex6S_reparamTPBBilinear_eq, tpbLocus_reparamTPBBilinear] at hx
  rcases hx with ⟨s, hs, t, ht, rfl⟩
  refine evalTPB_mem_inter_of_shared ex6_reparamTPBBilinear_eq ?_
  rw [ex6_bilinearSharedDomain_eq, bilinearReparam_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- Example 6: `ex6S1` and `ex6S2` have a coincident part. -/
theorem ex6_haveCoincidentPart : HaveCoincidentPart ex6S1 ex6S2 :=
  (haveCoincidentPart_iff _ _).mpr ⟨ex6_haveCoincidence, _,
    ex6S_locus_subset (evalTPB_mem_tpbLocus ex6S ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩)⟩

-- ## Table 3 / Example 5

/-- Control points of degree-`(2, 4)` surface `S₁` from Table 3 (Example 5). -/
noncomputable def ex5S1 : Fin 3 → Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 0 0 0, pt3 0 (7 / 10) (-1 / 2), pt3 0 2 (-4 / 5), pt3 0 (23 / 10) (-4 / 5), pt3 0 3 1],
     ![pt3 1 0 1, pt3 1 1 0, pt3 1 1 1, pt3 1 (6 / 5) (6 / 5), pt3 1 (3 / 2) (4 / 3)],
     ![pt3 2 0 (3 / 4), pt3 2 1 (6 / 5), pt3 2 2 (3 / 4), pt3 2 3 1, pt3 2 4 (3 / 2)] ]

/-- Definitional unfolding of `ex5S1`. -/
lemma ex5S1_def : ex5S1 = ![ ![pt3 0 0 0, pt3 0 (7 / 10) (-1 / 2), pt3 0 2 (-4 / 5),
      pt3 0 (23 / 10) (-4 / 5), pt3 0 3 1],
    ![pt3 1 0 1, pt3 1 1 0, pt3 1 1 1, pt3 1 (6 / 5) (6 / 5), pt3 1 (3 / 2) (4 / 3)],
    ![pt3 2 0 (3 / 4), pt3 2 1 (6 / 5), pt3 2 2 (3 / 4), pt3 2 3 1, pt3 2 4 (3 / 2)] ] := by rfl

/-- Raw printed control points of degree-`(6, 6)` surface `S₂` from Table 3 (Example 5),
with printed entry `p_{6,1} = (0, 17/15, -203/405)`. -/
noncomputable def ex5S2_raw : Fin 7 → Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 1 (-79/32) (2717/768), pt3 (7/6) (-4151/2880) (19667/17280), pt3 (4/3) (-277/1800)
    (4481/14400), pt3 (3/2) (1361/3600) (44467/64800), pt3 (5/3) (5447/6075) (255913/291600),
    pt3 (11/6) (1991/1215) (26399/29160), pt3 2 (8/3) (1687/1620)], ![pt3 (5/6) (-3973/2880)
    (4081/1728), pt3 1 (-3143/4320) (191717/207360), pt3 (7/6) (2489/8640) (250213/777600),
    pt3 (4/3) (9049/12150) (1379747/2332800), pt3 (3/2) (175433/145800) (668537/874800),
    pt3 (5/3) (13499/7290) (307297/349920), pt3 (11/6) (3341/1215) (32099/29160)], ![pt3 (2/3)
    (-2269/3600) (22961/21600), pt3 (5/6) (-1883/14400) (157141/388800), pt3 1 (26249/38880)
    (2976581/23328000), pt3 (7/6) (2027447/1944000) (1061101/2332800), pt3 (4/3) (520417/364500)
    (6107587/8748000), pt3 (3/2) (96541/48600) (264529/291600), pt3 (5/3) (5609/2025)
    (115331/97200)], ![pt3 (1/2) (-203/900) (14257/32400), pt3 (2/3) (55237/194400)
    (96383/583200), pt3 (5/6) (1863737/1944000) (17473/233280), pt3 1 (272407/216000)
    (4416611/10368000), pt3 (7/6) (3084847/1944000) (1652957/2332800), pt3 (4/3) (33577/16200)
    (27907/28800), pt3 (3/2) (89399/32400) (246491/194400)], ![pt3 (1/3) (1819/12150)
    (18443/145800), pt3 (1/2) (12494/18225) (-1339/437400), pt3 (2/3) (904483/729000)
    (35749/4374000), pt3 (5/6) (318233/216000) (29029/77760), pt3 1 (1014119/583200)
    (48464383/69984000), pt3 (7/6) (100631/46656) (6996317/6998400), pt3 (4/3) (133901/48600)
    (1543601/1166400)], ![pt3 (1/6) (2891/4860) (-1411/7290), pt3 (1/3) (1613/1458)
    (-42221/174960), pt3 (1/2) (37217/24300) (-18343/145800), pt3 (2/3) (328277/194400)
    (169903/583200), pt3 (5/6) (2213237/1166400) (2383159/3499200), pt3 1 (87773/38880)
    (1983853/1866240), pt3 (7/6) (8009/2880) (224443/155520)], ![pt3 0 (17/15) (-203/405),
    pt3 0 (17/15) (-203/405), pt3 (1/3) (22679/12150) (-24437/145800), pt3 (1/2) (31721/16200)
    (34481/97200), pt3 (2/3) (206657/97200) (499307/583200), pt3 (5/6) (190249/77760)
    (62737/46656), pt3 1 (7553/2592) (112733/62208)] ]

/-- Definitional unfolding of `ex5S2_raw`. -/
lemma ex5S2_raw_def : ex5S2_raw = ![ ![pt3 1 (-79/32) (2717/768), pt3 (7/6) (-4151/2880)
    (19667/17280), pt3 (4/3) (-277/1800) (4481/14400), pt3 (3/2) (1361/3600) (44467/64800),
    pt3 (5/3) (5447/6075) (255913/291600), pt3 (11/6) (1991/1215) (26399/29160), pt3 2 (8/3)
    (1687/1620)], ![pt3 (5/6) (-3973/2880) (4081/1728), pt3 1 (-3143/4320) (191717/207360),
    pt3 (7/6) (2489/8640) (250213/777600), pt3 (4/3) (9049/12150) (1379747/2332800), pt3 (3/2)
    (175433/145800) (668537/874800), pt3 (5/3) (13499/7290) (307297/349920), pt3 (11/6)
    (3341/1215) (32099/29160)], ![pt3 (2/3) (-2269/3600) (22961/21600), pt3 (5/6) (-1883/14400)
    (157141/388800), pt3 1 (26249/38880) (2976581/23328000), pt3 (7/6) (2027447/1944000)
    (1061101/2332800), pt3 (4/3) (520417/364500) (6107587/8748000), pt3 (3/2) (96541/48600)
    (264529/291600), pt3 (5/3) (5609/2025) (115331/97200)], ![pt3 (1/2) (-203/900) (14257/32400),
    pt3 (2/3) (55237/194400) (96383/583200), pt3 (5/6) (1863737/1944000) (17473/233280), pt3 1
    (272407/216000) (4416611/10368000), pt3 (7/6) (3084847/1944000) (1652957/2332800), pt3 (4/3)
    (33577/16200) (27907/28800), pt3 (3/2) (89399/32400) (246491/194400)], ![pt3 (1/3)
    (1819/12150) (18443/145800), pt3 (1/2) (12494/18225) (-1339/437400), pt3 (2/3) (904483/729000)
    (35749/4374000), pt3 (5/6) (318233/216000) (29029/77760), pt3 1 (1014119/583200)
    (48464383/69984000), pt3 (7/6) (100631/46656) (6996317/6998400), pt3 (4/3) (133901/48600)
    (1543601/1166400)], ![pt3 (1/6) (2891/4860) (-1411/7290), pt3 (1/3) (1613/1458)
    (-42221/174960), pt3 (1/2) (37217/24300) (-18343/145800), pt3 (2/3) (328277/194400)
    (169903/583200), pt3 (5/6) (2213237/1166400) (2383159/3499200), pt3 1 (87773/38880)
    (1983853/1866240), pt3 (7/6) (8009/2880) (224443/155520)], ![pt3 0 (17/15) (-203/405), pt3 0
    (17/15) (-203/405), pt3 (1/3) (22679/12150) (-24437/145800), pt3 (1/2) (31721/16200)
    (34481/97200), pt3 (2/3) (206657/97200) (499307/583200), pt3 (5/6) (190249/77760)
    (62737/46656), pt3 1 (7553/2592) (112733/62208)] ] := by rfl

/-- Corrected degree-`(6, 6)` surface `S₂` from Table 3 with
`p_{6,1} = (1/6, 7631/4860, -3151/7290)`. -/
noncomputable def ex5S2 (i j : Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  if i.1 = 6 ∧ j.1 = 1 then pt3 (1 / 6) (7631 / 4860) (-3151 / 7290) else ex5S2_raw i j

/-- Definitional unfolding of `ex5S2`. -/
lemma ex5S2_def : ex5S2 = fun i j ↦ if i.1 = 6 ∧ j.1 = 1 then
    pt3 (1 / 6) (7631 / 4860) (-3151 / 7290) else ex5S2_raw i j := by rfl

/-- Entrywise evaluation of `ex5S2`. -/
@[simp] lemma ex5S2_apply (i j : Fin 7) : ex5S2 i j = if i.1 = 6 ∧ j.1 = 1 then
    pt3 (1 / 6) (7631 / 4860) (-3151 / 7290) else ex5S2_raw i j := by rfl

private lemma ex5S2_coord (i j : Fin 7) (idx : Fin 3) : ex5S2 i j idx =
    if i.1 = 6 ∧ j.1 = 1 then pt3 (1 / 6) (7631 / 4860) (-3151 / 7290) idx
    else ex5S2_raw i j idx := by rw [ex5S2_apply]; split_ifs <;> rfl

/-- The printed Table 3 entry `p_{6,1}` differs from the corrected control polygon `ex5S2`. -/
theorem ex5S2_raw_ne_ex5S2 : ex5S2_raw ≠ ex5S2 := fun h ↦ by
  have h61 := congrArg (fun p : Fin 7 → Fin 7 → EuclideanSpace ℝ (Fin 3) ↦ p 6 1 0) h
  rw [ex5S2_coord] at h61; simp only [ex5S2_raw, pt3_zero] at h61; norm_num at h61

/-- Exact value of `tpbRho ex5S1`. -/
theorem ex5S1_tpbRho : tpbRho ex5S1 = pt3 0 (28 / 5) (-463 / 60) := by
  ext k; fin_cases k <;> change coordProj _ _ = _ <;> rw [tpbRho_def] <;>
    simp [Fin.sum_univ_three, Fin.sum_univ_five, ex5S1, c42] <;> norm_num

/-- Exact value of `tpbRho10 ex5S1`. -/
theorem ex5S1_tpbRho10 : tpbRho10 ex5S1 = pt3 0 (-43 / 10) (32 / 15) := by
  ext k; fin_cases k <;> change coordProj _ _ = _ <;> rw [tpbRho10_def] <;>
    simp [Fin.sum_univ_three, Fin.sum_univ_five, ex5S1, c42] <;> norm_num

/-- Exact value of `tpbRho01 ex5S1`. -/
theorem ex5S1_tpbRho01 : tpbRho01 ex5S1 = pt3 0 (-4) (73 / 10) := by
  ext k; fin_cases k <;> change coordProj _ _ = _ <;> rw [tpbRho01_def] <;>
    simp [Fin.sum_univ_three, Fin.sum_univ_five, ex5S1, c42] <;> norm_num

/-- `bilinearVecMatrix` of `ex5S1` has rank 2 (all three corner vectors have `x = 0`). -/
theorem ex5S1_bilinearVecMatrix_rank :
    (bilinearVecMatrix (tpbRho ex5S1) (tpbRho10 ex5S1) (tpbRho01 ex5S1)).rank = 2 :=
  rank_bilinearVecMatrix_eq_two_of_x_zero (by rw [ex5S1_tpbRho, pt3_zero])
    (by rw [ex5S1_tpbRho10, pt3_zero]) (by rw [ex5S1_tpbRho01, pt3_zero])
    (by rw [ex5S1_tpbRho, ex5S1_tpbRho10]; norm_num)

/-- The pair `{tpbRho ex5S1, tpbRho10 ex5S1}` is linearly independent. -/
theorem ex5S1_linearIndependent_pair : LinearIndependent ℝ ![tpbRho ex5S1, tpbRho10 ex5S1] :=
  linearIndependent_pair_of_det 1 2 (by rw [ex5S1_tpbRho, ex5S1_tpbRho10]; norm_num)

/-- The triple `{tpbRho ex5S1, tpbRho10 ex5S1, tpbRho01 ex5S1}` is linearly dependent. -/
theorem ex5S1_not_linearIndependent :
    ¬ LinearIndependent ℝ ![tpbRho ex5S1, tpbRho10 ex5S1, tpbRho01 ex5S1] :=
  (rank_bilinearVecMatrix_eq_three_iff _ _ _).not.mp
    (by rw [ex5S1_bilinearVecMatrix_rank]; decide)

private lemma ex5S2_x (i j : Fin 7) : ex5S2 i j 0 = 1 - (i.1 : ℝ) / 6 + (j.1 : ℝ) / 6 := by
  fin_cases i <;> fin_cases j <;> simp only [ex5S2_coord, ex5S2_raw, pt3_zero] <;> norm_num

/-- Example 5: `ex5S2` is the bilinear reparameterization of `ex5S1` on quadrilateral
`((1/2, -1/2), (0, 1/3), (1/2, 7/6), (1, 2/3))`. -/
theorem ex5_reparamTPBBilinear_eq :
    reparamTPBBilinear ex5S1 (1 / 2) (-1 / 2) 0 (1 / 3) (1 / 2) (7 / 6) 1 (2 / 3) = ex5S2 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBBilinear, bilinearReparam_apply]
  have hu : (1 - s) * (1 - t) * (1 / 2) + (1 - s) * t * 1 + s * t * (1 / 2) + s * (1 - t) * 0 =
      (1 - s + t) / 2 := by ring
  ext idx; change coordProj idx (evalTPB ex5S1 _ _) = coordProj idx (evalTPB ex5S2 s t)
  rw [coordProj_apply, coordProj_apply, hu]; fin_cases idx
  · have hlin (x : ℝ) : ∑ i : Fin 7, Bezier.bernsteinEval 6 i.1 x * ((i.1 : ℝ) / 6) = x := by
      simpa only [mul_comm, pow_one, Nat.choose_one_right, Nat.cast_ofNat] using
        (pow_eq_sum_bernstein 6 1 (by decide) x).symm
    trans 1 - s + t
    · rw [evalTPB_eq_evalCurve, evalCurve2_coord]
      simp only [evalCurve4_coord, ex5S1]; norm_num; ring
    · symm; change coordProj 0 _ = _
      rw [evalTPB_eq_evalCurve]
      simp only [Bezier.evalCurve_def, map_sum, map_smul, smul_eq_mul, coordProj_apply, ex5S2_x]
      have hin (i : Fin 7) : ∑ j : Fin 7, Bezier.bernsteinEval 6 j.1 t *
          (1 - (i.1 : ℝ) / 6 + (j.1 : ℝ) / 6) = 1 - (i.1 : ℝ) / 6 + t := by
        simp_rw [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
          Bezier.sum_bernsteinEval, one_mul, hlin]
      simp_rw [hin, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
        Bezier.sum_bernsteinEval, one_mul, hlin]
  all_goals
    rw [evalTPB_eq_evalCurve, evalTPB_eq_evalCurve, evalCurve2_coord, evalCurve6_coord]
    simp only [evalCurve4_coord, evalCurve6_coord, ex5S1, ex5S2_apply]; norm_num
    simp only [ex5S2_raw]; norm_num; ring

/-- Non-collinearity of the Example 5 domain quadrilateral. -/
theorem ex5_quadNonCollinear :
    QuadNonCollinear (1 / 2) (-1 / 2) 0 (1 / 3) (1 / 2) (7 / 6) 1 (2 / 3) :=
  (quadNonCollinear_iff_exists_det_ne_zero _ _ _ _ _ _ _ _).mpr ⟨0, 1, by norm_num⟩

/-- Example 5: `(625/5184, 2401/5184, 1/64, 625/5184, 1/2, -1/2, 0, 1/3, 1/2, 7/6, 1, 2/3)` solves
system `(k6)` for `(ex5S1, ex5S2)`. -/
theorem ex5_bilinearSysK6 :
    BilinearSysK6 ex5S1 ex5S2 (625 / 5184) (2401 / 5184) (1 / 64) (625 / 5184)
      (1 / 2) (-1 / 2) 0 (1 / 3) (1 / 2) (7 / 6) 1 (2 / 3) := by
  convert bilinearSysK6_of_bilinearReparam (n := 2) (m := 4) (by decide) (by decide)
    (p₂ := ex5S2) (fun s t ↦ by rw [← ex5_reparamTPBBilinear_eq, evalTPB_reparamTPBBilinear])
    <;> norm_num

/-- `ex5S1` is irreducible. -/
theorem ex5S1_irreducible : IsIrreducibleTPB ex5S1 := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · refine isIrreducibleCurve_of_coord_arith (by decide) _ 0 0 1 one_ne_zero
      (fun i ↦ by fin_cases i <;> fin_cases j <;> simp [ex5S1]) (ne_zero_of_coord_nz (i := 2)
        (by fin_cases j <;> rw [curveDelta_deg2_coord] <;> simp only [ex5S1] <;> norm_num))
  · have htop (k : Fin 3) (hk : k = 0 ∨ k = 1) : IsIrreducibleCurve (ex5S1 k) :=
      isIrreducibleCurve_of_top_det (by decide) _ 1 2 (by
        rcases hk with rfl | rfl <;> rw [curveDelta_deg4_coord, curveDelta_deg4_coord,
          curveDelta1_deg4_coord, curveDelta1_deg4_coord] <;> simp only [ex5S1] <;> norm_num)
    fin_cases i
    exacts [htop 0 (Or.inl rfl), htop 1 (Or.inr rfl),
      isIrreducibleCurve_of_coord_arith (by decide) _ 1 0 1 one_ne_zero
        (fun j ↦ by fin_cases j <;> simp [ex5S1]) (ne_zero_of_coord_nz (i := 2)
          (by rw [curveDelta_deg4_coord]; simp only [ex5S1]; norm_num))]

/-- `ex5S2` is irreducible. -/
theorem ex5S2_irreducible : IsIrreducibleTPB ex5S2 := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · refine isIrreducibleCurve_of_coord_arith (by decide) _ 0 (1 + (j.1 : ℝ) / 6) (-1 / 6)
      (by norm_num) (fun i ↦ by rw [ex5S2_x]; ring) (ne_zero_of_coord_nz (i := 1)
        (by fin_cases j <;> rw [curveDelta_deg6_coord] <;> simp only [ex5S2_coord] <;>
          norm_num <;> simp only [ex5S2_raw] <;> norm_num))
  · refine isIrreducibleCurve_of_coord_arith (by decide) _ 0 (1 - (i.1 : ℝ) / 6) (1 / 6)
      (by norm_num) (fun j ↦ by rw [ex5S2_x]; ring) (ne_zero_of_coord_nz (i := 1)
        (by fin_cases i <;> rw [curveDelta_deg6_coord] <;> simp only [ex5S2_coord] <;>
          norm_num <;> simp only [ex5S2_raw] <;> norm_num))

/-- Example 5: `ex5S1` and `ex5S2` have coincidence. -/
theorem ex5_haveCoincidence : HaveCoincidence ex5S1 ex5S2 :=
  haveCoincidence_of_gridEq_reparamTPBBilinear
    (by rw [ex5_reparamTPBBilinear_eq]; exact gridEqUpToSymm_refl ex5S2)

/-- Example 5: exact hexagon characterization of the shared parameter domain. -/
theorem ex5_bilinearSharedDomain_eq :
    bilinearSharedDomain (1 / 2) (-1 / 2) 0 (1 / 3) (1 / 2) (7 / 6) 1 (2 / 3) =
      { uv : ℝ × ℝ | uv.1 ∈ Set.Icc 0 1 ∧ uv.2 ∈ Set.Icc 0 1 ∧
        1 ≤ 5 * uv.1 + 3 * uv.2 ∧ 7 * uv.1 - 3 * uv.2 ≤ 5 ∧
        -1 ≤ 5 * uv.1 - 3 * uv.2 ∧ uv.1 + uv.2 ≤ 5 / 3 } := by
  ext ⟨u₀, v₀⟩; rw [mem_bilinearSharedDomain_iff, Set.mem_ofPred_eq]; dsimp only; constructor
  · rintro ⟨hu, hv, s, hs, t, ht, heq⟩
    rw [bilinearReparam_apply, Prod.ext_iff] at heq; dsimp only at heq
    refine ⟨hu, hv,
      by nlinarith [mul_nonneg ht.1 (by linarith [hs.2] : 0 ≤ 6 - s),
        (by rw [← heq.1, ← heq.2]; ring : 5 * u₀ + 3 * v₀ - 1 = t * (6 - s))],
      by nlinarith [mul_nonneg hs.1 (by linarith [ht.2] : 0 ≤ 6 - t),
        (by rw [← heq.1, ← heq.2]; ring : 5 - 7 * u₀ + 3 * v₀ = s * (6 - t))],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith [ht.2] : 0 ≤ 5 - t),
        (by rw [← heq.1, ← heq.2]; ring : 5 * u₀ - 3 * v₀ + 1 = (1 - s) * (5 - t))],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [hs.2] : 0 ≤ 5 - s),
        (by rw [← heq.1, ← heq.2]; ring : 5 - 3 * u₀ - 3 * v₀ = (1 - t) * (5 - s))]⟩
  · rintro ⟨hu, hv, h1, h2, h3, h4⟩; refine ⟨hu, hv, ?_⟩
    let g (s : ℝ) := (bilinearReparam (1 / 2) (-1 / 2) 0 (1 / 3)
      (1 / 2) (7 / 6) 1 (2 / 3) s (s + 2 * u₀ - 1)).2
    have ⟨s, hs, hgs⟩ : ∃ s ∈ Set.Icc (max 0 (1 - 2 * u₀)) (min 1 (2 - 2 * u₀)), g s = v₀ := by
      refine ivt_Icc_cases v₀ g zero_le_one (by linarith) (by linarith [hu.1]) (by linarith)
        (by simp only [g, bilinearReparam_apply]; fun_prop) ?_ ?_ ?_ ?_
      all_goals intro _; simp only [g, bilinearReparam_apply]; ring_nf; linarith
    refine ⟨s, ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩, s + 2 * u₀ - 1,
      ⟨by linarith [(le_max_right 0 (1 - 2 * u₀)).trans hs.1],
       by linarith [hs.2.trans (min_le_right 1 (2 - 2 * u₀))]⟩,
      Prod.ext (by rw [bilinearReparam_apply]; dsimp only; ring) hgs⟩

/-- First shared TPB subpatch of Example 5 covering `((1/5, 0), (2/3, 1), (2/5, 1), (0, 1/3))`. -/
noncomputable def ex5Patch1 : Fin 7 → Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  reparamTPBBilinear ex5S1 (1 / 5) 0 (2 / 3) 1 (2 / 5) 1 0 (1 / 3)

/-- Definitional unfolding of `ex5Patch1`. -/
lemma ex5Patch1_def :
    ex5Patch1 = reparamTPBBilinear ex5S1 (1 / 5) 0 (2 / 3) 1 (2 / 5) 1 0 (1 / 3) := by rfl

/-- Second shared TPB subpatch of Example 5 covering
`((1/5, 0), (5/7, 0), (1, 2/3), (2/3, 1))`. -/
noncomputable def ex5Patch2 : Fin 7 → Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  reparamTPBBilinear ex5S1 (1 / 5) 0 (5 / 7) 0 1 (2 / 3) (2 / 3) 1

/-- Definitional unfolding of `ex5Patch2`. -/
lemma ex5Patch2_def :
    ex5Patch2 = reparamTPBBilinear ex5S1 (1 / 5) 0 (5 / 7) 0 1 (2 / 3) (2 / 3) 1 := by rfl

/-- Example 5: the shared parameter hexagon equals the union of the images of `[0, 1]²` under
the two bilinear patch parameterizations `ex5Patch1` and `ex5Patch2`. -/
theorem ex5_sharedDomain_eq_patches :
    bilinearSharedDomain (1 / 2) (-1 / 2) 0 (1 / 3) (1 / 2) (7 / 6) 1 (2 / 3) =
      { uv : ℝ × ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
        bilinearReparam (1 / 5) 0 (2 / 3) 1 (2 / 5) 1 0 (1 / 3) a b = uv } ∪
      { uv : ℝ × ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
        bilinearReparam (1 / 5) 0 (5 / 7) 0 1 (2 / 3) (2 / 3) 1 a b = uv } := by
  rw [ex5_bilinearSharedDomain_eq]; ext ⟨u₀, v₀⟩; simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hv, h1, h2, h3, h4⟩
    rcases le_total (15 * u₀ - 7 * v₀) 3 with hseam | hseam
    · left; let c := 3 / 4 * (5 * u₀ - v₀ - 1)
      let g (b : ℝ) := (bilinearReparam (1 / 5) 0 (2 / 3) 1 (2 / 5) 1 0 (1 / 3) (b + c) b).2
      have ⟨b, hb, hgb⟩ : ∃ b ∈ Set.Icc (max 0 (-c)) (min 1 (1 - c)), g b = v₀ := by
        refine ivt_Icc_cases v₀ g zero_le_one (by dsimp [c]; linarith [hv.2])
          (by dsimp [c]; linarith [hu.1]) (by linarith)
          (by simp only [g, bilinearReparam_apply]; fun_prop) ?_ ?_ ?_ ?_
        all_goals intro _; simp only [g, bilinearReparam_apply, c]; ring_nf; linarith [hv.2]
      refine ⟨b + c, ⟨by linarith [(le_max_right 0 (-c)).trans hb.1],
        by linarith [hb.2.trans (min_le_right 1 (1 - c))]⟩,
        b, ⟨(le_max_left _ _).trans hb.1, hb.2.trans (min_le_left _ _)⟩, Prod.ext ?_ hgb⟩
      linarith [hgb, (by simp only [g, bilinearReparam_apply, c]; ring :
        5 * (bilinearReparam (1 / 5) 0 (2 / 3) 1 (2 / 5) 1 0 (1 / 3) (b + c) b).1 - g b =
          5 * u₀ - v₀)]
    · right; let bOf (a : ℝ) := 3 * v₀ / (3 - a)
      let g (a : ℝ) := (bilinearReparam (1 / 5) 0 (5 / 7) 0 1 (2 / 3) (2 / 3) 1 a (bOf a)).1
      have hden : ∀ a ∈ Set.Icc (0 : ℝ) (min 1 (3 - 3 * v₀)), (3 : ℝ) - a ≠ 0 :=
        fun a ha ↦ by linarith [ha.2.trans (min_le_left 1 _)]
      have ⟨a, ha, hga⟩ := ivt_Icc_min (3 - 3 * v₀) u₀ g
        (le_min zero_le_one (by linarith [hv.2]))
        (by simp only [g, bilinearReparam_apply, bOf]; fun_prop (disch := exact hden))
        (by have : g 0 = 1 / 5 + 7 / 15 * v₀ := by simp only [g, bilinearReparam_apply, bOf]; ring
            linarith)
        (fun _ ↦ by
          have : g 1 = 5 / 7 + 3 / 7 * v₀ := by simp only [g, bilinearReparam_apply, bOf]; ring
          linarith)
        (fun _ ↦ by
          have hb1 : bOf (3 - 3 * v₀) = 1 := (div_eq_one_iff_eq (by linarith)).mpr (by ring)
          dsimp only [g]; rw [hb1, bilinearReparam_apply]; dsimp only; linarith)
      refine ⟨a, ⟨ha.1, ha.2.trans (min_le_left _ _)⟩, bOf a,
        div_mem_Icc (by linarith [hv.1]) (by linarith [ha.2.trans (min_le_right 1 _)])
          (by linarith [ha.2.trans (min_le_left 1 _)]), Prod.ext hga ?_⟩
      rw [show (bilinearReparam (1 / 5) 0 (5 / 7) 0 1 (2 / 3) (2 / 3) 1 a (bOf a)).2 =
          ((3 - a) * bOf a) / 3 by rw [bilinearReparam_apply]; ring]
      dsimp only [bOf]; rw [mul_div_cancel₀ _ (hden a ha)]; ring
  · rintro (⟨a, ha, b, hb, huv⟩ | ⟨a, ha, b, hb, huv⟩) <;>
      (rw [Prod.ext_iff] at huv; dsimp only at huv; rw [← huv.1, ← huv.2];
       refine mem_ex5Hex_reparam ha hb ?_ ?_ ?_ ?_ <;> (dsimp only [InEx5Hex]; norm_num))

/-- Example 5: `tpbLocus ex5Patch1 ∪ tpbLocus ex5Patch2 ⊆ tpbLocus ex5S1 ∩ tpbLocus ex5S2`. -/
theorem ex5Patches_locus_subset :
    tpbLocus ex5Patch1 ∪ tpbLocus ex5Patch2 ⊆ tpbLocus ex5S1 ∩ tpbLocus ex5S2 := by
  rintro x (hx | hx) <;> [rw [ex5Patch1_def] at hx; rw [ex5Patch2_def] at hx] <;>
    rw [tpbLocus_reparamTPBBilinear] at hx <;> rcases hx with ⟨a, ha, b, hb, rfl⟩ <;>
    exact evalTPB_mem_inter_of_shared ex5_reparamTPBBilinear_eq
      (by rw [ex5_sharedDomain_eq_patches]; simp only [Set.mem_union, Set.mem_ofPred_eq]
          first | exact Or.inl ⟨a, ha, b, hb, rfl⟩ | exact Or.inr ⟨a, ha, b, hb, rfl⟩)

/-- Example 5: `ex5S1` and `ex5S2` have a coincident part. -/
theorem ex5_haveCoincidentPart : HaveCoincidentPart ex5S1 ex5S2 :=
  (haveCoincidentPart_iff _ _).mpr ⟨ex5_haveCoincidence, _, ex5Patches_locus_subset
    (Or.inl (evalTPB_mem_tpbLocus ex5Patch1 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩))⟩
end Papers.arxiv_2310_18337

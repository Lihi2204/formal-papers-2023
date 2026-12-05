module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00010.Counterexamples

import Mathlib.Tactic.FinCases

/-!
# Counterexample to Unguarded Lemma 2 (Consistence)

Formalizes a concrete 2D counterexample disproving the unguarded statement of Lemma 2
(`Consistence`, `main.tex:228,474-478`) of Paluzo-Hidalgo, Gutiérrez-Naranjo, and Gonzalez-Diaz
(`arXiv:2306.00010v1`) when `Del(V)` is not a subcomplex of `Del(V ∪ P)` (`¬ (K_V ≤ K_VP)`), using
3 dataset vertices `V` inside a 3-vertex surrounding polytope `P` whose 7-triangle Delaunay
triangulation `K_VP` breaks the `V`-edge `{(-1, 2), (-1, -2)}`.

Proved under standard Lean axioms with `0 sorry`.

## Main declarations

- `Papers.arxiv_2306_00010.lemma2_non_subcomplex_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`), Section `\ref{sec:unknown}`,
  Lemma 2 (`Consistence`, lines 228, 474–478): `lemma2_non_subcomplex_counterexample`.

## Formalization notes

- Identifies the missing subcomplex hypothesis (`K_V ≤ K_VP`) handled in
  `BoundaryConsistency.lean`.
-/

public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators InnerProductSpace Pointwise

section PrivateGeometryHelpers

private lemma norm_sq_pt2 (a b : ℝ) : ‖pt2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma norm_sub_sq_pt2 (a b c d : ℝ) :
    ‖pt2 a b - pt2 c d‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  have hsub : pt2 a b - pt2 c d = pt2 (a - c) (b - d) := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_sq_pt2]

private lemma pt2_eq_iff (a b c d : ℝ) : pt2 a b = pt2 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨by simpa using congr_arg (fun z : Euc 2 ↦ z 0) h,
    by simpa using congr_arg (fun z : Euc 2 ↦ z 1) h⟩,
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma smnnExtFeatureVec_apply {n m : ℕ} (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (x : Euc n) (t : Fin m) :
    smnnExtFeatureVec K R ω x t = extBaryCoord K R x (ω t) := rfl

private lemma smnnWeightMatrix_apply {n m d : ℕ} (ω : Fin m → Euc n) (φ₀ : Euc n → Euc d)
    (j : Fin d) (t : Fin m) : smnnWeightMatrix ω φ₀ j t = φ₀ (ω t) j := rfl

private lemma dist_lt_iff_sq {n : ℕ} {x c : Euc n} {r : ℝ} (hr : 0 ≤ r) :
    r < dist x c ↔ r ^ 2 < ‖x - c‖ ^ 2 := by
  rw [dist_eq_norm]; constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]

private lemma dist_eq_iff_sq {n : ℕ} {x c : Euc n} {r : ℝ} (hr : 0 ≤ r) :
    dist x c = r ↔ ‖x - c‖ ^ 2 = r ^ 2 := by
  rw [dist_eq_norm]; constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]

private lemma mem_interior_convexHull_of_pos_tri2 {a b c x : Euc 2}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) ≠ 0)
    {wa wb wc : ℝ} (ha0 : 0 < wa) (hb0 : 0 < wb) (hc0 : 0 < wc)
    (hsum : wa + wb + wc = 1) (hx : wa • a + wb • b + wc • c = x) :
    x ∈ interior (convexHull ℝ (({a, b, c} : Finset (Euc 2)) : Set (Euc 2))) := by
  have hind : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_of_fintype]; intro w hw0 hws j
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 a,
      Finset.weightedVSubOfPoint_apply] at hws
    simp only [vsub_eq_sub, Fin.sum_univ_three] at hws hw0
    have h0 := congr_arg (fun q : Euc 2 ↦ q 0) hws
    have h1 := congr_arg (fun q : Euc 2 ↦ q 1) hws
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, sub_self,
      smul_zero, Matrix.cons_val_one, zero_add, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hw1 : w 1 = 0 := (mul_eq_zero.mp (by linear_combination (c 1 - a 1) * h0 -
      (c 0 - a 0) * h1 : ((b 0 - a 0) * (c 1 - a 1) -
        (c 0 - a 0) * (b 1 - a 1)) * w 1 = 0)).resolve_left hdet
    have hw2 : w 2 = 0 := (mul_eq_zero.mp (by linear_combination -(b 1 - a 1) * h0 +
      (b 0 - a 0) * h1 : ((b 0 - a 0) * (c 1 - a 1) -
        (c 0 - a 0) * (b 1 - a 1)) * w 2 = 0)).resolve_left hdet
    fin_cases j <;> dsimp <;> [linarith; exact hw1; exact hw2]
  let bas : AffineBasis (Fin 3) ℝ (Euc 2) :=
    ⟨![a, b, c], hind, (Affine.Simplex.mk ![a, b, c] hind).affineSpan_eq_top
      finrank_euclideanSpace_fin⟩
  let w : Fin 3 → ℝ := ![wa, wb, wc]
  have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three, hsum]
  have hcomb : Finset.univ.affineCombination ℝ (⇑bas) w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
    exact hx
  let U : Set (Euc 2) := ⋂ i : Fin 3, {z : Euc 2 | 0 < bas.coord i z}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional (bas.coord i))
  have hU_mem : x ∈ U := mem_iInter.mpr fun i ↦ by
    have hev := bas.coord_apply_combination_of_mem (Finset.mem_univ i) hw1
    rw [hcomb] at hev; simp only [Set.mem_ofPred_eq, hev]
    fin_cases i <;> simp [w, ha0, hb0, hc0]
  have hU_sub : U ⊆ convexHull ℝ (({a, b, c} : Finset (Euc 2)) : Set (Euc 2)) := fun z hz ↦ by
    have hz_hull := affineCombination_mem_convexHull (R := ℝ) (v := ⇑bas)
      (fun i _ ↦ (mem_iInter.mp hz i).le) (bas.sum_coord_apply_eq_one z)
    rw [bas.affineCombination_coord_eq_self z] at hz_hull
    have hrng : Set.range (⇑bas) = (({a, b, c} : Finset (Euc 2)) : Set (Euc 2)) := by
      ext q; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
      rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rwa [← hrng]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU_open.mem_nhds hU_mem) hU_sub)

private lemma radicalAxis_sum {n : ℕ} (c₁ c₂ : Euc n) (r₁sq r₂sq : ℝ)
    {s : Finset (Euc n)} {w : Euc n → ℝ} (hw1 : ∑ v ∈ s, w v = 1) :
    (‖(∑ v ∈ s, w v • v) - c₁‖ ^ 2 - r₁sq) - (‖(∑ v ∈ s, w v • v) - c₂‖ ^ 2 - r₂sq) =
      ∑ v ∈ s, w v * ((‖v - c₁‖ ^ 2 - r₁sq) - (‖v - c₂‖ ^ 2 - r₂sq)) := by
  let a : Euc n := (-2 : ℝ) • (c₁ - c₂)
  let b : ℝ := (‖c₁‖ ^ 2 - r₁sq) - (‖c₂‖ ^ 2 - r₂sq)
  have hL : ∀ y : Euc n, (‖y - c₁‖ ^ 2 - r₁sq) - (‖y - c₂‖ ^ 2 - r₂sq) = inner ℝ y a + b :=
    fun y ↦ by rw [norm_sub_sq_real, norm_sub_sq_real]; dsimp [a, b]
               rw [real_inner_smul_right, inner_sub_right]; ring
  rw [hL, sum_inner]
  simp_rw [real_inner_smul_left, hL, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
    one_mul]

private lemma isDelaunaySimplex_of_subset_maximal {n : ℕ} {V T s : Finset (Euc n)}
    {c : Euc n} {r2 : ℝ} (hT_sub : T ⊆ V) (hT_ind : AffineIndependent ℝ ((↑) : T → Euc n))
    (hr2 : 0 < r2) (h_on : ∀ v ∈ T, ‖v - c‖ ^ 2 = r2)
    (h_out : ∀ w ∈ V, w ∉ T → r2 < ‖w - c‖ ^ 2)
    (hs_ne : s.Nonempty) (hs_sub : s ⊆ T) : IsDelaunaySimplex V s := by
  classical
  refine ⟨hs_sub.trans hT_sub, hs_ne, hT_ind.mono (Finset.coe_subset.mpr hs_sub), ?_⟩
  by_cases hfull : s = T
  · subst hfull
    exact ⟨c, Real.sqrt r2, Real.sqrt_pos.mpr hr2,
      fun v hv ↦ by rw [dist_eq_iff_sq (Real.sqrt_nonneg _), Real.sq_sqrt hr2.le]; exact h_on v hv,
      fun w hw hwnot ↦ by
        rw [dist_lt_iff_sq (Real.sqrt_nonneg _), Real.sq_sqrt hr2.le]; exact h_out w hw hwnot⟩
  · obtain ⟨q₀, hq₀⟩ := hs_ne
    have hli : LinearIndependent ℝ (fun w : {w : T // w.1 ≠ q₀} ↦ w.1.1 -ᵥ q₀) := by
      let e : {w : T // w.1 ≠ q₀} → {x : T // x ≠ ⟨q₀, hs_sub hq₀⟩} :=
        fun w ↦ ⟨w.1, fun h ↦ w.2 (congr_arg Subtype.val h)⟩
      have he_inj : Function.Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
      have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : T → Euc n)
        ⟨q₀, hs_sub hq₀⟩).mp hT_ind
      exact h1.comp e he_inj
    let p : Submodule ℝ (Euc n) :=
      Submodule.span ℝ (Set.range fun w : {w : T // w.1 ≠ q₀} ↦ w.1.1 -ᵥ q₀)
    let b : Module.Basis {w : T // w.1 ≠ q₀} ℝ ↥p := Module.Basis.span hli
    let f : ↥p →ₗ[ℝ] ℝ := b.constr ℝ fun w ↦ if w.1.1 ∈ s then (0 : ℝ) else -1
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    let u : Euc n := ∑ i : Fin n, g (b0 i) • b0 i
    have hu_eval : ∀ z : Euc n, inner ℝ u z = g z := fun z ↦ by
      dsimp only [u]; rw [sum_inner]; simp_rw [real_inner_smul_left]
      conv_rhs => rw [← b0.sum_repr' z, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hu_T : ∀ w ∈ T, inner ℝ u (w - q₀) = if w ∈ s then (0 : ℝ) else -1 := fun w hwT ↦ by
      by_cases hwq : w = q₀
      · subst hwq; simp [hq₀]
      · have hmem : w - q₀ = ((b ⟨⟨w, hwT⟩, hwq⟩ : ↥p) : Euc n) := by
          rw [Module.Basis.span_apply]; rfl
        rw [hu_eval, hmem]
        change (g ∘ₗ p.subtype) (b ⟨⟨w, hwT⟩, hwq⟩) = _
        rw [hg]
        exact b.constr_basis ℝ _ _
    have hcont_r : Continuous (fun t : ℝ ↦ r2 - 2 * t * inner ℝ u (q₀ - c) + t ^ 2 * ‖u‖ ^ 2) :=
      by fun_prop
    have hev_r : ∀ᶠ t : ℝ in nhds 0,
        0 < r2 - 2 * t * inner ℝ u (q₀ - c) + t ^ 2 * ‖u‖ ^ 2 :=
      hcont_r.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa using hr2))
    have hev_out : ∀ᶠ t : ℝ in nhds 0,
        ∀ w ∈ V \ T, 0 < (‖w - c‖ ^ 2 - r2) - 2 * t * inner ℝ u (w - q₀) := by
      rw [Filter.eventually_all_finset]; intro w hw
      have hcont_w : Continuous (fun t : ℝ ↦ (‖w - c‖ ^ 2 - r2) - 2 * t * inner ℝ u (w - q₀)) :=
        by fun_prop
      exact hcont_w.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
        simpa using sub_pos.mpr (h_out w (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2)))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hev_r.and hev_out)
    let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
    obtain ⟨hr'2_pos, hw_out_t⟩ := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos)
    let c' : Euc n := c + t • u
    let r'2 : ℝ := r2 - 2 * t * inner ℝ u (q₀ - c) + t ^ 2 * ‖u‖ ^ 2
    let r' : ℝ := Real.sqrt r'2
    have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hr'2_pos
    have hdiff_id : ∀ z : Euc n,
        ‖z - c'‖ ^ 2 - r'2 = (‖z - c‖ ^ 2 - r2) - 2 * t * inner ℝ u (z - q₀) := fun z ↦ by
      have hz_sub : z - c' = (z - c) - t • u := by dsimp only [c']; abel
      have hzq : z - c = (z - q₀) + (q₀ - c) := by abel
      have hinn : inner ℝ (z - c) u = inner ℝ u (z - q₀) + inner ℝ u (q₀ - c) := by
        rw [real_inner_comm, hzq, inner_add_right]
      rw [hz_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
        real_inner_smul_right, hinn]
      dsimp only [r'2]; ring
    refine ⟨c', r', hr'_pos, fun v hv ↦ ?_, fun w hw hwnot ↦ ?_⟩
    · rw [dist_eq_iff_sq hr'_pos.le, Real.sq_sqrt hr'2_pos.le, ← sub_eq_zero, hdiff_id,
        h_on v (hs_sub hv), sub_self, hu_T v (hs_sub hv), ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
      ring
    · rw [dist_lt_iff_sq hr'_pos.le, Real.sq_sqrt hr'2_pos.le, ← sub_pos, hdiff_id]
      by_cases hwT : w ∈ T
      · rw [h_on w hwT, sub_self, hu_T w hwT, ite_eq_right_iff.mpr (fun h ↦ absurd h hwnot)]
        linarith
      · exact hw_out_t w (Finset.mem_sdiff.mpr ⟨hw, hwT⟩)

private noncomputable def delaunayComplexOfMaximals {n : ℕ}
    {V : Finset (Euc n)} {ι : Type*} (T : ι → Finset (Euc n))
    (c : ι → Euc n) (r2 : ι → ℝ)
    (hT_sub : ∀ i, T i ⊆ V) (hT_ind : ∀ i, AffineIndependent ℝ ((↑) : T i → Euc n))
    (h_on : ∀ i, ∀ v ∈ T i, ‖v - c i‖ ^ 2 = r2 i)
    (h_out : ∀ i, ∀ w ∈ V, w ∉ T i → r2 i < ‖w - c i‖ ^ 2) :
    SimplicialComplex ℝ (Euc n) :=
  SimplicialComplex.ofErase
    (faces := {s : Finset (Euc n) | ∃ i, s ⊆ T i})
    (indep := fun _ ⟨i, hs⟩ ↦ (hT_ind i).mono (Finset.coe_subset.mpr hs))
    (down_closed := show IsLowerSet {s : Finset (Euc n) | ∃ i, s ⊆ T i} from
      fun _ _ hts ⟨i, hs⟩ ↦ ⟨i, hts.trans hs⟩)
    (inter_subset_convexHull := by
      classical
      rintro s ⟨i, hs⟩ t ⟨j, ht⟩ x ⟨hxs, hxt⟩
      obtain ⟨ws, hws0, hws1, hwsx⟩ := Finset.mem_convexHull'.mp hxs
      obtain ⟨wt, hwt0, hwt1, hwtx⟩ := Finset.mem_convexHull'.mp hxt
      let L : Euc n → ℝ := fun y ↦ (‖y - c i‖ ^ 2 - r2 i) - (‖y - c j‖ ^ 2 - r2 j)
      have hLs : ∀ v ∈ s, L v ≤ 0 := fun v hv ↦ by
        have hvi : ‖v - c i‖ ^ 2 - r2 i = 0 := sub_eq_zero.mpr (h_on i v (hs hv))
        by_cases hvj : v ∈ T j
        · simp [L, hvi, sub_eq_zero.mpr (h_on j v hvj)]
        · have := h_out j v (hT_sub i (hs hv)) hvj; dsimp [L]; linarith
      have hLt : ∀ v ∈ t, 0 ≤ L v := fun v hv ↦ by
        have hvj : ‖v - c j‖ ^ 2 - r2 j = 0 := sub_eq_zero.mpr (h_on j v (ht hv))
        by_cases hvi : v ∈ T i
        · simp [L, hvj, sub_eq_zero.mpr (h_on i v hvi)]
        · have := h_out i v (hT_sub j (ht hv)) hvi; dsimp [L]; linarith
      have hLx0 : L x = 0 := le_antisymm
        (by rw [← hwsx]; dsimp [L]; rw [radicalAxis_sum (c i) (c j) (r2 i) (r2 j) hws1]
            exact Finset.sum_nonpos fun v hv ↦ mul_nonpos_of_nonneg_of_nonpos (hws0 v hv)
              (hLs v hv))
        (by rw [← hwtx]; dsimp [L]; rw [radicalAxis_sum (c i) (c j) (r2 i) (r2 j) hwt1]
            exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hwt0 v hv) (hLt v hv))
      have hws_zero : ∀ v ∈ s, v ∉ T j → ws v = 0 := fun v hv hvj ↦ by
        have hsum_neg : ∑ u ∈ s, -(ws u * L u) = 0 := by
          rw [Finset.sum_neg_distrib, ← radicalAxis_sum (c i) (c j) (r2 i) (r2 j) hws1, hwsx]
          exact neg_eq_zero.mpr hLx0
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (hws0 u hu) (hLs u hu))).mp hsum_neg v hv
        have hvi : ‖v - c i‖ ^ 2 - r2 i = 0 := sub_eq_zero.mpr (h_on i v (hs hv))
        have hLv : L v < 0 := by have := h_out j v (hT_sub i (hs hv)) hvj; dsimp [L]; linarith
        exact (mul_eq_zero.mp (neg_eq_zero.mp hterm)).resolve_right hLv.ne
      have hwt_zero : ∀ v ∈ t, v ∉ T i → wt v = 0 := fun v hv hvi ↦ by
        have hsum_pos : ∑ u ∈ t, wt u * L u = 0 := by
          rw [← radicalAxis_sum (c i) (c j) (r2 i) (r2 j) hwt1, hwtx]; exact hLx0
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
          mul_nonneg (hwt0 u hu) (hLt u hu)).mp hsum_pos v hv
        have hvj : ‖v - c j‖ ^ 2 - r2 j = 0 := sub_eq_zero.mpr (h_on j v (ht hv))
        have hLv : 0 < L v := by have := h_out i v (hT_sub j (ht hv)) hvi; dsimp [L]; linarith
        exact (mul_eq_zero.mp hterm).resolve_right hLv.ne'
      have hx_sj : x ∈ convexHull ℝ ((s ∩ T j : Finset (Euc n)) : Set (Euc n)) :=
        Finset.mem_convexHull'.mpr ⟨ws, fun v hv ↦ hws0 v (Finset.inter_subset_left hv),
          by rw [Finset.sum_subset Finset.inter_subset_left fun v hv hnot ↦
            hws_zero v hv fun hvj ↦ hnot (Finset.mem_inter.mpr ⟨hv, hvj⟩)]; exact hws1,
          by rw [Finset.sum_subset Finset.inter_subset_left fun v hv hnot ↦ by
            rw [hws_zero v hv fun hvj ↦ hnot (Finset.mem_inter.mpr ⟨hv, hvj⟩), zero_smul]]
             exact hwsx⟩
      have hx_ti : x ∈ convexHull ℝ ((t ∩ T i : Finset (Euc n)) : Set (Euc n)) :=
        Finset.mem_convexHull'.mpr ⟨wt, fun v hv ↦ hwt0 v (Finset.inter_subset_left hv),
          by rw [Finset.sum_subset Finset.inter_subset_left fun v hv hnot ↦
            hwt_zero v hv fun hvi ↦ hnot (Finset.mem_inter.mpr ⟨hv, hvi⟩)]; exact hwt1,
          by rw [Finset.sum_subset Finset.inter_subset_left fun v hv hnot ↦ by
            rw [hwt_zero v hv fun hvi ↦ hnot (Finset.mem_inter.mpr ⟨hv, hvi⟩), zero_smul]]
             exact hwtx⟩
      have hind_u : AffineIndependent ℝ
          ((↑) : ((s ∩ T j ∪ t ∩ T i : Finset (Euc n)) : Set (Euc n)) → Euc n) :=
        (hT_ind i).mono (Finset.coe_subset.mpr (Finset.union_subset
          ((Finset.inter_subset_left).trans hs) Finset.inter_subset_right))
      have hx_sub : x ∈ convexHull ℝ (((s ∩ T j) ∩ (t ∩ T i) : Finset (Euc n)) : Set (Euc n)) := by
        rw [Finset.coe_inter, hind_u.convexHull_inter
          (Finset.coe_subset.mpr Finset.subset_union_left)
          (Finset.coe_subset.mpr Finset.subset_union_right)]
        exact ⟨hx_sj, hx_ti⟩
      rw [← Finset.coe_inter]
      exact convexHull_mono (Finset.coe_subset.mpr (Finset.inter_subset_inter
        Finset.inter_subset_left Finset.inter_subset_left)) hx_sub)

private lemma mem_delaunayComplexOfMaximals_faces {n : ℕ}
    {V : Finset (Euc n)} {ι : Type*} {T : ι → Finset (Euc n)} {c : ι → Euc n} {r2 : ι → ℝ}
    {hT_sub : ∀ i, T i ⊆ V} {hT_ind : ∀ i, AffineIndependent ℝ ((↑) : T i → Euc n)}
    {h_on : ∀ i, ∀ v ∈ T i, ‖v - c i‖ ^ 2 = r2 i}
    {h_out : ∀ i, ∀ w ∈ V, w ∉ T i → r2 i < ‖w - c i‖ ^ 2} {s : Finset (Euc n)} :
    s ∈ (delaunayComplexOfMaximals T c r2 hT_sub hT_ind h_on h_out).faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ T i := by
  dsimp only [delaunayComplexOfMaximals]; rw [SimplicialComplex.ofErase_faces]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty]
  tauto

private lemma isDelaunaySimplex_iff_mem_delaunayComplexOfMaximals {n : ℕ}
    {V : Finset (Euc n)} {ι : Type*} {T : ι → Finset (Euc n)} {c : ι → Euc n} {r2 : ι → ℝ}
    (hT_sub : ∀ i, T i ⊆ V) (hT_ind : ∀ i, AffineIndependent ℝ ((↑) : T i → Euc n))
    (hr2_pos : ∀ i, 0 < r2 i) (h_on : ∀ i, ∀ v ∈ T i, ‖v - c i‖ ^ 2 = r2 i)
    (h_out : ∀ i, ∀ w ∈ V, w ∉ T i → r2 i < ‖w - c i‖ ^ 2)
    (h_cover : ∀ y ∈ convexHull ℝ (V : Set (Euc n)), ∃ i, y ∈ convexHull ℝ (T i : Set (Euc n)))
    (s : Finset (Euc n)) :
    s ∈ (delaunayComplexOfMaximals T c r2 hT_sub hT_ind h_on h_out).faces ↔
      IsDelaunaySimplex V s := by
  constructor
  · intro hs; rw [mem_delaunayComplexOfMaximals_faces] at hs
    obtain ⟨hs_ne, i, hs_sub⟩ := hs
    exact isDelaunaySimplex_of_subset_maximal (hT_sub i) (hT_ind i) (hr2_pos i) (h_on i) (h_out i)
      hs_ne hs_sub
  · rintro ⟨hsV, hsne, -, cs, rs, hrs_pos, hsurf, hout⟩
    let q := s.centroid ℝ id
    obtain ⟨i, hqi⟩ := h_cover q (convexHull_mono (Finset.coe_subset.mpr hsV)
      (s.centroid_mem_convexHull hsne))
    obtain ⟨wt, hwt0, hwt1, hwtx⟩ := Finset.mem_convexHull'.mp hqi
    let L : Euc n → ℝ := fun y ↦ (‖y - c i‖ ^ 2 - r2 i) - (‖y - cs‖ ^ 2 - rs ^ 2)
    have hLs : ∀ v ∈ s, 0 ≤ L v := fun v hv ↦ by
      have hvs : ‖v - cs‖ ^ 2 - rs ^ 2 = 0 :=
        sub_eq_zero.mpr ((dist_eq_iff_sq hrs_pos.le).mp (hsurf v hv))
      by_cases hvi : v ∈ T i
      · simp [L, hvs, sub_eq_zero.mpr (h_on i v hvi)]
      · have := h_out i v (hsV hv) hvi; dsimp [L]; linarith
    have hLt : ∀ w ∈ T i, L w ≤ 0 := fun w hw ↦ by
      have hwi : ‖w - c i‖ ^ 2 - r2 i = 0 := sub_eq_zero.mpr (h_on i w hw)
      by_cases hws : w ∈ s
      · simp [L, hwi, sub_eq_zero.mpr ((dist_eq_iff_sq hrs_pos.le).mp (hsurf w hws))]
      · have := (dist_lt_iff_sq hrs_pos.le).mp (hout w (hT_sub i hw) hws); dsimp [L]; linarith
    have hcard_pos : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hsne.card_pos)
    have hsc_sum : ∑ _v ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hsne.card_pos.ne')]
    have hsc_eq : ∑ v ∈ s, (s.card : ℝ)⁻¹ • v = q := by
      change ∑ v ∈ s, (s.card : ℝ)⁻¹ • v =
        centerOfMass s; rw [centerOfMass_def hsne, Finset.smul_sum]
    have hLq0 : L q = 0 := le_antisymm
      (by rw [← hwtx]; dsimp [L]; rw [radicalAxis_sum (c i) cs (r2 i) (rs ^ 2) hwt1]
          exact Finset.sum_nonpos fun w hw ↦ mul_nonpos_of_nonneg_of_nonpos (hwt0 w hw) (hLt w hw))
      (by rw [← hsc_eq]; dsimp [L]; rw [radicalAxis_sum (c i) cs (r2 i) (rs ^ 2) hsc_sum]
          exact Finset.sum_nonneg fun v hv ↦ mul_nonneg hcard_pos.le (hLs v hv))
    refine mem_delaunayComplexOfMaximals_faces.mpr ⟨hsne, i, fun v hv ↦ ?_⟩
    by_contra hv_not
    have hsum0 : ∑ u ∈ s, (s.card : ℝ)⁻¹ * L u = 0 := by
      rw [← radicalAxis_sum (c i) cs (r2 i) (rs ^ 2) hsc_sum, hsc_eq]; exact hLq0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
      mul_nonneg hcard_pos.le (hLs u hu)).mp hsum0 v hv
    have hLv_eq0 : L v = 0 := (mul_eq_zero.mp hterm).resolve_left hcard_pos.ne'
    have hvs : ‖v - cs‖ ^ 2 - rs ^ 2 = 0 :=
      sub_eq_zero.mpr ((dist_eq_iff_sq hrs_pos.le).mp (hsurf v hv))
    have := h_out i v (hsV hv) hv_not; dsimp [L] at hLv_eq0; linarith

end PrivateGeometryHelpers

section Lemma2NonSubcomplex

private noncomputable def l2V : Finset (Euc 2) := {pt2 (-1) 2, pt2 (-1) (-2), pt2 2 0}

private noncomputable def l2P : Finset (Euc 2) := {pt2 (-2) 0, pt2 3 12, pt2 3 (-12)}

private noncomputable def l2Tri (i : Fin 7) : Finset (Euc 2) :=
  match i.1 with
  | 0 => {pt2 (-1) 2, pt2 2 0, pt2 (-2) 0}
  | 1 => {pt2 (-1) (-2), pt2 2 0, pt2 (-2) 0}
  | 2 => {pt2 (-1) 2, pt2 2 0, pt2 3 12}
  | 3 => {pt2 (-1) (-2), pt2 2 0, pt2 3 (-12)}
  | 4 => {pt2 (-1) 2, pt2 (-2) 0, pt2 3 12}
  | 5 => {pt2 (-1) (-2), pt2 (-2) 0, pt2 3 (-12)}
  | _ => {pt2 2 0, pt2 3 12, pt2 3 (-12)}

private noncomputable def l2Ctr (i : Fin 7) : Euc 2 :=
  match i.1 with
  | 0 => pt2 0 (1 / 4)
  | 1 => pt2 0 (-1 / 4)
  | 2 => pt2 (143 / 38) (112 / 19)
  | 3 => pt2 (143 / 38) (-112 / 19)
  | 4 => pt2 (-143 / 2) 36
  | 5 => pt2 (-143 / 2) (-36)
  | _ => pt2 (149 / 2) 0

private noncomputable def l2R2 (i : Fin 7) : ℝ :=
  match i.1 with
  | 0 => 65 / 16
  | 1 => 65 / 16
  | 2 => 54665 / 1444
  | 3 => 54665 / 1444
  | 4 => 24505 / 4
  | 5 => 24505 / 4
  | _ => 21025 / 4

private lemma l2Tri_sub (i : Fin 7) : l2Tri i ⊆ l2V ∪ l2P := by
  fin_cases i <;> intro v hv <;>
    simp only [l2Tri, l2V, l2P, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hv ⊢ <;>
    tauto

private lemma l2Tri_ind (i : Fin 7) : AffineIndependent ℝ ((↑) : l2Tri i → Euc 2) := by
  fin_cases i <;> exact affineIndependent_tri2 (by
    simp only [pt2_apply_zero, pt2_apply_one]; norm_num)

private lemma l2Tri_card (i : Fin 7) : (l2Tri i).card = 3 := by
  have h13 : pt2 (-1 : ℝ) 2 ≠ pt2 2 0 := pt2_ne0 (by norm_num)
  have h14 : pt2 (-1 : ℝ) 2 ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
  have h15 : pt2 (-1 : ℝ) 2 ≠ pt2 3 12 := pt2_ne0 (by norm_num)
  have h23 : pt2 (-1 : ℝ) (-2) ≠ pt2 2 0 := pt2_ne0 (by norm_num)
  have h24 : pt2 (-1 : ℝ) (-2) ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
  have h26 : pt2 (-1 : ℝ) (-2) ≠ pt2 3 (-12) := pt2_ne0 (by norm_num)
  have h34 : pt2 (2 : ℝ) 0 ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
  have h35 : pt2 (2 : ℝ) 0 ≠ pt2 3 12 := pt2_ne0 (by norm_num)
  have h36 : pt2 (2 : ℝ) 0 ≠ pt2 3 (-12) := pt2_ne0 (by norm_num)
  have h45 : pt2 (-2 : ℝ) 0 ≠ pt2 3 12 := pt2_ne0 (by norm_num)
  have h46 : pt2 (-2 : ℝ) 0 ≠ pt2 3 (-12) := pt2_ne0 (by norm_num)
  have h56 : pt2 (3 : ℝ) 12 ≠ pt2 3 (-12) := pt2_ne1 (by norm_num)
  fin_cases i <;> simp [l2Tri, h13, h14, h34, h23, h24, h15, h35, h26, h36, h45, h46, h56]

private lemma l2R2_pos (i : Fin 7) : 0 < l2R2 i := by fin_cases i <;> norm_num [l2R2]

private lemma l2Tri_on (i : Fin 7) (v : Euc 2) (hv : v ∈ l2Tri i) :
    ‖v - l2Ctr i‖ ^ 2 = l2R2 i := by
  fin_cases i <;>
    (simp only [l2Tri, Finset.mem_insert, Finset.mem_singleton] at hv
     rcases hv with rfl | rfl | rfl <;>
       simp only [l2Ctr, l2R2] <;> rw [norm_sub_sq_pt2] <;> norm_num)

private lemma l2Tri_out (i : Fin 7) (w : Euc 2) (hw : w ∈ l2V ∪ l2P) (hwnot : w ∉ l2Tri i) :
    l2R2 i < ‖w - l2Ctr i‖ ^ 2 := by
  simp only [l2V, l2P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
  fin_cases i <;>
    (dsimp only at hwnot ⊢
     simp only [l2Tri, l2Ctr, l2R2] at hwnot ⊢
     rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
       first
       | (exfalso; apply hwnot; simp; done)
       | (rw [norm_sub_sq_pt2]; norm_num))

private lemma l2V_mem_interior_P (v : Euc 2) (hv : v ∈ l2V) :
    v ∈ interior (convexHull ℝ (l2P : Set (Euc 2))) := by
  have hdetP : (pt2 3 12 0 - pt2 (-2) 0 0) * (pt2 3 (-12) 1 - pt2 (-2) 0 1) -
      (pt2 3 (-12) 0 - pt2 (-2) 0 0) * (pt2 3 12 1 - pt2 (-2) 0 1) ≠ 0 := by
    simp only [pt2_apply_zero, pt2_apply_one]; norm_num
  simp only [l2V, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · refine mem_interior_convexHull_of_pos_tri2 hdetP (wa := 4 / 5) (wb := 11 / 60) (wc := 1 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext j; fin_cases j <;> simp <;> norm_num
  · refine mem_interior_convexHull_of_pos_tri2 hdetP (wa := 4 / 5) (wb := 1 / 60) (wc := 11 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext j; fin_cases j <;> simp <;> norm_num
  · refine mem_interior_convexHull_of_pos_tri2 hdetP (wa := 1 / 5) (wb := 2 / 5) (wc := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext j; fin_cases j <;> simp; norm_num

private lemma l2VP_hull_cover (z : Euc 2)
    (hz : z ∈ convexHull ℝ ((l2V ∪ l2P : Finset (Euc 2)) : Set (Euc 2))) :
    ∃ i : Fin 7, z ∈ convexHull ℝ (l2Tri i : Set (Euc 2)) := by
  have hsubP : ((l2V ∪ l2P : Finset (Euc 2)) : Set (Euc 2)) ⊆
      convexHull ℝ (l2P : Set (Euc 2)) := fun v hv ↦ by
    rw [Finset.mem_coe, Finset.mem_union] at hv
    rcases hv with hvV | hvP
    · exact interior_subset (l2V_mem_interior_P v hvV)
    · exact subset_convexHull ℝ _ hvP
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp
    (convexHull_min hsubP (convex_convexHull ℝ _) hz)
  have h45 : pt2 (-2 : ℝ) 0 ≠ pt2 3 12 := pt2_ne0 (by norm_num)
  have h46 : pt2 (-2 : ℝ) 0 ≠ pt2 3 (-12) := pt2_ne0 (by norm_num)
  have h56 : pt2 (3 : ℝ) 12 ≠ pt2 3 (-12) := pt2_ne1 (by norm_num)
  have hw1' : w (pt2 (-2) 0) + w (pt2 3 12) + w (pt2 3 (-12)) = 1 := by
    rw [l2P, Finset.sum_insert (by simp [h45, h46]), Finset.sum_insert (by simp [h56]),
      Finset.sum_singleton] at hw1
    linarith
  have ha0 := hw0 (pt2 (-2) 0) (by simp [l2P]); have hb0 := hw0 (pt2 3 12) (by simp [l2P])
  have hc0 := hw0 (pt2 3 (-12)) (by simp [l2P])
  set p := ∑ v ∈ l2P, w v • v
  have hp_sum : p = w (pt2 (-2) 0) • pt2 (-2) 0 + w (pt2 3 12) • pt2 3 12 +
      w (pt2 3 (-12)) • pt2 3 (-12) := by
    dsimp only [p]
    rw [l2P, Finset.sum_insert (by simp [h45, h46]), Finset.sum_insert (by simp [h56]),
      Finset.sum_singleton, add_assoc]
  have hp0 : p 0 = -2 * w (pt2 (-2) 0) + 3 * w (pt2 3 12) + 3 * w (pt2 3 (-12)) := by
    rw [hp_sum]; simp; ring
  have hp1 : p 1 = 12 * w (pt2 3 12) - 12 * w (pt2 3 (-12)) := by
    rw [hp_sum]; simp; ring
  have hle3 : p 0 ≤ 3 := by linarith
  have hup : 5 * p 1 ≤ 12 * (p 0 + 2) := by linarith
  have hlo : -5 * p 1 ≤ 12 * (p 0 + 2) := by linarith
  have h13 : pt2 (-1 : ℝ) 2 ≠ pt2 2 0 := pt2_ne0 (by norm_num)
  have h14 : pt2 (-1 : ℝ) 2 ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
  have h15 : pt2 (-1 : ℝ) 2 ≠ pt2 3 12 := pt2_ne0 (by norm_num)
  have h23 : pt2 (-1 : ℝ) (-2) ≠ pt2 2 0 := pt2_ne0 (by norm_num)
  have h24 : pt2 (-1 : ℝ) (-2) ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
  have h26 : pt2 (-1 : ℝ) (-2) ≠ pt2 3 (-12) := pt2_ne0 (by norm_num)
  have h34 : pt2 (2 : ℝ) 0 ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
  have h35 : pt2 (2 : ℝ) 0 ≠ pt2 3 12 := pt2_ne0 (by norm_num)
  have h36 : pt2 (2 : ℝ) 0 ≠ pt2 3 (-12) := pt2_ne0 (by norm_num)
  by_cases h7 : p 1 ≤ 12 * (p 0 - 2) ∧ -p 1 ≤ 12 * (p 0 - 2)
  · refine ⟨6, (tri_combo_props h35 h36 h56 (wa := 3 - p 0)
      (wb := (12 * (p 0 - 2) + p 1) / 24) (wc := (12 * (p 0 - 2) - p 1) / 24)
      (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
    ext j; fin_cases j <;> simp <;> ring
  · by_cases hy : 0 ≤ p 1
    · have hy7 : 12 * (p 0 - 2) ≤ p 1 := by
        by_contra hlt; push Not at hlt; exact h7 ⟨hlt.le, by linarith⟩
      by_cases h1 : p 1 ≤ 2 * (p 0 + 2) ∧ 2 * p 0 + 3 * p 1 - 4 ≤ 0
      · refine ⟨0, (tri_combo_props h13 h14 h34 (wa := p 1 / 2)
          (wb := (2 * p 0 + 4 - p 1) / 8) (wc := (4 - 2 * p 0 - 3 * p 1) / 8)
          (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
        ext j; fin_cases j <;> simp; ring
      · by_cases h5 : 2 * (p 0 + 2) ≤ p 1 ∧ 5 * p 0 - 2 * p 1 + 9 ≤ 0
        · refine ⟨4, (tri_combo_props h14 h15 h45 (wa := (12 * (p 0 + 2) - 5 * p 1) / 2)
            (wb := -5 * p 0 + 2 * p 1 - 9) (wc := (p 1 - 2 * (p 0 + 2)) / 2)
            (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
          ext j; fin_cases j <;> simp <;> ring
        · have h3a : 0 ≤ 5 * p 0 - 2 * p 1 + 9 := by
            by_contra hlt; push Not at hlt
            have hlt1 : p 1 < 2 * (p 0 + 2) := by
              by_contra hge; push Not at hge; exact h5 ⟨hge, hlt.le⟩
            exact h1 ⟨hlt1.le, by linarith⟩
          have h3b : 0 ≤ 2 * p 0 + 3 * p 1 - 4 := by
            by_contra hlt; push Not at hlt
            have hlt5 : 2 * (p 0 + 2) < p 1 := by
              by_contra hle; push Not at hle; exact h1 ⟨hle, hlt.le⟩
            exact h5 ⟨hlt5.le, by linarith⟩
          refine ⟨2, (tri_combo_props h13 h15 h35 (wa := (p 1 - 12 * p 0 + 24) / 38)
            (wb := (5 * p 0 - 2 * p 1 + 9) / 19) (wc := (2 * p 0 + 3 * p 1 - 4) / 38)
            (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
          ext j; fin_cases j <;> simp <;> ring
    · have hy7 : 12 * (p 0 - 2) ≤ -p 1 := by
        by_contra hlt; push Not at hlt; exact h7 ⟨by linarith, hlt.le⟩
      by_cases h2 : -p 1 ≤ 2 * (p 0 + 2) ∧ 2 * p 0 - 3 * p 1 - 4 ≤ 0
      · refine ⟨1, (tri_combo_props h23 h24 h34 (wa := (-p 1) / 2)
          (wb := (2 * p 0 + 4 + p 1) / 8) (wc := (4 - 2 * p 0 + 3 * p 1) / 8)
          (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
        ext j; fin_cases j <;> simp; ring
      · by_cases h6 : 2 * (p 0 + 2) ≤ -p 1 ∧ 5 * p 0 + 2 * p 1 + 9 ≤ 0
        · refine ⟨5, (tri_combo_props h24 h26 h46 (wa := (12 * (p 0 + 2) + 5 * p 1) / 2)
            (wb := -5 * p 0 - 2 * p 1 - 9) (wc := (-p 1 - 2 * (p 0 + 2)) / 2)
            (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
          ext j; fin_cases j <;> simp <;> ring
        · have h4a : 0 ≤ 5 * p 0 + 2 * p 1 + 9 := by
            by_contra hlt; push Not at hlt
            have hlt2 : -p 1 < 2 * (p 0 + 2) := by
              by_contra hge; push Not at hge; exact h6 ⟨hge, hlt.le⟩
            exact h2 ⟨hlt2.le, by linarith⟩
          have h4b : 0 ≤ 2 * p 0 - 3 * p 1 - 4 := by
            by_contra hlt; push Not at hlt
            have hlt6 : 2 * (p 0 + 2) < -p 1 := by
              by_contra hle; push Not at hle; exact h2 ⟨hle, hlt.le⟩
            exact h6 ⟨hlt6.le, by linarith⟩
          refine ⟨3, (tri_combo_props h23 h26 h36 (wa := (-p 1 - 12 * p 0 + 24) / 38)
            (wb := (5 * p 0 + 2 * p 1 + 9) / 19) (wc := (2 * p 0 - 3 * p 1 - 4) / 38)
            (by linarith) (by linarith) (by linarith) (by ring) ?_).1⟩
          ext j; fin_cases j <;> simp <;> ring

private noncomputable def l2KVP : SimplicialComplex ℝ (Euc 2) :=
  delaunayComplexOfMaximals l2Tri l2Ctr l2R2 l2Tri_sub l2Tri_ind l2Tri_on l2Tri_out

/-- **Counterexample to unguarded Lemma 2 (`Consistence`, `main.tex:228,474-478`)**:
with `V = {(-1, 2), (-1, -2), (2, 0)}` and surrounding polytope `P = {(-2, 0), (3, 12), (3, -12)}`,
the Delaunay complex `K_V` on `V` is not a subcomplex of the 7-triangle Delaunay complex `K_VP` on
`V ∪ P` (`¬ (K_V ≤ K_VP)`), and at `x = (-1/2, 0) ∈ interior |K_V|` we have
`argmaxSet (smnnPhiU K_V ...) = {0} ≠ ∅ = {j | j.succ ∈ argmaxSet (φ_VP x)}`. -/
theorem lemma2_non_subcomplex_counterexample :
    let V : Finset (Euc 2) := {pt2 (-1) 2, pt2 (-1) (-2), pt2 2 0}
    let ω : Fin 3 → Euc 2 := ![pt2 (-1) 2, pt2 (-1) (-2), pt2 2 0]
    let P : Finset (Euc 2) := {pt2 (-2) 0, pt2 3 12, pt2 3 (-12)}
    let label : Euc 2 → Fin 2 := fun z ↦ if z 0 = 2 then 1 else 0
    let K_V := simplexComplex V
      (affineIndependent_tri2 (by simp only [pt2_apply_zero, pt2_apply_one]; norm_num))
    let x : Euc 2 := pt2 (-1 / 2) 0
    centerOfMass V = 0 ∧
    (∀ v ∈ V, ‖v‖ < 4) ∧
    K_V.faces.Finite ∧
    Convex ℝ K_V.space ∧
    K_V.space ∈ nhds (0 : Euc 2) ∧
    K_V.space ⊆ Metric.ball (0 : Euc 2) 4 ∧
    IsPureComplex K_V 2 ∧
    (∀ s, s ∈ K_V.faces ↔ IsDelaunaySimplex V s) ∧
    Disjoint V P ∧
    (∀ v ∈ V, v ∈ interior (convexHull ℝ (P : Set (Euc 2)))) ∧
    (∃ K_VP : SimplicialComplex ℝ (Euc 2),
      IsPureComplex K_VP 2 ∧
      (∀ s, s ∈ K_VP.faces ↔ IsDelaunaySimplex (V ∪ P) s) ∧
      K_V.space ⊆ K_VP.space ∧
      K_VP.vertices ⊆ (V ∪ P : Set (Euc 2)) ∧
      ¬ (K_V ≤ K_VP) ∧
      x ∈ interior K_V.space ∧
      label (pt2 (-1) 2) ≠ label (pt2 2 0) ∧
      argmaxSet (smnnPhiU K_V 4 ω
        (smnnWeightMatrix ω (fun u ↦ oneHotVec (label u))) x) ≠
      {j : Fin 2 | j.succ ∈ argmaxSet (fun h : Fin 3 ↦
        simplicialMap K_VP (V ∪ P) (classificationVertexMap V label) x h)}) := by
  intro V ω P label K_V x
  have h12 : pt2 (-1 : ℝ) 2 ≠ pt2 (-1) (-2) := pt2_ne1 (by norm_num)
  have h13 : pt2 (-1 : ℝ) 2 ≠ pt2 2 0 := pt2_ne0 (by norm_num)
  have h23 : pt2 (-1 : ℝ) (-2) ≠ pt2 2 0 := pt2_ne0 (by norm_num)
  have hV_ne : V.Nonempty := ⟨pt2 2 0, by simp [V]⟩
  have hV_com : centerOfMass V = 0 := by
    have hcard : V.card = 3 := by simp [V, h12, h13, h23]
    have hsum : ∑ v ∈ V, v = 0 := by
      rw [show V = {pt2 (-1) 2, pt2 (-1) (-2), pt2 2 0} from rfl,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      ext i; fin_cases i <;> simp; norm_num
    rw [centerOfMass_def hV_ne, hcard, hsum, smul_zero]
  have hV_norm : ∀ v ∈ V, ‖v‖ < 4 := fun v hv ↦ by
    have hsq : ‖v‖ ^ 2 < (4 : ℝ) ^ 2 := by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> rw [norm_sq_pt2] <;> norm_num
    nlinarith [norm_nonneg v]
  have hKV_fin : K_V.faces.Finite := (Finset.finite_toSet V.powerset).subset fun _ hs ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (mem_simplexComplex_faces.mp hs).2)
  have hKV_space : K_V.space = convexHull ℝ (V : Set (Euc 2)) :=
    simplexComplex_space_eq hV_ne _
  have hdetV : (pt2 (-1) (-2) 0 - pt2 (-1) 2 0) * (pt2 2 0 1 - pt2 (-1) 2 1) -
      (pt2 2 0 0 - pt2 (-1) 2 0) * (pt2 (-1) (-2) 1 - pt2 (-1) 2 1) ≠ 0 := by
    simp only [pt2_apply_zero, pt2_apply_one]; norm_num
  have h0_nhds : K_V.space ∈ nhds (0 : Euc 2) := by
    rw [hKV_space, ← mem_interior_iff_mem_nhds]
    refine mem_interior_convexHull_of_pos_tri2 hdetV (wa := 1 / 3) (wb := 1 / 3) (wc := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext j; fin_cases j <;> simp; norm_num
  have hKV_ball : K_V.space ⊆ Metric.ball (0 : Euc 2) 4 := hKV_space ▸ convexHull_min
    (fun v hv ↦ by rw [Metric.mem_ball, dist_zero_right]; exact hV_norm v hv) (convex_ball 0 4)
  have hKV_pure : IsPureComplex K_V 2 := PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦
    ⟨V, mem_simplexComplex_faces.mpr ⟨hV_ne, Finset.Subset.rfl⟩,
      (mem_simplexComplex_faces.mp hs).2, by simp [V, h12, h13, h23]⟩
  have hKV_del : ∀ s, s ∈ K_V.faces ↔ IsDelaunaySimplex V s := fun s ↦
    ⟨fun hs ↦ isDelaunaySimplex_of_subset_maximal Finset.Subset.rfl
      (affineIndependent_tri2 (by simp only [pt2_apply_zero, pt2_apply_one]; norm_num))
      (c := pt2 (-1 / 6) 0) (r2 := 169 / 36)
      (by norm_num) (fun v hv ↦ by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> rw [norm_sub_sq_pt2] <;> norm_num)
      (fun w hw hwnot ↦ absurd hw hwnot)
      (K_V.nonempty_of_mem_faces hs) (mem_simplexComplex_faces.mp hs).2,
     by rintro ⟨hsV, hsne, -⟩; exact mem_simplexComplex_faces.mpr ⟨hsne, hsV⟩⟩
  have hdisj : Disjoint V P := Finset.disjoint_left.mpr fun v hvV hvP ↦ by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hvV
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hvP
    rcases hvV with rfl | rfl | rfl <;> rcases hvP with h | h | h
    all_goals exact (pt2_ne0 (by norm_num)) h
  refine ⟨hV_com, hV_norm, hKV_fin, hKV_space ▸ convex_convexHull ℝ _, h0_nhds, hKV_ball,
    hKV_pure, hKV_del, hdisj, l2V_mem_interior_P, l2KVP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦ by
      change s ∈ l2KVP.faces at hs
      rw [l2KVP, mem_delaunayComplexOfMaximals_faces] at hs
      obtain ⟨_, i, hsub⟩ := hs
      refine ⟨l2Tri i, ?_, hsub, l2Tri_card i⟩
      change l2Tri i ∈ l2KVP.faces
      rw [l2KVP, mem_delaunayComplexOfMaximals_faces]
      exact ⟨Finset.card_pos.mp (by rw [l2Tri_card i]; decide), i, Finset.Subset.rfl⟩
  · exact isDelaunaySimplex_iff_mem_delaunayComplexOfMaximals
      l2Tri_sub l2Tri_ind l2R2_pos l2Tri_on l2Tri_out l2VP_hull_cover
  · intro z hz; rw [hKV_space] at hz
    obtain ⟨i, hzi⟩ := l2VP_hull_cover z
      (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hz)
    exact l2KVP.convexHull_subset_space (by
      rw [l2KVP, mem_delaunayComplexOfMaximals_faces]
      exact ⟨Finset.card_pos.mp (by rw [l2Tri_card i]; decide), i, Finset.Subset.rfl⟩) hzi
  · intro v hv
    rw [SimplicialComplex.mem_vertices, l2KVP, mem_delaunayComplexOfMaximals_faces] at hv
    obtain ⟨_, i, hsub⟩ := hv
    rw [← Finset.coe_union]
    exact Finset.mem_coe.mpr (l2Tri_sub i (hsub (Finset.mem_singleton_self v)))
  · intro hle
    have hV_in_VP : V ∈ l2KVP.faces := hle (mem_simplexComplex_faces.mpr ⟨hV_ne, Finset.Subset.rfl⟩)
    rw [l2KVP, mem_delaunayComplexOfMaximals_faces] at hV_in_VP
    obtain ⟨_, i, hsub⟩ := hV_in_VP
    have hm12 : pt2 (-1 : ℝ) 2 ∈ l2Tri i ∧ pt2 (-1 : ℝ) (-2) ∈ l2Tri i :=
      ⟨hsub (by simp [V]), hsub (by simp [V])⟩
    fin_cases i <;>
      dsimp only at hm12 <;>
      simp only [l2Tri, Finset.mem_insert, Finset.mem_singleton, pt2_eq_iff] at hm12 <;>
      norm_num at hm12
  · rw [hKV_space]
    refine mem_interior_convexHull_of_pos_tri2 hdetV (wa := 5 / 12) (wb := 5 / 12) (wc := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    ext j; fin_cases j <;> simp [x]; norm_num
  · intro h; simp only [label, pt2_apply_zero] at h; norm_num at h
  · have hx_combo_V : (5 / 12 : ℝ) • pt2 (-1) 2 + (5 / 12 : ℝ) • pt2 (-1) (-2) +
        (1 / 6 : ℝ) • pt2 2 0 = x := by ext j; fin_cases j <;> simp [x]; norm_num
    have hV_face : V ∈ K_V.faces := mem_simplexComplex_faces.mpr ⟨hV_ne, Finset.Subset.rfl⟩
    have hx_mem_V : x ∈ K_V.space := hKV_space ▸ (tri_combo_props h12 h13 h23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_combo_V).1
    have hbary_V := baryCoordComplex_tri h12 h13 h23 hV_face
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_combo_V
    have hext_V : smnnExtFeatureVec K_V 4 ω x = ![5 / 12, 5 / 12, 1 / 6] := by
      ext t; fin_cases t <;> simp [smnnExtFeatureVec_apply, ω,
        extBaryCoord_eq_of_mem_space K_V 4 hx_mem_V, hbary_V.1, hbary_V.2.1, hbary_V.2.2.1]
    have hlogits_V : ((smnnWeightMatrix ω (fun u ↦ oneHotVec (label u))).mulVec
        (smnnExtFeatureVec K_V 4 ω x)) = ![5 / 6, 1 / 6] := by
      rw [hext_V]; ext j; fin_cases j <;>
        simp [smnnWeightMatrix_apply, ω, label, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    have h0_in_lhs : (0 : Fin 2) ∈ argmaxSet (smnnPhiU K_V 4 ω
        (smnnWeightMatrix ω (fun u ↦ oneHotVec (label u))) x) := by
      rw [smnnPhiU_def, argmaxSet_softmax, hlogits_V, argmaxSet_iff]
      intro h; fin_cases h <;> norm_num
    have hT0_eq : l2Tri 0 = {pt2 (-1) 2, pt2 2 0, pt2 (-2) 0} := rfl
    have hT0_face : l2Tri 0 ∈ l2KVP.faces := by
      rw [l2KVP, mem_delaunayComplexOfMaximals_faces]
      exact ⟨⟨pt2 2 0, by simp [l2Tri]⟩, 0, Finset.Subset.rfl⟩
    have hx_combo_VP : (0 : ℝ) • pt2 (-1) 2 + (3 / 8 : ℝ) • pt2 2 0 +
        (5 / 8 : ℝ) • pt2 (-2) 0 = x := by ext j; fin_cases j <;> simp [x]; norm_num
    have h14 : pt2 (-1 : ℝ) 2 ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
    have h34 : pt2 (2 : ℝ) 0 ≠ pt2 (-2) 0 := pt2_ne0 (by norm_num)
    have hbary_VP := baryCoordComplex_tri h13 h14 h34 (hT0_eq ▸ hT0_face)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx_combo_VP
    have hm2_not_V : pt2 (-2 : ℝ) 0 ∉ V := fun h ↦ by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h' | h' | h' <;> exact (pt2_ne0 (by norm_num)) h'
    have hsub0 : l2Tri 0 ⊆ V ∪ P := l2Tri_sub 0
    have hsum_VP : simplicialMap l2KVP (V ∪ P) (classificationVertexMap V label) x =
        (3 / 8 : ℝ) • oneHotVec 2 + (5 / 8 : ℝ) • oneHotVec 0 := by
      rw [simplicialMap_def, ← Finset.sum_subset hsub0
        (fun v _ hv ↦ by rw [hbary_VP.2.2.2 v (hT0_eq ▸ hv), zero_smul])]
      rw [hT0_eq, Finset.sum_insert (by simp [h13, h14]), Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton, hbary_VP.1, hbary_VP.2.1, hbary_VP.2.2.1, zero_smul, zero_add,
        classificationVertexMap_of_mem label (by simp [V] : pt2 2 0 ∈ V),
        classificationVertexMap_of_notMem label hm2_not_V]
      have hlab2 : label (pt2 2 0) = 1 := by simp [label]
      rw [hlab2]; rfl
    have hmap_VP : ∀ h : Fin 3,
        simplicialMap l2KVP (V ∪ P) (classificationVertexMap V label) x h =
          ![5 / 8, 0, 3 / 8] h := fun h ↦ by
      rw [hsum_VP]; fin_cases h <;> simp
    intro heq
    have h0_in_rhs : (0 : Fin 2) ∈ {j : Fin 2 | j.succ ∈ argmaxSet (fun h : Fin 3 ↦
        simplicialMap l2KVP (V ∪ P) (classificationVertexMap V label) x h)} := heq ▸ h0_in_lhs
    dsimp only at h0_in_rhs
    have hle := h0_in_rhs 0; dsimp only at hle; rw [hmap_VP, hmap_VP] at hle; norm_num at hle

end Lemma2NonSubcomplex

end Papers.arxiv_2306_00010

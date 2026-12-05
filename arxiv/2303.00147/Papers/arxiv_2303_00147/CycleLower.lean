module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.CycleUpper
public import Papers.arxiv_2303_00147.CycleLowerInner
public import Papers.arxiv_2303_00147.CycleLowerFew

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.CycleEdges
import Papers.arxiv_2303_00147.HullArcSeparation
import Papers.arxiv_2303_00147.HullBoundaryCycle
import Papers.arxiv_2303_00147.HullEdgeReplace
import Papers.arxiv_2303_00147.PathLower
import Papers.arxiv_2303_00147.PathRadial
import Papers.arxiv_2303_00147.PolygonGeometry

/-!
# Cycle Lower Bound and Equivalence (Section 4.5)

Formalizes Section 4.5 of David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in
Output-Polynomial Time"* (`arXiv:2303.00147`, lines 552–580), combining the three cases
(`lem:poly-few`, `lem:1side` + `lem:2hull`, and `lem:inner-ham`) without any general position
assumption:

* `exists_log_numPolygonalizations_ge_min` (**Lemma `lem:cycle-lower`**): for every finite planar
  point set `S` with `m = min (offline S) (inhull S)`,
  `c_lo * (m * (Real.log (|S| / m) + 1)) ≤ Real.log #poly(S)`.
* `exists_log_numSurroundingPolygons_le_log_poly`: logarithmic equivalence
  `Real.log #surround(S) ≤ C_eq * Real.log #poly(S)` for all `S`.
* `exists_numSurroundingPolygons_le_pow` (**Theorem `thm:cycle-equivalence`**): there exists an
  integer exponent `C ≥ 1` such that `#surround(S) ≤ (#poly(S)) ^ C` for EVERY finite planar point
  set `S`.

## Main results

* `exists_log_numPolygonalizations_ge_min`
* `exists_log_numSurroundingPolygons_le_log_poly`
* `exists_numSurroundingPolygons_le_pow`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Elementary Entropy and Binomial Logarithm Inequalities -/

private theorem mul_log_div_add_one_le' {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1) ≤ (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
  calc (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1)
      ≤ (m : ℝ) * ((n : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    _ = (n : ℝ) := mul_div_cancel₀ _ hm_pos.ne'

private theorem mul_log_div_add_one_mono {x y n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hyn : y ≤ n) :
    (x : ℝ) * (Real.log ((n : ℝ) / (x : ℝ)) + 1) ≤
      (y : ℝ) * (Real.log ((n : ℝ) / (y : ℝ)) + 1) := by
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast hx
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 1 ≤ y)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsplit : Real.log ((n : ℝ) / (x : ℝ)) =
      Real.log ((n : ℝ) / (y : ℝ)) + Real.log ((y : ℝ) / (x : ℝ)) := by
    rw [← Real.log_mul (div_pos hn_pos hy_pos).ne' (div_pos hy_pos hx_pos).ne']
    congr 1; field_simp [hy_pos.ne', hx_pos.ne']
  have hlog_yx : Real.log ((y : ℝ) / (x : ℝ)) ≤ (y : ℝ) / (x : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  have hx_yx : (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ)) ≤ (y : ℝ) - (x : ℝ) := by
    calc (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ))
        ≤ (x : ℝ) * ((y : ℝ) / (x : ℝ) - 1) := mul_le_mul_of_nonneg_left hlog_yx hx_pos.le
      _ = (y : ℝ) - (x : ℝ) := by field_simp [hx_pos.ne']
  have hlog_ny_nn : 0 ≤ Real.log ((n : ℝ) / (y : ℝ)) :=
    Real.log_nonneg ((one_le_div hy_pos).mpr (by exact_mod_cast hyn))
  have hxy_r : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  rw [hsplit]
  nlinarith

private theorem mul_log_div_add_one_le_two_mul {m k n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hmk : m ≤ 2 * k) :
    (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1) ≤
      2 * ((k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog_nk_nn : 0 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
    Real.log_nonneg ((one_le_div hk_pos).mpr (by exact_mod_cast hkn))
  by_cases hle : m ≤ k
  · have hmono := mul_log_div_add_one_mono hm hle hkn
    have hnn : 0 ≤ (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1) :=
      mul_nonneg hk_pos.le (by linarith)
    linarith
  · push Not at hle
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog_le : Real.log ((n : ℝ) / (m : ℝ)) ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
      Real.log_le_log (div_pos (by exact_mod_cast (by omega : 1 ≤ n)) hm_pos)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk_pos (by exact_mod_cast hle.le))
    have hmk_r : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hmk
    have hlog1_nn : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) + 1 := by
      have := Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmn : (m : ℝ) ≤ (n : ℝ)))
      linarith
    nlinarith

private theorem log_choose_ge_const_mul {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnq : n ≤ 60 * q) :
    (Real.log 2 / 120) * ((k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1)) ≤
      Real.log (Nat.choose (q + k - 1) k : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  have h1_le_2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by simpa using inv_anti₀ (by norm_num) hneg
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog; linarith
  let M := q + k - 1
  by_cases hcase : k ≤ q - 1
  · have h2k : 2 * k ≤ M := by dsimp only [M]; omega
    have hth := (log_choose_theta h2k).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by dsimp only [M]; omega : 1 ≤ M)
    have hlogM_ge : Real.log 2 ≤ Real.log ((M : ℝ) / (k : ℝ)) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hk_pos).mpr (by exact_mod_cast h2k))
    have hn_le_120M : n ≤ 120 * M := by dsimp only [M]; omega
    have hratio : (n : ℝ) / (k : ℝ) ≤ 120 * ((M : ℝ) / (k : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn_le_120M) hk_pos.le
    have hlog120 : Real.log 120 ≤ 7 * Real.log 2 := by
      have h1 : (120 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by norm_num) h1
      rwa [Real.log_pow] at h2
    have hlog_nk : Real.log ((n : ℝ) / (k : ℝ)) ≤ Real.log 120 + Real.log ((M : ℝ) / (k : ℝ)) := by
      calc Real.log ((n : ℝ) / (k : ℝ))
          ≤ Real.log (120 * ((M : ℝ) / (k : ℝ))) :=
            Real.log_le_log (div_pos (by exact_mod_cast (by omega : 1 ≤ n)) hk_pos) hratio
        _ = Real.log 120 + Real.log ((M : ℝ) / (k : ℝ)) :=
            Real.log_mul (by norm_num) (div_pos hM_pos hk_pos).ne'
    have hinner : Real.log ((n : ℝ) / (k : ℝ)) + 1 ≤ 10 * Real.log ((M : ℝ) / (k : ℝ)) := by
      linarith
    have hstep : (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1) ≤
        10 * ((k : ℝ) * Real.log ((M : ℝ) / (k : ℝ))) := by
      nlinarith
    have hlog_nn : 0 ≤ Real.log (Nat.choose M k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega : k ≤ M))
    change (Real.log 2 / 120) * ((k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1)) ≤
      Real.log (Nat.choose M k : ℝ)
    nlinarith
  · push Not at hcase
    have hsymm : Nat.choose M k = Nat.choose M (q - 1) := by
      have hkM : k ≤ M := by dsimp only [M]; omega
      have hsub : M - k = q - 1 := by dsimp only [M]; omega
      rw [← Nat.choose_symm hkM, hsub]
    have h2q : 2 * (q - 1) ≤ M := by dsimp only [M]; omega
    have hth := (log_choose_theta h2q).1
    have hq1_pos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ q - 1)
    have hlogM_ge : Real.log 2 ≤ Real.log ((M : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hq1_pos).mpr (by exact_mod_cast h2q))
    have hlb : ((q - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Nat.choose M k : ℝ) := by
      rw [hsymm]
      calc ((q - 1 : ℕ) : ℝ) * Real.log 2
          ≤ ((q - 1 : ℕ) : ℝ) * Real.log ((M : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogM_ge hq1_pos.le
        _ ≤ Real.log (Nat.choose M (q - 1) : ℝ) := hth
    have hmul_le : (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1) ≤ (n : ℝ) :=
      mul_log_div_add_one_le' hk hkn
    have hn_le_120q1 : (n : ℝ) ≤ 120 * ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 120 * (q - 1))
    change (Real.log 2 / 120) * ((k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) + 1)) ≤
      Real.log (Nat.choose M k : ℝ)
    nlinarith

/-! ### 2. Case 2 Gluing: Large Interior Collinear Chord (`lem:1side` + `lem:2hull`) -/

private theorem not_isRotated_reverse_of_nodup_three_le' {α : Type*} {L : List α}
    (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hrot : L.IsRotated L.reverse) : False := by
  obtain ⟨k, hk⟩ := hrot
  have h0 : L[(0 + k) % L.length]'(Nat.mod_lt _ (by omega)) = L[L.length - 1]'(by omega) := by
    have := congrArg (fun l ↦ l[0]?) hk
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.some.injEq,
      List.getElem_rotate, List.getElem_reverse] at this
    simpa using this
  have h1 : L[(1 + k) % L.length]'(Nat.mod_lt _ (by omega)) = L[L.length - 2]'(by omega) := by
    have := congrArg (fun l ↦ l[1]?) hk
    rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.some.injEq,
      List.getElem_rotate, List.getElem_reverse] at this
    simpa [show L.length - 1 - 1 = L.length - 2 by omega] using this
  have hi0 := (List.Nodup.getElem_inj_iff hnd).mp h0
  have hi1 := (List.Nodup.getElem_inj_iff hnd).mp h1
  have hstep : (1 + k) % L.length = ((0 + k) % L.length + 1) % L.length := by
    rw [Nat.zero_add, add_comm 1 k, Nat.mod_add_mod]
  rw [hi1, hi0, show L.length - 1 + 1 = L.length by omega, Nat.mod_self] at hstep
  omega

private theorem filter_isRotated_of_isRotated' {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁.IsRotated l₂) : (l₁.filter p).IsRotated (l₂.filter p) := by
  obtain ⟨k, rfl⟩ := h
  have hgen : ∀ (n : ℕ) (L : List α), (L.filter p).IsRotated ((L.rotate n).filter p) := by
    intro n L
    by_cases hL : L = []
    · subst hL; simp
    · rw [← List.rotate_mod]
      have hle : n % L.length ≤ L.length := (Nat.mod_lt n (List.length_pos_of_ne_nil hL)).le
      have hsp := List.take_append_drop (n % L.length) L
      have hrot : L.rotate (n % L.length) = L.drop (n % L.length) ++ L.take (n % L.length) :=
        List.rotate_eq_drop_append_take hle
      rw [hrot, List.filter_append]
      conv_lhs => rw [← hsp, List.filter_append]
      exact ⟨(L.take (n % L.length) |>.filter p).length, List.rotate_append_length_eq _ _⟩
  exact hgen k l₁

private theorem case2_collinear_chord_lower {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hℓ9 : 9 ≤ (S.filter (fun x ↦ orient2D a b x = 0)).card)
    (hhull_lt : (hullBoundaryPoints S).card < (S.filter (fun x ↦ orient2D a b x = 0)).card) :
    let ℓ := (S.filter (fun x ↦ orient2D a b x = 0)).card
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ S.card ∧ offline S ≤ 2 * k ∧
      Nat.choose (k + (ℓ - 2) / 2) k ≤ numPolygonalizations S := by
  classical
  intro ℓ
  let L_pts := S.filter (fun x ↦ orient2D a b x = 0)
  let S_pos0 := S.filter (fun x ↦ 0 < orient2D a b x)
  let S_neg0 := S.filter (fun x ↦ orient2D a b x < 0)
  have hboth_ne : S_pos0.Nonempty ∧ S_neg0.Nonempty := by
    constructor
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hall_le : ∀ x ∈ S, orient2D a b x ≤ 0 := fun x hx ↦ by
        by_contra hgt; push Not at hgt
        exact Finset.notMem_empty x (hne ▸ Finset.mem_filter.mpr ⟨hx, hgt⟩)
      have hsub : L_pts ⊆ hullBoundaryPoints S := fun x hx ↦ by
        obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
        refine mem_hullBoundaryPoints_iff.mpr
          ⟨hxS, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxS)), fun hint ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
        obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := x) hab.symm hr
        have hz_ch : z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          interior_subset (hball hz_ball)
        have hz_le : orient2D a b z ≤ 0 :=
          convexHull_min (fun y hy ↦ hall_le y (Finset.mem_coe.mp hy))
            (convex_orient2D_nonpos a b) hz_ch
        have hsw1 : orient2D b a z = -orient2D a b z := orient2D_swap_ab a b z
        have hsw2 : orient2D b a x = -orient2D a b x := orient2D_swap_ab a b x
        linarith
      have := Finset.card_le_card hsub; dsimp only [L_pts] at this; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hall_ge : ∀ x ∈ S, 0 ≤ orient2D a b x := fun x hx ↦ by
        by_contra hlt; push Not at hlt
        exact Finset.notMem_empty x (hne ▸ Finset.mem_filter.mpr ⟨hx, hlt⟩)
      have hsub : L_pts ⊆ hullBoundaryPoints S := fun x hx ↦ by
        obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
        refine mem_hullBoundaryPoints_iff.mpr
          ⟨hxS, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxS)), fun hint ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
        obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := x) hab hr
        have hz_ch : z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          interior_subset (hball hz_ball)
        have hz_ge : 0 ≤ orient2D a b z :=
          convexHull_min (fun y hy ↦ hall_ge y (Finset.mem_coe.mp hy))
            (convex_orient2D_nonneg a b) hz_ch
        linarith
      have := Finset.card_le_card hsub; dsimp only [L_pts] at this; omega
  have hex_dir : ∃ (a' b' : EuclideanSpace ℝ (Fin 2))
      (S_pos S_neg : Finset (EuclideanSpace ℝ (Fin 2))),
      a' ≠ b' ∧ (∀ x ∈ L_pts, orient2D a' b' x = 0) ∧
      (∀ x ∈ S_pos, 0 < orient2D a' b' x) ∧ (∀ x ∈ S_neg, orient2D a' b' x < 0) ∧
      L_pts ∪ S_pos ∪ S_neg = S ∧ S_neg.Nonempty ∧ S_neg.card ≤ S_pos.card ∧
      Disjoint (L_pts ∪ S_pos) S_neg := by
    have hunion0 : L_pts ∪ S_pos0 ∪ S_neg0 = S := by
      ext x; simp only [L_pts, S_pos0, S_neg0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx; rcases lt_trichotomy (orient2D a b x) 0 with h | h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr ⟨hx, h⟩)
    by_cases hge : S_neg0.card ≤ S_pos0.card
    · refine ⟨a, b, S_pos0, S_neg0, hab, fun x hx ↦ (Finset.mem_filter.mp hx).2,
        fun x hx ↦ (Finset.mem_filter.mp hx).2, fun x hx ↦ (Finset.mem_filter.mp hx).2,
        hunion0, hboth_ne.2, hge, Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
      rcases Finset.mem_union.mp h1 with hL | hP
      · linarith [(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp h2).2]
      · linarith [(Finset.mem_filter.mp hP).2, (Finset.mem_filter.mp h2).2]
    · refine ⟨b, a, S_neg0, S_pos0, hab.symm,
        fun x hx ↦ by rw [orient2D_swap_ab, (Finset.mem_filter.mp hx).2, neg_zero],
        fun x hx ↦ by rw [orient2D_swap_ab]; linarith [(Finset.mem_filter.mp hx).2],
        fun x hx ↦ by rw [orient2D_swap_ab]; linarith [(Finset.mem_filter.mp hx).2],
        by rw [Finset.union_right_comm]; exact hunion0, hboth_ne.1, by omega,
        Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
      rcases Finset.mem_union.mp h1 with hL | hN
      · linarith [(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp h2).2]
      · linarith [(Finset.mem_filter.mp hN).2, (Finset.mem_filter.mp h2).2]
  obtain ⟨a', b', S_pos, S_neg, hab', hL_zero, hPos, hNeg, hUn_S, hNeg_ne, hNeg_le,
      hDisj_top_neg⟩ := hex_dir
  have hSpos_sub : S_pos ⊆ S := fun x hx ↦
    hUn_S ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hSneg_sub : S_neg ⊆ S := fun x hx ↦ hUn_S ▸ Finset.mem_union_right _ hx
  have hL_sub : L_pts ⊆ S := Finset.filter_subset _ _
  have hDisj_L_pos : Disjoint L_pts S_pos := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    linarith [hL_zero x h1, hPos x h2]
  have hDisj_pos_neg : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    linarith [hPos x h1, hNeg x h2]
  have hcol_L :
      Collinear ℝ ((S \ (S_pos ∪ S_neg) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    have heq : S \ (S_pos ∪ S_neg) = L_pts := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS, hnot⟩
        rcases Finset.mem_union.mp (hUn_S.symm ▸ hxS) with h1 | hN
        · rcases Finset.mem_union.mp h1 with hL | hP
          · exact hL
          · exact False.elim (hnot (Or.inl hP))
        · exact False.elim (hnot (Or.inr hN))
      · intro hxL
        refine ⟨hL_sub hxL, ?_⟩
        rintro (hP | hN)
        · linarith [hL_zero x hxL, hPos x hP]
        · linarith [hL_zero x hxL, hNeg x hN]
    rw [heq, collinear_iff_forall_orient2D_eq_zero]
    intro x hx y hy z hz
    have hxo := hL_zero x (Finset.mem_coe.mp hx)
    have hyo := hL_zero y (Finset.mem_coe.mp hy)
    have hzo := hL_zero z (Finset.mem_coe.mp hz)
    rw [orient2D_eq] at hxo hyo hzo ⊢
    by_cases h0 : b' 0 - a' 0 ≠ 0
    · have hmul : (b' 0 - a' 0) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
        linear_combination (z 0 - y 0) * hxo + (x 0 - z 0) * hyo + (y 0 - x 0) * hzo
      exact (mul_eq_zero.mp hmul).resolve_left h0
    · push Not at h0
      have h1 : b' 1 - a' 1 ≠ 0 := fun h1 ↦ hab' (eq_of_coord_eq (by linarith) (by linarith))
      have hmul : (b' 1 - a' 1) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
        linear_combination (z 1 - y 1) * hxo + (x 1 - z 1) * hyo + (y 1 - x 1) * hzo
      exact (mul_eq_zero.mp hmul).resolve_left h1
  have hoff_le : offline S ≤ 2 * S_pos.card := by
    have h1 := offline_le_card_of_collinear (Finset.union_subset hSpos_sub hSneg_sub) hcol_L
    rw [Finset.card_union_of_disjoint hDisj_pos_neg] at h1; omega
  have hSpos_ge1 : 1 ≤ S_pos.card := by have := Finset.card_pos.mpr hNeg_ne; omega
  have hSpos_le : S_pos.card ≤ S.card := Finset.card_le_card hSpos_sub
  -- Sort `L_pts` along `a' → b'`.
  obtain ⟨ord, hord_nd, hord_mem, hord_sort⟩ := exists_strictly_sorted_line_order hab' hL_zero
  have hord_tf : ord.toFinset = L_pts := by ext x; rw [List.mem_toFinset, hord_mem]
  have hord_len : ord.length = ℓ := by rw [← List.toFinset_card_of_nodup hord_nd, hord_tf]
  obtain ⟨L_top, hLtop_card, hLtop_spec⟩ := choose_le_card_hamPaths_endpoints_of_oneSide hab'
    (by omega : 4 ≤ ord.length) (fun x hx ↦ hL_zero x ((hord_mem x).mp hx)) hord_sort hPos
  let p₀ := ord[0]'(by omega)
  let p₁ := ord[ord.length - 1]'(by omega)
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hord_nd).mp h; omega
  have hp₀_L : p₀ ∈ L_pts := (hord_mem p₀).mp (List.getElem_mem _)
  have hp₁_L : p₁ ∈ L_pts := (hord_mem p₁).mp (List.getElem_mem _)
  -- Build one fixed Hamiltonian path `P_bot` of `S_bot = insert p₁ (insert p₀ S_neg)` from `p₁` to
  -- `p₀` via `lem:2hull`.
  let S_bot := insert p₁ (insert p₀ S_neg)
  have hSbot_ge : ∀ x ∈ S_bot, 0 ≤ orient2D b' a' x := fun x hx ↦ by
    rw [orient2D_swap_ab]
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · rw [hL_zero p₁ hp₁_L]; linarith
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rw [hL_zero p₀ hp₀_L]; linarith
      · linarith [hNeg x hx2]
  have hSbot_0 : ∀ x ∈ S_bot, orient2D b' a' x = 0 → x = p₁ ∨ x = p₀ := fun x hx h0 ↦ by
    rw [orient2D_swap_ab] at h0
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact Or.inr rfl
      · linarith [hNeg x hx2]
  have hlp_ba : lineProj b' a' p₁ < lineProj b' a' p₀ := by
    have hlt := hord_sort 0 (ord.length - 1) (by omega) (by omega) (by omega)
    have hrel : ∀ z, lineProj b' a' z =
        ((b' 0 - a' 0) ^ 2 + (b' 1 - a' 1) ^ 2) - lineProj a' b' z :=
      fun z ↦ by rw [lineProj_eq, lineProj_eq]; ring
    rw [hrel, hrel]; linarith
  have hp₁_hv : p₁ ∈ hullVertices S_bot := mem_hullVertices_of_orient2D_min_lineProj_extreme
    hab'.symm (Finset.mem_insert_self p₁ _)
    (by rw [orient2D_swap_ab, hL_zero p₁ hp₁_L, neg_zero]) hSbot_ge
    (Or.inl fun x hx h0 ↦ by rcases hSbot_0 x hx h0 with rfl | rfl <;> linarith)
  have hp₀_hv : p₀ ∈ hullVertices S_bot := mem_hullVertices_of_orient2D_min_lineProj_extreme
    hab'.symm (Finset.mem_insert_of_mem (Finset.mem_insert_self p₀ _))
    (by rw [orient2D_swap_ab, hL_zero p₀ hp₀_L, neg_zero]) hSbot_ge
    (Or.inr fun x hx h0 ↦ by rcases hSbot_0 x hx h0 with rfl | rfl <;> linarith)
  obtain ⟨P_bot, hPbot_max, hPbot_hd, hPbot_lt⟩ :=
    exists_hamiltonianPath_endpoints_of_mem_hullVertices hp₁_hv hp₀_hv hp01.symm
  have hPbot_ham := hPbot_max.isHamiltonianPathSeq ⟨p₁, Finset.mem_insert_self p₁ _⟩
  rcases isHamiltonianPathSeq_iff.mp hPbot_ham with ⟨hPbot_ne, hPbot_nc, hPbot_len⟩
  rcases isNoncrossingPathSeq_iff.mp hPbot_nc with ⟨hPbot_nd, hPbot_mem, hPbot_open, hPbot_seg⟩
  have hp₀_notNeg : p₀ ∉ S_neg := fun h ↦ by linarith [hL_zero p₀ hp₀_L, hNeg p₀ h]
  have hp₁_notNeg : p₁ ∉ S_neg := fun h ↦ by linarith [hL_zero p₁ hp₁_L, hNeg p₁ h]
  have hSbot_card : S_bot.card = S_neg.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hp01.symm, hp₁_notNeg]),
      Finset.card_insert_of_notMem hp₀_notNeg]
  have hPbot_len3 : 3 ≤ P_bot.length := by
    have := Finset.card_pos.mpr hNeg_ne; dsimp only [S_bot] at hSbot_card; omega
  let mid_bot := P_bot.tail.dropLast
  have hPbot_decomp : P_bot = p₁ :: mid_bot ++ [p₀] := by
    cases hP : P_bot with
    | nil => exact False.elim (hPbot_ne hP)
    | cons x tl =>
        simp only [hP, List.head?_cons, Option.some.injEq] at hPbot_hd
        subst hPbot_hd
        have htl_ne : tl ≠ [] := by
          cases tl with
          | nil => simp [hP] at hPbot_len3
          | cons _ _ => simp
        have htl_lt : tl.getLast htl_ne = p₀ := by
          rw [hP] at hPbot_lt
          have hgl : tl.getLast? = some p₀ := by
            cases tl with | nil => exact absurd rfl htl_ne | cons b bs => simpa using hPbot_lt
          rwa [List.getLast?_eq_some_getLast htl_ne, Option.some.injEq] at hgl
        have hsp := List.dropLast_append_getLast htl_ne
        rw [htl_lt] at hsp
        simp only [mid_bot, hP, List.tail_cons, List.cons_append, hsp]
  have hmid_nd : mid_bot.Nodup := by
    have h := hPbot_nd; rw [hPbot_decomp, List.cons_append, List.nodup_cons, List.nodup_append] at h
    exact h.2.1
  have hmid_len : mid_bot.length = S_neg.card := by
    have h := congrArg List.length hPbot_decomp
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    dsimp only [S_bot] at hSbot_card; omega
  have hmid_sub_neg : mid_bot.toFinset ⊆ S_neg := fun x hx ↦ by
    have hxm := List.mem_toFinset.mp hx
    have hxB := hPbot_mem x (by rw [hPbot_decomp]; simp [hxm])
    have h := hPbot_nd; rw [hPbot_decomp, List.cons_append, List.nodup_cons, List.nodup_append] at h
    have hx1 : x ≠ p₁ := fun he ↦ h.1 (List.mem_append_left _ (he ▸ hxm))
    have hx0 : x ≠ p₀ := fun he ↦ h.2.2.2 x hxm p₀ (by simp) he
    rcases Finset.mem_insert.mp hxB with rfl | hx'
    · exact False.elim (hx1 rfl)
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact False.elim (hx0 rfl)
      · exact hx''
  have hmid_tf : mid_bot.toFinset = S_neg := Finset.eq_of_subset_of_card_le hmid_sub_neg
    (by rw [List.toFinset_card_of_nodup hmid_nd, hmid_len])
  have hmid_neg : ∀ x ∈ mid_bot, orient2D a' b' x < 0 := fun x hx ↦
    hNeg x (hmid_tf ▸ List.mem_toFinset.mpr hx)
  -- Every open edge of `P_bot` lies strictly in `{z | orient2D a' b' z < 0}`!
  have hPbot_open_neg : ∀ (j : ℕ) (hj : j + 1 < P_bot.length),
      ∀ z ∈ openSegment ℝ (P_bot[j]'(by omega)) (P_bot[j + 1]'hj), orient2D a' b' z < 0 := by
    intro j hj z ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
    rw [← hcomb, orient2D_combo a' b' _ _ hsum]
    have hle1 : orient2D a' b' (P_bot[j]'(by omega)) ≤ 0 := by
      have := hSbot_ge _ (hPbot_mem _ (List.getElem_mem (by omega : j < P_bot.length)))
      rw [orient2D_swap_ab] at this; linarith
    have hle2 : orient2D a' b' (P_bot[j + 1]'hj) ≤ 0 := by
      have := hSbot_ge _ (hPbot_mem _ (List.getElem_mem hj))
      rw [orient2D_swap_ab] at this; linarith
    by_cases hj0 : j = 0
    · have h1m : P_bot[j + 1]'hj ∈ mid_bot := by
        have hpos : 0 < mid_bot.length := by have := Finset.card_pos.mpr hNeg_ne; omega
        have heq : P_bot[j + 1]'hj = mid_bot[0]'hpos := by
          subst hj0; simp only [hPbot_decomp, List.cons_append, List.getElem_cons_succ,
            List.getElem_append_left hpos]
        rw [heq]; exact List.getElem_mem _
      have hlt2 := hmid_neg _ h1m; nlinarith
    · have hjm : P_bot[j]'(by omega) ∈ mid_bot := by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hlt' : j' < mid_bot.length := by dsimp only [S_bot] at hSbot_card; omega
        have heq : P_bot[j' + 1]'(by omega) = mid_bot[j']'hlt' := by
          simp only [hPbot_decomp, List.cons_append, List.getElem_cons_succ,
            List.getElem_append_left hlt']
        rw [heq]; exact List.getElem_mem _
      have hlt1 := hmid_neg _ hjm; nlinarith
  -- Every `l ∈ L_top` glues with `mid_bot` into a valid polygonalization `l ++ mid_bot` of `S`!
  have hQ_poly : ∀ l ∈ L_top, IsPolygonalizationSeq S (l ++ mid_bot) := by
    intro l hl
    obtain ⟨hl_ham, hl_hd, hl_lt, _⟩ := hLtop_spec l hl
    rcases isHamiltonianPathSeq_iff.mp hl_ham with ⟨hl_ne, hl_nc, hl_len⟩
    rcases isNoncrossingPathSeq_iff.mp hl_nc with ⟨hl_nd, hl_mem, hl_open, hl_seg⟩
    have hl_ge : ∀ x ∈ l, 0 ≤ orient2D a' b' x := fun x hx ↦ by
      rcases Finset.mem_union.mp (hl_mem x hx) with hxO | hxP
      · exact (hL_zero x (hord_tf ▸ hxO)).ge
      · exact (hPos x hxP).le
    have hl_len2 : 2 ≤ l.length := by
      have : ord.toFinset.card ≤ (ord.toFinset ∪ S_pos).card :=
        Finset.card_le_card Finset.subset_union_left
      rw [List.toFinset_card_of_nodup hord_nd] at this; omega
    have hl_0 : l[0]'(by omega) = p₀ := by
      rw [List.head?_eq_some_head hl_ne, List.head_eq_getElem, Option.some.injEq] at hl_hd
      exact hl_hd
    have hl_last : l[l.length - 1]'(by omega) = p₁ := by
      rw [List.getLast?_eq_some_getLast hl_ne, List.getLast_eq_getElem, Option.some.injEq] at hl_lt
      exact hl_lt
    let Q := l ++ mid_bot
    have hQ_nd : Q.Nodup := by
      rw [List.nodup_append]
      refine ⟨hl_nd, hmid_nd, fun x hx1 y hx2 hxy ↦ ?_⟩
      subst hxy; linarith [hl_ge x hx1, hmid_neg x hx2]
    have hQ_mem : ∀ x ∈ Q, x ∈ S := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · rcases Finset.mem_union.mp (hl_mem x h1) with hxO | hxP
        · exact hL_sub (hord_tf ▸ hxO)
        · exact hSpos_sub hxP
      · exact hSneg_sub (hmid_tf ▸ List.mem_toFinset.mpr h2)
    have hQ_len : Q.length = S.card := by
      rw [List.length_append, hl_len, hmid_len, hord_tf,
        ← Finset.card_union_of_disjoint hDisj_top_neg, hUn_S]
    have hQl : Q.length = l.length + mid_bot.length := List.length_append
    have hPb : P_bot.length = mid_bot.length + 2 := by
      have := congrArg List.length hPbot_decomp; simp at this; omega
    have hQ_len3 : 3 ≤ Q.length := by have := Finset.card_pos.mpr hNeg_ne; omega
    -- Classify every cyclic edge of `Q` as either an edge of `l` or an edge of `P_bot`!
    have hQ_edge : ∀ k : Fin Q.length,
        (∃ (i : ℕ) (hi : i + 1 < l.length),
          polyOfList Q k = l[i]'(by omega) ∧
          polyOfList Q (finRotate Q.length k) = l[i + 1]'hi) ∨
        (∃ (j : ℕ) (hj : j + 1 < P_bot.length),
          polyOfList Q k = P_bot[j]'(by omega) ∧
          polyOfList Q (finRotate Q.length k) = P_bot[j + 1]'hj) := by
      intro k
      have hr : (finRotate Q.length k).1 = (k.1 + 1) % Q.length := finRotate_val_eq k
      by_cases hk1 : k.1 + 1 < l.length
      · left
        refine ⟨k.1, hk1, ?_, ?_⟩
        · simp only [polyOfList_apply, Q, List.getElem_append_left (by omega : k.1 < l.length)]
        · have hmod : (k.1 + 1) % Q.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [polyOfList_apply, hr, hmod, Q, List.getElem_append_left hk1]
      · right
        have hpos_m : 0 < mid_bot.length := by have := Finset.card_pos.mpr hNeg_ne; omega
        by_cases hk2 : k.1 + 1 = l.length
        · refine ⟨0, by omega, ?_, ?_⟩
          · have hkeq : k.1 = l.length - 1 := by omega
            simp only [polyOfList_apply, Q, List.getElem_append_left (by omega : k.1 < l.length),
              hPbot_decomp, List.cons_append, List.getElem_cons_zero]
            rw [← hl_last]; congr 1
          · have hmod : (k.1 + 1) % Q.length = l.length := by
              rw [hk2, Nat.mod_eq_of_lt (by omega)]
            simp only [polyOfList_apply, hr, hmod, Q, List.getElem_append_right le_rfl,
              Nat.sub_self, hPbot_decomp, List.cons_append, List.getElem_cons_succ,
              List.getElem_append_left hpos_m]
        · by_cases hk3 : k.1 + 1 < Q.length
          · refine ⟨k.1 - l.length + 1, by omega, ?_, ?_⟩
            · simp only [polyOfList_apply, Q,
                List.getElem_append_right (by omega : l.length ≤ k.1), hPbot_decomp,
                List.cons_append, List.getElem_cons_succ,
                List.getElem_append_left (by omega : k.1 - l.length < mid_bot.length)]
            · have hmod : (k.1 + 1) % Q.length = k.1 + 1 := Nat.mod_eq_of_lt hk3
              simp only [polyOfList_apply, hr, hmod, Q,
                List.getElem_append_right (by omega : l.length ≤ k.1 + 1), hPbot_decomp,
                List.cons_append, List.getElem_cons_succ,
                List.getElem_append_left (by omega : k.1 - l.length + 1 < mid_bot.length)]
              congr 1; omega
          · have hk_last : k.1 = Q.length - 1 := by omega
            refine ⟨mid_bot.length, by omega, ?_, ?_⟩
            · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : mid_bot.length ≠ 0)
              simp only [polyOfList_apply, Q,
                List.getElem_append_right (by omega : l.length ≤ k.1), hPbot_decomp,
                List.cons_append, hm', List.getElem_cons_succ,
                List.getElem_append_left (by omega : m' < mid_bot.length)]
              congr 1; omega
            · have hmod : (k.1 + 1) % Q.length = 0 := by
                rw [show k.1 + 1 = Q.length by omega, Nat.mod_self]
              simp only [polyOfList_apply, hr, hmod, Q,
                List.getElem_append_left (by omega : 0 < l.length), hl_0, hPbot_decomp,
                List.cons_append, List.getElem_cons_succ,
                List.getElem_append_right (le_refl mid_bot.length), Nat.sub_self,
                List.getElem_singleton]
    have hQ_open : ∀ k : Fin Q.length,
        Disjoint (openSegment ℝ (polyOfList Q k) (polyOfList Q (finRotate Q.length k)))
          (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro k
      rcases hQ_edge k with ⟨i, hi, ha, hb⟩ | ⟨j, hj, ha, hb⟩
      · rw [ha, hb, Set.disjoint_left]; intro z hz hzS
        rcases Finset.mem_union.mp (hUn_S.symm ▸ Finset.mem_coe.mp hzS) with htop | hneg
        · exact Set.disjoint_left.mp (hl_open i hi) hz (Finset.mem_coe.mpr (hord_tf.symm ▸ htop))
        · rcases hz with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
          have hge : 0 ≤ orient2D a' b' (t₁ • l[i]'(by omega) + t₂ • l[i + 1]'hi) := by
            rw [orient2D_combo a' b' _ _ hsum]
            nlinarith [hl_ge _ (List.getElem_mem (by omega : i < l.length)),
              hl_ge _ (List.getElem_mem hi)]
          linarith [hNeg _ hneg]
      · rw [ha, hb, Set.disjoint_left]; intro z hz hzS
        have hlt := hPbot_open_neg j hj z hz
        rcases Finset.mem_union.mp (hUn_S.symm ▸ Finset.mem_coe.mp hzS) with htop | hneg
        · rcases Finset.mem_union.mp htop with hL | hP
          · linarith [hL_zero z hL]
          · linarith [hPos z hP]
        · exact Set.disjoint_left.mp (hPbot_open j hj) hz
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hneg)))
    have hQ_simp : IsSimplePolygonList Q := by
      refine isSimplePolygonList_of_segmentsNoncrossing hQ_len3 hQ_nd fun k₁ k₂ hk12 ↦ ?_
      have htop_vs_bot : ∀ (i : ℕ) (hi : i + 1 < l.length) (j : ℕ) (hj : j + 1 < P_bot.length),
          SegmentsNoncrossing (l[i]'(by omega)) (l[i + 1]'hi)
            (P_bot[j]'(by omega)) (P_bot[j + 1]'hj) := by
        intro i hi j hj
        rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        have hz_ge : 0 ≤ orient2D a' b' z := by
          rcases hz1 with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
          rw [orient2D_combo a' b' _ _ hsum]
          nlinarith [hl_ge _ (List.getElem_mem (by omega : i < l.length)),
            hl_ge _ (List.getElem_mem hi)]
        have hz_not_op2 : z ∉ openSegment ℝ (P_bot[j]'(by omega)) (P_bot[j + 1]'hj) := fun hop ↦
          by linarith [hPbot_open_neg j hj z hop]
        have hz_end2 : z = P_bot[j]'(by omega) ∨ z = P_bot[j + 1]'hj :=
          (mem_segment_iff_open_or_end.mp hz2).resolve_left hz_not_op2
        have hz_in_top : z ∈ ord.toFinset ∪ S_pos := by
          have hzB : z ∈ S_bot := by
            rcases hz_end2 with rfl | rfl <;> exact hPbot_mem _ (List.getElem_mem _)
          rcases Finset.mem_insert.mp hzB with rfl | hzB1
          · exact Finset.mem_union_left _ (hord_tf.symm ▸ hp₁_L)
          · rcases Finset.mem_insert.mp hzB1 with rfl | hzB2
            · exact Finset.mem_union_left _ (hord_tf.symm ▸ hp₀_L)
            · linarith [hNeg z hzB2]
        have hz_not_op1 : z ∉ openSegment ℝ (l[i]'(by omega)) (l[i + 1]'hi) := fun hop ↦
          Set.disjoint_left.mp (hl_open i hi) hop (Finset.mem_coe.mpr hz_in_top)
        exact ⟨(mem_segment_iff_open_or_end.mp hz1).resolve_left hz_not_op1, hz_end2⟩
      rcases hQ_edge k₁ with ⟨i₁, hi₁, ha₁, hb₁⟩ | ⟨j₁, hj₁, ha₁, hb₁⟩ <;>
      rcases hQ_edge k₂ with ⟨i₂, hi₂, ha₂, hb₂⟩ | ⟨j₂, hj₂, ha₂, hb₂⟩
      · rw [ha₁, hb₁, ha₂, hb₂]
        have hi12 : i₁ ≠ i₂ := fun h ↦ by
          subst h; apply hk12
          have hq : Q[k₁.1]'k₁.isLt = Q[k₂.1]'k₂.isLt := by
            rw [← polyOfList_apply, ← polyOfList_apply, ha₁, ha₂]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hq)
        exact hl_seg i₁ i₂ hi₁ hi₂ hi12
      · rw [ha₁, hb₁, ha₂, hb₂]; exact htop_vs_bot i₁ hi₁ j₂ hj₂
      · rw [ha₁, hb₁, ha₂, hb₂]; exact (htop_vs_bot i₂ hi₂ j₁ hj₁).symm
      · rw [ha₁, hb₁, ha₂, hb₂]
        have hj12 : j₁ ≠ j₂ := fun h ↦ by
          subst h; apply hk12
          have hq : Q[k₁.1]'k₁.isLt = Q[k₂.1]'k₂.isLt := by
            rw [← polyOfList_apply, ← polyOfList_apply, ha₁, ha₂]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hQ_nd).mp hq)
        exact hPbot_seg j₁ j₂ hj₁ hj₂ hj12
    exact isPolygonalizationSeq_of_isSimplePolygonSeq
      (isSimplePolygonSeq_iff.mpr
        ⟨hQ_len3, hQ_nd, hQ_mem, (isSimplePolygonList_iff.mp hQ_simp).2.2, hQ_open⟩) hQ_len
  -- Inject `L_top` into `Polygonalization S`!
  let φ : {l // l ∈ L_top} → Polygonalization S := fun ⟨l, hl⟩ ↦
    Polygonalization.mk (l ++ mid_bot) (hQ_poly l hl)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hEq
    apply Subtype.ext
    have hsp₁ := hLtop_spec l₁ hl₁
    have hsp₂ := hLtop_spec l₂ hl₂
    have hrot_or := (Polygonalization.mk_eq_mk_iff (hQ_poly l₁ hl₁) (hQ_poly l₂ hl₂)).mp hEq
    have hmid_filt : mid_bot.filter (fun x ↦ decide (x ∈ ord)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq]
        intro hxo; linarith [hL_zero x ((hord_mem x).mp hxo), hmid_neg x hx]
    have hfilt1 : (l₁ ++ mid_bot).filter (fun x ↦ decide (x ∈ ord)) = ord := by
      rw [List.filter_append, hsp₁.2.2.2, hmid_filt, List.append_nil]
    have hfilt2 : (l₂ ++ mid_bot).filter (fun x ↦ decide (x ∈ ord)) = ord := by
      rw [List.filter_append, hsp₂.2.2.2, hmid_filt, List.append_nil]
    have hQ_rot : (l₁ ++ mid_bot).IsRotated (l₂ ++ mid_bot) := by
      rcases hrot_or with h | hrev
      · exact h
      · exfalso
        have hord_rev : ord.IsRotated ord.reverse := by
          have h1 := filter_isRotated_of_isRotated' (fun x ↦ decide (x ∈ ord)) hrev
          rw [hfilt1, List.filter_reverse, hfilt2] at h1; exact h1
        exact not_isRotated_reverse_of_nodup_three_le' (by omega) hord_nd hord_rev
    obtain ⟨d, hd⟩ := hQ_rot
    have hnd1 := (isSimplePolygonSeq_iff.mp
      (isSurroundingPolygonSeq_iff.mp (isPolygonalizationSeq_iff.mp (hQ_poly l₁ hl₁)).1).1).2.1
    have hl1_ne : l₁ ≠ [] := (isHamiltonianPathSeq_iff.mp hsp₁.1).1
    have hl2_ne : l₂ ≠ [] := (isHamiltonianPathSeq_iff.mp hsp₂.1).1
    have hQ1_ne : l₁ ++ mid_bot ≠ [] := by simp [hl1_ne]
    have hQ2_ne : l₂ ++ mid_bot ≠ [] := by simp [hl2_ne]
    have h01 : (l₁ ++ mid_bot)[0]'(List.length_pos_of_ne_nil hQ1_ne) = p₀ := by
      have hh := hsp₁.2.1
      rw [List.head?_eq_some_head hl1_ne, List.head_eq_getElem, Option.some.injEq] at hh
      rw [List.getElem_append_left (List.length_pos_of_ne_nil hl1_ne)]; exact hh
    have h02 : (l₂ ++ mid_bot)[0]'(List.length_pos_of_ne_nil hQ2_ne) = p₀ := by
      have hh := hsp₂.2.1
      rw [List.head?_eq_some_head hl2_ne, List.head_eq_getElem, Option.some.injEq] at hh
      rw [List.getElem_append_left (List.length_pos_of_ne_nil hl2_ne)]; exact hh
    have h0d : (l₁ ++ mid_bot)[d % (l₁ ++ mid_bot).length]'(Nat.mod_lt _
        (List.length_pos_of_ne_nil hQ1_ne)) = p₀ := by
      simpa [← hd, List.getElem_rotate, Nat.zero_add] using h02
    have hd0 : d % (l₁ ++ mid_bot).length = 0 :=
      (List.Nodup.getElem_inj_iff hnd1).mp (h0d.trans h01.symm)
    have hQ_eq : l₁ ++ mid_bot = l₂ ++ mid_bot := by
      rw [← hd, ← List.rotate_mod, hd0, List.rotate_zero]
    exact List.append_cancel_right hQ_eq
  have hcard_le : L_top.card ≤ numPolygonalizations S := by
    rw [numPolygonalizations_eq]
    have h1 := Nat.card_le_card_of_injective φ hφ_inj
    simpa [Nat.card_coe_set_eq] using h1
  refine ⟨S_pos.card, hSpos_ge1, hSpos_le, hoff_le, ?_⟩
  exact (hord_len ▸ hLtop_card).trans hcard_le

/-! ### 3. Lemma `lem:cycle-lower` and Theorem `thm:cycle-equivalence` (Section 4.5) -/

/-- **Lemma `lem:cycle-lower`** (Section 4.5, L555–559): There exists a universal constant
`c_lo > 0` such that for every finite planar point set `S` with `m = min (offline S) (inhull S)`,
$$c_{\mathrm{lo}} \cdot m \left(\log\frac{|S|}{m} + 1\right) \le \log \#\mathrm{poly}(S).$$ -/
theorem exists_log_numPolygonalizations_ge_min :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      let m := min (offline S) (inhull S)
      c_lo * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1)) ≤
        Real.log (numPolygonalizations S : ℝ) := by
  classical
  obtain ⟨c_in, hc_in_pos, hinner⟩ := exists_exp_polygonalizations_of_few_collinear_few_hull
  let c_lo : ℝ := min (Real.log 3 / 55) (min (Real.log 2 / 240) c_in)
  have hc_lo_pos : 0 < c_lo :=
    lt_min (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      (lt_min (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hc_in_pos)
  refine ⟨c_lo, hc_lo_pos, fun S ↦ ?_⟩
  intro m
  let n := S.card
  by_cases hm0 : m = 0
  · dsimp only [m] at hm0 ⊢
    rw [hm0]; simp only [Nat.cast_zero, zero_mul, mul_zero]
    by_cases hnum0 : numPolygonalizations S = 0
    · simp [hnum0]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hnum0)
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hinhull_pos : 1 ≤ inhull S := le_trans hm_pos (min_le_right _ _)
    have hoff_pos : 1 ≤ offline S := le_trans hm_pos (min_le_left _ _)
    have hI_ne : (interiorPoints S).Nonempty := by
      rw [← Finset.card_pos, ← inhull_eq_card_interiorPoints]; exact hinhull_pos
    have hnc := not_collinear_of_interiorPoints_nonempty hI_ne
    have hmn : m ≤ n := (min_le_right _ _).trans (inhull_le_card S)
    have hpart := card_interiorPoints_add_card_hullBoundaryPoints S
    have hI_card : (interiorPoints S).card = inhull S := (inhull_eq_card_interiorPoints S).symm
    have hH_card_ge3 : 3 ≤ (hullBoundaryPoints S).card := by
      have htf : (hullBoundaryCycle S).toFinset = hullBoundaryPoints S := by
        ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
      have hlen : (hullBoundaryCycle S).length = (hullBoundaryPoints S).card := by
        rw [← htf, List.toFinset_card_of_nodup (nodup_hullBoundaryCycle hnc)]
      have := three_le_length_hullBoundaryCycle hnc; omega
    have hpoly3 : 3 ≤ numPolygonalizations S :=
      hH_card_ge3.trans (card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos hI_ne)
    have hmul_nn : 0 ≤ (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1) := by
      have hm_rpos : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have h1 := Real.log_nonneg ((one_le_div hm_rpos).mpr
        (by exact_mod_cast hmn : (m : ℝ) ≤ (n : ℝ)))
      exact mul_nonneg hm_rpos.le (by linarith)
    by_cases hsmall : n ≤ 55
    · have hmul_le : (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1) ≤ 55 :=
        (mul_log_div_add_one_le' hm_pos hmn).trans (by exact_mod_cast hsmall)
      have hc_le : c_lo ≤ Real.log 3 / 55 := min_le_left _ _
      have hlog3 : Real.log 3 ≤ Real.log (numPolygonalizations S : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hpoly3)
      have h1 : c_lo * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1)) ≤ Real.log 3 := by
        calc c_lo * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1))
            ≤ (Real.log 3 / 55) * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1)) :=
              mul_le_mul_of_nonneg_right hc_le hmul_nn
          _ ≤ (Real.log 3 / 55) * 55 :=
              mul_le_mul_of_nonneg_left hmul_le (by positivity)
          _ = Real.log 3 := by ring
      exact h1.trans hlog3
    · push Not at hsmall
      have hn56 : 56 ≤ n := by omega
      have hc_bin : c_lo ≤ Real.log 2 / 240 := (min_le_right _ _).trans (min_le_left _ _)
      have hc_in : c_lo ≤ c_in := (min_le_right _ _).trans (min_le_right _ _)
      by_cases hcase1 : n / 7 < (hullBoundaryPoints S).card
      · -- Case 1: many hull boundary points (`h > n / 7`), apply `lem:poly-few`!
        let q := (hullBoundaryPoints S).card / 4
        let k := (n - (hullBoundaryPoints S).card + 1) / 2
        have hq2 : 2 ≤ q := by dsimp only [q]; omega
        have hnq : n ≤ 60 * q := by dsimp only [q]; omega
        have hk1 : 1 ≤ k := by dsimp only [k]; omega
        have hkn : k ≤ n := by dsimp only [k]; omega
        have hmk : m ≤ 2 * k := by
          have : m ≤ inhull S := min_le_right _ _
          dsimp only [k]; omega
        have hch_le : Nat.choose (q + k - 1) k ≤ numPolygonalizations S :=
          choose_le_numPolygonalizations_of_hullBoundary hnc
        have hlog_ch := log_choose_ge_const_mul hq2 hk1 hkn hnq
        have hlog_poly : Real.log (Nat.choose (q + k - 1) k : ℝ) ≤
            Real.log (numPolygonalizations S : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ q + k - 1))
            (by exact_mod_cast hch_le)
        have h2m := mul_log_div_add_one_le_two_mul hm_pos hmn hk1 hkn hmk
        have hstep : (Real.log 2 / 240) * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1)) ≤
            Real.log (numPolygonalizations S : ℝ) := by
          have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          nlinarith
        exact (mul_le_mul_of_nonneg_right hc_bin hmul_nn).trans hstep
      · push Not at hcase1
        by_cases hcase2 : ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
            n / 7 < (S.filter (fun x ↦ orient2D a b x = 0)).card
        · -- Case 2: a line has `> n / 7 ≥ h` points, apply `lem:1side` + `lem:2hull`!
          obtain ⟨a, b, hab, hℓ_gt⟩ := hcase2
          let ℓ := (S.filter (fun x ↦ orient2D a b x = 0)).card
          obtain ⟨k, hk1, hkn, hoff_2k, hch_le⟩ :=
            case2_collinear_chord_lower hab (by omega : 9 ≤ ℓ) (by omega)
          let q := (ℓ - 2) / 2 + 1
          have hq2 : 2 ≤ q := by dsimp only [q]; omega
          have hnq : n ≤ 60 * q := by dsimp only [q]; omega
          have hmk : m ≤ 2 * k := le_trans (min_le_left _ _) hoff_2k
          have hEq_arg : q + k - 1 = k + (ℓ - 2) / 2 := by dsimp only [q]; omega
          have hlog_ch := log_choose_ge_const_mul hq2 hk1 hkn hnq
          have hlog_poly : Real.log (Nat.choose (q + k - 1) k : ℝ) ≤
              Real.log (numPolygonalizations S : ℝ) := by
            rw [hEq_arg]
            exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega))
              (by exact_mod_cast hch_le)
          have h2m := mul_log_div_add_one_le_two_mul hm_pos hmn hk1 hkn hmk
          have hstep : (Real.log 2 / 240) * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1)) ≤
              Real.log (numPolygonalizations S : ℝ) := by
            have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            nlinarith
          exact (mul_le_mul_of_nonneg_right hc_bin hmul_nn).trans hstep
        · -- Case 3: at most `n / 7` points on any line and at most `n / 7` on the hull boundary!
          push Not at hcase2
          have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
          have hexp := hinner S hS_ne hcase2 hcase1
          have hlog_in : c_in * (n : ℝ) ≤ Real.log (numPolygonalizations S : ℝ) := by
            calc c_in * (n : ℝ) = Real.log (Real.exp (c_in * (n : ℝ))) := (Real.log_exp _).symm
              _ ≤ Real.log (numPolygonalizations S : ℝ) :=
                  Real.log_le_log (Real.exp_pos _) hexp
          have hmul_le : (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1) ≤ (n : ℝ) :=
            mul_log_div_add_one_le' hm_pos hmn
          calc c_lo * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1))
              ≤ c_in * ((m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + 1)) :=
                mul_le_mul_of_nonneg_right hc_in hmul_nn
            _ ≤ c_in * (n : ℝ) := mul_le_mul_of_nonneg_left hmul_le hc_in_pos.le
            _ ≤ Real.log (numPolygonalizations S : ℝ) := hlog_in

/-- Every surrounding polygon of a non-collinear point set `S` whose length equals
`(hullBoundaryPoints S).card` is equal (up to rotation/reversal) to `hullBoundaryCycle S`. -/
theorem surroundingPolygon_eq_hullBoundaryCycle_of_length_eq
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSurroundingPolygonSeq S l)
    (hlen : l.length = (hullBoundaryPoints S).card) :
    l.IsRotated (hullBoundaryCycle S) ∨ l.IsRotated (hullBoundaryCycle S).reverse := by
  classical
  let C := hullBoundaryCycle S
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, _, _, _⟩
  rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl).1 with
    ⟨hl_len3, hl_nd, _, _, _⟩
  have hC_tf : C.toFinset = hullBoundaryPoints S := by
    ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
  have hC_len : C.length = (hullBoundaryPoints S).card := by
    rw [← hC_tf, List.toFinset_card_of_nodup hC_nd]
  have hl_tf : l.toFinset = hullBoundaryPoints S := (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ List.mem_toFinset.mpr (hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hx))
    (by rw [List.toFinset_card_of_nodup hl_nd, hlen])).symm
  have hl_sub_C : cycleEdges l ⊆ cycleEdges C := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := (mem_cycleEdges_iff hl_len3).mp he
    exact hull_edge_mem_cycleEdges_hullBoundaryCycle hnc hl
      (hl_tf ▸ List.mem_toFinset.mpr (List.getElem_mem hi))
      (hl_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)) he
  have hcard_ce : ∀ {L : List (EuclideanSpace ℝ (Fin 2))}, L.Nodup → 3 ≤ L.length →
      (cycleEdges L).card = L.length := by
    intro L hnd hL3
    let g : ℕ → Sym2 (EuclideanSpace ℝ (Fin 2)) := fun i ↦
      if hi : i < L.length then s(L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))
      else s(L[0]'(by omega), L[0]'(by omega))
    have hEq : cycleEdges L = (Finset.range L.length).image g := by
      ext e; rw [mem_cycleEdges_iff hL3, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, Finset.mem_range.mpr hi, by simp [g, hi]⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' := Finset.mem_range.mp hi
        exact ⟨i, hi', by simp [g, hi']⟩
    rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    simp only [g, hi', hj', ↓reduceDIte, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp h1
    · have hA := (List.Nodup.getElem_inj_iff hnd).mp h1
      have hB := (List.Nodup.getElem_inj_iff hnd).mp h2
      by_cases hi1 : i + 1 = L.length
      · rw [hi1, Nat.mod_self] at hB
        rw [← hB, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hA; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hB
        by_cases hj1 : j + 1 = L.length
        · rw [hj1, Nat.mod_self] at hA; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hA; omega
  have hE_eq : cycleEdges l = cycleEdges C := Finset.eq_of_subset_of_card_le hl_sub_C
    (by rw [hcard_ce hl_nd hl_len3, hcard_ce hC_nd hC_len3, hlen, hC_len])
  exact isRotated_or_reverse_of_cycleEdges_eq hl_nd hC_nd hl_len3 hC_len3 hE_eq

/-- When `S` is non-collinear with `inhull S = 0`, the unique surrounding polygon is
`hullBoundaryCycle S`, so `numSurroundingPolygons S = 1` and `numPolygonalizations S = 1`. -/
theorem numSurroundingPolygons_eq_one_of_inhull_zero {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (hI0 : inhull S = 0) :
    numSurroundingPolygons S = 1 ∧ numPolygonalizations S = 1 := by
  classical
  let C := hullBoundaryCycle S
  have hI_empty : interiorPoints S = ∅ := Finset.card_eq_zero.mp
    ((inhull_eq_card_interiorPoints S).symm.trans hI0)
  have hpart := card_interiorPoints_add_card_hullBoundaryPoints S
  have hH_eq : hullBoundaryPoints S = S := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ (mem_hullBoundaryPoints_iff.mp hx).1)
    (by rw [hI_empty, Finset.card_empty, Nat.zero_add] at hpart; omega)
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, _, _, _⟩
  have hC_tf : C.toFinset = S := by
    ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc, hH_eq]
  have hC_len : C.length = S.card := by rw [← hC_tf, List.toFinset_card_of_nodup hC_nd]
  have hC_poly : IsPolygonalizationSeq S C :=
    isPolygonalizationSeq_of_isSimplePolygonSeq hC_simp hC_len
  have hC_surr : IsSurroundingPolygonSeq S C := (isPolygonalizationSeq_iff.mp hC_poly).1
  let P₀ : SurroundingPolygon S := SurroundingPolygon.mk C hC_surr
  have huniq : ∀ P : SurroundingPolygon S, P = P₀ := by
    intro P
    obtain ⟨l, hl, rfl⟩ := P.exists_rep
    rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hl).1 with
      ⟨_, hl_nd, hl_mem, _, _⟩
    have hl_tf : l.toFinset = S := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ hl_mem x (List.mem_toFinset.mp hx))
      (Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr
        (hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl (hH_eq.symm ▸ hx)))
    have hl_len : l.length = (hullBoundaryPoints S).card := by
      rw [← List.toFinset_card_of_nodup hl_nd, hl_tf, hH_eq]
    exact (SurroundingPolygon.mk_eq_mk_iff hl hC_surr).mpr
      (surroundingPolygon_eq_hullBoundaryCycle_of_length_eq hnc hl hl_len)
  have hS1 : numSurroundingPolygons S = 1 := by
    have : Unique (SurroundingPolygon S) := ⟨⟨P₀⟩, huniq⟩
    rw [numSurroundingPolygons_eq, Nat.card_unique]
  have hP1 : 1 ≤ numPolygonalizations S := by
    have : Nonempty (Polygonalization S) := ⟨Polygonalization.mk C hC_poly⟩
    rw [numPolygonalizations_eq]; exact Nat.card_pos
  have hP_le : numPolygonalizations S ≤ numSurroundingPolygons S :=
    numPolygonalizations_le_numSurroundingPolygons S
  exact ⟨hS1, by omega⟩

/-- Collinear point sets have zero surrounding polygons and zero polygonalizations. -/
theorem numSurroundingPolygons_eq_zero_of_collinear {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    numSurroundingPolygons S = 0 ∧ numPolygonalizations S = 0 := by
  have hint_empty : interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hch_x : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := interior_subset hx
    by_cases h1 : S.card ≤ 1
    · have hsub : (S : Set (EuclideanSpace ℝ (Fin 2))).Subsingleton := Finset.card_le_one.mp h1
      have hch_sub : (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).Subsingleton := by
        rcases hsub.eq_empty_or_singleton with h | ⟨p, h⟩ <;> simp [h]
      have hne_z : x + (r / 2) • (!₂[(1 : ℝ), 0]) ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have he1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [he1, mul_one]; linarith
      have heq := hch_sub (interior_subset (hball hne_z)) hch_x
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
      linarith
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hall0 : ∀ y ∈ S, orient2D a b y = 0 := fun y hy ↦
        (collinear_triple_iff_orient2D_eq_zero a b y).mp (hcol.subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›))
      have hch0 : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), orient2D a b z = 0 := by
        intro z hz
        have h1' : 0 ≤ orient2D a b z := convexHull_min
          (fun y hy ↦ (hall0 y (Finset.mem_coe.mp hy)).ge) (convex_orient2D_nonneg a b) hz
        have h2' : orient2D a b z ≤ 0 := convexHull_min
          (fun y hy ↦ (hall0 y (Finset.mem_coe.mp hy)).le) (convex_orient2D_nonpos a b) hz
        linarith
      obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := x) hab hr
      linarith [hch0 x hch_x, hch0 z (interior_subset (hball hz_ball))]
  have hS0 : numSurroundingPolygons S = 0 := by
    rw [numSurroundingPolygons_eq]
    have : IsEmpty (SurroundingPolygon S) := ⟨fun P ↦ by
      obtain ⟨l, hl, _⟩ := P.exists_rep
      have hsimp := (isSurroundingPolygonSeq_iff.mp hl).1
      rcases isSimplePolygonSeq_iff.mp hsimp with ⟨hl3, _, hl_mem, _, _⟩
      obtain ⟨x, hx⟩ := hsimp.toSimplePolygonList.nonempty_polygonInterior
      have hsub : polygonInterior l ⊆
          interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
        interior_maximal ((polygonInterior_subset_polygonFilledHull l).trans
          (polygonFilledHull_subset_convexHull (by intro h; simp [h] at hl3) hl_mem))
          hsimp.toSimplePolygonList.isOpen_polygonInterior
      rw [hint_empty] at hsub
      exact hsub hx⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have hP0 : numPolygonalizations S = 0 :=
    Nat.eq_zero_of_le_zero ((numPolygonalizations_le_numSurroundingPolygons S).trans_eq hS0)
  exact ⟨hS0, hP0⟩

/-- **Logarithmic form of Theorem `thm:cycle-equivalence`** (Section 4.5, L573–579): There exists a
universal constant `C_eq > 0` such that for every finite planar point set `S`,
`Real.log #surround(S) ≤ C_eq * Real.log #poly(S)`. -/
theorem exists_log_numSurroundingPolygons_le_log_poly :
    ∃ C_eq : ℝ, 0 < C_eq ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      Real.log (numSurroundingPolygons S : ℝ) ≤ C_eq * Real.log (numPolygonalizations S : ℝ) := by
  obtain ⟨C_up, hCup_pos, hCup⟩ := exists_log_numSurroundingPolygons_le_min
  obtain ⟨c_lo, hclo_pos, hclo⟩ := exists_log_numPolygonalizations_ge_min
  refine ⟨C_up / c_lo, div_pos hCup_pos hclo_pos, fun S ↦ ?_⟩
  let m : ℕ := min (offline S) (inhull S)
  have hup : Real.log (numSurroundingPolygons S : ℝ) ≤
      C_up * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1)) := hCup S
  have hlo : c_lo * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1)) ≤
      Real.log (numPolygonalizations S : ℝ) := hclo S
  have hmul : C_up * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1)) =
      (C_up / c_lo) * (c_lo * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1))) := by
    field_simp [hclo_pos.ne']
  have hle : C_up * ((m : ℝ) * (Real.log ((S.card : ℝ) / (m : ℝ)) + 1)) ≤
      (C_up / c_lo) * Real.log (numPolygonalizations S : ℝ) := by
    rw [hmul]; exact mul_le_mul_of_nonneg_left hlo (div_pos hCup_pos hclo_pos).le
  exact hup.trans hle

/-- **Theorem `thm:cycle-equivalence`** (Section 4.5, L575–579): There exists a universal integer
exponent `C ≥ 1` such that for EVERY finite planar point set `S` (not assumed to be in general
position),
$$\#\mathrm{surround}(S) \le \bigl(\#\mathrm{poly}(S)\bigr)^C.$$ -/
theorem exists_numSurroundingPolygons_le_pow :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      numSurroundingPolygons S ≤ (numPolygonalizations S) ^ C := by
  obtain ⟨C_eq, _, hCeq⟩ := exists_log_numSurroundingPolygons_le_log_poly
  let C : ℕ := max 1 (Nat.ceil C_eq)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCeq_le : C_eq ≤ (C : ℝ) := (Nat.le_ceil C_eq).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨C, hC1, fun S ↦ ?_⟩
  by_cases hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨hS0, _⟩ := numSurroundingPolygons_eq_zero_of_collinear hcol
    rw [hS0]; exact Nat.zero_le _
  · by_cases hI0 : inhull S = 0
    · obtain ⟨hS1, hP1⟩ := numSurroundingPolygons_eq_one_of_inhull_zero hcol hI0
      rw [hS1, hP1, one_pow]
    · have hI_ne : (interiorPoints S).Nonempty := by
        rw [← Finset.card_pos, ← inhull_eq_card_interiorPoints]; exact Nat.pos_of_ne_zero hI0
      have hH3 : 3 ≤ (hullBoundaryPoints S).card := by
        have htf : (hullBoundaryCycle S).toFinset = hullBoundaryPoints S := by
          ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hcol]
        have hlen : (hullBoundaryCycle S).length = (hullBoundaryPoints S).card := by
          rw [← htf, List.toFinset_card_of_nodup (nodup_hullBoundaryCycle hcol)]
        have := three_le_length_hullBoundaryCycle hcol; omega
      have hP3 : 3 ≤ numPolygonalizations S :=
        hH3.trans (card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos hI_ne)
      have hS3 : 3 ≤ numSurroundingPolygons S :=
        hP3.trans (numPolygonalizations_le_numSurroundingPolygons S)
      have hS_pos : (0 : ℝ) < (numSurroundingPolygons S : ℝ) := by exact_mod_cast (by omega : 0 < _)
      have hP_pos : (0 : ℝ) < (numPolygonalizations S : ℝ) := by exact_mod_cast (by omega : 0 < _)
      have hlogP_nn : 0 ≤ Real.log (numPolygonalizations S : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ numPolygonalizations S))
      have hlog_le : Real.log (numSurroundingPolygons S : ℝ) ≤
          Real.log (((numPolygonalizations S) ^ C : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow]
        exact (hCeq S).trans (mul_le_mul_of_nonneg_right hCeq_le hlogP_nn)
      have hrhs_pos : (0 : ℝ) < (((numPolygonalizations S) ^ C : ℕ) : ℝ) := by
        exact_mod_cast pow_pos (by omega : 0 < numPolygonalizations S) C
      have hreal : (numSurroundingPolygons S : ℝ) ≤ (((numPolygonalizations S) ^ C : ℕ) : ℝ) := by
        rw [← Real.exp_log hS_pos, ← Real.exp_log hrhs_pos]
        exact Real.exp_le_exp.mpr hlog_le
      exact_mod_cast hreal

end Papers.arxiv_2303_00147

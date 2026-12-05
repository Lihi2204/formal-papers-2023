module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.Complexity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Bound Construction and General-Position Non-Vacuity (Example 1)

This module formalizes Example 1 (`main.tex:418-420`) of Vahideh Keikha and Maria Saumell,
*On Voronoi visibility maps of 1.5D terrains with multiple viewpoints* (`arXiv:2301.05049`),
constructing for every `1 ≤ m < n` a general-position terrain with `n` vertices and `m` viewpoints
achieving `k_v = k_c + 2 m - 2`, together with a concrete non-degenerate witness for
`GeneralPosition` and Theorem 1.

## Main results

* `Terrain.example_lower_bound`: Example 1 (`main.tex:418-420`), explicit general-position family
  achieving `k_v = k_c + 2 m - 2` for all `1 ≤ m < n`.
* `Terrain.generalPosition_nonvacuity`: concrete non-degenerate witness (`n = 5, m = 3`).
-/

public section

namespace Papers.arxiv_2301_05049

namespace Terrain

variable {n : ℕ}

/-! ### Strictly Convex Terrains -/

private theorem strictly_convex_props (T : Terrain n)
    (hslope : ∀ (k : ℕ) (hk : k + 2 < n),
      T.edgeSlope k (by omega) < T.edgeSlope (k + 1) hk) :
    T.NoThreeCollinear ∧ ∀ s ∈ T.domain, ∀ t ∈ T.domain, T.Visible s t := by
  have hslope_lt : ∀ {a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n),
      a < b → T.edgeSlope a ha < T.edgeSlope b hb := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · exact lt_trans (ih (by omega) hlt) (hslope b hb)
      · exact hslope a hb
  have hsecant_bounds : ∀ {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a < b),
      T.edgeSlope a (by omega) ≤
        (T.y ⟨b, hb⟩ - T.y ⟨a, ha⟩) / (T.x ⟨b, hb⟩ - T.x ⟨a, ha⟩) ∧
      (T.y ⟨b, hb⟩ - T.y ⟨a, ha⟩) / (T.x ⟨b, hb⟩ - T.x ⟨a, ha⟩) ≤
        T.edgeSlope (b - 1) (by omega) := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hab' : a = b
      · subst hab'
        have hEq : (T.y ⟨a + 1, hb⟩ - T.y ⟨a, ha⟩) / (T.x ⟨a + 1, hb⟩ - T.x ⟨a, ha⟩) =
            T.edgeSlope a hb := (T.edgeSlope_eq a hb).symm
        rw [hEq]
        exact ⟨le_rfl, le_rfl⟩
      · have haltb : a < b := by omega
        obtain ⟨hlo, hhi⟩ := ih (by omega) haltb
        have hdx1 : 0 < T.x ⟨b, by omega⟩ - T.x ⟨a, ha⟩ :=
          sub_pos.mpr (T.x_strictMono (show (⟨a, ha⟩ : Fin n) < ⟨b, by omega⟩ from haltb))
        have hdx2 : 0 < T.x ⟨b + 1, hb⟩ - T.x ⟨b, by omega⟩ :=
          sub_pos.mpr (T.x_strictMono (show (⟨b, by omega⟩ : Fin n) < ⟨b + 1, hb⟩ by simp))
        have hdx12 : 0 < T.x ⟨b + 1, hb⟩ - T.x ⟨a, ha⟩ := by linarith
        have hdy1_lo : T.edgeSlope a (by omega) * (T.x ⟨b, by omega⟩ - T.x ⟨a, ha⟩) ≤
            T.y ⟨b, by omega⟩ - T.y ⟨a, ha⟩ := (le_div_iff₀ hdx1).mp hlo
        have hdy1_hi : T.y ⟨b, by omega⟩ - T.y ⟨a, ha⟩ ≤
            T.edgeSlope (b - 1) (by omega) * (T.x ⟨b, by omega⟩ - T.x ⟨a, ha⟩) :=
          (div_le_iff₀ hdx1).mp hhi
        have hdy2 : T.y ⟨b + 1, hb⟩ - T.y ⟨b, by omega⟩ =
            T.edgeSlope b hb * (T.x ⟨b + 1, hb⟩ - T.x ⟨b, by omega⟩) := by
          rw [T.edgeSlope_eq b hb]; field_simp [ne_of_gt hdx2]
        have hsl_ab : T.edgeSlope a (by omega) < T.edgeSlope b hb :=
          hslope_lt (by omega) hb haltb
        have hsl_b1 : T.edgeSlope (b - 1) (by omega) < T.edgeSlope b hb :=
          hslope_lt (by omega) hb (by omega)
        refine ⟨(le_div_iff₀ hdx12).mpr ?_, (div_le_iff₀ hdx12).mpr ?_⟩
        · nlinarith
        · have : T.edgeSlope (b + 1 - 1) (by omega) = T.edgeSlope b hb := by simp
          rw [this]
          nlinarith
  have htriple : ∀ {a b c : Fin n}, a < b → b < c →
      (T.y b - T.y a) * (T.x c - T.x a) < (T.y c - T.y a) * (T.x b - T.x a) := by
    intro a b c hab hbc
    have h1 := (hsecant_bounds a.2 b.2 hab).2
    have h2 := (hsecant_bounds b.2 c.2 hbc).1
    have hsl : T.edgeSlope (b.1 - 1) (by omega) < T.edgeSlope b.1 (by omega) :=
      hslope_lt (by omega) (by omega) (by omega)
    have hdx1 : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hab)
    have hdx2 : 0 < T.x c - T.x b := sub_pos.mpr (T.x_strictMono hbc)
    have hlt_s : (T.y b - T.y a) / (T.x b - T.x a) < (T.y c - T.y b) / (T.x c - T.x b) :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hsl h2)
    have hmul : (T.y b - T.y a) * (T.x c - T.x b) < (T.y c - T.y b) * (T.x b - T.x a) :=
      (div_lt_div_iff₀ hdx1 hdx2).mp hlt_s
    nlinarith
  have hntc : T.NoThreeCollinear := by
    rw [T.noThreeCollinear_iff]
    intro i j k hij hjk hik hcol
    have hnot_col_ord : ∀ {a b c : Fin n}, a < b → b < c →
        ¬ Collinear ℝ ({T.vertices a, T.vertices b, T.vertices c} : Set Point2D) := by
      intro a b c hab hbc hc
      rw [collinear_iff_of_mem (Set.mem_insert (T.vertices a) _)] at hc
      obtain ⟨v, hv⟩ := hc
      obtain ⟨rb, hrb⟩ := hv (T.vertices b) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      obtain ⟨rc, hrc⟩ := hv (T.vertices c)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hxb : T.x b = rb * v 0 + T.x a := by
        have h0 := congrArg (fun p : Point2D ↦ p 0) hrb
        simpa [T.vertex_zero_eq_x] using h0
      have hyb : T.y b = rb * v 1 + T.y a := by
        have h1 := congrArg (fun p : Point2D ↦ p 1) hrb
        simpa [T.vertex_one_eq_y] using h1
      have hxc : T.x c = rc * v 0 + T.x a := by
        have h0 := congrArg (fun p : Point2D ↦ p 0) hrc
        simpa [T.vertex_zero_eq_x] using h0
      have hyc : T.y c = rc * v 1 + T.y a := by
        have h1 := congrArg (fun p : Point2D ↦ p 1) hrc
        simpa [T.vertex_one_eq_y] using h1
      have hcross : (T.y b - T.y a) * (T.x c - T.x a) = (T.y c - T.y a) * (T.x b - T.x a) := by
        rw [hxb, hyb, hxc, hyc]; ring
      linarith [htriple hab hbc]
    have hperm : ∀ a b c : Fin n, a < b → b < c →
        ({T.vertices a, T.vertices b, T.vertices c} : Set Point2D) =
          {T.vertices i, T.vertices j, T.vertices k} → False := fun a b c hab hbc heq ↦
      hnot_col_ord hab hbc (heq ▸ hcol)
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
      rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
      rcases lt_or_gt_of_ne hik with h3 | h3
    · exact hnot_col_ord h1 h2 hcol
    · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
    · exact hperm i k j h3 h2 (by rw [Set.pair_comm])
    · exact hperm k i j h3 h1 (by rw [Set.insert_comm, Set.pair_comm])
    · exact hperm j i k h1 h3 (by rw [Set.insert_comm])
    · exact hperm j k i h2 h3 (by rw [Set.pair_comm, Set.insert_comm])
    · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
    · exact hperm k j i h2 h1 (by rw [Set.insert_comm, Set.pair_comm, Set.insert_comm])
  have hline_le : ∀ {k : ℕ} (hk : k + 1 < n) {u : ℝ} (hu : u ∈ T.domain),
      T.edgeLine k hk u ≤ T.height u := by
    intro k hk u hu
    obtain ⟨m, hmlo, hmhi⟩ := T.exists_edge_of_mem_domain hu
    have hm : m.1 + 1 < n := by have := T.hn; omega
    rw [T.height_eq_edgeLine hm hmlo hmhi]
    rcases lt_trichotomy k m.1 with hkm | rfl | hmk
    · have h1 := (hsecant_bounds (by omega) (by omega) (show k < m.1 from hkm)).1
      have hdx : 0 < T.x ⟨m.1, by omega⟩ - T.x ⟨k, by omega⟩ :=
        sub_pos.mpr (T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨m.1, by omega⟩ from hkm))
      have hdy : T.edgeSlope k hk * (T.x ⟨m.1, by omega⟩ - T.x ⟨k, by omega⟩) ≤
          T.y ⟨m.1, by omega⟩ - T.y ⟨k, by omega⟩ := (le_div_iff₀ hdx).mp h1
      have hsl : T.edgeSlope k hk < T.edgeSlope m.1 hm := hslope_lt hk hm hkm
      rw [T.edgeLine_apply, T.edgeLine_apply]
      nlinarith
    · exact le_rfl
    · have hsub : T.y ⟨k, by omega⟩ - T.y ⟨m.1 + 1, hm⟩ ≤
          T.edgeSlope k hk * (T.x ⟨k, by omega⟩ - T.x ⟨m.1 + 1, hm⟩) := by
        rcases eq_or_lt_of_le (show m.1 + 1 ≤ k by omega) with heq | hlt
        · subst heq; simp
        · have hdx : 0 < T.x ⟨k, by omega⟩ - T.x ⟨m.1 + 1, hm⟩ :=
            sub_pos.mpr (T.x_strictMono (show (⟨m.1 + 1, hm⟩ : Fin n) < ⟨k, by omega⟩ from hlt))
          have h2 := (hsecant_bounds (by omega) (by omega) hlt).2
          have h3 := (div_le_iff₀ hdx).mp h2
          have hsl : T.edgeSlope (k - 1) (by omega) < T.edgeSlope k hk :=
            hslope_lt (by omega) hk (by omega)
          nlinarith
      have hsl : T.edgeSlope m.1 hm < T.edgeSlope k hk := hslope_lt hm hk hmk
      have hrm : T.edgeLine m.1 hm (T.x ⟨m.1 + 1, hm⟩) = T.y ⟨m.1 + 1, hm⟩ :=
        T.edgeLine_right m.1 hm
      rw [T.edgeLine_apply] at hrm
      rw [T.edgeLine_apply, T.edgeLine_apply]
      nlinarith
  have hvis : ∀ s ∈ T.domain, ∀ t ∈ T.domain, T.Visible s t := by
    intro s hs t ht
    rcases lt_trichotomy s t with hst | rfl | hts
    · rw [T.visible_iff_cross_le hst]
      refine ⟨hs, ht, fun u hu ↦ ?_⟩
      have hu_dom : u ∈ T.domain := T.mem_domain_iff.mpr
        ⟨le_trans (T.mem_domain_iff.mp hs).1 hu.1, le_trans hu.2 (T.mem_domain_iff.mp ht).2⟩
      obtain ⟨m, hmlo, hmhi⟩ := T.exists_edge_of_mem_domain hu_dom
      have hm : m.1 + 1 < n := by have := T.hn; omega
      have hhs := hline_le hm hs
      have hht := hline_le hm ht
      have hhu := T.height_eq_edgeLine hm hmlo hmhi
      rw [T.edgeLine_apply] at hhs hht hhu
      have h1 : 0 ≤ u - s := sub_nonneg.mpr hu.1
      have h2 : 0 ≤ t - u := sub_nonneg.mpr hu.2
      nlinarith
    · exact T.visible_self hs
    · rw [visible_comm, T.visible_iff_cross_le hts]
      refine ⟨ht, hs, fun u hu ↦ ?_⟩
      have hu_dom : u ∈ T.domain := T.mem_domain_iff.mpr
        ⟨le_trans (T.mem_domain_iff.mp ht).1 hu.1, le_trans hu.2 (T.mem_domain_iff.mp hs).2⟩
      obtain ⟨m, hmlo, hmhi⟩ := T.exists_edge_of_mem_domain hu_dom
      have hm : m.1 + 1 < n := by have := T.hn; omega
      have hhs := hline_le hm hs
      have hht := hline_le hm ht
      have hhu := T.height_eq_edgeLine hm hmlo hmhi
      rw [T.edgeLine_apply] at hhs hht hhu
      have h1 : 0 ≤ u - t := sub_nonneg.mpr hu.1
      have h2 : 0 ≤ s - u := sub_nonneg.mpr hu.2
      nlinarith
  exact ⟨hntc, hvis⟩

/-! ### Example 1 Explicit Construction (`2 ≤ m < n`) -/

private noncomputable def exEps (n : ℕ) : ℝ := 1 / (10 * (n : ℝ) ^ 2)

private def exHeight (m k : ℕ) : ℝ :=
  if k < m then ((m - k : ℕ) : ℝ) ^ 2
  else 2 * (m : ℝ) ^ 2 + ((k - m : ℕ) : ℝ) * (4 * (m : ℝ) ^ 2) + ((k - m : ℕ) : ℝ) ^ 2

private theorem exEps_pos {n : ℕ} (hn : 3 ≤ n) : 0 < exEps n := by
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold exEps; positivity

private theorem exEps_mul_n_le {n : ℕ} (hn : 3 ≤ n) : exEps n * (n : ℝ) ≤ 1 / 30 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have heq : exEps n * (n : ℝ) = 1 / (10 * (n : ℝ)) := by
    unfold exEps; field_simp [ne_of_gt hn_pos]
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem exHeight_lt {m k : ℕ} (hk : k < m) : exHeight m k = ((m - k : ℕ) : ℝ) ^ 2 := by
  simp [exHeight, hk]

private theorem exHeight_ge {m k : ℕ} (hk : m ≤ k) :
    exHeight m k = 2 * (m : ℝ) ^ 2 + ((k - m : ℕ) : ℝ) * (4 * (m : ℝ) ^ 2) +
      ((k - m : ℕ) : ℝ) ^ 2 := by
  simp [exHeight, not_lt.mpr hk]

private theorem exHeight_diff_lt {m k : ℕ} (hk : k + 1 < m) :
    exHeight m (k + 1) - exHeight m k = -(2 * ((m - k : ℕ) : ℝ) - 1) := by
  rw [exHeight_lt hk, exHeight_lt (by omega)]
  have h1 : ((m - (k + 1) : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - (k + 1) + 1 = m - k)
  have hsub : ((m - (k + 1) : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - 1 := by linarith
  rw [hsub]; ring

private theorem exHeight_diff_mid {m : ℕ} (hm : 2 ≤ m) :
    exHeight m m - exHeight m (m - 1) = 2 * (m : ℝ) ^ 2 - 1 := by
  rw [exHeight_ge le_rfl, exHeight_lt (by omega)]
  have h1 : m - (m - 1) = 1 := by omega
  simp [h1]

private theorem exHeight_diff_ge {m k : ℕ} (hk : m ≤ k) :
    exHeight m (k + 1) - exHeight m k = 4 * (m : ℝ) ^ 2 + 2 * ((k - m : ℕ) : ℝ) + 1 := by
  rw [exHeight_ge (by omega), exHeight_ge hk]
  have hsub : ((k + 1 - m : ℕ) : ℝ) = ((k - m : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : k + 1 - m = k - m + 1)
  rw [hsub]; ring

private noncomputable def exTerrain (m n : ℕ) (hm : 2 ≤ m) (hmn : m < n) : Terrain n where
  vertices k := mkPoint (exEps n * (k.1 : ℝ)) (exHeight m k.1)
  hn := by omega
  strictMono_x := by
    intro a b hab
    have hε := exEps_pos (by omega : 3 ≤ n)
    have hlt : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
    change (mkPoint (exEps n * (a.1 : ℝ)) (exHeight m a.1)) 0 <
      (mkPoint (exEps n * (b.1 : ℝ)) (exHeight m b.1)) 0
    rw [mkPoint_zero, mkPoint_zero]
    nlinarith

private def exP (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ k.1 < m

private theorem mem_exP {m n k : ℕ} (hk : k < m) (hmn : m < n) :
    (⟨k, by omega⟩ : Fin n) ∈ exP m n :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩

private theorem exP_card {m n : ℕ} (hmn : m < n) : (exP m n).card = m := by
  have hbij : (exP m n).card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  simpa using hbij

private theorem exTerrain_x {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (k : Fin n) :
    (exTerrain m n hm hmn).x k = exEps n * (k.1 : ℝ) := by
  rw [← Terrain.vertex_zero_eq_x]
  exact mkPoint_zero _ _

private theorem exTerrain_y {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (k : Fin n) :
    (exTerrain m n hm hmn).y k = exHeight m k.1 := by
  rw [← Terrain.vertex_one_eq_y]
  exact mkPoint_one _ _

private theorem exTerrain_edgeSlope {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (k : ℕ) (hk : k + 1 < n) :
    (exTerrain m n hm hmn).edgeSlope k hk = (exHeight m (k + 1) - exHeight m k) / exEps n := by
  rw [Terrain.edgeSlope_eq, exTerrain_x, exTerrain_x, exTerrain_y, exTerrain_y]
  have hdx : exEps n * ((k + 1 : ℕ) : ℝ) - exEps n * (k : ℝ) = exEps n := by push_cast; ring
  rw [hdx]

private theorem exTerrain_convex {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (exTerrain m n hm hmn).NoThreeCollinear ∧
      ∀ s ∈ (exTerrain m n hm hmn).domain, ∀ t ∈ (exTerrain m n hm hmn).domain,
        (exTerrain m n hm hmn).Visible s t := by
  apply strictly_convex_props
  intro k hk
  have hε := exEps_pos (by omega : 3 ≤ n)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [exTerrain_edgeSlope, exTerrain_edgeSlope]
  refine div_lt_div_of_pos_right ?_ hε
  by_cases h1 : k + 2 < m
  · rw [exHeight_diff_lt (by omega), exHeight_diff_lt h1]
    have : ((m - (k + 1) : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - (k + 1) + 1 = m - k)
    linarith
  · by_cases h2 : k + 1 < m
    · have hk1 : k + 1 = m - 1 := by omega
      have hk2 : k + 2 = m := by omega
      rw [exHeight_diff_lt h2, show k + 1 + 1 = m by omega, hk1, exHeight_diff_mid hm]
      have : (2 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - k)
      nlinarith
    · by_cases h3 : k < m
      · have hk0 : k = m - 1 := by omega
        have hk1 : k + 1 = m := by omega
        rw [show k + 1 + 1 = m + 1 by omega, hk1, hk0, exHeight_diff_mid hm,
          exHeight_diff_ge le_rfl]
        simp only [Nat.sub_self, Nat.cast_zero]; nlinarith
      · rw [exHeight_diff_ge (by omega), exHeight_diff_ge (by omega)]
        have : ((k + 1 - m : ℕ) : ℝ) = ((k - m : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : k + 1 - m = k - m + 1)
        linarith

private noncomputable def exBisDiff {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (i j : Fin n) (t : ℝ) : ℝ :=
  dist ((exTerrain m n hm hmn).point t) ((exTerrain m n hm hmn).vertices i) ^ 2 -
    dist ((exTerrain m n hm hmn).point t) ((exTerrain m n hm hmn).vertices j) ^ 2

private theorem exBisDiff_eq {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (i j : Fin n) (t : ℝ) :
    exBisDiff hm hmn i j t =
      ((exTerrain m n hm hmn).x j - (exTerrain m n hm hmn).x i) *
        (2 * t - (exTerrain m n hm hmn).x i - (exTerrain m n hm hmn).x j) -
      ((exTerrain m n hm hmn).y i - (exTerrain m n hm hmn).y j) *
        (2 * (exTerrain m n hm hmn).height t -
          ((exTerrain m n hm hmn).y i + (exTerrain m n hm hmn).y j)) := by
  unfold exBisDiff
  rw [Terrain.dist_point_vertex_sq, Terrain.dist_point_vertex_sq]
  ring

private theorem exBisDiff_lt_iff {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) (i j : Fin n) (t : ℝ) :
    exBisDiff hm hmn i j t < 0 ↔
      dist ((exTerrain m n hm hmn).vertices i) ((exTerrain m n hm hmn).point t) <
        dist ((exTerrain m n hm hmn).vertices j) ((exTerrain m n hm hmn).point t) := by
  unfold exBisDiff
  rw [dist_comm ((exTerrain m n hm hmn).vertices i),
    dist_comm ((exTerrain m n hm hmn).vertices j)]
  have h1 : 0 ≤ dist ((exTerrain m n hm hmn).point t) ((exTerrain m n hm hmn).vertices i) :=
    dist_nonneg
  have h2 : 0 ≤ dist ((exTerrain m n hm hmn).point t) ((exTerrain m n hm hmn).vertices j) :=
    dist_nonneg
  constructor <;> intro h <;> nlinarith

private theorem exTerrain_x_term_small {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (i j : Fin n) {t : ℝ} (ht : t ∈ (exTerrain m n hm hmn).domain) :
    |((exTerrain m n hm hmn).x j - (exTerrain m n hm hmn).x i) *
      (2 * t - (exTerrain m n hm hmn).x i - (exTerrain m n hm hmn).x j)| < 1 / 100 := by
  set T := exTerrain m n hm hmn
  have hε := exEps_pos (by omega : 3 ≤ n)
  have hεn := exEps_mul_n_le (by omega : 3 ≤ n)
  rw [T.mem_domain_iff, T.xMin_eq, T.xMax_eq, exTerrain_x, exTerrain_x] at ht
  have h1 : 0 ≤ T.x i ∧ T.x i ≤ exEps n * (n : ℝ) := by
    rw [exTerrain_x]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt i.2)
      (le_of_lt hε)⟩
  have h2 : 0 ≤ T.x j ∧ T.x j ≤ exEps n * (n : ℝ) := by
    rw [exTerrain_x]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt j.2)
      (le_of_lt hε)⟩
  have ht0 : 0 ≤ t := by simpa [firstIdx_val] using ht.1
  have htn : t ≤ exEps n * (n : ℝ) := by
    have hle : ((T.lastIdx.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt T.lastIdx.2
    exact le_trans ht.2 (mul_le_mul_of_nonneg_left hle (le_of_lt hε))
  have ha1 : |T.x j - T.x i| ≤ exEps n * (n : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha2 : |2 * t - T.x i - T.x j| ≤ 2 * (exEps n * (n : ℝ)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul]
  calc |T.x j - T.x i| * |2 * t - T.x i - T.x j|
      ≤ (exEps n * (n : ℝ)) * (2 * (exEps n * (n : ℝ))) :=
        mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
    _ ≤ (1 / 30) * (2 * (1 / 30)) := by nlinarith
    _ < 1 / 100 := by norm_num

private theorem exTerrain_y_gap {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {i j : Fin n} (hi : i ∈ exP m n) (hj : j ∈ exP m n) (hij : i < j) :
    3 ≤ (exTerrain m n hm hmn).y i - (exTerrain m n hm hmn).y j := by
  have hi' : i.1 < m := (Finset.mem_filter.mp hi).2
  have hj' : j.1 < m := (Finset.mem_filter.mp hj).2
  rw [exTerrain_y, exTerrain_y, exHeight_lt hi', exHeight_lt hj']
  have ha : ((m - j.1 : ℕ) : ℝ) + 1 ≤ ((m - i.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - j.1 + 1 ≤ m - i.1)
  have hb : (1 : ℝ) ≤ ((m - j.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - j.1)
  nlinarith

private theorem exBisDiff_sign_of_height {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {i j : Fin n} (hi : i ∈ exP m n) (hj : j ∈ exP m n) (hij : i < j)
    {t : ℝ} (ht : t ∈ (exTerrain m n hm hmn).domain) :
    ((exTerrain m n hm hmn).height t <
        ((exTerrain m n hm hmn).y i + (exTerrain m n hm hmn).y j) / 2 - 1 / 2 →
      0 < exBisDiff hm hmn i j t) ∧
    (((exTerrain m n hm hmn).y i + (exTerrain m n hm hmn).y j) / 2 + 1 / 2 <
        (exTerrain m n hm hmn).height t →
      exBisDiff hm hmn i j t < 0) := by
  have hgap := exTerrain_y_gap hm hmn hi hj hij
  have hsm := abs_lt.mp (exTerrain_x_term_small hm hmn i j ht)
  rw [exBisDiff_eq]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private theorem exBisDiff_mono_edge {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {i j : Fin n} (hi : i ∈ exP m n) (hj : j ∈ exP m n) (hij : i < j)
    (k : ℕ) (hk : k + 1 < n) :
    (k + 1 < m → ∀ s t, (exTerrain m n hm hmn).x ⟨k, by omega⟩ ≤ s → s < t →
      t ≤ (exTerrain m n hm hmn).x ⟨k + 1, hk⟩ →
      exBisDiff hm hmn i j s < exBisDiff hm hmn i j t) ∧
    (m - 1 ≤ k → ∀ s t, (exTerrain m n hm hmn).x ⟨k, by omega⟩ ≤ s → s < t →
      t ≤ (exTerrain m n hm hmn).x ⟨k + 1, hk⟩ →
      exBisDiff hm hmn i j t < exBisDiff hm hmn i j s) := by
  set T := exTerrain m n hm hmn
  have hε := exEps_pos (by omega : 3 ≤ n)
  have hεn := exEps_mul_n_le (by omega : 3 ≤ n)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hgap : 3 ≤ T.y i - T.y j := exTerrain_y_gap hm hmn hi hj hij
  have hdx_le : T.x j - T.x i ≤ 1 / 30 := by
    rw [exTerrain_x, exTerrain_x]
    have hjr : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt j.2
    have hir : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdx_pos : 0 < T.x j - T.x i := sub_pos.mpr (T.x_strictMono hij)
  have hdiff : ∀ s t, T.x ⟨k, by omega⟩ ≤ s → t ≤ T.x ⟨k + 1, hk⟩ →
      s ≤ T.x ⟨k + 1, hk⟩ → T.x ⟨k, by omega⟩ ≤ t →
      exBisDiff hm hmn i j t - exBisDiff hm hmn i j s =
        2 * ((T.x j - T.x i) - (T.y i - T.y j) * T.edgeSlope k hk) * (t - s) := by
    intro s t hs1 ht2 hs2 ht1
    rw [exBisDiff_eq, exBisDiff_eq, T.height_eq_edgeLine hk hs1 hs2,
      T.height_eq_edgeLine hk ht1 ht2, T.edgeLine_apply, T.edgeLine_apply]
    ring
  constructor
  · intro hkm s t hs1 hst ht2
    have hhd := hdiff s t hs1 ht2 (le_of_lt (lt_of_lt_of_le hst ht2))
      (le_trans hs1 (le_of_lt hst))
    rw [exTerrain_edgeSlope, exHeight_diff_lt hkm, neg_div] at hhd
    have hmk : (2 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - k)
    have hpos : 0 < (2 * ((m - k : ℕ) : ℝ) - 1) / exEps n := div_pos (by linarith) hε
    have hcoeff :
        0 < T.x j - T.x i - (T.y i - T.y j) * -((2 * ((m - k : ℕ) : ℝ) - 1) / exEps n) := by
      nlinarith
    have hts : 0 < t - s := sub_pos.mpr hst
    have : 0 < exBisDiff hm hmn i j t - exBisDiff hm hmn i j s := by rw [hhd]; nlinarith
    linarith
  · intro hkm s t hs1 hst ht2
    have hhd := hdiff s t hs1 ht2 (le_of_lt (lt_of_lt_of_le hst ht2))
      (le_trans hs1 (le_of_lt hst))
    have hdy_ge : 7 ≤ exHeight m (k + 1) - exHeight m k := by
      by_cases heq : k = m - 1
      · rw [heq, Nat.sub_add_cancel (by omega), exHeight_diff_mid hm]; nlinarith
      · rw [exHeight_diff_ge (by omega)]
        have : (0 : ℝ) ≤ ((k - m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hsl_ge : 7 / exEps n ≤ T.edgeSlope k hk := by
      rw [exTerrain_edgeSlope]; exact div_le_div_of_nonneg_right hdy_ge (le_of_lt hε)
    have hε_le : exEps n ≤ 1 / 90 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      unfold exEps; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h7ε : (630 : ℝ) ≤ 7 / exEps n := by rw [le_div_iff₀ hε]; nlinarith
    have hcoeff : T.x j - T.x i - (T.y i - T.y j) * T.edgeSlope k hk < 0 := by nlinarith
    have hts : 0 < t - s := sub_pos.mpr hst
    have : exBisDiff hm hmn i j t - exBisDiff hm hmn i j s < 0 := by rw [hhd]; nlinarith
    linarith

private theorem exTerrain_generalPosition {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (exTerrain m n hm hmn).GeneralPosition (exP m n) := by
  set T := exTerrain m n hm hmn
  rw [T.generalPosition_iff, T.noEdgeOnBisector_iff, T.noTripleEquidistant_iff]
  refine ⟨(exTerrain_convex hm hmn).1, ?_, ?_⟩
  · intro k i hi j hj hij hsub
    suffices hord : ∀ {a b : Fin n}, a ∈ exP m n → b ∈ exP m n → a < b →
        ¬ (T.edge k.1 (by have := T.hn; omega) ⊆
          (AffineSubspace.perpBisector (T.vertices a) (T.vertices b) : Set Point2D)) by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hord hi hj hlt hsub
      · exact hord hj hi hgt (by rwa [AffineSubspace.perpBisector_comm] at hsub)
    intro a b ha hb hab hs
    have hk : k.1 + 1 < n := by have := T.hn; omega
    have hlt_x : T.x ⟨k.1, by omega⟩ < T.x ⟨k.1 + 1, hk⟩ :=
      T.x_strictMono (show (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, hk⟩ by simp)
    have h0 : T.point (T.x ⟨k.1, by omega⟩) ∈
        (AffineSubspace.perpBisector (T.vertices a) (T.vertices b) : Set Point2D) :=
      hs (by rw [T.edge_eq_image_point k.1 hk]; exact ⟨_, ⟨le_rfl, le_of_lt hlt_x⟩, rfl⟩)
    have h1 : T.point (T.x ⟨k.1 + 1, hk⟩) ∈
        (AffineSubspace.perpBisector (T.vertices a) (T.vertices b) : Set Point2D) :=
      hs (by rw [T.edge_eq_image_point k.1 hk]; exact ⟨_, ⟨le_of_lt hlt_x, le_rfl⟩, rfl⟩)
    have hg0 : exBisDiff hm hmn a b (T.x ⟨k.1, by omega⟩) = 0 := by
      have := (T.point_mem_perpBisector_iff _ a b).mp h0
      unfold exBisDiff; rw [T.dist_point_vertex_sq, T.dist_point_vertex_sq]; linarith
    have hg1 : exBisDiff hm hmn a b (T.x ⟨k.1 + 1, hk⟩) = 0 := by
      have := (T.point_mem_perpBisector_iff _ a b).mp h1
      unfold exBisDiff; rw [T.dist_point_vertex_sq, T.dist_point_vertex_sq]; linarith
    by_cases hkm : k.1 + 1 < m
    · linarith [(exBisDiff_mono_edge hm hmn ha hb hab k.1 hk).1 hkm _ _ le_rfl hlt_x le_rfl]
    · linarith [(exBisDiff_mono_edge hm hmn ha hb hab k.1 hk).2 (by omega) _ _ le_rfl hlt_x le_rfl]
  · intro t ht i hi j hj l hl hij hjl hil ⟨hd1, hd2⟩
    have hord : ∀ {a b c : Fin n}, a ∈ exP m n → b ∈ exP m n → c ∈ exP m n → a < b → b < c →
        dist (T.point t) (T.vertices a) = dist (T.point t) (T.vertices b) →
        dist (T.point t) (T.vertices b) = dist (T.point t) (T.vertices c) → False := by
      intro a b c ha hb hc hab hbc he1 he2
      have hg1 : exBisDiff hm hmn a b t = 0 := by unfold exBisDiff; rw [he1, sub_self]
      have hg2 : exBisDiff hm hmn b c t = 0 := by unfold exBisDiff; rw [he2, sub_self]
      have hsm1 := abs_lt.mp (exTerrain_x_term_small hm hmn a b ht)
      have hsm2 := abs_lt.mp (exTerrain_x_term_small hm hmn b c ht)
      have hgap1 := exTerrain_y_gap hm hmn ha hb hab
      have hgap2 := exTerrain_y_gap hm hmn hb hc hbc
      rw [exBisDiff_eq] at hg1 hg2
      have hlo1 : (T.y a + T.y b) - 1 / 100 < 2 * T.height t := by nlinarith
      have hhi2 : 2 * T.height t < (T.y b + T.y c) + 1 / 100 := by nlinarith
      linarith
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
      rcases lt_or_gt_of_ne hjl with h2 | h2 <;>
      rcases lt_or_gt_of_ne hil with h3 | h3
    · exact hord hi hj hl h1 h2 hd1 hd2
    · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
    · exact hord hi hl hj h3 h2 (hd1.trans hd2) hd2.symm
    · exact hord hl hi hj h3 h1 (hd1.trans hd2).symm hd1
    · exact hord hj hi hl h1 h3 hd1.symm (hd1.trans hd2)
    · exact hord hj hl hi h2 h3 hd2 (hd1.trans hd2).symm
    · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
    · exact hord hl hj hi h2 h1 hd2.symm hd1.symm

private theorem exTerrain_chain_owner {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : t ∈ (exTerrain m n hm hmn).domain) (idx : Fin n) (hidxP : idx ∈ exP m n)
    (hL : ∀ s : Fin (m - 1), s.1 < idx.1 →
      0 < exBisDiff hm hmn ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩ t)
    (hR : ∀ s : Fin (m - 1), idx.1 ≤ s.1 →
      exBisDiff hm hmn ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩ t < 0) :
    (exTerrain m n hm hmn).vorVisOwner (exP m n) t = some idx := by
  set T := exTerrain m n hm hmn
  have hvis := (exTerrain_convex hm hmn).2
  rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
  refine ⟨hidxP, hvis _ (T.x_mem_domain _) t ht, fun j hjP hji _ ↦ ?_⟩
  have hj_lt : j.1 < m := (Finset.mem_filter.mp hjP).2
  have hidx_lt : idx.1 < m := (Finset.mem_filter.mp hidxP).2
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · suffices ∀ d : ℕ, (hd : j.1 + d ≤ idx.1) → 0 < d →
        dist (T.vertices ⟨j.1 + d, by omega⟩) (T.point t) <
          dist (T.vertices j) (T.point t) by
      have h1 := this (idx.1 - j.1) (by omega) (by omega)
      have heq : (⟨j.1 + (idx.1 - j.1), by omega⟩ : Fin n) = idx := by ext; simp; omega
      rwa [heq] at h1
    intro d
    induction d with
    | zero => intro _ h0; omega
    | succ d ih =>
      intro hd _
      have hstep : dist (T.vertices ⟨j.1 + d + 1, by omega⟩) (T.point t) <
          dist (T.vertices ⟨j.1 + d, by omega⟩) (T.point t) := by
        have hg := hL ⟨j.1 + d, by omega⟩ (by simp; omega)
        have hg' : exBisDiff hm hmn ⟨j.1 + d + 1, by omega⟩ ⟨j.1 + d, by omega⟩ t < 0 := by
          unfold exBisDiff at hg ⊢; linarith
        exact (exBisDiff_lt_iff hm hmn _ _ t).mp hg'
      by_cases hd0 : d = 0
      · subst hd0; simpa using hstep
      · exact lt_trans hstep (ih (by omega) (by omega))
  · suffices ∀ d : ℕ, (hd : idx.1 + d ≤ j.1) → 0 < d →
        dist (T.vertices idx) (T.point t) <
          dist (T.vertices ⟨idx.1 + d, by omega⟩) (T.point t) by
      have h1 := this (j.1 - idx.1) (by omega) (by omega)
      have heq : (⟨idx.1 + (j.1 - idx.1), by omega⟩ : Fin n) = j := by ext; simp; omega
      rwa [heq] at h1
    intro d
    induction d with
    | zero => intro _ h0; omega
    | succ d ih =>
      intro hd _
      have hstep : dist (T.vertices ⟨idx.1 + d, by omega⟩) (T.point t) <
          dist (T.vertices ⟨idx.1 + d + 1, by omega⟩) (T.point t) :=
        (exBisDiff_lt_iff hm hmn _ _ t).mp (hR ⟨idx.1 + d, by omega⟩ (by simp))
      by_cases hd0 : d = 0
      · subst hd0; simpa using hstep
      · exact lt_trans (ih (by omega) (by omega)) hstep

private theorem exTerrain_tail_owner {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {t : ℝ} (hlo : (exTerrain m n hm hmn).x ⟨m, by omega⟩ ≤ t)
    (hhi : t ≤ (exTerrain m n hm hmn).xMax) :
    (exTerrain m n hm hmn).vorVisOwner (exP m n) t = some ⟨0, by omega⟩ := by
  set T := exTerrain m n hm hmn
  have hε := exEps_pos (by omega : 3 ≤ n)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) hlo, hhi⟩
  have hh_ge : 2 * (m : ℝ) ^ 2 ≤ T.height t := by
    rcases eq_or_lt_of_le hlo with rfl | hlt_m
    · rw [T.height_vertex, exTerrain_y, exHeight_ge le_rfl]
      simp only [Nat.sub_self, Nat.cast_zero]; linarith
    · obtain ⟨k, hklo, hkhi⟩ := T.exists_edge_of_mem_domain ht_dom
      have hk : k.1 + 1 < n := by have := T.hn; omega
      have hkm : m ≤ k.1 := by
        by_contra hlt
        have hxle : T.x ⟨k.1 + 1, hk⟩ ≤ T.x ⟨m, by omega⟩ :=
          T.x_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith
      rw [T.height_eq_edgeLine hk hklo hkhi, T.edgeLine_apply]
      have hsl : 0 < T.edgeSlope k.1 hk := by
        rw [exTerrain_edgeSlope, exHeight_diff_ge hkm]
        have : (0 : ℝ) ≤ ((k.1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
        exact div_pos (by nlinarith) hε
      have hyk : 2 * (m : ℝ) ^ 2 ≤ T.y ⟨k.1, by omega⟩ := by
        rw [exTerrain_y, exHeight_ge hkm]
        have : (0 : ℝ) ≤ ((k.1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      nlinarith
  refine exTerrain_chain_owner hm hmn ht_dom ⟨0, by omega⟩ (mem_exP (by omega) hmn)
    (fun s hs ↦ by simp at hs)
    (fun s _ ↦ (exBisDiff_sign_of_height hm hmn (mem_exP (by omega) hmn)
      (mem_exP (by omega) hmn) (Fin.mk_lt_mk.mpr (by omega)) ht_dom).2 ?_)
  rw [exTerrain_y, exTerrain_y, exHeight_lt (show s.1 < m by omega),
    exHeight_lt (show s.1 + 1 < m by omega)]
  have h1 : ((m - s.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m s.1
  have h2 : ((m - (s.1 + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (s.1 + 1)
  have h3 : (0 : ℝ) ≤ ((m - s.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ ((m - (s.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem exTerrain_roots {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    ∃ (qR uR : Fin (m - 1) → ℝ),
      (∀ r, qR r ∈ Set.Ioo ((exTerrain m n hm hmn).x ⟨r.1, by omega⟩)
          ((exTerrain m n hm hmn).x ⟨r.1 + 1, by omega⟩) ∧
        exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (qR r) = 0) ∧
      (∀ r, uR r ∈ Set.Ioo ((exTerrain m n hm hmn).x ⟨m - 1, by omega⟩)
          ((exTerrain m n hm hmn).x ⟨m, by omega⟩) ∧
        exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (uR r) = 0) ∧
      StrictAnti uR := by
  set T := exTerrain m n hm hmn
  have hε := exEps_pos (by omega : 3 ≤ n)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hq_ex : ∀ r : Fin (m - 1),
      ∃ q ∈ Set.Ioo (T.x ⟨r.1, by omega⟩) (T.x ⟨r.1 + 1, by omega⟩),
        exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ q = 0 := by
    intro r
    set a := T.x ⟨r.1, by omega⟩
    set b := T.x ⟨r.1 + 1, by omega⟩
    have hab : a < b := T.x_strictMono (show (⟨r.1, by omega⟩ : Fin n) < ⟨r.1 + 1, by omega⟩
      by simp)
    have hcont : Continuous (exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩) :=
      ((T.point_continuous.dist continuous_const).pow 2).sub
        ((T.point_continuous.dist continuous_const).pow 2)
    have hga : exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ a < 0 := by
      rw [exBisDiff_lt_iff, T.point_vertex, dist_self]
      refine dist_pos.mpr fun h ↦ ?_
      have h0 := congrArg (fun p : Point2D ↦ p 0) h
      rw [T.vertex_zero_eq_x, T.vertex_zero_eq_x] at h0
      have hinj := congrArg Fin.val (T.x_injective h0)
      simp at hinj
    have hgb : 0 < exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ b := by
      have hlt : exBisDiff hm hmn ⟨r.1 + 1, by omega⟩ ⟨r.1, by omega⟩ b < 0 := by
        rw [exBisDiff_lt_iff, T.point_vertex, dist_self]
        refine dist_pos.mpr fun h ↦ ?_
        have h0 := congrArg (fun p : Point2D ↦ p 0) h
        rw [T.vertex_zero_eq_x, T.vertex_zero_eq_x] at h0
        have hinj := congrArg Fin.val (T.x_injective h0)
        simp at hinj
      unfold exBisDiff at hlt ⊢; linarith
    obtain ⟨q, hq_icc, hq0⟩ := intermediate_value_Icc (le_of_lt hab) hcont.continuousOn
      ⟨le_of_lt hga, le_of_lt hgb⟩
    exact ⟨q, ⟨lt_of_le_of_ne hq_icc.1 fun h ↦ by linarith [h ▸ hq0],
      lt_of_le_of_ne hq_icc.2 fun h ↦ by linarith [h ▸ hq0]⟩, hq0⟩
  choose qR hqR_mem hqR_zero using hq_ex
  have hu_ex : ∀ r : Fin (m - 1),
      ∃ u ∈ Set.Ioo (T.x ⟨m - 1, by omega⟩) (T.x ⟨m, by omega⟩),
        exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ u = 0 := by
    intro r
    set a := T.x ⟨m - 1, by omega⟩
    set b := T.x ⟨m, by omega⟩
    have hab : a < b := T.x_strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hcont : Continuous (exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩) :=
      ((T.point_continuous.dist continuous_const).pow 2).sub
        ((T.point_continuous.dist continuous_const).pow 2)
    have hrP : (⟨r.1, by omega⟩ : Fin n) ∈ exP m n := mem_exP (by omega) hmn
    have hr1P : (⟨r.1 + 1, by omega⟩ : Fin n) ∈ exP m n := mem_exP (by omega) hmn
    have hga : 0 < exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ a := by
      apply (exBisDiff_sign_of_height hm hmn hrP hr1P (Fin.mk_lt_mk.mpr (by omega))
        (T.x_mem_domain _)).1
      rw [T.height_vertex, exTerrain_y, exTerrain_y, exTerrain_y,
        exHeight_lt (show m - 1 < m by omega),
        exHeight_lt (show r.1 < m by omega), exHeight_lt (show r.1 + 1 < m by omega)]
      have h1 : m - (m - 1) = 1 := by omega
      have h2 : (2 : ℝ) ≤ ((m - r.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - r.1)
      have h3 : (1 : ℝ) ≤ ((m - (r.1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m - (r.1 + 1))
      simp only [h1, Nat.cast_one]; nlinarith
    have hgb : exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ b < 0 := by
      apply (exBisDiff_sign_of_height hm hmn hrP hr1P (Fin.mk_lt_mk.mpr (by omega))
        (T.x_mem_domain _)).2
      rw [T.height_vertex, exTerrain_y, exTerrain_y, exTerrain_y, exHeight_ge le_rfl,
        exHeight_lt (show r.1 < m by omega), exHeight_lt (show r.1 + 1 < m by omega)]
      have h1 : ((m - r.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m r.1
      have h2 : ((m - (r.1 + 1) : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have h2' : ((m - (r.1 + 1) : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast (by omega : m - (r.1 + 1) + 1 ≤ m)
        linarith
      have h3 : (0 : ℝ) ≤ ((m - r.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((m - (r.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Nat.sub_self, Nat.cast_zero]; nlinarith
    obtain ⟨u, hu_icc, hu0⟩ := intermediate_value_Icc' (le_of_lt hab) hcont.continuousOn
      ⟨le_of_lt hgb, le_of_lt hga⟩
    exact ⟨u, ⟨lt_of_le_of_ne hu_icc.1 fun h ↦ by linarith [h ▸ hu0],
      lt_of_le_of_ne hu_icc.2 fun h ↦ by linarith [h ▸ hu0]⟩, hu0⟩
  choose uR huR_mem huR_zero using hu_ex
  have huR_anti : StrictAnti uR := by
    intro r₁ r₂ hlt
    have hdom1 : uR r₁ ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt (huR_mem r₁).1),
        le_trans (le_of_lt (huR_mem r₁).2) (T.x_le_xMax _)⟩
    have hdom2 : uR r₂ ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) (le_of_lt (huR_mem r₂).1),
        le_trans (le_of_lt (huR_mem r₂).2) (T.x_le_xMax _)⟩
    have hh1 : (T.y ⟨r₁.1, by omega⟩ + T.y ⟨r₁.1 + 1, by omega⟩) / 2 - 1 / 100 <
        T.height (uR r₁) := by
      have h0 := huR_zero r₁
      rw [exBisDiff_eq] at h0
      have hsm := abs_lt.mp (exTerrain_x_term_small hm hmn ⟨r₁.1, by omega⟩ ⟨r₁.1 + 1, by omega⟩
        hdom1)
      have hgap : 3 ≤ T.y ⟨r₁.1, by omega⟩ - T.y ⟨r₁.1 + 1, by omega⟩ :=
        exTerrain_y_gap hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
          (Fin.mk_lt_mk.mpr (by omega))
      nlinarith
    have hh2 : T.height (uR r₂) <
        (T.y ⟨r₂.1, by omega⟩ + T.y ⟨r₂.1 + 1, by omega⟩) / 2 + 1 / 100 := by
      have h0 := huR_zero r₂
      rw [exBisDiff_eq] at h0
      have hsm := abs_lt.mp (exTerrain_x_term_small hm hmn ⟨r₂.1, by omega⟩ ⟨r₂.1 + 1, by omega⟩
        hdom2)
      have hgap : 3 ≤ T.y ⟨r₂.1, by omega⟩ - T.y ⟨r₂.1 + 1, by omega⟩ :=
        exTerrain_y_gap hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
          (Fin.mk_lt_mk.mpr (by omega))
      nlinarith
    have hM : (T.y ⟨r₂.1, by omega⟩ + T.y ⟨r₂.1 + 1, by omega⟩) / 2 + 1 <
        (T.y ⟨r₁.1, by omega⟩ + T.y ⟨r₁.1 + 1, by omega⟩) / 2 := by
      have h1 : 3 ≤ T.y ⟨r₁.1, by omega⟩ - T.y ⟨r₂.1, by omega⟩ :=
        exTerrain_y_gap hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
          (Fin.mk_lt_mk.mpr hlt)
      have h2 : 3 ≤ T.y ⟨r₁.1 + 1, by omega⟩ - T.y ⟨r₂.1 + 1, by omega⟩ :=
        exTerrain_y_gap hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
          (Fin.mk_lt_mk.mpr (by omega))
      linarith
    have hh_lt : T.height (uR r₂) < T.height (uR r₁) := by linarith
    have hk_mid : m - 1 + 1 < n := by omega
    have hidx : (⟨m - 1 + 1, hk_mid⟩ : Fin n) = ⟨m, by omega⟩ := by ext; simp; omega
    rw [T.height_eq_edgeLine hk_mid (le_of_lt (huR_mem r₂).1)
          (by rw [hidx]; exact le_of_lt (huR_mem r₂).2),
      T.height_eq_edgeLine hk_mid (le_of_lt (huR_mem r₁).1)
          (by rw [hidx]; exact le_of_lt (huR_mem r₁).2),
      T.edgeLine_apply, T.edgeLine_apply] at hh_lt
    have hsl_pos : 0 < T.edgeSlope (m - 1) hk_mid := by
      rw [exTerrain_edgeSlope, Nat.sub_add_cancel (by omega), exHeight_diff_mid hm]
      exact div_pos (by nlinarith) hε
    nlinarith
  exact ⟨qR, uR, fun r ↦ ⟨hqR_mem r, hqR_zero r⟩, fun r ↦ ⟨huR_mem r, huR_zero r⟩, huR_anti⟩

private theorem exTerrain_edge_lt_owner {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {r : Fin (m - 1)} {qr : ℝ}
    (hqr_mem : qr ∈ Set.Ioo ((exTerrain m n hm hmn).x ⟨r.1, by omega⟩)
      ((exTerrain m n hm hmn).x ⟨r.1 + 1, by omega⟩))
    (hqr_zero : exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ qr = 0)
    {t : ℝ} (hlo : (exTerrain m n hm hmn).x ⟨r.1, by omega⟩ ≤ t)
    (hhi : t ≤ (exTerrain m n hm hmn).x ⟨r.1 + 1, by omega⟩) :
    (t < qr → (exTerrain m n hm hmn).vorVisOwner (exP m n) t = some ⟨r.1, by omega⟩) ∧
    (qr < t → (exTerrain m n hm hmn).vorVisOwner (exP m n) t = some ⟨r.1 + 1, by omega⟩) := by
  set T := exTerrain m n hm hmn
  have hε := exEps_pos (by omega : 3 ≤ n)
  have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) hlo, le_trans hhi (T.x_le_xMax _)⟩
  have hht_bounds : T.y ⟨r.1 + 1, by omega⟩ ≤ T.height t ∧
      T.height t ≤ T.y ⟨r.1, by omega⟩ := by
    rw [T.height_eq_edgeLine (by omega) hlo hhi, T.edgeLine_apply]
    have hsl : T.edgeSlope r.1 (by omega) < 0 := by
      rw [exTerrain_edgeSlope, exHeight_diff_lt (by omega)]
      have : (2 : ℝ) ≤ ((m - r.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - r.1)
      exact div_neg_of_neg_of_pos (by linarith) hε
    have hr_eq : T.edgeLine r.1 (by omega) (T.x ⟨r.1 + 1, by omega⟩) =
        T.y ⟨r.1 + 1, by omega⟩ := T.edgeLine_right r.1 (by omega)
    rw [T.edgeLine_apply] at hr_eq
    exact ⟨by nlinarith, by nlinarith⟩
  have hL_lt : ∀ s : Fin (m - 1), s.1 < r.1 →
      0 < exBisDiff hm hmn ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩ t := by
    intro s hs
    apply (exBisDiff_sign_of_height hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
      (Fin.mk_lt_mk.mpr (by omega)) ht_dom).1
    have hgap : 3 ≤ T.y ⟨s.1, by omega⟩ - T.y ⟨s.1 + 1, by omega⟩ :=
      exTerrain_y_gap hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
        (Fin.mk_lt_mk.mpr (by omega))
    have hys1 : T.y ⟨r.1, by omega⟩ ≤ T.y ⟨s.1 + 1, by omega⟩ := by
      rw [exTerrain_y, exTerrain_y, exHeight_lt (show r.1 < m by omega),
        exHeight_lt (show s.1 + 1 < m by omega)]
      have : ((m - r.1 : ℕ) : ℝ) ≤ ((m - (s.1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m - r.1 ≤ m - (s.1 + 1))
      have h0 : (0 : ℝ) ≤ ((m - r.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hR_gt : ∀ s : Fin (m - 1), r.1 + 1 ≤ s.1 →
      exBisDiff hm hmn ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩ t < 0 := by
    intro s hs
    apply (exBisDiff_sign_of_height hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
      (Fin.mk_lt_mk.mpr (by omega)) ht_dom).2
    have hgap : 3 ≤ T.y ⟨s.1, by omega⟩ - T.y ⟨s.1 + 1, by omega⟩ :=
      exTerrain_y_gap hm hmn (mem_exP (by omega) hmn) (mem_exP (by omega) hmn)
        (Fin.mk_lt_mk.mpr (by omega))
    have hys : T.y ⟨s.1, by omega⟩ ≤ T.y ⟨r.1 + 1, by omega⟩ := by
      rw [exTerrain_y, exTerrain_y, exHeight_lt (show s.1 < m by omega),
        exHeight_lt (show r.1 + 1 < m by omega)]
      have : ((m - s.1 : ℕ) : ℝ) ≤ ((m - (r.1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m - s.1 ≤ m - (r.1 + 1))
      have h0 : (0 : ℝ) ≤ ((m - s.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hr_mono := (exBisDiff_mono_edge hm hmn (mem_exP (k := r.1) (by omega) hmn)
    (mem_exP (k := r.1 + 1) (by omega) hmn) (Fin.mk_lt_mk.mpr (by omega)) r.1 (by omega)).1
    (by omega)
  constructor
  · intro hlt
    refine exTerrain_chain_owner hm hmn ht_dom ⟨r.1, by omega⟩ (mem_exP (by omega) hmn)
      hL_lt fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs with heq | hgt
    · have hs_eq : s = r := Fin.ext heq.symm
      rw [hs_eq]
      linarith [hr_mono t qr hlo hlt (le_of_lt hqr_mem.2)]
    · exact hR_gt s hgt
  · intro hgt
    refine exTerrain_chain_owner hm hmn ht_dom ⟨r.1 + 1, by omega⟩ (mem_exP (by omega) hmn)
      (fun s hs ↦ ?_) hR_gt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · exact hL_lt s hlt
    · have hs_eq : s = r := Fin.ext heq
      rw [hs_eq]
      linarith [hr_mono qr t (le_of_lt hqr_mem.1) hgt hhi]

private theorem exTerrain_edge_mid_owner {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {uR : Fin (m - 1) → ℝ}
    (huR : ∀ r, uR r ∈ Set.Ioo ((exTerrain m n hm hmn).x ⟨m - 1, by omega⟩)
        ((exTerrain m n hm hmn).x ⟨m, by omega⟩) ∧
      exBisDiff hm hmn ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (uR r) = 0)
    (huR_anti : StrictAnti uR)
    {t : ℝ} (hlo : (exTerrain m n hm hmn).x ⟨m - 1, by omega⟩ ≤ t)
    (hhi : t ≤ (exTerrain m n hm hmn).x ⟨m, by omega⟩)
    (hne_u : ∀ r : Fin (m - 1), t ≠ uR r) :
    ∃ idx : Fin n, idx ∈ exP m n ∧
      (∀ s : Fin (m - 1), s.1 < idx.1 ↔ t < uR s) ∧
      (exTerrain m n hm hmn).vorVisOwner (exP m n) t = some idx := by
  set T := exTerrain m n hm hmn
  have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x _) hlo, le_trans hhi (T.x_le_xMax _)⟩
  have hk_mid : m - 1 + 1 < n := by omega
  have hidx_m : (⟨m - 1 + 1, hk_mid⟩ : Fin n) = ⟨m, by omega⟩ := by ext; simp; omega
  have hsign_u : ∀ s : Fin (m - 1),
      (t < uR s → 0 < exBisDiff hm hmn ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩ t) ∧
      (uR s < t → exBisDiff hm hmn ⟨s.1, by omega⟩ ⟨s.1 + 1, by omega⟩ t < 0) := by
    intro s
    have hdec := (exBisDiff_mono_edge hm hmn (mem_exP (k := s.1) (by omega) hmn)
      (mem_exP (k := s.1 + 1) (by omega) hmn) (Fin.mk_lt_mk.mpr (by omega)) (m - 1) hk_mid).2
      le_rfl
    constructor
    · intro hlt
      have h1 := hdec t (uR s) hlo hlt (by rw [hidx_m]; exact le_of_lt (huR s).1.2)
      linarith [(huR s).2]
    · intro hgt
      have h1 := hdec (uR s) t (le_of_lt (huR s).1.1) hgt (by rw [hidx_m]; exact hhi)
      linarith [(huR s).2]
  let S := (Finset.univ : Finset (Fin (m - 1))).filter fun s ↦ t < uR s
  have hidx_val : S.card < m := lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp; omega)
  have hiff : ∀ s : Fin (m - 1), s.1 < S.card ↔ t < uR s := by
    have hdown : ∀ a b : Fin (m - 1), a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp hb).2
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact h1
      · exact lt_trans h1 (huR_anti hlt)
    have hS_eq : S = Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < S.card := by
      by_contra hne_s
      have hnot : ¬ (S ⊆ Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < S.card) := by
        intro hsub
        apply hne_s
        refine Finset.eq_of_subset_of_card_le hsub ?_
        have hcard_f : (Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < S.card).card = S.card := by
          have hle : S.card ≤ m - 1 := by have := Finset.card_le_univ S; simpa using this
          refine (Finset.card_bij
            (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin S.card))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
              rfl⟩)).trans (by simp)
        omega
      obtain ⟨b, hbS, hb_not⟩ := Finset.not_subset.mp hnot
      have hb_ge : S.card ≤ b.1 := not_lt.mp (by simpa using hb_not)
      have hsub : (Finset.univ.filter fun a : Fin (m - 1) ↦ a.1 ≤ b.1) ⊆ S :=
        fun a ha ↦ hdown a b (Finset.mem_filter.mp ha).2 hbS
      have hcard_le := Finset.card_le_card hsub
      have hcard_init : (Finset.univ.filter fun a : Fin (m - 1) ↦ a.1 ≤ b.1).card = b.1 + 1 := by
        refine (Finset.card_bij
          (fun k hk ↦ (⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩ : Fin (b.1 + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ c _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            show j.1 ≤ b.1 by omega⟩, rfl⟩)).trans (by simp)
      omega
    intro s
    have := Finset.ext_iff.mp hS_eq s
    simpa [S] using this.symm
  refine ⟨⟨S.card, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_val⟩, hiff, ?_⟩
  refine exTerrain_chain_owner hm hmn ht_dom ⟨S.card, by omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_val⟩)
    (fun s hs ↦ (hsign_u s).1 ((hiff s).mp hs))
    (fun s hs ↦ (hsign_u s).2
      (lt_of_le_of_ne (not_lt.mp fun h ↦ not_lt_of_ge hs ((hiff s).mpr h)) (Ne.symm (hne_u s))))

private theorem exTerrain_complexity_eq {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (exTerrain m n hm hmn).vorVisComplexity (exP m n) =
      (exTerrain m n hm hmn).colVisComplexity (exP m n) + 2 * m - 2 := by
  set T := exTerrain m n hm hmn
  set P := exP m n
  have hvis := (exTerrain_convex hm hmn).2
  have hcol : T.colVisEvents P = ∅ := by
    ext q; simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨t₁, _, t₂, _, hd₁, hd₂, hne⟩ :=
      (T.isMapEvent_iff.mp (T.mem_colVisEvents_iff.mp hq)).2 1 zero_lt_one
    have hV : ∀ t ∈ T.domain, T.visibleFinset P t = P := fun t ht ↦ by
      ext i; simp only [mem_visibleFinset]
      exact ⟨And.left, fun hi ↦ ⟨hi, hvis (T.x i) (T.x_mem_domain i) t ht⟩⟩
    exact hne ((hV t₁ hd₁).trans (hV t₂ hd₂).symm)
  obtain ⟨qR, uR, hqR, huR, huR_anti⟩ := exTerrain_roots hm hmn
  have hvor_eq : T.vorVisEvents P = Set.range qR ∪ Set.range uR := by
    ext q
    constructor
    · intro hq
      by_contra hnot
      have hnotq : ∀ r : Fin (m - 1), q ≠ qR r := fun r h ↦ hnot (Or.inl ⟨r, h.symm⟩)
      have hnotu : ∀ r : Fin (m - 1), q ≠ uR r := fun r h ↦ hnot (Or.inr ⟨r, h.symm⟩)
      have hq_open := T.mem_openDomain_iff.mp
        (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).1
      have hq_dom := T.openDomain_subset_domain
        (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).1
      have hnotP : ∀ i ∈ P, q ≠ T.x i := fun i hi h ↦
        T.vertex_not_mem_vorVisEvents hi (h ▸ hq)
      rcases lt_or_ge q (T.x ⟨m - 1, by omega⟩) with hlt_m1 | hge_m1
      · obtain ⟨k, hklo, hkhi⟩ := T.exists_edge_of_mem_domain hq_dom
        have hkm : k.1 < m - 1 := by
          by_contra hge
          have : T.x ⟨m - 1, by omega⟩ ≤ T.x ⟨k.1, by have := T.hn; omega⟩ :=
            T.x_strictMono.monotone (show (⟨m - 1, _⟩ : Fin n) ≤ _ by simp [Fin.le_def]; omega)
          linarith
        let r : Fin (m - 1) := ⟨k.1, hkm⟩
        have hlo' : T.x ⟨r.1, by omega⟩ < q := lt_of_le_of_ne hklo fun h ↦
          hnotP ⟨r.1, by omega⟩ (mem_exP (by omega) hmn) h.symm
        have hhi' : q < T.x ⟨r.1 + 1, by omega⟩ := lt_of_le_of_ne hkhi fun h ↦
          hnotP ⟨r.1 + 1, by omega⟩ (mem_exP (by omega) hmn) h
        rcases lt_or_gt_of_ne (hnotq r) with hlt_qr | hgt_qr
        · set d := min (q - T.x ⟨r.1, by omega⟩) (qR r - q)
          have hd : 0 < d := lt_min (sub_pos.mpr hlo') (sub_pos.mpr hlt_qr)
          have hd1 : d ≤ q - T.x ⟨r.1, by omega⟩ := min_le_left _ _
          have hd2 : d ≤ qR r - q := min_le_right _ _
          obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ :=
            (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).2 d hd
          have h1 := (exTerrain_edge_lt_owner hm hmn (hqR r).1 (hqR r).2 (by linarith [ht₁.1])
            (le_of_lt (lt_trans ht₁.2 hhi'))).1 (lt_trans ht₁.2 hlt_qr)
          have h2 := (exTerrain_edge_lt_owner hm hmn (hqR r).1 (hqR r).2
            (le_of_lt (lt_trans hlo' ht₂.1))
            (le_of_lt (lt_trans (by linarith [ht₂.2]) (hqR r).1.2))).1 (by linarith [ht₂.2])
          exact hne (h1.trans h2.symm)
        · set d := min (q - qR r) (T.x ⟨r.1 + 1, by omega⟩ - q)
          have hd : 0 < d := lt_min (sub_pos.mpr hgt_qr) (sub_pos.mpr hhi')
          have hd1 : d ≤ q - qR r := min_le_left _ _
          have hd2 : d ≤ T.x ⟨r.1 + 1, by omega⟩ - q := min_le_right _ _
          obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ :=
            (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).2 d hd
          have h1 := (exTerrain_edge_lt_owner hm hmn (hqR r).1 (hqR r).2
            (le_of_lt (lt_trans (hqR r).1.1 (by linarith [ht₁.1])))
            (le_of_lt (lt_trans ht₁.2 hhi'))).2 (by linarith [ht₁.1])
          have h2 := (exTerrain_edge_lt_owner hm hmn (hqR r).1 (hqR r).2
            (le_of_lt (lt_trans hlo' ht₂.1)) (by linarith [ht₂.2])).2 (lt_trans hgt_qr ht₂.1)
          exact hne (h1.trans h2.symm)
      · have hgt_m1 : T.x ⟨m - 1, by omega⟩ < q := lt_of_le_of_ne hge_m1 fun h ↦
          hnotP ⟨m - 1, by omega⟩ (mem_exP (by omega) hmn) h.symm
        rcases lt_or_ge q (T.x ⟨m, by omega⟩) with hlt_m | hge_m
        · have hδu : ∃ δ > 0, ∀ r : Fin (m - 1), δ ≤ |uR r - q| := by
            have hne_f : (Finset.univ : Finset (Fin (m - 1))).Nonempty :=
              ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            refine ⟨Finset.univ.inf' hne_f fun r ↦ |uR r - q|, ?_,
              fun r ↦ Finset.inf'_le _ (Finset.mem_univ r)⟩
            change 0 < Finset.univ.inf' hne_f fun r ↦ |uR r - q|
            rw [Finset.lt_inf'_iff hne_f]
            intro r _
            exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hnotu r)))
          obtain ⟨δu, hδu, huge⟩ := hδu
          set d := min δu (min (q - T.x ⟨m - 1, by omega⟩) (T.x ⟨m, by omega⟩ - q))
          have hd : 0 < d := lt_min hδu (lt_min (sub_pos.mpr hgt_m1) (sub_pos.mpr hlt_m))
          have hd1 : d ≤ δu := min_le_left _ _
          have hd2 : d ≤ q - T.x ⟨m - 1, by omega⟩ :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hd3 : d ≤ T.x ⟨m, by omega⟩ - q :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ :=
            (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).2 d hd
          have hsame : ∀ t ∈ Set.Ioo (q - d) (q + d),
              (∀ r : Fin (m - 1), t ≠ uR r) ∧ (∀ r : Fin (m - 1), t < uR r ↔ q < uR r) := by
            intro t ht
            refine ⟨fun r heq ↦ ?_, fun r ↦ ?_⟩
            · have hge := huge r
              rw [← heq] at hge
              rcases le_total t q with h | h
              · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hge; linarith [ht.1]
              · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hge; linarith [ht.2]
            · have hge := huge r
              rcases lt_or_gt_of_ne (hnotu r) with hqu | huq
              · rw [abs_of_pos (sub_pos.mpr hqu)] at hge
                exact iff_of_true (by linarith [ht.2]) hqu
              · rw [abs_of_neg (sub_neg.mpr huq)] at hge
                exact iff_of_false (by linarith [ht.1]) (not_lt_of_gt huq)
          have ht1_in : t₁ ∈ Set.Ioo (q - d) (q + d) := ⟨ht₁.1, by linarith [ht₁.2]⟩
          have ht2_in : t₂ ∈ Set.Ioo (q - d) (q + d) := ⟨by linarith [ht₂.1], ht₂.2⟩
          obtain ⟨i1, _, h1iff, ho1⟩ := exTerrain_edge_mid_owner hm hmn huR huR_anti
            (by linarith [ht₁.1]) (le_of_lt (lt_trans ht₁.2 hlt_m)) (hsame t₁ ht1_in).1
          obtain ⟨i2, _, h2iff, ho2⟩ := exTerrain_edge_mid_owner hm hmn huR huR_anti
            (le_of_lt (lt_trans hgt_m1 ht₂.1)) (by linarith [ht₂.2]) (hsame t₂ ht2_in).1
          have hi_eq : i1 = i2 := by
            ext
            by_contra hne_val
            suffices hno : ∀ a b : Fin n, a.1 < b.1 → b.1 < m →
                (∀ s : Fin (m - 1), s.1 < a.1 ↔ s.1 < b.1) → False by
              have hiff_eq : ∀ s : Fin (m - 1), s.1 < i1.1 ↔ s.1 < i2.1 := fun s ↦
                (h1iff s).trans (((hsame t₁ ht1_in).2 s).trans
                  (((hsame t₂ ht2_in).2 s).symm.trans (h2iff s).symm))
              have hi1_lt : i1.1 < m :=
                (Finset.mem_filter.mp
                  (T.mem_voronoiViewshed_iff.mp (T.vorVisOwner_eq_some_iff.mp ho1)).1).2
              have hi2_lt : i2.1 < m :=
                (Finset.mem_filter.mp
                  (T.mem_voronoiViewshed_iff.mp (T.vorVisOwner_eq_some_iff.mp ho2)).1).2
              rcases lt_or_gt_of_ne hne_val with hlt | hgt
              · exact hno i1 i2 hlt hi2_lt hiff_eq
              · exact hno i2 i1 hgt hi1_lt fun s ↦ (hiff_eq s).symm
            intro a b hab hbm hiff_eq
            exact lt_irrefl _ ((hiff_eq ⟨a.1, by omega⟩).mpr hab)
          rw [hi_eq] at ho1
          exact hne (ho1.trans ho2.symm)
        · set d := min (q - uR ⟨0, by omega⟩) (T.xMax - q)
          have hu0_lt : uR ⟨0, by omega⟩ < q := lt_of_lt_of_le (huR ⟨0, by omega⟩).1.2 hge_m
          have hd : 0 < d := lt_min (sub_pos.mpr hu0_lt) (sub_pos.mpr hq_open.2)
          have hd1 : d ≤ q - uR ⟨0, by omega⟩ := min_le_left _ _
          have hd2 : d ≤ T.xMax - q := min_le_right _ _
          obtain ⟨t₁, ht₁, t₂, ht₂, _, _, hne⟩ :=
            (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).2 d hd
          have hown0 : ∀ t, uR ⟨0, by omega⟩ < t → t ≤ T.xMax →
              T.vorVisOwner P t = some ⟨0, by omega⟩ := by
            intro t htu htx
            rcases le_total (T.x ⟨m, by omega⟩) t with hge | hle
            · exact exTerrain_tail_owner hm hmn hge htx
            · have hall : ∀ s : Fin (m - 1), uR s < t := fun s ↦ by
                rcases eq_or_lt_of_le (Nat.zero_le s.1) with h0 | hpos
                · have hs0 : s = ⟨0, by omega⟩ := Fin.ext h0.symm
                  rwa [hs0]
                · exact lt_trans (huR_anti (show (⟨0, by omega⟩ : Fin (m - 1)) < s from hpos)) htu
              obtain ⟨idx, _, hiff, hown⟩ := exTerrain_edge_mid_owner hm hmn huR huR_anti
                (le_of_lt (lt_trans (huR ⟨0, by omega⟩).1.1 htu)) hle (fun s ↦ ne_of_gt (hall s))
              have hidx0 : idx = ⟨0, by omega⟩ := by
                ext
                by_contra hpos
                have hlt : 0 < idx.1 := Nat.pos_of_ne_zero hpos
                linarith [(hiff ⟨0, by omega⟩).mp hlt, hall ⟨0, by omega⟩]
              rwa [hidx0] at hown
          have h1 := hown0 t₁ (by linarith [ht₁.1]) (le_of_lt (lt_trans ht₁.2 hq_open.2))
          have h2 := hown0 t₂ (lt_trans hu0_lt ht₂.1) (by linarith [ht₂.2])
          exact hne (h1.trans h2.symm)
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff]
        have hmem : qR r ∈ Set.Ioo (T.x ⟨r.1, by omega⟩) (T.x ⟨r.1 + 1, by omega⟩) := (hqR r).1
        refine ⟨T.mem_openDomain_iff.mpr
            ⟨lt_of_le_of_lt (T.xMin_le_x _) hmem.1, lt_of_lt_of_le hmem.2 (T.x_le_xMax _)⟩,
          fun δ hδ ↦ ?_⟩
        set d := min (δ / 2) (min ((qR r - T.x ⟨r.1, by omega⟩) / 2)
          ((T.x ⟨r.1 + 1, by omega⟩ - qR r) / 2))
        have hd : 0 < d := lt_min (by positivity)
          (lt_min (by linarith [hmem.1]) (by linarith [hmem.2]))
        have hd1 : d ≤ δ / 2 := min_le_left _ _
        have hd2 : d ≤ (qR r - T.x ⟨r.1, by omega⟩) / 2 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hd3 : d ≤ (T.x ⟨r.1 + 1, by omega⟩ - qR r) / 2 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hLlo : T.x ⟨r.1, by omega⟩ ≤ qR r - d := by linarith
        have hLhi : qR r - d ≤ T.x ⟨r.1 + 1, by omega⟩ := by linarith [hmem.2]
        have hRlo : T.x ⟨r.1, by omega⟩ ≤ qR r + d := by linarith [hmem.1]
        have hRhi : qR r + d ≤ T.x ⟨r.1 + 1, by omega⟩ := by linarith
        refine ⟨qR r - d, ⟨by linarith, by linarith⟩, qR r + d, ⟨by linarith, by linarith⟩,
          T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) hLlo, le_trans hLhi (T.x_le_xMax _)⟩,
          T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) hRlo, le_trans hRhi (T.x_le_xMax _)⟩, ?_⟩
        have h1 := (exTerrain_edge_lt_owner hm hmn hmem (hqR r).2 hLlo hLhi).1 (by linarith)
        have h2 := (exTerrain_edge_lt_owner hm hmn hmem (hqR r).2 hRlo hRhi).2 (by linarith)
        change (exTerrain m n hm hmn).vorVisOwner (exP m n) (qR r - d) ≠
          (exTerrain m n hm hmn).vorVisOwner (exP m n) (qR r + d)
        rw [h1, h2]
        simp [Fin.ext_iff]
      · rw [T.mem_vorVisEvents_iff, T.isMapEvent_iff]
        have hmem : uR r ∈ Set.Ioo (T.x ⟨m - 1, by omega⟩) (T.x ⟨m, by omega⟩) := (huR r).1
        refine ⟨T.mem_openDomain_iff.mpr
            ⟨lt_of_le_of_lt (T.xMin_le_x _) hmem.1, lt_of_lt_of_le hmem.2 (T.x_le_xMax _)⟩,
          fun δ hδ ↦ ?_⟩
        have hδu : ∃ δ₀ > 0, ∀ s : Fin (m - 1), s ≠ r → δ₀ ≤ |uR s - uR r| := by
          set U' := (Finset.univ : Finset (Fin (m - 1))).erase r
          by_cases hne : U'.Nonempty
          · refine ⟨U'.inf' hne fun s ↦ |uR s - uR r|, ?_, fun s hs ↦
              Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)⟩
            change 0 < U'.inf' hne fun s ↦ |uR s - uR r|
            rw [Finset.lt_inf'_iff hne]
            intro s hs
            exact abs_pos.mpr (sub_ne_zero.mpr (huR_anti.injective.ne (Finset.mem_erase.mp hs).1))
          · exact ⟨1, zero_lt_one, fun s hs ↦
              absurd ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩ hne⟩
        obtain ⟨δu, hδu, huge⟩ := hδu
        set d := min (min (δ / 2) (δu / 2))
          (min ((uR r - T.x ⟨m - 1, by omega⟩) / 2) ((T.x ⟨m, by omega⟩ - uR r) / 2))
        have hd : 0 < d := lt_min (lt_min (by positivity) (by positivity))
          (lt_min (by linarith [hmem.1]) (by linarith [hmem.2]))
        have hd1 : d ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hd2 : d ≤ δu / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hd3 : d ≤ (uR r - T.x ⟨m - 1, by omega⟩) / 2 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hd4 : d ≤ (T.x ⟨m, by omega⟩ - uR r) / 2 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hLlo : T.x ⟨m - 1, by omega⟩ ≤ uR r - d := by linarith
        have hLhi : uR r - d ≤ T.x ⟨m, by omega⟩ := by linarith [hmem.2]
        have hRlo : T.x ⟨m - 1, by omega⟩ ≤ uR r + d := by linarith [hmem.1]
        have hRhi : uR r + d ≤ T.x ⟨m, by omega⟩ := by linarith
        refine ⟨uR r - d, ⟨by linarith, by linarith⟩, uR r + d, ⟨by linarith, by linarith⟩,
          T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) hLlo, le_trans hLhi (T.x_le_xMax _)⟩,
          T.mem_domain_iff.mpr ⟨le_trans (T.xMin_le_x _) hRlo, le_trans hRhi (T.x_le_xMax _)⟩, ?_⟩
        have hne_L : ∀ s : Fin (m - 1), uR r - d ≠ uR s := fun s heq ↦ by
          by_cases hsr : s = r
          · subst hsr; linarith
          · have hge := huge s hsr
            rw [← heq] at hge
            rw [show uR r - d - uR r = -d by ring, abs_neg, abs_of_pos hd] at hge
            linarith
        have hne_R : ∀ s : Fin (m - 1), uR r + d ≠ uR s := fun s heq ↦ by
          by_cases hsr : s = r
          · subst hsr; linarith
          · have hge := huge s hsr
            rw [← heq] at hge
            rw [show uR r + d - uR r = d by ring, abs_of_pos hd] at hge
            linarith
        obtain ⟨i1, _, h1iff, ho1⟩ := exTerrain_edge_mid_owner hm hmn huR huR_anti
          (by linarith) (by linarith [hmem.2]) hne_L
        obtain ⟨i2, _, h2iff, ho2⟩ := exTerrain_edge_mid_owner hm hmn huR huR_anti
          (by linarith [hmem.1]) (by linarith) hne_R
        rw [ho1, ho2]
        intro heq
        have hi_eq : i1 = i2 := Option.some.inj heq
        have hr1 : r.1 < i1.1 := (h1iff r).mpr (by linarith)
        have hr2 : ¬ r.1 < i2.1 := fun h ↦ by linarith [(h2iff r).mp h]
        exact hr2 (hi_eq ▸ hr1)
  have hqR_inj : Function.Injective qR := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : T.x ⟨a.1 + 1, by omega⟩ ≤ T.x ⟨b.1, by omega⟩ :=
        T.x_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hqR a).1.2, (hqR b).1.1]
    · have hle : T.x ⟨b.1 + 1, by omega⟩ ≤ T.x ⟨a.1, by omega⟩ :=
        T.x_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hqR b).1.2, (hqR a).1.1]
  have hdisj_qu : Disjoint (Set.range qR) (Set.range uR) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
    have hle : T.x ⟨a.1 + 1, by omega⟩ ≤ T.x ⟨m - 1, by omega⟩ :=
      T.x_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [(hqR a).1.2, (huR b).1.1]
  have hdisj_vq : Disjoint T.vertexXs (Set.range qR) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨r, rfl⟩
    obtain ⟨i, hi⟩ := T.mem_vertexXs_iff.mp hx
    have hmem := (hqR r).1
    rw [← hi] at hmem
    have h1 : r.1 < i.1 := T.x_lt_x_iff.mp hmem.1
    have h2 : i.1 < r.1 + 1 := T.x_lt_x_iff.mp hmem.2
    omega
  have hdisj_vu : Disjoint T.vertexXs (Set.range uR) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨r, rfl⟩
    obtain ⟨i, hi⟩ := T.mem_vertexXs_iff.mp hx
    have hmem := (huR r).1
    rw [← hi] at hmem
    have h1 : m - 1 < i.1 := T.x_lt_x_iff.mp hmem.1
    have h2 : i.1 < m := T.x_lt_x_iff.mp hmem.2
    omega
  rw [T.vorVisComplexity_eq, T.colVisComplexity_eq, hcol, Set.union_empty, hvor_eq,
    Set.ncard_union_eq (Disjoint.union_right hdisj_vq hdisj_vu)
      T.vertexXs_finite ((Set.finite_range qR).union (Set.finite_range uR)),
    Set.ncard_union_eq hdisj_qu (Set.finite_range qR) (Set.finite_range uR),
    Set.ncard_range_of_injective hqR_inj,
    Set.ncard_range_of_injective huR_anti.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- **Example 1 (`main.tex:418-420`):**
For every `1 ≤ m < n`, there exists a terrain `T` with `n` vertices and a set `P` of `m`
viewpoints on vertices of `T` in `GeneralPosition` such that
`k_v = k_c + 2 * m - 2`. -/
theorem example_lower_bound (m n : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ (T : Terrain n) (P : Finset (Fin n)),
      P.card = m ∧ T.GeneralPosition P ∧
      T.vorVisComplexity P = T.colVisComplexity P + 2 * m - 2 := by
  by_cases hm_eq : m = 1
  · subst hm_eq
    let T : Terrain n := {
      vertices := fun k ↦ mkPoint (k.1 : ℝ) ((k.1 : ℝ) ^ 2)
      hn := by omega
      strictMono_x := fun a b hab ↦ by
        change (mkPoint (a.1 : ℝ) ((a.1 : ℝ) ^ 2)) 0 < (mkPoint (b.1 : ℝ) ((b.1 : ℝ) ^ 2)) 0
        rw [mkPoint_zero, mkPoint_zero]
        exact_mod_cast hab }
    have hTx : ∀ j : Fin n, T.x j = (j.1 : ℝ) := fun j ↦ by
      rw [← T.vertex_zero_eq_x]; exact mkPoint_zero _ _
    have hTy : ∀ j : Fin n, T.y j = (j.1 : ℝ) ^ 2 := fun j ↦ by
      rw [← T.vertex_one_eq_y]; exact mkPoint_one _ _
    have hslope : ∀ (k : ℕ) (hk : k + 2 < n),
        T.edgeSlope k (by omega) < T.edgeSlope (k + 1) hk := by
      intro k hk
      rw [T.edgeSlope_eq, T.edgeSlope_eq]
      simp only [hTx, hTy, Nat.cast_add, Nat.cast_one]
      ring_nf
      linarith
    obtain ⟨hntc, hvis⟩ := T.strictly_convex_props hslope
    let p0 : Fin n := ⟨0, by omega⟩
    let P : Finset (Fin n) := {p0}
    have hgp : T.GeneralPosition P := by
      rw [T.generalPosition_iff, T.noEdgeOnBisector_iff, T.noTripleEquidistant_iff]
      refine ⟨hntc, fun _ i hi j hj hij ↦ ?_, fun _ _ i hi j hj _ _ hij _ _ ↦ ?_⟩
      · rw [Finset.mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij
      · rw [Finset.mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hij
    have hcol : T.colVisEvents P = ∅ := by
      ext q; simp only [Set.mem_empty_iff_false, iff_false]
      intro hq
      obtain ⟨t₁, _, t₂, _, hd₁, hd₂, hne⟩ :=
        (T.isMapEvent_iff.mp (T.mem_colVisEvents_iff.mp hq)).2 1 zero_lt_one
      have hV : ∀ t ∈ T.domain, T.visibleFinset P t = P := fun t ht ↦ by
        ext i; simp only [mem_visibleFinset]
        exact ⟨And.left, fun hi ↦ ⟨hi, hvis (T.x i) (T.x_mem_domain i) t ht⟩⟩
      exact hne ((hV t₁ hd₁).trans (hV t₂ hd₂).symm)
    have hvor : T.vorVisEvents P = ∅ := by
      ext q; simp only [Set.mem_empty_iff_false, iff_false]
      intro hq
      obtain ⟨t₁, _, t₂, _, hd₁, hd₂, hne⟩ :=
        (T.isMapEvent_iff.mp (T.mem_vorVisEvents_iff.mp hq)).2 1 zero_lt_one
      have hO : ∀ t ∈ T.domain, T.vorVisOwner P t = some p0 := fun t ht ↦ by
        rw [T.vorVisOwner_eq_some_iff, T.mem_voronoiViewshed_iff]
        exact ⟨Finset.mem_singleton_self p0, hvis (T.x p0) (T.x_mem_domain p0) t ht,
          fun j hj hjp _ ↦ absurd (Finset.mem_singleton.mp hj) hjp⟩
      exact hne ((hO t₁ hd₁).trans (hO t₂ hd₂).symm)
    refine ⟨T, P, Finset.card_singleton p0, hgp, ?_⟩
    rw [T.vorVisComplexity_eq, T.colVisComplexity_eq, hvor, hcol, Set.union_empty]
    simp
  · have hm : 2 ≤ m := by omega
    exact ⟨exTerrain m n hm hmn, exP m n, exP_card hmn,
      exTerrain_generalPosition hm hmn, exTerrain_complexity_eq hm hmn⟩

/-- Joint non-vacuity witness: there exists a concrete non-degenerate terrain (`n = 5`, `m = 3`)
in `GeneralPosition` where `k_v = k_c + 4` strictly exceeds `k_c` and satisfies Theorem 1. -/
theorem generalPosition_nonvacuity :
    ∃ (T : Terrain 5) (P : Finset (Fin 5)),
      P.card = 3 ∧ T.GeneralPosition P ∧
      T.vorVisComplexity P = T.colVisComplexity P + 4 ∧
      T.vorVisComplexity P ≤ min (T.colVisComplexity P + P.card ^ 2)
        (2 * T.colVisComplexity P + 8 * P.card - 4) := by
  obtain ⟨T, P, hcard, hgp, heq⟩ := example_lower_bound 3 5 (by decide) (by decide)
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨T, P, hcard, hgp, heq, T.theorem_complexity hne hgp.noEdgeOnBisector⟩

end Terrain

end Papers.arxiv_2301_05049

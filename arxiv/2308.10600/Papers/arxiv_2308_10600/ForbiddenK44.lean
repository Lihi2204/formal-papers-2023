module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2308_10600.ForbiddenBipartite
public import Papers.arxiv_2308_10600.K44Geometry

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Straight-Line RAC Drawings of `K_{4,4}`

Proves `not_hasStraightLineRACDrawing_completeBipartite_four_four` (`main.tex:609, 773`) by
combining the combinatorial 4-crossing structure of `K_{4,4}` with the signed-area and outer-vertex
cyclic ray-ordering theorems from `K44AreaAndRegionL` and `K44Geometry`.

## Main results

* `not_hasStraightLineRACDrawing_completeBipartite_four_four`: `K_{4,4}` admits no straight-line
  RAC drawing.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

private theorem four_rays_order_unique (w₀ w₁ w₂ w₃ : Fin 4)
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (h1 : ∃ k₁ : Fin 4,
      let rank : Fin 4 → Fin 4 → ℕ := fun k x =>
        match k, x with
        | 0, 0 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3
        | 1, 2 => 0 | 1, 3 => 1 | 1, 1 => 2 | 1, 0 => 3
        | 2, 3 => 0 | 2, 1 => 1 | 2, 0 => 2 | 2, 2 => 3
        | 3, 1 => 0 | 3, 0 => 1 | 3, 2 => 2 | 3, 3 => 3
      rank k₁ w₀ < rank k₁ w₁ ∧ rank k₁ w₁ < rank k₁ w₂ ∧ rank k₁ w₃ < rank k₁ w₀)
    (h2 : ∃ k₂ : Fin 4,
      let rank : Fin 4 → Fin 4 → ℕ := fun k x =>
        match k, x with
        | 0, 0 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3
        | 1, 2 => 0 | 1, 3 => 1 | 1, 1 => 2 | 1, 0 => 3
        | 2, 3 => 0 | 2, 1 => 1 | 2, 0 => 2 | 2, 2 => 3
        | 3, 1 => 0 | 3, 0 => 1 | 3, 2 => 2 | 3, 3 => 3
      rank k₂ w₁ < rank k₂ w₂ ∧ rank k₂ w₂ < rank k₂ w₃ ∧ rank k₂ w₃ < rank k₂ w₀) :
    (w₀ = 0 ∧ w₁ = 2 ∧ w₂ = 3 ∧ w₃ = 1) ∨ (w₀ = 2 ∧ w₁ = 3 ∧ w₂ = 1 ∧ w₃ = 0) ∨
    (w₀ = 3 ∧ w₁ = 1 ∧ w₂ = 0 ∧ w₃ = 2) ∨ (w₀ = 1 ∧ w₁ = 0 ∧ w₂ = 2 ∧ w₃ = 3) := by
  revert w₀ w₁ w₂ w₃ h01 h02 h03 h12 h13 h23 h1 h2
  decide

private theorem k44_no_paired_double_crossings
    {D : StraightLineDrawing (completeBipartiteGraph (Fin 4) (Fin 4))} (hD : D.IsRAC)
    {a₀ a₁ a₂ a₃ : Fin 4} (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    {b₀ b₁ b₂ b₃ : Fin 4} (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb03 : b₀ ≠ b₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    {i₁ j₁ i₂ j₂ : Fin 4} (hij1 : i₁ ≠ j₁) (hij2 : i₁ ≠ i₂) (hij3 : i₁ ≠ j₂)
    (hij4 : j₁ ≠ i₂) (hij5 : j₁ ≠ j₂) (hij6 : i₂ ≠ j₂)
    (hc1 : SegProperCrosses (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀))
      (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁)))
    (hc2 : SegProperCrosses (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂))
      (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃)))
    (hc3 : SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₁))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr j₁)))
    (hc4 : SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₂))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr j₂)))
    (hno_between : ∀ (x : Fin 4) (y y' : Fin 4), x ∈ ({a₀, a₁} : Set (Fin 4)) → y ≠ y' →
      ¬ SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y')) ∧
      ¬ SegProperCrosses (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y'))) : False := by
  have hside_ne : ∀ {u v : Fin 4} {p q : Fin 4} {s t : ℝ}, u ≠ v →
      s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      segPt (D.vertex (Sum.inl u)) (D.vertex (Sum.inr p)) s =
        segPt (D.vertex (Sum.inl v)) (D.vertex (Sum.inr q)) t →
      cross2 (D.vertex (Sum.inl v) - D.vertex (Sum.inl u))
        (segPt (D.vertex (Sum.inl u)) (D.vertex (Sum.inr p)) s - D.vertex (Sum.inl u)) ≠ 0 := by
    intro u v p q s t huv hs ht heq h0
    have hcr : SegProperCrosses (D.vertex (Sum.inl u)) (D.vertex (Sum.inr p))
        (D.vertex (Sum.inl v)) (D.vertex (Sum.inr q)) :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, heq⟩
    have hne : s((Sum.inl u : Fin 4 ⊕ Fin 4), Sum.inr p) ≠ s(Sum.inl v, Sum.inr q) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact huv (Sum.inl.inj h')
      · cases h'
    have horth := (orthogonal_iff _ _).mp
      ((D.isRAC_iff.mp hD) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcr)
    set P := segPt (D.vertex (Sum.inl u)) (D.vertex (Sum.inr p)) s
    have hvu : D.vertex (Sum.inl v) - D.vertex (Sum.inl u) ≠ 0 :=
      sub_ne_zero.mpr (fun h => huv (Sum.inl.inj (D.vertex_injective h)).symm)
    obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hvu h0
    have hPu : P - D.vertex (Sum.inl u) = s • (D.vertex (Sum.inr p) - D.vertex (Sum.inl u)) := by
      simp only [P, segPt_eq, add_sub_cancel_left]
    have hPv : P - D.vertex (Sum.inl v) = t • (D.vertex (Sum.inr q) - D.vertex (Sum.inl v)) := by
      simp only [P, heq, segPt_eq, add_sub_cancel_left]
    have hd : dot2 (P - D.vertex (Sum.inl u)) (P - D.vertex (Sum.inl v)) = 0 := by
      rw [hPu, hPv, dot2_smul_left, dot2_smul_right, horth, mul_zero, mul_zero]
    have hPv2 : P - D.vertex (Sum.inl v) =
        (r - 1) • (D.vertex (Sum.inl v) - D.vertex (Sum.inl u)) := by
      have : P = D.vertex (Sum.inl u) + r • (D.vertex (Sum.inl v) - D.vertex (Sum.inl u)) :=
        eq_add_of_sub_eq' hr
      rw [this]; simp only [Complex.real_smul]; push_cast; ring
    rw [hr, hPv2, dot2_smul_left, dot2_smul_right] at hd
    have hns : 0 < dot2 (D.vertex (Sum.inl v) - D.vertex (Sum.inl u))
        (D.vertex (Sum.inl v) - D.vertex (Sum.inl u)) := dot2_self_pos hvu
    have hr01 : r = 0 ∨ r = 1 := by
      have : r * (r - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hr01 with rfl | rfl
    · rw [zero_smul] at hr
      exact D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl v) (Sum.inr q))
        (Sum.inl u)
        ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, by rw [← heq]; exact sub_eq_zero.mp hr⟩)
    · rw [one_smul] at hr
      exact D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl u) (Sum.inr p))
        (Sum.inl v) ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, by linear_combination hr⟩)
  have hcore : ∀ (b₀' b₁' b₂' b₃' i₁' j₁' i₂' j₂' : Fin 4),
      b₀' ≠ b₁' → b₀' ≠ b₂' → b₀' ≠ b₃' → b₁' ≠ b₂' → b₁' ≠ b₃' → b₂' ≠ b₃' →
      i₁' ≠ j₁' → i₁' ≠ i₂' → i₁' ≠ j₂' → j₁' ≠ i₂' → j₁' ≠ j₂' → i₂' ≠ j₂' →
      ∀ {s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ : ℝ},
      s₁ ∈ Set.Ioo (0 : ℝ) 1 → t₁ ∈ Set.Ioo (0 : ℝ) 1 →
      s₂ ∈ Set.Ioo (0 : ℝ) 1 → t₂ ∈ Set.Ioo (0 : ℝ) 1 →
      s₃ ∈ Set.Ioo (0 : ℝ) 1 → t₃ ∈ Set.Ioo (0 : ℝ) 1 →
      s₄ ∈ Set.Ioo (0 : ℝ) 1 → t₄ ∈ Set.Ioo (0 : ℝ) 1 →
      segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀')) s₁ =
        segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁')) t₁ →
      segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂')) s₂ =
        segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃')) t₂ →
      segPt (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₁')) s₃ =
        segPt (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr j₁')) t₃ →
      segPt (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₂')) s₄ =
        segPt (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr j₂')) t₄ →
      0 < cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
        (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀')) s₁ - D.vertex (Sum.inl a₀)) →
      cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
        (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂')) s₂ - D.vertex (Sum.inl a₀)) < 0 →
      0 < cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₂))
        (segPt (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₁')) s₃ - D.vertex (Sum.inl a₂)) →
      cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₂))
        (segPt (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₂')) s₄ - D.vertex (Sum.inl a₂)) < 0 →
      False := by
    intro b₀' b₁' b₂' b₃' i₁' j₁' i₂' j₂'
      h01 h02 h03 h12 h13 h23 k01 k02 k03 k12 k13 k23
      s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ hs₄ ht₄
      hp₁ hp₂ hq₁ hq₂ hsp₁ hsp₂ hsq₁ hsq₂
    have harea01 := (bipartite_double_crossing_area_pos hD ha01 hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ hsp₁ hsp₂).1
    have harea23_all :=
      bipartite_double_crossing_area_pos hD ha23 hs₃ ht₃ hs₄ ht₄ hq₁ hq₂ hsq₁ hsq₂
    have harea23 := harea23_all.1
    have ha2_ord := bipartite_outer_vertex_order hD ha01 ha02.symm ha12.symm
      hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ hsp₁ hsp₂ (fun x y y' hx _ _ hne => (hno_between x y y' hx hne).1)
    have ha3_ord := bipartite_outer_vertex_order hD ha01 ha03.symm ha13.symm
      hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ hsp₁ hsp₂ (fun x y y' hx _ _ hne => (hno_between x y y' hx hne).2)
    let f : Fin 4 → Fin 4 := ![b₀', b₁', b₂', b₃']
    have hf_inj : Function.Injective f := by
      intro x y hxy; fin_cases x <;> fin_cases y <;>
        first | rfl | exact absurd hxy h01 | exact absurd hxy h02 | exact absurd hxy h03 |
          exact absurd hxy h12 | exact absurd hxy h13 | exact absurd hxy h23 |
          exact absurd hxy.symm h01 | exact absurd hxy.symm h02 | exact absurd hxy.symm h03 |
          exact absurd hxy.symm h12 | exact absurd hxy.symm h13 | exact absurd hxy.symm h23
    let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let w₀ := e.symm i₂'; let w₁ := e.symm i₁'; let w₂ := e.symm j₁'; let w₃ := e.symm j₂'
    have hew : e w₀ = i₂' ∧ e w₁ = i₁' ∧ e w₂ = j₁' ∧ e w₃ = j₂' :=
      ⟨e.apply_symm_apply _, e.apply_symm_apply _, e.apply_symm_apply _, e.apply_symm_apply _⟩
    have hf_vals : e 0 = b₀' ∧ e 1 = b₁' ∧ e 2 = b₂' ∧ e 3 = b₃' := ⟨rfl, rfl, rfl, rfl⟩
    let rank : Fin 4 → Fin 4 → ℕ := fun k x =>
      match k, x with
      | 0, 0 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3
      | 1, 2 => 0 | 1, 3 => 1 | 1, 1 => 2 | 1, 0 => 3
      | 2, 3 => 0 | 2, 1 => 1 | 2, 0 => 2 | 2, 2 => 3
      | 3, 1 => 0 | 3, 0 => 1 | 3, 2 => 2 | 3, 3 => 3
    have hrank_of_cross : ∀ (a : Fin 4) (k : Fin 4),
        (match k with
         | 0 => AllSixCrossPos (D.vertex (Sum.inr (e 0)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 2)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 3)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 1)) - D.vertex (Sum.inl a))
         | 1 => AllSixCrossPos (D.vertex (Sum.inr (e 2)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 3)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 1)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 0)) - D.vertex (Sum.inl a))
         | 2 => AllSixCrossPos (D.vertex (Sum.inr (e 3)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 1)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 0)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 2)) - D.vertex (Sum.inl a))
         | 3 => AllSixCrossPos (D.vertex (Sum.inr (e 1)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 0)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 2)) - D.vertex (Sum.inl a))
                  (D.vertex (Sum.inr (e 3)) - D.vertex (Sum.inl a))) →
        ∀ x y : Fin 4, 0 < cross2 (D.vertex (Sum.inr (e x)) - D.vertex (Sum.inl a))
          (D.vertex (Sum.inr (e y)) - D.vertex (Sum.inl a)) → rank k x < rank k y := by
      intro a k hk x y hpos
      have hall : ∀ u v : Fin 4, rank k u < rank k v →
          0 < cross2 (D.vertex (Sum.inr (e u)) - D.vertex (Sum.inl a))
            (D.vertex (Sum.inr (e v)) - D.vertex (Sum.inl a)) := by
        intro u v hlt
        fin_cases k <;> fin_cases u <;> fin_cases v <;>
          simp only [rank] at hlt <;> try omega
        all_goals (dsimp only at hk; rw [allSixCrossPos_iff] at hk)
        all_goals first | exact hk.1 | exact hk.2.1 | exact hk.2.2.1 |
          exact hk.2.2.2.1 | exact hk.2.2.2.2.1 | exact hk.2.2.2.2.2
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hxy : x = y := by
          fin_cases k <;> fin_cases x <;> fin_cases y <;> simp only [rank] at heq <;>
            first | rfl | omega
        rw [hxy, cross2_self] at hpos; linarith
      · have hrev := hall y x hlt
        rw [cross2_antisymm] at hrev; linarith
    have hk1 : ∃ k₁ : Fin 4, rank k₁ w₀ < rank k₁ w₁ ∧ rank k₁ w₁ < rank k₁ w₂ ∧
        rank k₁ w₃ < rank k₁ w₀ := by
      rcases ha2_ord with h | h | h | h
      · exact ⟨0, hrank_of_cross a₂ 0 h w₀ w₁ (by rw [hew.1, hew.2.1]; exact harea23_all.2.1),
          hrank_of_cross a₂ 0 h w₁ w₂ (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.1),
          hrank_of_cross a₂ 0 h w₃ w₀ (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.1)⟩
      · exact ⟨1, hrank_of_cross a₂ 1 h w₀ w₁ (by rw [hew.1, hew.2.1]; exact harea23_all.2.1),
          hrank_of_cross a₂ 1 h w₁ w₂ (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.1),
          hrank_of_cross a₂ 1 h w₃ w₀ (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.1)⟩
      · exact ⟨2, hrank_of_cross a₂ 2 h w₀ w₁ (by rw [hew.1, hew.2.1]; exact harea23_all.2.1),
          hrank_of_cross a₂ 2 h w₁ w₂ (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.1),
          hrank_of_cross a₂ 2 h w₃ w₀ (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.1)⟩
      · exact ⟨3, hrank_of_cross a₂ 3 h w₀ w₁ (by rw [hew.1, hew.2.1]; exact harea23_all.2.1),
          hrank_of_cross a₂ 3 h w₁ w₂ (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.1),
          hrank_of_cross a₂ 3 h w₃ w₀ (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.1)⟩
    have hk2 : ∃ k₂ : Fin 4, rank k₂ w₁ < rank k₂ w₂ ∧ rank k₂ w₂ < rank k₂ w₃ ∧
        rank k₂ w₃ < rank k₂ w₀ := by
      rcases ha3_ord with h | h | h | h
      · exact ⟨0, hrank_of_cross a₃ 0 h w₁ w₂
            (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.2.2.1),
          hrank_of_cross a₃ 0 h w₂ w₃
            (by rw [hew.2.2.1, hew.2.2.2]; exact harea23_all.2.2.2.2.2.1),
          hrank_of_cross a₃ 0 h w₃ w₀
            (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.2.2.2)⟩
      · exact ⟨1, hrank_of_cross a₃ 1 h w₁ w₂
            (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.2.2.1),
          hrank_of_cross a₃ 1 h w₂ w₃
            (by rw [hew.2.2.1, hew.2.2.2]; exact harea23_all.2.2.2.2.2.1),
          hrank_of_cross a₃ 1 h w₃ w₀
            (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.2.2.2)⟩
      · exact ⟨2, hrank_of_cross a₃ 2 h w₁ w₂
            (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.2.2.1),
          hrank_of_cross a₃ 2 h w₂ w₃
            (by rw [hew.2.2.1, hew.2.2.2]; exact harea23_all.2.2.2.2.2.1),
          hrank_of_cross a₃ 2 h w₃ w₀
            (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.2.2.2)⟩
      · exact ⟨3, hrank_of_cross a₃ 3 h w₁ w₂
            (by rw [hew.2.1, hew.2.2.1]; exact harea23_all.2.2.2.2.1),
          hrank_of_cross a₃ 3 h w₂ w₃
            (by rw [hew.2.2.1, hew.2.2.2]; exact harea23_all.2.2.2.2.2.1),
          hrank_of_cross a₃ 3 h w₃ w₀
            (by rw [hew.2.2.2, hew.1]; exact harea23_all.2.2.2.2.2.2)⟩
    have hshift := four_rays_order_unique w₀ w₁ w₂ w₃
      (fun h => k02 (e.symm.injective h).symm) (fun h => k12 (e.symm.injective h).symm)
      (fun h => k23 (e.symm.injective h)) (fun h => k01 (e.symm.injective h))
      (fun h => k03 (e.symm.injective h)) (fun h => k13 (e.symm.injective h))
      hk1 hk2
    rcases hshift with ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩
    · have hi2 : i₂' = b₀' := by rw [← hew.1, r0, hf_vals.1]
      have hi1 : i₁' = b₂' := by rw [← hew.2.1, r1, hf_vals.2.2.1]
      have hj1 : j₁' = b₃' := by rw [← hew.2.2.1, r2, hf_vals.2.2.2]
      have hj2 : j₂' = b₁' := by rw [← hew.2.2.2, r3, hf_vals.2.1]
      rw [hi2, hi1, hj1, hj2, quadArea2_cyclic, quadArea2_cyclic, quadArea2_cyclic,
        quadArea2_rev] at harea23; linarith
    · have hi2 : i₂' = b₂' := by rw [← hew.1, r0, hf_vals.2.2.1]
      have hi1 : i₁' = b₃' := by rw [← hew.2.1, r1, hf_vals.2.2.2]
      have hj1 : j₁' = b₁' := by rw [← hew.2.2.1, r2, hf_vals.2.1]
      have hj2 : j₂' = b₀' := by rw [← hew.2.2.2, r3, hf_vals.1]
      rw [hi2, hi1, hj1, hj2, quadArea2_rev] at harea23; linarith
    · have hi2 : i₂' = b₃' := by rw [← hew.1, r0, hf_vals.2.2.2]
      have hi1 : i₁' = b₁' := by rw [← hew.2.1, r1, hf_vals.2.1]
      have hj1 : j₁' = b₀' := by rw [← hew.2.2.1, r2, hf_vals.1]
      have hj2 : j₂' = b₂' := by rw [← hew.2.2.2, r3, hf_vals.2.2.1]
      rw [hi2, hi1, hj1, hj2, quadArea2_cyclic, quadArea2_rev] at harea23; linarith
    · have hi2 : i₂' = b₁' := by rw [← hew.1, r0, hf_vals.2.1]
      have hi1 : i₁' = b₀' := by rw [← hew.2.1, r1, hf_vals.1]
      have hj1 : j₁' = b₂' := by rw [← hew.2.2.1, r2, hf_vals.2.2.1]
      have hj2 : j₂' = b₃' := by rw [← hew.2.2.2, r3, hf_vals.2.2.2]
      rw [hi2, hi1, hj1, hj2, quadArea2_cyclic, quadArea2_cyclic, quadArea2_rev] at harea23
      linarith
  obtain ⟨s₁, hs₁, t₁, ht₁, hp₁⟩ := (segProperCrosses_iff _ _ _ _).mp hc1
  obtain ⟨s₂, hs₂, t₂, ht₂, hp₂⟩ := (segProperCrosses_iff _ _ _ _).mp hc2
  obtain ⟨s₃, hs₃, t₃, ht₃, hq₁⟩ := (segProperCrosses_iff _ _ _ _).mp hc3
  obtain ⟨s₄, hs₄, t₄, ht₄, hq₂⟩ := (segProperCrosses_iff _ _ _ _).mp hc4
  have h01_opp : cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
      (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ - D.vertex (Sum.inl a₀)) *
    cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
      (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ - D.vertex (Sum.inl a₀)) < 0 := by
    by_contra hge; push Not at hge
    have hpos := lt_of_le_of_ne hge
      (mul_ne_zero (hside_ne ha01 hs₁ ht₁ hp₁) (hside_ne ha01 hs₂ ht₂ hp₂)).symm
    exact thales_semicircle_no_two_crossings hD (fun h => ha01 (Sum.inl.inj h))
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (fun h => hb02 (Sum.inr.inj h)) (fun h => hb13 (Sum.inr.inj h))
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha01 (Sum.inl.inj h')
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha01 (Sum.inl.inj h')
          · cases h')
      hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ hpos
  have h23_opp : cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₂))
      (segPt (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₁)) s₃ - D.vertex (Sum.inl a₂)) *
    cross2 (D.vertex (Sum.inl a₃) - D.vertex (Sum.inl a₂))
      (segPt (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr i₂)) s₄ - D.vertex (Sum.inl a₂)) < 0 := by
    by_contra hge; push Not at hge
    have hpos := lt_of_le_of_ne hge
      (mul_ne_zero (hside_ne ha23 hs₃ ht₃ hq₁) (hside_ne ha23 hs₄ ht₄ hq₂)).symm
    exact thales_semicircle_no_two_crossings hD (fun h => ha23 (Sum.inl.inj h))
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (fun h => hij2 (Sum.inr.inj h)) (fun h => hij5 (Sum.inr.inj h))
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha23 (Sum.inl.inj h')
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha23 (Sum.inl.inj h')
          · cases h')
      hs₃ ht₃ hs₄ ht₄ hq₁ hq₂ hpos
  rcases mul_neg_iff.mp h01_opp with ⟨hp1p, hp2n⟩ | ⟨hp1n, hp2p⟩ <;>
    rcases mul_neg_iff.mp h23_opp with ⟨hq1p, hq2n⟩ | ⟨hq1n, hq2p⟩
  · exact hcore b₀ b₁ b₂ b₃ i₁ j₁ i₂ j₂ hb01 hb02 hb03 hb12 hb13 hb23 hij1 hij2 hij3 hij4 hij5 hij6
      hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ hs₄ ht₄ hp₁ hp₂ hq₁ hq₂ hp1p hp2n hq1p hq2n
  · exact hcore b₀ b₁ b₂ b₃ i₂ j₂ i₁ j₁ hb01 hb02 hb03 hb12 hb13 hb23 hij6 hij2.symm hij4.symm
      hij3.symm hij5.symm hij1 hs₁ ht₁ hs₂ ht₂ hs₄ ht₄ hs₃ ht₃ hp₁ hp₂ hq₂ hq₁ hp1p hp2n hq2p hq1n
  · exact hcore b₂ b₃ b₀ b₁ i₁ j₁ i₂ j₂ hb23 hb02.symm hb12.symm hb03.symm hb13.symm hb01
      hij1 hij2 hij3 hij4 hij5 hij6 hs₂ ht₂ hs₁ ht₁ hs₃ ht₃ hs₄ ht₄ hp₂ hp₁ hq₁ hq₂
      hp2p hp1n hq1p hq2n
  · exact hcore b₂ b₃ b₀ b₁ i₂ j₂ i₁ j₁ hb23 hb02.symm hb12.symm hb03.symm hb13.symm hb01
      hij6 hij2.symm hij4.symm hij3.symm hij5.symm hij1
      hs₂ ht₂ hs₁ ht₁ hs₄ ht₄ hs₃ ht₃ hp₂ hp₁ hq₂ hq₁ hp2p hp1n hq2p hq1n

private theorem k44_deg_le_two
    (D' : StraightLineDrawing (completeBipartiteGraph (Fin 4) (Fin 4)))
    (hD' : D'.IsRAC) (a : Fin 4) :
    let _ := Classical.decPred (fun b : Fin 4 =>
      ∃ (a' : Fin 4) (b' : Fin 4), a ≠ a' ∧ b ≠ b' ∧
        SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
          (D'.vertex (Sum.inl a')) (D'.vertex (Sum.inr b')))
    (Finset.univ.filter fun b : Fin 4 =>
      ∃ (a' : Fin 4) (b' : Fin 4), a ≠ a' ∧ b ≠ b' ∧
        SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
          (D'.vertex (Sum.inl a')) (D'.vertex (Sum.inr b'))).card ≤ 2 := by
  classical
  dsimp only
  by_contra hgt; push Not at hgt
  set S := Finset.univ.filter fun b : Fin 4 =>
    ∃ (a' : Fin 4) (b' : Fin 4), a ≠ a' ∧ b ≠ b' ∧
      SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
        (D'.vertex (Sum.inl a')) (D'.vertex (Sum.inr b'))
  have hgt' : 2 < S.card := by convert hgt
  obtain ⟨b₁, hb₁, S₁, hS₁_sub, hS₁_card, hb₁_nmem⟩ :
      ∃ b₁ ∈ S, ∃ S₁ ⊆ S, S₁.card = 2 ∧ b₁ ∉ S₁ := by
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard' : 2 ≤ (S.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
    obtain ⟨S₁, hsub, hcard1⟩ := Finset.exists_subset_card_eq hcard'
    exact ⟨b₁, hb₁, S₁, hsub.trans (Finset.erase_subset _ _), hcard1,
      fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
  obtain ⟨b₂, b₃, hb23, hS₁_eq⟩ := Finset.card_eq_two.mp hS₁_card
  have hb₂ : b₂ ∈ S := hS₁_sub (by rw [hS₁_eq]; simp)
  have hb₃ : b₃ ∈ S := hS₁_sub (by rw [hS₁_eq]; simp)
  have hb12 : b₁ ≠ b₂ := fun h => hb₁_nmem (by rw [hS₁_eq, h]; simp)
  have hb13 : b₁ ≠ b₃ := fun h => hb₁_nmem (by rw [hS₁_eq, h]; simp)
  obtain ⟨a₁, c₁, ha1, hbc1, hcr1⟩ := (Finset.mem_filter.mp hb₁).2
  obtain ⟨a₂, c₂, ha2, hbc2, hcr2⟩ := (Finset.mem_filter.mp hb₂).2
  obtain ⟨a₃, c₃, ha3, hbc3, hcr3⟩ := (Finset.mem_filter.mp hb₃).2
  have hc_not_S : ∀ {b c : Fin 4} {a' : Fin 4}, a ≠ a' → b ≠ c →
      SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
        (D'.vertex (Sum.inl a')) (D'.vertex (Sum.inr c)) → c ∉ S := by
    intro b c a' ha' hbc hcr hcS
    obtain ⟨a'', c'', ha'', _, hcr''⟩ := (Finset.mem_filter.mp hcS).2
    exact bipartite_paired_uncrossed hD' ha' hbc hcr
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha'' (Sum.inl.inj h')
          · cases h') hcr''
  have hc1_nS := hc_not_S ha1 hbc1 hcr1
  have hc2_nS := hc_not_S ha2 hbc2 hcr2
  have hc3_nS := hc_not_S ha3 hbc3 hcr3
  have huniq_compl : ∀ x y : Fin 4, x ∉ S → y ∉ S → x = y := by
    intro x y hx hy
    have hcard_c : (Finset.univ \ S).card ≤ 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ]; simp; omega
    exact Finset.card_le_one.mp hcard_c x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
      y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
  have hc12 : c₁ = c₂ := huniq_compl c₁ c₂ hc1_nS hc2_nS
  have hc13 : c₁ = c₃ := huniq_compl c₁ c₃ hc1_nS hc3_nS
  subst hc12; subst hc13
  have ha12 : a₁ ≠ a₂ := by
    rintro rfl
    exact bipartite_edge_crossings_le_one hD'
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha1 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha1 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hb12 (Sum.inr.inj h')
          · cases h')
      (segProperCrosses_comm hcr1) (segProperCrosses_comm hcr2)
  have ha13 : a₁ ≠ a₃ := by
    rintro rfl
    exact bipartite_edge_crossings_le_one hD'
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha1 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha1 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hb13 (Sum.inr.inj h')
          · cases h')
      (segProperCrosses_comm hcr1) (segProperCrosses_comm hcr3)
  have ha23 : a₂ ≠ a₃ := by
    rintro rfl
    exact bipartite_edge_crossings_le_one hD'
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha2 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha2 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hb23 (Sum.inr.inj h')
          · cases h')
      (segProperCrosses_comm hcr2) (segProperCrosses_comm hcr3)
  obtain ⟨s₁, hs₁, t₁, ht₁, hp₁⟩ :=
    (segProperCrosses_iff _ _ _ _).mp (segProperCrosses_flip_right hcr1)
  obtain ⟨s₂, hs₂, t₂, ht₂, hp₂⟩ :=
    (segProperCrosses_iff _ _ _ _).mp (segProperCrosses_flip_right hcr2)
  obtain ⟨s₃, hs₃, t₃, ht₃, hp₃⟩ :=
    (segProperCrosses_iff _ _ _ _).mp (segProperCrosses_flip_right hcr3)
  have hne_side : ∀ {b a' : Fin 4} {s t : ℝ}, a ≠ a' → b ≠ c₁ →
      s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b)) s =
        segPt (D'.vertex (Sum.inr c₁)) (D'.vertex (Sum.inl a')) t →
      cross2 (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a))
        (segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b)) s - D'.vertex (Sum.inl a)) ≠ 0 := by
    intro b a' s t _ hbc hs ht heq h0
    have hcr : SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
        (D'.vertex (Sum.inr c₁)) (D'.vertex (Sum.inl a')) :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, heq⟩
    have hne : s((Sum.inl a : Fin 4 ⊕ Fin 4), Sum.inr b) ≠ s(Sum.inr c₁, Sum.inl a') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · cases h'
      · exact hbc (Sum.inr.inj h')
    have horth := (orthogonal_iff _ _).mp
      ((D'.isRAC_iff.mp hD') (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hne hcr)
    set P := segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b)) s
    have hca : D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a) ≠ 0 :=
      sub_ne_zero.mpr (fun h => by cases D'.vertex_injective h)
    obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hca h0
    have hPa : P - D'.vertex (Sum.inl a) = s • (D'.vertex (Sum.inr b) - D'.vertex (Sum.inl a)) := by
      simp only [P, segPt_eq, add_sub_cancel_left]
    have hPc : P - D'.vertex (Sum.inr c₁) =
        t • (D'.vertex (Sum.inl a') - D'.vertex (Sum.inr c₁)) := by
      simp only [P, heq, segPt_eq, add_sub_cancel_left]
    have hd : dot2 (P - D'.vertex (Sum.inl a)) (P - D'.vertex (Sum.inr c₁)) = 0 := by
      rw [hPa, hPc, dot2_smul_left, dot2_smul_right, horth, mul_zero, mul_zero]
    have hPc2 : P - D'.vertex (Sum.inr c₁) =
        (r - 1) • (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a)) := by
      have : P = D'.vertex (Sum.inl a) + r • (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a)) :=
        eq_add_of_sub_eq' hr
      rw [this]; simp only [Complex.real_smul]; push_cast; ring
    rw [hr, hPc2, dot2_smul_left, dot2_smul_right] at hd
    have hns : 0 < dot2 (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a))
        (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a)) := dot2_self_pos hca
    have hr01 : r = 0 ∨ r = 1 := by
      have : r * (r - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hr01 with rfl | rfl
    · rw [zero_smul] at hr
      exact D'.vertex_notMem_openSeg
        (Or.inr ⟨rfl, rfl⟩ : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inr c₁) (Sum.inl a'))
        (Sum.inl a)
        ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, by rw [← heq]; exact sub_eq_zero.mp hr⟩)
    · rw [one_smul] at hr
      exact D'.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl a) (Sum.inr b))
        (Sum.inr c₁) ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, by linear_combination hr⟩)
  have hkill : ∀ {x₁ y₁ x₂ y₂ : Fin 4} {sa₁ tb₁ sa₂ tb₂ : ℝ},
      x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ c₁ → x₂ ≠ c₁ →
      sa₁ ∈ Set.Ioo (0 : ℝ) 1 → tb₁ ∈ Set.Ioo (0 : ℝ) 1 →
      sa₂ ∈ Set.Ioo (0 : ℝ) 1 → tb₂ ∈ Set.Ioo (0 : ℝ) 1 →
      segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr x₁)) sa₁ =
        segPt (D'.vertex (Sum.inr c₁)) (D'.vertex (Sum.inl y₁)) tb₁ →
      segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr x₂)) sa₂ =
        segPt (D'.vertex (Sum.inr c₁)) (D'.vertex (Sum.inl y₂)) tb₂ →
      0 < cross2 (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a))
        (segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr x₁)) sa₁ - D'.vertex (Sum.inl a)) *
        cross2 (D'.vertex (Sum.inr c₁) - D'.vertex (Sum.inl a))
        (segPt (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr x₂)) sa₂ - D'.vertex (Sum.inl a)) →
      False := fun hx hy hxc1 hxc2 hsa1 htb1 hsa2 htb2 hp1' hp2' hsame =>
    thales_semicircle_no_two_crossings hD' (by simp)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (fun h => hx (Sum.inr.inj h)) (fun h => hy (Sum.inl.inj h))
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · cases h'
          · exact hxc1 (Sum.inr.inj h'))
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · cases h'
          · exact hxc2 (Sum.inr.inj h'))
      hsa1 htb1 hsa2 htb2 hp1' hp2' hsame
  rcases lt_or_gt_of_ne (hne_side ha1 hbc1 hs₁ ht₁ hp₁) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hne_side ha2 hbc2 hs₂ ht₂ hp₂) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (hne_side ha3 hbc3 hs₃ ht₃ hp₃) with h3 | h3
  · exact hkill hb12 ha12 hbc1 hbc2 hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ (mul_pos_of_neg_of_neg h1 h2)
  · exact hkill hb12 ha12 hbc1 hbc2 hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ (mul_pos_of_neg_of_neg h1 h2)
  · exact hkill hb13 ha13 hbc1 hbc3 hs₁ ht₁ hs₃ ht₃ hp₁ hp₃ (mul_pos_of_neg_of_neg h1 h3)
  · exact hkill hb23 ha23 hbc2 hbc3 hs₂ ht₂ hs₃ ht₃ hp₂ hp₃ (mul_pos h2 h3)
  · exact hkill hb23 ha23 hbc2 hbc3 hs₂ ht₂ hs₃ ht₃ hp₂ hp₃ (mul_pos_of_neg_of_neg h2 h3)
  · exact hkill hb13 ha13 hbc1 hbc3 hs₁ ht₁ hs₃ ht₃ hp₁ hp₃ (mul_pos h1 h3)
  · exact hkill hb12 ha12 hbc1 hbc2 hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ (mul_pos h1 h2)
  · exact hkill hb12 ha12 hbc1 hbc2 hs₁ ht₁ hs₂ ht₂ hp₁ hp₂ (mul_pos h1 h2)

private theorem k44_kill_of_double
    (D' : StraightLineDrawing (completeBipartiteGraph (Fin 4) (Fin 4))) (hD' : D'.IsRAC)
    (C : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)))
    (hCmem : ∀ p, p ∈ C ↔ p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      SegProperCrosses (D'.vertex (Sum.inl p.1.1)) (D'.vertex (Sum.inr p.1.2))
        (D'.vertex (Sum.inl p.2.1)) (D'.vertex (Sum.inr p.2.2)))
    (hCcard : C.card = 4)
    (hdeg2 : ∀ a : Fin 4, (C.filter fun p => p.1.1 = a ∨ p.2.1 = a).card = 2)
    (hdouble : ∃ a₀ a₁ : Fin 4, a₀ < a₁ ∧
      2 ≤ (C.filter fun p => p.1.1 = a₀ ∧ p.2.1 = a₁).card) : False := by
  classical
  obtain ⟨a₀, a₁, ha01, h2⟩ := hdouble
  have huniq_e : ∀ {p q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)}, p ∈ C → q ∈ C →
      (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q := by
    intro p q hp hq hsh
    by_contra hne
    rw [hCmem] at hp hq
    have hneq_e : ∀ {e₁ e₂ : Fin 4 × Fin 4}, e₁ ≠ e₂ →
        s((Sum.inl e₁.1 : Fin 4 ⊕ Fin 4), Sum.inr e₁.2) ≠ s(Sum.inl e₂.1, Sum.inr e₂.2) := by
      intro e₁ e₂ h he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact h (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · cases h1
    rcases hsh with h | h | h | h
    · exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e)))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (h.symm.trans e))))
        (hneq_e (fun h' => hne (Prod.ext h h'))) hp.2.2 (h ▸ hq.2.2)
    · exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e)))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (e.symm.trans h))))
        (hneq_e (fun h' => by
          have h1 : p.1.1 = q.2.1 := congrArg Prod.fst h
          have h2 : p.2.1 = q.1.1 := congrArg Prod.fst h'
          have hlt : p.1.1 < p.1.1 := calc
            p.1.1 < p.2.1 := hp.1
            _ = q.1.1 := h2
            _ < q.2.1 := hq.1
            _ = p.1.1 := h1.symm
          exact lt_irrefl _ hlt))
        hp.2.2 (segProperCrosses_comm (h ▸ hq.2.2))
    · exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e).symm))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (h.symm.trans e))))
        (hneq_e (fun h' => by
          have h1 : p.2.1 = q.1.1 := congrArg Prod.fst h
          have h2 : p.1.1 = q.2.1 := congrArg Prod.fst h'
          have hlt : p.1.1 < p.1.1 := calc
            p.1.1 < p.2.1 := hp.1
            _ = q.1.1 := h1
            _ < q.2.1 := hq.1
            _ = p.1.1 := h2.symm
          exact lt_irrefl _ hlt))
        (segProperCrosses_comm hp.2.2) (h ▸ hq.2.2)
    · exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e).symm))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (e.symm.trans h))))
        (hneq_e (fun h' => hne (Prod.ext h' h)))
        (segProperCrosses_comm hp.2.2) (segProperCrosses_comm (h ▸ hq.2.2))
  let C01 := C.filter fun p => p.1.1 = a₀ ∧ p.2.1 = a₁
  have hC01_eq2 : C01.card = 2 := by
    have hle : C01.card ≤ (C.filter fun p => p.1.1 = a₀ ∨ p.2.1 = a₀).card :=
      Finset.card_le_card (fun p hp => by
        simp only [C01, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, Or.inl hp.2.1⟩)
    have hge : 2 ≤ C01.card := h2
    have := hdeg2 a₀; omega
  obtain ⟨p₁, p₂, hp12, hC01_eq⟩ := Finset.card_eq_two.mp hC01_eq2
  have hremA : (Finset.univ \ ({a₀, a₁} : Finset (Fin 4))).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair ha01.ne]; simp
  obtain ⟨x₂, x₃, hx23, hrem_eq⟩ := Finset.card_eq_two.mp hremA
  obtain ⟨a₂, a₃, ha23, hsetA⟩ : ∃ a₂ a₃ : Fin 4, a₂ < a₃ ∧
      Finset.univ \ ({a₀, a₁} : Finset (Fin 4)) = {a₂, a₃} := by
    rcases lt_or_gt_of_ne hx23 with h | h
    · exact ⟨x₂, x₃, h, hrem_eq⟩
    · exact ⟨x₃, x₂, h, by rw [hrem_eq, Finset.pair_comm]⟩
  have ha2_n : a₂ ≠ a₀ ∧ a₂ ≠ a₁ := by
    have : a₂ ∈ Finset.univ \ ({a₀, a₁} : Finset (Fin 4)) := by rw [hsetA]; simp
    simpa using this
  have ha3_n : a₃ ≠ a₀ ∧ a₃ ≠ a₁ := by
    have : a₃ ∈ Finset.univ \ ({a₀, a₁} : Finset (Fin 4)) := by rw [hsetA]; simp
    simpa using this
  have hC01_sub : C01 ⊆ C := Finset.filter_subset _ _
  have hremC_card : (C \ C01).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC01_sub, hCcard, hC01_eq2]
  obtain ⟨q₁, q₂, hq12, hremC_eq⟩ := Finset.card_eq_two.mp hremC_card
  have hC01_sat : ∀ q ∈ C \ C01, q.1.1 = a₂ ∧ q.2.1 = a₃ := by
    intro q hq
    obtain ⟨hqC, hq_n01⟩ := Finset.mem_sdiff.mp hq
    have hq_no_a0 : q.1.1 ≠ a₀ ∧ q.2.1 ≠ a₀ := by
      have hsub : C01 ⊆ C.filter (fun p => p.1.1 = a₀ ∨ p.2.1 = a₀) := fun p hp => by
        simp only [C01, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, Or.inl hp.2.1⟩
      have heq_s := Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2 a₀, hC01_eq2])
      refine ⟨fun h => hq_n01 (by rw [heq_s]; exact Finset.mem_filter.mpr ⟨hqC, Or.inl h⟩),
              fun h => hq_n01 (by rw [heq_s]; exact Finset.mem_filter.mpr ⟨hqC, Or.inr h⟩)⟩
    have hq_no_a1 : q.1.1 ≠ a₁ ∧ q.2.1 ≠ a₁ := by
      have hsub : C01 ⊆ C.filter (fun p => p.1.1 = a₁ ∨ p.2.1 = a₁) := fun p hp => by
        simp only [C01, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, Or.inr hp.2.2⟩
      have heq_s := Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2 a₁, hC01_eq2])
      refine ⟨fun h => hq_n01 (by rw [heq_s]; exact Finset.mem_filter.mpr ⟨hqC, Or.inl h⟩),
              fun h => hq_n01 (by rw [heq_s]; exact Finset.mem_filter.mpr ⟨hqC, Or.inr h⟩)⟩
    have h1mem : q.1.1 ∈ ({a₂, a₃} : Finset (Fin 4)) := by
      rw [← hsetA]; simp [hq_no_a0.1, hq_no_a1.1]
    have h2mem : q.2.1 ∈ ({a₂, a₃} : Finset (Fin 4)) := by
      rw [← hsetA]; simp [hq_no_a0.2, hq_no_a1.2]
    have hlt : q.1.1 < q.2.1 := (hCmem q).mp hqC |>.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
    rcases h1mem with h1 | h1 <;> rcases h2mem with h2 | h2
    · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hlt; exact absurd (lt_trans ha23 hlt) (lt_irrefl _)
    · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
  have hp1m : p₁ ∈ C01 := by rw [hC01_eq]; simp
  have hp2m : p₂ ∈ C01 := by rw [hC01_eq]; simp
  have hq1m : q₁ ∈ C \ C01 := by rw [hremC_eq]; simp
  have hq2m : q₂ ∈ C \ C01 := by rw [hremC_eq]; simp
  have hp1C : p₁ ∈ C := (Finset.mem_filter.mp hp1m).1
  have hp2C : p₂ ∈ C := (Finset.mem_filter.mp hp2m).1
  have hq1C : q₁ ∈ C := (Finset.mem_sdiff.mp hq1m).1
  have hq2C : q₂ ∈ C := (Finset.mem_sdiff.mp hq2m).1
  have hp1_a := (Finset.mem_filter.mp hp1m).2
  have hp2_a := (Finset.mem_filter.mp hp2m).2
  have hq1_a := hC01_sat q₁ hq1m
  have hq2_a := hC01_sat q₂ hq2m
  have hcr_of : ∀ {p : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)}, p ∈ C →
      p.1.2 ≠ p.2.2 ∧ SegProperCrosses (D'.vertex (Sum.inl p.1.1)) (D'.vertex (Sum.inr p.1.2))
        (D'.vertex (Sum.inl p.2.1)) (D'.vertex (Sum.inr p.2.2)) := fun hp =>
    ((hCmem _).mp hp).2
  obtain ⟨_, hcr_p1⟩ := hcr_of hp1C
  obtain ⟨_, hcr_p2⟩ := hcr_of hp2C
  obtain ⟨_, hcr_q1⟩ := hcr_of hq1C
  obtain ⟨_, hcr_q2⟩ := hcr_of hq2C
  rw [hp1_a.1, hp1_a.2] at hcr_p1; rw [hp2_a.1, hp2_a.2] at hcr_p2
  rw [hq1_a.1, hq1_a.2] at hcr_q1; rw [hq2_a.1, hq2_a.2] at hcr_q2
  have hdistinct4 : ∀ {x y : Fin 4} {p q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)},
      x < y → p ∈ C → q ∈ C → p ≠ q → p.1.1 = x → p.2.1 = y → q.1.1 = x → q.2.1 = y →
      p.1.2 ≠ p.2.2 ∧ p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.2.2 ∧ p.2.2 ≠ q.1.2 ∧ p.2.2 ≠ q.2.2 ∧
        q.1.2 ≠ q.2.2 := by
    intro x y p q hxy hp hq hpq hpx hpy hqx hqy
    obtain ⟨hpb, hcrp⟩ := hcr_of hp; obtain ⟨hqb, hcrq⟩ := hcr_of hq
    rw [hpx, hpy] at hcrp; rw [hqx, hqy] at hcrq
    refine ⟨hpb, fun h => hpq (huniq_e hp hq (Or.inl (Prod.ext (hpx.trans hqx.symm) h))), ?_, ?_,
      fun h => hpq (huniq_e hp hq (Or.inr (Or.inr (Or.inr (Prod.ext (hpy.trans hqy.symm) h))))),
      hqb⟩
    · intro h; rw [← h] at hcrq
      exact bipartite_paired_uncrossed hD' hxy.ne.symm hpb.symm (segProperCrosses_comm hcrp)
        (by intro he; rcases Sym2.eq_iff.mp he with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact hxy.ne.symm (Sum.inl.inj h1')
            · cases h1') (segProperCrosses_comm hcrq)
    · intro h; rw [← h] at hcrq
      exact bipartite_paired_uncrossed hD' hxy.ne hpb hcrp
        (by intro he; rcases Sym2.eq_iff.mp he with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact hxy.ne (Sum.inl.inj h1')
            · cases h1') hcrq
  have hd_b := hdistinct4 ha01 hp1C hp2C hp12 hp1_a.1 hp1_a.2 hp2_a.1 hp2_a.2
  have hd_i := hdistinct4 ha23 hq1C hq2C hq12 hq1_a.1 hq1_a.2 hq2_a.1 hq2_a.2
  have hno_between : ∀ (x : Fin 4) (y y' : Fin 4), x ∈ ({a₀, a₁} : Set (Fin 4)) → y ≠ y' →
      ¬ SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr y))
        (D'.vertex (Sum.inl x)) (D'.vertex (Sum.inr y')) ∧
      ¬ SegProperCrosses (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr y))
        (D'.vertex (Sum.inl x)) (D'.vertex (Sum.inr y')) := by
    have hmemC_fail : ∀ (u x y y' : Fin 4), (u = a₂ ∨ u = a₃) → (x = a₀ ∨ x = a₁) → y ≠ y' →
        ¬ SegProperCrosses (D'.vertex (Sum.inl u)) (D'.vertex (Sum.inr y))
          (D'.vertex (Sum.inl x)) (D'.vertex (Sum.inr y')) := by
      intro u x y y' hu hx hyy' hcr
      have hux : u ≠ x := by rcases hu with rfl | rfl <;> rcases hx with rfl | rfl <;> tauto
      have hmem : (if u < x then ((u, y), (x, y')) else ((x, y'), (u, y))) ∈ C := by
        rw [hCmem]; split_ifs with hlt
        · exact ⟨hlt, hyy', hcr⟩
        · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hux.symm, hyy'.symm, segProperCrosses_comm hcr⟩
      set r := if u < x then ((u, y), (x, y')) else ((x, y'), (u, y))
      by_cases hr01 : r ∈ C01
      · have h1 := (Finset.mem_filter.mp hr01).2
        have : u = a₀ ∨ u = a₁ := by
          dsimp only [r] at h1; split_ifs at h1 <;> [left; right] <;> [exact h1.1; exact h1.2]
        rcases hu with rfl | rfl <;> rcases this with h | h <;> tauto
      · have h1 := hC01_sat r (Finset.mem_sdiff.mpr ⟨hmem, hr01⟩)
        have : x = a₂ ∨ x = a₃ := by
          dsimp only [r] at h1; split_ifs at h1 <;> [right; left] <;> [exact h1.2; exact h1.1]
        rcases hx with rfl | rfl <;> rcases this with h | h <;> tauto
    intro x y y' hx hyy'
    exact ⟨hmemC_fail a₂ x y y' (Or.inl rfl) hx hyy', hmemC_fail a₃ x y y' (Or.inr rfl) hx hyy'⟩
  exact k44_no_paired_double_crossings hD' ha01.ne ha2_n.1.symm ha3_n.1.symm
    ha2_n.2.symm ha3_n.2.symm ha23.ne
    hd_b.1 hd_b.2.1 hd_b.2.2.1 hd_b.2.2.2.1 hd_b.2.2.2.2.1 hd_b.2.2.2.2.2
    hd_i.1 hd_i.2.1 hd_i.2.2.1 hd_i.2.2.2.1 hd_i.2.2.2.2.1 hd_i.2.2.2.2.2
    hcr_p1 hcr_p2 hcr_q1 hcr_q2 hno_between

private theorem k44_deg_le_gen
    (D' : StraightLineDrawing (completeBipartiteGraph (Fin 4) (Fin 4))) (hD' : D'.IsRAC)
    (C' : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)))
    (hC'mem : ∀ p, p ∈ C' ↔ p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      SegProperCrosses (D'.vertex (Sum.inl p.1.1)) (D'.vertex (Sum.inr p.1.2))
        (D'.vertex (Sum.inl p.2.1)) (D'.vertex (Sum.inr p.2.2)))
    (a : Fin 4) : (C'.filter fun p => p.1.1 = a ∨ p.2.1 = a).card ≤ 2 := by
  classical
  let f : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) → Fin 4 := fun p =>
    if p.1.1 = a then p.1.2 else p.2.2
  have hsub : (C'.filter fun p => p.1.1 = a ∨ p.2.1 = a).image f ⊆
      Finset.univ.filter fun b : Fin 4 =>
        ∃ (a' : Fin 4) (b' : Fin 4), a ≠ a' ∧ b ≠ b' ∧
          SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr b))
            (D'.vertex (Sum.inl a')) (D'.vertex (Sum.inr b')) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hpC, hor⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlt, hvb, hcr⟩ := (hC'mem p).mp hpC
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]; split_ifs with h1
    · exact ⟨p.2.1, p.2.2, h1 ▸ hlt.ne, hvb, h1 ▸ hcr⟩
    · have h2 : p.2.1 = a := hor.resolve_left h1
      exact ⟨p.1.1, p.1.2, h2 ▸ hlt.ne.symm, hvb.symm, h2 ▸ segProperCrosses_comm hcr⟩
  have hinj : Set.InjOn f ↑(C'.filter fun p => p.1.1 = a ∨ p.2.1 = a) := by
    intro p hp q hq hfeq
    obtain ⟨hpC, horp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqC, horq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hltp, _, hcrp⟩ := (hC'mem p).mp hpC
    obtain ⟨hltq, _, hcrq⟩ := (hC'mem q).mp hqC
    by_contra hne
    have hneq_e : ∀ {e₁ e₂ : Fin 4 × Fin 4}, e₁ ≠ e₂ →
        s((Sum.inl e₁.1 : Fin 4 ⊕ Fin 4), Sum.inr e₁.2) ≠ s(Sum.inl e₂.1, Sum.inr e₂.2) := by
      intro e₁ e₂ h he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact h (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · cases h1
    dsimp only [f] at hfeq
    split_ifs at hfeq with hp1 hq1 hq1
    · have hpq1 : p.1 = q.1 := Prod.ext (hp1.trans hq1.symm) hfeq
      exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hltp.ne (congrArg Prod.fst e)))
        (hneq_e (fun e => hltq.ne (congrArg Prod.fst (hpq1.symm.trans e))))
        (hneq_e (fun h' => hne (Prod.ext hpq1 h')))
        hcrp (by rw [hp1, hfeq, ← hq1]; exact hcrq)
    · have hq2 : q.2.1 = a := horq.resolve_left hq1
      exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hltp.ne (congrArg Prod.fst e)))
        (hneq_e (fun e => hltq.ne (by rw [hq2, ← hp1]; exact (congrArg Prod.fst e).symm)))
        (hneq_e (fun h' => by
          have h1 : p.2.1 = q.1.1 := congrArg Prod.fst h'
          have hlt : q.1.1 < q.1.1 := calc
            q.1.1 < q.2.1 := hltq
            _ = a := hq2
            _ = p.1.1 := hp1.symm
            _ < p.2.1 := hltp
            _ = q.1.1 := h1
          exact lt_irrefl _ hlt))
        hcrp (by rw [hp1, hfeq, ← hq2]; exact segProperCrosses_comm hcrq)
    · have hp2 : p.2.1 = a := horp.resolve_left hp1
      exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hltp.ne (congrArg Prod.fst e).symm))
        (hneq_e (fun e => hltq.ne (by rw [hq1, ← hp2]; exact congrArg Prod.fst e)))
        (hneq_e (fun h' => by
          have h1 : p.1.1 = q.2.1 := congrArg Prod.fst h'
          have hlt : p.1.1 < p.1.1 := calc
            p.1.1 < p.2.1 := hltp
            _ = a := hp2
            _ = q.1.1 := hq1.symm
            _ < q.2.1 := hltq
            _ = p.1.1 := h1.symm
          exact lt_irrefl _ hlt))
        (segProperCrosses_comm hcrp) (by rw [hp2, hfeq, ← hq1]; exact hcrq)
    · have hp2 : p.2.1 = a := horp.resolve_left hp1
      have hq2 : q.2.1 = a := horq.resolve_left hq1
      have hpq2 : p.2 = q.2 := Prod.ext (hp2.trans hq2.symm) hfeq
      exact bipartite_edge_crossings_le_one hD'
        (hneq_e (fun e => hltp.ne (congrArg Prod.fst e).symm))
        (hneq_e (fun e => hltq.ne (congrArg Prod.fst (e.symm.trans hpq2))))
        (hneq_e (fun h' => hne (Prod.ext h' hpq2)))
        (segProperCrosses_comm hcrp) (by rw [hp2, hfeq, ← hq2]; exact segProperCrosses_comm hcrq)
  calc (C'.filter fun p => p.1.1 = a ∨ p.2.1 = a).card
      = ((C'.filter fun p => p.1.1 = a ∨ p.2.1 = a).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 2 := by convert k44_deg_le_two D' hD' a

/-- The complete bipartite graph `K_{4,4}` does not admit a straight-line RAC drawing
(`main.tex:609, 773`). -/
theorem not_hasStraightLineRACDrawing_completeBipartite_four_four :
    ¬ HasStraightLineRACDrawing (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  classical
  intro h
  obtain ⟨D, hD⟩ := (hasStraightLineRACDrawing_iff _).mp h
  let C : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    Finset.univ.filter fun p =>
      p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      SegProperCrosses (D.vertex (Sum.inl p.1.1)) (D.vertex (Sum.inr p.1.2))
        (D.vertex (Sum.inl p.2.1)) (D.vertex (Sum.inr p.2.2))
  have hsub33 : ∀ (da db : Fin 4),
      ∃ p ∈ C, p.1.1 ≠ da ∧ p.2.1 ≠ da ∧ p.1.2 ≠ db ∧ p.2.2 ≠ db := by
    intro da db
    let fA : Fin 3 → Fin 4 := Fin.succAbove da
    let fB : Fin 3 → Fin 4 := Fin.succAbove db
    obtain ⟨u₁, u₂, j₁, j₂, hu, hj, hcr⟩ :=
      exists_crossing_bipartite_sub33 D
        (Fin.succAbove_right_injective (p := da)) (Fin.succAbove_right_injective (p := db))
    have hfa_ne : ∀ i : Fin 3, fA i ≠ da := fun i => Fin.succAbove_ne da i
    have hfb_ne : ∀ j : Fin 3, fB j ≠ db := fun j => Fin.succAbove_ne db j
    have hfa_inj : Function.Injective fA := Fin.succAbove_right_injective
    have hfb_inj : Function.Injective fB := Fin.succAbove_right_injective
    rcases lt_or_gt_of_ne (fun h => hu (hfa_inj h)) with hlt | hgt
    · exact ⟨((fA u₁, fB j₁), (fA u₂, fB j₂)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun h => hj (hfb_inj h), hcr⟩,
        hfa_ne u₁, hfa_ne u₂, hfb_ne j₁, hfb_ne j₂⟩
    · exact ⟨((fA u₂, fB j₂), (fA u₁, fB j₁)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, fun h => hj (hfb_inj h).symm,
          segProperCrosses_comm hcr⟩,
        hfa_ne u₂, hfa_ne u₁, hfb_ne j₂, hfb_ne j₁⟩
  have hC_ge4 : 4 ≤ C.card := by
    have hlo : 16 ≤ ∑ x : Fin 4 × Fin 4,
        (C.filter fun p => p.1.1 ≠ x.1 ∧ p.2.1 ≠ x.1 ∧ p.1.2 ≠ x.2 ∧ p.2.2 ≠ x.2).card := by
      calc 16 = ∑ _x : Fin 4 × Fin 4, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x _ => by
            obtain ⟨p, hpC, h1, h2, h3, h4⟩ := hsub33 x.1 x.2
            exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpC, h1, h2, h3, h4⟩⟩
    have hcomm : (∑ x : Fin 4 × Fin 4,
        (C.filter fun p => p.1.1 ≠ x.1 ∧ p.2.1 ≠ x.1 ∧ p.1.2 ≠ x.2 ∧ p.2.2 ≠ x.2).card) =
        ∑ p ∈ C, (Finset.univ.filter fun x : Fin 4 × Fin 4 =>
          p.1.1 ≠ x.1 ∧ p.2.1 ≠ x.1 ∧ p.1.2 ≠ x.2 ∧ p.2.2 ≠ x.2).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hper : ∀ p ∈ C, (Finset.univ.filter fun x : Fin 4 × Fin 4 =>
        p.1.1 ≠ x.1 ∧ p.2.1 ≠ x.1 ∧ p.1.2 ≠ x.2 ∧ p.2.2 ≠ x.2).card = 4 := by
      intro p hp
      have ha : p.1.1 ≠ p.2.1 := (Finset.mem_filter.mp hp).2.1.ne
      have hb : p.1.2 ≠ p.2.2 := (Finset.mem_filter.mp hp).2.2.1
      have : ∀ a₁ a₂ b₁ b₂ : Fin 4, a₁ ≠ a₂ → b₁ ≠ b₂ →
          (Finset.univ.filter fun x : Fin 4 × Fin 4 =>
            a₁ ≠ x.1 ∧ a₂ ≠ x.1 ∧ b₁ ≠ x.2 ∧ b₂ ≠ x.2).card = 4 := by decide
      exact this p.1.1 p.2.1 p.1.2 p.2.2 ha hb
    have hhi : (∑ p ∈ C, (Finset.univ.filter fun x : Fin 4 × Fin 4 =>
        p.1.1 ≠ x.1 ∧ p.2.1 ≠ x.1 ∧ p.1.2 ≠ x.2 ∧ p.2.2 ≠ x.2).card) = 4 * C.card := by
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hCmem : ∀ p, p ∈ C ↔ p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      SegProperCrosses (D.vertex (Sum.inl p.1.1)) (D.vertex (Sum.inr p.1.2))
        (D.vertex (Sum.inl p.2.1)) (D.vertex (Sum.inr p.2.2)) := fun p => by
    simp [C]
  have hdeg_le : ∀ a : Fin 4, (C.filter fun p => p.1.1 = a ∨ p.2.1 = a).card ≤ 2 :=
    k44_deg_le_gen D hD C hCmem
  have hsum_deg : (∑ a : Fin 4, (C.filter fun p => p.1.1 = a ∨ p.2.1 = a).card) = 2 * C.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hper : ∀ p ∈ C, (∑ a : Fin 4, if p.1.1 = a ∨ p.2.1 = a then 1 else 0) = 2 := by
      intro p hp
      have hne : p.1.1 ≠ p.2.1 := (Finset.mem_filter.mp hp).2.1.ne
      have : ∀ x y : Fin 4, x ≠ y → (∑ a : Fin 4, if x = a ∨ y = a then 1 else 0) = 2 := by decide
      exact this p.1.1 p.2.1 hne
    rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : (∑ a : Fin 4, (C.filter fun p => p.1.1 = a ∨ p.2.1 = a).card) ≤ 8 := by
    calc _ ≤ ∑ _a : Fin 4, 2 := Finset.sum_le_sum fun a _ => hdeg_le a
      _ = 8 := by simp
  have hCcard : C.card = 4 := by omega
  have hdeg2 : ∀ a : Fin 4, (C.filter fun p => p.1.1 = a ∨ p.2.1 = a).card = 2 := by
    intro a; by_contra hne
    have hlt : (C.filter fun p => p.1.1 = a ∨ p.2.1 = a).card < 2 :=
      lt_of_le_of_ne (hdeg_le a) hne
    have hsum_lt : (∑ x : Fin 4, (C.filter fun p => p.1.1 = x ∨ p.2.1 = x).card) < 8 := by
      calc _ < ∑ _x : Fin 4, 2 :=
            Finset.sum_lt_sum (fun x _ => hdeg_le x) ⟨a, Finset.mem_univ _, hlt⟩
        _ = 8 := by simp
    omega
  by_cases hdouble : ∃ a₀ a₁ : Fin 4, a₀ < a₁ ∧
      2 ≤ (C.filter fun p => p.1.1 = a₀ ∧ p.2.1 = a₁).card
  · exact k44_kill_of_double D hD C hCmem hCcard hdeg2 hdouble
  · push Not at hdouble
    have hswap_inj' : Function.Injective (Sum.swap : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4) := by
      rintro (x | x) (y | y) h <;> simp at h <;> simp [h]
    let D_sw : StraightLineDrawing (completeBipartiteGraph (Fin 4) (Fin 4)) :=
      D.comap Sum.swap hswap_inj'
        (by rintro (x | y) (x' | y') h <;> simp [completeBipartiteGraph] at h ⊢)
    have hD_sw : D_sw.IsRAC := hD.comap hswap_inj'
      (by rintro (x | y) (x' | y') h <;> simp [completeBipartiteGraph] at h ⊢)
    let C_sw : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
      Finset.univ.filter fun p =>
        p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        SegProperCrosses (D_sw.vertex (Sum.inl p.1.1)) (D_sw.vertex (Sum.inr p.1.2))
          (D_sw.vertex (Sum.inl p.2.1)) (D_sw.vertex (Sum.inr p.2.2))
    have hCsw_mem : ∀ p, p ∈ C_sw ↔ p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        SegProperCrosses (D_sw.vertex (Sum.inl p.1.1)) (D_sw.vertex (Sum.inr p.1.2))
          (D_sw.vertex (Sum.inl p.2.1)) (D_sw.vertex (Sum.inr p.2.2)) := fun p => by
      simp [C_sw]
    let swapC : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) → (Fin 4 × Fin 4) × (Fin 4 × Fin 4) := fun p =>
      if p.1.2 < p.2.2 then ((p.1.2, p.1.1), (p.2.2, p.2.1)) else ((p.2.2, p.2.1), (p.1.2, p.1.1))
    have hswap_mem : ∀ p ∈ C, swapC p ∈ C_sw := by
      intro p hp
      obtain ⟨hlt, hvb, hcr⟩ := (Finset.mem_filter.mp hp).2
      dsimp only [swapC]; split_ifs with hb
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hlt.ne, ?_⟩
        simp only [D_sw, StraightLineDrawing.comap_vertex, Sum.swap_inl, Sum.swap_inr]
        exact segProperCrosses_flip_right (segProperCrosses_flip_left hcr)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (not_lt.mp hb) hvb.symm, hlt.ne.symm, ?_⟩
        simp only [D_sw, StraightLineDrawing.comap_vertex, Sum.swap_inl, Sum.swap_inr]
        exact segProperCrosses_comm
          (segProperCrosses_flip_right (segProperCrosses_flip_left hcr))
    have hswap_inj : Set.InjOn swapC ↑C := by
      intro p hp q hq heq
      obtain ⟨hltp, _, _⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hltq, _, _⟩ := (Finset.mem_filter.mp hq).2
      dsimp only [swapC] at heq
      split_ifs at heq with h1 h2 h2
      · rcases p with ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩; rcases q with ⟨⟨c1,d1⟩,⟨c2,d2⟩⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
      · rcases p with ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩; rcases q with ⟨⟨c1,d1⟩,⟨c2,d2⟩⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact absurd (lt_trans hltp hltq) (lt_irrefl _)
      · rcases p with ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩; rcases q with ⟨⟨c1,d1⟩,⟨c2,d2⟩⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact absurd (lt_trans hltp hltq) (lt_irrefl _)
      · rcases p with ⟨⟨a1,b1⟩,⟨a2,b2⟩⟩; rcases q with ⟨⟨c1,d1⟩,⟨c2,d2⟩⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    have hCsw_ge4 : 4 ≤ C_sw.card := by
      calc 4 = C.card := hCcard.symm
        _ = (C.image swapC).card := (Finset.card_image_of_injOn hswap_inj).symm
        _ ≤ C_sw.card := Finset.card_le_card (Finset.image_subset_iff.mpr hswap_mem)
    have hdeg_sw_le : ∀ b : Fin 4, (C_sw.filter fun p => p.1.1 = b ∨ p.2.1 = b).card ≤ 2 :=
      k44_deg_le_gen D_sw hD_sw C_sw hCsw_mem
    have hsum_sw :
        (∑ b : Fin 4, (C_sw.filter fun p => p.1.1 = b ∨ p.2.1 = b).card) = 2 * C_sw.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hper : ∀ p ∈ C_sw, (∑ b : Fin 4, if p.1.1 = b ∨ p.2.1 = b then 1 else 0) = 2 := by
        intro p hp; have hne : p.1.1 ≠ p.2.1 := (Finset.mem_filter.mp hp).2.1.ne
        have : ∀ x y : Fin 4, x ≠ y → (∑ b : Fin 4, if x = b ∨ y = b then 1 else 0) = 2 := by decide
        exact this p.1.1 p.2.1 hne
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_sw_le : (∑ b : Fin 4, (C_sw.filter fun p => p.1.1 = b ∨ p.2.1 = b).card) ≤ 8 := by
      calc _ ≤ ∑ _b : Fin 4, 2 := Finset.sum_le_sum fun b _ => hdeg_sw_le b
        _ = 8 := by simp
    have hCsw_card : C_sw.card = 4 := by omega
    have hdeg_sw2 : ∀ b : Fin 4, (C_sw.filter fun p => p.1.1 = b ∨ p.2.1 = b).card = 2 := by
      intro b; by_contra hne
      have hlt : (C_sw.filter fun p => p.1.1 = b ∨ p.2.1 = b).card < 2 :=
        lt_of_le_of_ne (hdeg_sw_le b) hne
      have hsum_lt : (∑ x : Fin 4, (C_sw.filter fun p => p.1.1 = x ∨ p.2.1 = x).card) < 8 := by
        calc _ < ∑ _x : Fin 4, 2 :=
            Finset.sum_lt_sum (fun x _ => hdeg_sw_le x) ⟨b, Finset.mem_univ _, hlt⟩
          _ = 8 := by simp
      omega
    have hCsw_double : ∃ b₀ b₁ : Fin 4, b₀ < b₁ ∧
        2 ≤ (C_sw.filter fun p => p.1.1 = b₀ ∧ p.2.1 = b₁).card := by
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      set a₀ := p₀.1.1; set a₁ := p₀.2.1
      have ha01 : a₀ < a₁ := (Finset.mem_filter.mp hp₀).2.1
      have htouch0 : (C.filter fun p => p.1.1 = a₀ ∨ p.2.1 = a₀).card = 2 := hdeg2 a₀
      obtain ⟨p₃, hp₃_mem, hp30⟩ : ∃ p₃ ∈ C.filter (fun p => p.1.1 = a₀ ∨ p.2.1 = a₀), p₃ ≠ p₀ := by
        have hpos : 0 < ((C.filter fun p => p.1.1 = a₀ ∨ p.2.1 = a₀).erase p₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp₀, Or.inl rfl⟩), htouch0]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
      have hp₃C : p₃ ∈ C := (Finset.mem_filter.mp hp₃_mem).1
      have htouch1 : (C.filter fun p => p.1.1 = a₁ ∨ p.2.1 = a₁).card = 2 := hdeg2 a₁
      obtain ⟨p₁, hp₁_mem, hp10⟩ : ∃ p₁ ∈ C.filter (fun p => p.1.1 = a₁ ∨ p.2.1 = a₁), p₁ ≠ p₀ := by
        have hpos : 0 < ((C.filter fun p => p.1.1 = a₁ ∨ p.2.1 = a₁).erase p₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp₀, Or.inr rfl⟩), htouch1]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
      have hp₁C : p₁ ∈ C := (Finset.mem_filter.mp hp₁_mem).1
      have hp1_no0 : p₁.1.1 ≠ a₀ ∧ p₁.2.1 ≠ a₀ := by
        have hlt1 := (Finset.mem_filter.mp hp₁C).2.1
        have h1 := (Finset.mem_filter.mp hp₁_mem).2
        have hlt2 := hdouble a₀ a₁ ha01
        refine ⟨?_, ?_⟩
        · intro h; rcases h1 with h' | h'
          · exact ha01.ne (h.symm.trans h')
          · have hsub : ({p₀, p₁} : Finset _) ⊆ C.filter (fun p => p.1.1 = a₀ ∧ p.2.1 = a₁) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hp₀, rfl, rfl⟩
              · exact Finset.mem_filter.mpr ⟨hp₁C, h, h'⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hp10.symm] at this; omega
        · intro h; rcases h1 with h' | h'
          · omega
          · exact ha01.ne (h.symm.trans h')
      have hp13 : p₁ ≠ p₃ := by
        rintro rfl; rcases (Finset.mem_filter.mp hp₃_mem).2 with h | h
        · exact hp1_no0.1 h
        · exact hp1_no0.2 h
      have hex2 : ∃ p₂ ∈ C, p₂ ≠ p₀ ∧ p₂ ≠ p₁ ∧ p₂ ≠ p₃ := by
        have hsub : ({p₀, p₁, p₃} : Finset _) ⊆ C := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({p₀, p₁, p₃} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hp13]
          simp [hp10.symm, hp30.symm]
        have hpos : 0 < (C \ {p₀, p₁, p₃}).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hCcard, hcard3]; omega
        obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp₂
        exact ⟨p₂, hp₂.1, hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2⟩
      obtain ⟨p₂, hp₂C, hp20, hp21, hp23⟩ := hex2
      have hC_eq : C = {p₀, p₁, p₂, p₃} := by
        have hsub : ({p₀, p₁, p₂, p₃} : Finset _) ⊆ C := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({p₀, p₁, p₂, p₃} : Finset _).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hp23]
          · simp [hp21.symm, hp13]
          · simp [hp10.symm, hp20.symm, hp30.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hCcard, hc4])).symm
      have hdisj12 : ∀ b : Fin 4, ¬ ((b = p₁.1.2 ∨ b = p₁.2.2) ∧ (b = p₂.1.2 ∨ b = p₂.2.2)) := by
        rintro b ⟨h1, h2⟩
        obtain ⟨q, hqC, hqa1, hqa2, hqb1, hqb2⟩ := hsub33 a₀ b
        rw [hC_eq] at hqC; simp only [Finset.mem_insert, Finset.mem_singleton] at hqC
        rcases hqC with rfl | rfl | rfl | rfl
        · exact hqa1 rfl
        · rcases h1 with rfl | rfl <;> [exact hqb1 rfl; exact hqb2 rfl]
        · rcases h2 with rfl | rfl <;> [exact hqb1 rfl; exact hqb2 rfl]
        · rcases (Finset.mem_filter.mp hp₃_mem).2 with h | h <;> [exact hqa1 h; exact hqa2 h]
      have hdisj23 : ∀ b : Fin 4, ¬ ((b = p₂.1.2 ∨ b = p₂.2.2) ∧ (b = p₃.1.2 ∨ b = p₃.2.2)) := by
        rintro b ⟨h2, h3⟩
        obtain ⟨q, hqC, hqa1, hqa2, hqb1, hqb2⟩ := hsub33 a₁ b
        rw [hC_eq] at hqC; simp only [Finset.mem_insert, Finset.mem_singleton] at hqC
        rcases hqC with rfl | rfl | rfl | rfl
        · exact hqa2 rfl
        · rcases (Finset.mem_filter.mp hp₁_mem).2 with h | h <;> [exact hqa1 h; exact hqa2 h]
        · rcases h2 with rfl | rfl <;> [exact hqb1 rfl; exact hqb2 rfl]
        · rcases h3 with rfl | rfl <;> [exact hqb1 rfl; exact hqb2 rfl]
      have hB1 : ({p₁.1.2, p₁.2.2} : Finset (Fin 4)).card = 2 :=
        Finset.card_pair (Finset.mem_filter.mp hp₁C).2.2.1
      have hB2 : ({p₂.1.2, p₂.2.2} : Finset (Fin 4)).card = 2 :=
        Finset.card_pair (Finset.mem_filter.mp hp₂C).2.2.1
      have hB3 : ({p₃.1.2, p₃.2.2} : Finset (Fin 4)).card = 2 :=
        Finset.card_pair (Finset.mem_filter.mp hp₃C).2.2.1
      have hB1_eq : ({p₁.1.2, p₁.2.2} : Finset (Fin 4)) = Finset.univ \ {p₂.1.2, p₂.2.2} := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hb; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb2 => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb hb2
          exact hdisj12 b ⟨hb, hb2⟩
        · rw [Finset.card_sdiff, Finset.inter_univ, hB2, hB1]; simp
      have hB3_eq : ({p₃.1.2, p₃.2.2} : Finset (Fin 4)) = Finset.univ \ {p₂.1.2, p₂.2.2} := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hb; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb2 => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb hb2
          exact hdisj23 b ⟨hb2, hb⟩
        · rw [Finset.card_sdiff, Finset.inter_univ, hB2, hB3]; simp
      have hB13 : ({p₁.1.2, p₁.2.2} : Finset (Fin 4)) = {p₃.1.2, p₃.2.2} := hB1_eq.trans hB3_eq.symm
      set s₁ := swapC p₁; set s₃ := swapC p₃
      have hs1_mem : s₁ ∈ C_sw := hswap_mem p₁ hp₁C
      have hs3_mem : s₃ ∈ C_sw := hswap_mem p₃ hp₃C
      have hs13 : s₁ ≠ s₃ := fun h => hp13 (hswap_inj hp₁C hp₃C h)
      have hs1_lt : s₁.1.1 < s₁.2.1 := (Finset.mem_filter.mp hs1_mem).2.1
      have hs3_lt : s₃.1.1 < s₃.2.1 := (Finset.mem_filter.mp hs3_mem).2.1
      have hs_set : ({s₁.1.1, s₁.2.1} : Finset (Fin 4)) = {s₃.1.1, s₃.2.1} := by
        have h1' : ({s₁.1.1, s₁.2.1} : Finset (Fin 4)) = {p₁.1.2, p₁.2.2} := by
          dsimp only [s₁, swapC]; split_ifs <;> [rfl; exact Finset.pair_comm _ _]
        have h3' : ({s₃.1.1, s₃.2.1} : Finset (Fin 4)) = {p₃.1.2, p₃.2.2} := by
          dsimp only [s₃, swapC]; split_ifs <;> [rfl; exact Finset.pair_comm _ _]
        rw [h1', h3', hB13]
      have hpair_eq : s₃.1.1 = s₁.1.1 ∧ s₃.2.1 = s₁.2.1 := by
        have hm1 : s₃.1.1 ∈ ({s₁.1.1, s₁.2.1} : Finset (Fin 4)) := by rw [hs_set]; simp
        have hm2 : s₃.2.1 ∈ ({s₁.1.1, s₁.2.1} : Finset (Fin 4)) := by rw [hs_set]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · rw [h1, h2] at hs3_lt; exact absurd hs3_lt (lt_irrefl _)
        · exact ⟨h1, h2⟩
        · rw [h1, h2] at hs3_lt; exact absurd (lt_trans hs1_lt hs3_lt) (lt_irrefl _)
        · rw [h1, h2] at hs3_lt; exact absurd hs3_lt (lt_irrefl _)
      refine ⟨s₁.1.1, s₁.2.1, hs1_lt, ?_⟩
      have hsub : ({s₁, s₃} : Finset _) ⊆
          C_sw.filter (fun p => p.1.1 = s₁.1.1 ∧ p.2.1 = s₁.2.1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hs1_mem, rfl, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hs3_mem, hpair_eq.1, hpair_eq.2⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hs13] at this
    exact k44_kill_of_double D_sw hD_sw C_sw hCsw_mem hCsw_card hdeg_sw2 hCsw_double

/-! ### 4. Sharpness Witness: Straight-Line RAC Drawing of `K_{3,4}` -/

/-- Explicit integer straight-line RAC drawing of `K_{3,4}` (proving sharpness of both `K_{3,5}`
and `K_{4,4}` non-existence). -/
theorem hasStraightLineRACDrawing_completeBipartite_three_four :
    HasStraightLineRACDrawing (completeBipartiteGraph (Fin 3) (Fin 4)) := by
  let ax : Fin 3 → ℤ := ![(-3), 0, 3]
  let ay : Fin 3 → ℤ := ![1, 0, (-1)]
  let bx : Fin 4 → ℤ := ![0, 0, 1, (-1)]
  let by_ : Fin 4 → ℤ := ![3, (-3), 1, (-1)]
  let px : Fin 3 ⊕ Fin 4 → ℤ := Sum.elim ax bx
  let py : Fin 3 ⊕ Fin 4 → ℤ := Sum.elim ay by_
  let v : Fin 3 ⊕ Fin 4 → ℂ := fun i => (px i : ℝ) + (py i : ℝ) * Complex.I
  have hre_v : ∀ i, (v i).re = (px i : ℝ) := fun i => by simp [v]
  have him_v : ∀ i, (v i).im = (py i : ℝ) := fun i => by simp [v]
  have hinj_z : ∀ i j : Fin 3 ⊕ Fin 4, px i = px j → py i = py j → i = j := by decide
  have hv_inj : Function.Injective v := by
    intro i j h
    have h1 : (px i : ℝ) = (px j : ℝ) := by simpa [hre_v] using congrArg Complex.re h
    have h2 : (py i : ℝ) = (py j : ℝ) := by simpa [him_v] using congrArg Complex.im h
    exact hinj_z i j (Int.cast_injective h1) (Int.cast_injective h2)
  have hno_open_z : ∀ (a : Fin 3) (b : Fin 4) (k : Fin 3 ⊕ Fin 4),
      (bx b - ax a) * (py k - ay a) - (by_ b - ay a) * (px k - ax a) ≠ 0 ∨
      (px k - ax a) * (bx b - ax a) + (py k - ay a) * (by_ b - ay a) ≤ 0 ∨
      (px k - bx b) * (ax a - bx b) + (py k - by_ b) * (ay a - by_ b) ≤ 0 := by decide
  have hv_not_open : ∀ ⦃u w : Fin 3 ⊕ Fin 4⦄,
      (completeBipartiteGraph (Fin 3) (Fin 4)).Adj u w →
      ∀ k : Fin 3 ⊕ Fin 4, ¬ OnOpenSeg (v u) (v w) (v k) := by
    have haux : ∀ (a : Fin 3) (b : Fin 4) (k : Fin 3 ⊕ Fin 4),
        ¬ OnOpenSeg (v (Sum.inl a)) (v (Sum.inr b)) (v k) := by
      intro a b k ho
      rw [onOpenSeg_iff_sign (fun h => by cases hv_inj h)] at ho
      rcases ho with ⟨hc, hd1, hd2⟩
      rw [cross2_eq] at hc; rw [dot2_eq] at hd1; rw [dot2_eq] at hd2
      simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v, px, py, Sum.elim_inl,
        Sum.elim_inr] at hc hd1 hd2
      rcases hno_open_z a b k with h | h | h
      · exact h (Int.cast_injective (α := ℝ) (by push_cast; exact hc))
      · have : ((px k - ax a : ℤ) * (bx b - ax a) + (py k - ay a) * (by_ b - ay a) : ℝ) ≤ 0 := by
          exact_mod_cast h
        push_cast at this; linarith
      · have : ((px k - bx b : ℤ) * (ax a - bx b) + (py k - by_ b) * (ay a - by_ b) : ℝ) ≤ 0 := by
          exact_mod_cast h
        push_cast at this; linarith
    rintro (a | b) (a' | b') hadj k
    · simp [completeBipartiteGraph] at hadj
    · exact haux a b' k
    · intro ho
      apply haux a' b k
      obtain ⟨t, ht, heq⟩ := (onOpenSeg_iff _ _ _).mp ho
      exact (onOpenSeg_iff _ _ _).mpr
        ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact heq⟩
    · simp [completeBipartiteGraph] at hadj
  let D : StraightLineDrawing (completeBipartiteGraph (Fin 3) (Fin 4)) := ⟨v, hv_inj, hv_not_open⟩
  have hrac_z : ∀ (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 4), a₁ ≠ a₂ → b₁ ≠ b₂ →
      (bx b₁ - ax a₁) * (bx b₂ - ax a₂) + (by_ b₁ - ay a₁) * (by_ b₂ - ay a₂) = 0 ∨
      ((bx b₁ - ax a₁) * (by_ b₂ - ay a₂) - (by_ b₁ - ay a₁) * (bx b₂ - ax a₂) ≠ 0 ∧
        (0 ≤ ((bx b₁ - ax a₁) * (ay a₂ - ay a₁) - (by_ b₁ - ay a₁) * (ax a₂ - ax a₁)) *
              ((bx b₁ - ax a₁) * (by_ b₂ - ay a₁) - (by_ b₁ - ay a₁) * (bx b₂ - ax a₁)) ∨
         0 ≤ ((bx b₂ - ax a₂) * (ay a₁ - ay a₂) - (by_ b₂ - ay a₂) * (ax a₁ - ax a₂)) *
              ((bx b₂ - ax a₂) * (by_ b₁ - ay a₂) - (by_ b₂ - ay a₂) * (bx b₁ - ax a₂)))) ∨
      ((bx b₁ - ax a₁) * (by_ b₂ - ay a₂) - (by_ b₁ - ay a₁) * (bx b₂ - ax a₂) = 0 ∧
        (bx b₁ - ax a₁) * (ay a₂ - ay a₁) - (by_ b₁ - ay a₁) * (ax a₂ - ax a₁) ≠ 0) := by decide
  refine (hasStraightLineRACDrawing_iff _).mpr ⟨D, (D.isRAC_iff).mpr ?_⟩
  have hcheck : ∀ (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 4),
      s((Sum.inl a₁ : Fin 3 ⊕ Fin 4), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b₂) →
      SegProperCrosses (v (Sum.inl a₁)) (v (Sum.inr b₁)) (v (Sum.inl a₂)) (v (Sum.inr b₂)) →
      Orthogonal (v (Sum.inr b₁) - v (Sum.inl a₁)) (v (Sum.inr b₂) - v (Sum.inl a₂)) := by
    intro a₁ a₂ b₁ b₂ hne hc
    have hdisj : a₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
      refine ⟨?_, ?_⟩
      · rintro rfl
        have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
        obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
        rw [segPt_eq, segPt_eq] at heq
        have hvec := add_left_cancel heq
        have hcol : cross2 (v (Sum.inr b₁) - v (Sum.inl a₁)) (v (Sum.inr b₂) - v (Sum.inl a₁)) =
          0 := by
          have h1 := congrArg (cross2 (v (Sum.inr b₁) - v (Sum.inl a₁))) hvec
          rw [cross2_smul_right, cross2_self, mul_zero, cross2_smul_right] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left ht.1.ne'
        have hne1 : v (Sum.inr b₁) - v (Sum.inl a₁) ≠ 0 :=
          sub_ne_zero.mpr (fun h => by cases hv_inj h)
        obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hne1 hcol
        have hsr : s = r * t := by
          have h1 : s • (v (Sum.inr b₁) - v (Sum.inl a₁)) =
              (r * t) • (v (Sum.inr b₁) - v (Sum.inl a₁)) := by
            rw [mul_comm, ← smul_smul, ← hr]; exact hvec
          have h2 : (s - r * t) • (v (Sum.inr b₁) - v (Sum.inl a₁)) = 0 := by
            rw [sub_smul, h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne1)
        have hrp : 0 < r := by nlinarith [hs.1, ht.1]
        rcases lt_trichotomy r 1 with hlt | rfl | hgt
        · exact hv_not_open (Or.inl ⟨rfl, rfl⟩) (Sum.inr b₂)
            ((onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrp, hlt⟩, by rw [segPt_eq, ← hr]; ring⟩)
        · rw [one_smul] at hr; exact hb (Sum.inr.inj (hv_inj (by linear_combination hr)).symm)
        · exact hv_not_open (Or.inl ⟨rfl, rfl⟩) (Sum.inr b₁)
            ((onOpenSeg_iff _ _ _).mpr ⟨r⁻¹, ⟨inv_pos.mpr hrp, inv_lt_one_of_one_lt₀ hgt⟩,
              by rw [segPt_eq, hr, smul_smul, inv_mul_cancel₀ hrp.ne', one_smul]; ring⟩)
      · rintro rfl
        have ha : a₁ ≠ a₂ := fun h => hne (by rw [h])
        obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp
          (segProperCrosses_flip_right (segProperCrosses_flip_left hc))
        rw [segPt_eq, segPt_eq] at heq
        have hvec := add_left_cancel heq
        have hcol : cross2 (v (Sum.inl a₁) - v (Sum.inr b₁)) (v (Sum.inl a₂) - v (Sum.inr b₁)) =
          0 := by
          have h1 := congrArg (cross2 (v (Sum.inl a₁) - v (Sum.inr b₁))) hvec
          rw [cross2_smul_right, cross2_self, mul_zero, cross2_smul_right] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left ht.1.ne'
        have hne1 : v (Sum.inl a₁) - v (Sum.inr b₁) ≠ 0 :=
          sub_ne_zero.mpr (fun h => by cases hv_inj h)
        obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hne1 hcol
        have hsr : s = r * t := by
          have h1 : s • (v (Sum.inl a₁) - v (Sum.inr b₁)) =
              (r * t) • (v (Sum.inl a₁) - v (Sum.inr b₁)) := by
            rw [mul_comm, ← smul_smul, ← hr]; exact hvec
          have h2 : (s - r * t) • (v (Sum.inl a₁) - v (Sum.inr b₁)) = 0 := by
            rw [sub_smul, h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne1)
        have hrp : 0 < r := by nlinarith [hs.1, ht.1]
        rcases lt_trichotomy r 1 with hlt | rfl | hgt
        · exact hv_not_open (Or.inr ⟨rfl, rfl⟩) (Sum.inl a₂)
            ((onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrp, hlt⟩, by rw [segPt_eq, ← hr]; ring⟩)
        · rw [one_smul] at hr; exact ha (Sum.inl.inj (hv_inj (by linear_combination hr)).symm)
        · exact hv_not_open (Or.inr ⟨rfl, rfl⟩) (Sum.inl a₁)
            ((onOpenSeg_iff _ _ _).mpr ⟨r⁻¹, ⟨inv_pos.mpr hrp, inv_lt_one_of_one_lt₀ hgt⟩,
              by rw [segPt_eq, hr, smul_smul, inv_mul_cancel₀ hrp.ne', one_smul]; ring⟩)
    rcases hrac_z a₁ a₂ b₁ b₂ hdisj.1 hdisj.2 with hd0 | ⟨hdet, hs⟩ | ⟨hpar, hoff⟩
    · rw [orthogonal_iff, dot2_eq]
      simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v, px, py, Sum.elim_inl, Sum.elim_inr]
      have : ((bx b₁ - ax a₁ : ℤ) * (bx b₂ - ax a₂) + (by_ b₁ - ay a₁) * (by_ b₂ - ay a₂) : ℝ) =
        0 := by
        exact_mod_cast hd0
      push_cast at this; linarith
    · exfalso
      have hdet' : cross2 (v (Sum.inr b₁) - v (Sum.inl a₁)) (v (Sum.inr b₂) - v (Sum.inl a₂)) ≠
        0 := by
        rw [cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v, px, py, Sum.elim_inl, Sum.elim_inr]
        intro h0; exact hdet (Int.cast_injective (α := ℝ) (by push_cast; exact h0))
      have ⟨hs1, hs2⟩ := (segProperCrosses_iff_sign_of_cross2_ne_zero hdet').mp hc
      rw [cross2_eq, cross2_eq] at hs1 hs2
      simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v, px, py, Sum.elim_inl,
        Sum.elim_inr] at hs1 hs2
      rcases hs with h1 | h2
      · have : (0 : ℝ) ≤ (((bx b₁ - ax a₁ : ℤ) * (ay a₂ - ay a₁) -
            (by_ b₁ - ay a₁) * (ax a₂ - ax a₁)) *
            ((bx b₁ - ax a₁) * (by_ b₂ - ay a₁) - (by_ b₁ - ay a₁) * (bx b₂ - ax a₁)) : ℤ) := by
          exact_mod_cast h1
        push_cast at this; linarith
      · have : (0 : ℝ) ≤ (((bx b₂ - ax a₂ : ℤ) * (ay a₁ - ay a₂) -
            (by_ b₂ - ay a₂) * (ax a₁ - ax a₂)) *
            ((bx b₂ - ax a₂) * (by_ b₁ - ay a₂) - (by_ b₂ - ay a₂) * (bx b₁ - ax a₂)) : ℤ) := by
          exact_mod_cast h2
        push_cast at this; linarith
    · exfalso
      obtain ⟨s, _, t, _, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
      rw [segPt_eq, segPt_eq] at heq
      have hpar' : cross2 (v (Sum.inr b₁) - v (Sum.inl a₁)) (v (Sum.inr b₂) - v (Sum.inl a₂)) =
        0 := by
        rw [cross2_eq]
        simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v, px, py, Sum.elim_inl, Sum.elim_inr]
        have : ((bx b₁ - ax a₁ : ℤ) * (by_ b₂ - ay a₂) - (by_ b₁ - ay a₁) * (bx b₂ - ax a₂) : ℝ) =
          0 := by
          exact_mod_cast hpar
        push_cast at this; linarith
      have h0 : cross2 (v (Sum.inr b₁) - v (Sum.inl a₁)) (v (Sum.inl a₂) - v (Sum.inl a₁)) = 0 := by
        have hsub : v (Sum.inl a₂) - v (Sum.inl a₁) =
            s • (v (Sum.inr b₁) - v (Sum.inl a₁)) + (-t) • (v (Sum.inr b₂) - v (Sum.inl a₂)) := by
          rw [neg_smul]; linear_combination -heq
        rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero,
          cross2_smul_right, hpar', mul_zero, add_zero]
      rw [cross2_eq] at h0
      simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v, px, py, Sum.elim_inl,
        Sum.elim_inr] at h0
      exact hoff (Int.cast_injective (α := ℝ) (by push_cast; exact h0))
  rintro (a₁ | b₁) (a₁' | b₁') (a₂ | b₂) (a₂' | b₂') hadj1 hadj2 hne hc
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj2
  · exact hcheck a₁ a₂ b₁' b₂' hne hc
  · have := hcheck a₁ a₂' b₁' b₂ (by rwa [Sym2.eq_swap (a := Sum.inl a₂') (b := Sum.inr b₂)])
      (segProperCrosses_flip_right hc)
    rw [show v (Sum.inl a₂') - v (Sum.inr b₂) = -(v (Sum.inr b₂) - v (Sum.inl a₂')) by ring]
    exact this.neg_right
  · simp [completeBipartiteGraph] at hadj2
  · simp [completeBipartiteGraph] at hadj2
  · have := hcheck a₁' a₂ b₁ b₂' (by rwa [Sym2.eq_swap (a := Sum.inl a₁') (b := Sum.inr b₁)])
      (segProperCrosses_flip_left hc)
    rw [show v (Sum.inl a₁') - v (Sum.inr b₁) = -(v (Sum.inr b₁) - v (Sum.inl a₁')) by ring]
    exact this.neg_left
  · have := hcheck a₁' a₂' b₁ b₂
      (by rwa [Sym2.eq_swap (a := Sum.inl a₁') (b := Sum.inr b₁),
        Sym2.eq_swap (a := Sum.inl a₂') (b := Sum.inr b₂)])
      (segProperCrosses_flip_right (segProperCrosses_flip_left hc))
    rw [show v (Sum.inl a₁') - v (Sum.inr b₁) = -(v (Sum.inr b₁) - v (Sum.inl a₁')) by ring,
        show v (Sum.inl a₂') - v (Sum.inr b₂) = -(v (Sum.inr b₂) - v (Sum.inl a₂')) by ring]
    exact this.neg_left.neg_right
  · simp [completeBipartiteGraph] at hadj2
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj1
  · simp [completeBipartiteGraph] at hadj1

end Papers.arxiv_2308_10600

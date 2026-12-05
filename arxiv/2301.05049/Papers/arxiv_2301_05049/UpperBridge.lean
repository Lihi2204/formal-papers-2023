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

public import Papers.arxiv_2301_05049.HullTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overmars–van Leeuwen Upper-Tangent Bridge Finding

This module implements `O(h_L + h_R)` upper-tangent bridge finding (`Terrain.findBridge`) on two
horizontally separated AVL `HullTree`s, establishing existence, geometric support, and exact
logarithmic-time recovery of the unique Andrew-monotone-chain upper bridge.

## Main definitions

* `Terrain.IsUpperBridge`, `Terrain.findBridge`.

## Main results

* `Terrain.exists_upperBridge`, `Terrain.upperBridge_below_line`.
* `Terrain.findBridge_spec`: exact `O(h_L + h_R)` upper-tangent bridge computation.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

namespace Terrain

variable {n : ℕ}

/-- Geometric upper-tangent predicate: `(a, b)` (`a ∈ hL`, `b ∈ hR`) is the unique upper bridge
matching Andrew's monotone chain (no collinear intermediate points on the bridge). -/
@[expose]
def IsUpperBridge (T : Terrain n) (hL hR : List (Fin n)) (a b : Fin n) : Prop :=
  a ∈ hL ∧ b ∈ hR ∧ a < b ∧
    (∀ v ∈ hL, v < a →
      (T.y a - T.y v) * (T.x b - T.x a) > (T.y b - T.y a) * (T.x a - T.x v)) ∧
    (∀ v ∈ hL, a < v →
      (T.y v - T.y a) * (T.x b - T.x a) ≤ (T.y b - T.y a) * (T.x v - T.x a)) ∧
    (∀ w ∈ hR, w < b →
      (T.y w - T.y a) * (T.x b - T.x a) ≤ (T.y b - T.y a) * (T.x w - T.x a)) ∧
    (∀ w ∈ hR, b < w →
      (T.y w - T.y b) * (T.x b - T.x a) < (T.y b - T.y a) * (T.x w - T.x b))

/-- Helper: on a strictly concave hull `h`, the slope between `h[i]` and `h[j]` lies strictly
between consecutive slopes at `i` and `j`. -/
private theorem concave_chord_slope_bounds (T : Terrain n) {h : List (Fin n)}
    (hc : IsConcaveHull T h) :
    ∀ (i j : ℕ) (hi : i < h.length) (hj : j < h.length), i < j →
      (∀ (hi1 : i + 1 < h.length), i + 1 < j →
        (T.y h[j] - T.y h[i]) / (T.x h[j] - T.x h[i]) <
          (T.y h[i + 1] - T.y h[i]) / (T.x h[i + 1] - T.x h[i])) ∧
      (∀ (hj1 : j - 1 < h.length), i < j - 1 →
        (T.y h[j] - T.y (h[j - 1]'hj1)) / (T.x h[j] - T.x (h[j - 1]'hj1)) <
          (T.y h[j] - T.y h[i]) / (T.x h[j] - T.x h[i])) := by
  have hsl_lt : ∀ (u v : ℕ) (hu : u + 1 < h.length) (hv : v + 1 < h.length), u < v →
      (T.y h[v + 1] - T.y h[v]) / (T.x h[v + 1] - T.x h[v]) <
        (T.y h[u + 1] - T.y h[u]) / (T.x h[u + 1] - T.x h[u]) := by
    intro u v hu hv huv
    induction v with
    | zero => omega
    | succ v ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp huv) with rfl | hlt
      · exact hc.2.2 u hv
      · exact lt_trans (hc.2.2 v hv) (ih (by omega) hlt)
  have hsum_slopes : ∀ (i j : ℕ) (hi : i < h.length) (hj : j < h.length) (hij : i < j),
      (T.y h[j] - T.y h[i]) ≤
        (T.y (h[i + 1]'(by omega)) - T.y h[i]) / (T.x (h[i + 1]'(by omega)) - T.x h[i]) *
          (T.x h[j] - T.x h[i]) ∧
      (i + 1 < j →
        (T.y h[j] - T.y h[i]) <
          (T.y (h[i + 1]'(by omega)) - T.y h[i]) / (T.x (h[i + 1]'(by omega)) - T.x h[i]) *
            (T.x h[j] - T.x h[i])) := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · have hdx : T.x h[i + 1] - T.x h[i] ≠ 0 :=
          ne_of_gt (sub_pos.mpr (T.x_strictMono (hc.2.1 i hj)))
        exact ⟨le_of_eq (by field_simp [hdx]), fun h ↦ by omega⟩
      · obtain ⟨hle_prev, _⟩ := ih (by omega) hlt
        have hsl := hsl_lt i j (by omega) hj hlt
        have hdx : 0 < T.x h[j + 1] - T.x (h[j]'(by omega)) :=
          sub_pos.mpr (T.x_strictMono (hc.2.1 j hj))
        have hstep : T.y h[j + 1] - T.y (h[j]'(by omega)) <
            (T.y (h[i + 1]'(by omega)) - T.y h[i]) / (T.x (h[i + 1]'(by omega)) - T.x h[i]) *
              (T.x h[j + 1] - T.x (h[j]'(by omega))) := by
          have := (div_lt_iff₀ hdx).mp hsl; linarith
        exact ⟨by linarith, fun _ ↦ by linarith⟩
  have hsum_slopes_r : ∀ (i j : ℕ) (hi : i < h.length) (hj : j < h.length) (hij : i < j),
      (T.y h[j] - T.y (h[j - 1]'(by omega))) / (T.x h[j] - T.x (h[j - 1]'(by omega))) *
          (T.x h[j] - T.x h[i]) ≤ (T.y h[j] - T.y h[i]) ∧
      (i < j - 1 →
        (T.y h[j] - T.y (h[j - 1]'(by omega))) / (T.x h[j] - T.x (h[j - 1]'(by omega))) *
            (T.x h[j] - T.x h[i]) < (T.y h[j] - T.y h[i])) := by
    intro i j hi hj hij
    obtain ⟨d, hd⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    induction d generalizing i with
    | zero =>
      have hjeq : j - 1 = i := by omega
      have hdx : T.x h[j] - T.x h[i] ≠ 0 :=
        ne_of_gt (sub_pos.mpr (T.x_strictMono (hc.getElem_lt_of_lt hi hj hij)))
      simp only [hjeq]
      exact ⟨le_of_eq (by field_simp [hdx]), fun h ↦ by omega⟩
    | succ d ih =>
      obtain ⟨hle_next, _⟩ := ih (i + 1) (by omega) (by omega) (by omega)
      have hsl := hsl_lt i (j - 1) (by omega) (by omega) (by omega)
      have hdx : 0 < T.x (h[i + 1]'(by omega)) - T.x h[i] :=
        sub_pos.mpr (T.x_strictMono (hc.2.1 i (by omega)))
      have hj1 : j - 1 + 1 = j := by omega
      have hstep : (T.y h[j] - T.y (h[j - 1]'(by omega))) /
            (T.x h[j] - T.x (h[j - 1]'(by omega))) *
            (T.x (h[i + 1]'(by omega)) - T.x h[i]) < T.y (h[i + 1]'(by omega)) - T.y h[i] := by
        have h1 : (T.y h[j] - T.y (h[j - 1]'(by omega))) / (T.x h[j] - T.x (h[j - 1]'(by omega))) <
            (T.y (h[i + 1]'(by omega)) - T.y h[i]) / (T.x (h[i + 1]'(by omega)) - T.x h[i]) := by
          simpa only [hj1] using hsl
        exact (lt_div_iff₀ hdx).mp h1
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  intro i j hi hj hij
  have hdx : 0 < T.x h[j] - T.x h[i] :=
    sub_pos.mpr (T.x_strictMono (hc.getElem_lt_of_lt hi hj hij))
  refine ⟨fun hi1 hlt ↦ (div_lt_iff₀ hdx).mpr ((hsum_slopes i j hi hj hij).2 hlt),
    fun hj1 hlt ↦ (lt_div_iff₀ hdx).mpr ((hsum_slopes_r i j hi hj hij).2 hlt)⟩

/-- Supporting-line inequality: every vertex of concave `h` lies on or below any edge line. -/
private theorem concave_below_edge_line (T : Terrain n) {h : List (Fin n)} (hc : IsConcaveHull T h)
    {u : ℕ} (hu : u + 1 < h.length) {v : Fin n} (hv : v ∈ h) :
    let s := (T.y h[u + 1] - T.y h[u]) / (T.x h[u + 1] - T.x h[u])
    T.y v ≤ T.y h[u] + s * (T.x v - T.x h[u]) := by
  intro s
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hdx_u : 0 < T.x h[u + 1] - T.x h[u] := sub_pos.mpr (T.x_strictMono (hc.2.1 u hu))
  have hdx_u_ne : T.x h[u + 1] - T.x h[u] ≠ 0 := ne_of_gt hdx_u
  rcases lt_trichotomy k u with hku | rfl | hku
  · have hdx : 0 < T.x h[u] - T.x h[k] :=
      sub_pos.mpr (T.x_strictMono (hc.getElem_lt_of_lt hk (by omega) hku))
    have hgt : s < (T.y h[u] - T.y h[k]) / (T.x h[u] - T.x h[k]) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hku) with hku1 | hku1
      · subst hku1; exact hc.2.2 k hu
      · have hb := (T.concave_chord_slope_bounds hc k u hk (by omega) hku).2 (by omega) (by omega)
        have hstep : s < (T.y h[u] - T.y (h[u - 1]'(by omega))) /
            (T.x h[u] - T.x (h[u - 1]'(by omega))) := by
          have := hc.2.2 (u - 1) (by omega)
          have hu1 : u - 1 + 1 = u := by omega
          have hu2 : u - 1 + 2 = u + 1 := by omega
          simpa only [hu1, hu2] using this
        exact lt_trans hstep hb
    have := (lt_div_iff₀ hdx).mp hgt
    linarith
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hku) with rfl | hlt
    · exact le_of_eq (by dsimp only [s]; field_simp [hdx_u_ne]; ring)
    · have hdx : 0 < T.x h[k] - T.x h[u] :=
        sub_pos.mpr (T.x_strictMono (hc.getElem_lt_of_lt (by omega) hk hku))
      have hlt_sl := (T.concave_chord_slope_bounds hc u k (by omega) hk hku).1 hu hlt
      have := (div_lt_iff₀ hdx).mp hlt_sl
      linarith

/-- Existence of an upper bridge `(a, b)` between horizontally separated concave hulls `hL, hR`. -/
theorem exists_upperBridge (T : Terrain n) {hL hR : List (Fin n)}
    (hcL : IsConcaveHull T hL) (hcR : IsConcaveHull T hR)
    (hsep : ∀ a ∈ hL, ∀ b ∈ hR, a < b) :
    ∃ a b, T.IsUpperBridge hL hR a b := by
  have hL_pos : 0 < hL.length := List.length_pos_iff.mpr hcL.1
  have hR_pos : 0 < hR.length := List.length_pos_iff.mpr hcR.1
  suffices hwalk : ∀ (i j : ℕ) (hi : i < hL.length) (hj : j < hR.length),
      (∀ (u : ℕ) (hu : u < hL.length), i < u →
        (T.y hL[u] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) ≤
          (T.y hR[j] - T.y hL[i]) * (T.x hL[u] - T.x hL[i])) →
      (∀ (w : ℕ) (hw : w < hR.length), w < j →
        (T.y hR[w] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) ≤
          (T.y hR[j] - T.y hL[i]) * (T.x hR[w] - T.x hL[i])) →
      ∃ a b, T.IsUpperBridge hL hR a b by
    exact hwalk (hL.length - 1) 0 (by omega) hR_pos (fun _ hu hgt ↦ by omega)
      (fun _ _ hlt ↦ by omega)
  intro i j hi hj htailL hheadR
  induction hmeas : i + (hR.length - 1 - j) using Nat.strong_induction_on
    generalizing i j with
  | _ M ih =>
    have hlt_ij : hL[i] < hR[j] := hsep _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    have hdx_ij : 0 < T.x hR[j] - T.x hL[i] := sub_pos.mpr (T.x_strictMono hlt_ij)
    by_cases hLstep : ∃ hi0 : 0 < i,
        (T.y hL[i] - T.y (hL[i - 1]'(by omega))) * (T.x hR[j] - T.x hL[i]) ≤
          (T.y hR[j] - T.y hL[i]) * (T.x hL[i] - T.x (hL[i - 1]'(by omega)))
    · obtain ⟨hi0, hturn⟩ := hLstep
      have hdx_new : 0 < T.x hR[j] - T.x (hL[i - 1]'(by omega)) :=
        sub_pos.mpr (T.x_strictMono (hsep _ (List.getElem_mem (by omega)) _ (List.getElem_mem hj)))
      refine ih ((i - 1) + (hR.length - 1 - j)) (by omega) (i - 1) j (by omega) hj ?_ ?_ rfl
      · intro u hu hiu
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hiu) with hu_eq | hu_gt
        · have hu_i : u = i := by omega
          simp only [hu_i]
          have hident : (T.y hL[i] - T.y (hL[i - 1]'(by omega))) *
                (T.x hR[j] - T.x (hL[i - 1]'(by omega))) -
              (T.y hR[j] - T.y (hL[i - 1]'(by omega))) *
                (T.x hL[i] - T.x (hL[i - 1]'(by omega))) =
              (T.y hL[i] - T.y (hL[i - 1]'(by omega))) * (T.x hR[j] - T.x hL[i]) -
              (T.y hR[j] - T.y hL[i]) * (T.x hL[i] - T.x (hL[i - 1]'(by omega))) := by ring
          linarith
        · have hprev := htailL u hu (by omega)
          have hdx_uj : 0 < T.x hR[j] - T.x hL[u] :=
            sub_pos.mpr (T.x_strictMono (hsep _ (List.getElem_mem hu) _ (List.getElem_mem hj)))
          have hident : ((T.y hL[u] - T.y (hL[i - 1]'(by omega))) *
                (T.x hR[j] - T.x (hL[i - 1]'(by omega))) -
              (T.y hR[j] - T.y (hL[i - 1]'(by omega))) *
                (T.x hL[u] - T.x (hL[i - 1]'(by omega)))) * (T.x hR[j] - T.x hL[i]) =
              ((T.y hL[u] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) -
                (T.y hR[j] - T.y hL[i]) * (T.x hL[u] - T.x hL[i])) *
                  (T.x hR[j] - T.x (hL[i - 1]'(by omega))) +
              ((T.y hL[i] - T.y (hL[i - 1]'(by omega))) * (T.x hR[j] - T.x hL[i]) -
                (T.y hR[j] - T.y hL[i]) * (T.x hL[i] - T.x (hL[i - 1]'(by omega)))) *
                  (T.x hR[j] - T.x hL[u]) := by ring
          nlinarith
      · intro w hw hwj
        have hprev := hheadR w hw hwj
        have hdx_wj : 0 < T.x hR[j] - T.x hR[w] :=
          sub_pos.mpr (T.x_strictMono (hcR.getElem_lt_of_lt hw hj hwj))
        have hident : ((T.y hR[w] - T.y (hL[i - 1]'(by omega))) *
              (T.x hR[j] - T.x (hL[i - 1]'(by omega))) -
            (T.y hR[j] - T.y (hL[i - 1]'(by omega))) *
              (T.x hR[w] - T.x (hL[i - 1]'(by omega)))) * (T.x hR[j] - T.x hL[i]) =
            ((T.y hR[w] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) -
              (T.y hR[j] - T.y hL[i]) * (T.x hR[w] - T.x hL[i])) *
                (T.x hR[j] - T.x (hL[i - 1]'(by omega))) +
            ((T.y hL[i] - T.y (hL[i - 1]'(by omega))) * (T.x hR[j] - T.x hL[i]) -
              (T.y hR[j] - T.y hL[i]) * (T.x hL[i] - T.x (hL[i - 1]'(by omega)))) *
                (T.x hR[j] - T.x hR[w]) := by ring
        nlinarith
    · by_cases hRstep : ∃ hj1 : j + 1 < hR.length,
          (T.y hR[j] - T.y hL[i]) * (T.x hR[j + 1] - T.x hR[j]) ≤
            (T.y hR[j + 1] - T.y hR[j]) * (T.x hR[j] - T.x hL[i])
      · obtain ⟨hj1, hturn⟩ := hRstep
        have hdx_new : 0 < T.x hR[j + 1] - T.x hL[i] :=
          sub_pos.mpr (T.x_strictMono (hsep _ (List.getElem_mem hi) _ (List.getElem_mem hj1)))
        refine ih (i + (hR.length - 1 - (j + 1))) (by omega) i (j + 1) hi hj1 ?_ ?_ rfl
        · intro u hu hiu
          have hprev := htailL u hu hiu
          have hdx_iu : 0 < T.x hL[u] - T.x hL[i] :=
            sub_pos.mpr (T.x_strictMono (hcL.getElem_lt_of_lt hi hu hiu))
          have hident : ((T.y hL[u] - T.y hL[i]) * (T.x hR[j + 1] - T.x hL[i]) -
                (T.y hR[j + 1] - T.y hL[i]) * (T.x hL[u] - T.x hL[i])) * (T.x hR[j] - T.x hL[i]) =
              ((T.y hL[u] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) -
                (T.y hR[j] - T.y hL[i]) * (T.x hL[u] - T.x hL[i])) * (T.x hR[j + 1] - T.x hL[i]) +
              ((T.y hR[j] - T.y hL[i]) * (T.x hR[j + 1] - T.x hR[j]) -
                (T.y hR[j + 1] - T.y hR[j]) * (T.x hR[j] - T.x hL[i])) *
                  (T.x hL[u] - T.x hL[i]) := by ring
          nlinarith
        · intro w hw hwj
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hwj) with hw_eq | hw_lt
          · simp only [hw_eq]
            have hident : (T.y hR[j] - T.y hL[i]) * (T.x hR[j + 1] - T.x hL[i]) -
                (T.y hR[j + 1] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) =
                (T.y hR[j] - T.y hL[i]) * (T.x hR[j + 1] - T.x hR[j]) -
                (T.y hR[j + 1] - T.y hR[j]) * (T.x hR[j] - T.x hL[i]) := by ring
            linarith
          · have hprev := hheadR w hw hw_lt
            have hdx_iw : 0 < T.x hR[w] - T.x hL[i] :=
              sub_pos.mpr (T.x_strictMono (hsep _ (List.getElem_mem hi) _ (List.getElem_mem hw)))
            have hident : ((T.y hR[w] - T.y hL[i]) * (T.x hR[j + 1] - T.x hL[i]) -
                  (T.y hR[j + 1] - T.y hL[i]) * (T.x hR[w] - T.x hL[i])) *
                    (T.x hR[j] - T.x hL[i]) =
                ((T.y hR[w] - T.y hL[i]) * (T.x hR[j] - T.x hL[i]) -
                  (T.y hR[j] - T.y hL[i]) * (T.x hR[w] - T.x hL[i])) *
                    (T.x hR[j + 1] - T.x hL[i]) +
                ((T.y hR[j] - T.y hL[i]) * (T.x hR[j + 1] - T.x hR[j]) -
                  (T.y hR[j + 1] - T.y hR[j]) * (T.x hR[j] - T.x hL[i])) *
                    (T.x hR[w] - T.x hL[i]) := by ring
            nlinarith
      · push Not at hLstep hRstep
        refine ⟨hL[i], hR[j], List.getElem_mem hi, List.getElem_mem hj, hlt_ij, ?_, ?_, ?_, ?_⟩
        · intro v hv hvi
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
          have hui : u < i := hcL.idx_lt_of_getElem_lt hu hi hvi
          have h1 := hLstep (by omega)
          have hdx_ui : 0 < T.x hL[i] - T.x hL[u] := sub_pos.mpr (T.x_strictMono hvi)
          have hdx_1 : 0 < T.x hL[i] - T.x (hL[i - 1]'(by omega)) :=
            sub_pos.mpr (T.x_strictMono (hcL.getElem_lt_of_lt (by omega) hi (by omega)))
          have hsl_1 : (T.y hR[j] - T.y hL[i]) / (T.x hR[j] - T.x hL[i]) <
              (T.y hL[i] - T.y (hL[i - 1]'(by omega))) / (T.x hL[i] - T.x (hL[i - 1]'(by omega))) :=
            (div_lt_div_iff₀ hdx_ij hdx_1).mpr h1
          have hsl_u : (T.y hR[j] - T.y hL[i]) / (T.x hR[j] - T.x hL[i]) <
              (T.y hL[i] - T.y hL[u]) / (T.x hL[i] - T.x hL[u]) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hui) with hu1 | hu1
            · have : u = i - 1 := by omega
              subst this; exact hsl_1
            · exact lt_trans hsl_1
                ((T.concave_chord_slope_bounds hcL u i hu hi hui).2 (by omega) (by omega))
          exact (div_lt_div_iff₀ hdx_ij hdx_ui).mp hsl_u
        · intro v hv hiv
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
          exact htailL u hu (hcL.idx_lt_of_getElem_lt hi hu hiv)
        · intro w hw hwj
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hw
          exact hheadR u hu (hcR.idx_lt_of_getElem_lt hu hj hwj)
        · intro w hw hjw
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hw
          have hju : j < u := hcR.idx_lt_of_getElem_lt hj hu hjw
          have h1 := hRstep (by omega)
          have hdx_ju : 0 < T.x hR[u] - T.x hR[j] := sub_pos.mpr (T.x_strictMono hjw)
          have hdx_1 : 0 < T.x (hR[j + 1]'(by omega)) - T.x hR[j] :=
            sub_pos.mpr (T.x_strictMono (hcR.2.1 j (by omega)))
          have hsl_1 : (T.y (hR[j + 1]'(by omega)) - T.y hR[j]) /
                (T.x (hR[j + 1]'(by omega)) - T.x hR[j]) <
              (T.y hR[j] - T.y hL[i]) / (T.x hR[j] - T.x hL[i]) :=
            (div_lt_div_iff₀ hdx_1 hdx_ij).mpr h1
          have hsl_u : (T.y hR[u] - T.y hR[j]) / (T.x hR[u] - T.x hR[j]) <
              (T.y hR[j] - T.y hL[i]) / (T.x hR[j] - T.x hL[i]) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hju) with rfl | hu1
            · exact hsl_1
            · exact lt_trans ((T.concave_chord_slope_bounds hcR j u hj hu hju).1
                (by omega) hu1) hsl_1
          exact (div_lt_div_iff₀ hdx_ju hdx_ij).mp hsl_u

private def IsSliceOf (t : HullTree n) (h : List (Fin n)) (p s : Option (Fin n)) : Prop :=
  ∃ pre suf : List (Fin n),
    h = pre ++ t.toList ++ suf ∧
    pre.getLast? = p ∧
    suf.head? = s

private theorem isSliceOf_left {ht : ℕ} {mn mx x : Fin n} {l r : HullTree n}
    {h : List (Fin n)} {p s : Option (Fin n)}
    (hs : IsSliceOf (.node ht mn mx l x r) h p s) :
    IsSliceOf l h p (some x) := by
  obtain ⟨pre, suf, heq, hp, _⟩ := hs
  refine ⟨pre, x :: (r.toList ++ suf), ?_, hp, rfl⟩
  simp only [HullTree.toList_node] at heq
  simpa [List.append_assoc] using heq

private theorem isSliceOf_right {ht : ℕ} {mn mx x : Fin n} {l r : HullTree n}
    {h : List (Fin n)} {p s : Option (Fin n)}
    (hs : IsSliceOf (.node ht mn mx l x r) h p s) :
    IsSliceOf r h (some x) s := by
  obtain ⟨pre, suf, heq, _, hsuf⟩ := hs
  refine ⟨pre ++ l.toList ++ [x], suf, ?_, by simp, hsuf⟩
  simp only [HullTree.toList_node] at heq
  simpa [List.append_assoc] using heq

private theorem isSliceOf_neighbors {ht : ℕ} {mn mx x : Fin n} {l r : HullTree n}
    {h : List (Fin n)} {p s : Option (Fin n)}
    (hv : (HullTree.node ht mn mx l x r).Valid)
    (hs : IsSliceOf (.node ht mn mx l x r) h p s) :
    ∃ (k : ℕ) (hk : k < h.length),
      h[k] = x ∧
      (match l.maxV? with | some v => some v | none => p) =
        (if hk0 : 0 < k then some (h[k - 1]'(by omega)) else none) ∧
      (match r.minV? with | some v => some v | none => s) =
        (if hk1 : k + 1 < h.length then some h[k + 1] else none) := by
  obtain ⟨pre, suf, heq, hp, hsuf⟩ := hs
  have hvl := hv.1
  have hvr := hv.2.1
  have hlen : h.length = pre.length + l.toList.length + 1 + r.toList.length + suf.length := by
    rw [heq]; simp; omega
  refine ⟨pre.length + l.toList.length, by omega, ?_, ?_, ?_⟩
  · simp only [heq, HullTree.toList_node, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp
  · rw [HullTree.maxV?_eq_getLast? hvl]
    cases l with
    | empty =>
      simp only [HullTree.toList_empty, List.getLast?_nil, List.length_nil, ← hp]
      cases pre with
      | nil => simp
      | cons a as =>
        have hpos : 0 < (a :: as).length + 0 := by simp
        simp only [hpos, ↓reduceDIte]
        rw [List.getLast?_eq_getElem?]
        simp only [heq, HullTree.toList_node, HullTree.toList_empty, List.nil_append,
          List.append_assoc]
        rw [List.getElem_append_left (by simp)]
        simp
    | node _ _ _ ll lx lr =>
      set L := ll.toList ++ lx :: lr.toList
      have hL_pos : 0 < L.length := by simp [L]
      have hpos : 0 < pre.length + L.length := by omega
      have hgl : L.getLast? = some (L[L.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [HullTree.toList_node, show ll.toList ++ lx :: lr.toList = L from rfl,
        hpos, ↓reduceDIte, hgl]
      have heq' : h = pre ++ (L ++ (x :: r.toList ++ suf)) := by
        simpa [L, List.append_assoc] using heq
      have hlenL : h.length = pre.length + L.length + 1 + r.toList.length + suf.length := by
        simpa [L] using hlen
      congr 1
      symm
      calc h[pre.length + L.length - 1]'(by omega)
          = (pre ++ (L ++ (x :: r.toList ++ suf)))[pre.length + L.length - 1]'(by
              rw [← heq']; omega) := by simp only [heq']
        _ = (L ++ (x :: r.toList ++ suf))[pre.length + L.length - 1 - pre.length]'(by
              simp; omega) := List.getElem_append_right (by omega)
        _ = L[pre.length + L.length - 1 - pre.length]'(by omega) :=
              List.getElem_append_left (by omega)
        _ = L[L.length - 1]'(by omega) := by congr 1; omega
  · rw [HullTree.minV?_eq_head? hvr]
    cases r with
    | empty =>
      simp only [HullTree.toList_empty, List.head?_nil, ← hsuf]
      cases suf with
      | nil =>
        have hnot : ¬ (pre.length + l.toList.length + 1 < h.length) := by simp [hlen]
        simp [hnot]
      | cons b bs =>
        have hlt : pre.length + l.toList.length + 1 < h.length := by simp [hlen]
        simp only [hlt, ↓reduceDIte, List.head?_cons]
        simp only [heq, HullTree.toList_node, HullTree.toList_empty, List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have h1 : pre.length + l.toList.length + 1 - pre.length - l.toList.length = 1 := by omega
        simp [h1]
    | node _ _ _ rl rx rr =>
      set R := rl.toList ++ rx :: rr.toList
      have hR_pos : 0 < R.length := by simp [R]
      have hlt : pre.length + l.toList.length + 1 < h.length := by
        simp only [HullTree.toList_node, show rl.toList ++ rx :: rr.toList = R from rfl] at hlen
        omega
      have hhd : R.head? = some (R[0]'hR_pos) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hR_pos]
      simp only [HullTree.toList_node, show rl.toList ++ rx :: rr.toList = R from rfl,
        hlt, ↓reduceDIte, hhd]
      have heq' : h = pre ++ (l.toList ++ (x :: (R ++ suf))) := by
        simpa [R, List.append_assoc] using heq
      congr 1
      symm
      calc h[pre.length + l.toList.length + 1]'hlt
          = (pre ++ (l.toList ++ (x :: (R ++ suf))))[pre.length + l.toList.length + 1]'(by
              rw [← heq']; exact hlt) := by simp only [heq']
        _ = (l.toList ++ (x :: (R ++ suf)))[pre.length + l.toList.length + 1 - pre.length]'(by
              simp; omega) := List.getElem_append_right (by omega)
        _ = (x :: (R ++ suf))[pre.length + l.toList.length + 1 - pre.length - l.toList.length]'(by
              simp; omega) := List.getElem_append_right (by omega)
        _ = (x :: (R ++ suf))[1]'(by simp; omega) := by congr 1; omega
        _ = (R ++ suf)[0]'(by simp; omega) := rfl
        _ = R[0]'hR_pos := List.getElem_append_left hR_pos

/-- Overmars–van Leeuwen `O(h_L + h_R)` recursive bridge search on two `HullTree`s. -/
noncomputable def findBridgeAux (T : Terrain n) (xSep : ℝ) :
    HullTree n → Option (Fin n) → Option (Fin n) →
    HullTree n → Option (Fin n) → Option (Fin n) → TimeM ℕ (Fin n × Fin n)
  | .node htL mnL mxL lL x rL, pL, sL, .node htR mnR mxR lR y rR, pR, sR =>
      TimeM.tick 1 >>= fun _ ↦
        let px? := match lL.maxV? with | some v => some v | none => pL
        let nx? := match rL.minV? with | some v => some v | none => sL
        let py? := match lR.maxV? with | some v => some v | none => pR
        let ny? := match rR.minV? with | some v => some v | none => sR
        let goLeftL := match px? with
          | some px => T.isNonConcaveTurn px x y
          | none => false
        let goRightL := match nx? with
          | some nx => !(T.isNonConcaveTurn x nx y)
          | none => false
        let goLeftR := match py? with
          | some py => !(T.isNonConcaveTurn x py y)
          | none => false
        let goRightR := match ny? with
          | some ny => T.isNonConcaveTurn x y ny
          | none => false
        if goLeftL then
          T.findBridgeAux xSep lL pL (some x) (.node htR mnR mxR lR y rR) pR sR
        else if goRightR then
          T.findBridgeAux xSep (.node htL mnL mxL lL x rL) pL sL rR (some y) sR
        else if goRightL && !goLeftR then
          T.findBridgeAux xSep rL (some x) sL (.node htR mnR mxR lR y rR) pR sR
        else if !goRightL && goLeftR then
          T.findBridgeAux xSep (.node htL mnL mxL lL x rL) pL sL lR pR (some y)
        else if goRightL && goLeftR then
          match nx?, py? with
          | some nx, some py =>
              by
                classical
                let s1 := (T.y nx - T.y x) / (T.x nx - T.x x)
                let s2 := (T.y y - T.y py) / (T.x y - T.x py)
                let xInt := ((T.y y - s2 * T.x y) - (T.y x - s1 * T.x x)) / (s1 - s2)
                exact if xInt ≤ xSep then
                  T.findBridgeAux xSep rL (some x) sL (.node htR mnR mxR lR y rR) pR sR
                else
                  T.findBridgeAux xSep (.node htL mnL mxL lL x rL) pL sL lR pR (some y)
          | _, _ => pure (x, y)
        else
          pure (x, y)
  | .empty, _, _, .node _ _ _ _ y _, _, _ => pure (y, y)
  | .node _ _ _ _ x _, _, _, .empty, _, _ => pure (x, x)
  | .empty, _, _, .empty, _, _ => pure (T.firstIdx, T.firstIdx)
termination_by tL _ _ tR _ _ => tL.toList.length + tR.toList.length
decreasing_by
  all_goals (simp only [HullTree.toList_node, List.length_append, List.length_cons]; omega)

/-- Top-level Overmars–van Leeuwen bridge finder between two nonempty `HullTree`s. -/
noncomputable def findBridge (T : Terrain n) (xSep : ℝ) (tL tR : HullTree n) :
    TimeM ℕ (Fin n × Fin n) :=
  T.findBridgeAux xSep tL none none tR none none

theorem upperBridge_below_line (T : Terrain n) {hL hR : List (Fin n)} {a b : Fin n}
    (hb : T.IsUpperBridge hL hR a b) :
    let s := (T.y b - T.y a) / (T.x b - T.x a)
    (∀ v ∈ hL, T.y v ≤ T.y a + s * (T.x v - T.x a)) ∧
    (∀ w ∈ hR, T.y w ≤ T.y a + s * (T.x w - T.x a)) := by
  intro s
  rcases hb with ⟨_, _, hab, hLlt, hLgt, hRlt, hRgt⟩
  have hdx : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hab)
  have hdx_ne : T.x b - T.x a ≠ 0 := ne_of_gt hdx
  constructor
  · intro v hv
    rcases lt_trichotomy v a with hva | rfl | hav
    · have h1 := hLlt v hv hva
      have h2 : s * (T.x a - T.x v) < T.y a - T.y v := by
        dsimp only [s]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdx]; linarith
      linarith
    · simp
    · have h1 := hLgt v hv hav
      have h2 : T.y v - T.y a ≤ s * (T.x v - T.x a) := by
        dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hdx]; linarith
      linarith
  · intro w hw
    rcases lt_trichotomy w b with hwb | rfl | hbw
    · have h1 := hRlt w hw hwb
      have h2 : T.y w - T.y a ≤ s * (T.x w - T.x a) := by
        dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hdx]; linarith
      linarith
    · exact le_of_eq (by dsimp only [s]; field_simp [hdx_ne]; ring)
    · have h1 := hRgt w hw hbw
      have h2 : T.y w - T.y b < s * (T.x w - T.x b) := by
        dsimp only [s]; rw [div_mul_eq_mul_div, lt_div_iff₀ hdx]; linarith
      have h3 : T.y b = T.y a + s * (T.x b - T.x a) := by dsimp only [s]; field_simp [hdx_ne]; ring
      linarith

private theorem below_chord_of_local_tangent (T : Terrain n) {h : List (Fin n)}
    (hc : IsConcaveHull T h) {k : ℕ} (hk : k < h.length) {a b : ℝ}
    (hon : T.y h[k] = a * T.x h[k] + b)
    (hL_ok : ∀ hk0 : 0 < k,
      a ≤ (T.y h[k] - T.y (h[k - 1]'(by omega))) / (T.x h[k] - T.x (h[k - 1]'(by omega))))
    (hR_ok : ∀ hk1 : k + 1 < h.length,
      (T.y h[k + 1] - T.y h[k]) / (T.x h[k + 1] - T.x h[k]) ≤ a) :
    ∀ v ∈ h, T.y v ≤ a * T.x v + b := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
  rcases lt_trichotomy u k with huk | rfl | hku
  · have hdx : 0 < T.x h[k] - T.x h[u] :=
      sub_pos.mpr (T.x_strictMono (hc.getElem_lt_of_lt hu hk huk))
    have hsl : a ≤ (T.y h[k] - T.y h[u]) / (T.x h[k] - T.x h[u]) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt huk) with hu1 | hu1
      · have : u = k - 1 := by omega
        subst this; exact hL_ok (by omega)
      · exact le_trans (hL_ok (by omega))
          (le_of_lt ((T.concave_chord_slope_bounds hc u k hu hk huk).2 (by omega) (by omega)))
    have := (le_div_iff₀ hdx).mp hsl
    linarith
  · linarith
  · have hdx : 0 < T.x h[u] - T.x h[k] :=
      sub_pos.mpr (T.x_strictMono (hc.getElem_lt_of_lt hk hu hku))
    have hsl : (T.y h[u] - T.y h[k]) / (T.x h[u] - T.x h[k]) ≤ a := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hku) with rfl | hu1
      · exact hR_ok hu
      · exact le_trans (le_of_lt ((T.concave_chord_slope_bounds hc k u hk hu hku).1
          (by omega) hu1)) (hR_ok (by omega))
    have := (div_le_iff₀ hdx).mp hsl
    linarith

/-- Branch 1 helper (`goLeftL` ⇒ `aStar < x`). -/
private theorem bridge_goLeftL_lt (T : Terrain n) {hL hR : List (Fin n)}
    (hcL : IsConcaveHull T hL) (hsep : ∀ v ∈ hL, ∀ w ∈ hR, v < w)
    {aStar bStar : Fin n} (hb : T.IsUpperBridge hL hR aStar bStar)
    {kL : ℕ} (hkL : kL < hL.length) (hk0 : 0 < kL) {y : Fin n} (hy : y ∈ hR)
    (hturn : T.isNonConcaveTurn (hL[kL - 1]'(by omega)) hL[kL] y = true) :
    aStar < hL[kL] := by
  have hx_mem : hL[kL] ∈ hL := List.getElem_mem hkL
  have hxy : hL[kL] < y := hsep _ hx_mem y hy
  have hdx_xy : 0 < T.x y - T.x hL[kL] := sub_pos.mpr (T.x_strictMono hxy)
  have hdx_ab : 0 < T.x bStar - T.x aStar := sub_pos.mpr (T.x_strictMono hb.2.2.1)
  have hpx_lt : hL[kL - 1]'(by omega) < hL[kL] := hcL.getElem_lt_of_lt (by omega) hkL (by omega)
  have hdx_px : 0 < T.x hL[kL] - T.x (hL[kL - 1]'(by omega)) := sub_pos.mpr (T.x_strictMono hpx_lt)
  have hsl_le : (T.y hL[kL] - T.y (hL[kL - 1]'(by omega))) /
        (T.x hL[kL] - T.x (hL[kL - 1]'(by omega))) ≤
      (T.y y - T.y hL[kL]) / (T.x y - T.x hL[kL]) :=
    (div_le_div_iff₀ hdx_px hdx_xy).mpr ((T.isNonConcaveTurn_eq_true).mp hturn)
  obtain ⟨hbelL, hbelR⟩ := T.upperBridge_below_line hb
  let sStar := (T.y bStar - T.y aStar) / (T.x bStar - T.x aStar)
  have hxa := hbelL hL[kL] hx_mem
  have hya := hbelR y hy
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with hx_eq | hx_lt
  · rw [hx_eq] at hpx_lt
    have hstrict := hb.2.2.2.1 (hL[kL - 1]'(by omega)) (List.getElem_mem (by omega)) hpx_lt
    have h1 : sStar < (T.y hL[kL] - T.y (hL[kL - 1]'(by omega))) /
        (T.x hL[kL] - T.x (hL[kL - 1]'(by omega))) := by
      rw [hx_eq] at hdx_px ⊢; exact (div_lt_div_iff₀ hdx_ab hdx_px).mpr hstrict
    have h2 : (T.y y - T.y hL[kL]) / (T.x y - T.x hL[kL]) ≤ sStar := by
      rw [hx_eq] at hdx_xy ⊢; exact (div_le_iff₀ hdx_xy).mpr (by linarith)
    linarith
  · obtain ⟨kA, hkA, hkA_eq⟩ := List.getElem_of_mem hb.1
    have hkL_lt_kA : kL < kA := hcL.idx_lt_of_getElem_lt hkL hkA (hkA_eq ▸ hx_lt)
    have hdx_xa : 0 < T.x aStar - T.x hL[kL] := sub_pos.mpr (T.x_strictMono hx_lt)
    have hdx_ay : 0 < T.x y - T.x aStar := sub_pos.mpr (T.x_strictMono (hsep aStar hb.1 y hy))
    have hsl_xy_le_xa : (T.y y - T.y hL[kL]) / (T.x y - T.x hL[kL]) ≤
        (T.y aStar - T.y hL[kL]) / (T.x aStar - T.x hL[kL]) := by
      rw [div_le_div_iff₀ hdx_xy hdx_xa]
      have hident : (T.y y - T.y hL[kL]) * (T.x aStar - T.x hL[kL]) -
          (T.y aStar - T.y hL[kL]) * (T.x y - T.x hL[kL]) =
          (T.y y - T.y aStar - sStar * (T.x y - T.x aStar)) * (T.x aStar - T.x hL[kL]) +
          (T.y hL[kL] - T.y aStar - sStar * (T.x hL[kL] - T.x aStar)) * (T.x y - T.x aStar) := by
        ring
      nlinarith
    have hsl_xa_lt_px : (T.y aStar - T.y hL[kL]) / (T.x aStar - T.x hL[kL]) <
        (T.y hL[kL] - T.y (hL[kL - 1]'(by omega))) /
          (T.x hL[kL] - T.x (hL[kL - 1]'(by omega))) := by
      rw [← hkA_eq]
      have hstep : (T.y (hL[kL + 1]'(by omega)) - T.y hL[kL]) /
            (T.x (hL[kL + 1]'(by omega)) - T.x hL[kL]) <
          (T.y hL[kL] - T.y (hL[kL - 1]'(by omega))) /
            (T.x hL[kL] - T.x (hL[kL - 1]'(by omega))) := by
        have := hcL.2.2 (kL - 1) (by omega)
        have h1 : kL - 1 + 1 = kL := by omega
        have h2 : kL - 1 + 2 = kL + 1 := by omega
        simpa only [h1, h2] using this
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkL_lt_kA) with rfl | hgt
      · exact hstep
      · exact lt_trans ((T.concave_chord_slope_bounds hcL kL kA hkL hkA hkL_lt_kA).1
          (by omega) hgt) hstep
    linarith

/-- Branch 2 helper (`goRightR` ⇒ `y < bStar`). -/
private theorem bridge_goRightR_lt (T : Terrain n) {hL hR : List (Fin n)}
    (hcR : IsConcaveHull T hR) (hsep : ∀ v ∈ hL, ∀ w ∈ hR, v < w)
    {aStar bStar : Fin n} (hb : T.IsUpperBridge hL hR aStar bStar)
    {x : Fin n} (hx : x ∈ hL) {kR : ℕ} (hkR : kR < hR.length) (hk1 : kR + 1 < hR.length)
    (hturn : T.isNonConcaveTurn x hR[kR] hR[kR + 1] = true) :
    hR[kR] < bStar := by
  have hy_mem : hR[kR] ∈ hR := List.getElem_mem hkR
  have hxy : x < hR[kR] := hsep x hx _ hy_mem
  have hdx_xy : 0 < T.x hR[kR] - T.x x := sub_pos.mpr (T.x_strictMono hxy)
  have hdx_ab : 0 < T.x bStar - T.x aStar := sub_pos.mpr (T.x_strictMono hb.2.2.1)
  have hy_lt : hR[kR] < hR[kR + 1] := hcR.2.1 kR hk1
  have hdx_ny : 0 < T.x hR[kR + 1] - T.x hR[kR] := sub_pos.mpr (T.x_strictMono hy_lt)
  have hsl_le : (T.y hR[kR] - T.y x) / (T.x hR[kR] - T.x x) ≤
      (T.y hR[kR + 1] - T.y hR[kR]) / (T.x hR[kR + 1] - T.x hR[kR]) :=
    (div_le_div_iff₀ hdx_xy hdx_ny).mpr ((T.isNonConcaveTurn_eq_true).mp hturn)
  obtain ⟨hbelL, hbelR⟩ := T.upperBridge_below_line hb
  let sStar := (T.y bStar - T.y aStar) / (T.x bStar - T.x aStar)
  have hxa := hbelL x hx
  have hya := hbelR hR[kR] hy_mem
  have hby_eq : T.y bStar = T.y aStar + sStar * (T.x bStar - T.x aStar) := by
    dsimp only [sStar]; field_simp [ne_of_gt hdx_ab]; ring
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with hy_eq | hb_lt
  · rw [← hy_eq] at hy_lt
    have hstrict := hb.2.2.2.2.2.2 hR[kR + 1] (List.getElem_mem hk1) hy_lt
    have h1 : (T.y hR[kR + 1] - T.y hR[kR]) / (T.x hR[kR + 1] - T.x hR[kR]) < sStar := by
      rw [← hy_eq] at hdx_ny ⊢; exact (div_lt_div_iff₀ hdx_ny hdx_ab).mpr hstrict
    have h2 : sStar ≤ (T.y hR[kR] - T.y x) / (T.x hR[kR] - T.x x) := by
      rw [← hy_eq] at hdx_xy ⊢; exact (le_div_iff₀ hdx_xy).mpr (by linarith)
    linarith
  · obtain ⟨kB, hkB, hkB_eq⟩ := List.getElem_of_mem hb.2.1
    have hkB_lt_kR : kB < kR := hcR.idx_lt_of_getElem_lt hkB hkR (hkB_eq ▸ hb_lt)
    have hdx_by : 0 < T.x hR[kR] - T.x bStar := sub_pos.mpr (T.x_strictMono hb_lt)
    have hdx_xb : 0 < T.x bStar - T.x x := sub_pos.mpr (T.x_strictMono (hsep x hx bStar hb.2.1))
    have hsl_by_le_xy : (T.y hR[kR] - T.y bStar) / (T.x hR[kR] - T.x bStar) ≤
        (T.y hR[kR] - T.y x) / (T.x hR[kR] - T.x x) := by
      rw [div_le_div_iff₀ hdx_by hdx_xy]
      have hident : (T.y hR[kR] - T.y bStar) * (T.x hR[kR] - T.x x) -
          (T.y hR[kR] - T.y x) * (T.x hR[kR] - T.x bStar) =
          (T.y hR[kR] - T.y bStar - sStar * (T.x hR[kR] - T.x bStar)) * (T.x bStar - T.x x) +
          (T.y x - T.y bStar - sStar * (T.x x - T.x bStar)) * (T.x hR[kR] - T.x bStar) := by
        ring
      nlinarith
    have hsl_ny_lt_by : (T.y hR[kR + 1] - T.y hR[kR]) / (T.x hR[kR + 1] - T.x hR[kR]) <
        (T.y hR[kR] - T.y bStar) / (T.x hR[kR] - T.x bStar) := by
      rw [← hkB_eq]
      have hstep : (T.y hR[kR + 1] - T.y hR[kR]) / (T.x hR[kR + 1] - T.x hR[kR]) <
          (T.y hR[kR] - T.y (hR[kR - 1]'(by omega))) /
            (T.x hR[kR] - T.x (hR[kR - 1]'(by omega))) := by
        have := hcR.2.2 (kR - 1) (by omega)
        have h1 : kR - 1 + 1 = kR := by omega
        have h2 : kR - 1 + 2 = kR + 1 := by omega
        simpa only [h1, h2] using this
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkB_lt_kR) with h1 | hgt
      · have : kB = kR - 1 := by omega
        subst this; exact hstep
      · exact lt_trans hstep
          ((T.concave_chord_slope_bounds hcR kB kR hkB hkR hkB_lt_kR).2 (by omega) (by omega))
    linarith

/-- Helper: if `x` has `¬goLeftL` relative to `y`, then all `v ≤ x` in `hL` lie on or below
line `(x, y)`. -/
private theorem below_xy_of_le_x (T : Terrain n) {hL : List (Fin n)} (hcL : IsConcaveHull T hL)
    {kL : ℕ} (hkL : kL < hL.length) {y : Fin n} (hxy : hL[kL] < y)
    (hnoGL : ∀ hk0 : 0 < kL, T.isNonConcaveTurn (hL[kL - 1]'(by omega)) hL[kL] y = false)
    {v : Fin n} (hv : v ∈ hL) (hvx : v ≤ hL[kL]) :
    let sxy := (T.y y - T.y hL[kL]) / (T.x y - T.x hL[kL])
    T.y v ≤ T.y hL[kL] + sxy * (T.x v - T.x hL[kL]) := by
  intro sxy
  have hdx_xy : 0 < T.x y - T.x hL[kL] := sub_pos.mpr (T.x_strictMono hxy)
  rcases eq_or_lt_of_le hvx with rfl | hv_lt
  · simp
  · obtain ⟨kV, hkV, rfl⟩ := List.getElem_of_mem hv
    have hkV_lt : kV < kL := hcL.idx_lt_of_getElem_lt hkV hkL hv_lt
    have hturn := (T.isNonConcaveTurn_eq_false).mp (hnoGL (by omega))
    have hdx_px : 0 < T.x hL[kL] - T.x (hL[kL - 1]'(by omega)) :=
      sub_pos.mpr (T.x_strictMono (hcL.getElem_lt_of_lt (by omega) hkL (by omega)))
    have hdx_vx : 0 < T.x hL[kL] - T.x hL[kV] := sub_pos.mpr (T.x_strictMono hv_lt)
    have hsl1 : sxy < (T.y hL[kL] - T.y (hL[kL - 1]'(by omega))) /
        (T.x hL[kL] - T.x (hL[kL - 1]'(by omega))) :=
      (div_lt_div_iff₀ hdx_xy hdx_px).mpr hturn
    have hsl_v : sxy < (T.y hL[kL] - T.y hL[kV]) / (T.x hL[kL] - T.x hL[kV]) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkV_lt) with h1 | h1
      · have : kV = kL - 1 := by omega
        subst this; exact hsl1
      · exact lt_trans hsl1
          ((T.concave_chord_slope_bounds hcL kV kL hkV hkL hkV_lt).2 (by omega) (by omega))
    have := (lt_div_iff₀ hdx_vx).mp hsl_v
    linarith

/-- Helper: if `y` has `¬goRightR` relative to `x`, then all `w ≥ y` in `hR` lie on or below
line `(x, y)`. -/
private theorem below_xy_of_ge_y (T : Terrain n) {hR : List (Fin n)} (hcR : IsConcaveHull T hR)
    {x : Fin n} {kR : ℕ} (hkR : kR < hR.length) (hxy : x < hR[kR])
    (hnoGR : ∀ hk1 : kR + 1 < hR.length, T.isNonConcaveTurn x hR[kR] hR[kR + 1] = false)
    {w : Fin n} (hw : w ∈ hR) (hyw : hR[kR] ≤ w) :
    let sxy := (T.y hR[kR] - T.y x) / (T.x hR[kR] - T.x x)
    T.y w ≤ T.y x + sxy * (T.x w - T.x x) := by
  intro sxy
  have hdx_xy : 0 < T.x hR[kR] - T.x x := sub_pos.mpr (T.x_strictMono hxy)
  have hy_on : T.y hR[kR] = T.y x + sxy * (T.x hR[kR] - T.x x) := by
    dsimp only [sxy]; field_simp [ne_of_gt hdx_xy]; ring
  rcases eq_or_lt_of_le hyw with rfl | hy_lt
  · linarith
  · obtain ⟨kW, hkW, rfl⟩ := List.getElem_of_mem hw
    have hkR_lt : kR < kW := hcR.idx_lt_of_getElem_lt hkR hkW hy_lt
    have hturn := (T.isNonConcaveTurn_eq_false).mp (hnoGR (by omega))
    have hdx_ny : 0 < T.x (hR[kR + 1]'(by omega)) - T.x hR[kR] :=
      sub_pos.mpr (T.x_strictMono (hcR.2.1 kR (by omega)))
    have hdx_yw : 0 < T.x hR[kW] - T.x hR[kR] := sub_pos.mpr (T.x_strictMono hy_lt)
    have hsl1 : (T.y (hR[kR + 1]'(by omega)) - T.y hR[kR]) /
          (T.x (hR[kR + 1]'(by omega)) - T.x hR[kR]) < sxy :=
      (div_lt_div_iff₀ hdx_ny hdx_xy).mpr hturn
    have hsl_w : (T.y hR[kW] - T.y hR[kR]) / (T.x hR[kW] - T.x hR[kR]) < sxy := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkR_lt) with rfl | h1
      · exact hsl1
      · exact lt_trans ((T.concave_chord_slope_bounds hcR kR kW hkR hkW hkR_lt).1
          (by omega) h1) hsl1
    have := (div_lt_iff₀ hdx_yw).mp hsl_w
    linarith

/-- Convex combination contradiction: if `aStar` and `bStar` lie on or below a line `L` (with at
least one strict if needed) and `p` lies strictly between `aStar` and `bStar`, then `p` cannot lie
strictly above `L` while lying on or below chord `(aStar, bStar)`. -/
private theorem not_strict_above_of_bridge (T : Terrain n) {aStar bStar p : Fin n}
    (hap : aStar < p) (hpb : p < bStar) {s c : ℝ}
    (ha : T.y aStar ≤ s * T.x aStar + c) (hb : T.y bStar ≤ s * T.x bStar + c)
    (hp_chord : T.y p ≤ T.y aStar + (T.y bStar - T.y aStar) / (T.x bStar - T.x aStar) *
      (T.x p - T.x aStar))
    (hp_above : s * T.x p + c < T.y p) : False := by
  have hdx_ab : 0 < T.x bStar - T.x aStar := sub_pos.mpr (T.x_strictMono (lt_trans hap hpb))
  have hd1 : 0 < T.x p - T.x aStar := sub_pos.mpr (T.x_strictMono hap)
  have hd2 : 0 < T.x bStar - T.x p := sub_pos.mpr (T.x_strictMono hpb)
  have hident : (T.y aStar + (T.y bStar - T.y aStar) / (T.x bStar - T.x aStar) *
        (T.x p - T.x aStar) - (s * T.x p + c)) * (T.x bStar - T.x aStar) =
      (T.y aStar - (s * T.x aStar + c)) * (T.x bStar - T.x p) +
      (T.y bStar - (s * T.x bStar + c)) * (T.x p - T.x aStar) := by
    field_simp [ne_of_gt hdx_ab]; ring
  nlinarith

/-- Same as `not_strict_above_of_bridge` with strict inequality at one endpoint and `=` at `p`. -/
private theorem not_on_line_of_strict_bridge (T : Terrain n) {aStar bStar p : Fin n}
    (hap : aStar < p) (hpb : p < bStar) {s c : ℝ}
    (ha : T.y aStar ≤ s * T.x aStar + c) (hb : T.y bStar ≤ s * T.x bStar + c)
    (hstrict : T.y aStar < s * T.x aStar + c ∨ T.y bStar < s * T.x bStar + c)
    (hp_chord : T.y p ≤ T.y aStar + (T.y bStar - T.y aStar) / (T.x bStar - T.x aStar) *
      (T.x p - T.x aStar))
    (hp_on : T.y p = s * T.x p + c) : False := by
  have hdx_ab : 0 < T.x bStar - T.x aStar := sub_pos.mpr (T.x_strictMono (lt_trans hap hpb))
  have hd1 : 0 < T.x p - T.x aStar := sub_pos.mpr (T.x_strictMono hap)
  have hd2 : 0 < T.x bStar - T.x p := sub_pos.mpr (T.x_strictMono hpb)
  have hident : (T.y aStar + (T.y bStar - T.y aStar) / (T.x bStar - T.x aStar) *
        (T.x p - T.x aStar) - (s * T.x p + c)) * (T.x bStar - T.x aStar) =
      (T.y aStar - (s * T.x aStar + c)) * (T.x bStar - T.x p) +
      (T.y bStar - (s * T.x bStar + c)) * (T.x p - T.x aStar) := by
    field_simp [ne_of_gt hdx_ab]; ring
  rcases hstrict with h1 | h2 <;> nlinarith

/-- Core exactness + `O(h_L + h_R)` time bound of `findBridgeAux`. -/
private theorem findBridgeAux_spec (T : Terrain n) {hL hR : List (Fin n)} {xSep : ℝ}
    (hcL : IsConcaveHull T hL) (hcR : IsConcaveHull T hR)
    (hsepL : ∀ v ∈ hL, T.x v ≤ xSep) (hsepR : ∀ w ∈ hR, xSep < T.x w)
    {aStar bStar : Fin n} (hb : T.IsUpperBridge hL hR aStar bStar) :
    ∀ (tL tR : HullTree n) (pL sL pR sR : Option (Fin n)),
      tL.Valid → tR.Valid →
      IsSliceOf tL hL pL sL → IsSliceOf tR hR pR sR →
      aStar ∈ tL.toList → bStar ∈ tR.toList →
      (T.findBridgeAux xSep tL pL sL tR pR sR).time ≤ tL.height + tR.height + 1 ∧
      T.IsUpperBridge hL hR
        (T.findBridgeAux xSep tL pL sL tR pR sR).ret.1
        (T.findBridgeAux xSep tL pL sL tR pR sR).ret.2 := by
  have hsep : ∀ v ∈ hL, ∀ w ∈ hR, v < w := fun v hv w hw ↦
    T.x_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (hsepL v hv) (hsepR w hw))
  obtain ⟨hbelL, hbelR⟩ := T.upperBridge_below_line hb
  intro tL tR pL sL pR sR hvL hvR hslL hslR haIn hbIn
  induction hmeas : tL.toList.length + tR.toList.length using Nat.strong_induction_on
    generalizing tL tR pL sL pR sR with
  | _ M ih =>
    cases tL with
    | empty => simp at haIn
    | node htL mnL mxL lL x rL =>
      cases tR with
      | empty => simp at hbIn
      | node htR mnR mxR lR y rR =>
        obtain ⟨kL, hkL, hxk, hpx_eq, hnx_eq⟩ := isSliceOf_neighbors hvL hslL
        obtain ⟨kR, hkR, hyk, hpy_eq, hny_eq⟩ := isSliceOf_neighbors hvR hslR
        have hx_mem : x ∈ hL := hxk ▸ List.getElem_mem hkL
        have hy_mem : y ∈ hR := hyk ▸ List.getElem_mem hkR
        have hxy : x < y := hsep x hx_mem y hy_mem
        have hdx_xy : 0 < T.x y - T.x x := sub_pos.mpr (T.x_strictMono hxy)
        have hmem_L_lt : aStar < x → aStar ∈ lL.toList := fun hlt ↦ by
          simp only [HullTree.toList_node, List.mem_append, List.mem_cons] at haIn
          rcases haIn with h | rfl | h
          · exact h
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (hvL.2.2.2.2.2.2.1 aStar h)) (lt_irrefl _)
        have hmem_L_gt : x < aStar → aStar ∈ rL.toList := fun hgt ↦ by
          simp only [HullTree.toList_node, List.mem_append, List.mem_cons] at haIn
          rcases haIn with h | rfl | h
          · exact absurd (lt_trans (hvL.2.2.2.2.2.1 aStar h) hgt) (lt_irrefl _)
          · exact absurd hgt (lt_irrefl _)
          · exact h
        have hmem_R_lt : bStar < y → bStar ∈ lR.toList := fun hlt ↦ by
          simp only [HullTree.toList_node, List.mem_append, List.mem_cons] at hbIn
          rcases hbIn with h | rfl | h
          · exact h
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (hvR.2.2.2.2.2.2.1 bStar h)) (lt_irrefl _)
        have hmem_R_gt : y < bStar → bStar ∈ rR.toList := fun hgt ↦ by
          simp only [HullTree.toList_node, List.mem_append, List.mem_cons] at hbIn
          rcases hbIn with h | rfl | h
          · exact absurd (lt_trans (hvR.2.2.2.2.2.1 bStar h) hgt) (lt_irrefl _)
          · exact absurd hgt (lt_irrefl _)
          · exact h
        unfold findBridgeAux
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
        split_ifs with hGL hGR hRL_only hLR_only hBoth
        · -- Branch 1: `goLeftL`
          cases hpx : (match lL.maxV? with | some v => some v | none => pL) with
          | none => simp [hpx] at hGL
          | some px =>
            simp only [hpx] at hGL
            rw [hpx_eq] at hpx
            split_ifs at hpx with hk0
            · cases hpx
              have hlt : aStar < x := hxk ▸ T.bridge_goLeftL_lt hcL hsep hb hkL hk0 hy_mem
                (by simpa [hxk] using hGL)
              have hrec := ih (lL.toList.length +
                  (HullTree.node htR mnR mxR lR y rR).toList.length)
                (by simp at hmeas ⊢; omega)
                lL (.node htR mnR mxR lR y rR) pL (some x) pR sR
                hvL.1 hvR (isSliceOf_left hslL) hslR (hmem_L_lt hlt) hbIn rfl
              have hhL : lL.height < htL := by have := hvL.2.2.1; omega
              exact ⟨by simp only [HullTree.height_node] at hrec ⊢; omega, hrec.2⟩
        · -- Branch 2: `goRightR`
          cases hny : (match rR.minV? with | some v => some v | none => sR) with
          | none => simp [hny] at hGR
          | some ny =>
            simp only [hny] at hGR
            rw [hny_eq] at hny
            split_ifs at hny with hk1
            · cases hny
              have hlt : y < bStar := hyk ▸ T.bridge_goRightR_lt hcR hsep hb hx_mem hkR hk1
                (by simpa [hyk] using hGR)
              have hrec := ih ((HullTree.node htL mnL mxL lL x rL).toList.length +
                  rR.toList.length)
                (by simp at hmeas ⊢; omega)
                (.node htL mnL mxL lL x rL) rR pL sL (some y) sR
                hvL hvR.2.1 hslL (isSliceOf_right hslR) haIn (hmem_R_gt hlt) rfl
              have hhR : rR.height < htR := by have := hvR.2.2.1; omega
              exact ⟨by simp only [HullTree.height_node] at hrec ⊢; omega, hrec.2⟩
        · -- Branch 3: `goRightL ∧ ¬goLeftR`
          have hRL := ((Bool.and_eq_true ..).mp hRL_only).1
          have hnotLR : (match (match lR.maxV? with | some v => some v | none => pR) with
              | some py => !T.isNonConcaveTurn x py y | none => false) = false := by
            simpa using ((Bool.and_eq_true ..).mp hRL_only).2
          have hgt : x < aStar := by
            let sxy := (T.y y - T.y x) / (T.x y - T.x x)
            let cxy := T.y x - sxy * T.x x
            have hy_on : T.y y = sxy * T.x y + cxy := by
              dsimp only [sxy, cxy]; field_simp [ne_of_gt hdx_xy]; ring
            have hR_bel : ∀ w ∈ hR, T.y w ≤ sxy * T.x w + cxy := by
              refine T.below_chord_of_local_tangent hcR hkR (hyk ▸ hy_on)
                (fun hk0 ↦ ?_) (fun hk1 ↦ ?_)
              · have hpy : (match lR.maxV? with | some v => some v | none => pR) =
                    some (hR[kR - 1]'(by omega)) := by rw [hpy_eq]; simp [hk0]
                rw [hpy] at hnotLR
                have hcr := (T.isNonConcaveTurn_eq_true).mp
                  (Bool.eq_true_of_not_eq_false (by simpa using hnotLR))
                have hdx_py : 0 < T.x y - T.x (hR[kR - 1]'(by omega)) :=
                  sub_pos.mpr
                    (T.x_strictMono (hyk ▸ hcR.getElem_lt_of_lt (by omega) hkR (by omega)))
                rw [hyk]
                have hident : (T.y y - T.y x) * (T.x y - T.x (hR[kR - 1]'(by omega))) -
                    (T.y y - T.y (hR[kR - 1]'(by omega))) * (T.x y - T.x x) =
                    (T.y (hR[kR - 1]'(by omega)) - T.y x) *
                      (T.x y - T.x (hR[kR - 1]'(by omega))) -
                    (T.y y - T.y (hR[kR - 1]'(by omega))) *
                      (T.x (hR[kR - 1]'(by omega)) - T.x x) := by
                  ring
                exact (div_le_div_iff₀ hdx_xy hdx_py).mpr (by linarith)
              · have hny : (match rR.minV? with | some v => some v | none => sR) =
                    some hR[kR + 1] := by
                  rw [hny_eq]; simp [hk1]
                rw [hny] at hGR
                have hturn := (T.isNonConcaveTurn_eq_false).mp (Bool.eq_false_iff.mpr hGR)
                have hdx_ny : 0 < T.x hR[kR + 1] - T.x y :=
                  sub_pos.mpr (T.x_strictMono (hyk ▸ hcR.2.1 kR hk1))
                rw [hyk]
                exact le_of_lt ((div_lt_div_iff₀ hdx_ny hdx_xy).mpr hturn)
            have hnoGL : ∀ hk0 : 0 < kL,
                T.isNonConcaveTurn (hL[kL - 1]'(by omega)) hL[kL] y = false := by
              intro hk0
              have hpx : (match lL.maxV? with | some v => some v | none => pL) =
                  some (hL[kL - 1]'(by omega)) := by rw [hpx_eq]; simp [hk0]
              rw [hpx] at hGL; rw [hxk]; exact Bool.eq_false_iff.mpr hGL
            cases hnx : (match rL.minV? with | some v => some v | none => sL) with
            | none => simp [hnx] at hRL
            | some nx =>
              simp only [hnx] at hRL
              have hturn := (T.isNonConcaveTurn_eq_false).mp (by simpa using hRL)
              rw [hnx_eq] at hnx
              split_ifs at hnx with hk1
              · cases hnx
                have hx_lt_nx : x < hL[kL + 1] := hxk ▸ hcL.2.1 kL hk1
                have hnx_above : sxy * T.x hL[kL + 1] + cxy < T.y hL[kL + 1] := by
                  have hident : (T.y hL[kL + 1] - T.y x) * (T.x y - T.x x) -
                      (T.y y - T.y x) * (T.x hL[kL + 1] - T.x x) =
                      (T.y hL[kL + 1] - T.y x) * (T.x y - T.x hL[kL + 1]) -
                      (T.y y - T.y hL[kL + 1]) * (T.x hL[kL + 1] - T.x x) := by ring
                  have h2 : sxy * (T.x hL[kL + 1] - T.x x) < T.y hL[kL + 1] - T.y x := by
                    dsimp only [sxy]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdx_xy]; linarith
                  dsimp only [cxy]; linarith
                by_contra hle; push Not at hle
                have ha_bel : T.y aStar ≤ sxy * T.x aStar + cxy := by
                  have := T.below_xy_of_le_x hcL hkL (hxk ▸ hxy) hnoGL hb.1 (hxk ▸ hle)
                  rw [hxk] at this; dsimp only [sxy, cxy]; linarith
                exact T.not_strict_above_of_bridge (lt_of_le_of_lt hle hx_lt_nx)
                  (hsep _ (List.getElem_mem hk1) bStar hb.2.1)
                  ha_bel (hR_bel bStar hb.2.1) (hbelL _ (List.getElem_mem hk1)) hnx_above
          have hrec := ih (rL.toList.length +
              (HullTree.node htR mnR mxR lR y rR).toList.length)
            (by simp at hmeas ⊢; omega)
            rL (.node htR mnR mxR lR y rR) (some x) sL pR sR
            hvL.2.1 hvR (isSliceOf_right hslL) hslR (hmem_L_gt hgt) hbIn rfl
          have hhL : rL.height < htL := by have := hvL.2.2.1; omega
          exact ⟨by simp only [HullTree.height_node] at hrec ⊢; omega, hrec.2⟩
        · -- Branch 4: `¬goRightL ∧ goLeftR`
          have hLR := ((Bool.and_eq_true ..).mp hLR_only).2
          have hnotRL : (match (match rL.minV? with | some v => some v | none => sL) with
              | some nx => !T.isNonConcaveTurn x nx y | none => false) = false := by
            simpa using ((Bool.and_eq_true ..).mp hLR_only).1
          have hlt : bStar < y := by
            let sxy := (T.y y - T.y x) / (T.x y - T.x x)
            let cxy := T.y x - sxy * T.x x
            have hx_on : T.y x = sxy * T.x x + cxy := by dsimp only [cxy]; ring
            have hL_bel : ∀ v ∈ hL, T.y v ≤ sxy * T.x v + cxy := by
              refine T.below_chord_of_local_tangent hcL hkL (hxk ▸ hx_on)
                (fun hk0 ↦ ?_) (fun hk1 ↦ ?_)
              · have hpx : (match lL.maxV? with | some v => some v | none => pL) =
                    some (hL[kL - 1]'(by omega)) := by rw [hpx_eq]; simp [hk0]
                rw [hpx] at hGL
                have hturn := (T.isNonConcaveTurn_eq_false).mp (Bool.eq_false_iff.mpr hGL)
                have hdx_px : 0 < T.x x - T.x (hL[kL - 1]'(by omega)) :=
                  sub_pos.mpr
                    (T.x_strictMono (hxk ▸ hcL.getElem_lt_of_lt (by omega) hkL (by omega)))
                rw [hxk]
                exact le_of_lt ((div_lt_div_iff₀ hdx_xy hdx_px).mpr hturn)
              · have hnx : (match rL.minV? with | some v => some v | none => sL) =
                    some hL[kL + 1] := by
                  rw [hnx_eq]; simp [hk1]
                rw [hnx] at hnotRL
                have hcr := (T.isNonConcaveTurn_eq_true).mp
                  (Bool.eq_true_of_not_eq_false (by simpa using hnotRL))
                have hdx_nx : 0 < T.x hL[kL + 1] - T.x x :=
                  sub_pos.mpr (T.x_strictMono (hxk ▸ hcL.2.1 kL hk1))
                rw [hxk]
                have hident : (T.y hL[kL + 1] - T.y x) * (T.x y - T.x x) -
                    (T.y y - T.y x) * (T.x hL[kL + 1] - T.x x) =
                    (T.y hL[kL + 1] - T.y x) * (T.x y - T.x hL[kL + 1]) -
                    (T.y y - T.y hL[kL + 1]) * (T.x hL[kL + 1] - T.x x) := by ring
                exact (div_le_div_iff₀ hdx_nx hdx_xy).mpr (by linarith)
            have hnoGR : ∀ hk1 : kR + 1 < hR.length,
                T.isNonConcaveTurn x hR[kR] hR[kR + 1] = false := by
              intro hk1
              have hny : (match rR.minV? with | some v => some v | none => sR) =
                  some hR[kR + 1] := by
                rw [hny_eq]; simp [hk1]
              rw [hny] at hGR; rw [hyk]; exact Bool.eq_false_iff.mpr hGR
            cases hpy : (match lR.maxV? with | some v => some v | none => pR) with
            | none => simp [hpy] at hLR
            | some py =>
              simp only [hpy] at hLR
              have hturn := (T.isNonConcaveTurn_eq_false).mp (by simpa using hLR)
              rw [hpy_eq] at hpy
              split_ifs at hpy with hk0
              · cases hpy
                have hpy_lt : hR[kR - 1]'(by omega) < y :=
                  hyk ▸ hcR.getElem_lt_of_lt (by omega) hkR (by omega)
                have hpy_above : sxy * T.x (hR[kR - 1]'(by omega)) + cxy <
                    T.y (hR[kR - 1]'(by omega)) := by
                  have hident : (T.y (hR[kR - 1]'(by omega)) - T.y x) * (T.x y - T.x x) -
                      (T.y y - T.y x) * (T.x (hR[kR - 1]'(by omega)) - T.x x) =
                      (T.y (hR[kR - 1]'(by omega)) - T.y x) *
                        (T.x y - T.x (hR[kR - 1]'(by omega))) -
                      (T.y y - T.y (hR[kR - 1]'(by omega))) *
                        (T.x (hR[kR - 1]'(by omega)) - T.x x) := by
                    ring
                  have h2 : sxy * (T.x (hR[kR - 1]'(by omega)) - T.x x) <
                      T.y (hR[kR - 1]'(by omega)) - T.y x := by
                    dsimp only [sxy]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdx_xy]; linarith
                  dsimp only [cxy]; linarith
                by_contra hge; push Not at hge
                have hb_bel : T.y bStar ≤ sxy * T.x bStar + cxy := by
                  have := T.below_xy_of_ge_y hcR hkR (hyk ▸ hxy) hnoGR hb.2.1 (hyk ▸ hge)
                  rw [hyk] at this; dsimp only [sxy, cxy]; linarith
                exact T.not_strict_above_of_bridge
                  (hsep aStar hb.1 _ (List.getElem_mem (by omega)))
                  (lt_of_lt_of_le hpy_lt hge)
                  (hL_bel aStar hb.1) hb_bel (hbelR _ (List.getElem_mem (by omega))) hpy_above
          have hrec := ih ((HullTree.node htL mnL mxL lL x rL).toList.length + lR.toList.length)
            (by simp at hmeas ⊢; omega)
            (.node htL mnL mxL lL x rL) lR pL sL pR (some y)
            hvL hvR.1 hslL (isSliceOf_left hslR) haIn (hmem_R_lt hlt) rfl
          have hhR : lR.height < htR := by have := hvR.2.2.1; omega
          exact ⟨by simp only [HullTree.height_node] at hrec ⊢; omega, hrec.2⟩
        · -- Branch 5: `goRightL ∧ goLeftR` (Overmars–van Leeuwen Case 9)
          have hRL := ((Bool.and_eq_true ..).mp hBoth).1
          have hLR := ((Bool.and_eq_true ..).mp hBoth).2
          cases hnx : (match rL.minV? with | some v => some v | none => sL) with
          | none => simp [hnx] at hRL
          | some nx =>
            cases hpy : (match lR.maxV? with | some v => some v | none => pR) with
            | none => simp [hpy] at hLR
            | some py =>
              simp only [hnx] at hRL; simp only [hpy] at hLR
              have hturnL := (T.isNonConcaveTurn_eq_false).mp (by simpa using hRL)
              have hturnR := (T.isNonConcaveTurn_eq_false).mp (by simpa using hLR)
              rw [hnx_eq] at hnx; rw [hpy_eq] at hpy
              split_ifs at hnx with hk1
              · split_ifs at hpy with hk0
                · cases hnx; cases hpy
                  have hx_lt_nx : x < hL[kL + 1] := hxk ▸ hcL.2.1 kL hk1
                  have hpy_lt_y : hR[kR - 1]'(by omega) < y :=
                    hyk ▸ hcR.getElem_lt_of_lt (by omega) hkR (by omega)
                  have hdx1 : 0 < T.x hL[kL + 1] - T.x x := sub_pos.mpr (T.x_strictMono hx_lt_nx)
                  have hdx2 : 0 < T.x y - T.x (hR[kR - 1]'(by omega)) :=
                    sub_pos.mpr (T.x_strictMono hpy_lt_y)
                  let s1 := (T.y hL[kL + 1] - T.y x) / (T.x hL[kL + 1] - T.x x)
                  let s2 := (T.y y - T.y (hR[kR - 1]'(by omega))) /
                    (T.x y - T.x (hR[kR - 1]'(by omega)))
                  have hs1_gt : (T.y y - T.y x) / (T.x y - T.x x) < s1 := by
                    have hident : (T.y hL[kL + 1] - T.y x) * (T.x y - T.x x) -
                        (T.y y - T.y x) * (T.x hL[kL + 1] - T.x x) =
                        (T.y hL[kL + 1] - T.y x) * (T.x y - T.x hL[kL + 1]) -
                        (T.y y - T.y hL[kL + 1]) * (T.x hL[kL + 1] - T.x x) := by ring
                    exact (div_lt_div_iff₀ hdx_xy hdx1).mpr (by linarith)
                  have hs2_lt : s2 < (T.y y - T.y x) / (T.x y - T.x x) := by
                    have hident : (T.y y - T.y x) * (T.x y - T.x (hR[kR - 1]'(by omega))) -
                        (T.y y - T.y (hR[kR - 1]'(by omega))) * (T.x y - T.x x) =
                        (T.y (hR[kR - 1]'(by omega)) - T.y x) *
                          (T.x y - T.x (hR[kR - 1]'(by omega))) -
                        (T.y y - T.y (hR[kR - 1]'(by omega))) *
                          (T.x (hR[kR - 1]'(by omega)) - T.x x) := by ring
                    exact (div_lt_div_iff₀ hdx2 hdx_xy).mpr (by linarith)
                  have hs12 : 0 < s1 - s2 := by linarith
                  let xInt := ((T.y y - s2 * T.x y) - (T.y x - s1 * T.x x)) / (s1 - s2)
                  have hL1_eq_L2 : T.y x + s1 * (xInt - T.x x) = T.y y + s2 * (xInt - T.x y) := by
                    dsimp only [xInt]; field_simp [ne_of_gt hs12]; ring
                  have hL1_sup : ∀ v ∈ hL, T.y v ≤ T.y x + s1 * (T.x v - T.x x) := fun v hv ↦ by
                    have := T.concave_below_edge_line hcL hk1 hv
                    simpa only [hxk, s1] using this
                  have hL2_sup : ∀ w ∈ hR, T.y w ≤ T.y y + s2 * (T.x w - T.x y) := fun w hw ↦ by
                    have h1 : kR - 1 + 1 = kR := by omega
                    have := T.concave_below_edge_line hcR (show kR - 1 + 1 < hR.length by omega) hw
                    simp only [h1, hyk] at this
                    have heq : T.y (hR[kR - 1]'(by omega)) +
                        s2 * (T.x w - T.x (hR[kR - 1]'(by omega))) =
                        T.y y + s2 * (T.x w - T.x y) := by
                      dsimp only [s2]; field_simp [ne_of_gt hdx2]; ring
                    linarith
                  dsimp only
                  split_ifs with hxInt_le
                  · have hgt : x < aStar := by
                      by_contra hle; push Not at hle
                      have ha1 : T.y aStar ≤ s1 * T.x aStar + (T.y x - s1 * T.x x) := by
                        linarith [hL1_sup aStar hb.1]
                      have hb_gt : xInt < T.x bStar := lt_of_le_of_lt hxInt_le (hsepR bStar hb.2.1)
                      have hb1 : T.y bStar < s1 * T.x bStar + (T.y x - s1 * T.x x) := by
                        have := hL2_sup bStar hb.2.1; nlinarith
                      have hnx_on : T.y hL[kL + 1] =
                          s1 * T.x hL[kL + 1] + (T.y x - s1 * T.x x) := by
                        dsimp only [s1]; field_simp [ne_of_gt hdx1]; ring
                      exact T.not_on_line_of_strict_bridge (lt_of_le_of_lt hle hx_lt_nx)
                        (hsep _ (List.getElem_mem hk1) bStar hb.2.1)
                        ha1 (le_of_lt hb1) (Or.inr hb1) (hbelL _ (List.getElem_mem hk1)) hnx_on
                    have hrec := ih (rL.toList.length +
                        (HullTree.node htR mnR mxR lR y rR).toList.length)
                      (by simp at hmeas ⊢; omega)
                      rL (.node htR mnR mxR lR y rR) (some x) sL pR sR
                      hvL.2.1 hvR (isSliceOf_right hslL) hslR (hmem_L_gt hgt) hbIn rfl
                    have hhL : rL.height < htL := by have := hvL.2.2.1; omega
                    exact ⟨by simp only [HullTree.height_node] at hrec ⊢; omega, hrec.2⟩
                  · have hlt : bStar < y := by
                      by_contra hge; push Not at hge
                      have ha_lt : T.x aStar < xInt :=
                        lt_of_le_of_lt (hsepL aStar hb.1) (not_le.mp hxInt_le)
                      have ha2 : T.y aStar < s2 * T.x aStar + (T.y y - s2 * T.x y) := by
                        have := hL1_sup aStar hb.1; nlinarith
                      have hb2 : T.y bStar ≤ s2 * T.x bStar + (T.y y - s2 * T.x y) := by
                        linarith [hL2_sup bStar hb.2.1]
                      have hpy_on : T.y (hR[kR - 1]'(by omega)) =
                          s2 * T.x (hR[kR - 1]'(by omega)) + (T.y y - s2 * T.x y) := by
                        dsimp only [s2]; field_simp [ne_of_gt hdx2]; ring
                      exact T.not_on_line_of_strict_bridge
                        (hsep aStar hb.1 _ (List.getElem_mem (by omega)))
                        (lt_of_lt_of_le hpy_lt_y hge)
                        (le_of_lt ha2) hb2 (Or.inl ha2) (hbelR _ (List.getElem_mem (by omega)))
                        hpy_on
                    have hrec := ih ((HullTree.node htL mnL mxL lL x rL).toList.length +
                        lR.toList.length)
                      (by simp at hmeas ⊢; omega)
                      (.node htL mnL mxL lL x rL) lR pL sL pR (some y)
                      hvL hvR.1 hslL (isSliceOf_left hslR) haIn (hmem_R_lt hlt) rfl
                    have hhR : lR.height < htR := by have := hvR.2.2.1; omega
                    exact ⟨by simp only [HullTree.height_node] at hrec ⊢; omega, hrec.2⟩
        · -- Branch 6: all 4 flags false → `(x, y)` IS an exact `IsUpperBridge`!
          have hnotRL : (match (match rL.minV? with | some v => some v | none => sL) with
              | some nx => !T.isNonConcaveTurn x nx y | none => false) = false := by
            cases h1 : (match (match rL.minV? with | some v => some v | none => sL) with
                | some nx => !T.isNonConcaveTurn x nx y | none => false) <;>
              cases h2 : (match (match lR.maxV? with | some v => some v | none => pR) with
                | some py => !T.isNonConcaveTurn x py y | none => false) <;> simp_all
          have hnotLR : (match (match lR.maxV? with | some v => some v | none => pR) with
              | some py => !T.isNonConcaveTurn x py y | none => false) = false := by
            cases h1 : (match (match rL.minV? with | some v => some v | none => sL) with
                | some nx => !T.isNonConcaveTurn x nx y | none => false) <;>
              cases h2 : (match (match lR.maxV? with | some v => some v | none => pR) with
                | some py => !T.isNonConcaveTurn x py y | none => false) <;> simp_all
          simp only [TimeM.time_pure, TimeM.ret_pure]
          refine ⟨by omega, hx_mem, hy_mem, hxy, ?_, ?_, ?_, ?_⟩
          · intro v hv hvx
            obtain ⟨kV, hkV, rfl⟩ := List.getElem_of_mem hv
            have hkV_lt : kV < kL := hcL.idx_lt_of_getElem_lt hkV hkL (hxk ▸ hvx)
            have hpx : (match lL.maxV? with | some v => some v | none => pL) =
                some (hL[kL - 1]'(by omega)) := by rw [hpx_eq]; simp [show 0 < kL by omega]
            rw [hpx] at hGL
            have hturn := (T.isNonConcaveTurn_eq_false).mp (Bool.eq_false_iff.mpr hGL)
            have hdx_px : 0 < T.x x - T.x (hL[kL - 1]'(by omega)) :=
              sub_pos.mpr (T.x_strictMono (hxk ▸ hcL.getElem_lt_of_lt (by omega) hkL (by omega)))
            have hdx_vx : 0 < T.x x - T.x hL[kV] := sub_pos.mpr (T.x_strictMono hvx)
            have hsl1 : (T.y y - T.y x) / (T.x y - T.x x) <
                (T.y x - T.y (hL[kL - 1]'(by omega))) / (T.x x - T.x (hL[kL - 1]'(by omega))) :=
              (div_lt_div_iff₀ hdx_xy hdx_px).mpr hturn
            have hsl_v : (T.y y - T.y x) / (T.x y - T.x x) <
                (T.y x - T.y hL[kV]) / (T.x x - T.x hL[kV]) := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkV_lt) with h1 | h1
              · have : kV = kL - 1 := by omega
                subst this; exact hsl1
              · rw [← hxk] at hsl1 ⊢
                exact lt_trans hsl1
                  ((T.concave_chord_slope_bounds hcL kV kL hkV hkL hkV_lt).2
                    (by omega) (by omega))
            exact (div_lt_div_iff₀ hdx_xy hdx_vx).mp hsl_v
          · intro v hv hxv
            obtain ⟨kV, hkV, rfl⟩ := List.getElem_of_mem hv
            have hkL_lt : kL < kV := hcL.idx_lt_of_getElem_lt hkL hkV (hxk ▸ hxv)
            have hnx : (match rL.minV? with | some v => some v | none => sL) =
                some (hL[kL + 1]'(by omega)) := by
              rw [hnx_eq]; simp [show kL + 1 < hL.length by omega]
            rw [hnx] at hnotRL
            have hturn := (T.isNonConcaveTurn_eq_true).mp
              (Bool.eq_true_of_not_eq_false (by simpa using hnotRL))
            have hdx_nx : 0 < T.x (hL[kL + 1]'(by omega)) - T.x x :=
              sub_pos.mpr (T.x_strictMono (hxk ▸ hcL.2.1 kL (by omega)))
            have hdx_xv : 0 < T.x hL[kV] - T.x x := sub_pos.mpr (T.x_strictMono hxv)
            have hident : (T.y (hL[kL + 1]'(by omega)) - T.y x) * (T.x y - T.x x) -
                (T.y y - T.y x) * (T.x (hL[kL + 1]'(by omega)) - T.x x) =
                (T.y (hL[kL + 1]'(by omega)) - T.y x) * (T.x y - T.x (hL[kL + 1]'(by omega))) -
                (T.y y - T.y (hL[kL + 1]'(by omega))) * (T.x (hL[kL + 1]'(by omega)) - T.x x) := by
              ring
            have hsl1 : (T.y (hL[kL + 1]'(by omega)) - T.y x) /
                  (T.x (hL[kL + 1]'(by omega)) - T.x x) ≤
                (T.y y - T.y x) / (T.x y - T.x x) :=
              (div_le_div_iff₀ hdx_nx hdx_xy).mpr (by linarith)
            have hsl_v : (T.y hL[kV] - T.y x) / (T.x hL[kV] - T.x x) ≤
                (T.y y - T.y x) / (T.x y - T.x x) := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkL_lt) with rfl | h1
              · exact hsl1
              · rw [← hxk] at hsl1 ⊢
                exact le_trans (le_of_lt ((T.concave_chord_slope_bounds hcL kL kV hkL hkV hkL_lt).1
                  (by omega) h1)) hsl1
            exact (div_le_div_iff₀ hdx_xv hdx_xy).mp hsl_v
          · intro w hw hwy
            obtain ⟨kW, hkW, rfl⟩ := List.getElem_of_mem hw
            have hkW_lt : kW < kR := hcR.idx_lt_of_getElem_lt hkW hkR (hyk ▸ hwy)
            have hpy : (match lR.maxV? with | some v => some v | none => pR) =
                some (hR[kR - 1]'(by omega)) := by rw [hpy_eq]; simp [show 0 < kR by omega]
            rw [hpy] at hnotLR
            have hturn := (T.isNonConcaveTurn_eq_true).mp
              (Bool.eq_true_of_not_eq_false (by simpa using hnotLR))
            have hdx_py : 0 < T.x y - T.x (hR[kR - 1]'(by omega)) :=
              sub_pos.mpr (T.x_strictMono (hyk ▸ hcR.getElem_lt_of_lt (by omega) hkR (by omega)))
            have hdx_wy : 0 < T.x y - T.x hR[kW] := sub_pos.mpr (T.x_strictMono hwy)
            have hident1 : (T.y y - T.y x) * (T.x y - T.x (hR[kR - 1]'(by omega))) -
                (T.y y - T.y (hR[kR - 1]'(by omega))) * (T.x y - T.x x) =
                (T.y (hR[kR - 1]'(by omega)) - T.y x) * (T.x y - T.x (hR[kR - 1]'(by omega))) -
                (T.y y - T.y (hR[kR - 1]'(by omega))) * (T.x (hR[kR - 1]'(by omega)) - T.x x) := by
              ring
            have hsl1 : (T.y y - T.y x) / (T.x y - T.x x) ≤
                (T.y y - T.y (hR[kR - 1]'(by omega))) / (T.x y - T.x (hR[kR - 1]'(by omega))) :=
              (div_le_div_iff₀ hdx_xy hdx_py).mpr (by linarith)
            have hsl_w : (T.y y - T.y x) / (T.x y - T.x x) ≤
                (T.y y - T.y hR[kW]) / (T.x y - T.x hR[kW]) := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkW_lt) with h1 | h1
              · have : kW = kR - 1 := by omega
                subst this; exact hsl1
              · rw [← hyk] at hsl1 ⊢
                exact le_trans hsl1
                  (le_of_lt ((T.concave_chord_slope_bounds hcR kW kR hkW hkR hkW_lt).2
                    (by omega) (by omega)))
            have hmul := (div_le_div_iff₀ hdx_xy hdx_wy).mp hsl_w
            have hident2 : (T.y hR[kW] - T.y x) * (T.x y - T.x x) -
                (T.y y - T.y x) * (T.x hR[kW] - T.x x) =
                (T.y y - T.y x) * (T.x y - T.x hR[kW]) -
                (T.y y - T.y hR[kW]) * (T.x y - T.x x) := by ring
            linarith
          · intro w hw hyw
            obtain ⟨kW, hkW, rfl⟩ := List.getElem_of_mem hw
            have hkR_lt : kR < kW := hcR.idx_lt_of_getElem_lt hkR hkW (hyk ▸ hyw)
            have hny : (match rR.minV? with | some v => some v | none => sR) =
                some (hR[kR + 1]'(by omega)) := by
              rw [hny_eq]; simp [show kR + 1 < hR.length by omega]
            rw [hny] at hGR
            have hturn := (T.isNonConcaveTurn_eq_false).mp (Bool.eq_false_iff.mpr hGR)
            have hdx_ny : 0 < T.x (hR[kR + 1]'(by omega)) - T.x y :=
              sub_pos.mpr (T.x_strictMono (hyk ▸ hcR.2.1 kR (by omega)))
            have hdx_yw : 0 < T.x hR[kW] - T.x y := sub_pos.mpr (T.x_strictMono hyw)
            have hsl1 : (T.y (hR[kR + 1]'(by omega)) - T.y y) /
                  (T.x (hR[kR + 1]'(by omega)) - T.x y) <
                (T.y y - T.y x) / (T.x y - T.x x) :=
              (div_lt_div_iff₀ hdx_ny hdx_xy).mpr hturn
            have hsl_w : (T.y hR[kW] - T.y y) / (T.x hR[kW] - T.x y) <
                (T.y y - T.y x) / (T.x y - T.x x) := by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkR_lt) with rfl | h1
              · exact hsl1
              · rw [← hyk] at hsl1 ⊢
                exact lt_trans ((T.concave_chord_slope_bounds hcR kR kW hkR hkW hkR_lt).1
                  (by omega) h1) hsl1
            exact (div_lt_div_iff₀ hdx_yw hdx_xy).mp hsl_w

/-- Exact specification of `findBridge`: runs in `≤ tL.height + tR.height + 1` ticks and returns
an exact `IsUpperBridge`. -/
theorem findBridge_spec (T : Terrain n) {xSep : ℝ} {tL tR : HullTree n}
    (hvL : tL.Valid) (hvR : tR.Valid)
    (hcL : IsConcaveHull T tL.toList) (hcR : IsConcaveHull T tR.toList)
    (hsepL : ∀ v ∈ tL.toList, T.x v ≤ xSep) (hsepR : ∀ w ∈ tR.toList, xSep < T.x w) :
    (T.findBridge xSep tL tR).time ≤ tL.height + tR.height + 1 ∧
      T.IsUpperBridge tL.toList tR.toList
        (T.findBridge xSep tL tR).ret.1 (T.findBridge xSep tL tR).ret.2 := by
  have hsep : ∀ a ∈ tL.toList, ∀ b ∈ tR.toList, a < b := fun a ha b hb ↦
    T.x_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (hsepL a ha) (hsepR b hb))
  obtain ⟨aStar, bStar, hb⟩ := T.exists_upperBridge hcL hcR hsep
  exact T.findBridgeAux_spec hcL hcR hsepL hsepR hb tL tR none none none none
    hvL hvR ⟨[], [], by simp, rfl, rfl⟩ ⟨[], [], by simp, rfl, rfl⟩ hb.1 hb.2.1

end Terrain

end Papers.arxiv_2301_05049

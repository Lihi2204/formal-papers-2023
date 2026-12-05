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

public import Papers.arxiv_2301_05049.ColVisHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bidirectional `O(n + (m^2 + k_c) log n)` Colored Visibility Map Algorithm (`computeColVis`)

This module combines the rightward sweep `colVisHalf` on `T` and on `T.reflect` to compute the full
colored visibility map `ColVis(T, P)` (Hurtado et al. 2014, cited in `arXiv:2301.05049`,
Section 3.3) in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space.

## Main definitions

* `Terrain.computeColVis`: computes the initial visible viewpoints `vInit` at `T.xMin` and the full
  list of viewpoint visibility transitions `evs` across `T.openDomain`.

## Main results

* `Terrain.visible_xMin_iff_right_nhd`: under `NoThreeCollinear`, a viewpoint sees `T.xMin` iff it
  sees a right neighborhood `(T.xMin, T.xMin + δ)`.
* `Terrain.computeColVis_spec`: exact initial-set correctness, exact local appear/disappear
  characterization, open-interval constancy of `visibleFinset P`, and `O(n + (m^2 + k_c) log n)`
  time / `O(n + m^2 + k_c)` space bounds.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

namespace Terrain

variable {n : ℕ}

/-- Compute `V_init` (viewpoints visible at `T.xMin`) and the complete list of visibility
transitions `evs` across `T.openDomain` in `O(n + (m^2 + k_c) log n)` time and
`O(n + m^2 + k_c)` space. -/
noncomputable def computeColVis (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    TimeM ℕ (List (Fin n) × List (VisTransition n)) :=
  T.colVisHalf rs pList >>= fun (_, evsR) ↦
    T.reflect.buildRayShooter >>= fun rsRev ↦
      let pRev := pList.map Fin.rev
      TimeM.tick pList.length >>= fun _ ↦
        T.reflect.colVisHalf rsRev pRev >>= fun (vInitRev, evsLRev) ↦
          avlToListM vInitRev >>= fun initList ↦
            TimeM.tick (evsLRev.length + 1) >>= fun _ ↦
              let evsL := evsLRev.map fun e ↦
                { q := -e.q, vp := e.vp.rev, isAppear := !e.isAppear }
              pure (initList, evsR ++ evsL)

/-- Local-constancy lemma: if `P` is a predicate on `ℝ` with no jump on `(a, b)`, then `P` is
constant on `(a, b)`. -/
private theorem constant_on_Ioo_of_locally_constant {P : ℝ → Prop} {a b : ℝ}
    (hloc : ∀ q ∈ Set.Ioo a b, ∃ δ > 0,
      ∀ t₁ ∈ Set.Ioo (q - δ) q, ∀ t₂ ∈ Set.Ioo q (q + δ), P t₁ ↔ P t₂)
    (hpt : ∀ q ∈ Set.Ioo a b, ∃ δ > 0,
      (∀ t ∈ Set.Ioo (q - δ) q, P t ↔ P q) ∨ (∀ t ∈ Set.Ioo q (q + δ), P t ↔ P q))
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    P s ↔ P t := by
  have hopen : ∀ q ∈ Set.Ioo a b, ∃ δ > 0, ∀ u ∈ Set.Ioo (q - δ) (q + δ), P u ↔ P q := by
    intro q hq
    obtain ⟨δ₁, hδ₁, h1⟩ := hloc q hq
    obtain ⟨δ₂, hδ₂, h2⟩ := hpt q hq
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu ↦ ?_⟩
    have hu1 : q - δ₁ < u := by linarith [hu.1, min_le_left δ₁ δ₂]
    have hu2 : u < q + δ₁ := by linarith [hu.2, min_le_left δ₁ δ₂]
    have hu1' : q - δ₂ < u := by linarith [hu.1, min_le_right δ₁ δ₂]
    have hu2' : u < q + δ₂ := by linarith [hu.2, min_le_right δ₁ δ₂]
    rcases lt_trichotomy u q with hlt | rfl | hgt
    · rcases h2 with hL | hR
      · exact hL u ⟨hu1', hlt⟩
      · set r := q + min δ₁ δ₂ / 2
        have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
        have hr1 : r ∈ Set.Ioo q (q + δ₁) :=
          ⟨by dsimp only [r]; linarith,
           by dsimp only [r]; linarith [min_le_left δ₁ δ₂]⟩
        have hr2 : r ∈ Set.Ioo q (q + δ₂) :=
          ⟨by dsimp only [r]; linarith,
           by dsimp only [r]; linarith [min_le_right δ₁ δ₂]⟩
        exact (h1 u ⟨hu1, hlt⟩ r hr1).trans (hR r hr2)
    · exact Iff.rfl
    · rcases h2 with hL | hR
      · set l := q - min δ₁ δ₂ / 2
        have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
        have hl1 : l ∈ Set.Ioo (q - δ₁) q :=
          ⟨by dsimp only [l]; linarith [min_le_left δ₁ δ₂],
           by dsimp only [l]; linarith⟩
        have hl2 : l ∈ Set.Ioo (q - δ₂) q :=
          ⟨by dsimp only [l]; linarith [min_le_right δ₁ δ₂],
           by dsimp only [l]; linarith⟩
        exact (h1 l hl1 u ⟨hgt, hu2⟩).symm.trans (hL l hl2)
      · exact hR u ⟨hgt, hu2'⟩
  set U := Set.Ioo a b ∩ {x | P x}
  set V := Set.Ioo a b ∩ {x | ¬ P x}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun q ⟨hq, hPq⟩ ↦ by
    obtain ⟨δ, hδ, hall⟩ := hopen q hq
    filter_upwards [Ioo_mem_nhds (show max a (q - δ) < q from max_lt hq.1 (by linarith))
      (show q < min b (q + δ) from lt_min hq.2 (by linarith))] with u hu
    exact ⟨⟨lt_of_le_of_lt (le_max_left ..) hu.1, lt_of_lt_of_le hu.2 (min_le_left ..)⟩,
      (hall u ⟨lt_of_le_of_lt (le_max_right ..) hu.1,
        lt_of_lt_of_le hu.2 (min_le_right ..)⟩).mpr hPq⟩
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun q ⟨hq, hPq⟩ ↦ by
    obtain ⟨δ, hδ, hall⟩ := hopen q hq
    filter_upwards [Ioo_mem_nhds (show max a (q - δ) < q from max_lt hq.1 (by linarith))
      (show q < min b (q + δ) from lt_min hq.2 (by linarith))] with u hu
    exact ⟨⟨lt_of_le_of_lt (le_max_left ..) hu.1, lt_of_lt_of_le hu.2 (min_le_left ..)⟩,
      fun h ↦ hPq ((hall u ⟨lt_of_le_of_lt (le_max_right ..) hu.1,
        lt_of_lt_of_le hu.2 (min_le_right ..)⟩).mp h)⟩
  have hconn := isPreconnected_Ioo (a := a) (b := b) U V hU_open hV_open
    (fun x hx ↦ by by_cases h : P x <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩])
  constructor
  · intro hPs
    by_contra hPt
    obtain ⟨x, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hconn ⟨s, hs, ⟨hs, hPs⟩⟩ ⟨t, ht, ⟨ht, hPt⟩⟩
    exact h2 h1
  · intro hPt
    by_contra hPs
    obtain ⟨x, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hconn ⟨t, ht, ⟨ht, hPt⟩⟩ ⟨s, hs, ⟨hs, hPs⟩⟩
    exact h2 h1

/-- Local behavior of `t ↦ T.Visible (T.x i) t` at a vertex `x_j` with `i < j < n - 1`. -/
private theorem visible_right_local_at_vertex (T : Terrain n) (hntc : T.NoThreeCollinear)
    (i : Fin n) {j : ℕ} (hj : j + 1 < n) (hij : i.1 < j) :
    T.IsRightDisappear i j hj ∨
    (∃ δ > 0,
      (∀ t ∈ Set.Ioo (T.x ⟨j, by omega⟩ - δ) (T.x ⟨j, by omega⟩),
        T.Visible (T.x i) t ↔ T.Visible (T.x i) (T.x ⟨j, by omega⟩)) ∧
      (∀ t ∈ Set.Ioo (T.x ⟨j, by omega⟩) (T.x ⟨j, by omega⟩ + δ),
        T.Visible (T.x i) t ↔ T.Visible (T.x i) (T.x ⟨j, by omega⟩))) := by
  have hj0 : 0 < j := by omega
  by_cases hv_j : T.Visible (T.x i) (T.x ⟨j, by omega⟩)
  · by_cases hsl : T.edgeSlope j hj <
        (T.y ⟨j, by omega⟩ - T.y i) / (T.x ⟨j, by omega⟩ - T.x i)
    · exact Or.inl ⟨hij, hv_j, hsl⟩
    · right
      have hv_right : ∀ t ∈ Set.Icc (T.x ⟨j, by omega⟩) (T.x ⟨j + 1, hj⟩),
          T.Visible (T.x i) t := fun t ht ↦
        T.visible_edge_of_slope_le hj hij hv_j (le_of_not_gt hsl) ht.1 ht.2
      have hv_left : ∃ δ₁ > 0, ∀ t ∈ Set.Ioo (T.x ⟨j, by omega⟩ - δ₁) (T.x ⟨j, by omega⟩),
          T.Visible (T.x i) t := by
        by_cases hv_prev : T.Visible (T.x i) (T.x ⟨j - 1, by omega⟩)
        · by_cases hij1 : i.1 < j - 1
          · have hsl_prev : (T.y ⟨j - 1, by omega⟩ - T.y i) /
                (T.x ⟨j - 1, by omega⟩ - T.x i) ≤ T.edgeSlope (j - 1) (by omega) := by
              by_contra hgt
              exact T.not_visible_edge_of_edgeSlope_lt (k := j - 1) (by omega) hij1
                (lt_of_not_ge hgt)
                (T.x_strictMono (show (⟨j - 1, by omega⟩ : Fin n) < ⟨j, by omega⟩ by
                  change j - 1 < j; omega))
                (by have : (⟨(j - 1) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by
                      ext; simp; omega
                    rw [this]) hv_j
            refine ⟨T.x ⟨j, by omega⟩ - T.x ⟨j - 1, by omega⟩,
              sub_pos.mpr (T.x_strictMono (show (⟨j - 1, by omega⟩ : Fin n) < ⟨j, by omega⟩ by
                change j - 1 < j; omega)), fun t ht ↦
              T.visible_edge_of_slope_le (k := j - 1) (by omega) hij1 hv_prev hsl_prev
                (by linarith [ht.1])
                (by have : (⟨(j - 1) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by
                      ext; simp; omega
                    rw [this]; exact le_of_lt ht.2)⟩
          · have hi_eq : i = ⟨j - 1, by omega⟩ := by ext; change i.1 = j - 1; omega
            refine ⟨T.x ⟨j, by omega⟩ - T.x i, sub_pos.mpr (T.x_strictMono hij), fun t ht ↦ ?_⟩
            have hxi_eq : T.x i = T.x ⟨j - 1, by omega⟩ := congrArg T.x hi_eq
            rw [hxi_eq]
            exact T.visible_self_edge_right (k := j - 1) (by omega)
              (by linarith [ht.1, hxi_eq])
              (by have : (⟨(j - 1) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by
                    ext; simp; omega
                  rw [this]; exact le_of_lt ht.2)
        · obtain ⟨a, hp⟩ := T.exists_pendingReappear_of_visible_edge_right hntc (P := {i})
            hj0 (by omega) (Finset.mem_singleton_self i) hij hv_j hv_prev
          exact ⟨T.x ⟨j, by omega⟩ - a, sub_pos.mpr hp.2.2.2.2.1,
            fun t ht ↦ hp.2.2.2.2.2.2 t ⟨by linarith [ht.1], le_of_lt ht.2⟩⟩
      obtain ⟨δ₁, hδ₁, hL⟩ := hv_left
      have hδ₂ : 0 < T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩ :=
        sub_pos.mpr (T.x_strictMono (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ by
          change j < j + 1; omega))
      refine ⟨min δ₁ (T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩), lt_min hδ₁ hδ₂, ?_, ?_⟩
      · intro t ht
        exact ⟨fun _ ↦ hv_j, fun _ ↦ hL t
          ⟨by linarith [ht.1, min_le_left δ₁ (T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩)], ht.2⟩⟩
      · intro t ht
        exact ⟨fun _ ↦ hv_j, fun _ ↦ hv_right t
          ⟨le_of_lt ht.1,
           by linarith [ht.2, min_le_right δ₁ (T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩)]⟩⟩
  · right
    have hopen := (T.isClosed_viewshed i).isOpen_compl
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen (T.x ⟨j, by omega⟩) (by
      rw [Set.mem_compl_iff, T.mem_viewshed_iff]; exact hv_j)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro t ht
      have hnt : ¬ T.Visible (T.x i) t := by
        have hm := hball (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]; linarith [ht.1]))
        rwa [Set.mem_compl_iff, T.mem_viewshed_iff] at hm
      exact ⟨fun h ↦ absurd h hnt, fun h ↦ absurd h hv_j⟩
    · intro t ht
      have hnt : ¬ T.Visible (T.x i) t := by
        have hm := hball (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]))
        rwa [Set.mem_compl_iff, T.mem_viewshed_iff] at hm
      exact ⟨fun h ↦ absurd h hnt, fun h ↦ absurd h hv_j⟩

/-- Local behavior of `t ↦ T.Visible (T.x i) t` at any `q ∈ (T.x i, T.xMax)`. -/
private theorem visible_right_local_dichotomy (T : Terrain n) (hntc : T.NoThreeCollinear)
    (i : Fin n) {q : ℝ} (hxi_q : T.x i < q) (hq_max : q < T.xMax) :
    (∃ b : Fin n, 0 < b.1 ∧ i.1 < b.1 ∧ T.x ⟨b.1 - 1, by omega⟩ < q ∧ q < T.x b ∧
      (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) ∧
      (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t)) ∨
    (∃ (j : ℕ) (hj : j + 1 < n), q = T.x ⟨j, by omega⟩ ∧ T.IsRightDisappear i j hj) ∨
    (∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) t ↔ T.Visible (T.x i) q) ∧
      (∀ t ∈ Set.Ioo q (q + δ), T.Visible (T.x i) t ↔ T.Visible (T.x i) q)) := by
  have hq_dom : q ∈ T.domain := T.mem_domain_iff.mpr
    ⟨le_trans (T.xMin_le_x i) (le_of_lt hxi_q), le_of_lt hq_max⟩
  obtain ⟨k, hk1, hk2⟩ := T.exists_edge_of_mem_domain hq_dom
  have hk_lt : k.1 + 1 < n := by have := T.hn; omega
  rcases eq_or_lt_of_le hk1 with hq_eq | hlt1
  · have hik : i.1 < k.1 := T.x_lt_x_iff.mp (hq_eq.symm ▸ hxi_q)
    rcases T.visible_right_local_at_vertex hntc i hk_lt hik with hd | hconst
    · exact Or.inr (Or.inl ⟨k.1, hk_lt, hq_eq.symm, hd⟩)
    · exact Or.inr (Or.inr (hq_eq ▸ hconst))
  · rcases eq_or_lt_of_le hk2 with hq_eq | hlt2
    · have hk2_lt : k.1 + 2 < n := by
        by_contra hge
        have hlast : (⟨k.1 + 1, hk_lt⟩ : Fin n) = T.lastIdx := by ext; simp [lastIdx_val]; omega
        rw [hq_eq, hlast, ← T.xMax_eq] at hq_max; exact lt_irrefl _ hq_max
      have hik : i.1 < k.1 + 1 := T.x_lt_x_iff.mp (hq_eq ▸ hxi_q)
      rcases T.visible_right_local_at_vertex hntc i hk2_lt hik with hd | hconst
      · exact Or.inr (Or.inl ⟨k.1 + 1, hk2_lt, hq_eq, hd⟩)
      · exact Or.inr (Or.inr (hq_eq.symm ▸ hconst))
    · have hik : i.1 ≤ k.1 := by
        by_contra hgt
        have : T.x ⟨k.1 + 1, hk_lt⟩ ≤ T.x i :=
          T.x_strictMono.monotone (show (⟨k.1 + 1, hk_lt⟩ : Fin n) ≤ i by
            change k.1 + 1 ≤ i.1; omega)
        linarith
      rcases eq_or_lt_of_le hik with hi_eq | hik_lt
      · right; right
        have hi' : i = ⟨k.1, by omega⟩ := Fin.ext hi_eq
        have hxi_eq : T.x i = T.x ⟨k.1, by omega⟩ := congrArg T.x hi'
        refine ⟨min (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q),
          lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), ?_, ?_⟩
        · intro t ht; rw [hxi_eq]
          have hml := min_le_left (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
          exact ⟨fun _ ↦ T.visible_self_edge_right hk_lt (le_of_lt hlt1) (le_of_lt hlt2),
            fun _ ↦ T.visible_self_edge_right hk_lt (by linarith [ht.1])
              (le_of_lt (lt_trans ht.2 hlt2))⟩
        · intro t ht; rw [hxi_eq]
          have hmr := min_le_right (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
          exact ⟨fun _ ↦ T.visible_self_edge_right hk_lt (le_of_lt hlt1) (le_of_lt hlt2),
            fun _ ↦ T.visible_self_edge_right hk_lt (le_of_lt (lt_trans hlt1 ht.1))
              (by linarith [ht.2])⟩
      · have hcase := T.visible_on_open_edge_right hk_lt hik_lt
        dsimp only at hcase
        set δ := min (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
        have hδ : 0 < δ := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
        rcases hcase with hemp | hfull | ⟨a, ⟨ha1, ha2⟩, hico⟩
        · right; right
          have hnot : ∀ t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩),
              ¬ T.Visible (T.x i) t := fun t ht hv ↦ by
            have : t ∈ (∅ : Set ℝ) := hemp ▸ ⟨ht, hv⟩; exact this
          refine ⟨δ, hδ, ?_, ?_⟩
          · intro t ht
            have hml := min_le_left (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
            have ht' : t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩) :=
              ⟨by dsimp only [δ] at ht; linarith [ht.1], lt_trans ht.2 hlt2⟩
            exact ⟨fun h ↦ absurd h (hnot t ht'), fun h ↦ absurd h (hnot q ⟨hlt1, hlt2⟩)⟩
          · intro t ht
            have hmr := min_le_right (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
            have ht' : t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩) :=
              ⟨lt_trans hlt1 ht.1, by dsimp only [δ] at ht; linarith [ht.2]⟩
            exact ⟨fun h ↦ absurd h (hnot t ht'), fun h ↦ absurd h (hnot q ⟨hlt1, hlt2⟩)⟩
        · right; right
          have hyes : ∀ t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩),
              T.Visible (T.x i) t := fun t ht ↦ by
            have hmem : t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩) := ht
            rw [← hfull] at hmem; exact hmem.2
          refine ⟨δ, hδ, ?_, ?_⟩
          · intro t ht
            have hml := min_le_left (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
            have ht' : t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩) :=
              ⟨by dsimp only [δ] at ht; linarith [ht.1], lt_trans ht.2 hlt2⟩
            exact ⟨fun _ ↦ hyes q ⟨hlt1, hlt2⟩, fun _ ↦ hyes t ht'⟩
          · intro t ht
            have hmr := min_le_right (q - T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
            have ht' : t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk_lt⟩) :=
              ⟨lt_trans hlt1 ht.1, by dsimp only [δ] at ht; linarith [ht.2]⟩
            exact ⟨fun _ ↦ hyes q ⟨hlt1, hlt2⟩, fun _ ↦ hyes t ht'⟩
        · rcases lt_trichotomy q a with hqa | rfl | haq
          · right; right
            set δ' := min (q - T.x ⟨k.1, by omega⟩) (a - q)
            have hnot : ∀ t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) a, ¬ T.Visible (T.x i) t :=
              fun t ht hv ↦ by
                have hmem : t ∈ Set.Ico a (T.x ⟨k.1 + 1, hk_lt⟩) := by
                  rw [← hico]; exact ⟨⟨ht.1, lt_trans ht.2 ha2⟩, hv⟩
                linarith [hmem.1, ht.2]
            refine ⟨δ', lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hqa), ?_, ?_⟩
            · intro t ht
              have hml := min_le_left (q - T.x ⟨k.1, by omega⟩) (a - q)
              exact ⟨fun h ↦ absurd h (hnot t ⟨by dsimp only [δ'] at ht; linarith [ht.1],
                lt_trans ht.2 hqa⟩), fun h ↦ absurd h (hnot q ⟨hlt1, hqa⟩)⟩
            · intro t ht
              have hmr := min_le_right (q - T.x ⟨k.1, by omega⟩) (a - q)
              exact ⟨fun h ↦ absurd h (hnot t ⟨lt_trans hlt1 ht.1,
                by dsimp only [δ'] at ht; linarith [ht.2]⟩),
                fun h ↦ absurd h (hnot q ⟨hlt1, hqa⟩)⟩
          · left
            refine ⟨⟨k.1 + 1, hk_lt⟩, by simp, by simp; omega, hlt1, hlt2, ?_, ?_⟩
            · intro t ht hv
              have hmem : t ∈ Set.Ico q (T.x ⟨k.1 + 1, hk_lt⟩) := by
                rw [← hico]; exact ⟨⟨ht.1, lt_trans ht.2 hlt2⟩, hv⟩
              linarith [hmem.1, ht.2]
            · intro t ht
              rcases eq_or_lt_of_le ht.2 with rfl | hlt
              · have hcl : T.x ⟨k.1 + 1, hk_lt⟩ ∈ closure (T.viewshed i) := by
                  rw [Metric.mem_closure_iff]
                  intro ε hε
                  set s := T.x ⟨k.1 + 1, hk_lt⟩ - min (ε / 2) ((T.x ⟨k.1 + 1, hk_lt⟩ - q) / 2)
                  have hs_mem : s ∈ Set.Ico q (T.x ⟨k.1 + 1, hk_lt⟩) := by
                    have hpos : 0 < min (ε / 2) ((T.x ⟨k.1 + 1, hk_lt⟩ - q) / 2) :=
                      lt_min (by positivity) (by linarith)
                    have hmr := min_le_right (ε / 2) ((T.x ⟨k.1 + 1, hk_lt⟩ - q) / 2)
                    exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
                  rw [← hico] at hs_mem
                  refine ⟨s, T.mem_viewshed_iff.mpr hs_mem.2, ?_⟩
                  rw [Real.dist_eq, abs_of_pos (by linarith [hs_mem.1.2])]
                  dsimp only [s]; linarith [min_le_left (ε / 2) ((T.x ⟨k.1 + 1, hk_lt⟩ - q) / 2)]
                rw [(T.isClosed_viewshed i).closure_eq] at hcl
                exact T.mem_viewshed_iff.mp hcl
              · have hmem : t ∈ Set.Ico q (T.x ⟨k.1 + 1, hk_lt⟩) := ⟨ht.1, hlt⟩
                rw [← hico] at hmem; exact hmem.2
          · right; right
            set δ' := min (q - a) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
            have hyes : ∀ t ∈ Set.Ico a (T.x ⟨k.1 + 1, hk_lt⟩), T.Visible (T.x i) t :=
              fun t ht ↦ by have hmem := ht; rw [← hico] at hmem; exact hmem.2
            refine ⟨δ', lt_min (sub_pos.mpr haq) (sub_pos.mpr hlt2), ?_, ?_⟩
            · intro t ht
              have hml := min_le_left (q - a) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
              exact ⟨fun _ ↦ hyes q ⟨le_of_lt haq, hlt2⟩, fun _ ↦ hyes t
                ⟨by dsimp only [δ'] at ht; linarith [ht.1], lt_trans ht.2 hlt2⟩⟩
            · intro t ht
              have hmr := min_le_right (q - a) (T.x ⟨k.1 + 1, hk_lt⟩ - q)
              exact ⟨fun _ ↦ hyes q ⟨le_of_lt haq, hlt2⟩, fun _ ↦ hyes t
                ⟨le_of_lt (lt_trans haq ht.1), by dsimp only [δ'] at ht; linarith [ht.2]⟩⟩

/-- Rightward visibility behavior immediately around an `IsRightDisappear` vertex. -/
private theorem visible_left_nhd_of_isRightDisappear (T : Terrain n) (hntc : T.NoThreeCollinear)
    {i : Fin n} {j : ℕ} {hj : j + 1 < n} (hd : T.IsRightDisappear i j hj) :
    ∃ δ > 0, (∀ t ∈ Set.Ioo (T.x ⟨j, by omega⟩ - δ) (T.x ⟨j, by omega⟩), T.Visible (T.x i) t) ∧
      (∀ t ∈ Set.Ioo (T.x ⟨j, by omega⟩) (T.x ⟨j, by omega⟩ + δ), ¬ T.Visible (T.x i) t) := by
  obtain ⟨hij, hv_j, hsl⟩ := hd
  have hj0 : 0 < j := by omega
  have hL : ∃ δ₁ > 0, ∀ t ∈ Set.Ioo (T.x ⟨j, by omega⟩ - δ₁) (T.x ⟨j, by omega⟩),
      T.Visible (T.x i) t := by
    by_cases hv_prev : T.Visible (T.x i) (T.x ⟨j - 1, by omega⟩)
    · by_cases hij1 : i.1 < j - 1
      · have hsl_prev : (T.y ⟨j - 1, by omega⟩ - T.y i) / (T.x ⟨j - 1, by omega⟩ - T.x i) ≤
            T.edgeSlope (j - 1) (by omega) := by
          by_contra hgt
          exact T.not_visible_edge_of_edgeSlope_lt (k := j - 1) (by omega) hij1 (lt_of_not_ge hgt)
            (T.x_strictMono (show (⟨j - 1, by omega⟩ : Fin n) < ⟨j, by omega⟩ by
              change j - 1 < j; omega))
            (by have : (⟨(j - 1) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by ext; simp; omega
                rw [this]) hv_j
        refine ⟨T.x ⟨j, by omega⟩ - T.x ⟨j - 1, by omega⟩,
          sub_pos.mpr (T.x_strictMono (show (⟨j - 1, by omega⟩ : Fin n) < ⟨j, by omega⟩ by
            change j - 1 < j; omega)), fun t ht ↦
          T.visible_edge_of_slope_le (k := j - 1) (by omega) hij1 hv_prev hsl_prev
            (by linarith [ht.1])
            (by have : (⟨(j - 1) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by ext; simp; omega
                rw [this]; exact le_of_lt ht.2)⟩
      · have hi_eq : i = ⟨j - 1, by omega⟩ := by ext; change i.1 = j - 1; omega
        have hxi_eq : T.x i = T.x ⟨j - 1, by omega⟩ := congrArg T.x hi_eq
        refine ⟨T.x ⟨j, by omega⟩ - T.x i, sub_pos.mpr (T.x_strictMono hij), fun t ht ↦ ?_⟩
        rw [hxi_eq]
        exact T.visible_self_edge_right (k := j - 1) (by omega) (by linarith [ht.1, hxi_eq])
          (by have : (⟨(j - 1) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by ext; simp; omega
              rw [this]; exact le_of_lt ht.2)
    · obtain ⟨a, hp⟩ := T.exists_pendingReappear_of_visible_edge_right hntc (P := {i})
        hj0 (by omega) (Finset.mem_singleton_self i) hij hv_j hv_prev
      exact ⟨T.x ⟨j, by omega⟩ - a, sub_pos.mpr hp.2.2.2.2.1,
        fun t ht ↦ hp.2.2.2.2.2.2 t ⟨by linarith [ht.1], le_of_lt ht.2⟩⟩
  obtain ⟨δ₁, hδ₁, hLeft⟩ := hL
  have hδ₂ : 0 < T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩ :=
    sub_pos.mpr (T.x_strictMono (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ by
      change j < j + 1; omega))
  refine ⟨min δ₁ (T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩), lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro t ht
    exact hLeft t ⟨by linarith [ht.1, min_le_left δ₁ (T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩)], ht.2⟩
  · intro t ht
    exact T.not_visible_edge_of_edgeSlope_lt hj hij hsl ht.1
      (by linarith [ht.2, min_le_right δ₁ (T.x ⟨j + 1, hj⟩ - T.x ⟨j, by omega⟩)])

/-- Under `NoThreeCollinear`, a viewpoint sees `T.xMin` iff it sees a right neighborhood of
`T.xMin`. -/
theorem visible_xMin_iff_right_nhd (T : Terrain n) (hntc : T.NoThreeCollinear) (i : Fin n) :
    T.Visible (T.x i) T.xMin ↔
      ∃ δ > 0, ∀ t ∈ Set.Ioo T.xMin (T.xMin + δ), T.Visible (T.x i) t := by
  constructor
  · intro hv0
    have h0_eq : T.xMin = T.x ⟨0, by have := T.hn; omega⟩ := by
      rw [T.xMin_eq]; congr 1; ext; simp [firstIdx_val]
    have h1_lt : 1 < n := T.hn
    have h01 : T.x ⟨0, by omega⟩ < T.x ⟨1, h1_lt⟩ :=
      T.x_strictMono (show (⟨0, by omega⟩ : Fin n) < ⟨1, h1_lt⟩ by change 0 < 1; omega)
    by_cases hi1 : i.1 ≤ 1
    · refine ⟨T.x ⟨1, h1_lt⟩ - T.xMin, by rw [h0_eq]; exact sub_pos.mpr h01, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
      · have hxi_eq : T.x i = T.x ⟨0, by omega⟩ := congrArg T.x (by ext; change i.1 = 0; omega)
        rw [hxi_eq]; exact T.visible_self_edge_right (k := 0) h1_lt
          (by rw [← h0_eq]; exact le_of_lt ht.1) (by linarith [ht.2])
      · have hxi_eq : T.x i = T.x ⟨1, h1_lt⟩ := congrArg T.x (by ext; change i.1 = 1; omega)
        rw [hxi_eq, T.visible_comm]
        have hdom : t ∈ T.domain := T.mem_domain_iff.mpr
          ⟨le_of_lt ht.1, le_trans (by linarith [ht.2]) (T.x_le_xMax ⟨1, h1_lt⟩)⟩
        rw [T.visible_iff_vertices_between (by linarith [ht.2])]
        refine ⟨hdom, T.x_mem_domain _, fun w hw1 hw2 ↦ ?_⟩
        have hw1' : 0 < w.1 := T.x_lt_x_iff.mp (h0_eq ▸ lt_trans ht.1 hw1)
        have hw2' : w.1 < 1 := T.x_lt_x_iff.mp hw2
        omega
    · have hi_gt : 1 < i.1 := by omega
      have hrv : T.reflect.Visible (T.reflect.x i.rev) (T.reflect.x ⟨n - 1, by omega⟩) := by
        rw [T.reflect_x, T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg]
        have hlast : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        rw [hlast, ← h0_eq]; exact hv0
      have hi_rev : i.rev.1 < n - 1 := by simp [Fin.val_rev]; omega
      have hntc_r := T.reflect_noThreeCollinear hntc
      by_cases hv_prev : T.reflect.Visible (T.reflect.x i.rev) (T.reflect.x ⟨n - 2, by omega⟩)
      · have hik1 : i.rev.1 < n - 2 := by simp [Fin.val_rev]; omega
        have hsl : (T.reflect.y ⟨n - 2, by omega⟩ - T.reflect.y i.rev) /
            (T.reflect.x ⟨n - 2, by omega⟩ - T.reflect.x i.rev) ≤
            T.reflect.edgeSlope (n - 2) (by omega) := by
          by_contra hgt
          exact T.reflect.not_visible_edge_of_edgeSlope_lt (k := n - 2) (by omega) hik1
            (lt_of_not_ge hgt)
            (T.reflect.x_strictMono (show (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
              change n - 2 < n - 1; omega))
            (by have : (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
                  ext; simp; omega
                rw [this]) hrv
        refine ⟨T.x ⟨1, h1_lt⟩ - T.xMin, by rw [h0_eq]; exact sub_pos.mpr h01, fun t ht ↦ ?_⟩
        have h1 : T.reflect.Visible (T.reflect.x i.rev) (-t) := by
          have ha : (⟨n - 2, by omega⟩ : Fin n).rev = ⟨1, h1_lt⟩ := by
            ext; simp [Fin.val_rev]; omega
          have hb : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by
            ext; simp [Fin.val_rev]; omega
          refine T.reflect.visible_edge_of_slope_le (k := n - 2) (by omega) hik1 hv_prev hsl ?_ ?_
          · rw [T.reflect_x, ha]; linarith [ht.2]
          · have : (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp; omega
            rw [this, T.reflect_x, hb, ← h0_eq]; linarith [ht.1]
        rw [T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg] at h1
        exact h1
      · obtain ⟨a, hp⟩ := T.reflect.exists_pendingReappear_of_visible_edge_right hntc_r
          (P := {i.rev}) (k := n - 1) (by omega) (by omega) (Finset.mem_singleton_self i.rev)
          hi_rev hrv hv_prev
        have hlast_eq : T.reflect.x ⟨n - 1, by omega⟩ = -T.xMin := by
          rw [T.reflect_x, show (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ by
            ext; simp [Fin.val_rev]; omega, ← h0_eq]
        refine ⟨-T.xMin - a, by rw [← hlast_eq]; exact sub_pos.mpr hp.2.2.2.2.1, fun t ht ↦ ?_⟩
        have h1 : T.reflect.Visible (T.reflect.x i.rev) (-t) :=
          hp.2.2.2.2.2.2 (-t) ⟨by linarith [ht.2], by rw [hlast_eq]; linarith [ht.1]⟩
        rw [T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg] at h1
        exact h1
  · rintro ⟨δ, hδ, hall⟩
    have hcl : T.xMin ∈ closure (T.viewshed i) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set t := T.xMin + min (ε / 2) (δ / 2)
      have hpos : 0 < min (ε / 2) (δ / 2) := lt_min (by positivity) (by positivity)
      refine ⟨t, T.mem_viewshed_iff.mpr (hall t ⟨by dsimp only [t]; linarith,
        by dsimp only [t]; linarith [min_le_right (ε / 2) (δ / 2)]⟩), ?_⟩
      rw [Real.dist_eq, abs_of_neg (by dsimp only [t]; linarith)]
      dsimp only [t]; linarith [min_le_left (ε / 2) (δ / 2)]
    rw [(T.isClosed_viewshed i).closure_eq] at hcl
    exact T.mem_viewshed_iff.mp hcl

/-- Helper: local transition equivalence on the right (`T.x i < q`) for `evsF ++ evsL`. -/
private theorem colVis_local_gt (T : Terrain n) (hntc : T.NoThreeCollinear)
    (P : Finset (Fin n)) (evsF evsL : List (VisTransition n))
    (hF_appS : ∀ e ∈ evsF, e.isAppear = true →
      e.vp ∈ P ∧ ∃ b : Fin n, b.1 < n ∧ 0 < b.1 ∧
        T.x ⟨b.1 - 1, by omega⟩ < e.q ∧ e.q < T.x b ∧
        (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) e.q, ¬ T.Visible (T.x e.vp) t) ∧
        (∀ t ∈ Set.Icc e.q (T.x b), T.Visible (T.x e.vp) t))
    (hF_appC : ∀ (b : Fin n), b.1 < n → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
      i ∈ P → i.1 < b.1 → T.x ⟨b.1 - 1, by omega⟩ < q → q < T.x b →
      (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) →
      (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) →
      ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ evsF)
    (hF_disS : ∀ e ∈ evsF, e.isAppear = false →
      e.vp ∈ P ∧ ∃ (j : ℕ) (hj : j + 1 < n), j < n ∧ e.q = T.x ⟨j, by omega⟩ ∧
        T.IsRightDisappear e.vp j hj)
    (hF_disC : ∀ (j : ℕ) (hj : j + 1 < n), j < n → ∀ i ∈ P, T.IsRightDisappear i j hj →
      ({ q := T.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ evsF)
    (hL_lt : ∀ e ∈ evsL, e.q < T.x e.vp)
    {i : Fin n} (hiP : i ∈ P) {q : ℝ} (hxi_q : T.x i < q) (hq_max : q < T.xMax) :
    ((∃ e ∈ evsF ++ evsL, e.vp = i ∧ e.q = q ∧ e.isAppear = true) ↔
      ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, ¬ T.Visible (T.x i) t) ∧
        (∀ t ∈ Set.Ioo q (q + δ), T.Visible (T.x i) t)) ∧
    ((∃ e ∈ evsF ++ evsL, e.vp = i ∧ e.q = q ∧ e.isAppear = false) ↔
      ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) t) ∧
        (∀ t ∈ Set.Ioo q (q + δ), ¬ T.Visible (T.x i) t)) := by
  have hnotL : ∀ e ∈ evsL, e.vp = i → e.q ≠ q := fun e he hvp hq' ↦ by
    have := hL_lt e he; rw [hvp, hq'] at this; linarith
  have hdich := T.visible_right_local_dichotomy hntc i hxi_q hq_max
  constructor
  · constructor
    · rintro ⟨e, he, rfl, rfl, ha⟩
      rcases List.mem_append.mp he with hF | hL
      · obtain ⟨_, b, _, hb0, hq1, hq2, hinv, hvis⟩ := hF_appS e hF ha
        refine ⟨min (e.q - T.x ⟨b.1 - 1, by omega⟩) (T.x b - e.q),
          lt_min (sub_pos.mpr hq1) (sub_pos.mpr hq2), ?_, ?_⟩
        · intro t ht
          have hml := min_le_left (e.q - T.x ⟨b.1 - 1, by omega⟩) (T.x b - e.q)
          exact hinv t ⟨by linarith [ht.1], ht.2⟩
        · intro t ht
          have hmr := min_le_right (e.q - T.x ⟨b.1 - 1, by omega⟩) (T.x b - e.q)
          exact hvis t ⟨le_of_lt ht.1, by linarith [ht.2]⟩
      · exact absurd rfl (hnotL e hL rfl)
    · rintro ⟨δ, hδ, hL_inv, hR_vis⟩
      rcases hdich with ⟨b, hb0, hib, hq1, hq2, hinv, hvis⟩ | ⟨j, hj, hq', hd⟩ |
          ⟨δ', hδ', hL', hR'⟩
      · exact ⟨{ q := q, vp := i, isAppear := true }, List.mem_append_left _
          (hF_appC b b.2 hb0 i q hiP hib hq1 hq2 hinv hvis), rfl, rfl, rfl⟩
      · exfalso
        obtain ⟨δ', hδ', _, h2⟩ := T.visible_left_nhd_of_isRightDisappear hntc hd
        have hm_pos : 0 < min δ δ' := lt_min hδ hδ'
        set t := q + min δ δ' / 2
        exact h2 t (by rw [← hq']; exact ⟨by dsimp only [t]; linarith,
          by dsimp only [t]; linarith [min_le_right δ δ']⟩)
          (hR_vis t ⟨by dsimp only [t]; linarith,
            by dsimp only [t]; linarith [min_le_left δ δ']⟩)
      · exfalso
        have hm_pos : 0 < min δ δ' := lt_min hδ hδ'
        set tL := q - min δ δ' / 2
        set tR := q + min δ δ' / 2
        have h1 := hL_inv tL ⟨by dsimp only [tL]; linarith [min_le_left δ δ'],
          by dsimp only [tL]; linarith⟩
        have h2 := hR_vis tR ⟨by dsimp only [tR]; linarith,
          by dsimp only [tR]; linarith [min_le_left δ δ']⟩
        have h3 := (hL' tL ⟨by dsimp only [tL]; linarith [min_le_right δ δ'],
          by dsimp only [tL]; linarith⟩).trans
          (hR' tR ⟨by dsimp only [tR]; linarith,
            by dsimp only [tR]; linarith [min_le_right δ δ']⟩).symm
        exact h1 (h3.mpr h2)
  · constructor
    · rintro ⟨e, he, rfl, rfl, ha⟩
      rcases List.mem_append.mp he with hF | hL
      · obtain ⟨_, j, hj, _, hq', hd⟩ := hF_disS e hF ha
        rw [hq']; exact T.visible_left_nhd_of_isRightDisappear hntc hd
      · exact absurd rfl (hnotL e hL rfl)
    · rintro ⟨δ, hδ, hL_vis, hR_inv⟩
      rcases hdich with ⟨b, hb0, hib, hq1, hq2, hinv, hvis⟩ | ⟨j, hj, hq', hd⟩ |
          ⟨δ', hδ', hL', hR'⟩
      · exfalso
        set δ' := min δ (T.x b - q)
        have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hq2)
        set t := q + δ' / 2
        exact hR_inv t ⟨by dsimp only [t]; linarith,
          by dsimp only [t, δ']; linarith [min_le_left δ (T.x b - q)]⟩
          (hvis t ⟨by dsimp only [t]; linarith,
            by dsimp only [t, δ']; linarith [min_le_right δ (T.x b - q)]⟩)
      · subst hq'
        exact ⟨{ q := T.x ⟨j, by omega⟩, vp := i, isAppear := false },
          List.mem_append_left _ (hF_disC j hj (by omega) i hiP hd), rfl, rfl, rfl⟩
      · exfalso
        have hm_pos : 0 < min δ δ' := lt_min hδ hδ'
        set tL := q - min δ δ' / 2
        set tR := q + min δ δ' / 2
        have h1 := hL_vis tL ⟨by dsimp only [tL]; linarith [min_le_left δ δ'],
          by dsimp only [tL]; linarith⟩
        have h2 := hR_inv tR ⟨by dsimp only [tR]; linarith,
          by dsimp only [tR]; linarith [min_le_left δ δ']⟩
        have h3 := (hL' tL ⟨by dsimp only [tL]; linarith [min_le_right δ δ'],
          by dsimp only [tL]; linarith⟩).trans
          (hR' tR ⟨by dsimp only [tR]; linarith,
            by dsimp only [tR]; linarith [min_le_right δ δ']⟩).symm
        exact h2 (h3.mp h1)

/-- Helper: local transition equivalence on the left (`q < T.x i`) for `evsF ++ evsL`. -/
private theorem colVis_local_lt (T : Terrain n) (hntc : T.NoThreeCollinear)
    (P : Finset (Fin n)) (evsF evsR : List (VisTransition n))
    (hF_gt : ∀ e ∈ evsF, T.x e.vp < e.q)
    (hR_appS : ∀ e ∈ evsR, e.isAppear = true →
      e.vp ∈ P.image Fin.rev ∧ ∃ b : Fin n, b.1 < n ∧ 0 < b.1 ∧
        T.reflect.x ⟨b.1 - 1, by omega⟩ < e.q ∧ e.q < T.reflect.x b ∧
        (∀ t ∈ Set.Ioo (T.reflect.x ⟨b.1 - 1, by omega⟩) e.q,
          ¬ T.reflect.Visible (T.reflect.x e.vp) t) ∧
        (∀ t ∈ Set.Icc e.q (T.reflect.x b), T.reflect.Visible (T.reflect.x e.vp) t))
    (hR_appC : ∀ (b : Fin n), b.1 < n → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
      i ∈ P.image Fin.rev → i.1 < b.1 → T.reflect.x ⟨b.1 - 1, by omega⟩ < q → q < T.reflect.x b →
      (∀ t ∈ Set.Ioo (T.reflect.x ⟨b.1 - 1, by omega⟩) q, ¬ T.reflect.Visible (T.reflect.x i) t) →
      (∀ t ∈ Set.Icc q (T.reflect.x b), T.reflect.Visible (T.reflect.x i) t) →
      ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ evsR)
    (hR_disS : ∀ e ∈ evsR, e.isAppear = false →
      e.vp ∈ P.image Fin.rev ∧ ∃ (j : ℕ) (hj : j + 1 < n), j < n ∧
        e.q = T.reflect.x ⟨j, by omega⟩ ∧ T.reflect.IsRightDisappear e.vp j hj)
    (hR_disC : ∀ (j : ℕ) (hj : j + 1 < n), j < n → ∀ i ∈ P.image Fin.rev,
      T.reflect.IsRightDisappear i j hj →
      ({ q := T.reflect.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ evsR)
    {i : Fin n} (hiP : i ∈ P) {q : ℝ} (hq_min : T.xMin < q) (hq_xi : q < T.x i) :
    let evsL : List (VisTransition n) :=
      evsR.map fun e ↦ { q := -e.q, vp := e.vp.rev, isAppear := !e.isAppear }
    ((∃ e ∈ evsF ++ evsL, e.vp = i ∧ e.q = q ∧ e.isAppear = true) ↔
      ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, ¬ T.Visible (T.x i) t) ∧
        (∀ t ∈ Set.Ioo q (q + δ), T.Visible (T.x i) t)) ∧
    ((∃ e ∈ evsF ++ evsL, e.vp = i ∧ e.q = q ∧ e.isAppear = false) ↔
      ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) t) ∧
        (∀ t ∈ Set.Ioo q (q + δ), ¬ T.Visible (T.x i) t)) := by
  intro evsL
  have hntc_r : T.reflect.NoThreeCollinear := T.reflect_noThreeCollinear hntc
  have hnotF : ∀ e ∈ evsF, e.vp = i → e.q ≠ q := fun e he hvp hq' ↦ by
    have := hF_gt e he; rw [hvp, hq'] at this; linarith
  have hiR_P : i.rev ∈ P.image Fin.rev := Finset.mem_image.mpr ⟨i, hiP, rfl⟩
  have hxiR : T.reflect.x i.rev < -q := by rw [T.reflect_x, Fin.rev_rev]; linarith
  have hqR_max : -q < T.reflect.xMax := by rw [T.reflect_xMax]; linarith
  have hdich := T.reflect.visible_right_local_dichotomy hntc_r i.rev hxiR hqR_max
  have hvis_ref : ∀ t : ℝ, T.Visible (T.x i) t ↔ T.reflect.Visible (T.reflect.x i.rev) (-t) :=
    fun t ↦ by rw [T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg]
  constructor
  · constructor
    · rintro ⟨e, he, rfl, rfl, ha⟩
      rcases List.mem_append.mp he with hF | hL
      · exact absurd rfl (hnotF e hF rfl)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hL
        have ha' : e'.isAppear = false := by simpa using ha
        obtain ⟨_, j, hj, _, hq', hd⟩ := hR_disS e' he' ha'
        obtain ⟨δ, hδ, h1, h2⟩ := T.reflect.visible_left_nhd_of_isRightDisappear hntc_r hd
        refine ⟨δ, hδ, ?_, ?_⟩
        · intro t ht
          rw [hvis_ref, show e'.vp.rev.rev = e'.vp from Fin.rev_rev _]
          exact h2 (-t) ⟨by rw [← hq']; linarith [ht.2], by rw [← hq']; linarith [ht.1]⟩
        · intro t ht
          rw [hvis_ref, show e'.vp.rev.rev = e'.vp from Fin.rev_rev _]
          exact h1 (-t) ⟨by rw [← hq']; linarith [ht.2], by rw [← hq']; linarith [ht.1]⟩
    · rintro ⟨δ, hδ, hL_inv, hR_vis⟩
      rcases hdich with ⟨b, hb0, hib, hq1, hq2, hinv, hvis⟩ | ⟨j, hj, hq', hd⟩ |
          ⟨δ', hδ', hL', hR'⟩
      · exfalso
        set δ' := min δ (T.reflect.x b - (-q))
        have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hq2)
        set t := q - δ' / 2
        exact hL_inv t ⟨by dsimp only [t, δ']; linarith [min_le_left δ (T.reflect.x b - -q)],
          by dsimp only [t]; linarith⟩
          ((hvis_ref t).mpr (hvis (-t) ⟨by dsimp only [t]; linarith,
            by dsimp only [t, δ']; linarith [min_le_right δ (T.reflect.x b - -q)]⟩))
      · refine ⟨{ q := q, vp := i, isAppear := true }, List.mem_append_right _ ?_, rfl, rfl, rfl⟩
        rw [List.mem_map]
        exact ⟨{ q := T.reflect.x ⟨j, by omega⟩, vp := i.rev, isAppear := false },
          hR_disC j hj (by omega) i.rev hiR_P hd, by simp [← hq']⟩
      · exfalso
        have hm_pos : 0 < min δ δ' := lt_min hδ hδ'
        set tL := q - min δ δ' / 2
        set tR := q + min δ δ' / 2
        have h1 := hL_inv tL ⟨by dsimp only [tL]; linarith [min_le_left δ δ'],
          by dsimp only [tL]; linarith⟩
        have h2 := hR_vis tR ⟨by dsimp only [tR]; linarith,
          by dsimp only [tR]; linarith [min_le_left δ δ']⟩
        have h3 := (hR' (-tL) ⟨by dsimp only [tL]; linarith,
          by dsimp only [tL]; linarith [min_le_right δ δ']⟩).trans
          (hL' (-tR) ⟨by dsimp only [tR]; linarith [min_le_right δ δ'],
            by dsimp only [tR]; linarith⟩).symm
        exact h1 ((hvis_ref tL).mpr (h3.mpr ((hvis_ref tR).mp h2)))
  · constructor
    · rintro ⟨e, he, rfl, rfl, ha⟩
      rcases List.mem_append.mp he with hF | hL
      · exact absurd rfl (hnotF e hF rfl)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hL
        have ha' : e'.isAppear = true := by simpa using ha
        obtain ⟨_, b, _, hb0, hq1, hq2, hinv, hvis⟩ := hR_appS e' he' ha'
        refine ⟨min (e'.q - T.reflect.x ⟨b.1 - 1, by omega⟩) (T.reflect.x b - e'.q),
          lt_min (sub_pos.mpr hq1) (sub_pos.mpr hq2), ?_, ?_⟩
        · intro t ht
          have hmr := min_le_right (e'.q - T.reflect.x ⟨b.1 - 1, by omega⟩)
            (T.reflect.x b - e'.q)
          rw [hvis_ref, show e'.vp.rev.rev = e'.vp from Fin.rev_rev _]
          exact hvis (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · intro t ht
          have hml := min_le_left (e'.q - T.reflect.x ⟨b.1 - 1, by omega⟩)
            (T.reflect.x b - e'.q)
          rw [hvis_ref, show e'.vp.rev.rev = e'.vp from Fin.rev_rev _]
          exact hinv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rintro ⟨δ, hδ, hL_vis, hR_inv⟩
      rcases hdich with ⟨b, hb0, hib, hq1, hq2, hinv, hvis⟩ | ⟨j, hj, hq', hd⟩ |
          ⟨δ', hδ', hL', hR'⟩
      · refine ⟨{ q := q, vp := i, isAppear := false }, List.mem_append_right _ ?_, rfl, rfl, rfl⟩
        rw [List.mem_map]
        exact ⟨{ q := -q, vp := i.rev, isAppear := true },
          hR_appC b b.2 hb0 i.rev (-q) hiR_P hib hq1 hq2 hinv hvis, by simp⟩
      · exfalso
        obtain ⟨δ', hδ', _, h2⟩ := T.reflect.visible_left_nhd_of_isRightDisappear hntc_r hd
        have hm_pos : 0 < min δ δ' := lt_min hδ hδ'
        set t := q - min δ δ' / 2
        exact h2 (-t) (by rw [← hq']; exact ⟨by dsimp only [t]; linarith,
          by dsimp only [t]; linarith [min_le_right δ δ']⟩)
          ((hvis_ref t).mp (hL_vis t ⟨by dsimp only [t]; linarith [min_le_left δ δ'],
            by dsimp only [t]; linarith⟩))
      · exfalso
        have hm_pos : 0 < min δ δ' := lt_min hδ hδ'
        set tL := q - min δ δ' / 2
        set tR := q + min δ δ' / 2
        have h1 := hL_vis tL ⟨by dsimp only [tL]; linarith [min_le_left δ δ'],
          by dsimp only [tL]; linarith⟩
        have h2 := hR_inv tR ⟨by dsimp only [tR]; linarith,
          by dsimp only [tR]; linarith [min_le_left δ δ']⟩
        have h3 := (hR' (-tL) ⟨by dsimp only [tL]; linarith,
          by dsimp only [tL]; linarith [min_le_right δ δ']⟩).trans
          (hL' (-tR) ⟨by dsimp only [tR]; linarith [min_le_right δ δ'],
            by dsimp only [tR]; linarith⟩).symm
        exact h2 ((hvis_ref tR).mpr (h3.mp ((hvis_ref tL).mp h1)))

/-- Helper: constancy of `T.visibleFinset P` on any open interval free of `evsF ++ evsL`. -/
private theorem colVis_const_on_Ioo (T : Terrain n) (hntc : T.NoThreeCollinear)
    (P : Finset (Fin n)) (evsF evsR : List (VisTransition n))
    (hF_appC : ∀ (b : Fin n), b.1 < n → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
      i ∈ P → i.1 < b.1 → T.x ⟨b.1 - 1, by omega⟩ < q → q < T.x b →
      (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) q, ¬ T.Visible (T.x i) t) →
      (∀ t ∈ Set.Icc q (T.x b), T.Visible (T.x i) t) →
      ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ evsF)
    (hF_disC : ∀ (j : ℕ) (hj : j + 1 < n), j < n → ∀ i ∈ P, T.IsRightDisappear i j hj →
      ({ q := T.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ evsF)
    (hR_appC : ∀ (b : Fin n), b.1 < n → ∀ (hb0 : 0 < b.1) (i : Fin n) (q : ℝ),
      i ∈ P.image Fin.rev → i.1 < b.1 → T.reflect.x ⟨b.1 - 1, by omega⟩ < q → q < T.reflect.x b →
      (∀ t ∈ Set.Ioo (T.reflect.x ⟨b.1 - 1, by omega⟩) q, ¬ T.reflect.Visible (T.reflect.x i) t) →
      (∀ t ∈ Set.Icc q (T.reflect.x b), T.reflect.Visible (T.reflect.x i) t) →
      ({ q := q, vp := i, isAppear := true } : VisTransition n) ∈ evsR)
    (hR_disC : ∀ (j : ℕ) (hj : j + 1 < n), j < n → ∀ i ∈ P.image Fin.rev,
      T.reflect.IsRightDisappear i j hj →
      ({ q := T.reflect.x ⟨j, by omega⟩, vp := i, isAppear := false } : VisTransition n) ∈ evsR) :
    let evsL : List (VisTransition n) :=
      evsR.map fun e ↦ { q := -e.q, vp := e.vp.rev, isAppear := !e.isAppear }
    ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ e ∈ evsF ++ evsL, e.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, T.visibleFinset P s = T.visibleFinset P t := by
  intro evsL a b ha hab hb hno s hs t ht
  have hntc_r : T.reflect.NoThreeCollinear := T.reflect_noThreeCollinear hntc
  ext i
  simp only [T.mem_visibleFinset]
  by_cases hiP : i ∈ P
  · simp only [hiP, true_and]
    have hloc_i : ∀ q ∈ Set.Ioo a b, ∃ δ > 0,
        (∀ u ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) u ↔ T.Visible (T.x i) q) ∧
        (∀ u ∈ Set.Ioo q (q + δ), T.Visible (T.x i) u ↔ T.Visible (T.x i) q) := by
      intro q hq
      have hq_open : q ∈ T.openDomain := T.mem_openDomain_iff.mpr
        ⟨lt_of_le_of_lt ha hq.1, lt_of_lt_of_le hq.2 hb⟩
      rcases lt_trichotomy (T.x i) q with hlt | heq | hgt
      · rcases T.visible_right_local_dichotomy hntc i hlt
          (T.mem_openDomain_iff.mp hq_open).2 with
          ⟨b', hb0, hib', hq1, hq2, hinv, hvis⟩ | ⟨j, hj, hq', hd⟩ | hconst
        · exact absurd hq (hno _ (List.mem_append_left _
            (hF_appC b' b'.2 hb0 i q hiP hib' hq1 hq2 hinv hvis)))
        · exact absurd (hq' ▸ hq)
            (hno _ (List.mem_append_left _ (hF_disC j hj (by omega) i hiP hd)))
        · exact hconst
      · have hi0 : 0 < i.1 := by
          by_contra h0
          have : i = T.firstIdx := by ext; simp [firstIdx_val]; omega
          rw [← heq, this, ← T.xMin_eq] at hq_open
          exact lt_irrefl _ (T.mem_openDomain_iff.mp hq_open).1
        have hi1 : i.1 + 1 < n := by
          by_contra h1
          have : i = T.lastIdx := by ext; simp [lastIdx_val]; omega
          rw [← heq, this, ← T.xMax_eq] at hq_open
          exact lt_irrefl _ (T.mem_openDomain_iff.mp hq_open).2
        have hdL : 0 < T.x i - T.x ⟨i.1 - 1, by omega⟩ :=
          sub_pos.mpr (T.x_strictMono (show (⟨i.1 - 1, by omega⟩ : Fin n) < i by
            change i.1 - 1 < i.1; omega))
        have hdR : 0 < T.x ⟨i.1 + 1, hi1⟩ - T.x i :=
          sub_pos.mpr (T.x_strictMono (show i < ⟨i.1 + 1, hi1⟩ by change i.1 < i.1 + 1; omega))
        refine ⟨min (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi1⟩ - T.x i),
          lt_min hdL hdR, ?_, ?_⟩
        · intro u hu; rw [← heq] at hu ⊢
          refine ⟨fun _ ↦ T.visible_self (T.x_mem_domain _), fun _ ↦ ?_⟩
          rw [T.visible_comm]
          have hml := min_le_left (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi1⟩ - T.x i)
          have hlo : T.x ⟨i.1 - 1, by omega⟩ < u := by linarith [hu.1]
          have hdom : u ∈ T.domain := T.mem_domain_iff.mpr
            ⟨le_trans (T.xMin_le_x _) (le_of_lt hlo), le_trans (le_of_lt hu.2) (T.x_le_xMax _)⟩
          rw [T.visible_iff_vertices_between hu.2]
          refine ⟨hdom, T.x_mem_domain _, fun w hw1 hw2 ↦ ?_⟩
          have h1 : i.1 - 1 < w.1 := T.x_strictMono.lt_iff_lt.mp (lt_trans hlo hw1)
          have h2 : w.1 < i.1 := T.x_strictMono.lt_iff_lt.mp hw2
          omega
        · intro u hu; rw [← heq] at hu ⊢
          have hmr := min_le_right (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi1⟩ - T.x i)
          exact ⟨fun _ ↦ T.visible_self (T.x_mem_domain _), fun _ ↦
            T.visible_self_edge_right hi1 (le_of_lt hu.1) (by linarith [hu.2])⟩
      · have hxiR : T.reflect.x i.rev < -q := by rw [T.reflect_x, Fin.rev_rev]; linarith
        have hqR_max : -q < T.reflect.xMax := by
          rw [T.reflect_xMax]; linarith [(T.mem_openDomain_iff.mp hq_open).1]
        have hvis_ref : ∀ u : ℝ, T.Visible (T.x i) u ↔
            T.reflect.Visible (T.reflect.x i.rev) (-u) := fun u ↦ by
          rw [T.reflect_x, Fin.rev_rev, T.reflect_visible_iff, neg_neg, neg_neg]
        rcases T.reflect.visible_right_local_dichotomy hntc_r i.rev hxiR hqR_max with
          ⟨b', hb0, hib', hq1, hq2, hinv, hvis⟩ | ⟨j, hj, hq', hd⟩ | ⟨δ, hδ, h1, h2⟩
        · have he := hR_appC b' b'.2 hb0 i.rev (-q)
            (Finset.mem_image.mpr ⟨i, hiP, rfl⟩) hib' hq1 hq2 hinv hvis
          have heL : { q := q, vp := i, isAppear := false } ∈ evsL := by
            rw [List.mem_map]; exact ⟨_, he, by simp⟩
          exact absurd hq (hno _ (List.mem_append_right _ heL))
        · have he := hR_disC j hj (by omega) i.rev (Finset.mem_image.mpr ⟨i, hiP, rfl⟩) hd
          have heL : { q := q, vp := i, isAppear := true } ∈ evsL := by
            rw [List.mem_map]; exact ⟨_, he, by simp [← hq']⟩
          exact absurd hq (hno _ (List.mem_append_right _ heL))
        · refine ⟨δ, hδ, ?_, ?_⟩
          · intro u hu; rw [hvis_ref u, hvis_ref q]
            exact h2 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          · intro u hu; rw [hvis_ref u, hvis_ref q]
            exact h1 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact constant_on_Ioo_of_locally_constant
      (fun q hq ↦ let ⟨δ, hδ, h1, h2⟩ := hloc_i q hq
        ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ ↦ (h1 t₁ ht₁).trans (h2 t₂ ht₂).symm⟩)
      (fun q hq ↦ let ⟨δ, hδ, h1, _⟩ := hloc_i q hq; ⟨δ, hδ, Or.inl h1⟩) hs ht
  · simp [hiP]

/-- Helper: charging bound on right-appearance transitions emitted by `colVisHalfPrefix`. -/
private theorem colVis_appear_card_le (T : Terrain n) (hntc : T.NoThreeCollinear)
    (P : Finset (Fin n)) (evs : List (VisTransition n))
    (hnd : (evs.filter (·.isAppear)).Nodup)
    (happ : ∀ e ∈ evs, e.isAppear = true →
      e.vp ∈ P ∧ ∃ b : Fin n, b.1 < n ∧ 0 < b.1 ∧
        T.x ⟨b.1 - 1, by omega⟩ < e.q ∧ e.q < T.x b ∧
        (∀ t ∈ Set.Ioo (T.x ⟨b.1 - 1, by omega⟩) e.q, ¬ T.Visible (T.x e.vp) t) ∧
        (∀ t ∈ Set.Icc e.q (T.x b), T.Visible (T.x e.vp) t)) :
    (evs.filter (·.isAppear)).length ≤ T.colVisComplexity P + P.card ^ 2 := by
  classical
  set appL := evs.filter (·.isAppear)
  set S : Finset (ℝ × Fin n) := (appL.map fun e ↦ (e.q, e.vp)).toFinset
  have hmap_nd : (appL.map fun e ↦ (e.q, e.vp)).Nodup := by
    refine List.nodup_map_iff_inj_on hnd |>.mpr ?_
    intro e₁ h1 e₂ h2 heq
    rcases e₁ with ⟨q₁, v₁, a₁⟩; rcases e₂ with ⟨q₂, v₂, a₂⟩
    simp only [Prod.mk.injEq] at heq
    have ha1 := (List.mem_filter.mp h1).2
    have ha2 := (List.mem_filter.mp h2).2
    simp only at ha1 ha2; subst ha1 ha2; rcases heq with ⟨rfl, rfl⟩; rfl
  have hcardS : S.card = appL.length := by
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  have hS : ∀ p ∈ S, p.2 ∈ P ∧ T.IsRightReappear p.2 p.1 := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨heE, ha⟩ := List.mem_filter.mp he
    obtain ⟨hvp, b, _, hb0, hq1, hq2, hinv, hvis⟩ := happ e heE ha
    have hlt_b := T.idx_lt_of_right_reappear_on_edge hb0 hq1 hq2 hinv hvis
    exact T.pendingReappear_to_isRightReappear (k := b.1) (hk := hb0) (hk_le := le_of_lt b.2)
      ⟨hvp, hlt_b, le_rfl, hq1, hq2, hinv, hvis⟩
  have hbound := T.isRightReappear_finset_card_le hntc P S hS
  have hcompl := T.colVisEvents_ncard_le_complexity P
  omega

/-- Full correctness, open-interval constancy, and `O(n + (m^2 + k_c) log n)` time /
`O(n + m^2 + k_c)` space specification for `computeColVis`. -/
theorem computeColVis_spec (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let P := pList.toFinset
    let res := T.computeColVis rs pList
    let vInit := res.ret.1
    let evs := res.ret.2
    res.time ≤ 2414 * n + (38 * Nat.clog 2 n + 34) * (T.colVisComplexity P) +
      (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 ∧
    vInit.length ≤ P.card ∧
    evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 ∧
    vInit.Nodup ∧
    (∀ i : Fin n, i ∈ vInit ↔ i ∈ P ∧ T.Visible (T.x i) T.xMin) ∧
    (∀ e ∈ evs, e.vp ∈ P ∧ e.q ∈ T.openDomain) ∧
    (∀ i ∈ P, ∀ q ∈ T.openDomain,
      ((∃ e ∈ evs, e.vp = i ∧ e.q = q ∧ e.isAppear = true) ↔
        ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, ¬ T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo q (q + δ), T.Visible (T.x i) t)) ∧
      ((∃ e ∈ evs, e.vp = i ∧ e.q = q ∧ e.isAppear = false) ↔
        ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo q (q + δ), ¬ T.Visible (T.x i) t))) ∧
    (∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ e ∈ evs, e.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b,
        T.visibleFinset P s = T.visibleFinset P t) := by
  classical
  set P := pList.toFinset
  have hP_card : P.card = pList.length := List.toFinset_card_of_nodup hnodup
  have hntc_r := T.reflect_noThreeCollinear hntc
  have hinP := mkMembershipArray_spec n pList
  have hpreF := T.colVisHalfPrefix_spec hntc hrs P (mkMembershipArray n pList).ret hinP.2.1
    (fun i ↦ by rw [hinP.2.2 i, List.mem_toFinset]) n le_rfl
  dsimp only at hpreF
  set stF := (T.colVisHalfPrefix rs (mkMembershipArray n pList).ret n le_rfl).ret
  have hnAppF_le : (stF.evs.filter (·.isAppear)).length ≤ T.colVisComplexity P + P.card ^ 2 :=
    T.colVis_appear_card_le hntc P stF.evs hpreF.2.2.2.2.2.2.2.2.2.1
      hpreF.2.2.2.2.2.2.2.2.2.2.1
  have hP_filt_all : P.filter (fun i : Fin n ↦ i.1 < n) = P := by ext i; simp
  have hnDisF_le : (stF.evs.filter (!·.isAppear)).length ≤
      T.colVisComplexity P + P.card ^ 2 + P.card := by
    have hcardF := hpreF.2.2.2.1
    rw [hP_filt_all] at hcardF
    omega
  have hlen_filter_add : ∀ (p : VisTransition n → Bool) (l : List (VisTransition n)),
      (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
    intro p l
    induction l with
    | nil => simp
    | cons a rest ih => cases hp : p a <;> simp [hp] <;> omega
  have hlenF_eq : stF.evs.length =
      (stF.evs.filter (·.isAppear)).length + (stF.evs.filter (!·.isAppear)).length :=
    (hlen_filter_add (fun e : VisTransition n ↦ e.isAppear) stF.evs).symm
  have hrsRev := T.reflect.buildRayShooter_spec
  set rsRev := T.reflect.buildRayShooter.ret
  set pRev := pList.map Fin.rev
  have hPrev_eq : pRev.toFinset = P.image Fin.rev := by ext x; simp [pRev, P]
  have hPrev_card : (P.image Fin.rev).card = P.card :=
    Finset.card_image_of_injective P Fin.rev_injective
  have hinPR := mkMembershipArray_spec n pRev
  have hpreR := T.reflect.colVisHalfPrefix_spec hntc_r hrsRev.2 (P.image Fin.rev)
    (mkMembershipArray n pRev).ret hinPR.2.1
    (fun i ↦ by rw [hinPR.2.2 i, ← List.mem_toFinset, hPrev_eq]) n le_rfl
  dsimp only at hpreR
  set stR := (T.reflect.colVisHalfPrefix rsRev (mkMembershipArray n pRev).ret n le_rfl).ret
  have hnAppR_le : (stR.evs.filter (·.isAppear)).length ≤ T.colVisComplexity P + P.card ^ 2 := by
    have h := T.reflect.colVis_appear_card_le hntc_r (P.image Fin.rev) stR.evs
      hpreR.2.2.2.2.2.2.2.2.2.1 hpreR.2.2.2.2.2.2.2.2.2.2.1
    rw [T.reflect_colVisComplexity, hPrev_card] at h
    exact h
  have hPR_filt_all : (P.image Fin.rev).filter (fun i : Fin n ↦ i.1 < n) = P.image Fin.rev := by
    ext i; simp
  have hnDisR_le : (stR.evs.filter (!·.isAppear)).length ≤
      T.colVisComplexity P + P.card ^ 2 + P.card := by
    have hcardR := hpreR.2.2.2.1
    rw [hPR_filt_all, hPrev_card] at hcardR
    omega
  have hlenR_eq : stR.evs.length =
      (stR.evs.filter (·.isAppear)).length + (stR.evs.filter (!·.isAppear)).length :=
    (hlen_filter_add (fun e : VisTransition n ↦ e.isAppear) stR.evs).symm
  have htoList := avlToListM_spec hpreR.2.1
  have hvInitR_card : (AVLTree.elements stR.V).card ≤ P.card := by
    have hsub : AVLTree.elements stR.V ⊆ P := by
      intro r hr
      have h1 := ((hpreR.2.2.2.2.2.2.2.2.1 rfl r.rev).mp (by simpa using hr)).1
      obtain ⟨u, huP, hur⟩ := Finset.mem_image.mp h1
      exact (Fin.rev_injective hur) ▸ huP
    exact Finset.card_le_card hsub
  have hm_le_sq : P.card ≤ P.card ^ 2 := Nat.le_self_pow (by decide) P.card
  unfold computeColVis
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
    colVisHalf_time, colVisHalf_ret]
  set evsL : List (VisTransition n) :=
    stR.evs.map fun e ↦ { q := -e.q, vp := e.vp.rev, isAppear := !e.isAppear }
  set evsAll : List (VisTransition n) := stF.evs ++ evsL
  have hevs_sound : ∀ e ∈ evsAll, e.vp ∈ P ∧ e.q ∈ T.openDomain := by
    intro e he
    rcases List.mem_append.mp he with hF | hL
    · cases ha : e.isAppear
      · obtain ⟨hvp, j, hj, _, hq, hij, _, _⟩ := hpreF.2.2.2.2.2.2.2.2.2.2.2.2.1 e hF ha
        refine ⟨hvp, T.mem_openDomain_iff.mpr ⟨?_, ?_⟩⟩
        · rw [hq]; exact lt_of_le_of_lt (T.xMin_le_x e.vp) (T.x_strictMono hij)
        · rw [hq]; exact lt_of_lt_of_le (T.x_strictMono
            (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ by change j < j + 1; omega))
            (T.x_le_xMax _)
      · obtain ⟨hvp, b, _, hb0, hq1, hq2, _, _⟩ := hpreF.2.2.2.2.2.2.2.2.2.2.1 e hF ha
        exact ⟨hvp, T.mem_openDomain_iff.mpr
          ⟨lt_of_le_of_lt (T.xMin_le_x _) hq1, lt_of_lt_of_le hq2 (T.x_le_xMax _)⟩⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hL
      have h1 : e'.vp ∈ P.image Fin.rev ∧ e'.q ∈ T.reflect.openDomain := by
        cases ha : e'.isAppear
        · obtain ⟨hvp, j, hj, _, hq, hij, _, _⟩ := hpreR.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he' ha
          refine ⟨hvp, T.reflect.mem_openDomain_iff.mpr ⟨?_, ?_⟩⟩
          · rw [hq]; exact lt_of_le_of_lt (T.reflect.xMin_le_x e'.vp) (T.reflect.x_strictMono hij)
          · rw [hq]; exact lt_of_lt_of_le (T.reflect.x_strictMono
              (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ by change j < j + 1; omega))
              (T.reflect.x_le_xMax _)
        · obtain ⟨hvp, b, _, hb0, hq1, hq2, _, _⟩ := hpreR.2.2.2.2.2.2.2.2.2.2.1 e' he' ha
          exact ⟨hvp, T.reflect.mem_openDomain_iff.mpr
            ⟨lt_of_le_of_lt (T.reflect.xMin_le_x _) hq1,
              lt_of_lt_of_le hq2 (T.reflect.x_le_xMax _)⟩⟩
      obtain ⟨a, ha, hrev⟩ := Finset.mem_image.mp h1.1
      have hvp : e'.vp.rev ∈ P := by rw [← hrev, Fin.rev_rev]; exact ha
      exact ⟨hvp, T.mem_reflect_openDomain_iff.mp h1.2⟩
  have hF_gt : ∀ e ∈ stF.evs, T.x e.vp < e.q := by
    intro e he
    cases ha : e.isAppear
    · obtain ⟨_, j, hj, _, hq', hij, _, _⟩ := hpreF.2.2.2.2.2.2.2.2.2.2.2.2.1 e he ha
      rw [hq']; exact T.x_strictMono hij
    · obtain ⟨_, b, _, hb0, hq1, hq2, hinv, hvis⟩ := hpreF.2.2.2.2.2.2.2.2.2.2.1 e he ha
      have hlt_b := T.idx_lt_of_right_reappear_on_edge hb0 hq1 hq2 hinv hvis
      exact lt_of_le_of_lt (T.x_strictMono.monotone
        (show e.vp ≤ ⟨b.1 - 1, by omega⟩ by change e.vp.1 ≤ b.1 - 1; omega)) hq1
  have hL_lt : ∀ e ∈ evsL, e.q < T.x e.vp := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have hgt : T.reflect.x e'.vp < e'.q := by
      cases ha : e'.isAppear
      · obtain ⟨_, j, hj, _, hq', hij, _, _⟩ := hpreR.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he' ha
        rw [hq']; exact T.reflect.x_strictMono hij
      · obtain ⟨_, b, _, hb0, hq1, hq2, hinv, hvis⟩ := hpreR.2.2.2.2.2.2.2.2.2.2.1 e' he' ha
        have hlt_b := T.reflect.idx_lt_of_right_reappear_on_edge hb0 hq1 hq2 hinv hvis
        exact lt_of_le_of_lt (T.reflect.x_strictMono.monotone
          (show e'.vp ≤ ⟨b.1 - 1, by omega⟩ by change e'.vp.1 ≤ b.1 - 1; omega)) hq1
    rw [T.reflect_x] at hgt
    change -e'.q < T.x e'.vp.rev
    linarith
  have hlocal : ∀ i ∈ P, ∀ q ∈ T.openDomain,
      ((∃ e ∈ evsAll, e.vp = i ∧ e.q = q ∧ e.isAppear = true) ↔
        ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, ¬ T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo q (q + δ), T.Visible (T.x i) t)) ∧
      ((∃ e ∈ evsAll, e.vp = i ∧ e.q = q ∧ e.isAppear = false) ↔
        ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo q (q + δ), ¬ T.Visible (T.x i) t)) := by
    intro i hiP q hq
    obtain ⟨hq_min, hq_max⟩ := T.mem_openDomain_iff.mp hq
    rcases lt_trichotomy (T.x i) q with hxi_q | hxi_eq | hq_xi
    · exact T.colVis_local_gt hntc P stF.evs evsL
        hpreF.2.2.2.2.2.2.2.2.2.2.1 hpreF.2.2.2.2.2.2.2.2.2.2.2.1
        hpreF.2.2.2.2.2.2.2.2.2.2.2.2.1 hpreF.2.2.2.2.2.2.2.2.2.2.2.2.2
        hL_lt hiP hxi_q hq_max
    · subst hxi_eq
      have hi0 : 0 < i.1 := by
        by_contra h0
        have : i = T.firstIdx := by ext; simp [firstIdx_val]; omega
        rw [this, ← T.xMin_eq] at hq_min; exact lt_irrefl _ hq_min
      have hi1 : i.1 + 1 < n := by
        by_contra h1
        have : i = T.lastIdx := by ext; simp [lastIdx_val]; omega
        rw [this, ← T.xMax_eq] at hq_max; exact lt_irrefl _ hq_max
      have hvis_both : ∃ δ > 0, ∀ t ∈ Set.Ioo (T.x i - δ) (T.x i + δ), T.Visible (T.x i) t := by
        have hdL : 0 < T.x i - T.x ⟨i.1 - 1, by omega⟩ :=
          sub_pos.mpr (T.x_strictMono (show (⟨i.1 - 1, by omega⟩ : Fin n) < i by
            change i.1 - 1 < i.1; omega))
        have hdR : 0 < T.x ⟨i.1 + 1, hi1⟩ - T.x i :=
          sub_pos.mpr (T.x_strictMono (show i < ⟨i.1 + 1, hi1⟩ by change i.1 < i.1 + 1; omega))
        refine ⟨min (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi1⟩ - T.x i),
          lt_min hdL hdR, fun t ht ↦ ?_⟩
        rcases le_or_gt (T.x i) t with hge | hlt
        · have hmr := min_le_right (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi1⟩ - T.x i)
          exact T.visible_self_edge_right hi1 hge (by linarith [ht.2])
        · rw [T.visible_comm]
          have hml := min_le_left (T.x i - T.x ⟨i.1 - 1, by omega⟩) (T.x ⟨i.1 + 1, hi1⟩ - T.x i)
          have hlo : T.x ⟨i.1 - 1, by omega⟩ < t := by linarith [ht.1]
          have hdom : t ∈ T.domain := T.mem_domain_iff.mpr
            ⟨le_trans (T.xMin_le_x _) (le_of_lt hlo), le_trans (le_of_lt hlt) (T.x_le_xMax _)⟩
          rw [T.visible_iff_vertices_between hlt]
          refine ⟨hdom, T.x_mem_domain _, fun w hw1 hw2 ↦ ?_⟩
          have h1 : i.1 - 1 < w.1 := T.x_strictMono.lt_iff_lt.mp (lt_trans hlo hw1)
          have h2 : w.1 < i.1 := T.x_strictMono.lt_iff_lt.mp hw2
          omega
      have hnone : ∀ e ∈ evsAll, e.vp = i → e.q ≠ T.x i := fun e he hvp hq' ↦ by
        rcases List.mem_append.mp he with hF | hL
        · have := hF_gt e hF; rw [hvp, hq'] at this; exact lt_irrefl _ this
        · have := hL_lt e hL; rw [hvp, hq'] at this; exact lt_irrefl _ this
      obtain ⟨δ₀, hδ₀, hv0⟩ := hvis_both
      constructor
      · constructor
        · rintro ⟨e, he, hvp, hq', _⟩; exact absurd hq' (hnone e he hvp)
        · rintro ⟨δ, hδ, hL_inv, _⟩
          have hm_pos : 0 < min δ δ₀ := lt_min hδ hδ₀
          set t := T.x i - min δ δ₀ / 2
          exact absurd (hv0 t ⟨by dsimp only [t]; linarith [min_le_right δ δ₀],
            by dsimp only [t]; linarith⟩)
            (hL_inv t ⟨by dsimp only [t]; linarith [min_le_left δ δ₀],
              by dsimp only [t]; linarith⟩)
      · constructor
        · rintro ⟨e, he, hvp, hq', _⟩; exact absurd hq' (hnone e he hvp)
        · rintro ⟨δ, hδ, _, hR_inv⟩
          have hm_pos : 0 < min δ δ₀ := lt_min hδ hδ₀
          set t := T.x i + min δ δ₀ / 2
          exact absurd (hv0 t ⟨by dsimp only [t]; linarith,
            by dsimp only [t]; linarith [min_le_right δ δ₀]⟩)
            (hR_inv t ⟨by dsimp only [t]; linarith,
              by dsimp only [t]; linarith [min_le_left δ δ₀]⟩)
    · exact T.colVis_local_lt hntc P stF.evs stR.evs hF_gt
        hpreR.2.2.2.2.2.2.2.2.2.2.1 hpreR.2.2.2.2.2.2.2.2.2.2.2.1
        hpreR.2.2.2.2.2.2.2.2.2.2.2.2.1 hpreR.2.2.2.2.2.2.2.2.2.2.2.2.2
        hiP hq_min hq_xi
  have hconst := T.colVis_const_on_Ioo hntc P stF.evs stR.evs
    hpreF.2.2.2.2.2.2.2.2.2.2.2.1 hpreF.2.2.2.2.2.2.2.2.2.2.2.2.2
    hpreR.2.2.2.2.2.2.2.2.2.2.2.1 hpreR.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, hevs_sound, hlocal, hconst⟩
  · have h1 := hinP.1; have h2 := hpreF.1; have h3 := hrsRev.1; have h4 := hinPR.1
    have h5 := hpreR.1; have h6 := htoList.1
    rw [hP_filt_all] at h2; rw [hPR_filt_all, hPrev_card] at h5
    have hlen_pRev : pRev.length = P.card := by simp [pRev, hP_card]
    have hlen_init : (avlToListM stR.V).ret.length ≤ P.card := by
      rw [htoList.2.2.1]; exact hvInitR_card
    nlinarith only [h1, h2, h3, h4, h5, h6, hP_card, hlen_pRev, hlen_init, hvInitR_card,
      hnAppF_le, hnDisF_le, hlenF_eq, hnAppR_le, hnDisR_le, hlenR_eq, hm_le_sq]
  · rw [htoList.2.2.1]; exact hvInitR_card
  · change (stF.evs ++ evsL).length ≤ _
    rw [List.length_append, show evsL.length = stR.evs.length from List.length_map _]
    omega
  · exact htoList.2.1
  · intro i
    rw [htoList.2.2.2 i]
    have h1 := hpreR.2.2.2.2.2.2.2.2.1 rfl i.rev
    rw [Fin.rev_rev, T.reflect_x, Fin.rev_rev, T.reflect_xMax,
      T.reflect_visible_iff, neg_neg, neg_neg] at h1
    rw [h1]
    constructor
    · rintro ⟨hmem, hvis⟩
      obtain ⟨a, ha, hrev⟩ := Finset.mem_image.mp hmem
      exact ⟨(Fin.rev_injective hrev) ▸ ha, hvis⟩
    · rintro ⟨hiP, hvis⟩
      exact ⟨Finset.mem_image.mpr ⟨i, hiP, rfl⟩, hvis⟩

end Terrain

end Papers.arxiv_2301_05049

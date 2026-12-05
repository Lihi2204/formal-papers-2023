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

public import Papers.arxiv_2301_05049.VorVisAlgo
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voronoi Visibility Maps under Terrain Arc-Length and Link Distances (Theorem 4)

This module implements and verifies Section 4.2 of `arXiv:2301.05049` (**Theorem 4**,
`main.tex:681-683`): constructing the Voronoi visibility map of a 1.5D terrain with respect to
(1) Euclidean distance along the terrain (`terrainDist`) and (2) link distance (`linkDist`), each
in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space.

Both algorithms reuse `buildRayShooter`, `computeColVis`, `sortAndGroupEvents`, and the generic
sweep-line engine `runVorVisSweep`, replacing only the bisector candidate generator:

* For `terrainDist`, an `O(n)` prefix arc-length array enables `O(log n)` binary search for the
  unique equidistant point `q ∈ (T.x i, T.x j)` per pair `(i, j)` (`≤ m^2` candidates total).
* For `linkDist`, an `O(1)` formula emits either the unique equidistant vertex `x_{(i+j)/2}` (when
  `j - i` is even) or both endpoints `x_{(i+j)/2}` and `x_{(i+j)/2 + 1}` of the equidistant open
  edge (when `j - i` is odd, allowing 1D tie borders per `main.tex:677`; `≤ m^2` candidates total).

## Main definitions

* `Terrain.buildPrefixArcLenArray`, `Terrain.terrainBisectorCandidates`,
  `Terrain.computeTerrainDistVorVis`: Euclidean distance along the terrain algorithm.
* `Terrain.linkBisectorCandidates`, `Terrain.computeLinkDistVorVis`: link distance algorithm.

## Main results

* `Terrain.theorem_terrainDist_vorVis_algorithm`: **Theorem 4** (terrain arc-length distance,
  `main.tex:681-683`).
* `Terrain.theorem_linkDist_vorVis_algorithm`: **Theorem 4** (link distance, `main.tex:681-683`).
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

namespace Terrain

variable {n : ℕ}

/-! ### Part 1: Euclidean Distance Along the Terrain (`terrainDist`) -/

section TerrainDist

/-- Exact linear formula for Euclidean distance along a single edge `[x_k, x_{k+1}]`. -/
private theorem dist_vertex_point_on_edge (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t ≤ T.x ⟨k + 1, hk⟩) :
    dist (T.vertices ⟨k, by omega⟩) (T.point t) =
      (t - T.x ⟨k, by omega⟩) * Real.sqrt (1 + T.edgeSlope k hk ^ 2) := by
  have hdx_pos : 0 < T.x ⟨k + 1, hk⟩ - T.x ⟨k, by omega⟩ :=
    sub_pos.mpr (T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by
      change k < k + 1; omega))
  have hdt_nn : 0 ≤ t - T.x ⟨k, by omega⟩ := sub_nonneg.mpr hlo
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + T.edgeSlope k hk ^ 2) := Real.sqrt_nonneg _
  have hdy : T.height t - T.y ⟨k, by omega⟩ =
      T.edgeSlope k hk * (t - T.x ⟨k, by omega⟩) := by
    rw [T.height_eq_edgeLine hk hlo hhi, T.edgeLine_apply]
    ring
  have hsq : dist (T.vertices ⟨k, by omega⟩) (T.point t) ^ 2 =
      ((t - T.x ⟨k, by omega⟩) * Real.sqrt (1 + T.edgeSlope k hk ^ 2)) ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [T.vertex_zero_eq_x, T.vertex_one_eq_y, T.point_zero, T.point_one]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : T.y ⟨k, by omega⟩ - T.height t = -(T.height t - T.y ⟨k, by omega⟩) := by ring
    rw [h1, hdy]
    ring
  have h1 : 0 ≤ dist (T.vertices ⟨k, by omega⟩) (T.point t) := dist_nonneg
  have h2 : 0 ≤ (t - T.x ⟨k, by omega⟩) * Real.sqrt (1 + T.edgeSlope k hk ^ 2) :=
    mul_nonneg hdt_nn hsqrt_nn
  nlinarith [sq_nonneg (dist (T.vertices ⟨k, by omega⟩) (T.point t) -
    (t - T.x ⟨k, by omega⟩) * Real.sqrt (1 + T.edgeSlope k hk ^ 2))]

theorem prefixArcLen_strictMono (T : Terrain n) {i j : Fin n} (hij : i < j) :
    T.prefixArcLen i.1 i.2 < T.prefixArcLen j.1 j.2 := by
  have hstep : ∀ k (hk : k + 1 < n),
      T.prefixArcLen k (by omega) < T.prefixArcLen (k + 1) hk := by
    intro k hk
    rw [T.prefixArcLen_succ]
    have hne : T.vertices ⟨k, by omega⟩ ≠ T.vertices ⟨k + 1, hk⟩ := fun h ↦ by
      have hx := congrArg (fun p : Point2D ↦ p 0) h
      simp only [T.vertex_zero_eq_x] at hx
      exact ne_of_lt (T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by
        change k < k + 1; omega)) hx
    have hpos : 0 < dist (T.vertices ⟨k, by omega⟩) (T.vertices ⟨k + 1, hk⟩) :=
      dist_pos.mpr hne
    linarith
  obtain ⟨m, hm⟩ : ∃ m, j.1 = i.1 + m + 1 := ⟨j.1 - i.1 - 1, by omega⟩
  have haux : ∀ d (hd : i.1 + d + 1 < n),
      T.prefixArcLen i.1 i.2 < T.prefixArcLen (i.1 + d + 1) hd := by
    intro d
    induction d with
    | zero => intro hd; exact hstep i.1 hd
    | succ d ih =>
      intro hd
      exact lt_trans (ih (by omega)) (hstep (i.1 + d + 1) hd)
  have hres := haux m (by omega)
  convert hres using 1
  congr 1

theorem arcLen_strictMonoOn (T : Terrain n) : StrictMonoOn T.arcLen T.domain := by
  intro s hs t ht hst
  obtain ⟨k₁, h1lo, h1hi⟩ := T.exists_edge_of_mem_domain hs
  obtain ⟨k₂, h2lo, h2hi⟩ := T.exists_edge_of_mem_domain ht
  have hk1 : k₁.1 + 1 < n := by have := T.hn; omega
  have hk2 : k₂.1 + 1 < n := by have := T.hn; omega
  rw [T.arcLen_eq_on_edge hk1 h1lo h1hi, T.arcLen_eq_on_edge hk2 h2lo h2hi]
  rw [T.dist_vertex_point_on_edge hk1 h1lo h1hi, T.dist_vertex_point_on_edge hk2 h2lo h2hi]
  have hsqrt1 : 0 < Real.sqrt (1 + T.edgeSlope k₁.1 hk1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2 : 0 < Real.sqrt (1 + T.edgeSlope k₂.1 hk2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  by_cases hkeq : k₁.1 = k₂.1
  · have hkfin : k₁ = k₂ := Fin.ext hkeq
    subst hkfin
    nlinarith
  · have hlt_k : k₁.1 < k₂.1 := by
      by_contra hge
      have hk_gt : k₂.1 + 1 ≤ k₁.1 := by omega
      have hxle : T.x ⟨k₂.1 + 1, hk2⟩ ≤ T.x ⟨k₁.1, by omega⟩ :=
        T.x_strictMono.monotone (show (⟨k₂.1 + 1, hk2⟩ : Fin n) ≤ ⟨k₁.1, by omega⟩ by
          change k₂.1 + 1 ≤ k₁.1; omega)
      linarith
    have h1_le : T.prefixArcLen k₁.1 (by omega) +
        (s - T.x ⟨k₁.1, by omega⟩) * Real.sqrt (1 + T.edgeSlope k₁.1 hk1 ^ 2) ≤
        T.prefixArcLen (k₁.1 + 1) hk1 := by
      rw [T.prefixArcLen_succ, ← T.point_vertex ⟨k₁.1 + 1, hk1⟩,
        T.dist_vertex_point_on_edge hk1 (T.x_strictMono.monotone
          (show (⟨k₁.1, by omega⟩ : Fin n) ≤ ⟨k₁.1 + 1, hk1⟩ by change k₁.1 ≤ k₁.1 + 1; omega))
          le_rfl]
      nlinarith
    have hmid_le : T.prefixArcLen (k₁.1 + 1) hk1 ≤ T.prefixArcLen k₂.1 (by omega) := by
      rcases eq_or_lt_of_le (show k₁.1 + 1 ≤ k₂.1 by omega) with heq | hlt'
      · have hfin : (⟨k₁.1 + 1, hk1⟩ : Fin n) = ⟨k₂.1, by omega⟩ := Fin.ext heq
        exact le_of_eq (by simp [heq])
      · exact le_of_lt (T.prefixArcLen_strictMono (show (⟨k₁.1 + 1, hk1⟩ : Fin n) <
          ⟨k₂.1, by omega⟩ by change k₁.1 + 1 < k₂.1; omega))
    have h2_ge : 0 ≤ (t - T.x ⟨k₂.1, by omega⟩) * Real.sqrt (1 + T.edgeSlope k₂.1 hk2 ^ 2) :=
      mul_nonneg (sub_nonneg.mpr h2lo) (le_of_lt hsqrt2)
    by_cases hs_eq : s = T.x ⟨k₁.1 + 1, hk1⟩
    · by_cases ht_eq : t = T.x ⟨k₂.1, by omega⟩
      · have hlt' : k₁.1 + 1 < k₂.1 := by
          by_contra hge
          have heq : k₁.1 + 1 = k₂.1 := by omega
          have hx : T.x ⟨k₁.1 + 1, hk1⟩ = T.x ⟨k₂.1, by omega⟩ := congrArg T.x (Fin.ext heq)
          linarith
        have hstrict := T.prefixArcLen_strictMono (show (⟨k₁.1 + 1, hk1⟩ : Fin n) <
          ⟨k₂.1, by omega⟩ by change k₁.1 + 1 < k₂.1; omega)
        linarith
      · have ht_gt : T.x ⟨k₂.1, by omega⟩ < t := lt_of_le_of_ne h2lo (Ne.symm ht_eq)
        have : 0 < (t - T.x ⟨k₂.1, by omega⟩) * Real.sqrt (1 + T.edgeSlope k₂.1 hk2 ^ 2) :=
          mul_pos (sub_pos.mpr ht_gt) hsqrt2
        linarith
    · have hs_lt : s < T.x ⟨k₁.1 + 1, hk1⟩ := lt_of_le_of_ne h1hi hs_eq
      have h1_lt : T.prefixArcLen k₁.1 (by omega) +
          (s - T.x ⟨k₁.1, by omega⟩) * Real.sqrt (1 + T.edgeSlope k₁.1 hk1 ^ 2) <
          T.prefixArcLen (k₁.1 + 1) hk1 := by
        rw [T.prefixArcLen_succ, ← T.point_vertex ⟨k₁.1 + 1, hk1⟩,
          T.dist_vertex_point_on_edge hk1 (T.x_strictMono.monotone
            (show (⟨k₁.1, by omega⟩ : Fin n) ≤ ⟨k₁.1 + 1, hk1⟩ by change k₁.1 ≤ k₁.1 + 1; omega))
            le_rfl]
        nlinarith
      linarith

theorem arcLen_continuousOn (T : Terrain n) : ContinuousOn T.arcLen T.domain := by
  have h1 : ∀ (k : ℕ) (hk : k + 1 < n), ContinuousOn T.arcLen
      (Set.Icc (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩)) := by
    intro k hk
    have hcont : Continuous (fun t : ℝ ↦
        T.prefixArcLen k (by omega) + dist (T.vertices ⟨k, by omega⟩) (T.point t)) :=
      continuous_const.add (continuous_const.dist T.point_continuous)
    exact hcont.continuousOn.congr fun t ht ↦ T.arcLen_eq_on_edge hk ht.1 ht.2
  have hpref : ∀ (m : ℕ) (hm : m < n),
      ContinuousOn T.arcLen (Set.Icc T.xMin (T.x ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : T.x ⟨0, hm⟩ = T.xMin := by
        rw [T.xMin_eq]; congr 1; exact Fin.ext T.firstIdx_val.symm
      rw [h0, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      intro hm
      have hsub : Set.Icc T.xMin (T.x ⟨m + 1, hm⟩) =
          Set.Icc T.xMin (T.x ⟨m, by omega⟩) ∪ Set.Icc (T.x ⟨m, by omega⟩) (T.x ⟨m + 1, hm⟩) := by
        exact (Set.Icc_union_Icc_eq_Icc (T.xMin_le_x _)
          (T.x_strictMono.monotone (show (⟨m, by omega⟩ : Fin n) ≤ ⟨m + 1, hm⟩ by
            change m ≤ m + 1; omega))).symm
      rw [hsub]
      exact (ih (by omega)).union_of_isClosed (h1 m hm) isClosed_Icc isClosed_Icc
  have hlast : T.x ⟨n - 1, by have := T.hn; omega⟩ = T.xMax := by
    rw [T.xMax_eq]; congr 1; exact Fin.ext T.lastIdx_val.symm
  rw [T.domain_eq_Icc, ← hlast]
  exact hpref (n - 1) (by have := T.hn; omega)

/-- Build the `O(n)` prefix arc-length array `pref[k] = T.prefixArcLen k` in `O(n)` time. -/
noncomputable def buildPrefixArcLenAux (T : Terrain n) :
    (k : ℕ) → k ≤ n → Array ℝ → TimeM ℕ (Array ℝ)
  | 0, _, arr => pure arr
  | k + 1, hk, arr =>
      T.buildPrefixArcLenAux k (by omega) arr >>= fun arr₁ ↦
        TimeM.tick 1 >>= fun _ ↦
          if hk0 : k = 0 then pure (arr₁.push 0)
          else
            let prev := arr₁.getD (k - 1) 0
            let seg := dist (T.vertices ⟨k - 1, by omega⟩) (T.vertices ⟨k, hk⟩)
            pure (arr₁.push (prev + seg))

/-- Precompute the array of prefix terrain arc lengths at all `n` vertices in `O(n)` time. -/
noncomputable def buildPrefixArcLenArray (T : Terrain n) : TimeM ℕ (Array ℝ) :=
  T.buildPrefixArcLenAux n le_rfl #[]

private theorem buildPrefixArcLenAux_spec (T : Terrain n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := T.buildPrefixArcLenAux k hk #[]
      res.time ≤ k ∧
      res.ret.size = k ∧
      ∀ j (hj : j < k), res.ret.getD j 0 = T.prefixArcLen j (by omega) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [buildPrefixArcLenAux]
  | succ k ih =>
    intro hk
    have hpre := ih (by omega)
    dsimp only at hpre
    set arr₁ := (T.buildPrefixArcLenAux k (by omega) #[]).ret
    unfold buildPrefixArcLenAux
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    split_ifs with hk0
    · subst hk0
      simp only [TimeM.time_pure, TimeM.ret_pure, Array.size_push]
      refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have hsz0 : arr₁.size = 0 := hpre.2.1
      change (arr₁.push 0).getD 0 0 = T.prefixArcLen 0 _
      rw [T.prefixArcLen_zero, Array.getD_eq_getD_getElem?, ← hsz0,
        Array.getElem?_push_size, Option.getD_some]
    · simp only [TimeM.time_pure, TimeM.ret_pure, Array.size_push]
      refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk
        have hprev : arr₁.getD (j - 1) 0 = T.prefixArcLen (j - 1) (by omega) :=
          hpre.2.2 (j - 1) (by omega)
        have hsz : arr₁.size = j := hpre.2.1
        have hget : (arr₁.push (arr₁.getD (j - 1) 0 +
            dist (T.vertices ⟨j - 1, by omega⟩) (T.vertices ⟨j, hk⟩))).getD j 0 =
            arr₁.getD (j - 1) 0 +
              dist (T.vertices ⟨j - 1, by omega⟩) (T.vertices ⟨j, hk⟩) := by
          have hpush : ∀ (arr : Array ℝ) (i : ℕ) (v : ℝ), arr.size = i →
              (arr.push v).getD i 0 = v := by
            rintro arr _ v rfl
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
          exact hpush arr₁ j _ hsz
        rw [hget, hprev]
        cases j with
        | zero => omega
        | succ m => exact (T.prefixArcLen_succ m hk).symm
      · have hjlt : j < k := by omega
        have hsz : arr₁.size = k := hpre.2.1
        have hpush_lt : ∀ v : ℝ, (arr₁.push v).getD j 0 = arr₁.getD j 0 := fun v ↦ by
          simp only [Array.getD, Array.size_push, hsz, show j < k + 1 by omega, hjlt, ↓reduceDIte]
          exact Array.getElem_push_lt (by omega)
        rw [hpush_lt]
        exact hpre.2.2 j hjlt

/-- Binary search on `[lo, hi]` for the unique edge `k ∈ [lo, hi - 1]` with
`pref[k] ≤ target ≤ pref[k + 1]`. -/
noncomputable def arcLenBisect (pref : Array ℝ) (target : ℝ) :
    ℕ → ℕ → ℕ → TimeM ℕ ℕ
  | 0, lo, _ => pure lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then pure lo
      else
        TimeM.tick 1 >>= fun _ ↦
          let mid := (lo + hi) / 2
          by
            classical
            exact if pref.getD mid 0 ≤ target then
              arcLenBisect pref target fuel mid hi
            else
              arcLenBisect pref target fuel lo mid

private theorem arcLenBisect_spec (T : Terrain n) (pref : Array ℝ)
    (hpref : ∀ j (hj : j < n), pref.getD j 0 = T.prefixArcLen j hj) (target : ℝ) :
    ∀ (fuel lo hi : ℕ) (hlt : lo < hi) (hhi : hi < n),
      hi - lo ≤ 2 ^ fuel →
      T.prefixArcLen lo (by omega) ≤ target →
      target ≤ T.prefixArcLen hi (by omega) →
      let res := arcLenBisect pref target fuel lo hi
      res.time ≤ fuel ∧
      lo ≤ res.ret ∧ res.ret + 1 ≤ hi ∧
      (∀ h1 : res.ret < n, T.prefixArcLen res.ret h1 ≤ target) ∧
      (∀ h2 : res.ret + 1 < n, target ≤ T.prefixArcLen (res.ret + 1) h2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hhi hpow hlo hhi_t
    have hhi_eq : hi = lo + 1 := by simp at hpow; omega
    subst hhi_eq
    simp [arcLenBisect, hlo, hhi_t]
  | succ fuel ih =>
    intro lo hi hlt hhi hpow hlo hhi_t
    unfold arcLenBisect
    split_ifs with hbase
    · have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      simp [hlo, hhi_t]
    · set mid := (lo + hi) / 2
      have hlo_lt_mid : lo < mid := by omega
      have hmid_lt_hi : mid < hi := by omega
      have hmid_eq : pref.getD mid 0 = T.prefixArcLen mid (by omega) := hpref mid (by omega)
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
      split_ifs with hle
      · rw [hmid_eq] at hle
        have hpow' : hi - mid ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hrec := ih mid hi hmid_lt_hi hhi hpow' hle hhi_t
        dsimp only at hrec ⊢
        exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
      · rw [hmid_eq] at hle
        have hpow' : mid - lo ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hrec := ih lo mid hlo_lt_mid (by omega) hpow' hlo (le_of_not_ge hle)
        dsimp only at hrec ⊢
        exact ⟨by omega, hrec.2.1, by omega, hrec.2.2.2.1, hrec.2.2.2.2⟩

/-- Compute the unique terrain arc-length bisector candidate for pair `(i, j)` in `O(log n)` time
(filtered by mutual visibility via `isVisibleQuery`). -/
noncomputable def terrainBisectorPair (T : Terrain n) (rs : RayShooter n) (pref : Array ℝ)
    (i j : Fin n) : TimeM ℕ (List (ℝ × Fin n × Fin n)) :=
  if hij : i.1 < j.1 then
    let target := (pref.getD i.1 0 + pref.getD j.1 0) / 2
    arcLenBisect pref target (Nat.clog 2 n) i.1 j.1 >>= fun k ↦
      if hk : k + 1 < n then
        let dk := pref.getD k 0
        let dk1 := pref.getD (k + 1) 0
        let xk := T.x ⟨k, by omega⟩
        let xk1 := T.x ⟨k + 1, hk⟩
        let q := xk + (target - dk) / (dk1 - dk) * (xk1 - xk)
        T.isVisibleQuery rs i q >>= fun vi ↦
          T.isVisibleQuery rs j q >>= fun vj ↦
            TimeM.tick 1 >>= fun _ ↦
              if vi && vj then pure [(q, i, j)] else pure []
      else pure []
  else pure []

private theorem terrainBisectorPair_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) (pref : Array ℝ)
    (hpref : ∀ j (hj : j < n), pref.getD j 0 = T.prefixArcLen j hj) (i j : Fin n) :
    let res := T.terrainBisectorPair rs pref i j
    res.time ≤ 29 * Nat.clog 2 n + 15 ∧
    res.ret.length ≤ 1 ∧
    (i < j → ∀ q ∈ T.domain, T.terrainDist (T.x i) q = T.terrainDist (T.x j) q →
      T.Visible (T.x i) q → T.Visible (T.x j) q → (q, i, j) ∈ res.ret) := by
  unfold terrainBisectorPair
  split_ifs with hij
  · set target := (pref.getD i.1 0 + pref.getD j.1 0) / 2
    have hpi : pref.getD i.1 0 = T.prefixArcLen i.1 i.2 := hpref i.1 i.2
    have hpj : pref.getD j.1 0 = T.prefixArcLen j.1 j.2 := hpref j.1 j.2
    have hlt_arc : T.prefixArcLen i.1 i.2 < T.prefixArcLen j.1 j.2 :=
      T.prefixArcLen_strictMono hij
    have hpow : j.1 - i.1 ≤ 2 ^ Nat.clog 2 n := le_trans (by omega) (Nat.le_pow_clog (by decide) n)
    have hbs := T.arcLenBisect_spec pref hpref target (Nat.clog 2 n) i.1 j.1 hij j.2 hpow
      (by dsimp only [target]; rw [hpi, hpj]; linarith)
      (by dsimp only [target]; rw [hpi, hpj]; linarith)
    dsimp only at hbs
    set k := (arcLenBisect pref target (Nat.clog 2 n) i.1 j.1).ret
    have hk : k + 1 < n := by omega
    set dk := pref.getD k 0
    set dk1 := pref.getD (k + 1) 0
    have hdk : dk = T.prefixArcLen k (by omega) := hpref k (by omega)
    have hdk1 : dk1 = T.prefixArcLen (k + 1) hk := hpref (k + 1) hk
    set xk := T.x ⟨k, by omega⟩
    set xk1 := T.x ⟨k + 1, hk⟩
    have hdx_pos : 0 < xk1 - xk := sub_pos.mpr
      (T.x_strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by change k < k + 1; omega))
    have hlen_eq : dk1 - dk = (xk1 - xk) * Real.sqrt (1 + T.edgeSlope k hk ^ 2) := by
      rw [hdk1, hdk, T.prefixArcLen_succ, add_sub_cancel_left, ← T.point_vertex ⟨k + 1, hk⟩,
        T.dist_vertex_point_on_edge hk (le_of_lt (sub_pos.mp hdx_pos)) le_rfl]
    have hsqrt_pos : 0 < Real.sqrt (1 + T.edgeSlope k hk ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdd_pos : 0 < dk1 - dk := by rw [hlen_eq]; exact mul_pos hdx_pos hsqrt_pos
    set qStar := xk + (target - dk) / (dk1 - dk) * (xk1 - xk)
    have hq_lo : xk ≤ qStar := by
      dsimp only [qStar]
      have hdk_le : dk ≤ target := by rw [hdk]; exact hbs.2.2.2.1 (by omega)
      have : 0 ≤ (target - dk) / (dk1 - dk) * (xk1 - xk) :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hdd_pos)) (le_of_lt hdx_pos)
      linarith
    have hq_hi : qStar ≤ xk1 := by
      dsimp only [qStar]
      have hdk1_ge : target ≤ dk1 := by rw [hdk1]; exact hbs.2.2.2.2 hk
      have hrat : (target - dk) / (dk1 - dk) ≤ 1 :=
        (div_le_one hdd_pos).mpr (by linarith)
      nlinarith
    have hq_dom : qStar ∈ T.domain := T.mem_domain_iff.mpr
      ⟨le_trans (T.xMin_le_x _) hq_lo, le_trans hq_hi (T.x_le_xMax _)⟩
    have harc_qStar : T.arcLen qStar = target := by
      rw [T.arcLen_eq_on_edge hk hq_lo hq_hi, T.dist_vertex_point_on_edge hk hq_lo hq_hi, ← hdk]
      have hsub : qStar - xk = (target - dk) / (dk1 - dk) * (xk1 - xk) := by
        dsimp only [qStar]; ring
      rw [hsub, hlen_eq]
      have hne1 : xk1 - xk ≠ 0 := ne_of_gt hdx_pos
      have hne2 : Real.sqrt (1 + T.edgeSlope k hk ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
      field_simp
      ring
    have hqi := T.isVisibleQuery_spec hrs i hq_dom
    have hqj := T.isVisibleQuery_spec hrs j hq_dom
    have hk' : (arcLenBisect pref target (Nat.clog 2 n) i.1 j.1).ret + 1 < n := hk
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, hk', ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> simp only [TimeM.time_pure] <;>
        exact by
          have h1 := hbs.1; have h2 := hqi.1; have h3 := hqj.1
          change (arcLenBisect pref target (Nat.clog 2 n) i.1 j.1).time +
            ((T.isVisibleQuery rs i qStar).time +
              ((T.isVisibleQuery rs j qStar).time + (1 + 0))) ≤ _
          omega
    · split_ifs <;> simp [TimeM.ret_pure]
    · intro _ q hq_dom' htd hvi hvj
      have harc_q : T.arcLen q = target := by
        rw [T.terrainDist_eq, T.terrainDist_eq, T.arcLen_vertex, T.arcLen_vertex] at htd
        rw [abs_eq_abs] at htd
        rcases htd with h1 | h2
        · linarith
        · dsimp only [target]; rw [hpi, hpj]; linarith
      have hq_eq : q = qStar :=
        T.arcLen_strictMonoOn.injOn hq_dom' hq_dom (harc_q.trans harc_qStar.symm)
      subst hq_eq
      have hbi : (T.isVisibleQuery rs i qStar).ret = true := hqi.2.mpr hvi
      have hbj : (T.isVisibleQuery rs j qStar).ret = true := hqj.2.mpr hvj
      change (qStar, i, j) ∈
        TimeM.ret (if (T.isVisibleQuery rs i qStar).ret && (T.isVisibleQuery rs j qStar).ret then
          pure [(qStar, i, j)] else pure [])
      simp [hbi, hbj]
  · simp only [TimeM.time_pure, TimeM.ret_pure, List.length_nil, Nat.zero_le, true_and]
    intro hlt; exact absurd hlt hij

/-- Generate all mutually visible terrain arc-length bisector candidates across unordered pairs
in `pList` in `O(m^2 log n)` time (`≤ m^2` candidates total). -/
noncomputable def terrainBisectorPairsWith (T : Terrain n) (rs : RayShooter n) (pref : Array ℝ)
    (i : Fin n) : List (Fin n) → TimeM ℕ (List (ℝ × Fin n × Fin n))
  | [] => pure []
  | j :: rest =>
      T.terrainBisectorPair rs pref i j >>= fun c₁ ↦
        T.terrainBisectorPairsWith rs pref i rest >>= fun c₂ ↦
          pure (c₁ ++ c₂)

/-- Accumulate terrain-distance bisector candidates for all pairs `(i, j)` with `i ∈ is`. -/
noncomputable def terrainBisectorCandidatesAux (T : Terrain n) (rs : RayShooter n) (pref : Array ℝ)
    (allP : List (Fin n)) : List (Fin n) → TimeM ℕ (List (ℝ × Fin n × Fin n))
  | [] => pure []
  | i :: rest =>
      T.terrainBisectorPairsWith rs pref i allP >>= fun c₁ ↦
        T.terrainBisectorCandidatesAux rs pref allP rest >>= fun c₂ ↦
          pure (c₁ ++ c₂)

/-- Generate all terrain-distance bisector candidates for `pList` in `O(m^2 log n)` time. -/
noncomputable def terrainBisectorCandidates (T : Terrain n) (rs : RayShooter n) (pref : Array ℝ)
    (pList : List (Fin n)) : TimeM ℕ (List (ℝ × Fin n × Fin n)) :=
  T.terrainBisectorCandidatesAux rs pref pList pList

private theorem terrainBisectorPairsWith_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) (pref : Array ℝ)
    (hpref : ∀ j (hj : j < n), pref.getD j 0 = T.prefixArcLen j hj)
    (i : Fin n) (js : List (Fin n)) :
    let res := T.terrainBisectorPairsWith rs pref i js
    res.time ≤ js.length * (29 * Nat.clog 2 n + 15) ∧
    res.ret.length ≤ js.length ∧
    ∀ j ∈ js, i < j → ∀ q ∈ T.domain, T.terrainDist (T.x i) q = T.terrainDist (T.x j) q →
      T.Visible (T.x i) q → T.Visible (T.x j) q → (q, i, j) ∈ res.ret := by
  induction js with
  | nil => simp [terrainBisectorPairsWith]
  | cons j rest ih =>
    have hp := T.terrainBisectorPair_spec hrs pref hpref i j
    dsimp only at hp ih
    unfold terrainBisectorPairsWith
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      List.length_cons, List.length_append, List.mem_append, List.mem_cons]
    refine ⟨by have h1 := hp.1; have h2 := ih.1; nlinarith,
      by have := hp.2.1; have := ih.2.1; omega,
      fun j' hj' hij q hdom htd hvi hvj ↦ ?_⟩
    rcases hj' with rfl | hmem
    · exact Or.inl (hp.2.2 hij q hdom htd hvi hvj)
    · exact Or.inr (ih.2.2 j' hmem hij q hdom htd hvi hvj)

private theorem terrainBisectorCandidatesAux_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) (pref : Array ℝ)
    (hpref : ∀ j (hj : j < n), pref.getD j 0 = T.prefixArcLen j hj)
    (allP is : List (Fin n)) :
    let res := T.terrainBisectorCandidatesAux rs pref allP is
    res.time ≤ is.length * allP.length * (29 * Nat.clog 2 n + 15) ∧
    res.ret.length ≤ is.length * allP.length ∧
    ∀ i ∈ is, ∀ j ∈ allP, i < j → ∀ q ∈ T.domain,
      T.terrainDist (T.x i) q = T.terrainDist (T.x j) q →
      T.Visible (T.x i) q → T.Visible (T.x j) q → (q, i, j) ∈ res.ret := by
  induction is with
  | nil => simp [terrainBisectorCandidatesAux]
  | cons i rest ih =>
    have hp := T.terrainBisectorPairsWith_spec hrs pref hpref i allP
    dsimp only at hp ih
    unfold terrainBisectorCandidatesAux
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      List.length_cons, List.length_append, List.mem_append, List.mem_cons]
    refine ⟨by have h1 := hp.1; have h2 := ih.1; nlinarith,
      by have h1 := hp.2.1; have h2 := ih.2.1; nlinarith,
      fun i' hi' j hj hij q hdom htd hvi hvj ↦ ?_⟩
    rcases hi' with rfl | hmem
    · exact Or.inl (hp.2.2 j hj hij q hdom htd hvi hvj)
    · exact Or.inr (ih.2.2 i' hmem j hj hij q hdom htd hvi hvj)

/-- `MetricBatchValid` for `terrainDist` from `terrainBisectorCandidates`. -/
private theorem metricBatchValid_terrainDist (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs) (pref : Array ℝ)
    (hpref : ∀ j (hj : j < n), pref.getD j 0 = T.prefixArcLen j hj)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let cc := (T.computeColVis rs pList).ret
    let cands := (T.terrainBisectorCandidates rs pref pList).ret
    let batches := (T.sortAndGroupEvents cc.2 cands).ret
    T.MetricBatchValid pList.toFinset (fun i t ↦ T.terrainDist (T.x i) t) batches := by
  set P := pList.toFinset
  set d : Fin n → ℝ → ℝ := fun i t ↦ T.terrainDist (T.x i) t
  have hbc := T.terrainBisectorCandidatesAux_spec hrs pref hpref pList pList
  dsimp only at hbc
  set cands := (T.terrainBisectorCandidates rs pref pList).ret
  have hsg := T.sortAndGroupEvents_spec (T.computeColVis rs pList).ret.2 cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents (T.computeColVis rs pList).ret.2 cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs pList hnodup cands
  dsimp only at hbv
  have hbis_in : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ q ∈ T.openDomain,
      d i q = d j q → T.Visible (T.x i) q → T.Visible (T.x j) q →
      ∃ b ∈ batches, b.q = q ∧ ((i, j) ∈ b.swaps ∨ (j, i) ∈ b.swaps) := by
    intro i hiP j hjP hij q hq_open heq hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hc := hbc.2.2 i (List.mem_toFinset.mp hiP) j (List.mem_toFinset.mp hjP) hlt q
        (T.openDomain_subset_domain hq_open) heq hvi hvj
      obtain ⟨b, hb, hq, hsw⟩ := (hsg.2.2.2.2.2.2.2 q i j).mpr ⟨hq_open, hc⟩
      exact ⟨b, hb, hq, Or.inl hsw⟩
    · have hc := hbc.2.2 j (List.mem_toFinset.mp hjP) i (List.mem_toFinset.mp hiP) hgt q
        (T.openDomain_subset_domain hq_open) heq.symm hvj hvi
      obtain ⟨b, hb, hq, hsw⟩ := (hsg.2.2.2.2.2.2.2 q j i).mpr ⟨hq_open, hc⟩
      exact ⟨b, hb, hq, Or.inr hsw⟩
  have hcont_diff : ∀ i j : Fin n, ContinuousOn (fun t ↦ d i t - d j t) T.domain := by
    intro i j
    have heq : (fun t ↦ d i t - d j t) =
        (fun t ↦ |T.arcLen (T.x i) - T.arcLen t| - |T.arcLen (T.x j) - T.arcLen t|) := by
      ext t; simp only [d, T.terrainDist_eq]
    rw [heq]
    exact ((continuousOn_const.sub T.arcLen_continuousOn).abs).sub
      ((continuousOn_const.sub T.arcLen_continuousOn).abs)
  have hno_eq_Ioo : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ u ∈ Set.Ioo a b, ∀ i ∈ T.visibleFinset P u, ∀ j ∈ T.visibleFinset P u, i ≠ j →
        d i u ≠ d j u := by
    intro a b ha hab hb hno u hu i hi j hj hij heq
    have hu_open : u ∈ T.openDomain := T.mem_openDomain_iff.mpr
      ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
    obtain ⟨hiP, hvi⟩ := T.mem_visibleFinset.mp hi
    obtain ⟨hjP, hvj⟩ := T.mem_visibleFinset.mp hj
    obtain ⟨bt, hbt, hq, _⟩ := hbis_in i hiP j hjP hij u hu_open heq hvi hvj
    exact hno bt hbt (hq ▸ hu)
  constructor
  · intro a b ha hab hb hno s hs t ht i hi j hj hij
    suffices hdir : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, d i u < d j u → d i v < d j v by
      exact ⟨hdir s hs t ht, hdir t ht s hs⟩
    intro u hu v hv hlt
    by_contra hge
    have hV_all : ∀ w ∈ Set.Ioo a b, i ∈ T.visibleFinset P w ∧ j ∈ T.visibleFinset P w := by
      intro w hw
      have heqV := hbv.2.2.1 a b ha hab hb hno s hs w hw
      exact ⟨heqV ▸ hi, heqV ▸ hj⟩
    rcases le_total u v with huv | hvu
    · have hsub : Set.Icc u v ⊆ T.domain := fun w hw ↦ T.mem_domain_iff.mpr
        ⟨le_trans ha (le_of_lt (lt_of_lt_of_le hu.1 hw.1)),
         le_trans (le_of_lt (lt_of_le_of_lt hw.2 hv.2)) hb⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (d i u - d j u) (d i v - d j v) := ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc huv ((hcont_diff i j).mono hsub) h0_mem
      have hw_oo : w ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hu.1 hw.1, lt_of_le_of_lt hw.2 hv.2⟩
      exact hno_eq_Ioo a b ha hab hb hno w hw_oo i (hV_all w hw_oo).1 j (hV_all w hw_oo).2 hij
        (by linarith)
    · have hsub : Set.Icc v u ⊆ T.domain := fun w hw ↦ T.mem_domain_iff.mpr
        ⟨le_trans ha (le_of_lt (lt_of_lt_of_le hv.1 hw.1)),
         le_trans (le_of_lt (lt_of_le_of_lt hw.2 hu.2)) hb⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (d i u - d j u) (d i v - d j v) := ⟨by linarith, by linarith⟩
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hvu ((hcont_diff i j).mono hsub) h0_mem
      have hw_oo : w ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hv.1 hw.1, lt_of_le_of_lt hw.2 hu.2⟩
      exact hno_eq_Ioo a b ha hab hb hno w hw_oo i (hV_all w hw_oo).1 j (hV_all w hw_oo).2 hij
        (by linarith)
  · intro b a c hb ha hab hbc hc hnoL hnoR i hi j hj hni hnj hlt_L
    set tL := (a + b.q) / 2
    set tR := (b.q + c) / 2
    have htL : tL ∈ Set.Ioo a b.q := ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith⟩
    have htR : tR ∈ Set.Ioo b.q c := ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith⟩
    have hV_step := hbv.2.2.2.2 b a c hb ha hab hbc hc hnoL hnoR
    have hi_L : i ∈ T.visibleFinset P tL := (Finset.mem_sdiff.mp hi).1
    have hj_L : j ∈ T.visibleFinset P tL := (Finset.mem_sdiff.mp hj).1
    have hi_R : i ∈ T.visibleFinset P tR := hV_step ▸ Finset.mem_union_left _ hi
    have hj_R : j ∈ T.visibleFinset P tR := hV_step ▸ Finset.mem_union_left _ hj
    have hij : i ≠ j := fun h ↦ by
      subst h; exact @lt_irrefl (Fin n) (distLinearOrder d tL).toPreorder i hlt_L
    have hb_hi : b.q ≤ T.xMax := le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).2
    have hdi_lt_L : d i tL < d j tL := by
      rcases (distLinearOrder_lt d tL i j).mp hlt_L with h | ⟨heq, _⟩
      · exact h
      · exact absurd heq (hno_eq_Ioo a b.q ha hab hb_hi hnoL tL htL i hi_L j hj_L hij)
    rw [distLinearOrder_lt]; left
    by_contra hge
    have hsub : Set.Icc tL tR ⊆ T.domain := fun w hw ↦ T.mem_domain_iff.mpr
      ⟨le_trans ha (le_of_lt (lt_of_lt_of_le htL.1 hw.1)),
       le_trans (le_of_lt (lt_of_le_of_lt hw.2 htR.2)) hc⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (d i tL - d j tL) (d i tR - d j tR) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc (show tL ≤ tR by dsimp only [tL, tR]; linarith)
      ((hcont_diff i j).mono hsub) h0_mem
    have hweq : d i w = d j w := by linarith
    rcases lt_trichotomy w b.q with hlt | rfl | hgt
    · have hwL : w ∈ Set.Ioo a b.q := ⟨lt_of_lt_of_le htL.1 hw.1, hlt⟩
      have hVeq := hbv.2.2.1 a b.q ha hab hb_hi hnoL tL htL w hwL
      exact hno_eq_Ioo a b.q ha hab hb_hi hnoL w hwL i (hVeq ▸ hi_L) j (hVeq ▸ hj_L) hij hweq
    · have hvis_at_b : ∀ k : Fin n, k ∈ T.visibleFinset P tL → T.Visible (T.x k) b.q := by
        intro k hk
        have hcl : b.q ∈ closure (T.viewshed k) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          set u := b.q - min (ε / 2) ((b.q - a) / 2)
          have hpos : 0 < min (ε / 2) ((b.q - a) / 2) := lt_min (by positivity) (by linarith)
          have huL : u ∈ Set.Ioo a b.q :=
            ⟨by dsimp only [u]; linarith [min_le_right (ε / 2) ((b.q - a) / 2)],
             by dsimp only [u]; linarith⟩
          have hVeq := hbv.2.2.1 a b.q ha hab (le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).2)
            hnoL tL htL u huL
          refine ⟨u, T.mem_viewshed_iff.mpr (T.mem_visibleFinset.mp (hVeq ▸ hk)).2, ?_⟩
          rw [Real.dist_eq, abs_of_pos (by dsimp only [u]; linarith)]
          dsimp only [u]; linarith [min_le_left (ε / 2) ((b.q - a) / 2)]
        rw [(T.isClosed_viewshed k).closure_eq] at hcl
        exact T.mem_viewshed_iff.mp hcl
      obtain ⟨b', hb', hq', hsw⟩ := hbis_in i (T.mem_visibleFinset.mp hi_L).1
        j (T.mem_visibleFinset.mp hj_L).1 hij b.q (hbv.1 b hb) hweq
        (hvis_at_b i hi_L) (hvis_at_b j hj_L)
      have hb'_eq : b' = b := by
        by_contra hne
        have hp := List.pairwise_iff_getElem.mp hbv.2.1
        obtain ⟨idx1, h1, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨idx2, h2, rfl⟩ := List.getElem_of_mem hb'
        rcases lt_trichotomy idx1 idx2 with hlt | rfl | hgt
        · linarith [hp idx1 idx2 h1 h2 hlt]
        · exact hne rfl
        · linarith [hp idx2 idx1 h2 h1 hgt]
      subst hb'_eq
      rcases hsw with h1 | h2
      · exact (hni (i, j) h1).1 rfl
      · exact (hni (j, i) h2).2 rfl
    · have hwR : w ∈ Set.Ioo b.q c := ⟨hgt, lt_of_le_of_lt hw.2 htR.2⟩
      have hVeq := hbv.2.2.1 b.q c (le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).1) hbc hc hnoR
        tR htR w hwR
      exact hno_eq_Ioo b.q c (le_of_lt (T.mem_openDomain_iff.mp (hbv.1 b hb)).1) hbc hc hnoR w hwR
        i (hVeq ▸ hi_R) j (hVeq ▸ hj_R) hij hweq

/-- Complete algorithm constructing the Voronoi visibility map with respect to Euclidean distance
along the terrain (`arXiv:2301.05049`, Section 4.2). -/
noncomputable def computeTerrainDistVorVis (T : Terrain n) (pList : List (Fin n)) :
    TimeM ℕ (List (ℝ × ℝ × Option (Fin n))) :=
  T.buildRayShooter >>= fun rs ↦
    T.buildPrefixArcLenArray >>= fun pref ↦
      T.computeColVis rs pList >>= fun (vInit, evs) ↦
        T.terrainBisectorCandidates rs pref pList >>= fun cands ↦
          T.sortAndGroupEvents evs cands >>= fun batches ↦
            T.runVorVisSweep (fun i t ↦ T.terrainDist (T.x i) t) vInit batches

/-- **Theorem 4 (Euclidean distance along the terrain)** (`main.tex:681-683`): The Voronoi
visibility map with respect to `terrainDist` can be constructed in `O(n + (m^2 + k_c) log n)` time
and `O(n + m^2 + k_c)` space. -/
theorem theorem_terrainDist_vorVis_algorithm (T : Terrain n) (pList : List (Fin n))
    (hnodup : pList.Nodup) (hntc : T.NoThreeCollinear) :
    let P := pList.toFinset
    let res := T.computeTerrainDistVorVis pList
    IsContiguousDecomp T.xMin T.xMax res.ret ∧
    (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1,
      T.metricVorVisOwner P (fun i u ↦ T.terrainDist (T.x i) u) t = seg.2.2) ∧
    res.ret.length ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 + 1 ∧
    res.time ≤ 4815 * n +
      (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
      (242 * Nat.clog 2 n + 330) * P.card ^ 2 + (4 * Nat.clog 2 n + 20) := by
  set P := pList.toFinset
  have hP_card : P.card = pList.length := List.toFinset_card_of_nodup hnodup
  have hP_le_n : P.card ≤ n := by
    have := Finset.card_le_univ P; simpa [Fintype.card_fin] using this
  have hm_le_sq : P.card ≤ P.card ^ 2 := Nat.le_self_pow (by decide) P.card
  have hrs := T.buildRayShooter_spec
  set rs := T.buildRayShooter.ret
  have hpref_spec := T.buildPrefixArcLenAux_spec n le_rfl
  dsimp only at hpref_spec
  set pref := T.buildPrefixArcLenArray.ret
  have hcc := T.computeColVis_spec hntc hrs.2 pList hnodup
  dsimp only at hcc
  set vInit := (T.computeColVis rs pList).ret.1
  set evs := (T.computeColVis rs pList).ret.2
  have hbc := T.terrainBisectorCandidatesAux_spec hrs.2 pref hpref_spec.2.2 pList pList
  dsimp only at hbc
  set cands := (T.terrainBisectorCandidates rs pref pList).ret
  have hsg := T.sortAndGroupEvents_spec evs cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents evs cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs.2 pList hnodup cands
  dsimp only at hbv
  have hmv := T.metricBatchValid_terrainDist hntc hrs.2 pref hpref_spec.2.2 pList hnodup
  dsimp only at hmv
  have hsw := T.runVorVisSweep_spec P (fun i t ↦ T.terrainDist (T.x i) t) vInit batches hbv hmv
  dsimp only at hsw
  set L := evs.length + cands.length
  have hL_bound : L ≤ 4 * T.colVisComplexity P + 7 * P.card ^ 2 := by
    have h1 : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have h2 : cands.length ≤ P.card ^ 2 := by
      have := hbc.2.1; rw [← hP_card, ← sq] at this; exact this
    dsimp only [L]; omega
  have hkc_le : T.colVisComplexity P ≤ 2 * n ^ 2 := by
    have h1 := T.colVisComplexity_le_sq P
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have hmul : P.card * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hP_le_n
    omega
  have hL_sq : L ≤ 15 * n ^ 2 := by
    have hm2 : P.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hP_le_n 2
    omega
  have hclogL : Nat.clog 2 L ≤ 2 * Nat.clog 2 n + 5 :=
    clog_le_two_mul_clog_add_five T.hn hL_sq
  unfold computeTerrainDistVorVis buildPrefixArcLenArray terrainBisectorCandidates
  simp only [TimeM.time_bind, TimeM.ret_bind]
  refine ⟨hsw.2.2.1, hsw.2.2.2, ?_, ?_⟩
  · have h1 : (T.runVorVisSweep (fun i t ↦ T.terrainDist (T.x i) t) vInit batches).ret.length ≤
        batches.length + 1 := le_of_eq hsw.2.1
    have h2 : batches.length ≤ L := hsg.2.1
    change (T.runVorVisSweep (fun i t ↦ T.terrainDist (T.x i) t) vInit batches).ret.length ≤ _
    omega
  · have h1 : T.buildRayShooter.time ≤ 2400 * n := hrs.1
    have h2 : (T.buildPrefixArcLenAux n le_rfl #[]).time ≤ n := hpref_spec.1
    have h3 : (T.computeColVis rs pList).time ≤ 2414 * n +
        (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 := hcc.1
    have h4 : (T.terrainBisectorCandidatesAux rs pref pList pList).time ≤
        P.card ^ 2 * (29 * Nat.clog 2 n + 15) := by
      have := hbc.1; rw [← hP_card, ← sq] at this; exact this
    have h5 : (T.sortAndGroupEvents evs cands).time ≤ L * Nat.clog 2 L + 2 * L + 2 := hsg.1
    have h6 : (T.runVorVisSweep (fun i t ↦ T.terrainDist (T.x i) t) vInit batches).time ≤
        vInit.length * (2 * Nat.clog 2 n + 3) +
          (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
          batches.length * (4 * Nat.clog 2 n + 8) + (4 * Nat.clog 2 n + 8) := hsw.1
    have hv_le : vInit.length ≤ P.card := hcc.2.1
    have hb_len : batches.length ≤ L := hsg.2.1
    have hb_sz : (batches.map EventBatch.size).sum ≤ L := hsg.2.2.1
    have hmul_sg : L * Nat.clog 2 L ≤ L * (2 * Nat.clog 2 n + 5) :=
      Nat.mul_le_mul_left L hclogL
    have hmul_b1 : (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) ≤
        L * (12 * Nat.clog 2 n + 18) := Nat.mul_le_mul_right _ hb_sz
    have hmul_b2 : batches.length * (4 * Nat.clog 2 n + 8) ≤ L * (4 * Nat.clog 2 n + 8) :=
      Nat.mul_le_mul_right _ hb_len
    have hmul_v : vInit.length * (2 * Nat.clog 2 n + 3) ≤ P.card * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ hv_le
    have hmul_L : L * (18 * Nat.clog 2 n + 33) ≤
        (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) :=
      Nat.mul_le_mul_right _ hL_bound
    have hmul_m : P.card * (2 * Nat.clog 2 n + 3) ≤ P.card ^ 2 * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ hm_le_sq
    have hexpL : L * (2 * Nat.clog 2 n + 5) + 2 * L + L * (12 * Nat.clog 2 n + 18) +
        L * (4 * Nat.clog 2 n + 8) = L * (18 * Nat.clog 2 n + 33) := by ring
    have hexpR : (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + P.card ^ 2 * (29 * Nat.clog 2 n + 15) +
        (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) +
        P.card ^ 2 * (2 * Nat.clog 2 n + 3) ≤
        (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
        (242 * Nat.clog 2 n + 330) * P.card ^ 2 := by
      have h1' : (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
          (84 * Nat.clog 2 n + 80) * P.card ^ 2 + P.card ^ 2 * (29 * Nat.clog 2 n + 15) +
          (4 * T.colVisComplexity P + 7 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) +
          P.card ^ 2 * (2 * Nat.clog 2 n + 3) +
          (2 * Nat.clog 2 n + 4) * T.colVisComplexity P +
          (Nat.clog 2 n + 1) * P.card ^ 2 =
          (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
          (242 * Nat.clog 2 n + 330) * P.card ^ 2 := by ring
      omega
    change T.buildRayShooter.time +
      ((T.buildPrefixArcLenAux n le_rfl #[]).time +
        ((T.computeColVis rs pList).time +
          ((T.terrainBisectorCandidatesAux rs pref pList pList).time +
            ((T.sortAndGroupEvents evs cands).time +
              (T.runVorVisSweep (fun i t ↦ T.terrainDist (T.x i) t) vInit batches).time)))) ≤ _
    linarith only [h1, h2, h3, h4, h5, h6, hmul_sg, hmul_b1, hmul_b2, hmul_v, hmul_L, hmul_m,
      hexpL, hexpR]

end TerrainDist

/-! ### Part 2: Link Distance (`linkDist`) -/

section LinkDist

/-- Exact closed-form link distance from vertex `i` to any interior point `t` of edge
`(x_k, x_{k+1})`. -/
theorem linkDist_vertex_open_edge (T : Terrain n) (i : Fin n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (T.x ⟨k, by omega⟩) (T.x ⟨k + 1, hk⟩)) :
    T.linkDist (T.x i) t = if i.1 ≤ k then k - i.1 else i.1 - (k + 1) := by
  classical
  rw [T.linkDist_eq_card]
  split_ifs with hik
  · have hxi_lt : T.x i < t :=
      lt_of_le_of_lt (T.x_strictMono.monotone (show i ≤ ⟨k, by omega⟩ from hik)) ht.1
    rw [min_eq_left (le_of_lt hxi_lt), max_eq_right (le_of_lt hxi_lt)]
    have hset : (Finset.univ.filter fun v : Fin n ↦ T.x i < T.x v ∧ T.x v < t) =
        (Finset.univ.filter fun v : Fin n ↦ i.1 < v.1 ∧ v.1 ≤ k) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.x_lt_x_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra hgt
        have : T.x ⟨k + 1, hk⟩ ≤ T.x v :=
          T.x_strictMono.monotone (show (⟨k + 1, hk⟩ : Fin n) ≤ v by change k + 1 ≤ v.1; omega)
        linarith [ht.2]
      · rintro ⟨h1, h2⟩
        exact ⟨h1, lt_of_le_of_lt (T.x_strictMono.monotone
          (show v ≤ ⟨k, by omega⟩ from h2)) ht.1⟩
    rw [hset]
    have hcard : (Finset.univ.filter fun v : Fin n ↦ i.1 < v.1 ∧ v.1 ≤ k).card =
        (Finset.Ioc i.1 k).card := by
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Ioc.mpr hv
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hcard, Nat.card_Ioc]
  · have hgt : k + 1 ≤ i.1 := by omega
    have ht_lt : t < T.x i :=
      lt_of_lt_of_le ht.2 (T.x_strictMono.monotone (show (⟨k + 1, hk⟩ : Fin n) ≤ i from hgt))
    rw [min_eq_right (le_of_lt ht_lt), max_eq_left (le_of_lt ht_lt)]
    have hset : (Finset.univ.filter fun v : Fin n ↦ t < T.x v ∧ T.x v < T.x i) =
        (Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ v.1 ∧ v.1 < i.1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.x_lt_x_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hlt
        have : T.x v ≤ T.x ⟨k, by omega⟩ :=
          T.x_strictMono.monotone (show v ≤ ⟨k, by omega⟩ by change v.1 ≤ k; omega)
        linarith [ht.1]
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_lt_of_le ht.2 (T.x_strictMono.monotone
          (show (⟨k + 1, hk⟩ : Fin n) ≤ v from h1)), h2⟩
    rw [hset]
    have hcard : (Finset.univ.filter fun v : Fin n ↦ k + 1 ≤ v.1 ∧ v.1 < i.1).card =
        (Finset.Ico (k + 1) i.1).card := by
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Ico.mpr hv
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hcard, Nat.card_Ico]

/-- Exact closed-form link distance from vertex `i` to vertex `m`. -/
theorem linkDist_vertex_vertex (T : Terrain n) (i m : Fin n) :
    T.linkDist (T.x i) (T.x m) =
      if i.1 < m.1 then m.1 - i.1 - 1 else if m.1 < i.1 then i.1 - m.1 - 1 else 0 := by
  classical
  split_ifs with h1 h2
  · rw [T.linkDist_eq_card]
    have hlt : T.x i < T.x m := T.x_strictMono h1
    rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    have hcard : (Finset.univ.filter fun v : Fin n ↦ T.x i < T.x v ∧ T.x v < T.x m).card =
        (Finset.Ioo i.1 m.1).card := by
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.x_lt_x_iff] at hv
        exact Finset.mem_Ioo.mpr hv
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ioo.mp hr
        exact ⟨⟨r, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.x_lt_x_iff.mpr hr1, T.x_lt_x_iff.mpr hr2⟩,
          rfl⟩
    rw [hcard, Nat.card_Ioo]
  · rw [T.linkDist_eq_card]
    have hlt : T.x m < T.x i := T.x_strictMono h2
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    have hcard : (Finset.univ.filter fun v : Fin n ↦ T.x m < T.x v ∧ T.x v < T.x i).card =
        (Finset.Ioo m.1 i.1).card := by
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.x_lt_x_iff] at hv
        exact Finset.mem_Ioo.mpr hv
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ioo.mp hr
        exact ⟨⟨r, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.x_lt_x_iff.mpr hr1, T.x_lt_x_iff.mpr hr2⟩,
          rfl⟩
    rw [hcard, Nat.card_Ioo]
  · have heq : i = m := Fin.ext (by omega)
    subst heq; exact T.linkDist_self (T.x i)

/-- Link distance bisector candidates for pair `(i, j)` in `O(1)` time (`main.tex:677`):
* If `i < j` and `(i + j) % 2 = 0`: emit the unique equidistant vertex `x_{(i+j)/2}`.
* If `i < j` and `(i + j) % 2 = 1`: emit BOTH endpoints `x_{(i+j)/2}` and `x_{(i+j)/2 + 1}` of
  the equidistant open edge, enabling exact 1D tie-border detection via `queryStrictMinM`.
Notice we emit `≤ 2` candidates per unordered pair `(i < j)`, hence `≤ m^2` total across all
ordered pairs `(i, j) ∈ P × P`! -/
noncomputable def linkBisectorPair (T : Terrain n) (i j : Fin n) :
    TimeM ℕ (List (ℝ × Fin n × Fin n)) :=
  TimeM.tick 1 >>= fun _ ↦
    if hij : i.1 < j.1 then
      let m := (i.1 + j.1) / 2
      if (i.1 + j.1) % 2 = 0 then
        pure [(T.x ⟨m, by omega⟩, i, j)]
      else
        pure [(T.x ⟨m, by omega⟩, i, j), (T.x ⟨m + 1, by omega⟩, i, j)]
    else pure []

/-- Generate link-distance bisector candidates pairing viewpoint `i` with every `j ∈ js`. -/
noncomputable def linkBisectorPairsWith (T : Terrain n) (i : Fin n) :
    List (Fin n) → TimeM ℕ (List (ℝ × Fin n × Fin n))
  | [] => pure []
  | j :: rest =>
      T.linkBisectorPair i j >>= fun c₁ ↦
        T.linkBisectorPairsWith i rest >>= fun c₂ ↦
          pure (c₁ ++ c₂)

/-- Accumulate link-distance bisector candidates for all pairs `(i, j)` with `i ∈ is`. -/
noncomputable def linkBisectorCandidatesAux (T : Terrain n) (allP : List (Fin n)) :
    List (Fin n) → TimeM ℕ (List (ℝ × Fin n × Fin n))
  | [] => pure []
  | i :: rest =>
      T.linkBisectorPairsWith i allP >>= fun c₁ ↦
        T.linkBisectorCandidatesAux allP rest >>= fun c₂ ↦
          pure (c₁ ++ c₂)

/-- Generate all link-distance bisector candidates for `pList` in `O(m^2)` time. -/
noncomputable def linkBisectorCandidates (T : Terrain n) (pList : List (Fin n)) :
    TimeM ℕ (List (ℝ × Fin n × Fin n)) :=
  T.linkBisectorCandidatesAux pList pList

private theorem linkBisectorPairsWith_spec (T : Terrain n) (i : Fin n) (js : List (Fin n)) :
    let res := T.linkBisectorPairsWith i js
    res.time ≤ js.length ∧
    res.ret.length ≤ 2 * js.length ∧
    ∀ j ∈ js, ∀ (hij : i < j),
      (T.x ⟨(i.1 + j.1) / 2, by have : i.1 < j.1 := hij; omega⟩, i, j) ∈ res.ret ∧
      ((i.1 + j.1) % 2 = 1 →
        (T.x ⟨(i.1 + j.1) / 2 + 1, by have : i.1 < j.1 := hij; omega⟩, i, j) ∈ res.ret) := by
  induction js with
  | nil => simp [linkBisectorPairsWith]
  | cons j rest ih =>
    dsimp only at ih
    unfold linkBisectorPairsWith linkBisectorPair
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      List.length_cons, List.length_append, List.mem_append, List.mem_cons]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> simp only [TimeM.time_pure] <;> omega
    · split_ifs <;> simp only [TimeM.ret_pure, List.length_cons, List.length_nil] <;> omega
    · intro j' hj' hij
      rcases hj' with rfl | hmem
      · have hlt : i.1 < j'.1 := hij
        simp only [hlt, ↓reduceDIte]
        split_ifs with hev
        · exact ⟨Or.inl (by simp [TimeM.ret_pure]), fun h ↦ by omega⟩
        · exact ⟨Or.inl (by simp [TimeM.ret_pure]), fun _ ↦ Or.inl (by simp [TimeM.ret_pure])⟩
      · exact ⟨Or.inr (ih.2.2 j' hmem hij).1, fun h ↦ Or.inr ((ih.2.2 j' hmem hij).2 h)⟩

private theorem linkBisectorCandidatesAux_spec (T : Terrain n) (allP is : List (Fin n)) :
    let res := T.linkBisectorCandidatesAux allP is
    res.time ≤ is.length * allP.length ∧
    res.ret.length ≤ 2 * is.length * allP.length ∧
    ∀ i ∈ is, ∀ j ∈ allP, ∀ (hij : i < j),
      (T.x ⟨(i.1 + j.1) / 2, by have : i.1 < j.1 := hij; omega⟩, i, j) ∈ res.ret ∧
      ((i.1 + j.1) % 2 = 1 →
        (T.x ⟨(i.1 + j.1) / 2 + 1, by have : i.1 < j.1 := hij; omega⟩, i, j) ∈ res.ret) := by
  induction is with
  | nil => simp [linkBisectorCandidatesAux]
  | cons i rest ih =>
    have hp := T.linkBisectorPairsWith_spec i allP
    dsimp only at hp ih
    unfold linkBisectorCandidatesAux
    simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      List.length_cons, List.length_append, List.mem_append, List.mem_cons]
    refine ⟨by have h1 := hp.1; have h2 := ih.1; nlinarith,
      by have h1 := hp.2.1; have h2 := ih.2.1; nlinarith,
      fun i' hi' j hj hij ↦ ?_⟩
    rcases hi' with rfl | hmem
    · exact ⟨Or.inl (hp.2.2 j hj hij).1, fun h ↦ Or.inl ((hp.2.2 j hj hij).2 h)⟩
    · exact ⟨Or.inr (ih.2.2 i' hmem j hj hij).1, fun h ↦ Or.inr ((ih.2.2 i' hmem j hj hij).2 h)⟩

/-- Helper: characterize the exact sign of `(linkDist i t : ℝ) - (linkDist j t : ℝ)` for `i < j`
as a function of `t` relative to `m = (i + j) / 2`. -/
private theorem linkDist_compare_of_lt (T : Terrain n) {i j : Fin n} (hij : i < j) {t : ℝ}
    (ht : t ∈ T.domain) :
    let m : ℕ := (i.1 + j.1) / 2
    ((i.1 + j.1) % 2 = 0 →
      (t < T.x ⟨m, by omega⟩ → T.linkDist (T.x i) t < T.linkDist (T.x j) t) ∧
      (T.x ⟨m, by omega⟩ < t → T.linkDist (T.x j) t < T.linkDist (T.x i) t)) ∧
    ((i.1 + j.1) % 2 = 1 →
      (t < T.x ⟨m, by omega⟩ → T.linkDist (T.x i) t < T.linkDist (T.x j) t) ∧
      (t ∈ Set.Ioo (T.x ⟨m, by omega⟩) (T.x ⟨m + 1, by omega⟩) →
        T.linkDist (T.x i) t = T.linkDist (T.x j) t) ∧
      (T.x ⟨m + 1, by omega⟩ < t → T.linkDist (T.x j) t < T.linkDist (T.x i) t)) := by
  intro m
  have hvertex : ∀ v : Fin n,
      ((i.1 + j.1) % 2 = 0 →
        (T.x v < T.x ⟨m, by omega⟩ → T.linkDist (T.x i) (T.x v) < T.linkDist (T.x j) (T.x v)) ∧
        (T.x ⟨m, by omega⟩ < T.x v → T.linkDist (T.x j) (T.x v) < T.linkDist (T.x i) (T.x v))) ∧
      ((i.1 + j.1) % 2 = 1 →
        (T.x v < T.x ⟨m, by omega⟩ → T.linkDist (T.x i) (T.x v) < T.linkDist (T.x j) (T.x v)) ∧
        (T.x ⟨m + 1, by omega⟩ < T.x v →
          T.linkDist (T.x j) (T.x v) < T.linkDist (T.x i) (T.x v))) := by
    intro v
    rw [T.linkDist_vertex_vertex i v, T.linkDist_vertex_vertex j v]
    have hlt_iff := @Terrain.x_lt_x_iff n T
    have hm_def : m = (i.1 + j.1) / 2 := rfl
    have hij' : i.1 < j.1 := hij
    constructor
    · intro hev
      constructor <;> intro h <;> rw [hlt_iff, Fin.lt_def] at h <;> dsimp only at h <;>
        split_ifs <;> omega
    · intro hodd
      constructor <;> intro h <;> rw [hlt_iff, Fin.lt_def] at h <;> dsimp only at h <;>
        split_ifs <;> omega
  by_cases hv : ∃ v : Fin n, T.x v = t
  · obtain ⟨v, rfl⟩ := hv
    have hv' := hvertex v
    refine ⟨hv'.1, fun hodd ↦ ⟨(hv'.2 hodd).1, fun hmem ↦ ?_, (hv'.2 hodd).2⟩⟩
    have h1 : m < v.1 := T.x_lt_x_iff.mp hmem.1
    have h2 : v.1 < m + 1 := T.x_lt_x_iff.mp hmem.2
    omega
  · obtain ⟨k, hlo, hhi⟩ := T.exists_edge_of_mem_domain ht
    have hk : k.1 + 1 < n := by have := T.hn; omega
    have ht_oo : t ∈ Set.Ioo (T.x ⟨k.1, by omega⟩) (T.x ⟨k.1 + 1, hk⟩) :=
      ⟨lt_of_le_of_ne hlo fun h ↦ hv ⟨⟨k.1, by omega⟩, h⟩,
       lt_of_le_of_ne hhi fun h ↦ hv ⟨⟨k.1 + 1, hk⟩, h.symm⟩⟩
    rw [T.linkDist_vertex_open_edge i hk ht_oo, T.linkDist_vertex_open_edge j hk ht_oo]
    constructor
    · intro hev
      constructor
      · intro hlt
        have hk_lt : k.1 < m := by
          by_contra hge
          have : T.x ⟨m, by omega⟩ ≤ T.x ⟨k.1, by omega⟩ :=
            T.x_strictMono.monotone (show (⟨m, by omega⟩ : Fin n) ≤ ⟨k.1, by omega⟩ by
              change m ≤ k.1; omega)
          linarith [ht_oo.1]
        split_ifs <;> omega
      · intro hgt
        have hk_ge : m ≤ k.1 := by
          by_contra hlt
          have : T.x ⟨k.1 + 1, hk⟩ ≤ T.x ⟨m, by omega⟩ :=
            T.x_strictMono.monotone (show (⟨k.1 + 1, hk⟩ : Fin n) ≤ ⟨m, by omega⟩ by
              change k.1 + 1 ≤ m; omega)
          linarith [ht_oo.2]
        split_ifs <;> omega
    · intro hodd
      refine ⟨?_, ?_, ?_⟩
      · intro hle
        have hk_lt : k.1 < m := by
          by_contra hge
          have : T.x ⟨m, by omega⟩ ≤ T.x ⟨k.1, by omega⟩ :=
            T.x_strictMono.monotone (show (⟨m, by omega⟩ : Fin n) ≤ ⟨k.1, by omega⟩ by
              change m ≤ k.1; omega)
          linarith [ht_oo.1]
        split_ifs <;> omega
      · intro hmem
        have hk_eq : k.1 = m := by
          have h1 : k.1 < m + 1 := by
            by_contra hge
            have : T.x ⟨m + 1, by omega⟩ ≤ T.x ⟨k.1, by omega⟩ :=
              T.x_strictMono.monotone (show (⟨m + 1, by omega⟩ : Fin n) ≤ ⟨k.1, by omega⟩ by
                change m + 1 ≤ k.1; omega)
            linarith [ht_oo.1, hmem.2]
          have h2 : m ≤ k.1 := by
            by_contra hlt
            have : T.x ⟨k.1 + 1, hk⟩ ≤ T.x ⟨m, by omega⟩ :=
              T.x_strictMono.monotone (show (⟨k.1 + 1, hk⟩ : Fin n) ≤ ⟨m, by omega⟩ by
                change k.1 + 1 ≤ m; omega)
            linarith [ht_oo.2, hmem.1]
          omega
        split_ifs <;> omega
      · intro hge
        have hk_ge : m + 1 ≤ k.1 := by
          by_contra hlt
          have : T.x ⟨k.1 + 1, hk⟩ ≤ T.x ⟨m + 1, by omega⟩ :=
            T.x_strictMono.monotone (show (⟨k.1 + 1, hk⟩ : Fin n) ≤ ⟨m + 1, by omega⟩ by
              change k.1 + 1 ≤ m + 1; omega)
          linarith [ht_oo.2]
        split_ifs <;> omega

/-- `MetricBatchValid` for link distance `d i t = (T.linkDist (T.x i) t : ℝ)` from
`linkBisectorCandidates`. Notice that on odd-parity pairs `(i, j)`, emitting BOTH endpoints
`x_m` and `x_{m+1}` makes `(x_m, x_{m+1})` an event-free open interval on which `d i t = d j t`
identically, and `queryStrictMinM` outputs `none` (1D tie border) whenever they tie for minimum! -/
private theorem metricBatchValid_linkDist (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let cc := (T.computeColVis rs pList).ret
    let cands := (T.linkBisectorCandidates pList).ret
    let batches := (T.sortAndGroupEvents cc.2 cands).ret
    T.MetricBatchValid pList.toFinset (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) batches := by
  set P := pList.toFinset
  set d : Fin n → ℝ → ℝ := fun i t ↦ (T.linkDist (T.x i) t : ℝ)
  have hbc := T.linkBisectorCandidatesAux_spec pList pList
  dsimp only at hbc
  set cands := (T.linkBisectorCandidates pList).ret
  have hsg := T.sortAndGroupEvents_spec (T.computeColVis rs pList).ret.2 cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents (T.computeColVis rs pList).ret.2 cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs pList hnodup cands
  dsimp only at hbv
  have hxm_in : ∀ i ∈ P, ∀ j ∈ P, ∀ (hij : i < j),
      let m := (i.1 + j.1) / 2
      (T.x ⟨m, by have : i.1 < j.1 := hij; omega⟩ ∈ T.openDomain →
        ∃ b ∈ batches, b.q = T.x ⟨m, by have : i.1 < j.1 := hij; omega⟩ ∧ (i, j) ∈ b.swaps) ∧
      ((i.1 + j.1) % 2 = 1 → T.x ⟨m + 1, by have : i.1 < j.1 := hij; omega⟩ ∈ T.openDomain →
        ∃ b ∈ batches,
          b.q = T.x ⟨m + 1, by have : i.1 < j.1 := hij; omega⟩ ∧ (i, j) ∈ b.swaps) := by
    intro i hiP j hjP hij
    have hc := hbc.2.2 i (List.mem_toFinset.mp hiP) j (List.mem_toFinset.mp hjP) hij
    refine ⟨fun hopen ↦ (hsg.2.2.2.2.2.2.2 _ i j).mpr ⟨hopen, hc.1⟩,
      fun hodd hopen ↦ (hsg.2.2.2.2.2.2.2 _ i j).mpr ⟨hopen, hc.2 hodd⟩⟩
  -- Compare `d i s` vs `d j s` on any open interval `(a, b)` avoiding all `batches`!
  have hcmp_const : ∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ bt ∈ batches, bt.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, ∀ i ∈ P, ∀ j ∈ P, i < j →
        (d i s < d j s ↔ d i t < d j t) ∧ (d j s < d i s ↔ d j t < d i t) := by
    intro a b ha hab hb hno s hs t ht i hiP j hjP hij
    set m := (i.1 + j.1) / 2
    have hs_dom : s ∈ T.domain := T.mem_domain_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht_dom : t ∈ T.domain := T.mem_domain_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcmps := T.linkDist_compare_of_lt hij hs_dom
    have hcmpt := T.linkDist_compare_of_lt hij ht_dom
    have hxm_not : T.x ⟨m, by omega⟩ ∉ Set.Ioo a b := by
      intro hmem
      have hopen : T.x ⟨m, by omega⟩ ∈ T.openDomain := T.mem_openDomain_iff.mpr
        ⟨lt_of_le_of_lt ha hmem.1, lt_of_lt_of_le hmem.2 hb⟩
      obtain ⟨bt, hbt, hq, _⟩ := (hxm_in i hiP j hjP hij).1 hopen
      exact hno bt hbt (hq.symm ▸ hmem)
    rcases Nat.mod_two_eq_zero_or_one (i.1 + j.1) with hev | hodd
    · have hcase : b ≤ T.x ⟨m, by omega⟩ ∨ T.x ⟨m, by omega⟩ ≤ a := by
        by_contra h; push Not at h; exact hxm_not ⟨h.2, h.1⟩
      rcases hcase with hle | hge
      · have hs1 := (hcmps.1 hev).1 (lt_of_lt_of_le hs.2 hle)
        have ht1 := (hcmpt.1 hev).1 (lt_of_lt_of_le ht.2 hle)
        simp only [d, Nat.cast_lt]
        exact ⟨iff_of_true hs1 ht1, iff_of_false (not_lt_of_gt hs1) (not_lt_of_gt ht1)⟩
      · have hs2 := (hcmps.1 hev).2 (lt_of_le_of_lt hge hs.1)
        have ht2 := (hcmpt.1 hev).2 (lt_of_le_of_lt hge ht.1)
        simp only [d, Nat.cast_lt]
        exact ⟨iff_of_false (not_lt_of_gt hs2) (not_lt_of_gt ht2), iff_of_true hs2 ht2⟩
    · have hxm1_not : T.x ⟨m + 1, by omega⟩ ∉ Set.Ioo a b := by
        intro hmem
        have hopen : T.x ⟨m + 1, by omega⟩ ∈ T.openDomain := T.mem_openDomain_iff.mpr
          ⟨lt_of_le_of_lt ha hmem.1, lt_of_lt_of_le hmem.2 hb⟩
        obtain ⟨bt, hbt, hq, _⟩ := (hxm_in i hiP j hjP hij).2 hodd hopen
        exact hno bt hbt (hq.symm ▸ hmem)
      have hcase1 : b ≤ T.x ⟨m, by omega⟩ ∨ T.x ⟨m, by omega⟩ ≤ a := by
        by_contra h; push Not at h; exact hxm_not ⟨h.2, h.1⟩
      have hcase2 : b ≤ T.x ⟨m + 1, by omega⟩ ∨ T.x ⟨m + 1, by omega⟩ ≤ a := by
        by_contra h; push Not at h; exact hxm1_not ⟨h.2, h.1⟩
      rcases hcase1 with hle1 | hge1
      · have hs1 := (hcmps.2 hodd).1 (lt_of_lt_of_le hs.2 hle1)
        have ht1 := (hcmpt.2 hodd).1 (lt_of_lt_of_le ht.2 hle1)
        simp only [d, Nat.cast_lt]
        exact ⟨iff_of_true hs1 ht1, iff_of_false (not_lt_of_gt hs1) (not_lt_of_gt ht1)⟩
      · rcases hcase2 with hle2 | hge2
        · have hs_eq := (hcmps.2 hodd).2.1 ⟨lt_of_le_of_lt hge1 hs.1, lt_of_lt_of_le hs.2 hle2⟩
          have ht_eq := (hcmpt.2 hodd).2.1 ⟨lt_of_le_of_lt hge1 ht.1, lt_of_lt_of_le ht.2 hle2⟩
          simp only [d, hs_eq, ht_eq, lt_self_iff_false, and_self]
        · have hs2 := (hcmps.2 hodd).2.2 (lt_of_le_of_lt hge2 hs.1)
          have ht2 := (hcmpt.2 hodd).2.2 (lt_of_le_of_lt hge2 ht.1)
          simp only [d, Nat.cast_lt]
          exact ⟨iff_of_false (not_lt_of_gt hs2) (not_lt_of_gt ht2), iff_of_true hs2 ht2⟩
  constructor
  · -- Part 1: strict order constant on every event-free open interval
    intro a b ha hab hb hno s hs t ht i hi j hj hij
    have hiP := (T.mem_visibleFinset.mp hi).1
    have hjP := (T.mem_visibleFinset.mp hj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hcmp_const a b ha hab hb hno s hs t ht i hiP j hjP hlt).1
    · exact (hcmp_const a b ha hab hb hno s hs t ht j hjP i hiP hgt).2
  · -- Part 2: across batch `b`, unswapped surviving pairs preserve `distLinearOrder`!
    intro b a c hb ha hab hbc hc hnoL hnoR i hi j hj hni hnj hlt_L
    have hiP := (T.mem_visibleFinset.mp (Finset.mem_sdiff.mp hi).1).1
    have hjP := (T.mem_visibleFinset.mp (Finset.mem_sdiff.mp hj).1).1
    set tL := (a + b.q) / 2
    set tR := (b.q + c) / 2
    have htL_dom : tL ∈ T.domain := T.mem_domain_iff.mpr
      ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith⟩
    have htR_dom : tR ∈ T.domain := T.mem_domain_iff.mpr
      ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith⟩
    have hb_open := hbv.1 b hb
    have hb_uniq : ∀ b' ∈ batches, b'.q = b.q → b' = b := by
      intro b' hb' hq
      by_contra hne
      have hp := List.pairwise_iff_getElem.mp hbv.2.1
      obtain ⟨idx1, h1, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨idx2, h2, rfl⟩ := List.getElem_of_mem hb'
      rcases lt_trichotomy idx1 idx2 with hlt | rfl | hgt
      · linarith [hp idx1 idx2 h1 h2 hlt]
      · exact hne rfl
      · linarith [hp idx2 idx1 h2 h1 hgt]
    have hno_ac : ∀ (p q : Fin n), p ∈ P → q ∈ P → ∀ (hpq : p < q),
        (∀ s ∈ b.swaps, p ≠ s.1 ∧ p ≠ s.2) →
        let m := (p.1 + q.1) / 2
        T.x ⟨m, by have : p.1 < q.1 := hpq; omega⟩ ∉ Set.Ioo a c ∧
          ((p.1 + q.1) % 2 = 1 →
            T.x ⟨m + 1, by have : p.1 < q.1 := hpq; omega⟩ ∉ Set.Ioo a c) := by
      intro p q hpP hqP hpq hnp
      set m := (p.1 + q.1) / 2
      constructor
      · intro hmem
        have hopen : T.x ⟨m, by omega⟩ ∈ T.openDomain := T.mem_openDomain_iff.mpr
          ⟨lt_of_le_of_lt ha hmem.1, lt_of_lt_of_le hmem.2 hc⟩
        obtain ⟨b', hb', hq', hsw⟩ := (hxm_in p hpP q hqP hpq).1 hopen
        rcases lt_trichotomy b'.q b.q with hlt | heq | hgt
        · exact hnoL b' hb' ⟨hq'.symm ▸ hmem.1, hlt⟩
        · have := hb_uniq b' hb' heq; subst this; exact (hnp (p, q) hsw).1 rfl
        · exact hnoR b' hb' ⟨hgt, hq'.symm ▸ hmem.2⟩
      · intro hodd hmem
        have hopen : T.x ⟨m + 1, by omega⟩ ∈ T.openDomain := T.mem_openDomain_iff.mpr
          ⟨lt_of_le_of_lt ha hmem.1, lt_of_lt_of_le hmem.2 hc⟩
        obtain ⟨b', hb', hq', hsw⟩ := (hxm_in p hpP q hqP hpq).2 hodd hopen
        rcases lt_trichotomy b'.q b.q with hlt | heq | hgt
        · exact hnoL b' hb' ⟨hq'.symm ▸ hmem.1, hlt⟩
        · have := hb_uniq b' hb' heq; subst this; exact (hnp (p, q) hsw).1 rfl
        · exact hnoR b' hb' ⟨hgt, hq'.symm ▸ hmem.2⟩
    have htL_oo : tL ∈ Set.Ioo a c := ⟨by dsimp only [tL]; linarith, by dsimp only [tL]; linarith⟩
    have htR_oo : tR ∈ Set.Ioo a c := ⟨by dsimp only [tR]; linarith, by dsimp only [tR]; linarith⟩
    have hij : i ≠ j := fun h ↦ by
      subst h; exact @lt_irrefl (Fin n) (distLinearOrder d tL).toPreorder i hlt_L
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨hnm, hnm1⟩ := hno_ac i j hiP hjP hlt hni
      set m := (i.1 + j.1) / 2
      have hcmpL := T.linkDist_compare_of_lt hlt htL_dom
      have hcmpR := T.linkDist_compare_of_lt hlt htR_dom
      rw [distLinearOrder_lt] at hlt_L ⊢
      rcases Nat.mod_two_eq_zero_or_one (i.1 + j.1) with hev | hodd
      · have hcase : c ≤ T.x ⟨m, by omega⟩ ∨ T.x ⟨m, by omega⟩ ≤ a := by
          by_contra h; push Not at h; exact hnm ⟨h.2, h.1⟩
        rcases hcase with hle | hge
        · left; simp only [d, Nat.cast_lt]; exact (hcmpR.1 hev).1 (lt_of_lt_of_le htR_oo.2 hle)
        · have h1 := (hcmpL.1 hev).2 (lt_of_le_of_lt hge htL_oo.1)
          simp only [d, Nat.cast_lt, Nat.cast_inj] at hlt_L
          rcases hlt_L with h | ⟨h, _⟩ <;> omega
      · have hcase1 : c ≤ T.x ⟨m, by omega⟩ ∨ T.x ⟨m, by omega⟩ ≤ a := by
          by_contra h; push Not at h; exact hnm ⟨h.2, h.1⟩
        have hcase2 : c ≤ T.x ⟨m + 1, by omega⟩ ∨ T.x ⟨m + 1, by omega⟩ ≤ a := by
          by_contra h; push Not at h; exact hnm1 hodd ⟨h.2, h.1⟩
        rcases hcase1 with hle1 | hge1
        · left; simp only [d, Nat.cast_lt]
          exact (hcmpR.2 hodd).1 (lt_of_lt_of_le htR_oo.2 hle1)
        · rcases hcase2 with hle2 | hge2
          · right
            have hR_eq := (hcmpR.2 hodd).2.1 ⟨lt_of_le_of_lt hge1 htR_oo.1,
              lt_of_lt_of_le htR_oo.2 hle2⟩
            exact ⟨by simp [d, hR_eq], hlt⟩
          · have h1 := (hcmpL.2 hodd).2.2 (lt_of_le_of_lt hge2 htL_oo.1)
            simp only [d, Nat.cast_lt, Nat.cast_inj] at hlt_L
            rcases hlt_L with h | ⟨h, _⟩ <;> omega
    · obtain ⟨hnm, hnm1⟩ := hno_ac j i hjP hiP hgt hnj
      set m := (j.1 + i.1) / 2
      have hcmpL := T.linkDist_compare_of_lt hgt htL_dom
      have hcmpR := T.linkDist_compare_of_lt hgt htR_dom
      rw [distLinearOrder_lt] at hlt_L ⊢
      rcases Nat.mod_two_eq_zero_or_one (j.1 + i.1) with hev | hodd
      · have hcase : c ≤ T.x ⟨m, by omega⟩ ∨ T.x ⟨m, by omega⟩ ≤ a := by
          by_contra h; push Not at h; exact hnm ⟨h.2, h.1⟩
        rcases hcase with hle | hge
        · have h1 := (hcmpL.1 hev).1 (lt_of_lt_of_le htL_oo.2 hle)
          simp only [d, Nat.cast_lt, Nat.cast_inj] at hlt_L
          rcases hlt_L with h | ⟨h, _⟩ <;> omega
        · left; simp only [d, Nat.cast_lt]; exact (hcmpR.1 hev).2 (lt_of_le_of_lt hge htR_oo.1)
      · have hcase1 : c ≤ T.x ⟨m, by omega⟩ ∨ T.x ⟨m, by omega⟩ ≤ a := by
          by_contra h; push Not at h; exact hnm ⟨h.2, h.1⟩
        have hcase2 : c ≤ T.x ⟨m + 1, by omega⟩ ∨ T.x ⟨m + 1, by omega⟩ ≤ a := by
          by_contra h; push Not at h; exact hnm1 hodd ⟨h.2, h.1⟩
        rcases hcase1 with hle1 | hge1
        · have h1 := (hcmpL.2 hodd).1 (lt_of_lt_of_le htL_oo.2 hle1)
          simp only [d, Nat.cast_lt, Nat.cast_inj] at hlt_L
          rcases hlt_L with h | ⟨h, _⟩ <;> omega
        · rcases hcase2 with hle2 | hge2
          · have hL_eq :=
            (hcmpL.2 hodd).2.1 ⟨lt_of_le_of_lt hge1 htL_oo.1, lt_of_lt_of_le htL_oo.2 hle2⟩
            simp only [d, hL_eq, lt_self_iff_false, true_and, false_or] at hlt_L
            exact absurd hlt_L (not_lt_of_gt hgt)
          · left; simp only [d, Nat.cast_lt]
            exact (hcmpR.2 hodd).2.2 (lt_of_le_of_lt hge2 htR_oo.1)

/-- Complete algorithm constructing the Voronoi visibility map with respect to link distance
(`arXiv:2301.05049`, Section 4.2, allowing 1D tie borders per `main.tex:677`). -/
noncomputable def computeLinkDistVorVis (T : Terrain n) (pList : List (Fin n)) :
    TimeM ℕ (List (ℝ × ℝ × Option (Fin n))) :=
  T.buildRayShooter >>= fun rs ↦
    T.computeColVis rs pList >>= fun (vInit, evs) ↦
      T.linkBisectorCandidates pList >>= fun cands ↦
        T.sortAndGroupEvents evs cands >>= fun batches ↦
          T.runVorVisSweep (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) vInit batches

/-- **Theorem 4 (link distance)** (`main.tex:681-683`): The Voronoi visibility map with respect to
`linkDist` can be constructed in `O(n + (m^2 + k_c) log n)` time and `O(n + m^2 + k_c)` space. -/
theorem theorem_linkDist_vorVis_algorithm (T : Terrain n) (pList : List (Fin n))
    (hnodup : pList.Nodup) (hntc : T.NoThreeCollinear) :
    let P := pList.toFinset
    let res := T.computeLinkDistVorVis pList
    IsContiguousDecomp T.xMin T.xMax res.ret ∧
    (∀ seg ∈ res.ret, ∀ t ∈ Set.Ioo seg.1 seg.2.1,
      T.metricVorVisOwner P (fun i u ↦ (T.linkDist (T.x i) u : ℝ)) t = seg.2.2) ∧
    res.ret.length ≤ 4 * T.colVisComplexity P + 8 * P.card ^ 2 + 1 ∧
    res.time ≤ 4814 * n +
      (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
      (230 * Nat.clog 2 n + 348) * P.card ^ 2 + (4 * Nat.clog 2 n + 20) := by
  set P := pList.toFinset
  have hP_card : P.card = pList.length := List.toFinset_card_of_nodup hnodup
  have hP_le_n : P.card ≤ n := by
    have := Finset.card_le_univ P; simpa [Fintype.card_fin] using this
  have hm_le_sq : P.card ≤ P.card ^ 2 := Nat.le_self_pow (by decide) P.card
  have hrs := T.buildRayShooter_spec
  set rs := T.buildRayShooter.ret
  have hcc := T.computeColVis_spec hntc hrs.2 pList hnodup
  dsimp only at hcc
  set vInit := (T.computeColVis rs pList).ret.1
  set evs := (T.computeColVis rs pList).ret.2
  have hbc := T.linkBisectorCandidatesAux_spec pList pList
  dsimp only at hbc
  set cands := (T.linkBisectorCandidates pList).ret
  have hsg := T.sortAndGroupEvents_spec evs cands
  dsimp only at hsg
  set batches := (T.sortAndGroupEvents evs cands).ret
  have hbv := T.batchVisValid_of_colVis hntc hrs.2 pList hnodup cands
  dsimp only at hbv
  have hmv := T.metricBatchValid_linkDist hntc hrs.2 pList hnodup
  dsimp only at hmv
  have hsw := T.runVorVisSweep_spec P (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) vInit batches hbv hmv
  dsimp only at hsw
  set L := evs.length + cands.length
  have hL_bound : L ≤ 4 * T.colVisComplexity P + 8 * P.card ^ 2 := by
    have h1 : evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 := hcc.2.2.1
    have h2 : cands.length ≤ 2 * P.card ^ 2 := by
      have := hbc.2.1; rw [← hP_card, mul_assoc, ← sq] at this; exact this
    dsimp only [L]; omega
  have hkc_le : T.colVisComplexity P ≤ 2 * n ^ 2 := by
    have h1 := T.colVisComplexity_le_sq P
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have hmul : P.card * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hP_le_n
    omega
  have hL_sq : L ≤ 16 * n ^ 2 := by
    have hm2 : P.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hP_le_n 2
    omega
  have hclogL : Nat.clog 2 L ≤ 2 * Nat.clog 2 n + 5 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have hsq : n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 n) := by
      rw [two_mul, Nat.pow_add, sq]; exact Nat.mul_le_mul hpow hpow
    rw [Nat.pow_add]
    have h25 : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [h25]
    nlinarith only [hL_sq, hsq]
  unfold computeLinkDistVorVis linkBisectorCandidates
  simp only [TimeM.time_bind, TimeM.ret_bind]
  refine ⟨hsw.2.2.1, hsw.2.2.2, ?_, ?_⟩
  · have h1 : (T.runVorVisSweep (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) vInit batches).ret.length ≤
        batches.length + 1 := le_of_eq hsw.2.1
    have h2 : batches.length ≤ L := hsg.2.1
    change (T.runVorVisSweep (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) vInit batches).ret.length ≤ _
    omega
  · have h1 : T.buildRayShooter.time ≤ 2400 * n := hrs.1
    have h2 : (T.computeColVis rs pList).time ≤ 2414 * n +
        (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 := hcc.1
    have h3 : (T.linkBisectorCandidatesAux pList pList).time ≤ P.card ^ 2 := by
      have := hbc.1; rw [← hP_card, ← sq] at this; exact this
    have h4 : (T.sortAndGroupEvents evs cands).time ≤ L * Nat.clog 2 L + 2 * L + 2 := hsg.1
    have h5 : (T.runVorVisSweep (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) vInit batches).time ≤
        vInit.length * (2 * Nat.clog 2 n + 3) +
          (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) +
          batches.length * (4 * Nat.clog 2 n + 8) + (4 * Nat.clog 2 n + 8) := hsw.1
    have hv_le : vInit.length ≤ P.card := hcc.2.1
    have hb_len : batches.length ≤ L := hsg.2.1
    have hb_sz : (batches.map EventBatch.size).sum ≤ L := hsg.2.2.1
    have hmul_sg : L * Nat.clog 2 L ≤ L * (2 * Nat.clog 2 n + 5) :=
      Nat.mul_le_mul_left L hclogL
    have hmul_b1 : (batches.map EventBatch.size).sum * (12 * Nat.clog 2 n + 18) ≤
        L * (12 * Nat.clog 2 n + 18) := Nat.mul_le_mul_right _ hb_sz
    have hmul_b2 : batches.length * (4 * Nat.clog 2 n + 8) ≤ L * (4 * Nat.clog 2 n + 8) :=
      Nat.mul_le_mul_right _ hb_len
    have hmul_v : vInit.length * (2 * Nat.clog 2 n + 3) ≤ P.card * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ hv_le
    have hmul_L : L * (18 * Nat.clog 2 n + 33) ≤
        (4 * T.colVisComplexity P + 8 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) :=
      Nat.mul_le_mul_right _ hL_bound
    have hmul_m : P.card * (2 * Nat.clog 2 n + 3) ≤ P.card ^ 2 * (2 * Nat.clog 2 n + 3) :=
      Nat.mul_le_mul_right _ hm_le_sq
    have hexpL : L * (2 * Nat.clog 2 n + 5) + 2 * L + L * (12 * Nat.clog 2 n + 18) +
        L * (4 * Nat.clog 2 n + 8) = L * (18 * Nat.clog 2 n + 33) := by ring
    have hexpR : (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
        (84 * Nat.clog 2 n + 80) * P.card ^ 2 + P.card ^ 2 +
        (4 * T.colVisComplexity P + 8 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) +
        P.card ^ 2 * (2 * Nat.clog 2 n + 3) ≤
        (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
        (230 * Nat.clog 2 n + 348) * P.card ^ 2 := by
      have h1' : (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
          (84 * Nat.clog 2 n + 80) * P.card ^ 2 + P.card ^ 2 +
          (4 * T.colVisComplexity P + 8 * P.card ^ 2) * (18 * Nat.clog 2 n + 33) +
          P.card ^ 2 * (2 * Nat.clog 2 n + 3) +
          (2 * Nat.clog 2 n + 4) * T.colVisComplexity P =
          (112 * Nat.clog 2 n + 170) * T.colVisComplexity P +
          (230 * Nat.clog 2 n + 348) * P.card ^ 2 := by ring
      omega
    change T.buildRayShooter.time +
      ((T.computeColVis rs pList).time +
        ((T.linkBisectorCandidatesAux pList pList).time +
          ((T.sortAndGroupEvents evs cands).time +
            (T.runVorVisSweep (fun i t ↦ (T.linkDist (T.x i) t : ℝ)) vInit batches).time))) ≤ _
    linarith only [h1, h2, h3, h4, h5, hmul_sg, hmul_b1, hmul_b2, hmul_v, hmul_L, hmul_m,
      hexpL, hexpR]

end LinkDist

end Terrain

end Papers.arxiv_2301_05049

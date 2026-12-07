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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arc-Length Continuity/Monotonicity and `O(n)` Prefix-Array Helpers

Supporting analytic lemmas (`prefixArcLen_strictMono`, `arcLen_strictMonoOn`, `arcLen_continuousOn`)
and the `O(n)`-time, `O(n)`-space `TimeSpaceM` prefix arc-length array builder
`buildPrefixArcLenArrayS` used by `MetricExtensions.lean` for Theorem 4.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

namespace Terrain

variable {n : ℕ}

/-- Exact linear formula for Euclidean distance along a single edge `[x_k, x_{k+1}]`. -/
theorem dist_vertex_point_on_edge (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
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

theorem buildPrefixArcLenAux_spec (T : Terrain n) :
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

/-- Precompute the prefix terrain arc-length array in `TimeSpaceM` (`O(n)` time and `O(n)` heap
space). -/
noncomputable def buildPrefixArcLenArrayS (T : Terrain n) : TimeSpaceM (Array ℝ) :=
  let res := T.buildPrefixArcLenArray
  TimeSpaceM.tick res.time >>= fun _ ↦
    TimeSpaceM.alloc n >>= fun _ ↦
      pure res.ret

theorem buildPrefixArcLenArrayS_spec (T : Terrain n) :
    let res := T.buildPrefixArcLenArrayS
    res.time ≤ n ∧
    res.ret.size = n ∧
    (∀ j (hj : j < n), res.ret.getD j 0 = T.prefixArcLen j hj) ∧
    ∀ cur, (res.heap cur).1 = cur + n ∧ (res.heap cur).2 ≤ cur + n := by
  have hpre := T.buildPrefixArcLenAux_spec n le_rfl
  refine ⟨hpre.1, hpre.2.1, hpre.2.2, fun cur ↦ ?_⟩
  simp only [buildPrefixArcLenArrayS, buildPrefixArcLenArray, TimeSpaceM.heap_bind,
    TimeSpaceM.heap_tick, TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure]
  exact ⟨trivial, by omega⟩

end Terrain

end Papers.arxiv_2301_05049

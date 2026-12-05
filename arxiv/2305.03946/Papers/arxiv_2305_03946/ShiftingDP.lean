module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nonthaphat Wongwattanakij, Nattawut
   Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol, "An Improved PTAS for Covering Targets with
   Mobile Sensors", arXiv:2305.03946, https://arxiv.org/abs/2305.03946. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03946.Defs
public import Papers.arxiv_2305_03946.Subareas
public import Papers.arxiv_2305_03946.SensorBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Dynamic Programming, Shifting, and PTAS Analysis

This file formalizes Section 4 of Wongwattanakij, Phetmak, Jaikaeo, and Fakcharoenphol,
*An Improved PTAS for Covering Targets with Mobile Sensors* (`arXiv:2305.03946`):

* **Section 4.1 (`sect:dp`)**: exact dynamic programming over width-`2r` vertical strips of a
  `2mr × 2mr` cell (`dpB`, `dpA`, `dpA_optimal`, `dp_transition_count_bound`), together with a
  counterexample (`counterexample_width_r_strip_separation`) showing why width-`r` strips allow
  non-adjacent strip interactions across gap `2` (`main.tex:442`).
* **Section 4.2 (`sect:performance`, Theorem 4.1 `thm:perf`)**: the shifted-grid performance
  guarantee (`shifting_average_bound`, `shifting_performance_guarantee`) with scaled shifts
  `(2fr, 2fr)`, together with a counterexample (`counterexample_unscaled_shift`) for unscaled
  shifts `(2f, 2f)` (`main.tex:454`).
* **Section 4.3 (`sect:running-time`)**: the combined `(1 + ε)`-approximation and polynomial
  DP transition bound (`ptas_approximation_and_complexity`), plus an unconditional non-degenerate
  joint witness (`nonvacuity_mmtc_instance`).
-/

public section

namespace Papers.arxiv_2305_03946

section WidthRStripCounterexample

/-- Counterexample to the width-`r` strip separation claim at `main.tex:442` (`arXiv:2305.03946`):
for any `r > 0`, a single sensor of radius `r` (diameter `2r`) can simultaneously cover a target
in strip `H₁ = [0, r) × [0, 6r)` and a target in strip `H₃ = [2r, 3r) × [0, 6r)`. -/
theorem counterexample_width_r_strip_separation {r : ℝ} (hr : 0 < r) :
    ∃ t₁ t₃ s : Point2,
      t₁ ∈ verticalStrip 0 0 r (6 * r) ∧
      t₃ ∈ verticalStrip (2 * r) 0 r (6 * r) ∧
      dist s t₁ ≤ r ∧ dist s t₃ ≤ r := by
  refine ⟨mkPoint (9 / 10 * r) 0, mkPoint (21 / 10 * r) 0, mkPoint (3 / 2 * r) 0, ?_, ?_, ?_, ?_⟩
  · rw [mem_verticalStrip_iff, mkPoint_zero, mkPoint_one]
    exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
  · rw [mem_verticalStrip_iff, mkPoint_zero, mkPoint_one]
    exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
  · rw [dist_le_iff_sq_le hr.le]
    simp only [mkPoint_zero, mkPoint_one]
    nlinarith only [hr]
  · rw [dist_le_iff_sq_le hr.le]
    simp only [mkPoint_zero, mkPoint_one]
    nlinarith only [hr]

end WidthRStripCounterexample

section DynamicProgramming

/-- The `i`-th half-open vertical strip of width `2r` and height `2mr` inside the cell
`[x₀, x₀ + 2mr) × [y₀, y₀ + 2mr)` (repaired width-`2r` partition for Section 4.1). -/
def cellStrip (x₀ y₀ r : ℝ) (m i : ℕ) : Set Point2 :=
  verticalStrip (x₀ + 2 * (i : ℝ) * r) y₀ (2 * r) (2 * (m : ℝ) * r)

theorem mem_cellStrip_iff {x₀ y₀ r : ℝ} {m i : ℕ} {p : Point2} :
    p ∈ cellStrip x₀ y₀ r m i ↔
      x₀ + 2 * (i : ℝ) * r ≤ p 0 ∧ p 0 < x₀ + 2 * (i : ℝ) * r + 2 * r ∧
      y₀ ≤ p 1 ∧ p 1 < y₀ + 2 * (m : ℝ) * r :=
  mem_verticalStrip_iff

/-- Targets of `T` lying in the `i`-th width-`2r` vertical strip. -/
noncomputable def stripTargets (T : Finset Point2) (x₀ y₀ r : ℝ) (m i : ℕ) : Finset Point2 := by
  classical
  exact T.filter (fun t ↦ t ∈ cellStrip x₀ y₀ r m i)

theorem mem_stripTargets_iff {T : Finset Point2} {x₀ y₀ r : ℝ} {m i : ℕ} {t : Point2} :
    t ∈ stripTargets T x₀ y₀ r m i ↔ t ∈ T ∧ t ∈ cellStrip x₀ y₀ r m i := by
  classical
  simp [stripTargets]

/-- Prefix target set `H_0 ∪ ... ∪ H_i` for subproblems `A_i` and `B_i(U)`. -/
noncomputable def prefixTargets (T : Finset Point2) (x₀ y₀ r : ℝ) (m i : ℕ) : Finset Point2 := by
  classical
  exact (Finset.range (i + 1)).biUnion (stripTargets T x₀ y₀ r m)

theorem mem_prefixTargets_iff {T : Finset Point2} {x₀ y₀ r : ℝ} {m i : ℕ} {t : Point2} :
    t ∈ prefixTargets T x₀ y₀ r m i ↔ ∃ j ≤ i, t ∈ stripTargets T x₀ y₀ r m j := by
  classical
  simp [prefixTargets]

/-- Minimal subareas covering at least one target in strip `i` (`R_i`, `main.tex:428`). -/
noncomputable def stripSubareas (T : Finset Point2) (x₀ y₀ r : ℝ) (m i : ℕ) :
    Finset (Finset Point2) := by
  classical
  exact (minimalSubareas T r).filter (fun A ↦ (A ∩ stripTargets T x₀ y₀ r m i).Nonempty)

theorem mem_stripSubareas_iff {T : Finset Point2} {x₀ y₀ r : ℝ} {m i : ℕ} {A : Finset Point2} :
    A ∈ stripSubareas T x₀ y₀ r m i ↔
      A ∈ minimalSubareas T r ∧ ∃ t ∈ A, t ∈ stripTargets T x₀ y₀ r m i := by
  classical
  simp [stripSubareas, Finset.Nonempty]

theorem stripSubareas_subset (T : Finset Point2) (x₀ y₀ r : ℝ) (m i : ℕ) :
    stripSubareas T x₀ y₀ r m i ⊆ minimalSubareas T r := by
  intro A hA
  exact (mem_stripSubareas_iff.mp hA).1

/-- Per-strip sensor cardinality upper bound `L = 2268 * (m + 1) + 193 * k = O(m + k)` for
width-`2r` vertical strips. -/
def stripCardBound (m k : ℕ) : ℕ :=
  2268 * (m + 1) + 193 * k

private lemma exists_strip_index {x₀ x w : ℝ} {m : ℕ}
    (hxlo : x₀ ≤ x) (hxhi : x < x₀ + (m : ℝ) * w) :
    ∃ i < m, x₀ + (i : ℝ) * w ≤ x ∧ x < x₀ + (i : ℝ) * w + w := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hxhi
    linarith
  | succ n ih =>
    by_cases hlt : x < x₀ + (n : ℝ) * w
    · obtain ⟨i, hi, hlo, hhi⟩ := ih hlt
      exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
    · refine ⟨n, Nat.lt_succ_self n, le_of_not_gt hlt, ?_⟩
      push_cast at hxhi
      linarith

/-- The `m` width-`2r` strips partition all targets in the `2mr × 2mr` cell
`[x₀, x₀ + 2mr) × [y₀, y₀ + 2mr)`. -/
theorem prefixTargets_eq_of_subset_cell {T : Finset Point2} {x₀ y₀ r : ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hT : ∀ t ∈ T, t ∈ halfOpenSquare x₀ y₀ (2 * (m : ℝ) * r)) :
    prefixTargets T x₀ y₀ r m (m - 1) = T := by
  ext t
  rw [mem_prefixTargets_iff]
  constructor
  · rintro ⟨j, _, ht⟩
    exact (mem_stripTargets_iff.mp ht).1
  · intro ht
    have hsq := mem_halfOpenSquare_iff.mp (hT t ht)
    have hxhi : t 0 < x₀ + (m : ℝ) * (2 * r) := by linarith [hsq.2.1]
    obtain ⟨j, hj, hjlo, hjhi⟩ := exists_strip_index hsq.1 hxhi
    refine ⟨j, by omega, mem_stripTargets_iff.mpr ⟨ht, ?_⟩⟩
    rw [mem_cellStrip_iff]
    exact ⟨by linarith, by linarith, hsq.2.2.1, hsq.2.2.2⟩

/-- Width-`2r` strip separation: no minimal subarea can cover targets in strips `i` and `j` when
`i + 2 ≤ j`. -/
theorem stripSubareas_disjoint_of_gap {T : Finset Point2} {x₀ y₀ r : ℝ} (hr : 0 < r)
    {m i j : ℕ} (hgap : i + 2 ≤ j) :
    Disjoint (stripSubareas T x₀ y₀ r m i) (stripSubareas T x₀ y₀ r m j) := by
  rw [Finset.disjoint_left]
  intro A hAi hAj
  obtain ⟨hAmin, t₁, ht₁A, ht₁i⟩ := mem_stripSubareas_iff.mp hAi
  obtain ⟨_, t₂, ht₂A, ht₂j⟩ := mem_stripSubareas_iff.mp hAj
  obtain ⟨_, _, s, hs⟩ := mem_minimalSubareas_iff.mp hAmin
  have hd₁ : dist s t₁ ≤ r := by
    rw [← hs] at ht₁A
    exact (mem_coveredSet_iff.mp ht₁A).2
  have hd₂ : dist s t₂ ≤ r := by
    rw [← hs] at ht₂A
    exact (mem_coveredSet_iff.mp ht₂A).2
  have h1 := mem_cellStrip_iff.mp (mem_stripTargets_iff.mp ht₁i).2
  have h2 := mem_cellStrip_iff.mp (mem_stripTargets_iff.mp ht₂j).2
  have hcast : ((i : ℝ) + 2) ≤ (j : ℝ) := by exact_mod_cast hgap
  have hdx_gt : 2 * r < t₂ 0 - t₁ 0 := by nlinarith only [h1.2.1, h2.1, hcast, hr]
  have hsq₁ : (s 0 - t₁ 0) ^ 2 ≤ r ^ 2 := by
    have h := (dist_le_iff_sq_le hr.le).mp hd₁
    nlinarith only [h, sq_nonneg (s 1 - t₁ 1)]
  have hsq₂ : (s 0 - t₂ 0) ^ 2 ≤ r ^ 2 := by
    have h := (dist_le_iff_sq_le hr.le).mp hd₂
    nlinarith only [h, sq_nonneg (s 1 - t₂ 1)]
  have hb₁ : s 0 - t₁ 0 ≤ r := by nlinarith only [hsq₁, hr]
  have hb₂ : t₂ 0 - s 0 ≤ r := by nlinarith only [hsq₂, hr]
  linarith only [hdx_gt, hb₁, hb₂]

/-- Every cell problem admits an optimal minimal-subarea cover whose intersection with every
width-`2r` strip `R_i` has cardinality at most `stripCardBound m k = 2268 * (m + 1) + 193 * k`. -/
theorem exists_optimal_subarea_cover_bounded (I : MMTCInstance) (T : Finset Point2)
    (x₀ y₀ : ℝ) (m : ℕ) :
    ∃ Rstar ⊆ minimalSubareas T I.radius,
      IsSubareaCover T Rstar ∧
      (∀ Sstar, IsOptimal (I.withTargets T) Sstar →
        subareaCoverCost I Rstar = totalCost I Sstar) ∧
      (∀ i : ℕ, (Rstar ∩ stripSubareas T x₀ y₀ I.radius m i).card ≤
        stripCardBound m I.stations.card) := by
  classical
  let Ic := I.withTargets T
  obtain ⟨Sstar, hopt⟩ := exists_optimal_solution Ic
  let S' := Sstar.filter (fun s ↦ (coveredSet T I.radius s).Nonempty)
  let Rstar := S'.image (coveredSet T I.radius)
  have hRsub : Rstar ⊆ minimalSubareas T I.radius := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
    exact mem_minimalSubareas_iff.mpr
      ⟨coveredSet_subset _ _ _, (Finset.mem_filter.mp hs).2, s, rfl⟩
  have hRcov : IsSubareaCover T Rstar := by
    rw [isSubareaCover_iff]
    intro t ht
    obtain ⟨s, hs, hdist⟩ := (isFeasible_iff.mp hopt.feasible) t ht
    have hmem : t ∈ coveredSet T I.radius s := mem_coveredSet_iff.mpr ⟨ht, hdist⟩
    refine ⟨coveredSet T I.radius s, Finset.mem_image.mpr ⟨s, ?_, rfl⟩, hmem⟩
    exact Finset.mem_filter.mpr ⟨hs, ⟨t, hmem⟩⟩
  have hcost_le : subareaCoverCost I Rstar ≤ totalCost I Sstar := by
    have hmap : ∀ A ∈ Rstar, ∃ s ∈ S', coveredSet T I.radius s = A := fun A hA ↦
      Finset.mem_image.mp hA
    choose rep hrep_mem hrep_eq using hmap
    have hinj : ∀ (A₁ : Finset Point2) (h₁ : A₁ ∈ Rstar)
        (A₂ : Finset Point2) (h₂ : A₂ ∈ Rstar), rep A₁ h₁ = rep A₂ h₂ → A₁ = A₂ := by
      intro A₁ h₁ A₂ h₂ heq
      rw [← hrep_eq A₁ h₁, ← hrep_eq A₂ h₂, heq]
    have hle : ∑ A ∈ Rstar, subareaWeight I A ≤
        ∑ A ∈ Rstar.attach, stationDist I.stations I.stations_nonempty (rep A.1 A.2) := by
      rw [← Finset.sum_attach Rstar (fun A ↦ subareaWeight I A)]
      apply Finset.sum_le_sum
      intro A _
      apply subareaWeight_le_stationDist I (hRsub A.2)
      refine mem_subareaLocus_iff.mpr (fun t ht ↦ ?_)
      rw [← hrep_eq A.1 A.2] at ht
      exact (mem_coveredSet_iff.mp ht).2
    have hsum_img :
        ∑ A ∈ Rstar.attach, stationDist I.stations I.stations_nonempty (rep A.1 A.2) =
          ∑ s ∈ Rstar.attach.image (fun A ↦ rep A.1 A.2),
            stationDist I.stations I.stations_nonempty s := by
      symm
      apply Finset.sum_image
      intro A₁ _ A₂ _ heq
      exact Subtype.ext (hinj A₁.1 A₁.2 A₂.1 A₂.2 heq)
    have himg_sub : Rstar.attach.image (fun A ↦ rep A.1 A.2) ⊆ Sstar := by
      intro s hs
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp (hrep_mem A.1 A.2)).1
    rw [subareaCoverCost_eq_sum]
    calc ∑ A ∈ Rstar, subareaWeight I A
        ≤ ∑ s ∈ Rstar.attach.image (fun A ↦ rep A.1 A.2),
            stationDist I.stations I.stations_nonempty s := hle.trans_eq hsum_img
      _ = totalCost I (Rstar.attach.image (fun A ↦ rep A.1 A.2)) := (totalCost_eq_sum I _).symm
      _ ≤ totalCost I Sstar := totalCost_mono himg_sub
  have hcost_ge : totalCost I Sstar ≤ subareaCoverCost I Rstar := by
    obtain ⟨S₁, hfeas₁, _, hle₁⟩ := exists_feasible_of_subarea_cover Ic hRsub hRcov
    have hopt_le := hopt.cost_le hfeas₁
    simpa [Ic] using hopt_le.trans hle₁
  have hcost_eq : subareaCoverCost I Rstar = totalCost I Sstar :=
    le_antisymm hcost_le hcost_ge
  refine ⟨Rstar, hRsub, hRcov, ?_, ?_⟩
  · intro S₂ hopt₂
    rw [hcost_eq]
    simpa [Ic] using hopt.cost_eq hopt₂
  · intro i
    let Si := Sstar.filter (fun s ↦ ∃ t ∈ stripTargets T x₀ y₀ I.radius m i, dist s t ≤ I.radius)
    have hsub_img : Rstar ∩ stripSubareas T x₀ y₀ I.radius m i ⊆
        Si.image (coveredSet T I.radius) := by
      intro A hA
      obtain ⟨hAR, hAi⟩ := Finset.mem_inter.mp hA
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hAR
      obtain ⟨_, t, htcov, hti⟩ := mem_stripSubareas_iff.mp hAi
      have hst : dist s t ≤ I.radius := (mem_coveredSet_iff.mp htcov).2
      exact Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs').1, t, hti, hst⟩, rfl⟩
    have hSi_exp : ∀ s ∈ Si, s ∈ closedVerticalStrip (x₀ + 2 * (i : ℝ) * I.radius - I.radius)
        (y₀ - I.radius) (4 * I.radius) ((2 * (m : ℝ) + 2) * I.radius) := by
      intro s hs
      obtain ⟨_, t, hti, hst⟩ := Finset.mem_filter.mp hs
      have hmem := mem_expanded_strip_of_covers I.radius_pos
        (mem_stripTargets_iff.mp hti).2 hst
      have hw : 2 * I.radius + 2 * I.radius = 4 * I.radius := by ring
      have hh : 2 * (m : ℝ) * I.radius + 2 * I.radius = (2 * (m : ℝ) + 2) * I.radius := by ring
      simpa [hw, hh] using hmem
    have hSi_card : Si.card ≤ stripCardBound m I.stations.card :=
      expanded_strip_sensor_bound hopt (x₀ + 2 * (i : ℝ) * I.radius - I.radius)
        (y₀ - I.radius) m (Finset.filter_subset _ Sstar) hSi_exp
    calc (Rstar ∩ stripSubareas T x₀ y₀ I.radius m i).card
        ≤ (Si.image (coveredSet T I.radius)).card := Finset.card_le_card hsub_img
      _ ≤ Si.card := Finset.card_image_le
      _ ≤ stripCardBound m I.stations.card := hSi_card

/-- Minimum of an `Option ℝ`-valued function over a finite set, returning `none` iff every
element maps to `none`. -/
noncomputable def finsetOptMin {α : Type*} (s : Finset α) (f : α → Option ℝ) : Option ℝ := by
  classical
  exact if h : (s.filter (fun a ↦ (f a).isSome)).Nonempty then
    some ((s.filter (fun a ↦ (f a).isSome)).inf' h (fun a ↦ (f a).getD 0))
  else none

theorem finsetOptMin_le {α : Type*} {s : Finset α} {f : α → Option ℝ} {a : α} {v : ℝ}
    (ha : a ∈ s) (hfa : f a = some v) :
    ∃ w : ℝ, finsetOptMin s f = some w ∧ w ≤ v := by
  classical
  have hmem : a ∈ s.filter (fun x ↦ (f x).isSome) :=
    Finset.mem_filter.mpr ⟨ha, by simp [hfa]⟩
  have hne : (s.filter (fun x ↦ (f x).isSome)).Nonempty := ⟨a, hmem⟩
  refine ⟨(s.filter (fun x ↦ (f x).isSome)).inf' hne (fun x ↦ (f x).getD 0), ?_, ?_⟩
  · simp [finsetOptMin, hne]
  · have hle := Finset.inf'_le (fun x ↦ (f x).getD 0) hmem
    simpa only [hfa, Option.getD_some] using hle

theorem finsetOptMin_mem {α : Type*} {s : Finset α} {f : α → Option ℝ} {w : ℝ}
    (hw : finsetOptMin s f = some w) :
    ∃ a ∈ s, f a = some w ∧ ∀ b ∈ s, ∀ v : ℝ, f b = some v → w ≤ v := by
  classical
  unfold finsetOptMin at hw
  split_ifs at hw with hne
  simp only [Option.some.injEq] at hw
  obtain ⟨a, ha_filt, ha_eq⟩ := Finset.exists_mem_eq_inf' hne (fun x ↦ (f x).getD 0)
  obtain ⟨ha_s, ha_some⟩ := Finset.mem_filter.mp ha_filt
  cases hfa : f a with
  | none => simp [hfa] at ha_some
  | some va =>
    have hva : va = w := by simpa [hfa, hw] using ha_eq.symm
    refine ⟨a, ha_s, by rw [hfa, hva], fun b hb v hfb ↦ ?_⟩
    have hb_filt : b ∈ s.filter (fun x ↦ (f x).isSome) :=
      Finset.mem_filter.mpr ⟨hb, by simp [hfb]⟩
    have hle := Finset.inf'_le (fun x ↦ (f x).getD 0) hb_filt
    simpa only [hw, hfb, Option.getD_some] using hle

/-- DP state space for strip `i`: all subsets `U ⊆ R_i` of cardinality at most `L`. -/
noncomputable def dpStates (Ri : Finset (Finset Point2)) (L : ℕ) :
    Finset (Finset (Finset Point2)) := by
  classical
  exact Ri.powerset.filter (fun U ↦ U.card ≤ L)

theorem mem_dpStates_iff {Ri : Finset (Finset Point2)} {L : ℕ} {U : Finset (Finset Point2)} :
    U ∈ dpStates Ri L ↔ U ⊆ Ri ∧ U.card ≤ L := by
  classical
  simp [dpStates, Finset.mem_powerset]

/-- Compatibility of adjacent strip states `U' ⊆ R_{i-1}` and `U ⊆ R_i` (`main.tex:444`). -/
def dpCompatible (Rprev Rcurr U' U : Finset (Finset Point2)) : Prop :=
  ∀ A, A ∈ Rprev → A ∈ Rcurr → (A ∈ U' ↔ A ∈ U)

/-- Dynamic programming table `b_{i, U}` for subproblem `B_i(U)` (Section 4.1, `main.tex:431-447`).
Returns `none` for `+∞` (infeasible state). -/
noncomputable def dpB (I : MMTCInstance) (T : Finset Point2) (x₀ y₀ : ℝ) (m L : ℕ) :
    ℕ → Finset (Finset Point2) → Option ℝ
  | 0, U => by
      classical
      exact if U ∈ dpStates (stripSubareas T x₀ y₀ I.radius m 0) L ∧
          IsSubareaCover (stripTargets T x₀ y₀ I.radius m 0) U then
        some (subareaCoverCost I U)
      else none
  | i + 1, U => by
      classical
      exact if U ∈ dpStates (stripSubareas T x₀ y₀ I.radius m (i + 1)) L ∧
          IsSubareaCover (stripTargets T x₀ y₀ I.radius m (i + 1)) U then
        finsetOptMin
          ((dpStates (stripSubareas T x₀ y₀ I.radius m i) L).filter
            (fun U' ↦ dpCompatible (stripSubareas T x₀ y₀ I.radius m i)
              (stripSubareas T x₀ y₀ I.radius m (i + 1)) U' U))
          (fun U' ↦ (dpB I T x₀ y₀ m L i U').map (· + subareaCoverCost I (U \ U')))
      else none

/-- Dynamic programming table `a_i = min_{|U| ≤ L} b_{i, U}` for subproblem `A_i`
(`main.tex:436`). -/
noncomputable def dpA (I : MMTCInstance) (T : Finset Point2) (x₀ y₀ : ℝ) (m L i : ℕ) :
    Option ℝ :=
  finsetOptMin (dpStates (stripSubareas T x₀ y₀ I.radius m i) L) (dpB I T x₀ y₀ m L i)

/-- A valid prefix subarea cover for subproblem `B_i(U)` with per-strip cardinality cap `L`. -/
def IsValidPrefixCover (T : Finset Point2) (x₀ y₀ r : ℝ) (m L i : ℕ)
    (U R' : Finset (Finset Point2)) : Prop :=
  (∀ A ∈ R', ∃ j ≤ i, A ∈ stripSubareas T x₀ y₀ r m j) ∧
  IsSubareaCover (prefixTargets T x₀ y₀ r m i) R' ∧
  (∀ j ≤ i, (R' ∩ stripSubareas T x₀ y₀ r m j).card ≤ L) ∧
  R' ∩ stripSubareas T x₀ y₀ r m i = U

/-- Soundness of the DP table `dpB`: every finite entry `dpB ... i U = some v` is realized by a
valid prefix subarea cover of exact cost `v`. -/
theorem dpB_sound (I : MMTCInstance) (T : Finset Point2) (x₀ y₀ : ℝ) (m L : ℕ) :
    ∀ (i : ℕ) (U : Finset (Finset Point2)) (v : ℝ),
      dpB I T x₀ y₀ m L i U = some v →
      ∃ R' : Finset (Finset Point2),
        IsValidPrefixCover T x₀ y₀ I.radius m L i U R' ∧ subareaCoverCost I R' = v := by
  classical
  intro i
  induction i with
  | zero =>
    intro U v hv
    unfold dpB at hv
    split_ifs at hv with hcond
    simp only [Option.some.injEq] at hv
    obtain ⟨hUst, hUcov⟩ := hcond
    obtain ⟨hUsub, hUcard⟩ := mem_dpStates_iff.mp hUst
    refine ⟨U, ⟨?_, ?_, ?_, ?_⟩, hv⟩
    · intro A hA
      exact ⟨0, le_rfl, hUsub hA⟩
    · rw [isSubareaCover_iff]
      intro t ht
      obtain ⟨j, hj, htj⟩ := mem_prefixTargets_iff.mp ht
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact isSubareaCover_iff.mp hUcov t htj
    · intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      rw [Finset.inter_eq_left.mpr hUsub]
      exact hUcard
    · exact Finset.inter_eq_left.mpr hUsub
  | succ i ih =>
    intro U v hv
    unfold dpB at hv
    split_ifs at hv with hcond
    obtain ⟨hUst, hUcov⟩ := hcond
    obtain ⟨hUsub, hUcard⟩ := mem_dpStates_iff.mp hUst
    obtain ⟨U', hU'filt, hmap, _⟩ := finsetOptMin_mem hv
    obtain ⟨hU'st, hcompat⟩ := Finset.mem_filter.mp hU'filt
    cases hprev : dpB I T x₀ y₀ m L i U' with
    | none => simp [hprev] at hmap
    | some v' =>
      simp only [hprev, Option.map_some, Option.some.injEq] at hmap
      obtain ⟨Rprev, hRprev_val, hRprev_cost⟩ := ih U' v' hprev
      obtain ⟨hRprev_mem, hRprev_cov, hRprev_card, hRprev_eq⟩ := hRprev_val
      refine ⟨Rprev ∪ U, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro A hA
        rcases Finset.mem_union.mp hA with hAp | hAU
        · obtain ⟨j, hj, hAj⟩ := hRprev_mem A hAp
          exact ⟨j, Nat.le_succ_of_le hj, hAj⟩
        · exact ⟨i + 1, le_rfl, hUsub hAU⟩
      · rw [isSubareaCover_iff]
        intro t ht
        obtain ⟨j, hj, htj⟩ := mem_prefixTargets_iff.mp ht
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · obtain ⟨A, hAR, htA⟩ := isSubareaCover_iff.mp hRprev_cov t (mem_prefixTargets_iff.mpr
            ⟨j, Nat.le_of_lt_succ hlt, htj⟩)
          exact ⟨A, Finset.mem_union_left _ hAR, htA⟩
        · obtain ⟨A, hAU, htA⟩ := isSubareaCover_iff.mp hUcov t htj
          exact ⟨A, Finset.mem_union_right _ hAU, htA⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · have hji : j ≤ i := Nat.le_of_lt_succ hlt
          have hinter : (Rprev ∪ U) ∩ stripSubareas T x₀ y₀ I.radius m j =
              Rprev ∩ stripSubareas T x₀ y₀ I.radius m j := by
            ext A
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hAp | hAU, hAj⟩
              · exact ⟨hAp, hAj⟩
              · rcases Nat.lt_or_eq_of_le hji with hlt' | rfl
                · exfalso
                  exact Finset.disjoint_left.mp
                    (stripSubareas_disjoint_of_gap I.radius_pos (by omega : j + 2 ≤ i + 1))
                    hAj (hUsub hAU)
                · have hAU' : A ∈ U' := (hcompat A hAj (hUsub hAU)).mpr hAU
                  rw [← hRprev_eq] at hAU'
                  exact ⟨(Finset.mem_inter.mp hAU').1, hAj⟩
            · rintro ⟨hAp, hAj⟩
              exact ⟨Or.inl hAp, hAj⟩
          rw [hinter]
          exact hRprev_card j hji
        · have hinter : (Rprev ∪ U) ∩ stripSubareas T x₀ y₀ I.radius m (i + 1) = U := by
            ext A
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hAp | hAU, hAi1⟩
              · obtain ⟨j, hj, hAj⟩ := hRprev_mem A hAp
                have hji : j = i := by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (stripSubareas_disjoint_of_gap I.radius_pos (by omega : j + 2 ≤ i + 1))
                    hAj hAi1
                subst hji
                have hAU' : A ∈ U' := by
                  rw [← hRprev_eq]
                  exact Finset.mem_inter.mpr ⟨hAp, hAj⟩
                exact (hcompat A hAj hAi1).mp hAU'
              · exact hAU
            · intro hAU
              exact ⟨Or.inr hAU, hUsub hAU⟩
          rw [hinter]
          exact hUcard
      · ext A
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hAp | hAU, hAi1⟩
          · obtain ⟨j, hj, hAj⟩ := hRprev_mem A hAp
            have hji : j = i := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (stripSubareas_disjoint_of_gap I.radius_pos (by omega : j + 2 ≤ i + 1))
                hAj hAi1
            subst hji
            have hAU' : A ∈ U' := by
              rw [← hRprev_eq]
              exact Finset.mem_inter.mpr ⟨hAp, hAj⟩
            exact (hcompat A hAj hAi1).mp hAU'
          · exact hAU
        · intro hAU
          exact ⟨Or.inr hAU, hUsub hAU⟩
      · have hunion : Rprev ∪ U = Rprev ∪ (U \ U') := by
          ext A
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hAp | hAU)
            · exact Or.inl hAp
            · by_cases hAU' : A ∈ U'
              · rw [← hRprev_eq] at hAU'
                exact Or.inl (Finset.mem_inter.mp hAU').1
              · exact Or.inr ⟨hAU, hAU'⟩
          · rintro (hAp | ⟨hAU, _⟩)
            · exact Or.inl hAp
            · exact Or.inr hAU
        have hdisj : Disjoint Rprev (U \ U') := by
          rw [Finset.disjoint_left]
          intro A hAp hAsdiff
          obtain ⟨hAU, hAnU'⟩ := Finset.mem_sdiff.mp hAsdiff
          obtain ⟨j, hj, hAj⟩ := hRprev_mem A hAp
          have hji : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (stripSubareas_disjoint_of_gap I.radius_pos (by omega : j + 2 ≤ i + 1))
              hAj (hUsub hAU)
          subst hji
          apply hAnU'
          rw [← hRprev_eq]
          exact Finset.mem_inter.mpr ⟨hAp, hAj⟩
        rw [hunion, subareaCoverCost_eq_sum, Finset.sum_union hdisj,
          ← subareaCoverCost_eq_sum, ← subareaCoverCost_eq_sum, hRprev_cost, hmap]

/-- Completeness / optimality of `dpB`: every valid prefix subarea cover `R'` with
`R' ∩ R_i = U` has cost at least the DP value `dpB ... i U`. -/
theorem dpB_le_of_valid (I : MMTCInstance) (T : Finset Point2) (x₀ y₀ : ℝ) (m L : ℕ) :
    ∀ (i : ℕ) (U R' : Finset (Finset Point2)),
      IsValidPrefixCover T x₀ y₀ I.radius m L i U R' →
      ∃ v : ℝ, dpB I T x₀ y₀ m L i U = some v ∧ v ≤ subareaCoverCost I R' := by
  classical
  intro i
  induction i with
  | zero =>
    intro U R' hval
    obtain ⟨hmem, hcov, hcard, heq⟩ := hval
    have hR'eq : R' = U := by
      rw [← heq]
      symm
      apply Finset.inter_eq_left.mpr
      intro A hA
      obtain ⟨j, hj, hAj⟩ := hmem A hA
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact hAj
    have hUst : U ∈ dpStates (stripSubareas T x₀ y₀ I.radius m 0) L := by
      rw [mem_dpStates_iff, ← heq]
      exact ⟨Finset.inter_subset_right, hcard 0 le_rfl⟩
    have hUcov : IsSubareaCover (stripTargets T x₀ y₀ I.radius m 0) U := by
      rw [isSubareaCover_iff]
      intro t ht
      rw [← hR'eq]
      exact isSubareaCover_iff.mp hcov t (mem_prefixTargets_iff.mpr ⟨0, le_rfl, ht⟩)
    refine ⟨subareaCoverCost I U, ?_, by rw [hR'eq]⟩
    unfold dpB
    simp [hUst, hUcov]
  | succ i ih =>
    intro U R' hval
    obtain ⟨hmem, hcov, hcard, heq⟩ := hval
    have hUst : U ∈ dpStates (stripSubareas T x₀ y₀ I.radius m (i + 1)) L := by
      rw [mem_dpStates_iff, ← heq]
      exact ⟨Finset.inter_subset_right, hcard (i + 1) le_rfl⟩
    have hUcov : IsSubareaCover (stripTargets T x₀ y₀ I.radius m (i + 1)) U := by
      rw [isSubareaCover_iff]
      intro t ht
      obtain ⟨A, hAR, htA⟩ := isSubareaCover_iff.mp hcov t (mem_prefixTargets_iff.mpr
        ⟨i + 1, le_rfl, ht⟩)
      obtain ⟨j, _, hAj⟩ := hmem A hAR
      have hAi1 : A ∈ stripSubareas T x₀ y₀ I.radius m (i + 1) :=
        mem_stripSubareas_iff.mpr ⟨(stripSubareas_subset T x₀ y₀ I.radius m j) hAj, t, htA, ht⟩
      refine ⟨A, ?_, htA⟩
      rw [← heq]
      exact Finset.mem_inter.mpr ⟨hAR, hAi1⟩
    let U' := R' ∩ stripSubareas T x₀ y₀ I.radius m i
    let Rprev := R'.filter (fun A ↦ ∃ j ≤ i, A ∈ stripSubareas T x₀ y₀ I.radius m j)
    have hRprev_val : IsValidPrefixCover T x₀ y₀ I.radius m L i U' Rprev := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        exact (Finset.mem_filter.mp hA).2
      · rw [isSubareaCover_iff]
        intro t ht
        obtain ⟨j, hj, htj⟩ := mem_prefixTargets_iff.mp ht
        obtain ⟨A, hAR, htA⟩ := isSubareaCover_iff.mp hcov t (mem_prefixTargets_iff.mpr
          ⟨j, Nat.le_succ_of_le hj, htj⟩)
        obtain ⟨j', _, hAj'⟩ := hmem A hAR
        have hAj : A ∈ stripSubareas T x₀ y₀ I.radius m j :=
          mem_stripSubareas_iff.mpr ⟨(stripSubareas_subset T x₀ y₀ I.radius m j') hAj', t, htA, htj⟩
        exact ⟨A, Finset.mem_filter.mpr ⟨hAR, j, hj, hAj⟩, htA⟩
      · intro j hj
        have hinter : Rprev ∩ stripSubareas T x₀ y₀ I.radius m j =
            R' ∩ stripSubareas T x₀ y₀ I.radius m j := by
          ext A
          simp only [Rprev, Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hAR, _⟩, hAj⟩; exact ⟨hAR, hAj⟩
          · rintro ⟨hAR, hAj⟩; exact ⟨⟨hAR, j, hj, hAj⟩, hAj⟩
        rw [hinter]
        exact hcard j (Nat.le_succ_of_le hj)
      · ext A
        simp only [Rprev, U', Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hAR, _⟩, hAi⟩; exact ⟨hAR, hAi⟩
        · rintro ⟨hAR, hAi⟩; exact ⟨⟨hAR, i, le_rfl, hAi⟩, hAi⟩
    obtain ⟨v', hv', hv'le⟩ := ih U' Rprev hRprev_val
    have hU'filt : U' ∈ (dpStates (stripSubareas T x₀ y₀ I.radius m i) L).filter
        (fun W ↦ dpCompatible (stripSubareas T x₀ y₀ I.radius m i)
          (stripSubareas T x₀ y₀ I.radius m (i + 1)) W U) := by
      rw [Finset.mem_filter, mem_dpStates_iff]
      refine ⟨⟨Finset.inter_subset_right, hcard i (Nat.le_succ i)⟩, ?_⟩
      intro A hAi hAi1
      simp only [U', ← heq, Finset.mem_inter]
      exact ⟨fun ⟨hAR, _⟩ ↦ ⟨hAR, hAi1⟩, fun ⟨hAR, _⟩ ↦ ⟨hAR, hAi⟩⟩
    have hsplit : R' = Rprev ∪ (U \ U') := by
      ext A
      simp only [Rprev, U', ← heq, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_inter]
      constructor
      · intro hAR
        obtain ⟨j, hj, hAj⟩ := hmem A hAR
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact Or.inl ⟨hAR, j, Nat.le_of_lt_succ hlt, hAj⟩
        · by_cases hAi : A ∈ stripSubareas T x₀ y₀ I.radius m i
          · exact Or.inl ⟨hAR, i, le_rfl, hAi⟩
          · exact Or.inr ⟨⟨hAR, hAj⟩, fun ⟨_, h⟩ ↦ hAi h⟩
      · rintro (⟨hAR, _⟩ | ⟨⟨hAR, _⟩, _⟩) <;> exact hAR
    have hdisj : Disjoint Rprev (U \ U') := by
      rw [Finset.disjoint_left]
      intro A hAp hAs
      obtain ⟨hAU, hAnU'⟩ := Finset.mem_sdiff.mp hAs
      obtain ⟨hAR, j, hj, hAj⟩ := Finset.mem_filter.mp hAp
      have hAi1 : A ∈ stripSubareas T x₀ y₀ I.radius m (i + 1) :=
        (mem_dpStates_iff.mp hUst).1 hAU
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (stripSubareas_disjoint_of_gap I.radius_pos (by omega : j + 2 ≤ i + 1))
          hAj hAi1
      subst hji
      exact hAnU' (Finset.mem_inter.mpr ⟨hAR, hAj⟩)
    have hcost_split : subareaCoverCost I R' =
        subareaCoverCost I Rprev + subareaCoverCost I (U \ U') := by
      rw [hsplit, subareaCoverCost_eq_sum, Finset.sum_union hdisj,
        ← subareaCoverCost_eq_sum, ← subareaCoverCost_eq_sum]
    obtain ⟨w, hw, hwle⟩ := finsetOptMin_le
      (f := fun W ↦ (dpB I T x₀ y₀ m L i W).map (· + subareaCoverCost I (U \ W)))
      (v := v' + subareaCoverCost I (U \ U'))
      hU'filt (by simp [hv'])
    refine ⟨w, ?_, ?_⟩
    · unfold dpB
      simp only [hUst, hUcov, and_self, ↓reduceIte]
      exact hw
    · linarith only [hwle, hv'le, hcost_split]

/-- Exact optimality of the Section 4.1 dynamic programming algorithm (`dpA`): for any cell
target set `T ⊆ [x₀, x₀ + 2mr) × [y₀, y₀ + 2mr)` with `m ≥ 1` and strip cap
`L ≥ stripCardBound m k`, `dpA ... (m - 1)` returns `some (totalCost I Sstar)` for every
optimal solution `Sstar` of `I.withTargets T`. -/
theorem dpA_optimal (I : MMTCInstance) {T : Finset Point2} {x₀ y₀ : ℝ} {m L : ℕ}
    (hm : 1 ≤ m) (hL : stripCardBound m I.stations.card ≤ L)
    (hT : ∀ t ∈ T, t ∈ halfOpenSquare x₀ y₀ (2 * (m : ℝ) * I.radius))
    {Sstar : Finset Point2} (hopt : IsOptimal (I.withTargets T) Sstar) :
    dpA I T x₀ y₀ m L (m - 1) = some (totalCost I Sstar) := by
  classical
  have hfull : prefixTargets T x₀ y₀ I.radius m (m - 1) = T :=
    prefixTargets_eq_of_subset_cell hm hT
  obtain ⟨Rstar, hRsub, hRcov, hRcost, hRcard⟩ := exists_optimal_subarea_cover_bounded I T x₀ y₀ m
  let Ustar := Rstar ∩ stripSubareas T x₀ y₀ I.radius m (m - 1)
  have hRval : IsValidPrefixCover T x₀ y₀ I.radius m L (m - 1) Ustar Rstar := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro A hA
      obtain ⟨hAsub, hAne, _⟩ := mem_minimalSubareas_iff.mp (hRsub hA)
      obtain ⟨t, htA⟩ := hAne
      have htT : t ∈ T := hAsub htA
      rw [← hfull, mem_prefixTargets_iff] at htT
      obtain ⟨j, hj, htj⟩ := htT
      exact ⟨j, hj, mem_stripSubareas_iff.mpr ⟨hRsub hA, t, htA, htj⟩⟩
    · rw [hfull]
      exact hRcov
    · intro j _
      exact (hRcard j).trans hL
  obtain ⟨vstar, hvstar, hvstar_le⟩ := dpB_le_of_valid I T x₀ y₀ m L (m - 1) Ustar Rstar hRval
  have hUstar_st : Ustar ∈ dpStates (stripSubareas T x₀ y₀ I.radius m (m - 1)) L := by
    rw [mem_dpStates_iff]
    exact ⟨Finset.inter_subset_right, (hRcard (m - 1)).trans hL⟩
  obtain ⟨w, hw, hwle⟩ := finsetOptMin_le hUstar_st hvstar
  obtain ⟨U₀, _, hU₀_eq, _⟩ := finsetOptMin_mem hw
  obtain ⟨R₀, hR₀_val, hR₀_cost⟩ := dpB_sound I T x₀ y₀ m L (m - 1) U₀ w hU₀_eq
  have hR₀_sub : R₀ ⊆ minimalSubareas T I.radius := by
    intro A hA
    obtain ⟨j, _, hAj⟩ := hR₀_val.1 A hA
    exact stripSubareas_subset T x₀ y₀ I.radius m j hAj
  have hR₀_cov : IsSubareaCover T R₀ := by
    rw [← hfull]
    exact hR₀_val.2.1
  obtain ⟨S₀, hS₀_feas, _, hS₀_le⟩ := exists_feasible_of_subarea_cover (I.withTargets T)
    hR₀_sub hR₀_cov
  have hge : totalCost I Sstar ≤ w := by
    have hopt_le := hopt.cost_le hS₀_feas
    have h1 : totalCost I Sstar ≤ subareaCoverCost I R₀ := by
      simpa using hopt_le.trans hS₀_le
    linarith only [h1, hR₀_cost]
  have hle : w ≤ totalCost I Sstar := by
    have hEq := hRcost Sstar hopt
    linarith only [hwle, hvstar_le, hEq]
  rw [show w = totalCost I Sstar from le_antisymm hle hge] at hw
  exact hw

/-- Combinatorial state count bound: `|dpStates R_i L| ≤ (|R_i| + 1) ^ L`. -/
theorem dpStates_card_le (Ri : Finset (Finset Point2)) (L : ℕ) :
    (dpStates Ri L).card ≤ (Ri.card + 1) ^ L := by
  classical
  induction L with
  | zero =>
    have hsub : dpStates Ri 0 ⊆ {∅} := by
      intro U hU
      obtain ⟨_, hcard⟩ := mem_dpStates_iff.mp hU
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    have hsub : dpStates Ri (k + 1) ⊆
        dpStates Ri k ∪ Ri.biUnion (fun A ↦ (dpStates Ri k).image (insert A)) := by
      intro U hU
      obtain ⟨hURi, hUcard⟩ := mem_dpStates_iff.mp hU
      by_cases hk : U.card ≤ k
      · exact Finset.mem_union_left _ (mem_dpStates_iff.mpr ⟨hURi, hk⟩)
      · have hne : U.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨A, hAU⟩ := hne
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hURi hAU, ?_⟩)
        refine Finset.mem_image.mpr ⟨U.erase A, ?_, Finset.insert_erase hAU⟩
        rw [mem_dpStates_iff]
        refine ⟨(Finset.erase_subset A U).trans hURi, ?_⟩
        rw [Finset.card_erase_of_mem hAU]
        omega
    calc (dpStates Ri (k + 1)).card
        ≤ (dpStates Ri k ∪ Ri.biUnion (fun A ↦ (dpStates Ri k).image (insert A))).card :=
          Finset.card_le_card hsub
      _ ≤ (dpStates Ri k).card +
            (Ri.biUnion (fun A ↦ (dpStates Ri k).image (insert A))).card :=
          Finset.card_union_le _ _
      _ ≤ (dpStates Ri k).card +
            ∑ A ∈ Ri, ((dpStates Ri k).image (insert A)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (dpStates Ri k).card + ∑ _A ∈ Ri, (dpStates Ri k).card :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ ↦ Finset.card_image_le)) _
      _ = (Ri.card + 1) * (dpStates Ri k).card := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring
      _ ≤ (Ri.card + 1) * (Ri.card + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (Ri.card + 1) ^ (k + 1) := by rw [pow_succ']

/-- Total DP transition count across `m` strips of a cell is at most
`m * (n_e + 1) ^ (2 * L) ≤ m * (28 * T.card ^ 2 + 1) ^ (2 * L)` (`main.tex:449`). -/
theorem dp_transition_count_bound (T : Finset Point2) (x₀ y₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (m L : ℕ) :
    ∑ i ∈ Finset.range m,
        (dpStates (stripSubareas T x₀ y₀ r m i) L).card *
        (dpStates (stripSubareas T x₀ y₀ r m (i - 1)) L).card ≤
      m * (28 * T.card ^ 2 + 1) ^ (2 * L) := by
  have hne : (minimalSubareas T r).card ≤ 28 * T.card ^ 2 := card_minimalSubareas_le T hr
  have hstrip : ∀ j : ℕ, (dpStates (stripSubareas T x₀ y₀ r m j) L).card ≤
      (28 * T.card ^ 2 + 1) ^ L := by
    intro j
    have hcard : (stripSubareas T x₀ y₀ r m j).card ≤ 28 * T.card ^ 2 :=
      (Finset.card_le_card (stripSubareas_subset T x₀ y₀ r m j)).trans hne
    exact (dpStates_card_le _ L).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) L)
  calc ∑ i ∈ Finset.range m,
          (dpStates (stripSubareas T x₀ y₀ r m i) L).card *
          (dpStates (stripSubareas T x₀ y₀ r m (i - 1)) L).card
      ≤ ∑ _i ∈ Finset.range m, ((28 * T.card ^ 2 + 1) ^ L * (28 * T.card ^ 2 + 1) ^ L) :=
        Finset.sum_le_sum (fun i _ ↦ Nat.mul_le_mul (hstrip i) (hstrip (i - 1)))
    _ = m * (28 * T.card ^ 2 + 1) ^ (2 * L) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add, two_mul]

end DynamicProgramming

section UnscaledShiftCounterexample

/-- Unscaled shifted grid cell with corner offset `(2f, 2f)` (missing factor `r`), as written
literally at `main.tex:454`. -/
def unscaledGridCell (r : ℝ) (m f : ℕ) (i j : ℤ) : Set Point2 :=
  halfOpenSquare (2 * (m : ℝ) * r * (i : ℝ) + 2 * (f : ℝ))
    (2 * (m : ℝ) * r * (j : ℝ) + 2 * (f : ℝ)) (2 * (m : ℝ) * r)

/-- Counterexample to the unscaled `(2f, 2f)` shift offset at `main.tex:454` (`arXiv:2305.03946`):
for every `m ≥ 5`, there is an instance with `r = 2m` and optimal cost at most `20r` in which
the two targets lie in distinct unscaled cells for ALL shifts `0 ≤ f < m`, forcing the sum of
per-cell optimal costs to exceed `(1 + 4/m) * OPT` in every shift. -/
theorem counterexample_unscaled_shift {m : ℕ} (hm : 5 ≤ m) :
    ∃ I : MMTCInstance, ∃ Sstar : Finset Point2, IsOptimal I Sstar ∧
      ∀ f < m, ∃ t₁ ∈ I.targets, ∃ t₂ ∈ I.targets,
        t₁ ∈ unscaledGridCell I.radius m f (-1) 0 ∧
        t₂ ∈ unscaledGridCell I.radius m f 0 0 ∧
        ∀ S₁ S₂ : Finset Point2,
          IsFeasible (I.withTargets {t₁}) S₁ →
          IsFeasible (I.withTargets {t₂}) S₂ →
          (1 + 4 / (m : ℝ)) * totalCost I Sstar < totalCost I S₁ + totalCost I S₂ := by
  classical
  let r : ℝ := 2 * (m : ℝ)
  have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < r := by positivity
  let p : Point2 := mkPoint (m : ℝ) (21 * r)
  let t₁ : Point2 := mkPoint (-1) r
  let t₂ : Point2 := mkPoint (2 * (m : ℝ)) r
  let I : MMTCInstance :=
    { stations := {p}
      stations_nonempty := Finset.singleton_nonempty p
      targets := {t₁, t₂}
      radius := r
      radius_pos := hr }
  obtain ⟨Sstar, hopt⟩ := exists_optimal_solution I
  have hS0_feas : IsFeasible I {mkPoint (m : ℝ) r} := by
    rw [isFeasible_iff]
    intro t ht
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht
    refine ⟨mkPoint (m : ℝ) r, Finset.mem_singleton_self _, ?_⟩
    rcases ht with rfl | rfl
    · rw [dist_le_iff_sq_le hr.le]
      simp only [t₁, r, mkPoint_zero, mkPoint_one]
      nlinarith only [hm_r]
    · rw [dist_le_iff_sq_le hr.le]
      simp only [t₂, r, mkPoint_zero, mkPoint_one]
      nlinarith only [hm_r]
  have hSstar_le : totalCost I Sstar ≤ 20 * r := by
    have hle := hopt.cost_le hS0_feas
    have hcost0 : totalCost I {mkPoint (m : ℝ) r} = 20 * r := by
      rw [totalCost_eq_sum, Finset.sum_singleton]
      have hsd : stationDist I.stations I.stations_nonempty (mkPoint (m : ℝ) r) =
          dist (mkPoint (m : ℝ) r) p := by
        obtain ⟨q, hq, hEq⟩ :=
          exists_nearest_station I.stations I.stations_nonempty (mkPoint (m : ℝ) r)
        have hqp : q = p := Finset.mem_singleton.mp hq
        rw [hEq, hqp]
      rw [hsd, dist_eq_norm]
      have hsq : ‖mkPoint (m : ℝ) r - p‖ ^ 2 = (20 * r) ^ 2 := by
        rw [← dist_eq_norm, dist_sq_eq]
        simp only [p, mkPoint_zero, mkPoint_one]
        ring
      have hnn : 0 ≤ ‖mkPoint (m : ℝ) r - p‖ := norm_nonneg _
      nlinarith only [hsq, hnn, hr]
    linarith only [hle, hcost0]
  have hcell_lb : ∀ (t : Point2), t 1 = r → ∀ (S : Finset Point2),
      IsFeasible (I.withTargets {t}) S → 19 * r ≤ totalCost I S := by
    intro t ht1 S hS
    obtain ⟨s, hsS, hst⟩ := (isFeasible_iff.mp hS) t (Finset.mem_singleton_self t)
    have hs1 : s 1 ≤ 2 * r := by
      have hsq := (dist_le_iff_sq_le hr.le).mp hst
      rw [ht1] at hsq
      nlinarith only [hsq, sq_nonneg (s 0 - t 0), hr]
    have hsp : 19 * r ≤ dist s p := by
      have hsq : (19 * r) ^ 2 ≤ dist s p ^ 2 := by
        rw [dist_sq_eq]
        simp only [p, mkPoint_zero, mkPoint_one]
        nlinarith only [hs1, hr, sq_nonneg (s 0 - (m : ℝ))]
      nlinarith only [hsq, hr, dist_nonneg (x := s) (y := p)]
    have hsd : stationDist I.stations I.stations_nonempty s = dist s p := by
      obtain ⟨q, hq, hEq⟩ := exists_nearest_station I.stations I.stations_nonempty s
      have hqp : q = p := Finset.mem_singleton.mp hq
      rw [hEq, hqp]
    have hmono : totalCost I {s} ≤ totalCost I S :=
      totalCost_mono (Finset.singleton_subset_iff.mpr hsS)
    rw [totalCost_eq_sum, Finset.sum_singleton, hsd] at hmono
    linarith only [hsp, hmono]
  refine ⟨I, Sstar, hopt, fun f hf ↦ ?_⟩
  have hf_r : (f : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hf
  have hf_nn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
  refine ⟨t₁, Finset.mem_insert_self _ _, t₂,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_, ?_⟩
  · rw [unscaledGridCell, mem_halfOpenSquare_iff]
    simp only [I, t₁, r, Int.cast_neg, Int.cast_one, Int.cast_zero, mkPoint_zero, mkPoint_one]
    exact ⟨by nlinarith only [hm_r, hf_r, hf_nn], by linarith only [hf_nn],
      by linarith only [hf_r], by nlinarith only [hm_r, hf_nn]⟩
  · rw [unscaledGridCell, mem_halfOpenSquare_iff]
    simp only [I, t₂, r, Int.cast_zero, mkPoint_zero, mkPoint_one]
    exact ⟨by linarith only [hf_r], by nlinarith only [hm_r, hf_nn],
      by linarith only [hf_r], by nlinarith only [hm_r, hf_nn]⟩
  · intro S₁ S₂ hS₁ hS₂
    have h1 : 19 * r ≤ totalCost I S₁ := hcell_lb t₁ (by simp [t₁]) S₁ hS₁
    have h2 : 19 * r ≤ totalCost I S₂ := hcell_lb t₂ (by simp [t₂]) S₂ hS₂
    have h4m : 4 / (m : ℝ) ≤ 4 / 5 := by
      rw [div_le_div_iff₀ (by linarith only [hm_r]) (by norm_num)]
      linarith only [hm_r]
    have hrat : (1 + 4 / (m : ℝ)) * totalCost I Sstar ≤ 36 * r := by
      have hnn : 0 ≤ totalCost I Sstar := totalCost_nonneg I Sstar
      nlinarith only [h4m, hSstar_le, hnn, hr]
    linarith only [h1, h2, hrat, hr]

end UnscaledShiftCounterexample

section ShiftingAndPTAS

/-- 1D grid cell index `⌊(x - 2fr) / (2mr)⌋` for shift `f` and grid width `2mr`. -/
noncomputable def cellIdx1D (r : ℝ) (m f : ℕ) (x : ℝ) : ℤ :=
  ⌊(x - 2 * (f : ℝ) * r) / (2 * (m : ℝ) * r)⌋

/-- 2D grid cell index `(cellIdx1D r m f (p 0), cellIdx1D r m f (p 1))`. -/
noncomputable def cellIdx (r : ℝ) (m f : ℕ) (p : Point2) : ℤ × ℤ :=
  (cellIdx1D r m f (p 0), cellIdx1D r m f (p 1))

theorem mem_gridCell_iff_cellIdx_eq {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) (f : ℕ)
    (i j : ℤ) (p : Point2) :
    p ∈ gridCell r m f i j ↔ cellIdx r m f p = (i, j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2mr : 0 < 2 * (m : ℝ) * r := by positivity
  have h1d : ∀ (x : ℝ) (k : ℤ),
      ((((2 * (m : ℤ) * k + 2 * (f : ℤ)) : ℤ) : ℝ) * r ≤ x ∧
        x < (((2 * (m : ℤ) * k + 2 * (f : ℤ)) : ℤ) : ℝ) * r + 2 * (m : ℝ) * r) ↔
      cellIdx1D r m f x = k := by
    intro x k
    rw [cellIdx1D, Int.floor_eq_iff, le_div_iff₀ h2mr, div_lt_iff₀ h2mr]
    push_cast
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  rw [mem_gridCell_iff, cellIdx, Prod.mk.injEq, ← h1d (p 0) i, ← h1d (p 1) j]
  tauto

/-- Nonempty grid cells containing at least one target of `I` under shift `f`. -/
noncomputable def activeCells (I : MMTCInstance) (m f : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact I.targets.image (cellIdx I.radius m f)

/-- Targets of `I` belonging to grid cell `e` under shift `f`. -/
noncomputable def cellTargets (I : MMTCInstance) (m f : ℕ) (e : ℤ × ℤ) : Finset Point2 := by
  classical
  exact I.targets.filter (fun t ↦ cellIdx I.radius m f t = e)

theorem activeCells_card_le (I : MMTCInstance) (m f : ℕ) :
    (activeCells I m f).card ≤ I.targets.card := by
  classical
  exact Finset.card_image_le

theorem cellTargets_subset_gridCell (I : MMTCInstance) {m : ℕ} (hm : 1 ≤ m) (f : ℕ)
    (e : ℤ × ℤ) :
    ∀ t ∈ cellTargets I m f e, t ∈ gridCell I.radius m f e.1 e.2 := by
  classical
  intro t ht
  rw [mem_gridCell_iff_cellIdx_eq I.radius_pos hm f e.1 e.2 t]
  exact (Finset.mem_filter.mp ht).2

/-- Combined sensor placement for round `f` obtained by taking the union of per-cell solutions
over all active cells `e ∈ activeCells I m f`. -/
noncomputable def roundSol (I : MMTCInstance) (m f : ℕ) (sol : ℤ × ℤ → Finset Point2) :
    Finset Point2 := by
  classical
  exact (activeCells I m f).biUnion sol

theorem roundSol_feasible (I : MMTCInstance) (m f : ℕ) (sol : ℤ × ℤ → Finset Point2)
    (hsol : ∀ e ∈ activeCells I m f, IsFeasible (I.withTargets (cellTargets I m f e)) (sol e)) :
    IsFeasible I (roundSol I m f sol) := by
  classical
  rw [isFeasible_iff]
  intro t ht
  let e := cellIdx I.radius m f t
  have he : e ∈ activeCells I m f := Finset.mem_image.mpr ⟨t, ht, rfl⟩
  have hte : t ∈ cellTargets I m f e := Finset.mem_filter.mpr ⟨ht, rfl⟩
  obtain ⟨s, hs, hdist⟩ := (isFeasible_iff.mp (hsol e he)) t hte
  exact ⟨s, Finset.mem_biUnion.mpr ⟨e, he, hs⟩, hdist⟩

/-- Helper 1D interval-grid lemma: an interval `[x - r, x + r]` of length `2r` spans at most two
consecutive `2mr`-cells (`i_lo ≤ i_hi ≤ i_lo + 1`). -/
private lemma cellIdx1D_span_le_one {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) (f : ℕ) (x : ℝ) :
    cellIdx1D r m f (x - r) ≤ cellIdx1D r m f (x + r) ∧
    cellIdx1D r m f (x + r) ≤ cellIdx1D r m f (x - r) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2mr : 0 < 2 * (m : ℝ) * r := by positivity
  constructor
  · apply Int.floor_mono
    rw [div_le_div_iff_of_pos_right h2mr]
    linarith
  · unfold cellIdx1D
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    have hdiff : (x + r - 2 * (f : ℝ) * r) / (2 * (m : ℝ) * r) -
        (x - r - 2 * (f : ℝ) * r) / (2 * (m : ℝ) * r) = 1 / (m : ℝ) := by
      field_simp [h2mr.ne', hm_pos.ne', hr.ne']
      ring
    have h1m : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hm_ge1
    linarith only [hdiff, h1m]

/-- Helper 1D shifting-uniqueness lemma: across all shifts `0 ≤ f < m`, there is AT MOST ONE
shift `f` for which `[x - r, x + r]` straddles a grid boundary `2mr * k + 2fr`. -/
private lemma cellIdx1D_split_unique {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) (x : ℝ)
    {f₁ f₂ : ℕ} (hf₁ : f₁ < m) (hf₂ : f₂ < m)
    (h₁ : cellIdx1D r m f₁ (x - r) ≠ cellIdx1D r m f₁ (x + r))
    (h₂ : cellIdx1D r m f₂ (x - r) ≠ cellIdx1D r m f₂ (x + r)) :
    f₁ = f₂ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2mr : 0 < 2 * (m : ℝ) * r := by positivity
  have hgrid : ∀ f : ℕ, cellIdx1D r m f (x - r) ≠ cellIdx1D r m f (x + r) →
      ∃ k : ℤ, (x - r) / (2 * r) < ((m : ℤ) * k + (f : ℤ) : ℤ) ∧
        (((m : ℤ) * k + (f : ℤ) : ℤ) : ℝ) ≤ (x + r) / (2 * r) := by
    intro f hf
    have hspan := cellIdx1D_span_le_one hr hm f x
    have hlt : cellIdx1D r m f (x - r) < cellIdx1D r m f (x + r) :=
      lt_of_le_of_ne hspan.1 hf
    let k : ℤ := cellIdx1D r m f (x - r) + 1
    have hkle : k ≤ cellIdx1D r m f (x + r) := hlt
    have hk_gt : (x - r - 2 * (f : ℝ) * r) / (2 * (m : ℝ) * r) < (k : ℝ) := by
      simp [k, cellIdx1D]
    have hk_le : (k : ℝ) ≤ (x + r - 2 * (f : ℝ) * r) / (2 * (m : ℝ) * r) :=
      (Int.cast_le.mpr hkle).trans (Int.floor_le _)
    rw [div_lt_iff₀ h2mr] at hk_gt
    rw [le_div_iff₀ h2mr] at hk_le
    refine ⟨k, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
      push_cast
      linarith
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
      push_cast
      linarith
  obtain ⟨k₁, h1lo, h1hi⟩ := hgrid f₁ h₁
  obtain ⟨k₂, h2lo, h2hi⟩ := hgrid f₂ h₂
  have hlen : (x + r) / (2 * r) - (x - r) / (2 * r) = 1 := by
    field_simp [hr.ne']
    ring
  have hdiff_lt1 : (((m : ℤ) * k₁ + (f₁ : ℤ) : ℤ) : ℝ) -
      (((m : ℤ) * k₂ + (f₂ : ℤ) : ℤ) : ℝ) < 1 := by linarith
  have hdiff_gt1 : (-1 : ℝ) < (((m : ℤ) * k₁ + (f₁ : ℤ) : ℤ) : ℝ) -
      (((m : ℤ) * k₂ + (f₂ : ℤ) : ℤ) : ℝ) := by linarith
  have hzeq : (m : ℤ) * k₁ + (f₁ : ℤ) = (m : ℤ) * k₂ + (f₂ : ℤ) := by
    have hlt1 : (m : ℤ) * k₁ + (f₁ : ℤ) - ((m : ℤ) * k₂ + (f₂ : ℤ)) < 1 := by
      exact_mod_cast hdiff_lt1
    have hgt1 : -1 < (m : ℤ) * k₁ + (f₁ : ℤ) - ((m : ℤ) * k₂ + (f₂ : ℤ)) := by
      exact_mod_cast hdiff_gt1
    omega
  have hmod := congrArg (· % (m : ℤ)) hzeq
  have h1mod : ((m : ℤ) * k₁ + (f₁ : ℤ)) % (m : ℤ) = (f₁ : ℤ) := by
    rw [Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg f₁) (by exact_mod_cast hf₁)]
  have h2mod : ((m : ℤ) * k₂ + (f₂ : ℤ)) % (m : ℤ) = (f₂ : ℤ) := by
    rw [Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg f₂) (by exact_mod_cast hf₂)]
  rw [h1mod, h2mod] at hmod
  exact_mod_cast hmod

/-- Across all `m` shifts `0 ≤ f < m`, a single sensor `s` covers targets in at most `m + 3`
active cells in total (`≤ m + 4`). -/
theorem sensor_hitCells_sum_le (I : MMTCInstance) {m : ℕ} (hm : 1 ≤ m) (s : Point2) :
    ∑ f ∈ Finset.range m,
        ((activeCells I m f).filter (fun e ↦
          ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card ≤ m + 3 := by
  classical
  let ix : ℕ → ℕ := fun f ↦
    if cellIdx1D I.radius m f (s 0 - I.radius) = cellIdx1D I.radius m f (s 0 + I.radius)
    then 0 else 1
  let iy : ℕ → ℕ := fun f ↦
    if cellIdx1D I.radius m f (s 1 - I.radius) = cellIdx1D I.radius m f (s 1 + I.radius)
    then 0 else 1
  have hper_f : ∀ f : ℕ,
      ((activeCells I m f).filter (fun e ↦
        ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card ≤ 1 + 2 * ix f + iy f := by
    intro f
    let Xf : Finset ℤ :=
      {cellIdx1D I.radius m f (s 0 - I.radius), cellIdx1D I.radius m f (s 0 + I.radius)}
    let Yf : Finset ℤ :=
      {cellIdx1D I.radius m f (s 1 - I.radius), cellIdx1D I.radius m f (s 1 + I.radius)}
    have hsub : (activeCells I m f).filter (fun e ↦
        ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius) ⊆ Xf ×ˢ Yf := by
      intro e he
      obtain ⟨_, t, hte, hst⟩ := Finset.mem_filter.mp he
      have hce : cellIdx I.radius m f t = e := (Finset.mem_filter.mp hte).2
      have hsq := (dist_le_iff_sq_le I.radius_pos.le).mp hst
      have hdx : s 0 - I.radius ≤ t 0 ∧ t 0 ≤ s 0 + I.radius := by
        have h1 : (s 0 - t 0) ^ 2 ≤ I.radius ^ 2 := by nlinarith only [hsq, sq_nonneg (s 1 - t 1)]
        constructor <;> nlinarith only [h1, I.radius_pos]
      have hdy : s 1 - I.radius ≤ t 1 ∧ t 1 ≤ s 1 + I.radius := by
        have h1 : (s 1 - t 1) ^ 2 ≤ I.radius ^ 2 := by nlinarith only [hsq, sq_nonneg (s 0 - t 0)]
        constructor <;> nlinarith only [h1, I.radius_pos]
      have h2mr : 0 < 2 * (m : ℝ) * I.radius := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have := I.radius_pos
        positivity
      have hxlo : cellIdx1D I.radius m f (s 0 - I.radius) ≤ cellIdx1D I.radius m f (t 0) :=
        Int.floor_mono ((div_le_div_iff_of_pos_right h2mr).mpr (by linarith [hdx.1]))
      have hxhi : cellIdx1D I.radius m f (t 0) ≤ cellIdx1D I.radius m f (s 0 + I.radius) :=
        Int.floor_mono ((div_le_div_iff_of_pos_right h2mr).mpr (by linarith [hdx.2]))
      have hylo : cellIdx1D I.radius m f (s 1 - I.radius) ≤ cellIdx1D I.radius m f (t 1) :=
        Int.floor_mono ((div_le_div_iff_of_pos_right h2mr).mpr (by linarith [hdy.1]))
      have hyhi : cellIdx1D I.radius m f (t 1) ≤ cellIdx1D I.radius m f (s 1 + I.radius) :=
        Int.floor_mono ((div_le_div_iff_of_pos_right h2mr).mpr (by linarith [hdy.2]))
      have hxspan := cellIdx1D_span_le_one I.radius_pos hm f (s 0)
      have hyspan := cellIdx1D_span_le_one I.radius_pos hm f (s 1)
      rw [← hce, cellIdx, Finset.mem_product]
      constructor
      · simp only [Xf, Finset.mem_insert, Finset.mem_singleton]
        omega
      · simp only [Yf, Finset.mem_insert, Finset.mem_singleton]
        omega
    have hX : Xf.card ≤ 1 + ix f := by
      dsimp only [Xf, ix]
      split_ifs with heq
      · rw [heq, Finset.pair_eq_singleton]; simp
      · exact (Finset.card_insert_le _ _).trans (by simp)
    have hY : Yf.card ≤ 1 + iy f := by
      dsimp only [Yf, iy]
      split_ifs with heq
      · rw [heq, Finset.pair_eq_singleton]; simp
      · exact (Finset.card_insert_le _ _).trans (by simp)
    have hix_le : ix f ≤ 1 := by dsimp only [ix]; split_ifs <;> omega
    have hiy_le : iy f ≤ 1 := by dsimp only [iy]; split_ifs <;> omega
    calc ((activeCells I m f).filter (fun e ↦
            ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card
        ≤ (Xf ×ˢ Yf).card := Finset.card_le_card hsub
      _ = Xf.card * Yf.card := Finset.card_product Xf Yf
      _ ≤ (1 + ix f) * (1 + iy f) := Nat.mul_le_mul hX hY
      _ ≤ 1 + 2 * ix f + iy f := by nlinarith only [hix_le, hiy_le]
  have hsum_ix : ∑ f ∈ Finset.range m, ix f ≤ 1 := by
    let Fx := (Finset.range m).filter (fun f ↦
      cellIdx1D I.radius m f (s 0 - I.radius) ≠ cellIdx1D I.radius m f (s 0 + I.radius))
    have hcard : Fx.card ≤ 1 := Finset.card_le_one.mpr (fun f₁ hf₁ f₂ hf₂ ↦
      cellIdx1D_split_unique I.radius_pos hm (s 0)
        (Finset.mem_range.mp (Finset.mem_filter.mp hf₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hf₂).1)
        (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2)
    have heq : ∑ f ∈ Finset.range m, ix f = Fx.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun f _ ↦ ?_)
      dsimp only [ix]
      by_cases h : cellIdx1D I.radius m f (s 0 - I.radius) =
          cellIdx1D I.radius m f (s 0 + I.radius) <;> simp [h]
    omega
  have hsum_iy : ∑ f ∈ Finset.range m, iy f ≤ 1 := by
    let Fy := (Finset.range m).filter (fun f ↦
      cellIdx1D I.radius m f (s 1 - I.radius) ≠ cellIdx1D I.radius m f (s 1 + I.radius))
    have hcard : Fy.card ≤ 1 := Finset.card_le_one.mpr (fun f₁ hf₁ f₂ hf₂ ↦
      cellIdx1D_split_unique I.radius_pos hm (s 1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hf₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hf₂).1)
        (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2)
    have heq : ∑ f ∈ Finset.range m, iy f = Fy.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun f _ ↦ ?_)
      dsimp only [iy]
      by_cases h : cellIdx1D I.radius m f (s 1 - I.radius) =
          cellIdx1D I.radius m f (s 1 + I.radius) <;> simp [h]
    omega
  calc ∑ f ∈ Finset.range m,
          ((activeCells I m f).filter (fun e ↦
            ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card
      ≤ ∑ f ∈ Finset.range m, (1 + 2 * ix f + iy f) :=
        Finset.sum_le_sum (fun f _ ↦ hper_f f)
    _ = ∑ _f ∈ Finset.range m, 1 + 2 * ∑ f ∈ Finset.range m, ix f +
          ∑ f ∈ Finset.range m, iy f := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ m + 3 := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        omega

/-- Average-cost bound across the `m` shifted grids (`main.tex:496-510`): the mean cost of the
`m` shifted solutions is at most `(1 + 3 / m) * OPT ≤ (1 + 4 / m) * OPT`. -/
theorem shifting_average_bound (I : MMTCInstance) {m : ℕ} (hm : 1 ≤ m)
    {Sstar : Finset Point2} (hopt : IsOptimal I Sstar)
    (sol : ℕ → ℤ × ℤ → Finset Point2)
    (hsol : ∀ f < m, ∀ e ∈ activeCells I m f,
      IsOptimal (I.withTargets (cellTargets I m f e)) (sol f e)) :
    (1 / (m : ℝ)) * ∑ f ∈ Finset.range m, totalCost I (roundSol I m f (sol f)) ≤
      (1 + 3 / (m : ℝ)) * totalCost I Sstar := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hper_f : ∀ f ∈ Finset.range m,
      totalCost I (roundSol I m f (sol f)) ≤
        ∑ s ∈ Sstar,
          (((activeCells I m f).filter (fun e ↦
            ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card : ℝ) *
          stationDist I.stations I.stations_nonempty s := by
    intro f hf
    have hf_lt : f < m := Finset.mem_range.mp hf
    have hbiU : totalCost I (roundSol I m f (sol f)) ≤
        ∑ e ∈ activeCells I m f, totalCost I (sol f e) :=
      totalCost_biUnion_le I (activeCells I m f) (sol f)
    have hcell : ∀ e ∈ activeCells I m f,
        totalCost I (sol f e) ≤
          ∑ s ∈ Sstar.filter (fun s ↦ ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius),
            stationDist I.stations I.stations_nonempty s := by
      intro e he
      let Se := Sstar.filter (fun s ↦ ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)
      have hSe_feas : IsFeasible (I.withTargets (cellTargets I m f e)) Se := by
        rw [isFeasible_iff]
        intro t ht
        have htI : t ∈ I.targets := (Finset.mem_filter.mp ht).1
        obtain ⟨s, hsS, hst⟩ := (isFeasible_iff.mp hopt.feasible) t htI
        exact ⟨s, Finset.mem_filter.mpr ⟨hsS, t, ht, hst⟩, hst⟩
      have hle := (hsol f hf_lt e he).cost_le hSe_feas
      simpa [totalCost_eq_sum] using hle
    have hswap :
        ∑ e ∈ activeCells I m f,
          ∑ s ∈ Sstar.filter (fun s ↦ ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius),
            stationDist I.stations I.stations_nonempty s =
        ∑ s ∈ Sstar,
          (((activeCells I m f).filter (fun e ↦
            ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card : ℝ) *
          stationDist I.stations I.stations_nonempty s := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact hbiU.trans ((Finset.sum_le_sum hcell).trans_eq hswap)
  have hsum :
      ∑ f ∈ Finset.range m, totalCost I (roundSol I m f (sol f)) ≤
        ((m : ℝ) + 3) * totalCost I Sstar := by
    calc ∑ f ∈ Finset.range m, totalCost I (roundSol I m f (sol f))
        ≤ ∑ f ∈ Finset.range m,
            ∑ s ∈ Sstar,
              (((activeCells I m f).filter (fun e ↦
                ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card : ℝ) *
              stationDist I.stations I.stations_nonempty s :=
          Finset.sum_le_sum hper_f
      _ = ∑ s ∈ Sstar,
            (∑ f ∈ Finset.range m,
              (((activeCells I m f).filter (fun e ↦
                ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card : ℝ)) *
            stationDist I.stations I.stations_nonempty s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ ↦ ?_)
          rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ Sstar, ((m : ℝ) + 3) * stationDist I.stations I.stations_nonempty s := by
          apply Finset.sum_le_sum
          intro s _
          have hcnt : ∑ f ∈ Finset.range m,
              (((activeCells I m f).filter (fun e ↦
                ∃ t ∈ cellTargets I m f e, dist s t ≤ I.radius)).card : ℝ) ≤ (m : ℝ) + 3 := by
            exact_mod_cast sensor_hitCells_sum_le I hm s
          exact mul_le_mul_of_nonneg_right hcnt (stationDist_nonneg s)
      _ = ((m : ℝ) + 3) * totalCost I Sstar := by
          rw [← Finset.mul_sum, ← totalCost_eq_sum]
  have hmul : (1 / (m : ℝ)) * (((m : ℝ) + 3) * totalCost I Sstar) =
      (1 + 3 / (m : ℝ)) * totalCost I Sstar := by
    field_simp [hm_pos.ne']
  calc (1 / (m : ℝ)) * ∑ f ∈ Finset.range m, totalCost I (roundSol I m f (sol f))
      ≤ (1 / (m : ℝ)) * (((m : ℝ) + 3) * totalCost I Sstar) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 + 3 / (m : ℝ)) * totalCost I Sstar := hmul

/-- **Theorem 4.1 (`thm:perf`, `main.tex:459-512`)**:
The shifting procedure with scaled shifts `(2fr, 2fr)` (`0 ≤ f < m`) returns a feasible solution
of cost at most `(1 + 4 / m) * OPT` (in fact at most `(1 + 3 / m) * OPT`). -/
theorem shifting_performance_guarantee (I : MMTCInstance) {m : ℕ} (hm : 1 ≤ m)
    {Sstar : Finset Point2} (hopt : IsOptimal I Sstar)
    (sol : ℕ → ℤ × ℤ → Finset Point2)
    (hsol : ∀ f < m, ∀ e ∈ activeCells I m f,
      IsOptimal (I.withTargets (cellTargets I m f e)) (sol f e)) :
    ∃ f < m,
      IsFeasible I (roundSol I m f (sol f)) ∧
      totalCost I (roundSol I m f (sol f)) ≤ (1 + 4 / (m : ℝ)) * totalCost I Sstar := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨f, hf_mem, hf_min⟩ := Finset.exists_min_image (Finset.range m)
    (fun g ↦ totalCost I (roundSol I m g (sol g))) hne
  have hf_lt : f < m := Finset.mem_range.mp hf_mem
  have hsum_ge : (m : ℝ) * totalCost I (roundSol I m f (sol f)) ≤
      ∑ g ∈ Finset.range m, totalCost I (roundSol I m g (sol g)) := by
    calc (m : ℝ) * totalCost I (roundSol I m f (sol f))
        = ∑ _g ∈ Finset.range m, totalCost I (roundSol I m f (sol f)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ g ∈ Finset.range m, totalCost I (roundSol I m g (sol g)) :=
          Finset.sum_le_sum (fun g hg ↦ hf_min g hg)
  have havg := shifting_average_bound I hm hopt sol hsol
  have hle3 : totalCost I (roundSol I m f (sol f)) ≤ (1 + 3 / (m : ℝ)) * totalCost I Sstar := by
    have h1 : totalCost I (roundSol I m f (sol f)) ≤
        (1 / (m : ℝ)) * ∑ g ∈ Finset.range m, totalCost I (roundSol I m g (sol g)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]
      exact hsum_ge
    exact h1.trans havg
  have hle4 : totalCost I (roundSol I m f (sol f)) ≤ (1 + 4 / (m : ℝ)) * totalCost I Sstar := by
    have hnn : 0 ≤ totalCost I Sstar := totalCost_nonneg I Sstar
    have h34 : 3 / (m : ℝ) ≤ 4 / (m : ℝ) := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
    nlinarith only [hle3, hnn, h34]
  exact ⟨f, hf_lt, roundSol_feasible I m f (sol f) (fun e he ↦ (hsol f hf_lt e he).feasible), hle4⟩

/-- **Section 4.3 Combined PTAS Theorem (`sect:running-time`, `main.tex:514-524`)**:
For every $k$-MMTC instance `I` and every `ε > 0`, choosing `m = max 1 ⌈4 / ε⌉₊` and solving
each active cell via the width-`2r` dynamic programming algorithm `dpA` with strip bound
`L = 2268 * (m + 1) + 193 * k` yields a feasible solution `S_out` of cost at most
`(1 + ε) * OPT`, while every active cell's DP returns the exact cell optimum and the total
number of DP transitions summed over all `m` shifts and all active cells is at most
`m ^ 2 * |T| * (28 * |T| ^ 2 + 1) ^ (2 * L)`. -/
theorem ptas_approximation_and_complexity (I : MMTCInstance) {ε : ℝ} (hε : 0 < ε)
    {Sstar : Finset Point2} (hopt : IsOptimal I Sstar) :
    let m : ℕ := max 1 ⌈4 / ε⌉₊
    let L : ℕ := stripCardBound m I.stations.card
    ∃ S_out : Finset Point2,
      IsFeasible I S_out ∧
      totalCost I S_out ≤ (1 + ε) * totalCost I Sstar ∧
      (∀ f < m, ∀ e ∈ activeCells I m f,
        ∀ S_e : Finset Point2, IsOptimal (I.withTargets (cellTargets I m f e)) S_e →
          dpA I (cellTargets I m f e)
            ((((2 * (m : ℤ) * e.1 + 2 * (f : ℤ)) : ℤ) : ℝ) * I.radius)
            ((((2 * (m : ℤ) * e.2 + 2 * (f : ℤ)) : ℤ) : ℝ) * I.radius) m L (m - 1) =
            some (totalCost I S_e)) ∧
      (∑ f ∈ Finset.range m, ∑ e ∈ activeCells I m f,
        ∑ i ∈ Finset.range m,
          (dpStates (stripSubareas (cellTargets I m f e)
            ((((2 * (m : ℤ) * e.1 + 2 * (f : ℤ)) : ℤ) : ℝ) * I.radius)
            ((((2 * (m : ℤ) * e.2 + 2 * (f : ℤ)) : ℤ) : ℝ) * I.radius)
            I.radius m i) L).card *
          (dpStates (stripSubareas (cellTargets I m f e)
            ((((2 * (m : ℤ) * e.1 + 2 * (f : ℤ)) : ℤ) : ℝ) * I.radius)
            ((((2 * (m : ℤ) * e.2 + 2 * (f : ℤ)) : ℤ) : ℝ) * I.radius)
            I.radius m (i - 1)) L).card) ≤
        m ^ 2 * I.targets.card * (28 * I.targets.card ^ 2 + 1) ^ (2 * L) := by
  intro m L
  have hm : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h4m_le : 4 / (m : ℝ) ≤ ε := by
    have hceil : 4 / ε ≤ (m : ℝ) := (Nat.le_ceil (4 / ε)).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hm_pos]
    rw [div_le_iff₀ hε] at hceil
    linarith
  let sol : ℕ → ℤ × ℤ → Finset Point2 := fun f e ↦
    Classical.choose (exists_optimal_solution (I.withTargets (cellTargets I m f e)))
  have hsol : ∀ f < m, ∀ e ∈ activeCells I m f,
      IsOptimal (I.withTargets (cellTargets I m f e)) (sol f e) :=
    fun f _ e _ ↦
      Classical.choose_spec (exists_optimal_solution (I.withTargets (cellTargets I m f e)))
  obtain ⟨f, _, hfeas, hle4⟩ := shifting_performance_guarantee I hm hopt sol hsol
  refine ⟨roundSol I m f (sol f), hfeas, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ totalCost I Sstar := totalCost_nonneg I Sstar
    nlinarith only [hle4, h4m_le, hnn]
  · intro f' _ e _ S_e hopt_e
    have hTsub : ∀ t ∈ cellTargets I m f' e,
        t ∈ halfOpenSquare ((((2 * (m : ℤ) * e.1 + 2 * (f' : ℤ)) : ℤ) : ℝ) * I.radius)
          ((((2 * (m : ℤ) * e.2 + 2 * (f' : ℤ)) : ℤ) : ℝ) * I.radius)
          (2 * (m : ℝ) * I.radius) := fun t ht ↦
      mem_halfOpenSquare_iff.mpr (mem_gridCell_iff.mp (cellTargets_subset_gridCell I hm f' e t ht))
    exact dpA_optimal I hm le_rfl hTsub hopt_e
  · calc ∑ f' ∈ Finset.range m, ∑ e ∈ activeCells I m f',
            ∑ i ∈ Finset.range m,
              (dpStates (stripSubareas (cellTargets I m f' e)
                ((((2 * (m : ℤ) * e.1 + 2 * (f' : ℤ)) : ℤ) : ℝ) * I.radius)
                ((((2 * (m : ℤ) * e.2 + 2 * (f' : ℤ)) : ℤ) : ℝ) * I.radius)
                I.radius m i) L).card *
              (dpStates (stripSubareas (cellTargets I m f' e)
                ((((2 * (m : ℤ) * e.1 + 2 * (f' : ℤ)) : ℤ) : ℝ) * I.radius)
                ((((2 * (m : ℤ) * e.2 + 2 * (f' : ℤ)) : ℤ) : ℝ) * I.radius)
                I.radius m (i - 1)) L).card
        ≤ ∑ f' ∈ Finset.range m, ∑ e ∈ activeCells I m f',
            m * (28 * (cellTargets I m f' e).card ^ 2 + 1) ^ (2 * L) := by
          refine Finset.sum_le_sum (fun f' _ ↦ Finset.sum_le_sum (fun e _ ↦ ?_))
          exact dp_transition_count_bound _ _ _ I.radius_pos m L
      _ ≤ ∑ f' ∈ Finset.range m, ∑ _e ∈ activeCells I m f',
            m * (28 * I.targets.card ^ 2 + 1) ^ (2 * L) := by
          refine Finset.sum_le_sum (fun f' _ ↦ Finset.sum_le_sum (fun e _ ↦ ?_))
          have hsub : (cellTargets I m f' e).card ≤ I.targets.card :=
            Finset.card_le_card (Finset.filter_subset _ I.targets)
          exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left hsub 2)) 1) _)
      _ ≤ ∑ _f' ∈ Finset.range m,
            I.targets.card * (m * (28 * I.targets.card ^ 2 + 1) ^ (2 * L)) := by
          refine Finset.sum_le_sum (fun f' _ ↦ ?_)
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (activeCells_card_le I m f')
      _ = m ^ 2 * I.targets.card * (28 * I.targets.card ^ 2 + 1) ^ (2 * L) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring

/-- Joint non-vacuity witness: a concrete non-degenerate $k$-MMTC instance with `2` distinct
stations, `3` distinct targets, radius `r = 1`, strictly positive optimal cost, and explicit
instantiation of the main sensor-bound, DP, and PTAS theorems. -/
theorem nonvacuity_mmtc_instance :
    ∃ I : MMTCInstance, ∃ Sstar : Finset Point2,
      I.stations.card = 2 ∧
      I.targets.card = 3 ∧
      I.radius = 1 ∧
      IsOptimal I Sstar ∧
      0 < totalCost I Sstar ∧
      ∃ S_out : Finset Point2,
        IsFeasible I S_out ∧
        totalCost I S_out ≤ (3 / 2 : ℝ) * totalCost I Sstar := by
  classical
  let p₁ : Point2 := mkPoint 0 0
  let p₂ : Point2 := mkPoint 10 0
  let t₁ : Point2 := mkPoint 3 0
  let t₂ : Point2 := mkPoint 4 0
  let t₃ : Point2 := mkPoint 13 0
  let I : MMTCInstance :=
    { stations := {p₁, p₂}
      stations_nonempty := Finset.insert_nonempty _ _
      targets := {t₁, t₂, t₃}
      radius := 1
      radius_pos := by norm_num }
  have hpne : p₁ ≠ p₂ := by
    intro h
    have := congrArg (fun q : Point2 ↦ q 0) h
    simp [p₁, p₂] at this
  have ht12 : t₁ ≠ t₂ := by
    intro h; have := congrArg (fun q : Point2 ↦ q 0) h; simp [t₁, t₂] at this
  have ht13 : t₁ ≠ t₃ := by
    intro h; have := congrArg (fun q : Point2 ↦ q 0) h; simp [t₁, t₃] at this
  have ht23 : t₂ ≠ t₃ := by
    intro h; have := congrArg (fun q : Point2 ↦ q 0) h; simp [t₂, t₃] at this
  obtain ⟨Sstar, hopt⟩ := exists_optimal_solution I
  have hcost_pos : 0 < totalCost I Sstar := by
    obtain ⟨s, hsS, hst⟩ := (isFeasible_iff.mp hopt.feasible) t₁ (Finset.mem_insert_self _ _)
    have hs0 : 2 ≤ s 0 ∧ s 0 ≤ 4 := by
      have hsq := (dist_le_iff_sq_le (by norm_num : (0 : ℝ) ≤ 1)).mp hst
      simp only [t₁, mkPoint_zero, mkPoint_one] at hsq
      constructor <;> nlinarith only [hsq, sq_nonneg (s 1)]
    have hsp1 : 2 ≤ dist s p₁ := by
      have hsq : (2 : ℝ) ^ 2 ≤ dist s p₁ ^ 2 := by
        rw [dist_sq_eq]; simp only [p₁, mkPoint_zero, mkPoint_one]
        nlinarith only [hs0.1, sq_nonneg (s 1)]
      nlinarith only [hsq, dist_nonneg (x := s) (y := p₁)]
    have hsp2 : 6 ≤ dist s p₂ := by
      have hsq : (6 : ℝ) ^ 2 ≤ dist s p₂ ^ 2 := by
        rw [dist_sq_eq]; simp only [p₂, mkPoint_zero, mkPoint_one]
        nlinarith only [hs0.2, sq_nonneg (s 1)]
      nlinarith only [hsq, dist_nonneg (x := s) (y := p₂)]
    have hsd : 2 ≤ stationDist I.stations I.stations_nonempty s := by
      obtain ⟨q, hq, hEq⟩ := exists_nearest_station I.stations I.stations_nonempty s
      rw [hEq]
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> linarith
    have hmono : totalCost I {s} ≤ totalCost I Sstar :=
      totalCost_mono (Finset.singleton_subset_iff.mpr hsS)
    rw [totalCost_eq_sum, Finset.sum_singleton] at hmono
    linarith only [hsd, hmono]
  obtain ⟨S_out, hfeas, hle, _, _⟩ :=
    ptas_approximation_and_complexity I (ε := 1 / 2) (by norm_num) hopt
  refine ⟨I, Sstar, ?_, ?_, rfl, hopt, hcost_pos, S_out, hfeas, ?_⟩
  · simp [I, hpne]
  · simp [I, ht12, ht13, ht23]
  · norm_num at hle ⊢; exact hle

end ShiftingAndPTAS

end Papers.arxiv_2305_03946

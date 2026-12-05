module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed points of four generalized contractive mappings in ordered partial metric
   spaces", arXiv:2308.02523 (v1), https://arxiv.org/abs/2308.02523. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02523.OrderedPartialMetric
public import PaperLib.Topology.FixedPoint.IntegralContraction

import Mathlib.Tactic

/-!
# Common Fixed Points of Four Generalized Contractive Mappings

This module formalizes Section 2 of Talat Nazir and Sergei Silvestrov, *Unique common fixed
points of four generalized contractive mappings in ordered partial metric spaces*
(`arXiv:2308.02523v1`), under standard Lean axioms on canonical `Mathlib` and `PaperLib`
carriers:

1. **`fourMapMax`**: definition, unfolding API, nonnegativity, upper bounds, monotonicity in the
   distance function, and symmetry under `(f, S) ↔ (g, T)`.
2. **Theorem 2.1 (`NaSeTheorem2.1.`)**: `exists_commonFixedPt_fourMaps` and
   `existsUnique_commonFixedPt_fourMaps_iff_wellOrdered`, covering all four continuity branches
   (`f`, `S`, `g`, `T`).
3. **Corollary 2.3 (`NaSeCorollary2.3`)**: `exists_commonFixedPt_fourMaps_pair` and
   `existsUnique_commonFixedPt_fourMaps_pair_iff`.
4. **Corollary 2.4 (`NaSeCorollary2.4.`)**: `isDoricPsi_integral_comp`,
   `isDoricPhi_integral_comp`, `exists_commonFixedPt_fourMaps_integral`, and
   `existsUnique_commonFixedPt_fourMaps_integral_iff`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2308_02523

/-! ### Four-Map Contractive Quantity `fourMapMax` -/

section FourMapMax

/-- The four-map generalized contractive quantity
$M_p(x, y) = \max\bigl\{p(Sx, Ty),\, p(fx, Sx),\, p(gy, Ty),\,
\tfrac{1}{2}(p(Sx, gy) + p(fx, Ty))\bigr\}$. -/
@[expose]
noncomputable def fourMapMax {X : Type*} (p : X → X → ℝ) (f g S T : X → X) (x y : X) : ℝ :=
  max (p (S x) (T y))
    (max (p (f x) (S x)) (max (p (g y) (T y)) ((p (S x) (g y) + p (f x) (T y)) / 2)))

/-- Definitional unfolding of `fourMapMax`. -/
lemma fourMapMax_def {X : Type*} (p : X → X → ℝ) (f g S T : X → X) :
    fourMapMax p f g S T = fun x y ↦ max (p (S x) (T y))
      (max (p (f x) (S x)) (max (p (g y) (T y)) ((p (S x) (g y) + p (f x) (T y)) / 2))) :=
  rfl

/-- Pointwise evaluation of `fourMapMax`. -/
@[simp, grind =]
lemma fourMapMax_apply {X : Type*} (p : X → X → ℝ) (f g S T : X → X) (x y : X) :
    fourMapMax p f g S T x y =
      max (p (S x) (T y))
        (max (p (f x) (S x)) (max (p (g y) (T y)) ((p (S x) (g y) + p (f x) (T y)) / 2))) :=
  rfl

/-- The first component $p(Sx, Ty)$ is bounded above by `fourMapMax p f g S T x y`. -/
lemma apply_le_fourMapMax {X : Type*} (p : X → X → ℝ) (f g S T : X → X) (x y : X) :
    p (S x) (T y) ≤ fourMapMax p f g S T x y :=
  le_max_left _ _

/-- The left displacement $p(fx, Sx)$ is bounded above by `fourMapMax p f g S T x y`. -/
lemma left_self_le_fourMapMax {X : Type*} (p : X → X → ℝ) (f g S T : X → X) (x y : X) :
    p (f x) (S x) ≤ fourMapMax p f g S T x y :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- The right displacement $p(gy, Ty)$ is bounded above by `fourMapMax p f g S T x y`. -/
lemma right_self_le_fourMapMax {X : Type*} (p : X → X → ℝ) (f g S T : X → X) (x y : X) :
    p (g y) (T y) ≤ fourMapMax p f g S T x y :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- The cross average $\tfrac{1}{2}(p(Sx, gy) + p(fx, Ty))$ is bounded above by
`fourMapMax p f g S T x y`. -/
lemma avg_le_fourMapMax {X : Type*} (p : X → X → ℝ) (f g S T : X → X) (x y : X) :
    (p (S x) (g y) + p (f x) (T y)) / 2 ≤ fourMapMax p f g S T x y :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Upper-bound characterization of `fourMapMax`. -/
lemma fourMapMax_le_iff {X : Type*} {p : X → X → ℝ} {f g S T : X → X} {x y : X} {r : ℝ} :
    fourMapMax p f g S T x y ≤ r ↔
      p (S x) (T y) ≤ r ∧ p (f x) (S x) ≤ r ∧ p (g y) (T y) ≤ r ∧
        (p (S x) (g y) + p (f x) (T y)) / 2 ≤ r := by
  simp only [fourMapMax_apply, max_le_iff]

/-- Nonnegativity of `fourMapMax` for a partial metric $p$. -/
lemma fourMapMax_nonneg {X : Type*} {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (f g S T : X → X) (x y : X) : 0 ≤ fourMapMax p f g S T x y :=
  (hp.nonneg (S x) (T y)).trans (apply_le_fourMapMax p f g S T x y)

/-- Pointwise monotonicity of `fourMapMax` in the distance function $p$. -/
lemma fourMapMax_mono {X : Type*} {p₁ p₂ : X → X → ℝ} (hp : ∀ a b, p₁ a b ≤ p₂ a b)
    (f g S T : X → X) (x y : X) : fourMapMax p₁ f g S T x y ≤ fourMapMax p₂ f g S T x y := by
  rw [fourMapMax_le_iff]
  exact ⟨(hp _ _).trans (apply_le_fourMapMax p₂ f g S T x y),
    (hp _ _).trans (left_self_le_fourMapMax p₂ f g S T x y),
    (hp _ _).trans (right_self_le_fourMapMax p₂ f g S T x y),
    (div_le_div_of_nonneg_right (add_le_add (hp _ _) (hp _ _)) (by norm_num)).trans
      (avg_le_fourMapMax p₂ f g S T x y)⟩

/-- Symmetry of `fourMapMax` under swapping $(f, S, x)$ and $(g, T, y)$ for a partial metric. -/
theorem fourMapMax_swap {X : Type*} {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (f g S T : X → X) (x y : X) :
    fourMapMax p g f T S y x = fourMapMax p f g S T x y := by
  simp only [fourMapMax_apply, hp.symm (T y) (S x), hp.symm (T y) (f x), hp.symm (g y) (S x),
    add_comm (p (f x) (T y)) (p (S x) (g y)), max_left_comm (p (g y) (T y)) (p (f x) (S x))]

end FourMapMax

/-! ### Auxiliary Dorić and Metric-Like Convergence Lemmas -/

section Helpers

private lemma doric_zero_of_le_sub_of_le {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hle : ψ s ≤ ψ t - φ t) : s = 0 := by
  by_contra hs_ne
  have hs_pos : 0 < s := lt_of_le_of_ne (ht.trans hts) (Ne.symm hs_ne)
  have hmono : ψ t ≤ ψ s := hψ.monotoneOn ht (ht.trans hts) hts
  have ht0 : t = 0 := (hφ.map_eq_zero_iff ht).mp (le_antisymm (by linarith) (hφ.map_nonneg ht))
  rw [ht0, hψ.map_zero, hφ.map_zero, sub_zero] at hle
  exact (hψ.map_pos hs_pos).not_ge hle

private lemma doric_le_of_le_sub_between {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htmax : t ≤ max a b)
    (hle : ψ b ≤ ψ t - φ t) : b ≤ a := by
  by_contra hnot
  have hab : a < b := lt_of_not_ge hnot
  rw [max_eq_right hab.le] at htmax
  have hb0 : b = 0 := doric_zero_of_le_sub_of_le hψ hφ (ha.trans hat) htmax hle
  linarith

private lemma doric_eq_zero_of_le_limsup {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {a b c : ℕ → ℝ} {L : ℝ} (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ n, 0 ≤ b n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L))
    (hbc : ∀ᶠ n in atTop, b n ≤ c n) (hineq : ∀ᶠ n in atTop, ψ (a n) ≤ ψ (b n) - φ (b n)) :
    L = 0 := by
  have hL_nn : 0 ≤ L := ge_of_tendsto' ha ha_nn
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
  have hbdd : ∀ᶠ n in atTop, b n ≤ L + 1 := by
    filter_upwards [hbc, hc.eventually (Iio_mem_nhds (lt_add_one L))] with n hn1 hn2
    exact hn1.trans hn2.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbdd.and (hbc.and hineq))
  obtain ⟨b_lim, hb_mem, u, hu_mono, hu_tend⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k ↦ b (k + N)) fun k ↦
      ⟨hb_nn (k + N), (hN (k + N) (Nat.le_add_left N k)).1⟩
  let idx : ℕ → ℕ := fun k ↦ u k + N
  have hidx_top : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (u k) N) hu_mono.tendsto_atTop
  have hidx_ge : ∀ k, N ≤ idx k := fun k ↦ Nat.le_add_left N (u k)
  have ha_sub : Tendsto (fun k ↦ a (idx k)) atTop (𝓝 L) := ha.comp hidx_top
  have hb_le_L : b_lim ≤ L := le_of_tendsto_of_tendsto hu_tend (hc.comp hidx_top)
    (Eventually.of_forall fun k ↦ (hN (idx k) (hidx_ge k)).2.1)
  have hb_lim_nn : 0 ≤ b_lim := hb_mem.1
  have ha_within : Tendsto (fun k ↦ a (idx k)) atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_sub
      (Eventually.of_forall fun k ↦ ha_nn (idx k))
  have hb_within : Tendsto (fun k ↦ b (idx k)) atTop (𝓝[Ici 0] b_lim) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
      (Eventually.of_forall fun k ↦ hb_nn (idx k))
  have hψa : Tendsto (fun k ↦ ψ (a (idx k))) atTop (𝓝 (ψ L)) :=
    (hψ.continuousOn L hL_nn).tendsto.comp ha_within
  have hψb : Tendsto (fun k ↦ ψ (b (idx k))) atTop (𝓝 (ψ b_lim)) :=
    (hψ.continuousOn b_lim hb_lim_nn).tendsto.comp hb_within
  rcases hb_lim_nn.eq_or_lt with rfl | hb_pos
  · have hle : ψ L ≤ ψ 0 := le_of_tendsto_of_tendsto hψa hψb (Eventually.of_forall fun k ↦ by
      have hk := (hN (idx k) (hidx_ge k)).2.2
      have hφ_nn := hφ.map_nonneg (hb_nn (idx k))
      linarith)
    rw [hψ.map_zero] at hle
    exact (hψ.map_pos hL_pos).not_ge hle
  · have hφb_pos : 0 < φ b_lim := hφ.map_pos hb_pos
    have hψ_le : ψ b_lim ≤ ψ L := hψ.monotoneOn hb_lim_nn hL_nn hb_le_L
    have hlt_half : ∀ᶠ k in atTop, ψ (b (idx k)) - ψ (a (idx k)) < φ b_lim / 2 :=
      (hψb.sub hψa).eventually (Iio_mem_nhds (by linarith))
    have hgt_half : ∀ᶠ k in atTop, φ b_lim / 2 < φ (b (idx k)) :=
      hb_within.eventually (hφ.lowerSemicontinuousOn b_lim hb_lim_nn (φ b_lim / 2)
        (half_lt_self hφb_pos))
    obtain ⟨k, h1, h2⟩ := (hlt_half.and hgt_half).exists
    have h3 := (hN (idx k) (hidx_ge k)).2.2
    linarith

private lemma tendsto_metricLike_of_tendsto_right {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsMetricLike p) {a b c : ℕ → X} {L : ℝ}
    (hab : Tendsto (fun k ↦ p (a k) (b k)) atTop (𝓝 L))
    (hbc : Tendsto (fun k ↦ p (b k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ p (a k) (c k)) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hab.sub hbc)
    (by simpa using hab.add hbc) (fun k ↦ ?_) (fun k ↦ hp.triangle (a k) (c k) (b k))
  have htri := hp.triangle (a k) (b k) (c k)
  rw [hp.symm (c k) (b k)] at htri; linarith

private lemma tendsto_metricLike_of_tendsto_left {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsMetricLike p) {a b c : ℕ → X} {L : ℝ}
    (hab : Tendsto (fun k ↦ p (a k) (b k)) atTop (𝓝 L))
    (hac : Tendsto (fun k ↦ p (a k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ p (c k) (b k)) atTop (𝓝 L) := by
  have hab' : Tendsto (fun k ↦ p (b k) (a k)) atTop (𝓝 L) := by simpa only [hp.symm] using hab
  simpa only [hp.symm] using tendsto_metricLike_of_tendsto_right hp hab' hac

private lemma exists_ordered_subseq_of_not_tendsto_zero {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsMetricLike p) {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ p (x n) (x (n + 1))) atTop (𝓝 0))
    (hdiag : Tendsto (fun n ↦ p (x n) (x n)) atTop (𝓝 0))
    (hnot : ¬ Tendsto (fun q : ℕ × ℕ ↦ p (x q.1) (x q.2)) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k ≤ n k ∧ n k < m k) ∧
      Tendsto (fun k ↦ p (x (m k)) (x (n k))) atTop (𝓝 ε) := by
  classical
  have hε_ex : ∃ ε > 0, ∀ N : ℕ, ∃ a ≥ N, ∃ b ≥ N, ε ≤ p (x a) (x b) := by
    by_contra hall; push Not at hall; apply hnot; rw [Metric.tendsto_nhds]; intro ε hε
    rcases hall ε hε with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr ⟨Ici N, Ici_mem_atTop N, Ici N, Ici_mem_atTop N,
      fun q hq ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hp.nonneg _ _)]
    exact hN q.1 hq.1 q.2 hq.2
  rcases hε_ex with ⟨ε, hε, hfail⟩
  rcases eventually_atTop.mp (hdiag.eventually (Iio_mem_nhds hε)) with ⟨N₀, hN₀⟩
  have hpair : ∀ k : ℕ, ∃ n ≥ max k N₀, ∃ m > n, ε ≤ p (x m) (x n) := fun k ↦ by
    rcases hfail (max k N₀) with ⟨a, ha, b, hb, hab⟩
    have hne : a ≠ b := fun h ↦ by
      subst h; exact lt_irrefl _ ((hN₀ a ((le_max_right k N₀).trans ha)).trans_le hab)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, ha, b, hlt, by rwa [hp.symm]⟩
    · exact ⟨b, hb, a, hgt, hab⟩
  choose n hn_ge hn_ex using hpair
  let m : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
  have hm_spec : ∀ k, n k < m k ∧ ε ≤ p (x (m k)) (x (n k)) := fun k ↦ Nat.find_spec (hn_ex k)
  have hprev_lt : ∀ k, p (x (m k - 1)) (x (n k)) < ε := fun k ↦ by
    have hlt : n k < m k := (hm_spec k).1
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with heq | hgt
    · rw [← heq]; exact hN₀ (n k) ((le_max_right k N₀).trans (hn_ge k))
    · have hmin := Nat.find_min (hn_ex k) (Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.zero_lt_one)
      push Not at hmin; exact hmin hgt
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_left k N₀).trans (hn_ge k)) tendsto_id
  have hm_prev_top : Tendsto (fun k ↦ m k - 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_sub_one_of_lt (hm_spec k).1) hn_top
  have hstep_mprev : Tendsto (fun k ↦ p (x (m k - 1)) (x (m k))) atTop (𝓝 0) :=
    (hstep.comp hm_prev_top).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.sub_add_cancel (Nat.one_le_of_lt (hm_spec k).1)]
  refine ⟨ε, hε, m, n, fun k ↦ ⟨(le_max_left k N₀).trans (hn_ge k), (hm_spec k).1⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hstep_mprev.add (tendsto_const_nhds (x := ε)))
      (fun k ↦ (hm_spec k).2) (fun k ↦ ?_)⟩
  have htri := hp.triangle (x (m k)) (x (n k)) (x (m k - 1))
  rw [hp.symm (x (m k)) (x (m k - 1))] at htri; linarith [hprev_lt k]

private lemma tendsto_of_metricCompatible_continuous {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsPartialMetric p) {A B : X → X} {u : ℕ → X} {z : X}
    (hcompat : @Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace A B)
    (hA_cont : @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace A)
    (hAu : Tendsto (fun k ↦ A (u k)) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace z))
    (hBu : Tendsto (fun k ↦ B (u k)) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace z)) :
    Tendsto (fun k ↦ B (A (u k))) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (A z)) := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  have hAB : Tendsto (fun k ↦ A (B (u k))) atTop (𝓝 (A z)) := (hA_cont.tendsto z).comp hBu
  have hcomp_seq := hcompat u z hAu hBu
  rw [tendsto_iff_dist_tendsto_zero]
  have hAB_dist : Tendsto (fun k ↦ dist (A (B (u k))) (A z)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hAB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hcomp_seq.add hAB_dist) (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
  have htri := dist_triangle (B (A (u k))) (A (B (u k))) (A z)
  rwa [dist_comm (B (A (u k))) (A (B (u k)))] at htri

private lemma tendsto_fourMapMax_of_tendsto {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsPartialMetric p) {f g S T : X → X} {a b : ℕ → X} {u₁ u₂ v₁ v₂ : X}
    (hSa : Tendsto (fun k ↦ S (a k)) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u₁))
    (hfa : Tendsto (fun k ↦ f (a k)) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u₂))
    (hTb : Tendsto (fun k ↦ T (b k)) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace v₁))
    (hgb : Tendsto (fun k ↦ g (b k)) atTop
      (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace v₂)) :
    Tendsto (fun k ↦ fourMapMax p f g S T (a k) (b k)) atTop
      (𝓝 (max (p u₁ v₁) (max (p u₂ u₁) (max (p v₂ v₁) ((p u₁ v₂ + p u₂ v₁) / 2))))) := by
  have h1 := hp.tendsto_apply_of_tendsto_partialSymm hSa hTb
  have h2 := hp.tendsto_apply_of_tendsto_partialSymm hfa hSa
  have h3 := hp.tendsto_apply_of_tendsto_partialSymm hgb hTb
  have h4 := ((hp.tendsto_apply_of_tendsto_partialSymm hSa hgb).add
    (hp.tendsto_apply_of_tendsto_partialSymm hfa hTb)).div_const 2
  simpa only [fourMapMax_apply] using h1.max (h2.max (h3.max h4))

private lemma max_partial_self_eq {X : Type*} {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (a b : X) :
    max (p a b) (max (p a a) (max (p b b) ((p a b + p a b) / 2))) = p a b := by
  have havg : (p a b + p a b) / 2 = p a b := by ring
  rw [havg, max_eq_right (hp.self_le_right a b), max_eq_right (hp.self_le a b), max_self]

private lemma max_partial_left_eq {X : Type*} {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (a b : X) :
    max (p b b) (max (p a b) (max (p b b) ((p b b + p a b) / 2))) = p a b := by
  have h1 : max (p b b) ((p b b + p a b) / 2) = (p b b + p a b) / 2 :=
    max_eq_right (by linarith [hp.self_le_right a b])
  have h2 : max (p a b) ((p b b + p a b) / 2) = p a b :=
    max_eq_left (by linarith [hp.self_le_right a b])
  rw [h1, h2, max_eq_right (hp.self_le_right a b)]

end Helpers

/-! ### Shared Four-Map Iteration, Compatibility, and Uniqueness Core -/

section Core

private theorem exists_commonFixedPt_fourMaps_branch_i_core {X : Type*} [Nonempty X]
    [PartialOrder X] {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (hcomp : Metric.IsMetricLikeComplete p) {f g S T : X → X}
    (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {M : X → X → ℝ} (hM_lb : ∀ x y : X, p (S x) (T y) ≤ M x y)
    (hM_ub : ∀ x y : X, M x y ≤ fourMapMax p f g S T x y)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) → ψ (p (f x) (g y)) ≤ ψ (M x y) - φ (M x y))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hcompat_fS : @Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S)
    (hcont_fS :
      @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
          hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
        @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
          hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S)
    (hweak_gT : Function.WeaklyCompatible g T) :
    ∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  choose nextT hT_eq using fun u : X ↦ h_fT ⟨u, rfl⟩
  choose nextS hS_eq using fun u : X ↦ h_gS ⟨u, rfl⟩
  let x : ℕ → X := Nat.rec x₀ fun n prev ↦ if Even n then nextT prev else nextS prev
  let y : ℕ → X := fun n ↦ Nat.casesOn n (S x₀) fun k ↦ if Even k then f (x k) else g (x k)
  have hx_odd_T : ∀ k, T (x (2 * k + 1)) = f (x (2 * k)) := fun k ↦ by
    change T (if Even (2 * k) then nextT (x (2 * k)) else nextS (x (2 * k))) = f (x (2 * k))
    simp only [even_two_mul, ↓reduceIte]; exact hT_eq (x (2 * k))
  have hx_even_S : ∀ k, S (x (2 * k + 2)) = g (x (2 * k + 1)) := fun k ↦ by
    change S (if Even (2 * k + 1) then nextT (x (2 * k + 1)) else nextS (x (2 * k + 1))) =
      g (x (2 * k + 1))
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]; exact hS_eq (x (2 * k + 1))
  have hy_odd : ∀ k, y (2 * k + 1) = f (x (2 * k)) := fun k ↦ by
    change (if Even (2 * k) then f (x (2 * k)) else g (x (2 * k))) = f (x (2 * k))
    simp only [even_two_mul, ↓reduceIte]
  have hy_even_succ : ∀ k, y (2 * k + 2) = g (x (2 * k + 1)) := fun k ↦ by
    change (if Even (2 * k + 1) then f (x (2 * k + 1)) else g (x (2 * k + 1))) =
      g (x (2 * k + 1))
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
  have hy_T : ∀ k, T (x (2 * k + 1)) = y (2 * k + 1) := fun k ↦ (hx_odd_T k).trans (hy_odd k).symm
  have hy_S : ∀ k, S (x (2 * k)) = y (2 * k) := fun k ↦ by
    cases k with
    | zero => rfl
    | succ k' => exact (hx_even_S k').trans (hy_even_succ k').symm
  have hx_succ_le : ∀ n, x (n + 1) ≤ x n := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      exact (hT_dom.apply (x (2 * k + 1))).trans ((hx_odd_T k).symm ▸ hf_dom.apply (x (2 * k)))
    · refine (hS_dom.apply (x (2 * k + 2))).trans ?_
      exact (hx_even_S k).symm ▸ hg_dom.apply (x (2 * k + 1))
  have hx_anti : Antitone x := antitone_nat_of_succ_le hx_succ_le
  let a : ℕ → ℝ := fun n ↦ p (y n) (y (n + 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun _ ↦ hp.nonneg _ _
  have ha_between : ∀ n, ∃ t : ℝ,
      a n ≤ t ∧ t ≤ max (a n) (a (n + 1)) ∧ ψ (a (n + 1)) ≤ ψ t - φ t := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      have hM : fourMapMax p f g S T (x (2 * k)) (x (2 * k + 1)) =
          max (a (2 * k)) (a (2 * k + 1)) := by
        rw [fourMapMax_apply, hy_S k, hy_T k, ← hy_odd k, ← hy_even_succ k,
          hp.symm (y (2 * k + 1)) (y (2 * k)), hp.symm (y (2 * k + 2)) (y (2 * k + 1))]
        have havg : (p (y (2 * k)) (y (2 * k + 2)) + p (y (2 * k + 1)) (y (2 * k + 1))) / 2 ≤
            max (a (2 * k)) (a (2 * k + 1)) := by
          have htri := hp.triangle (y (2 * k)) (y (2 * k + 1)) (y (2 * k + 2))
          have h1 : a (2 * k) ≤ max (a (2 * k)) (a (2 * k + 1)) := le_max_left _ _
          have h2 : a (2 * k + 1) ≤ max (a (2 * k)) (a (2 * k + 1)) := le_max_right _ _
          dsimp only [a] at h1 h2; linarith
        exact le_antisymm (max_le (le_max_left _ _) (max_le (le_max_left _ _)
          (max_le (le_max_right _ _) havg)))
          (max_le (le_max_left _ _)
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hc := hcontr (x (2 * k)) (x (2 * k + 1)) (Or.inr (hx_succ_le (2 * k)))
      rw [← hy_odd k, ← hy_even_succ k] at hc
      refine ⟨M (x (2 * k)) (x (2 * k + 1)), ?_, (hM_ub _ _).trans_eq hM, hc⟩
      simpa only [hy_S k, hy_T k] using hM_lb (x (2 * k)) (x (2 * k + 1))
    · have hk2 : 2 * k + 2 = 2 * (k + 1) := by omega
      have hfy : f (x (2 * k + 2)) = y (2 * k + 3) := by
        rw [hk2, ← hy_odd (k + 1), show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      have hM : fourMapMax p f g S T (x (2 * k + 2)) (x (2 * k + 1)) =
          max (a (2 * k + 1)) (a (2 * k + 2)) := by
        rw [fourMapMax_apply, hk2, hy_S (k + 1), ← hk2, hy_T k, hfy, ← hy_even_succ k,
          hp.symm (y (2 * k + 2)) (y (2 * k + 1)), hp.symm (y (2 * k + 3)) (y (2 * k + 2))]
        have havg : (p (y (2 * k + 2)) (y (2 * k + 2)) + p (y (2 * k + 3)) (y (2 * k + 1))) / 2 ≤
            max (a (2 * k + 1)) (a (2 * k + 2)) := by
          have htri := hp.triangle (y (2 * k + 3)) (y (2 * k + 2)) (y (2 * k + 1))
          rw [hp.symm (y (2 * k + 3)) (y (2 * k + 2)),
            hp.symm (y (2 * k + 2)) (y (2 * k + 1))] at htri
          have h1 : a (2 * k + 1) ≤ max (a (2 * k + 1)) (a (2 * k + 2)) := le_max_left _ _
          have h2 : a (2 * k + 2) ≤ max (a (2 * k + 1)) (a (2 * k + 2)) := le_max_right _ _
          dsimp only [a] at h1 h2; linarith
        exact le_antisymm (max_le (le_max_left _ _) (max_le (le_max_right _ _)
          (max_le (le_max_left _ _) havg)))
          (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      have hc := hcontr (x (2 * k + 2)) (x (2 * k + 1)) (Or.inl (hx_succ_le (2 * k + 1)))
      rw [hfy, ← hy_even_succ k, hp.symm (y (2 * k + 3)) (y (2 * k + 2))] at hc
      refine ⟨M (x (2 * k + 2)) (x (2 * k + 1)), ?_, (hM_ub _ _).trans_eq hM, hc⟩
      have hlb := hM_lb (x (2 * k + 2)) (x (2 * k + 1))
      rwa [hk2, hy_S (k + 1), ← hk2, hy_T k, hp.symm (y (2 * k + 2)) (y (2 * k + 1))] at hlb
  have ha_le : ∀ n, a (n + 1) ≤ a n := fun n ↦ by
    obtain ⟨t, h1, h2, h3⟩ := ha_between n
    exact doric_le_of_le_sub_between hψ hφ (ha_nn n) h1 h2 h3
  have ha_sub : ∀ n, ψ (a (n + 1)) ≤ ψ (a n) - φ (a n) := fun n ↦ by
    obtain ⟨t, h1, h2, h3⟩ := ha_between n
    rw [max_eq_left (ha_le n)] at h2; rwa [← le_antisymm h2 h1]
  have hstep_y : Tendsto a atTop (𝓝 0) :=
    doric_tendsto_zero_of_antitone hψ hφ ha_nn (antitone_nat_of_succ_le ha_le) ha_sub
  let ye : ℕ → X := fun k ↦ y (2 * k)
  have h2k_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show id k ≤ 2 * k by dsimp; omega) tendsto_id
  have h2k1_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show id k ≤ 2 * k + 1 by dsimp; omega) tendsto_id
  have hye_step : Tendsto (fun k ↦ p (ye k) (ye (k + 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hstep_y.comp h2k_top).add (hstep_y.comp h2k1_top))
      (fun _ ↦ hp.nonneg _ _) (fun k ↦ ?_)
    simpa only [ye, a, mul_add, mul_one] using
      hp.isMetricLike.triangle (y (2 * k)) (y (2 * k + 2)) (y (2 * k + 1))
  have hye_diag : Tendsto (fun k ↦ p (ye k) (ye k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hye_step
      (fun _ ↦ hp.nonneg _ _) (fun k ↦ hp.self_le (ye k) (ye (k + 1)))
  have hye_prod_zero :
      Tendsto (fun q : ℕ × ℕ ↦ p (ye q.1) (ye q.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hord_mn, hmn⟩ :=
      exists_ordered_subseq_of_not_tendsto_zero hp.isMetricLike hye_step hye_diag hnot
    have hm_top : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hord_mn k).1.trans (hord_mn k).2.le) tendsto_id
    have hn_top : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hord_mn k).1) tendsto_id
    have ha_2m : Tendsto (fun k ↦ a (2 * m k)) atTop (𝓝 0) := hstep_y.comp (h2k_top.comp hm_top)
    have ha_2n : Tendsto (fun k ↦ a (2 * n k)) atTop (𝓝 0) := hstep_y.comp (h2k_top.comp hn_top)
    have ha_2n1 : Tendsto (fun k ↦ a (2 * n k + 1)) atTop (𝓝 0) :=
      hstep_y.comp (h2k1_top.comp hn_top)
    have hd_2m_2n1 : Tendsto (fun k ↦ p (y (2 * m k)) (y (2 * n k + 1))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_right hp.isMetricLike hmn ha_2n
    have hd_2m1_2n1 : Tendsto (fun k ↦ p (y (2 * m k + 1)) (y (2 * n k + 1))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_left hp.isMetricLike hd_2m_2n1 ha_2m
    have hd_2m1_2n2 : Tendsto (fun k ↦ p (y (2 * m k + 1)) (y (2 * n k + 2))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_right hp.isMetricLike hd_2m1_2n1 ha_2n1
    have hd_2m_2n2 : Tendsto (fun k ↦ p (y (2 * m k)) (y (2 * n k + 2))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_right hp.isMetricLike hd_2m_2n1 ha_2n1
    have hmax_tend :
        Tendsto (fun k ↦ fourMapMax p f g S T (x (2 * m k)) (x (2 * n k + 1))) atTop (𝓝 ε) := by
      have h1 : Tendsto (fun k ↦ p (f (x (2 * m k))) (S (x (2 * m k)))) atTop (𝓝 0) :=
        ha_2m.congr fun k ↦ by dsimp only [a]; rw [← hy_odd (m k), hy_S (m k), hp.symm]
      have h2 : Tendsto (fun k ↦ p (g (x (2 * n k + 1))) (T (x (2 * n k + 1)))) atTop (𝓝 0) :=
        ha_2n1.congr fun k ↦ by dsimp only [a]; rw [← hy_even_succ (n k), hy_T (n k), hp.symm]
      have h3 : Tendsto (fun k ↦ (p (S (x (2 * m k))) (g (x (2 * n k + 1))) +
            p (f (x (2 * m k))) (T (x (2 * n k + 1)))) / 2) atTop (𝓝 ε) := by
        rw [show ε = (ε + ε) / 2 by ring]
        exact ((hd_2m_2n2.add hd_2m1_2n1).div_const 2).congr fun k ↦ by
          rw [hy_S (m k), ← hy_even_succ (n k), ← hy_odd (m k), hy_T (n k)]
      have hS_T : Tendsto (fun k ↦ p (S (x (2 * m k))) (T (x (2 * n k + 1)))) atTop (𝓝 ε) :=
        hd_2m_2n1.congr fun k ↦ by rw [hy_S (m k), hy_T (n k)]
      have hval : max ε (max 0 (max 0 ε)) = ε := by
        rw [max_eq_right hε.le, max_eq_right hε.le, max_self]
      simpa only [fourMapMax_apply, hval] using hS_T.max (h1.max (h2.max h3))
    have hM_tend : Tendsto (fun k ↦ M (x (2 * m k)) (x (2 * n k + 1))) atTop (𝓝 ε) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (hd_2m_2n1.congr fun k ↦ by rw [hy_S (m k), hy_T (n k)]) hmax_tend
        (fun k ↦ hM_lb _ _) (fun k ↦ hM_ub _ _)
    have hε0 : ε = 0 := doric_eq_zero_of_limsup hψ hφ
      (fun _ ↦ hp.nonneg _ _) (fun k ↦ (hp.nonneg _ _).trans (hM_lb _ _))
      hd_2m1_2n2 hM_tend (Eventually.of_forall fun k ↦ by
        rw [hy_odd (m k), hy_even_succ (n k)]
        exact hcontr (x (2 * m k)) (x (2 * n k + 1))
          (Or.inl (hx_anti (show 2 * n k + 1 ≤ 2 * m k by have := (hord_mn k).2; omega))))
    exact hε.ne' hε0
  obtain ⟨z, hz_tend, hz_prod⟩ := hcomp ye ⟨0, hye_prod_zero⟩
  have hzz : p z z = 0 := tendsto_nhds_unique hz_prod hye_prod_zero
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  have hye_symm : Tendsto ye atTop (𝓝 z) := hp.tendsto_partialSymm_iff.mpr ⟨hz_prod, hz_tend⟩
  have hy_odd_symm : Tendsto (fun k ↦ y (2 * k + 1)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hstep_2k : Tendsto (fun k ↦ 2 * p (ye k) (y (2 * k + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, ye, a, mul_zero] using (hstep_y.comp h2k_top).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hstep_2k.add (tendsto_iff_dist_tendsto_zero.mp hye_symm))
      (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    have htri := dist_triangle (y (2 * k + 1)) (ye k) z
    have hle2 : dist (y (2 * k + 1)) (ye k) ≤ 2 * p (ye k) (y (2 * k + 1)) := by
      rw [dist_comm, hp.partialSymmMetricSpace_dist]; exact hp.partialSymmDist_le_two_mul _ _
    linarith
  have hf2k : Tendsto (fun k ↦ f (x (2 * k))) atTop (𝓝 z) := by
    simpa only [hy_odd] using hy_odd_symm
  have hT2k1 : Tendsto (fun k ↦ T (x (2 * k + 1))) atTop (𝓝 z) := by
    simpa only [hy_T] using hy_odd_symm
  have hg2k1 : Tendsto (fun k ↦ g (x (2 * k + 1))) atTop (𝓝 z) := by
    simpa only [ye, mul_add, mul_one, hy_even_succ] using
      (tendsto_add_atTop_iff_nat 1).mpr hye_symm
  have hS2k : Tendsto (fun k ↦ S (x (2 * k))) atTop (𝓝 z) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [hy_S] using (tendsto_add_atTop_iff_nat 1).mpr hye_symm
  have hf2k_anti : Antitone (fun k ↦ f (x (2 * k))) := antitone_nat_of_succ_le fun k ↦
    calc f (x (2 * (k + 1))) = f (x (2 * k + 2)) := by ring_nf
      _ ≤ x (2 * k + 2) := hf_dom.apply _
      _ ≤ x (2 * k + 1) := hx_succ_le _
      _ ≤ T (x (2 * k + 1)) := hT_dom.apply _
      _ = f (x (2 * k)) := hx_odd_T k
  have hg2k1_anti : Antitone (fun k ↦ g (x (2 * k + 1))) := antitone_nat_of_succ_le fun k ↦
    calc g (x (2 * (k + 1) + 1)) = g (x (2 * k + 3)) := by ring_nf
      _ ≤ x (2 * k + 3) := hg_dom.apply _
      _ ≤ x (2 * k + 2) := hx_succ_le _
      _ ≤ S (x (2 * k + 2)) := hS_dom.apply _
      _ = g (x (2 * k + 1)) := hx_even_S k
  have hz_le_x2k : ∀ k, z ≤ x (2 * k) :=
    hord _ _ z hf2k_anti (fun k ↦ hf_dom.apply _) hf2k
  have hz_le_x2k1 : ∀ k, z ≤ x (2 * k + 1) :=
    hord _ _ z hg2k1_anti (fun k ↦ hg_dom.apply _) hg2k1
  have hfz : f z = z := by
    rcases hcont_fS with hf_cont | hS_cont
    · have hff2k : Tendsto (fun k ↦ f (f (x (2 * k)))) atTop (𝓝 (f z)) :=
        (hf_cont.tendsto z).comp hf2k
      have hSf2k : Tendsto (fun k ↦ S (f (x (2 * k)))) atTop (𝓝 (f z)) :=
        tendsto_of_metricCompatible_continuous hp hcompat_fS hf_cont hf2k hS2k
      have hM_tend : Tendsto (fun k ↦ M (f (x (2 * k))) (x (2 * k + 1))) atTop (𝓝 (p (f z) z)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (hp.tendsto_apply_of_tendsto_partialSymm hSf2k hT2k1)
          (by simpa only [max_partial_self_eq hp (f z) z] using
            tendsto_fourMapMax_of_tendsto hp hSf2k hff2k hT2k1 hg2k1)
          (fun k ↦ hM_lb _ _) (fun k ↦ hM_ub _ _)
      exact hp.eq_of_eq_zero (doric_eq_zero_of_limsup hψ hφ
        (fun _ ↦ hp.nonneg _ _) (fun k ↦ (hp.nonneg _ _).trans (hM_lb _ _))
        (hp.tendsto_apply_of_tendsto_partialSymm hff2k hg2k1) hM_tend
        (Eventually.of_forall fun k ↦ hcontr (f (x (2 * k))) (x (2 * k + 1))
          (Or.inr ((hx_odd_T k) ▸ hT_dom.apply (x (2 * k + 1))))))
    · have hSS2k2 : Tendsto (fun k ↦ S (S (x (2 * k + 2)))) atTop (𝓝 (S z)) :=
        ((tendsto_add_atTop_iff_nat 1).mpr ((hS_cont.tendsto z).comp hS2k)).congr fun k ↦ by
          simp only [Function.comp_apply, mul_add, mul_one]
      have hfS2k2 : Tendsto (fun k ↦ f (S (x (2 * k + 2)))) atTop (𝓝 (S z)) := by
        simpa only [show ∀ k, 2 * (k + 1) = 2 * k + 2 by intro; omega] using
          (tendsto_add_atTop_iff_nat 1).mpr
            (tendsto_of_metricCompatible_continuous hp hcompat_fS.symm hS_cont hS2k hf2k)
      have hM_tend :
          Tendsto (fun k ↦ M (S (x (2 * k + 2))) (x (2 * k + 1))) atTop (𝓝 (p (S z) z)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (hp.tendsto_apply_of_tendsto_partialSymm hSS2k2 hT2k1)
          (by simpa only [max_partial_self_eq hp (S z) z] using
            tendsto_fourMapMax_of_tendsto hp hSS2k2 hfS2k2 hT2k1 hg2k1)
          (fun k ↦ hM_lb _ _) (fun k ↦ hM_ub _ _)
      have hSz : S z = z := hp.eq_of_eq_zero (doric_eq_zero_of_limsup hψ hφ
        (fun _ ↦ hp.nonneg _ _) (fun k ↦ (hp.nonneg _ _).trans (hM_lb _ _))
        (hp.tendsto_apply_of_tendsto_partialSymm hfS2k2 hg2k1) hM_tend
        (Eventually.of_forall fun k ↦ hcontr (S (x (2 * k + 2))) (x (2 * k + 1))
          (Or.inl ((hx_even_S k) ▸ hg_dom.apply (x (2 * k + 1))))))
      have hub_f :
          Tendsto (fun k ↦ fourMapMax p f g S T z (x (2 * k + 1))) atTop (𝓝 (p (f z) z)) := by
        simpa only [hSz, max_partial_left_eq hp (f z) z] using tendsto_fourMapMax_of_tendsto hp
          (tendsto_const_nhds (x := S z)) (tendsto_const_nhds (x := f z)) hT2k1 hg2k1
      exact hp.eq_of_eq_zero (doric_eq_zero_of_le_limsup hψ hφ
        (fun _ ↦ hp.nonneg _ _) (fun k ↦ (hp.nonneg _ _).trans (hM_lb z (x (2 * k + 1))))
        (hp.tendsto_apply_of_tendsto_partialSymm (tendsto_const_nhds (x := f z)) hg2k1) hub_f
        (Eventually.of_forall fun k ↦ hM_ub _ _)
        (Eventually.of_forall fun k ↦ hcontr z (x (2 * k + 1)) (Or.inl (hz_le_x2k1 k))))
  obtain ⟨w, hw⟩ := h_fT ⟨z, rfl⟩
  have hTw : T w = z := hw.trans hfz
  have hgw : g w = z := by
    have hub : Tendsto (fun k ↦ fourMapMax p f g S T (x (2 * k)) w) atTop (𝓝 (p z (g w))) := by
      have hval : max (p z z) (max (p z z) (max (p (g w) z) ((p z (g w) + p z z) / 2))) =
          p z (g w) := by
        rw [max_left_comm (p z z) (p (g w) z), add_comm (p z (g w)) (p z z), hp.symm z (g w)]
        exact max_partial_left_eq hp (g w) z
      simpa only [hTw, hval] using tendsto_fourMapMax_of_tendsto hp hS2k hf2k
        (tendsto_const_nhds (x := T w)) (tendsto_const_nhds (x := g w))
    exact (hp.eq_of_eq_zero (doric_eq_zero_of_le_limsup hψ hφ
      (fun _ ↦ hp.nonneg _ _) (fun k ↦ (hp.nonneg _ _).trans (hM_lb (x (2 * k)) w))
      (hp.tendsto_apply_of_tendsto_partialSymm hf2k (tendsto_const_nhds (x := g w))) hub
      (Eventually.of_forall fun k ↦ hM_ub _ _)
      (Eventually.of_forall fun k ↦
        hcontr (x (2 * k)) w (Or.inr ((hT_dom.apply w).trans (hTw ▸ hz_le_x2k k)))))).symm
  have hgz_eq_Tz : g z = T z := by simpa only [hgw, hTw] using hweak_gT w (hgw.trans hTw.symm)
  have hgz : g z = z := by
    have hlb_tend : Tendsto (fun k ↦ p (S (x (2 * k))) (T z)) atTop (𝓝 (p z (g z))) := by
      simpa only [← hgz_eq_Tz] using
        hp.tendsto_apply_of_tendsto_partialSymm hS2k (tendsto_const_nhds (x := T z))
    have hub_tend :
        Tendsto (fun k ↦ fourMapMax p f g S T (x (2 * k)) z) atTop (𝓝 (p z (g z))) := by
      simpa only [← hgz_eq_Tz, max_partial_self_eq hp z (g z)] using tendsto_fourMapMax_of_tendsto
        hp hS2k hf2k (tendsto_const_nhds (x := T z)) (tendsto_const_nhds (x := g z))
    have hM_tend : Tendsto (fun k ↦ M (x (2 * k)) z) atTop (𝓝 (p z (g z))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlb_tend hub_tend
        (fun k ↦ hM_lb _ _) (fun k ↦ hM_ub _ _)
    exact (hp.eq_of_eq_zero (doric_eq_zero_of_limsup hψ hφ
      (fun _ ↦ hp.nonneg _ _) (fun k ↦ (hp.nonneg _ _).trans (hM_lb (x (2 * k)) z))
      (hp.tendsto_apply_of_tendsto_partialSymm hf2k (tendsto_const_nhds (x := g z))) hM_tend
      (Eventually.of_forall fun k ↦ hcontr (x (2 * k)) z (Or.inr (hz_le_x2k k))))).symm
  have hTz : T z = z := hgz_eq_Tz.symm.trans hgz
  obtain ⟨v, hv⟩ := h_gS ⟨z, rfl⟩
  have hSv : S v = z := hv.trans hgz
  have hfv : f v = z := by
    have hM_val : fourMapMax p f g S T v z = p (f v) z := by
      rw [fourMapMax_apply, hSv, hTz, hgz]; exact max_partial_left_eq hp (f v) z
    have hle := hcontr v z (Or.inl (hSv ▸ hS_dom.apply v))
    rw [hgz] at hle
    exact hp.eq_of_eq_zero (doric_zero_of_le_sub_of_le hψ hφ
      ((hp.nonneg (S v) (T z)).trans (hM_lb v z)) ((hM_ub v z).trans_eq hM_val) hle)
  have hSz : S z = z := by
    have hweak_fS : Function.WeaklyCompatible f S := hcompat_fS.weaklyCompatible
    have hcom := hweak_fS v (hfv.trans hSv.symm)
    rw [hfv, hSv] at hcom
    exact hcom.symm.trans hfz
  exact ⟨z, hfz, hgz, hSz, hTz⟩

private theorem existsUnique_commonFixedPt_fourMaps_iff_core {X : Type*} [Nonempty X]
    [PartialOrder X] {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (hcomp : Metric.IsMetricLikeComplete p) {f g S T : X → X}
    (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {M : X → X → ℝ} (hM_lb : ∀ x y : X, p (S x) (T y) ≤ M x y)
    (hM_ub : ∀ x y : X, M x y ≤ fourMapMax p f g S T x y)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) → ψ (p (f x) (g y)) ≤ ψ (M x y) - φ (M x y))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    (∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      ((∀ u v : X, (f u = u ∧ g u = u ∧ S u = u ∧ T u = u) →
          (f v = v ∧ g v = v ∧ S v = v ∧ T v = v) → u ≤ v ∨ v ≤ u) ↔
        ∃! z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) := by
  have hex : ∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z := by
    rcases hreg with ⟨hcompat_fS, hcont_fS, hweak_gT⟩ | ⟨hcompat_gT, hcont_gT, hweak_fS⟩
    · exact exists_commonFixedPt_fourMaps_branch_i_core hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT
        h_gS hψ hφ hM_lb hM_ub hcontr hord hcompat_fS hcont_fS hweak_gT
    · let M' : X → X → ℝ := fun a b ↦ M b a
      have hM'_lb : ∀ a b : X, p (T a) (S b) ≤ M' a b := fun a b ↦ by
        rw [hp.symm]; exact hM_lb b a
      have hM'_ub : ∀ a b : X, M' a b ≤ fourMapMax p g f T S a b := fun a b ↦ by
        rw [fourMapMax_swap hp]; exact hM_ub b a
      have hcontr' : ∀ a b : X, (a ≤ b ∨ b ≤ a) → ψ (p (g a) (f b)) ≤ ψ (M' a b) - φ (M' a b) :=
        fun a b hab ↦ by rw [hp.symm (g a) (f b)]; exact hcontr b a hab.symm
      obtain ⟨z, hgz, hfz, hTz, hSz⟩ := exists_commonFixedPt_fourMaps_branch_i_core hp hcomp
        hg_dom hf_dom hT_dom hS_dom h_gS h_fT hψ hφ hM'_lb hM'_ub hcontr' hord hcompat_gT
        hcont_gT hweak_fS
      exact ⟨z, hfz, hgz, hSz, hTz⟩
  obtain ⟨z, hz⟩ := hex
  refine ⟨⟨z, hz⟩, ⟨fun hwo ↦ ⟨z, hz, fun v hv ↦ ?_⟩, fun ⟨w, _, huniq⟩ u v hu hv ↦ ?_⟩⟩
  · have hlb := hM_lb v z
    have hub := hM_ub v z
    rw [hv.2.2.1, hz.2.2.2] at hlb
    have hmax : fourMapMax p f g S T v z = p v z := by
      rw [fourMapMax_apply, hv.1, hv.2.2.1, hz.2.1, hz.2.2.2]
      exact max_partial_self_eq hp v z
    have hMeq : M v z = p v z := le_antisymm (hub.trans_eq hmax) hlb
    have hc := hcontr v z (hwo v z hv hz)
    rw [hv.1, hz.2.1, hMeq] at hc
    exact hp.eq_of_eq_zero (doric_zero_of_le_sub hφ (hp.nonneg v z) hc)
  · rw [huniq u hu, huniq v hv]; exact Or.inl le_rfl

end Core

/-! ### Theorem 2.1, Corollary 2.3, and Corollary 2.4 -/

section MainResults

/-- **Theorem 2.1 (`NaSeTheorem2.1.`, existence and well-ordering uniqueness characterization)**:
under the generalized Dorić $(\psi, \varphi)$-contraction with `fourMapMax` on a complete
ordered partial metric space $(X, \le, p)$, the four mappings $f, g, S, T$ admit a common fixed
point, and the common fixed-point set is well ordered if and only if the common fixed point is
unique. -/
theorem existsUnique_commonFixedPt_fourMaps_iff_wellOrdered {X : Type*} [Nonempty X]
    [PartialOrder X] {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (hcomp : Metric.IsMetricLikeComplete p) {f g S T : X → X}
    (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      ψ (p (f x) (g y)) ≤ ψ (fourMapMax p f g S T x y) - φ (fourMapMax p f g S T x y))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    (∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      ((∀ u v : X, (f u = u ∧ g u = u ∧ S u = u ∧ T u = u) →
          (f v = v ∧ g v = v ∧ S v = v ∧ T v = v) → u ≤ v ∨ v ≤ u) ↔
        ∃! z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) :=
  existsUnique_commonFixedPt_fourMaps_iff_core hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT h_gS
    hψ hφ (apply_le_fourMapMax p f g S T) (fun _ _ ↦ le_rfl) hcontr hord hreg

/-- **Theorem 2.1 (`NaSeTheorem2.1.`)**: Existence of a common fixed point for four self-mappings
$f, g, S, T$ on a complete ordered partial metric space $(X, \le, p)$. -/
theorem exists_commonFixedPt_fourMaps {X : Type*} [Nonempty X] [PartialOrder X]
    {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f g S T : X → X} (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      ψ (p (f x) (g y)) ≤ ψ (fourMapMax p f g S T x y) - φ (fourMapMax p f g S T x y))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    ∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z :=
  (existsUnique_commonFixedPt_fourMaps_iff_wellOrdered hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT
    h_gS hψ hφ hcontr hord hreg).1

/-- **Corollary 2.3 (`NaSeCorollary2.3`, uniqueness characterization)**: under the pairwise Dorić
contraction $\psi(p(fx, gy)) \le \psi(p(Sx, Ty)) - \varphi(p(Sx, Ty))$, a common fixed point
exists and is unique if and only if the set of common fixed points is well ordered. -/
theorem existsUnique_commonFixedPt_fourMaps_pair_iff {X : Type*} [Nonempty X] [PartialOrder X]
    {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f g S T : X → X} (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      ψ (p (f x) (g y)) ≤ ψ (p (S x) (T y)) - φ (p (S x) (T y)))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    (∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      ((∀ u v : X, (f u = u ∧ g u = u ∧ S u = u ∧ T u = u) →
          (f v = v ∧ g v = v ∧ S v = v ∧ T v = v) → u ≤ v ∨ v ≤ u) ↔
        ∃! z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) :=
  existsUnique_commonFixedPt_fourMaps_iff_core hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT h_gS
    hψ hφ (fun _ _ ↦ le_rfl) (apply_le_fourMapMax p f g S T) hcontr hord hreg

/-- **Corollary 2.3 (`NaSeCorollary2.3`)**: Existence of a common fixed point under the pairwise
Dorić contraction $\psi(p(fx, gy)) \le \psi(p(Sx, Ty)) - \varphi(p(Sx, Ty))$ for comparable
$x, y \in X$. -/
theorem exists_commonFixedPt_fourMaps_pair {X : Type*} [Nonempty X] [PartialOrder X]
    {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f g S T : X → X} (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      ψ (p (f x) (g y)) ≤ ψ (p (S x) (T y)) - φ (p (S x) (T y)))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    ∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z :=
  (existsUnique_commonFixedPt_fourMaps_pair_iff hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT h_gS hψ
    hφ hcontr hord hreg).1

/-- Composing a Dorić upper control function $\psi$ with the primitive
$x \mapsto \int_0^x \Phi(t)\,dt$ of a positive integral kernel $\Phi$ yields a Dorić upper
control function. -/
theorem isDoricPsi_integral_comp {Φ ψ : ℝ → ℝ} (hΦ : IsPositiveIntegralKernel Φ)
    (hψ : IsDoricPsi ψ) :
    IsDoricPsi (fun x ↦ ∫ t in (0 : ℝ)..ψ x, Φ t) := by
  let Ψ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, Φ t
  have hΨ_maps : MapsTo Ψ (Ici 0) (Ici 0) := fun _ ht ↦ hΦ.integral_nonneg ht
  have hΨ_mono : MonotoneOn Ψ (Ici 0) := fun _ ha _ _ hab ↦ hΦ.integral_mono ha hab
  refine isDoricPsi_iff.mpr ⟨hΨ_maps.comp hψ.mapsTo,
    hΦ.continuousOn_integral.comp hψ.continuousOn hψ.mapsTo,
    hΨ_mono.comp hψ.monotoneOn hψ.mapsTo, fun t ht ↦ ?_⟩
  exact (hΦ.integral_eq_zero_iff (hψ.map_nonneg ht)).trans (hψ.map_eq_zero_iff ht)

/-- Composing a Dorić lower control function $\varphi$ with the primitive
$x \mapsto \int_0^x \Phi(t)\,dt$ of a positive integral kernel $\Phi$ yields a Dorić lower
control function. -/
theorem isDoricPhi_integral_comp {Φ φ : ℝ → ℝ} (hΦ : IsPositiveIntegralKernel Φ)
    (hφ : IsDoricPhi φ) :
    IsDoricPhi (fun x ↦ ∫ t in (0 : ℝ)..φ x, Φ t) := by
  let Ψ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, Φ t
  have hΨ_maps : MapsTo Ψ (Ici 0) (Ici 0) := fun _ ht ↦ hΦ.integral_nonneg ht
  have hΨ_mono : MonotoneOn Ψ (Ici 0) := fun _ ha _ _ hab ↦ hΦ.integral_mono ha hab
  refine isDoricPhi_iff.mpr ⟨hΨ_maps.comp hφ.mapsTo, ?_, fun t ht ↦ ?_⟩
  · intro x hx y hy
    by_cases hy0 : y < 0
    · filter_upwards [self_mem_nhdsWithin] with x' hx'
      exact hy0.trans_le (hΦ.integral_nonneg (hφ.map_nonneg hx'))
    · have hy_nn : 0 ≤ y := not_lt.mp hy0
      let y' : ℝ := (y + Ψ (φ x)) / 2
      have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
      have hy_lt : y < y' := by dsimp only [y']; linarith
      have hy'_lt : y' < Ψ (φ x) := by dsimp only [y']; linarith
      have hcont : ContinuousOn Ψ (Icc 0 (φ x)) := hΦ.continuousOn_integral.mono fun _ h ↦ h.1
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc (hφ.map_nonneg hx) hcont
        ⟨by rw [hΨ0]; exact hy_nn.trans hy_lt.le, hy'_lt.le⟩
      have hc_lt : c < φ x := lt_of_le_of_ne hc_mem.2 fun heq ↦ by
        rw [heq] at hc_eq; exact hy'_lt.ne' hc_eq
      filter_upwards [hφ.lowerSemicontinuousOn x hx c hc_lt, self_mem_nhdsWithin] with x' hx'
        hx'_mem
      exact hy_lt.trans_le (hc_eq ▸ hΨ_mono hc_mem.1 (hφ.map_nonneg hx'_mem) hx'.le)
  · exact (hΦ.integral_eq_zero_iff (hφ.map_nonneg ht)).trans (hφ.map_eq_zero_iff ht)

/-- **Corollary 2.4 (`NaSeCorollary2.4.`, uniqueness characterization)**: under the integral-type
generalized Dorić contraction with positive integral kernel $\Phi$, a common fixed point exists
and is unique if and only if the set of common fixed points is well ordered. -/
theorem existsUnique_commonFixedPt_fourMaps_integral_iff {X : Type*} [Nonempty X]
    [PartialOrder X] {p : X → X → ℝ} (hp : Metric.IsPartialMetric p)
    (hcomp : Metric.IsMetricLikeComplete p) {f g S T : X → X}
    (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {Φ ψ φ : ℝ → ℝ} (hΦ : IsPositiveIntegralKernel Φ)
    (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      (∫ t in (0 : ℝ)..ψ (p (f x) (g y)), Φ t) ≤
        (∫ t in (0 : ℝ)..ψ (fourMapMax p f g S T x y), Φ t) -
          ∫ t in (0 : ℝ)..φ (fourMapMax p f g S T x y), Φ t)
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    (∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      ((∀ u v : X, (f u = u ∧ g u = u ∧ S u = u ∧ T u = u) →
          (f v = v ∧ g v = v ∧ S v = v ∧ T v = v) → u ≤ v ∨ v ≤ u) ↔
        ∃! z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) :=
  existsUnique_commonFixedPt_fourMaps_iff_wellOrdered hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT
    h_gS (isDoricPsi_integral_comp hΦ hψ) (isDoricPhi_integral_comp hΦ hφ) hcontr hord hreg

/-- **Corollary 2.4 (`NaSeCorollary2.4.`)**: Existence of a common fixed point for four
self-mappings satisfying the integral-type generalized Dorić contraction with positive integral
kernel $\Phi$. -/
theorem exists_commonFixedPt_fourMaps_integral {X : Type*} [Nonempty X] [PartialOrder X]
    {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f g S T : X → X} (hf_dom : IsDominated f) (hg_dom : IsDominated g)
    (hS_dom : IsDominating S) (hT_dom : IsDominating T)
    (h_fT : Set.range f ⊆ Set.range T) (h_gS : Set.range g ⊆ Set.range S)
    {Φ ψ φ : ℝ → ℝ} (hΦ : IsPositiveIntegralKernel Φ)
    (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      (∫ t in (0 : ℝ)..ψ (p (f x) (g y)), Φ t) ≤
        (∫ t in (0 : ℝ)..ψ (fourMapMax p f g S T x y), Φ t) -
          ∫ t in (0 : ℝ)..φ (fourMapMax p f g S T x y), Φ t)
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n)
    (hreg :
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S) ∧
        Function.WeaklyCompatible g T) ∨
      (@Function.MetricCompatible X hp.partialSymmMetricSpace.toPseudoMetricSpace g T ∧
        (@Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace g ∨
          @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace T) ∧
        Function.WeaklyCompatible f S)) :
    ∃ z : X, f z = z ∧ g z = z ∧ S z = z ∧ T z = z :=
  (existsUnique_commonFixedPt_fourMaps_integral_iff hp hcomp hf_dom hg_dom hS_dom hT_dom h_fT
    h_gS hΦ hψ hφ hcontr hord hreg).1

end MainResults

end Papers.arxiv_2308_02523

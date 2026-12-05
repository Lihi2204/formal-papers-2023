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

public import PaperLib.Topology.MetricLike.PartialHausdorff
public import PaperLib.Topology.FixedPoint.Wardowski
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Papers.arxiv_2308_02523.OrderedPartialMetric

import Mathlib.Tactic

/-!
# Fractals and Generalized Iterated Function Systems in Partial Metric Spaces

This module formalizes Section 4 of Talat Nazir and Sergei Silvestrov, *Unique common fixed points
of four generalized contractive mappings in ordered partial metric spaces* (`arXiv:2308.02523v1`),
under standard Lean axioms on canonical `Mathlib`, `PaperLib`, and Section 1 carriers:

1. **Multivalued contraction erratum (`NaSeTheorem4.4`)**:
   `theorem4_4_incomplete_counterexample` (showing completeness cannot be omitted from
   `Metric.IsPartialMetric.exists_fixedPt_partialHausdorff_contraction`).
2. **Definitions (`NaSeDefinition4.5.`, `NaSedefinition4.6.`)**: `genPsiPhiContractionMax`,
   `IsGenPsiPhiContraction`, `Dynamics.hutchinsonOp` (imported), `IsPartialIFSAttractor`,
   `isPartialIFSAttractor_of_tendsto`, and `discontinuous_genPsiPhiContraction_not_compact_image`.
3. **Partial Hutchinson theorem (`NaSeTheorem4.7`)**: `hutchinsonMax`,
   `partialHausdorff_avg_step_counterexample`, `unique_fixedPt_partialHutchinson`,
   `existsUnique_fixedPt_partialHutchinson`, `existsUnique_fixedPt_partialHutchinson_of_isMetric`,
   and `existsUnique_fixedPt_partialHutchinson_of_coercive`.
4. **Corollaries (`NaSeCorollary4.9.`–`NaSeCorollary4.13.`)**:
   `existsUnique_fixedPt_singleton_genContraction`, `existsUnique_fixedPt_partialContraction_ifs`,
   `discontinuous_partialContraction_not_compact_image`, `existsUnique_fixedPt_expWardowski_ifs`,
   `existsUnique_fixedPt_polyExpWardowski_ifs`, `existsUnique_fixedPt_sqrtWardowski_ifs`, and
   `existsUnique_fixedPt_sqrtSqWardowski_ifs`.
-/

public section

open Filter Set Metric PaperLib PaperLib.Metric TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2308_02523

section PrivateHelpers

private lemma partialHausdorffDist_isMetricLike_nonemptyCompacts {X : Type*} [Nonempty X]
    {p : X → X → ℝ} (hp : IsPartialMetric p) : IsMetricLike (fun A B : @NonemptyCompacts X
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace ↦
      partialHausdorffDist p (A : Set X) B) := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  have hB : ∀ U : NonemptyCompacts X, IsPartialBounded p (U : Set X) :=
    fun U ↦ hp.isPartialBounded_of_isCompact_partialSymm U.isCompact
  refine ⟨fun A B ↦ hp.partialHausdorffDist_nonneg A B, fun A B h ↦ SetLike.coe_injective
      (hp.eq_of_partialHausdorffDist_eq_zero_of_isClosed_partialSymm A.nonempty B.nonempty
        A.isCompact.isClosed B.isCompact.isClosed (hB A) (hB B) h),
    fun A B ↦ hp.partialHausdorffDist_symm A B, fun A B C ↦ by
      have ht :=
        hp.partialHausdorffDist_triangle A.nonempty B.nonempty C.nonempty (hB A) (hB B) (hB C)
      have hs : 0 ≤ sInf ((fun c ↦ p c c) '' (C : Set X)) :=
        Real.sInf_nonneg (by rintro _ ⟨c, _, rfl⟩; exact hp.nonneg c c)
      linarith⟩
private lemma partialHausdorffDist_self_le_compact {X : Type*} [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) (A B : @NonemptyCompacts X
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace) :
    partialHausdorffDist p (A : Set X) A ≤ partialHausdorffDist p (A : Set X) B :=
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  hp.partialHausdorffDist_self_le (hp.isPartialBounded_of_isCompact_partialSymm A.isCompact)
    B.nonempty
private lemma tendsto_metricLike_of_tendsto_right {X : Type*} {p : X → X → ℝ}
    (hp : IsMetricLike p) {a b c : ℕ → X} {L : ℝ}
    (hab : Tendsto (fun k ↦ p (a k) (b k)) atTop (𝓝 L))
    (hbc : Tendsto (fun k ↦ p (b k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ p (a k) (c k)) atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hab.sub hbc)
    (by simpa using hab.add hbc) (fun k ↦ by
      linarith [hp.triangle (a k) (b k) (c k), hp.symm (c k) (b k)])
    fun k ↦ hp.triangle (a k) (c k) (b k)
private lemma tendsto_metricLike_of_tendsto_left {X : Type*} {p : X → X → ℝ} (hp : IsMetricLike p)
    {a b c : ℕ → X} {L : ℝ} (hab : Tendsto (fun k ↦ p (a k) (b k)) atTop (𝓝 L))
    (hac : Tendsto (fun k ↦ p (a k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ p (c k) (b k)) atTop (𝓝 L) :=
  (tendsto_metricLike_of_tendsto_right hp (hab.congr fun _ ↦ hp.symm _ _) hac).congr
    fun _ ↦ hp.symm _ _
private lemma exists_ordered_subseq_of_not_tendsto_zero {X : Type*} {p : X → X → ℝ}
    (hp : IsMetricLike p) {x : ℕ → X} (hstep : Tendsto (fun n ↦ p (x n) (x (n + 1))) atTop (𝓝 0))
    (hdiag : Tendsto (fun n ↦ p (x n) (x n)) atTop (𝓝 0))
    (hnot : ¬ Tendsto (fun q : ℕ × ℕ ↦ p (x q.1) (x q.2)) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k ≤ n k ∧ n k < m k) ∧
      Tendsto (fun k ↦ p (x (m k)) (x (n k))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ p (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ p (x (m k)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ p (x (n k)) (x (m k + 1))) atTop (𝓝 ε) := by
  classical
  obtain ⟨ε, hε, hfail⟩ : ∃ ε > 0, ∀ N : ℕ, ∃ a ≥ N, ∃ b ≥ N, ε ≤ p (x a) (x b) := by
    by_contra h; push Not at h; apply hnot; rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ :=
      h ε hε; refine mem_prod_iff.mpr ⟨Ici N, Ici_mem_atTop N, Ici N, Ici_mem_atTop N, fun q hq ↦
      by simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hp.nonneg _ _)] using
        hN q.1 hq.1 q.2 hq.2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdiag.eventually (Iio_mem_nhds hε))
  choose n hn_ge hn_ex using (fun k : ℕ ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hfail (max k N₀)
    rcases lt_or_gt_of_ne (show a ≠ b from fun h ↦
      (hN₀ a ((le_max_right k N₀).trans ha)).not_ge (h ▸ hab)) with h | h
    exacts [⟨a, ha, b, h, by rwa [hp.symm]⟩, ⟨b, hb, a, h, hab⟩] :
    ∀ k : ℕ, ∃ n ≥ max k N₀, ∃ m > n, ε ≤ p (x m) (x n))
  let m : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
  have hms : ∀ k, n k < m k ∧ ε ≤ p (x (m k)) (x (n k)) := fun k ↦ Nat.find_spec (hn_ex k)
  have hn_top := tendsto_atTop_mono (fun k ↦ (le_max_left k N₀).trans (hn_ge k)) tendsto_id
  have hm_top := tendsto_atTop_mono (fun k ↦ (hms k).1.le) hn_top
  have hmn : Tendsto (fun k ↦ p (x (m k)) (x (n k))) atTop (𝓝 ε) := by
    have hs1 : Tendsto (fun k ↦ p (x (m k - 1)) (x (m k))) atTop (𝓝 0) :=
      (hstep.comp (tendsto_atTop_mono (fun k ↦ Nat.le_sub_one_of_lt (hms k).1) hn_top)).congr
        fun k ↦ by simp [Nat.sub_add_cancel (Nat.one_le_of_lt (hms k).1)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hs1.add (tendsto_const_nhds (x := ε))) (fun k ↦ (hms k).2) fun k ↦ ?_
    have hprev : p (x (m k - 1)) (x (n k)) < ε := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt (hms k).1) with heq | hgt
      · exact heq ▸ hN₀ (n k) ((le_max_right k N₀).trans (hn_ge k))
      · have hm := Nat.find_min (hn_ex k) (Nat.sub_lt (Nat.zero_lt_of_lt (hms k).1) one_pos)
        push Not at hm; exact hm hgt
    linarith [hp.triangle (x (m k)) (x (n k)) (x (m k - 1)), hp.symm (x (m k)) (x (m k - 1))]
  have hmn1 := tendsto_metricLike_of_tendsto_right hp hmn (hstep.comp hn_top)
  exact ⟨ε, hε, m, n, fun k ↦ ⟨(le_max_left k N₀).trans (hn_ge k), (hms k).1⟩, hmn,
    tendsto_metricLike_of_tendsto_left hp hmn1 (hstep.comp hm_top), hmn1,
    tendsto_metricLike_of_tendsto_right hp (hmn.congr fun _ ↦ hp.symm _ _) (hstep.comp hm_top)⟩
private noncomputable def max7 {α : Type*} (d : α → α → ℝ) (T : α → α) (a b : α) : ℝ :=
  max (d a b) (max (d a (T a)) (max (d b (T b)) (max (d (T^[2] a) (T a))
    (max (d (T^[2] a) b) (max (d (T^[2] a) (T b)) ((d a (T b) + d b (T a)) / 2))))))
private lemma max7_iterate_le {α : Type*} {d : α → α → ℝ} {T : α → α} {x₀ : α} {C : ℝ} {r t : ℕ}
    (h : ∀ u v, (u = r ∨ u = r + 1 ∨ u = r + 2 ∨ u = t) →
      (v = r ∨ v = r + 1 ∨ v = t ∨ v = t + 1) → d (T^[u] x₀) (T^[v] x₀) ≤ C) :
    max7 d T (T^[r] x₀) (T^[t] x₀) ≤ C := by
  simp only [max7, ← Function.iterate_add_apply, ← Function.iterate_succ_apply',
    Nat.succ_eq_add_one, Nat.add_comm 2, max_le_iff]
  exact ⟨h _ _ (by omega) (by omega), h _ _ (by omega) (by omega), h _ _ (by omega) (by omega),
    h _ _ (by omega) (by omega), h _ _ (by omega) (by omega), h _ _ (by omega) (by omega),
    by linarith [h r (t + 1) (by omega) (by omega), h t (r + 1) (by omega) (by omega)]⟩
private lemma unique_fixedPt_of_max7 {α : Type*} {d : α → α → ℝ} {T : α → α} (hd : IsMetricLike d)
    (hself : ∀ a b : α, d a a ≤ d a b) {ψ φ : ℝ → ℝ} (hφ : IsDoricPhi φ)
    (hcontr : ∀ a b, ψ (d (T a) (T b)) ≤ ψ (max7 d T a b) - φ (max7 d T a b))
    {u v : α} (hu : T u = u) (hv : T v = v) : u = v := by
  have hM : max7 d T u v = d u v := by
    dsimp only [max7]; rw [show T^[2] u = u by simp [hu], hu, hv]
    refine le_antisymm ?_ (le_max_left _ _); simp only [max_le_iff, hd.symm v u]
    exact ⟨le_rfl, hself u v, hd.symm u v ▸ hself v u, hself u v, le_rfl, le_rfl, by linarith⟩
  have hc := hcontr u v; rw [hu, hv, hM] at hc
  exact hd.2.1 _ _ (doric_zero_of_le_sub hφ (hd.nonneg u v) hc)
private lemma step_tendsto_zero_of_max7 {α : Type*} {d : α → α → ℝ} {T : α → α}
    (hd : IsMetricLike d) (hself : ∀ a b : α, d a a ≤ d a b)
    (htri_avg : ∀ a b c : α, d a c + d b b ≤ d a b + d b c) {ψ φ : ℝ → ℝ}
    (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ a b, ψ (d (T a) (T b)) ≤ ψ (max7 d T a b) - φ (max7 d T a b)) (x₀ : α) :
    Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0) := by
  let x : ℕ → α := fun n ↦ T^[n] x₀; let a : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1))
  have hstep : ∀ n, ψ (a (n + 1)) ≤ ψ (max (a n) (a (n + 1))) - φ (max (a n) (a (n + 1))) :=
    fun n ↦ by
      have hM : max7 d T (x n) (x (n + 1)) = max (a n) (a (n + 1)) := by
        dsimp only [max7, a, x]; simp only [← Function.iterate_add_apply,
          ← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.add_comm 2, Nat.add_assoc,
          show (1 : ℕ) + 1 = 2 by rfl]
        refine le_antisymm ?_ (max_le (le_max_left _ _) (le_max_of_le_right (le_max_of_le_right
          (le_max_left _ _)))); simp only [max_le_iff, hd.symm (T^[n + 2] x₀) (T^[n + 1] x₀)]
        have htri := htri_avg (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀)
        have h1 : a n ≤ max (a n) (a (n + 1)) := le_max_left _ _
        have h2 : a (n + 1) ≤ max (a n) (a (n + 1)) := le_max_right _ _
        exact ⟨le_max_left _ _, le_max_left _ _, le_max_right _ _, le_max_right _ _,
          le_max_right _ _, (hself (T^[n + 2] x₀) (T^[n + 1] x₀)).trans (hd.symm _ _ ▸
            le_max_right _ _), by dsimp only [a, x] at h1 h2; linarith⟩
      simpa only [a, x, ← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.add_assoc,
        show (1 : ℕ) + 1 = 2 by rfl, hM] using hcontr (x n) (x (n + 1))
  have hanti : Antitone a :=
    antitone_nat_of_succ_le fun n ↦ doric_le_of_le_sub_max hφ (hd.nonneg _ _) (hstep n)
  exact doric_tendsto_zero_of_antitone hψ hφ (fun _ ↦ hd.nonneg _ _) hanti fun n ↦ by
    have h := hstep n; rwa [max_eq_left (hanti (Nat.le_succ n))] at h
private lemma fixedPt_and_tendsto_of_max7_step {α : Type*} [Nonempty α] {d : α → α → ℝ}
    {T : α → α} (hd : IsMetricLike d) (hself : ∀ a b : α, d a a ≤ d a b)
    (hcauchy : ∀ x : ℕ → α, Tendsto (fun q : ℕ × ℕ ↦ d (x q.1) (x q.2)) (atTop ×ˢ atTop) (𝓝 0) →
      ∃ u : α, Tendsto (fun n ↦ d (x n) u) atTop (𝓝 0)) {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ)
    (hφ : IsDoricPhi φ)
    (hcontr : ∀ a b : α, ψ (d (T a) (T b)) ≤ ψ (max7 d T a b) - φ (max7 d T a b))
    (hstep : ∀ x₀ : α, Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0)) :
    (∃! u : α, T u = u) ∧ ∀ u : α, T u = u → ∀ x₀ : α,
      Tendsto (fun n ↦ d (T^[n] x₀) u) atTop (𝓝 0) := by
  have hM_nn : ∀ a b, 0 ≤ max7 d T a b := fun a b ↦ le_max_of_le_left (hd.nonneg a b)
  have hconv : ∀ x₀ : α, ∃ u : α, T u = u ∧ Tendsto (fun n ↦ d (T^[n] x₀) u) atTop (𝓝 0) :=
    fun x₀ ↦ by
      let x : ℕ → α := fun n ↦ T^[n] x₀
      obtain ⟨u, hu⟩ := hcauchy x (by
        by_contra hnot; obtain ⟨ε, hε, m, n, hle, hmn, hm1n1, hmn1, hnm1⟩ :=
          exists_ordered_subseq_of_not_tendsto_zero hd (hstep x₀)
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hstep x₀)
              (fun _ ↦ hd.nonneg _ _) fun _ ↦ hself _ _) hnot
        have hmt := tendsto_atTop_mono (fun k ↦ (hle k).1.trans (hle k).2.le) tendsto_id
        have hsm := (hstep x₀).comp hmt
        have hsm1 := (hstep x₀).comp ((tendsto_add_atTop_nat 1).comp hmt)
        have hmax : Tendsto (fun k ↦ max7 d T (x (m k)) (x (n k))) atTop (𝓝 ε) := by
          have hraw := hmn.max (hsm.max (((hstep x₀).comp (tendsto_atTop_mono (fun k ↦ (hle k).1)
            tendsto_id)).max ((hsm1.congr fun _ ↦ hd.symm _ _).max
            ((tendsto_metricLike_of_tendsto_left hd (tendsto_metricLike_of_tendsto_left hd hmn hsm)
            hsm1).max ((tendsto_metricLike_of_tendsto_left hd hm1n1 hsm1).max (by
              simpa only [add_self_div_two] using (hmn1.add hnm1).div_const 2))))))
          rw [show max ε (max 0 (max 0 (max 0 (max ε (max ε ε))))) = ε by
            simp only [max_eq_right hε.le, max_self]] at hraw
          simpa only [max7, Function.comp_apply, x, ← Function.iterate_add_apply,
            ← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.add_comm 2, Nat.add_assoc,
            show (1 : ℕ) + 1 = 2 by rfl] using hraw
        have hev : ∀ᶠ k in atTop, ψ (d (x (m k + 1)) (x (n k + 1))) ≤
            ψ (max7 d T (x (m k)) (x (n k))) - φ (max7 d T (x (m k)) (x (n k))) :=
          Eventually.of_forall fun k ↦ by simpa only [x, ← Function.iterate_succ_apply',
            Nat.succ_eq_add_one] using hcontr (x (m k)) (x (n k))
        exact hε.ne' (doric_eq_zero_of_limsup hψ hφ (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hM_nn _ _)
          hm1n1 hmax hev))
      have hL : d u (T u) = 0 := by
        let L := d u (T u)
        have hux1 := (hu.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ hd.symm _ _
        have hstep2 := ((hstep x₀).comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ hd.symm _ _
        have hmax : Tendsto (fun n ↦ max7 d T (x n) u) atTop (𝓝 L) := by
          have hraw := hu.max ((hstep x₀).max ((tendsto_const_nhds (x := L)).max (hstep2.max
            ((hu.comp (tendsto_add_atTop_nat 2)).max ((tendsto_metricLike_of_tendsto_left hd
              (tendsto_const_nhds (x := L)) ((hu.comp (tendsto_add_atTop_nat 2)).congr
                fun _ ↦ hd.symm _ _)).max (by simpa only [add_zero] using
                  ((tendsto_metricLike_of_tendsto_left hd (tendsto_const_nhds (x := L))
                    (hu.congr fun _ ↦ hd.symm _ _)).add hux1).div_const 2))))))
          rw [show max 0 (max 0 (max L (max 0 (max 0 (max L (L / 2)))))) = L by
            have hL0 : 0 ≤ L := hd.nonneg _ _
            simp [max_eq_right hL0, max_eq_left (by linarith : L / 2 ≤ L)]] at hraw
          simpa only [max7, Function.comp_apply, x, ← Function.iterate_add_apply,
            ← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.add_comm 2] using hraw
        have hev : ∀ᶠ n in atTop, ψ (d (x (n + 1)) (T u)) ≤
            ψ (max7 d T (x n) u) - φ (max7 d T (x n) u) := Eventually.of_forall fun n ↦ by
          simpa only [x, ← Function.iterate_succ_apply', Nat.succ_eq_add_one] using hcontr (x n) u
        exact doric_eq_zero_of_limsup hψ hφ (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hM_nn _ _)
          (tendsto_metricLike_of_tendsto_left hd (tendsto_const_nhds (x := L)) hux1) hmax hev
      exact ⟨u, (hd.2.1 _ _ hL).symm, hu⟩
  obtain ⟨u₀, hu₀, _⟩ := hconv (Classical.arbitrary α)
  exact ⟨⟨u₀, hu₀, fun v hv ↦ unique_fixedPt_of_max7 hd hself hφ hcontr hv hu₀⟩, fun u hu x₀ ↦
    let ⟨_, hv, hxv⟩ := hconv x₀; unique_fixedPt_of_max7 hd hself hφ hcontr hv hu ▸ hxv⟩
private lemma step_tendsto_zero_of_max7_bdd {α : Type*} {d : α → α → ℝ} {T : α → α}
    (hd : IsMetricLike d) {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ a b : α, ψ (d (T a) (T b)) ≤ ψ (max7 d T a b) - φ (max7 d T a b)) {x₀ : α}
    {C : ℝ} (hC : ∀ i j : ℕ, d (T^[i] x₀) (T^[j] x₀) ≤ C) :
    Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (𝓝 0) := by
  let x : ℕ → α := fun n ↦ T^[n] x₀
  let s : ℕ → ℝ := fun n ↦ sSup { r | ∃ i ≥ n, ∃ j ≥ n, d (x i) (x j) = r }
  have hs_ne : ∀ n, ({ r | ∃ i ≥ n, ∃ j ≥ n, d (x i) (x j) = r } : Set ℝ).Nonempty :=
    fun n ↦ ⟨_, n, le_rfl, n, le_rfl, rfl⟩
  have hs_bdd : ∀ n, BddAbove { r | ∃ i ≥ n, ∃ j ≥ n, d (x i) (x j) = r } :=
    fun n ↦ ⟨C, by rintro _ ⟨i, _, j, _, rfl⟩; exact hC i j⟩
  have hs_nn : ∀ n, 0 ≤ s n :=
    fun n ↦ (hd.nonneg _ _).trans (le_csSup (hs_bdd n) ⟨n, le_rfl, n, le_rfl, rfl⟩)
  have hs_anti : Antitone s := fun m n hmn ↦ csSup_le_csSup (hs_bdd m) (hs_ne n)
    (by rintro _ ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hmn.trans hi, j, hmn.trans hj, rfl⟩)
  let L := ⨅ n, s n; have hL_nn : 0 ≤ L := le_ciInf hs_nn
  have hs_tend : Tendsto s atTop (𝓝 L) :=
    tendsto_atTop_ciInf hs_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact hs_nn n⟩
  choose i hi j hj hij_lt using (fun n : ℕ ↦ by
    obtain ⟨_, ⟨i, hi, j, hj, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hs_ne (n + 1))
      (sub_lt_self (s (n + 1)) (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
    exact ⟨i, hi, j, hj, h⟩ :
    ∀ n : ℕ, ∃ i ≥ n + 1, ∃ j ≥ n + 1, s (n + 1) - 1 / ((n : ℝ) + 1) < d (x i) (x j))
  have ha_tend : Tendsto (fun n ↦ d (x (i n)) (x (j n))) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n ↦ s (n + 1) - 1 / ((n : ℝ) + 1)) atTop (𝓝 L) := by
      simpa using (hs_tend.comp (tendsto_add_atTop_nat 1)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (hs_tend.comp (tendsto_add_atTop_nat 1))
      (fun n ↦ (hij_lt n).le) fun n ↦ le_csSup (hs_bdd (n + 1)) ⟨i n, hi n, j n, hj n, rfl⟩
  let M : ℕ → ℝ := fun n ↦ max7 d T (x (i n - 1)) (x (j n - 1))
  have hM_nn : ∀ a b, 0 ≤ max7 d T a b := fun a b ↦ le_max_of_le_left (hd.nonneg a b)
  have hM_le : ∀ n, M n ≤ s n := fun n ↦ have _ := hi n; have _ := hj n
    max7_iterate_le fun _ _ _ _ ↦ le_csSup (hs_bdd n) ⟨_, by omega, _, by omega, rfl⟩
  obtain ⟨M_star, hM_mem, φ_idx, hφ_mono, hM_sub⟩ := isCompact_Icc.tendsto_subseq (fun n ↦
    ⟨hM_nn _ _, (hM_le n).trans (hs_anti (Nat.zero_le n))⟩ : ∀ n, M n ∈ Icc 0 (s 0))
  have hsub_ineq : ∀ k, ψ (d (x (i (φ_idx k))) (x (j (φ_idx k)))) ≤
      ψ (M (φ_idx k)) - φ (M (φ_idx k)) := fun k ↦ by
    have _ := hi (φ_idx k); have _ := hj (φ_idx k)
    simpa only [x, ← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.sub_add_cancel
      (by omega : 1 ≤ i (φ_idx k)), Nat.sub_add_cancel (by omega : 1 ≤ j (φ_idx k))] using
      hcontr (x (i (φ_idx k) - 1)) (x (j (φ_idx k) - 1))
  have hM_nhds : Tendsto (fun k ↦ M (φ_idx k)) atTop (𝓝[Ici (0 : ℝ)] M_star) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_sub
      (Eventually.of_forall fun _ ↦ hM_nn _ _)
  have hψa := (hψ.continuousOn L hL_nn).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ha_tend.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun _ ↦ hd.nonneg _ _))
  have hψM := (hψ.continuousOn M_star hM_mem.1).tendsto.comp hM_nhds
  have hM0 : M_star = 0 := by
    by_contra hne; have hMp : 0 < M_star := lt_of_le_of_ne hM_mem.1 (Ne.symm hne)
    have hqp : 0 < φ M_star / 4 := div_pos (hφ.map_pos hMp) (by norm_num)
    have hψ_le := hψ.monotoneOn hM_mem.1 hL_nn (le_of_tendsto_of_tendsto' hM_sub
      (hs_tend.comp hφ_mono.tendsto_atTop) fun k ↦ hM_le (φ_idx k))
    obtain ⟨k, ⟨h1, h2⟩, h3⟩ := (((hψa.eventually (Ioi_mem_nhds (sub_lt_self (ψ L) hqp))).and
      (hψM.eventually (Iio_mem_nhds (lt_add_of_pos_right (ψ M_star) hqp)))).and
      (hM_nhds.eventually (hφ.lowerSemicontinuousOn M_star hM_mem.1 (φ M_star / 2)
        (half_lt_self (hφ.map_pos hMp))))).exists
    dsimp only [Function.comp_apply] at h1 h2; linarith [hsub_ineq k]
  have hψL0 : ψ L = 0 := le_antisymm (by
    rw [hM0, hψ.map_zero] at hψM; exact le_of_tendsto_of_tendsto' hψa hψM fun k ↦
      (hsub_ineq k).trans (sub_le_self _ (hφ.map_nonneg (hM_nn _ _)))) (hψ.map_nonneg hL_nn)
  rw [(hψ.map_eq_zero_iff hL_nn).mp hψL0] at hs_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_tend
    (fun _ ↦ hd.nonneg _ _) (fun n ↦ le_csSup (hs_bdd n) ⟨n, le_rfl, n + 1, Nat.le_succ n, rfl⟩)
private lemma orbit_bdd_of_max7_coercive {α : Type*} {d : α → α → ℝ} {T : α → α}
    (hd : IsMetricLike d) (hself : ∀ a b : α, d a a ≤ d a b)
    (htri_inf : ∀ a b c : α, d a c ≤ d a b + d b c) {φ : ℝ → ℝ} (hφ : IsDoricPhi φ)
    (hcoerc : Tendsto φ atTop atTop)
    (hcontr : ∀ a b : α, d (T a) (T b) ≤ max7 d T a b - φ (max7 d T a b)) (x₀ : α) :
    ∃ C : ℝ, ∀ i j : ℕ, d (T^[i] x₀) (T^[j] x₀) ≤ C := by
  let x : ℕ → α := fun n ↦ T^[n] x₀; let a₀ := d (x 0) (x 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hcoerc (a₀ + 1))
  let R := max R₀ a₀; refine ⟨R + a₀, fun i j ↦ ?_⟩
  cases hN : max i j with
  | zero =>
    have hi0 : i = 0 := (by omega); have hj0 : j = 0 := (by omega); subst hi0 hj0
    exact (hself (x 0) (x 1)).trans (le_add_of_nonneg_left ((hd.nonneg _ _).trans
      (le_max_right _ _)))
  | succ N =>
    obtain ⟨q₀, hq₀⟩ := Finite.exists_max
      (fun q : Fin (N + 1) × Fin (N + 1) ↦ d (x (q.1.1 + 1)) (x (q.2.1 + 1)))
    let D₁ := d (x (q₀.1.1 + 1)) (x (q₀.2.1 + 1))
    have hpos_le : ∀ r t, 1 ≤ r → r ≤ N + 1 → 1 ≤ t → t ≤ N + 1 → d (x r) (x t) ≤ D₁ :=
      fun r t hr1 _ ht1 _ ↦ by
        have hq := hq₀ (⟨r - 1, by omega⟩, ⟨t - 1, by omega⟩)
        dsimp only at hq; rwa [Nat.sub_add_cancel hr1, Nat.sub_add_cancel ht1] at hq
    have hall_le : ∀ r t : ℕ, r ≤ N + 1 → t ≤ N + 1 → d (x r) (x t) ≤ D₁ + a₀ := by
      have h0_le : ∀ t : ℕ, t ≤ N + 1 → d (x 0) (x t) ≤ D₁ + a₀ := fun t ht ↦ by
        rcases Nat.eq_zero_or_pos t with rfl | ht1
        · exact (hself (x 0) (x 1)).trans (le_add_of_nonneg_left (hd.nonneg _ _))
        · linarith [htri_inf (x 0) (x 1) (x t), hpos_le 1 t (by omega) (by omega) ht1 ht]
      intro r t hr ht; rcases Nat.eq_zero_or_pos r with rfl | hr1; · exact h0_le t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht1; · rw [hd.symm]; exact h0_le r hr
      exact (hpos_le r t hr1 hr ht1 ht).trans (le_add_of_nonneg_right (hd.nonneg _ _))
    have hD₁_R : D₁ ≤ R := by
      rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
      · have h11 : d (x 1) (x 1) ≤ a₀ := (hself (x 1) (x 0)).trans_eq (hd.symm (x 1) (x 0))
        have hq1 : q₀.1.1 = 0 := by omega
        have hq2 : q₀.2.1 = 0 := by omega
        simpa only [D₁, hq1, hq2] using h11.trans (le_max_right R₀ a₀)
      · have hstep_R : ∀ u v : ℕ, 1 ≤ u → u ≤ N → 1 ≤ v → v ≤ N + 1 →
            d (x u) (x v) = D₁ → D₁ ≤ R := fun u v hu1 huN hv1 hvN huv ↦ by
          let M := max7 d T (x (u - 1)) (x (v - 1))
          have hM_le : M ≤ D₁ + a₀ :=
            max7_iterate_le fun _ _ _ _ ↦ hall_le _ _ (by omega) (by omega)
          have hineq := hcontr (x (u - 1)) (x (v - 1))
          simp only [x, ← Function.iterate_succ_apply', Nat.succ_eq_add_one,
            Nat.sub_add_cancel hu1, Nat.sub_add_cancel hv1] at hineq
          change d (x u) (x v) ≤ M - φ M at hineq; rw [huv] at hineq
          have hDM := hineq.trans (sub_le_self _ (hφ.map_nonneg
            (le_max_of_le_left (hd.nonneg _ _))))
          by_contra hlt; push Not at hlt
          linarith [hR₀ M ((le_max_left R₀ a₀).trans (hlt.trans_le hDM).le)]
        by_cases hq1 : q₀.1.1 < N
        · exact hstep_R (q₀.1.1 + 1) (q₀.2.1 + 1) (by omega) (by omega) (by omega) (by omega) rfl
        · by_cases hq2 : q₀.2.1 < N
          · exact hstep_R (q₀.2.1 + 1) (q₀.1.1 + 1) (by omega) (by omega) (by omega) (by omega)
              (hd.symm _ _)
          · have hq1e : q₀.1.1 = N := by omega
            have hq2e : q₀.2.1 = N := by omega
            have h1 : d (x (N + 1)) (x (N + 1)) ≤ d (x N) (x (N + 1)) :=
              hd.symm (x N) (x (N + 1)) ▸ hself (x (N + 1)) (x N)
            have hD_eq : D₁ = d (x (N + 1)) (x (N + 1)) := by dsimp only [D₁]; rw [hq1e, hq2e]
            exact hstep_R N (N + 1) (by omega) le_rfl (by omega) le_rfl (le_antisymm
              (hpos_le N (N + 1) (by omega) (by omega) (by omega) le_rfl) (by linarith))
    exact (hall_le i j (by omega) (by omega)).trans (by linarith [hD₁_R])
private lemma partialHausdorffDist_iUnion_le {X : Type*} {p : X → X → ℝ} (hp : IsPartialMetric p)
    {k : ℕ} [NeZero k] (R S : Fin k → Set X) (hRne : ∀ i, (R i).Nonempty)
    (hSne : ∀ i, (S i).Nonempty) (hR : ∀ i, IsPartialBounded p (R i))
    (hS : ∀ i, IsPartialBounded p (S i)) :
    partialHausdorffDist p (⋃ i, R i) (⋃ i, S i) ≤
      ⨆ i : Fin k, partialHausdorffDist p (R i) (S i) := by
  have hhex : ∀ (A B : Fin k → Set X), (∀ i, (A i).Nonempty) → (∀ i, (B i).Nonempty) →
      (∀ i, IsPartialBounded p (A i)) → (∀ i, IsPartialBounded p (B i)) →
      partialExcess p (⋃ i, A i) (⋃ i, B i) ≤
        ⨆ i : Fin k, partialHausdorffDist p (A i) (B i) := fun A B hAne hBne hAb hBb ↦ by
    rw [partialExcess_apply]; refine csSup_le (Nonempty.image _ ⟨_, mem_iUnion.mpr ⟨0,
      (hAne 0).some_mem⟩⟩) ?_; rintro _ ⟨x, hx, rfl⟩; obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨C, hC⟩ := hp.bddAbove_image_partial_of_isPartialBounded (hAb i) (hBb i)
    have hbdd : BddAbove ((fun a ↦ partialPtSetDist p a (B i)) '' (A i)) := ⟨C, by
      rintro _ ⟨a, ha, rfl⟩; exact (hp.partialPtSetDist_le_of_mem a (hBne i).some_mem).trans
        (hC a ha _ (hBne i).some_mem)⟩
    have h3 : partialExcess p (A i) (B i) ≤ partialHausdorffDist p (A i) (B i) := by
      rw [partialHausdorffDist_apply]; exact le_max_left _ _
    exact (((hp.le_partialPtSetDist_iff (hBne i)).mpr fun b hb ↦ hp.partialPtSetDist_le_of_mem x
      (mem_iUnion.mpr ⟨i, hb⟩)).trans (le_csSup hbdd ⟨x, hxi, rfl⟩)).trans (h3.trans (le_ciSup
      (Finite.bddAbove_range (fun j ↦ partialHausdorffDist p (A j) (B j))) i))
  rw [partialHausdorffDist_apply, max_le_iff]
  exact ⟨hhex R S hRne hSne hR hS, (hhex S R hSne hRne hS hR).trans (ciSup_mono
    (Finite.bddAbove_range (fun j ↦ partialHausdorffDist p (R j) (S j)))
    fun i ↦ hp.partialHausdorffDist_symm (S i) (R i) ▸ le_rfl)⟩
private lemma exists_pair_le_of_hausdorffDist_pos {X : Type*} [MetricSpace X] {k : ℕ} [NeZero k]
    {f : Fin k → X → X} (hf : ∀ i, Continuous (f i)) {A B : NonemptyCompacts X} :
    0 < hausdorffDist (⋃ i, f i '' (A : Set X)) (⋃ i, f i '' (B : Set X)) →
    ∃ (i : Fin k) (a b : X), a ∈ (A : Set X) ∧ b ∈ (B : Set X) ∧
      dist a b ≤ hausdorffDist (A : Set X) (B : Set X) ∧
      hausdorffDist (⋃ i, f i '' (A : Set X)) (⋃ i, f i '' (B : Set X)) ≤
        dist (f i a) (f i b) := fun _ ↦ by
  let R : Fin k → Set X := fun i ↦ f i '' (A : Set X)
  let S : Fin k → Set X := fun i ↦ f i '' (B : Set X)
  have hbR : BddAbove (range (fun j : Fin k ↦ hausdorffDist (R j) (S j))) :=
    Finite.bddAbove_range _
  have hbd : ∀ i, hausdorffEDist (R i) (S i) ≠ ⊤ := fun i ↦
    hausdorffEDist_ne_top_of_nonempty_of_bounded (A.nonempty.image _) (B.nonempty.image _)
      (A.isCompact.image (hf i)).isBounded (B.isCompact.image (hf i)).isBounded
  have hle_sup : hausdorffDist (⋃ i, R i) (⋃ i, S i) ≤ ⨆ i : Fin k, hausdorffDist (R i) (S i) :=
    hausdorffDist_le_of_infDist (le_ciSup_of_le hbR 0 hausdorffDist_nonneg)
      (fun x hx ↦ by obtain ⟨i, hxi⟩ := mem_iUnion.mp hx; exact (infDist_le_infDist_of_subset
        (subset_iUnion S i) (B.nonempty.image _)).trans ((infDist_le_hausdorffDist_of_mem hxi
        (hbd i)).trans (le_ciSup hbR i)))
      (fun y hy ↦ by
        obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
        refine (infDist_le_infDist_of_subset (subset_iUnion R i) (A.nonempty.image _)).trans
          ((infDist_le_hausdorffDist_of_mem hyi ?_).trans ?_)
        · rw [hausdorffEDist_comm]; exact hbd i
        · rw [hausdorffDist_comm]; exact le_ciSup hbR i)
  obtain ⟨i, hi_max⟩ := Finite.exists_max (fun i : Fin k ↦ hausdorffDist (R i) (S i))
  have hi := hle_sup.trans (ciSup_le hi_max)
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_max⟩ := (A.isCompact.image (hf i)).exists_isMaxOn
    (A.nonempty.image _) (continuous_infDist_pt (S i)).continuousOn
  obtain ⟨_, ⟨b, hb, rfl⟩, hb_max⟩ := (B.isCompact.image (hf i)).exists_isMaxOn
    (B.nonempty.image _) (continuous_infDist_pt (R i)).continuousOn
  have hmem_dist : ∀ (U V : NonemptyCompacts X) (u : X), u ∈ (U : Set X) →
      ∃ v ∈ (V : Set X), dist u v ≤ hausdorffDist (U : Set X) (V : Set X) := fun U V u hu ↦ by
    obtain ⟨v, hv, hv_min⟩ := V.isCompact.exists_isMinOn V.nonempty
      (continuous_const.dist continuous_id).continuousOn
    exact ⟨v, hv, (le_antisymm (infDist_le_dist_of_mem hv) ((le_infDist V.nonempty).mpr fun y hy ↦
      hv_min hy)).symm.trans_le (infDist_le_hausdorffDist_of_mem hu
      (hausdorffEDist_ne_top_of_nonempty_of_bounded U.nonempty V.nonempty U.isCompact.isBounded
        V.isCompact.isBounded))⟩
  rcases le_max_iff.mp (hausdorffDist_le_of_infDist (le_max_of_le_left infDist_nonneg)
      (fun _ hr ↦ (ha_max hr).trans (le_max_left _ _))
      (fun _ hs ↦ (hb_max hs).trans (le_max_right _ _))) with ha_le | hb_le
  · obtain ⟨b, hb, hdb⟩ := hmem_dist A B a ha
    exact ⟨i, a, b, ha, hb, hdb, hi.trans (ha_le.trans (infDist_le_dist_of_mem ⟨b, hb, rfl⟩))⟩
  · obtain ⟨a, ha, hda⟩ := hmem_dist B A b hb; rw [dist_comm b a, hausdorffDist_comm] at hda
    exact ⟨i, a, b, ha, hb, hda, (dist_comm (f i a) (f i b)).symm ▸ hi.trans (hb_le.trans
      (infDist_le_dist_of_mem ⟨a, ha, rfl⟩))⟩

end PrivateHelpers

/-! ### Generalized $(\psi, \varphi)$-Contractions, Hutchinson Operators, and Attractors -/

section HutchinsonDefinitions

/-- Seven-term maximum expression $M_p(x, y)$ from Definition 4.5 for a self-map $f$ on
$(X, p)$. -/
@[expose]
noncomputable def genPsiPhiContractionMax {X : Type*} (p : X → X → ℝ) (f : X → X)
    (x y : X) : ℝ :=
  max (p x y) (max (p (f x) x) (max (p (f y) y) (max (p (f^[2] x) (f x))
    (max (p (f^[2] y) y) (max (p (f^[2] y) (f y)) ((p (f x) y + p (f y) x) / 2))))))
/-- Definitional unfolding of `genPsiPhiContractionMax`. -/
lemma genPsiPhiContractionMax_def {X : Type*} (p : X → X → ℝ) (f : X → X) :
    genPsiPhiContractionMax p f = fun x y ↦ max (p x y) (max (p (f x) x) (max (p (f y) y)
      (max (p (f^[2] x) (f x)) (max (p (f^[2] y) y) (max (p (f^[2] y) (f y))
        ((p (f x) y + p (f y) x) / 2)))))) := rfl
/-- Pointwise evaluation of `genPsiPhiContractionMax`. -/
@[simp, grind =]
lemma genPsiPhiContractionMax_apply {X : Type*} (p : X → X → ℝ) (f : X → X) (x y : X) :
    genPsiPhiContractionMax p f x y = max (p x y) (max (p (f x) x) (max (p (f y) y)
      (max (p (f^[2] x) (f x)) (max (p (f^[2] y) y) (max (p (f^[2] y) (f y))
        ((p (f x) y + p (f y) x) / 2)))))) := rfl
/-- A self-mapping $f : X \to X$ on $(X, p)$ is a generalized $(\psi, \varphi)$-contraction
if $\psi(p(f x, f y)) \le \psi(M_p(x, y)) - \varphi(M_p(x, y))$ for all $x, y \in X$. -/
@[expose]
def IsGenPsiPhiContraction {X : Type*} (p : X → X → ℝ) (ψ φ : ℝ → ℝ) (f : X → X) : Prop :=
  ∀ x y : X, ψ (p (f x) (f y)) ≤
    ψ (genPsiPhiContractionMax p f x y) - φ (genPsiPhiContractionMax p f x y)
/-- Definitional unfolding of `IsGenPsiPhiContraction`. -/
lemma isGenPsiPhiContraction_def {X : Type*} (p : X → X → ℝ) (ψ φ : ℝ → ℝ) (f : X → X) :
    IsGenPsiPhiContraction p ψ φ f = ∀ x y : X, ψ (p (f x) (f y)) ≤
      ψ (genPsiPhiContractionMax p f x y) - φ (genPsiPhiContractionMax p f x y) := rfl
/-- Unfolding characterization of `IsGenPsiPhiContraction`. -/
@[simp, grind =]
lemma isGenPsiPhiContraction_iff {X : Type*} {p : X → X → ℝ} {ψ φ : ℝ → ℝ} {f : X → X} :
    IsGenPsiPhiContraction p ψ φ f ↔ ∀ x y : X, ψ (p (f x) (f y)) ≤
      ψ (genPsiPhiContractionMax p f x y) - φ (genPsiPhiContractionMax p f x y) := Iff.rfl
/-- Pointwise evaluation of `IsGenPsiPhiContraction`. -/
lemma IsGenPsiPhiContraction.apply {X : Type*} {p : X → X → ℝ} {ψ φ : ℝ → ℝ} {f : X → X}
    (hf : IsGenPsiPhiContraction p ψ φ f) (x y : X) : ψ (p (f x) (f y)) ≤
      ψ (genPsiPhiContractionMax p f x y) - φ (genPsiPhiContractionMax p f x y) := hf x y
/-- A nonempty compact subset $A$ is an *attractor* of $T$ with respect to $p$ if $T(A) = A$ and
there is an open basin $U \supseteq A$ such that $H_p(T^m(B), A) \to 0$ for all nonempty compact
$B \subseteq U$. -/
@[expose]
def IsPartialIFSAttractor {X : Type*} [TopologicalSpace X] (p : X → X → ℝ)
    (T : NonemptyCompacts X → NonemptyCompacts X) (A : NonemptyCompacts X) : Prop :=
  T A = A ∧ ∃ U : Set X, IsOpen U ∧ (A : Set X) ⊆ U ∧ ∀ B : NonemptyCompacts X,
    (B : Set X) ⊆ U → Tendsto (fun m ↦ partialHausdorffDist p (T^[m] B : Set X) (A : Set X))
      atTop (nhds 0)
/-- Definitional unfolding of `IsPartialIFSAttractor`. -/
lemma isPartialIFSAttractor_def {X : Type*} [TopologicalSpace X] (p : X → X → ℝ)
    (T : NonemptyCompacts X → NonemptyCompacts X) (A : NonemptyCompacts X) :
    IsPartialIFSAttractor p T A = (T A = A ∧ ∃ U : Set X, IsOpen U ∧ (A : Set X) ⊆ U ∧
      ∀ B : NonemptyCompacts X, (B : Set X) ⊆ U → Tendsto (fun m ↦
        partialHausdorffDist p (T^[m] B : Set X) (A : Set X)) atTop (nhds 0)) := rfl
/-- Unfolding characterization of `IsPartialIFSAttractor`. -/
@[simp, grind =]
lemma isPartialIFSAttractor_iff {X : Type*} [TopologicalSpace X] {p : X → X → ℝ}
    {T : NonemptyCompacts X → NonemptyCompacts X} {A : NonemptyCompacts X} :
    IsPartialIFSAttractor p T A ↔ T A = A ∧ ∃ U : Set X, IsOpen U ∧ (A : Set X) ⊆ U ∧
      ∀ B : NonemptyCompacts X, (B : Set X) ⊆ U → Tendsto (fun m ↦
        partialHausdorffDist p (T^[m] B : Set X) (A : Set X)) atTop (nhds 0) := Iff.rfl
/-- Every fixed point of $T$ that attracts all nonempty compact sets in $H_p$ is an IFS
attractor with basin $U = \mathrm{univ}$. -/
theorem isPartialIFSAttractor_of_tendsto {X : Type*} [TopologicalSpace X] {p : X → X → ℝ}
    {T : NonemptyCompacts X → NonemptyCompacts X} {A : NonemptyCompacts X} (hA : T A = A)
    (htend : ∀ B : NonemptyCompacts X, Tendsto (fun m ↦
      partialHausdorffDist p (T^[m] B : Set X) (A : Set X)) atTop (nhds 0)) :
    IsPartialIFSAttractor p T A := ⟨hA, univ, isOpen_univ, subset_univ _, fun B _ ↦ htend B⟩
private def unitIntervalMaxDist (x y : Icc (0 : ℝ) 1) : ℝ := max (x : ℝ) y
private lemma isPartialMetric_unitIntervalMaxDist : IsPartialMetric unitIntervalMaxDist := by
  let ι : Icc (0 : ℝ) 1 → Ici (0 : ℝ) := fun x ↦ ⟨x.1, x.2.1⟩; have hp := isPartialMetric_maxNonneg
  refine ⟨fun x y ↦ hp.nonneg (ι x) (ι y), fun x y ↦ ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦
      Subtype.ext (by dsimp only [unitIntervalMaxDist] at h1 h2; simp only [max_self] at h1 h2
                      linarith [le_max_left (x : ℝ) y, le_max_right (x : ℝ) y])⟩,
    fun x y ↦ hp.self_le (ι x) (ι y), fun x y ↦ hp.symm (ι x) (ι y),
    fun x y z ↦ hp.triangle (ι x) (ι y) (ι z)⟩
private lemma unitIntervalMaxDist_unif_eq :
    isPartialMetric_unitIntervalMaxDist.partialSymmMetricSpace.toUniformSpace =
      (inferInstance : UniformSpace (Icc (0 : ℝ) 1)) := by
  ext s; have hs : ∀ a b : Icc (0 : ℝ) 1, @dist _
      isPartialMetric_unitIntervalMaxDist.partialSymmMetricSpace.toDist a b = |(a : ℝ) - b| :=
    fun a b ↦ isPartialMetric_unitIntervalMaxDist.partialSymmMetricSpace_dist a b ▸
      partialSymmDist_maxNonneg ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
  rw [@mem_uniformity_dist _
    isPartialMetric_unitIntervalMaxDist.partialSymmMetricSpace.toPseudoMetricSpace s,
    @mem_uniformity_dist (Icc (0 : ℝ) 1) inferInstance s]; simp only [hs, Subtype.dist_eq]
  simp only [Real.dist_eq]
private lemma unitIntervalMaxDist_top_eq :
    isPartialMetric_unitIntervalMaxDist.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Icc (0 : ℝ) 1)) :=
  congrArg (@UniformSpace.toTopologicalSpace (Icc (0 : ℝ) 1)) unitIntervalMaxDist_unif_eq
private lemma isMetricLikeComplete_unitIntervalMaxDist :
    IsMetricLikeComplete unitIntervalMaxDist := by
  rw [isPartialMetric_unitIntervalMaxDist.isMetricLikeComplete_iff_completeSpace_partialSymm,
    unitIntervalMaxDist_unif_eq]; exact isClosed_Icc.completeSpace_coe
private noncomputable def halfCutMap (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := by
  classical
  exact if (x : ℝ) < 1 / 2 then ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
    else ⟨0, le_rfl, zero_le_one⟩
private lemma halfCutMap_contraction (x y : Icc (0 : ℝ) 1) :
    unitIntervalMaxDist (halfCutMap x) (halfCutMap y) ≤
      (1 / 2 : ℝ) * unitIntervalMaxDist x y := by
  dsimp only [halfCutMap, unitIntervalMaxDist]; split_ifs
  · exact max_le (by linarith [le_max_left (x : ℝ) y]) (by linarith [le_max_right (x : ℝ) y])
  · rw [max_eq_left (by linarith [x.2.1])]; linarith [le_max_left (x : ℝ) y]
  · rw [max_eq_right (by linarith [y.2.1])]; linarith [le_max_right (x : ℝ) y]
  · rw [max_self]; linarith [x.2.1, le_max_left (x : ℝ) y]
private lemma halfCutMap_not_compact_image : let hp := isPartialMetric_unitIntervalMaxDist
    ¬ @IsCompact (Icc (0 : ℝ) 1) hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
        (halfCutMap '' univ) := by
  intro hp hcomp; rw [unitIntervalMaxDist_top_eq] at hcomp
  have hcl : (⟨1 / 4, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ closure (halfCutMap '' univ) :=
    mem_closure_iff.mpr fun ε hε ↦ by
      let δ := min ε (1 / 4); have hδ : 0 < δ := lt_min hε (by norm_num)
      let x : Icc (0 : ℝ) 1 := ⟨1 / 2 - δ, by constructor <;> linarith [min_le_right ε (1 / 4)]⟩
      have hite : halfCutMap x = ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by
        dsimp only [halfCutMap]; exact ite_eq_left_iff.mpr fun h ↦
          (h (show (x : ℝ) < 1 / 2 by change 1 / 2 - δ < _; linarith)).elim
      refine ⟨halfCutMap x, ⟨x, mem_univ x, rfl⟩, ?_⟩
      rw [hite, Subtype.dist_eq, Real.dist_eq]; change |1 / 4 - (1 / 2 - δ) / 2| < ε
      rw [show (1 / 4 - (1 / 2 - δ) / 2 : ℝ) = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith [min_le_left ε (1 / 4)]
  rw [hcomp.isClosed.closure_eq] at hcl; obtain ⟨x, _, hx⟩ := hcl
  have hval := congr_arg Subtype.val hx; dsimp only [halfCutMap] at hval
  split_ifs at hval <;> linarith
/-- Without $p^S$-continuity of the constituent maps, a generalized $(\psi, \varphi)$-contraction
on a complete partial metric space need not preserve compactness in $(X, p^S)$. -/
theorem discontinuous_genPsiPhiContraction_not_compact_image :
    ∃ (X : Type) (p : X → X → ℝ) (hp : IsPartialMetric p) (ψ φ : ℝ → ℝ) (f : X → X),
      IsMetricLikeComplete p ∧ IsDoricPsi ψ ∧ IsDoricPhi φ ∧ IsGenPsiPhiContraction p ψ φ f ∧
        ∃ A : Set X, @IsCompact X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace A ∧
          ¬ @IsCompact X
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f '' A) := by
  refine ⟨Icc (0 : ℝ) 1, unitIntervalMaxDist, isPartialMetric_unitIntervalMaxDist, id,
    fun t ↦ t / 2, halfCutMap, isMetricLikeComplete_unitIntervalMaxDist, isDoricPsi_id,
    isDoricPhi_iff.mpr ⟨fun t ht ↦ div_nonneg ht zero_le_two, (continuous_id.div_const
      2).continuousOn.lowerSemicontinuousOn, fun t _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by
        subst h; norm_num⟩⟩,
    fun x y ↦ ?_, univ, by rw [unitIntervalMaxDist_top_eq]; exact isCompact_univ,
    halfCutMap_not_compact_image⟩
  simp only [id_eq]; linarith [halfCutMap_contraction x y, mul_le_mul_of_nonneg_left
    (show unitIntervalMaxDist x y ≤ genPsiPhiContractionMax unitIntervalMaxDist halfCutMap x y
      from le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end HutchinsonDefinitions

/-! ### Partial Hutchinson Theorem (`NaSeTheorem4.7`) -/

section HutchinsonTheorem

/-- Seven-term maximum expression $M_{H_p}(A, B)$ for an operator $T$ on nonempty $p^S$-compact
subsets of $(X, p)$. -/
@[expose]
noncomputable def hutchinsonMax {X : Type*} [TopologicalSpace X] (p : X → X → ℝ)
    (T : NonemptyCompacts X → NonemptyCompacts X) (A B : NonemptyCompacts X) : ℝ :=
  max (partialHausdorffDist p (A : Set X) B) (max (partialHausdorffDist p (A : Set X) (T A))
    (max (partialHausdorffDist p (B : Set X) (T B)) (max (partialHausdorffDist p (T^[2] A : Set X)
      (T A)) (max (partialHausdorffDist p (T^[2] A : Set X) B) (max (partialHausdorffDist p
        (T^[2] A : Set X) (T B)) ((partialHausdorffDist p (A : Set X) (T B) +
          partialHausdorffDist p (B : Set X) (T A)) / 2))))))
/-- Definitional unfolding of `hutchinsonMax`. -/
lemma hutchinsonMax_def {X : Type*} [TopologicalSpace X] (p : X → X → ℝ)
    (T : NonemptyCompacts X → NonemptyCompacts X) :
    hutchinsonMax p T = fun (A B : NonemptyCompacts X) ↦
      max (partialHausdorffDist p (A : Set X) B) (max (partialHausdorffDist p (A : Set X) (T A))
        (max (partialHausdorffDist p (B : Set X) (T B)) (max (partialHausdorffDist p
          (T^[2] A : Set X) (T A)) (max (partialHausdorffDist p (T^[2] A : Set X) B)
            (max (partialHausdorffDist p (T^[2] A : Set X) (T B)) ((partialHausdorffDist p
              (A : Set X) (T B) + partialHausdorffDist p (B : Set X) (T A)) / 2)))))) := rfl
/-- Pointwise evaluation of `hutchinsonMax`. -/
@[simp, grind =]
lemma hutchinsonMax_apply {X : Type*} [TopologicalSpace X] (p : X → X → ℝ)
    (T : NonemptyCompacts X → NonemptyCompacts X) (A B : NonemptyCompacts X) :
    hutchinsonMax p T A B = max (partialHausdorffDist p (A : Set X) B)
      (max (partialHausdorffDist p (A : Set X) (T A)) (max (partialHausdorffDist p (B : Set X)
        (T B)) (max (partialHausdorffDist p (T^[2] A : Set X) (T A)) (max (partialHausdorffDist p
          (T^[2] A : Set X) B) (max (partialHausdorffDist p (T^[2] A : Set X) (T B))
            ((partialHausdorffDist p (A : Set X) (T B) +
              partialHausdorffDist p (B : Set X) (T A)) / 2)))))) := rfl
/-- Uniqueness of fixed points of the Hutchinson operator in `NaSeTheorem4.7`. -/
theorem unique_fixedPt_partialHutchinson {X : Type*} [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i, @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
    {ψ φ : ℝ → ℝ} (hφ : IsDoricPhi φ)
    (hcontr : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A B,
      ψ (partialHausdorffDist p (T A).carrier (T B).carrier) ≤
        ψ (@hutchinsonMax X τ p T A B) - φ (@hutchinsonMax X τ p T A B)) :
    let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont
    ∀ U V : @NonemptyCompacts X τ, T U = U → T V = V → U = V := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace; intro τ T U V hU hV
  exact unique_fixedPt_of_max7 (partialHausdorffDist_isMetricLike_nonemptyCompacts hp)
    (partialHausdorffDist_self_le_compact hp) hφ hcontr hU hV
private structure MaxAbsPt where
  x : ℝ
  hx : 0 ≤ x
  y : ℝ
/-- Counterexample in a complete partial metric space showing that the averaged step inequality
claimed at `NaSeTheorem4.7` (`main.tex` L1190) fails for non-singleton compact subsets. -/
theorem partialHausdorff_avg_step_counterexample :
    ∃ (X : Type) (p : X → X → ℝ) (hp : IsPartialMetric p), IsMetricLikeComplete p ∧
      ∃ A B C : Set X, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
        @IsCompact X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace A ∧
        @IsCompact X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace B ∧
        @IsCompact X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace C ∧
        partialHausdorffDist p A B + partialHausdorffDist p B C <
          partialHausdorffDist p A C + partialHausdorffDist p B B ∧
        max (partialHausdorffDist p A B) (partialHausdorffDist p B C) <
          (partialHausdorffDist p A C + partialHausdorffDist p B B) / 2 := by
  let p : MaxAbsPt → MaxAbsPt → ℝ := fun a b ↦ max a.x b.x + |a.y - b.y|
  have hp : IsPartialMetric p := ⟨fun a b ↦ add_nonneg (le_max_of_le_left a.hx) (abs_nonneg _),
    fun a b ↦ ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by
      dsimp [p] at h1 h2; simp at h1 h2
      have hx : a.x = b.x := by
        linarith [le_max_left a.x b.x, le_max_right a.x b.x, abs_nonneg (a.y - b.y)]
      have hy : a.y = b.y := sub_eq_zero.mp (abs_eq_zero.mp (by
        linarith [le_max_right a.x b.x, abs_nonneg (a.y - b.y)]))
      cases a; cases b; simp only at hx hy; subst hx hy; rfl⟩,
    fun a b ↦ by dsimp [p]; simp; linarith [le_max_left a.x b.x, abs_nonneg (a.y - b.y)],
    fun a b ↦ by dsimp [p]; rw [max_comm, abs_sub_comm], fun a b c ↦ by
      dsimp [p]; simp only [max_self, sub_self, abs_zero, add_zero]
      rcases le_total a.x c.x with h | h
      · rw [max_eq_right h]
        linarith [le_max_right a.x b.x, le_max_right b.x c.x, abs_sub_le a.y b.y c.y]
      · rw [max_eq_left h]
        linarith [le_max_left a.x b.x, le_max_left b.x c.x, abs_sub_le a.y b.y c.y]⟩
  have hcomp : IsMetricLikeComplete p := by
    rw [hp.isMetricLikeComplete_iff_completeSpace_partialSymm]
    let _ : MetricSpace MaxAbsPt := hp.partialSymmMetricSpace
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hs : ∀ a b : MaxAbsPt, dist a b = |a.x - b.x| + 2 * |a.y - b.y| := fun a b ↦ by
      rw [hp.partialSymmMetricSpace_dist, partialSymmDist_apply]; dsimp [p]
      simp only [max_self, sub_self, abs_zero, add_zero]; rcases le_total a.x b.x with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hc : ∀ g : MaxAbsPt → ℝ, (∀ a b : MaxAbsPt, |g a - g b| ≤ dist a b) →
        CauchySeq (fun n ↦ g (u n)) := fun g hg ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [Real.dist_eq]; exact (hg _ _).trans_lt (hN m hm n hn)⟩
    obtain ⟨l1, hl1⟩ := cauchySeq_tendsto_of_complete (hc MaxAbsPt.x fun a b ↦ by
      rw [hs]; linarith [abs_nonneg (a.y - b.y)])
    obtain ⟨l2, hl2⟩ := cauchySeq_tendsto_of_complete (hc MaxAbsPt.y fun a b ↦ by
      rw [hs]; linarith [abs_nonneg (a.x - b.x), abs_nonneg (a.y - b.y)])
    have h0 : Tendsto (fun n ↦ |(u n).x - l1| + 2 * |(u n).y - l2|) atTop (𝓝 0) := by
      simpa only [Real.dist_eq, add_zero, mul_zero] using (tendsto_iff_dist_tendsto_zero.mp
        hl1).add ((tendsto_iff_dist_tendsto_zero.mp hl2).const_mul 2)
    exact ⟨⟨l1, isClosed_Ici.mem_of_tendsto hl1 (Eventually.of_forall fun n ↦ (u n).hx), l2⟩,
      tendsto_iff_dist_tendsto_zero.mpr (h0.congr fun n ↦ (hs _ _).symm)⟩
  have hex2 : ∀ x₁ x₂ y₁ y₂ : MaxAbsPt, partialExcess p {x₁, x₂} {y₁, y₂} =
      max (min (p x₁ y₁) (p x₁ y₂)) (min (p x₂ y₁) (p x₂ y₂)) := fun x₁ x₂ y₁ y₂ ↦ by
    have hpt : ∀ x : MaxAbsPt, partialPtSetDist p x {y₁, y₂} = min (p x y₁) (p x y₂) := fun x ↦
      le_antisymm (le_min (hp.partialPtSetDist_le_of_mem x (mem_insert _ _))
        (hp.partialPtSetDist_le_of_mem x (mem_insert_of_mem _ rfl)))
        ((hp.le_partialPtSetDist_iff (insert_nonempty _ _)).mpr
          (by rintro y (rfl | rfl) <;> [exact min_le_left _ _; exact min_le_right _ _]))
    rw [partialExcess_apply]; refine le_antisymm (csSup_le (by simp) ?_) (max_le ?_ ?_)
    · rintro _ ⟨x, (rfl | rfl), rfl⟩ <;> dsimp only <;> rw [hpt] <;>
        [exact le_max_left _ _; exact le_max_right _ _]
    · exact hpt x₁ ▸ le_csSup ((finite_singleton x₂).insert x₁ |>.image _).bddAbove
        ⟨x₁, mem_insert _ _, rfl⟩
    · exact hpt x₂ ▸ le_csSup ((finite_singleton x₂).insert x₁ |>.image _).bddAbove
        ⟨x₂, mem_insert_of_mem _ rfl, rfl⟩
  let A : Set MaxAbsPt := {⟨0, le_rfl, 0⟩, ⟨0, le_rfl, 10⟩}
  let B : Set MaxAbsPt := {⟨0, le_rfl, 1⟩, ⟨1, zero_le_one, 10⟩}
  let C : Set MaxAbsPt := {⟨0, le_rfl, 2⟩, ⟨0, le_rfl, 10⟩}
  have hval : partialHausdorffDist p A B = 1 ∧ partialHausdorffDist p B C = 1 ∧
      partialHausdorffDist p A C = 2 ∧ partialHausdorffDist p B B = 1 := by
    simp only [partialHausdorffDist_apply, A, B, C, hex2, p]; norm_num
  have hfin : ∀ S : Set MaxAbsPt, S.Finite →
      @IsCompact MaxAbsPt hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S :=
    fun S hS ↦ @Set.Finite.isCompact _
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace S hS
  exact ⟨MaxAbsPt, p, hp, hcomp, A, B, C, insert_nonempty _ _, insert_nonempty _ _,
    insert_nonempty _ _, hfin A (toFinite _), hfin B (toFinite _), hfin C (toFinite _),
    by rw [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2]; norm_num,
    by rw [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2]; norm_num⟩
private lemma partialHutchinson_of_step {X : Type*} [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p) {k : ℕ} [NeZero k]
    (f : Fin k → X → X)
    (hf_cont : ∀ i, @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A B,
      ψ (partialHausdorffDist p (T A).carrier (T B).carrier) ≤
        ψ (@hutchinsonMax X τ p T A B) - φ (@hutchinsonMax X τ p T A B))
    (hstep : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A₀, Tendsto
        (fun n ↦ partialHausdorffDist p (T^[n] A₀).carrier (T^[n + 1] A₀).carrier)
        atTop (𝓝 0)) :
    let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; (∃! U, T U = U) ∧ ∀ U, T U = U →
      (∀ A₀, Tendsto (fun n ↦ partialHausdorffDist p (T^[n] A₀).carrier U.carrier)
        atTop (𝓝 0)) ∧ @IsPartialIFSAttractor X τ p T U := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  let _ : Nonempty (NonemptyCompacts X) :=
    ⟨⟨⟨{Classical.arbitrary X}, isCompact_singleton⟩, singleton_nonempty _⟩⟩
  obtain ⟨huniq, htend⟩ := fixedPt_and_tendsto_of_max7_step
    (partialHausdorffDist_isMetricLike_nonemptyCompacts hp)
    (partialHausdorffDist_self_le_compact hp) (fun A hC ↦
      let ⟨U, _, hAU⟩ := hp.exists_tendsto_partialHausdorff_of_cauchy hcomp A hC; ⟨U, hAU⟩)
    hψ hφ hcontr hstep
  exact ⟨huniq, fun U hU ↦ ⟨htend U hU, isPartialIFSAttractor_of_tendsto hU (htend U hU)⟩⟩
/-- Partial Hutchinson theorem (`NaSeTheorem4.7`) under bounded Picard orbits. -/
theorem existsUnique_fixedPt_partialHutchinson {X : Type*} [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p) {k : ℕ} [NeZero k]
    (f : Fin k → X → X)
    (hf_cont : ∀ i, @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A B,
      ψ (partialHausdorffDist p (T A).carrier (T B).carrier) ≤
        ψ (@hutchinsonMax X τ p T A B) - φ (@hutchinsonMax X τ p T A B))
    (hbdd : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A₀, ∃ C : ℝ, ∀ i j : ℕ,
      partialHausdorffDist p (T^[i] A₀).carrier (T^[j] A₀).carrier ≤ C) :
    let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; (∃! U, T U = U) ∧ ∀ U, T U = U →
      (∀ A₀, Tendsto (fun n ↦ partialHausdorffDist p (T^[n] A₀).carrier U.carrier)
        atTop (𝓝 0)) ∧ @IsPartialIFSAttractor X τ p T U :=
  partialHutchinson_of_step hp hcomp f hf_cont hψ hφ hcontr fun A₀ ↦
    let ⟨_, hC⟩ := hbdd A₀
    step_tendsto_zero_of_max7_bdd (partialHausdorffDist_isMetricLike_nonemptyCompacts hp)
      hψ hφ hcontr hC
/-- Unconditional Partial Hutchinson theorem (`NaSeTheorem4.7`) on a complete metric space
($p(x, x) = 0$ for all $x$). -/
theorem existsUnique_fixedPt_partialHutchinson_of_isMetric {X : Type*} [Nonempty X]
    {p : X → X → ℝ} (hp : IsPartialMetric p) (hmet : ∀ x : X, p x x = 0)
    (hcomp : IsMetricLikeComplete p) {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i, @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A B,
      ψ (partialHausdorffDist p (T A).carrier (T B).carrier) ≤
        ψ (@hutchinsonMax X τ p T A B) - φ (@hutchinsonMax X τ p T A B)) :
    let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; (∃! U, T U = U) ∧ ∀ U, T U = U →
      (∀ A₀, Tendsto (fun n ↦ partialHausdorffDist p (T^[n] A₀).carrier U.carrier)
        atTop (𝓝 0)) ∧ @IsPartialIFSAttractor X τ p T U :=
  partialHutchinson_of_step hp hcomp f hf_cont hψ hφ hcontr fun A₀ ↦
    step_tendsto_zero_of_max7 (partialHausdorffDist_isMetricLike_nonemptyCompacts hp)
      (partialHausdorffDist_self_le_compact hp) (fun A B C ↦ by
        have hm := partialHausdorffDist_isMetricLike_nonemptyCompacts hp
        have htri := hm.triangle A C B; have hsym := hm.symm C B
        have hB : partialHausdorffDist p (B : Set X) (B : Set X) = 0 := by
          let _ : MetricSpace X := hp.partialSymmMetricSpace
          rw [partialHausdorffDist_apply, max_self, hp.partialExcess_self]
          exact le_antisymm (csSup_le (B.nonempty.image _) fun _ ⟨c, _, hc⟩ ↦ hc ▸ (hmet c).le)
            (Real.sSup_nonneg (by rintro _ ⟨c, _, rfl⟩; exact hp.nonneg c c))
        linarith) hψ hφ hcontr A₀
/-- Unconditional Partial Hutchinson theorem (`NaSeTheorem4.7`) for $\psi = \mathrm{id}$ and
coercive lower control function $\varphi(t) \to +\infty$ as $t \to +\infty$. -/
theorem existsUnique_fixedPt_partialHutchinson_of_coercive {X : Type*} [Nonempty X]
    {p : X → X → ℝ} (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p)
    {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i, @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
    {φ : ℝ → ℝ} (hφ : IsDoricPhi φ) (hcoerc : Tendsto φ atTop atTop)
    (hcontr : let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; ∀ A B,
      partialHausdorffDist p (T A).carrier (T B).carrier ≤
        @hutchinsonMax X τ p T A B - φ (@hutchinsonMax X τ p T A B)) :
    let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont; (∃! U, T U = U) ∧ ∀ U, T U = U →
      (∀ A₀, Tendsto (fun n ↦ partialHausdorffDist p (T^[n] A₀).carrier U.carrier)
        atTop (𝓝 0)) ∧ @IsPartialIFSAttractor X τ p T U :=
  partialHutchinson_of_step hp hcomp f hf_cont isDoricPsi_id hφ hcontr fun A₀ ↦
    let hm := partialHausdorffDist_isMetricLike_nonemptyCompacts hp
    step_tendsto_zero_of_max7_bdd hm isDoricPsi_id hφ hcontr (orbit_bdd_of_max7_coercive hm
      (partialHausdorffDist_self_le_compact hp) (fun a b c ↦ hm.symm c b ▸ hm.triangle a c b) hφ
      hcoerc hcontr A₀).choose_spec

end HutchinsonTheorem

/-! ### Corollaries (`NaSeCorollary4.9.`–`NaSeCorollary4.13.`) -/

section HutchinsonCorollaries

/-- Singleton generalized $(\psi, \varphi)$-contraction theorem (`NaSeCorollary4.9.`) on a
complete partial metric space without continuity or orbit-boundedness assumptions. -/
theorem existsUnique_fixedPt_singleton_genContraction {X : Type*} [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p) (f : X → X) {ψ φ : ℝ → ℝ}
    (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X,
      let M := max (p x y) (max (p x (f x)) (max (p y (f y)) (max (p (f^[2] x) (f x))
        (max (p (f^[2] x) y) (max (p (f^[2] x) (f y)) ((p x (f y) + p y (f x)) / 2))))))
      ψ (p (f x) (f y)) ≤ ψ M - φ M) :
    (∃! u : X, f u = u) ∧ ∀ u : X, f u = u → ∀ x₀ : X,
      Tendsto (fun n ↦ p (f^[n] x₀) u) atTop (𝓝 0) :=
  fixedPt_and_tendsto_of_max7_step hp.isMetricLike (fun a b ↦ hp.self_le a b)
    (fun x hC ↦ let ⟨u, hu, hu_c⟩ := (isMetricLikeComplete_iff.mp hcomp) x ⟨0, hC⟩;
      ⟨u, by rwa [tendsto_nhds_unique hu_c hC] at hu⟩) hψ hφ hcontr (step_tendsto_zero_of_max7
      hp.isMetricLike (fun a b ↦ hp.self_le a b) (fun a b c ↦ by linarith [hp.triangle a b c])
      hψ hφ hcontr)
/-- Partial-metric contraction IFS theorem (`NaSeCorollary4.10.`). -/
theorem existsUnique_fixedPt_partialContraction_ifs {X : Type*} [Nonempty X] {p : X → X → ℝ}
    (hp : IsPartialMetric p) (hcomp : IsMetricLikeComplete p) {k : ℕ} [NeZero k]
    (f : Fin k → X → X)
    (hf_cont : ∀ i, @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f i))
    (c : Fin k → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i < 1)
    (hcontr : ∀ (i : Fin k) (x y : X), p (f i x) (f i y) ≤ c i * p x y) :
    let τ := hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
    let T := @Dynamics.hutchinsonOp (Fin k) X τ _ _ f hf_cont
    (∃! U : @NonemptyCompacts X τ, T U = U) ∧
      ∀ U : @NonemptyCompacts X τ, T U = U → (∀ A₀, Tendsto
        (fun n ↦ partialHausdorffDist p (T^[n] A₀).carrier U.carrier) atTop (𝓝 0)) ∧
        @IsPartialIFSAttractor X τ p T U := by
  let _ : MetricSpace X := hp.partialSymmMetricSpace
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max c; let cM := c i₀
  have hφ : IsDoricPhi (fun t ↦ (1 - cM) * t) := isDoricPhi_iff.mpr
    ⟨fun t ht ↦ mul_nonneg (by linarith [hc1 i₀]) ht,
      (continuous_const.mul continuous_id).continuousOn.lowerSemicontinuousOn,
      fun t _ ↦ ⟨fun h ↦ by nlinarith [hc1 i₀], fun h ↦ by subst h; ring⟩⟩
  refine existsUnique_fixedPt_partialHutchinson_of_coercive hp hcomp f hf_cont hφ
    (Tendsto.const_mul_atTop (by linarith [hc1 i₀]) tendsto_id) fun A B ↦ ?_
  have hex_le : ∀ (i : Fin k) (U V : NonemptyCompacts X),
      partialExcess p (f i '' (U : Set X)) (f i '' (V : Set X)) ≤
        c i * partialExcess p (U : Set X) (V : Set X) := fun i U V ↦ by
    rw [partialExcess_apply]; refine csSup_le ((U.nonempty.image (f i)).image _) ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hpt : partialPtSetDist p (f i u) (f i '' (V : Set X)) ≤
        c i * partialPtSetDist p u (V : Set X) := by
      rcases eq_or_lt_of_le (hc0 i) with h0 | hp_i
      · rw [← h0, zero_mul]; exact (hp.partialPtSetDist_le_of_mem _ (mem_image_of_mem (f i)
          V.nonempty.some_mem)).trans (by simpa [← h0] using hcontr i u V.nonempty.some)
      · rw [← div_le_iff₀' hp_i]; exact (hp.le_partialPtSetDist_iff V.nonempty).mpr fun v hv ↦
          (div_le_iff₀' hp_i).mpr ((hp.partialPtSetDist_le_of_mem _
            (mem_image_of_mem (f i) hv)).trans (hcontr i u v))
    obtain ⟨C, hC⟩ := hp.bddAbove_image_partial_of_isPartialBounded
      (hp.isPartialBounded_of_isCompact_partialSymm U.isCompact)
      (hp.isPartialBounded_of_isCompact_partialSymm V.isCompact)
    exact hpt.trans (mul_le_mul_of_nonneg_left (by rw [partialExcess_apply]; exact le_csSup ⟨C, by
      rintro _ ⟨a, ha, rfl⟩; exact (hp.partialPtSetDist_le_of_mem a
        V.nonempty.some_mem).trans (hC a ha _ V.nonempty.some_mem)⟩ ⟨u, hu, rfl⟩) (hc0 i))
  have hT_le : partialHausdorffDist p (Dynamics.hutchinsonOp f hf_cont A : Set X)
      (Dynamics.hutchinsonOp f hf_cont B : Set X) ≤ cM * partialHausdorffDist p (A : Set X) B := by
    rw [Dynamics.coe_hutchinsonOp, Dynamics.coe_hutchinsonOp]
    refine (partialHausdorffDist_iUnion_le hp _ _ (fun i ↦ A.nonempty.image (f i))
      (fun i ↦ B.nonempty.image (f i))
      (fun i ↦ hp.isPartialBounded_of_isCompact_partialSymm (A.isCompact.image (hf_cont i)))
      (fun i ↦ hp.isPartialBounded_of_isCompact_partialSymm
        (B.isCompact.image (hf_cont i)))).trans (ciSup_le fun i ↦ ?_)
    rw [partialHausdorffDist_apply, max_le_iff]
    exact ⟨(hex_le i A B).trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (hc0 i)).trans
        (mul_le_mul_of_nonneg_right (hi₀ i) (hp.partialHausdorffDist_nonneg _ _))),
      (hex_le i B A).trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) (hc0 i)).trans
        (mul_le_mul_of_nonneg_right (hi₀ i) (hp.partialHausdorffDist_nonneg _ _)))⟩
  exact (hT_le.trans (mul_le_mul_of_nonneg_left
    (show partialHausdorffDist p (A : Set X) B ≤
        hutchinsonMax p (Dynamics.hutchinsonOp f hf_cont) A B
      from le_max_left _ _) (hc0 i₀))).trans_eq (by ring)
/-- Without $p^S$-continuity, even a strict partial-metric contraction $p(fx, fy) \le c\,p(x, y)$
with $c \in [0, 1)$ on a complete partial metric space need not preserve $p^S$-compactness. -/
theorem discontinuous_partialContraction_not_compact_image :
    ∃ (X : Type) (p : X → X → ℝ) (hp : IsPartialMetric p) (c : ℝ) (f : X → X),
      IsMetricLikeComplete p ∧ 0 ≤ c ∧ c < 1 ∧ (∀ x y : X, p (f x) (f y) ≤ c * p x y) ∧
        ∃ A : Set X, @IsCompact X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace A ∧
          ¬ @IsCompact X
            hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace (f '' A) :=
  ⟨Icc (0 : ℝ) 1, unitIntervalMaxDist, isPartialMetric_unitIntervalMaxDist, 1 / 2, halfCutMap,
    isMetricLikeComplete_unitIntervalMaxDist, by norm_num, by norm_num, halfCutMap_contraction,
    univ, by rw [unitIntervalMaxDist_top_eq]; exact isCompact_univ,
    halfCutMap_not_compact_image⟩
private lemma partialHausdorffDist_dist_eq {X : Type*} [MetricSpace X] (A B : NonemptyCompacts X) :
    partialHausdorffDist (dist : X → X → ℝ) (A : Set X) B = hausdorffDist (A : Set X) B := by
  have hp := isPartialMetric_dist (X := X)
  have hpt : ∀ (U : NonemptyCompacts X) (x : X),
      partialPtSetDist dist x (U : Set X) = infDist x U := fun U x ↦ le_antisymm
    ((le_infDist U.nonempty).mpr fun u hu ↦ hp.partialPtSetDist_le_of_mem x hu)
    ((hp.le_partialPtSetDist_iff U.nonempty).mpr fun u hu ↦ infDist_le_dist_of_mem hu)
  have hex : ∀ U V : NonemptyCompacts X,
      partialExcess dist (U : Set X) V ≤ hausdorffDist (U : Set X) V := fun U V ↦ by
    rw [partialExcess_apply]; refine csSup_le (U.nonempty.image _) ?_; rintro _ ⟨u, hu, rfl⟩
    exact (hpt V u).trans_le (infDist_le_hausdorffDist_of_mem hu
      (hausdorffEDist_ne_top_of_nonempty_of_bounded U.nonempty V.nonempty
        U.isCompact.isBounded V.isCompact.isBounded))
  refine le_antisymm (by rw [partialHausdorffDist_apply, max_le_iff]; exact ⟨hex A B, by
      rw [hausdorffDist_comm]; exact hex B A⟩) (hausdorffDist_le_of_infDist
    (hp.partialHausdorffDist_nonneg _ _) (fun a ha ↦ ?_) (fun b hb ↦ ?_))
  · rw [partialHausdorffDist_apply, partialExcess_apply]
    refine le_max_of_le_left ((hpt B a).symm.trans_le (le_csSup ?_ ⟨a, ha, rfl⟩))
    rw [show (fun x ↦ partialPtSetDist dist x (B : Set X)) '' (A : Set X) =
      (fun x ↦ infDist x B) '' (A : Set X) from image_congr fun x _ ↦ hpt B x]
    exact (A.isCompact.image (continuous_infDist_pt (B : Set X))).bddAbove
  · rw [partialHausdorffDist_apply, partialExcess_apply]
    refine le_max_of_le_right ((hpt A b).symm.trans_le (le_csSup ?_ ⟨b, hb, rfl⟩))
    rw [show (fun x ↦ partialPtSetDist dist x (A : Set X)) '' (B : Set X) =
      (fun x ↦ infDist x A) '' (B : Set X) from image_congr fun x _ ↦ hpt A x]
    exact (B.isCompact.image (continuous_infDist_pt (A : Set X))).bddAbove
private lemma completeSpace_nonemptyCompacts {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (NonemptyCompacts X) := by
  refine complete_of_cauchySeq_tendsto fun A hA ↦ ?_
  obtain ⟨C, hC⟩ := cauchySeq_tendsto_of_complete
    (NonemptyCompacts.isometry_toCloseds.uniformContinuous.comp_cauchySeq hA)
  have hCA := EMetric.tendsto_nhds.mp hC
  have hne : (C : Set X).Nonempty := by
    obtain ⟨n, hn⟩ := (hCA 1 (by positivity : (0 : ENNReal) < 1)).exists
    rw [Closeds.edist_eq] at hn
    exact nonempty_of_hausdorffEDist_ne_top (A n).nonempty (hn.trans ENNReal.one_lt_top).ne
  have htb : TotallyBounded (C : Set X) := totallyBounded_iff.mpr fun δ hδ ↦ by
    let ε := min (δ / 2) (1 / 2); have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    obtain ⟨n, hn⟩ := (hCA (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).exists
    rw [Closeds.edist_eq, hausdorffEDist_comm] at hn
    obtain ⟨t, htf, htc⟩ := totallyBounded_iff.mp (A n).isCompact.totallyBounded
      (δ / 2) (half_pos hδ)
    refine ⟨t, htf, fun y hy ↦ ?_⟩
    obtain ⟨x, hxA, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hy hn
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hxy
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (htc hxA)
    exact mem_iUnion₂.mpr ⟨z, hz, (dist_triangle y x z).trans_lt ((add_lt_add hxy hxz).trans_le
      (by linarith [min_le_left (δ / 2) (1 / 2)]))⟩
  refine ⟨⟨⟨C, htb.isCompact_of_isClosed C.isClosed⟩, hne⟩, EMetric.tendsto_nhds.mpr fun ε hε ↦
    (hCA ε hε).mono fun x hx ↦ ?_⟩
  rw [← NonemptyCompacts.isometry_toCloseds.edist_eq]; exact hx
private lemma attractor_of_tendsto_compacts_ifs {X : Type*} [MetricSpace X]
    {k : ℕ} [NeZero k] {f : Fin k → X → X} (hf_cont : ∀ i, Continuous (f i))
    (hfp : (∃! U : NonemptyCompacts X, Dynamics.hutchinsonOp f hf_cont U = U) ∧
      ∀ U, Dynamics.hutchinsonOp f hf_cont U = U → ∀ A₀, Tendsto (fun n ↦
        (Dynamics.hutchinsonOp f hf_cont)^[n] A₀) atTop (𝓝 U)) :
    ∃ hf_c : ∀ i, Continuous (f i), let T := Dynamics.hutchinsonOp f hf_c
      (∃! U, T U = U) ∧ ∀ U, T U = U → (∀ A₀, Tendsto (fun n ↦
        hausdorffDist (T^[n] A₀ : Set X) (U : Set X)) atTop (𝓝 0)) ∧
        IsPartialIFSAttractor dist T U :=
  ⟨hf_cont, hfp.1, fun U hU ↦
    let ht : ∀ A₀, Tendsto (fun n ↦ hausdorffDist ((Dynamics.hutchinsonOp f hf_cont)^[n] A₀ : Set X)
        (U : Set X)) atTop (𝓝 0) := fun A₀ ↦ by
      simpa only [TopologicalSpace.NonemptyCompacts.dist_eq] using
        tendsto_iff_dist_tendsto_zero.mp (hfp.2 U hU A₀)
    ⟨ht, isPartialIFSAttractor_of_tendsto hU fun B ↦
      (ht B).congr fun n ↦ (partialHausdorffDist_dist_eq _ _).symm⟩⟩
private lemma attractor_of_isFContractionWith_ifs {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} [NeZero k] {F : ℝ → ℝ} {τ : ℝ} {f : Fin k → X → X}
    (hf : ∀ i, IsFContractionWith F τ (f i)) :
    ∃ hf_cont : ∀ i, Continuous (f i), let T := Dynamics.hutchinsonOp f hf_cont
      (∃! U, T U = U) ∧ ∀ U, T U = U → (∀ A₀, Tendsto (fun n ↦
        hausdorffDist (T^[n] A₀ : Set X) (U : Set X)) atTop (𝓝 0)) ∧
        IsPartialIFSAttractor dist T U := by
  let _ : CompleteSpace (NonemptyCompacts X) := completeSpace_nonemptyCompacts
  let _ : Nonempty (NonemptyCompacts X) :=
    ⟨⟨⟨{Classical.arbitrary X}, isCompact_singleton⟩, singleton_nonempty _⟩⟩
  have hF := (hf 0).isWardowskiFunction
  have hT : IsFContractionWith F τ (Dynamics.hutchinsonOp f (fun i ↦ (hf i).continuous)) :=
    IsFContractionWith.of_metricSpace hF (hf 0).tau_pos fun A B hpos ↦ by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq, Dynamics.coe_hutchinsonOp,
        Dynamics.coe_hutchinsonOp] at hpos ⊢
      obtain ⟨i, a, b, _, _, hdb, hfb⟩ :=
        exists_pair_le_of_hausdorffDist_pos (fun i ↦ (hf i).continuous) hpos
      have hfpos : 0 < dist (f i a) (f i b) := hpos.trans_le hfb
      have h1 := (hF.le_iff_le hpos hfpos).mpr hfb
      have h2 := (hF.le_iff_le ((hf i).dist_pos_of_apply_pos hfpos)
        (((hf i).dist_pos_of_apply_pos hfpos).trans_le hdb)).mpr hdb
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]; linarith [(hf i).add_apply_le hfpos]
  exact attractor_of_tendsto_compacts_ifs (fun i ↦ (hf i).continuous)
    ⟨hT.existsUnique_fixedPt, fun _ hU A₀ ↦ hT.tendsto_iterate_of_isFixedPt hU A₀⟩
/-- Exponential Wardowski IFS theorem (`NaSeCorollary4.11.`) via
$F(\lambda) = \ln\lambda + \lambda$. -/
theorem existsUnique_fixedPt_expWardowski_ifs {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} [NeZero k] (f : Fin k → X → X) {τ : ℝ} (hτ : 0 < τ)
    (hcontr : ∀ (i : Fin k) (x y : X), f i x ≠ f i y →
      dist (f i x) (f i y) * Real.exp (dist (f i x) (f i y) - dist x y) ≤
        Real.exp (-τ) * dist x y) :
    ∃ hf_cont : ∀ i, Continuous (f i), let T := Dynamics.hutchinsonOp f hf_cont
      (∃! U, T U = U) ∧ ∀ U, T U = U → (∀ A₀, Tendsto (fun n ↦
        hausdorffDist (T^[n] A₀ : Set X) (U : Set X)) atTop (𝓝 0)) ∧
        IsPartialIFSAttractor dist T U := by
  refine attractor_of_isFContractionWith_ifs (F := wardowskiF2) (τ := τ) fun i ↦
    IsFContractionWith.of_metricSpace isWardowskiFunction_wardowskiF2 hτ fun x y hpos ↦ ?_
  have hc := hcontr i x y (dist_pos.mp hpos)
  have hd_pos : 0 < dist x y := by
    by_contra hle; push Not at hle; rw [le_antisymm hle dist_nonneg, mul_zero] at hc
    linarith [mul_pos hpos (Real.exp_pos (dist (f i x) (f i y) - 0))]
  have hlog := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) hc
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' hd_pos.ne', Real.log_exp] at hlog
  simp only [wardowskiF2_apply]; linarith
/-- Polynomial-exponential Wardowski IFS theorem (`NaSeCorollary4.12.`) via
$F(\lambda) = \ln(\lambda^2 + \lambda)$. -/
theorem existsUnique_fixedPt_polyExpWardowski_ifs {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} [NeZero k] (f : Fin k → X → X) {τ : ℝ} (hτ : 0 < τ)
    (hcontr : ∀ (i : Fin k) (x y : X), f i x ≠ f i y →
      dist (f i x) (f i y) * (dist (f i x) (f i y) + 1) ≤
        Real.exp (-τ) * dist x y * (dist x y + 1)) :
    ∃ hf_cont : ∀ i, Continuous (f i), let T := Dynamics.hutchinsonOp f hf_cont
      (∃! U, T U = U) ∧ ∀ U, T U = U → (∀ A₀, Tendsto (fun n ↦
        hausdorffDist (T^[n] A₀ : Set X) (U : Set X)) atTop (𝓝 0)) ∧
        IsPartialIFSAttractor dist T U := by
  refine attractor_of_isFContractionWith_ifs (F := wardowskiF4) (τ := τ) fun i ↦
    IsFContractionWith.of_metricSpace isWardowskiFunction_wardowskiF4 hτ fun x y hpos ↦ ?_
  have hc := hcontr i x y (dist_pos.mp hpos)
  have hd_pos : 0 < dist x y := by
    by_contra hle; push Not at hle; rw [le_antisymm hle dist_nonneg, mul_zero, zero_mul] at hc
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < dist (f i x) (f i y) ^ 2 +
    dist (f i x) (f i y)) (by linarith : dist (f i x) (f i y) ^ 2 + dist (f i x) (f i y) ≤
    Real.exp (-τ) * (dist x y ^ 2 + dist x y))
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity : 0 < dist x y ^ 2 + dist x y).ne',
    Real.log_exp] at hlog; simp only [wardowskiF4_apply]; linarith
/-- Square-root denominator Wardowski IFS theorem (`NaSeCorollary4.13.`, exponent 1). -/
theorem existsUnique_fixedPt_sqrtWardowski_ifs {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} [NeZero k] (f : Fin k → X → X) {τ : ℝ} (hτ : 0 < τ)
    (hcontr : ∀ (i : Fin k) (x y : X),
      dist (f i x) (f i y) ≤ (1 / (1 + τ * Real.sqrt (dist x y))) * dist x y) :
    ∃ hf_cont : ∀ i, Continuous (f i), let T := Dynamics.hutchinsonOp f hf_cont
      (∃! U, T U = U) ∧ ∀ U, T U = U → (∀ A₀, Tendsto (fun n ↦
        hausdorffDist (T^[n] A₀ : Set X) (U : Set X)) atTop (𝓝 0)) ∧
        IsPartialIFSAttractor dist T U := by
  let _ : CompleteSpace (NonemptyCompacts X) := completeSpace_nonemptyCompacts
  let _ : Nonempty (NonemptyCompacts X) :=
    ⟨⟨⟨{Classical.arbitrary X}, isCompact_singleton⟩, singleton_nonempty _⟩⟩
  have hf_cont : ∀ i, Continuous (f i) := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      have h1 : 1 / (1 + τ * Real.sqrt (dist x y)) ≤ 1 := div_le_one_of_le₀
        (by nlinarith [Real.sqrt_nonneg (dist x y)]) (by nlinarith [Real.sqrt_nonneg (dist x y)])
      simpa using (hcontr i x y).trans (mul_le_mul_of_nonneg_right h1 dist_nonneg)).continuous
  let φ : ℝ → ℝ := fun t ↦ τ * t * Real.sqrt t / (1 + τ * Real.sqrt t)
  have hden_pos : ∀ t ≥ 0, 0 < 1 + τ * Real.sqrt t := fun t _ ↦ by nlinarith [Real.sqrt_nonneg t]
  have hsub : ∀ t ≥ 0, t - φ t = (1 / (1 + τ * Real.sqrt t)) * t := fun t ht ↦ by
    have hd := (hden_pos t ht).ne'; dsimp only [φ]; field_simp; ring
  have hφ_wk : IsWeakContractionFun φ := by
    rw [isWeakContractionFun_iff]
    refine ⟨fun t ht ↦ div_nonneg (mul_nonneg (mul_nonneg hτ.le ht) (Real.sqrt_nonneg t))
        (hden_pos t ht).le, ContinuousOn.div (((continuous_const.mul continuous_id).mul
          Real.continuous_sqrt).continuousOn) (continuous_const.add (continuous_const.mul
          Real.continuous_sqrt)).continuousOn fun t ht ↦ (hden_pos t ht).ne',
      fun s hs t ht hst ↦ ?_, by simp [φ], fun t ht ↦ div_pos (by positivity)
        (hden_pos t ht.le), tendsto_atTop_mono' atTop (f₁ := fun t : ℝ ↦ t / 2) ?_
        (tendsto_id.atTop_div_const zero_lt_two)⟩
    · rw [div_le_div_iff₀ (hden_pos s hs) (hden_pos t ht)]
      nlinarith [mul_nonneg (mul_nonneg hτ.le (sub_nonneg.mpr hst)) (Real.sqrt_nonneg s),
        mul_nonneg (mul_nonneg hτ.le ht) (sub_nonneg.mpr (Real.sqrt_le_sqrt hst)),
        mul_nonneg (mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hst))
          (mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg t))]
    · filter_upwards [eventually_ge_atTop (1 / τ ^ 2)] with t ht
      have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ 1 / τ ^ 2).trans ht
      have hsq1 : 1 ≤ τ * Real.sqrt t := (div_le_iff₀' hτ).mp (by
        rw [show 1 / τ = Real.sqrt (1 / τ ^ 2) by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hτ.le]]
        exact Real.sqrt_le_sqrt ht)
      rw [div_le_div_iff₀ zero_lt_two (hden_pos t ht0)]; nlinarith
  have hg_mono : ∀ (s t : ℝ), 0 ≤ s → s ≤ t →
      (1 / (1 + τ * Real.sqrt s)) * s ≤ (1 / (1 + τ * Real.sqrt t)) * t := fun s t hs hst ↦ by
    have ht : 0 ≤ t := hs.trans hst; simp only [one_div_mul_eq_div]
    rw [div_le_div_iff₀ (hden_pos s hs) (hden_pos t ht)]
    have hsq : t * Real.sqrt s - s * Real.sqrt t =
        Real.sqrt s * Real.sqrt t * (Real.sqrt t - Real.sqrt s) := by
      have hrt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
      have hrs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs
      linear_combination -Real.sqrt s * hrt + Real.sqrt t * hrs
    have hdiff : t * (1 + τ * Real.sqrt s) - s * (1 + τ * Real.sqrt t) =
        (t - s) + τ * (Real.sqrt s * Real.sqrt t * (Real.sqrt t - Real.sqrt s)) := by
      linear_combination τ * hsq
    linarith [mul_nonneg hτ.le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg t))
      (sub_nonneg.mpr (Real.sqrt_le_sqrt hst)))]
  have hT_wk : IsWeaklyContractive (Dynamics.hutchinsonOp f hf_cont) :=
    isWeaklyContractive_iff.mpr ⟨φ, hφ_wk, fun A B ↦ by
      rcases eq_or_lt_of_le (dist_nonneg (x := Dynamics.hutchinsonOp f hf_cont A)
          (y := Dynamics.hutchinsonOp f hf_cont B)) with h0 | hpos
      · rw [← h0, hsub _ dist_nonneg]; positivity
      · rw [TopologicalSpace.NonemptyCompacts.dist_eq, Dynamics.coe_hutchinsonOp,
          Dynamics.coe_hutchinsonOp] at hpos ⊢
        obtain ⟨i, a, b, _, _, hdb, hfb⟩ := exists_pair_le_of_hausdorffDist_pos hf_cont hpos
        rw [hsub _ dist_nonneg, TopologicalSpace.NonemptyCompacts.dist_eq]
        exact hfb.trans ((hcontr i a b).trans (hg_mono _ _ dist_nonneg hdb))⟩
  exact attractor_of_tendsto_compacts_ifs hf_cont
    ⟨hT_wk.existsUnique_fixedPt, fun _ hU A₀ ↦ hT_wk.tendsto_iterate_of_isFixedPt hU A₀⟩
/-- Square-root denominator Wardowski IFS theorem (`NaSeCorollary4.13.`, exponent 2). -/
theorem existsUnique_fixedPt_sqrtSqWardowski_ifs {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℕ} [NeZero k] (f : Fin k → X → X) {τ : ℝ} (hτ : 0 < τ)
    (hcontr : ∀ (i : Fin k) (x y : X),
      dist (f i x) (f i y) ≤ (1 / (1 + τ * Real.sqrt (dist x y)) ^ 2) * dist x y) :
    ∃ hf_cont : ∀ i, Continuous (f i), let T := Dynamics.hutchinsonOp f hf_cont
      (∃! U, T U = U) ∧ ∀ U, T U = U → (∀ A₀, Tendsto (fun n ↦
        hausdorffDist (T^[n] A₀ : Set X) (U : Set X)) atTop (𝓝 0)) ∧
        IsPartialIFSAttractor dist T U :=
  existsUnique_fixedPt_sqrtWardowski_ifs f hτ fun i x y ↦ by
    have hnn : 0 ≤ τ * Real.sqrt (dist x y) := mul_nonneg hτ.le (Real.sqrt_nonneg _)
    exact (hcontr i x y).trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by linarith) (by nlinarith)) dist_nonneg)

end HutchinsonCorollaries

/-! ### Multivalued Contraction Completeness Erratum (`NaSeTheorem4.4`) -/

section Theorem44Erratum

/-- Erratum witness for `NaSeTheorem4.4` (`main.tex` L1077–1082): without completeness of
$(X, p)$, a multivalued contraction $T : X \to CB^p(X)$ with Lipschitz constant $k \in (0, 1)$
need not have a fixed point (witnessed on $(0, 1)$ with the usual metric and
$T(x) = \{x / 2\}$). -/
theorem theorem4_4_incomplete_counterexample :
    ∃ (X : Type) (_ : Nonempty X) (p : X → X → ℝ) (_ : IsPartialMetric p)
      (T : X → PartialClosedBoundeds p) (k : ℝ),
      0 < k ∧ k < 1 ∧ (∀ x y : X, partialHausdorffDist p (T x) (T y) ≤ k * p x y) ∧
        ∀ x : X, x ∉ (T x : Set X) := by
  let X := Ioo (0 : ℝ) 1
  have hne : Nonempty X := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let p : X → X → ℝ := dist
  have hp : IsPartialMetric p := isPartialMetric_dist
  let half : X → X := fun x ↦ ⟨x.1 / 2, half_pos x.2.1, by linarith [x.2.2]⟩
  have hclosed : ∀ x : X, IsPartialClosed p {x} := fun x ↦ by
    rw [isPartialClosed_iff]
    refine @closure_eq_iff_isClosed X (partialMetricTopology p) {x} |>.mp (Subset.antisymm ?_
      (@subset_closure X (partialMetricTopology p) {x}))
    intro a ha
    rw [hp.mem_closure_partialMetricTopology_iff (singleton_nonempty x),
      hp.partialPtSetDist_singleton] at ha
    simpa only [mem_singleton_iff] using dist_eq_zero.mp (ha.trans (dist_self a))
  let T : X → PartialClosedBoundeds p := fun x ↦
    ⟨{half x}, singleton_nonempty _, hclosed (half x), hp.isPartialBounded_singleton (half x)⟩
  refine ⟨X, hne, p, hp, T, 1 / 2, by norm_num, by norm_num, fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · change partialHausdorffDist p {half x} {half y} ≤ (1 / 2) * dist x y
    rw [hp.partialHausdorffDist_singleton]
    change |x.1 / 2 - y.1 / 2| ≤ (1 / 2) * |x.1 - y.1|
    rw [show x.1 / 2 - y.1 / 2 = (1 / 2) * (x.1 - y.1) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · have hval : x.1 = x.1 / 2 := congrArg Subtype.val (mem_singleton_iff.mp hx)
    linarith [x.2.1]

end Theorem44Erratum

end Papers.arxiv_2308_02523

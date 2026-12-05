module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.DiscreteClustering

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter-Independent Localized Discrete Clustering for MIS Centers

When the center set `M` is a maximal independent set (`Maximal G.IsIndepSet M`), every vertex lies
within graph distance `1` of `M`, so centers at distance `> T + 1` can never win under shifts in
`Fin (T + 1)`. This yields a diameter-independent discrete expected-distance bound requiring only
truncation horizon `T = O((log n) / β)` (essential for fine clusterings with `β ≥ D^{-0.1}`):

* `expected_geomClusterDist_le_of_mis`: diameter-independent discrete **Lemma `lem:edist`** for
  MIS centers with `T ≥ 4` and `|M| exp (-β (T / 2 - 2)) ≤ 1 / 2`.
* `thm_cprop_geom_of_mis`: diameter-independent discrete **Theorem `thm:cprop`** showing that at
  least a `0.77` fraction of scales `j ∈ scaleRange D` have expected discrete cluster distance
  `≤ 24610 * (log_D α) / 2^{-j}` under `T j = O((log n) / 2^{-j})`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section LocalizedMISClustering

/-- **Diameter-Independent MIS Expected Distance Bound**: when `M` is a maximal independent set,
`4 ≤ T`, and `|M| * exp (-β * (T / 2 - 2)) ≤ 1 / 2`, the expected cluster distance under
`geomShiftTruncPMF M β T` is at most
`4 * exp β * S_β + (T + 1) * |M| * exp (-β * (T / 2 - 1))` (with `T = O((log n) / β)`,
completely independent of `G.diam`). -/
theorem expected_geomClusterDist_le_of_mis {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {β : ℝ} (hβ : 0 < β) (T : ℕ) (hT : 4 ≤ T)
    (hMtail : (M.card : ℝ) * Real.exp (-β * ((T / 2 - 2 : ℕ) : ℝ)) ≤ 1 / 2) (v : V) :
    (by classical
      exact ∑ g : M → Fin (T + 1),
        (geomShiftTruncPMF M β T g).toReal * geomClusterMaxDist G M T v g) ≤
      4 * Real.exp β * clusterS G M β v +
        ((T + 1 : ℕ) : ℝ) * (M.card : ℝ) * Real.exp (-β * ((T / 2 - 1 : ℕ) : ℝ)) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hMne : M.Nonempty := nonempty_of_maximal_isIndepSet hM
  let q : ℝ := Real.exp (-β)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K : ℕ := T / 2 - 1
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have h2K : 2 * K < T := by dsimp [K]; omega
  obtain ⟨u₀_val, hu₀M, hu₀_min⟩ := M.exists_min_image (fun w ↦ G.dist v w) hMne
  let m : ℕ := G.dist v u₀_val
  let u₀ : M := ⟨u₀_val, hu₀M⟩
  have hm_le : ∀ w : M, m ≤ G.dist v w.1 := fun w ↦ hu₀_min w.1 w.2
  have hm_le1 : m ≤ 1 := by
    rcases exists_mem_mis_dist_le_one hM v with ⟨u₁, hu₁⟩
    exact (hm_le u₁).trans hu₁
  have hqK_eq : q ^ K = Real.exp (-β * ((T / 2 - 1 : ℕ) : ℝ)) := by
    dsimp [q, K]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hqK1_eq : q ^ (K - 1) = Real.exp (-β * ((T / 2 - 2 : ℕ) : ℝ)) := by
    dsimp [q, K]; rw [← Real.exp_nat_mul]; congr 1
    have : T / 2 - 1 - 1 = T / 2 - 2 := by omega
    rw [this]; ring
  have hterm_u : ∀ u : M,
      (G.dist v u.1 : ℝ) *
        ((geomShiftTruncPMF M β T).toOuterMeasure
          {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal ≤
      (G.dist v u.1 : ℝ) *
        (4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v) +
        ((T + 1 : ℕ) : ℝ) * q ^ K := by
    intro u
    by_cases hu_near : G.dist v u.1 ≤ K
    · -- Near center `dist(v, u) ≤ K`: split `x < K` vs `x ≥ K` and keep near constraints.
      have hwin_near :
          ((geomShiftTruncPMF M β T).toOuterMeasure
            {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal ≤
          4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v + q ^ K := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, geomShiftTruncPMF_eq_pi]
        rw [pi_split_coord_sum (fun _ : M ↦ geomTruncPMF β T) u]
        let termX (x : Fin (T + 1)) : ℝ :=
          (geomTruncPMF β T x).toReal *
            ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
              {r | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal
        have hswap :
            (∑ r : {w : M // w ≠ u} → Fin (T + 1),
              (Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T) r).toReal *
              ∑ x : Fin (T + 1), (geomTruncPMF β T x).toReal *
                (if (fun w ↦ if h : w = u then x else r ⟨w, h⟩) ∈
                    {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} then (1 : ℝ) else 0)) =
            ∑ x : Fin (T + 1), termX x := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [termX]
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hiff : (fun w ↦ if h : w = u then x else r ⟨w, h⟩) ∈
              {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} ↔
              r ∈ {r | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)} := by
            simp only [Set.mem_ofPred_eq, isClusterWinner_iff]
            constructor
            · intro h w; simpa [w.2] using h w.1
            · intro h w
              by_cases hwu : w = u
              · subst hwu; simp
              · simpa [hwu] using h ⟨w, hwu⟩
          by_cases hc : r ∈ {r | ∀ w : {w : M // w ≠ u},
              (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
          · rw [ite_eq_right fun h ↦ hc (hiff.mp h), ite_eq_right fun h ↦ hc h]; ring
        rw [hswap, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : Fin (T + 1) ↦ x.1 < K) termX]
        have htail :
            (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < K), termX x) ≤
            q ^ K := by
          have h1 : ∀ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < K),
              termX x ≤ (geomTruncPMF β T x).toReal := fun x _ ↦ by
            dsimp only [termX]
            have hle1 : ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦
                geomTruncPMF β T)).toOuterMeasure
                {r | ∀ w : {w : M // w ≠ u},
                  (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal ≤ 1 :=
              (ENNReal.toReal_mono ENNReal.one_ne_top
                (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
            nlinarith [ENNReal.toReal_nonneg (a := geomTruncPMF β T x)]
          have hge := geomTruncPMF_ge_toReal hβ T K (by omega)
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hge
          have heq :
              (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < K),
                (geomTruncPMF β T x).toReal) =
              ∑ x : Fin (T + 1), if x ∈ {k : Fin (T + 1) | K ≤ k.1} then
                (geomTruncPMF β T x).toReal else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hiff : ¬ x.1 < K ↔ x ∈ {k : Fin (T + 1) | K ≤ k.1} := by
              simp only [Set.mem_ofPred_eq]; omega
            by_cases hc : ¬ x.1 < K
            · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
            · rw [ite_eq_right fun h ↦ hc h, ite_eq_right fun h ↦ hc (hiff.mpr h)]
          exact (Finset.sum_le_sum h1).trans
            (le_of_eq (heq.trans ((Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl).trans hge)))
        let μ_near : ℝ := ∑ w : {w : M // w ≠ u},
          if G.dist v w.1.1 ≤ K then q ^ (G.dist v w.1.1 - m) else 0
        have hμ_nn : 0 ≤ μ_near := Finset.sum_nonneg fun w _ ↦ by
          split_ifs
          · exact pow_nonneg (le_of_lt hq0) _
          · exact le_rfl
        let d_off : ℕ := G.dist v u.1 - m
        have hbox : ∀ x : Fin (T + 1), x.1 < K →
            ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
              {r | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal ≤
            if d_off ≤ x.1 then Real.exp (-(q * μ_near * q ^ (x.1 - d_off))) else 0 := by
          intro x hx
          by_cases hge : d_off ≤ x.1
          · rw [ite_eq_left hge]
            let bnd (w : {w : M // w ≠ u}) : ℕ := x.1 + G.dist v w.1.1 - G.dist v u.1
            let S_near : Set ({w : M // w ≠ u} → Fin (T + 1)) :=
              {r | ∀ w : {w : M // w ≠ u}, G.dist v w.1.1 ≤ K → (r w).1 ≤ bnd w}
            have hsub : {r : {w : M // w ≠ u} → Fin (T + 1) | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)} ⊆ S_near := by
              intro r hr w _
              have hm1 := hm_le w.1
              have hge1 : G.dist v u.1 ≤ x.1 + G.dist v w.1.1 := by dsimp [d_off] at hge; omega
              have h1 : (r w).1 + G.dist v u.1 ≤ x.1 + G.dist v w.1.1 := by
                exact_mod_cast (by linarith [hr w] : ((r w).1 : ℝ) + (G.dist v u.1 : ℝ) ≤
                  (x.1 : ℝ) + (G.dist v w.1.1 : ℝ))
              dsimp [bnd]; omega
            have hmono :
                ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦
                  geomTruncPMF β T)).toOuterMeasure _).toReal ≤
                ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦
                  geomTruncPMF β T)).toOuterMeasure S_near).toReal :=
              ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                (MeasureTheory.OuterMeasure.mono _ hsub)
            have hbox_eq :
                ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦
                  geomTruncPMF β T)).toOuterMeasure S_near).toReal =
                ∏ w : {w : M // w ≠ u},
                  if G.dist v w.1.1 ≤ K then
                    ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ bnd w}).toReal
                  else 1 := by
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              have h1 : ∀ w : {w : M // w ≠ u},
                  (if G.dist v w.1.1 ≤ K then
                    ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ bnd w}).toReal
                  else 1) =
                  ∑ k : Fin (T + 1),
                    if G.dist v w.1.1 ≤ K → k.1 ≤ bnd w then (geomTruncPMF β T k).toReal else 0 :=
                fun w ↦ by
                  by_cases hwK : G.dist v w.1.1 ≤ K
                  · rw [ite_eq_left hwK, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    simp only [Set.mem_ofPred_eq, hwK, true_implies]; split_ifs <;> rfl
                  · rw [ite_eq_right hwK]
                    have hsum1 : (∑ k : Fin (T + 1), (geomTruncPMF β T k).toReal) = 1 := by
                      have hts := (geomTruncPMF β T).tsum_coe
                      rw [tsum_fintype] at hts
                      have htr := congrArg ENNReal.toReal hts
                      rw [ENNReal.toReal_sum fun k _ ↦ (geomTruncPMF β T).apply_ne_top k,
                        ENNReal.toReal_one] at htr
                      exact htr
                    rw [← hsum1]
                    refine Finset.sum_congr rfl fun k _ ↦ by simp [hwK]
              simp_rw [h1]
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases hc : r ∈ S_near
              · rw [ite_eq_left hc, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
                refine Finset.prod_congr rfl fun w _ ↦ ?_
                rw [ite_eq_left (hc w)]
              · rw [ite_eq_right hc]
                symm
                rw [Finset.prod_eq_zero_iff]
                simp only [S_near, Set.mem_ofPred_eq, not_forall] at hc
                rcases hc with ⟨w, hwK, hnot⟩
                exact ⟨w, Finset.mem_univ w, ite_eq_right fun h ↦ hnot (h hwK)⟩
            have hfac : ∀ w : {w : M // w ≠ u},
                (if G.dist v w.1.1 ≤ K then
                  ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ bnd w}).toReal
                else 1) =
                1 - (if G.dist v w.1.1 ≤ K then
                  q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - d_off) else 0) := fun w ↦ by
              by_cases hwK : G.dist v w.1.1 ≤ K
              · rw [ite_eq_left hwK, ite_eq_left hwK,
                  geomTruncPMF_le_toReal hβ T (bnd w) (by dsimp [bnd]; omega)]
                congr 1
                have hm1 := hm_le w.1; have hm2 := hm_le u
                have hexp : bnd w + 1 = 1 + (G.dist v w.1.1 - m) + (x.1 - d_off) := by
                  dsimp [bnd, d_off]; omega
                rw [hexp, pow_add, pow_add, pow_one]
              · rw [ite_eq_right hwK, ite_eq_right hwK, sub_zero]
            have hprod := prod_one_sub_le_exp_neg_sum (Finset.univ : Finset {w : M // w ≠ u})
              (fun w ↦ if G.dist v w.1.1 ≤ K then
                q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - d_off) else 0)
              (fun w _ ↦ by
                split_ifs
                · have h1 : q * q ^ (G.dist v w.1.1 - m) ≤ 1 * 1 :=
                    mul_le_mul (le_of_lt hq1) (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1))
                      (pow_nonneg (le_of_lt hq0) _) zero_le_one
                  have h2 : q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - d_off) ≤ 1 * 1 :=
                    mul_le_mul (by linarith) (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1))
                      (pow_nonneg (le_of_lt hq0) _) zero_le_one
                  linarith
                · norm_num)
            have hsum_eq :
                (∑ w : {w : M // w ≠ u}, if G.dist v w.1.1 ≤ K then
                  q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - d_off) else 0) =
                q * μ_near * q ^ (x.1 - d_off) := by
              dsimp [μ_near]
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
            rw [hsum_eq] at hprod
            calc _ ≤ _ := hmono
              _ = _ := hbox_eq
              _ = _ := by simp_rw [hfac]
              _ ≤ _ := hprod
          · rw [ite_eq_right hge]
            have hu_ne : u ≠ u₀ := by intro h; subst h; simp [d_off, m, u₀] at hge
            have hemp : {r : {w : M // w ≠ u} → Fin (T + 1) | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)} = ∅ := by
              ext r
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
              refine ⟨⟨u₀, fun h ↦ hu_ne h.symm⟩, ?_⟩
              have hlt : x.1 + m < G.dist v u.1 := by dsimp [d_off] at hge; omega
              have hltR : (x.1 : ℝ) + (m : ℝ) < (G.dist v u.1 : ℝ) := by exact_mod_cast hlt
              have hr0 : (0 : ℝ) ≤ ((r ⟨u₀, fun h ↦ hu_ne h.symm⟩).1 : ℝ) := by positivity
              change ¬ ((G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (m : ℝ) -
                ((r ⟨u₀, fun h ↦ hu_ne h.symm⟩).1 : ℝ))
              linarith
            rw [hemp]; simp
        let f_term (t : ℕ) : ℝ :=
          q ^ d_off * ((1 - q) * q ^ t * Real.exp (-(q * μ_near * q ^ t)))
        have hf_nn : ∀ t : ℕ, 0 ≤ f_term t := fun t ↦
          mul_nonneg (pow_nonneg (le_of_lt hq0) _)
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))
              (le_of_lt (Real.exp_pos _)))
        have hsum1 :
            (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < K), termX x) ≤
            q ^ d_off * ∑ t ∈ Finset.range K,
              (1 - q) * q ^ t * Real.exp (-(q * μ_near * q ^ t)) := by
          have hstep1 :
              (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < K), termX x) ≤
              ∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < K),
                if d_off ≤ x.1 then f_term (x.1 - d_off) else 0 := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            dsimp only [termX]
            have hxlt : x.1 < K := (Finset.mem_filter.mp hx).2
            have hpmf_x : (geomTruncPMF β T x).toReal = (1 - q) * q ^ x.1 := by
              rw [geomTruncPMF_apply_lt hβ T (by omega),
                ENNReal.toReal_ofReal (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))]
            have hbx := hbox x hxlt
            by_cases hge : d_off ≤ x.1
            · rw [ite_eq_left hge] at hbx ⊢
              rw [hpmf_x]
              have hpow : q ^ x.1 = q ^ d_off * q ^ (x.1 - d_off) := by
                rw [← pow_add, show d_off + (x.1 - d_off) = x.1 by omega]
              calc (1 - q) * q ^ x.1 * _
                  ≤ (1 - q) * q ^ x.1 * Real.exp (-(q * μ_near * q ^ (x.1 - d_off))) :=
                    mul_le_mul_of_nonneg_left hbx (by positivity)
                _ = f_term (x.1 - d_off) := by dsimp [f_term]; rw [hpow]; ring
            · rw [ite_eq_right hge] at hbx ⊢
              nlinarith [ENNReal.toReal_nonneg (a := geomTruncPMF β T x)]
          refine hstep1.trans ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          let S' := ((Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < K)).filter
            (fun x ↦ d_off ≤ x.1)
          have hinj : Set.InjOn (fun x : Fin (T + 1) ↦ x.1 - d_off) (S' : Set (Fin (T + 1))) := by
            intro x₁ hx₁ x₂ hx₂ hEq
            dsimp only at hEq
            have h1 : d_off ≤ x₁.1 := (Finset.mem_filter.mp hx₁).2
            have h2 : d_off ≤ x₂.1 := (Finset.mem_filter.mp hx₂).2
            exact Fin.ext (by omega)
          have hsub_rng : S'.image (fun x : Fin (T + 1) ↦ x.1 - d_off) ⊆ Finset.range K := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
            have hlt : x.1 < K := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            exact Finset.mem_range.mpr (by omega)
          calc ∑ x ∈ S', f_term (x.1 - d_off)
              = ∑ t ∈ S'.image (fun x : Fin (T + 1) ↦ x.1 - d_off), f_term t :=
                (Finset.sum_image fun x₁ hx₁ x₂ hx₂ h ↦ hinj hx₁ hx₂ h).symm
            _ ≤ ∑ t ∈ Finset.range K, f_term t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun t _ _ ↦ hf_nn t
        have hgeom_le := sum_geom_exp_neg_le hq0 hq1 (mul_nonneg (le_of_lt hq0) hμ_nn) K
        let B' : ℝ := Real.exp (β * (m : ℝ)) * clusterB G M β v
        let B'_near : ℝ := q ^ d_off + μ_near
        have hB'_ge1 : 1 ≤ B' := by
          dsimp [B']
          rw [clusterB_eq_sum hconn, Finset.mul_sum]
          have hu0_term : Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v u₀_val : ℝ) * β) = 1 := by
            rw [← Real.exp_add]; dsimp [m]
            rw [show β * (G.dist v u₀_val : ℝ) + -(G.dist v u₀_val : ℝ) * β = 0 by ring,
              Real.exp_zero]
          rw [← hu0_term]
          exact Finset.single_le_sum
            (f := fun i ↦ Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v i : ℝ) * β))
            (fun _ _ ↦ by positivity) hu₀M
        have hB'_sub : B' - B'_near ≤ (M.card : ℝ) * q ^ (K - 1) := by
          have hB'_eq : B' = q ^ d_off + ∑ w : {w : M // w ≠ u}, q ^ (G.dist v w.1.1 - m) := by
            dsimp [B', d_off, q]
            rw [clusterB_eq_sum hconn, Finset.mul_sum]
            have hsumM : ∑ w ∈ M, Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v w : ℝ) * β) =
                ∑ w : M, (Real.exp (-β)) ^ (G.dist v w.1 - m) := by
              rw [← Finset.sum_attach M]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1
              rw [Nat.cast_sub (hm_le w)]; ring
            rw [hsumM, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
            congr 1
            refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          have hdiff : B' - B'_near = ∑ w : {w : M // w ≠ u},
              if G.dist v w.1.1 ≤ K then 0 else q ^ (G.dist v w.1.1 - m) := by
            rw [hB'_eq]; dsimp [B'_near, μ_near]
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
          rw [hdiff]
          calc ∑ w : {w : M // w ≠ u},
                  (if G.dist v w.1.1 ≤ K then 0 else q ^ (G.dist v w.1.1 - m))
              ≤ ∑ _w : {w : M // w ≠ u}, q ^ (K - 1) := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                split_ifs with hwK
                · exact pow_nonneg (le_of_lt hq0) _
                · exact pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) (by omega)
            _ = ((Finset.univ : Finset {w : M // w ≠ u}).card : ℝ) * q ^ (K - 1) := by
                simp [nsmul_eq_mul]
            _ ≤ (M.card : ℝ) * q ^ (K - 1) := by
                have hcard : (Finset.univ : Finset {w : M // w ≠ u}).card ≤ M.card := by
                  have h1 : Fintype.card {w : M // w ≠ u} ≤ Fintype.card M :=
                    Fintype.card_subtype_le _
                  simpa only [Finset.card_univ, Fintype.card_coe] using h1
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                  (pow_nonneg (le_of_lt hq0) _)
        have hB'_near_ge : B' / 2 ≤ B'_near := by rw [hqK1_eq] at hB'_sub; linarith
        have hB'_pos : 0 < B' := by linarith
        have hB'_near_pos : 0 < B'_near := by linarith
        have hqdoff_le1 : q ^ d_off ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
        have hq_inv : q⁻¹ = Real.exp β := by dsimp [q]; rw [Real.exp_neg, inv_inv]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp β := Real.one_le_exp (le_of_lt hβ)
        have hcmp :
            (if q * μ_near ≤ 1 then (1 : ℝ) else 1 / (q * μ_near)) ≤ 4 * Real.exp β / B' := by
          have h2 : (if q * μ_near ≤ 1 then (1 : ℝ) else 1 / (q * μ_near)) ≤
              2 * Real.exp β / B'_near := by
            by_cases hqμ : q * μ_near ≤ 1
            · rw [ite_eq_left hqμ, le_div_iff₀ hB'_near_pos]
              have hμ_le : μ_near ≤ Real.exp β := by
                have := (le_div_iff₀ hq0).mpr (by linarith : μ_near * q ≤ 1)
                rwa [one_div, hq_inv] at this
              dsimp [B'_near]; linarith
            · rw [ite_eq_right hqμ]
              have hqμ_gt : 1 < q * μ_near := not_le.mp hqμ
              have hμ_gt : 1 < μ_near := by nlinarith
              have hμ_pos : 0 < μ_near := by linarith
              have hlhs : 1 / (q * μ_near) = Real.exp β / μ_near := by
                rw [one_div, mul_inv, hq_inv, div_eq_mul_inv]
              rw [hlhs, div_le_div_iff₀ hμ_pos hB'_near_pos]
              dsimp [B'_near]; nlinarith [Real.exp_pos β]
          have h4 : 2 * Real.exp β / B'_near ≤ 4 * Real.exp β / B' := by
            rw [div_le_div_iff₀ hB'_near_pos hB'_pos]
            nlinarith [Real.exp_pos β]
          exact h2.trans h4
        have hratio :
            q ^ d_off * (4 * Real.exp β / B') =
              4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := by
          dsimp [B', d_off, q]
          have hqpow : (Real.exp (-β)) ^ (G.dist v u.1 - m) =
              Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v u.1 : ℝ) * β) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
            rw [Nat.cast_sub (hm_le u)]; ring
          rw [hqpow]
          have hexp_ne : Real.exp (β * (m : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
          have hB_ne : clusterB G M β v ≠ 0 := ne_of_gt (clusterB_pos hconn hMne β v)
          field_simp [hexp_ne, hB_ne]
        have hmain : (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter
            (fun x ↦ x.1 < K), termX x) ≤
            4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := by
          calc _ ≤ q ^ d_off * ∑ t ∈ Finset.range K,
                  (1 - q) * q ^ t * Real.exp (-(q * μ_near * q ^ t)) := hsum1
            _ ≤ q ^ d_off * (if q * μ_near ≤ 1 then 1 else 1 / (q * μ_near)) :=
                mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg (le_of_lt hq0) _)
            _ ≤ q ^ d_off * (4 * Real.exp β / B') :=
                mul_le_mul_of_nonneg_left hcmp (pow_nonneg (le_of_lt hq0) _)
            _ = _ := hratio
        linarith
      have hdist_le : (G.dist v u.1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : G.dist v u.1 ≤ T + 1)
      have hqK_nn : 0 ≤ q ^ K := pow_nonneg (le_of_lt hq0) _
      nlinarith
    · -- Far center `K < dist(v, u)`: either impossible (`> T + 1`) or forces `g u ≥ K`.
      have hmain_nn : 0 ≤ (G.dist v u.1 : ℝ) *
          (4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v) :=
        mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (by positivity) (le_of_lt (clusterB_pos hconn hMne β v)))
      by_cases hgtT : T + 1 < G.dist v u.1
      · have hemp : {g : M → Fin (T + 1) | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} = ∅ := by
          ext g
          simp only [Set.mem_ofPred_eq, isClusterWinner_iff, Set.mem_empty_iff_false, iff_false]
          intro hwin
          have h1 := hwin u₀
          have hgu : ((g u).1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : (g u).1 ≤ T)
          have hgu0 : (0 : ℝ) ≤ ((g u₀).1 : ℝ) := Nat.cast_nonneg _
          have hmR : (G.dist v u₀.1 : ℝ) ≤ 1 := by exact_mod_cast hm_le1
          have hduR : ((T + 2 : ℕ) : ℝ) ≤ (G.dist v u.1 : ℝ) := by
            exact_mod_cast (by omega : T + 2 ≤ G.dist v u.1)
          push_cast at hduR; linarith
        rw [hemp]
        simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero, mul_zero]
        exact add_nonneg hmain_nn (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hq0) _))
      · have hsub : {g : M → Fin (T + 1) | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} ⊆
            {g : M → Fin (T + 1) | K ≤ (g u).1} := by
          intro g hg
          have h1 := (isClusterWinner_iff G M v (fun w ↦ (g w : ℝ)) u).mp hg u₀
          have hgu0 : (0 : ℝ) ≤ ((g u₀).1 : ℝ) := Nat.cast_nonneg _
          have hmR : (G.dist v u₀.1 : ℝ) ≤ 1 := by exact_mod_cast hm_le1
          have hK_le : (K : ℝ) ≤ ((g u).1 : ℝ) := by
            have hduR : ((K + 1 : ℕ) : ℝ) ≤ (G.dist v u.1 : ℝ) := by
              exact_mod_cast (by omega : K + 1 ≤ G.dist v u.1)
            push_cast at hduR; linarith
          exact_mod_cast hK_le
        have hprob_le :
            ((geomShiftTruncPMF M β T).toOuterMeasure
              {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal ≤ q ^ K := by
          have hmono := ENNReal.toReal_mono
            (Cslib.Probability.PMF.toOuterMeasure_ne_top (geomShiftTruncPMF M β T) _)
            (MeasureTheory.OuterMeasure.mono (geomShiftTruncPMF M β T).toOuterMeasure hsub)
          have hm : (geomShiftTruncPMF M β T).map (fun g ↦ g u) = geomTruncPMF β T := by
            rw [geomShiftTruncPMF_eq_pi]
            exact Cslib.Probability.PMF.pi_map_eval _ u
          have hEq : (geomShiftTruncPMF M β T).toOuterMeasure {g : M → Fin (T + 1) | K ≤ (g u).1} =
              (geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | K ≤ k.1} := by
            rw [← hm, PMF.toOuterMeasure_map_apply]; rfl
          rw [hEq, geomTruncPMF_ge_toReal hβ T K (by omega)] at hmono
          exact hmono
        have hdist_le : (G.dist v u.1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : G.dist v u.1 ≤ T + 1)
        have hprob_nn :
            0 ≤ ((geomShiftTruncPMF M β T).toOuterMeasure
              {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal :=
          ENNReal.toReal_nonneg
        nlinarith [pow_nonneg (le_of_lt hq0) K]
  have hpt : ∀ g : M → Fin (T + 1), geomClusterMaxDist G M T v g ≤
      ∑ u : M, if IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u then (G.dist v u.1 : ℝ) else 0 :=
    fun g ↦ geomClusterMaxDist_le_sum_ite G M T v g
  calc ∑ g : M → Fin (T + 1), (geomShiftTruncPMF M β T g).toReal * geomClusterMaxDist G M T v g
      ≤ ∑ g : M → Fin (T + 1), (geomShiftTruncPMF M β T g).toReal *
          ∑ u : M, if IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u then (G.dist v u.1 : ℝ) else 0 :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hpt g) ENNReal.toReal_nonneg
    _ = ∑ u : M, (G.dist v u.1 : ℝ) *
          ((geomShiftTruncPMF M β T).toOuterMeasure
            {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hw : IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u
        · have hm : g ∈ {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} := hw
          rw [ite_eq_left hw, ite_eq_left hm]; ring
        · have hnm : g ∉ {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} := hw
          rw [ite_eq_right fun h ↦ hw h, ite_eq_right fun h ↦ hnm h]; ring
    _ ≤ ∑ u : M, ((G.dist v u.1 : ℝ) *
          (4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v) +
          ((T + 1 : ℕ) : ℝ) * q ^ K) := Finset.sum_le_sum fun u _ ↦ hterm_u u
    _ = (∑ u : M, (G.dist v u.1 : ℝ) *
          (4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v)) +
        (∑ _u : M, ((T + 1 : ℕ) : ℝ) * q ^ K) := Finset.sum_add_distrib
    _ = 4 * Real.exp β * clusterS G M β v +
        ((T + 1 : ℕ) : ℝ) * (M.card : ℝ) * Real.exp (-β * ((T / 2 - 1 : ℕ) : ℝ)) := by
        have h1 : (∑ u : M, (G.dist v u.1 : ℝ) *
            (4 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v)) =
            4 * Real.exp β * clusterS G M β v := by
          rw [clusterS_eq_div, clusterT_eq_sum hconn, ← Finset.sum_attach M, mul_div_assoc',
            Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [h1, ← hqK_eq]; simp [nsmul_eq_mul]; ring

/-- **Diameter-Independent Discrete Theorem `thm:cprop`**: for any truncation schedule `T : ℕ → ℕ`
with `4 ≤ T j`, `|M| exp (-2^{-j} (T j / 2 - 2)) ≤ 1 / 2`, and
`(T j + 1) |M| exp (-2^{-j} (T j / 2 - 1)) ≤ 1` (requiring only `T j = O((log n) / 2^{-j})`,
independent of `G.diam`), at least a `0.77` fraction of scales `j ∈ scaleRange G.diam` satisfy
`𝔼[geomClusterMaxDist G M (T j) v] ≤ 24610 * (log_D α) / 2^{-j}`. -/
theorem thm_cprop_geom_of_mis {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hD : 1024 ≤ G.diam) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    (T : ℕ → ℕ)
    (hT4 : ∀ j ∈ scaleRange G.diam, 4 ≤ T j)
    (hMtail : ∀ j ∈ scaleRange G.diam,
      (M.card : ℝ) * Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((T j / 2 - 2 : ℕ) : ℝ)) ≤ 1 / 2)
    (htail : ∀ j ∈ scaleRange G.diam,
      ((T j + 1 : ℕ) : ℝ) * (M.card : ℝ) *
        Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((T j / 2 - 1 : ℕ) : ℝ)) ≤ 1)
    (v : V) :
    (0.77 : ℝ) ≤
      ((by classical
        exact (scaleRange G.diam).filter fun j : ℕ ↦
          (∑ g : M → Fin (T j + 1),
            (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (T j) g).toReal *
              geomClusterMaxDist G M (T j) v g) ≤
            24610 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) /
              ((2 : ℝ) ^ (-(j : ℝ))) : Finset ℕ).card : ℝ) /
        ((scaleRange G.diam).card : ℝ) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hMne : M.Nonempty := nonempty_of_maximal_isIndepSet hM
  have h4α := two_lt_four_mul_logb_indepNum hconn (by omega)
  have hbase := good_scale_clusterS_fraction hconn hD hMne v G.indepNum
    (misBallCount_zero_pos_of_maximal_isIndepSet hM v) hM.1.card_le_indepNum h4α
  have hsub :
      (scaleRange G.diam).filter (fun j : ℕ ↦ clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
        3076 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))) ⊆
      (scaleRange G.diam).filter fun j : ℕ ↦
        (∑ g : M → Fin (T j + 1),
          (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (T j) g).toReal *
            geomClusterMaxDist G M (T j) v g) ≤
          24610 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hS⟩
    refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
    let β : ℝ := (2 : ℝ) ^ (-(j : ℝ))
    have hβ : 0 < β := by positivity
    have hj_pos : 1 ≤ j := by
      have hjlo : (0.01 : ℝ) * Real.logb 2 (G.diam : ℝ) ≤ (j : ℝ) := (mem_scaleRange_iff.mp hjS).2.1
      have hlog10 : (10 : ℝ) ≤ Real.logb 2 (G.diam : ℝ) := by
        have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (G.diam : ℝ) := by norm_num; exact_mod_cast hD
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
        push_cast at h2; linarith
      have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
      have : 0 < j := by exact_mod_cast hj0
      omega
    have hβ_le_half : β ≤ 1 / 2 := by
      dsimp [β]; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ (by norm_num)
        (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hj_pos))
    have hexp_le2 : Real.exp β ≤ 2 := by
      have h1 : Real.exp β ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hβ_le_half
      have h2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hE := expected_geomClusterDist_le_of_mis hconn hM hβ (T j) (hT4 j hjS) (hMtail j hjS) v
    have hT_err := htail j hjS
    have hS_nn := clusterS_nonneg hconn hMne β v
    have h1_le : (1 : ℝ) ≤ 2 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by
      rw [le_div_iff₀ hβ]; linarith
    have h8S : 4 * Real.exp β * clusterS G M β v ≤ 8 * clusterS G M β v := by nlinarith
    have h8S' : 8 * clusterS G M β v ≤
        24608 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by
      have : 8 * (3076 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β) =
          24608 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by ring
      linarith
    have hsum_le :
        24608 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β +
          2 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β =
        24610 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by ring
    dsimp [β] at hE hT_err h8S h8S' h1_le hsum_le
    linarith
  have hcard :
      (((scaleRange G.diam).filter (fun j : ℕ ↦ clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
        3076 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))))).card : ℝ) ≤
      (((scaleRange G.diam).filter fun j : ℕ ↦
        (∑ g : M → Fin (T j + 1),
          (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (T j) g).toReal *
            geomClusterMaxDist G M (T j) v g) ≤
          24610 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hbase.trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _))

end LocalizedMISClustering

end Papers.arxiv_2303_16832

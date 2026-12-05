module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.CographCoupling
public import Papers.arxiv_2306_04278.Convergence
public import Papers.arxiv_2306_04278.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Compact
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Convergence
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Measurable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Theorem 1.11: Almost-Sure Convergence of Random Recursive Cographs

This module formalizes Theorem 1.11 (`thm:convergence_graphs`) of Valentin Féray and Kelvin
Rivera-Lopez, *The permuton limit of random recursive separable permutations* (`arXiv:2306.04278`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».goodEvent_tendsto_cutDist_recLambda_inversionGraph`,
  `Papers.«arxiv-2306.04278».ae_tendsto_cutDist_recLambda_recGraphon`:
  almost-sure cut-distance convergence of `(recLambda ω.1 ω.2 (n + 1)).inversionGraph` to
  `recGraphon ω.1 ω.2`.
* `Papers.«arxiv-2306.04278».measurable_recGraphonClass`,
  `Papers.«arxiv-2306.04278».measurable_recCographPath`,
  `Papers.«arxiv-2306.04278».measurable_recCograph`,
  `Papers.«arxiv-2306.04278».recMarkovGraphonLimit`,
  `Papers.«arxiv-2306.04278».measurable_recMarkovGraphonLimit`,
  `Papers.«arxiv-2306.04278».ae_tendsto_recCographGraphon`,
  `Papers.«arxiv-2306.04278».map_recMarkovGraphonLimit`:
  Theorem 1.11 for the Markov cograph chain `G^{(n),p}` converging almost surely in
  `GraphonSpaceI` to `recMarkovGraphonLimit`, distributed as `(recProbMeasure p).map W^{rec}_p`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Almost-Sure Pairwise Non-Coincidence and Unit-Interval Coercion Helpers -/

theorem ae_pi_pair_of_ae_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (k : ℕ) {p : α → α → Prop} (hp : ∀ᵐ q ∂(μ.prod μ), p q.1 q.2) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i j : Fin k, i ≠ j → p (x i) (x j) := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
  · have hmp : MeasurePreserving (fun x : Fin k → α ↦ (x i, x j))
        (Measure.pi fun _ : Fin k ↦ μ) (μ.prod μ) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), by
        rw [← Measure.infinitePi_eq_pi]; exact Measure.infinitePi_map_eval_prod hij⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hp] with x hx _ using hx

theorem measurePreserving_pi_coe (n : ℕ) :
    MeasurePreserving (fun x : Fin n → I ↦ fun i ↦ (x i : ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure I))
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) :=
  ⟨measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i), by
    have h1 : (volume : Measure I).map (Subtype.val : I → ℝ) = unitUniformMeasure :=
      unitInterval.measurePreserving_coe.map_eq.trans unitUniformMeasure_def.symm
    simpa only [h1] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ (volume : Measure I))
      (fun _ ↦ measurable_subtype_coe.aemeasurable)⟩

private lemma ae_pi_unitInterval_good (k : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x : Fin k → I ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure I)),
      (∀ a : Fin k, (x a : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧ Function.Injective x ∧
        ∀ (a : Fin k) (j : ℕ), 1 ≤ j → (x a : ℝ) ≠ u j := by
  let μI : Measure I := volume
  let μIk := Measure.pi fun _ : Fin k ↦ μI
  have hmp_coe : MeasurePreserving (Subtype.val : I → ℝ) μI unitUniformMeasure :=
    ⟨measurable_subtype_coe,
      unitInterval.measurePreserving_coe.map_eq.trans unitUniformMeasure_def.symm⟩
  have hIoo : ∀ᵐ x ∂μIk, ∀ a : Fin k, (x a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun a ↦ (measurePreserving_eval (fun _ : Fin k ↦ μI) a).quasiMeasurePreserving.ae
      (hmp_coe.quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure)
  have hne_prod : ∀ᵐ p : I × I ∂(μI.prod μI), p.1 ≠ p.2 := by
    have hm : MeasurableSet {p : I × I | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    rw [ae_iff, show {p : I × I | ¬ p.1 ≠ p.2} = {p : I × I | p.1 = p.2} from by ext p; simp,
      Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hm).aemeasurable).mpr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show Prod.mk t ⁻¹' {p : I × I | p.1 = p.2} = {t} from by ext s; simp [eq_comm],
      measure_singleton]; rfl
  have hInj : ∀ᵐ x ∂μIk, Function.Injective x :=
    (ae_pi_pair_of_ae_prod k hne_prod).mono fun x hx a b h ↦ by_contra fun hne ↦ hx a b hne h
  have hU : ∀ᵐ x ∂μIk, ∀ (a : Fin k) (j : ℕ), 1 ≤ j → (x a : ℝ) ≠ u j :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ by
      have hnt : ∀ᵐ t : I ∂μI, (t : ℝ) ≠ u j :=
        if hj : u j ∈ Set.Icc (0 : ℝ) 1 then by simpa [Subtype.ext_iff] using μI.ae_ne ⟨u j, hj⟩
        else Eventually.of_forall fun t h ↦ hj (h ▸ t.2)
      exact ((measurePreserving_eval (fun _ : Fin k ↦ μI) a).quasiMeasurePreserving.ae hnt).mono
        fun _ h _ ↦ h
  filter_upwards [hIoo, hInj, hU] with x h1 h2 h3 using ⟨h1, h2, h3⟩

/-! ### 2. Theorem 1.11 (`thm:convergence_graphs`): Almost-Sure Convergence to `W^{rec}_p` -/

private lemma orderEmbOfFin_image_uVal_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (n : ℕ)
    (hcard : ((Finset.range (n + 1)).image (uVal u)).card = n + 1) (i : Fin (n + 1)) :
    ((Finset.range (n + 1)).image (uVal u)).orderEmbOfFin hcard i =
      uOrderStat u n i.castSucc := by
  let S := (Finset.range (n + 1)).image (uVal u)
  let e := Tuple.sort (uWithEnds u n)
  have hmem_S : ∀ j : Fin (n + 1), uOrderStat u n j.castSucc ∈ S := fun j ↦ by
    have hlt_val : uOrderStat u n j.castSucc < 1 :=
      (strictMono_uOrderStat_of_goodEvent hu n (Fin.castSucc_lt_last j)).trans_eq
        (uOrderStat_last_of_goodEvent hu n)
    have hne_last : e j.castSucc ≠ Fin.last (n + 1) := fun h ↦
      hlt_val.ne (by rw [uOrderStat_def, h, uWithEnds_last])
    have hlt : (e j.castSucc).val < n + 1 := by
      have := (e j.castSucc).isLt
      have : (e j.castSucc).val ≠ n + 1 := fun h ↦
        hne_last (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    rw [uOrderStat_def]
    rcases Nat.eq_zero_or_pos (e j.castSucc).val with hj0 | hj_pos
    · rw [show e j.castSucc = 0 from Fin.ext hj0, uWithEnds_zero]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), uVal_zero u⟩
    · rw [show e j.castSucc = ⟨(e j.castSucc).val, (e j.castSucc).isLt⟩ from rfl,
        uWithEnds_mid u n hj_pos (by omega)]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hlt, uVal_of_pos u hj_pos⟩
  let iso := S.orderIsoOfFin hcard
  have hf_mono : StrictMono
      (fun j : Fin (n + 1) ↦ iso.symm ⟨uOrderStat u n j.castSucc, hmem_S j⟩) :=
    fun a b hab ↦ iso.symm.strictMono (show (⟨uOrderStat u n a.castSucc, _⟩ : S) <
      ⟨uOrderStat u n b.castSucc, _⟩ from strictMono_uOrderStat_of_goodEvent hu n hab)
  simpa [iso] using (congrArg (fun v : S ↦ (v : ℝ))
    (congrArg iso (congrFun hf_mono.eq_id i))).symm

private lemma goodEvent_tendsto_uOrderStat_cellFin {u : ℕ → ℝ} (hu : u ∈ goodEvent) (t : I) :
    Tendsto (fun n : ℕ ↦ uOrderStat u n (TauCeti.unitInterval.cellFin (n + 1) t).castSucc)
      atTop (𝓝 (t : ℝ)) := by
  let gsup (n : ℕ) := sSup (Set.range fun y : I ↦
    |uOrderStat u n ⟨Nat.ceil ((n + 1 : ℝ) * (y : ℝ)),
      Nat.lt_succ_of_le (Nat.ceil_le.mpr
        ((mul_le_of_le_one_right (by positivity) y.2.2).trans_eq (by push_cast; rfl)))⟩ -
      (y : ℝ)|)
  have hlim : Tendsto (fun n : ℕ ↦ gapMax u n + gsup n) atTop (𝓝 0) := by
    simpa only [add_zero] using (goodEvent_tendsto_gapMax hu).add (goodEvent_tendsto_uOrderStat hu)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs]; have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let j := TauCeti.unitInterval.cellFin (n + 1) t
  let c := Nat.ceil ((n + 1 : ℝ) * (t : ℝ))
  have hc_le : c ≤ n + 1 := Nat.ceil_le.mpr
    ((mul_le_of_le_one_right hn_pos.le t.2.2).trans_eq (by push_cast; rfl))
  have hlo_r : (j.val : ℝ) ≤ (n + 1 : ℝ) * (t : ℝ) := by
    have h := TauCeti.unitInterval.cellIdx_div_le (n + 1) t
    rw [← TauCeti.unitInterval.coe_cellFin (m := n + 1) t, Nat.cast_add_one] at h
    exact (div_le_iff₀' hn_pos).mp h
  have hhi_r : (n + 1 : ℝ) * (t : ℝ) ≤ (j.val : ℝ) + 1 := by
    have h := TauCeti.unitInterval.le_cellIdx_add_one_div (Nat.succ_pos n) t
    rw [← TauCeti.unitInterval.coe_cellFin (m := n + 1) t, Nat.cast_add_one] at h
    exact (le_div_iff₀' hn_pos).mp h
  have hlo_c : j.val ≤ c := Nat.cast_le.mp (hlo_r.trans (Nat.le_ceil _))
  have hhi_c : c ≤ j.val + 1 := Nat.ceil_le.mpr (by exact_mod_cast hhi_r)
  let kc : Fin (n + 2) := ⟨c, Nat.lt_succ_of_le hc_le⟩
  have hgap : |uOrderStat u n j.castSucc - uOrderStat u n kc| ≤ gapMax u n := by
    rw [abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (monotone_uOrderStat u n (Fin.le_def.mpr hlo_c)))]
    exact (sub_le_sub_right (monotone_uOrderStat u n (Fin.le_def.mpr hhi_c)) _).trans
      (sub_le_gapMax u n j)
  have hbdd : BddAbove (Set.range fun y : I ↦
      |uOrderStat u n ⟨Nat.ceil ((n + 1 : ℝ) * (y : ℝ)),
        Nat.lt_succ_of_le (Nat.ceil_le.mpr
          ((mul_le_of_le_one_right (by positivity) y.2.2).trans_eq (by push_cast; rfl)))⟩ -
        (y : ℝ)|) := ⟨1, by
    rintro _ ⟨y, rfl⟩
    let ky : Fin (n + 2) := ⟨Nat.ceil ((n + 1 : ℝ) * (y : ℝ)), Nat.lt_succ_of_le (Nat.ceil_le.mpr
      ((mul_le_of_le_one_right (by positivity) y.2.2).trans_eq (by push_cast; rfl)))⟩
    have hm := uOrderStat_mem_Icc_of_goodEvent hu n ky
    exact abs_le.mpr ⟨by linarith [hm.1, y.2.2], by linarith [hm.2, y.2.1]⟩⟩
  exact (abs_sub_le _ (uOrderStat u n kc) _).trans (add_le_add hgap (le_csSup hbdd ⟨t, rfl⟩))

/-- **Theorem 1.11 (`goodEvent` cut-distance convergence)**: on `goodEvent`, the inversion graphon
of `recLambda u s (n + 1)` converges in `cutDist` to `recGraphon u s` as `n → ∞`. -/
theorem goodEvent_tendsto_cutDist_recLambda_inversionGraph {u : ℕ → ℝ} (hu : u ∈ goodEvent)
    (s : ℕ → Bool) :
    Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.cutDist
        (TauCeti.DenseGraphLimits.finiteGraphGraphon (recLambda u s (n + 1)).inversionGraph)
        (recGraphon u s))
      atTop (𝓝 0) := by
  classical
  rw [TauCeti.DenseGraphLimits.tendsto_cutDist_iff_forall_homDensity_tendsto]
  intro k F _
  simp_rw [TauCeti.DenseGraphLimits.homDensity_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (TauCeti.DenseGraphLimits.measurable_prod_edgeFactor F.edgeFinset
      _).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (TauCeti.DenseGraphLimits.homDensity_integrand_nonneg F _ x)]
      exact TauCeti.DenseGraphLimits.homDensity_integrand_le_one F _ x) ?_
  filter_upwards [ae_pi_unitInterval_good k u] with x ⟨_, hxInj, hxU⟩
  have hpair_ev : ∀ a b : Fin k, a ≠ b → ∀ᶠ n in atTop,
      TauCeti.DenseGraphLimits.finiteGraphGraphon (recLambda u s (n + 1)).inversionGraph
        (x a) (x b) = recGraphon u s (x a) (x b) := by
    intro a b hab
    wlog hlt : x a < x b generalizing a b
    · refine (this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (hxInj.ne hab.symm))).mono
        fun n hn ↦ ?_
      rw [TauCeti.DenseGraphLimits.Graphon.symm _ (x a) (x b),
        TauCeti.DenseGraphLimits.Graphon.symm _ (x a) (x b)]; exact hn
    have hlt_coe : (x a : ℝ) < (x b : ℝ) := Subtype.coe_lt_coe.mpr hlt
    have hya := goodEvent_tendsto_uOrderStat_cellFin hu (x a)
    have hyb := goodEvent_tendsto_uOrderStat_cellFin hu (x b)
    obtain ⟨m₀, hm0_eq⟩ : ∃ m₀ : ℕ, recFirstIdx u (x a : ℝ) (x b : ℝ) = m₀ := by
      rcases recRel_total_of_goodEvent hu s (x a).2 (x b).2 hlt_coe.ne with h | h <;>
        obtain ⟨_, _, m₀, hm₀, _⟩ := (recRel_def u s _ _).mp h
      exacts [⟨m₀, hm₀⟩, ⟨m₀, (recFirstIdx_comm u _ _).trans hm₀⟩]
    obtain ⟨hm0_1, hm0_mem, hm0_prev⟩ := (recFirstIdx_eq_coe_iff u (x a : ℝ) (x b : ℝ) m₀).mp hm0_eq
    rw [recInterval_def, Set.mem_Ioc, min_eq_left hlt_coe.le, max_eq_right hlt_coe.le] at hm0_mem
    have hm0_lt : u m₀ < (x b : ℝ) := lt_of_le_of_ne hm0_mem.2 (hxU b m₀ hm0_1).symm
    have hprev_ev : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico 1 m₀,
        u j < uOrderStat u n (TauCeti.unitInterval.cellFin (n + 1) (x a)).castSucc ∨
        uOrderStat u n (TauCeti.unitInterval.cellFin (n + 1) (x b)).castSucc < u j := by
      rw [Finset.eventually_all]; intro j hj
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hnot := hm0_prev j hj1 (Finset.mem_Ico.mp hj).2
      rw [recInterval_def, Set.mem_Ioc, min_eq_left hlt_coe.le, max_eq_right hlt_coe.le,
        not_and_or, not_lt, not_le] at hnot
      rcases hnot with hle | hgt
      · exact (hya.eventually (Ioi_mem_nhds (lt_of_le_of_ne hle (hxU a j hj1).symm))).mono
          fun _ h ↦ Or.inl h
      · exact (hyb.eventually (Iio_mem_nhds hgt)).mono fun _ h ↦ Or.inr h
    filter_upwards [hya.eventually (Iio_mem_nhds hm0_mem.1),
      hyb.eventually (Ioi_mem_nhds hm0_lt), hprev_ev] with n hya_lt hm0_lt_b hprev
    let ca := TauCeti.unitInterval.cellFin (n + 1) (x a)
    let cb := TauCeti.unitInterval.cellFin (n + 1) (x b)
    let ya := uOrderStat u n ca.castSucc; let yb := uOrderStat u n cb.castSucc
    have hyab : ya < yb := hya_lt.trans hm0_lt_b
    have hcab : ca < cb :=
      Fin.castSucc_lt_castSucc_iff.mp ((strictMono_uOrderStat_of_goodEvent hu n).lt_iff_lt.mp hyab)
    have hfirst_y : recFirstIdx u ya yb = m₀ := by
      refine (recFirstIdx_eq_coe_iff u ya yb m₀).mpr ⟨hm0_1, ?_, fun j hj1 hjm hmem ↦ ?_⟩
      · rw [recInterval_def, Set.mem_Ioc, min_eq_left hyab.le, max_eq_right hyab.le]
        exact ⟨hya_lt, hm0_lt_b.le⟩
      · rw [recInterval_def, Set.mem_Ioc, min_eq_left hyab.le, max_eq_right hyab.le] at hmem
        rcases hprev j (Finset.mem_Ico.mpr ⟨hj1, hjm⟩) with h | h
        · exact hmem.1.not_ge h.le
        · exact hmem.2.not_gt h
    let τ := recLambda u s (n + 1)
    have hsz : τ.size = n + 1 := size_recLambda_of_goodEvent hu s n
    have hτ_pos : 0 < τ.size := by rw [hsz]; exact Nat.succ_pos n
    let ia : Fin τ.size := ⟨TauCeti.unitInterval.cellIdx τ.size (x a),
      TauCeti.unitInterval.cellIdx_lt hτ_pos (x a)⟩
    let ib : Fin τ.size := ⟨TauCeti.unitInterval.cellIdx τ.size (x b),
      TauCeti.unitInterval.cellIdx_lt hτ_pos (x b)⟩
    have hia_eq : ia = ca.cast hsz.symm :=
      Fin.ext (by simp [ia, ca, hsz, TauCeti.unitInterval.coe_cellFin])
    have hib_eq : ib = cb.cast hsz.symm :=
      Fin.ext (by simp [ib, cb, hsz, TauCeti.unitInterval.coe_cellFin])
    have hiab : ia < ib := by simp [Fin.lt_def, hia_eq, hib_eq, hcab]
    rw [TauCeti.DenseGraphLimits.finiteGraphGraphon_apply_fin τ.inversionGraph hτ_pos (x a) (x b),
      recGraphon_apply]
    change (if τ.inversionGraph.Adj ia ib then (1 : ℝ) else 0) = _
    simp only [PatternPerm.inversionGraph_adj, hiab, hiab.not_gt, true_and, false_and, or_false,
      hlt, hlt.not_gt]
    let S := (Finset.range (n + 1)).image (uVal u)
    have hS : S.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n),
      uVal_zero u⟩⟩
    have hτ_eq : τ = permOfRel S hS (recRel u s) := by
      rw [show τ = recLambda u s (n + 1) from rfl, recLambda_def, dite_eq_left (Nat.succ_pos n),
        dite_eq_left hS]
    have hS_sub : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [uVal_zero]; exact ⟨le_rfl, zero_le_one⟩
      · rw [uVal_of_pos u hj]; exact Set.Ioo_subset_Icc_self (goodEvent_mem_Ioo hu hj)
    have hS_card : S.card = n + 1 := by
      rw [Finset.card_image_of_injOn (goodEvent_uVal_injective hu).injOn, Finset.card_range]
    have hemb : ∀ (c : Fin (n + 1)) (ic : Fin τ.size), ic = c.cast hsz.symm →
        S.orderEmbOfFin rfl ((ic.cast (congrArg PatternPerm.size hτ_eq)).cast
          (size_permOfRel S hS _)) = uOrderStat u n c.castSucc := fun c ic hic ↦ by
      have hcongr : ∀ {m : ℕ} (hm : S.card = m) (j : Fin m),
          S.orderEmbOfFin rfl (j.cast hm.symm) = S.orderEmbOfFin hm j := by rintro m rfl j; rfl
      rw [show ((ic.cast (congrArg PatternPerm.size hτ_eq)).cast (size_permOfRel S hS _)) =
        c.cast hS_card.symm from Fin.ext (by simp [hic]), hcongr hS_card c,
        orderEmbOfFin_image_uVal_goodEvent hu n hS_card]
    have hperm_lt : τ.perm ib < τ.perm ia ↔ recRel u s yb ya := by
      have hc : ∀ {P Q : PatternPerm} (h : P = Q) (u v : Fin P.size), P.perm u < P.perm v ↔
          Q.perm (u.cast (congrArg PatternPerm.size h)) <
            Q.perm (v.cast (congrArg PatternPerm.size h)) := by rintro P _ rfl u v; rfl
      rw [hc hτ_eq ib ia, permOfRel_perm_lt_iff S hS (recRel u s) (fun _ _ ↦ recRel_irrefl u s _)
        (fun _ _ _ _ _ _ ↦ recRel_trans u s)
        (fun _ hx _ hy ↦ recRel_total_of_goodEvent hu s (hS_sub _ hx) (hS_sub _ hy)),
        hemb ca ia hia_eq, hemb cb ib hib_eq]
    have hrel_iff : recRel u s yb ya ↔ recRel u s (x b : ℝ) (x a : ℝ) := by
      have hya_I : ya ∈ Set.Icc (0 : ℝ) 1 := uOrderStat_mem_Icc_of_goodEvent hu n ca.castSucc
      have hyb_I : yb ∈ Set.Icc (0 : ℝ) 1 := uOrderStat_mem_Icc_of_goodEvent hu n cb.castSucc
      rw [recRel_def, recRel_def]
      simp only [hya_I, hyb_I, (x a).2, (x b).2, true_and, recFirstIdx_comm u yb ya, hfirst_y,
        recFirstIdx_comm u (x b : ℝ) (x a : ℝ), hm0_eq]
      constructor
      · rintro ⟨m, hm, ⟨h, _⟩ | ⟨_, hs⟩⟩
        · exact absurd h hyab.not_gt
        · rw [← ENat.natCast_inj.mp hm] at hs; exact ⟨m₀, rfl, Or.inr ⟨hlt_coe, hs⟩⟩
      · rintro ⟨m, hm, ⟨h, _⟩ | ⟨_, hs⟩⟩
        · exact absurd h hlt_coe.not_gt
        · rw [← ENat.natCast_inj.mp hm] at hs; exact ⟨m₀, rfl, Or.inr ⟨hyab, hs⟩⟩
    have hiff := hperm_lt.trans hrel_iff
    by_cases hc : recRel u s (x b : ℝ) (x a : ℝ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hc) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  have hedge_ev : ∀ e ∈ F.edgeFinset,
      ∀ᶠ n in atTop, TauCeti.DenseGraphLimits.edgeFactor
          (TauCeti.DenseGraphLimits.finiteGraphGraphon (recLambda u s (n + 1)).inversionGraph)
          x e = TauCeti.DenseGraphLimits.edgeFactor (recGraphon u s) x e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
      refine (hpair_ev a b (F.ne_of_adj (F.mem_edgeFinset.mp he))).mono fun n hn ↦ ?_
      rw [TauCeti.DenseGraphLimits.edgeFactor_mk, TauCeti.DenseGraphLimits.edgeFactor_mk, hn]
  exact tendsto_const_nhds.congr'
    (((Finset.eventually_all _).mpr hedge_ev).mono fun n hn ↦ (Finset.prod_congr rfl hn).symm)

/-- **Theorem 1.11** (`recProbMeasure p`-a.s. cut-distance convergence): under `recProbMeasure p`,
`(recLambda ω.1 ω.2 (n + 1)).inversionGraph` converges almost surely in `cutDist` to
`recGraphon ω.1 ω.2`. -/
theorem ae_tendsto_cutDist_recLambda_recGraphon (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p),
      Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.cutDist
          (TauCeti.DenseGraphLimits.finiteGraphGraphon (recLambda ω.1 ω.2 (n + 1)).inversionGraph)
          (recGraphon ω.1 ω.2))
        atTop (𝓝 0) :=
  (ae_goodEvent p).mono fun ω hω ↦ goodEvent_tendsto_cutDist_recLambda_inversionGraph hω ω.2

/-- `(u, s) ↦ recGraphonClass u s` is Borel measurable from `ΩSeq` into `GraphonSpaceI`. -/
theorem measurable_recGraphonClass : Measurable (fun ω : ΩSeq ↦ recGraphonClass ω.1 ω.2) := by
  classical
  simp_rw [recGraphonClass_def]
  refine TauCeti.DenseGraphLimits.measurable_graphonSpace_mk
    (W := fun ω : ΩSeq ↦ recGraphon ω.1 ω.2) ?_
  have hc1 : Measurable (fun p : ΩSeq × I × I ↦ (p.2.1 : ℝ)) :=
    continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd)
  have hc2 : Measurable (fun p : ΩSeq × I × I ↦ (p.2.2 : ℝ)) :=
    continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)
  have hlt1 : MeasurableSet {p : ΩSeq × I × I | p.2.1 < p.2.2} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hlt2 : MeasurableSet {p : ΩSeq × I × I | p.2.2 < p.2.1} :=
    measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
  have hs : MeasurableSet {p : ΩSeq × I × I |
      (p.2.1 < p.2.2 ∧ recRel p.1.1 p.1.2 (p.2.2 : ℝ) (p.2.1 : ℝ)) ∨
        (p.2.2 < p.2.1 ∧ recRel p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ))} :=
    (hlt1.inter (measurableSet_recRel_joint.preimage
      (measurable_fst.prodMk (hc2.prodMk hc1)))).union
      (hlt2.inter (measurableSet_recRel_joint.preimage (measurable_fst.prodMk (hc1.prodMk hc2))))
  rw [show (fun p : ΩSeq × I × I ↦ recGraphon p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p ↦ if (p.2.1 < p.2.2 ∧ recRel p.1.1 p.1.2 (p.2.2 : ℝ) (p.2.1 : ℝ)) ∨
        (p.2.2 < p.2.1 ∧ recRel p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ)) then 1 else 0 from
      funext fun p ↦ recGraphon_apply _ _ _ _]
  exact Measurable.ite hs measurable_const measurable_const

private def graphonSeqConvSet : Set (ℕ → TauCeti.DenseGraphLimits.GraphonSpaceI) :=
  {W | CauchySeq W}

private lemma measurableSet_graphonSeqConvSet : MeasurableSet graphonSeqConvSet := by
  have heq : graphonSeqConvSet = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ _ : N ≤ m,
      {W : ℕ → TauCeti.DenseGraphLimits.GraphonSpaceI | dist (W m) (W N) < (k + 1 : ℝ)⁻¹} := by
    ext W; simp only [graphonSeqConvSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Metric.cauchySeq_iff']
    exact ⟨fun h k ↦ h (k + 1 : ℝ)⁻¹ (by positivity), fun h ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm ↦ (hN m hm).trans (by simpa [one_div] using hk)⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((measurable_pi_apply m).dist (measurable_pi_apply N)) measurable_const

private def seqGraphonLim (W : ℕ → TauCeti.DenseGraphLimits.GraphonSpaceI) :
    TauCeti.DenseGraphLimits.GraphonSpaceI := by
  classical
  have : Nonempty TauCeti.DenseGraphLimits.GraphonSpaceI :=
    ⟨SeparationQuotient.mk (TauCeti.DenseGraphLimits.Graphon.const volume 0)⟩
  exact if _ : W ∈ graphonSeqConvSet then limUnder atTop W
  else SeparationQuotient.mk (TauCeti.DenseGraphLimits.Graphon.const volume 0)

private lemma tendsto_seqGraphonLim_of_mem {W : ℕ → TauCeti.DenseGraphLimits.GraphonSpaceI}
    (hW : W ∈ graphonSeqConvSet) : Tendsto W atTop (𝓝 (seqGraphonLim W)) := by
  classical
  have : Nonempty TauCeti.DenseGraphLimits.GraphonSpaceI :=
    ⟨SeparationQuotient.mk (TauCeti.DenseGraphLimits.Graphon.const volume 0)⟩
  rw [seqGraphonLim, dite_eq_left hW]; exact CauchySeq.tendsto_limUnder hW

private lemma measurable_seqGraphonLim : Measurable seqGraphonLim := by
  classical
  let w0 : TauCeti.DenseGraphLimits.GraphonSpaceI :=
    SeparationQuotient.mk (TauCeti.DenseGraphLimits.Graphon.const volume 0)
  have : Nonempty TauCeti.DenseGraphLimits.GraphonSpaceI := ⟨w0⟩
  let f : ℕ → (ℕ → TauCeti.DenseGraphLimits.GraphonSpaceI) →
      TauCeti.DenseGraphLimits.GraphonSpaceI := fun n W ↦ if W ∈ graphonSeqConvSet then W n else w0
  have hf_m : ∀ n : ℕ, Measurable (f n) := fun n ↦
    Measurable.ite measurableSet_graphonSeqConvSet (measurable_pi_apply n) measurable_const
  refine measurable_of_tendsto_metrizable' atTop hf_m (tendsto_pi_nhds.mpr fun W ↦ ?_)
  by_cases hW : W ∈ graphonSeqConvSet
  · simpa only [f, hW, ↓reduceIte] using tendsto_seqGraphonLim_of_mem hW
  · have heq : seqGraphonLim W = w0 := by rw [seqGraphonLim, dite_eq_right hW]
    simpa only [f, hW, ↓reduceIte, heq] using tendsto_const_nhds

private def recCographPathPrefix :
    (n : ℕ) → (∀ k : Set.Iio n, Fin (k.val + 1) × Bool) → SimpleGraph (Fin (n + 1))
  | 0, _ => ⊥
  | n + 1, x =>
    let prev := recCographPathPrefix n fun k ↦ x ⟨k.val, Nat.lt_succ_of_lt k.2⟩
    let step := x ⟨n, Nat.lt_succ_self n⟩
    recCographStep prev step.1 step.2

private lemma recCographPath_eq_prefix (c : ΩMarkov) (n : ℕ) :
    recCographPath c n = recCographPathPrefix n ((Set.Iio n).domRestrict c) := by
  induction n with
  | zero => rw [recCographPath_zero]; rfl
  | succ n ih => rw [recCographPath_succ, ih]; rfl

/-- For every `n : ℕ`, `c ↦ recCographPath c n` is Borel measurable on `ΩMarkov`. -/
theorem measurable_recCographPath (n : ℕ) : Measurable (fun c : ΩMarkov ↦ recCographPath c n) := by
  rw [show (fun c : ΩMarkov ↦ recCographPath c n) = recCographPathPrefix n ∘ (Set.Iio n).domRestrict
    from funext fun c ↦ recCographPath_eq_prefix c n]
  exact Measurable.of_discrete.comp (Set.measurable_restrict (Set.Iio n))

/-- For every `n : ℕ`, `c ↦ recCograph c n` is Borel measurable on `ΩMarkov`. -/
theorem measurable_recCograph (n : ℕ) : Measurable (fun c : ΩMarkov ↦ recCograph c n) := by
  cases n with
  | zero => simp_rw [recCograph_zero]; exact measurable_const
  | succ m => simp_rw [recCograph_succ]; exact measurable_recCographPath m

/-- Measurable asymptotic graphon limit of `recCographPath c` in `GraphonSpaceI`. -/
def recMarkovGraphonLimit (c : ΩMarkov) : TauCeti.DenseGraphLimits.GraphonSpaceI :=
  seqGraphonLim (recCographGraphon c)

theorem measurable_recMarkovGraphonLimit : Measurable recMarkovGraphonLimit :=
  measurable_seqGraphonLim.comp (measurable_pi_iff.mpr fun n ↦ by
    simp_rw [recCographGraphon_def]
    exact (Measurable.of_discrete (f := fun G : SimpleGraph (Fin (n + 1)) ↦
      (SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon G) :
        TauCeti.DenseGraphLimits.GraphonSpaceI))).comp (measurable_recCographPath n))

private def permGraphonPath (c : ΩMarkov) (n : ℕ) : TauCeti.DenseGraphLimits.GraphonSpaceI :=
  SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon
    (recSepPermPath c n).inversionGraph)

private lemma measurable_permGraphonPath : Measurable permGraphonPath :=
  measurable_pi_iff.mpr fun n ↦
    (Measurable.of_discrete (f := fun π : PatternPerm ↦
      (SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon π.inversionGraph) :
        TauCeti.DenseGraphLimits.GraphonSpaceI))).comp
      ((measurable_pi_apply n).comp measurable_recSepPermPath)

private lemma ae_permGraphonPath_tendsto (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p),
      Tendsto (permGraphonPath (toMarkov ω)) atTop (𝓝 (recGraphonClass ω.1 ω.2)) := by
  filter_upwards [ae_tendsto_cutDist_recLambda_recGraphon p,
    ae_recLambda_succ_eq_recSepPermPath_toMarkov p] with ω ht heq
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hd := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (TauCeti.DenseGraphLimits.cutDist_nonneg _ _),
    heq n] at hd
  simpa only [permGraphonPath, recGraphonClass_def,
    TauCeti.DenseGraphLimits.dist_graphonSpace_mk_mk] using hd

/-- **Theorem 1.11** (`recMarkovMeasure p` convergence of `G^{(n),p}`): under `recMarkovMeasure p`,
the graphon classes of `recCographPath c n` and `recCograph c n` converge almost surely in
`GraphonSpaceI` to `recMarkovGraphonLimit c`. -/
theorem ae_tendsto_recCographGraphon (p : unitInterval) :
    ∀ᵐ c ∂(recMarkovMeasure p),
      Tendsto (fun n ↦ recCographGraphon c n) atTop (𝓝 (recMarkovGraphonLimit c)) ∧
      Tendsto (fun n ↦ (SeparationQuotient.mk (TauCeti.DenseGraphLimits.finiteGraphGraphon
          (recCograph c n)) : TauCeti.DenseGraphLimits.GraphonSpaceI))
        atTop (𝓝 (recMarkovGraphonLimit c)) := by
  have hperm_mem : ∀ᵐ c ∂(recMarkovMeasure p), permGraphonPath c ∈ graphonSeqConvSet := by
    have hae := (ae_permGraphonPath_tendsto p).mono fun _ h ↦ h.cauchySeq
    have hnull : (recMarkovMeasure p) (permGraphonPath ⁻¹' graphonSeqConvSetᶜ) = 0 := by
      rw [← map_toMarkov_recProbMeasure p, Measure.map_apply measurable_toMarkov
        (measurableSet_graphonSeqConvSet.compl.preimage measurable_permGraphonPath)]
      exact ae_iff.mp hae
    exact ae_iff.mpr hnull
  have hc_mem : ∀ᵐ c ∂(recMarkovMeasure p), recCographGraphon c ∈ graphonSeqConvSet := by
    have hcongr : recCographGraphon = permGraphonPath ∘ toPermCographMarkov := by
      ext c n; exact recCographGraphon_eq_inversionGraph c n
    have hnull : (recMarkovMeasure p) (recCographGraphon ⁻¹' graphonSeqConvSetᶜ) = 0 := by
      rw [hcongr, Set.preimage_comp, ← Measure.map_apply measurable_toPermCographMarkov
          (measurableSet_graphonSeqConvSet.compl.preimage measurable_permGraphonPath),
        map_toPermCographMarkov_recMarkovMeasure p]
      exact ae_iff.mp hperm_mem
    exact ae_iff.mpr hnull
  filter_upwards [hc_mem] with c hc
  have h1 := tendsto_seqGraphonLim_of_mem hc
  exact ⟨h1, (tendsto_add_atTop_iff_nat 1).mp (h1.congr fun n ↦ by
    simp only [recCograph_succ, recCographGraphon_def])⟩

/-- **Theorem 1.11** (distributional limit): the almost-sure cographon limit
`recMarkovGraphonLimit` under `recMarkovMeasure p` has the same distribution on `GraphonSpaceI` as
`recGraphonClass` under `recProbMeasure p`. -/
theorem map_recMarkovGraphonLimit (p : unitInterval) :
    (recMarkovMeasure p).map recMarkovGraphonLimit =
      (recProbMeasure p).map (fun ω ↦ recGraphonClass ω.1 ω.2) := by
  have hcomp : recMarkovGraphonLimit = (seqGraphonLim ∘ permGraphonPath) ∘ toPermCographMarkov := by
    ext c; exact congrArg seqGraphonLim (funext fun n ↦ recCographGraphon_eq_inversionGraph c n)
  have hm_sp : Measurable (seqGraphonLim ∘ permGraphonPath) :=
    measurable_seqGraphonLim.comp measurable_permGraphonPath
  have hae : (fun ω : ΩSeq ↦ seqGraphonLim (permGraphonPath (toMarkov ω))) =ᵐ[recProbMeasure p]
      fun ω ↦ recGraphonClass ω.1 ω.2 := by
    filter_upwards [ae_permGraphonPath_tendsto p] with ω hω
    exact tendsto_nhds_unique (tendsto_seqGraphonLim_of_mem hω.cauchySeq) hω
  rw [hcomp, ← Measure.map_map hm_sp measurable_toPermCographMarkov,
    map_toPermCographMarkov_recMarkovMeasure p, ← map_toMarkov_recProbMeasure p,
    Measure.map_map hm_sp measurable_toMarkov]
  exact Measure.map_congr hae

end Papers.arxiv_2306_04278

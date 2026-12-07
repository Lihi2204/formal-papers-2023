module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v2),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.CoveringMap
public import Papers.arxiv_2312_02174.PathPerturbation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Cardinality

/-!
# Zero-Avoiding Loop Perturbations and Continuation Persistence

This module proves non-vanishing along analytic continuations, countability of zero sets on
representative balls, dyadic loop perturbations avoiding countable sets, and persistence of
`TauCeti.ContinuesAlong` and `ContinuesTo` under small perturbations under standard Lean axioms:

1. **Non-Vanishing & Countable Zero Sets**:
   - `exists_ne_zero_of_isAnalyticContinuationAlong`: along any analytic continuation on
     `unitInterval` starting from a nonzero germ, every representative ball from
     `exists_representatives` is not identically zero.
   - `countable_zeros_of_analyticOnNhd_ball`: any analytic function on an open ball that is not
     identically zero has a countable zero set on that ball.
2. **Dyadic Perturbation Avoiding a Countable Set**:
   - `exists_loop_perturbation_avoiding_countable`: any loop `γ` at `a₁` can be perturbed to a
     loop `γ'` at `a₂ ∈ Metric.ball a₁ (δ / 4) \ C` avoiding `C` and staying within `δ` of `γ`.
   - `exists_perturbation_avoiding_zeros_of_continuesAlong`: given finitely many words of length
     `≤ L` along which a nonvanishing germ continues, an arbitrarily small perturbation makes every
     continuation nonvanishing along every word of length `≤ L`.
3. **Perturbation Persistence**:
   - `exists_delta_persist`: `TauCeti.ContinuesAlong` and `ContinuesTo` on all words of length
     `≤ L` persist under sufficiently small perturbations of the basepoint and generators.
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Filter Metric Set Topology
open scoped unitInterval

/-! ### Section 1: Non-Vanishing Along Continuations and Countable Zero Sets -/

/-- Along any analytic continuation on `unitInterval` starting from a nonzero germ, every
representative ball from `exists_representatives` is not identically zero. -/
theorem exists_ne_zero_of_isAnalyticContinuationAlong
    {f : unitInterval → ℂ → ℂ} {γ : unitInterval → ℂ}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ Set.univ) (hne : f 0 (γ 0) ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) {F : unitInterval → ℂ → ℂ}
    (hF_ana : ∀ t ∈ (Set.univ : Set unitInterval), AnalyticOnNhd ℂ (F t) (Metric.ball (γ t) ρ))
    (hF_eq : ∀ t ∈ (Set.univ : Set unitInterval), F t =ᶠ[𝓝 (γ t)] f t)
    (hF_loc : ∀ t ∈ (Set.univ : Set unitInterval),
      ∀ᶠ u in 𝓝[Set.univ] t, Set.EqOn (F u) (F t) (Metric.ball (γ t) ρ))
    (t : unitInterval) :
    ∃ z ∈ Metric.ball (γ t) ρ, F t z ≠ 0 := by
  let S : Set unitInterval := {u : unitInterval | ∃ z ∈ Metric.ball (γ u) ρ, F u z ≠ 0}
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun u =>
    (hf.continuousOn u trivial).continuousAt Filter.univ_mem
  have h0 : (0 : unitInterval) ∈ S := by
    refine ⟨γ 0, Metric.mem_ball_self hρ, ?_⟩
    rw [(hF_eq 0 trivial).eq_of_nhds]
    exact hne
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro u ⟨z, hz_ball, hz_ne⟩
    have hr1 : 0 < ρ - dist z (γ u) := sub_pos.mpr (Metric.mem_ball.mp hz_ball)
    have hnear : ∀ᶠ v in 𝓝 u, dist (γ v) (γ u) < ρ - dist z (γ u) :=
      Metric.tendsto_nhds.mp (hγ_cont.continuousAt) _ hr1
    have hloc : ∀ᶠ v in 𝓝 u, Set.EqOn (F v) (F u) (Metric.ball (γ u) ρ) := by
      simpa [nhdsWithin_univ] using hF_loc u trivial
    obtain ⟨V, hV_sub, hV_open, huV⟩ := _root_.mem_nhds_iff.mp (hnear.and hloc)
    refine ⟨V, fun v hv => ⟨z, ?_, ?_⟩, hV_open, huV⟩
    · rw [Metric.mem_ball]
      have htri := dist_triangle z (γ u) (γ v)
      rw [dist_comm (γ u) (γ v)] at htri
      linarith [(hV_sub hv).1]
    · rw [(hV_sub hv).2 hz_ball]
      exact hz_ne
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    have hu_zero : ∀ z ∈ Metric.ball (γ u) ρ, F u z = 0 := by
      intro z hz
      by_contra hne_z
      exact hu ⟨z, hz, hne_z⟩
    have hnear : ∀ᶠ v in 𝓝 u, dist (γ v) (γ u) < ρ / 2 :=
      Metric.tendsto_nhds.mp (hγ_cont.continuousAt) _ (half_pos hρ)
    have hloc : ∀ᶠ v in 𝓝 u, Set.EqOn (F v) (F u) (Metric.ball (γ u) ρ) := by
      simpa [nhdsWithin_univ] using hF_loc u trivial
    obtain ⟨V, hV_sub, hV_open, huV⟩ := _root_.mem_nhds_iff.mp (hnear.and hloc)
    refine ⟨V, fun v hv => ?_, hV_open, huV⟩
    intro ⟨z, hz_ball, hz_ne⟩
    have hsub : Metric.ball (γ v) (ρ / 2) ⊆ Metric.ball (γ u) ρ := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      linarith [dist_triangle w (γ v) (γ u), (hV_sub hv).1]
    have hev_zero : F v =ᶠ[𝓝 (γ v)] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ))] with w hw
      rw [(hV_sub hv).2 (hsub hw)]
      exact hu_zero w (hsub hw)
    have hall_zero : Set.EqOn (F v) 0 (Metric.ball (γ v) ρ) :=
      (hF_ana v trivial).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (γ v) ρ).isPreconnected (Metric.mem_ball_self hρ) hev_zero
    exact hz_ne (hall_zero hz_ball)
  have huniv : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ ⟨0, h0⟩
  have ht : t ∈ S := huniv ▸ Set.mem_univ t
  exact ht

/-- An analytic function on an open ball that is not identically zero has a countable zero set on
that ball. -/
theorem countable_zeros_of_analyticOnNhd_ball {G : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hG : AnalyticOnNhd ℂ G (Metric.ball c ρ))
    (hne : ∃ z₀ ∈ Metric.ball c ρ, G z₀ ≠ 0) :
    {z ∈ Metric.ball c ρ | G z = 0}.Countable := by
  let Z : Set ℂ := {z ∈ Metric.ball c ρ | G z = 0}
  have hdisc : ∀ z ∈ Z, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ∩ Z ⊆ {z} := by
    rintro z ⟨hz_ball, _⟩
    have hiso : ∀ᶠ w in 𝓝[≠] z, w ∉ Z := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hall : Set.EqOn G 0 (Metric.ball c ρ) :=
        hG.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball c ρ).isPreconnected hz_ball (hnot.mono fun w hw => (not_not.mp hw).2)
      rcases hne with ⟨z₀, hz₀_ball, hz₀_ne⟩
      exact hz₀_ne (hall hz₀_ball)
    rcases mem_nhdsWithin.mp hiso with ⟨V, hV_open, hzV, hV_sub⟩
    refine ⟨V, hV_open, hzV, fun w ⟨hwV, hwZ⟩ => ?_⟩
    by_contra hwne
    exact hV_sub ⟨hwV, hwne⟩ hwZ
  let rSeq : ℕ → ℝ := fun n => ρ * (1 - 1 / ((n : ℝ) + 2))
  have hrSeq_lt : ∀ n : ℕ, rSeq n < ρ := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hcover : Z = ⋃ n : ℕ, Z ∩ Metric.closedBall c (rSeq n) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall]
    constructor
    · intro hz
      have hlt : dist z c < ρ := Metric.mem_ball.mp hz.1
      have hpos : 0 < 1 - dist z c / ρ := by
        rw [sub_pos, div_lt_one hρ]
        exact hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, hz, ?_⟩
      have hn' : 1 / ((n : ℝ) + 2) ≤ 1 - dist z c / ρ := by
        have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
          gcongr; linarith
        exact le_trans hle (le_of_lt hn)
      have hmul : dist z c / ρ ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
      calc dist z c = ρ * (dist z c / ρ) := by field_simp [ne_of_gt hρ]
        _ ≤ ρ * (1 - 1 / ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hmul (le_of_lt hρ)
    · rintro ⟨_, hz, _⟩
      exact hz
  change Z.Countable
  rw [hcover]
  refine Set.countable_iUnion fun n => ?_
  let K : Set ℂ := Metric.closedBall c (rSeq n)
  have hsub_ball : K ⊆ Metric.ball c ρ := fun z hz =>
    lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (hrSeq_lt n)
  have hopen_cover : ∀ z : ℂ,
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ (z ∈ K → (V ∩ (Z ∩ K)).Finite) := by
    intro z
    by_cases hz : z ∈ K
    · by_cases hzZ : z ∈ Z
      · obtain ⟨V, hV_open, hzV, hV_sub⟩ := hdisc z hzZ
        refine ⟨V, hV_open, hzV, fun _ => (Set.finite_singleton z).subset ?_⟩
        exact fun w ⟨hwV, hwZ, _⟩ => hV_sub ⟨hwV, hwZ⟩
      · have hG_ne : G z ≠ 0 := fun h0 => hzZ ⟨hsub_ball hz, h0⟩
        have hcont : ContinuousAt G z := (hG z (hsub_ball hz)).continuousAt
        obtain ⟨V, hV_sub, hV_open, hzV⟩ :=
          _root_.mem_nhds_iff.mp (hcont.eventually_ne hG_ne)
        refine ⟨V, hV_open, hzV, fun _ => ?_⟩
        have hemp : V ∩ (Z ∩ K) = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hwV hwZ _
          exact hV_sub hwV hwZ.2
        rw [hemp]
        exact Set.finite_empty
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ z, fun hzK => False.elim (hz hzK)⟩
  choose V hV_open hzV hV_fin using hopen_cover
  obtain ⟨T, hTK, hTfin, hTcov⟩ := (isCompact_closedBall c (rSeq n)).elim_finite_subcover_image
    (fun z _ => hV_open z) (fun z hz => Set.mem_iUnion₂.mpr ⟨z, hz, hzV z⟩)
  have hsub_union : Z ∩ K ⊆ ⋃ z ∈ T, V z ∩ (Z ∩ K) := by
    rintro w ⟨hwZ, hwK⟩
    obtain ⟨z, hzT, hwV⟩ := Set.mem_iUnion₂.mp (hTcov hwK)
    exact Set.mem_iUnion₂.mpr ⟨z, hzT, ⟨hwV, hwZ, hwK⟩⟩
  exact ((hTfin.biUnion fun z hz => hV_fin z (hTK hz)).subset hsub_union).countable

/-! ### Section 2: Dyadic Loop Perturbations Avoiding Countable Sets -/

private def wordsOfLengthLe (N : ℕ) : ℕ → Finset (LoopWord N)
  | 0 => {[]}
  | m + 1 =>
      wordsOfLengthLe N m ∪
        (Finset.univ : Finset (Fin N × Bool)).biUnion fun p =>
          (wordsOfLengthLe N m).image fun w => p :: w

private theorem nil_mem_wordsOfLengthLe (N L : ℕ) : [] ∈ wordsOfLengthLe N L := by
  induction L with
  | zero => exact Finset.mem_singleton_self _
  | succ m ih => exact Finset.mem_union_left _ ih

private theorem mem_wordsOfLengthLe {N L : ℕ} {w : LoopWord N} :
    w ∈ wordsOfLengthLe N L ↔ w.length ≤ L := by
  induction L generalizing w with
  | zero =>
      rw [wordsOfLengthLe, Finset.mem_singleton]
      constructor <;> intro h
      · subst h; simp
      · exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  | succ m ih =>
      cases w with
      | nil =>
          simp [nil_mem_wordsOfLengthLe]
      | cons p w' =>
          simp only [wordsOfLengthLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            Finset.mem_image, true_and, List.cons.injEq, List.length_cons]
          constructor
          · rintro (h | ⟨q, w'', hw'', hqp, rfl⟩)
            · exact Nat.le_trans (ih.mp h) (Nat.le_succ m)
            · exact Nat.succ_le_succ (ih.mp hw'')
          · intro h
            by_cases hm : (p :: w').length ≤ m
            · exact Or.inl (ih.mpr hm)
            · exact Or.inr ⟨p, w', (@ih w').mpr (by omega), rfl, rfl⟩

private theorem evalLoopWord_mem_insert_range {a₀ : ℂ} {N : ℕ}
    (α : Fin N → Path a₀ a₀) (w : LoopWord N) (t : unitInterval) :
    evalLoopWord α w t = a₀ ∨ ∃ i : Fin N, ∃ s : unitInterval, evalLoopWord α w t = α i s := by
  induction w generalizing t with
  | nil =>
      rw [evalLoopWord_nil, Path.refl_apply]
      exact Or.inl rfl
  | cons p w ih =>
      rcases p with ⟨i, b⟩
      cases b
      · rw [evalLoopWord_cons_false, Path.trans_apply]
        split_ifs
        · simp only [Path.symm_apply]
          exact Or.inr ⟨i, _, rfl⟩
        · exact ih _
      · rw [evalLoopWord_cons_true, Path.trans_apply]
        split_ifs
        · exact Or.inr ⟨i, _, rfl⟩
        · exact ih _

private theorem exists_mem_ball_diff_countable (z : ℂ) {r : ℝ} (hr : 0 < r)
    {C : Set ℂ} (hC : C.Countable) :
    ∃ w ∈ Metric.ball z r, w ∉ C := by
  let f : ℝ → ℂ := fun s => z + (s : ℂ)
  have hf_inj : Function.Injective f := fun s₁ s₂ h =>
    Complex.ofReal_injective (add_left_cancel h)
  have hpre : (f ⁻¹' C).Countable := hC.preimage hf_inj
  have hne : (Set.Ioo (-r) r \ f ⁻¹' C).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have hcnt : (Set.Ioo (-r) r).Countable := hpre.mono h
    have hle : Cardinal.mk (Set.Ioo (-r) r) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt
    rw [Cardinal.mk_Ioo_real (by linarith)] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  rcases hne with ⟨s, hsIoo, hsC⟩
  refine ⟨f s, ?_, hsC⟩
  rw [Metric.mem_ball, Complex.dist_eq]
  simp only [f, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr hsIoo

private theorem exists_dyadic_perturbation (K : ℕ) :
    ∀ {a b : ℂ} (γ : Path a b) {δ : ℝ}, 0 < δ → ∀ {C : Set ℂ}, C.Countable →
      ∀ {a' b' : ℂ}, a' ∈ Metric.ball a (δ / 4) → a' ∉ C →
      b' ∈ Metric.ball b (δ / 4) → b' ∉ C →
      (∀ u v : unitInterval, dist u v ≤ (1 / 2 : ℝ) ^ K → dist (γ u) (γ v) < δ / 4) →
      ∃ γ' : Path a' b', (∀ t, γ' t ∉ C) ∧ (∀ t, dist (γ' t) (γ t) < δ) := by
  induction K with
  | zero =>
      intro a b γ δ hδ C hC a' b' ha' ha'C hb' hb'C hosc
      have h10 : dist (1 : unitInterval) 0 ≤ (1 / 2 : ℝ) ^ 0 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        norm_num
      have hba : dist b a < δ / 4 := by
        simpa only [γ.source, γ.target] using hosc 1 0 h10
      have ha'2 : a' ∈ Metric.ball a (δ / 2) :=
        Metric.ball_subset_ball (by linarith) ha'
      have hb'2 : b' ∈ Metric.ball a (δ / 2) := by
        rw [Metric.mem_ball] at hb' ⊢
        linarith [dist_triangle b' b a]
      obtain ⟨m, _, hseg1, hseg2⟩ :=
        exists_two_segment_path_avoiding_countable (half_pos hδ) hC ha'2 hb'2 ha'C hb'C
      refine ⟨(segPath a' m).trans (segPath m b'), fun t => ?_, fun t => ?_⟩
      · rw [Path.trans_apply]
        split_ifs
        · rw [segPath_apply]; exact (hseg1 _ (Subtype.coe_prop _)).2
        · rw [segPath_apply]; exact (hseg2 _ (Subtype.coe_prop _)).2
      · have ht0 : dist t (0 : unitInterval) ≤ (1 / 2 : ℝ) ^ 0 := by
          rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
          simpa using t.2.2
        have hta : dist (γ t) a < δ / 4 := by
          simpa only [γ.source] using hosc t 0 ht0
        have hga : dist (((segPath a' m).trans (segPath m b')) t) a < δ / 2 := by
          rw [Path.trans_apply]
          split_ifs
          · rw [segPath_apply]; exact (hseg1 _ (Subtype.coe_prop _)).1
          · rw [segPath_apply]; exact (hseg2 _ (Subtype.coe_prop _)).1
        linarith [dist_triangle (((segPath a' m).trans (segPath m b')) t) a (γ t),
          dist_comm (γ t) a]
  | succ K ih =>
      intro a b γ δ hδ C hC a' b' ha' ha'C hb' hb'C hosc
      let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      obtain ⟨m', hm'_ball, hm'_C⟩ :=
        exists_mem_ball_diff_countable (γ mid) (by positivity : 0 < δ / 4) hC
      let γL : Path a (γ mid) := (γ.subpath 0 mid).cast (by simp) rfl
      let γR : Path (γ mid) b := (γ.subpath mid 1).cast rfl (by simp)
      have hoscL : ∀ u v : unitInterval,
          dist u v ≤ (1 / 2 : ℝ) ^ K → dist (γL u) (γL v) < δ / 4 := by
        intro u v huv
        apply hosc
        rw [Subtype.dist_eq, Real.dist_eq] at huv ⊢
        simp only [Icc.coe_convexComb]
        have hsub : ((1 - (u : ℝ)) * ((0 : unitInterval) : ℝ) + (u : ℝ) * (mid : ℝ)) -
            ((1 - (v : ℝ)) * ((0 : unitInterval) : ℝ) + (v : ℝ) * (mid : ℝ)) =
            ((u : ℝ) - (v : ℝ)) / 2 := by
          simp [mid]; ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ']
        linarith
      have hoscR : ∀ u v : unitInterval,
          dist u v ≤ (1 / 2 : ℝ) ^ K → dist (γR u) (γR v) < δ / 4 := by
        intro u v huv
        apply hosc
        rw [Subtype.dist_eq, Real.dist_eq] at huv ⊢
        simp only [Icc.coe_convexComb]
        have hsub : ((1 - (u : ℝ)) * (mid : ℝ) + (u : ℝ) * ((1 : unitInterval) : ℝ)) -
            ((1 - (v : ℝ)) * (mid : ℝ) + (v : ℝ) * ((1 : unitInterval) : ℝ)) =
            ((u : ℝ) - (v : ℝ)) / 2 := by
          simp [mid]; ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ']
        linarith
      obtain ⟨γL', hLC, hLdist⟩ := ih γL hδ hC ha' ha'C hm'_ball hm'_C hoscL
      obtain ⟨γR', hRC, hRdist⟩ := ih γR hδ hC hm'_ball hm'_C hb' hb'C hoscR
      refine ⟨γL'.trans γR', fun t => ?_, fun t => ?_⟩
      · rw [Path.trans_apply]
        split_ifs
        · exact hLC _
        · exact hRC _
      · rw [Path.trans_apply]
        split_ifs with ht
        · let s : unitInterval := ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
          have hcomb : Icc.convexComb 0 mid s = t := by
            apply Subtype.ext
            simp only [Icc.coe_convexComb, Set.Icc.coe_zero]
            dsimp [mid, s]
            ring
          have hγLs : γL s = γ t := by simp [γL, hcomb]
          rw [← hγLs]
          exact hLdist s
        · let s : unitInterval := ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩
          have hcomb : Icc.convexComb mid 1 s = t := by
            apply Subtype.ext
            simp only [Icc.coe_convexComb, Set.Icc.coe_one]
            dsimp [mid, s]
            ring
          have hγRs : γR s = γ t := by simp [γR, hcomb]
          rw [← hγRs]
          exact hRdist s

/-- Any loop `γ` at `a₁` can be perturbed to a loop `γ'` at `a₂ ∈ ball a₁ (δ / 4) \ C` avoiding
any countable set `C` and staying uniformly within `δ` of `γ`. -/
theorem exists_loop_perturbation_avoiding_countable
    {a₁ a₂ : ℂ} {δ : ℝ} (hδ : 0 < δ) {C : Set ℂ} (hC : C.Countable)
    (ha₂ : a₂ ∈ Metric.ball a₁ (δ / 4)) (ha₂C : a₂ ∉ C) (γ : Path a₁ a₁) :
    ∃ γ' : Path a₂ a₂, (∀ t, γ' t ∉ C) ∧ (∀ t, dist (γ' t) (γ t) < δ) := by
  have hunif : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.mp hunif (δ / 4) (by positivity)
  have htend : Filter.Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend η hη
  have hK' : (1 / 2 : ℝ) ^ K < η := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K)] using
      hK K le_rfl
  exact exists_dyadic_perturbation K γ hδ hC ha₂ ha₂C ha₂ ha₂C fun u v huv =>
    hη_dist (lt_of_le_of_lt huv hK')

private theorem isAnalyticContinuationAlong_of_dist_lt
    {γ γ' : unitInterval → ℂ} {ρ : ℝ} {G : unitInterval → ℂ → ℂ}
    (hγ' : Continuous γ')
    (hG_ana : ∀ t ∈ (Set.univ : Set unitInterval), AnalyticOnNhd ℂ (G t) (Metric.ball (γ t) ρ))
    (hG_loc : ∀ t ∈ (Set.univ : Set unitInterval),
      ∀ᶠ u in 𝓝[Set.univ] t, Set.EqOn (G u) (G t) (Metric.ball (γ t) ρ))
    (hdist : ∀ t, dist (γ' t) (γ t) < ρ) :
    TauCeti.IsAnalyticContinuationAlong G γ' Set.univ := by
  refine ⟨hγ'.continuousOn, fun t _ => hG_ana t trivial _ (Metric.mem_ball.mpr (hdist t)), ?_⟩
  intro t _
  have hmem : ∀ᶠ u in 𝓝[Set.univ] t, γ' u ∈ Metric.ball (γ t) ρ :=
    (hγ'.continuousWithinAt) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hdist t)))
  filter_upwards [hG_loc t trivial, hmem] with u hEq hu
  exact eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hu) hEq

/-- Given finitely many words `w` of length `≤ L` along which a nonvanishing germ `h` continues
analytically, an arbitrarily small perturbation `(a₂, α₂)` of `(a₁, α₁)` makes every continuation
nonvanishing at all points of `evalLoopWord α₂ w`. -/
theorem exists_perturbation_avoiding_zeros_of_continuesAlong
    {a₁ : ℂ} {η : ℝ} (hη : 0 < η) {N : ℕ} (α₁ : Fin N → Path a₁ a₁)
    {h : ℂ → ℂ} (hh_ne : h a₁ ≠ 0) (L : ℕ)
    (hcont : ∀ w : LoopWord N, w.length ≤ L → TauCeti.ContinuesAlong h (evalLoopWord α₁ w)) :
    ∃ a₂ ∈ Metric.ball a₁ η, ∃ α₂ : Fin N → Path a₂ a₂,
      (∀ i t, dist (α₂ i t) (α₁ i t) < η) ∧
      ∀ w : LoopWord N, w.length ≤ L →
        ∃ F : unitInterval → ℂ → ℂ,
          TauCeti.IsAnalyticContinuationAlong F (evalLoopWord α₂ w) Set.univ ∧
          F 0 =ᶠ[𝓝 a₂] h ∧ ∀ t, F t (evalLoopWord α₂ w t) ≠ 0 := by
  let W := wordsOfLengthLe N L
  have hW_spec : ∀ w ∈ W,
      ∃ ρ > 0, ∃ G : unitInterval → ℂ → ℂ,
        (∀ t ∈ (Set.univ : Set unitInterval),
          AnalyticOnNhd ℂ (G t) (Metric.ball (evalLoopWord α₁ w t) ρ)) ∧
        (∀ t ∈ (Set.univ : Set unitInterval),
          ∀ᶠ u in 𝓝[Set.univ] t,
            Set.EqOn (G u) (G t) (Metric.ball (evalLoopWord α₁ w t) ρ)) ∧
        (∃ r₀ > 0, ∀ z ∈ Metric.ball a₁ r₀, G 0 z = h z) ∧
        (∃ T : Finset unitInterval, ∃ δt : unitInterval → ℝ, (∀ t ∈ T, 0 < δt t) ∧
          (∀ u : unitInterval, ∃ t ∈ T, u ∈ Metric.ball t (δt t)) ∧
          (∀ t ∈ T, ∀ u ∈ Metric.ball t (δt t),
            dist (evalLoopWord α₁ w u) (evalLoopWord α₁ w t) < ρ / 2 ∧
            Set.EqOn (G u) (G t) (Metric.ball (evalLoopWord α₁ w t) ρ)) ∧
          (∀ t ∈ T, {z ∈ Metric.ball (evalLoopWord α₁ w t) ρ | G t z = 0}.Countable)) := by
    intro w hw
    obtain ⟨Fw, hFw, hFw0⟩ := TauCeti.continuesAlong_iff_exists.mp
      (hcont w (mem_wordsOfLengthLe.mp hw))
    obtain ⟨ρ, hρ, G, hG_ana, hG_eq, hG_loc⟩ := hFw.exists_representatives isCompact_univ
    have hG0_eq : G 0 =ᶠ[𝓝 a₁] h := by
      have h0 : G 0 =ᶠ[𝓝 (evalLoopWord α₁ w 0)] Fw 0 := hG_eq 0 trivial
      rw [(evalLoopWord α₁ w).source] at h0 hFw0
      exact h0.trans hFw0
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := Metric.eventually_nhds_iff.mp hG0_eq
    have hFw0_ne : Fw 0 (evalLoopWord α₁ w 0) ≠ 0 := by
      rw [hFw0.eq_of_nhds, (evalLoopWord α₁ w).source]
      exact hh_ne
    have hne_ball : ∀ t : unitInterval,
        ∃ z ∈ Metric.ball (evalLoopWord α₁ w t) ρ, G t z ≠ 0 :=
      exists_ne_zero_of_isAnalyticContinuationAlong hFw hFw0_ne hρ hG_ana hG_eq hG_loc
    have hcover_u : ∀ t : unitInterval, ∃ δt > 0, ∀ u ∈ Metric.ball t δt,
        dist (evalLoopWord α₁ w u) (evalLoopWord α₁ w t) < ρ / 2 ∧
        Set.EqOn (G u) (G t) (Metric.ball (evalLoopWord α₁ w t) ρ) := by
      intro t
      have h1 : ∀ᶠ u in 𝓝 t, dist (evalLoopWord α₁ w u) (evalLoopWord α₁ w t) < ρ / 2 :=
        Metric.tendsto_nhds.mp (evalLoopWord α₁ w).continuous.continuousAt _ (half_pos hρ)
      have h2 : ∀ᶠ u in 𝓝 t, Set.EqOn (G u) (G t) (Metric.ball (evalLoopWord α₁ w t) ρ) := by
        simpa [nhdsWithin_univ] using hG_loc t trivial
      exact Metric.eventually_nhds_iff.mp (h1.and h2)
    choose δt hδt hδt_spec using hcover_u
    obtain ⟨T, _, hTcov⟩ := isCompact_univ.elim_nhds_subcover
      (fun t : unitInterval => Metric.ball t (δt t))
      (fun t _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδt t)))
    refine ⟨ρ, hρ, G, hG_ana, hG_loc, ⟨r₀, hr₀, hr₀_eq⟩,
      ⟨T, δt, fun t _ => hδt t,
        fun u => let ⟨t, htT, hut⟩ := Set.mem_iUnion₂.mp (hTcov (Set.mem_univ u)); ⟨t, htT, hut⟩,
        fun t _ u hu => hδt_spec t u hu,
        fun t _ => countable_zeros_of_analyticOnNhd_ball hρ (hG_ana t trivial) (hne_ball t)⟩⟩
  choose ρ hρ G hG_ana hG_loc hr₀ hT using hW_spec
  let Z_total : Set ℂ := ⋃ w : W, ⋃ t ∈ (hT w.1 w.2).choose,
    {z ∈ Metric.ball (evalLoopWord α₁ w.1 t) (ρ w.1 w.2) | G w.1 w.2 t z = 0}
  have hZ_cnt : Z_total.Countable := by
    refine Set.countable_iUnion fun w => ?_
    exact (hT w.1 w.2).choose.countable_toSet.biUnion fun t ht =>
      (hT w.1 w.2).choose_spec.choose_spec.2.2.2 t ht
  let δw : W → ℝ := fun w => min (ρ w.1 w.2 / 2) (hr₀ w.1 w.2).choose
  have hδw_pos : ∀ w : W, 0 < δw w := fun w =>
    lt_min (half_pos (hρ w.1 w.2)) (hr₀ w.1 w.2).choose_spec.1
  let w₀ : W := ⟨[], nil_mem_wordsOfLengthLe N L⟩
  let δ : ℝ := min η (W.attach.inf' ⟨w₀, Finset.mem_attach W w₀⟩ δw)
  have hδ_pos : 0 < δ :=
    lt_min hη ((Finset.lt_inf'_iff ⟨w₀, Finset.mem_attach W w₀⟩).mpr fun w _ => hδw_pos w)
  obtain ⟨a₂, ha₂_ball, ha₂Z⟩ :=
    exists_mem_ball_diff_countable a₁ (by positivity : 0 < δ / 4) hZ_cnt
  have hloop : ∀ i : Fin N, ∃ γ' : Path a₂ a₂,
      (∀ s, γ' s ∉ Z_total) ∧ (∀ s, dist (γ' s) (α₁ i s) < δ) := fun i =>
    exists_loop_perturbation_avoiding_countable hδ_pos hZ_cnt ha₂_ball ha₂Z (α₁ i)
  choose α₂ hα₂Z hα₂_dist using hloop
  have hδη : δ ≤ η := min_le_left _ _
  refine ⟨a₂, Metric.ball_subset_ball (by linarith) ha₂_ball,
    α₂, fun i t => lt_of_lt_of_le (hα₂_dist i t) (min_le_left _ _), ?_⟩
  intro w hwL
  have hwW : w ∈ W := mem_wordsOfLengthLe.mpr hwL
  let w' : W := ⟨w, hwW⟩
  have hδ_le_w : δ ≤ δw w' :=
    le_trans (min_le_right _ _) (Finset.inf'_le δw (Finset.mem_attach W w'))
  have ha₂_dist_a₁ : dist a₂ a₁ < δ := by
    have h1 : dist a₂ a₁ < δ / 4 := Metric.mem_ball.mp ha₂_ball
    linarith
  have hword_dist : ∀ u : unitInterval,
      dist (evalLoopWord α₂ w u) (evalLoopWord α₁ w u) < ρ w hwW / 2 := by
    intro u
    have h1 := dist_evalLoopWord_lt α₁ α₂ ha₂_dist_a₁ hα₂_dist w u
    exact lt_of_lt_of_le h1 (le_trans hδ_le_w (min_le_left _ _))
  refine ⟨G w hwW, isAnalyticContinuationAlong_of_dist_lt (evalLoopWord α₂ w).continuous
    (hG_ana w hwW) (hG_loc w hwW) (fun u => lt_trans (hword_dist u) (half_lt_self (hρ w hwW))),
    ?_, ?_⟩
  · have ha₂_r₀ : a₂ ∈ Metric.ball a₁ (hr₀ w hwW).choose :=
      lt_of_lt_of_le ha₂_dist_a₁ (le_trans hδ_le_w (min_le_right _ _))
    exact eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ha₂_r₀)
      (hr₀ w hwW).choose_spec.2
  · intro u
    obtain ⟨t, htT, hu_ball⟩ := (hT w hwW).choose_spec.choose_spec.2.1 u
    have hspec := (hT w hwW).choose_spec.choose_spec.2.2.1 t htT u hu_ball
    have hmem_ball : evalLoopWord α₂ w u ∈ Metric.ball (evalLoopWord α₁ w t) (ρ w hwW) := by
      rw [Metric.mem_ball]
      linarith [dist_triangle (evalLoopWord α₂ w u) (evalLoopWord α₁ w u) (evalLoopWord α₁ w t),
        hword_dist u, hspec.1]
    have hnotZ : evalLoopWord α₂ w u ∉ Z_total := by
      rcases evalLoopWord_mem_insert_range α₂ w u with heq | ⟨i, s, heq⟩
      · rw [heq]; exact ha₂Z
      · rw [heq]; exact hα₂Z i s
    rw [hspec.2 hmem_ball]
    intro hzero
    exact hnotZ (Set.mem_iUnion.mpr ⟨w', Set.mem_iUnion₂.mpr ⟨t, htT, ⟨hmem_ball, hzero⟩⟩⟩)

/-! ### Section 3: Persistence of Continuation and Fixation Under Small Perturbations -/

private theorem exists_delta_persist_continuesAlong
    {a₁ : ℂ} {N : ℕ} (α₁ : Fin N → Path a₁ a₁) {g₁ : ℂ → ℂ} (w : LoopWord N)
    (h : TauCeti.ContinuesAlong g₁ (evalLoopWord α₁ w)) :
    ∃ δ > 0, ∀ a₂ ∈ Metric.ball a₁ δ, ∀ α₂ : Fin N → Path a₂ a₂,
      (∀ i t, dist (α₂ i t) (α₁ i t) < δ) →
      TauCeti.ContinuesAlong g₁ (evalLoopWord α₂ w) := by
  obtain ⟨F, hF, hF0⟩ := TauCeti.continuesAlong_iff_exists.mp h
  obtain ⟨ρ, hρ, G, hG_eq, hG_cont⟩ :=
    hF.exists_isAnalyticContinuationAlong_of_dist_lt isCompact_univ
  have hG0 : G 0 =ᶠ[𝓝 a₁] g₁ := by
    have h0 := hG_eq 0 trivial
    rw [(evalLoopWord α₁ w).source] at h0 hF0
    exact h0.trans hF0
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := Metric.eventually_nhds_iff.mp hG0
  refine ⟨min ρ r₀, lt_min hρ hr₀, fun a₂ ha₂ α₂ hα₂ => ?_⟩
  have ha₂_dist : dist a₂ a₁ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp ha₂) (min_le_left _ _)
  have hα₂_dist : ∀ i t, dist (α₂ i t) (α₁ i t) < ρ := fun i t =>
    lt_of_lt_of_le (hα₂ i t) (min_le_left _ _)
  have hG_alg := hG_cont (evalLoopWord α₂ w) (evalLoopWord α₂ w).continuous.continuousOn
    fun t _ => dist_evalLoopWord_lt α₁ α₂ ha₂_dist hα₂_dist w t
  refine TauCeti.continuesAlong_iff_exists.mpr ⟨G, hG_alg, ?_⟩
  rw [(evalLoopWord α₂ w).source]
  exact eventuallyEq_of_mem
    (Metric.isOpen_ball.mem_nhds (lt_of_lt_of_le (Metric.mem_ball.mp ha₂) (min_le_right _ _)))
    hr₀_eq

private theorem exists_delta_persist_continuesTo
    {a₁ : ℂ} {N : ℕ} (α₁ : Fin N → Path a₁ a₁) {g₁ : ℂ → ℂ} (w : LoopWord N)
    (h : ContinuesTo g₁ g₁ (evalLoopWord α₁ w)) :
    ∃ δ > 0, ∀ a₂ ∈ Metric.ball a₁ δ, ∀ α₂ : Fin N → Path a₂ a₂,
      (∀ i t, dist (α₂ i t) (α₁ i t) < δ) →
      ContinuesTo g₁ g₁ (evalLoopWord α₂ w) := by
  obtain ⟨F, hF, hF0, hF1⟩ := (continuesTo_iff g₁ g₁ (evalLoopWord α₁ w)).mp h
  obtain ⟨ρ, hρ, G, hG_eq, hG_cont⟩ :=
    hF.exists_isAnalyticContinuationAlong_of_dist_lt isCompact_univ
  have hG0 : G 0 =ᶠ[𝓝 a₁] g₁ := by
    have h0 := hG_eq 0 trivial
    rw [(evalLoopWord α₁ w).source] at h0
    exact h0.trans hF0
  have hG1 : G 1 =ᶠ[𝓝 a₁] g₁ := by
    have h1 := hG_eq 1 trivial
    rw [(evalLoopWord α₁ w).target] at h1
    exact h1.trans hF1
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := Metric.eventually_nhds_iff.mp hG0
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := Metric.eventually_nhds_iff.mp hG1
  refine ⟨min ρ (min r₀ r₁), lt_min hρ (lt_min hr₀ hr₁), fun a₂ ha₂ α₂ hα₂ => ?_⟩
  have ha₂_dist : dist a₂ a₁ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp ha₂) (min_le_left _ _)
  have hα₂_dist : ∀ i t, dist (α₂ i t) (α₁ i t) < ρ := fun i t =>
    lt_of_lt_of_le (hα₂ i t) (min_le_left _ _)
  refine (continuesTo_iff g₁ g₁ (evalLoopWord α₂ w)).mpr
    ⟨G, hG_cont (evalLoopWord α₂ w) (evalLoopWord α₂ w).continuous.continuousOn
      fun t _ => dist_evalLoopWord_lt α₁ α₂ ha₂_dist hα₂_dist w t, ?_, ?_⟩
  · exact eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds
        (lt_of_lt_of_le (Metric.mem_ball.mp ha₂) (le_trans (min_le_right _ _) (min_le_left _ _))))
      hr₀_eq
  · exact eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds
        (lt_of_lt_of_le (Metric.mem_ball.mp ha₂) (le_trans (min_le_right _ _) (min_le_right _ _))))
      hr₁_eq

/-- Continuation and self-fixation of a germ `g₁` along all words of length `≤ L` persist under
sufficiently small perturbations of the basepoint and generator loops. -/
theorem exists_delta_persist
    {a₁ : ℂ} {N : ℕ} (α₁ : Fin N → Path a₁ a₁) (g₁ : ℂ → ℂ) (L : ℕ) :
    ∃ δ > 0, ∀ a₂ ∈ Metric.ball a₁ δ, ∀ α₂ : Fin N → Path a₂ a₂,
      (∀ i t, dist (α₂ i t) (α₁ i t) < δ) →
      (∀ w : LoopWord N, w.length ≤ L →
        TauCeti.ContinuesAlong g₁ (evalLoopWord α₁ w) →
        TauCeti.ContinuesAlong g₁ (evalLoopWord α₂ w)) ∧
      (∀ w : LoopWord N, w.length ≤ L →
        ContinuesTo g₁ g₁ (evalLoopWord α₁ w) →
        ContinuesTo g₁ g₁ (evalLoopWord α₂ w)) := by
  let W := wordsOfLengthLe N L
  have hword : ∀ w : LoopWord N, ∃ δw > 0,
      ∀ a₂ ∈ Metric.ball a₁ δw, ∀ α₂ : Fin N → Path a₂ a₂,
        (∀ i t, dist (α₂ i t) (α₁ i t) < δw) →
        (TauCeti.ContinuesAlong g₁ (evalLoopWord α₁ w) →
          TauCeti.ContinuesAlong g₁ (evalLoopWord α₂ w)) ∧
        (ContinuesTo g₁ g₁ (evalLoopWord α₁ w) →
          ContinuesTo g₁ g₁ (evalLoopWord α₂ w)) := by
    intro w
    by_cases h1 : TauCeti.ContinuesAlong g₁ (evalLoopWord α₁ w)
    · obtain ⟨δ₁, hδ₁, hspec₁⟩ := exists_delta_persist_continuesAlong α₁ w h1
      by_cases h2 : ContinuesTo g₁ g₁ (evalLoopWord α₁ w)
      · obtain ⟨δ₂, hδ₂, hspec₂⟩ := exists_delta_persist_continuesTo α₁ w h2
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a₂ ha₂ α₂ hα₂ => ⟨fun _ => ?_, fun _ => ?_⟩⟩
        · exact hspec₁ a₂ (Metric.ball_subset_ball (min_le_left _ _) ha₂) α₂
            (fun i t => lt_of_lt_of_le (hα₂ i t) (min_le_left _ _))
        · exact hspec₂ a₂ (Metric.ball_subset_ball (min_le_right _ _) ha₂) α₂
            (fun i t => lt_of_lt_of_le (hα₂ i t) (min_le_right _ _))
      · exact ⟨δ₁, hδ₁, fun a₂ ha₂ α₂ hα₂ =>
          ⟨fun _ => hspec₁ a₂ ha₂ α₂ hα₂, fun h => False.elim (h2 h)⟩⟩
    · by_cases h2 : ContinuesTo g₁ g₁ (evalLoopWord α₁ w)
      · obtain ⟨δ₂, hδ₂, hspec₂⟩ := exists_delta_persist_continuesTo α₁ w h2
        exact ⟨δ₂, hδ₂, fun a₂ ha₂ α₂ hα₂ =>
          ⟨fun h => False.elim (h1 h), fun _ => hspec₂ a₂ ha₂ α₂ hα₂⟩⟩
      · exact ⟨1, one_pos, fun _ _ _ _ =>
          ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩⟩
  choose δw hδw hspec using hword
  let δ := W.inf' ⟨[], nil_mem_wordsOfLengthLe N L⟩ δw
  have hδ : 0 < δ := (Finset.lt_inf'_iff ⟨[], nil_mem_wordsOfLengthLe N L⟩).mpr fun w _ => hδw w
  refine ⟨δ, hδ, fun a₂ ha₂ α₂ hα₂ => ⟨fun w hwL => ?_, fun w hwL => ?_⟩⟩
  · have hle : δ ≤ δw w := Finset.inf'_le δw (mem_wordsOfLengthLe.mpr hwL)
    exact (hspec w a₂ (Metric.ball_subset_ball hle ha₂) α₂
      (fun i t => lt_of_lt_of_le (hα₂ i t) hle)).1
  · have hle : δ ≤ δw w := Finset.inf'_le δw (mem_wordsOfLengthLe.mpr hwL)
    exact (hspec w a₂ (Metric.ball_subset_ball hle ha₂) α₂
      (fun i t => lt_of_lt_of_le (hα₂ i t) hle)).2

end Papers.arxiv_2312_02174

end

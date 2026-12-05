module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.BallExtensions
import Papers.arxiv_2306_11554.ParabolicHolderBounds
import Papers.arxiv_2306_11554.RegularityIntegrals

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness Subsequence Extraction and Dominated Convergence on $B_1(0)$

Diagonal Arzelà–Ascoli subsequence extraction on compact exhaustions and dominated-convergence
stability of $(\partial_t - \Delta)^s$ on $B_1(0) \times \mathbb{R}$ for Section 4.1 of Lingwei
Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville
theorem for master equations* (`arXiv:2306.11554`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology
open scoped BoundedContinuousFunction

/-! ### Arzelà–Ascoli Diagonal Subsequence Extraction -/

theorem exists_subseq_tendstoUniformlyOn_compact {n : ℕ} {M : ℝ}
    (v_seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (hv_cont : ∀ k : ℕ, Continuous (v_seq k))
    (hv_bdd : ∀ k p, |v_seq k p| ≤ M)
    (hv_eq : UniformEquicontinuous v_seq) :
    ∃ (φ : ℕ → ℕ) (v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      StrictMono φ ∧
      Continuous v_lim ∧
      (∀ p, |v_lim p| ≤ M) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsCompact K →
        TendstoUniformlyOn (fun k ↦ v_seq (φ k)) v_lim atTop K := by
  let P := EuclideanSpace ℝ (Fin n) × ℝ
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        ∃ f_lim : BoundedContinuousFunction (Metric.closedBall (0 : P) ((m : ℝ) + 1)) ℝ,
          Tendsto
            (fun k ↦ BoundedContinuousFunction.mkOfCompact
              (⟨fun p : Metric.closedBall (0 : P) ((m : ℝ) + 1) ↦ v_seq (ψ (ψ' k)) p.1,
                (hv_cont (ψ (ψ' k))).comp continuous_subtype_val⟩ :
                C(Metric.closedBall (0 : P) ((m : ℝ) + 1), ℝ)))
            atTop (nhds f_lim) := by
    intro m ψ _
    let Km := Metric.closedBall (0 : P) ((m : ℝ) + 1)
    have : CompactSpace Km := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
    let seq_b : ℕ → BoundedContinuousFunction Km ℝ := fun k ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun p : Km ↦ v_seq (ψ k) p.1,
          (hv_cont (ψ k)).comp continuous_subtype_val⟩
    have hcomp : IsCompact (closure (Set.range seq_b)) := by
      refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc
        (Set.range seq_b) ?_ ?_
      · rintro _ p ⟨k, rfl⟩
        exact abs_le.mp (hv_bdd (ψ k) p.1)
      · have h_ue : UniformEquicontinuous (fun k (p : Km) ↦ seq_b k p) := by
          rw [Metric.uniformEquicontinuous_iff] at hv_eq ⊢
          intro ε hε
          obtain ⟨δ, hδ0, hδ⟩ := hv_eq ε hε
          exact ⟨δ, hδ0, fun p q hpq k ↦ hδ p.1 q.1 hpq (ψ k)⟩
        intro p U hU
        filter_upwards [h_ue.equicontinuous p U hU] with q hq ⟨_, k, rfl⟩
        exact hq k
    obtain ⟨f_lim, _, ψ', hψ'_mono, hψ'_lim⟩ :=
      hcomp.tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
    exact ⟨ψ', hψ'_mono, f_lim, hψ'_lim⟩
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      let ex := hstep m prev.1 prev.2
      ⟨prev.1 ∘ ex.choose, prev.2.comp ex.choose_spec.1⟩
  have h_nested : ∀ m j : ℕ, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (tower (m + j)).1 = (tower m).1 ∘ θ := by
    intro m j
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨θ, hθ_mono, hθ_eq⟩ := ih
      have h_assoc : m + (j + 1) = m + j + 1 := by omega
      refine ⟨θ ∘ (hstep (m + j) (tower (m + j)).1 (tower (m + j)).2).choose,
        hθ_mono.comp (hstep (m + j) (tower (m + j)).1 (tower (m + j)).2).choose_spec.1, ?_⟩
      rw [h_assoc]
      ext k
      exact congrFun hθ_eq ((hstep (m + j) (tower (m + j)).1 (tower (m + j)).2).choose k)
  let φ : ℕ → ℕ := fun k ↦ (tower (k + 1)).1 k
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨θ, hθ_mono, hθ_eq⟩ := h_nested (a + 1) (b - a)
    have hidx : (a + 1) + (b - a) = b + 1 := by omega
    have hval_b : φ b = (tower (a + 1)).1 (θ b) := by
      dsimp only [φ]
      rw [← hidx, hθ_eq, Function.comp_apply]
    have hlt_b : a < θ b := lt_of_lt_of_le hab (hθ_mono.id_le b)
    rw [hval_b]
    exact (tower (a + 1)).2 hlt_b
  have h_cauchy_Km : ∀ m : ℕ, UniformCauchySeqOn (fun k ↦ v_seq (φ k)) atTop
      (Metric.closedBall (0 : P) ((m : ℝ) + 1)) := by
    intro m
    let Km := Metric.closedBall (0 : P) ((m : ℝ) + 1)
    have : CompactSpace Km := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
    let ex := hstep m (tower m).1 (tower m).2
    let ψ_m : ℕ → ℕ := (tower m).1 ∘ ex.choose
    obtain ⟨f_lim, h_lim_m⟩ := ex.choose_spec.2
    have h_cauchy_ψ : UniformCauchySeqOn (fun k ↦ v_seq (ψ_m k)) atTop Km := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_lim_m (ε / 2) (half_pos hε)
      refine ⟨N, fun a ha b hb p hp ↦ ?_⟩
      let pt : Km := ⟨p, hp⟩
      have hd1 : dist (v_seq (ψ_m a) p) (f_lim pt) < ε / 2 :=
        (BoundedContinuousFunction.dist_coe_le_dist pt).trans_lt (hN a ha)
      have hd2 : dist (v_seq (ψ_m b) p) (f_lim pt) < ε / 2 :=
        (BoundedContinuousFunction.dist_coe_le_dist pt).trans_lt (hN b hb)
      calc dist (v_seq (ψ_m a) p) (v_seq (ψ_m b) p)
          ≤ dist (v_seq (ψ_m a) p) (f_lim pt) +
              dist (v_seq (ψ_m b) p) (f_lim pt) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
        _ = ε := add_halves ε
    rw [Metric.uniformCauchySeqOn_iff] at h_cauchy_ψ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy_ψ ε hε
    refine ⟨max N m, fun a ha b hb p hp ↦ ?_⟩
    have ha_m : m ≤ a := le_of_max_le_right ha
    have hb_m : m ≤ b := le_of_max_le_right hb
    obtain ⟨θa, hθa_mono, hθa_eq⟩ := h_nested (m + 1) (a - m)
    obtain ⟨θb, hθb_mono, hθb_eq⟩ := h_nested (m + 1) (b - m)
    have hidxa : (m + 1) + (a - m) = a + 1 := by omega
    have hidxb : (m + 1) + (b - m) = b + 1 := by omega
    have hφa : φ a = ψ_m (θa a) := by
      dsimp only [φ, ψ_m]
      rw [← hidxa, hθa_eq]
      rfl
    have hφb : φ b = ψ_m (θb b) := by
      dsimp only [φ, ψ_m]
      rw [← hidxb, hθb_eq]
      rfl
    have hNa : N ≤ θa a := (le_of_max_le_left ha).trans (hθa_mono.id_le a)
    have hNb : N ≤ θb b := (le_of_max_le_left hb).trans (hθb_mono.id_le b)
    rw [hφa, hφb]
    exact hN (θa a) hNa (θb b) hNb p hp
  have h_pt_cauchy : ∀ p : P, CauchySeq (fun k ↦ v_seq (φ k) p) := by
    intro p
    obtain ⟨m, hm⟩ := exists_nat_gt ‖p‖
    have hp_mem : p ∈ Metric.closedBall (0 : P) ((m : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    exact (h_cauchy_Km m).cauchySeq hp_mem
  let v_lim : P → ℝ := fun p ↦ limUnder atTop (fun k ↦ v_seq (φ k) p)
  have hv_lim_tendsto : ∀ p : P, Tendsto (fun k ↦ v_seq (φ k) p) atTop (nhds (v_lim p)) :=
    fun p ↦ (h_pt_cauchy p).tendsto_limUnder
  have hv_lim_unif_Km : ∀ m : ℕ,
      TendstoUniformlyOn (fun k ↦ v_seq (φ k)) v_lim atTop
        (Metric.closedBall (0 : P) ((m : ℝ) + 1)) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (h_cauchy_Km m) (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun k hk p hp ↦ ?_⟩
    have hlim_dist : dist (v_lim p) (v_seq (φ k) p) ≤ ε / 2 :=
      le_of_tendsto ((hv_lim_tendsto p).dist tendsto_const_nhds)
        (eventually_atTop.mpr ⟨N, fun j hj ↦ (hN j hj k hk p hp).le⟩)
    exact hlim_dist.trans_lt (half_lt_self hε)
  have hv_lim_cont : Continuous v_lim := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨m, hm⟩ := exists_nat_gt ‖p‖
    have hnhds : Metric.closedBall (0 : P) ((m : ℝ) + 1) ∈ nhds p := by
      refine Metric.closedBall_mem_nhds_of_mem ?_
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have h_on := (hv_lim_unif_Km m).continuousOn
      (Filter.Eventually.of_forall fun k ↦ (hv_cont (φ k)).continuousOn).frequently
    exact h_on.continuousAt hnhds
  have hv_lim_bdd : ∀ p : P, |v_lim p| ≤ M := by
    intro p
    exact abs_le.mpr (isClosed_Icc.mem_of_tendsto (hv_lim_tendsto p)
      (Filter.Eventually.of_forall fun k ↦ abs_le.mp (hv_bdd (φ k) p)))
  refine ⟨φ, v_lim, hφ_mono, hv_lim_cont, hv_lim_bdd, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  · obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have hK_sub : K ⊆ Metric.closedBall (0 : P) ((m : ℝ) + 1) := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpR : ‖p‖ ≤ R := by simpa using hR p hp
      linarith
    exact (hv_lim_unif_Km m).mono hK_sub

/-! ### Integrability and Dominated Convergence on $B_1(0)$ -/

theorem integrableOn_fractionalHeatIntegrand_ball {n : ℕ} {s β r M C₁ C₂ : ℝ}
    (hs0 : 0 < s) (hsβ : s < β) (hr0 : 0 < r) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), |u y τ| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hu_loc : ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
      ‖z‖ < r → 0 < σ → σ < r ^ 2 →
      |u x t - u x (t - σ)| ≤ C₁ * σ ^ β ∧
      |2 * u x (t - σ) - u (x - z) (t - σ) - u (x + z) (t - σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) :
    IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
  have hM0 : 0 ≤ M := (abs_nonneg (u x t)).trans (hu_bdd x t)
  have hslice : ∀ τ < t, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    have ha : 0 < 1 / (4 * (t - τ)) := by positivity
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * M / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) :=
      (integrable_gaussian_euclidean n ha x).const_mul _
    have hu_sl : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y τ) :=
      hu_meas.comp (measurable_id.prodMk measurable_const)
    simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
    refine hdom.mono' (((measurable_const.sub hu_sl).mul
      ((Real.measurable_exp.comp
        (((measurable_const.sub measurable_id).norm.pow_const 2).neg.mul
          (measurable_const (a := (4 * (t - τ))⁻¹)))).mul_const
        ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.rpow_pos_of_pos hdt _)))]
    have hdiff : |u x t - u y τ| ≤ 2 * M := by
      calc |u x t - u y τ| ≤ |u x t| + |u y τ| := abs_sub _ _
        _ ≤ M + M := add_le_add (hu_bdd x t) (hu_bdd y τ)
        _ = 2 * M := by ring
    calc |u x t - u y τ| * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) *
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹)
        ≤ (2 * M) * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) *
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (2 * M / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
          simp only [div_eq_mul_inv]; ring_nf
  have hsplit : Set.Iio t = Set.Iic (t - r ^ 2) ∪ Set.Ioo (t - r ^ 2) t := by
    ext τ; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    rcases le_or_gt τ (t - r ^ 2) with h1 | h1
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by linarith [sq_pos_of_pos hr0]⟩
    · exact ⟨fun h2 ↦ Or.inr ⟨h1, h2⟩, fun h ↦ by rcases h with h | ⟨_, h2⟩ <;> linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hfar_prod := Integrable.const_mul
        (integrableOn_shifted_kernel_Ici (n := n) hs0 (sq_pos_of_pos hr0)) (2 * M)
    change Integrable _ (volume.restrict (Set.univ ×ˢ Set.Ici (r ^ 2))) at hfar_prod
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ, integrable_prod_iff'] at hfar_prod
    · have h_out := hfar_prod.2
      have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (r ^ 2) = Set.Iic (t - r ^ 2) := by
        ext τ; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
      rw [← hpre]
      have hint_pre := ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
        (Homeomorph.subLeft t).measurableEmbedding).mpr h_out
      refine hint_pre.mono' ?_ ?_
      · have hker_m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            (u x t - u p.2 p.1) * fractionalHeatKernel n s x t p.2 p.1) := by
          simp_rw [fractionalHeatKernel_def]
          exact ((measurable_const.sub (hu_meas.comp (measurable_snd.prodMk measurable_fst))).mul
            ((Real.measurable_exp.comp
              (((measurable_const.sub measurable_snd).norm.pow_const 2).neg.div
                (measurable_const.mul (measurable_const.sub measurable_fst)))).div
              ((measurable_const.sub measurable_fst).pow_const
                ((n : ℝ) / 2 + 1 + s))))
        exact (hker_m.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
          |>.restrict
      · filter_upwards [ae_restrict_mem
          ((measurableSet_Ici.preimage (measurable_const.sub measurable_id)))] with τ hτ
        simp only [mem_preimage, mem_Ici] at hτ
        have hτ_lt : τ < t := by linarith [sq_pos_of_pos hr0]
        calc |∫ y : EuclideanSpace ℝ (Fin n),
                (u x t - u y τ) * fractionalHeatKernel n s x t y τ|
            ≤ ∫ y : EuclideanSpace ℝ (Fin n),
                ‖(u x t - u y τ) * fractionalHeatKernel n s x t y τ‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ y : EuclideanSpace ℝ (Fin n),
                (2 * M) * (Real.exp (-‖(y, t - τ).1‖ ^ 2 / (4 * (y, t - τ).2)) /
                  (y, t - τ).2 ^ ((n : ℝ) / 2 + 1 + s)) := by
              have hmp := (Measure.measurePreserving_sub_left volume x).integral_comp
                (Homeomorph.subLeft x).measurableEmbedding
                (fun z : EuclideanSpace ℝ (Fin n) ↦
                  ‖(u x t - u (x - z) τ) * fractionalHeatKernel n s x t (x - z) τ‖)
              simp only [sub_sub_cancel] at hmp
              rw [hmp]
              refine integral_mono ?_ ?_ fun z ↦ ?_
              · exact ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
                  (Homeomorph.subLeft x).measurableEmbedding).mpr (hslice τ hτ_lt).norm
              · have ha : 0 < 1 / (4 * (t - τ)) := by positivity
                have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
                    (2 * M) * (Real.exp (-‖(z, t - τ).1‖ ^ 2 / (4 * (z, t - τ).2)) /
                      (z, t - τ).2 ^ ((n : ℝ) / 2 + 1 + s))) =
                    fun z ↦ (2 * M / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
                      Real.exp
                        (-(1 / (4 * (t - τ))) * ‖(0 : EuclideanSpace ℝ (Fin n)) - z‖ ^ 2) := by
                  ext z; simp only [zero_sub, norm_neg, div_eq_mul_inv]; ring_nf
                rw [heq]; exact (integrable_gaussian_euclidean n ha 0).const_mul _
              · simp only [fractionalHeatKernel_def, sub_sub_cancel, Real.norm_eq_abs, abs_mul]
                have hdiff : |u x t - u (x - z) τ| ≤ 2 * M := by
                  calc |u x t - u (x - z) τ| ≤ |u x t| + |u (x - z) τ| := abs_sub _ _
                    _ ≤ M + M := add_le_add (hu_bdd x t) (hu_bdd (x - z) τ)
                    _ = 2 * M := by ring
                have hk_eq : Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
                    fractionalHeatKernel n s x t (x - z) τ := by
                  simp [fractionalHeatKernel_def]
                rw [hk_eq, abs_of_pos (fractionalHeatKernel_pos n s x (x - z) hτ_lt)]
                exact mul_le_mul_of_nonneg_right hdiff
                  (fractionalHeatKernel_pos n s x (x - z) hτ_lt).le
          _ = ((fun y : ℝ ↦ ∫ z : EuclideanSpace ℝ (Fin n),
                  ‖(2 * M) * (Real.exp (-‖(z, y).1‖ ^ 2 / (4 * (z, y).2)) /
                    (z, y).2 ^ ((n : ℝ) / 2 + 1 + s))‖) ∘ fun t_1 : ℝ ↦ t - t_1) τ := by
              simp only [Function.comp_apply]
              refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
              exact (Real.norm_of_nonneg (by positivity)).symm
    · simp only [div_eq_mul_inv]
      have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Real.exp (-‖x.1‖ ^ 2 * (4 * x.2)⁻¹)) :=
        Real.measurable_exp.comp
          ((measurable_fst.norm.pow_const 2).neg.mul (measurable_snd.const_mul 4).inv)
      have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (x.2 ^ ((n : ℝ) * 2⁻¹ + 1 + s))⁻¹) :=
        (measurable_snd.pow_const ((n : ℝ) * 2⁻¹ + 1 + s)).inv
      exact ((hm1.mul hm2).const_mul (2 * M)).aestronglyMeasurable
  · let C₂' : ℝ := max C₂ (4 * M / r ^ (2 * β))
    have hC₂'0 : 0 ≤ C₂' := le_max_of_le_left hC₂0
    let Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
      ((u x t - u x (t - p.2)) +
        (1 / 2 : ℝ) * (2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2))) *
      (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
    have h_near_int := integrableOn_symm_shifted_near (n := n) hs0 hsβ hr0 hC₁0 hC₂'0
    have hpre_t : (fun σ : ℝ ↦ t - σ) ⁻¹' Set.Ioo (t - r ^ 2) t = Set.Ioo (0 : ℝ) (r ^ 2) := by
      ext σ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [← (Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
      (Homeomorph.subLeft t).measurableEmbedding, hpre_t]
    have h_congr : ∀ σ ∈ Set.Ioo (0 : ℝ) (r ^ 2),
        (∫ y : EuclideanSpace ℝ (Fin n),
          (u x t - u y (t - σ)) * fractionalHeatKernel n s x t y (t - σ)) =
        ∫ z : EuclideanSpace ℝ (Fin n), Φ (z, σ) := by
      intro σ hσ
      simpa [Φ, sub_sub_cancel] using
        spatialIntegral_symm_shift s x t (t - σ) (hslice (t - σ) (by linarith [hσ.1]))
    have h_Φ_int : IntegrableOn Φ
        ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioo (0 : ℝ) (r ^ 2)) := by
      have hΦ_m : Measurable Φ := by
        have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u x (t - p.2)) :=
          hu_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_snd))
        have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u (x - p.1) (t - p.2)) :=
          hu_meas.comp
            ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
        have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ u (x + p.1) (t - p.2)) :=
          hu_meas.comp
            ((measurable_const.add measurable_fst).prodMk (measurable_const.sub measurable_snd))
        have hker_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)) := by
          simp_rw [div_eq_mul_inv]
          exact (Real.measurable_exp.comp
            ((measurable_fst.norm.pow_const 2).neg.mul
              (measurable_inv.comp (measurable_const.mul
                (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
            (measurable_inv.comp
              ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
                ((n : ℝ) / 2 + 1 + s)))
        exact ((measurable_const.sub hm1).add
          (measurable_const.mul (((measurable_const.mul hm1).sub hm2).sub hm3))).mul hker_m
      refine h_near_int.mono' hΦ_m.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with p hp
      have hσ0 : 0 < p.2 := hp.2.1
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hσ0 _))]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rcases lt_or_ge ‖p.1‖ r with hzr | hzr
      · have hloc := hu_loc p.1 p.2 hzr hσ0 hp.2.2
        have hxx_b : |2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2)| ≤
            C₂' * ‖p.1‖ ^ (2 * β) :=
          hloc.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc |(u x t - u x (t - p.2)) +
                (1 / 2 : ℝ) * (2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2))|
            ≤ |u x t - u x (t - p.2)| +
                (1 / 2 : ℝ) *
                  |2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2)| := by
              calc _ ≤ |u x t - u x (t - p.2)| +
                      |(1 / 2 : ℝ) * (2 * u x (t - p.2) - u (x - p.1) (t - p.2) -
                        u (x + p.1) (t - p.2))| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          _ ≤ C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β)) :=
              add_le_add hloc.1 (mul_le_mul_of_nonneg_left hxx_b (by positivity))
      · have hr_pow : r ^ (2 * β) ≤ ‖p.1‖ ^ (2 * β) :=
          Real.rpow_le_rpow hr0.le hzr (mul_nonneg zero_le_two (lt_trans hs0 hsβ).le)
        have hr_ne : r ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
        have h_2m : |(u x t - u x (t - p.2)) +
              (1 / 2 : ℝ) * (2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2))| ≤
            2 * M := by
          have h1 := abs_sub (u x t - (1 / 2 : ℝ) * u (x - p.1) (t - p.2))
            ((1 / 2 : ℝ) * u (x + p.1) (t - p.2))
          have h2 := abs_sub (u x t) ((1 / 2 : ℝ) * u (x - p.1) (t - p.2))
          have h3 : (u x t - u x (t - p.2)) +
              (1 / 2 : ℝ) * (2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2)) =
              (u x t - (1 / 2 : ℝ) * u (x - p.1) (t - p.2)) -
                (1 / 2 : ℝ) * u (x + p.1) (t - p.2) := by ring
          rw [h3]
          simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h1 h2
          linarith [hu_bdd x t, hu_bdd (x - p.1) (t - p.2), hu_bdd (x + p.1) (t - p.2)]
        calc |(u x t - u x (t - p.2)) +
                (1 / 2 : ℝ) * (2 * u x (t - p.2) - u (x - p.1) (t - p.2) - u (x + p.1) (t - p.2))|
            ≤ 2 * M := h_2m
          _ = (1 / 2 : ℝ) * ((4 * M / r ^ (2 * β)) * r ^ (2 * β)) := by field_simp; ring
          _ ≤ (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (le_max_right _ _) hr_pow (Real.rpow_nonneg hr0.le _) hC₂'0)
                (by positivity)
          _ ≤ C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂' * ‖p.1‖ ^ (2 * β)) := by
              linarith [mul_nonneg hC₁0 (Real.rpow_nonneg hσ0.le β)]
    change Integrable Φ
      (volume.restrict ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioo (0 : ℝ) (r ^ 2)))
      at h_Φ_int
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h_Φ_int
    exact IntegrableOn.congr_fun (Integrable.integral_prod_right h_Φ_int)
      (fun σ hσ ↦ (h_congr σ hσ).symm) measurableSet_Ioo

theorem fractionalHeatOp_tendsto_ball {n : ℕ} {s β r M C₁ C₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsβ : s < β) (hr0 : 0 < r)
    (hM0 : 0 ≤ M) (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    {v_seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {v_lim : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cont : ∀ k : ℕ, Continuous (v_seq k))
    (hv_lim_cont : Continuous v_lim)
    (hv_bdd : ∀ k p, |v_seq k p| ≤ M)
    (hv_lim_bdd : ∀ p, |v_lim p| ≤ M)
    (hv_unif : ∀ K : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsCompact K →
      TendstoUniformlyOn v_seq v_lim atTop K)
    {x_seq : ℕ → EuclideanSpace ℝ (Fin n)} {t_seq : ℕ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (t₀ : ℝ)
    (hx_lim : Tendsto x_seq atTop (nhds x₀))
    (ht_lim : Tendsto t_seq atTop (nhds t₀))
    (hv_loc : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
      ‖z‖ < r → 0 < σ → σ < r ^ 2 →
      |v_seq k (x_seq k, t_seq k) - v_seq k (x_seq k, t_seq k - σ)| ≤ C₁ * σ ^ β ∧
      |2 * v_seq k (x_seq k, t_seq k - σ) - v_seq k (x_seq k - z, t_seq k - σ) -
        v_seq k (x_seq k + z, t_seq k - σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) :
    let u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      by classical exact fun k x t ↦
        if x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then v_seq k (x, t) else 0
    let u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      by classical exact fun x t ↦
        if x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then v_lim (x, t) else 0
    Tendsto (fun k ↦ fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k)) atTop
      (nhds (fractionalHeatOp n s u_lim x₀ t₀)) := by
  classical
  intro u_seq u_lim
  have hx₀_norm : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  let δ : ℝ := (1 - ‖x₀‖) / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  let r' : ℝ := min r δ
  have hr'0 : 0 < r' := lt_min hr0 hδ0
  have hev_x : ∀ᶠ k in atTop, dist (x_seq k) x₀ < δ :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hx_lim δ hδ0)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_x
  let α : ℝ := (n : ℝ) / 2 + 1 + s
  have hα0 : 0 < α := by dsimp only [α]; positivity
  -- Tail time-integrability of exp(-δ^2 / (4σ)) / σ^α on (0, ∞)
  have h_tail_int : IntegrableOn
      (fun σ : ℝ ↦ Real.exp (-δ ^ 2 / (4 * σ)) / σ ^ α) (Set.Ioi (0 : ℝ)) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici 1 := by
      ext σ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      rcases lt_or_ge σ 1 with h1 | h1
      · exact ⟨fun h0 ↦ Or.inl ⟨h0, h1⟩, fun h ↦ by rcases h with ⟨h0, _⟩ | h2 <;> linarith⟩
      · exact ⟨fun _ ↦ Or.inr h1, fun _ ↦ by linarith⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · obtain ⟨C_abs, hC_abs0, hC_abs⟩ := rpow_mul_exp_neg_le hα0
      let K_near : ℝ := (4 / δ ^ 2) ^ α * C_abs
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := K_near)).mono' ?_ ?_
      · exact ((Real.measurable_exp.comp
          ((measurable_const (a := -δ ^ 2)).div
            (measurable_const.mul measurable_id))).div
          (measurable_id.pow_const α)).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        have hσ0 : 0 < σ := hσ.1
        rw [Real.norm_eq_abs,
          abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hσ0 _))]
        let a : ℝ := δ ^ 2 / (4 * σ)
        have ha0 : 0 < a := by dsimp only [a]; positivity
        have h_eq : Real.exp (-δ ^ 2 / (4 * σ)) / σ ^ α =
            (4 / δ ^ 2) ^ α * (a ^ α * Real.exp (-a)) := by
          have hσ_eq : σ⁻¹ = (4 / δ ^ 2) * a := by
            dsimp only [a]; field_simp [hδ0.ne', hσ0.ne']
          have hneg : -δ ^ 2 / (4 * σ) = -a := by dsimp only [a]; ring
          rw [div_eq_mul_inv, ← Real.inv_rpow hσ0.le, hσ_eq,
            Real.mul_rpow (by positivity) ha0.le, hneg]
          ring
        rw [h_eq]
        have hexp1 : Real.exp (-a / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc (4 / δ ^ 2) ^ α * (a ^ α * Real.exp (-a))
            ≤ (4 / δ ^ 2) ^ α * (C_abs * Real.exp (-a / 2)) :=
              mul_le_mul_of_nonneg_left (hC_abs ha0.le) (by positivity)
          _ ≤ (4 / δ ^ 2) ^ α * (C_abs * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 hC_abs0.le) (by positivity)
          _ = K_near := by dsimp only [K_near]; ring
    · have hpow_int : IntegrableOn (fun σ : ℝ ↦ σ ^ (-α)) (Set.Ici 1) :=
        (integrableOn_Ioi_rpow_of_lt
          (by dsimp only [α]; linarith [hs0, Nat.cast_nonneg (α := ℝ) n]) zero_lt_one).congr_set_ae
          Ioi_ae_eq_Ici.symm
      refine hpow_int.mono' ?_ ?_
      · exact ((Real.measurable_exp.comp
          ((measurable_const (a := -δ ^ 2)).div
            (measurable_const.mul measurable_id))).div
          (measurable_id.pow_const α)).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with σ hσ
        have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
        rw [Real.norm_eq_abs,
          abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hσ0 _))]
        have hexp1 : Real.exp (-δ ^ 2 / (4 * σ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg δ)) (by positivity))
        rw [div_eq_mul_inv, ← Real.rpow_neg hσ0.le]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hσ0.le _) hexp1
  let I_tail : ℝ := ∫ σ in Set.Ioi (0 : ℝ), Real.exp (-δ ^ 2 / (4 * σ)) / σ ^ α
  have hI_tail0 : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_Ioi fun σ hσ ↦
      div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hσ.le _)
  -- Nested boundary annuli A_m = B_1(0) \ closedBall 0 (ρ_seq m) shrinking to ∅
  let ρ_seq : ℕ → ℝ := fun m ↦ 1 - (2 * δ) / ((m : ℝ) + 2)
  let A_seq : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ Metric.ball 0 1 \ Metric.closedBall 0 (ρ_seq m)
  have hA_meas : ∀ m : ℕ, MeasurableSet (A_seq m) :=
    fun _ ↦ Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hA_anti : Antitone A_seq := by
    intro a b hab y hy
    refine ⟨hy.1, fun hyb ↦ hy.2 ?_⟩
    have hρ_le : ρ_seq a ≤ ρ_seq b := by
      dsimp only [ρ_seq]
      have hden : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
      have hdiv : (2 * δ) / ((b : ℝ) + 2) ≤ (2 * δ) / ((a : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) hden hle
      linarith
    exact Metric.closedBall_subset_closedBall hρ_le hyb
  have hA_fin : volume (A_seq 0) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hA_inter : (⋂ i, A_seq i) = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A_seq, Set.mem_sdiff,
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_and, not_le]
    by_cases hy1 : ‖y‖ < 1
    · have hpos : 0 < 1 - ‖y‖ := sub_pos.mpr hy1
      obtain ⟨m, hm⟩ := exists_nat_gt ((2 * δ) / (1 - ‖y‖))
      refine ⟨m, fun _ ↦ ?_⟩
      dsimp only [ρ_seq]
      have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlt : (2 * δ) / ((m : ℝ) + 2) < 1 - ‖y‖ := by
        rw [div_lt_iff₀ hden]
        have h1 := (div_lt_iff₀ hpos).mp hm
        nlinarith
      linarith
    · exact ⟨0, fun h ↦ absurd h hy1⟩
  have hA_vol_tendsto : Tendsto (fun m ↦ volume.real (A_seq m)) atTop (nhds 0) := by
    have h1 :=
      tendsto_measure_iInter_atTop (fun m ↦ (hA_meas m).nullMeasurableSet) hA_anti ⟨0, hA_fin⟩
    rw [hA_inter, measure_empty] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  -- Main ε-3 argument via smooth radial bump cutoff b_ρ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_shell : ℝ := fractionalHeatConst n s * (2 * M * I_tail)
  have hC_shell0 : 0 ≤ C_shell := mul_nonneg (fractionalHeatConst_pos n hs0 hs1).le (by positivity)
  have h_ev_m : ∀ᶠ m in atTop, C_shell * volume.real (A_seq m) < ε / 4 := by
    have hlim : Tendsto (fun m ↦ C_shell * volume.real (A_seq m)) atTop (nhds 0) := by
      simpa using hA_vol_tendsto.const_mul C_shell
    exact (eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity))).mono
      fun m hm ↦ by
        dsimp only [Measure.real] at hm ⊢
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_shell0 ENNReal.toReal_nonneg)]
          at hm
        exact hm
  obtain ⟨m_shell, hm_shell⟩ := eventually_atTop.mp h_ev_m
  have h_shell_small : C_shell * volume.real (A_seq m_shell) < ε / 4 := hm_shell m_shell le_rfl
  let ρ : ℝ := ρ_seq m_shell
  have hρ_gt : ‖x₀‖ + 2 * δ < ρ := by
    dsimp only [ρ, ρ_seq]
    have hden : (2 : ℝ) ≤ (m_shell : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m_shell]
    have hdiv : (2 * δ) / ((m_shell : ℝ) + 2) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    dsimp only [δ] at hdiv ⊢
    linarith
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ, ρ_seq]
    have hpos : 0 < (2 * δ) / ((m_shell : ℝ) + 2) := by positivity
    linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (by positivity) hρ_gt
  let b_ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := ρ
      rOut := (1 + ρ) / 2
      rIn_pos := hρ_pos
      rIn_lt_rOut := by linarith }
  have hb_nonneg : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ b_ρ y := fun _ ↦ b_ρ.nonneg
  have hb_le1 : ∀ y : EuclideanSpace ℝ (Fin n), b_ρ y ≤ 1 := fun _ ↦ b_ρ.le_one
  -- Tail bound between full ball-zero extension and smooth bump cutoff
  have h_cutoff_diff : ∀ (v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      Measurable v → (∀ p, |v p| ≤ M) →
      ∀ (x : EuclideanSpace ℝ (Fin n)), dist x x₀ < δ → ∀ (t : ℝ),
      (∀ (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
        ‖z‖ < r → 0 < σ → σ < r ^ 2 →
        |v (x, t) - v (x, t - σ)| ≤ C₁ * σ ^ β ∧
        |2 * v (x, t - σ) - v (x - z, t - σ) - v (x + z, t - σ)| ≤ C₂ * ‖z‖ ^ (2 * β)) →
      |fractionalHeatOp n s
          (fun y τ ↦ if y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then
            v (y, τ) else 0) x t -
        fractionalHeatOp n s (fun y τ ↦ b_ρ y * v (y, τ)) x t| ≤
          C_shell * volume.real (A_seq m_shell) := by
    intro v hv_m hv_b x hx t hv_pt
    let u_full : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y τ ↦ if y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then
        v (y, τ) else 0
    let w_cut : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ b_ρ y * v (y, τ)
    have hdx_lt : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hx
    have hx_rho : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
      linarith
    have hx_b1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hx_rho).trans_lt hρ_lt
    have hbx1 : b_ρ x = 1 := b_ρ.one_of_mem_closedBall hx_rho
    have h_ux_eq : u_full x t = w_cut x t := by
      dsimp only [u_full, w_cut]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_b1 h, hbx1, one_mul]
    have h_diff_pt : ∀ y τ,
        (u_full x t - u_full y τ) - (w_cut x t - w_cut y τ) = w_cut y τ - u_full y τ := by
      intro y τ; rw [h_ux_eq]; ring
    have h_diff_supp : ∀ y τ, y ∉ A_seq m_shell → w_cut y τ - u_full y τ = 0 := by
      intro y τ hy
      simp only [A_seq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_and, not_le] at hy
      by_cases hy1 : ‖y‖ < 1
      · have hy_rho : ‖y‖ ≤ ρ := le_of_not_gt (hy hy1)
        have hby : b_ρ y = 1 :=
          b_ρ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hy_rho)
        dsimp only [w_cut, u_full]
        have hy1' : ‖y‖ < 1 := hy1
        simp [hy1', hby]
      · push Not at hy1
        have hby : b_ρ y = 0 := by
          refine b_ρ.zero_of_le_dist ?_
          dsimp only [b_ρ]
          rw [dist_zero_right]
          linarith
        dsimp only [w_cut, u_full]
        have hy1' : ¬ ‖y‖ < 1 := not_lt.mpr hy1
        simp [hy1', hby]
    have h_diff_bound : ∀ y ∈ A_seq m_shell, ∀ τ, |w_cut y τ - u_full y τ| ≤ 2 * M := by
      intro y hy τ
      simp only [A_seq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_le] at hy
      dsimp only [w_cut, u_full]
      have hy1' : ‖y‖ < 1 := hy.1
      simp only [Metric.mem_ball, dist_zero_right, hy1', ↓reduceIte]
      have h1 : |b_ρ y * v (y, τ) - v (y, τ)| ≤ |b_ρ y * v (y, τ)| + |v (y, τ)| := abs_sub _ _
      rw [abs_mul, abs_of_nonneg (hb_nonneg y)] at h1
      have h2 : b_ρ y * |v (y, τ)| ≤ 1 * M :=
        mul_le_mul (hb_le1 y) (hv_b (y, τ)) (abs_nonneg _) zero_le_one
      linarith [hv_b (y, τ)]
    have hx_tri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
    have h_dist_ge : ∀ y ∈ A_seq m_shell, δ ≤ ‖x - y‖ := by
      intro y hy
      simp only [A_seq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_le] at hy
      have hy_gt : ρ < ‖y‖ := hy.2
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
    have h_nbhd : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r' →
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ∧
        x - z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ∧
        x + z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      intro z hz
      have hzd : ‖z‖ < δ := hz.trans_le (min_le_right _ _)
      refine ⟨hx_rho, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le _ _
        linarith
    have hu_full_m : Measurable (Function.uncurry u_full) :=
      Measurable.ite (Metric.isOpen_ball.measurableSet.preimage measurable_fst)
        hv_m measurable_const
    have hw_cut_m : Measurable (Function.uncurry w_cut) :=
      (b_ρ.continuous.measurable.comp measurable_fst).mul hv_m
    have hu_int : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (u_full x t - u_full y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
      refine integrableOn_fractionalHeatIntegrand_ball hs0 hsβ hr'0 hC₁0 hC₂0 hu_full_m
        (fun y τ ↦ by
          dsimp only [u_full]
          split_ifs
          · exact hv_b (y, τ)
          · simpa using hM0) x t fun z σ hz hσ0 hσ_lt ↦ ?_
      have hxr : ‖z‖ < r := hz.trans_le (min_le_left _ _)
      have hσr : σ < r ^ 2 := hσ_lt.trans_le (sq_le_sq.mpr
        (by rw [abs_of_pos hr'0, abs_of_pos hr0]; exact min_le_left _ _))
      obtain ⟨h0, h1, h2⟩ := h_nbhd z hz
      have hb0' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx_b1
      have hb1' : ‖x - z‖ < 1 := by
        have h1b : x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp h1).trans_lt hρ_lt
        simpa [Metric.mem_ball, dist_zero_right] using h1b
      have hb2' : ‖x + z‖ < 1 := by
        have h2b : x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp h2).trans_lt hρ_lt
        simpa [Metric.mem_ball, dist_zero_right] using h2b
      simpa [u_full, hb0', hb1', hb2'] using hv_pt z σ hxr hσ0 hσr
    have hw_int : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (w_cut x t - w_cut y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
      refine integrableOn_fractionalHeatIntegrand_ball hs0 hsβ hr'0 hC₁0 hC₂0 hw_cut_m
        (fun y τ ↦ by
          dsimp only [w_cut]
          rw [abs_mul, abs_of_nonneg (hb_nonneg y)]
          calc b_ρ y * |v (y, τ)| ≤ 1 * M :=
                mul_le_mul (hb_le1 y) (hv_b (y, τ)) (abs_nonneg _) zero_le_one
            _ = M := one_mul M) x t fun z σ hz hσ0 hσ_lt ↦ ?_
      have hxr : ‖z‖ < r := hz.trans_le (min_le_left _ _)
      have hσr : σ < r ^ 2 := hσ_lt.trans_le (sq_le_sq.mpr
        (by rw [abs_of_pos hr'0, abs_of_pos hr0]; exact min_le_left _ _))
      obtain ⟨h0, h1, h2⟩ := h_nbhd z hz
      have hb0 : b_ρ x = 1 := b_ρ.one_of_mem_closedBall h0
      have hb1 : b_ρ (x - z) = 1 := b_ρ.one_of_mem_closedBall h1
      have hb2 : b_ρ (x + z) = 1 := b_ρ.one_of_mem_closedBall h2
      simpa [w_cut, hb0, hb1, hb2] using hv_pt z σ hxr hσ0 hσr
    have h_slice_int : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        Measurable (Function.uncurry g) → (∀ y τ, |g y τ| ≤ M) →
        ∀ τ < t, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (g x t - g y τ) * fractionalHeatKernel n s x t y τ) := by
      intro g hg_m hg_b τ hτ
      have hdt : 0 < t - τ := sub_pos.mpr hτ
      have ha : 0 < 1 / (4 * (t - τ)) := by positivity
      have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (2 * M / (t - τ) ^ α) * Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) :=
        (integrable_gaussian_euclidean n ha x).const_mul _
      have hg_sl : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ g y τ) :=
        hg_m.comp (measurable_id.prodMk measurable_const)
      simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
      refine hdom.mono' (((measurable_const.sub hg_sl).mul
        ((Real.measurable_exp.comp
          (((measurable_const.sub measurable_id).norm.pow_const 2).neg.mul
            (measurable_const (a := (4 * (t - τ))⁻¹)))).mul_const
          ((t - τ) ^ α)⁻¹)).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.rpow_pos_of_pos hdt _)))]
      have hdiff : |g x t - g y τ| ≤ 2 * M := by
        calc |g x t - g y τ| ≤ |g x t| + |g y τ| := abs_sub _ _
          _ ≤ M + M := add_le_add (hg_b x t) (hg_b y τ)
          _ = 2 * M := by ring
      calc |g x t - g y τ| * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) * ((t - τ) ^ α)⁻¹)
          ≤ (2 * M) * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) * ((t - τ) ^ α)⁻¹) :=
            mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = (2 * M / (t - τ) ^ α) * Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
            simp only [div_eq_mul_inv]; ring_nf
    have h_inner_bound : ∀ τ ∈ Set.Iio t,
        ‖(∫ y : EuclideanSpace ℝ (Fin n),
            (u_full x t - u_full y τ) * fractionalHeatKernel n s x t y τ) -
          (∫ y : EuclideanSpace ℝ (Fin n),
            (w_cut x t - w_cut y τ) * fractionalHeatKernel n s x t y τ)‖ ≤
          (2 * M * volume.real (A_seq m_shell)) *
            (Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α) := by
      intro τ hτ
      simp only [mem_Iio] at hτ
      have hdt : 0 < t - τ := sub_pos.mpr hτ
      have hsu := h_slice_int u_full hu_full_m
        (fun y τ' ↦ by
          dsimp only [u_full]
          split_ifs
          · exact hv_b (y, τ')
          · simpa using hM0) τ hτ
      have hsw := h_slice_int w_cut hw_cut_m
        (fun y τ' ↦ by
          dsimp only [w_cut]; rw [abs_mul, abs_of_nonneg (hb_nonneg y)]
          exact
            (mul_le_mul (hb_le1 y) (hv_b (y, τ')) (abs_nonneg _) zero_le_one).trans_eq (one_mul M))
        τ hτ
      rw [← integral_sub hsu hsw]
      have heq_int : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (u_full x t - u_full y τ) * fractionalHeatKernel n s x t y τ -
          (w_cut x t - w_cut y τ) * fractionalHeatKernel n s x t y τ) =
          fun y ↦ (w_cut y τ - u_full y τ) * fractionalHeatKernel n s x t y τ := by
        ext y; rw [← sub_mul, h_diff_pt]
      rw [heq_int]
      have hsupp : ∀ y ∉ A_seq m_shell,
          (w_cut y τ - u_full y τ) * fractionalHeatKernel n s x t y τ = 0 := by
        intro y hy; rw [h_diff_supp y τ hy, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have h_pt_bound : ∀ y ∈ A_seq m_shell,
          ‖(w_cut y τ - u_full y τ) * fractionalHeatKernel n s x t y τ‖ ≤
            (2 * M) * (Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α) := by
        intro y hy
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (fractionalHeatKernel_pos n s x y hτ)]
        have hker_le : fractionalHeatKernel n s x t y τ ≤
            Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α := by
          rw [fractionalHeatKernel_def]
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hd_le := h_dist_ge y hy
          have hsq : δ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
          linarith
        exact mul_le_mul (h_diff_bound y hy τ) hker_le
          (fractionalHeatKernel_pos n s x y hτ).le (by positivity)
      have hfin_A : volume (A_seq m_shell) < ⊤ :=
        (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
      calc ‖∫ y in A_seq m_shell,
              (w_cut y τ - u_full y τ) * fractionalHeatKernel n s x t y τ‖
          ≤ ((2 * M) * (Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α)) *
              volume.real (A_seq m_shell) :=
            norm_setIntegral_le_of_norm_le_const hfin_A h_pt_bound
        _ = (2 * M * volume.real (A_seq m_shell)) *
              (Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α) := by ring
    rw [fractionalHeatOp_def, fractionalHeatOp_def, ← mul_sub, abs_mul,
      abs_of_pos (fractionalHeatConst_pos n hs0 hs1), ← integral_sub hu_int hw_int]
    dsimp only [C_shell]
    rw [mul_assoc (fractionalHeatConst n s)]
    refine mul_le_mul_of_nonneg_left ?_ (fractionalHeatConst_pos n hs0 hs1).le
    have hdom_t : IntegrableOn (fun τ : ℝ ↦
        (2 * M * volume.real (A_seq m_shell)) *
          (Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α)) (Set.Iio t) := by
      have hpre : (fun σ : ℝ ↦ t - σ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by
        ext τ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      rw [← hpre]
      exact ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
        (Homeomorph.subLeft t).measurableEmbedding).mpr (h_tail_int.const_mul _)
    calc |∫ τ in Set.Iio t,
            ((∫ y : EuclideanSpace ℝ (Fin n),
                (u_full x t - u_full y τ) * fractionalHeatKernel n s x t y τ) -
              (∫ y : EuclideanSpace ℝ (Fin n),
                (w_cut x t - w_cut y τ) * fractionalHeatKernel n s x t y τ))|
        ≤ ∫ τ in Set.Iio t,
            ‖(∫ y : EuclideanSpace ℝ (Fin n),
                (u_full x t - u_full y τ) * fractionalHeatKernel n s x t y τ) -
              (∫ y : EuclideanSpace ℝ (Fin n),
                (w_cut x t - w_cut y τ) * fractionalHeatKernel n s x t y τ)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Set.Iio t,
            (2 * M * volume.real (A_seq m_shell)) *
              (Real.exp (-δ ^ 2 / (4 * (t - τ))) / (t - τ) ^ α) :=
          setIntegral_mono_on (hu_int.sub hw_int).norm hdom_t measurableSet_Iio h_inner_bound
      _ = (2 * M * volume.real (A_seq m_shell)) * I_tail := by
          rw [integral_const_mul]
          congr 1
          have hpre : (fun σ : ℝ ↦ t - σ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by
            ext τ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
          rw [← hpre, ← (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
            (Homeomorph.subLeft t).measurableEmbedding]
          simp only [sub_sub_cancel]
          have hpre2 : (fun t_1 : ℝ ↦ t - t_1) ⁻¹' Set.Iio t = Set.Ioi (0 : ℝ) := by
            ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
          rw [hpre, hpre2]
      _ = 2 * M * I_tail * volume.real (A_seq m_shell) := by ring
  -- Local Hölder estimate inherited by v_lim at (x₀, t₀)
  have h_eval_lim : ∀ (y_seq : ℕ → EuclideanSpace ℝ (Fin n)) (τ_seq : ℕ → ℝ)
      (y₀ : EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ),
      Tendsto y_seq atTop (nhds y₀) → Tendsto τ_seq atTop (nhds τ₀) →
      Tendsto (fun k ↦ v_seq k (y_seq k, τ_seq k)) atTop (nhds (v_lim (y₀, τ₀))) := by
    intro y_seq τ_seq y₀ τ₀ hy_l hτ_l
    have hK_comp : IsCompact (Metric.closedBall (y₀, τ₀) 1) := isCompact_closedBall (y₀, τ₀) 1
    have h_ev : ∀ᶠ k in atTop, (y_seq k, τ_seq k) ∈ Metric.closedBall (y₀, τ₀) 1 :=
      (hy_l.prodMk_nhds hτ_l).eventually (Metric.closedBall_mem_nhds (y₀, τ₀) zero_lt_one)
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hv_unif _ hK_comp) (ε' / 2) (half_pos hε')
    have h2 := Metric.tendsto_atTop.mp
      (hv_lim_cont.continuousAt.tendsto.comp (hy_l.prodMk_nhds hτ_l)) (ε' / 2) (half_pos hε')
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h1
    obtain ⟨N₂, hN₂⟩ := h2
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp h_ev
    refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := le_of_max_le_left hk
    have hk2 : N₂ ≤ k := le_of_max_le_left (le_of_max_le_right hk)
    have hk3 : N₃ ≤ k := le_of_max_le_right (le_of_max_le_right hk)
    have hd1 : dist (v_seq k (y_seq k, τ_seq k)) (v_lim (y_seq k, τ_seq k)) < ε' / 2 := by
      rw [dist_comm]; exact hN₁ k hk1 (y_seq k, τ_seq k) (hN₃ k hk3)
    have hd2 : dist (v_lim (y_seq k, τ_seq k)) (v_lim (y₀, τ₀)) < ε' / 2 := hN₂ k hk2
    calc dist (v_seq k (y_seq k, τ_seq k)) (v_lim (y₀, τ₀))
        ≤ dist (v_seq k (y_seq k, τ_seq k)) (v_lim (y_seq k, τ_seq k)) +
            dist (v_lim (y_seq k, τ_seq k)) (v_lim (y₀, τ₀)) := dist_triangle _ _ _
      _ < ε' / 2 + ε' / 2 := add_lt_add hd1 hd2
      _ = ε' := add_halves ε'
  have hv_lim_pt : ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
      ‖z‖ < r → 0 < σ → σ < r ^ 2 →
      |v_lim (x₀, t₀) - v_lim (x₀, t₀ - σ)| ≤ C₁ * σ ^ β ∧
      |2 * v_lim (x₀, t₀ - σ) - v_lim (x₀ - z, t₀ - σ) - v_lim (x₀ + z, t₀ - σ)| ≤
        C₂ * ‖z‖ ^ (2 * β) := by
    intro z σ hzr hσ0 hσ_lt
    refine ⟨?_, ?_⟩
    · have h1 := h_eval_lim x_seq t_seq x₀ t₀ hx_lim ht_lim
      have h2 := h_eval_lim x_seq (fun k ↦ t_seq k - σ) x₀ (t₀ - σ) hx_lim (ht_lim.sub_const σ)
      exact le_of_tendsto' (h1.sub h2).abs fun k ↦ (hv_loc k z σ hzr hσ0 hσ_lt).1
    · have h1 := h_eval_lim x_seq (fun k ↦ t_seq k - σ) x₀ (t₀ - σ) hx_lim (ht_lim.sub_const σ)
      have h2 := h_eval_lim (fun k ↦ x_seq k - z) (fun k ↦ t_seq k - σ) (x₀ - z) (t₀ - σ)
        (hx_lim.sub_const z) (ht_lim.sub_const σ)
      have h3 := h_eval_lim (fun k ↦ x_seq k + z) (fun k ↦ t_seq k - σ) (x₀ + z) (t₀ - σ)
        (hx_lim.add_const z) (ht_lim.sub_const σ)
      exact le_of_tendsto' (((tendsto_const_nhds.mul h1).sub h2).sub h3).abs
        fun k ↦ (hv_loc k z σ hzr hσ0 hσ_lt).2
  -- Convergence of smooth bump-truncated sequence via fractionalHeatOp_tendsto_of_uniform_bound
  let w_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun k x t ↦ b_ρ x * v_seq k (x, t)
  let w_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ b_ρ x * v_lim (x, t)
  have h_w_shift : Tendsto
      (fun m ↦ fractionalHeatOp n s (w_seq (m + N₀)) (x_seq (m + N₀)) (t_seq (m + N₀)))
      atTop (nhds (fractionalHeatOp n s w_lim x₀ t₀)) := by
    refine fractionalHeatOp_tendsto_of_uniform_bound (n := n) hs0 hs1 hsβ hr'0 hM0 hC₁0 hC₂0
      (u_seq := fun m ↦ w_seq (m + N₀)) (u := w_lim)
      (x_seq := fun m ↦ x_seq (m + N₀)) (t_seq := fun m ↦ t_seq (m + N₀))
      (hx_lim.comp (tendsto_add_atTop_nat N₀)) (ht_lim.comp (tendsto_add_atTop_nat N₀))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (b_ρ.continuous.comp continuous_fst).mul hv_lim_cont
    · intro K hK
      have hv_unif_K := Metric.tendstoUniformlyOn_iff.mp (hv_unif K hK)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε' hε'
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hv_unif_K ε' hε')
      refine eventually_atTop.mpr ⟨N₁, fun m hm p hp ↦ ?_⟩
      have h1 := hN₁ (m + N₀) (by omega) p hp
      dsimp only [w_seq, w_lim, Function.uncurry, Function.uncurry_apply_pair]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hb_nonneg p.1)]
      calc b_ρ p.1 * |v_lim p - v_seq (m + N₀) p|
          ≤ 1 * dist (v_lim p) (v_seq (m + N₀) p) :=
            mul_le_mul (hb_le1 p.1) (le_of_eq (Real.dist_eq _ _).symm) (abs_nonneg _) zero_le_one
        _ < ε' := by linarith
    · intro m
      exact ((b_ρ.continuous.measurable.comp measurable_fst).mul
        (hv_cont (m + N₀)).measurable).aestronglyMeasurable
    · intro m τ
      exact (b_ρ.continuous.mul
        ((hv_cont (m + N₀)).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · intro m x
      exact (continuous_const.mul
        ((hv_cont (m + N₀)).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · intro m y τ
      dsimp only [w_seq]
      rw [abs_mul, abs_of_nonneg (hb_nonneg y)]
      exact (mul_le_mul (hb_le1 y) (hv_bdd (m + N₀) (y, τ)) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M)
    · intro y τ
      dsimp only [w_lim]
      rw [abs_mul, abs_of_nonneg (hb_nonneg y)]
      exact (mul_le_mul (hb_le1 y) (hv_lim_bdd (y, τ)) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M)
    · intro m z σ hz hσ0 hσ_lt
      have hxr : ‖z‖ < r := hz.trans_le (min_le_left _ _)
      have hxd : ‖z‖ < δ := hz.trans_le (min_le_right _ _)
      have hσr : σ < r ^ 2 := hσ_lt.trans_le (sq_le_sq.mpr
        (by rw [abs_of_pos hr'0, abs_of_pos hr0]; exact min_le_left _ _))
      have hd_m : ‖x_seq (m + N₀) - x₀‖ < δ := by
        simpa [dist_eq_norm] using hN₀ (m + N₀) (by omega)
      have hnorm_m : ‖x_seq (m + N₀)‖ ≤ ‖x_seq (m + N₀) - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (x_seq (m + N₀) - x₀) x₀
      have hb0 : b_ρ (x_seq (m + N₀)) = 1 := by
        refine b_ρ.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hb1 : b_ρ (x_seq (m + N₀) - z) = 1 := by
        refine b_ρ.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖x_seq (m + N₀) - z‖ ≤ ‖x_seq (m + N₀)‖ + ‖z‖ := norm_sub_le _ _
        linarith
      have hb2 : b_ρ (x_seq (m + N₀) + z) = 1 := by
        refine b_ρ.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖x_seq (m + N₀) + z‖ ≤ ‖x_seq (m + N₀)‖ + ‖z‖ := norm_add_le _ _
        linarith
      have hloc := hv_loc (m + N₀) z σ hxr hσ0 hσr
      simpa [w_seq, hb0, hb1, hb2] using hloc
  have h_w_lim : Tendsto
      (fun k ↦ fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k))
      atTop (nhds (fractionalHeatOp n s w_lim x₀ t₀)) :=
    (tendsto_add_atTop_iff_nat N₀).mp h_w_shift
  obtain ⟨N_w, hN_w⟩ := Metric.tendsto_atTop.mp h_w_lim (ε / 2) (half_pos hε)
  have h_tail_lim :
      |fractionalHeatOp n s u_lim x₀ t₀ - fractionalHeatOp n s w_lim x₀ t₀| ≤
        C_shell * volume.real (A_seq m_shell) :=
    h_cutoff_diff v_lim hv_lim_cont.measurable hv_lim_bdd x₀ (by simpa only [dist_self] using hδ0)
      t₀ hv_lim_pt
  refine ⟨max N₀ N_w, fun k hk ↦ ?_⟩
  have hk0 : N₀ ≤ k := le_of_max_le_left hk
  have hkw : N_w ≤ k := le_of_max_le_right hk
  have h_tail_k :
      |fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
        fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k)| ≤
          C_shell * volume.real (A_seq m_shell) :=
    h_cutoff_diff (v_seq k) (hv_cont k).measurable (hv_bdd k) (x_seq k) (hN₀ k hk0) (t_seq k)
      (hv_loc k)
  rw [Real.dist_eq]
  have htri : |fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
        fractionalHeatOp n s u_lim x₀ t₀| ≤
      |fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
        fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k)| +
      |fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k) -
        fractionalHeatOp n s w_lim x₀ t₀| +
      |fractionalHeatOp n s u_lim x₀ t₀ - fractionalHeatOp n s w_lim x₀ t₀| := by
    have h1 := abs_sub (fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
      fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k))
      (fractionalHeatOp n s u_lim x₀ t₀ - fractionalHeatOp n s w_lim x₀ t₀)
    have h2 := abs_sub ((fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
      fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k)) -
      (fractionalHeatOp n s u_lim x₀ t₀ - fractionalHeatOp n s w_lim x₀ t₀))
      (fractionalHeatOp n s w_lim x₀ t₀ - fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k))
    have heq : ((fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
        fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k)) -
        (fractionalHeatOp n s u_lim x₀ t₀ - fractionalHeatOp n s w_lim x₀ t₀)) -
        (fractionalHeatOp n s w_lim x₀ t₀ - fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k)) =
        fractionalHeatOp n s (u_seq k) (x_seq k) (t_seq k) -
        fractionalHeatOp n s u_lim x₀ t₀ := by ring
    rw [heq, abs_sub_comm (fractionalHeatOp n s w_lim x₀ t₀)] at h2
    linarith
  have hw_mid : |fractionalHeatOp n s (w_seq k) (x_seq k) (t_seq k) -
      fractionalHeatOp n s w_lim x₀ t₀| < ε / 2 := by
    simpa [Real.dist_eq] using hN_w k hkw
  linarith

/-! ### Reflection Kernel Bounds Near the Unit Sphere -/

/-- Distance bound between an interior point $x_m = (1 - r) x^0$ near $\partial B_1(0)$ and the
reflection of $y \in \{z \cdot x^0 < 1\}$ across the tangent hyperplane $\{z \cdot x^0 = 1\}$. -/
theorem boundary_reflect_dist_bound {n : ℕ}
    {x₀ xm : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ leftHalfSpace (-(-x₀)) 1) :
    ‖xm - reflectAcross (-(-x₀)) 1 y‖ ≤ 3 * ‖xm - y‖ + 2 * r := by
  have hν₀_neg : ‖-(-x₀)‖ = 1 := by simp [hx₀_norm]
  have hy_lt : inner ℝ y (-(-x₀)) < 1 := hy
  have hixm : inner ℝ xm (-(-x₀)) = 1 - r := by
    rw [hxm_def, neg_neg, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one]
  have h1 : 1 - inner ℝ y (-(-x₀)) ≤ ‖xm - y‖ + r := by
    have hcs : inner ℝ (xm - y) (-(-x₀)) ≤ ‖xm - y‖ := by
      simpa [hν₀_neg, hx₀_norm] using real_inner_le_norm (xm - y) (-(-x₀))
    rw [inner_sub_left, hixm] at hcs
    linarith
  have hdiff_refl : ‖y - reflectAcross (-(-x₀)) 1 y‖ = 2 * (1 - inner ℝ y (-(-x₀))) := by
    rw [norm_sub_reflectAcross_self hν₀_neg 1 y, abs_of_neg (sub_neg.mpr hy_lt)]
    ring
  have htri : ‖xm - reflectAcross (-(-x₀)) 1 y‖ ≤
      ‖xm - y‖ + ‖y - reflectAcross (-(-x₀)) 1 y‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (xm - y) (y - reflectAcross (-(-x₀)) 1 y)
  linarith

/-- Pointwise fractional heat kernel domination $G(x_m, 0; y, \tau) \le C G(x_m, 0; y^*, \tau)$
for $y \in B_{r/2}(x_m)$ and far past times $\tau \le -(r/2)^2$. -/
theorem boundary_kernel_dom_ball_far_t {n : ℕ} {s r : ℝ}
    (hr_pos : 0 < r) {x₀ xm : EuclideanSpace ℝ (Fin n)}
    (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ leftHalfSpace (-(-x₀)) 1)
    (hy_ball : y ∈ Metric.ball xm (r / 2)) {τ : ℝ} (hτ_far : τ ≤ -(r / 2) ^ 2) :
    fractionalHeatKernel n s xm 0 y τ ≤
      max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4)) *
        fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ := by
  set C_refl : ℝ := max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))
  have hC_refl_pos : 0 < C_refl := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hτ : τ < 0 := lt_of_le_of_lt hτ_far (neg_lt_zero.mpr (sq_pos_of_pos (half_pos hr_pos)))
  have hdt : 0 < 0 - τ := sub_pos.mpr hτ
  have hy_lt_norm : ‖xm - y‖ < r / 2 := by
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hy_ball
  have hrefl_tri := boundary_reflect_dist_bound hx₀_norm hxm_def hy
  have h72 : ‖xm - reflectAcross (-(-x₀)) 1 y‖ ≤ (7 / 2 : ℝ) * r := by linarith
  have hdt_ge : (r / 2) ^ 2 ≤ 0 - τ := by linarith
  have hratio : ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ 2 / (4 * (0 - τ)) ≤ 49 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ 2 ≤ (49 / 4 : ℝ) * r ^ 2 := by
      nlinarith [norm_nonneg (xm - reflectAcross (-(-x₀)) 1 y), hr_pos]
    nlinarith [sq_nonneg r]
  have hexp1 : Real.exp (-‖xm - y‖ ^ 2 / (4 * (0 - τ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hexp2 : 1 ≤ C_refl *
      Real.exp (-‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ 2 / (4 * (0 - τ))) := by
    calc (1 : ℝ) = Real.exp (49 / 4) * Real.exp (-(49 / 4 : ℝ)) := by
          rw [← Real.exp_add]; simp
      _ ≤ C_refl * Real.exp (-‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ 2 / (4 * (0 - τ))) := by
          refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le hC_refl_pos.le
          rw [neg_div]
          linarith
  simp only [fractionalHeatKernel_def]
  calc Real.exp (-‖xm - y‖ ^ 2 / (4 * (0 - τ))) / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)
      ≤ 1 / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s) :=
        div_le_div_of_nonneg_right hexp1 (Real.rpow_nonneg hdt.le _)
    _ ≤ (C_refl * Real.exp (-‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ 2 / (4 * (0 - τ)))) /
          (0 - τ) ^ ((n : ℝ) / 2 + 1 + s) :=
        div_le_div_of_nonneg_right hexp2 (Real.rpow_nonneg hdt.le _)
    _ = C_refl * (Real.exp (-‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ 2 / (4 * (0 - τ))) /
          (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by ring

/-- Time-integrated fractional heat kernel domination outside $B_{r/2}(x_m)$:
$\int_{-\infty}^0 G(x_m, 0; y, \tau)\,d\tau \le C \int_{-\infty}^0 G(x_m, 0; y^*, \tau)\,d\tau$
for $y \in \{z \cdot x^0 < 1\} \setminus B_{r/2}(x_m)$. -/
theorem boundary_kernel_time_refl_dom {n : ℕ} {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr_pos : 0 < r)
    {x₀ xm : EuclideanSpace ℝ (Fin n)}
    (hx₀_norm : ‖x₀‖ = 1) (hxm_def : xm = (1 - r) • x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ leftHalfSpace (-(-x₀)) 1)
    (hy_not_ball : y ∉ Metric.ball xm (r / 2)) :
    (∫ τ in Set.Iio (0 : ℝ), fractionalHeatKernel n s xm 0 y τ) ≤
      max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4)) *
        ∫ τ in Set.Iio (0 : ℝ), fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ := by
  set C_refl : ℝ := max ((7 : ℝ) ^ ((n : ℝ) + 2 * s)) (Real.exp (49 / 4))
  have hC_refl_pos : 0 < C_refl := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hC_heat_pos := fractionalHeatConst_pos n hs0 hs1
  have hν₀_neg : ‖-(-x₀)‖ = 1 := by simp [hx₀_norm]
  have hxm_H_int : xm ∈ leftHalfSpace (-(-x₀)) 1 := by
    change inner ℝ xm (-(-x₀)) < 1
    rw [hxm_def, neg_neg, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one]
    linarith
  have hy_far : r / 2 ≤ ‖xm - y‖ := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hy_not_ball
    exact hy_not_ball
  have hxy_ne : xm ≠ y := by
    intro heq; rw [heq, sub_self, norm_zero] at hy_far; linarith [half_pos hr_pos]
  have hxyr_ne : xm ≠ reflectAcross (-(-x₀)) 1 y := by
    intro heq
    have h1 : inner ℝ xm (-(-x₀)) < 1 := hxm_H_int
    have h2 : inner ℝ y (-(-x₀)) < 1 := hy
    rw [heq, inner_reflectAcross hν₀_neg] at h1
    linarith
  have h7 : ‖xm - reflectAcross (-(-x₀)) 1 y‖ ≤ 7 * ‖xm - y‖ := by
    linarith [boundary_reflect_dist_bound hx₀_norm hxm_def hy]
  have h_eq1 : (∫ τ in Set.Iio (0 : ℝ), fractionalHeatKernel n s xm 0 y τ) =
      (fractionalHeatConst n s)⁻¹ *
        ((4 ^ s * Real.Gamma ((n : ℝ) / 2 + s)) /
          (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) *
          ‖xm - y‖ ^ (-((n : ℝ) + 2 * s))) := by
    rw [← integral_Iio_fractionalHeatKernel n hs0 hs1 hxy_ne 0,
      inv_mul_cancel_left₀ hC_heat_pos.ne']
  have h_eq2 : (∫ τ in Set.Iio (0 : ℝ),
        fractionalHeatKernel n s xm 0 (reflectAcross (-(-x₀)) 1 y) τ) =
      (fractionalHeatConst n s)⁻¹ *
        ((4 ^ s * Real.Gamma ((n : ℝ) / 2 + s)) /
          (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) *
          ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ (-((n : ℝ) + 2 * s))) := by
    rw [← integral_Iio_fractionalHeatKernel n hs0 hs1 hxyr_ne 0,
      inv_mul_cancel_left₀ hC_heat_pos.ne']
  rw [h_eq1, h_eq2]
  set cg : ℝ := (fractionalHeatConst n s)⁻¹ *
    ((4 ^ s * Real.Gamma ((n : ℝ) / 2 + s)) /
      (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|))
  have hcg_pos : 0 < cg := by
    dsimp only [cg]
    have hgam_ne : Real.Gamma (-s) ≠ 0 := by
      refine Real.Gamma_ne_zero fun k hk ↦ ?_
      rcases k with _ | k
      · simp at hk; linarith
      · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
    exact mul_pos (inv_pos.mpr hC_heat_pos)
      (div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
        (mul_pos (by positivity) (abs_pos.mpr hgam_ne)))
  have hpow_le : ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ ((n : ℝ) + 2 * s) ≤
      C_refl * ‖xm - y‖ ^ ((n : ℝ) + 2 * s) := by
    calc ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ ((n : ℝ) + 2 * s)
        ≤ (7 * ‖xm - y‖) ^ ((n : ℝ) + 2 * s) :=
          Real.rpow_le_rpow (norm_nonneg _) h7 (by positivity)
      _ = (7 : ℝ) ^ ((n : ℝ) + 2 * s) * ‖xm - y‖ ^ ((n : ℝ) + 2 * s) :=
          Real.mul_rpow (by positivity) (norm_nonneg _)
      _ ≤ C_refl * ‖xm - y‖ ^ ((n : ℝ) + 2 * s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hd1_pos : 0 < ‖xm - y‖ ^ ((n : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)) _
  have hd2_pos : 0 < ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ ((n : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxyr_ne)) _
  rw [Real.rpow_neg (norm_nonneg (xm - y)),
    Real.rpow_neg (norm_nonneg (xm - reflectAcross (-(-x₀)) 1 y)), ← mul_assoc]
  calc cg * (‖xm - y‖ ^ ((n : ℝ) + 2 * s))⁻¹
      = (cg * C_refl) / (C_refl * ‖xm - y‖ ^ ((n : ℝ) + 2 * s)) := by
        rw [inv_eq_one_div]
        field_simp [hC_refl_pos.ne', hd1_pos.ne']
    _ ≤ (cg * C_refl) / ‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ ((n : ℝ) + 2 * s) :=
        div_le_div_of_nonneg_left (by positivity) hd2_pos hpow_le
    _ = C_refl * (cg * (‖xm - reflectAcross (-(-x₀)) 1 y‖ ^ ((n : ℝ) + 2 * s))⁻¹) := by
        rw [inv_eq_one_div]; ring
    _ = _ := by dsimp only [cg]; ring

end Papers.arxiv_2306_11554

end

end

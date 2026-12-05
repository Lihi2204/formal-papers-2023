module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.SecondDerivConvergence

/-!
# Newton's Second Law as Variational Limit (Theorem 1.1)

This module proves the main convergence theorem (`Theorem 1.1`, ) of Mainini and
Percivale (`arXiv:2304.15007`) under standard Lean axioms:

* `tendstoWeakStarW2InfOn_physicalMinimizer`: for every $T > 0$, the time-rescaled minimizers
  $\overline{\mathbf{y}}_h(t) := \overline{\mathbf{u}}_h(ht)$ converge weakly-$*$ in
  $W^{2,\infty}((0, T); \mathbb{R}^N)$ to the unique solution $\overline{\mathbf{y}}$ of
  $m \mathbf{y}'' = \mathbf{f}$, $\mathbf{y}(0) = \mathbf{u}_0$, $\mathbf{y}'(0) = \mathbf{v}_0$
  (`\eqref{newton0}`), i.e., $\overline{\mathbf{y}}_h \to \overline{\mathbf{y}}$ and
  $\overline{\mathbf{y}}_h' \to \overline{\mathbf{y}}'$ uniformly on $[0, T]$ while
  $\overline{\mathbf{y}}_h'' \rightharpoonup \overline{\mathbf{y}}''$ weakly-$*$ in
  $L^\infty((0, T); \mathbb{R}^N)$.
* `newton_second_law_variational_limit`: Theorem 1.1, combining unique
  existence of the rescaled minimizers $\overline{\mathbf{u}}_h$ of $\mathcal{J}_h$, unique
  existence of the Newton Cauchy solution $\overline{\mathbf{y}}$, and weak-$*$ convergence
  $\overline{\mathbf{y}}_h(t) = \overline{\mathbf{u}}_h(ht) \rightharpoonup
  \overline{\mathbf{y}}(t)$ in $w^*$-$W^{2,\infty}((0, T); \mathbb{R}^N)$ for every $T > 0$.
* `newton_second_law_variational_limit_nonempty_witness`: unconditional non-degenerate joint
  witness in $\mathbb{R}^2$ ($m = 1$, $\mathbf{u}_0 = \mathbf{e}_0$,
  $\mathbf{v}_0 = \mathbf{e}_1$, $\mathbf{f}_h(t) = e^{-t}\mathbf{e}_0 + h^{-1}\mathbf{e}_1$).

## Source correspondence

* `main.tex` (, Section 3, lines 399–407, 679–720).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Uniform convergence of trajectories and velocities on `[0, T]` -/

section UniformTrajectoryConvergence

private lemma norm_le_sum_abs_inner_single (z : EuclideanSpace ℝ (Fin N)) :
    ‖z‖ ≤ ∑ i : Fin N, |⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ| := by
  have hcoord : ∀ i : Fin N, |⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ| = |z.ofLp i| := by
    intro i
    rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  simp_rw [hcoord]
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsum_sq : ∀ s : Finset (Fin N), ∑ i ∈ s, ‖z.ofLp i‖ ^ 2 ≤ (∑ i ∈ s, |z.ofLp i|) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
      simp only [Real.norm_eq_abs, sq_abs] at ih ⊢
      have hcross : 0 ≤ 2 * |z.ofLp i| * ∑ j ∈ s, |z.ofLp j| :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      linarith [ih, hcross]
  exact hsum_sq Finset.univ

private lemma tendsto_uniform_on_Icc_of_tendsto_pointwise_of_lipschitz
    {T : ℝ} (hT : 0 < T)
    {u_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hpt : ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun h : ℕ+ ↦ u_h h t) atTop (nhds (u t)))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip_h : ∀ h : ℕ+, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖u_h h s - u_h h t‖ ≤ L * |s - t|)
    (hLip : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ‖u s - u t‖ ≤ L * |s - t|) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop, ∀ t ∈ Icc (0 : ℝ) T, ‖u_h h t - u t‖ < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * (L + 1) * T / ε)
  have hK_pos : 0 < K := by
    by_contra hK0
    push Not at hK0
    have hK_eq : K = 0 := Nat.eq_zero_of_le_zero hK0
    rw [hK_eq, Nat.cast_zero] at hK
    have hnonneg : 0 ≤ 3 * (L + 1) * T / ε := by positivity
    linarith
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  set δ : ℝ := T / (K : ℝ)
  have hδ : 0 < δ := div_pos hT hK_real
  have hLδ : (L + 1) * δ < ε / 3 := by
    have h1 : 3 * (L + 1) * T < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    calc (L + 1) * (T / (K : ℝ)) = (3 * (L + 1) * T) / (3 * (K : ℝ)) := by field_simp
      _ < ((K : ℝ) * ε) / (3 * (K : ℝ)) := div_lt_div_of_pos_right h1 (by positivity)
      _ = ε / 3 := by field_simp
  let g : ℕ → ℝ := fun k ↦ min ((k : ℝ) * δ) T
  have hg_mem : ∀ k : ℕ, g k ∈ Icc (0 : ℝ) T := fun k ↦
    ⟨le_min (by positivity) hT.le, min_le_right _ _⟩
  have hev_grid : ∀ᶠ h : ℕ+ in atTop,
      ∀ k ∈ Finset.range (K + 1), ‖u_h h (g k) - u (g k)‖ < ε / 3 :=
    (eventually_all_finset (Finset.range (K + 1))).2 fun k _ ↦
      Metric.tendsto_nhds.1 (hpt (g k) (hg_mem k)) (ε / 3) (by positivity)
  filter_upwards [hev_grid] with h hh t ht
  set k : ℕ := Nat.floor (t / δ)
  have hk_le_K : k ≤ K := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hδ]
    calc t ≤ T := ht.2
      _ = (K : ℝ) * (T / (K : ℝ)) := by field_simp
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_K)
  have hkδ_le : (k : ℝ) * δ ≤ t := by
    have h1 := Nat.floor_le (div_nonneg ht.1 hδ.le)
    exact (mul_le_mul_of_nonneg_right h1 hδ.le).trans_eq (div_mul_cancel₀ t hδ.ne')
  have ht_lt : t < ((k : ℝ) + 1) * δ := by
    have h1 := Nat.lt_floor_add_one (t / δ)
    simpa only [div_mul_cancel₀ t hδ.ne'] using mul_lt_mul_of_pos_right h1 hδ
  have hgk_eq : g k = (k : ℝ) * δ := min_eq_left (hkδ_le.trans ht.2)
  have habs_le : |t - g k| ≤ δ := by
    rw [hgk_eq, abs_of_nonneg (sub_nonneg.mpr hkδ_le)]
    linarith
  have hd1 : ‖u_h h t - u_h h (g k)‖ < ε / 3 :=
    (hLip_h h t ht (g k) (hg_mem k)).trans_lt
      (((mul_le_mul_of_nonneg_left habs_le hL).trans
        (mul_le_mul_of_nonneg_right (by linarith) hδ.le)).trans_lt hLδ)
  have hd2 : ‖u_h h (g k) - u (g k)‖ < ε / 3 := hh k hk_mem
  have hd3 : ‖u (g k) - u t‖ < ε / 3 :=
    (hLip (g k) (hg_mem k) t ht).trans_lt
      (((mul_le_mul_of_nonneg_left (abs_sub_comm (g k) t ▸ habs_le) hL).trans
        (mul_le_mul_of_nonneg_right (by linarith) hδ.le)).trans_lt hLδ)
  have htri : ‖u_h h t - u t‖ ≤
      ‖u_h h t - u_h h (g k)‖ + ‖u_h h (g k) - u (g k)‖ + ‖u (g k) - u t‖ := by
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (u_h h t) (u_h h (g k)) (u t)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (u_h h (g k)) (u (g k)) (u t)
    linarith
  linarith [htri, hd1, hd2, hd3]

private lemma w21FirstDerivRep_eq_add_integral {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsW21Loc y) {t : ℝ} (ht : 0 ≤ t) :
    w21FirstDerivRep y t = w21FirstDerivRep y 0 + ∫ r in (0 : ℝ)..t, w21SecondDeriv y r := by
  have h1 := (absolutelyContinuousOnInterval_w21FirstDerivRep
    hy ht).integral_eq_sub_of_ae_hasDerivAt
    (by
      rw [uIoc_of_le ht]
      exact ((ae_restrict_iff' measurableSet_Icc).1
        (ae_hasDerivAt_w21FirstDerivRep hy ht)).mono
        fun _ hs hmem ↦ hs (Ioc_subset_Icc_self hmem))
  exact eq_add_of_sub_eq' h1.symm

private lemma w21Rep_eq_add_integral {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsW21Loc y) {t : ℝ} (ht : 0 ≤ t) :
    w21Rep y t = w21Rep y 0 + ∫ s in (0 : ℝ)..t, w21FirstDerivRep y s := by
  have h1 := (absolutelyContinuousOnInterval_w21Rep
    hy ht).integral_eq_sub_of_ae_hasDerivAt
    (by
      rw [uIoc_of_le ht]
      exact ((ae_restrict_iff' measurableSet_Icc).1
        (ae_hasDerivAt_w21Rep hy ht)).mono
        fun _ hs hmem ↦ hs (Ioc_subset_Icc_self hmem))
  exact eq_add_of_sub_eq' h1.symm

private lemma norm_w21FirstDerivRep_sub_le_of_eLpNorm_top
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsW21Loc y) {C : ℝ} (hC : 0 ≤ C)
    (hw_bound : eLpNorm (w21SecondDeriv y) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖w21FirstDerivRep y s - w21FirstDerivRep y t‖ ≤ C * |s - t| := by
  have heq : w21FirstDerivRep y s - w21FirstDerivRep y t =
      ∫ r in t..s, w21SecondDeriv y r := by
    have hs_eq := w21FirstDerivRep_eq_add_integral hy hs
    have ht_eq := w21FirstDerivRep_eq_add_integral hy ht
    have hT : 0 < max s t + 1 := by positivity
    have hii : IntervalIntegrable (w21SecondDeriv y) volume 0 (max s t + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        (hy.hasW21LocDeriv.integrableOn_Ioo hT)
    have ht_mem : t ∈ uIcc 0 (max s t + 1) :=
      ⟨(min_le_left 0 _).trans ht,
        ((le_max_right s t).trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_right 0 _)⟩
    have hs_mem : s ∈ uIcc 0 (max s t + 1) :=
      ⟨(min_le_left 0 _).trans hs,
        ((le_max_left s t).trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_right 0 _)⟩
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem))
      (hii.mono_set (uIcc_subset_uIcc ht_mem hs_mem))
    rw [hs_eq, ht_eq, ← hsub]
    abel
  rw [heq]
  have hae : ∀ᵐ r ∂volume, r ∈ uIoc t s → ‖w21SecondDeriv y r‖ ≤ C := by
    have hsub_Ioi : uIoc t s ⊆ Ioi 0 := by
      intro r hr
      rcases le_total t s with hts | hst
      · rw [uIoc_of_le hts] at hr
        exact lt_of_le_of_lt ht hr.1
      · rw [uIoc_of_ge hst] at hr
        exact lt_of_le_of_lt hs hr.1
    have h1 := (ae_restrict_iff' measurableSet_Ioi).mp
      (ae_le_eLpNormEssSup (f := w21SecondDeriv y) (μ := volume.restrict (Ioi 0)))
    rw [← eLpNorm_exponent_top hy.aestronglyMeasurable_secondDeriv] at h1
    filter_upwards [h1] with r hr hmem
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hr (hsub_Ioi hmem)).trans hw_bound)).trans_eq
      (ENNReal.toReal_ofReal hC)
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

private lemma tendsto_w21FirstDerivRep_uniform {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖w21FirstDerivRep (physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h) t -
          w21FirstDerivRep (newtonCauchySolution m u₀ v₀ f) t‖ < ε := by
  obtain ⟨M, hM, hM_bound⟩ := exists_uniform_bound_of_tendstoWeakStarLInfIoi hconv
  let y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun h ↦ physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h
  let y_lim : ℝ → EuclideanSpace ℝ (Fin N) := newtonCauchySolution m u₀ v₀ f
  have hy_w21 : ∀ h : ℕ+, IsW21Loc (y_h h) := fun h ↦
    (mem_physicalAdmissibleSet_iff.mp
      (physicalMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h)).1.isW21Loc
  have ylim_w21 : IsW21Loc y_lim :=
    (isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hconv.memLp_lim).isW21Loc
  have hy_sec_le : ∀ h : ℕ+,
      eLpNorm (w21SecondDeriv (y_h h)) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (m⁻¹ * M) :=
    fun h ↦ physicalMinimizer_secondDeriv_eLpNorm_top_le_inv_mul hm u₀ v₀
      (hconv.memLp_seq h) h (hM_bound h)
  have ylim_sec_mem : MemLp (w21SecondDeriv y_lim) ∞ (volume.restrict (Ioi 0)) :=
    newtonCauchySolution_secondDeriv_memLp_top hm u₀ v₀ hconv.memLp_lim
  set L : ℝ := max (m⁻¹ * M) (eLpNorm (w21SecondDeriv y_lim) ∞ (volume.restrict (Ioi 0))).toReal
  have hL_nn : 0 ≤ L := le_trans (mul_nonneg (inv_nonneg.mpr hm.le) hM) (le_max_left _ _)
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun h : ℕ+ ↦ w21FirstDerivRep (y_h h) t) atTop
        (nhds (w21FirstDerivRep y_lim t)) := by
    intro t ht
    refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun h ↦ norm_le_sum_abs_inner_single _) ?_
    suffices hcoord_tendsto : ∀ i : Fin N,
        Tendsto (fun h : ℕ+ ↦
          |⟪EuclideanSpace.single i (1 : ℝ),
              w21FirstDerivRep (y_h h) t - w21FirstDerivRep y_lim t⟫_ℝ|) atTop (nhds 0) by
      have hsum_tendsto : ∀ s : Finset (Fin N),
          Tendsto (fun h : ℕ+ ↦ ∑ i ∈ s,
            |⟪EuclideanSpace.single i (1 : ℝ),
                w21FirstDerivRep (y_h h) t - w21FirstDerivRep y_lim t⟫_ℝ|) atTop (nhds 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          simpa only [add_zero] using (hcoord_tendsto i).add ih
      exact hsum_tendsto Finset.univ
    intro i
    let g_i : ℝ → EuclideanSpace ℝ (Fin N) :=
      (Ioo 0 t).indicator (fun _ ↦ EuclideanSpace.single i (1 : ℝ))
    have hg_i : MemLp g_i 1 (volume.restrict (Ioo 0 T)) := by
      dsimp only [g_i]
      rw [memLp_one_iff_integrable, integrable_indicator_iff measurableSet_Ioo]
      have hfin : (volume.restrict (Ioo (0 : ℝ) T)) (Ioo 0 t) < ⊤ := by
        calc (volume.restrict (Ioo (0 : ℝ) T)) (Ioo 0 t) ≤ volume (Ioo (0 : ℝ) T) := by
              rw [Measure.restrict_apply measurableSet_Ioo]
              exact measure_mono inter_subset_right
          _ < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact integrableOn_const (hs := hfin.ne)
    have hinner_eq : ∀ y : ℝ → EuclideanSpace ℝ (Fin N), IsW21Loc y →
        ⟪EuclideanSpace.single i (1 : ℝ), w21FirstDerivRep y t⟫_ℝ =
          ⟪EuclideanSpace.single i (1 : ℝ), w21FirstDerivRep y 0⟫_ℝ +
            ∫ s in Ioo (0 : ℝ) T, ⟪g_i s, w21SecondDeriv y s⟫_ℝ := by
      intro y hy
      rw [w21FirstDerivRep_eq_add_integral hy ht.1, inner_add_right]
      congr 1
      have hsec_ii : IntervalIntegrable (w21SecondDeriv y) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          ((hy.hasW21LocDeriv.integrableOn_Ioo hT).mono_set (Ioo_subset_Ioo_right ht.2))
      rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      change (EuclideanSpace.proj i) (∫ s in (0 : ℝ)..t, w21SecondDeriv y s) = _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj i) hsec_ii,
        intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      ext s
      have hproj : ∀ x : EuclideanSpace ℝ (Fin N),
          (EuclideanSpace.proj i) x = ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := fun x ↦ by
        rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
        rfl
      simp only [hproj]
      by_cases hs : s ∈ Ioo 0 t
      · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        simp [g_i, hs, hsT]
      · by_cases hsT : s ∈ Ioo 0 T <;> simp [g_i, hs, hsT]
    have hy_tr1 : ∀ h : ℕ+, w21FirstDerivRep (y_h h) 0 = v₀ := fun h ↦ by
      rw [w21FirstDerivRep_zero]
      exact (mem_physicalAdmissibleSet_iff.mp
        (physicalMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h)).2.2
    have ylim_tr1 : w21FirstDerivRep y_lim 0 = v₀ := by
      rw [w21FirstDerivRep_zero]
      exact (isNewtonCauchySolution_newtonCauchySolution
        hm u₀ v₀ hconv.memLp_lim).derivTraceZero
    have htend_i := tendsto_integral_inner_secondDeriv hm u₀ v₀ hconv hT hg_i
    have hdiff_eq : ∀ h : ℕ+,
        |⟪EuclideanSpace.single i (1 : ℝ),
            w21FirstDerivRep (y_h h) t - w21FirstDerivRep y_lim t⟫_ℝ| =
          ‖(∫ s in Ioo (0 : ℝ) T, ⟪g_i s, w21SecondDeriv (y_h h) s⟫_ℝ) -
            (∫ s in Ioo (0 : ℝ) T, ⟪g_i s, w21SecondDeriv y_lim s⟫_ℝ)‖ := by
      intro h
      rw [inner_sub_right, hinner_eq (y_h h) (hy_w21 h), hinner_eq y_lim ylim_w21,
        hy_tr1 h, ylim_tr1, Real.norm_eq_abs]
      congr 1
      ring
    simp_rw [hdiff_eq]
    dsimp only [y_h, y_lim]
    exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 htend_i)
  refine tendsto_uniform_on_Icc_of_tendsto_pointwise_of_lipschitz hT hpt hL_nn
    (fun h s hs t ht ↦ norm_w21FirstDerivRep_sub_le_of_eLpNorm_top (hy_w21 h) hL_nn
      ((hy_sec_le h).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hs.1 ht.1)
    (fun s hs t ht ↦ norm_w21FirstDerivRep_sub_le_of_eLpNorm_top ylim_w21 hL_nn
      (by
        rw [← ENNReal.ofReal_toReal ylim_sec_mem.eLpNorm_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _))
      hs.1 ht.1)

private lemma tendsto_w21Rep_uniform {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f)
    {T : ℝ} (hT : 0 < T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖w21Rep (physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h) t -
          w21Rep (newtonCauchySolution m u₀ v₀ f) t‖ < ε := by
  let y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun h ↦ physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h
  let y_lim : ℝ → EuclideanSpace ℝ (Fin N) := newtonCauchySolution m u₀ v₀ f
  have hy_w21 : ∀ h : ℕ+, IsW21Loc (y_h h) := fun h ↦
    (mem_physicalAdmissibleSet_iff.mp
      (physicalMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h)).1.isW21Loc
  have ylim_w21 : IsW21Loc y_lim :=
    (isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hconv.memLp_lim).isW21Loc
  have hy_tr0 : ∀ h : ℕ+, w21Rep (y_h h) 0 = u₀ := fun h ↦ by
    rw [w21Rep_zero]
    exact (mem_physicalAdmissibleSet_iff.mp
      (physicalMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h)).2.1
  have ylim_tr0 : w21Rep y_lim 0 = u₀ := by
    rw [w21Rep_zero]
    exact (isNewtonCauchySolution_newtonCauchySolution
      hm u₀ v₀ hconv.memLp_lim).traceZero
  intro ε hε
  filter_upwards [tendsto_w21FirstDerivRep_uniform hm u₀ v₀ hconv hT (ε / (2 * T)) (by positivity)]
    with h hh t ht
  have hrep_diff : w21Rep (y_h h) t - w21Rep y_lim t =
      ∫ s in (0 : ℝ)..t, (w21FirstDerivRep (y_h h) s - w21FirstDerivRep y_lim s) := by
    rw [w21Rep_eq_add_integral (hy_w21 h) ht.1, w21Rep_eq_add_integral ylim_w21 ht.1,
      hy_tr0 h, ylim_tr0, add_sub_add_left_eq_sub,
      intervalIntegral.integral_sub
        (((continuousOn_w21FirstDerivRep (hy_w21 h)).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
        (((continuousOn_w21FirstDerivRep ylim_w21).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)]
  rw [hrep_diff]
  have hbound : ‖∫ s in (0 : ℝ)..t,
      (w21FirstDerivRep (y_h h) s - w21FirstDerivRep y_lim s)‖ ≤ (ε / (2 * T)) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le ht.1] at hs
    exact (hh s ⟨hs.1.le, hs.2.trans ht.2⟩).le
  rw [sub_zero, abs_of_nonneg ht.1] at hbound
  have hhalf : (ε / (2 * T)) * t ≤ ε / 2 := by
    calc (ε / (2 * T)) * t ≤ (ε / (2 * T)) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = ε / 2 := by field_simp
  linarith [hbound, hhalf]

end UniformTrajectoryConvergence

/-! ### Main convergence theorem (`Theorem 1.1`, ) -/

section MainTheorem

/-- Weak-$*$ convergence in `W^{2,∞}((0, T); ℝ^N)` of the time-rescaled minimizers
`ȳ_h(t) := ū_h(ht)` to the Newton Cauchy solution `ȳ` for every `T > 0`. -/
theorem tendstoWeakStarW2InfOn_physicalMinimizer {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f)
    {T : ℝ} (hT : 0 < T) :
    TendstoWeakStarW2InfOn
      (fun h : ℕ+ ↦ physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h)
      (newtonCauchySolution m u₀ v₀ f) T :=
  tendstoWeakStarW2InfOn_of_isW21Loc_uniform hT
    (fun h ↦ (mem_physicalAdmissibleSet_iff.mp
      (physicalMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h)).1.isW21Loc)
    (isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hconv.memLp_lim).isW21Loc
    (fun h ↦ physicalMinimizer_isW2InfOn hm u₀ v₀ (hconv.memLp_seq h) h hT)
    (newtonCauchySolution_isW2InfOn hm u₀ v₀ hconv.memLp_lim hT)
    (tendsto_w21Rep_uniform hm u₀ v₀ hconv hT)
    (tendsto_w21FirstDerivRep_uniform hm u₀ v₀ hconv hT)
    (fun _ hg ↦ tendsto_integral_inner_secondDeriv hm u₀ v₀ hconv hT hg)

/-- **Newton's second law as limit of variational problems (`Theorem 1.1`, ).**
Let `m > 0`, `u₀, v₀ ∈ ℝ^N`, and let `(f_h)_{h ∈ ℕ₊}` be a sequence in `L^∞(ℝ⁺; ℝ^N)` converging
weakly-$*$ to `f ∈ L^∞(ℝ⁺; ℝ^N)`. Then there exists a family of unique minimizers `ū_h ∈ 𝒜` of
`𝓙_h` with `ū_h(0) = u₀` and `ū_h'(0) = h⁻¹ v₀`, together with a unique solution `ȳ` of the
Newton Cauchy problem `m y'' = f` on `ℝ⁺`, `y(0) = u₀`, `y'(0) = v₀` (`\eqref{newton0}`), such
that for every `T > 0`, the time-rescaled trajectories `ȳ_h(t) := ū_h(ht)` converge weakly-$*$
to `ȳ` in `W^{2,∞}((0, T); ℝ^N)` as `h → +∞` (in particular, `ȳ_h → ȳ` and `ȳ_h' → ȳ'`
uniformly on `[0, T]` and `ȳ_h'' ⇀ ȳ''` weakly-$*$ in `L^∞((0, T); ℝ^N)`). -/
theorem newton_second_law_variational_limit {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f) :
    ∃ u_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N),
      (∀ h : ℕ+,
        u_h h ∈ admissibleSet u₀ v₀ h ∧
          IsMinOn (rescaledEnergy m (f_h h) h) (admissibleSet u₀ v₀ h) (u_h h) ∧
          ∀ w : ℝ → EuclideanSpace ℝ (Fin N),
            w ∈ admissibleSet u₀ v₀ h →
              IsMinOn (rescaledEnergy m (f_h h) h) (admissibleSet u₀ v₀ h) w →
                EqOn (w21Rep w) (w21Rep (u_h h)) (Ici 0) ∧
                  w =ᵐ[volume.restrict (Ioi 0)] u_h h) ∧
      (∃ y_lim : ℝ → EuclideanSpace ℝ (Fin N),
        IsNewtonCauchySolution m u₀ v₀ f y_lim ∧
          (∀ z : ℝ → EuclideanSpace ℝ (Fin N),
            IsNewtonCauchySolution m u₀ v₀ f z →
              z =ᵐ[volume.restrict (Ioi 0)] y_lim) ∧
          ∀ T : ℝ, 0 < T →
            TendstoWeakStarW2InfOn (fun h : ℕ+ ↦ fun t : ℝ ↦ u_h h ((h : ℝ) * t)) y_lim T) := by
  refine ⟨fun h ↦ rescaledMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h,
    fun h ↦ ⟨rescaledMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h,
      rescaledMinimizer_isMinOn_ereal m hm u₀ v₀ (hconv.memLp_seq h) h,
      fun w hw hwmin ↦ ?_⟩,
    newtonCauchySolution m u₀ v₀ f,
    isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hconv.memLp_lim,
    fun _ hz ↦ (isNewtonCauchySolution_unique hm hz
      (isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hconv.memLp_lim)).1,
    fun _ hT ↦ ?_⟩
  · obtain ⟨u, _, _, hu_uniq⟩ :=
      existsUnique_rescaledMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h
    obtain ⟨hrep_w, hae_w⟩ := hu_uniq w hw hwmin
    obtain ⟨hrep_m, hae_m⟩ := hu_uniq _
      (rescaledMinimizer_mem m hm u₀ v₀ (hconv.memLp_seq h) h)
      (rescaledMinimizer_isMinOn_ereal m hm u₀ v₀ (hconv.memLp_seq h) h)
    exact ⟨fun t ht ↦ (hrep_w ht).trans (hrep_m ht).symm, hae_w.trans hae_m.symm⟩
  · have hlim := tendstoWeakStarW2InfOn_physicalMinimizer hm u₀ v₀ hconv hT
    have heq : (fun h : ℕ+ ↦ fun t : ℝ ↦
        rescaledMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h ((h : ℝ) * t)) =
        fun h : ℕ+ ↦ physicalMinimizer m hm u₀ v₀ (hconv.memLp_seq h) h := by
      funext h t
      exact (physicalMinimizer_def m hm u₀ v₀ (hconv.memLp_seq h) h t).symm
    rwa [heq]

/-- Unconditional non-degenerate joint-hypothesis witness for `newton_second_law_variational_limit`
in `ℝ^2` (`N = 2`, `m = 1`, `u₀ = e₀`, `v₀ = e₁`, `f_h h t = e^{-t} e₀ + h⁻¹ e₁`,
`f t = e^{-t} e₀`). -/
theorem newton_second_law_variational_limit_nonempty_witness :
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    let f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin 2) := fun h t ↦
      Real.exp (-t) • EuclideanSpace.single (0 : Fin 2) 1 +
        (h : ℝ)⁻¹ • EuclideanSpace.single (1 : Fin 2) 1
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      Real.exp (-t) • EuclideanSpace.single (0 : Fin 2) 1
    u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ f ≠ 0 ∧ TendstoWeakStarLInfIoi f_h f ∧
      ∃ u_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ h : ℕ+,
          u_h h ∈ admissibleSet u₀ v₀ h ∧
            IsMinOn (rescaledEnergy (1 : ℝ) (f_h h) h) (admissibleSet u₀ v₀ h) (u_h h) ∧
            ∀ w : ℝ → EuclideanSpace ℝ (Fin 2),
              w ∈ admissibleSet u₀ v₀ h →
                IsMinOn (rescaledEnergy (1 : ℝ) (f_h h) h) (admissibleSet u₀ v₀ h) w →
                  EqOn (w21Rep w) (w21Rep (u_h h)) (Ici 0) ∧
                    w =ᵐ[volume.restrict (Ioi 0)] u_h h) ∧
        (∃ y_lim : ℝ → EuclideanSpace ℝ (Fin 2),
          IsNewtonCauchySolution (1 : ℝ) u₀ v₀ f y_lim ∧
            (∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
              IsNewtonCauchySolution (1 : ℝ) u₀ v₀ f z →
                z =ᵐ[volume.restrict (Ioi 0)] y_lim) ∧
            ∀ T : ℝ, 0 < T →
              TendstoWeakStarW2InfOn (fun h : ℕ+ ↦ fun t : ℝ ↦ u_h h ((h : ℝ) * t)) y_lim T) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let u₀ : EuclideanSpace ℝ (Fin 2) := e₀
  let v₀ : EuclideanSpace ℝ (Fin 2) := e₁
  let f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin 2) := fun h t ↦
    Real.exp (-t) • e₀ + (h : ℝ)⁻¹ • e₁
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h1 : ‖u₀‖ = 0 := by rw [h0, norm_zero]
    linarith [he₀_norm]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 : ‖v₀‖ = 0 := by rw [h0, norm_zero]
    linarith [he₁_norm]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f 0 = 0 := congrFun h0 0
    simp only [f, neg_zero, Real.exp_zero, one_smul] at h1
    exact hu₀_ne h1
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hf_mem : MemLp f ∞ (volume.restrict (Ioi 0)) := by
    refine memLp_top_of_bound hf_cont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀_norm, mul_one]
    exact Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
  have hfh_mem : ∀ h : ℕ+, MemLp (f_h h) ∞ (volume.restrict (Ioi 0)) := by
    intro h
    have hcont : Continuous (f_h h) := hf_cont.add continuous_const
    refine memLp_top_of_bound hcont.aestronglyMeasurable 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : ‖Real.exp (-t) • e₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀_norm, mul_one]
      exact Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
    have hh_pos : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h.pos
    have h2 : ‖(h : ℝ)⁻¹ • e₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]
      exact inv_le_one_of_one_le₀ hh_pos
    exact (norm_add_le _ _).trans (by linarith)
  have hconv : TendstoWeakStarLInfIoi f_h f := by
    refine (tendstoWeakStarLInfIoi_iff f_h f).2 ⟨hfh_mem, hf_mem, fun g hg ↦ ?_⟩
    have hg_int : IntegrableOn g (Ioi 0) volume := memLp_one_iff_integrable.mp hg
    have hint_f : IntegrableOn (fun t ↦ ⟪g t, f t⟫_ℝ) (Ioi 0) volume := by
      refine hg_int.norm.mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hg_int.aestronglyMeasurable.prodMk hf_cont.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hft : ‖f t‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀_norm, mul_one]
        exact Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])
      exact mul_le_of_le_one_right (norm_nonneg _) hft
    have hint_e₁ : IntegrableOn (fun t ↦ ⟪g t, e₁⟫_ℝ) (Ioi 0) volume := by
      refine hg_int.norm.mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hg_int.aestronglyMeasurable.prodMk aestronglyMeasurable_const)) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [he₁_norm, mul_one])
    have heq_int : ∀ h : ℕ+,
        ∫ t in Ioi (0 : ℝ), ⟪g t, f_h h t⟫_ℝ =
          (∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ) +
            (h : ℝ)⁻¹ * (∫ t in Ioi (0 : ℝ), ⟪g t, e₁⟫_ℝ) := by
      intro h
      have hpt : (fun t ↦ ⟪g t, f_h h t⟫_ℝ) =
          fun t ↦ ⟪g t, f t⟫_ℝ + (h : ℝ)⁻¹ * ⟪g t, e₁⟫_ℝ := by
        ext t
        simp only [f_h, f, inner_add_right, real_inner_smul_right]
      rw [hpt, integral_add hint_f (hint_e₁.const_mul _), integral_const_mul]
    simp_rw [heq_int]
    have hh_atTop : Tendsto (fun h : ℕ+ ↦ (h : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.2 fun n ↦
          ⟨⟨max n 1, by positivity⟩, fun _ hk ↦ le_trans (le_max_left n 1) hk⟩)
    have hh_inv : Tendsto (fun h : ℕ+ ↦ (h : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hh_atTop
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hh_inv.mul_const (∫ t in Ioi (0 : ℝ), ⟪g t, e₁⟫_ℝ))
  exact ⟨hu₀_ne, hv₀_ne, hf_ne, hconv,
    newton_second_law_variational_limit zero_lt_one u₀ v₀ hconv⟩

end MainTheorem

end Papers.arxiv_2304_15007

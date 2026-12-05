module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang-Jian Zhao, "Orlicz
   log-Aleksandrov-Fenchel inequality", arXiv:2304.01361 (v1), https://arxiv.org/abs/2304.01361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01361.OrliczLogAF

/-!
# Orlicz Logarithmic Minkowski Inequality for Quermassintegrals and Special Cases

Formalizes Corollary 4.4 (`main.tex:410-419`, equations `(4.17)`--`(4.19)`) and its special
cases (`main.tex:98`, `main.tex:123`, equation `(1.2)`) of Chang-Jian Zhao
(`arXiv:2304.01361v1`), proving:
1. **Corollary 4.4** (`orlicz_log_minkowski_quermassintegral`, equations `(4.17)`--`(4.19)`):
   the Orlicz logarithmic Minkowski inequality for quermassintegrals, together with dilate
   sufficiency (`orlicz_log_minkowski_quermassintegral_eq_of_smul`) and the exact dilate
   equality characterization (`orlicz_log_minkowski_quermassintegral_eq_iff_smul` for all $1 \le n$
   and $i < n$).
2. **Remark 2** (`stancu_logMinkowski_of_orlicz_log_aleksandrovFenchel` and
   `stancu_logMinkowski_eq_iff_smul`, equation `(1.2)`): Stancu's logarithmic Minkowski inequality
   and its exact dilate equality characterization at $i = 0$ and $\varphi = \mathrm{id}$.
3. **Four named special cases** (`main.tex:98`) and the **$L_p$-multiple mixed volume**
   (`lpMultipleMixedVolume`, `main.tex:295-297`, equation `(4.4)`): logarithmic Minkowski
   inequalities for mixed volumes (`log_minkowski_mixedVolume`), $L_p$-mixed volumes
   (`lp_log_minkowski_mixedVolume` and `lp_log_minkowski_multipleMixedVolume`), quermassintegrals
   (`log_minkowski_quermassintegral`), and $p$-mixed quermassintegrals
   (`lp_log_minkowski_quermassintegral`).

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 1 (`main.tex:70-75`, `main.tex:98`, `main.tex:123`), equation `(1.2)` and the four
  logarithmic Minkowski specializations.
- Section 4 (`main.tex:295-297`), equation `(4.4)` ($L_p$-multiple mixed volume
  $V_p(L_1, \dots, L_{n-1}, K_n, L_n)$).
- Section 4, Corollary 4.4 (`main.tex:410-419`), equations `(4.17)`--`(4.19)`.

## Formalization notes

Equation `(4.17)` (`main.tex:414`) and equation `(1.2)` (`main.tex:73`) state equality if and
only if $K$ and $L$ are homothetic; the true equality condition is that $K$ and $L$ are
positive dilates ($K = c L$ with $c > 0$). See `Papers/arxiv-2304.01361/README.md`
(`## Formalization Notes`) and `Papers/arxiv-2304.01361/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Section 4, Corollary 4.4: Orlicz logarithmic Minkowski inequality for quermassintegrals -/

section OrliczLogMinkowski

/-- **Orlicz mixed quermassintegral measure** (`main.tex:414`, eq. `(4.18)`):
$$dw_{\varphi, i}(L, K) = \frac{1}{n} \varphi\left(\frac{h_K}{h_L}\right) h_L \, dS_i(L, u).$$ -/
@[expose] def orliczMixedQuermassintegralMeasure {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (L K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  orliczMultipleMixedVolumeMeasure φ
    (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n) K L

/-- Definitional unfolding of `orliczMixedQuermassintegralMeasure`. -/
theorem orliczMixedQuermassintegralMeasure_def {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (L K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    orliczMixedQuermassintegralMeasure φ i L K =
      orliczMultipleMixedVolumeMeasure φ
        (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n) K L := rfl

/-- **Normalized Orlicz mixed quermassintegral probability measure** (`main.tex:415`, eq. `(4.19)`):
$$d\overline{W}_{\varphi, i}(L, K) = \frac{1}{W_{\varphi, i}(L, K)} dw_{\varphi, i}(L, K).$$ -/
@[expose] def normalizedOrliczMixedQuermassintegralMeasure {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (L K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  normalizedOrliczMultipleMixedVolumeMeasure φ
    (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n) K L

/-- Definitional unfolding of `normalizedOrliczMixedQuermassintegralMeasure`. -/
theorem normalizedOrliczMixedQuermassintegralMeasure_def {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (L K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    normalizedOrliczMixedQuermassintegralMeasure φ i L K =
      normalizedOrliczMultipleMixedVolumeMeasure φ
        (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n) K L := rfl

/-- When $1 \le n$, $\varphi \in \Phi$, and $0 \in \mathrm{int}(K) \cap \mathrm{int}(L)$,
`normalizedOrliczMixedQuermassintegralMeasure φ i L K` is a probability measure on $S^{n-1}$. -/
theorem isProbabilityMeasure_normalizedOrliczMixedQuermassintegralMeasure {n : ℕ} (i : ℕ)
    (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    IsProbabilityMeasure (normalizedOrliczMixedQuermassintegralMeasure φ i L K) := by
  refine isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure hn hφ (fun j ↦ ?_) h0K h0L
  split_ifs
  · exact h0L
  · exact zero_mem_interior_unitBall n

private lemma consBody_quermass_self {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody L (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n)) =
      quermassintegralMixed i L := by
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then L else unitBall n
  rw [quermassintegralMixed_def]
  congr 1; funext r
  rcases r with ⟨_ | m, hm⟩
  · rw [consBody_zero hm]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
  · rw [consBody_add_one L C ⟨m, by omega⟩]
    dsimp only [C]
    split_ifs <;> first | rfl | omega

private lemma consBody_quermass_mixed {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    (L K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody K (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n)) =
      mixedQuermassintegral i L K := by
  let p0 : Fin n := ⟨0, by omega⟩
  let pk : Fin n := ⟨n - i - 1, by omega⟩
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then L else unitBall n
  rw [← mixedVolume_comp_perm (consBody K C) (Equiv.swap p0 pk), mixedQuermassintegral_def]
  congr 1; funext r
  have h_cons : ∀ q : Fin n,
      consBody K C q = if q.1 = 0 then K else if q.1 - 1 < n - i - 1 then L else unitBall n := by
    intro q
    rcases q with ⟨_ | m, hm⟩
    · rw [consBody_zero hm]; rfl
    · rw [consBody_add_one K C ⟨m, by omega⟩]; rfl
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  by_cases h1 : r = p0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), h_cons, h1]
    dsimp [p0, pk]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : r = pk
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), h_cons, h2]
      dsimp [p0, pk]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), h_cons]
      have hr0 : r.1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
      have hrk : r.1 ≠ n - i - 1 := fun h ↦ h2 (Fin.ext h)
      split_ifs <;> first | rfl | omega

private lemma orliczMultiple_quermass_id {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    orliczMultipleMixedVolume id
      (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then L else unitBall n) L K =
      mixedQuermassintegral i L K := by
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then L else unitBall n
  rw [orliczMultipleMixedVolume_def, ← consBody_quermass_mixed hn hi L K,
    mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [id_eq]
  rw [div_mul_cancel₀ _ (innerSupportFun_pos_of_zero_mem_interior h0L u).ne']

private lemma integral_log_ratio_id_le_orlicz {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMultipleMixedVolumeMeasure id C K L ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMultipleMixedVolumeMeasure φ C K L := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  let μ0 := normalizedOrliczMultipleMixedVolumeMeasure id C K L
  let μ1 := normalizedOrliczMultipleMixedVolumeMeasure φ C K L
  have : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure
      hn isOrliczFunction_id hC h0K h0L
  have : IsProbabilityMeasure μ1 :=
    isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L
  have hv0_pos : 0 < orliczMultipleMixedVolume id C L K :=
    orliczMultipleMixedVolume_pos hn isOrliczFunction_id hC h0L h0K
  have hv1_pos : 0 < orliczMultipleMixedVolume φ C L K :=
    orliczMultipleMixedVolume_pos hn hφ hC h0L h0K
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦
    φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) /
      (K.innerSupportFun u.1 / L.innerSupportFun u.1)
  have hf_cont : Continuous f :=
    Real.continuousOn_log.comp_continuous (continuous_sphere_innerSupportFun_div K h0L) fun u ↦
      (innerSupportFun_div_pos h0K h0L u).ne'
  have hg_cont : Continuous g :=
    (continuous_sphere_orlicz_ratio hφ h0K h0L).div
      (continuous_sphere_innerSupportFun_div K h0L) fun u ↦
      (innerSupportFun_div_pos h0K h0L u).ne'
  have hmono : ∀ u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ (f u - f v) * (g u - g v) := by
    intro u v
    let ru := K.innerSupportFun u.1 / L.innerSupportFun u.1
    let rv := K.innerSupportFun v.1 / L.innerSupportFun v.1
    have hru : 0 < ru := innerSupportFun_div_pos h0K h0L u
    have hrv : 0 < rv := innerSupportFun_div_pos h0K h0L v
    rcases le_total ru rv with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.log_le_log hru hle))
        (sub_nonpos.mpr (orlicz_div_monotoneOn hφ hru hrv hle))
    · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hrv hle))
        (sub_nonneg.mpr (orlicz_div_monotoneOn hφ hrv hru hle))
  have hcheb := chebyshev_association_prob
    (hf_cont.integrable_of_hasCompactSupport (μ := μ0) (HasCompactSupport.of_compactSpace _))
    (hg_cont.integrable_of_hasCompactSupport (μ := μ0) (HasCompactSupport.of_compactSpace _))
    ((hf_cont.mul hg_cont).integrable_of_hasCompactSupport (μ := μ0)
      (HasCompactSupport.of_compactSpace _))
    hmono
  have hint_g : ∫ u, g u ∂μ0 =
      orliczMultipleMixedVolume φ C L K / orliczMultipleMixedVolume id C L K := by
    dsimp only [μ0, g]
    rw [integral_normalizedOrliczMultipleMixedVolumeMeasure hn isOrliczFunction_id hC h0K h0L,
      integral_orliczMultipleMixedVolumeMeasure isOrliczFunction_id C h0K h0L,
      div_eq_inv_mul]
    congr 1
    rw [orliczMultipleMixedVolume_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [id_eq]
    have hKpos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
    have hLpos := (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'
    field_simp [hKpos, hLpos]
  have hint_fg : ∫ u, f u * g u ∂μ0 =
      (orliczMultipleMixedVolume φ C L K / orliczMultipleMixedVolume id C L K) *
        ∫ u, f u ∂μ1 := by
    dsimp only [μ0, μ1, g]
    rw [integral_normalizedOrliczMultipleMixedVolumeMeasure hn isOrliczFunction_id hC h0K h0L,
      integral_normalizedOrliczMultipleMixedVolumeMeasure hn hφ hC h0K h0L,
      integral_orliczMultipleMixedVolumeMeasure isOrliczFunction_id C h0K h0L,
      integral_orliczMultipleMixedVolumeMeasure hφ C h0K h0L]
    have hcongr : ∫ u,
        ((n : ℝ)⁻¹ * id (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
          L.innerSupportFun u.1) *
          (f u * (φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) /
            (K.innerSupportFun u.1 / L.innerSupportFun u.1))) ∂mixedAreaMeasure C =
        ∫ u,
          ((n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
            L.innerSupportFun u.1) * f u ∂mixedAreaMeasure C := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [id_eq]
      have hKpos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
      have hLpos := (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'
      field_simp [hKpos, hLpos]
    rw [hcongr]
    field_simp [hv0_pos.ne', hv1_pos.ne']
  rw [hint_g, hint_fg] at hcheb
  have hratio_pos : 0 < orliczMultipleMixedVolume φ C L K / orliczMultipleMixedVolume id C L K :=
    div_pos hv1_pos hv0_pos
  exact le_of_mul_le_mul_right (by linarith) hratio_pos

/-- **Orlicz logarithmic Minkowski inequality for quermassintegrals** (`main.tex:410-416`,
Corollary 4.4, eq. `(4.17)`): for $1 \le n$, $i < n$, $\varphi \in \Phi$, and convex bodies
$K, L \subset \mathbb{R}^n$ containing the origin in their interior,
$$\int_{S^{n-1}} \ln\left(\frac{h_K(u)}{h_L(u)}\right) d\overline{W}_{\varphi, i}(L, K)(u)
  \ge \frac{1}{n - i} \ln\left(\frac{W_i(K)}{W_i(L)}\right).$$ -/
theorem orlicz_log_minkowski_quermassintegral {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (1 / ((n - i : ℕ) : ℝ)) * Real.log (quermassintegralMixed i K / quermassintegralMixed i L) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure φ i L K := by
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then L else unitBall n
  have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set _) := fun j ↦ by
    dsimp only [C]; split_ifs
    · exact h0L
    · exact zero_mem_interior_unitBall n
  have h_step1 := integral_log_ratio_id_le_orlicz hn hφ hC h0K h0L
  have h_step2 : Real.log (mixedQuermassintegral i L K / quermassintegralMixed i L) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMultipleMixedVolumeMeasure id C K L := by
    have hent := orliczLogAF_entropy_bound hn isOrliczFunction_id hC h0K h0L
    simp only [id_eq] at hent
    rwa [orliczMultiple_quermass_id hn hi h0L, consBody_quermass_self hn hi L] at hent
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  have hwiL_pos : 0 < quermassintegralMixed i L :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0L⟩
  have hmq_pos : 0 < mixedQuermassintegral i L K := by
    rw [← consBody_quermass_mixed hn hi L K]
    exact mixedVolume_pos_of_nonempty_interior fun r ↦ by
      rcases r with ⟨_ | m, hm⟩
      · simpa [consBody_def] using ⟨0, h0K⟩
      · have hcm := hC ⟨m, by omega⟩
        simpa [consBody_def] using ⟨0, hcm⟩
  let m : ℕ := n - i
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
  have h_step3 : (1 / (m : ℝ)) * Real.log (quermassintegralMixed i K / quermassintegralMixed i L) ≤
      Real.log (mixedQuermassintegral i L K / quermassintegralMixed i L) := by
    rcases Nat.eq_or_lt_of_le (show 1 ≤ m by dsimp [m]; omega) with hm1 | hm2
    · have hi_eq : i = n - 1 := by dsimp [m] at hm1; omega
      have hmq_eq : mixedQuermassintegral i L K = quermassintegralMixed i K := by
        rw [mixedQuermassintegral_def, quermassintegralMixed_def]
        congr 1; funext r
        split_ifs <;> first | rfl | omega
      rw [← hm1, Nat.cast_one, div_one, one_mul, hmq_eq]
    · have hgen : quermassintegralMixed i L ^ (m - 1) * quermassintegralMixed i K ≤
          mixedQuermassintegral i L K ^ m := by
        have h := quermassintegralMixed_genMinkowski (n := n) (i := m) (by omega)
          (by dsimp [m]; omega) L K
        rwa [show n - m = i by dsimp [m]; omega] at h
      have h_div : quermassintegralMixed i K / quermassintegralMixed i L ≤
          (mixedQuermassintegral i L K / quermassintegralMixed i L) ^ m := by
        rw [div_pow, div_le_div_iff₀ hwiL_pos (pow_pos hwiL_pos m)]
        calc quermassintegralMixed i K * quermassintegralMixed i L ^ m
            = (quermassintegralMixed i L ^ (m - 1) * quermassintegralMixed i K) *
                quermassintegralMixed i L := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
              ring
          _ ≤ mixedQuermassintegral i L K ^ m * quermassintegralMixed i L :=
              mul_le_mul_of_nonneg_right hgen hwiL_pos.le
      have hlog := Real.log_le_log (div_pos hwiK_pos hwiL_pos) h_div
      rw [Real.log_pow] at hlog
      rw [one_div, inv_mul_le_iff₀ hm_pos]
      exact hlog
  rw [normalizedOrliczMixedQuermassintegralMeasure_def]
  exact h_step3.trans (h_step2.trans h_step1)

/-- **Dilate sufficiency for equality in Corollary 4.4 (`(4.17)`)**: for all $1 \le n$, $i < n$,
$\varphi \in \Phi$, and $c > 0$, setting $K = c L$ yields equality in `(4.17)`. -/
theorem orlicz_log_minkowski_quermassintegral_eq_of_smul {n : ℕ} (i : ℕ) (hn : 1 ≤ n) (hi : i < n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {c : ℝ} (hc : 0 < c) :
    (1 / ((n - i : ℕ) : ℝ)) *
        Real.log (quermassintegralMixed i (c • L) / quermassintegralMixed i L) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log ((c • L).innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure φ i L (c • L) := by
  have h0cL := zero_mem_interior_smul h0L hc
  have : IsProbabilityMeasure (normalizedOrliczMixedQuermassintegralMeasure φ i L (c • L)) :=
    isProbabilityMeasure_normalizedOrliczMixedQuermassintegralMeasure i hn hφ h0cL h0L
  have hratio : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (c • L).innerSupportFun u.1 / L.innerSupportFun u.1 = c := fun u ↦ by
    rw [innerSupportFun_smul hc.le, mul_div_cancel_right₀ _
      (innerSupportFun_pos_of_zero_mem_interior h0L u).ne']
  have hwiL_pos : 0 < quermassintegralMixed i L :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0L⟩
  have hm_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quermassintegralMixed_smul (Nat.le_of_lt hi) hc.le,
    mul_div_cancel_right₀ _ hwiL_pos.ne', Real.log_pow]
  simp_rw [hratio]
  rw [integral_const, probReal_univ, one_smul]
  field_simp [hm_ne]

/-- **Dilate equality characterization in Corollary 4.4 (`(4.17)`)**: for $1 \le n$, $i < n$,
$\varphi \in \Phi$, and convex bodies $K, L \subset \mathbb{R}^n$ containing the origin in their
interior, equality holds in `(4.17)` if and only if $K = c L$ for some $c > 0$. -/
theorem orlicz_log_minkowski_quermassintegral_eq_iff_smul {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    ((1 / ((n - i : ℕ) : ℝ)) * Real.log (quermassintegralMixed i K / quermassintegralMixed i L) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure φ i L K) ↔
      ∃ c : ℝ, 0 < c ∧ K = c • L := by
  constructor
  · intro heq
    rcases Nat.eq_or_lt_of_le (show i ≤ n - 1 by omega) with rfl | hi_lt_pred
    · let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
        fun j ↦ if j.1 < n - (n - 1) - 1 then L else unitBall n
      have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set _) := fun j ↦ by
        dsimp only [C]; split_ifs
        · exact h0L
        · exact zero_mem_interior_unitBall n
      have hmq_eq : mixedQuermassintegral (n - 1) L K = quermassintegralMixed (n - 1) K := by
        rw [mixedQuermassintegral_def, quermassintegralMixed_def]
        congr 1; funext r
        split_ifs <;> first | rfl | omega
      have hlhs_eq : (1 / ((n - (n - 1) : ℕ) : ℝ)) *
          Real.log (quermassintegralMixed (n - 1) K / quermassintegralMixed (n - 1) L) =
          Real.log (mixedQuermassintegral (n - 1) L K / quermassintegralMixed (n - 1) L) := by
        rw [show n - (n - 1) = 1 by omega, Nat.cast_one, div_one, one_mul, hmq_eq]
      have h_ent_id :
          Real.log (mixedQuermassintegral (n - 1) L K / quermassintegralMixed (n - 1) L) ≤
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure id (n - 1) L K := by
        have hent := orliczLogAF_entropy_bound hn isOrliczFunction_id hC h0K h0L
        simp only [id_eq] at hent
        rwa [orliczMultiple_quermass_id hn hi h0L, consBody_quermass_self hn hi L] at hent
      have h_mono_φ :
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure id (n - 1) L K ≤
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure φ (n - 1) L K :=
        integral_log_ratio_id_le_orlicz hn hφ hC h0K h0L
      have h_ent_eq :
          Real.log (mixedQuermassintegral (n - 1) L K / quermassintegralMixed (n - 1) L) =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure id (n - 1) L K := by
        apply le_antisymm h_ent_id
        linarith [h_mono_φ, heq, hlhs_eq]
      have h_ent_id' :
          Real.log (orliczMultipleMixedVolume id C L K / mixedVolume (consBody L C)) =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (id (K.innerSupportFun u.1 / L.innerSupportFun u.1))
            ∂normalizedOrliczMultipleMixedVolumeMeasure id C K L := by
        simp only [id_eq]
        rwa [orliczMultiple_quermass_id hn hi h0L, consBody_quermass_self hn hi L]
      obtain ⟨lam, hlam_pos, hae_ratio⟩ :=
        (orliczLogAF_entropy_bound_eq_iff_ae_const hn isOrliczFunction_id hC h0K h0L).mp h_ent_id'
      have harea_eq : mixedAreaMeasure C = areaMeasure 0 L := by
        rw [areaMeasure_def]
        congr 1; funext j
        dsimp only [C]
        rw [show n - (n - 1) - 1 = 0 by omega]
      rw [harea_eq] at hae_ratio
      exact ⟨lam, hlam_pos, eq_smul_of_ae_div_eq_areaMeasure_zero hn h0L hlam_pos.le hae_ratio⟩
    · have hn2 : 2 ≤ n := by omega
      let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
        fun j ↦ if j.1 < n - i - 1 then L else unitBall n
      have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set _) := fun j ↦ by
        dsimp only [C]; split_ifs
        · exact h0L
        · exact zero_mem_interior_unitBall n
      have hwiK_pos : 0 < quermassintegralMixed i K :=
        quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
      have hwiL_pos : 0 < quermassintegralMixed i L :=
        quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0L⟩
      have hmq_pos : 0 < mixedQuermassintegral i L K := by
        rw [← consBody_quermass_mixed hn hi L K]
        exact mixedVolume_pos_of_nonempty_interior fun r ↦ by
          rcases r with ⟨_ | m, hm⟩
          · simpa [consBody_def] using ⟨0, h0K⟩
          · have hcm := hC ⟨m, by omega⟩
            simpa [consBody_def] using ⟨0, hcm⟩
      let m : ℕ := n - i
      have hm2 : 2 ≤ m := by dsimp [m]; omega
      have hmn : m ≤ n := by dsimp [m]; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgen : quermassintegralMixed i L ^ (m - 1) * quermassintegralMixed i K ≤
          mixedQuermassintegral i L K ^ m := by
        have h := quermassintegralMixed_genMinkowski (n := n) (i := m) hm2 hmn L K
        rwa [show n - m = i by dsimp [m]; omega] at h
      have h_div : quermassintegralMixed i K / quermassintegralMixed i L ≤
          (mixedQuermassintegral i L K / quermassintegralMixed i L) ^ m := by
        rw [div_pow, div_le_div_iff₀ hwiL_pos (pow_pos hwiL_pos m)]
        calc quermassintegralMixed i K * quermassintegralMixed i L ^ m
            = (quermassintegralMixed i L ^ (m - 1) * quermassintegralMixed i K) *
                quermassintegralMixed i L := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
              ring
          _ ≤ mixedQuermassintegral i L K ^ m * quermassintegralMixed i L :=
              mul_le_mul_of_nonneg_right hgen hwiL_pos.le
      have h_step3 : (1 / (m : ℝ)) *
          Real.log (quermassintegralMixed i K / quermassintegralMixed i L) ≤
          Real.log (mixedQuermassintegral i L K / quermassintegralMixed i L) := by
        have hlog := Real.log_le_log (div_pos hwiK_pos hwiL_pos) h_div
        rw [Real.log_pow] at hlog
        rw [one_div, inv_mul_le_iff₀ hm_pos]
        exact hlog
      have h_ent_id : Real.log (mixedQuermassintegral i L K / quermassintegralMixed i L) ≤
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure id i L K := by
        have hent := orliczLogAF_entropy_bound hn isOrliczFunction_id hC h0K h0L
        simp only [id_eq] at hent
        rwa [orliczMultiple_quermass_id hn hi h0L, consBody_quermass_self hn hi L] at hent
      have h_mono_φ :
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure id i L K ≤
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure φ i L K :=
        integral_log_ratio_id_le_orlicz hn hφ hC h0K h0L
      have h_step3_eq : (1 / (m : ℝ)) *
          Real.log (quermassintegralMixed i K / quermassintegralMixed i L) =
          Real.log (mixedQuermassintegral i L K / quermassintegralMixed i L) := by
        apply le_antisymm h_step3
        linarith [h_ent_id, h_mono_φ, heq]
      have h_ent_eq : Real.log (mixedQuermassintegral i L K / quermassintegralMixed i L) =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
            ∂normalizedOrliczMixedQuermassintegralMeasure id i L K := by
        apply le_antisymm h_ent_id
        linarith [h_step3, h_mono_φ, heq]
      have h_gen_eq : mixedQuermassintegral (n - m) L K ^ m =
          quermassintegralMixed (n - m) L ^ (m - 1) * quermassintegralMixed (n - m) K := by
        rw [show n - m = i by dsimp [m]; omega]
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hm_pos.ne', ← Real.log_pow] at h_step3_eq
        have hpow_eq : quermassintegralMixed i K / quermassintegralMixed i L =
            (mixedQuermassintegral i L K / quermassintegralMixed i L) ^ m :=
          Real.log_injOn_pos (div_pos hwiK_pos hwiL_pos)
            (pow_pos (div_pos hmq_pos hwiL_pos) m) h_step3_eq
        rw [div_pow, div_eq_div_iff hwiL_pos.ne' (pow_pos hwiL_pos m).ne'] at hpow_eq
        have hcancel : (quermassintegralMixed i L ^ (m - 1) * quermassintegralMixed i K) *
            quermassintegralMixed i L =
            mixedQuermassintegral i L K ^ m * quermassintegralMixed i L := by
          calc (quermassintegralMixed i L ^ (m - 1) * quermassintegralMixed i K) *
                quermassintegralMixed i L
              = quermassintegralMixed i K * quermassintegralMixed i L ^ m := by
                conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
                ring
            _ = mixedQuermassintegral i L K ^ m * quermassintegralMixed i L := hpow_eq
        exact mul_right_cancel₀ hwiL_pos.ne' hcancel.symm
      obtain ⟨cL, xL, hcL_pos, hL_body'⟩ := isHomotheticSet_coe_iff.mp
        ((quermassintegralMixed_genMinkowski_eq_iff hm2 hmn ⟨0, h0L⟩ ⟨0, h0K⟩).mp h_gen_eq)
      let c : ℝ := cL⁻¹
      let x : EuclideanSpace ℝ (Fin n) := (-cL⁻¹) • xL
      have hc_pos : 0 < c := inv_pos.mpr hcL_pos
      have hK_body' : K = x +ᵥ c • L := by
        rw [eq_iff_innerSupportFun_eq]
        ext u
        rw [innerSupportFun_vadd, innerSupportFun_smul (inv_nonneg.mpr hcL_pos.le), hL_body',
          innerSupportFun_vadd, innerSupportFun_smul hcL_pos.le]
        dsimp only [x, c]
        rw [inner_smul_left, RCLike.conj_to_real]
        have hne : cL ≠ 0 := hcL_pos.ne'
        field_simp [hne]
        ring
      have h_ent_id' :
          Real.log (orliczMultipleMixedVolume id C L K / mixedVolume (consBody L C)) =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Real.log (id (K.innerSupportFun u.1 / L.innerSupportFun u.1))
            ∂normalizedOrliczMultipleMixedVolumeMeasure id C K L := by
        simp only [id_eq]
        rwa [orliczMultiple_quermass_id hn hi h0L, consBody_quermass_self hn hi L]
      obtain ⟨lam, hlam_pos, hae_ratio⟩ :=
        (orliczLogAF_entropy_bound_eq_iff_ae_const hn isOrliczFunction_id hC h0K h0L).mp h_ent_id'
      have harea_eq : mixedAreaMeasure C = areaMeasure (n - i - 1) L := by
        rw [areaMeasure_def]
      rw [harea_eq] at hae_ratio
      have hae_inner : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
          ∂areaMeasure (n - i - 1) L,
          ⟪x, u.1⟫ = (lam - c) * L.innerSupportFun u.1 := by
        refine hae_ratio.mono fun u hu ↦ ?_
        dsimp only [Function.const] at hu
        have hLu_pos := (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'
        have hKu : K.innerSupportFun u.1 = ⟪x, u.1⟫ + c * L.innerSupportFun u.1 := by
          rw [hK_body', innerSupportFun_vadd, innerSupportFun_smul hc_pos.le]
        rw [div_eq_iff hLu_pos, hKu] at hu
        linarith
      have hint_zero : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪x, u.1⟫ ∂areaMeasure (n - i - 1) L = 0 := by
        rw [areaMeasure_def]
        exact integral_inner_mixedAreaMeasure_eq_zero _ x
      have hint_rhs : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (lam - c) * L.innerSupportFun u.1 ∂areaMeasure (n - i - 1) L =
          (lam - c) * ((n : ℝ) * quermassintegralMixed i L) := by
        rw [integral_const_mul, ← harea_eq]
        have hmv := mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C
        rw [consBody_quermass_self hn hi L] at hmv
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hint_L : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            L.innerSupportFun u.1 ∂mixedAreaMeasure C =
            (n : ℝ) * quermassintegralMixed i L := by
          rw [hmv]; field_simp [hn_ne]
        rw [hint_L]
      rw [integral_congr_ae hae_inner, hint_rhs] at hint_zero
      have hprod_ne : (n : ℝ) * quermassintegralMixed i L ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hwiL_pos.ne'
      have hlam_c : lam - c = 0 := (mul_eq_zero.mp hint_zero).resolve_right hprod_ne
      have hae_x0 : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
          ∂areaMeasure (n - i - 1) L, ⟪x, u.1⟫ = 0 := by
        refine hae_inner.mono fun u hu ↦ ?_
        rw [hu, hlam_c, zero_mul]
      have hx0 : x = 0 :=
        eq_zero_of_ae_inner_areaMeasure_eq_zero hn2 (by omega : n - i - 1 ≤ n - 1) h0L hae_x0
      refine ⟨c, hc_pos, ?_⟩
      rw [hK_body', hx0, zero_vadd]
  · rintro ⟨c, hc, rfl⟩
    exact orlicz_log_minkowski_quermassintegral_eq_of_smul i hn hi hφ h0L hc

/-- **Remark 2 (`main.tex:123`, eq. `(1.2)`)**: setting $\varphi(x) = x^p$ with $p = 1$,
$r = n - 1$, $L_1 = \dots = L_n = L$, and $K_n = K$ yields Stancu's logarithmic Minkowski
inequality `(1.2)`. -/
theorem stancu_logMinkowski_of_orlicz_log_aleksandrovFenchel {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (1 / (n : ℝ)) * Real.log
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) /
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure id 0 L K := by
  have h := orlicz_log_minkowski_quermassintegral (i := 0) hn hn isOrliczFunction_id h0K h0L
  rwa [quermassintegralMixed_zero hn K, quermassintegralMixed_zero hn L, Nat.sub_zero] at h

/-- **Dilate equality characterization for Stancu's logarithmic Minkowski inequality (`(1.2)`)**:
for $1 \le n$ and convex bodies $K, L \subset \mathbb{R}^n$ containing the origin in their
interior, equality holds in `(1.2)` if and only if $K = c L$ for some $c > 0$. -/
theorem stancu_logMinkowski_eq_iff_smul {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    ((1 / (n : ℝ)) * Real.log
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) /
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure id 0 L K) ↔
      ∃ c : ℝ, 0 < c ∧ K = c • L := by
  have h := orlicz_log_minkowski_quermassintegral_eq_iff_smul (i := 0) hn hn
    isOrliczFunction_id h0K h0L
  rwa [quermassintegralMixed_zero hn K, quermassintegralMixed_zero hn L, Nat.sub_zero] at h

/-- **Special case 1 (`main.tex:98`)**: logarithmic Minkowski inequality for mixed volumes
($\varphi = \mathrm{id}$ in `(4.16)`). -/
theorem log_minkowski_mixedVolume {n : ℕ} (hn : 1 ≤ n)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.log (mixedVolume (consBody K C) / mixedVolume (consBody L C)) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMultipleMixedVolumeMeasure id C K L := by
  have h := orliczLogAF_entropy_bound hn isOrliczFunction_id hC h0K h0L
  simp only [id_eq] at h
  have horl : orliczMultipleMixedVolume id C L K = mixedVolume (consBody K C) := by
    rw [orliczMultipleMixedVolume_def, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [id_eq]
    rw [div_mul_cancel₀ _ (innerSupportFun_pos_of_zero_mem_interior h0L u).ne']
  rwa [horl] at h

/-- **$L_p$-multiple mixed volume** (`main.tex:295-297`, eq. `(4.4)`):
$$V_p(L_1, \dots, L_{n-1}, K_n, L_n)
  = \frac{1}{n} \int_{S^{n-1}} \left(\frac{h_{K_n}}{h_{L_n}}\right)^p h_{L_n}
    \, dS(L_1, \dots, L_{n-1}; u).$$
Note that in Section 4 equations `(4.4)` and `(4.5)`, the pair `(K_n, L_n)` places `K_n` in
the numerator and `L_n` in the denominator, opposite to Definition 3.1 equation `(3.1)` (where
`orliczMultipleMixedVolume φ C K L` puts `L` in the numerator and `K` in the denominator);
hence `lpMultipleMixedVolume p C K L` unfolds to
`orliczMultipleMixedVolume (fun t : ℝ ↦ t ^ p) C L K`. -/
@[expose] def lpMultipleMixedVolume {n : ℕ} (p : ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  orliczMultipleMixedVolume (fun t : ℝ ↦ t ^ p) C L K

/-- Definitional unfolding of `lpMultipleMixedVolume`. -/
theorem lpMultipleMixedVolume_def {n : ℕ} (p : ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpMultipleMixedVolume p C K L =
      orliczMultipleMixedVolume (fun t : ℝ ↦ t ^ p) C L K := rfl

/-- Integral representation of `lpMultipleMixedVolume` (`main.tex:296-297`, eq. `(4.4)`). -/
theorem lpMultipleMixedVolume_eq_integral {n : ℕ} (p : ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpMultipleMixedVolume p C K L =
      (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (K.innerSupportFun u.1 / L.innerSupportFun u.1) ^ p *
          L.innerSupportFun u.1 ∂mixedAreaMeasure C := by
  rw [lpMultipleMixedVolume_def, orliczMultipleMixedVolume_def]

/-- **Special case 2 (`main.tex:98`)**: $L_p$-logarithmic Minkowski inequality for $L_p$-mixed
volumes ($\varphi(t) = t^p$ with $p \ge 1$ in `(4.16)`). -/
theorem lp_log_minkowski_mixedVolume {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.log (orliczMultipleMixedVolume (fun t : ℝ ↦ t ^ p) C L K / mixedVolume (consBody L C)) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log ((K.innerSupportFun u.1 / L.innerSupportFun u.1) ^ p)
        ∂normalizedOrliczMultipleMixedVolumeMeasure (fun t : ℝ ↦ t ^ p) C K L :=
  orliczLogAF_entropy_bound hn (isOrliczFunction_rpow hp) hC h0K h0L

/-- **Special case 2 in $L_p$-multiple mixed volume form** (`main.tex:98`, eq. `(4.4)`):
$L_p$-logarithmic Minkowski inequality expressed directly in terms of
`lpMultipleMixedVolume`. -/
theorem lp_log_minkowski_multipleMixedVolume {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.log (lpMultipleMixedVolume p C K L / mixedVolume (consBody L C)) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log ((K.innerSupportFun u.1 / L.innerSupportFun u.1) ^ p)
        ∂normalizedOrliczMultipleMixedVolumeMeasure (fun t : ℝ ↦ t ^ p) C K L := by
  rw [lpMultipleMixedVolume_def]
  exact lp_log_minkowski_mixedVolume hn hp hC h0K h0L

/-- **Special case 3 (`main.tex:98`)**: logarithmic Minkowski inequality for quermassintegrals
($\varphi = \mathrm{id}$ in Corollary 4.4). -/
theorem log_minkowski_quermassintegral {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (1 / ((n - i : ℕ) : ℝ)) * Real.log (quermassintegralMixed i K / quermassintegralMixed i L) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure id i L K :=
  orlicz_log_minkowski_quermassintegral hn hi isOrliczFunction_id h0K h0L

/-- **Special case 4 (`main.tex:98`)**: $p$-logarithmic Minkowski inequality for $p$-mixed
quermassintegrals ($\varphi(t) = t^p$ with $p \ge 1$ in Corollary 4.4). -/
theorem lp_log_minkowski_quermassintegral {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {p : ℝ} (hp : 1 ≤ p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (1 / ((n - i : ℕ) : ℝ)) * Real.log (quermassintegralMixed i K / quermassintegralMixed i L) ≤
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure (fun t : ℝ ↦ t ^ p) i L K :=
  orlicz_log_minkowski_quermassintegral hn hi (isOrliczFunction_rpow hp) h0K h0L

end OrliczLogMinkowski

end Papers.arxiv_2304_01361

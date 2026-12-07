module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.Basic
public import PaperLib.Probability.LevyProcess.IsotropicStable.Covering

/-!
# Range Dimension Upper Bounds via Random Dyadic Cube Coverings (`arXiv:2312.13800`, Section 6)

This module formalizes the range upper bound of Kern–Pleschberger (`arXiv:2312.13800v2`,
Section 6) under standard Lean axioms, establishing almost sure upper bounds for the Euclidean
Hausdorff dimension `dimH` of the drifted range `rangeOn (fun t ↦ X t ω + f t) T` of an
isotropic `α`-stable Lévy process `X` in `ℝ^d` (`0 < α ≤ 2`) over any time set `T ⊆ [0, ∞)`
and any drift function `f : ℝ → ℝ^d` (requiring no measurability assumptions on `T` or `f`).

## Proof architecture

Given a cover of `graphOn f T` by `α`-parabolic cylinders
`[t_k, t_k + c_k] × ∏ [x_{k,j}, x_{k,j} + c_k^{1/α}]`, clamping the base time to `max t_k 0`
and applying the Pruitt–Taylor uniform expected dyadic cube-cover bound
(`ProbabilityTheory.exists_stable_expected_cube_cover`) at side length `c_k^{1/α}` produces a
random spatial cover of the drifted range over `T ∩ [t_k, t_k + c_k]` by at most `M_k(ω) · 2^d`
shifted subcubes of diameter at most `√d · c_k^{1/α}`. Summing expected `γ`-powers across the
cylinder cover transfers null `α`-parabolic Hausdorff `(γ / min α 1)`-measure of `graphOn f T`
to almost-sure null Euclidean `γ`-Hausdorff measure of `rangeOn (fun t ↦ X t ω + f t) T`, which
combines with the ambient bound `dimH (rangeOn _ T) ≤ d` to yield the sharp upper bound across
both regimes `α ∈ (0, 1]` and `α ∈ [1, 2]`.

## Main declarations

- `Papers.arxiv_2312_13800.thm_range_upper_bound`: unified extended-real almost-sure upper
  bound `dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤ (ENNReal.ofReal (min α 1) * φ_α) ⊓ d`.
- `Papers.arxiv_2312_13800.thm_range_upper_bound_le_one`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_one_le`: extended-real specializations to
  `α ∈ (0, 1]` and `α ∈ [1, 2]`.
- `Papers.arxiv_2312_13800.thm_range_upper_bound_toReal`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_toReal_le_one`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_toReal_one_le`: real-valued `.toReal` forms of
  the drifted range upper bound.

## Source correspondence

- `\label{thm:Range_dim_X+f_leq_dim_f}`: `Papers.arxiv_2312_13800.thm_range_upper_bound`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_le_one`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_one_le`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_toReal`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_toReal_le_one`,
  `Papers.arxiv_2312_13800.thm_range_upper_bound_toReal_one_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Shifted Dyadic Subcubes and Parabolic Diameter Comparisons -/

private def shiftedSubCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a : ℝ) (z : Fin d → ℤ)
    (b : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ j : Fin d,
    x j + ((z j : ℝ) + if b j then 1 else 0) * a ≤ y j ∧
    y j ≤ x j + ((z j : ℝ) + (if b j then 1 else 0) + 1) * a}

private lemma mem_iUnion_shiftedSubCube {d : ℕ} {x u v : EuclideanSpace ℝ (Fin d)} {a : ℝ}
    {z : Fin d → ℤ} (hu : u ∈ closedGridCube d a z)
    (hv : ∀ j : Fin d, x j ≤ v j ∧ v j ≤ x j + a) :
    u + v ∈ ⋃ b : Fin d → Bool, shiftedSubCube x a z b := by
  have hchoose : ∀ j : Fin d, ∃ b : Bool,
      x j + ((z j : ℝ) + if b then 1 else 0) * a ≤ (u + v) j ∧
      (u + v) j ≤ x j + ((z j : ℝ) + (if b then 1 else 0) + 1) * a := fun j ↦ by
    have huj := hu j; have hvj := hv j
    have hadd : (u + v) j = u j + v j := by simp
    by_cases hmid : u j + v j ≤ x j + ((z j : ℝ) + 1) * a
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hadd]
      exact ⟨by linarith [huj.1, hvj.1], hmid⟩
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, hadd]
      exact ⟨by linarith [hmid], by linarith [huj.2, hvj.2]⟩
  choose b hb using hchoose
  exact mem_iUnion.mpr ⟨b, fun j ↦ hb j⟩

private lemma ediam_shiftedSubCube_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 0 ≤ a)
    (z : Fin d → ℤ) (b : Fin d → Bool) :
    Metric.ediam (shiftedSubCube x a z b) ≤ ENNReal.ofReal (√d * a) := by
  refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) ha),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin d, dist (y₁ j) (y₂ j) ^ 2
      ≤ ∑ _j : Fin d, a ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have h1 := hy₁ j; have h2 := hy₂ j
        have hdj : |y₁ j - y₂ j| ≤ a := abs_le.mpr
          ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        rw [Real.dist_eq, sq_abs]
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg ha])
    _ = (d : ℝ) * a ^ 2 := by simp

private lemma c_rpow_le_diam_alphaParabolicCylinder_div_min {d : ℕ} [NeZero d] {α γ t c : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : c ∈ Ioc 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    c ^ (γ / α) ≤ Metric.diam (alphaParabolicCylinder d α t c x) ^ (γ / min α 1) := by
  rcases le_or_gt α 1 with hα1 | hα1
  · rw [min_eq_left hα1]
    exact Real.rpow_le_rpow hc.1.le (le_diam_alphaParabolicCylinder d α t hc.1.le x)
      (div_nonneg hγ.le hα.le)
  · rw [min_eq_right hα1.le, div_one,
      show γ / α = (1 / α) * γ by ring, Real.rpow_mul hc.1.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hc.1.le _)
      (rpow_le_diam_alphaParabolicCylinder t hc.1.le x) hγ.le

private lemma sqrt_mul_c_rpow_le_of_ediam_le {d : ℕ} [NeZero d] {α r t c : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hc : c ∈ Ioc 0 1) (x : EuclideanSpace ℝ (Fin d))
    (hediam : Metric.ediam (alphaParabolicCylinder d α t c x) ≤
      ENNReal.ofReal (min (r / (√d + 1)) ((r / (√d + 1)) ^ α))) :
    √d * c ^ (1 / α) ≤ r := by
  let u : ℝ := r / (√d + 1)
  have hu : 0 < u := div_pos hr (by positivity)
  have hdiam : Metric.diam (alphaParabolicCylinder d α t c x) ≤ min u (u ^ α) :=
    ENNReal.toReal_le_of_le_ofReal (le_min hu.le (Real.rpow_nonneg hu.le α)) hediam
  have hca : c ^ (1 / α) ≤ u := by
    rcases le_or_gt α 1 with hα1 | hα1
    · have hc_le : c ≤ u ^ α :=
        (le_diam_alphaParabolicCylinder d α t hc.1.le x).trans (hdiam.trans (min_le_right _ _))
      calc c ^ (1 / α) ≤ (u ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow hc.1.le hc_le (by positivity)
        _ = u := by rw [← Real.rpow_mul hu.le, mul_one_div_cancel hα.ne', Real.rpow_one]
    · exact (rpow_le_diam_alphaParabolicCylinder t hc.1.le x).trans (hdiam.trans (min_le_left _ _))
  calc √d * c ^ (1 / α) ≤ (√d + 1) * u :=
        mul_le_mul (by linarith) hca (Real.rpow_nonneg hc.1.le _) (by positivity)
    _ = r := mul_div_cancel₀ r (by positivity)

/-! ### Random Spatial Covers Induced by Parabolic Cylinder Covers -/

private lemma hausdorffPreMeasure_rangeOn_le_of_cylinder_cover {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ r : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hγ : 0 < γ) (hr : 0 < r)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) {η : ℝ≥0∞} (hη : 0 < η)
    (hP0 : parabolicHausdorffMeasure d α (γ / min α 1) (graphOn f T) = 0)
    {C_cov : ℝ} (hcov_fn : ∀ {s₀ c : ℝ}, 0 ≤ s₀ → 0 < c →
      ∃ (M : Ω → ℝ≥0∞) (S : Ω → Set (Fin d → ℤ)),
        Measurable M ∧ (∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal C_cov) ∧
        (∀ ω, (S ω).Finite ∧ ((S ω).ncard : ℝ≥0∞) ≤ M ω) ∧
        ∀ ω, ∀ t ∈ Icc s₀ (s₀ + c), X t ω ∈ ⋃ z ∈ S ω, closedGridCube d (c ^ (1 / α)) z) :
    ∃ G : Ω → ℝ≥0∞, Measurable G ∧
      (∫⁻ ω, G ω ∂P ≤
        ENNReal.ofReal C_cov * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (√d ^ γ)) * η) ∧
      ∀ ω : Ω,
        (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin d)))
          (_ : rangeOn (fun t ↦ X t ω + f t) T ⊆ ⋃ n, u n)
          (_ : ∀ n, Metric.ediam (u n) ≤ ENNReal.ofReal r),
          ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ γ) ≤ G ω := by
  classical
  let β : ℝ := γ / min α 1
  let δ : ℝ := min (r / (√d + 1)) ((r / (√d + 1)) ^ α)
  have hδ : 0 < δ := lt_min (div_pos hr (by positivity))
    (Real.rpow_pos_of_pos (div_pos hr (by positivity)) α)
  have hpre_lt : parabolicHausdorffPreMeasure d α β δ (graphOn f T) < η :=
    ((le_iSup₂ (f := fun δ₀ (_ : 0 < δ₀) ↦ parabolicHausdorffPreMeasure d α β δ₀ (graphOn f T))
      δ hδ).trans_eq hP0).trans_lt hη
  rw [parabolicHausdorffPreMeasure_def] at hpre_lt
  simp only [iInf_lt_iff] at hpre_lt
  obtain ⟨Q, hQcov, hQcyl, hQdiam, hQsum⟩ := hpre_lt
  let K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (√d ^ γ)
  let κ := (Fin d → ℤ) × (Fin d → Bool)
  have hpick : ∀ k : ℕ, ∃ (M : Ω → ℝ≥0∞) (V : Ω → κ → Set (EuclideanSpace ℝ (Fin d))),
      Measurable M ∧
      (∫⁻ ω, M ω ∂P ≤
        ENNReal.ofReal C_cov * K * (⨆ _ : (Q k).Nonempty, Metric.ediam (Q k) ^ β)) ∧
      (∀ ω, ∀ t ∈ T, WithLp.toLp 2 (t, f t) ∈ Q k → X t ω + f t ∈ ⋃ i, V ω i) ∧
      (∀ ω i, Metric.ediam (V ω i) ≤ ENNReal.ofReal r) ∧
      (∀ ω, ∑' i : κ, (⨆ _ : (V ω i).Nonempty, Metric.ediam (V ω i) ^ γ) ≤ M ω) := fun k ↦ by
    by_cases hk : (Q k).Nonempty
    · obtain ⟨tk, ck, xk, hck, hQk⟩ := isAlphaParabolicCylinder_iff.mp (hQcyl k hk)
      obtain ⟨Mk, Sk, hMk_meas, hMk_int, hSk_fin, hSk_cov⟩ :=
        hcov_fn (le_max_right tk 0) hck.1
      let wk : ℝ≥0∞ := K * (Metric.ediam (Q k) ^ β)
      let Vk : Ω → κ → Set (EuclideanSpace ℝ (Fin d)) :=
        fun ω p ↦ if p.1 ∈ Sk ω then shiftedSubCube xk (ck ^ (1 / α)) p.1 p.2 else ∅
      refine ⟨fun ω ↦ Mk ω * wk, Vk, hMk_meas.mul_const wk, ?_, ?_, ?_, ?_⟩
      · rw [lintegral_mul_const _ hMk_meas, iSup_pos hk]
        calc (∫⁻ ω, Mk ω ∂P) * wk ≤ ENNReal.ofReal C_cov * wk := mul_le_mul_left hMk_int wk
          _ = ENNReal.ofReal C_cov * K * Metric.ediam (Q k) ^ β := by dsimp [wk]; ring
      · intro ω t ht hpQ
        rw [hQk, mem_alphaParabolicCylinder_iff] at hpQ
        have ht_mem : t ∈ Icc (max tk 0) (max tk 0 + ck) :=
          ⟨max_le hpQ.1.1 (hT0 ht), hpQ.1.2.trans (add_le_add_left (le_max_left tk 0) ck)⟩
        obtain ⟨z, hzS, hz_cube⟩ := mem_iUnion₂.mp (hSk_cov ω t ht_mem)
        obtain ⟨b, hb⟩ := mem_iUnion.mp (mem_iUnion_shiftedSubCube hz_cube hpQ.2)
        exact mem_iUnion.mpr ⟨(z, b), by simpa [Vk, hzS] using hb⟩
      · intro ω p
        dsimp only [Vk]; split_ifs with hz
        · exact (ediam_shiftedSubCube_le xk (Real.rpow_nonneg hck.1.le (1 / α)) p.1 p.2).trans
            (ENNReal.ofReal_le_ofReal
              (sqrt_mul_c_rpow_le_of_ediam_le hX.alpha_pos hr hck xk (hQk ▸ hQdiam k)))
        · simp
      · intro ω
        let Fz : Finset (Fin d → ℤ) := ((hSk_fin ω).1).toFinset
        let Fp : Finset κ := Fz ×ˢ Finset.univ
        have hcard_Fz : (Fz.card : ℝ≥0∞) ≤ Mk ω := by
          have hnc : (Sk ω).ncard = Fz.card := Set.ncard_eq_toFinset_card (Sk ω) (hSk_fin ω).1
          exact hnc ▸ (hSk_fin ω).2
        have hterm : ∀ p ∈ Fp,
            (⨆ _ : (Vk ω p).Nonempty, Metric.ediam (Vk ω p) ^ γ) ≤
              ENNReal.ofReal (√d ^ γ) * Metric.ediam (Q k) ^ β := fun p _ ↦ by
          refine iSup_le fun _ ↦ ?_
          dsimp only [Vk]; split_ifs with hz
          · have hed := ediam_shiftedSubCube_le xk (Real.rpow_nonneg hck.1.le (1 / α)) p.1 p.2
            have hpow1 : Metric.ediam (shiftedSubCube xk (ck ^ (1 / α)) p.1 p.2) ^ γ ≤
                ENNReal.ofReal ((√d * ck ^ (1 / α)) ^ γ) :=
              (ENNReal.rpow_le_rpow hed hγ.le).trans_eq
                (ENNReal.ofReal_rpow_of_nonneg
                  (mul_nonneg (Real.sqrt_nonneg d) (Real.rpow_nonneg hck.1.le (1 / α))) hγ.le)
            have hpow2 : (√d * ck ^ (1 / α)) ^ γ ≤
                √d ^ γ * Metric.diam (alphaParabolicCylinder d α tk ck xk) ^ β := by
              rw [Real.mul_rpow (Real.sqrt_nonneg d) (Real.rpow_nonneg hck.1.le _),
                ← Real.rpow_mul hck.1.le, one_div_mul_eq_div]
              exact mul_le_mul_of_nonneg_left
                (c_rpow_le_diam_alphaParabolicCylinder_div_min hX.alpha_pos hγ hck xk)
                (by positivity)
            have htop_cyl := (isCompact_alphaParabolicCylinder d α tk ck xk).isBounded.ediam_ne_top
            refine hpow1.trans ((ENNReal.ofReal_le_ofReal hpow2).trans_eq ?_)
            rw [ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg
                (div_nonneg hγ.le (lt_min hX.alpha_pos zero_lt_one).le),
              Metric.diam, ENNReal.ofReal_toReal htop_cyl, hQk]
          · simp [ENNReal.zero_rpow_of_pos hγ]
        rw [tsum_eq_sum fun p hp ↦ by
          have hz : p.1 ∉ Sk ω := fun h ↦ hp (Finset.mem_product.mpr
            ⟨((hSk_fin ω).1).mem_toFinset.mpr h, Finset.mem_univ _⟩)
          simp [Vk, hz]]
        calc ∑ p ∈ Fp, (⨆ _ : (Vk ω p).Nonempty, Metric.ediam (Vk ω p) ^ γ)
            ≤ ∑ _p ∈ Fp, ENNReal.ofReal (√d ^ γ) * Metric.ediam (Q k) ^ β :=
              Finset.sum_le_sum hterm
          _ = (Fz.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d *
                (ENNReal.ofReal (√d ^ γ) * Metric.ediam (Q k) ^ β) := by
              have hFp_nat : Fp.card = Fz.card * 2 ^ d := by
                rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                  Finset.card_fin, Fintype.card_bool]
              have hFp : (Fp.card : ℝ≥0∞) = (Fz.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d := by
                exact_mod_cast hFp_nat
              rw [Finset.sum_const, nsmul_eq_mul, hFp]
          _ ≤ Mk ω * wk := by
              dsimp [wk, K]
              calc (Fz.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d *
                    (ENNReal.ofReal (√d ^ γ) * Metric.ediam (Q k) ^ β)
                  ≤ Mk ω * (2 : ℝ≥0∞) ^ d *
                    (ENNReal.ofReal (√d ^ γ) * Metric.ediam (Q k) ^ β) := by gcongr
                _ = Mk ω * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (√d ^ γ) *
                    Metric.ediam (Q k) ^ β) := by ring
    · refine ⟨fun _ ↦ 0, fun _ _ ↦ ∅, measurable_const, by simp [hk], ?_, by simp, by simp⟩
      intro ω t _ hpQ
      exact False.elim (hk ⟨_, hpQ⟩)
  choose M V hM_meas hM_int hV_cov hV_diam hV_sum using hpick
  refine ⟨fun ω ↦ ∑' k : ℕ, M k ω, Measurable.tsum hM_meas, ?_, fun ω ↦ ?_⟩
  · rw [lintegral_tsum fun k ↦ (hM_meas k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ ω, M k ω ∂P
        ≤ ∑' k : ℕ, ENNReal.ofReal C_cov * K *
            (⨆ _ : (Q k).Nonempty, Metric.ediam (Q k) ^ β) := tsum_le_tsum hM_int
      _ = (ENNReal.ofReal C_cov * K) *
            ∑' k : ℕ, (⨆ _ : (Q k).Nonempty, Metric.ediam (Q k) ^ β) := ENNReal.tsum_mul_left
      _ ≤ (ENNReal.ofReal C_cov * K) * η := mul_le_mul_right hQsum.le _
  · let e : Encodable (ℕ × κ) := Encodable.ofCountable (ℕ × κ)
    let R : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ (@Encodable.decode₂ (ℕ × κ) e n).elim ∅ (fun q ↦ V q.1 ω q.2)
    have hR_cov : rangeOn (fun t ↦ X t ω + f t) T ⊆ ⋃ n, R n := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_rangeOn_iff.mp hy
      have hpG : WithLp.toLp 2 (t, f t) ∈ graphOn f T :=
        mem_graphOn_iff.mpr ⟨ht, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hQcov hpG)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hV_cov k ω t ht hk)
      exact mem_iUnion.mpr ⟨@Encodable.encode (ℕ × κ) e (k, i),
        by simpa [R, @Encodable.decode₂_encode (ℕ × κ) e] using hi⟩
    have hR_diam : ∀ n, Metric.ediam (R n) ≤ ENNReal.ofReal r := fun n ↦ by
      cases h : @Encodable.decode₂ (ℕ × κ) e n with
      | none => simp [R, h]
      | some q => simpa [R, h] using hV_diam q.1 ω q.2
    have hinf : (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin d)))
          (_ : rangeOn (fun t ↦ X t ω + f t) T ⊆ ⋃ n, u n)
          (_ : ∀ n, Metric.ediam (u n) ≤ ENNReal.ofReal r),
          ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ γ) ≤
        ∑' n, ⨆ _ : (R n).Nonempty, Metric.ediam (R n) ^ γ :=
      iInf_le_of_le R <| iInf_le_of_le hR_cov <| iInf_le_of_le hR_diam le_rfl
    refine hinf.trans ?_
    rw [@tsum_decode₂_ediam_rpow _ _ (ℕ × κ) e γ (fun q ↦ V q.1 ω q.2),
      tsum_prod (f := fun k i ↦ ⨆ _ : (V k ω i).Nonempty, Metric.ediam (V k ω i) ^ γ)]
    exact tsum_le_tsum fun k ↦ hV_sum k ω

private lemma hausdorffMeasure_rangeOn_eq_zero_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hγ : 0 < γ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0)
    (hP0 : parabolicHausdorffMeasure d α (γ / min α 1) (graphOn f T) = 0) :
    ∀ᵐ ω ∂P, μH[γ] (rangeOn (fun t ↦ X t ω + f t) T) = 0 := by
  obtain ⟨C_cov, _, hcov_fn⟩ := exists_stable_expected_cube_cover hX
  have hseq : ∀ m : ℕ, ∃ G : Ω → ℝ≥0∞, Measurable G ∧
      (∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal C_cov * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (√d ^ γ)) *
        ((2 : ℝ≥0∞)⁻¹) ^ m) ∧
      ∀ ω : Ω,
        (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin d)))
          (_ : rangeOn (fun t ↦ X t ω + f t) T ⊆ ⋃ n, u n)
          (_ : ∀ n, Metric.ediam (u n) ≤ ENNReal.ofReal (((m : ℝ) + 1)⁻¹)),
          ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ γ) ≤ G ω := fun m ↦
    hausdorffPreMeasure_rangeOn_le_of_cylinder_cover hX hγ (by positivity) f hT0
      (pos_iff_ne_zero.mpr (pow_ne_zero m (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)))
      hP0 hcov_fn
  choose G hG_meas hG_int hG_le using hseq
  have hsum_meas : Measurable (fun ω ↦ ∑' m : ℕ, G m ω) := Measurable.tsum hG_meas
  have hsum_lt_top : ∫⁻ ω, (∑' m : ℕ, G m ω) ∂P < ⊤ := by
    rw [lintegral_tsum fun m ↦ (hG_meas m).aemeasurable]
    let K₀ : ℝ≥0∞ := ENNReal.ofReal C_cov * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (√d ^ γ))
    have hK₀_lt : K₀ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) ENNReal.ofReal_lt_top)
    calc ∑' m : ℕ, ∫⁻ ω, G m ω ∂P
        ≤ ∑' m : ℕ, K₀ * ((2 : ℝ≥0∞)⁻¹) ^ m := tsum_le_tsum hG_int
      _ = K₀ * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = K₀ * 2 := by rw [ENNReal.one_sub_inv_two, inv_inv]
      _ < ⊤ := ENNReal.mul_lt_top hK₀_lt ENNReal.ofNat_lt_top
  filter_upwards [ae_lt_top hsum_meas hsum_lt_top.ne] with ω hω_fin
  have hG_tend : Tendsto (fun m : ℕ ↦ G m ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω_fin.ne
  rw [Measure.hausdorffMeasure_apply]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hr_tend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  obtain ⟨m, hmG, hmr⟩ :=
    ((hG_tend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).and
      (hr_tend.eventually (gt_mem_nhds hr))).exists
  have hmono : (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin d)))
        (_ : rangeOn (fun t ↦ X t ω + f t) T ⊆ ⋃ n, u n)
        (_ : ∀ n, Metric.ediam (u n) ≤ r),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ γ) ≤
      (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin d)))
        (_ : rangeOn (fun t ↦ X t ω + f t) T ⊆ ⋃ n, u n)
        (_ : ∀ n, Metric.ediam (u n) ≤ ENNReal.ofReal (((m : ℝ) + 1)⁻¹)),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ γ) :=
    iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hdu ↦
      ⟨fun n ↦ (hdu n).trans hmr.le, le_rfl⟩
  exact hmono.trans ((hG_le m ω).trans hmG.le)

/-! ### Almost-Sure Upper Bounds on the Hausdorff Dimension of the Drifted Range -/

/-- Unified extended-real almost-sure upper bound on the Euclidean Hausdorff dimension of the
drifted range (`0 < α ≤ 2`): for any isotropic `α`-stable Lévy process `X` in `ℝ^d`, any time set
`T ⊆ [0, ∞)`, and any drift function `f : ℝ → ℝ^d`, almost surely
`dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤ (ENNReal.ofReal (min α 1) * φ_α) ⊓ d`, where
`φ_α = parabolicHausdorffDim d α (graphOn f T)`. -/
theorem thm_range_upper_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤
      (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ae_of_all P fun ω ↦ by simpa using dimH_rangeOn_le_dim 0 (fun t ↦ X t ω + f t) T
  have : NeZero d := ⟨hd⟩
  let mα : ℝ := min α 1
  have hmα_pos : 0 < mα := lt_min hX.alpha_pos zero_lt_one
  let B : ℝ≥0∞ := ENNReal.ofReal mα * parabolicHausdorffDim d α (graphOn f T)
  have hrat : ∀ q : ℚ, B < ENNReal.ofReal (q : ℝ) →
      ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤ ENNReal.ofReal (q : ℝ) := by
    intro q hBq
    have hq_pos : 0 < (q : ℝ) := by
      by_contra! hle
      exact not_lt_of_ge zero_le (hBq.trans_eq (ENNReal.ofReal_eq_zero.mpr hle))
    have hdim_lt : parabolicHausdorffDim d α (graphOn f T) < ENNReal.ofReal ((q : ℝ) / mα) := by
      by_contra! hge
      have hmul : ENNReal.ofReal mα * ENNReal.ofReal ((q : ℝ) / mα) ≤ B :=
        mul_le_mul_right hge (ENNReal.ofReal mα)
      rw [← ENNReal.ofReal_mul hmα_pos.le, mul_div_cancel₀ _ hmα_pos.ne'] at hmul
      exact not_lt_of_ge hmul hBq
    have hP0 : parabolicHausdorffMeasure d α ((q : ℝ) / mα) (graphOn f T) = 0 :=
      parabolicHausdorffMeasure_of_dim_lt_ofReal (div_nonneg hq_pos.le hmα_pos.le) hdim_lt
    filter_upwards [hausdorffMeasure_rangeOn_eq_zero_ae hX hq_pos f hT0 hP0] with ω hω0
    let qnn : ℝ≥0 := ⟨(q : ℝ), hq_pos.le⟩
    have h0' : μH[(qnn : ℝ)] (rangeOn (fun t ↦ X t ω + f t) T) ≠ ⊤ := by
      change μH[(q : ℝ)] (rangeOn (fun t ↦ X t ω + f t) T) ≠ ⊤; simp [hω0]
    exact (ENNReal.ofReal_coe_nnreal (p := qnn)).symm ▸ dimH_le_of_hausdorffMeasure_ne_top h0'
  have hae_all : ∀ᵐ ω ∂P, ∀ q : ℚ, B < ENNReal.ofReal (q : ℝ) →
      dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤ ENNReal.ofReal (q : ℝ) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hBq : B < ENNReal.ofReal (q : ℝ)
      · exact (hrat q hBq).mono fun _ h _ ↦ h
      · exact ae_of_all P fun _ h ↦ absurd h hBq
  filter_upwards [hae_all] with ω hω
  refine le_inf ?_ (dimH_rangeOn_le_dim d (fun t ↦ X t ω + f t) T)
  by_contra! hgt
  obtain ⟨g₁, hBg₁, hg₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
  obtain ⟨g₂, hg₁g₂, hg₂_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg₁_lt
  obtain ⟨q, hqg₁, hqg₂⟩ := exists_rat_btwn (show (g₁ : ℝ) < (g₂ : ℝ) from by exact_mod_cast hg₁g₂)
  have hq_nn : 0 ≤ (q : ℝ) := g₁.coe_nonneg.trans hqg₁.le
  have hBq : B < ENNReal.ofReal (q : ℝ) := by
    have hlt_q : ENNReal.ofReal (g₁ : ℝ) < ENNReal.ofReal (q : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (g₁.coe_nonneg.trans_lt hqg₁)).mpr hqg₁
    exact hBg₁.trans (ENNReal.ofReal_coe_nnreal ▸ hlt_q)
  have hq_lt : ENNReal.ofReal (q : ℝ) < dimH (rangeOn (fun t ↦ X t ω + f t) T) :=
    ((ENNReal.ofReal_lt_ofReal_iff (hq_nn.trans_lt hqg₂)).mpr hqg₂).trans
      (ENNReal.ofReal_coe_nnreal.trans_lt hg₂_lt)
  exact not_lt_of_ge (hω q hBq) hq_lt

/-- Extended-real almost-sure upper bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ (0, 1]`: almost surely `dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤ (α * φ_α) ⊓ d`,
where `φ_α = parabolicHausdorffDim d α (graphOn f T)`. -/
theorem thm_range_upper_bound_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤
      (ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) := by
  simpa [min_eq_left hα1] using thm_range_upper_bound hX f hT0

/-- Extended-real almost-sure upper bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ [1, 2]`: almost surely `dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤ φ_α ⊓ d`, where
`φ_α = parabolicHausdorffDim d α (graphOn f T)`. -/
theorem thm_range_upper_bound_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) ≤
      parabolicHausdorffDim d α (graphOn f T) ⊓ (d : ℝ≥0∞) := by
  simpa [min_eq_right hα1] using thm_range_upper_bound hX f hT0

/-- Real-valued almost-sure upper bound on the Hausdorff dimension of the drifted range
(`0 < α ≤ 2`): almost surely
`(dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal ≤ min (min α 1 * φ_α.toReal) d`. -/
theorem thm_range_upper_bound_toReal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal ≤
      min (min α 1 * (parabolicHausdorffDim d α (graphOn f T)).toReal) d := by
  have hmα_nn : 0 ≤ min α 1 := (lt_min hX.alpha_pos zero_lt_one).le
  have hφ_ne_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hX.alpha_pos (graphOn f T)
  have hmul_ne_top : ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top
  have hd_ne_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  filter_upwards [thm_range_upper_bound hX f hT0] with ω hω
  have hmono := ENNReal.toReal_mono (lt_of_le_of_lt inf_le_right hd_ne_top.lt_top).ne hω
  rwa [ENNReal.toReal_inf hmul_ne_top hd_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hmα_nn, ENNReal.toReal_natCast] at hmono

/-- Real-valued almost-sure upper bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ (0, 1]`: almost surely
`(dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal ≤ min (α * φ_α.toReal) d`. -/
theorem thm_range_upper_bound_toReal_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal ≤
      min (α * (parabolicHausdorffDim d α (graphOn f T)).toReal) d := by
  simpa [min_eq_left hα1] using thm_range_upper_bound_toReal hX f hT0

/-- Real-valued almost-sure upper bound on the Hausdorff dimension of the drifted range in the
regime `α ∈ [1, 2]`: almost surely
`(dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal ≤ min φ_α.toReal d`. -/
theorem thm_range_upper_bound_toReal_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal ≤
      min (parabolicHausdorffDim d α (graphOn f T)).toReal d := by
  simpa [min_eq_right hα1] using thm_range_upper_bound_toReal hX f hT0

end Papers.arxiv_2312_13800

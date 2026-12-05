module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07324.Defs

/-!
# Shadow Cost of Robustification and Proposition 2 Analysis (`arXiv:2312.07324`)

Formalizes the shadow cost of robustification and analyzes Proposition 2 of Brouillon et al.
(`arXiv:2312.07324`) inside `namespace Papers.arxiv_2312_07324`.

## Main declarations

* `polyBoundarySqDist`, `avgBoundarySqDist`, `mem_polyhedralSupport_add_smul_of_lt_polyBoundary`.
* `quadRisk_concaveOn`, `shadowCost`, `tendsto_quadRisk_diffQuot_shadowCost`,
  `quadRisk_sub_le_shadowCost_mul`, `shadowCost_antitone`.
* `prop2_diffQuot_ge_maxEigenvalue_eventually`, `prop2_shadowCost_ge_maxEigenvalue`.
* `exists_counterexample_prop2_strict_gt`, `exists_prop2_strict_gt_witness`.

## Source correspondence

* Eq. (17): `shadowCost`, `quadRisk_concaveOn`,
  `tendsto_quadRisk_diffQuot_shadowCost`.
* Proposition 2 (`\label{prop:lambda_is_big_enough_if_support_is}`, `main.tex:851-863, 1726-1772`):
  repaired `prop2_shadowCost_ge_maxEigenvalue` (`≥`) and `exists_counterexample_prop2_strict_gt`.

## Formalization Notes

* Literal Proposition 2 (`main.tex:856`, `arXiv:2312.07324`) asserts strict inequality
  `λ★(Q) > λ_max(Q)`; `exists_counterexample_prop2_strict_gt` exhibits a 1D positive-definite
  instance satisfying all hypotheses with `λ★(Q) = λ_max(Q) = 1`.
* Appendix proof (`main.tex:1745`) asserts `B_{Δε}(Q★) ⊆ B_{ε + Δε}(P̂)`, which fails under
  squared Wasserstein distance `W_2^2`; `prop2_shadowCost_ge_maxEigenvalue` repairs the proof via
  a uniform interior mass bound and symmetric `± t • w_max` coupling splits.
-/

open scoped ENNReal Filter InnerProductSpace Matrix RealInnerProductSpace Topology
open Filter MeasureTheory Optimization

public section

namespace Papers.arxiv_2312_07324

section BoundaryDistance

/-- Squared Euclidean distance from `ξ` to `polyBoundary H h` (`0` if empty). -/
@[expose]
noncomputable def polyBoundarySqDist {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - ζ‖ ^ 2) '' polyBoundary H h)

/-- Definitional unfolding of `polyBoundarySqDist`. -/
theorem polyBoundarySqDist_def {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    polyBoundarySqDist H h = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      sInf ((fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - ζ‖ ^ 2) '' polyBoundary H h) := rfl

/-- Evaluation formula for `polyBoundarySqDist`. -/
@[simp]
theorem polyBoundarySqDist_apply {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    polyBoundarySqDist H h ξ =
      sInf ((fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - ζ‖ ^ 2) '' polyBoundary H h) := rfl

/-- `polyBoundarySqDist` equals the squared `Metric.infDist` to `polyBoundary H h`. -/
theorem polyBoundarySqDist_eq_infDist_sq {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    polyBoundarySqDist H h ξ = Metric.infDist ξ (polyBoundary H h) ^ 2 := by
  by_cases hne : (polyBoundary H h).Nonempty
  · have hbdd : BddBelow ((fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ - ζ‖ ^ 2) ''
        polyBoundary H h) := ⟨0, by rintro _ ⟨ζ, _, rfl⟩; positivity⟩
    have hy0 : 0 ≤ polyBoundarySqDist H h ξ :=
      Real.sInf_nonneg (by rintro _ ⟨ζ, _, rfl⟩; positivity)
    refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
    · have hsqrt : Real.sqrt (polyBoundarySqDist H h ξ) ≤ Metric.infDist ξ (polyBoundary H h) :=
        (Metric.le_infDist hne).mpr fun ζ hζ ↦ Real.sqrt_le_iff.mpr
          ⟨dist_nonneg, by rw [dist_eq_norm]; exact csInf_le hbdd ⟨ζ, hζ, rfl⟩⟩
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt hy0] at hsq
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact pow_le_pow_left₀ Metric.infDist_nonneg
        (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hζ) 2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [polyBoundarySqDist_apply, hne, Metric.infDist_empty, Real.sInf_empty]

/-- Square root of `polyBoundarySqDist` equals `Metric.infDist` to `polyBoundary H h`. -/
theorem sqrt_polyBoundarySqDist_eq_infDist {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (polyBoundarySqDist H h ξ) = Metric.infDist ξ (polyBoundary H h) := by
  rw [polyBoundarySqDist_eq_infDist_sq, Real.sqrt_sq Metric.infDist_nonneg]

/-- `polyBoundarySqDist` is nonnegative. -/
theorem polyBoundarySqDist_nonneg {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ polyBoundarySqDist H h ξ := by
  rw [polyBoundarySqDist_eq_infDist_sq]; positivity

/-- Upper bound on `polyBoundarySqDist` from any boundary point. -/
theorem polyBoundarySqDist_le_sq_dist {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} (ξ : EuclideanSpace ℝ (Fin d)) {b : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ polyBoundary H h) : polyBoundarySqDist H h ξ ≤ ‖ξ - b‖ ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨ζ, _, rfl⟩; positivity⟩ ⟨b, hb, rfl⟩

/-- `polyBoundarySqDist` is continuous in `ξ`. -/
theorem continuous_polyBoundarySqDist {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) : Continuous (polyBoundarySqDist H h) := by
  rw [show polyBoundarySqDist H h = fun ξ ↦ Metric.infDist ξ (polyBoundary H h) ^ 2 from
    funext (polyBoundarySqDist_eq_infDist_sq H h)]
  exact (Metric.continuous_infDist_pt (polyBoundary H h)).pow 2

/-- Average squared distance from empirical samples `ξHat` to `polyBoundary H h`. -/
@[expose]
noncomputable def avgBoundarySqDist {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 : ℝ) / N) * ∑ i : Fin N, polyBoundarySqDist H h (ξHat i)

/-- Definitional unfolding of `avgBoundarySqDist`. -/
theorem avgBoundarySqDist_def {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ) :
    avgBoundarySqDist H h = fun ξHat : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ((1 : ℝ) / N) * ∑ i : Fin N, polyBoundarySqDist H h (ξHat i) := rfl

/-- Evaluation formula for `avgBoundarySqDist`. -/
@[simp]
theorem avgBoundarySqDist_apply {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) :
    avgBoundarySqDist H h ξHat =
      (N : ℝ)⁻¹ * ∑ i : Fin N, polyBoundarySqDist H h (ξHat i) := by
  simp [avgBoundarySqDist]

/-- `avgBoundarySqDist` is nonnegative. -/
theorem avgBoundarySqDist_nonneg {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ)
    (h : Fin nH → ℝ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ avgBoundarySqDist H h ξHat := by
  rw [avgBoundarySqDist_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ polyBoundarySqDist_nonneg H h (ξHat i))

/-- Any `ξ ∈ polyhedralSupport H h` at distance exceeding `r₀` from `polyBoundary H h` stays
in `polyhedralSupport H h` under perturbations `t • w` with `‖w‖ ≤ 1` and `|t| ≤ r₀`. -/
theorem mem_polyhedralSupport_add_smul_of_lt_polyBoundary {nH d : ℕ}
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξ w : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ polyhedralSupport H h) {r₀ t : ℝ}
    (hdist : ∀ b ∈ polyBoundary H h, r₀ < ‖ξ - b‖) (hw : ‖w‖ ≤ 1) (ht : |t| ≤ r₀) :
    ξ + t • w ∈ polyhedralSupport H h := by
  by_contra hnot
  rw [mem_polyhedralSupport_iff, Pi.le_def] at hnot
  push Not at hnot
  rcases hnot with ⟨k₀, hk₀⟩
  have hne : (Finset.univ : Finset (Fin nH)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ ξ + (θ * t) • w
  let φ : ℝ → ℝ := fun θ ↦ Finset.univ.sup' hne fun k ↦ (H *ᵥ (γ θ).ofLp) k - h k
  have hφ_cont : Continuous φ := by
    have h1 : Continuous (Finset.univ.sup' hne fun k (θ : ℝ) ↦ (H *ᵥ (γ θ).ofLp) k - h k) := by
      refine Continuous.finset_sup' hne fun k _ ↦ ?_
      have hγ : Continuous γ :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact ((((continuous_apply k).comp
        (Matrix.mulVecLin H).continuous_of_finiteDimensional).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp hγ).sub continuous_const
    convert h1 using 1
    ext θ
    simp [φ, Finset.sup'_apply]
  have hφ0 : φ 0 ≤ 0 := Finset.sup'_le hne _ fun k _ ↦ by
    simpa [φ, γ] using sub_nonpos.mpr ((mem_polyhedralSupport_iff.mp hξ) k)
  have hφ1 : 0 < φ 1 := (sub_pos.mpr (by simpa [γ] using hk₀)).trans_le
    (Finset.le_sup' (fun k ↦ (H *ᵥ (γ 1).ofLp) k - h k) (Finset.mem_univ k₀))
  obtain ⟨θ₀, hθ₀, hφ_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hφ_cont.continuousOn ⟨hφ0, hφ1.le⟩
  have hb_supp : γ θ₀ ∈ polyhedralSupport H h := fun k ↦ by
    have hk_le := Finset.le_sup' (fun j ↦ (H *ᵥ (γ θ₀).ofLp) j - h j) (Finset.mem_univ k)
    linarith [hφ_eq]
  obtain ⟨k₁, _, hk₁⟩ :=
    Finset.exists_mem_eq_sup' hne (fun k ↦ (H *ᵥ (γ θ₀).ofLp) k - h k)
  have hb_bnd : γ θ₀ ∈ polyBoundary H h := ⟨hb_supp, k₁, by linarith [hk₁.symm.trans hφ_eq]⟩
  have hnorm_le : ‖ξ - γ θ₀‖ ≤ r₀ := by
    rw [show ξ - γ θ₀ = -((θ₀ * t) • w) by simp [γ], norm_neg, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hθ₀.1]
    calc θ₀ * |t| * ‖w‖ ≤ 1 * r₀ * 1 :=
          mul_le_mul (mul_le_mul hθ₀.2 ht (abs_nonneg t) zero_le_one) hw
            (norm_nonneg w) (by linarith [abs_nonneg t])
      _ = r₀ := by ring
  exact not_lt_of_ge hnorm_le (hdist (γ θ₀) hb_bnd)

end BoundaryDistance

section ShadowCostConcavity

private lemma wassersteinBall_eq_transportAmbiguityBall {nH d N : ℕ}
    (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    transportAmbiguityBall
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) ε =
      wassersteinBall H h ξHat ε := by
  have hball := transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    (Ξ := EuclideanSpace ℝ (Fin d)) (p := 2) (by norm_num) (by simp)
    (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) hε
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show ε ^ (2⁻¹ : ℝ) = Real.sqrt ε by rw [Real.sqrt_eq_rpow, one_div]] at hball
  rwa [← wassersteinBall_def] at hball

private lemma measure_fst_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ : Measure (α × β)) : (c • μ).fst = c • μ.fst := by
  simp [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable]

private lemma measure_snd_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ : Measure (α × β)) : (c • μ).snd = c • μ.snd := by
  simp [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable]

private lemma mem_wassersteinBall_convComb {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ a b : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hQ₁ : Q₁ ∈ wassersteinBall H h ξHat ε₁) (hQ₂ : Q₂ ∈ wassersteinBall H h ξHat ε₂) :
    ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈
      wassersteinBall H h ξHat (a * ε₁ + b * ε₂) := by
  set P₀ := empiricalNoiseMeasure ξHat
  set ε := a * ε₁ + b * ε₂
  have hε : 0 ≤ ε := add_nonneg (mul_nonneg ha hε₁) (mul_nonneg hb hε₂)
  set Q := ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂
  have hprobQ : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, smul_eq_mul, hQ₁.1.measure_univ, hQ₂.1.measure_univ,
      mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hsuppQ : Q (polyhedralSupport H h)ᶜ = 0 := by simp [Q, hQ₁.2.1, hQ₂.2.1]
  let c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hball₁ := (wassersteinBall_eq_transportAmbiguityBall H h ξHat hε₁ ▸ hQ₁).2.2
  have hball₂ := (wassersteinBall_eq_transportAmbiguityBall H h ξHat hε₂ ▸ hQ₂).2.2
  have hcostQ : TauCeti.transportCost c P₀ Q ≤ ENNReal.ofReal ε := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ0 : (0 : ℝ) < (δ : ℝ) := hδ
    obtain ⟨π₁, hπ₁, hc₁⟩ := TauCeti.transportCost_lt_iff.mp (hball₁.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hε₁ hδ0)).mpr
        (lt_add_of_pos_right ε₁ hδ0)))
    obtain ⟨π₂, hπ₂, hc₂⟩ := TauCeti.transportCost_lt_iff.mp (hball₂.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hε₂ hδ0)).mpr
        (lt_add_of_pos_right ε₂ hδ0)))
    have hπ : TauCeti.IsCoupling (ENNReal.ofReal a • π₁ + ENNReal.ofReal b • π₂) P₀ Q := ⟨by
      rw [Measure.fst_add, measure_fst_smul, measure_fst_smul, hπ₁.1, hπ₂.1, ← add_smul,
        ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul], by
      rw [Measure.snd_add, measure_snd_smul, measure_snd_smul, hπ₁.2, hπ₂.2]⟩
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hε hδ0.le]
    refine (TauCeti.transportCost_le_lintegral hπ c).trans ?_
    simp only [lintegral_add_measure, lintegral_smul_measure]
    calc ENNReal.ofReal a * ∫⁻ z, c z ∂π₁ + ENNReal.ofReal b * ∫⁻ z, c z ∂π₂
        ≤ ENNReal.ofReal a * ENNReal.ofReal (ε₁ + (δ : ℝ)) +
            ENNReal.ofReal b * ENNReal.ofReal (ε₂ + (δ : ℝ)) :=
          add_le_add (mul_le_mul' le_rfl hc₁.le) (mul_le_mul' le_rfl hc₂.le)
      _ = ENNReal.ofReal (a * (ε₁ + (δ : ℝ)) + b * (ε₂ + (δ : ℝ))) := by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha (add_nonneg hε₁ hδ0.le))
              (mul_nonneg hb (add_nonneg hε₂ hδ0.le))]
      _ = ENNReal.ofReal (ε + (δ : ℝ)) := by congr 1; nlinarith [hab]
  exact (wassersteinBall_eq_transportAmbiguityBall H h ξHat hε).symm ▸ ⟨hprobQ, hsuppQ, hcostQ⟩

/-- Worst-case quadratic risk `ε ↦ quadRisk H h ξHat ε Q` is concave on `[0, ∞)`. -/
theorem quadRisk_concaveOn {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) (Q : Matrix (Fin d) (Fin d) ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun ε ↦ quadRisk H h ξHat ε Q) := by
  refine ⟨convex_Ici 0, fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  have hε : 0 ≤ a * ε₁ + b * ε₂ := add_nonneg (mul_nonneg ha hε₁) (mul_nonneg hb hε₂)
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp
  obtain ⟨_, ⟨Q₁, hQ₁, rfl⟩, hlt₁⟩ := exists_lt_of_lt_csSup
    ((wassersteinBall_nonempty hN hξ hε₁).image _) (sub_lt_self (quadRisk H h ξHat ε₁ Q) hδ)
  obtain ⟨_, ⟨Q₂, hQ₂, rfl⟩, hlt₂⟩ := exists_lt_of_lt_csSup
    ((wassersteinBall_nonempty hN hξ hε₂).image _) (sub_lt_self (quadRisk H h ξHat ε₂ Q) hδ)
  have hint : ∀ {ε' : ℝ} {Q' : Measure (EuclideanSpace ℝ (Fin d))}, 0 ≤ ε' →
      Q' ∈ wassersteinBall H h ξHat ε' → Integrable f Q' := fun hε' hQ' ↦
    integrable_of_mem_wassersteinBall_of_quadGrowth hN hε' hQ' (measurable_quadForm Q)
      (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q i j|)
      (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q ξ)
  let Qcomb := ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂
  have hint_comb : ∫ ξ, f ξ ∂Qcomb = a * ∫ ξ, f ξ ∂Q₁ + b * ∫ ξ, f ξ ∂Q₂ := by
    rw [integral_add_measure ((hint hε₁ hQ₁).smul_measure ENNReal.ofReal_ne_top)
        ((hint hε₂ hQ₂).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  have hle_sup : ∫ ξ, f ξ ∂Qcomb ≤ quadRisk H h ξHat (a * ε₁ + b * ε₂) Q :=
    quadRisk_def H h ξHat _ Q ▸ le_csSup (bddAbove_quadRisk_set hN ξHat hε Q)
      ⟨Qcomb, mem_wassersteinBall_convComb hε₁ hε₂ ha hb hab hQ₁ hQ₂, rfl⟩
  have hcomb_ge := add_le_add (mul_le_mul_of_nonneg_left hlt₁.le ha)
    (mul_le_mul_of_nonneg_left hlt₂.le hb)
  nlinarith [hab, hle_sup, hint_comb, hcomb_ge]

/-- Right-hand derivative (shadow cost) of `ε ↦ quadRisk H h ξHat ε Q`. -/
@[expose]
noncomputable def shadowCost {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun Δε : ℝ ↦
    (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε) '' Set.Ioi 0)

/-- Definitional unfolding of `shadowCost`. -/
theorem shadowCost_def {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    shadowCost H h ξHat ε Q = sSup ((fun Δε : ℝ ↦
      (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε) '' Set.Ioi 0) := rfl

/-- Evaluation formula for `shadowCost`. -/
@[simp]
theorem shadowCost_apply {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    shadowCost H h ξHat ε Q = sSup ((fun Δε : ℝ ↦
      (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε) '' Set.Ioi 0) := rfl

/-- Right difference quotients of `quadRisk` at `ε ≥ 0` are antitone on `Set.Ioi 0`. -/
theorem quadRisk_diffQuot_antitoneOn {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε : ℝ} (hε : 0 ≤ ε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    AntitoneOn (fun Δε : ℝ ↦
      (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε) (Set.Ioi 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hle
  have h1 : 0 < Δ₁ := hΔ₁
  have h2 : 0 < Δ₂ := hΔ₂
  have hsec := (quadRisk_concaveOn hN hξ Q).neg.secant_mono (a := ε) (x := ε + Δ₁) (y := ε + Δ₂)
    hε (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
    (by linarith) (by linarith) (by linarith)
  simp only [Pi.neg_apply, add_sub_cancel_left] at hsec
  rw [show (-quadRisk H h ξHat (ε + Δ₁) Q - -quadRisk H h ξHat ε Q) / Δ₁ =
      -((quadRisk H h ξHat (ε + Δ₁) Q - quadRisk H h ξHat ε Q) / Δ₁) by ring,
    show (-quadRisk H h ξHat (ε + Δ₂) Q - -quadRisk H h ξHat ε Q) / Δ₂ =
      -((quadRisk H h ξHat (ε + Δ₂) Q - quadRisk H h ξHat ε Q) / Δ₂) by ring] at hsec
  linarith

/-- Right difference quotients of `quadRisk` are nonnegative. -/
theorem quadRisk_diffQuot_nonneg {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε Δε : ℝ} (hε : 0 ≤ ε) (hΔ : 0 ≤ Δε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε :=
  div_nonneg (sub_nonneg.mpr (quadRisk_mono_eps hN hξ hε (le_add_of_nonneg_right hΔ) Q)) hΔ

/-- For `0 < ε` and `0 < Δε`, the right difference quotient is bounded above by
`(quadRisk H h ξHat ε Q - quadRisk H h ξHat 0 Q) / ε`. -/
theorem quadRisk_diffQuot_le_slope_zero {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε Δε : ℝ} (hε : 0 < ε) (hΔ : 0 < Δε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε ≤
      (quadRisk H h ξHat ε Q - quadRisk H h ξHat 0 Q) / ε := by
  have hanti := (quadRisk_concaveOn hN hξ Q).slope_anti_adjacent (x := 0) (y := ε)
    (z := ε + Δε) le_rfl (Set.mem_Ici.mpr (by linarith)) hε (by linarith)
  simpa only [add_sub_cancel_left, sub_zero] using hanti

/-- For `0 < ε`, right difference quotients of `quadRisk` on `Set.Ioi 0` are bounded above. -/
theorem bddAbove_quadRisk_diffQuot {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε : ℝ} (hε : 0 < ε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove ((fun Δε : ℝ ↦
      (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε) '' Set.Ioi 0) :=
  ⟨_, by rintro _ ⟨Δε, hΔε, rfl⟩; exact quadRisk_diffQuot_le_slope_zero hN hξ hε hΔε Q⟩

/-- For `0 < ε`, `shadowCost H h ξHat ε Q` is nonnegative. -/
theorem shadowCost_nonneg {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε : ℝ} (hε : 0 < ε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ shadowCost H h ξHat ε Q :=
  (quadRisk_diffQuot_nonneg hN hξ hε.le zero_le_one Q).trans
    (le_csSup (bddAbove_quadRisk_diffQuot hN hξ hε Q) ⟨1, zero_lt_one, rfl⟩)

/-- For `0 < ε`, right difference quotients of `quadRisk` converge to `shadowCost` as
`Δε → 0⁺`. -/
theorem tendsto_quadRisk_diffQuot_shadowCost {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε : ℝ} (hε : 0 < ε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun Δε : ℝ ↦ (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε)
      (𝓝[>] 0) (𝓝 (shadowCost H h ξHat ε Q)) := by
  let g : ℝ → ℝ := fun Δε ↦ (quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q) / Δε
  have hanti := quadRisk_diffQuot_antitoneOn hN hξ hε.le Q
  have hbdd := bddAbove_quadRisk_diffQuot hN hξ hε Q
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨_, ⟨δ₀, hδ₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (⟨g 1, 1, zero_lt_one, rfl⟩ : (g '' Set.Ioi 0).Nonempty)
    (sub_lt_self (sSup (g '' Set.Ioi 0)) hη)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ₀, hδ₀, fun Δε hΔ_ball hΔ_pos ↦ ?_⟩
  have hΔ_lt : Δε < δ₀ := (le_abs_self Δε).trans_lt (by simpa [Real.dist_eq] using hΔ_ball)
  have hle_sup : g Δε ≤ shadowCost H h ξHat ε Q := le_csSup hbdd ⟨Δε, hΔ_pos, rfl⟩
  have hge_δ₀ : g δ₀ ≤ g Δε := hanti hΔ_pos hδ₀ hΔ_lt.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [shadowCost_apply H h ξHat ε Q]

/-- Tangent upper bound `quadRisk (ε + Δε) - quadRisk ε ≤ shadowCost ε * Δε` for `0 < ε` and
`0 ≤ Δε`. -/
theorem quadRisk_sub_le_shadowCost_mul {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε Δε : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δε)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q ≤ shadowCost H h ξHat ε Q * Δε := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · simp
  · exact (div_le_iff₀ hΔpos).mp
      (le_csSup (bddAbove_quadRisk_diffQuot hN hξ hε Q) ⟨Δε, hΔpos, rfl⟩)

/-- `shadowCost` is antitone in `ε` on `(0, ∞)`. -/
theorem shadowCost_antitone {nH d N : ℕ} (hN : 0 < N) {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    shadowCost H h ξHat ε₂ Q ≤ shadowCost H h ξHat ε₁ Q := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · refine csSup_le ⟨_, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨Δ₂, hΔ₂, rfl⟩
    have h2 : 0 < Δ₂ := hΔ₂
    have hslope := (quadRisk_concaveOn hN hξ Q).slope_anti_adjacent (x := ε₁) (y := ε₂)
      (z := ε₂ + Δ₂) hε₁.le (Set.mem_Ici.mpr (by linarith)) hlt (by linarith)
    have hle_sc := le_csSup (bddAbove_quadRisk_diffQuot hN hξ hε₁ Q)
      ⟨ε₂ - ε₁, sub_pos.mpr hlt, rfl⟩
    dsimp only at hle_sc
    rw [add_sub_cancel] at hle_sc
    simp only [add_sub_cancel_left] at hslope
    exact hslope.trans hle_sc

end ShadowCostConcavity

section RepairedProp2

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (u - v)) (norm_sub_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma integrable_dSq_of_lintegral_lt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} {r : ℝ} (hr : 0 ≤ r)
    (hlt : ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂π < ENNReal.ofReal r) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π ∧
      ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π ≤ r := by
  have hlin : ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π < ENNReal.ofReal r := by
    refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) hlt
    rw [edist_dist, dist_eq_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
  have hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π := by
    refine ⟨(((continuous_fst.sub continuous_snd).norm).pow 2).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa [Real.norm_eq_abs, abs_sq] using hlin.trans_le le_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hr hlin.le

private lemma integral_split4 {α : Type*} [MeasurableSpace α] {μc μs : Measure α}
    {T₁ T₂ : α → α} (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {f : α → ℝ} (hf_meas : Measurable f)
    (hfc : Integrable f μc) (hfs : Integrable f μs)
    (hf₁ : Integrable (fun x ↦ f (T₁ x)) μs) (hf₂ : Integrable (fun x ↦ f (T₂ x)) μs) :
    ∫ x, f x ∂(μc + ENNReal.ofReal c₁ • μs + ENNReal.ofReal c₂ • μs.map T₁ +
        ENNReal.ofReal c₂ • μs.map T₂) =
      ∫ x, f x ∂μc + ∫ x, (c₁ * f x + c₂ * f (T₁ x) + c₂ * f (T₂ x)) ∂μs := by
  have hm₁ := (integrable_map_measure hf_meas.aestronglyMeasurable hT₁.aemeasurable).mpr hf₁
  have hm₂ := (integrable_map_measure hf_meas.aestronglyMeasurable hT₂.aemeasurable).mpr hf₂
  have h1 := hfc.add_measure (hfs.smul_measure (c := ENNReal.ofReal c₁) ENNReal.ofReal_ne_top)
  have h2 := h1.add_measure (hm₁.smul_measure (c := ENNReal.ofReal c₂) ENNReal.ofReal_ne_top)
  have h12 : Integrable (fun x ↦ c₁ * f x + c₂ * f (T₁ x)) μs :=
    (hfs.const_mul c₁).add (hf₁.const_mul c₂)
  rw [integral_add_measure h2 (hm₂.smul_measure (c := ENNReal.ofReal c₂) ENNReal.ofReal_ne_top),
    integral_add_measure h1 (hm₁.smul_measure (c := ENNReal.ofReal c₂) ENNReal.ofReal_ne_top),
    integral_add_measure hfc (hfs.smul_measure (c := ENNReal.ofReal c₁) ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂,
    integral_map hT₁.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hT₂.aemeasurable hf_meas.aestronglyMeasurable,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    integral_add h12 (hf₂.const_mul c₂), integral_add (hfs.const_mul c₁) (hf₁.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma exists_interior_mass_lower_bound {nH d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} (hε : 0 ≤ ε) (hΞ : IsFullDimPolytope H h)
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) (hgap : ε < avgBoundarySqDist H h ξHat) :
    ∃ (r₀ δ : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      0 < r₀ ∧ 0 < δ ∧ MeasurableSet S ∧ S ⊆ polyhedralSupport H h ∧
      (∀ ξ ∈ S, ∀ b ∈ polyBoundary H h, r₀ < ‖ξ - b‖) ∧
      ∀ Q' ∈ wassersteinBall H h ξHat ε, δ ≤ (Q' S).toReal := by
  let Ξ := polyhedralSupport H h
  let bndΞ := polyBoundary H h
  let P₀ := empiricalNoiseMeasure ξHat
  have hP₀_prob : IsProbabilityMeasure P₀ := isProbabilityMeasure_empiricalNoiseMeasure hN ξHat
  have hbnd_ne : bndΞ.Nonempty := nonempty_polyBoundary_of_isBounded hd hΞ.nonempty hΞ.2
  have hbnd_comp : IsCompact bndΞ := isCompact_polyBoundary_of_isBounded hΞ.2
  let gap : ℝ := avgBoundarySqDist H h ξHat - ε
  have hgap_pos : 0 < gap := sub_pos.mpr hgap
  let distB : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Metric.infDist ξ bndΞ
  let S₁ : ℝ := ((1 : ℝ) / N) * ∑ i : Fin N, distB (ξHat i)
  have hS₁ : 0 ≤ S₁ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Metric.infDist_nonneg)
  let r₀ : ℝ := gap / (4 * (S₁ + 1))
  have hr₀ : 0 < r₀ := div_pos hgap_pos (by linarith)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (max (distB ξ - r₀) 0) ^ 2
  have hψ_cont : Continuous ψ :=
    ((Metric.continuous_infDist_pt bndΞ).sub continuous_const |>.max continuous_const).pow 2
  have havg_ψ : ε + gap / 2 ≤ ((1 : ℝ) / N) * ∑ i : Fin N, ψ (ξHat i) := by
    have hψ_pt : ∀ x : ℝ, 0 ≤ x → x ^ 2 - 2 * r₀ * x ≤ (max (x - r₀) 0) ^ 2 := fun x hx ↦ by
      by_cases hxr : r₀ ≤ x
      · rw [max_eq_left (sub_nonneg.mpr hxr)]; nlinarith [sq_nonneg r₀]
      · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hxr).le), zero_pow (by norm_num)]; nlinarith
    have hsum_ge : (∑ i : Fin N, polyBoundarySqDist H h (ξHat i)) -
        2 * r₀ * ∑ i : Fin N, distB (ξHat i) ≤ ∑ i : Fin N, ψ (ξHat i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [polyBoundarySqDist_eq_infDist_sq]
      exact hψ_pt (distB (ξHat i)) Metric.infDist_nonneg
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / N)
    rw [show (1 / (N : ℝ)) * ((∑ i : Fin N, polyBoundarySqDist H h (ξHat i)) -
        2 * r₀ * ∑ i : Fin N, distB (ξHat i)) = avgBoundarySqDist H h ξHat - 2 * r₀ * S₁ by
        rw [avgBoundarySqDist_def]; dsimp [S₁]; ring] at hmul
    have h2r : 2 * r₀ * S₁ ≤ gap / 2 := by
      calc 2 * r₀ * S₁ = (gap / 2) * (S₁ / (S₁ + 1)) := by dsimp [r₀]; field_simp; ring
        _ ≤ (gap / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
        _ = gap / 2 := mul_one _
    linarith [show avgBoundarySqDist H h ξHat - gap / 2 = ε + gap / 2 by dsimp [gap]; ring]
  have hbdd_ψ : BddAbove (ψ '' Ξ) := hΞ.isCompact.bddAbove_image hψ_cont.continuousOn
  let M_ψ : ℝ := sSup (ψ '' Ξ) + 1
  have hM_ψ_pos : 0 < M_ψ := by
    obtain ⟨ξ₀, hξ₀⟩ := hΞ.nonempty
    linarith [(sq_nonneg _).trans (le_csSup hbdd_ψ ⟨ξ₀, hξ₀, rfl⟩)]
  have hψ_le_M : ∀ ξ ∈ Ξ, ψ ξ ≤ M_ψ := fun ξ hξm ↦
    (le_csSup hbdd_ψ ⟨ξ, hξm, rfl⟩).trans (by dsimp [M_ψ]; linarith)
  let δ : ℝ := (gap / 4) / M_ψ
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ ∈ Ξ | ∀ b ∈ bndΞ, r₀ < ‖ξ - b‖}
  have hS_eq : S = Ξ ∩ {ξ | r₀ < distB ξ} := by
    ext ξ; refine ⟨fun ⟨h1, hd1⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, hlt⟩ ↦ ⟨h1, fun b hb ↦ ?_⟩⟩
    · obtain ⟨b₀, hb₀, hinf⟩ := hbnd_comp.exists_infDist_eq_dist hbnd_ne ξ
      dsimp [distB]; rw [hinf, dist_eq_norm]; exact hd1 b₀ hb₀
    · exact hlt.trans_le (by simpa [distB, dist_eq_norm] using Metric.infDist_le_dist_of_mem hb)
  have hS_meas : MeasurableSet S := hS_eq ▸ (measurableSet_polyhedralSupport H h).inter
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt bndΞ)).measurableSet
  refine ⟨r₀, δ, S, hr₀, div_pos (by linarith) hM_ψ_pos, hS_meas, fun _ h ↦ h.1,
    fun _ h ↦ h.2, fun Q' hQ' ↦ ?_⟩
  have hprobQ' : IsProbabilityMeasure Q' := hQ'.1
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp
    ((wassersteinBall_eq_transportAmbiguityBall H h ξHat hε ▸ hQ').2.2.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (show 0 < ε + gap / 4 by linarith)).mpr (by linarith)))
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨hint_norm, hint_norm_le⟩ := integrable_dSq_of_lintegral_lt (by linarith) hπ_lt
  have hae_fst : ∀ᵐ z ∂π, z.1 ∈ Ξ := hπ.measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_iff.mpr (empiricalNoiseMeasure_mem_wassersteinBall hN hξ hε).2.1)
  have hae_snd : ∀ᵐ z ∂π, z.2 ∈ Ξ :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hQ'.2.1)
  have hint_ψ_P₀ : Integrable ψ P₀ := integrable_finiteProbMeasure ξHat (fun _ ↦ (1 : ℝ) / N) ψ
  have hψ_P₀_eq : ∫ x, ψ x ∂P₀ = ((1 : ℝ) / N) * ∑ i : Fin N, ψ (ξHat i) := by
    rw [show P₀ = finiteProbMeasure ξHat (fun _ ↦ (1 : ℝ) / N) from rfl,
      integral_finiteProbMeasure ξHat (fun _ ↦ by positivity) ψ]
    simp [smul_eq_mul, ← Finset.mul_sum]
  let indS : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator (fun _ ↦ M_ψ)
  have hint_ind_Q' : Integrable indS Q' := (integrable_const M_ψ).indicator hS_meas
  have hae_ineq : ∀ᵐ z ∂π, ψ z.1 ≤ ‖z.1 - z.2‖ ^ 2 + indS z.2 := by
    filter_upwards [hae_fst, hae_snd] with z hz1 hz2
    by_cases hzS : z.2 ∈ S
    · dsimp [indS]; rw [Set.indicator_of_mem hzS]; linarith [hψ_le_M z.1 hz1, sq_nonneg ‖z.1 - z.2‖]
    · dsimp [indS]; rw [Set.indicator_of_notMem hzS, add_zero]
      have hnot : ¬ ∀ b ∈ bndΞ, r₀ < ‖z.2 - b‖ := fun hforall ↦ hzS ⟨hz2, hforall⟩
      push Not at hnot; obtain ⟨b, hb, hble⟩ := hnot
      have hdb2 : distB z.2 ≤ r₀ :=
        (Metric.infDist_le_dist_of_mem hb).trans (by simpa [dist_eq_norm] using hble)
      have htri := Metric.infDist_le_infDist_add_dist (s := bndΞ) (x := z.1) (y := z.2)
      rw [dist_eq_norm] at htri
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (norm_nonneg _)) 2
  have hint_mono := integral_mono_ae (hπ.integrable_comp_fst hint_ψ_P₀)
    (hint_norm.add (hπ.integrable_comp_snd hint_ind_Q')) hae_ineq
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_add hint_norm (hπ.integrable_comp_snd hint_ind_Q'),
    hπ.integral_comp_fst hint_ψ_P₀.aestronglyMeasurable, hψ_P₀_eq,
    hπ.integral_comp_snd hint_ind_Q'.aestronglyMeasurable,
    show ∫ y, indS y ∂Q' = M_ψ * (Q' S).toReal by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real_def]; ring]
    at hint_mono
  exact (div_le_iff₀ hM_ψ_pos).mpr (by linarith)

private noncomputable def symmSplitMeasure {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (α t : ℝ) (Q' : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Q'.restrict Sᶜ + ENNReal.ofReal (1 - α) • Q'.restrict S +
    ENNReal.ofReal (α / 2) • (Q'.restrict S).map (fun y ↦ y + t • w) +
    ENNReal.ofReal (α / 2) • (Q'.restrict S).map (fun y ↦ y - t • w)

private lemma symmSplitMeasure_mem_ball {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} (hε : 0 ≤ ε) {w : EuclideanSpace ℝ (Fin d)} (hw_norm : ‖w‖ = 1)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ polyhedralSupport H h)
    (hS_dist : ∀ ξ ∈ S, ∀ b ∈ polyBoundary H h, r₀ < ‖ξ - b‖)
    {Q' : Measure (EuclideanSpace ℝ (Fin d))} (hQ' : Q' ∈ wassersteinBall H h ξHat ε)
    (hQ'_mass : δ ≤ (Q' S).toReal) {Δε η : ℝ} (hΔε0 : 0 < Δε) (hΔε_le : Δε ≤ δ * r₀ ^ 2)
    (hη : 0 < η) :
    symmSplitMeasure S w (δ / (Q' S).toReal) (Real.sqrt (Δε / δ)) Q' ∈
      wassersteinBall H h ξHat (ε + Δε + η) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Ξ := polyhedralSupport H h
  let P₀ := empiricalNoiseMeasure ξHat
  have hP₀_prob : IsProbabilityMeasure P₀ := isProbabilityMeasure_empiricalNoiseMeasure hN ξHat
  have hprobQ' : IsProbabilityMeasure Q' := hQ'.1
  let mS : ℝ := (Q' S).toReal
  let α : ℝ := δ / mS
  have hα1 : α ≤ 1 := (div_le_one (hδ.trans_le hQ'_mass)).mpr hQ'_mass
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hα2 : 0 ≤ α / 2 := div_nonneg (div_nonneg hδ.le ENNReal.toReal_nonneg) (by norm_num)
  have hαmS : α * mS = δ := div_mul_cancel₀ δ (hδ.trans_le hQ'_mass).ne'
  let t : ℝ := Real.sqrt (Δε / δ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_le : t ≤ r₀ := Real.sqrt_le_iff.mpr ⟨hr₀.le, (div_le_iff₀ hδ).mpr (by linarith)⟩
  have hδt_sq : δ * t ^ 2 = Δε := by
    rw [Real.sq_sqrt (div_nonneg hΔε0.le hδ.le), mul_div_cancel₀ _ hδ.ne']
  let T_plus : E → E := fun y ↦ y + t • w
  let T_minus : E → E := fun y ↦ y - t • w
  have hTp_meas : Measurable T_plus := (continuous_id.add continuous_const).measurable
  have hTm_meas : Measurable T_minus := (continuous_id.sub continuous_const).measurable
  let Q'_S := Q'.restrict S
  let Q'_Sc := Q'.restrict Sᶜ
  let Q'' := symmSplitMeasure S w α t Q'
  have hQ'_split : Q'_S + Q'_Sc = Q' := Measure.restrict_add_restrict_compl hS_meas
  have hQ'_univ : Q' S + Q' Sᶜ = 1 := by
    have h1 : Q'_S Set.univ + Q'_Sc Set.univ = (Q'_S + Q'_Sc) Set.univ := rfl
    rwa [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hQ'_split, measure_univ] at h1
  have hprobQ'' : IsProbabilityMeasure Q'' := ⟨by
    have hSc_u : Q'_Sc Set.univ = Q' Sᶜ := Measure.restrict_apply_univ _
    have hS_u : Q'_S Set.univ = Q' S := Measure.restrict_apply_univ _
    have hTp_u : (Q'_S.map T_plus) Set.univ = Q' S := by
      rw [Measure.map_apply hTp_meas MeasurableSet.univ, Set.preimage_univ, hS_u]
    have hTm_u : (Q'_S.map T_minus) Set.univ = Q' S := by
      rw [Measure.map_apply hTm_meas MeasurableSet.univ, Set.preimage_univ, hS_u]
    change (Q'_Sc + ENNReal.ofReal (1 - α) • Q'_S + ENNReal.ofReal (α / 2) • Q'_S.map T_plus +
      ENNReal.ofReal (α / 2) • Q'_S.map T_minus) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, hSc_u, hS_u, hTp_u, hTm_u]
    rw [add_assoc (Q' Sᶜ), add_assoc (Q' Sᶜ), ← add_mul, ← add_mul,
      ← ENNReal.ofReal_add h1α hα2, ← ENNReal.ofReal_add (by linarith) hα2,
      show 1 - α + α / 2 + α / 2 = 1 by ring, ENNReal.ofReal_one, one_mul, add_comm, hQ'_univ]⟩
  have hΞ_meas : MeasurableSet Ξ := measurableSet_polyhedralSupport H h
  have hsuppQ'' : Q'' Ξᶜ = 0 := by
    have hres0 : ∀ A : Set E, (Q'.restrict A) Ξᶜ = 0 := fun A ↦ by
      rw [Measure.restrict_apply hΞ_meas.compl]
      exact measure_mono_null Set.inter_subset_left hQ'.2.1
    have hmap0 : ∀ {T : E → E}, Measurable T → (∀ y ∈ S, T y ∈ Ξ) → (Q'_S.map T) Ξᶜ = 0 :=
      fun {T} hTm hT_supp ↦ by
        rw [Measure.map_apply hTm hΞ_meas.compl, Measure.restrict_apply (hTm hΞ_meas.compl)]
        have hempty : T ⁻¹' Ξᶜ ∩ S = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy ↦ hy.1 (hT_supp y hy.2)
        rw [hempty, measure_empty]
    have hTp_supp : ∀ y ∈ S, T_plus y ∈ Ξ := fun y hy ↦
      mem_polyhedralSupport_add_smul_of_lt_polyBoundary (hS_sub hy) (hS_dist y hy)
        hw_norm.le (by rwa [abs_of_nonneg ht0])
    have hTm_supp : ∀ y ∈ S, T_minus y ∈ Ξ := fun y hy ↦ by
      rw [show T_minus y = y + (-t) • w by simp [T_minus, sub_eq_add_neg, neg_smul]]
      exact mem_polyhedralSupport_add_smul_of_lt_polyBoundary (hS_sub hy) (hS_dist y hy)
        hw_norm.le (by rwa [abs_neg, abs_of_nonneg ht0])
    change (Q'_Sc + ENNReal.ofReal (1 - α) • Q'_S + ENNReal.ofReal (α / 2) • Q'_S.map T_plus +
      ENNReal.ofReal (α / 2) • Q'_S.map T_minus) Ξᶜ = 0
    simp only [add_apply, smul_apply, smul_eq_mul, hmap0 hTp_meas hTp_supp,
      hmap0 hTm_meas hTm_supp, mul_zero, add_zero]
    dsimp only [Q'_Sc, Q'_S]
    rw [hres0 Sᶜ, hres0 S]; simp
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp
    ((wassersteinBall_eq_transportAmbiguityBall H h ξHat hε ▸ hQ').2.2.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (show 0 < ε + η by linarith)).mpr (by linarith)))
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨hint_π, hint_π_le⟩ := integrable_dSq_of_lintegral_lt (by linarith) hπ_lt
  let ES : Set (E × E) := Prod.snd ⁻¹' S
  have hES : MeasurableSet ES := hS_meas.preimage measurable_snd
  let π_S := π.restrict ES
  let π_Sc := π.restrict ESᶜ
  let Φ_plus : E × E → E × E := Prod.map id T_plus
  let Φ_minus : E × E → E × E := Prod.map id T_minus
  have hΦp_meas : Measurable Φ_plus := measurable_id.prodMap hTp_meas
  have hΦm_meas : Measurable Φ_minus := measurable_id.prodMap hTm_meas
  let π'' : Measure (E × E) := π_Sc + ENNReal.ofReal (1 - α) • π_S +
    ENNReal.ofReal (α / 2) • π_S.map Φ_plus + ENNReal.ofReal (α / 2) • π_S.map Φ_minus
  have hπ_split : π_S + π_Sc = π := Measure.restrict_add_restrict_compl hES
  have hπ_snd_res : ∀ {B : Set E}, MeasurableSet B → (π.restrict (Prod.snd ⁻¹' B)).snd =
      Q'.restrict B := fun hB ↦ by
    ext A hA
    rw [Measure.snd_apply hA, Measure.restrict_apply (measurable_snd hA), ← Set.preimage_inter,
      ← Measure.snd_apply (hA.inter hB), hπ.snd_eq, Measure.restrict_apply hA]
  have hπS_snd : π_S.snd = Q'_S := hπ_snd_res hS_meas
  have hπSc_snd : π_Sc.snd = Q'_Sc := hπ_snd_res hS_meas.compl
  have hπ''_coup : TauCeti.IsCoupling π'' P₀ Q'' := by
    refine ⟨?_, ?_⟩
    · have hfst : ∀ {T : E → E}, Measurable T → (π_S.map (Prod.map id T)).fst = π_S.fst :=
        fun hTm ↦ by
          rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap hTm)]; rfl
      rw [Measure.fst_add, Measure.fst_add, Measure.fst_add, measure_fst_smul, measure_fst_smul,
        measure_fst_smul, hfst hTp_meas, hfst hTm_meas, add_assoc (π_Sc.fst), add_assoc (π_Sc.fst),
        ← add_smul, ← add_smul, ← ENNReal.ofReal_add h1α hα2,
        ← ENNReal.ofReal_add (by linarith) hα2,
        show 1 - α + α / 2 + α / 2 = 1 by ring, ENNReal.ofReal_one, one_smul, add_comm,
        ← Measure.fst_add, hπ_split, hπ.fst_eq]
    · have hsnd : ∀ {T : E → E}, Measurable T → (π_S.map (Prod.map id T)).snd = Q'_S.map T :=
        fun {T} hTm ↦ by
          rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap hTm),
            show Prod.snd ∘ Prod.map id T = T ∘ Prod.snd from rfl,
            ← Measure.map_map hTm measurable_snd, ← hπS_snd]; rfl
      rw [Measure.snd_add, Measure.snd_add, Measure.snd_add, measure_snd_smul, measure_snd_smul,
        measure_snd_smul, hπSc_snd, hπS_snd, hsnd hTp_meas, hsnd hTm_meas]; rfl
  let dSq : E × E → ℝ := fun z ↦ ‖z.1 - z.2‖ ^ 2
  have hdSq_meas : Measurable dSq := (((continuous_fst.sub continuous_snd).norm).pow 2).measurable
  have htw : ‖t • w‖ ^ 2 = t ^ 2 := by rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hdSq_shift : ∀ s : ℝ, |s| = t → Integrable (fun z : E × E ↦ dSq (z.1, z.2 + s • w)) π_S :=
    fun s hs ↦ ((hint_π.restrict.const_mul 2).add (integrable_const (2 * t ^ 2))).mono'
      ((hdSq_meas.comp (measurable_id.prodMap
        (continuous_id.add continuous_const).measurable)).aestronglyMeasurable)
      (ae_of_all π_S fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsw : ‖s • w‖ ^ 2 = t ^ 2 := by rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs, hs]
        calc dSq (z.1, z.2 + s • w) = ‖(z.1 - z.2) - s • w‖ ^ 2 := by
              simp [dSq, show z.1 - (z.2 + s • w) = (z.1 - z.2) - s • w by abel]
          _ ≤ 2 * dSq z + 2 * t ^ 2 := by rw [← hsw]; exact norm_sub_sq_le_two _ _)
  have hint_dSq_Tp : Integrable (fun z ↦ dSq (Φ_plus z)) π_S := hdSq_shift t (abs_of_nonneg ht0)
  have hint_dSq_Tm : Integrable (fun z ↦ dSq (Φ_minus z)) π_S := by
    rw [show (fun z ↦ dSq (Φ_minus z)) = fun z ↦ dSq (z.1, z.2 + (-t) • w) from
      funext fun ⟨x, y⟩ ↦ by simp [Φ_minus, T_minus, sub_eq_add_neg, neg_smul]]
    exact hdSq_shift (-t) (by rw [abs_neg, abs_of_nonneg ht0])
  have hint_π'' : Integrable dSq π'' :=
    (((hint_π.restrict.add_measure (hint_π.restrict.smul_measure ENNReal.ofReal_ne_top)).add_measure
      (((integrable_map_measure hdSq_meas.aestronglyMeasurable hΦp_meas.aemeasurable).mpr
        hint_dSq_Tp).smul_measure ENNReal.ofReal_ne_top)).add_measure
      (((integrable_map_measure hdSq_meas.aestronglyMeasurable hΦm_meas.aemeasurable).mpr
        hint_dSq_Tm).smul_measure ENNReal.ofReal_ne_top))
  have hpt_dSq : ∀ z : E × E,
      (1 - α) * dSq z + (α / 2) * dSq (Φ_plus z) + (α / 2) * dSq (Φ_minus z) =
        dSq z + α * t ^ 2 := fun z ↦ by
    dsimp [dSq, Φ_plus, Φ_minus, T_plus, T_minus]
    rw [show z.1 - (z.2 + t • w) = (z.1 - z.2) - t • w by abel,
      show z.1 - (z.2 - t • w) = (z.1 - z.2) + t • w by abel,
      norm_sub_sq_real (z.1 - z.2) (t • w), norm_add_sq_real (z.1 - z.2) (t • w), htw]; ring
  have hint_dSq_π'' : ∫ z, dSq z ∂π'' = ∫ z, dSq z ∂π + Δε := by
    rw [integral_split4 hΦp_meas hΦm_meas h1α hα2 hdSq_meas hint_π.restrict hint_π.restrict
      hint_dSq_Tp hint_dSq_Tm]
    simp_rw [hpt_dSq]
    rw [integral_add hint_π.restrict (integrable_const _), integral_const, smul_eq_mul,
      show π_S.real Set.univ = mS by
        rw [Measure.real_def]; dsimp [π_S, ES, mS]
        rw [Measure.restrict_apply_univ, ← Measure.snd_apply hS_meas, hπ.snd_eq],
      ← add_assoc, ← integral_add_measure hint_π.restrict hint_π.restrict, add_comm π_Sc π_S,
      hπ_split, show mS * (α * t ^ 2) = Δε by rw [← mul_assoc, mul_comm mS α, hαmS, hδt_sq]]
  have hcostQ'' : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) P₀ Q'' ≤
      ENNReal.ofReal (ε + Δε + η) := by
    refine (TauCeti.transportCost_le_lintegral hπ''_coup _).trans ?_
    have hl_eq : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π'' = ENNReal.ofReal (∫ z, dSq z ∂π'') := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_π'' (ae_of_all π'' fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [edist_dist, dist_eq_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hl_eq, hint_dSq_π'']
    exact ENNReal.ofReal_le_ofReal (by linarith [hint_π_le])
  exact (wassersteinBall_eq_transportAmbiguityBall H h ξHat (ε := ε + Δε + η)
    (by linarith)).symm ▸ ⟨hprobQ'', hsuppQ'', hcostQ''⟩

private lemma symmSplitMeasure_quad_eq {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian)
    {w : EuclideanSpace ℝ (Fin d)} (hw_norm : ‖w‖ = 1)
    (hw_quad : w.ofLp ⬝ᵥ Q *ᵥ w.ofLp = maxEigenvalue Q hQ)
    {δ : ℝ} (hδ : 0 < δ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    {Q' : Measure (EuclideanSpace ℝ (Fin d))} (hQ' : Q' ∈ wassersteinBall H h ξHat ε)
    (hQ'_mass : δ ≤ (Q' S).toReal) {Δε : ℝ} (hΔε0 : 0 < Δε) :
    ∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂(symmSplitMeasure S w (δ / (Q' S).toReal)
        (Real.sqrt (Δε / δ)) Q') =
      (∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂Q') + maxEigenvalue Q hQ * Δε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hprobQ' : IsProbabilityMeasure Q' := hQ'.1
  let mS : ℝ := (Q' S).toReal
  let α : ℝ := δ / mS
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one (hδ.trans_le hQ'_mass)).mpr hQ'_mass)
  have hα2 : 0 ≤ α / 2 := div_nonneg (div_nonneg hδ.le ENNReal.toReal_nonneg) (by norm_num)
  have hαmS : α * mS = δ := div_mul_cancel₀ δ (hδ.trans_le hQ'_mass).ne'
  let t : ℝ := Real.sqrt (Δε / δ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hδt_sq : δ * t ^ 2 = Δε := by
    rw [Real.sq_sqrt (div_nonneg hΔε0.le hδ.le), mul_div_cancel₀ _ hδ.ne']
  let T_plus : E → E := fun y ↦ y + t • w
  let T_minus : E → E := fun y ↦ y - t • w
  have hTp_meas : Measurable T_plus := (continuous_id.add continuous_const).measurable
  have hTm_meas : Measurable T_minus := (continuous_id.sub continuous_const).measurable
  let Q'_S := Q'.restrict S
  let Q'_Sc := Q'.restrict Sᶜ
  have hQ'_split : Q'_S + Q'_Sc = Q' := Measure.restrict_add_restrict_compl hS_meas
  let q : E → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp
  have hq_meas : Measurable q := measurable_quadForm Q
  let Cq : ℝ := ∑ i, ∑ j, |Q i j|
  have hint_q_Q' : Integrable q Q' := integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ'
    hq_meas (C₁ := 0) (C₂ := Cq) (fun ξ _ ↦ by simpa [Cq] using quadForm_abs_le_opNorm_norm_sq Q ξ)
  have hint_n_Q' : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) Q' :=
    integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ' (continuous_norm.pow 2).measurable
      (C₁ := 0) (C₂ := 1) (fun ξ _ ↦ by rw [zero_add, one_mul, abs_of_nonneg (sq_nonneg _)])
  have hq_shift_int : ∀ s : ℝ, |s| = t → Integrable (fun ξ : E ↦ q (ξ + s • w)) Q'_S := by
    intro s hs
    refine ((hint_n_Q'.restrict.const_mul (2 * Cq)).add
      (integrable_const (2 * Cq * t ^ 2))).mono'
      (hq_meas.comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      (ae_of_all Q'_S fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsw : ‖-(s • w)‖ ^ 2 = t ^ 2 := by
      rw [norm_neg, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, hs]
    have hnorm2 : ‖ξ + s • w‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 + 2 * t ^ 2 := by
      rw [show ξ + s • w = ξ - -(s • w) by abel, ← hsw]; exact norm_sub_sq_le_two _ _
    have hCq0 : 0 ≤ Cq := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hnorm2 hCq0
    dsimp [Pi.add_apply]; linarith [quadForm_abs_le_opNorm_norm_sq Q (ξ + s • w)]
  have hq_shift : ∀ (ξ : E) (s : ℝ), q (ξ + s • w) = q ξ + s * (ξ.ofLp ⬝ᵥ Q *ᵥ w.ofLp) +
      s * (w.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) + s ^ 2 * (w.ofLp ⬝ᵥ Q *ᵥ w.ofLp) := fun ξ s ↦ by
    have hof : (ξ + s • w).ofLp = ξ.ofLp + s • w.ofLp := rfl
    dsimp [q]; simp only [hof, add_dotProduct, dotProduct_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hpt_q : ∀ ξ : E, (1 - α) * q ξ + (α / 2) * q (T_plus ξ) + (α / 2) * q (T_minus ξ) =
      q ξ + α * t ^ 2 * maxEigenvalue Q hQ := fun ξ ↦ by
    dsimp [T_plus, T_minus]
    rw [show ξ - t • w = ξ + (-t) • w by simp [sub_eq_add_neg, neg_smul],
      hq_shift ξ t, hq_shift ξ (-t), hw_quad]; ring
  have hint_Tm : Integrable (fun ξ ↦ q (T_minus ξ)) Q'_S := by
    have heq : (fun ξ ↦ q (T_minus ξ)) = fun ξ ↦ q (ξ + (-t) • w) := funext fun ξ ↦ by
      simp [T_minus, sub_eq_add_neg, neg_smul]
    rw [heq]
    exact hq_shift_int (-t) (by rw [abs_neg, abs_of_nonneg ht0])
  change ∫ ξ, q ξ ∂(Q'_Sc + ENNReal.ofReal (1 - α) • Q'_S +
    ENNReal.ofReal (α / 2) • Q'_S.map T_plus + ENNReal.ofReal (α / 2) • Q'_S.map T_minus) = _
  rw [integral_split4 hTp_meas hTm_meas h1α hα2 hq_meas hint_q_Q'.restrict hint_q_Q'.restrict
    (hq_shift_int t (abs_of_nonneg ht0)) hint_Tm]
  simp_rw [hpt_q]
  rw [integral_add hint_q_Q'.restrict (integrable_const _), integral_const, smul_eq_mul,
    show Q'_S.real Set.univ = mS by
      rw [Measure.real_def]; dsimp [Q'_S, mS]; rw [Measure.restrict_apply_univ],
    ← add_assoc, ← integral_add_measure hint_q_Q'.restrict hint_q_Q'.restrict, add_comm Q'_Sc Q'_S,
    hQ'_split, show mS * (α * t ^ 2 * maxEigenvalue Q hQ) = maxEigenvalue Q hQ * Δε by
      calc mS * (α * t ^ 2 * maxEigenvalue Q hQ) = maxEigenvalue Q hQ * ((α * mS) * t ^ 2) := by
            ring
        _ = maxEigenvalue Q hQ * Δε := by rw [hαmS, hδt_sq]]

/-- Under `0 < d`, `0 < N`, `0 ≤ ε`, `IsFullDimPolytope H h`,
`∀ i, ξHat i ∈ polyhedralSupport H h`, `ε < avgBoundarySqDist H h ξHat`, and `Q.IsHermitian`,
the risk increment is at least `maxEigenvalue Q hQ * Δε` for all sufficiently small `Δε > 0`. -/
theorem prop2_diffQuot_ge_maxEigenvalue_eventually {nH d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (hΞ : IsFullDimPolytope H h) (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    (hgap : ε < avgBoundarySqDist H h ξHat) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    ∃ η > 0, ∀ Δε ∈ Set.Ioc 0 η,
      maxEigenvalue Q hQ * Δε ≤ quadRisk H h ξHat (ε + Δε) Q - quadRisk H h ξHat ε Q := by
  obtain ⟨r₀, δ, S, hr₀, hδ, hS_meas, hS_sub, hS_dist, hmass⟩ :=
    exists_interior_mass_lower_bound hd hN hε hΞ hξ hgap
  obtain ⟨v, hvv, _, hvq⟩ := exists_unit_eigenvector_maxEigenvalue hd hQ
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [w] using hvv
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg w])
  refine ⟨δ * r₀ ^ 2, by positivity, fun Δε hΔε ↦ ?_⟩
  have hstep : ∀ η' : ℝ, 0 < η' → quadRisk H h ξHat ε Q + maxEigenvalue Q hQ * Δε ≤
      quadRisk H h ξHat (ε + Δε + η') Q := fun η' hη' ↦ by
    have hsup : quadRisk H h ξHat ε Q ≤
        quadRisk H h ξHat (ε + Δε + η') Q - maxEigenvalue Q hQ * Δε := by
      rw [quadRisk_def]
      refine csSup_le ((wassersteinBall_nonempty hN hξ hε).image _) ?_
      rintro _ ⟨Q', hQ', rfl⟩
      have hQ''_mem := symmSplitMeasure_mem_ball hN hε hw_norm hr₀ hδ hS_meas hS_sub hS_dist
        hQ' (hmass Q' hQ') hΔε.1 hΔε.2 hη'
      have hQ''_int := symmSplitMeasure_quad_eq hN hε hQ hw_norm hvq hδ hS_meas hQ'
        (hmass Q' hQ') hΔε.1
      have hle := le_csSup (bddAbove_quadRisk_set hN ξHat (by linarith [hε, hΔε.1, hη']) Q)
        ⟨_, hQ''_mem, rfl⟩
      rw [← quadRisk_def] at hle
      linarith
    linarith
  have hlim : quadRisk H h ξHat ε Q + maxEigenvalue Q hQ * Δε ≤
      quadRisk H h ξHat (ε + Δε) Q := by
    refine le_of_forall_pos_le_add fun δ₁ hδ₁ ↦ ?_
    let L : ℝ := shadowCost H h ξHat (ε + Δε) Q
    have hL : 0 ≤ L := shadowCost_nonneg hN hξ (add_pos_of_nonneg_of_pos hε hΔε.1) Q
    let η' : ℝ := δ₁ / (L + 1)
    have hη' : 0 < η' := div_pos hδ₁ (by linarith)
    have h1 := hstep η' hη'
    have h2 := quadRisk_sub_le_shadowCost_mul hN hξ (add_pos_of_nonneg_of_pos hε hΔε.1) hη'.le Q
    have hLη : L * η' ≤ δ₁ := by
      calc L * η' = (L / (L + 1)) * δ₁ := by dsimp [η']; ring
        _ ≤ 1 * δ₁ := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
            hδ₁.le
        _ = δ₁ := one_mul δ₁
    linarith
  linarith

/-- Under `0 < d`, `0 < N`, `0 < ε`, `IsFullDimPolytope H h`,
`∀ i, ξHat i ∈ polyhedralSupport H h`, `ε < avgBoundarySqDist H h ξHat`, and `Q.IsHermitian`,
`maxEigenvalue Q hQ ≤ shadowCost H h ξHat ε Q`. -/
theorem prop2_shadowCost_ge_maxEigenvalue {nH d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε)
    (hΞ : IsFullDimPolytope H h) (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    (hgap : ε < avgBoundarySqDist H h ξHat) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    maxEigenvalue Q hQ ≤ shadowCost H h ξHat ε Q := by
  obtain ⟨η, hη, hevent⟩ := prop2_diffQuot_ge_maxEigenvalue_eventually hd hN hε.le hΞ hξ hgap hQ
  have hdiv : maxEigenvalue Q hQ ≤ (quadRisk H h ξHat (ε + η) Q - quadRisk H h ξHat ε Q) / η :=
    (le_div_iff₀ hη).mpr (hevent η ⟨hη, le_rfl⟩)
  exact hdiv.trans (le_csSup (bddAbove_quadRisk_diffQuot hN hξ hε Q) ⟨η, hη, rfl⟩)

end RepairedProp2

section Witnesses

private noncomputable def intervalH : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1

private noncomputable def intervalh : Fin 2 → ℝ := ![2, 2]

private lemma intervalH_mulVec (x : Fin 1 → ℝ) :
    (intervalH *ᵥ x) 0 = x 0 ∧ (intervalH *ᵥ x) 1 = -x 0 := by
  simp [intervalH, Matrix.mulVec, dotProduct]

private lemma mem_intervalSupport_iff {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ polyhedralSupport intervalH intervalh ↔ |ξ.ofLp 0| ≤ 2 := by
  rw [mem_polyhedralSupport_iff, Pi.le_def, Fin.forall_fin_two,
    (intervalH_mulVec ξ.ofLp).1, (intervalH_mulVec ξ.ofLp).2]
  simp only [intervalh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_le]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

private lemma norm_fin1_eq_abs (ξ : EuclideanSpace ℝ (Fin 1)) : ‖ξ‖ = |ξ.ofLp 0| := by
  have hsq : ‖ξ‖ ^ 2 = |ξ.ofLp 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg ξ), Real.sqrt_sq (abs_nonneg (ξ.ofLp 0))] at h

private lemma intervalSupport_isFullDimPolytope : IsFullDimPolytope intervalH intervalh := by
  refine ⟨⟨0, mem_interior.mpr ⟨Metric.ball 0 1, fun ξ hξ ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩,
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset
      fun ξ hξ ↦ ?_⟩
  · rw [mem_intervalSupport_iff]; rw [Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs] at hξ
    linarith
  · rw [Metric.mem_closedBall, dist_zero_right, norm_fin1_eq_abs]
    exact mem_intervalSupport_iff.mp hξ

private lemma mem_intervalBoundary_iff {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ polyBoundary intervalH intervalh ↔ ξ.ofLp 0 = 2 ∨ ξ.ofLp 0 = -2 := by
  rw [mem_polyBoundary_iff, mem_intervalSupport_iff, Fin.exists_fin_two,
    (intervalH_mulVec ξ.ofLp).1, (intervalH_mulVec ξ.ofLp).2]
  simp only [intervalh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨_, hEq | hEq⟩
    · exact Or.inl hEq
    · exact Or.inr (by linarith)
  · rintro (hEq | hEq)
    · exact ⟨by rw [hEq]; norm_num, Or.inl hEq⟩
    · exact ⟨by rw [hEq]; norm_num, Or.inr (by linarith)⟩

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
  exact mul_self_pos.mpr fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)

private lemma maxEigenvalue_one_fin1 :
    maxEigenvalue (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isHermitian_one = 1 := by
  obtain ⟨v, _, _, hvq⟩ :=
    exists_unit_eigenvector_maxEigenvalue (by norm_num : 0 < 1) Matrix.isHermitian_one
  simp only [Matrix.one_mulVec] at hvq; linarith

private lemma empiricalNoiseMeasure_singleton {a : EuclideanSpace ℝ (Fin 1)} :
    empiricalNoiseMeasure ![a] = Measure.dirac a := by
  rw [empiricalNoiseMeasure_def, finiteProbMeasure_def]; simp

private lemma integrable_sub_sq {a : EuclideanSpace ℝ (Fin 1)} {ε : ℝ} (hε : 0 ≤ ε)
    {Q' : Measure (EuclideanSpace ℝ (Fin 1))}
    (hQ' : Q' ∈ wassersteinBall intervalH intervalh ![a] ε) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - a‖ ^ 2) Q' := by
  refine integrable_of_mem_wassersteinBall_of_quadGrowth (by norm_num) hε hQ'
    (((continuous_id.sub continuous_const).norm).pow 2).measurable (C₁ := 2 * ‖a‖ ^ 2) (C₂ := 2)
    fun ξ _ ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _), add_comm (2 * ‖a‖ ^ 2)]; exact norm_sub_sq_le_two ξ a

private lemma integral_sub_sq_le_of_mem_ball_singleton {a : EuclideanSpace ℝ (Fin 1)}
    {ε : ℝ} (hε : 0 ≤ ε) {Q' : Measure (EuclideanSpace ℝ (Fin 1))}
    (hQ' : Q' ∈ wassersteinBall intervalH intervalh ![a] ε) :
    ∫ ξ, ‖ξ - a‖ ^ 2 ∂Q' ≤ ε := by
  have hprobQ' : IsProbabilityMeasure Q' := hQ'.1
  have hcost : TauCeti.transportCost
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ edist z.1 z.2 ^ (2 : ℝ))
      (Measure.dirac a) Q' ≤ ENNReal.ofReal ε := by
    have hmem := hQ'
    rw [← wassersteinBall_eq_transportAmbiguityBall intervalH intervalh ![a] hε,
      empiricalNoiseMeasure_singleton] at hmem
    exact hmem.2.2
  rw [TauCeti.transportCost_dirac_left (measurable_edist.pow_const 2) a] at hcost
  have hlin : ∫⁻ y, ENNReal.ofReal (‖y - a‖ ^ 2) ∂Q' ≤ ENNReal.ofReal ε := by
    refine le_trans (le_of_eq (lintegral_congr fun y ↦ ?_)) hcost
    rw [edist_dist, dist_eq_norm, norm_sub_rev a y, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all Q' fun _ ↦ sq_nonneg _)
    (integrable_sub_sq hε hQ').aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hε hlin

private lemma interval_dirac_quadRisk_ge {a target : EuclideanSpace ℝ (Fin 1)} {ε : ℝ}
    (hε : 0 ≤ ε) (ht : target ∈ polyhedralSupport intervalH intervalh)
    (hdist : |a.ofLp 0 - target.ofLp 0| ^ 2 ≤ ε) :
    (target.ofLp 0) ^ 2 ≤ quadRisk intervalH intervalh ![a] ε 1 := by
  have hmem : Measure.dirac target ∈ transportAmbiguityBall
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ edist z.1 z.2 ^ (2 : ℝ))
      (polyhedralSupport intervalH intervalh) (empiricalNoiseMeasure ![a]) ε := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht)]
    · rw [empiricalNoiseMeasure_singleton, TauCeti.transportCost_dirac_dirac
        (measurable_edist.pow_const 2), edist_dist, dist_eq_norm, norm_fin1_eq_abs,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa using hdist)
  rw [wassersteinBall_eq_transportAmbiguityBall intervalH intervalh ![a] hε] at hmem
  have hsup := le_csSup (bddAbove_quadRisk_set (by norm_num) ![a] hε 1)
    ⟨Measure.dirac target, hmem, rfl⟩
  dsimp only at hsup; rw [integral_dirac _ target] at hsup
  simpa [quadRisk_def, dotProduct, sq] using hsup

/-- Explicit 1D positive-definite counterexample to strict inequality
`maxEigenvalue Q hQ.isHermitian < shadowCost H h ξHat ε Q`, attaining
`shadowCost = 1 = maxEigenvalue Q`. -/
theorem exists_counterexample_prop2_strict_gt :
    ∃ (nH d N : ℕ) (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
      (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
      (hQ : Q.PosDef),
      0 < d ∧ 0 < N ∧ 0 < ε ∧ IsFullDimPolytope H h ∧
        (∀ i, ξHat i ∈ polyhedralSupport H h) ∧
        ε < avgBoundarySqDist H h ξHat ∧
        shadowCost H h ξHat ε Q = maxEigenvalue Q hQ.isHermitian ∧
        ¬ (maxEigenvalue Q hQ.isHermitian < shadowCost H h ξHat ε Q) := by
  let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hQ : Q.PosDef := posDef_one_fin1
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport intervalH intervalh := fun i ↦ by
    fin_cases i; rw [mem_intervalSupport_iff]; simp [ξHat]
  have havg : avgBoundarySqDist intervalH intervalh ξHat = 4 := by
    have hpt : polyBoundarySqDist intervalH intervalh 0 = 4 := by
      rw [polyBoundarySqDist_apply]
      have hset : (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ ‖0 - ζ‖ ^ 2) ''
          polyBoundary intervalH intervalh = {4} := by
        ext r; refine ⟨?_, ?_⟩
        · rintro ⟨ζ, hζ, rfl⟩
          rw [mem_intervalBoundary_iff] at hζ
          dsimp only; rw [zero_sub, norm_neg, norm_fin1_eq_abs]
          rcases hζ with h2 | h2 <;> simp [h2] <;> norm_num
        · rintro rfl
          refine ⟨WithLp.toLp 2 ![2], mem_intervalBoundary_iff.mpr (Or.inl rfl), ?_⟩
          dsimp only; rw [zero_sub, norm_neg, norm_fin1_eq_abs]; norm_num
      rw [hset, csInf_singleton]
    rw [avgBoundarySqDist_apply, Fin.sum_univ_one]
    simp only [ξHat, Matrix.cons_val_fin_one, hpt]; norm_num
  have hrisk_le : ∀ ε' : ℝ, 0 ≤ ε' → quadRisk intervalH intervalh ξHat ε' Q ≤ ε' := by
    intro ε' hε'
    rw [quadRisk_def]
    refine csSup_le ((wassersteinBall_nonempty (by norm_num) hξ hε').image _) ?_
    rintro _ ⟨Q', hQ', rfl⟩
    have hquad_eq : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) =
        fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ - 0‖ ^ 2 := by
      ext ξ; simp [Q, dotProduct, norm_fin1_eq_abs, sq]
    rw [hquad_eq]; exact integral_sub_sq_le_of_mem_ball_singleton hε' hQ'
  have hrisk_1 : quadRisk intervalH intervalh ξHat 1 Q = 1 := by
    refine le_antisymm (hrisk_le 1 zero_le_one) ?_
    have hge := interval_dirac_quadRisk_ge (a := 0) (target := WithLp.toLp 2 ![1]) zero_le_one
      (mem_intervalSupport_iff.mpr (by norm_num)) (by norm_num)
    simpa [ξHat, Q] using hge
  have hsc_le : shadowCost intervalH intervalh ξHat 1 Q ≤ 1 := by
    rw [shadowCost_apply]
    refine csSup_le ⟨_, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨Δε, hΔε, rfl⟩
    have hle := hrisk_le (1 + Δε) (by linarith [Set.mem_Ioi.mp hΔε])
    rw [hrisk_1]; exact (div_le_iff₀ (Set.mem_Ioi.mp hΔε)).mpr (by linarith)
  have hsc_ge : 1 ≤ shadowCost intervalH intervalh ξHat 1 Q := by
    simpa [Q, maxEigenvalue_one_fin1] using prop2_shadowCost_ge_maxEigenvalue
      (by norm_num) (by norm_num) zero_lt_one intervalSupport_isFullDimPolytope hξ
      (by linarith) hQ.isHermitian
  have hsc_eq : shadowCost intervalH intervalh ξHat 1 Q = maxEigenvalue Q hQ.isHermitian := by
    simpa [Q, maxEigenvalue_one_fin1] using le_antisymm hsc_le hsc_ge
  refine ⟨2, 1, 1, intervalH, intervalh, ξHat, 1, Q, hQ, by norm_num, by norm_num,
    by norm_num, intervalSupport_isFullDimPolytope, hξ, by linarith, hsc_eq, ?_⟩
  rw [hsc_eq]; exact lt_irrefl _

/-- Non-vacuity witness where all hypotheses hold and strict inequality
`maxEigenvalue Q hQ.isHermitian < shadowCost H h ξHat ε Q` occurs. -/
theorem exists_prop2_strict_gt_witness :
    ∃ (nH d N : ℕ) (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
      (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
      (hQ : Q.PosDef),
      0 < d ∧ 0 < N ∧ 0 < ε ∧ IsFullDimPolytope H h ∧
        (∀ i, ξHat i ∈ polyhedralSupport H h) ∧
        ε < avgBoundarySqDist H h ξHat ∧
        maxEigenvalue Q hQ.isHermitian < shadowCost H h ξHat ε Q := by
  let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![a]
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hQ : Q.PosDef := posDef_one_fin1
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport intervalH intervalh := fun i ↦ by
    fin_cases i; rw [mem_intervalSupport_iff]; norm_num [ξHat, a]
  have havg : avgBoundarySqDist intervalH intervalh ξHat = 1 := by
    have hpt : polyBoundarySqDist intervalH intervalh a = 1 := by
      refine le_antisymm ?_ ?_
      · refine (polyBoundarySqDist_le_sq_dist a (b := WithLp.toLp 2 ![2])
          (mem_intervalBoundary_iff.mpr (Or.inl rfl))).trans ?_
        rw [norm_fin1_eq_abs]; norm_num [a]
      · rw [polyBoundarySqDist_apply]
        refine le_csInf ⟨1, WithLp.toLp 2 ![2], mem_intervalBoundary_iff.mpr (Or.inl rfl),
          by dsimp only; rw [norm_fin1_eq_abs]; norm_num [a]⟩ ?_
        rintro _ ⟨ζ, hζ, rfl⟩
        rw [mem_intervalBoundary_iff] at hζ
        dsimp only; rw [norm_fin1_eq_abs]
        rcases hζ with h2 | h2 <;> simp [a, h2] <;> norm_num
    rw [avgBoundarySqDist_apply, Fin.sum_univ_one]
    simp only [ξHat, Matrix.cons_val_fin_one, hpt, Nat.cast_one, inv_one, one_mul]
  have hrisk_half : quadRisk intervalH intervalh ξHat (1 / 2) Q ≤ 35 / 12 := by
    rw [quadRisk_def]
    refine csSup_le ((wassersteinBall_nonempty (by norm_num) hξ (by norm_num)).image _) ?_
    rintro _ ⟨Q', hQ', rfl⟩
    have hprobQ' : IsProbabilityMeasure Q' := hQ'.1
    have hbd_n := integral_sub_sq_le_of_mem_ball_singleton (by norm_num) hQ'
    have hpt_le : ∀ ξ : EuclideanSpace ℝ (Fin 1),
        ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ≤ (7 / 3 : ℝ) * ‖ξ - a‖ ^ 2 + 7 / 4 := fun ξ ↦ by
      have hlhs : ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp = (ξ.ofLp 0) ^ 2 := by simp [Q, dotProduct, sq]
      have hnr : ‖ξ - a‖ ^ 2 = (ξ.ofLp 0 - 1) ^ 2 := by
        rw [norm_fin1_eq_abs, sq_abs]; simp [a]
      rw [hlhs, hnr]; nlinarith [sq_nonneg (ξ.ofLp 0 - 7 / 4)]
    have hint_q := integrable_of_mem_wassersteinBall_of_quadGrowth (by norm_num) (by norm_num) hQ'
      (measurable_quadForm Q) (C₁ := 0) (C₂ := 1)
      (fun ξ _ ↦ by simpa [Q] using quadForm_abs_le_opNorm_norm_sq Q ξ)
    have hint_n := integrable_sub_sq (by norm_num) hQ'
    have hlin : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (7 / 3 : ℝ) * ‖ξ - a‖ ^ 2) Q' :=
      hint_n.const_mul (7 / 3)
    have hint_mono := integral_mono hint_q (hlin.add (integrable_const (7 / 4 : ℝ))) hpt_le
    dsimp only [Pi.add_apply] at hint_mono
    rw [integral_add hlin (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hint_mono
    linarith
  have hrisk_one : 4 ≤ quadRisk intervalH intervalh ξHat (1 / 2 + 1 / 2) Q := by
    have hge := interval_dirac_quadRisk_ge (a := a) (target := WithLp.toLp 2 ![2])
      (by norm_num : (0 : ℝ) ≤ 1 / 2 + 1 / 2) (mem_intervalSupport_iff.mpr (by norm_num))
      (by norm_num [a])
    simpa [ξHat, Q, show (2 : ℝ) ^ 2 = 4 by norm_num] using hge
  have hsc_ge : (13 / 6 : ℝ) ≤ shadowCost intervalH intervalh ξHat (1 / 2) Q := by
    have hq_ge : (13 / 6 : ℝ) ≤
        (quadRisk intervalH intervalh ξHat (1 / 2 + 1 / 2) Q -
          quadRisk intervalH intervalh ξHat (1 / 2) Q) / (1 / 2) := by linarith
    exact hq_ge.trans (le_csSup (bddAbove_quadRisk_diffQuot (by norm_num) hξ (by norm_num) Q)
      ⟨1 / 2, by norm_num, rfl⟩)
  refine ⟨2, 1, 1, intervalH, intervalh, ξHat, 1 / 2, Q, hQ, by norm_num, by norm_num,
    by norm_num, intervalSupport_isFullDimPolytope, hξ, by linarith, ?_⟩
  rw [show maxEigenvalue Q hQ.isHermitian = 1 from maxEigenvalue_one_fin1]
  linarith

end Witnesses

end Papers.arxiv_2312_07324

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.HilbertHaar
public import Papers.arxiv_2301_01072.HilbertHaarRegularity
public import Papers.arxiv_2301_01072.RegularizationLimit

/-!
# Regularization of Local Minimizers on Interior Balls

Assembly of Section 3 (`Lemma 3.1`) of Bildhauer & Fuchs
(`arXiv:2301.01072v1`): for a bounded local minimizer $u \in E_f(\Omega) \cap L^\infty(\Omega)$
with $|u| \le M_0$ a.e. under general regular-growth splitting hypotheses and any interior ball
$D = B_R(x_0) \Subset \Omega$, constructs a sequence of regular ($W^{2,2}_{\mathrm{loc}}(D) \cap
C^{1,\alpha}_{\mathrm{loc}}(D)$) Hilbert–Haar local minimizers $u_m$ on $D$ such that:

1. **(i)** $u_m \rightharpoonup u$ weakly in $W^{1,q}(D)$ for $q = \min_i \underline{q}_i > 1$ and
   $J[u_m, D] \to J[u, D]$;
2. **(ii)** $|u_m| \le M_0$ a.e. on $D$ for all $m$;
3. **(iii)** each $u_m$ is a regular Sobolev function (`IsRegularSobolevFun D (u_seq m)`), a local
   minimizer on $D$, and admits a $C^{1,\alpha}_{\mathrm{loc}}(D)$ representative for every
   $\alpha \in (0, 1)$;
4. **Uniform energy bound**: $J[u_m, D] \le J[u, \Omega] + 1$ for all $m$;
5. **Subsequence a.e. gradient convergence**: $\nabla u_{\sigma(m)} \to \nabla u$ pointwise a.e.
   on $D$ along a strictly increasing subsequence $\sigma$.

## Main declarations

* `Papers.arxiv_2301_01072.regularization_lemma`: smooth regularizing sequence of Hilbert–Haar
  local minimizers (`Lemma 3.1`).

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 3 (`Lemma \ref{regular lem 1}`): `regularization_lemma`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section RegularizationHelpers

/-- Lift a bounded Lipschitz Sobolev function `u_m ∈ W^{1,1}(D)` on a finite-measure open set `D`
to `W^{1,q}(D)` preserving both `value` and `gradient` a.e. -/
private lemma exists_w1p_lift_of_bounded_lipschitz {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_fin : volume (D : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : W1p volume D 1}
    {M0 K : ℝ}
    (hu_linf : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u x| ≤ M0)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K) :
    ∃ u_q : W1p volume D q,
      W1p.value u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u ∧
      W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient u := by
  let Ds : Set (EuclideanSpace ℝ (Fin n)) := D
  have hfin_inst : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin⟩
  have hval_top : MemLp (W1p.value u) ⊤ (volume.restrict Ds) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (W1p.value u)) M0 (by
      filter_upwards [hu_linf] with x hx
      rwa [Real.norm_eq_abs])
  have hgrad_top : MemLp (W1p.gradient u) ⊤ (volume.restrict Ds) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (W1p.gradient u)) K hu_grad
  have hval_q : MemLp (W1p.value u) q (volume.restrict Ds) := hval_top.mono_exponent le_top
  have hgrad_q : MemLp (W1p.gradient u) q (volume.restrict Ds) := hgrad_top.mono_exponent le_top
  have hweak : HasWeakFDerivOn volume D (hval_q.toLp (W1p.value u))
      (fun x ↦ innerSL ℝ ((hgrad_q.toLp (W1p.gradient u)) x)) :=
    ((W1p.hasWeakFDerivOn u).congr_ae hval_q.coeFn_toLp.symm).congr_ae_deriv (by
      filter_upwards [hgrad_q.coeFn_toLp] with x hx
      rw [hx])
  refine ⟨W1p.mk (hval_q.toLp (W1p.value u)) (hgrad_q.toLp (W1p.gradient u)) hweak, ?_, ?_⟩
  · rw [W1p.value_mk]; exact hval_q.coeFn_toLp
  · rw [W1p.gradient_mk]; exact hgrad_q.coeFn_toLp

/-- Shorthand for the Lemma 3.1 (iii) regularity bundle in private helpers. -/
private abbrev IsRegularC1AlphaMinimizer {n : ℕ} (f : Fin n → ℝ → ℝ)
    (D : Opens (EuclideanSpace ℝ (Fin n))) (u1 : W1p volume D 1) : Prop :=
  IsRegularSobolevFun D u1 ∧
  IsLocalMinimizer f D u1 ∧
  ∃ u_rep : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 1 u_rep (D : Set (EuclideanSpace ℝ (Fin n))) ∧
    W1p.value u1 =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] u_rep ∧
    W1p.gradient u1 =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] gradient u_rep ∧
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
      ∀ K₀ : Set (EuclideanSpace ℝ (Fin n)), IsCompact K₀ →
        K₀ ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) →
        ∃ C : ℝ≥0, HolderOnWith C α (gradient u_rep) K₀

/-- Single-step Hilbert–Haar minimizer construction for a smooth boundary datum `φ_m` on
`D = ball x₀ R`, assembling `W^{1,q}(D)` lift, zero trace, `L^∞`, `W^{2,2}_loc`, `C^{1,α}_loc`,
local minimality, and energy comparison. -/
private lemma exists_hilbertHaar_step_on_ball {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {M0 : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cinfty : ContDiff ℝ ∞ φ)
    (hφ_bnd : ∀ x ∈ Metric.closedBall x₀ R, |φ x| ≤ M0)
    {φ_q : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ q}
    (hφ_q_val : W1p.value φ_q =ᵐ[volume.restrict (Metric.ball x₀ R)] φ) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    ∃ (u1 : W1p volume D 1) (uq : W1p volume D q),
      W1p.value uq =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u1 ∧
      W1p.gradient uq =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient u1 ∧
      (∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u1 x| ≤ M0) ∧
      uq - φ_q ∈ w1p0Submodule volume D q ∧
      IsRegularC1AlphaMinimizer f D u1 ∧
      splittingEnergy f D u1 ≤
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (gradient φ x) := by
  intro D
  have hf0 : ∀ i t, 0 ≤ f i t := fun i t ↦ (hf i).nonneg t
  have hf_c2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ (hf i).contDiff
  have hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t := fun i t ↦ (hf i).secondDeriv_pos t
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_cinfty.of_le (by simp)
  obtain ⟨K, w, u1, hK0, _, _, hu_val, hu_norm, hmax_princ, htrace, hloc_min, henergy⟩ :=
    exists_hilbertHaar_minimizer_ball hn hf0 hf_c2 hf_pos hR hφ_c2
  have hw_bnd : ∀ x ∈ Metric.closedBall x₀ R, |w x| ≤ M0 :=
    hmax_princ M0 fun y hy ↦ hφ_bnd y (sphere_subset_closedBall hy)
  have hu_linf_ae : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u1 x| ≤ M0 := by
    filter_upwards [hu_val, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxB
    rw [hx]
    exact hw_bnd x (ball_subset_closedBall hxB)
  have hu_linf_top : MemLp (W1p.value u1) ⊤
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (W1p.value u1)) M0 (by
      filter_upwards [hu_linf_ae] with x hx
      rwa [Real.norm_eq_abs])
  obtain ⟨uq, huq_val, huq_grad⟩ :=
    exists_w1p_lift_of_bounded_lipschitz (D := D) measure_ball_lt_top (q := q) hu_linf_ae hu_norm
  have hbc : uq - φ_q ∈ w1p0Submodule volume D q :=
    htrace q hq_top uq φ_q (huq_val.trans hu_val) hφ_q_val
  have hreg : IsRegularSobolevFun D u1 :=
    isRegularSobolevFun_of_lipschitz_localMinimizer hf0 hf_c2 hf_pos isBounded_ball
      hu_linf_top hK0 hu_norm hloc_min
  have hc1α := exists_c1alpha_of_lipschitz_localMinimizer hf0 hf_c2 hf_pos isBounded_ball
    hu_linf_top hK0 hu_norm hloc_min
  exact ⟨u1, uq, huq_val, huq_grad, hu_linf_ae, hbc, ⟨hreg, hloc_min, hc1α⟩, henergy⟩

/-- Construct the sequence of Hilbert–Haar minimizers for a sequence of smooth boundary data
`φ m` bounded by `M0` on `closedBall x₀ R`. -/
private lemma exists_hilbertHaar_seq_on_ball {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {M0 : ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cinfty : ∀ m, ContDiff ℝ ∞ (φ m))
    (hφ_bnd : ∀ m, ∀ x ∈ Metric.closedBall x₀ R, |φ m x| ≤ M0)
    {φ_q : ℕ → W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ q}
    (hφ_q_val : ∀ m, W1p.value (φ_q m) =ᵐ[volume.restrict (Metric.ball x₀ R)] φ m) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    ∃ (u_seq : ℕ → W1p volume D 1) (u_seq_q : ℕ → W1p volume D q),
      (∀ m, W1p.value (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.value (u_seq m)) ∧
      (∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.gradient (u_seq m)) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u_seq m) x| ≤ M0) ∧
      (∀ m, u_seq_q m - φ_q m ∈ w1p0Submodule volume D q) ∧
      (∀ m, IsRegularC1AlphaMinimizer f D (u_seq m)) ∧
      (∀ m, splittingEnergy f D (u_seq m) ≤
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          splittingIntegrand f (gradient (φ m) x)) := by
  intro D
  have hstep := fun m ↦ exists_hilbertHaar_step_on_ball hn hf hR hq_top (hφ_cinfty m) (hφ_bnd m)
    (hφ_q_val m)
  choose u_seq u_seq_q hval hgrad hlinf hbc hreg hE using hstep
  exact ⟨u_seq, u_seq_q, hval, hgrad, hlinf, hbc, hreg, hE⟩

/-- Regularization theorem for a general exponent `1 < q ≤ min_i qLower(qPos i, qNeg i)` with
`q ≠ ∞`. -/
private lemma regularization_lemma_for_exponent {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1}
    (hmin : IsLocalMinimizer f Ω u)
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hu_linf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u x| ≤ M0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hq_le : ∀ i : Fin n, q.toReal ≤ qLower (qPos i) (qNeg i)) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    ∃ (u_seq : ℕ → W1p volume D 1) (u_seq_q : ℕ → W1p volume D q) (u_q : W1p volume D q),
      (W1p.value u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u ∧
        W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.gradient u) ∧
      (∀ m, W1p.value (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value (u_seq m) ∧
        W1p.gradient (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.gradient (u_seq m)) ∧
      Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q m)) atTop
        (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)) ∧
      Tendsto (fun m ↦ splittingEnergy f D (u_seq m)) atTop
        (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          splittingIntegrand f (W1p.gradient u x))) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u_seq m) x| ≤ M0) ∧
      (∀ m, IsRegularC1AlphaMinimizer f D (u_seq m)) ∧
      (∀ m, splittingEnergy f D (u_seq m) ≤ splittingEnergy f Ω u + 1) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
          Tendsto (fun m ↦ W1p.gradient (u_seq (σ m)) x) atTop (𝓝 (W1p.gradient u x)) := by
  intro D
  have hmoll := exists_mollified_seq_of_energy_class hn hf hmin.isInEnergyClass hM0 hu_linf
    hR hDΩ hq1 hq_top hq_le
  rcases hmoll with ⟨u_q, hu_q⟩
  rcases hu_q.2.2 with ⟨φ, φ_q, hφ⟩
  rcases (Metric.tendsto_atTop.mp hφ.2.2.2.2) 1 zero_lt_one with ⟨m0, hm0⟩
  have hE_D_le_Ω : (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (W1p.gradient u x)) ≤ splittingEnergy f Ω u := by
    rw [splittingEnergy_def]
    exact setIntegral_mono_set ((isInEnergyClass_def f Ω u).mp hmin.isInEnergyClass)
      (Filter.Eventually.of_forall fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)
      (Filter.Eventually.of_forall (ball_subset_closedBall.trans hDΩ))
  have hE_ub_le : ∀ m, (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (gradient (φ (m + m0)) x)) ≤ splittingEnergy f Ω u + 1 := fun m ↦ by
    have h1 := hm0 (m + m0) (Nat.le_add_left m0 m)
    rw [Real.dist_eq] at h1
    linarith [(le_abs_self _).trans_lt h1]
  have hhh := exists_hilbertHaar_seq_on_ball hn hf hR hq_top (fun m ↦ hφ.1 (m + m0))
    (fun m ↦ hφ.2.1 (m + m0)) (fun m ↦ (hφ.2.2.1 (m + m0)).1)
  rcases hhh with ⟨u_seq, u_seq_q, hseq⟩
  have hlim := weak_convergence_and_ae_grad_of_energy_limit (D := D) hn hf hmin subset_rfl hDΩ
    hq1 hq_top hq_le hM0 hu_q.2.1 (hφ.2.2.2.1.comp (tendsto_add_atTop_nat m0))
    hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1
    (fun m ↦ (hseq.2.2.2.2.1 m).2.1.isInEnergyClass) hseq.2.2.2.2.2
    (hφ.2.2.2.2.comp (tendsto_add_atTop_nat m0))
  exact ⟨u_seq, u_seq_q, u_q, ⟨hu_q.1, hu_q.2.1⟩, fun m ↦ ⟨hseq.1 m, hseq.2.1 m⟩,
    hlim.1, hlim.2.1, hseq.2.2.1, hseq.2.2.2.2.1,
    fun m ↦ (hseq.2.2.2.2.2 m).trans (hE_ub_le m), hlim.2.2⟩

end RegularizationHelpers

/-! ### Main Regularization Lemma (Lemma 3.1) -/

section MainRegularization

/-- **Regularization lemma (`Lemma 3.1`).**
For a bounded local minimizer $u \in E_f(\Omega) \cap L^\infty(\Omega)$ with $|u| \le M_0$ a.e.
under general regular-growth splitting hypotheses and any interior Euclidean ball
$D = B_R(x_0) \Subset \Omega$, there exists a sequence of regular
($W^{2,2}_{\mathrm{loc}}(D) \cap C^{1,\alpha}_{\mathrm{loc}}(D)$) local minimizers $u_m$ on $D$
converging weakly in $W^{1,q}(D)$ ($q = \min_i \underline{q}_i > 1$) and in energy to $u$,
preserving the $L^\infty$ bound $|u_m| \le M_0$ a.e., satisfying the uniform energy bound
$J[u_m, D] \le J[u, \Omega] + 1$, and admitting a subsequence with pointwise a.e. gradient
convergence $\nabla u_{\sigma(m)} \to \nabla u$ on $D$. -/
theorem regularization_lemma {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1}
    (hmin : IsLocalMinimizer f Ω u)
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hu_linf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u x| ≤ M0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    let qMin : ℝ := Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i ↦ qLower (qPos i) (qNeg i))
    let qe : ℝ≥0∞ := ENNReal.ofReal qMin
    ∃ (_ : Fact (1 ≤ qe))
      (u_seq : ℕ → W1p volume D 1) (u_seq_q : ℕ → W1p volume D qe) (u_q : W1p volume D qe),
      (W1p.value u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u ∧
        W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.gradient u) ∧
      (∀ m, W1p.value (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value (u_seq m) ∧
        W1p.gradient (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.gradient (u_seq m)) ∧
      Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D qe) (u_seq_q m)) atTop
        (𝓝 (toWeakSpace ℝ (W1p volume D qe) u_q)) ∧
      Tendsto (fun m ↦ splittingEnergy f D (u_seq m)) atTop
        (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          splittingIntegrand f (W1p.gradient u x))) ∧
      (∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u_seq m) x| ≤ M0) ∧
      (∀ m, IsRegularSobolevFun D (u_seq m) ∧
        IsLocalMinimizer f D (u_seq m) ∧
        ∃ u_rep : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u_rep (D : Set (EuclideanSpace ℝ (Fin n))) ∧
          W1p.value (u_seq m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] u_rep ∧
          W1p.gradient (u_seq m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
            gradient u_rep ∧
          ∀ (α : ℝ≥0), 0 < α → α < 1 →
            ∀ K₀ : Set (EuclideanSpace ℝ (Fin n)), IsCompact K₀ →
              K₀ ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) →
              ∃ C : ℝ≥0, HolderOnWith C α (gradient u_rep) K₀) ∧
      (∀ m, splittingEnergy f D (u_seq m) ≤ splittingEnergy f Ω u + 1) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
          Tendsto (fun m ↦ W1p.gradient (u_seq (σ m)) x) atTop (𝓝 (W1p.gradient u x)) := by
  intro D qMin qe
  have hqMin_gt1 : 1 < qMin := by
    dsimp only [qMin]
    rw [Finset.lt_inf'_iff]
    intro i _
    have hfi := (isRegularGrowthComponent_def _ _ _ _ _).mp (hf i)
    rw [qLower_def]
    exact lt_min hfi.2.2.2.2.2.2.1 hfi.2.2.2.2.2.2.2.1
  have hqe_gt1 : 1 < qe := by
    dsimp only [qe]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hqMin_gt1)).mpr hqMin_gt1
  have hqe_top : qe ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfact : Fact (1 ≤ qe) := ⟨hqe_gt1.le⟩
  have hqe_le : ∀ i : Fin n, qe.toReal ≤ qLower (qPos i) (qNeg i) := fun i ↦ by
    dsimp only [qe]
    rw [ENNReal.toReal_ofReal (zero_lt_one.trans hqMin_gt1).le]
    exact Finset.inf'_le (fun j ↦ qLower (qPos j) (qNeg j)) (Finset.mem_univ i)
  exact ⟨hfact, regularization_lemma_for_exponent hn hf hmin hM0 hu_linf hR hDΩ
    hqe_gt1 hqe_top hqe_le⟩

end MainRegularization

end Papers.arxiv_2301_01072

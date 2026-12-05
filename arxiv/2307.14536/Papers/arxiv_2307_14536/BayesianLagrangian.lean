module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.BayesianGeneral
public import Papers.arxiv_2307_14536.TrajectoryContinuity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Section 4.2: Bayesian Inverse Problems from Particle-Trajectory Observations

Formalizes Section 4.2 of Masoumeh Dashti and Duc-Lam Duong, *Stability of particle
trajectories of scalar conservation laws and applications in Bayesian inverse problems*
(`arXiv:2307.14536v1`, lines 1162–1295):

1. 1D `BV(ℝ)` $L^\infty$-embedding (`ae_abs_le_totalVariationOn_of_memBV`), continuity of the
   Lagrangian observation operator (`continuous_lagrangianObsOfInit`), and Bayesian
   well-posedness for initial-field recovery (`bayesian_wellPosed_lagrangian_init`,
   `\label{t:LwpBay}`).
2. Hellinger posterior convergence under initial-data and Oleĭnik approximations
   (`bayesian_posterior_conv_lagrangian_of_oleinik`, `bayesian_posterior_conv_lagrangian`,
   `\label{thm:p_conv-0-rate}`), 1-Wasserstein convergence via Kantorovich–Rubinstein duality
   and Fernique's theorem (`wasserstein_tendsto_of_pointwise_tendsto_gaussianMisfit`,
   `wasserstein_tendsto_of_isGaussian`, `\label{rm_wass_con}`), and vanishing-viscosity
   posterior convergence (`bayesian_posterior_conv_lagrangian_vis`,
   `\label{thm:p_conv-0-rate_vis}`).

## Axioms and scope

* Well-posedness, initial-data, Oleĭnik, and Wasserstein convergence theorems are proved strictly
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* Only `bayesian_posterior_conv_lagrangian_vis` depends on the published vanishing-viscosity
  pillar `ConservationLaw.oleinik_kruzkov_vanishingViscosity` via
  `tendstoUniformlyOn_vanishingViscosity_trajectory_convex`.
-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw ENNReal Filter Function InnerProductSpace Matrix MeasureTheory
open Metric ProbabilityTheory Set TauCeti TauCeti.PDE Topology
open scoped ENNReal NNReal RealInnerProductSpace

private lemma aemeasurable_exp_neg {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hΦ : AEMeasurable Φ μ₀) :
    AEMeasurable (fun u ↦ Real.exp (-Φ u)) μ₀ :=
  (Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable hΦ


/-! ### Section 3: 1D `BV` $L^\infty$-Embedding and Lagrangian Well-Posedness (`t:LwpBay`) -/

section LagrangianWellPosedness

/-- Canonical 1D bounded-variation space `BV(ℝ) = L¹(ℝ) ∩ TV(ℝ) < ∞` with norm `‖·‖_{L¹} + TV`. -/
abbrev BV1D : Type := TauCeti.BV volume (⊤ : TopologicalSpace.Opens ℝ)

/-- Borel measurable space on `BV1D` induced by its `L¹ + TV` norm topology. -/
noncomputable scoped instance instMeasurableSpaceBV1D : MeasurableSpace BV1D := borel BV1D

/-- `BorelSpace` instance for `instMeasurableSpaceBV1D`. -/
scoped instance instBorelSpaceBV1D : BorelSpace BV1D := ⟨rfl⟩

/-- **1D `BV` $L^\infty$-embedding**: every `u : BV1D` lies in `L^\infty(ℝ)` with
`|u x| ≤ (TauCeti.totalVariationOn volume ⊤ u).toReal` almost everywhere. -/
theorem ae_abs_le_totalVariationOn_of_memBV (u : BV1D) :
    MemLp (u : ℝ → ℝ) ∞ volume ∧
      ∀ᵐ x ∂volume, |(u : ℝ → ℝ) x| ≤ (TauCeti.totalVariationOn volume ⊤ u).toReal := by
  have hu_int : Integrable (u : ℝ → ℝ) volume :=
    integrableOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using u.integrableOn)
  set V : ℝ := (TauCeti.totalVariationOn volume ⊤ u).toReal
  have hae_eps : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂volume, |(u : ℝ → ℝ) x| ≤ V + ε := by
    intro ε hε
    let R : ℝ := ((∫ x, |(u : ℝ → ℝ) x|) + 1) / (2 * ε)
    have hR_pos : 0 < R := by
      have : 0 ≤ ∫ x, |(u : ℝ → ℝ) x| := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    have hae_ball : ∀ r : ℝ, R ≤ r → ∀ᵐ x ∂(volume.restrict (Ioo (-r) r)),
        |(u : ℝ → ℝ) x| ≤ V + ε := fun r hr ↦ by
      have hr_pos : 0 < r := hR_pos.trans_le hr
      let Ur : TopologicalSpace.Opens ℝ := ⟨Ioo (-r) r, isOpen_Ioo⟩
      have hfin_r : TauCeti.totalVariationOn volume Ur u < ⊤ :=
        (TauCeti.totalVariationOn_mono (le_top : Ur ≤ ⊤)).trans_lt u.totalVariationOn_lt_top
      obtain ⟨g, hg_ae, -, hg_ev⟩ := TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo
        (by linarith : -r < r) (hu_int.locallyIntegrable.locallyIntegrableOn _) hfin_r
      have hbv_g : BoundedVariationOn g (Ioo (-r) r) := (hg_ev.trans_lt hfin_r).ne
      have hev_le : (eVariationOn g (Ioo (-r) r)).toReal ≤ V := by
        rw [hg_ev]
        exact ENNReal.toReal_mono u.totalVariationOn_lt_top.ne
          (TauCeti.totalVariationOn_mono (le_top : Ur ≤ ⊤))
      have hg_ae_imp : ∀ᵐ x ∂volume, x ∈ Ioo (-r) r → g x = (u : ℝ → ℝ) x :=
        (ae_restrict_iff' measurableSet_Ioo).mp hg_ae
      have hint_g : IntegrableOn (fun x ↦ |g x|) (Ioo (-r) r) volume :=
        (hu_int.abs.integrableOn (s := Ioo (-r) r)).congr_fun_ae
          (hg_ae.symm.mono fun _ h ↦ by simp only [h])
      have hint_g_lt : ∫ x in Ioo (-r) r, |g x| < 2 * r * ε := by
        have heq_int : ∫ x in Ioo (-r) r, |g x| = ∫ x in Ioo (-r) r, |(u : ℝ → ℝ) x| :=
          setIntegral_congr_ae measurableSet_Ioo
            (hg_ae_imp.mono fun x hx hx_mem ↦ by rw [hx hx_mem])
        have hle_full : ∫ x in Ioo (-r) r, |(u : ℝ → ℝ) x| ≤ ∫ x, |(u : ℝ → ℝ) x| :=
          setIntegral_le_integral hu_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        have hR_mul : (∫ x, |(u : ℝ → ℝ) x|) + 1 = 2 * R * ε := by
          dsimp only [R]; field_simp [hε.ne']
        have hRr : 2 * R * ε ≤ 2 * r * ε := by nlinarith
        linarith
      have hy_ex : ∃ y ∈ Ioo (-r) r, |g y| < ε := by
        by_contra hno; push Not at hno
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε) (Ioo (-r) r) volume :=
          integrableOn_const (by simp [Real.volume_Ioo])
        have hge := setIntegral_mono_on hconst_int hint_g measurableSet_Ioo hno
        have hvol : ∫ _ in Ioo (-r) r, ε = 2 * r * ε := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          ring
        linarith
      obtain ⟨y, hy_mem, hy_lt⟩ := hy_ex
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg_ae_imp] with x hx hx_mem
      have hd : |g x - g y| ≤ (eVariationOn g (Ioo (-r) r)).toReal := by
        simpa only [Real.dist_eq] using hbv_g.dist_le hx_mem hy_mem
      have htri : |g x| ≤ |g x - g y| + |g y| := by
        calc |g x| = |(g x - g y) + g y| := by ring_nf
          _ ≤ |g x - g y| + |g y| := abs_add_le _ _
      rw [← hx hx_mem]; linarith
    have hcov : (univ : Set ℝ) = ⋃ n : ℕ, Ioo (-(R + n)) (R + n) := by
      ext x; simp only [mem_univ, mem_iUnion, mem_Ioo, true_iff]
      obtain ⟨n, _⟩ := exists_nat_gt (|x| - R)
      refine ⟨n, ?_, ?_⟩ <;> linarith [neg_abs_le x, le_abs_self x]
    have hae_univ : ∀ᵐ x ∂(volume.restrict (univ : Set ℝ)), |(u : ℝ → ℝ) x| ≤ V + ε := by
      rw [hcov, ae_restrict_iUnion_iff]
      exact fun n ↦ hae_ball (R + n) (by linarith)
    rwa [Measure.restrict_univ] at hae_univ
  have hae_le : ∀ᵐ x ∂volume, |(u : ℝ → ℝ) x| ≤ V := by
    have hnat : ∀ᵐ x ∂volume, ∀ k : ℕ, |(u : ℝ → ℝ) x| ≤ V + ((k : ℝ) + 1)⁻¹ :=
      ae_all_iff.mpr fun k ↦ hae_eps ((k : ℝ) + 1)⁻¹ (by positivity)
    refine hnat.mono fun x hx ↦ le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := |(u : ℝ → ℝ) x|) (f := atTop))
      ?_ (Eventually.of_forall hx)
    simpa only [add_zero, Function.comp_def] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ⟨memLp_top_of_bound hu_int.aestronglyMeasurable V
    (hae_le.mono fun x hx ↦ by rwa [Real.norm_eq_abs]), hae_le⟩

private lemma exists_uniform_convexity_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c > 0, ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s := by
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
    simpa using h.2.2
  have hf2_cont : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  obtain ⟨s₀, -, hmin⟩ :=
    (isCompact_Icc (a := -M) (b := M)).exists_isMinOn ⟨0, by linarith, hM⟩ hf2_cont.continuousOn
  exact ⟨deriv (deriv f) s₀, hf_conv s₀, fun s hs ↦ hmin hs⟩

/-- Global existence of a Kružkov entropy solution and unique forward Filippov trajectory from
`(t₀, x₀)` for any `u : BV1D`, uniformly convex `C²` flux `f`, and convex locally Lipschitz `w`. -/
theorem exists_filippovTrajectoryFrom_of_memBV {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (u : BV1D) :
    ∃ z : ℝ → ℝ, ∃ v : ℝ → ℝ → ℝ,
      IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v ∧ IsFilippovTrajectoryFrom w v t₀ x₀ z := by
  obtain ⟨hu_memLp, hu_bd⟩ := ae_abs_le_totalVariationOn_of_memBV u
  set M := (TauCeti.totalVariationOn volume ⊤ u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨c, hc, hf''⟩ := exists_uniform_convexity_Icc hf hf_conv hM
  obtain ⟨Lw, hw_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hw_loc M
  obtain ⟨v, hv⟩ := kruzkov1D_exists_locLip (hf.of_le (by norm_num)).locallyLipschitz hu_memLp
  obtain ⟨z, hz, -⟩ := exists_unique_filippovTrajectoryFrom_convex hf hM hc hf'' hu_memLp hu_bd
    hv hw hw_lip ht₀ x₀
  exact ⟨z, v, hv, hz⟩

/-- Unique Filippov particle trajectory `z : ℝ → ℝ` on `[t₀, ∞)` starting at `(t₀, x₀)`
associated with initial datum `u : BV1D` under uniformly convex `C²` flux `f` and convex velocity
field `w`. -/
noncomputable def lagrangianTrajOfInit {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (u : BV1D) : ℝ → ℝ :=
  Classical.choose (exists_filippovTrajectoryFrom_of_memBV hf hf_conv hw hw_loc ht₀ x₀ u)

lemma lagrangianTrajOfInit_def {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ = fun u ↦ Classical.choose
      (exists_filippovTrajectoryFrom_of_memBV hf hf_conv hw hw_loc ht₀ x₀ u) := by rfl

/-- Specification of `lagrangianTrajOfInit`: it is a global forward Filippov trajectory starting
at `(t₀, x₀)` for an entropy solution with initial datum `u`. -/
theorem lagrangianTrajOfInit_spec {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (u : BV1D) :
    ∃ v : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v ∧
      IsFilippovTrajectoryFrom w v t₀ x₀
        (lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ u) := by
  rw [lagrangianTrajOfInit_def]
  exact Classical.choose_spec
    (exists_filippovTrajectoryFrom_of_memBV hf hf_conv hw hw_loc ht₀ x₀ u)

/-- `lagrangianTrajOfInit` is a Filippov trajectory for any Kružkov entropy solution `v` with
initial datum `u`. -/
theorem lagrangianTrajOfInit_isFilippovTrajectoryFrom_of_sol {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (u : BV1D) {v : ℝ → ℝ → ℝ}
    (hv : IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v) :
    IsFilippovTrajectoryFrom w v t₀ x₀ (lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ u) := by
  obtain ⟨v', hv', hz'⟩ := lagrangianTrajOfInit_spec hf hf_conv hw hw_loc ht₀ x₀ u
  obtain ⟨hu_memLp, -⟩ := ae_abs_le_totalVariationOn_of_memBV u
  have hv_ae : ∀ t ≥ 0, v' t =ᵐ[volume] v t := fun t ht ↦
    kruzkov1D_uniqueness_ae_locLip (hf.of_le (by norm_num)).locallyLipschitz hu_memLp hv hv' ht
  rw [isFilippovTrajectoryFrom_iff] at hz' ⊢
  refine ⟨hz'.1, hz'.2.mono_field fun t ht x _ hx ↦ ?_⟩
  rw [filippovVelSet_apply, ← essRightTrace_congr_ae (hv_ae t (ht₀.le.trans ht)) x,
    ← essLeftTrace_congr_ae (hv_ae t (ht₀.le.trans ht)) x, ← filippovVelSet_apply]
  exact hx

/-- Uniqueness on `[t₀, ∞)` of any Filippov trajectory `z` relative to `lagrangianTrajOfInit`. -/
theorem lagrangianTrajOfInit_eqOn_of_sol {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (u : BV1D) {v : ℝ → ℝ → ℝ}
    (hv : IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v) {z : ℝ → ℝ}
    (hz : IsFilippovTrajectoryFrom w v t₀ x₀ z) :
    EqOn z (lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ u) (Ici t₀) := by
  obtain ⟨hu_memLp, hu_bd⟩ := ae_abs_le_totalVariationOn_of_memBV u
  set M := (TauCeti.totalVariationOn volume ⊤ u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨c, hc, hf''⟩ := exists_uniform_convexity_Icc hf hf_conv hM
  obtain ⟨Lw, hw_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hw_loc M
  obtain ⟨z₀, -, huniq⟩ := exists_unique_filippovTrajectoryFrom_convex hf hM hc hf'' hu_memLp
    hu_bd hv hw hw_lip ht₀ x₀
  exact fun t ht ↦ (huniq z hz ht).trans
    (huniq _ (lagrangianTrajOfInit_isFilippovTrajectoryFrom_of_sol hf hf_conv hw hw_loc ht₀ x₀ u hv)
      ht).symm

/-- Lagrangian discrete-time particle-trajectory observation operator
`G(u) = (z(t₁), ..., z(t_J)) ∈ ℝ^J` mapping initial datum `u : BV1D` to trajectory positions. -/
noncomputable def lagrangianObsOfInit {J : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (tObs : Fin J → ℝ) (u : BV1D) :
    EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 (fun j ↦ lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ u (tObs j))

lemma lagrangianObsOfInit_def {J : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (tObs : Fin J → ℝ) :
    lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ tObs = fun u ↦
      WithLp.toLp 2 (fun j ↦ lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ u (tObs j)) := by
  rfl

@[simp, grind =] lemma lagrangianObsOfInit_apply {J : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) (tObs : Fin J → ℝ) (u : BV1D) (j : Fin J) :
    lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ tObs u j =
      lagrangianTrajOfInit hf hf_conv hw hw_loc ht₀ x₀ u (tObs j) := by rfl

private lemma tendsto_toLp_of_tendstoUniformlyOn {J : ℕ} {t₀ T : ℝ} {tObs : Fin J → ℝ}
    (htObs : ∀ j, tObs j ∈ Icc t₀ T) {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hunif : TendstoUniformlyOn z_n z atTop (Icc t₀ T)) :
    Tendsto (fun n ↦ WithLp.toLp 2 (fun j ↦ z_n n (tObs j))) atTop
      (𝓝 (WithLp.toLp 2 (fun j ↦ z (tObs j)))) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin J ↦ ℝ)).symm.continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun j ↦ hunif.tendsto_at (htObs j))

/-- **Continuity of `lagrangianObsOfInit` on `BV1D`**: if `tObs j ≥ t₀` for all `j`, then
`u ↦ (z(tObs 1), ..., z(tObs J))` is continuous from `BV1D` (`L¹ + TV`) to `ℝ^J`. -/
theorem continuous_lagrangianObsOfInit {J : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, t₀ ≤ tObs j) :
    Continuous (lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ tObs) := by
  by_cases hJ : Nonempty (Fin J)
  · rw [continuous_iff_seqContinuous]
    intro u_n u hu_lim
    have : Nonempty (Fin J) := hJ
    let T : ℝ := max (t₀ + 1) (Finset.univ.sup' Finset.univ_nonempty tObs)
    have ht₀T : t₀ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htObs_mem : ∀ j, tObs j ∈ Icc t₀ T := fun j ↦
      ⟨htObs j, (Finset.le_sup' tObs (Finset.mem_univ j)).trans (le_max_right _ _)⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
    let M : ℝ := ‖u‖ + 1
    have hM : 0 ≤ M := by positivity
    obtain ⟨c, hc, hf''⟩ := exists_uniform_convexity_Icc hf hf_conv hM
    obtain ⟨Lw, hw_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hw_loc M
    obtain ⟨hu_memLp, hu_bd⟩ := ae_abs_le_totalVariationOn_of_memBV u
    have hu_bdM : ∀ᵐ x ∂volume, |(u : ℝ → ℝ) x| ≤ M := hu_bd.mono fun x hx ↦ by
      have htv : (TauCeti.totalVariationOn volume ⊤ u).toReal ≤ ‖u‖ := by
        rw [TauCeti.BV.norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
      exact hx.trans (htv.trans (by linarith))
    obtain ⟨v, hv, hz⟩ := lagrangianTrajOfInit_spec hf hf_conv hw hw_loc ht₀ x₀ u
    let u_n' : ℕ → BV1D := fun k ↦ u_n (k + N)
    have hu_n'_bd : ∀ k, ∀ᵐ x ∂volume, |(u_n' k : ℝ → ℝ) x| ≤ M := fun k ↦ by
      obtain ⟨-, hk_bd⟩ := ae_abs_le_totalVariationOn_of_memBV (u_n' k)
      have hnorm : ‖u_n' k‖ ≤ M := by
        have hdist : ‖u_n' k - u‖ < 1 := by
          simpa only [dist_eq_norm, u_n'] using hN (k + N) (Nat.le_add_left N k)
        calc ‖u_n' k‖ = ‖(u_n' k - u) + u‖ := by abel_nf
          _ ≤ ‖u_n' k - u‖ + ‖u‖ := norm_add_le _ _
          _ ≤ 1 + ‖u‖ := by linarith
          _ = M := by ring
      have htv : (TauCeti.totalVariationOn volume ⊤ (u_n' k)).toReal ≤ ‖u_n' k‖ := by
        rw [TauCeti.BV.norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
      exact hk_bd.mono fun _ hx ↦ hx.trans (htv.trans hnorm)
    have hu_n'_l1 : ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ (u_n' k : ℝ → ℝ) x - (u : ℝ → ℝ) x) 1
          (volume.restrict K)) atTop (𝓝 0) := fun K _ ↦ by
      have hnorm_lim : Tendsto (fun k ↦ ENNReal.ofReal ‖u_n' k - u‖) atTop (𝓝 0) := by
        have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).comp (tendsto_add_atTop_nat N)
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
        (fun _ ↦ zero_le) (fun k ↦ ?_)
      have hsub_ae : (fun x ↦ (u_n' k : ℝ → ℝ) x - (u : ℝ → ℝ) x) =ᵐ[volume]
          ((u_n' k - u).toL1 : ℝ → ℝ) :=
        ((ae_restrict_iff' (TopologicalSpace.Opens.isOpen _).measurableSet).mp
          (TauCeti.BV.coeFn_sub (u_n' k) u).symm).mono fun x hx ↦ hx trivial
      have hnorm_l1 : eLpNorm ((u_n' k - u).toL1 : ℝ → ℝ) 1 volume =
          ENNReal.ofReal ‖(u_n' k - u).toL1‖ := by
        rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal]
        · congr 1; simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
        · exact (MeasureTheory.Lp.memLp (u_n' k - u).toL1).eLpNorm_lt_top.ne
      calc eLpNorm (fun x ↦ (u_n' k : ℝ → ℝ) x - (u : ℝ → ℝ) x) 1 (volume.restrict K)
          ≤ eLpNorm (fun x ↦ (u_n' k : ℝ → ℝ) x - (u : ℝ → ℝ) x) 1 volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm ((u_n' k - u).toL1 : ℝ → ℝ) 1 volume := eLpNorm_congr_ae hsub_ae
        _ = ENNReal.ofReal ‖(u_n' k - u).toL1‖ := hnorm_l1
        _ ≤ ENNReal.ofReal ‖u_n' k - u‖ :=
            ENNReal.ofReal_le_ofReal (TauCeti.BV.norm_toL1_le (u_n' k - u))
    choose v_n' hv_n' hz_n' using fun k ↦
      lagrangianTrajOfInit_spec hf hf_conv hw hw_loc ht₀ x₀ (u_n' k)
    have hunif := tendstoUniformlyOn_filippovTrajectory_convex hf hM hc hf'' hu_memLp hu_bdM hv
      (fun k ↦ (ae_abs_le_totalVariationOn_of_memBV (u_n' k)).1) hu_n'_bd hu_n'_l1 hv_n' hw hw_lip
      ht₀ ht₀T.le (fun k ↦ (hz_n' k).on_Icc ht₀T) (hz.on_Icc ht₀T)
    have hlim := tendsto_toLp_of_tendstoUniformlyOn htObs_mem hunif
    simpa only [lagrangianObsOfInit_def, u_n'] using (tendsto_add_atTop_iff_nat N).mp hlim
  · have : Subsingleton (EuclideanSpace ℝ (Fin J)) := by
      rw [not_nonempty_iff] at hJ
      exact ⟨fun x y ↦ PiLp.ext fun i ↦ (hJ.false i).elim⟩
    exact continuous_of_const fun x y ↦ Subsingleton.elim _ _

/-- **Bayesian well-posedness for initial-field recovery from Filippov trajectory observations
(`\label{t:LwpBay}`)**: on `BV1D` with probability prior `μ₀` and isotropic Gaussian noise `γ ≠ 0`,
the posterior `μ^y = gibbsPosterior μ₀ (gaussianMisfitPotential γ G y)` is well-defined
(`0 < Z ≤ 1`, probability measure, `μ^y ≪ μ₀` with exponential Radon–Nikodym density) and
continuous in `paperHellingerDist` with respect to `y`. -/
theorem bayesian_wellPosed_lagrangian_init {J : ℕ} {μ₀ : Measure BV1D} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, t₀ ≤ tObs j)
    (y : EuclideanSpace ℝ (Fin J)) {y_k : ℕ → EuclideanSpace ℝ (Fin J)}
    (hy : Tendsto y_k atTop (𝓝 y)) :
    let G := lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ tObs
    let μy := ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)
    (0 < ProbabilityTheory.gibbsPartition μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ∧
        ProbabilityTheory.gibbsPartition μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ≤ 1) ∧
      IsProbabilityMeasure μy ∧
      μy ≪ μ₀ ∧
      (μy.rnDeriv μ₀ =ᵐ[μ₀]
        fun u ↦ ENNReal.ofReal
          ((ProbabilityTheory.gibbsPartition μ₀
              (ProbabilityTheory.gaussianMisfitPotential γ G y))⁻¹ *
            Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))) ∧
      Tendsto (fun k ↦ paperHellingerDist μy
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G (y_k k)))) atTop (𝓝 0) := by
  intro G μy
  have hG_cont := continuous_lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ htObs
  have hΓ : ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  have hcov : ∀ y', covMisfitPotential ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)) G y' =
      ProbabilityTheory.gaussianMisfitPotential γ G y' := fun y' ↦ funext
    (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ G y')
  obtain ⟨⟨hZ_pos, hZ_le⟩, hprob, hhell⟩ :=
    hellinger_tendsto_covMisfitPotential (μ₀ := μ₀) hΓ hG_cont.measurable.aemeasurable y hy
  rw [hcov y] at hZ_pos hZ_le hprob
  have hhell' : Tendsto (fun k ↦ paperHellingerDist μy
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G (y_k k)))) atTop (𝓝 0) := by
    simpa only [μy, G, hcov] using hhell
  have hΦ_meas : AEMeasurable (ProbabilityTheory.gaussianMisfitPotential γ G y) μ₀ :=
    (ProbabilityTheory.continuous_gaussianMisfitPotential γ hG_cont y).measurable.aemeasurable
  have hΦ_int : Integrable (fun u ↦ Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))
      μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      (aemeasurable_exp_neg hΦ_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u
  obtain ⟨-, -, hac, hrn⟩ := bayes_gibbsPosterior_rnDeriv hΦ_meas hΦ_int
  exact ⟨⟨hZ_pos, hZ_le⟩, hprob, hac, hrn, hhell'⟩

end LagrangianWellPosedness

/-! ### Section 4: Posterior Convergence (`thm:p_conv-0-rate`, `rm_wass_con`,
`thm:p_conv-0-rate_vis`) -/

section PosteriorConvergence

private lemma aemeasurable_gaussianMisfitPotential {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} (γ : ℝ) (y : EuclideanSpace ℝ (Fin J))
    {G : X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀) :
    AEMeasurable (ProbabilityTheory.gaussianMisfitPotential γ G y) μ₀ := by
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
    ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
  simpa only [ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
    hq.measurable.comp_aemeasurable hG

private lemma integrable_exp_neg_gaussianMisfitPotential {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsFiniteMeasure μ₀] (γ : ℝ) (y : EuclideanSpace ℝ (Fin J))
    {G : X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀) :
    Integrable (fun u ↦ Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u)) μ₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (aemeasurable_exp_neg (aemeasurable_gaussianMisfitPotential γ y hG)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u

private lemma aemeasurable_ofReal_gibbsDensity {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hΦ : AEMeasurable Φ μ₀) :
    AEMeasurable (fun u ↦ ENNReal.ofReal (ProbabilityTheory.gibbsDensity μ₀ Φ u)) μ₀ := by
  rw [show (fun u ↦ ENNReal.ofReal (ProbabilityTheory.gibbsDensity μ₀ Φ u)) =
      fun u ↦ ENNReal.ofReal ((ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * Real.exp (-Φ u)) from
    funext fun u ↦ by rw [ProbabilityTheory.gibbsDensity_apply]]
  exact ((aemeasurable_exp_neg hΦ).const_mul _).ennreal_ofReal

private lemma aestronglyMeasurable_gibbsDensity {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hΦ : AEMeasurable Φ μ₀) :
    AEStronglyMeasurable (ProbabilityTheory.gibbsDensity μ₀ Φ) μ₀ := by
  rw [show ProbabilityTheory.gibbsDensity μ₀ Φ =
      fun u ↦ (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * Real.exp (-Φ u) from
    funext (ProbabilityTheory.gibbsDensity_apply μ₀ Φ)]
  exact ((aemeasurable_exp_neg hΦ).const_mul _).aestronglyMeasurable

private lemma gibbsDensity_nonneg {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hZ_nn : 0 ≤ ProbabilityTheory.gibbsPartition μ₀ Φ) (u : X) :
    0 ≤ ProbabilityTheory.gibbsDensity μ₀ Φ u := by
  rw [ProbabilityTheory.gibbsDensity_apply]
  exact mul_nonneg (inv_nonneg.mpr hZ_nn) (Real.exp_pos _).le

private lemma gibbsDensity_le_inv_of_nonneg {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hZ_nn : 0 ≤ ProbabilityTheory.gibbsPartition μ₀ Φ) (hΦ_nn : ∀ u, 0 ≤ Φ u)
    (u : X) :
    ProbabilityTheory.gibbsDensity μ₀ Φ u ≤ (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ := by
  rw [ProbabilityTheory.gibbsDensity_apply]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hZ_nn)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦ_nn u)))

private lemma integral_gibbsPosterior {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hΦ : AEMeasurable Φ μ₀) (hZ_nn : 0 ≤ ProbabilityTheory.gibbsPartition μ₀ Φ)
    (h : X → ℝ) :
    ∫ u, h u ∂(ProbabilityTheory.gibbsPosterior μ₀ Φ) =
      ∫ u, ProbabilityTheory.gibbsDensity μ₀ Φ u * h u ∂μ₀ := by
  rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
  simp_rw [← ProbabilityTheory.gibbsDensity_def]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_ofReal_gibbsDensity hΦ)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (gibbsDensity_nonneg hZ_nn u)]

private lemma integrable_gibbsDensity_mul {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ₀ : Measure X} {Φ : X → ℝ} (hΦ : AEMeasurable Φ μ₀)
    (hZ_nn : 0 ≤ ProbabilityTheory.gibbsPartition μ₀ Φ) (hΦ_nn : ∀ u, 0 ≤ Φ u)
    {h : X → ℝ} (hh : LipschitzWith 1 h) (hh_abs : ∀ u : X, |h u| ≤ ‖u‖)
    (hnorm : Integrable (fun u : X ↦ ‖u‖) μ₀) :
    Integrable (fun u ↦ ProbabilityTheory.gibbsDensity μ₀ Φ u * h u) μ₀ := by
  refine (hnorm.const_mul (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹).mono'
    ((aestronglyMeasurable_gibbsDensity hΦ).mul hh.continuous.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsDensity_nonneg hZ_nn u)]
  exact mul_le_mul (gibbsDensity_le_inv_of_nonneg hZ_nn hΦ_nn u) (hh_abs u) (abs_nonneg _)
    (inv_nonneg.mpr hZ_nn)

private lemma isFilippovTrajectoryFrom_to_on {w : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {t₀ T x₀ : ℝ}
    {z : ℝ → ℝ} (ht₀T : t₀ ≤ T) (hz : IsFilippovTrajectoryFrom w v t₀ x₀ z) :
    IsFilippovTrajectoryOn w v t₀ T x₀ z := by
  rcases ht₀T.eq_or_lt with rfl | hlt
  · rw [isFilippovTrajectoryFrom_iff] at hz
    refine isFilippovTrajectoryOn_iff.mpr ⟨hz.1, ⟨fun _ ↦ 0, IntervalIntegrable.zero,
      fun t ht ↦ ?_, ?_⟩⟩
    · have hteq : t = t₀ := le_antisymm ht.2 ht.1
      simp [hteq]
    · simp
  · exact hz.on_Icc hlt

/-- **Bayesian posterior convergence under Oleĭnik-controlled approximations
(`\label{thm:p_conv-0-rate}`)** (covering exact-solution perturbations `δ = 0` and front-tracking
approximations `δ n → 0`): if for `μ₀`-almost every `u : BV1D`, the approximating fields `v_n n u`
converge in $L^1_{\mathrm{loc}}(\mathbb{R})$ to an entropy solution of `u` with uniform Oleĭnik
control, then the approximate trajectory posteriors converge to `μ^y` in `paperHellingerDist`. -/
theorem bayesian_posterior_conv_lagrangian_of_oleinik {J : ℕ} {μ₀ : Measure BV1D}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ}
    (htObs : ∀ j, tObs j ∈ Icc t₀ T) (y : EuclideanSpace ℝ (Fin J))
    {v_n : ℕ → BV1D → ℝ → ℝ → ℝ} {δ : ℕ → BV1D → ℝ} {z_n : ℕ → BV1D → ℝ → ℝ}
    (happrox : ∀ᵐ (u : BV1D) ∂μ₀, ∃ (v : ℝ → ℝ → ℝ) (c : ℝ), 0 < c ∧
      (∀ s ∈ Icc (-(TauCeti.totalVariationOn volume ⊤ u).toReal)
        (TauCeti.totalVariationOn volume ⊤ u).toReal, c ≤ deriv (deriv f) s) ∧
      IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v ∧
      (∀ n, ∀ t ∈ Icc t₀ T, IsJumpContinuous (v_n n u t)) ∧
      (∀ n, ∀ t ∈ Icc t₀ T, HasLowerOleinikBoundAe (1 / (c * t)) (v_n n u t) (δ n u)) ∧
      Tendsto (fun n ↦ δ n u) atTop (𝓝 0) ∧
      (∀ t ∈ Icc t₀ T, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n u t x - v t x) 1 (volume.restrict K))
          atTop (𝓝 0)) ∧
      (∀ n, IsFilippovTrajectoryOn w (v_n n u) t₀ T x₀ (z_n n u)))
    (hGn_meas : ∀ n, AEMeasurable
      (fun u : BV1D ↦ WithLp.toLp 2 (fun j ↦ z_n n u (tObs j))) μ₀) :
    let G := lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ tObs
    let G_n : ℕ → BV1D → EuclideanSpace ℝ (Fin J) :=
      fun n u ↦ WithLp.toLp 2 (fun j ↦ z_n n u (tObs j))
    Tendsto (fun n ↦ paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)))
      atTop (𝓝 0) := by
  intro G G_n
  have hG_cont := continuous_lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀
    (fun j ↦ (htObs j).1)
  refine hellinger_tendsto_of_pointwise_tendsto_gaussianMisfit hγ y hG_cont.measurable.aemeasurable
    hGn_meas ?_
  filter_upwards [happrox] with u ⟨v, c, hc, hf'', hv, hvn_jc, hvn_ol, hδ, hl1, hzn⟩
  obtain ⟨hu_memLp, hu_bd⟩ := ae_abs_le_totalVariationOn_of_memBV u
  obtain ⟨Lw, hw_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hw_loc
    (TauCeti.totalVariationOn volume ⊤ u).toReal
  have hz_on := isFilippovTrajectoryFrom_to_on ht₀T
    (lagrangianTrajOfInit_isFilippovTrajectoryFrom_of_sol hf hf_conv hw hw_loc ht₀ x₀ u hv)
  have hunif := tendstoUniformlyOn_filippovTrajectory_of_oleinik hf ENNReal.toReal_nonneg hc hf''
    hu_memLp hu_bd hv hw hw_lip ht₀ ht₀T hvn_jc hvn_ol hδ hl1 hzn hz_on
  exact tendsto_toLp_of_tendstoUniformlyOn htObs hunif

/-- **Bayesian posterior convergence under initial-data approximation
(`\label{thm:p_conv-0-rate}`)**: for measurable approximations `u_n : ℕ → BV1D → BV1D` converging
`μ₀`-a.e. to `u` in `BV1D`, the approximate posteriors converge to `μ^y` in `paperHellingerDist`. -/
theorem bayesian_posterior_conv_lagrangian {J : ℕ} {μ₀ : Measure BV1D} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) {tObs : Fin J → ℝ} (htObs : ∀ j, t₀ ≤ tObs j)
    (y : EuclideanSpace ℝ (Fin J)) {u_n : ℕ → BV1D → BV1D}
    (hun_meas : ∀ n, AEMeasurable (u_n n) μ₀)
    (hun_conv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ u_n n u) atTop (𝓝 u)) :
    let G := lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ tObs
    let G_n : ℕ → BV1D → EuclideanSpace ℝ (Fin J) := fun n u ↦ G (u_n n u)
    Tendsto (fun n ↦ paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)))
      atTop (𝓝 0) := by
  intro G G_n
  have hG_cont := continuous_lagrangianObsOfInit hf hf_conv hw hw_loc ht₀ x₀ htObs
  exact hellinger_tendsto_of_pointwise_tendsto_gaussianMisfit hγ y hG_cont.measurable.aemeasurable
    (fun n ↦ hG_cont.measurable.comp_aemeasurable (hun_meas n))
    (hun_conv.mono fun u hu ↦ hG_cont.continuousAt.tendsto.comp hu)

private lemma hasFiniteMoment_one_gibbsPosterior_of_integrable_norm {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {Φ : X → ℝ} (hΦ_meas : AEMeasurable Φ μ₀)
    (hΦ_nn : ∀ u, 0 ≤ Φ u) (hnorm : Integrable (fun u : X ↦ ‖u‖) μ₀) :
    TauCeti.HasFiniteMoment 1 (ProbabilityTheory.gibbsPosterior μ₀ Φ) := by
  have hL : Integrable (fun u ↦ Real.exp (-Φ u)) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono' (aemeasurable_exp_neg hΦ_meas).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact hΦ_nn u
  have hZ := ProbabilityTheory.gibbsPartition_pos hL
  have : IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior μ₀ Φ) :=
    ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by simp) (by simp) (0 : X)]
  have h_le : ∫⁻ u, edist (0 : X) u ^ (1 : ℝ≥0∞).toReal ∂(ProbabilityTheory.gibbsPosterior μ₀ Φ) ≤
      ENNReal.ofReal (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * ∫⁻ u, ENNReal.ofReal ‖u‖ ∂μ₀ := by
    rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
    simp_rw [← ProbabilityTheory.gibbsDensity_def]
    have hed_meas : AEMeasurable (fun u : X ↦ edist (0 : X) u ^ (1 : ℝ≥0∞).toReal) μ₀ :=
      ((continuous_const.edist continuous_id).measurable.pow_const _).aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_ofReal_gibbsDensity hΦ_meas) hed_meas,
      ← lintegral_const_mul _ measurable_norm.ennreal_ofReal]
    refine lintegral_mono fun u ↦ ?_
    simp only [Pi.mul_apply, ENNReal.toReal_one, ENNReal.rpow_one, edist_zero_left]
    rw [show (‖u‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖u‖ from by
      rw [ENNReal.ofReal, Real.toNNReal_eq_nnNorm_of_nonneg (norm_nonneg u)]; simp]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (gibbsDensity_le_inv_of_nonneg hZ.le hΦ_nn u)) (ENNReal.ofReal ‖u‖)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnorm.lintegral_lt_top.ne) h_le

/-- **1-Wasserstein posterior convergence (`\label{rm_wass_con}`)** via Kantorovich–Rubinstein
duality: on any Polish normed space `X` with `∫ ‖u‖ dμ₀ < ∞`, pointwise a.e. convergence
`G_n u → G u` implies `TauCeti.wassersteinEDist 1 (μ_n n) μ → 0`. -/
theorem wasserstein_tendsto_of_pointwise_tendsto_gaussianMisfit {X : Type*} {J : ℕ}
    [NormedAddCommGroup X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hnorm : Integrable (fun u : X ↦ ‖u‖) μ₀) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin J)) {G : X → EuclideanSpace ℝ (Fin J)}
    {G_n : ℕ → X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀)
    (hGn : ∀ n, AEMeasurable (G_n n) μ₀)
    (hconv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ G_n n u) atTop (𝓝 (G u))) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist 1
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G y))) atTop (𝓝 0) := by
  let Φ : X → ℝ := ProbabilityTheory.gaussianMisfitPotential γ G y
  let Φ_n : ℕ → X → ℝ := fun n ↦ ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y
  have hΦ_meas := aemeasurable_gaussianMisfitPotential γ y hG
  have hΦn_meas := fun n ↦ aemeasurable_gaussianMisfitPotential γ y (hGn n)
  have hL := integrable_exp_neg_gaussianMisfitPotential γ y hG
  have hLn := fun n ↦ integrable_exp_neg_gaussianMisfitPotential γ y (hGn n)
  let Z := ProbabilityTheory.gibbsPartition μ₀ Φ
  let Z_n : ℕ → ℝ := fun n ↦ ProbabilityTheory.gibbsPartition μ₀ (Φ_n n)
  have hZ := ProbabilityTheory.gibbsPartition_pos hL
  have hZn := fun n ↦ ProbabilityTheory.gibbsPartition_pos (hLn n)
  have : IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior μ₀ Φ) :=
    ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL
  have hprob_n := fun n ↦ ProbabilityTheory.isProbabilityMeasure_gibbsPosterior (hLn n)
  have hmom := hasFiniteMoment_one_gibbsPosterior_of_integrable_norm hΦ_meas
    (ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y) hnorm
  have hmom_n := fun n ↦ hasFiniteMoment_one_gibbsPosterior_of_integrable_norm (hΦn_meas n)
    (ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y) hnorm
  have hΦ_conv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ Φ_n n u) atTop (𝓝 (Φ u)) := by
    have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
    exact hconv.mono fun u hu ↦ by
      simpa only [Φ, Φ_n, ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
        hq.continuousAt.tendsto.comp hu
  have hZ_lim : Tendsto Z_n atTop (𝓝 Z) := by
    simp_rw [Z_n, Z, ProbabilityTheory.gibbsPartition_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (aemeasurable_exp_neg (hΦn_meas n)).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y u)
      (hΦ_conv.mono fun u hu ↦ Real.continuous_exp.continuousAt.tendsto.comp hu.neg)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hZ_lim.eventually (Ioi_mem_nhds (half_lt_self hZ)))
  let B : ℕ → ℝ := fun n ↦ ∫ u, ‖u‖ * |ProbabilityTheory.gibbsDensity μ₀ (Φ_n n) u -
      ProbabilityTheory.gibbsDensity μ₀ Φ u| ∂μ₀
  have hB_le : ∀ n, TauCeti.wassersteinEDist 1
      (ProbabilityTheory.gibbsPosterior μ₀ (Φ_n n))
      (ProbabilityTheory.gibbsPosterior μ₀ Φ) ≤ ENNReal.ofReal (B n) := fun n ↦ by
    have := hprob_n n
    rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero (hmom_n n) hmom (0 : X)]
    refine iSup₂_le fun h hh ↦ iSup_le fun hh0 ↦ ENNReal.ofReal_le_ofReal ?_
    have hh_abs : ∀ u : X, |h u| ≤ ‖u‖ := fun u ↦ by
      simpa only [hh0, Real.dist_eq, Real.norm_eq_abs, sub_zero, dist_zero_right, NNReal.coe_one,
        one_mul] using hh.dist_le_mul u 0
    have hh_int_n := integrable_gibbsDensity_mul (hΦn_meas n) (hZn n).le
      (ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y) hh hh_abs hnorm
    have hh_int := integrable_gibbsDensity_mul hΦ_meas hZ.le
      (ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y) hh hh_abs hnorm
    have hint_n := integral_gibbsPosterior (hΦn_meas n) (hZn n).le h
    have hint := integral_gibbsPosterior hΦ_meas hZ.le h
    have hB_int : Integrable (fun u ↦ ‖u‖ *
        |ProbabilityTheory.gibbsDensity μ₀ (Φ_n n) u - ProbabilityTheory.gibbsDensity μ₀ Φ u|)
        μ₀ := by
      refine (hnorm.const_mul ((Z_n n)⁻¹ + Z⁻¹)).mono'
        (hnorm.aestronglyMeasurable.mul
          ((aestronglyMeasurable_gibbsDensity (hΦn_meas n)).sub
            (aestronglyMeasurable_gibbsDensity hΦ_meas)).norm)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), mul_comm]
      have h1 := gibbsDensity_nonneg (hZn n).le (Φ := Φ_n n) u
      have h2 := gibbsDensity_nonneg hZ.le (Φ := Φ) u
      have h1' := gibbsDensity_le_inv_of_nonneg (hZn n).le
        (ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y) u
      have h2' := gibbsDensity_le_inv_of_nonneg hZ.le
        (ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y) u
      have hdiff : |ProbabilityTheory.gibbsDensity μ₀ (Φ_n n) u -
          ProbabilityTheory.gibbsDensity μ₀ Φ u| ≤ (Z_n n)⁻¹ + Z⁻¹ := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
    rw [hint_n, hint, ← integral_sub hh_int_n hh_int]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (integral_mono (hh_int_n.sub hh_int).abs hB_int fun u ↦ ?_))
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hh_abs u) (abs_nonneg _)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N, show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ₀ by simp]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ (3 / Z) * ‖u‖)
      (fun k ↦ hnorm.aestronglyMeasurable.mul
        ((aestronglyMeasurable_gibbsDensity (hΦn_meas (k + N))).sub
          (aestronglyMeasurable_gibbsDensity hΦ_meas)).norm)
      (hnorm.const_mul (3 / Z)) (fun k ↦ ae_of_all _ fun u ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
      have hZk_gt : Z / 2 < Z_n (k + N) := hN (k + N) (Nat.le_add_left N k)
      have h1 := gibbsDensity_nonneg (hZn (k + N)).le (Φ := Φ_n (k + N)) u
      have h2 := gibbsDensity_nonneg hZ.le (Φ := Φ) u
      have h1' : ProbabilityTheory.gibbsDensity μ₀ (Φ_n (k + N)) u ≤ 2 / Z :=
        (gibbsDensity_le_inv_of_nonneg (hZn (k + N)).le
          (ProbabilityTheory.gaussianMisfitPotential_nonneg γ _ y) u).trans
          ((inv_anti₀ (half_pos hZ) hZk_gt.le).trans_eq (inv_div Z 2))
      have h2' : ProbabilityTheory.gibbsDensity μ₀ Φ u ≤ 1 / Z := by
        rw [one_div]
        exact gibbsDensity_le_inv_of_nonneg hZ.le
          (ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y) u
      have hle13 : 1 / Z ≤ 3 / Z := div_le_div_of_nonneg_right (by norm_num) hZ.le
      have hle23 : 2 / Z ≤ 3 / Z := div_le_div_of_nonneg_right (by norm_num) hZ.le
      have hdiff : |ProbabilityTheory.gibbsDensity μ₀ (Φ_n (k + N)) u -
          ProbabilityTheory.gibbsDensity μ₀ Φ u| ≤ 3 / Z := by
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_eq (mul_comm _ _)
    · filter_upwards [hΦ_conv] with u hu
      have hZ_shift := hZ_lim.comp (tendsto_add_atTop_nat N)
      have hu_shift := hu.comp (tendsto_add_atTop_nat N)
      have hd_lim : Tendsto (fun k ↦ ProbabilityTheory.gibbsDensity μ₀ (Φ_n (k + N)) u) atTop
          (𝓝 (ProbabilityTheory.gibbsDensity μ₀ Φ u)) := by
        simp_rw [ProbabilityTheory.gibbsDensity_apply]
        exact (hZ_shift.inv₀ hZ.ne').mul
          (Real.continuous_exp.continuousAt.tendsto.comp hu_shift.neg)
      simpa only [sub_self, abs_zero, mul_zero] using
        (tendsto_const_nhds (x := ‖u‖)).mul
          (hd_lim.sub (tendsto_const_nhds (x := ProbabilityTheory.gibbsDensity μ₀ Φ u))).abs
  have hofReal_lim : Tendsto (fun n ↦ ENNReal.ofReal (B n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hB_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_lim
    (fun _ ↦ zero_le) hB_le

/-- **1-Wasserstein posterior convergence under Gaussian priors (`\label{rm_wass_con}`)**: when
`μ₀` is a Gaussian probability measure on a Polish Banach space `X`, Fernique's theorem
(`ProbabilityTheory.IsGaussian.integrable_id`) supplies `∫ ‖u‖ dμ₀ < ∞` automatically. -/
theorem wasserstein_tendsto_of_isGaussian {X : Type*} {J : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    [ProbabilityTheory.IsGaussian μ₀] (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin J)) {G : X → EuclideanSpace ℝ (Fin J)}
    {G_n : ℕ → X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀)
    (hGn : ∀ n, AEMeasurable (G_n n) μ₀)
    (hconv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ G_n n u) atTop (𝓝 (G u))) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist 1
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G y))) atTop (𝓝 0) :=
  wasserstein_tendsto_of_pointwise_tendsto_gaussianMisfit
    (ProbabilityTheory.IsGaussian.integrable_id (μ := μ₀)).norm γ y hG hGn hconv

/-- **Vanishing-viscosity Bayesian posterior convergence (`\label{thm:p_conv-0-rate_vis}`)**:
for uniformly convex $C^3$ flux `f`, `w` satisfying `SatisfiesVelocityConvexAssump` and
`LocallyLipschitz w`, and any sequence `ε_n → 0⁺`, bounded viscous solutions `uε n u` and their
corresponding ODE trajectories `z_n n u` (`deriv (z_n n u) t = w (uε n u t (z_n n u t))` a.e.)
induce approximate posteriors converging to `μ^y` in `paperHellingerDist`. -/
theorem bayesian_posterior_conv_lagrangian_vis {J : ℕ} {μ₀ : Measure BV1D}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hf_conv : ∀ s : ℝ, 0 < deriv (deriv f) s) {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConvexAssump w) (hw_loc : LocallyLipschitz w)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (x₀ : ℝ) {tObs : Fin J → ℝ}
    (htObs : ∀ j, tObs j ∈ Icc t₀ T) (y : EuclideanSpace ℝ (Fin J))
    {ε_n : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_n n) (hε_lim : Tendsto ε_n atTop (𝓝 0))
    {uε : ℕ → BV1D → ℝ → ℝ → ℝ}
    (huε_sol : ∀ n (u : BV1D), IsViscousConservationSolutionOn f (ε_n n) (u : ℝ → ℝ) (uε n u))
    (huε_bd : ∀ n (u : BV1D), ∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |uε n u t x| ≤ C)
    {z_n : ℕ → BV1D → ℝ → ℝ}
    (hzn_ac : ∀ n (u : BV1D), ODE.IsAbsolutelyContinuousOn (z_n n u) t₀ T)
    (hzn_init : ∀ n (u : BV1D), z_n n u t₀ = x₀)
    (hzn_ode : ∀ n (u : BV1D), ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      deriv (z_n n u) t = w (uε n u t (z_n n u t)))
    (hGn_meas : ∀ n, AEMeasurable
      (fun u : BV1D ↦ WithLp.toLp 2 (fun j ↦ z_n n u (tObs j))) μ₀) :
    let G := lagrangianObsOfInit (hf.of_le (by norm_num)) hf_conv hw hw_loc ht₀ x₀ tObs
    let G_n : ℕ → BV1D → EuclideanSpace ℝ (Fin J) :=
      fun n u ↦ WithLp.toLp 2 (fun j ↦ z_n n u (tObs j))
    Tendsto (fun n ↦ paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)))
      atTop (𝓝 0) := by
  intro G G_n
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hG_cont := continuous_lagrangianObsOfInit hf2 hf_conv hw hw_loc ht₀ x₀
    (fun j ↦ (htObs j).1)
  refine hellinger_tendsto_of_pointwise_tendsto_gaussianMisfit hγ y hG_cont.measurable.aemeasurable
    hGn_meas (ae_of_all _ fun u ↦ ?_)
  obtain ⟨hu_memLp, hu_bd⟩ := ae_abs_le_totalVariationOn_of_memBV u
  set M := (TauCeti.totalVariationOn volume ⊤ u).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨c, hc, hf''⟩ := exists_uniform_convexity_Icc hf2 hf_conv hM
  obtain ⟨Lw, hw_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hw_loc M
  obtain ⟨v, hv, hz⟩ := lagrangianTrajOfInit_spec hf2 hf_conv hw hw_loc ht₀ x₀ u
  have hz_on := isFilippovTrajectoryFrom_to_on ht₀T hz
  obtain ⟨u_n, -, hu_uniq, -, -, -, htraj⟩ :=
    tendstoUniformlyOn_vanishingViscosity_trajectory_convex hf hM hc hf'' hu_memLp hu_bd hv hw
      hw_lip ht₀ ht₀T hz_on hε_pos hε_lim
  have hode : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      deriv (z_n n u) t = w (u_n n t (z_n n u t)) := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hzn_ode n u] with t ht hdz
    have heq := hu_uniq n (uε n u) (huε_sol n u) (huε_bd n u) t (ht₀.trans_le ht.1) (z_n n u t)
    rwa [← heq]
  exact tendsto_toLp_of_tendstoUniformlyOn htObs
    (htraj (fun n ↦ z_n n u) (fun n ↦ hzn_ac n u) (fun n ↦ hzn_init n u) hode)

end PosteriorConvergence

end Papers.arxiv_2307_14536

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Coupling

import PaperLib.Probability.ConvexOrder.MartingaleStrassen

/-!
# Robust American Option Exercise Plans, Relaxed Martingale Transports, and Duality Definitions

Primal, subproblem, relaxed primal, and relaxed dual optimization problems, martingale transport
spaces, exercise randomization equivalences, integrability bounds, and weak duality for two-period
American option pricing under martingale optimal transport model uncertainty (Sections 1 and 2 of
Tongseok Lim, *Optimal exercise decision of American options under model uncertainty*,
`arXiv:2310.14473v2`).

## Main declarations

* `Papers.arxiv_2310_14473.IsFiniteMartingaleTransport`,
  `Papers.arxiv_2310_14473.isFiniteMartingaleTransport_iff_zero_or_smul`,
  `Papers.arxiv_2310_14473.IsFiniteMartingaleTransport.integral_mul_sub_eq_zero`: finite-mass
  martingale transports `γ ∈ \overline{\mathcal{M}}` on `ℝ × ℝ`, normalization characterization,
  conic/kernel closure, and martingale annihilation.
* `Papers.arxiv_2310_14473.IsRelaxedMartingalePlan`,
  `Papers.arxiv_2310_14473.IsRelaxedMartingalePlan.le_sum`,
  `Papers.arxiv_2310_14473.IsRelaxedMartingalePlan.convex_comb`: vectorial relaxed martingale
  plans `γ ∈ \mathcal{M}_L(\mu, \nu)`, marginal bounds, convexity, and nonemptiness under
  `ConvexOrder`.
* `Papers.arxiv_2310_14473.sharedKernelPair`, `Papers.arxiv_2310_14473.americanCostVec`,
  `Papers.arxiv_2310_14473.americanPutPayoff`: shared-kernel exercise pairs, option payoff
  vectors, Radon–Nikodym `[0, 1]` randomization, pure-exercise mutual-singularity / lattice-meet
  equivalences, midpoint non-convexity witness, and Hobson–Norgilas American put payoff `(K - x)⁺`.
* `Papers.arxiv_2310_14473.americanPrimalPayoff`,
  `Papers.arxiv_2310_14473.americanSubproblemValue`,
  `Papers.arxiv_2310_14473.americanPrimalValue`,
  `Papers.arxiv_2310_14473.IsAmericanPrimalOptimizer`,
  `Papers.arxiv_2310_14473.relaxedPrimalPayoff`, `Papers.arxiv_2310_14473.relaxedPrimalValue`,
  `Papers.arxiv_2310_14473.IsRelaxedPrimalOptimizer`,
  `Papers.arxiv_2310_14473.IsRelaxedDualFeasible`,
  `Papers.arxiv_2310_14473.relaxedDualValue`: primal `P_c`, subproblem `P_c(μ₁)`, relaxed primal
  `\overline{P}_c`, dual `\overline{D}_c` over `\overline{\Psi}_c`, `P_c ≤ \overline{P}_c`,
  optimizer transfer (`P_c = \overline{P}_c`), and weak duality `\overline{P}_c ≤ \overline{D}_c`.

## Source correspondence

* Section 1 (`arXiv:2310.14473v2`):
  `Papers.arxiv_2310_14473.nonempty_isMartingaleCouplingMeasure_iff_convexOrder`,
  `Papers.arxiv_2310_14473.sharedKernelPair`, `Papers.arxiv_2310_14473.americanCostVec`,
  `Papers.arxiv_2310_14473.le_iff_exists_measurable_Icc_withDensity`,
  `Papers.arxiv_2310_14473.mutuallySingular_sub_iff_exists_restrict`,
  `Papers.arxiv_2310_14473.mutuallySingular_sub_iff_inf_eq_zero`,
  `Papers.arxiv_2310_14473.americanPutPayoff`,
  `Papers.arxiv_2310_14473.exists_domination_americanPutPayoff`,
  `Papers.arxiv_2310_14473.americanPrimalPayoff`,
  `Papers.arxiv_2310_14473.americanSubproblemValue`,
  `Papers.arxiv_2310_14473.americanPrimalValue`,
  `Papers.arxiv_2310_14473.IsAmericanPrimalOptimizer`,
  `Papers.arxiv_2310_14473.americanPrimalValue_eq_sSup_subproblem`,
  `Papers.arxiv_2310_14473.exists_sharedKernelPair_midpoint_not_sharedKernelPair`.
* Section 2 (`arXiv:2310.14473v2`): `Papers.arxiv_2310_14473.IsFiniteMartingaleTransport`,
  `Papers.arxiv_2310_14473.isFiniteMartingaleTransport_iff_zero_or_smul`,
  `Papers.arxiv_2310_14473.IsFiniteMartingaleTransport.integral_mul_sub_eq_zero`,
  `Papers.arxiv_2310_14473.IsRelaxedMartingalePlan`,
  `Papers.arxiv_2310_14473.IsRelaxedMartingalePlan.le_sum`,
  `Papers.arxiv_2310_14473.IsRelaxedMartingalePlan.convex_comb`,
  `Papers.arxiv_2310_14473.relaxedPrimalPayoff`,
  `Papers.arxiv_2310_14473.relaxedPrimalValue`,
  `Papers.arxiv_2310_14473.IsRelaxedPrimalOptimizer`,
  `Papers.arxiv_2310_14473.IsRelaxedDualFeasible`,
  `Papers.arxiv_2310_14473.relaxedDualValue`,
  `Papers.arxiv_2310_14473.americanPrimalValue_le_relaxedPrimalValue`,
  `Papers.arxiv_2310_14473.IsAmericanPrimalOptimizer.isRelaxedPrimalOptimizer`,
  `Papers.arxiv_2310_14473.relaxedPrimalValue_le_relaxedDualValue`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_14473

private lemma measure_zero_le {α : Type*} [MeasurableSpace α] (m : Measure α) : 0 ≤ m :=
  fun _ ↦ zero_le

/-! ### Finite-mass and vectorial relaxed martingale transports -/

/-- For Borel probability measures `μ, ν` on `ℝ`, `\mathcal{M}(\mu, \nu) ≠ ∅ ↔ ConvexOrder μ ν`. -/
theorem nonempty_isMartingaleCouplingMeasure_iff_convexOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    {π : Measure (ℝ × ℝ) | IsMartingaleCouplingMeasure π μ ν}.Nonempty ↔ ConvexOrder μ ν :=
  exists_isMartingaleCouplingMeasure_iff_convexOrder_real

/-- Scaling a martingale coupling `π` on `ℝ × ℝ` by `c ≠ ⊤` preserves the martingale property. -/
theorem isMartingaleCouplingMeasure_smul {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : IsMartingaleCouplingMeasure π μ ν) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsMartingaleCouplingMeasure (c • π) (c • μ) (c • ν) := by
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have hfin : IsFiniteMeasure (c • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)⟩
  refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr ⟨hπ.isCoupling.smul c, hfin,
    hπ.integrable_id_left.smul_measure hc, hπ.integrable_id_right.smul_measure hc, fun s hs ↦ ?_⟩
  rw [Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    (isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp hπ).2.2.2.2 s hs]

/-- Adding two martingale couplings on `ℝ × ℝ` yields a martingale coupling of summed marginals. -/
theorem isMartingaleCouplingMeasure_add {π₁ π₂ : Measure (ℝ × ℝ)} {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (h₁ : IsMartingaleCouplingMeasure π₁ μ₁ ν₁) (h₂ : IsMartingaleCouplingMeasure π₂ μ₂ ν₂) :
    IsMartingaleCouplingMeasure (π₁ + π₂) (μ₁ + μ₂) (ν₁ + ν₂) := by
  have : IsFiniteMeasure μ₁ := h₁.isFiniteMeasure_left
  have : IsFiniteMeasure μ₂ := h₂.isFiniteMeasure_left
  refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr ⟨h₁.isCoupling.add h₂.isCoupling,
    inferInstance, h₁.integrable_id_left.add_measure h₂.integrable_id_left,
    h₁.integrable_id_right.add_measure h₂.integrable_id_right, fun s hs ↦ ?_⟩
  have hid₁ : IntegrableOn (fun x : ℝ ↦ x) s μ₁ := h₁.integrable_id_left.integrableOn
  have hid₂ : IntegrableOn (fun x : ℝ ↦ x) s μ₂ := h₂.integrable_id_left.integrableOn
  rw [Measure.restrict_add, Measure.restrict_add,
    integral_add_measure h₁.integrable_snd.integrableOn h₂.integrable_snd.integrableOn,
    integral_add_measure hid₁ hid₂,
    (isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp h₁).2.2.2.2 s hs,
    (isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mp h₂).2.2.2.2 s hs]

/-- A measure `γ` on `ℝ × ℝ` is a **finite-mass martingale transport**
(`γ ∈ \overline{\mathcal{M}}`) if it is a martingale coupling between `γ.fst` and `γ.snd`. -/
def IsFiniteMartingaleTransport (γ : Measure (ℝ × ℝ)) : Prop :=
  IsMartingaleCouplingMeasure γ γ.fst γ.snd
lemma isFiniteMartingaleTransport_def (γ : Measure (ℝ × ℝ)) :
    IsFiniteMartingaleTransport γ = IsMartingaleCouplingMeasure γ γ.fst γ.snd := by rfl
@[simp, grind =]
lemma isFiniteMartingaleTransport_iff {γ : Measure (ℝ × ℝ)} :
    IsFiniteMartingaleTransport γ ↔ IsMartingaleCouplingMeasure γ γ.fst γ.snd := by rfl
lemma IsFiniteMartingaleTransport.isFiniteMeasure {γ : Measure (ℝ × ℝ)}
    (hγ : IsFiniteMartingaleTransport γ) : IsFiniteMeasure γ :=
  IsMartingaleCouplingMeasure.isFiniteMeasure hγ

/-- Every finite-mass martingale transport orders its marginals in `IsConvexOrderLe`. -/
theorem IsFiniteMartingaleTransport.isConvexOrderLe {γ : Measure (ℝ × ℝ)}
    (hγ : IsFiniteMartingaleTransport γ) : IsConvexOrderLe γ.fst γ.snd :=
  IsMartingaleCouplingMeasure.isConvexOrderLe hγ

/-- The zero measure on `ℝ × ℝ` is a finite-mass martingale transport. -/
theorem isFiniteMartingaleTransport_zero : IsFiniteMartingaleTransport (0 : Measure (ℝ × ℝ)) := by
  rw [isFiniteMartingaleTransport_iff, Measure.fst_zero, Measure.snd_zero]
  exact isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr ⟨TauCeti.isCoupling_zero,
    inferInstance, integrable_zero_measure, integrable_zero_measure, fun _ _ ↦ by simp⟩

/-- Any martingale coupling `π` between `μ` and `ν` is a finite-mass martingale transport. -/
theorem isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) : IsFiniteMartingaleTransport π := by
  rwa [isFiniteMartingaleTransport_iff, hπ.fst_eq, hπ.snd_eq]

/-- Closure of `IsFiniteMartingaleTransport` under scalar multiplication by `c ≠ ⊤`. -/
theorem IsFiniteMartingaleTransport.smul {γ : Measure (ℝ × ℝ)}
    (hγ : IsFiniteMartingaleTransport γ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMartingaleTransport (c • γ) :=
  isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure
    (isMartingaleCouplingMeasure_smul hγ hc)

/-- Closure of `IsFiniteMartingaleTransport` under binary measure addition. -/
theorem IsFiniteMartingaleTransport.add {γ₁ γ₂ : Measure (ℝ × ℝ)}
    (h₁ : IsFiniteMartingaleTransport γ₁) (h₂ : IsFiniteMartingaleTransport γ₂) :
    IsFiniteMartingaleTransport (γ₁ + γ₂) :=
  isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure
    (isMartingaleCouplingMeasure_add h₁ h₂)

/-- Closure of `IsFiniteMartingaleTransport` under finite sums over a `Finset`. -/
theorem IsFiniteMartingaleTransport.finset_sum {ι : Type*} (s : Finset ι)
    {γ : ι → Measure (ℝ × ℝ)} (hγ : ∀ i ∈ s, IsFiniteMartingaleTransport (γ i)) :
    IsFiniteMartingaleTransport (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isFiniteMartingaleTransport_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hγ a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hγ i (Finset.mem_insert_of_mem hi))

/-- Normalization characterization: `γ ∈ \overline{\mathcal{M}}` iff either `γ = 0` or `γ` is a
nonzero finite measure whose normalization `(γ Set.univ)⁻¹ • γ` is a probability martingale
coupling between its normalized marginals in `ConvexOrder`. -/
theorem isFiniteMartingaleTransport_iff_zero_or_smul {γ : Measure (ℝ × ℝ)} :
    IsFiniteMartingaleTransport γ ↔
      γ = 0 ∨ (IsFiniteMeasure γ ∧ γ ≠ 0 ∧
        ConvexOrder ((γ Set.univ)⁻¹ • γ.fst) ((γ Set.univ)⁻¹ • γ.snd) ∧
        IsMartingaleCouplingMeasure ((γ Set.univ)⁻¹ • γ)
          ((γ Set.univ)⁻¹ • γ.fst) ((γ Set.univ)⁻¹ • γ.snd)) := by
  constructor
  · intro hγ
    rcases eq_or_ne γ 0 with rfl | hne
    · exact .inl rfl
    · right
      have hfin : IsFiniteMeasure γ := hγ.isFiniteMeasure
      have hne0 : γ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hne
      have hnet : γ Set.univ ≠ ⊤ := measure_ne_top γ Set.univ
      have hsmul := isMartingaleCouplingMeasure_smul hγ (ENNReal.inv_ne_top.mpr hne0)
      have : IsProbabilityMeasure ((γ Set.univ)⁻¹ • γ) :=
        ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hne0 hnet⟩
      exact ⟨hfin, hne, hsmul.convexOrder_of_isProbabilityMeasure, hsmul⟩
  · rintro (rfl | ⟨hfin, hne, -, hsmul⟩)
    · exact isFiniteMartingaleTransport_zero
    · have hne0 : γ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hne
      have hnet : γ Set.univ ≠ ⊤ := measure_ne_top γ Set.univ
      have hback := isMartingaleCouplingMeasure_smul hsmul hnet
      rw [smul_smul, ENNReal.mul_inv_cancel hne0 hnet, one_smul] at hback
      exact isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure hback

/-- If `π ∈ \mathcal{M}(\mu, \nu)` and `μ₁ ≤ μ`, then `μ₁ ⊗ₘ π.condKernel` is a finite-mass
martingale transport. -/
theorem isFiniteMartingaleTransport_compProd_condKernel {π : Measure (ℝ × ℝ)}
    {μ ν μ₁ : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) (hμ₁ : μ₁ ≤ μ) :
    IsFiniteMartingaleTransport (μ₁ ⊗ₘ (@Measure.condKernel _ _ _ _ _ _ π hπ.isFiniteMeasure)) := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  have hcomp_le : π.condKernel ∘ₘ μ₁ ≤ ν := by
    rw [← hπ.isCoupling.condKernel_comp]; refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    exact lintegral_mono' hμ₁ le_rfl
  exact isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure
    (isMartingaleCouplingMeasure_compProd_of_ae (hπ.integrable_id_left.mono_measure hμ₁)
      π.condKernel (ae_mono hμ₁ hπ.ae_integral_condKernel_eq)
      (hπ.integrable_id_right.mono_measure hcomp_le))

/-- Integrability of `(x, y) ↦ h x * (y - x)` under `IsFiniteMartingaleTransport γ` for bounded
Borel `h : ℝ → ℝ`. -/
theorem IsFiniteMartingaleTransport.integrable_mul_sub {γ : Measure (ℝ × ℝ)}
    (hγ : IsFiniteMartingaleTransport γ) {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_bdd : Bornology.IsBounded (Set.range h)) :
    Integrable (fun p : ℝ × ℝ ↦ h p.1 * (p.2 - p.1)) γ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hh_bdd
  exact (((IsMartingaleCouplingMeasure.integrable_snd hγ).sub
    (IsMartingaleCouplingMeasure.integrable_fst hγ)).bdd_mul
    (hh_meas.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p ↦ hC (h p.1) (Set.mem_range_self p.1))).congr (ae_of_all _ fun _ ↦ rfl)

/-- **Martingale annihilation identity**: `∫ p, h p.1 * (p.2 - p.1) ∂γ = 0` for any
`IsFiniteMartingaleTransport γ` and bounded Borel `h : ℝ → ℝ`. -/
theorem IsFiniteMartingaleTransport.integral_mul_sub_eq_zero {γ : Measure (ℝ × ℝ)}
    (hγ : IsFiniteMartingaleTransport γ) {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_bdd : Bornology.IsBounded (Set.range h)) :
    ∫ p, h p.1 * (p.2 - p.1) ∂γ = 0 := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hh_bdd
  let m_fst := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) Real.measurableSpace
  have hh_sm : StronglyMeasurable[m_fst] (fun p : ℝ × ℝ ↦ h p.1) :=
    hh_meas.stronglyMeasurable.comp_measurable
      (@comap_measurable (ℝ × ℝ) ℝ Real.measurableSpace Prod.fst)
  have hprod_snd : Integrable (fun p : ℝ × ℝ ↦ h p.1 * p.2) γ :=
    ((IsMartingaleCouplingMeasure.integrable_snd hγ).bdd_mul
      (hh_meas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC (h p.1) (Set.mem_range_self p.1))).congr (ae_of_all _ fun _ ↦ rfl)
  have hprod_fst : Integrable (fun p : ℝ × ℝ ↦ h p.1 * p.1) γ :=
    ((IsMartingaleCouplingMeasure.integrable_fst hγ).bdd_mul
      (hh_meas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC (h p.1) (Set.mem_range_self p.1))).congr (ae_of_all _ fun _ ↦ rfl)
  have hint_eq : ∫ p, h p.1 * p.2 ∂γ = ∫ p, h p.1 * p.1 ∂γ :=
    (integral_condExp (m := m_fst) measurable_fst.comap_le).symm.trans <| integral_congr_ae <|
      (condExp_mul_of_stronglyMeasurable_left hh_sm hprod_snd
        (IsMartingaleCouplingMeasure.integrable_snd hγ)).trans
        ((IsMartingaleCouplingMeasure.condExp_snd_ae_eq hγ).mono fun p hp ↦
          congrArg (h p.1 * ·) hp)
  rw [show (fun p : ℝ × ℝ ↦ h p.1 * (p.2 - p.1)) = fun p ↦ h p.1 * p.2 - h p.1 * p.1 by ext p; ring,
    integral_sub hprod_snd hprod_fst, hint_eq, sub_self]

private lemma fst_finset_sum {ι : Type*} (s : Finset ι) (γ : ι → Measure (ℝ × ℝ)) :
    (∑ i ∈ s, γ i).fst = ∑ i ∈ s, (γ i).fst := by
  classical induction s using Finset.induction_on <;> simp [Finset.sum_insert, Measure.fst_add, *]

private lemma snd_finset_sum {ι : Type*} (s : Finset ι) (γ : ι → Measure (ℝ × ℝ)) :
    (∑ i ∈ s, γ i).snd = ∑ i ∈ s, (γ i).snd := by
  classical induction s using Finset.induction_on <;> simp [Finset.sum_insert, Measure.snd_add, *]

/-- A tuple `γ : Fin L → Measure (ℝ × ℝ)` is a **vectorial relaxed martingale transport plan**
between `μ` and `ν` (`γ ∈ \mathcal{M}_L(\mu, \nu)`) if `∑ l : Fin L, γ l` is a martingale coupling
between `μ` and `ν` and each component `γ l` is a finite-mass martingale transport. -/
def IsRelaxedMartingalePlan {L : ℕ} (μ ν : Measure ℝ) (γ : Fin L → Measure (ℝ × ℝ)) : Prop :=
  IsMartingaleCouplingMeasure (∑ l : Fin L, γ l) μ ν ∧
    ∀ l : Fin L, IsFiniteMartingaleTransport (γ l)
lemma isRelaxedMartingalePlan_def {L : ℕ} (μ ν : Measure ℝ) (γ : Fin L → Measure (ℝ × ℝ)) :
    IsRelaxedMartingalePlan μ ν γ = (IsMartingaleCouplingMeasure (∑ l : Fin L, γ l) μ ν ∧
      ∀ l : Fin L, IsFiniteMartingaleTransport (γ l)) := by rfl
@[simp, grind =]
lemma isRelaxedMartingalePlan_iff {L : ℕ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)} :
    IsRelaxedMartingalePlan μ ν γ ↔ IsMartingaleCouplingMeasure (∑ l : Fin L, γ l) μ ν ∧
      ∀ l : Fin L, IsFiniteMartingaleTransport (γ l) := by rfl
lemma IsRelaxedMartingalePlan.sum_isMartingaleCouplingMeasure {L : ℕ} {μ ν : Measure ℝ}
    {γ : Fin L → Measure (ℝ × ℝ)} (hγ : IsRelaxedMartingalePlan μ ν γ) :
    IsMartingaleCouplingMeasure (∑ l : Fin L, γ l) μ ν := hγ.1
lemma IsRelaxedMartingalePlan.isFiniteMartingaleTransport {L : ℕ} {μ ν : Measure ℝ}
    {γ : Fin L → Measure (ℝ × ℝ)} (hγ : IsRelaxedMartingalePlan μ ν γ) (l : Fin L) :
    IsFiniteMartingaleTransport (γ l) := hγ.2 l

/-- Each component `γ l` of a transport tuple is dominated by `∑ k : Fin L, γ k`. -/
lemma IsRelaxedMartingalePlan.le_sum {L : ℕ} (γ : Fin L → Measure (ℝ × ℝ)) (l : Fin L) :
    γ l ≤ ∑ k : Fin L, γ k :=
  Finset.single_le_sum (fun i _ ↦ measure_zero_le (γ i)) (Finset.mem_univ l)

/-- The first marginals `(γ l).fst` of a relaxed martingale plan sum to `μ`. -/
theorem IsRelaxedMartingalePlan.fst_sum_eq {L : ℕ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) : ∑ l : Fin L, (γ l).fst = μ := by
  rw [← fst_finset_sum, hγ.sum_isMartingaleCouplingMeasure.fst_eq]

/-- The second marginals `(γ l).snd` of a relaxed martingale plan sum to `ν`. -/
theorem IsRelaxedMartingalePlan.snd_sum_eq {L : ℕ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) : ∑ l : Fin L, (γ l).snd = ν := by
  rw [← snd_finset_sum, hγ.sum_isMartingaleCouplingMeasure.snd_eq]

/-- Each first marginal `(γ l).fst` of a relaxed martingale plan is dominated by `μ`. -/
theorem IsRelaxedMartingalePlan.fst_le {L : ℕ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) (l : Fin L) : (γ l).fst ≤ μ := by
  rw [← hγ.fst_sum_eq]
  exact Finset.single_le_sum (fun i _ ↦ measure_zero_le (γ i).fst) (Finset.mem_univ l)

/-- Each second marginal `(γ l).snd` of a relaxed martingale plan is dominated by `ν`. -/
theorem IsRelaxedMartingalePlan.snd_le {L : ℕ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) (l : Fin L) : (γ l).snd ≤ ν := by
  rw [← hγ.snd_sum_eq]
  exact Finset.single_le_sum (fun i _ ↦ measure_zero_le (γ i).snd) (Finset.mem_univ l)

/-- Convexity of `IsRelaxedMartingalePlan μ ν` under real weights `a, b ≥ 0` with `a + b = 1`. -/
theorem IsRelaxedMartingalePlan.convex_comb {L : ℕ} {μ ν : Measure ℝ}
    {γ₁ γ₂ : Fin L → Measure (ℝ × ℝ)} (h₁ : IsRelaxedMartingalePlan μ ν γ₁)
    (h₂ : IsRelaxedMartingalePlan μ ν γ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsRelaxedMartingalePlan μ ν
      (fun l ↦ ENNReal.ofReal a • γ₁ l + ENNReal.ofReal b • γ₂ l) := by
  have hab_enn : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨?_, fun l ↦ ((h₁.isFiniteMartingaleTransport l).smul ENNReal.ofReal_ne_top).add
    ((h₂.isFiniteMartingaleTransport l).smul ENNReal.ofReal_ne_top)⟩
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have hsum := isMartingaleCouplingMeasure_add
    (isMartingaleCouplingMeasure_smul h₁.sum_isMartingaleCouplingMeasure
      (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top)
    (isMartingaleCouplingMeasure_smul h₂.sum_isMartingaleCouplingMeasure
      (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top)
  rwa [← add_smul, ← add_smul, hab_enn, one_smul, one_smul] at hsum

/-- For `L ≠ 0` and `ConvexOrder μ ν` on `ℝ`, `\mathcal{M}_L(\mu, \nu)` is nonempty. -/
theorem exists_isRelaxedMartingalePlan_of_convexOrder {L : ℕ} [NeZero L] {μ ν : Measure ℝ}
    (hμν : ConvexOrder μ ν) : ∃ γ : Fin L → Measure (ℝ × ℝ), IsRelaxedMartingalePlan μ ν γ := by
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real hμν
  let l₀ : Fin L := ⟨0, NeZero.pos L⟩
  refine ⟨fun l ↦ if l = l₀ then π else 0, by simpa using hπ, fun l ↦ ?_⟩
  dsimp only; split_ifs
  · exact isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure hπ
  · exact isFiniteMartingaleTransport_zero

/-! ### Shared-kernel exercise plans, Radon–Nikodym densities, and mutual singularity -/

/-- Two-component shared-kernel exercise transport plan
`![μ₁ ⊗ₘ π.condKernel, (μ - μ₁) ⊗ₘ π.condKernel]` associated to `(π, μ, μ₁)` (defaulting to `0` if
`π` is not finite, matching Mathlib's `Measure.compProd` convention). -/
noncomputable def sharedKernelPair (π : Measure (ℝ × ℝ)) (μ μ₁ : Measure ℝ) :
    Fin 2 → Measure (ℝ × ℝ) := by
  classical
  exact if h : IsFiniteMeasure π then
    ![μ₁ ⊗ₘ @Measure.condKernel _ _ _ _ _ _ π h, (μ - μ₁) ⊗ₘ @Measure.condKernel _ _ _ _ _ _ π h]
  else 0
lemma sharedKernelPair_def (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] (μ μ₁ : Measure ℝ) :
    sharedKernelPair π μ μ₁ = ![μ₁ ⊗ₘ π.condKernel, (μ - μ₁) ⊗ₘ π.condKernel] := by
  classical simp [sharedKernelPair, ‹IsFiniteMeasure π›]
@[simp, grind =]
lemma sharedKernelPair_zero (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] (μ μ₁ : Measure ℝ) :
    sharedKernelPair π μ μ₁ 0 = μ₁ ⊗ₘ π.condKernel := by rw [sharedKernelPair_def]; rfl
@[simp, grind =]
lemma sharedKernelPair_one (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] (μ μ₁ : Measure ℝ) :
    sharedKernelPair π μ μ₁ 1 = (μ - μ₁) ⊗ₘ π.condKernel := by rw [sharedKernelPair_def]; rfl

/-- Two-component American option payoff vector `![fun p ↦ c₁ p.1, c₂]`. -/
def americanCostVec (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) : Fin 2 → ℝ × ℝ → ℝ := ![fun p ↦ c₁ p.1, c₂]
lemma americanCostVec_def (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) :
    americanCostVec c₁ c₂ = ![fun p ↦ c₁ p.1, c₂] := by rfl
@[simp, grind =]
lemma americanCostVec_zero (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) :
    americanCostVec c₁ c₂ 0 = fun p ↦ c₁ p.1 := by rfl
@[simp, grind =]
lemma americanCostVec_one (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) : americanCostVec c₁ c₂ 1 = c₂ := by rfl
lemma forall_continuous_americanCostVec_iff {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} :
    (∀ l : Fin 2, Continuous (americanCostVec c₁ c₂ l)) ↔ Continuous c₁ ∧ Continuous c₂ := by
  rw [Fin.forall_fin_two, americanCostVec_zero, americanCostVec_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.comp (continuous_id.prodMk continuous_const :
    Continuous fun x : ℝ ↦ (x, (0 : ℝ))), h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.comp continuous_fst, h1⟩⟩
lemma sum_abs_americanCostVec (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (x y : ℝ) :
    ∑ l : Fin 2, |americanCostVec c₁ c₂ l (x, y)| = |c₁ x| + |c₂ (x, y)| := by
  rw [Fin.sum_univ_two, americanCostVec_zero, americanCostVec_one]

/-- For `π ∈ \mathcal{M}(\mu, \nu)` and `μ₁ ≤ μ`, `sharedKernelPair π μ μ₁` sums to `π`. -/
theorem sharedKernelPair_zero_add_one_eq {π : Measure (ℝ × ℝ)} {μ ν μ₁ : Measure ℝ}
    (hπ : IsMartingaleCouplingMeasure π μ ν) (hμ₁ : μ₁ ≤ μ) :
    sharedKernelPair π μ μ₁ 0 + sharedKernelPair π μ μ₁ 1 = π := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  have : IsFiniteMeasure (μ - μ₁) := isFiniteMeasure_of_le μ Measure.sub_le
  rw [sharedKernelPair_zero, sharedKernelPair_one, ← Measure.compProd_add_left,
    add_comm μ₁, Measure.sub_add_cancel_of_le hμ₁, hπ.isCoupling.compProd_condKernel]

/-- For `π ∈ \mathcal{M}(\mu, \nu)` and `μ₁ ≤ μ`, `sharedKernelPair π μ μ₁` lies in
`\mathcal{M}_2(\mu, \nu)`. -/
theorem isRelaxedMartingalePlan_sharedKernelPair {π : Measure (ℝ × ℝ)} {μ ν μ₁ : Measure ℝ}
    (hπ : IsMartingaleCouplingMeasure π μ ν) (hμ₁ : μ₁ ≤ μ) :
    IsRelaxedMartingalePlan μ ν (sharedKernelPair π μ μ₁) := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  refine ⟨by rw [Fin.sum_univ_two, sharedKernelPair_zero_add_one_eq hπ hμ₁]; exact hπ,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [sharedKernelPair_zero]; exact isFiniteMartingaleTransport_compProd_condKernel hπ hμ₁
  · rw [sharedKernelPair_one]
    exact isFiniteMartingaleTransport_compProd_condKernel hπ Measure.sub_le

/-- **Radon–Nikodym randomization equivalence**: for finite `μ`, `μ₁ ≤ μ` iff there exists a Borel
`s : ℝ → [0, 1]` such that `μ₁ = s μ` and `μ - μ₁ = (1 - s) μ`. -/
theorem le_iff_exists_measurable_Icc_withDensity {μ μ₁ : Measure ℝ} [IsFiniteMeasure μ] :
    μ₁ ≤ μ ↔ ∃ s : ℝ → ℝ, Measurable s ∧ (∀ x, s x ∈ Set.Icc 0 1) ∧
      μ₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (s x)) ∧
      μ - μ₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (1 - s x)) := by
  constructor
  · intro hμ₁
    have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
    let s : ℝ → ℝ := fun x ↦ min (μ₁.rnDeriv μ x).toReal 1
    have hs_meas : Measurable s :=
      (Measure.measurable_rnDeriv μ₁ μ).ennreal_toReal.min measurable_const
    have hs_mem : ∀ x, s x ∈ Set.Icc 0 1 := fun x ↦
      ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
    have hae_eq : (fun x ↦ ENNReal.ofReal (s x)) =ᵐ[μ] μ₁.rnDeriv μ := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hμ₁] with x hx
      have hne_top : μ₁.rnDeriv μ x ≠ ⊤ := (hx.trans_lt ENNReal.one_lt_top).ne
      have hto_le : (μ₁.rnDeriv μ x).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx
      dsimp only [s]; rw [min_eq_left hto_le, ENNReal.ofReal_toReal hne_top]
    have hμ₁_eq : μ₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (s x)) :=
      (Measure.withDensity_rnDeriv_eq μ₁ μ (Measure.absolutelyContinuous_of_le hμ₁)).symm.trans
        (withDensity_congr_ae hae_eq.symm)
    have hsum_eq : μ.withDensity (fun x ↦ ENNReal.ofReal (1 - s x)) + μ₁ = μ := by
      calc μ.withDensity (fun x ↦ ENNReal.ofReal (1 - s x)) + μ₁
          = μ.withDensity (fun x ↦ ENNReal.ofReal (1 - s x)) +
              μ.withDensity (fun x ↦ ENNReal.ofReal (s x)) := by rw [← hμ₁_eq]
        _ = μ.withDensity ((fun x ↦ ENNReal.ofReal (1 - s x)) + fun x ↦ ENNReal.ofReal (s x)) :=
            (withDensity_add_left (measurable_const.sub hs_meas).ennreal_ofReal _).symm
        _ = μ.withDensity 1 := withDensity_congr_ae (ae_of_all _ fun x ↦ by
            simp only [Pi.add_apply, Pi.one_apply,
              ← ENNReal.ofReal_add (sub_nonneg.mpr (hs_mem x).2) (hs_mem x).1,
              sub_add_cancel, ENNReal.ofReal_one])
        _ = μ := withDensity_one
    refine ⟨s, hs_meas, hs_mem, hμ₁_eq, ?_⟩
    calc μ - μ₁ = (μ.withDensity (fun x ↦ ENNReal.ofReal (1 - s x)) + μ₁) - μ₁ := by rw [hsum_eq]
      _ = μ.withDensity (fun x ↦ ENNReal.ofReal (1 - s x)) := Measure.add_sub_cancel
  · rintro ⟨s, -, hs_mem, rfl, -⟩
    refine (withDensity_mono (ae_of_all _ fun x ↦ ?_)).trans_eq withDensity_one
    rw [Pi.one_apply, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hs_mem x).2

/-- **Pure / non-randomized exercise equivalence**: for finite `μ` and `μ₁ ≤ μ`, `μ₁` and
`μ - μ₁` are mutually singular iff `μ₁ = μ.restrict B` and `μ - μ₁ = μ.restrict Bᶜ` for some Borel
set `B ⊆ ℝ`. -/
theorem mutuallySingular_sub_iff_exists_restrict {μ μ₁ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ₁ : μ₁ ≤ μ) : μ₁.MutuallySingular (μ - μ₁) ↔
      ∃ B : Set ℝ, MeasurableSet B ∧ μ₁ = μ.restrict B ∧ μ - μ₁ = μ.restrict Bᶜ := by
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  have hpart : ∀ {m₁ m₂ : Measure ℝ} {A : Set ℝ}, m₁ + m₂ = μ → MeasurableSet A →
      m₁ Aᶜ = 0 → m₂ A = 0 → m₁ = μ.restrict A := fun {m₁ m₂ A} hsum hA hm₁ hm₂ ↦ by
    ext E hE; conv_rhs => rw [Measure.restrict_apply hE, ← hsum, add_apply]
    have hsplit : m₁ E = m₁ (E ∩ A) + m₁ (E ∩ Aᶜ) := by
      rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        disjoint_compl_right) (hE.inter hA.compl), ← Set.inter_union_distrib_left,
        Set.union_compl_self, Set.inter_univ]
    rw [measure_mono_null Set.inter_subset_right hm₂, add_zero, hsplit,
      measure_mono_null Set.inter_subset_right hm₁, add_zero]
  have hadd : μ₁ + (μ - μ₁) = μ := by rw [add_comm, Measure.sub_add_cancel_of_le hμ₁]
  refine ⟨fun ⟨S, hS, hS₁, hS₂⟩ ↦ ⟨Sᶜ, hS.compl,
    hpart hadd hS.compl (by rwa [compl_compl]) hS₂,
    by rw [compl_compl]; exact hpart (add_comm μ₁ _ ▸ hadd) hS hS₂ hS₁⟩, ?_⟩
  rintro ⟨B, hB, hB₁, hB₂⟩
  exact ⟨Bᶜ, hB.compl, by rw [hB₁, Measure.restrict_apply hB.compl, Set.compl_inter_self]; simp,
    by rw [compl_compl, hB₂, Measure.restrict_apply hB, Set.inter_compl_self]; simp⟩

/-- Mutual singularity of `μ₁` and `μ - μ₁` is equivalent to `μ₁ ⊓ (μ - μ₁) = 0`. -/
theorem mutuallySingular_sub_iff_inf_eq_zero {μ μ₁ : Measure ℝ} :
    μ₁.MutuallySingular (μ - μ₁) ↔ μ₁ ⊓ (μ - μ₁) = 0 :=
  Measure.mutuallySingular_iff_disjoint.trans disjoint_iff

/-- **Non-convexity of the shared-kernel exercise domain**: there exist Borel probability measures
`μ, ν` in `ConvexOrder`, couplings `π, π' ∈ \mathcal{M}(\mu, \nu)`, and `μ₁, μ₁' ≤ μ` whose
shared-kernel pairs have a midpoint in `\mathcal{M}_2(\mu, \nu)` outside `sharedKernelPair`. -/
theorem exists_sharedKernelPair_midpoint_not_sharedKernelPair :
    ∃ (μ ν : Measure ℝ) (π π' : Measure (ℝ × ℝ)) (μ₁ μ₁' : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ConvexOrder μ ν ∧
      IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧ IsMartingaleCouplingMeasure π' μ ν ∧ μ₁' ≤ μ ∧
      IsRelaxedMartingalePlan μ ν
        (fun l ↦ (2 : ℝ≥0∞)⁻¹ • (sharedKernelPair π μ μ₁ l + sharedKernelPair π' μ μ₁' l)) ∧
      ¬ ∃ (π'' : Measure (ℝ × ℝ)) (μ₁'' : Measure ℝ),
          IsMartingaleCouplingMeasure π'' μ ν ∧ μ₁'' ≤ μ ∧
          (fun l ↦ (2 : ℝ≥0∞)⁻¹ • (sharedKernelPair π μ μ₁ l + sharedKernelPair π' μ μ₁' l)) =
            sharedKernelPair π'' μ μ₁'' := by
  let κ₁ := barycentricBalayageMeasure (-2) (-1) 0
  let κ₂ := barycentricBalayageMeasure (-2) 1 2
  let κ₁' := barycentricBalayageMeasure (-2) (-1) 2
  let κ₂' := barycentricBalayageMeasure 0 1 2
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (κ₁ + κ₂)
  let π : Measure (ℝ × ℝ) :=
    (2 : ℝ≥0∞)⁻¹ • ((Measure.dirac (-1)).prod κ₁ + (Measure.dirac 1).prod κ₂)
  let π' : Measure (ℝ × ℝ) :=
    (2 : ℝ≥0∞)⁻¹ • ((Measure.dirac (-1)).prod κ₁' + (Measure.dirac 1).prod κ₂')
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h2inv_ne_top : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h2_ne_zero
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [(by norm_num : (1 : ℝ≥0∞) + 1 = 2), ENNReal.inv_mul_cancel h2_ne_zero h2_ne_top]⟩
  have hm₁ := isMartingaleCouplingMeasure_dirac_prod_barycentricBalayageMeasure
    (a := -2) (x := -1) (b := 0) (by norm_num) (by norm_num) (by norm_num)
  have hm₂ := isMartingaleCouplingMeasure_dirac_prod_barycentricBalayageMeasure
    (a := -2) (x := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have hm₁' := isMartingaleCouplingMeasure_dirac_prod_barycentricBalayageMeasure
    (a := -2) (x := -1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have hm₂' := isMartingaleCouplingMeasure_dirac_prod_barycentricBalayageMeasure
    (a := 0) (x := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have hπ_mart : IsMartingaleCouplingMeasure π μ ν :=
    isMartingaleCouplingMeasure_smul (isMartingaleCouplingMeasure_add hm₁ hm₂) h2inv_ne_top
  have hκ_sum : κ₁ + κ₂ = κ₁' + κ₂' := by
    ext s hs
    simp only [add_apply, κ₁, κ₂, κ₁', κ₂', barycentricBalayageMeasure_apply _ _ _ hs,
      baryWeightLeft_apply, baryWeightRight_apply]; norm_num
    have h34 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
    have h34' : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
    calc (ENNReal.ofReal (1 / 2) * s.indicator 1 (-2) + ENNReal.ofReal (1 / 2) * s.indicator 1 0) +
          (ENNReal.ofReal (1 / 4) * s.indicator 1 (-2) + ENNReal.ofReal (3 / 4) * s.indicator 1 2)
        = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4)) * s.indicator 1 (-2) +
            ENNReal.ofReal (1 / 2) * s.indicator 1 0 +
            ENNReal.ofReal (3 / 4) * s.indicator 1 2 := by ring
      _ = ENNReal.ofReal (3 / 4) * s.indicator 1 (-2) + ENNReal.ofReal (1 / 2) * s.indicator 1 0 +
            (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2)) * s.indicator 1 2 := by rw [h34, h34']
      _ = (ENNReal.ofReal (3 / 4) * s.indicator 1 (-2) + ENNReal.ofReal (1 / 4) * s.indicator 1 2) +
          (ENNReal.ofReal (1 / 2) * s.indicator 1 0 +
            ENNReal.ofReal (1 / 2) * s.indicator 1 2) := by ring
  have hπ'_mart : IsMartingaleCouplingMeasure π' μ ν := by
    have h :=
      isMartingaleCouplingMeasure_smul (isMartingaleCouplingMeasure_add hm₁' hm₂') h2inv_ne_top
    rwa [← hκ_sum] at h
  have hπ_ne : π ≠ π' := by
    intro heq
    have : IsProbabilityMeasure κ₁ := hm₁.isCoupling.isProbabilityMeasure_right
    have : IsProbabilityMeasure κ₂ := hm₂.isCoupling.isProbabilityMeasure_right
    have : IsProbabilityMeasure κ₁' := hm₁'.isCoupling.isProbabilityMeasure_right
    have : IsProbabilityMeasure κ₂' := hm₂'.isCoupling.isProbabilityMeasure_right
    let E : Set (ℝ × ℝ) := {(-1 : ℝ)} ×ˢ {(0 : ℝ)}
    have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m E) heq
    have hnot : (-1 : ℝ) ≠ 1 := by norm_num
    have hπE : π E ≠ 0 := by
      simp only [π, E, smul_apply, add_apply, Measure.prod_prod, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      have hκ₁0 : κ₁ {(0 : ℝ)} ≠ 0 := by
        rw [barycentricBalayageMeasure_apply _ _ _ (measurableSet_singleton 0),
          baryWeightRight_apply]; norm_num
      simp [Set.indicator_of_mem, hnot, hκ₁0]
    have hπ'E : π' E = 0 := by
      simp only [π', E, smul_apply, add_apply, Measure.prod_prod, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      have hκ₁'0 : κ₁' {(0 : ℝ)} = 0 := by
        rw [barycentricBalayageMeasure_apply _ _ _ (measurableSet_singleton 0)]; simp
      simp [Set.indicator_of_mem, hnot, hκ₁'0]
    exact hπE (hval.trans hπ'E)
  have hmid_rel : IsRelaxedMartingalePlan μ ν
      (fun l ↦ (2 : ℝ≥0∞)⁻¹ • (sharedKernelPair π μ μ l + sharedKernelPair π' μ 0 l)) := by
    have hcc := (isRelaxedMartingalePlan_sharedKernelPair hπ_mart le_rfl).convex_comb
      (isRelaxedMartingalePlan_sharedKernelPair hπ'_mart (measure_zero_le μ))
      (a := 1 / 2) (b := 1 / 2) (by positivity) (by positivity) (by ring)
    have h2inv : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
    refine Eq.mp (congrArg (IsRelaxedMartingalePlan μ ν) (funext fun l ↦ ?_)) hcc
    rw [h2inv, smul_add]
  refine ⟨μ, ν, π, π', μ, 0, hμ_prob, hπ_mart.isCoupling.isProbabilityMeasure_right,
    hπ_mart.convexOrder, hπ_mart, le_rfl, hπ'_mart, measure_zero_le μ, hmid_rel, ?_⟩
  rintro ⟨π'', μ₁'', hπ'', hμ₁'', hEq⟩
  have : IsFiniteMeasure π := hπ_mart.isFiniteMeasure
  have : IsFiniteMeasure π' := hπ'_mart.isFiniteMeasure
  have : IsFiniteMeasure π'' := hπ''.isFiniteMeasure
  have : IsFiniteMeasure μ₁'' := isFiniteMeasure_of_le μ hμ₁''
  have : IsFiniteMeasure (μ - μ₁'') := isFiniteMeasure_of_le μ Measure.sub_le
  have h0 := congrFun hEq 0; have h1 := congrFun hEq 1
  simp only [sharedKernelPair_zero, sharedKernelPair_one, Measure.compProd_zero_left,
    Measure.sub_self, Measure.sub_zero, hπ_mart.isCoupling.compProd_condKernel,
    hπ'_mart.isCoupling.compProd_condKernel, add_zero, zero_add] at h0 h1
  have hfst0 := congrArg Measure.fst h0; have hfst1 := congrArg Measure.fst h1
  rw [Measure.fst_compProd, (hπ_mart.isCoupling.smul (2 : ℝ≥0∞)⁻¹).fst_eq] at hfst0
  rw [Measure.fst_compProd, (hπ'_mart.isCoupling.smul (2 : ℝ≥0∞)⁻¹).fst_eq] at hfst1
  have hsmul_eq : (2 : ℝ≥0∞)⁻¹ • π = (2 : ℝ≥0∞)⁻¹ • π' :=
    h0.trans ((congrArg (· ⊗ₘ π''.condKernel) (hfst0.symm.trans hfst1)).trans h1.symm)
  exact hπ_ne <| by
    simpa only [smul_smul, ENNReal.mul_inv_cancel h2_ne_zero h2_ne_top, one_smul] using
      congrArg ((2 : ℝ≥0∞) • ·) hsmul_eq

/-! ### Integrability bounds and Hobson–Norgilas American put benchmark -/

/-- Under continuous costs `c` dominated by `∑ l, |c l (x, y)| ≤ v x + w y` with `v ∈ L¹(μ)` and
`w ∈ L¹(ν)`, each `c l` is integrable under `γ l` and `∑ k, γ k` for `γ ∈ \mathcal{M}_L(\mu, \nu)`.
-/
theorem IsRelaxedMartingalePlan.integrable_of_dom {L : ℕ} {μ ν : Measure ℝ}
    {c : Fin L → ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) (hc : ∀ l : Fin L, Continuous (c l))
    (hv : Integrable v μ) (hw : Integrable w ν)
    (hdom : ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) (l : Fin L) :
    Integrable (c l) (γ l) ∧ Integrable (c l) (∑ k : Fin L, γ k) := by
  have hint_π : Integrable (c l) (∑ k : Fin L, γ k) :=
    (hγ.sum_isMartingaleCouplingMeasure.isCoupling.integrable_add_split hv hw).mono'
      (hc l).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.single_le_sum (f := fun j : Fin L ↦ |c j (p.1, p.2)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans (hdom p.1 p.2))
  exact ⟨hint_π.mono_measure (IsRelaxedMartingalePlan.le_sum γ l), hint_π⟩

/-- Existential domination form of `IsRelaxedMartingalePlan.integrable_of_dom`. -/
theorem IsRelaxedMartingalePlan.integrable_of_exists_dom {L : ℕ} {μ ν : Measure ℝ}
    {c : Fin L → ℝ × ℝ → ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) (hc : ∀ l : Fin L, Continuous (c l))
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) (l : Fin L) :
    Integrable (c l) (γ l) := by
  obtain ⟨v, w, -, -, hv, hw, hle⟩ := hdom; exact (hγ.integrable_of_dom hc hv hw hle l).1

/-- Triangle inequality `|∑ l, ∫ c l ∂(γ l)| ≤ ∑ l, ∫ |c l| ∂(γ l)`. -/
theorem abs_sum_integral_le_sum_integral_abs {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ)
    (γ : Fin L → Measure (ℝ × ℝ)) :
    |∑ l : Fin L, ∫ p, c l p ∂(γ l)| ≤ ∑ l : Fin L, ∫ p, |c l p| ∂(γ l) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs)

/-- Monotonicity of absolute expectations from `γ l` to `∑ k, γ k` and bound `≤ ∫ v ∂μ + ∫ w ∂ν`. -/
theorem IsRelaxedMartingalePlan.sum_integral_abs_le_integral_add {L : ℕ} {μ ν : Measure ℝ}
    {c : Fin L → ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hγ : IsRelaxedMartingalePlan μ ν γ) (hc : ∀ l : Fin L, Continuous (c l))
    (hv : Integrable v μ) (hw : Integrable w ν)
    (hdom : ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    (∑ l : Fin L, ∫ p, |c l p| ∂(γ l) ≤ ∑ l : Fin L, ∫ p, |c l p| ∂(∑ k : Fin L, γ k)) ∧
    (∑ l : Fin L, ∫ p, |c l p| ∂(∑ k : Fin L, γ k) ≤ (∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
  let π := ∑ k : Fin L, γ k
  have hπ := hγ.sum_isMartingaleCouplingMeasure
  have hc_π : ∀ l : Fin L, Integrable (fun p : ℝ × ℝ ↦ |c l p|) π :=
    fun l ↦ (hγ.integrable_of_dom hc hv hw hdom l).2.abs
  refine ⟨Finset.sum_le_sum fun l _ ↦ integral_mono_measure (IsRelaxedMartingalePlan.le_sum γ l)
    (ae_of_all _ fun p ↦ abs_nonneg _) (hc_π l), ?_⟩
  rw [← integral_finsetSum Finset.univ (fun l _ ↦ hc_π l)]
  calc ∫ p, (∑ l : Fin L, |c l p|) ∂π
      ≤ ∫ p, (v p.1 + w p.2) ∂π := integral_mono (integrable_finsetSum Finset.univ fun l _ ↦ hc_π l)
          (hπ.isCoupling.integrable_add_split hv hw) (fun p ↦ hdom p.1 p.2)
    _ = (∫ p, v p.1 ∂π) + (∫ p, w p.2 ∂π) :=
        integral_add (hπ.isCoupling.integrable_comp_fst hv) (hπ.isCoupling.integrable_comp_snd hw)
    _ = (∫ x, v x ∂μ) + (∫ y, w y ∂ν) := by
        rw [hπ.isCoupling.integral_comp_fst hv.aestronglyMeasurable,
          hπ.isCoupling.integral_comp_snd hw.aestronglyMeasurable]

/-- Hobson–Norgilas American put payoff `(K - x)⁺ = max (K - x) 0`. -/
def americanPutPayoff (K x : ℝ) : ℝ := max (K - x) 0
lemma americanPutPayoff_def (K : ℝ) : americanPutPayoff K = fun x ↦ max (K - x) 0 := by rfl
@[simp, grind =]
lemma americanPutPayoff_apply (K x : ℝ) : americanPutPayoff K x = max (K - x) 0 := by rfl
lemma americanPutPayoff_nonneg (K x : ℝ) : 0 ≤ americanPutPayoff K x := le_max_right (K - x) 0

/-- Continuity of `americanPutPayoff K` on `ℝ`. -/
theorem continuous_americanPutPayoff (K : ℝ) : Continuous (americanPutPayoff K) :=
  (continuous_const.sub continuous_id).max continuous_const

/-- Convexity of `americanPutPayoff K` on `Set.univ`. -/
theorem convexOn_americanPutPayoff (K : ℝ) : ConvexOn ℝ Set.univ (americanPutPayoff K) :=
  ((convexOn_const K convex_univ).sub (concaveOn_id convex_univ)).sup (convexOn_const 0 convex_univ)

/-- Linear growth bound `|americanPutPayoff K x| ≤ |K| + |x|`. -/
lemma abs_americanPutPayoff_le (K x : ℝ) : |americanPutPayoff K x| ≤ |K| + |x| := by
  rw [abs_of_nonneg (americanPutPayoff_nonneg K x), americanPutPayoff_apply]
  exact max_le ((le_abs_self (K - x)).trans (abs_sub K x))
    (add_nonneg (abs_nonneg K) (abs_nonneg x))

/-- Under `ConvexOrder μ ν`, the Hobson–Norgilas American put payoffs satisfy continuous `L¹`
domination with `v x = |K₁| + |x|` and `w y = |K₂| + |y|`. -/
theorem exists_domination_americanPutPayoff {μ ν : Measure ℝ} (hμν : ConvexOrder μ ν) (K₁ K₂ : ℝ) :
    Continuous (fun x : ℝ ↦ |K₁| + |x|) ∧ Continuous (fun y : ℝ ↦ |K₂| + |y|) ∧
      Integrable (fun x : ℝ ↦ |K₁| + |x|) μ ∧ Integrable (fun y : ℝ ↦ |K₂| + |y|) ν ∧
      ∀ x y : ℝ, |americanPutPayoff K₁ x| + |americanPutPayoff K₂ y| ≤
        (|K₁| + |x|) + (|K₂| + |y|) := by
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  exact ⟨continuous_const.add continuous_abs, continuous_const.add continuous_abs,
    (integrable_const |K₁|).add hμν.hasFiniteFirstMoment_left.integrable_id.abs,
    (integrable_const |K₂|).add hμν.hasFiniteFirstMoment_right.integrable_id.abs,
    fun x y ↦ add_le_add (abs_americanPutPayoff_le K₁ x) (abs_americanPutPayoff_le K₂ y)⟩

/-! ### Primal, subproblem, relaxed primal, and relaxed dual optimization problems -/

private lemma integral_compProd_fst_real {μ₁ : Measure ℝ} [IsFiniteMeasure μ₁]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (c₁ : ℝ → ℝ) :
    ∫ p, c₁ p.1 ∂(μ₁ ⊗ₘ κ) = ∫ x, c₁ x ∂μ₁ := by
  by_cases hc₁ : AEStronglyMeasurable c₁ μ₁
  · exact (TauCeti.isCoupling_compProd μ₁ κ).integral_comp_fst hc₁
  · rw [integral_undef (mt Integrable.aestronglyMeasurable hc₁)]
    by_cases hcomp : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ c₁ p.1) (μ₁ ⊗ₘ κ)
    · refine absurd ?_ hc₁
      let φ : ℝ → ℝ := fun t ↦ t / (1 + |t|)
      let ψ : ℝ → ℝ := fun u ↦ u / (1 - |u|)
      have hφ_cont : Continuous φ :=
        continuous_id.div (continuous_const.add continuous_abs) fun t ↦ by positivity
      have hψ_meas : Measurable ψ :=
        measurable_id.div (measurable_const.sub continuous_abs.measurable)
      have hψφ : ∀ t : ℝ, ψ (φ t) = t := fun t ↦ by
        have hpos : 0 < 1 + |t| := by positivity
        dsimp only [φ, ψ]
        rw [abs_div, abs_of_pos hpos, one_sub_div hpos.ne', add_sub_cancel_right,
          div_div_div_cancel_right₀ hpos.ne', div_one]
      let g : ℝ × ℝ → ℝ := hcomp.mk (fun p ↦ c₁ p.1)
      have hφg_int : Integrable (fun p : ℝ × ℝ ↦ φ (g p)) (μ₁ ⊗ₘ κ) :=
        Integrable.of_bound
          (hφ_cont.measurable.comp hcomp.stronglyMeasurable_mk.measurable).aestronglyMeasurable 1
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs]; dsimp only [φ]
            have hpos : 0 < 1 + |g p| := by positivity
            rw [abs_div, abs_of_pos hpos, div_le_one hpos]; linarith)
      refine ((hψ_meas.comp_aemeasurable
        hφg_int.integral_compProd.aemeasurable).aestronglyMeasurable).congr ?_
      filter_upwards [Measure.ae_ae_of_ae_compProd hcomp.ae_eq_mk] with x hx
      have hint_eq : ∫ y, φ (g (x, y)) ∂(κ x) = φ (c₁ x) :=
        (integral_congr_ae (f := fun y ↦ φ (g (x, y))) (g := fun _ ↦ φ (c₁ x))
          (hx.mono fun y hy ↦ congrArg φ hy.symm)).trans
          (by rw [integral_const, probReal_univ, one_smul])
      dsimp only [Function.comp_apply, Kernel.prodMkLeft_apply]; rw [hint_eq, hψφ]
    · exact integral_undef (mt Integrable.aestronglyMeasurable hcomp)

/-- Expected payoff `∑ l : Fin L, ∫ p, c l p ∂(γ l)` of a vectorial relaxed martingale plan `γ`. -/
noncomputable def relaxedPrimalPayoff {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ)
    (γ : Fin L → Measure (ℝ × ℝ)) : ℝ := ∑ l : Fin L, ∫ p, c l p ∂(γ l)
lemma relaxedPrimalPayoff_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) :
    relaxedPrimalPayoff c = fun γ ↦ ∑ l : Fin L, ∫ p, c l p ∂(γ l) := by rfl
@[simp, grind =]
lemma relaxedPrimalPayoff_apply {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (γ : Fin L → Measure (ℝ × ℝ)) :
    relaxedPrimalPayoff c γ = ∑ l : Fin L, ∫ p, c l p ∂(γ l) := by rfl

/-- Expected two-period American option payoff associated to `(π, μ, μ₁)`. -/
noncomputable def americanPrimalPayoff (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ)
    (π : Measure (ℝ × ℝ)) (μ μ₁ : Measure ℝ) : ℝ :=
  (∫ p, c₁ p.1 ∂(sharedKernelPair π μ μ₁ 0)) + (∫ p, c₂ p ∂(sharedKernelPair π μ μ₁ 1))
lemma americanPrimalPayoff_def (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ)
    (π : Measure (ℝ × ℝ)) (μ : Measure ℝ) : americanPrimalPayoff c₁ c₂ π μ = fun μ₁ ↦
      (∫ p, c₁ p.1 ∂(sharedKernelPair π μ μ₁ 0)) + (∫ p, c₂ p ∂(sharedKernelPair π μ μ₁ 1)) := by
  rfl
@[simp, grind =]
lemma americanPrimalPayoff_apply (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ)
    (π : Measure (ℝ × ℝ)) (μ μ₁ : Measure ℝ) :
    americanPrimalPayoff c₁ c₂ π μ μ₁ = (∫ p, c₁ p.1 ∂(sharedKernelPair π μ μ₁ 0)) +
      (∫ p, c₂ p ∂(sharedKernelPair π μ μ₁ 1)) := by rfl

/-- `americanPrimalPayoff` equals `relaxedPrimalPayoff` on `americanCostVec` and
`sharedKernelPair`. -/
theorem americanPrimalPayoff_eq_relaxedPrimalPayoff (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ)
    (π : Measure (ℝ × ℝ)) (μ μ₁ : Measure ℝ) :
    americanPrimalPayoff c₁ c₂ π μ μ₁ =
      relaxedPrimalPayoff (americanCostVec c₁ c₂) (sharedKernelPair π μ μ₁) := by
  rw [relaxedPrimalPayoff_apply, Fin.sum_univ_two, americanCostVec_zero, americanCostVec_one,
    americanPrimalPayoff_apply]

/-- Under `IsMartingaleCouplingMeasure π μ ν` and `μ₁ ≤ μ`,
`∫ p, c₁ p.1 ∂(sharedKernelPair π μ μ₁ 0) = ∫ x, c₁ x ∂μ₁`. -/
theorem integral_fst_sharedKernelPair_zero {π : Measure (ℝ × ℝ)} {μ ν μ₁ : Measure ℝ}
    (hπ : IsMartingaleCouplingMeasure π μ ν) (hμ₁ : μ₁ ≤ μ) (c₁ : ℝ → ℝ) :
    ∫ p, c₁ p.1 ∂(sharedKernelPair π μ μ₁ 0) = ∫ x, c₁ x ∂μ₁ := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁
  rw [sharedKernelPair_zero]; exact integral_compProd_fst_real π.condKernel c₁

/-- Fixed-exercise American option subproblem value `P_c(μ₁)` over `π ∈ \mathcal{M}(\mu, \nu)`. -/
noncomputable def americanSubproblemValue (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ)
    (μ ν μ₁ : Measure ℝ) : ℝ := sSup {r : ℝ | ∃ π : Measure (ℝ × ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁}
lemma americanSubproblemValue_def (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (μ ν μ₁ : Measure ℝ) :
    americanSubproblemValue c₁ c₂ μ ν μ₁ = sSup {r : ℝ | ∃ π : Measure (ℝ × ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁} := by rfl

/-- Joint worst-case American option primal value `P_c` over `π ∈ \mathcal{M}(\mu, \nu)` and
`μ₁ ≤ μ`. -/
noncomputable def americanPrimalValue (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (μ ν : Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ),
    IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁}
lemma americanPrimalValue_def (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (μ ν : Measure ℝ) :
    americanPrimalValue c₁ c₂ μ ν = sSup {r : ℝ | ∃ (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁} := by rfl

/-- A pair `(π, μ₁)` is an **American primal optimizer** if `π ∈ \mathcal{M}(\mu, \nu)`, `μ₁ ≤ μ`,
and `(π, μ₁)` attains `americanPrimalValue c₁ c₂ μ ν`. -/
def IsAmericanPrimalOptimizer (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ) : Prop :=
  IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧
    americanPrimalPayoff c₁ c₂ π μ μ₁ = americanPrimalValue c₁ c₂ μ ν
lemma isAmericanPrimalOptimizer_def (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ) :
    IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁ = (IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧
      americanPrimalPayoff c₁ c₂ π μ μ₁ = americanPrimalValue c₁ c₂ μ ν) := by rfl
@[simp, grind =]
lemma isAmericanPrimalOptimizer_iff {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    {π : Measure (ℝ × ℝ)} {μ₁ : Measure ℝ} :
    IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁ ↔ IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧
      americanPrimalPayoff c₁ c₂ π μ μ₁ = americanPrimalValue c₁ c₂ μ ν := by rfl

section AmericanPrimalProps
variable {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν μ₁ : Measure ℝ} {π : Measure (ℝ × ℝ)}

/-- Under `ConvexOrder μ ν`, the payoff set defining `americanSubproblemValue` is nonempty. -/
theorem nonempty_americanSubproblemValue_set (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ)
    (hμν : ConvexOrder μ ν) (μ₁ : Measure ℝ) : {r : ℝ | ∃ π : Measure (ℝ × ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁}.Nonempty := by
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real hμν
  exact ⟨americanPrimalPayoff c₁ c₂ π μ μ₁, π, hπ, rfl⟩

/-- Under `ConvexOrder μ ν`, the payoff set defining `americanPrimalValue` is nonempty. -/
theorem nonempty_americanPrimalValue_set (c₁ : ℝ → ℝ) (c₂ : ℝ × ℝ → ℝ) (hμν : ConvexOrder μ ν) :
    {r : ℝ | ∃ (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧
        r = americanPrimalPayoff c₁ c₂ π μ μ₁}.Nonempty := by
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real hμν
  exact ⟨americanPrimalPayoff c₁ c₂ π μ 0, π, 0, hπ, measure_zero_le μ, rfl⟩

/-- Under continuous `L¹`-dominated payoffs, the `americanPrimalValue` set is bounded above. -/
theorem bddAbove_americanPrimalValue_set (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y) :
    BddAbove {r : ℝ | ∃ (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁} := by
  obtain ⟨v, w, -, -, hv, hw, hle⟩ := hdom
  refine ⟨(∫ x, v x ∂μ) + (∫ y, w y ∂ν), ?_⟩
  rintro r ⟨π, μ₁, hπ, hμ₁, rfl⟩
  rw [americanPrimalPayoff_eq_relaxedPrimalPayoff, relaxedPrimalPayoff_apply]
  have hbnd := (isRelaxedMartingalePlan_sharedKernelPair hπ hμ₁).sum_integral_abs_le_integral_add
    (forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩) hv hw
    (fun x y ↦ (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hle x y))
  exact (le_abs_self _).trans ((abs_sum_integral_le_sum_integral_abs _ _).trans
    (hbnd.1.trans hbnd.2))

/-- Under continuous `L¹`-dominated payoffs and `μ₁ ≤ μ`, the `americanSubproblemValue` set is
bounded above. -/
theorem bddAbove_americanSubproblemValue_set (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y) (hμ₁ : μ₁ ≤ μ) :
    BddAbove {r : ℝ | ∃ π : Measure (ℝ × ℝ),
      IsMartingaleCouplingMeasure π μ ν ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁} := by
  refine (bddAbove_americanPrimalValue_set hc₁ hc₂ hdom).mono ?_
  rintro r ⟨π, hπ, hr⟩; exact ⟨π, μ₁, hπ, hμ₁, hr⟩

/-- Any feasible `(π, μ₁)` yields a payoff bounded above by `americanPrimalValue c₁ c₂ μ ν`. -/
theorem le_americanPrimalValue (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y)
    (hπ : IsMartingaleCouplingMeasure π μ ν) (hμ₁ : μ₁ ≤ μ) :
    americanPrimalPayoff c₁ c₂ π μ μ₁ ≤ americanPrimalValue c₁ c₂ μ ν :=
  le_csSup (bddAbove_americanPrimalValue_set hc₁ hc₂ hdom) ⟨π, μ₁, hπ, hμ₁, rfl⟩

/-- **Iterated supremum identity** `P_c = sup_{μ₁ ≤ μ} P_c(μ₁)` under standing regularity. -/
theorem americanPrimalValue_eq_sSup_subproblem (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y) :
    americanPrimalValue c₁ c₂ μ ν =
      sSup {r : ℝ | ∃ μ₁ : Measure ℝ, μ₁ ≤ μ ∧ r = americanSubproblemValue c₁ c₂ μ ν μ₁} := by
  let S := {r : ℝ | ∃ (π : Measure (ℝ × ℝ)) (μ₁ : Measure ℝ),
    IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧ r = americanPrimalPayoff c₁ c₂ π μ μ₁}
  let T := {r : ℝ | ∃ μ₁ : Measure ℝ, μ₁ ≤ μ ∧ r = americanSubproblemValue c₁ c₂ μ ν μ₁}
  have hS_bdd : BddAbove S := bddAbove_americanPrimalValue_set hc₁ hc₂ hdom
  have hsub_le : ∀ {μ₁ : Measure ℝ}, μ₁ ≤ μ →
      americanSubproblemValue c₁ c₂ μ ν μ₁ ≤ sSup S := fun {μ₁} hμ₁ ↦
    csSup_le (nonempty_americanSubproblemValue_set c₁ c₂ hμν μ₁) fun _ ⟨π, hπ, hr⟩ ↦
      le_csSup hS_bdd ⟨π, μ₁, hπ, hμ₁, hr⟩
  have hT_ne : T.Nonempty := ⟨americanSubproblemValue c₁ c₂ μ ν 0, 0, measure_zero_le μ, rfl⟩
  have hT_bdd : BddAbove T := ⟨sSup S, fun _ ⟨_, hμ₁, hr⟩ ↦ hr ▸ hsub_le hμ₁⟩
  refine le_antisymm (csSup_le (nonempty_americanPrimalValue_set c₁ c₂ hμν) ?_)
    (csSup_le hT_ne fun _ ⟨_, hμ₁, hr⟩ ↦ hr ▸ hsub_le hμ₁)
  rintro r ⟨π, μ₁, hπ, hμ₁, rfl⟩
  exact (le_csSup (bddAbove_americanSubproblemValue_set hc₁ hc₂ hdom hμ₁) ⟨π, hπ, rfl⟩).trans
    (le_csSup hT_bdd ⟨μ₁, hμ₁, rfl⟩)

/-- Optimality characterization of `IsAmericanPrimalOptimizer` over all feasible `(π', μ₁')`. -/
theorem isAmericanPrimalOptimizer_iff_forall_le (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y) :
    IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁ ↔ IsMartingaleCouplingMeasure π μ ν ∧ μ₁ ≤ μ ∧
      ∀ (π' : Measure (ℝ × ℝ)) (μ₁' : Measure ℝ), IsMartingaleCouplingMeasure π' μ ν → μ₁' ≤ μ →
        americanPrimalPayoff c₁ c₂ π' μ μ₁' ≤ americanPrimalPayoff c₁ c₂ π μ μ₁ := by
  refine ⟨fun ⟨hπ, hμ₁, heq⟩ ↦ ⟨hπ, hμ₁, fun π' μ₁' hπ' hμ₁' ↦
    (le_americanPrimalValue hc₁ hc₂ hdom hπ' hμ₁').trans_eq heq.symm⟩, fun ⟨hπ, hμ₁, hmax⟩ ↦ ?_⟩
  exact ⟨hπ, hμ₁, le_antisymm (le_americanPrimalValue hc₁ hc₂ hdom hπ hμ₁)
    (csSup_le ⟨_, π, μ₁, hπ, hμ₁, rfl⟩ fun _ ⟨π', μ₁', hπ', hμ₁', hr⟩ ↦
      hr ▸ hmax π' μ₁' hπ' hμ₁')⟩

end AmericanPrimalProps

/-- Vectorial relaxed primal value `\overline{P}_c` over `γ ∈ \mathcal{M}_L(\mu, \nu)`. -/
noncomputable def relaxedPrimalValue {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ γ : Fin L → Measure (ℝ × ℝ),
    IsRelaxedMartingalePlan μ ν γ ∧ r = relaxedPrimalPayoff c γ}
lemma relaxedPrimalValue_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ) :
    relaxedPrimalValue c μ ν = sSup {r : ℝ | ∃ γ : Fin L → Measure (ℝ × ℝ),
      IsRelaxedMartingalePlan μ ν γ ∧ r = relaxedPrimalPayoff c γ} := by rfl

/-- A vectorial plan `γ` is a **relaxed primal optimizer** if `γ ∈ \mathcal{M}_L(\mu, \nu)` and
`relaxedPrimalPayoff c γ = relaxedPrimalValue c μ ν`. -/
def IsRelaxedPrimalOptimizer {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (γ : Fin L → Measure (ℝ × ℝ)) : Prop :=
  IsRelaxedMartingalePlan μ ν γ ∧ relaxedPrimalPayoff c γ = relaxedPrimalValue c μ ν
lemma isRelaxedPrimalOptimizer_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (γ : Fin L → Measure (ℝ × ℝ)) : IsRelaxedPrimalOptimizer c μ ν γ =
      (IsRelaxedMartingalePlan μ ν γ ∧ relaxedPrimalPayoff c γ = relaxedPrimalValue c μ ν) := by rfl
@[simp, grind =]
lemma isRelaxedPrimalOptimizer_iff {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    {γ : Fin L → Measure (ℝ × ℝ)} : IsRelaxedPrimalOptimizer c μ ν γ ↔
      IsRelaxedMartingalePlan μ ν γ ∧ relaxedPrimalPayoff c γ = relaxedPrimalValue c μ ν := by rfl

section RelaxedProps
variable {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}

/-- For `L ≠ 0` and `ConvexOrder μ ν`, the `relaxedPrimalValue` set is nonempty. -/
theorem nonempty_relaxedPrimalValue_set [NeZero L] (c : Fin L → ℝ × ℝ → ℝ)
    (hμν : ConvexOrder μ ν) : {r : ℝ | ∃ γ : Fin L → Measure (ℝ × ℝ),
      IsRelaxedMartingalePlan μ ν γ ∧ r = relaxedPrimalPayoff c γ}.Nonempty := by
  obtain ⟨γ, hγ⟩ := exists_isRelaxedMartingalePlan_of_convexOrder (L := L) hμν
  exact ⟨relaxedPrimalPayoff c γ, γ, hγ, rfl⟩

/-- Under continuous `L¹`-dominated costs, the `relaxedPrimalValue` set is bounded above. -/
theorem bddAbove_relaxedPrimalValue_set (hc : ∀ l : Fin L, Continuous (c l))
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    BddAbove {r : ℝ | ∃ γ : Fin L → Measure (ℝ × ℝ),
      IsRelaxedMartingalePlan μ ν γ ∧ r = relaxedPrimalPayoff c γ} := by
  obtain ⟨v, w, -, -, hv, hw, hle⟩ := hdom
  refine ⟨(∫ x, v x ∂μ) + (∫ y, w y ∂ν), ?_⟩
  rintro r ⟨γ, hγ, rfl⟩
  have hbnd := hγ.sum_integral_abs_le_integral_add hc hv hw hle
  exact (le_abs_self _).trans ((abs_sum_integral_le_sum_integral_abs _ _).trans
    (hbnd.1.trans hbnd.2))

/-- Any feasible `γ ∈ \mathcal{M}_L(\mu, \nu)` yields a payoff bounded above by
`relaxedPrimalValue c μ ν`. -/
theorem le_relaxedPrimalValue (hc : ∀ l : Fin L, Continuous (c l))
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y)
    (hγ : IsRelaxedMartingalePlan μ ν γ) :
    relaxedPrimalPayoff c γ ≤ relaxedPrimalValue c μ ν :=
  le_csSup (bddAbove_relaxedPrimalValue_set hc hdom) ⟨γ, hγ, rfl⟩

/-- Least-upper-bound principle for `relaxedPrimalValue c μ ν` when `L ≠ 0` and `ConvexOrder μ ν`.
-/
theorem relaxedPrimalValue_le [NeZero L] (hμν : ConvexOrder μ ν) {B : ℝ}
    (hB : ∀ γ : Fin L → Measure (ℝ × ℝ), IsRelaxedMartingalePlan μ ν γ →
      relaxedPrimalPayoff c γ ≤ B) : relaxedPrimalValue c μ ν ≤ B :=
  csSup_le (nonempty_relaxedPrimalValue_set c hμν) fun _ ⟨γ, hγ, hr⟩ ↦ hr ▸ hB γ hγ

/-- Optimality characterization of `IsRelaxedPrimalOptimizer` over all feasible plans
`γ' ∈ \mathcal{M}_L(\mu, \nu)`. -/
theorem isRelaxedPrimalOptimizer_iff_forall_le (hc : ∀ l : Fin L, Continuous (c l))
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    IsRelaxedPrimalOptimizer c μ ν γ ↔ IsRelaxedMartingalePlan μ ν γ ∧
      ∀ γ' : Fin L → Measure (ℝ × ℝ), IsRelaxedMartingalePlan μ ν γ' →
        relaxedPrimalPayoff c γ' ≤ relaxedPrimalPayoff c γ := by
  refine ⟨fun ⟨hγ, heq⟩ ↦ ⟨hγ, fun γ' hγ' ↦
    (le_relaxedPrimalValue hc hdom hγ').trans_eq heq.symm⟩, fun ⟨hγ, hmax⟩ ↦ ?_⟩
  exact ⟨hγ, le_antisymm (le_relaxedPrimalValue hc hdom hγ)
    (csSup_le ⟨_, γ, hγ, rfl⟩ fun _ ⟨γ', hγ', hr⟩ ↦ hr ▸ hmax γ' hγ')⟩

end RelaxedProps

/-- **Primal relaxation inequality** `P_c ≤ \overline{P}_c` under continuous `L¹`-dominated payoffs
and `ConvexOrder μ ν`. -/
theorem americanPrimalValue_le_relaxedPrimalValue {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y) :
    americanPrimalValue c₁ c₂ μ ν ≤ relaxedPrimalValue (americanCostVec c₁ c₂) μ ν := by
  obtain ⟨v, w, hv_c, hw_c, hv_i, hw_i, hle⟩ := hdom
  refine csSup_le (nonempty_americanPrimalValue_set c₁ c₂ hμν) ?_
  rintro r ⟨π, μ₁, hπ, hμ₁, rfl⟩; rw [americanPrimalPayoff_eq_relaxedPrimalPayoff]
  exact le_relaxedPrimalValue (forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩)
    ⟨v, w, hv_c, hw_c, hv_i, hw_i, fun x y ↦ (sum_abs_americanCostVec c₁ c₂ x y).trans_le (hle x y)⟩
    (isRelaxedMartingalePlan_sharedKernelPair hπ hμ₁)

/-- When `P_c = \overline{P}_c`, every American primal optimizer `(π, μ₁)` induces a relaxed primal
optimizer `sharedKernelPair π μ μ₁`. -/
theorem IsAmericanPrimalOptimizer.isRelaxedPrimalOptimizer {c₁ : ℝ → ℝ} {c₂ : ℝ × ℝ → ℝ}
    {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} {μ₁ : Measure ℝ}
    (hopt : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁)
    (heq : americanPrimalValue c₁ c₂ μ ν = relaxedPrimalValue (americanCostVec c₁ c₂) μ ν) :
    IsRelaxedPrimalOptimizer (americanCostVec c₁ c₂) μ ν (sharedKernelPair π μ μ₁) :=
  ⟨isRelaxedMartingalePlan_sharedKernelPair hopt.1 hopt.2.1,
    (americanPrimalPayoff_eq_relaxedPrimalPayoff c₁ c₂ π μ μ₁).symm.trans (hopt.2.2.trans heq)⟩

/-- Dual feasibility predicate `\overline{\Psi}_c`: `φ ∈ C(ℝ) ∩ L¹(μ)`, `ψ ∈ C(ℝ) ∩ L¹(ν)`, each
`θ l ∈ C_b(ℝ)`, and `c l (x, y) ≤ φ x + ψ y + θ l x * (y - x)` everywhere on `ℝ²`. -/
def IsRelaxedDualFeasible {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ) : Prop :=
  Continuous φ ∧ Integrable φ μ ∧ Continuous ψ ∧ Integrable ψ ν ∧
    (∀ l : Fin L, Continuous (θ l) ∧ Bornology.IsBounded (Set.range (θ l))) ∧
    ∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φ x + ψ y + θ l x * (y - x)
lemma isRelaxedDualFeasible_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ) :
    IsRelaxedDualFeasible c μ ν φ ψ θ = (Continuous φ ∧ Integrable φ μ ∧ Continuous ψ ∧
      Integrable ψ ν ∧ (∀ l : Fin L, Continuous (θ l) ∧ Bornology.IsBounded (Set.range (θ l))) ∧
      ∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φ x + ψ y + θ l x * (y - x)) := by rfl
@[simp, grind =]
lemma isRelaxedDualFeasible_iff {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    {φ ψ : ℝ → ℝ} {θ : Fin L → ℝ → ℝ} :
    IsRelaxedDualFeasible c μ ν φ ψ θ ↔ Continuous φ ∧ Integrable φ μ ∧ Continuous ψ ∧
      Integrable ψ ν ∧ (∀ l : Fin L, Continuous (θ l) ∧ Bornology.IsBounded (Set.range (θ l))) ∧
      ∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φ x + ψ y + θ l x * (y - x) := by rfl

/-- Relaxed dual value `\overline{D}_c = inf_{(φ, ψ, θ) ∈ \overline{Ψ}_c} (∫ φ ∂μ + ∫ ψ ∂ν)`. -/
noncomputable def relaxedDualValue {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ),
    IsRelaxedDualFeasible c μ ν φ ψ θ ∧ r = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)}
lemma relaxedDualValue_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ) :
    relaxedDualValue c μ ν = sInf {r : ℝ | ∃ (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ),
      IsRelaxedDualFeasible c μ ν φ ψ θ ∧ r = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)} := by rfl

section DualProps
variable {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}

/-- Any continuous marginal domination `∑ l, |c l (x, y)| ≤ v x + w y` with `v ∈ L¹(μ)` and
`w ∈ L¹(ν)` furnishes a canonical static dual feasible triple `(v, w, 0)`. -/
theorem isRelaxedDualFeasible_of_dom {v w : ℝ → ℝ} (hv_cont : Continuous v)
    (hw_cont : Continuous w) (hv_int : Integrable v μ) (hw_int : Integrable w ν)
    (hdom : ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    IsRelaxedDualFeasible c μ ν v w 0 := by
  refine ⟨hv_cont, hv_int, hw_cont, hw_int,
    fun _ ↦ ⟨continuous_const, isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩,
    fun l x y ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun k : Fin L ↦ |c k (x, y)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans (hdom x y))

/-- Under standing domination, the objective set defining `relaxedDualValue c μ ν` is nonempty. -/
theorem nonempty_relaxedDualValue_set
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    {r : ℝ | ∃ (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ),
      IsRelaxedDualFeasible c μ ν φ ψ θ ∧ r = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)}.Nonempty := by
  obtain ⟨v, w, hv_c, hw_c, hv_i, hw_i, hle⟩ := hdom
  exact ⟨(∫ x, v x ∂μ) + (∫ y, w y ∂ν), v, w, 0,
    isRelaxedDualFeasible_of_dom hv_c hw_c hv_i hw_i hle, rfl⟩

/-- **Plan-versus-triple weak duality**: for every `γ ∈ \mathcal{M}_L(\mu, \nu)` with `c l`
`γ l`-integrable and every `(φ, ψ, θ) ∈ \overline{\Psi}_c`,
`relaxedPrimalPayoff c γ ≤ (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)`. -/
theorem relaxedPrimalPayoff_le_integral_add_of_isRelaxedDualFeasible
    {γ : Fin L → Measure (ℝ × ℝ)} {φ ψ : ℝ → ℝ} {θ : Fin L → ℝ → ℝ}
    (hγ : IsRelaxedMartingalePlan μ ν γ) (hc_int : ∀ l : Fin L, Integrable (c l) (γ l))
    (hdual : IsRelaxedDualFeasible c μ ν φ ψ θ) :
    relaxedPrimalPayoff c γ ≤ (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) := by
  rcases hdual with ⟨hφ_c, hφ_int, hψ_c, hψ_int, hθ, hpw⟩
  have hcomp_le : ∀ l : Fin L,
      ∫ p, c l p ∂(γ l) ≤ (∫ x, φ x ∂(γ l).fst) + (∫ y, ψ y ∂(γ l).snd) := fun l ↦ by
    have hcoup : TauCeti.IsCoupling (γ l) (γ l).fst (γ l).snd := ⟨rfl, rfl⟩
    have hφ_l : Integrable (fun p : ℝ × ℝ ↦ φ p.1) (γ l) :=
      hcoup.integrable_comp_fst (hφ_int.mono_measure (hγ.fst_le l))
    have hψ_l : Integrable (fun p : ℝ × ℝ ↦ ψ p.2) (γ l) :=
      hcoup.integrable_comp_snd (hψ_int.mono_measure (hγ.snd_le l))
    have hφψ_l : Integrable (fun p : ℝ × ℝ ↦ φ p.1 + ψ p.2) (γ l) := hφ_l.add hψ_l
    have hθ_int : Integrable (fun p : ℝ × ℝ ↦ θ l p.1 * (p.2 - p.1)) (γ l) :=
      (hγ.isFiniteMartingaleTransport l).integrable_mul_sub (hθ l).1.measurable (hθ l).2
    have hθ_zero : ∫ p, θ l p.1 * (p.2 - p.1) ∂(γ l) = 0 :=
      (hγ.isFiniteMartingaleTransport l).integral_mul_sub_eq_zero (hθ l).1.measurable (hθ l).2
    calc ∫ p, c l p ∂(γ l)
        ≤ ∫ p, (φ p.1 + ψ p.2 + θ l p.1 * (p.2 - p.1)) ∂(γ l) :=
          integral_mono (hc_int l) (hφψ_l.add hθ_int) (fun p ↦ hpw l p.1 p.2)
      _ = (∫ p, φ p.1 ∂(γ l)) + (∫ p, ψ p.2 ∂(γ l)) + ∫ p, θ l p.1 * (p.2 - p.1) ∂(γ l) := by
          rw [integral_add hφψ_l hθ_int, integral_add hφ_l hψ_l]
      _ = (∫ x, φ x ∂(γ l).fst) + (∫ y, ψ y ∂(γ l).snd) := by
          rw [hθ_zero, add_zero, hcoup.integral_comp_fst hφ_c.aestronglyMeasurable,
            hcoup.integral_comp_snd hψ_c.aestronglyMeasurable]
  rw [relaxedPrimalPayoff_apply]
  calc ∑ l : Fin L, ∫ p, c l p ∂(γ l)
      ≤ ∑ l : Fin L, ((∫ x, φ x ∂(γ l).fst) + (∫ y, ψ y ∂(γ l).snd)) :=
        Finset.sum_le_sum fun l _ ↦ hcomp_le l
    _ = (∑ l : Fin L, ∫ x, φ x ∂(γ l).fst) + (∑ l : Fin L, ∫ y, ψ y ∂(γ l).snd) :=
        Finset.sum_add_distrib
    _ = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) := by
        rw [← integral_finsetSum_measure (fun l _ ↦ hφ_int.mono_measure (hγ.fst_le l)),
          ← integral_finsetSum_measure (fun l _ ↦ hψ_int.mono_measure (hγ.snd_le l)),
          hγ.fst_sum_eq, hγ.snd_sum_eq]

/-- Under continuous `L¹`-dominated costs and `ConvexOrder μ ν` (`L ≠ 0`), the dual objective set
is bounded below. -/
theorem bddBelow_relaxedDualValue_set [NeZero L] (hc : ∀ l : Fin L, Continuous (c l))
    (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    BddBelow {r : ℝ | ∃ (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ),
      IsRelaxedDualFeasible c μ ν φ ψ θ ∧ r = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)} := by
  obtain ⟨γ₀, hγ₀⟩ := exists_isRelaxedMartingalePlan_of_convexOrder (L := L) hμν
  refine ⟨relaxedPrimalPayoff c γ₀, ?_⟩
  rintro r ⟨φ, ψ, θ, hdual, rfl⟩
  exact relaxedPrimalPayoff_le_integral_add_of_isRelaxedDualFeasible hγ₀
    (hγ₀.integrable_of_exists_dom hc hdom) hdual

/-- Any `(φ, ψ, θ) ∈ \overline{\Psi}_c` upper-bounds `relaxedDualValue c μ ν` when `L ≠ 0` and
`ConvexOrder μ ν`. -/
theorem relaxedDualValue_le [NeZero L] {φ ψ : ℝ → ℝ} {θ : Fin L → ℝ → ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y)
    (hdual : IsRelaxedDualFeasible c μ ν φ ψ θ) :
    relaxedDualValue c μ ν ≤ (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) :=
  csInf_le (bddBelow_relaxedDualValue_set hc hμν hdom) ⟨φ, ψ, θ, hdual, rfl⟩

/-- **Weak duality** `\overline{P}_c ≤ \overline{D}_c` under continuous `L¹`-dominated costs and
`ConvexOrder μ ν` (`L ≠ 0`). -/
theorem relaxedPrimalValue_le_relaxedDualValue [NeZero L] (hc : ∀ l : Fin L, Continuous (c l))
    (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    relaxedPrimalValue c μ ν ≤ relaxedDualValue c μ ν := by
  refine relaxedPrimalValue_le hμν fun γ hγ ↦ le_csInf (nonempty_relaxedDualValue_set hdom) ?_
  rintro r ⟨φ, ψ, θ, hdual, rfl⟩
  exact relaxedPrimalPayoff_le_integral_add_of_isRelaxedDualFeasible hγ
    (hγ.integrable_of_exists_dom hc hdom) hdual

end DualProps

end Papers.arxiv_2310_14473

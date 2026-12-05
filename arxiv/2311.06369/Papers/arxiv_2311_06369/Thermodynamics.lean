module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "New classical integrable systems from generalized $T\bar{T}$-deformations",
   arXiv:2311.06369 (v1), https://arxiv.org/abs/2311.06369v1, DOI:
   https://doi.org/10.1103/PhysRevLett.132.251602. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2311_06369.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Finite- and Infinite-Volume TBA and Physical Momentum Distribution

Formalization of the finite- and infinite-volume thermodynamic Bethe ansatz (TBA) equations, the
free-particle grand-canonical partition
function and free energy density identity, the infinite-volume scaling limit, a confining joint
inhabitation witness with strictly negative free energy density, and the dressed-momentum
change-of-variables formula for the physical momentum distribution in Doyon, Hübner, and
Yoshimura (`arXiv:2311.06369v1`, `main.tex`).

## Main declarations

- `grandCanonicalFreeEnergyDensity_free`: exact grand-canonical partition function and free
  energy density identity in the non-interacting ($\psi = 0$) limit.
- `existsUnique_finiteVolumePseudoEnergy`, `existsUnique_infiniteVolumePseudoEnergy`: Banach
  contraction existence and uniqueness for the bounded continuous dressing shift of finite- and
  infinite-volume TBA pseudo-energies for arbitrary lower-bounded continuous GGE potentials.
- `tendsto_finiteVolumePseudoEnergy_scaling`, `tendsto_finiteVolumeFreeEnergyDensity`:
  infinite-volume scaling limit $\varepsilon_L(L\bar{x}, \theta) \to \varepsilon(\bar{x}, \theta)$
  and free energy density convergence.
- `confining_finiteVolumeFreeEnergyDensity_witness`: joint non-vacuity witness on a genuine
  confining GGE potential and short-range repulsive kernel with strictly negative free energy
  density $f_L < 0$.
- `hasDerivAt_dressedMomentum`, `integral_dressedMomentum_eq_physicalMomentumDensity`:
  derivative of $p^{\mathrm{Dr}}(\theta)$ and exact expectation identity for
  $\rho_{\mathrm{phys}}(p)$.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06369

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal

noncomputable section

local instance instIsAddLeftInvariantVolumeProd :
    (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### Free-particle grand-canonical partition function -/

private def phaseSpaceToProdEquiv (N : ℕ) : PhaseSpace N ≃ᵐ (Fin N → ℝ × ℝ) :=
  let eLp := (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm
  (eLp.prodCongr eLp).trans (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm

private lemma measurePreserving_phaseSpaceToProdEquiv (N : ℕ) :
    MeasurePreserving (phaseSpaceToProdEquiv N) volume volume := by
  have hmpLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)
  have hmp1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hmpLp.prod hmpLp
  exact (MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm.comp hmp1

private lemma integral_phaseSpace_exp_sum {N : ℕ} (β : ℝ → ℝ → ℝ) (L : ℝ) :
    (∫ xp : PhaseSpace N,
        Real.exp (-∑ i : Fin N, β (xp.1.ofLp i / L) (xp.2.ofLp i))) =
      (∫ z : ℝ × ℝ, Real.exp (-β (z.1 / L) z.2)) ^ N := by
  let g : ℝ × ℝ → ℝ := fun z ↦ Real.exp (-β (z.1 / L) z.2)
  have hfun : ∀ xp : PhaseSpace N,
      Real.exp (-∑ i : Fin N, β (xp.1.ofLp i / L) (xp.2.ofLp i)) =
        ∏ i : Fin N, g (phaseSpaceToProdEquiv N xp i) := fun xp ↦ by
    simp only [g, ← Real.exp_sum, Finset.sum_neg_distrib]
    rfl
  simp_rw [hfun]
  rw [(measurePreserving_phaseSpaceToProdEquiv N).integral_comp
      (phaseSpaceToProdEquiv N).measurableEmbedding (fun w : Fin N → ℝ × ℝ ↦ ∏ i : Fin N, g (w i)),
    MeasureTheory.volume_pi]
  simpa only [Fintype.card_fin] using (MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin N) g)

/-- Exact grand-canonical partition function and free energy density identity
for the free-particle ($\psi = 0$) momentum map $\bm{\theta}(\bm{x}, \bm{p}) = \bm{p}$. -/
theorem grandCanonicalFreeEnergyDensity_free {β : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    let θFree : ∀ N : ℕ, PhaseSpace N → EuclideanSpace ℝ (Fin N) := fun _ xp ↦ xp.2
    grandCanonicalPartitionFn β θFree L =
      Real.exp ((1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, Real.exp (-β (z.1 / L) z.2)) ∧
    grandCanonicalFreeEnergyDensity β θFree L =
      finiteVolumeFreeEnergyDensity L (fun z ↦ β (z.1 / L) z.2) := by
  intro θFree
  set I : ℝ := ∫ z : ℝ × ℝ, Real.exp (-β (z.1 / L) z.2)
  set A : ℝ := (1 / (2 * Real.pi)) * I
  have hZ : grandCanonicalPartitionFn β θFree L = Real.exp A := by
    rw [grandCanonicalPartitionFn_def]
    have hterm : (fun N : ℕ ↦
        (1 / ((Nat.factorial N : ℝ) * (2 * Real.pi) ^ N)) *
          ∫ xp : PhaseSpace N,
            Real.exp (-∑ i : Fin N, β (xp.1.ofLp i / L) ((θFree N xp).ofLp i))) =
        fun N : ℕ ↦ A ^ N / (Nat.factorial N : ℝ) := by
      ext N
      dsimp only [θFree]
      rw [integral_phaseSpace_exp_sum β L]
      have hpi : (2 * Real.pi) ^ N ≠ 0 := pow_ne_zero N (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      have hfac : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      dsimp only [A, I]
      field_simp [hpi, hfac]
      rw [div_pow]
      field_simp [hpi]
    rw [hterm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine ⟨hZ, ?_⟩
  rw [grandCanonicalFreeEnergyDensity_def, hZ, Real.log_exp, finiteVolumeFreeEnergyDensity_def]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  dsimp only [A, I]
  field_simp [hL.ne', hpi]

/-- Integrability of the $N$-particle free-particle Boltzmann weight
$\exp(-\sum_{i=1}^N \beta(x_i/L, p_i))$ on $\mathbb{R}^{2N}$ whenever
$(x, \theta) \mapsto e^{-\beta(x/L, \theta)}$ is integrable on $\mathbb{R}^2$. -/
theorem integrable_free_phaseSpace_boltzmann {β : ℝ → ℝ → ℝ} {L : ℝ}
    (hβ_int : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-β (z.1 / L) z.2))) (N : ℕ) :
    Integrable (fun xp : PhaseSpace N ↦
      Real.exp (-∑ i : Fin N, β (xp.1.ofLp i / L) (xp.2.ofLp i))) := by
  have hprod : Integrable (fun w : Fin N → ℝ × ℝ ↦
      ∏ i : Fin N, Real.exp (-β ((w i).1 / L) (w i).2)) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ hβ_int
  refine ((measurePreserving_phaseSpaceToProdEquiv N).integrable_comp_emb
      (phaseSpaceToProdEquiv N).measurableEmbedding).mpr hprod |>.congr
    (Filter.Eventually.of_forall fun xp ↦ ?_)
  simp only [Function.comp_apply, ← Real.exp_sum, Finset.sum_neg_distrib]
  rfl

/-! ### Finite-volume and infinite-volume TBA -/

private lemma abs_exp_neg_sub_le {M u v : ℝ} (hu : M ≤ u) (hv : M ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-M) * |u - v| := by
  have hderiv : ∀ x ∈ Set.Icc (min u v) (max u v),
      HasDerivWithinAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) (Set.Icc (min u v) (max u v)) x :=
    fun x _ ↦ (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv
      (by ring)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (min u v) (max u v), ‖-Real.exp (-x)‖ ≤ Real.exp (-M) := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_trans (le_min hu hv) hx.1))
  have hmvt :
      |Real.exp (-max u v) - Real.exp (-min u v)| ≤ Real.exp (-M) * |max u v - min u v| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (convex_Icc _ _) (Set.left_mem_Icc.mpr inf_le_sup) (Set.right_mem_Icc.mpr inf_le_sup)
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right huv, abs_sub_comm, abs_sub_comm v u] at hmvt; exact hmvt
  · rw [min_eq_right huv, max_eq_left huv] at hmvt; exact hmvt

private lemma measurePreserving_neg_prod :
    MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma integral_sub_left_eq_self' {α : Type*} [MeasurableSpace α] [AddCommGroup α]
    [MeasurableAdd α] [MeasurableNeg α] {μ : Measure α} [μ.IsAddLeftInvariant]
    (hneg : MeasurePreserving Neg.neg μ μ) (f : α → ℝ) (x : α) :
    (∫ y : α, f (x - y) ∂μ) = ∫ u : α, f u ∂μ := by
  rw [← hneg.integral_comp (MeasurableEquiv.neg α).measurableEmbedding f,
    ← integral_add_left_eq_self (fun u : α ↦ f (-u)) (-x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]

private lemma integrable_comp_sub_left {α : Type*} [MeasurableSpace α] [AddCommGroup α]
    [MeasurableAdd α] [MeasurableNeg α] {μ : Measure α} [μ.IsAddLeftInvariant]
    (hneg : MeasurePreserving Neg.neg μ μ) {f : α → ℝ} (hf : Integrable f μ) (x : α) :
    Integrable (fun y : α ↦ f (x - y)) μ :=
  (((hneg.integrable_comp_emb (MeasurableEquiv.neg α).measurableEmbedding).mpr hf).comp_add_left
    (-x)).congr (Filter.Eventually.of_forall fun y ↦ by simp [sub_eq_add_neg, add_comm])

private lemma integrable_kernel_mul_exp_gen {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] {μ : Measure α} {K f : α → ℝ} (hK : Integrable K μ)
    (hf_cont : Continuous f) {M : ℝ} (hf : ∀ x, M ≤ f x) :
    Integrable (fun x ↦ K x * Real.exp (-f x)) μ := by
  refine (hK.norm.mul_const (Real.exp (-M))).mono'
    (hK.aestronglyMeasurable.mul
      (Real.continuous_exp.comp hf_cont.neg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hf x))) (abs_nonneg _)

private lemma abs_integral_kernel_mul_exp_le {α : Type*} [MeasurableSpace α] [AddCommGroup α]
    [MeasurableAdd α] [MeasurableNeg α] {μ : Measure α} [μ.IsAddLeftInvariant]
    (hneg : MeasurePreserving Neg.neg μ μ)
    {K : α → ℝ} (hK : Integrable K μ) {f : α → ℝ} {M : ℝ} (hf : ∀ x, M ≤ f x) (x : α) :
    |∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * Real.exp (-f y) ∂μ| ≤
      Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ u : α, |K u| ∂μ := by
  calc |∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * Real.exp (-f y) ∂μ|
      ≤ ∫ y : α, |(1 / (2 * Real.pi)) * K (x - y) * Real.exp (-f y)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : α, Real.exp (-M) * (1 / (2 * Real.pi)) * |K (x - y)| ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_comp_sub_left hneg hK x).norm.const_mul _)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (hf y))) (by positivity)).trans_eq (by ring)
    _ = Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ u : α, |K u| ∂μ := by
        rw [integral_const_mul, integral_sub_left_eq_self' hneg (fun u ↦ |K u|) x]

private lemma abs_integral_kernel_mul_exp_sub_le {α : Type*} [MeasurableSpace α]
    [AddCommGroup α] [MeasurableAdd α] [MeasurableNeg α] {μ : Measure α} [μ.IsAddLeftInvariant]
    (hneg : MeasurePreserving Neg.neg μ μ)
    {K : α → ℝ} (hK : Integrable K μ) {f g : α → ℝ} {M B : ℝ}
    (hf : ∀ x, M ≤ f x) (hg : ∀ x, M ≤ g x)
    (hfg : ∀ x, |f x - g x| ≤ B) (x : α) :
    |∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * (Real.exp (-f y) - Real.exp (-g y)) ∂μ| ≤
      Real.exp (-M) * (1 / (2 * Real.pi)) * (∫ u : α, |K u| ∂μ) * B := by
  calc |∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * (Real.exp (-f y) - Real.exp (-g y)) ∂μ|
      ≤ ∫ y : α, |(1 / (2 * Real.pi)) * K (x - y) * (Real.exp (-f y) - Real.exp (-g y))| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : α, |K (x - y)| * ((1 / (2 * Real.pi)) * Real.exp (-M) * B) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_comp_sub_left hneg hK x).norm.mul_const _)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        have hexp := (abs_exp_neg_sub_le (hf y) (hg y)).trans
          (mul_le_mul_of_nonneg_left (hfg y) (by positivity))
        exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
    _ = Real.exp (-M) * (1 / (2 * Real.pi)) * (∫ u : α, |K u| ∂μ) * B := by
        rw [integral_mul_const, integral_sub_left_eq_self' hneg (fun u ↦ |K u|) x]; ring

private lemma existsUnique_boltzmann_tba {α : Type*} [MeasurableSpace α] [AddCommGroup α]
    [MeasurableAdd α] [MeasurableNeg α] [TopologicalSpace α] [FirstCountableTopology α]
    [IsTopologicalAddGroup α] [BorelSpace α] {μ : Measure α} [μ.IsAddLeftInvariant]
    (hneg : MeasurePreserving Neg.neg μ μ)
    {K b : α → ℝ} {B_min M : ℝ}
    (hK_int : Integrable K μ) (hb_cont : Continuous b)
    (hb_min : ∀ x : α, B_min ≤ b x)
    (hContr : Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ x : α, |K x| ∂μ < 1)
    (hInv : M + Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ x : α, |K x| ∂μ ≤ B_min) :
    ∃! u : α →ᵇ ℝ,
      (∀ x : α, M ≤ b x + u x) ∧
      ∀ x : α, b x + u x =
        b x - ∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * Real.exp (-(b y + u y)) ∂μ := by
  classical
  set IK : ℝ := ∫ x : α, |K x| ∂μ
  set c : ℝ := Real.exp (-M) * (1 / (2 * Real.pi)) * IK
  have hc_nonneg : 0 ≤ c := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  set op : (α → ℝ) → α → ℝ :=
    fun u x ↦ - ∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * Real.exp (-(b y + u y)) ∂μ
  set s : Set (α →ᵇ ℝ) := {u | ∀ x, M ≤ b x + u x}
  have hs_closed : IsClosed s := by
    have heq : s = ⋂ x : α, {u : α →ᵇ ℝ | b x + u x ∈ Set.Ici M} := by ext u; simp [s]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_Ici.preimage
      (continuous_const.add ((continuous_apply x).comp BoundedContinuousFunction.continuous_coe))
  have hop_cont : ∀ u : α →ᵇ ℝ, (∀ x, M ≤ b x + u x) → Continuous (op u) := by
    intro u hu
    have heq : op u = fun x ↦
        -(1 / (2 * Real.pi)) *
          ∫ z : α, K z * Real.exp (-(b (x - z) + u (x - z))) ∂μ := by
      ext x; simp only [op, mul_assoc, neg_mul]; rw [integral_const_mul]
      congr 2
      simpa [sub_sub_cancel] using
        integral_sub_left_eq_self' hneg
          (fun z : α ↦ K z * Real.exp (-(b (x - z) + u (x - z)))) x
    rw [heq]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
    refine Filter.tendsto_of_seq_tendsto fun seq hseq ↦ ?_
    refine tendsto_integral_of_dominated_convergence (fun z ↦ |K z| * Real.exp (-M))
      (fun n ↦ hK_int.aestronglyMeasurable.mul
        (Real.continuous_exp.comp
          ((hb_cont.comp (continuous_const.sub continuous_id)).add
            (u.continuous.comp (continuous_const.sub continuous_id))).neg).aestronglyMeasurable)
      (hK_int.norm.mul_const (Real.exp (-M)))
      (fun n ↦ Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hu _))) (abs_nonneg _)
    · exact tendsto_const_nhds.mul
        (Real.continuous_exp.continuousAt.tendsto.comp
          (((hb_cont.continuousAt.tendsto.comp (hseq.sub tendsto_const_nhds)).add
            (u.continuous.continuousAt.tendsto.comp (hseq.sub tendsto_const_nhds))).neg))
  have hop_bdd : ∀ u : α →ᵇ ℝ, (∀ x, M ≤ b x + u x) → ∀ x : α, |op u x| ≤ c := fun u hu x ↦ by
    dsimp only [op]
    rw [abs_neg]
    exact abs_integral_kernel_mul_exp_le hneg hK_int hu x
  let T : (α →ᵇ ℝ) → (α →ᵇ ℝ) := fun u ↦
    if hu : ∀ x, M ≤ b x + u x then
      BoundedContinuousFunction.mkOfBound ⟨op u, hop_cont u hu⟩ (2 * c) fun x y ↦ by
        rw [Real.dist_eq]
        calc |op u x - op u y| ≤ |op u x| + |op u y| := abs_sub _ _
          _ ≤ _ := by linarith [hop_bdd u hu x, hop_bdd u hu y]
    else u
  have hT_apply : ∀ (u : α →ᵇ ℝ) (hu : ∀ x, M ≤ b x + u x) (x : α), T u x = op u x :=
    fun u hu x ↦ by simp [T, hu]
  have hMapsTo : Set.MapsTo T s s := fun u hu x ↦ by
    rw [hT_apply u hu x]
    have hint_le : -c ≤ op u x := neg_le_of_abs_le (hop_bdd u hu x)
    linarith [hb_min x]
  let K_lip : ℝ≥0 := ⟨c, hc_nonneg⟩
  have hContr_lip : ContractingWith K_lip (hMapsTo.restrict T s s) := by
    refine ⟨hContr, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (T u.1) (T v.1) ≤ c * dist u.1 v.1
    rw [BoundedContinuousFunction.dist_le (mul_nonneg hc_nonneg dist_nonneg)]
    intro x
    change |T u.1 x - T v.1 x| ≤ c * dist u.1 v.1
    rw [hT_apply u.1 u.2 x, hT_apply v.1 v.2 x]
    dsimp only [op]
    have hsub :
        (-∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * Real.exp (-(b y + u.1 y)) ∂μ) -
        (-∫ y : α, (1 / (2 * Real.pi)) * K (x - y) * Real.exp (-(b y + v.1 y)) ∂μ) =
        ∫ y : α,
          (1 / (2 * Real.pi)) * K (x - y) *
            (Real.exp (-(b y + v.1 y)) - Real.exp (-(b y + u.1 y))) ∂μ := by
      have hi1 := (integrable_kernel_mul_exp_gen (f := fun z ↦ b z + u.1 z)
        (integrable_comp_sub_left hneg hK_int x)
        (hb_cont.add u.1.continuous) u.2).const_mul (1 / (2 * Real.pi))
      have hi2 := (integrable_kernel_mul_exp_gen (f := fun z ↦ b z + v.1 z)
        (integrable_comp_sub_left hneg hK_int x)
        (hb_cont.add v.1.continuous) v.2).const_mul (1 / (2 * Real.pi))
      have h1' : (∫ y : α, 1 / (2 * Real.pi) * K (x - y) * Real.exp (-(b y + u.1 y)) ∂μ) =
          ∫ y : α, 1 / (2 * Real.pi) * (K (x - y) * Real.exp (-(b y + u.1 y))) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_assoc _ _ _)
      have h2' : (∫ y : α, 1 / (2 * Real.pi) * K (x - y) * Real.exp (-(b y + v.1 y)) ∂μ) =
          ∫ y : α, 1 / (2 * Real.pi) * (K (x - y) * Real.exp (-(b y + v.1 y))) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_assoc _ _ _)
      rw [h1', h2', neg_sub_neg, ← integral_sub hi2 hi1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); ring
    rw [hsub]
    exact abs_integral_kernel_mul_exp_sub_le hneg hK_int v.2 u.2
      (fun y ↦ by
        have heq_sub : (b y + v.1 y) - (b y + u.1 y) = v.1 y - u.1 y := by ring
        rw [heq_sub, ← Real.dist_eq, dist_comm]
        exact BoundedContinuousFunction.dist_coe_le_dist y) x
  have hzero_mem : (0 : α →ᵇ ℝ) ∈ s := fun x ↦ by
    simp only [FunLike.coe_zero, Pi.zero_apply, add_zero]
    linarith [hb_min x]
  obtain ⟨u, hu_mem, hu_fix, _⟩ :=
    hContr_lip.exists_fixedPoint' hs_closed.isComplete hMapsTo
      (x := (0 : α →ᵇ ℝ)) hzero_mem (edist_ne_top _ _)
  refine ⟨u, ⟨hu_mem, fun x ↦ ?_⟩, ?_⟩
  · have hux : u x = op u x := by
      calc u x = T u x := by rw [hu_fix]
        _ = op u x := hT_apply u hu_mem x
    dsimp only [op] at hux
    linarith
  · rintro u' ⟨hu'_mem, hu'_sol⟩
    have hfix' : T u' = u' := by
      ext x
      rw [hT_apply u' hu'_mem x]
      have hx := hu'_sol x
      dsimp only [op]
      linarith
    have hdist : dist u u' ≤ c * dist u u' := by
      have h1 := hContr_lip.2.dist_le_mul ⟨u, hu_mem⟩ ⟨u', hu'_mem⟩
      change dist (T u) (T u') ≤ c * dist u u' at h1
      rwa [hu_fix, hfix'] at h1
    have h0 : dist u u' = 0 := by nlinarith [dist_nonneg (x := u) (y := u')]
    exact (dist_eq_zero.mp h0).symm

/-- Existence and uniqueness of the bounded continuous dressing shift $u_L$ such that the
pseudo-energy $\varepsilon_L(x, \theta) = \beta(x/L, \theta) + u_L(x, \theta)$ solves the
finite-volume TBA equation for any lower-bounded continuous GGE
potential $\beta$ (including confining potentials unbounded above). -/
theorem existsUnique_finiteVolumePseudoEnergy {ψ : ℝ × ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    {L B_min M : ℝ}
    (hK_int : Integrable (fun z : ℝ × ℝ ↦ mixedPartial ψ z.1 z.2))
    (hβ_cont : Continuous (fun z : ℝ × ℝ ↦ β (z.1 / L) z.2))
    (hβ_min : ∀ z : ℝ × ℝ, B_min ≤ β (z.1 / L) z.2)
    (hContr : Real.exp (-M) * (1 / (2 * Real.pi)) *
      ∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2| < 1)
    (hInv : M + Real.exp (-M) * (1 / (2 * Real.pi)) *
      ∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2| ≤ B_min) :
    ∃! u_L : (ℝ × ℝ) →ᵇ ℝ,
      (∀ z : ℝ × ℝ, M ≤ β (z.1 / L) z.2 + u_L z) ∧
      IsFiniteVolumePseudoEnergy ψ β L (fun z ↦ β (z.1 / L) z.2 + u_L z) :=
  existsUnique_boltzmann_tba measurePreserving_neg_prod hK_int hβ_cont hβ_min hContr hInv

/-- Existence and uniqueness of the bounded continuous dressing shift $u$ such that the
pseudo-energy $\varepsilon(\bar{x}, \theta) = \beta(\bar{x}, \theta) + u(\theta)$ solves the
infinite-volume TBA equation at macroscopic position $\bar{x}$. -/
theorem existsUnique_infiniteVolumePseudoEnergy {φ : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    {xbar B_min M : ℝ}
    (hφ_int : Integrable φ)
    (hβ_cont : Continuous (β xbar))
    (hβ_min : ∀ θ : ℝ, B_min ≤ β xbar θ)
    (hContr : Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ θ : ℝ, |φ θ| < 1)
    (hInv : M + Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ θ : ℝ, |φ θ| ≤ B_min) :
    ∃! u : ℝ →ᵇ ℝ,
      (∀ θ : ℝ, M ≤ β xbar θ + u θ) ∧
      IsInfiniteVolumePseudoEnergy φ β xbar (fun θ ↦ β xbar θ + u θ) :=
  existsUnique_boltzmann_tba (Measure.measurePreserving_neg volume)
    hφ_int hβ_cont hβ_min hContr hInv

private lemma scaling_pseudoEnergy_rate {ψ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} {u_L : ℝ → (ℝ × ℝ) →ᵇ ℝ} {u : ℝ → ℝ →ᵇ ℝ} {Lβ M : ℝ}
    (hK_int : Integrable (fun z : ℝ × ℝ ↦ mixedPartial ψ z.1 z.2))
    (hK_mom : Integrable (fun z : ℝ × ℝ ↦ |z.1| * |mixedPartial ψ z.1 z.2|))
    (hK_proj : ∀ θ : ℝ, (∫ x : ℝ, mixedPartial ψ x θ) = φ θ)
    (hβ_cont : Continuous (Function.uncurry β))
    (hβ_lip : ∀ x₁ x₂ θ : ℝ, |β x₁ θ - β x₂ θ| ≤ Lβ * |x₁ - x₂|)
    (hLβ_nonneg : 0 ≤ Lβ)
    (hc : Real.exp (-M) * (1 / (2 * Real.pi)) *
      ∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2| < 1)
    (huL_bdd : ∀ᶠ L in atTop, ∀ z : ℝ × ℝ, M ≤ β (z.1 / L) z.2 + u_L L z)
    (huL_sol : ∀ᶠ L in atTop,
      IsFiniteVolumePseudoEnergy ψ β L (fun z ↦ β (z.1 / L) z.2 + u_L L z))
    (hu_bdd : ∀ xbar θ : ℝ, M ≤ β xbar θ + u xbar θ)
    (hu_sol : ∀ xbar : ℝ, IsInfiniteVolumePseudoEnergy φ β xbar (fun θ ↦ β xbar θ + u xbar θ)) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, ∀ z : ℝ × ℝ,
      |u_L L z - u (z.1 / L) z.2| ≤ C / L := by
  set K : ℝ × ℝ → ℝ := fun z ↦ mixedPartial ψ z.1 z.2
  set IK : ℝ := ∫ z : ℝ × ℝ, |K z|
  set c : ℝ := Real.exp (-M) * (1 / (2 * Real.pi)) * IK
  have hc_nonneg : 0 ≤ c := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  have hφ_int : Integrable φ := by
    have heq : φ = fun v ↦ ∫ x : ℝ, K (x, v) := funext fun v ↦ (hK_proj v).symm
    rw [heq]; exact hK_int.integral_prod_right
  have hIφ_le : (∫ v : ℝ, |φ v|) ≤ IK := by
    calc (∫ v : ℝ, |φ v|)
        ≤ ∫ v : ℝ, ∫ x : ℝ, |K (x, v)| := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hK_int.norm.integral_prod_right (Filter.Eventually.of_forall fun v ↦ ?_)
          dsimp only; rw [← hK_proj v]; exact abs_integral_le_integral_abs
      _ = IK := by
          have hnorm : Integrable (fun z : ℝ × ℝ ↦ |K z|) (volume.prod volume) := by
            rw [← Measure.volume_eq_prod]; exact hK_int.norm
          simpa [IK, Measure.volume_eq_prod] using
            (MeasureTheory.integral_prod_symm (fun z ↦ |K z|) hnorm).symm
  have hneg1 := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hβ_slice_cont : ∀ xbar : ℝ, Continuous (β xbar) := fun xbar ↦
    hβ_cont.comp (continuous_const.prodMk continuous_id)
  have hu_eq : ∀ xbar w : ℝ, u xbar w =
      - ∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (w - θ') * Real.exp (-(β xbar θ' + u xbar θ')) := by
    intro xbar w
    have h1 := hu_sol xbar w
    rw [infiniteVolumeTBAOperator_def] at h1
    linarith
  have hu_unif_bdd : ∀ xbar w : ℝ, |u xbar w| ≤ c := fun xbar w ↦ by
    rw [hu_eq xbar w, abs_neg]
    exact (abs_integral_kernel_mul_exp_le hneg1 hφ_int (hu_bdd xbar) w).trans
      (mul_le_mul_of_nonneg_left hIφ_le (by positivity))
  have hu_lip : ∀ x₁ x₂ v : ℝ, |u x₁ v - u x₂ v| ≤ (c * Lβ / (1 - c)) * |x₁ - x₂| := by
    intro x₁ x₂ v
    have hpt : ∀ w : ℝ, |u x₁ w - u x₂ w| ≤ c * Lβ * |x₁ - x₂| + c * dist (u x₁) (u x₂) := by
      intro w
      rw [hu_eq x₁ w, hu_eq x₂ w]
      have hsub :
          (-∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (w - θ') *
            Real.exp (-(β x₁ θ' + u x₁ θ'))) -
          (-∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (w - θ') *
            Real.exp (-(β x₂ θ' + u x₂ θ'))) =
          ∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (w - θ') *
            (Real.exp (-(β x₂ θ' + u x₂ θ')) - Real.exp (-(β x₁ θ' + u x₁ θ'))) := by
        have hi1 := (integrable_kernel_mul_exp_gen (f := fun θ' ↦ β x₁ θ' + u x₁ θ')
          (integrable_comp_sub_left hneg1 hφ_int w)
          ((hβ_slice_cont x₁).add (u x₁).continuous) (hu_bdd x₁)).const_mul (1 / (2 * Real.pi))
        have hi2 := (integrable_kernel_mul_exp_gen (f := fun θ' ↦ β x₂ θ' + u x₂ θ')
          (integrable_comp_sub_left hneg1 hφ_int w)
          ((hβ_slice_cont x₂).add (u x₂).continuous) (hu_bdd x₂)).const_mul (1 / (2 * Real.pi))
        have h1' : (∫ θ' : ℝ, 1 / (2 * Real.pi) * φ (w - θ') *
            Real.exp (-(β x₁ θ' + u x₁ θ'))) =
            ∫ θ' : ℝ, 1 / (2 * Real.pi) *
              (φ (w - θ') * Real.exp (-(β x₁ θ' + u x₁ θ'))) :=
          integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ mul_assoc _ _ _)
        have h2' : (∫ θ' : ℝ, 1 / (2 * Real.pi) * φ (w - θ') *
            Real.exp (-(β x₂ θ' + u x₂ θ'))) =
            ∫ θ' : ℝ, 1 / (2 * Real.pi) *
              (φ (w - θ') * Real.exp (-(β x₂ θ' + u x₂ θ'))) :=
          integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ mul_assoc _ _ _)
        rw [h1', h2', neg_sub_neg, ← integral_sub hi2 hi1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_); ring
      rw [hsub]
      have harg_diff : ∀ θ' : ℝ,
          |(β x₂ θ' + u x₂ θ') - (β x₁ θ' + u x₁ θ')| ≤
            Lβ * |x₁ - x₂| + dist (u x₁) (u x₂) := fun θ' ↦ by
        have hsplit : (β x₂ θ' + u x₂ θ') - (β x₁ θ' + u x₁ θ') =
            (β x₂ θ' - β x₁ θ') + (u x₂ θ' - u x₁ θ') := by ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_sub_comm]; exact hβ_lip x₁ x₂ θ'
        · rw [abs_sub_comm, ← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist θ'
      have hint := (abs_integral_kernel_mul_exp_sub_le hneg1
        hφ_int (hu_bdd x₂) (hu_bdd x₁) harg_diff w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hIφ_le (by positivity))
          (add_nonneg (mul_nonneg hLβ_nonneg (abs_nonneg _)) dist_nonneg))
      calc |∫ θ' : ℝ, 1 / (2 * Real.pi) * φ (w - θ') *
              (Real.exp (-(β x₂ θ' + u x₂ θ')) - Real.exp (-(β x₁ θ' + u x₁ θ')))|
          ≤ Real.exp (-M) * (1 / (2 * Real.pi)) * IK *
              (Lβ * |x₁ - x₂| + dist (u x₁) (u x₂)) := hint
        _ = c * Lβ * |x₁ - x₂| + c * dist (u x₁) (u x₂) := by dsimp only [c]; ring
    have hdist : dist (u x₁) (u x₂) ≤ c * Lβ * |x₁ - x₂| + c * dist (u x₁) (u x₂) := by
      rw [BoundedContinuousFunction.dist_le (by positivity)]; exact hpt
    have h2 : dist (u x₁) (u x₂) ≤ (c * Lβ / (1 - c)) * |x₁ - x₂| := by
      rw [div_mul_eq_mul_div, le_div_iff₀' h1c_pos]; linarith
    exact (BoundedContinuousFunction.dist_coe_le_dist v).trans h2
  have hε_lip : ∀ x₁ x₂ v : ℝ,
      |(β x₁ v + u x₁ v) - (β x₂ v + u x₂ v)| ≤ (Lβ / (1 - c)) * |x₁ - x₂| := by
    intro x₁ x₂ v
    have hsplit : (β x₁ v + u x₁ v) - (β x₂ v + u x₂ v) =
        (β x₁ v - β x₂ v) + (u x₁ v - u x₂ v) := by ring
    rw [hsplit]
    calc |(β x₁ v - β x₂ v) + (u x₁ v - u x₂ v)|
        ≤ |β x₁ v - β x₂ v| + |u x₁ v - u x₂ v| := abs_add_le _ _
      _ ≤ Lβ * |x₁ - x₂| + (c * Lβ / (1 - c)) * |x₁ - x₂| :=
          add_le_add (hβ_lip x₁ x₂ v) (hu_lip x₁ x₂ v)
      _ = (Lβ / (1 - c)) * |x₁ - x₂| := by
          field_simp [h1c_pos.ne']; ring
  set C1 : ℝ := (Real.exp (-M) * (Lβ / (1 - c)) * (1 / (2 * Real.pi))) *
    ∫ w : ℝ × ℝ, |w.1| * |K w|
  refine ⟨C1 / (1 - c), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), huL_bdd, huL_sol] with L hL hL_bdd hL_sol
  set D_L : ℝ := sSup (Set.range fun z : ℝ × ℝ ↦ |u_L L z - u (z.1 / L) z.2|)
  have hD_bdd : BddAbove (Set.range fun z : ℝ × ℝ ↦ |u_L L z - u (z.1 / L) z.2|) := by
    refine ⟨‖u_L L‖ + c, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (abs_sub _ _).trans
      (add_le_add (BoundedContinuousFunction.norm_coe_le_norm (u_L L) z)
        (hu_unif_bdd (z.1 / L) z.2))
  have hβ_scaled_cont : Continuous (fun z : ℝ × ℝ ↦ β (z.1 / L) z.2) :=
    hβ_cont.comp ((continuous_fst.div_const L).prodMk continuous_snd)
  have hD_le : D_L ≤ c * D_L + C1 / L := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    dsimp only
    have hL_eq : u_L L z =
        - ∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * K (z - z') *
            Real.exp (-(β (z'.1 / L) z'.2 + u_L L z')) := by
      have hs := hL_sol z
      rw [finiteVolumeTBAOperator_def] at hs
      change β (z.1 / L) z.2 + u_L L z =
        β (z.1 / L) z.2 -
          ∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * K (z - z') *
            Real.exp (-(β (z'.1 / L) z'.2 + u_L L z')) at hs
      linarith
    rw [hL_eq, hu_eq (z.1 / L) z.2]
    have hK_z := integrable_comp_sub_left measurePreserving_neg_prod hK_int z
    have h2d_inf :
        (∫ θ' : ℝ, (1 / (2 * Real.pi)) * φ (z.2 - θ') *
          Real.exp (-(β (z.1 / L) θ' + u (z.1 / L) θ'))) =
        ∫ z' : ℝ × ℝ,
          (1 / (2 * Real.pi)) * K (z - z') *
            Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2)) := by
      have hint2 : Integrable (fun z' : ℝ × ℝ ↦
          (1 / (2 * Real.pi)) * K (z - z') *
            Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2)))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        refine (hK_z.norm.const_mul ((1 / (2 * Real.pi)) * Real.exp (-M))).mono' ?_ ?_
        · exact (hK_z.aestronglyMeasurable.const_mul _).mul
            (Real.continuous_exp.comp
              ((((hβ_slice_cont (z.1 / L)).add (u (z.1 / L)).continuous).comp
                continuous_snd)).neg).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun z' ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg (hu_bdd (z.1 / L) z'.2)))
            (by positivity)).trans_eq (by ring)
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
      have heq_in :
          (fun x' : ℝ ↦ 1 / (2 * Real.pi) * K (z - (x', θ')) *
            Real.exp (-(β (z.1 / L) θ' + (u (z.1 / L)) θ'))) =
          fun x' : ℝ ↦ (1 / (2 * Real.pi) *
            Real.exp (-(β (z.1 / L) θ' + (u (z.1 / L)) θ'))) *
            K (z.1 - x', z.2 - θ') := funext fun x' ↦ by
        change 1 / (2 * Real.pi) * K (z.1 - x', z.2 - θ') *
          Real.exp (-(β (z.1 / L) θ' + (u (z.1 / L)) θ')) = _
        ring
      change _ = ∫ x' : ℝ, 1 / (2 * Real.pi) * K (z - (x', θ')) *
        Real.exp (-(β (z.1 / L) θ' + (u (z.1 / L)) θ'))
      rw [heq_in, integral_const_mul,
        integral_sub_left_eq_self' hneg1 (fun x ↦ K (x, z.2 - θ')) z.1, hK_proj (z.2 - θ')]
      ring
    rw [h2d_inf]
    have heq_sub :
        (-∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * K (z - z') *
          Real.exp (-(β (z'.1 / L) z'.2 + u_L L z'))) -
        (-∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * K (z - z') *
          Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2))) =
        ∫ z' : ℝ × ℝ,
          (1 / (2 * Real.pi)) * K (z - z') *
            (Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2)) -
             Real.exp (-(β (z'.1 / L) z'.2 + u_L L z'))) := by
      have hi1 := (integrable_kernel_mul_exp_gen
        (f := fun z' : ℝ × ℝ ↦ β (z'.1 / L) z'.2 + u_L L z') hK_z
        (hβ_scaled_cont.add (u_L L).continuous) hL_bdd).const_mul (1 / (2 * Real.pi))
      have hi2 := (integrable_kernel_mul_exp_gen
        (f := fun z' : ℝ × ℝ ↦ β (z.1 / L) z'.2 + u (z.1 / L) z'.2) hK_z
        (((hβ_slice_cont (z.1 / L)).add (u (z.1 / L)).continuous).comp continuous_snd)
        (fun z' ↦ hu_bdd (z.1 / L) z'.2)).const_mul (1 / (2 * Real.pi))
      have h1' : (∫ z' : ℝ × ℝ, 1 / (2 * Real.pi) * K (z - z') *
          Real.exp (-(β (z'.1 / L) z'.2 + (u_L L) z'))) =
          ∫ z' : ℝ × ℝ, 1 / (2 * Real.pi) *
            (K (z - z') * Real.exp (-(β (z'.1 / L) z'.2 + (u_L L) z'))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ mul_assoc _ _ _)
      have h2' : (∫ z' : ℝ × ℝ, 1 / (2 * Real.pi) * K (z - z') *
          Real.exp (-(β (z.1 / L) z'.2 + (u (z.1 / L)) z'.2))) =
          ∫ z' : ℝ × ℝ, 1 / (2 * Real.pi) *
            (K (z - z') * Real.exp (-(β (z.1 / L) z'.2 + (u (z.1 / L)) z'.2))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ mul_assoc _ _ _)
      rw [h1', h2', neg_sub_neg, ← integral_sub hi2 hi1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_); ring
    rw [heq_sub]
    have hK_mom_z := integrable_comp_sub_left measurePreserving_neg_prod hK_mom z
    have hdom : Integrable (fun z' : ℝ × ℝ ↦
        |K (z - z')| * ((1 / (2 * Real.pi)) * Real.exp (-M) * D_L) +
        |(z - z').1| * |mixedPartial ψ (z - z').1 (z - z').2| *
          ((1 / (2 * Real.pi)) * Real.exp (-M) * (Lβ / (1 - c)) / L)) :=
      (hK_z.norm.mul_const _).add (hK_mom_z.mul_const _)
    calc |∫ z' : ℝ × ℝ,
            (1 / (2 * Real.pi)) * K (z - z') *
              (Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2)) -
               Real.exp (-(β (z'.1 / L) z'.2 + u_L L z')))|
        ≤ ∫ z' : ℝ × ℝ,
            |(1 / (2 * Real.pi)) * K (z - z') *
              (Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2)) -
               Real.exp (-(β (z'.1 / L) z'.2 + u_L L z')))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z' : ℝ × ℝ,
            (|K (z - z')| * ((1 / (2 * Real.pi)) * Real.exp (-M) * D_L) +
             |(z - z').1| * |mixedPartial ψ (z - z').1 (z - z').2| *
               ((1 / (2 * Real.pi)) * Real.exp (-M) * (Lβ / (1 - c)) / L)) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hdom (Filter.Eventually.of_forall fun z' ↦ ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          have htri :
              |(β (z.1 / L) z'.2 + u (z.1 / L) z'.2) -
               (β (z'.1 / L) z'.2 + u_L L z')| ≤
              |(β (z.1 / L) z'.2 + u (z.1 / L) z'.2) -
               (β (z'.1 / L) z'.2 + u (z'.1 / L) z'.2)| +
              |u_L L z' - u (z'.1 / L) z'.2| := by
            have h1 := abs_sub_le
              (β (z.1 / L) z'.2 + u (z.1 / L) z'.2)
              (β (z'.1 / L) z'.2 + u (z'.1 / L) z'.2)
              (β (z'.1 / L) z'.2 + u_L L z')
            have hcanc :
                (β (z'.1 / L) z'.2 + u (z'.1 / L) z'.2) -
                (β (z'.1 / L) z'.2 + u_L L z') =
                u (z'.1 / L) z'.2 - u_L L z' := by ring
            rw [hcanc, abs_sub_comm (u (z'.1 / L) z'.2) (u_L L z')] at h1
            exact h1
          have hlip' :
              |(β (z.1 / L) z'.2 + u (z.1 / L) z'.2) -
               (β (z'.1 / L) z'.2 + u (z'.1 / L) z'.2)| ≤
              (Lβ / (1 - c)) * (|z.1 - z'.1| / L) := by
            have h1 := hε_lip (z.1 / L) (z'.1 / L) z'.2
            rwa [← sub_div, abs_div, abs_of_pos hL] at h1
          have hcomb :
              |Real.exp (-(β (z.1 / L) z'.2 + u (z.1 / L) z'.2)) -
               Real.exp (-(β (z'.1 / L) z'.2 + u_L L z'))| ≤
              Real.exp (-M) * ((Lβ / (1 - c)) * (|z.1 - z'.1| / L) + D_L) :=
            (abs_exp_neg_sub_le (hu_bdd (z.1 / L) z'.2) (hL_bdd z')).trans
              (mul_le_mul_of_nonneg_left
                (htri.trans (add_le_add hlip' (le_csSup hD_bdd ⟨z', rfl⟩))) (by positivity))
          exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq
            (by change _ = |K (z - z')| * _ + |z.1 - z'.1| * |K (z - z')| * _; ring)
      _ = c * D_L + C1 / L := by
          simp only [← Real.norm_eq_abs] at hK_mom_z ⊢
          rw [integral_add
              (hK_z.norm.mul_const ((1 / (2 * Real.pi)) * Real.exp (-M) * D_L))
              (hK_mom_z.mul_const ((1 / (2 * Real.pi)) * Real.exp (-M) * (Lβ / (1 - c)) / L)),
            integral_mul_const, integral_mul_const,
            integral_sub_left_eq_self' measurePreserving_neg_prod (fun w ↦ ‖K w‖) z,
            integral_sub_left_eq_self' measurePreserving_neg_prod
              (fun w : ℝ × ℝ ↦ ‖w.1‖ * ‖K w‖) z]
          simp only [Real.norm_eq_abs, c, IK, C1]; ring
  have hD_bound : D_L ≤ (C1 / (1 - c)) / L := by
    have hmul := mul_le_mul_of_nonneg_right (show (1 - c) * D_L ≤ C1 / L by linarith) hL.le
    rw [div_mul_cancel₀ _ hL.ne', mul_right_comm] at hmul
    rw [div_div, le_div_iff₀' (mul_pos h1c_pos hL)]; exact hmul
  exact fun z ↦ (le_csSup hD_bdd ⟨z, rfl⟩).trans hD_bound

/-- Infinite-volume scaling limit $\lim_{L \to \infty} \varepsilon_L(L\bar{x}, \theta) =
\varepsilon(\bar{x}, \theta)$ (`main.tex`) with explicit $O(1/L)$ convergence rate. -/
theorem tendsto_finiteVolumePseudoEnergy_scaling {ψ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} {u_L : ℝ → (ℝ × ℝ) →ᵇ ℝ} {u : ℝ → ℝ →ᵇ ℝ} {Lβ M : ℝ}
    (hK_int : Integrable (fun z : ℝ × ℝ ↦ mixedPartial ψ z.1 z.2))
    (hK_mom : Integrable (fun z : ℝ × ℝ ↦ |z.1| * |mixedPartial ψ z.1 z.2|))
    (hK_proj : ∀ θ : ℝ, (∫ x : ℝ, mixedPartial ψ x θ) = φ θ)
    (hβ_cont : Continuous (Function.uncurry β))
    (hβ_lip : ∀ x₁ x₂ θ : ℝ, |β x₁ θ - β x₂ θ| ≤ Lβ * |x₁ - x₂|)
    (hLβ_nonneg : 0 ≤ Lβ)
    (hc : Real.exp (-M) * (1 / (2 * Real.pi)) *
      ∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2| < 1)
    (huL_bdd : ∀ᶠ L in atTop, ∀ z : ℝ × ℝ, M ≤ β (z.1 / L) z.2 + u_L L z)
    (huL_sol : ∀ᶠ L in atTop,
      IsFiniteVolumePseudoEnergy ψ β L (fun z ↦ β (z.1 / L) z.2 + u_L L z))
    (hu_bdd : ∀ xbar θ : ℝ, M ≤ β xbar θ + u xbar θ)
    (hu_sol : ∀ xbar : ℝ, IsInfiniteVolumePseudoEnergy φ β xbar (fun θ ↦ β xbar θ + u xbar θ))
    (xbar θ : ℝ) :
    Tendsto (fun L : ℝ ↦ β ((L * xbar) / L) θ + u_L L (L * xbar, θ)) atTop
      (𝓝 (β xbar θ + u xbar θ)) := by
  obtain ⟨C, hrate⟩ := scaling_pseudoEnergy_rate hK_int hK_mom hK_proj hβ_cont hβ_lip
    hLβ_nonneg hc huL_bdd huL_sol hu_bdd hu_sol
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a := C) tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrate] with L hL hL_rate
  have h1 := hL_rate (L * xbar, θ)
  dsimp only at h1
  rw [mul_div_cancel_left₀ xbar hL.ne'] at h1 ⊢
  simpa only [Real.norm_eq_abs, id_eq, add_sub_add_left_eq_sub] using h1

/-- Infinite-volume limit of the finite-volume free energy density (`main.tex`):
$\lim_{L \to \infty} f_L = -(2\pi)^{-1} \int \mathrm{d}\bar{x}\,\mathrm{d}\theta\,
e^{-\varepsilon(\bar{x}, \theta)}$. -/
theorem tendsto_finiteVolumeFreeEnergyDensity {ψ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} {u_L : ℝ → (ℝ × ℝ) →ᵇ ℝ} {u : ℝ → ℝ →ᵇ ℝ} {Lβ M : ℝ}
    (hK_int : Integrable (fun z : ℝ × ℝ ↦ mixedPartial ψ z.1 z.2))
    (hK_mom : Integrable (fun z : ℝ × ℝ ↦ |z.1| * |mixedPartial ψ z.1 z.2|))
    (hK_proj : ∀ θ : ℝ, (∫ x : ℝ, mixedPartial ψ x θ) = φ θ)
    (hβ_cont : Continuous (Function.uncurry β))
    (hβ_lip : ∀ x₁ x₂ θ : ℝ, |β x₁ θ - β x₂ θ| ≤ Lβ * |x₁ - x₂|)
    (hLβ_nonneg : 0 ≤ Lβ)
    (hβ_exp_int : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-β z.1 z.2)))
    (hc : Real.exp (-M) * (1 / (2 * Real.pi)) *
      ∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2| < 1)
    (huL_bdd : ∀ᶠ L in atTop, ∀ z : ℝ × ℝ, M ≤ β (z.1 / L) z.2 + u_L L z)
    (huL_sol : ∀ᶠ L in atTop,
      IsFiniteVolumePseudoEnergy ψ β L (fun z ↦ β (z.1 / L) z.2 + u_L L z))
    (hu_bdd : ∀ xbar θ : ℝ, M ≤ β xbar θ + u xbar θ)
    (hu_sol : ∀ xbar : ℝ, IsInfiniteVolumePseudoEnergy φ β xbar (fun θ ↦ β xbar θ + u xbar θ)) :
    Tendsto
      (fun L : ℝ ↦ finiteVolumeFreeEnergyDensity L (fun z ↦ β (z.1 / L) z.2 + u_L L z)) atTop
      (𝓝 (-(1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, Real.exp (-(β z.1 z.2 + u z.1 z.2)))) := by
  set K : ℝ × ℝ → ℝ := fun z ↦ mixedPartial ψ z.1 z.2
  set c : ℝ := Real.exp (-M) * (1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, |K z|
  let ε_L : ℝ → ℝ × ℝ → ℝ := fun L z ↦ β (z.1 / L) z.2 + u_L L z
  have hεL_cont : ∀ L : ℝ, Continuous (ε_L L) := fun L ↦
    (hβ_cont.comp ((continuous_fst.div_const L).prodMk continuous_snd)).add (u_L L).continuous
  have hlower : ∀ᶠ L : ℝ in atTop, ∀ z : ℝ × ℝ,
      Real.exp (-ε_L L (L * z.1, z.2)) ≤ Real.exp c * Real.exp (-β z.1 z.2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), huL_bdd, huL_sol] with L hL hL_bdd hL_sol z
    have hsol := hL_sol (L * z.1, z.2)
    rw [finiteVolumeTBAOperator_def] at hsol
    dsimp only at hsol
    rw [mul_div_cancel_left₀ z.1 hL.ne'] at hsol
    have hint_le :
        (∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * K (L * z.1 - z'.1, z.2 - z'.2) *
          Real.exp (-ε_L L z')) ≤ c :=
      (le_abs_self _).trans
        (abs_integral_kernel_mul_exp_le measurePreserving_neg_prod hK_int hL_bdd (L * z.1, z.2))
    have hsol' : β z.1 z.2 + (u_L L) (L * z.1, z.2) =
        β z.1 z.2 - ∫ z' : ℝ × ℝ, (1 / (2 * Real.pi)) * K (L * z.1 - z'.1, z.2 - z'.2) *
          Real.exp (-ε_L L z') := hsol
    have hε_eq : ε_L L (L * z.1, z.2) = β z.1 z.2 + (u_L L) (L * z.1, z.2) := by
      dsimp only [ε_L]; rw [mul_div_cancel_left₀ z.1 hL.ne']
    have hle : -(ε_L L (L * z.1, z.2)) ≤ c - β z.1 z.2 := by linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (by rw [sub_eq_add_neg, Real.exp_add])
  have hint_scaled : ∀ᶠ L : ℝ in atTop,
      Integrable (fun z : ℝ × ℝ ↦ Real.exp (-ε_L L (L * z.1, z.2))) := by
    filter_upwards [hlower] with L hL
    refine (hβ_exp_int.const_mul (Real.exp c)).mono' ?_ ?_
    · exact (Real.continuous_exp.comp
        ((hεL_cont L).comp
          ((continuous_const.mul continuous_fst).prodMk continuous_snd)).neg).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hL z
  have heq : ∀ᶠ L : ℝ in atTop,
      finiteVolumeFreeEnergyDensity L (ε_L L) =
        -(1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, Real.exp (-ε_L L (L * z.1, z.2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hint_scaled] with L hL hintL
    rw [finiteVolumeFreeEnergyDensity_def]
    have hinv_ne : L⁻¹ ≠ 0 := inv_ne_zero hL.ne'
    have hintL_prod :
        Integrable (fun z : ℝ × ℝ ↦ Real.exp (-ε_L L (L * z.1, z.2))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hintL
    have hint_unscaled_1d :
        Integrable (fun x : ℝ ↦ ∫ θ : ℝ, Real.exp (-ε_L L (x, θ))) :=
      (hintL_prod.integral_prod_left.comp_mul_left' hinv_ne).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [mul_inv_cancel_left₀ hL.ne'])
    have hae_unscaled : ∀ᵐ x : ℝ, Integrable (fun θ : ℝ ↦ Real.exp (-ε_L L (x, θ))) := by
      have hsub : ∀ x : ℝ,
          Integrable (fun θ : ℝ ↦ Real.exp (-ε_L L (L * x, θ))) ↔
            Integrable (fun θ : ℝ ↦ Real.exp (-ε_L L (L * (x, θ).1, (x, θ).2))) := fun _ ↦
        Iff.rfl
      have hae_xbar : ∀ᵐ xbar : ℝ, Integrable (fun θ : ℝ ↦ Real.exp (-ε_L L (L * xbar, θ))) :=
        hintL_prod.prod_right_ae.mono fun xbar hx ↦ (hsub xbar).mpr hx
      rw [ae_iff] at hae_xbar ⊢
      have hset : {x : ℝ | ¬Integrable (fun θ : ℝ ↦ Real.exp (-ε_L L (x, θ)))} =
          (fun x : ℝ ↦ L⁻¹ * x) ⁻¹'
            {xbar : ℝ | ¬Integrable (fun θ : ℝ ↦ Real.exp (-ε_L L (L * xbar, θ)))} := by
        ext x; simp [mul_inv_cancel_left₀ hL.ne']
      rw [hset, Real.volume_preimage_mul_left hinv_ne, hae_xbar, mul_zero]
    have hint_unscaled :
        Integrable (fun z : ℝ × ℝ ↦ Real.exp (-ε_L L z)) (volume.prod volume) := by
      refine (MeasureTheory.integrable_prod_iff (f := fun z : ℝ × ℝ ↦ Real.exp (-ε_L L z))
        (Real.continuous_exp.comp (hεL_cont L).neg).aestronglyMeasurable).mpr ?_
      exact ⟨hae_unscaled,
        by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hint_unscaled_1d⟩
    have hprod2 : (∫ z : ℝ × ℝ, Real.exp (-ε_L L z)) =
        L * ∫ z : ℝ × ℝ, Real.exp (-ε_L L (L * z.1, z.2)) := by
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_unscaled,
        MeasureTheory.integral_prod _ hintL_prod,
        MeasureTheory.Measure.integral_comp_mul_left
          (fun x : ℝ ↦ ∫ θ : ℝ, Real.exp (-ε_L L (x, θ))) L,
        abs_inv, abs_of_pos hL, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    rw [hprod2]
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hL.ne', hpi]
  have hlim : Tendsto (fun L : ℝ ↦ ∫ z : ℝ × ℝ, Real.exp (-ε_L L (L * z.1, z.2))) atTop
      (𝓝 (∫ z : ℝ × ℝ, Real.exp (-(β z.1 z.2 + u z.1 z.2)))) := by
    refine Filter.tendsto_of_seq_tendsto fun seq hseq ↦ ?_
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hseq.eventually hlower)
    have htail := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z : ℝ × ℝ ↦ Real.exp c * Real.exp (-β z.1 z.2))
      (fun n ↦ (Real.continuous_exp.comp
        ((hεL_cont (seq (n + L₀))).comp
          ((continuous_const.mul continuous_fst).prodMk continuous_snd)).neg).aestronglyMeasurable)
      (hβ_exp_int.const_mul _)
      (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
        change ‖Real.exp (-ε_L (seq (n + L₀)) (seq (n + L₀) * z.1, z.2))‖ ≤
          Real.exp c * Real.exp (-β z.1 z.2)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hL₀ (n + L₀) (Nat.le_add_left L₀ n) z)
      (Filter.Eventually.of_forall fun z ↦
        Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_finiteVolumePseudoEnergy_scaling hK_int hK_mom hK_proj hβ_cont hβ_lip
            hLβ_nonneg hc huL_bdd huL_sol hu_bdd hu_sol z.1 z.2).comp
            (hseq.comp (tendsto_add_atTop_nat L₀))).neg)
    exact (Filter.tendsto_add_atTop_iff_nat L₀).mp htail
  exact (tendsto_const_nhds.mul hlim).congr' (heq.mono fun _ hL ↦ hL.symm)

/-! ### Confining GGE potential and short-range repulsive TBA witness -/

private lemma hasDerivAt_x_div_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2))
      (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      ((1 / (2 * Real.sqrt (1 + x ^ 2))) * (2 * x)) x :=
    (Real.hasDerivAt_sqrt hpos.ne').comp x h1
  refine ((hasDerivAt_id x).div h2 hsqrt.ne').congr_deriv ?_
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
  dsimp only [id_eq]
  field_simp [hsqrt.ne']
  nlinarith

private lemma integrable_inv_one_add_sq_pow_three_halves :
    Integrable (fun x : ℝ ↦ 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) ∧
    (∫ x : ℝ, 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) = 2 := by
  have hdom : ∀ x : ℝ, ‖1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))‖ ≤ (1 + x ^ 2)⁻¹ := fun x ↦ by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + x ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hpos (le_mul_of_one_le_right hpos.le hsqrt_ge)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) volume := by
    refine (continuous_const.div ?_ fun x ↦ by positivity).aestronglyMeasurable
    exact (continuous_const.add (continuous_pow 2)).mul
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
  have hint : Integrable (fun x : ℝ ↦ 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) :=
    integrable_inv_one_add_sq.mono' hmeas (Filter.Eventually.of_forall hdom)
  have htop : Tendsto (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) atTop (𝓝 1) := by
    have hsqrt_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 / x ^ 2 + 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop (by decide))
      simpa using (hdiv.add (tendsto_const_nhds (x := (1 : ℝ)))).sqrt
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.sqrt (1 / x ^ 2 + 1)) atTop (𝓝 (1 / 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt_lim one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.ne'
    have hrew : 1 + x ^ 2 = x ^ 2 * (1 / x ^ 2 + 1) := by field_simp [hx2.ne']
    rw [hrew, Real.sqrt_mul hx2.le, Real.sqrt_sq hx.le]
    field_simp [hx.ne']
  have hbot : Tendsto (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) atBot (𝓝 (-1)) := by
    have hcomp := (htop.comp tendsto_neg_atBot_atTop).neg
    refine hcomp.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [neg_sq]; ring
  have hval := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hasDerivAt_x_div_sqrt_one_add_sq hint hbot htop
  exact ⟨hint, by linarith⟩

private lemma abs_sqrt_one_add_sq_sub_le (x₁ x₂ : ℝ) :
    |Real.sqrt (1 + x₁ ^ 2) - Real.sqrt (1 + x₂ ^ 2)| ≤ |x₁ - x₂| := by
  have hderiv : ∀ s ∈ Set.Icc (min x₁ x₂) (max x₁ x₂),
      HasDerivWithinAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
        (s / Real.sqrt (1 + s ^ 2)) (Set.Icc (min x₁ x₂) (max x₁ x₂)) s := fun s _ ↦ by
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hsqrt : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    exact (((Real.hasDerivAt_sqrt hpos.ne').comp s h1).congr_deriv
      (by field_simp [hsqrt.ne'])).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (min x₁ x₂) (max x₁ x₂),
      ‖s / Real.sqrt (1 + s ^ 2)‖ ≤ 1 := fun s _ ↦ by
    have hpos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    refine (div_le_one hpos).mpr ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmvt :
      |Real.sqrt (1 + (max x₁ x₂) ^ 2) - Real.sqrt (1 + (min x₁ x₂) ^ 2)| ≤
        1 * |max x₁ x₂ - min x₁ x₂| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (convex_Icc _ _) (Set.left_mem_Icc.mpr inf_le_sup) (Set.right_mem_Icc.mpr inf_le_sup)
  rw [one_mul] at hmvt
  rcases le_total x₁ x₂ with hx | hx
  · rw [min_eq_left hx, max_eq_right hx, abs_sub_comm, abs_sub_comm x₂ x₁] at hmvt; exact hmvt
  · rw [min_eq_right hx, max_eq_left hx] at hmvt; exact hmvt

/-- Joint non-vacuity witness on the confining GGE potential
$\beta(\bar{x}, \theta) = 3 + \sqrt{1 + \bar{x}^2} + \theta^2 / 2$ and repulsive short-range
kernel $\psi(x, \theta) = \frac{x}{\sqrt{1 + x^2}} \arctan(\theta)$, simultaneously instantiating
all hypotheses of `existsUnique_finiteVolumePseudoEnergy`,
`existsUnique_infiniteVolumePseudoEnergy`, `tendsto_finiteVolumePseudoEnergy_scaling`, and
`tendsto_finiteVolumeFreeEnergyDensity`, while proving that the finite-volume free energy density
is strictly negative ($f_L < 0$) for every $L > 0$. -/
theorem confining_finiteVolumeFreeEnergyDensity_witness :
    let ψ : ℝ × ℝ → ℝ := fun z ↦ (z.1 / Real.sqrt (1 + z.1 ^ 2)) * Real.arctan z.2
    let φ : ℝ → ℝ := fun θ ↦ 2 * (1 + θ ^ 2)⁻¹
    let β : ℝ → ℝ → ℝ := fun xbar θ ↦ 3 + Real.sqrt (1 + xbar ^ 2) + θ ^ 2 / 2
    ∃ (u_L : ℝ → (ℝ × ℝ) →ᵇ ℝ) (u : ℝ → ℝ →ᵇ ℝ),
      (∀ L : ℝ, 0 < L →
        (∀ z : ℝ × ℝ, (3 : ℝ) ≤ β (z.1 / L) z.2 + u_L L z) ∧
        IsFiniteVolumePseudoEnergy ψ β L (fun z ↦ β (z.1 / L) z.2 + u_L L z) ∧
        finiteVolumeFreeEnergyDensity L (fun z ↦ β (z.1 / L) z.2 + u_L L z) < 0) ∧
      (∀ xbar : ℝ,
        (∀ θ : ℝ, (3 : ℝ) ≤ β xbar θ + u xbar θ) ∧
        IsInfiniteVolumePseudoEnergy φ β xbar (fun θ ↦ β xbar θ + u xbar θ)) ∧
      (∀ xbar θ : ℝ,
        Tendsto (fun L : ℝ ↦ β ((L * xbar) / L) θ + u_L L (L * xbar, θ)) atTop
          (𝓝 (β xbar θ + u xbar θ))) ∧
      Tendsto
        (fun L : ℝ ↦ finiteVolumeFreeEnergyDensity L (fun z ↦ β (z.1 / L) z.2 + u_L L z)) atTop
        (𝓝 (-(1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, Real.exp (-(β z.1 z.2 + u z.1 z.2)))) := by
  intro ψ φ β
  have hmixed : ∀ x θ : ℝ,
      mixedPartial ψ x θ =
        (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) * (1 + θ ^ 2)⁻¹ := by
    intro x θ
    have hpx : ∀ s v : ℝ, partialX ψ s v =
        (1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) * Real.arctan v := fun s v ↦ by
      rw [partialX_def]
      exact ((hasDerivAt_x_div_sqrt_one_add_sq s).mul_const (Real.arctan v)).deriv
    rw [mixedPartial_def, partialTheta_def]
    have heq : (fun v ↦ Function.uncurry (partialX ψ) (x, v)) =
        fun v ↦ (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) * Real.arctan v :=
      funext fun v ↦ hpx x v
    rw [heq]
    exact (((Real.hasDerivAt_arctan θ).const_mul
      (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))).congr_deriv (by ring)).deriv
  obtain ⟨hx_int, hx_val⟩ := integrable_inv_one_add_sq_pow_three_halves
  have hK_int : Integrable (fun z : ℝ × ℝ ↦ mixedPartial ψ z.1 z.2) := by
    simp_rw [hmixed]; rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod hx_int integrable_inv_one_add_sq
  have hIK : (∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2|) = 2 * Real.pi := by
    simp_rw [hmixed]
    have habs : ∀ z : ℝ × ℝ,
        |(1 / ((1 + z.1 ^ 2) * Real.sqrt (1 + z.1 ^ 2))) * (1 + z.2 ^ 2)⁻¹| =
        (1 / ((1 + z.1 ^ 2) * Real.sqrt (1 + z.1 ^ 2))) * (1 + z.2 ^ 2)⁻¹ :=
      fun z ↦ abs_of_nonneg (by positivity)
    simp_rw [habs]
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul
        (fun x : ℝ ↦ 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))
        (fun θ : ℝ ↦ (1 + θ ^ 2)⁻¹),
      hx_val, integral_univ_inv_one_add_sq]
  have hK_proj : ∀ θ : ℝ, (∫ x : ℝ, mixedPartial ψ x θ) = φ θ := fun θ ↦ by
    simp_rw [hmixed]
    rw [integral_mul_const, hx_val]
  have hK_mom : Integrable (fun z : ℝ × ℝ ↦ |z.1| * |mixedPartial ψ z.1 z.2|) := by
    have hx_mom : Integrable (fun x : ℝ ↦
        |x| * (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))) := by
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ ↦ |x| * (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))) volume := by
        refine continuous_abs.aestronglyMeasurable.mul ?_
        refine (continuous_const.div ?_ fun x ↦ by positivity).aestronglyMeasurable
        exact (continuous_const.add (continuous_pow 2)).mul
          (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
      refine integrable_inv_one_add_sq.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hsqrt : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
      have habs_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have hnonneg : 0 ≤ |x| * (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← one_div]
      calc |x| * (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))
          = (|x| / Real.sqrt (1 + x ^ 2)) * (1 / (1 + x ^ 2)) := by
              field_simp [hpos.ne', hsqrt.ne']
        _ ≤ 1 * (1 / (1 + x ^ 2)) :=
            mul_le_mul_of_nonneg_right ((div_le_one hsqrt).mpr habs_le) (by positivity)
        _ = 1 / (1 + x ^ 2) := one_mul _
    have heq : (fun z : ℝ × ℝ ↦ |z.1| * |mixedPartial ψ z.1 z.2|) =
        fun z : ℝ × ℝ ↦
          (|z.1| * (1 / ((1 + z.1 ^ 2) * Real.sqrt (1 + z.1 ^ 2)))) * (1 + z.2 ^ 2)⁻¹ := by
      ext z
      rw [hmixed]
      have hnn : 0 ≤ (1 / ((1 + z.1 ^ 2) * Real.sqrt (1 + z.1 ^ 2))) * (1 + z.2 ^ 2)⁻¹ := by
        positivity
      rw [abs_of_nonneg hnn, mul_assoc]
    rw [heq, Measure.volume_eq_prod]
    exact Integrable.mul_prod hx_mom integrable_inv_one_add_sq
  have hφ_int : Integrable φ := integrable_inv_one_add_sq.const_mul 2
  have hIφ : (∫ θ : ℝ, |φ θ|) = 2 * Real.pi := by
    have habs : (fun θ : ℝ ↦ |φ θ|) = fun θ : ℝ ↦ 2 * (1 + θ ^ 2)⁻¹ :=
      funext fun θ ↦ abs_of_nonneg (by positivity)
    rw [habs, integral_const_mul, integral_univ_inv_one_add_sq]
  have hexp3_lt : Real.exp (-(3 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpi2_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hContr2 : Real.exp (-(3 : ℝ)) * (1 / (2 * Real.pi)) *
      (∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2|) < 1 := by
    rw [hIK, mul_assoc, one_div_mul_cancel hpi2_ne, mul_one]; exact hexp3_lt
  have hInv2 : (3 : ℝ) + Real.exp (-(3 : ℝ)) * (1 / (2 * Real.pi)) *
      (∫ z : ℝ × ℝ, |mixedPartial ψ z.1 z.2|) ≤ 4 := by
    linarith [hContr2]
  have hContr1 : Real.exp (-(3 : ℝ)) * (1 / (2 * Real.pi)) * (∫ θ : ℝ, |φ θ|) < 1 := by
    rw [hIφ, mul_assoc, one_div_mul_cancel hpi2_ne, mul_one]; exact hexp3_lt
  have hInv1 : (3 : ℝ) + Real.exp (-(3 : ℝ)) * (1 / (2 * Real.pi)) * (∫ θ : ℝ, |φ θ|) ≤ 4 := by
    linarith [hContr1]
  have hβ_cont : Continuous (Function.uncurry β) := by
    have heq : Function.uncurry β =
        fun z : ℝ × ℝ ↦ 3 + Real.sqrt (1 + z.1 ^ 2) + z.2 ^ 2 / 2 := rfl
    rw [heq]
    exact (continuous_const.add
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2)))).add
      ((continuous_snd.pow 2).div_const 2)
  have hβ_min : ∀ xbar θ : ℝ, (4 : ℝ) ≤ β xbar θ := fun xbar θ ↦ by
    have hsqrt : 1 ≤ Real.sqrt (1 + xbar ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg xbar])
    have hsq : 0 ≤ θ ^ 2 / 2 := by positivity
    dsimp only [β]; linarith
  have hβ_lip : ∀ x₁ x₂ θ : ℝ, |β x₁ θ - β x₂ θ| ≤ 1 * |x₁ - x₂| := fun x₁ x₂ θ ↦ by
    dsimp only [β]
    rw [one_mul, show (3 + Real.sqrt (1 + x₁ ^ 2) + θ ^ 2 / 2) -
      (3 + Real.sqrt (1 + x₂ ^ 2) + θ ^ 2 / 2) =
      Real.sqrt (1 + x₁ ^ 2) - Real.sqrt (1 + x₂ ^ 2) by ring]
    exact abs_sqrt_one_add_sq_sub_le x₁ x₂
  have hθ_exp : Integrable (fun θ : ℝ ↦ Real.exp (-(θ ^ 2 / 2))) := by
    simpa [neg_div, div_eq_inv_mul] using integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have hβ_exp_int : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-β z.1 z.2)) := by
    have hx_exp : Integrable (fun xbar : ℝ ↦ Real.exp (-Real.sqrt (1 + xbar ^ 2))) := by
      have hdom := TauCeti.integrable_exp_neg_mul_abs (a := 1) zero_lt_one
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun xbar ↦ ?_)
      · exact (Real.continuous_exp.comp
          (Real.continuous_sqrt.comp
            (continuous_const.add (continuous_pow 2))).neg).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
    have hprod : Integrable (fun z : ℝ × ℝ ↦
        (Real.exp (-3) * Real.exp (-Real.sqrt (1 + z.1 ^ 2))) *
          Real.exp (-(z.2 ^ 2 / 2))) := by
      rw [Measure.volume_eq_prod]
      exact Integrable.mul_prod (hx_exp.const_mul (Real.exp (-3))) hθ_exp
    refine hprod.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [β]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hex_fin : ∀ L : ℝ, ∃ uL : (ℝ × ℝ) →ᵇ ℝ,
      (∀ z : ℝ × ℝ, (3 : ℝ) ≤ β (z.1 / L) z.2 + uL z) ∧
      IsFiniteVolumePseudoEnergy ψ β L (fun z ↦ β (z.1 / L) z.2 + uL z) := fun L ↦ by
    have hsc_cont : Continuous (fun z : ℝ × ℝ ↦ β (z.1 / L) z.2) :=
      hβ_cont.comp ((continuous_fst.div_const L).prodMk continuous_snd)
    exact (existsUnique_finiteVolumePseudoEnergy hK_int hsc_cont
      (fun z ↦ hβ_min (z.1 / L) z.2) hContr2 hInv2).exists
  choose u_L hu_L using hex_fin
  have hex_inf : ∀ xbar : ℝ, ∃ ux : ℝ →ᵇ ℝ,
      (∀ θ : ℝ, (3 : ℝ) ≤ β xbar θ + ux θ) ∧
      IsInfiniteVolumePseudoEnergy φ β xbar (fun θ ↦ β xbar θ + ux θ) := fun xbar ↦
    (existsUnique_infiniteVolumePseudoEnergy hφ_int
      (hβ_cont.comp (continuous_const.prodMk continuous_id))
      (hβ_min xbar) hContr1 hInv1).exists
  choose u hu using hex_inf
  refine ⟨u_L, u, ?_, hu, ?_, ?_⟩
  · intro L hL
    refine ⟨(hu_L L).1, (hu_L L).2, ?_⟩
    let εL : ℝ × ℝ → ℝ := fun z ↦ β (z.1 / L) z.2 + u_L L z
    have hεL_cont : Continuous εL :=
      (hβ_cont.comp ((continuous_fst.div_const L).prodMk continuous_snd)).add (u_L L).continuous
    have hexp_int : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-εL z)) := by
      have hx_L : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt (1 + (x / L) ^ 2))) := by
        have hdom := TauCeti.integrable_exp_neg_mul_abs (a := 1 / L) (by positivity)
        refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact (Real.continuous_exp.comp
            (Real.continuous_sqrt.comp
              (continuous_const.add ((continuous_id.div_const L).pow 2))).neg).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          have h1 : (1 / L) * |x| = |x / L| := by rw [abs_div, abs_of_pos hL]; ring
          rw [h1, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith)
      have hdom2 : Integrable (fun z : ℝ × ℝ ↦
          (Real.exp (‖u_L L‖ - 3) * Real.exp (-Real.sqrt (1 + (z.1 / L) ^ 2))) *
            Real.exp (-(z.2 ^ 2 / 2))) := by
        rw [Measure.volume_eq_prod]
        exact Integrable.mul_prod (hx_L.const_mul _) hθ_exp
      refine hdom2.mono' (Real.continuous_exp.comp hεL_cont.neg).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hnorm : -‖u_L L‖ ≤ u_L L z :=
        neg_le_of_abs_le (BoundedContinuousFunction.norm_coe_le_norm (u_L L) z)
      have hle : -εL z ≤ (‖u_L L‖ - 3) + (-Real.sqrt (1 + (z.1 / L) ^ 2)) + (-(z.2 ^ 2 / 2)) := by
        dsimp only [εL, β]; linarith
      exact (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_add, Real.exp_add])
    have hint_pos : 0 < ∫ z : ℝ × ℝ, Real.exp (-εL z) :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (0, 0))
        (Real.continuous_exp.comp hεL_cont.neg) hexp_int
        (fun z ↦ (Real.exp_pos _).le) (Real.exp_ne_zero _)
    rw [finiteVolumeFreeEnergyDensity_def]
    have hpref : -(1 / (2 * Real.pi * L)) < 0 := neg_neg_of_pos (by positivity)
    exact mul_neg_of_neg_of_pos hpref hint_pos
  · exact tendsto_finiteVolumePseudoEnergy_scaling hK_int hK_mom hK_proj hβ_cont hβ_lip
      zero_le_one hContr2
      (Filter.Eventually.of_forall fun L ↦ (hu_L L).1)
      (Filter.Eventually.of_forall fun L ↦ (hu_L L).2)
      (fun xbar ↦ (hu xbar).1) (fun xbar ↦ (hu xbar).2)
  · exact tendsto_finiteVolumeFreeEnergyDensity hK_int hK_mom hK_proj hβ_cont hβ_lip
      zero_le_one hβ_exp_int hContr2
      (Filter.Eventually.of_forall fun L ↦ (hu_L L).1)
      (Filter.Eventually.of_forall fun L ↦ (hu_L L).2)
      (fun xbar ↦ (hu xbar).1) (fun xbar ↦ (hu xbar).2)

/-! ### Dressed momentum and physical momentum distribution (`main.tex`) -/

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}\theta} p^{\mathrm{Dr}}(\theta) =
2\pi \rho_{\mathrm{s}}(\theta)$ of the dressed momentum (`main.tex`). -/
theorem hasDerivAt_dressedMomentum {φInt φ ρp ρs : ℝ → ℝ} {Cφ : ℝ}
    (hφ_deriv : ∀ θ : ℝ, HasDerivAt φInt (φ θ) θ)
    (hφ_bdd : ∀ θ : ℝ, |φ θ| ≤ Cφ)
    (hρp_int : Integrable ρp)
    (hρs : ∀ θ : ℝ, ρs θ = (1 + ∫ θ' : ℝ, φ (θ - θ') * ρp θ') / (2 * Real.pi))
    (θ₀ : ℝ)
    (hφInt_int : Integrable (fun θ' : ℝ ↦ ρp θ' * φInt (θ₀ - θ'))) :
    HasDerivAt (dressedMomentum φInt ρp) (2 * Real.pi * ρs θ₀) θ₀ := by
  have hCφ_nonneg : 0 ≤ Cφ := (abs_nonneg _).trans (hφ_bdd 0)
  have hφInt_cont : Continuous φInt :=
    continuous_iff_continuousAt.mpr fun u ↦ (hφ_deriv u).continuousAt
  have hφ_meas : Measurable φ := by
    have heq : φ = deriv φInt := funext fun u ↦ (hφ_deriv u).deriv.symm
    rw [heq]; exact measurable_deriv φInt
  have hderiv_meas : AEStronglyMeasurable (fun θ' : ℝ ↦ ρp θ' * φ (θ₀ - θ')) volume :=
    hρp_int.aestronglyMeasurable.mul
      (hφ_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hmeas_F : ∀ θ : ℝ, AEStronglyMeasurable (fun θ' : ℝ ↦ ρp θ' * φInt (θ - θ')) volume :=
    fun θ ↦ hρp_int.aestronglyMeasurable.mul
      (hφInt_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint_deriv : HasDerivAt (fun θ : ℝ ↦ ∫ θ' : ℝ, ρp θ' * φInt (θ - θ'))
      (∫ θ' : ℝ, ρp θ' * φ (θ₀ - θ')) θ₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun θ θ' : ℝ ↦ ρp θ' * φ (θ - θ'))
      (Metric.ball_mem_nhds θ₀ zero_lt_one)
      (Filter.Eventually.of_forall hmeas_F)
      hφInt_int hderiv_meas
      (Filter.Eventually.of_forall fun θ' θ _ ↦ ?_)
      (hρp_int.norm.mul_const Cφ)
      (Filter.Eventually.of_forall fun θ' θ _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hφ_bdd _) (abs_nonneg _)
    · have hsub : HasDerivAt (fun t : ℝ ↦ t - θ') 1 θ := (hasDerivAt_id θ).sub_const θ'
      simpa using ((hφ_deriv (θ - θ')).comp θ hsub).const_mul (ρp θ')
  have htotal : HasDerivAt (dressedMomentum φInt ρp)
      (1 + ∫ θ' : ℝ, ρp θ' * φ (θ₀ - θ')) θ₀ := by
    have heq : dressedMomentum φInt ρp =
        fun θ : ℝ ↦ θ + ∫ θ' : ℝ, ρp θ' * φInt (θ - θ') :=
      funext fun θ ↦ dressedMomentum_def φInt ρp θ
    rw [heq]; exact (hasDerivAt_id θ₀).add hint_deriv
  have hrhs : (1 + ∫ θ' : ℝ, ρp θ' * φ (θ₀ - θ')) = 2 * Real.pi * ρs θ₀ := by
    rw [hρs θ₀]
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hcomm : (∫ θ' : ℝ, ρp θ' * φ (θ₀ - θ')) = ∫ θ' : ℝ, φ (θ₀ - θ') * ρp θ' :=
      integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ mul_comm _ _)
    rw [hcomm]; field_simp [hpi]
  rwa [hrhs] at htotal

/-- Exact expectation identity for the physical momentum distribution
$\rho_{\mathrm{phys}}(p) = n(\theta(p))/(2\pi)$ (`main.tex`):
$\int \mathrm{d}\theta\, g(p^{\mathrm{Dr}}(\theta)) \rho_{\mathrm{p}}(\theta) =
\int \mathrm{d}p\, g(p) \rho_{\mathrm{phys}}(p)$. -/
theorem integral_dressedMomentum_eq_physicalMomentumDensity
    {n ρs ρp pDr θOfP : ℝ → ℝ}
    (hρp : ∀ θ : ℝ, ρp θ = n θ * ρs θ)
    (hρs_nonneg : ∀ θ : ℝ, 0 ≤ ρs θ)
    (hDeriv : ∀ θ : ℝ, HasDerivAt pDr (2 * Real.pi * ρs θ) θ)
    (hLeft : Function.LeftInverse θOfP pDr)
    (hRight : Function.RightInverse θOfP pDr)
    (g : ℝ → ℝ) :
    (∫ θ : ℝ, g (pDr θ) * ρp θ) =
      ∫ p : ℝ, g p * physicalMomentumDensity n θOfP p := by
  have hsurj : pDr '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact hRight.surjective.range_eq
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun θ _ ↦ (hDeriv θ).hasDerivWithinAt) hLeft.injective.injOn
    (fun p ↦ g p * physicalMomentumDensity n θOfP p)
  rw [hsurj, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity) (hρs_nonneg θ)),
    physicalMomentumDensity_def, hLeft θ, hρp θ]
  field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]

end

end Papers.arxiv_2311_06369

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2312_16585.QuantumBGK

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quantum Boltzmann Symmetrization, Conservation Laws, and $H$-Theorem

Physical $\sigma$-representation collision kernels, polar identification of
`MeasureTheory.sphereSurfaceMeasure` with `Measure.toSphere`, measure-preserving particle-exchange
and Carleman–Villani pre-post velocity symmetries on $(\mathbb{R}^D \times \mathbb{R}^D) \times
\mathbb{S}^{D-1}$, the four-term Darrozès–Guiraud weak symmetrization identity for
`quantumBoltzmannOp`, collisional conservation of mass, momentum, and kinetic energy, and the
velocity-integral quantum Boltzmann $H$-theorem with detailed-balance and forward quantum
Maxwellian equilibrium characterizations.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

- Kernels: `IsSigmaCollisionKernel`, `IsSigmaCollisionKernel.neg_neg`,
  `IsSigmaCollisionKernel.smul_radial_swap`, `angularCollisionKernel`,
  `isSigmaCollisionKernel_angularCollisionKernel`, `anisotropicSigmaKernel`,
  `isSigmaCollisionKernel_anisotropicSigmaKernel`, `exists_anisotropic_isSigmaCollisionKernel`,
  `exists_not_isSigmaCollisionKernel`.
- Symmetries: `sphereSurfaceMeasure_eq_map_toSphere`, `map_neg_sphereSurfaceMeasure`,
  `measurePreserving_neg_sphereSurfaceMeasure`, `sigmaPostVel_swap_neg`,
  `sigmaPostVelStar_swap_neg`, `quantumCollisionBracket_swap_neg`, `sigmaCarlemanSwap`,
  `measurePreserving_sigmaCarlemanSwap`, `integrable_comp_sigmaCarlemanSwap`,
  `integral_comp_sigmaCarlemanSwap`, `quantumCollisionBracket_sigmaCarlemanSwap_ae`.
- Symmetrization, conservation & $H$-theorem: `integral_quantumBoltzmannOp_mul_eq`,
  `integral_quantumBoltzmannOp_eq_zero`, `integral_quantumBoltzmannOp_mul_coord_eq_zero`,
  `integral_quantumBoltzmannOp_smul_eq_zero`, `integral_quantumBoltzmannOp_mul_norm_sq_eq_zero`,
  `integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_nonpos`,
  `integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff`,
  `integral_quantumBoltzmannOp_quantumMaxwellian_mul_quantumEntropyVarphi_eq_zero`,
  `integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff_quantumMaxwellian`,
  `quantumBoltzmann_hTheorem_full_eq_zero_iff_nonvacuity`.

## Source correspondence

- `\label{sec:QBGK}` (`article_ansatz.tex`, Section 2): `\label{eq:operator}`, `\label{eq:H-thm}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2312_16585

section SigmaCollisionKernel
variable {D : ℕ}

/-- Physical $\sigma$-representation collision kernel $B : \mathbb{R}^D \times \mathbb{R}^D \to
[0, \infty)$: jointly Borel measurable, pointwise non-negative, and invariant on
$\mathbb{R}^D \times \mathbb{S}^{D-1}$ under transformations preserving $\lVert g \rVert$ and
$\langle g, \sigma \rangle = \lVert g \rVert \cos \omega$. -/
def IsSigmaCollisionKernel (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  Measurable (Function.uncurry B) ∧ (∀ g σ, 0 ≤ B g σ) ∧
    (∀ g₁ g₂ σ₁ σ₂, ‖σ₁‖ = 1 → ‖σ₂‖ = 1 → ‖g₁‖ = ‖g₂‖ →
      inner ℝ g₁ σ₁ = inner ℝ g₂ σ₂ → B g₁ σ₁ = B g₂ σ₂)
/-- Unfolding equivalence for `IsSigmaCollisionKernel`. -/
theorem isSigmaCollisionKernel_def (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsSigmaCollisionKernel B ↔ Measurable (Function.uncurry B) ∧ (∀ g σ, 0 ≤ B g σ) ∧
      (∀ g₁ g₂ σ₁ σ₂, ‖σ₁‖ = 1 → ‖σ₂‖ = 1 → ‖g₁‖ = ‖g₂‖ →
        inner ℝ g₁ σ₁ = inner ℝ g₂ σ₂ → B g₁ σ₁ = B g₂ σ₂) := Iff.rfl
@[simp, grind =]
lemma isSigmaCollisionKernel_iff {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} :
    IsSigmaCollisionKernel B ↔ Measurable (Function.uncurry B) ∧ (∀ g σ, 0 ≤ B g σ) ∧
      (∀ g₁ g₂ σ₁ σ₂, ‖σ₁‖ = 1 → ‖σ₂‖ = 1 → ‖g₁‖ = ‖g₂‖ →
        inner ℝ g₁ σ₁ = inner ℝ g₂ σ₂ → B g₁ σ₁ = B g₂ σ₂) := Iff.rfl

section KernelProps
variable {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
/-- Joint Borel measurability of a $\sigma$-representation collision kernel. -/
theorem IsSigmaCollisionKernel.measurable (hB : IsSigmaCollisionKernel B) :
    Measurable (Function.uncurry B) := hB.1
/-- Pointwise non-negativity of a $\sigma$-representation collision kernel. -/
theorem IsSigmaCollisionKernel.nonneg (hB : IsSigmaCollisionKernel B)
    (g σ : EuclideanSpace ℝ (Fin D)) : 0 ≤ B g σ := hB.2.1 g σ
/-- Speed-and-angle invariance of a $\sigma$-representation collision kernel on
$\mathbb{R}^D \times \mathbb{S}^{D-1}$. -/
theorem IsSigmaCollisionKernel.apply_eq_of_norm_inner_eq (hB : IsSigmaCollisionKernel B)
    {g₁ g₂ σ₁ σ₂ : EuclideanSpace ℝ (Fin D)} (hσ₁ : ‖σ₁‖ = 1) (hσ₂ : ‖σ₂‖ = 1)
    (hg : ‖g₁‖ = ‖g₂‖) (hi : inner ℝ g₁ σ₁ = inner ℝ g₂ σ₂) : B g₁ σ₁ = B g₂ σ₂ :=
  hB.2.2 g₁ g₂ σ₁ σ₂ hσ₁ hσ₂ hg hi
/-- Particle-swap invariance $B(-g, -\sigma) = B(g, \sigma)$ for unit $\lVert \sigma \rVert = 1$. -/
theorem IsSigmaCollisionKernel.neg_neg (hB : IsSigmaCollisionKernel B)
    (g : EuclideanSpace ℝ (Fin D)) {σ : EuclideanSpace ℝ (Fin D)} (hσ : ‖σ‖ = 1) :
    B (-g) (-σ) = B g σ :=
  hB.apply_eq_of_norm_inner_eq ((norm_neg σ).trans hσ) hσ (norm_neg g)
    (by rw [inner_neg_left, inner_neg_right, _root_.neg_neg])
/-- Pre-post direction-swap invariance $B(\lVert g \rVert \sigma, \lVert g \rVert^{-1} g) =
B(g, \sigma)$ for $g \ne 0$ and unit $\lVert \sigma \rVert = 1$. -/
theorem IsSigmaCollisionKernel.smul_radial_swap (hB : IsSigmaCollisionKernel B)
    {g σ : EuclideanSpace ℝ (Fin D)} (hg : g ≠ 0) (hσ : ‖σ‖ = 1) :
    B (‖g‖ • σ) (‖g‖⁻¹ • g) = B g σ := by
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  exact hB.apply_eq_of_norm_inner_eq
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn])
    hσ (by rw [norm_smul, norm_norm, hσ, mul_one])
    (by rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hgn,
      one_mul, real_inner_comm])
end KernelProps

/-- Canonical $\sigma$-representation collision kernel
$B(g, \sigma) = b(\lVert g \rVert, \langle \lVert g \rVert^{-1} g, \sigma \rangle)$ (with cosine $0$
at $g = 0$) associated with $b : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def angularCollisionKernel (b : ℝ → ℝ → ℝ) (g σ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  b ‖g‖ (if g = 0 then 0 else inner ℝ (‖g‖⁻¹ • g) σ)
/-- Unfolding identity for `angularCollisionKernel`. -/
theorem angularCollisionKernel_def (b : ℝ → ℝ → ℝ) (g σ : EuclideanSpace ℝ (Fin D)) :
    angularCollisionKernel b g σ = b ‖g‖ (if g = 0 then 0 else inner ℝ (‖g‖⁻¹ • g) σ) := rfl
@[simp, grind =]
lemma angularCollisionKernel_apply (b : ℝ → ℝ → ℝ) (g σ : EuclideanSpace ℝ (Fin D)) :
    angularCollisionKernel b g σ = b ‖g‖ (if g = 0 then 0 else inner ℝ (‖g‖⁻¹ • g) σ) := rfl

/-- Any jointly Borel measurable rate $b$ non-negative for $r \ge 0$ yields an
`IsSigmaCollisionKernel`. -/
theorem isSigmaCollisionKernel_angularCollisionKernel {b : ℝ → ℝ → ℝ}
    (hb_meas : Measurable (Function.uncurry b)) (hb_nonneg : ∀ r μ, 0 ≤ r → 0 ≤ b r μ) :
    IsSigmaCollisionKernel (angularCollisionKernel (D := D) b) := by
  have hm_cos : Measurable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      if p.1 = 0 then (0 : ℝ) else inner ℝ (‖p.1‖⁻¹ • p.1) p.2) :=
    Measurable.ite (isClosed_singleton.preimage continuous_fst).measurableSet measurable_const
      (continuous_inner.measurable.comp
        ((continuous_fst.norm.measurable.inv.smul measurable_fst).prodMk measurable_snd))
  refine ⟨hb_meas.comp (continuous_fst.norm.measurable.prodMk hm_cos),
    fun g σ ↦ hb_nonneg ‖g‖ _ (norm_nonneg g), fun g₁ g₂ σ₁ σ₂ _ _ hg hi ↦ ?_⟩
  simp only [angularCollisionKernel_apply]
  by_cases hg₁ : g₁ = 0
  · simp [hg₁, norm_eq_zero.mp (hg.symm.trans (norm_eq_zero.mpr hg₁))]
  · have hg₂ : g₂ ≠ 0 := fun h0 ↦ hg₁ (norm_eq_zero.mp (hg.trans (norm_eq_zero.mpr h0)))
    simp only [hg₁, hg₂, ↓reduceIte, real_inner_smul_left, hg, hi]

/-- Concrete anisotropic $\sigma$-representation kernel on $\mathbb{R}^3$ with rate
$b(r, \mu) = (1 + r)(1 + \mu^2)$. -/
noncomputable def anisotropicSigmaKernel (g σ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  angularCollisionKernel (fun r μ ↦ (1 + r) * (1 + μ ^ 2)) g σ
/-- Unfolding identity for `anisotropicSigmaKernel`. -/
theorem anisotropicSigmaKernel_def (g σ : EuclideanSpace ℝ (Fin 3)) :
    anisotropicSigmaKernel g σ = angularCollisionKernel (fun r μ ↦ (1 + r) * (1 + μ ^ 2)) g σ :=
  rfl
@[simp, grind =]
lemma anisotropicSigmaKernel_apply (g σ : EuclideanSpace ℝ (Fin 3)) :
    anisotropicSigmaKernel g σ = angularCollisionKernel (fun r μ ↦ (1 + r) * (1 + μ ^ 2)) g σ :=
  rfl

/-- The concrete anisotropic kernel $b(r, \mu) = (1 + r)(1 + \mu^2)$ on $\mathbb{R}^3$ satisfies
`IsSigmaCollisionKernel`. -/
theorem isSigmaCollisionKernel_anisotropicSigmaKernel :
    IsSigmaCollisionKernel anisotropicSigmaKernel := by
  rw [show anisotropicSigmaKernel =
    angularCollisionKernel (D := 3) (fun r μ ↦ (1 + r) * (1 + μ ^ 2)) from rfl]
  exact isSigmaCollisionKernel_angularCollisionKernel
    (((continuous_const.add continuous_fst).mul
      (continuous_const.add (continuous_snd.pow 2))).measurable) fun _ _ _ ↦ by positivity

/-- Non-vacuity and anisotropy witness on $\mathbb{R}^3$: `anisotropicSigmaKernel` satisfies
`IsSigmaCollisionKernel` while genuinely varying with the scattering angle on $\mathbb{S}^2$. -/
theorem exists_anisotropic_isSigmaCollisionKernel :
    ∃ B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ, IsSigmaCollisionKernel B ∧
      ∃ g σ₁ σ₂ : EuclideanSpace ℝ (Fin 3), ‖σ₁‖ = 1 ∧ ‖σ₂‖ = 1 ∧ B g σ₁ ≠ B g σ₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀; norm_num at he₀
  have h00 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have h01 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  refine ⟨anisotropicSigmaKernel, isSigmaCollisionKernel_anisotropicSigmaKernel,
    e₀, e₀, e₁, he₀, he₁, ?_⟩
  simp only [anisotropicSigmaKernel_apply, angularCollisionKernel_apply, he₀, inv_one, one_smul,
    he₀_ne, ↓reduceIte, h00, h01]; norm_num

/-- Non-tautology witness: $(g, \sigma) \mapsto -1$ fails `IsSigmaCollisionKernel`. -/
theorem exists_not_isSigmaCollisionKernel :
    ∃ B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ, ¬ IsSigmaCollisionKernel B :=
  ⟨fun _ _ ↦ -1, fun h ↦ by linarith [h.nonneg 0 0]⟩
end SigmaCollisionKernel

section SymmetriesAndHTheorem
variable {D : ℕ}
private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev ColTriple (D : ℕ) := (Vec D × Vec D) × Vec D
private noncomputable abbrev colMeas (D : ℕ) : Measure (ColTriple D) :=
  ((volume : Measure (Vec D)).prod volume).prod (sphereSurfaceMeasure D)

/-- Identification of `MeasureTheory.sphereSurfaceMeasure D` with `(volume).toSphere.map (↑)`. -/
theorem sphereSurfaceMeasure_eq_map_toSphere (D : ℕ) :
    sphereSurfaceMeasure D =
      (volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere.map Subtype.val := by
  have hπ : Measurable (fun x : Vec D ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  ext t ht
  rw [sphereSurfaceMeasure_def, smul_apply, smul_eq_mul, Measure.map_apply hπ ht,
    Measure.restrict_apply (hπ ht), puncturedUnitBall_def, ENNReal.ofReal_natCast,
    Measure.map_apply measurable_subtype_coe ht,
    Measure.toSphere_apply' volume (measurable_subtype_coe ht), finrank_euclideanSpace_fin]
  congr 2; ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
    Set.mem_singleton_iff, Subtype.image_preimage_coe, Set.mem_smul, Set.mem_Ioo, Metric.mem_sphere]
  refine ⟨fun ⟨hxt, hlt, hx0⟩ ↦ ?_, ?_⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    exact ⟨‖x‖, ⟨hpos, hlt⟩, ‖x‖⁻¹ • x,
      ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'], hxt⟩,
      by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
  · rintro ⟨r, ⟨hr0, hr1⟩, u, ⟨hu1, hut⟩, rfl⟩
    have hrn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
    exact ⟨by rwa [hrn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul],
      hrn.trans_lt hr1, fun h0 ↦ hr0.ne' (by rw [← hrn, h0, norm_zero])⟩

private lemma map_neg_volume_euc (D : ℕ) : (volume : Measure (Vec D)).map Neg.neg = volume :=
  (LinearIsometryEquiv.neg ℝ (E := Vec D)).measurePreserving.map_eq

/-- Antipodal invariance `(sphereSurfaceMeasure D).map Neg.neg = sphereSurfaceMeasure D`. -/
theorem map_neg_sphereSurfaceMeasure (D : ℕ) :
    (sphereSurfaceMeasure D).map Neg.neg = sphereSurfaceMeasure D := by
  have hπ : Measurable (fun x : Vec D ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  have hcomm : (Neg.neg ∘ fun x : Vec D ↦ ‖x‖⁻¹ • x) = (fun x : Vec D ↦ ‖x‖⁻¹ • x) ∘ Neg.neg := by
    ext x i; simp [norm_neg, smul_neg]
  have hrest : (volume.restrict (puncturedUnitBall D)).map Neg.neg =
      volume.restrict (puncturedUnitBall D) := by
    ext s hs
    have hpre_inter : Neg.neg ⁻¹' s ∩ puncturedUnitBall D =
        Neg.neg ⁻¹' (s ∩ puncturedUnitBall D) := by ext x; simp [mem_puncturedUnitBall]
    have hmP : MeasurableSet (puncturedUnitBall D) := by
      rw [puncturedUnitBall_def]; exact (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs, hpre_inter, ← Measure.map_apply measurable_neg (hs.inter hmP),
      map_neg_volume_euc D]
  rw [sphereSurfaceMeasure_def, Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_map measurable_neg hπ, hcomm, ← Measure.map_map hπ measurable_neg, hrest]

/-- The antipodal map $\sigma \mapsto -\sigma$ preserves `sphereSurfaceMeasure D`. -/
theorem measurePreserving_neg_sphereSurfaceMeasure (D : ℕ) :
    MeasurePreserving Neg.neg (sphereSurfaceMeasure D) (sphereSurfaceMeasure D) :=
  ⟨measurable_neg, map_neg_sphereSurfaceMeasure D⟩

/-- Under $(v, v_*, \sigma) \mapsto (v_*, v, -\sigma)$, `sigmaPostVel` becomes
`sigmaPostVelStar`. -/
theorem sigmaPostVel_swap_neg (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVel vStar v (-σ) = sigmaPostVelStar v vStar σ := by
  ext i; simp only [sigmaPostVel_def, sigmaPostVelStar_def, norm_sub_rev vStar v, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring

/-- Under $(v, v_*, \sigma) \mapsto (v_*, v, -\sigma)$, `sigmaPostVelStar` becomes
`sigmaPostVel`. -/
theorem sigmaPostVelStar_swap_neg (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVelStar vStar v (-σ) = sigmaPostVel v vStar σ := by
  ext i; simp only [sigmaPostVelStar_def, sigmaPostVel_def, norm_sub_rev vStar v, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring

/-- Particle-swap invariance of `quantumCollisionBracket` under $(v, v_*, \sigma) \mapsto
(v_*, v, -\sigma)$. -/
theorem quantumCollisionBracket_swap_neg (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    quantumCollisionBracket θ₀ f vStar v (-σ) = quantumCollisionBracket θ₀ f v vStar σ := by
  rw [quantumCollisionBracket_def, quantumCollisionBracket_def, sigmaPostVel_swap_neg,
    sigmaPostVelStar_swap_neg]; ring

private noncomputable def cmRelHomeomorph (D : ℕ) : (Vec D × Vec D) ≃ₜ (Vec D × Vec D) where
  toFun p := ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2)
  invFun p := (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2)
  left_inv p := by ext i <;> simp <;> ring
  right_inv p := by ext i <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private lemma cmRelHomeomorph_apply (p : Vec D × Vec D) :
    cmRelHomeomorph D p = ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2) := rfl
private lemma cmRelHomeomorph_symm_apply (p : Vec D × Vec D) :
    (cmRelHomeomorph D).symm p = (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2) := rfl

private lemma measurePreserving_cmRelHomeomorph (D : ℕ) :
    MeasurePreserving (cmRelHomeomorph D) (volume.prod volume) (volume.prod volume) := by
  have hsub : ∀ v : Vec D, Measure.map (fun w : Vec D ↦ v - w) volume = volume := fun v ↦ by
    have heq : (fun w : Vec D ↦ v - w) = (· + v) ∘ Neg.neg := by
      ext w; simp [sub_eq_add_neg, add_comm]
    rw [heq, ← Measure.map_map (measurable_add_const v) measurable_neg, map_neg_volume_euc D,
      map_add_right_eq_self]
  have hs₁ : MeasurePreserving (fun p : Vec D × Vec D ↦ (p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (measurable_fst.sub measurable_snd)
      (Filter.Eventually.of_forall hsub)
  have hs₂_swap : MeasurePreserving (fun p : Vec D × Vec D ↦ (p.1, p.2 - (1 / 2 : ℝ) • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.sub (measurable_fst.const_smul (1 / 2 : ℝ)))
      (Filter.Eventually.of_forall fun g ↦ map_sub_right_eq_self volume ((1 / 2 : ℝ) • g))
  have hs₂ := Measure.measurePreserving_swap.comp (hs₂_swap.comp Measure.measurePreserving_swap)
  have hcomp : ((fun p : Vec D × Vec D ↦ (p.1 - (1 / 2 : ℝ) • p.2, p.2)) ∘
      fun p : Vec D × Vec D ↦ (p.1, p.1 - p.2)) = cmRelHomeomorph D := by
    funext ⟨v, vStar⟩; exact Prod.ext (by ext i; simp [cmRelHomeomorph_apply]; ring) rfl
  rw [← hcomp]; exact hs₂.comp hs₁

private lemma measurePreserving_radialDirSwap (D : ℕ) :
    MeasurePreserving (fun p : Vec D × Vec D ↦ (‖p.1‖ • p.2, ‖p.1‖⁻¹ • p.1))
      (volume.prod (sphereSurfaceMeasure D)) (volume.prod (sphereSurfaceMeasure D)) := by
  have hR_meas : Measurable (fun p : Vec D × Vec D ↦ (‖p.1‖ • p.2, ‖p.1‖⁻¹ • p.1)) :=
    (continuous_fst.norm.measurable.smul measurable_snd).prodMk
      (continuous_fst.norm.measurable.inv.smul measurable_fst)
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have h0 : sphereSurfaceMeasure 0 = 0 := by rw [sphereSurfaceMeasure_def]; simp
    refine ⟨hR_meas, ?_⟩; rw [h0, Measure.prod_zero, Measure.map_zero]
  · have : Nontrivial (Vec D) := ⟨⟨EuclideanSpace.single ⟨0, hD⟩ 1, 0, fun h ↦ by
      have h1 := congr_arg (fun w : Vec D ↦ w ⟨0, hD⟩) h; simp at h1⟩⟩
    let μU : Measure ({0}ᶜ : Set (Vec D)) := (volume : Measure (Vec D)).comap Subtype.val
    let μS : Measure (Metric.sphere (0 : Vec D) 1) := (volume : Measure (Vec D)).toSphere
    let μR : Measure (Set.Ioi (0 : ℝ)) := Measure.volumeIoiPow (Module.finrank ℝ (Vec D) - 1)
    let ι : ({0}ᶜ : Set (Vec D)) × Metric.sphere (0 : Vec D) 1 → Vec D × Vec D :=
      Prod.map Subtype.val Subtype.val
    have hι_meas : Measurable ι := measurable_subtype_coe.prodMap measurable_subtype_coe
    have hmap_U : μU.map Subtype.val = (volume : Measure (Vec D)) := by
      ext A hA; rw [Measure.map_apply measurable_subtype_coe hA,
        comap_subtype_coe_apply (measurableSet_singleton (0 : Vec D)).compl,
        Subtype.image_preimage_coe, Set.inter_comm, ← Set.sdiff_eq,
        measure_sdiff_null (measure_singleton (0 : Vec D))]
    have hν_eq : (volume : Measure (Vec D)).prod (sphereSurfaceMeasure D) = (μU.prod μS).map ι := by
      rw [← Measure.map_prod_map μU μS measurable_subtype_coe measurable_subtype_coe, hmap_U,
        sphereSurfaceMeasure_eq_map_toSphere D]
    let e := (homeomorphUnitSphereProd (Vec D)).toMeasurableEquiv
    have he_mp : MeasurePreserving e μU (μS.prod μR) :=
      (volume : Measure (Vec D)).measurePreserving_homeomorphUnitSphereProd
    let sw : (Metric.sphere (0 : Vec D) 1 × Set.Ioi (0 : ℝ)) × Metric.sphere (0 : Vec D) 1 →
        (Metric.sphere (0 : Vec D) 1 × Set.Ioi (0 : ℝ)) × Metric.sphere (0 : Vec D) 1 :=
      fun p ↦ ((p.2, p.1.2), p.1.1)
    have hsw_mp : MeasurePreserving sw ((μS.prod μR).prod μS) ((μS.prod μR).prod μS) := by
      change MeasurePreserving (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ Prod.swap)
        ((μS.prod μR).prod μS) ((μS.prod μR).prod μS)
      exact ((measurePreserving_prodAssoc μS μR μS).symm MeasurableEquiv.prodAssoc).comp
        (((MeasurePreserving.id μS).prod Measure.measurePreserving_swap).comp
          Measure.measurePreserving_swap)
    let Ψ := Prod.map e.symm id ∘ sw ∘ Prod.map e id
    have hΨ_meas : Measurable Ψ := (e.symm.measurable.prodMap measurable_id).comp
      (hsw_mp.measurable.comp (e.measurable.prodMap measurable_id))
    have hΨ_map : (μU.prod μS).map Ψ = μU.prod μS := by
      dsimp only [Ψ]
      rw [← Measure.map_map (e.symm.measurable.prodMap measurable_id)
            (hsw_mp.measurable.comp (e.measurable.prodMap measurable_id)),
        ← Measure.map_map hsw_mp.measurable (e.measurable.prodMap measurable_id),
        ← Measure.map_prod_map μU μS e.measurable measurable_id, he_mp.map_eq, Measure.map_id,
        hsw_mp.map_eq, ← Measure.map_prod_map (μS.prod μR) μS e.symm.measurable measurable_id,
        (he_mp.symm e).map_eq, Measure.map_id]
    have hcomm : ((fun p : Vec D × Vec D ↦ (‖p.1‖ • p.2, ‖p.1‖⁻¹ • p.1)) ∘ ι) = ι ∘ Ψ := by
      funext ⟨⟨g, hg⟩, ⟨σ, hσ⟩⟩; refine Prod.ext ?_ ?_ <;>
        simp only [Function.comp_apply, ι, Ψ, sw, e, Prod.map_apply, id_eq,
          Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe,
          homeomorphUnitSphereProd_symm_apply_coe, homeomorphUnitSphereProd_apply_snd_coe,
          homeomorphUnitSphereProd_apply_fst_coe]
    refine ⟨hR_meas, ?_⟩
    rw [hν_eq, Measure.map_map hR_meas hι_meas, hcomm, ← Measure.map_map hι_meas hΨ_meas, hΨ_map]

/-- Carleman–Villani $\sigma$-representation pre-post collision map
$(v, v_*, \sigma) \mapsto (v', v_*', \lVert v - v_* \rVert^{-1} (v - v_*))$. -/
noncomputable def sigmaCarlemanSwap
    (q : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × EuclideanSpace ℝ (Fin D)) :
    (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × EuclideanSpace ℝ (Fin D) :=
  ((sigmaPostVel q.1.1 q.1.2 q.2, sigmaPostVelStar q.1.1 q.1.2 q.2),
    ‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2))
/-- Unfolding identity for `sigmaCarlemanSwap`. -/
theorem sigmaCarlemanSwap_def
    (q : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × EuclideanSpace ℝ (Fin D)) :
    sigmaCarlemanSwap q = ((sigmaPostVel q.1.1 q.1.2 q.2, sigmaPostVelStar q.1.1 q.1.2 q.2),
      ‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)) := rfl
@[simp, grind =]
lemma sigmaCarlemanSwap_apply
    (q : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × EuclideanSpace ℝ (Fin D)) :
    sigmaCarlemanSwap q = ((sigmaPostVel q.1.1 q.1.2 q.2, sigmaPostVelStar q.1.1 q.1.2 q.2),
      ‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)) := rfl

/-- The Carleman–Villani pre-post velocity map `sigmaCarlemanSwap` preserves
`(volume.prod volume).prod (sphereSurfaceMeasure D)` in every velocity dimension $D$. -/
theorem measurePreserving_sigmaCarlemanSwap (D : ℕ) :
    MeasurePreserving (sigmaCarlemanSwap (D := D))
      ((volume.prod volume).prod (sphereSurfaceMeasure D))
      ((volume.prod volume).prod (sphereSurfaceMeasure D)) := by
  let μV : Measure (Vec D) := volume
  let e_cm := (cmRelHomeomorph D).toMeasurableEquiv
  have hcm_mp : MeasurePreserving e_cm (μV.prod μV) (μV.prod μV) :=
    measurePreserving_cmRelHomeomorph D
  have hassoc := measurePreserving_prodAssoc μV μV (sphereSurfaceMeasure D)
  have hcomp_mp := ((hcm_mp.symm e_cm).prod (MeasurePreserving.id (sphereSurfaceMeasure D))).comp
    ((hassoc.symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μV).prod (measurePreserving_radialDirSwap D)).comp
        (hassoc.comp (hcm_mp.prod (MeasurePreserving.id (sphereSurfaceMeasure D))))))
  have hfun_eq : (Prod.map e_cm.symm id ∘ MeasurableEquiv.prodAssoc.symm ∘
      Prod.map id (fun p : Vec D × Vec D ↦ (‖p.1‖ • p.2, ‖p.1‖⁻¹ • p.1)) ∘
      MeasurableEquiv.prodAssoc ∘ Prod.map e_cm id) = sigmaCarlemanSwap (D := D) := by
    funext ⟨⟨v, vStar⟩, σ⟩; refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ext i <;>
      (simp only [Function.comp_apply, Prod.map_apply, id_eq, e_cm,
        Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe,
        MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply,
        MeasurableEquiv.symm_mk, Equiv.prodAssoc_symm_apply, cmRelHomeomorph_apply,
        cmRelHomeomorph_symm_apply, sigmaCarlemanSwap_apply, sigmaPostVel_apply,
        sigmaPostVelStar_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; ring)
  rwa [hfun_eq] at hcomp_mp

private lemma integrable_comp_of_measurePreserving {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {τ : α → α} (hmp : MeasurePreserving τ μ μ)
    {K : α → F} (hK : Integrable K μ) : Integrable (fun q ↦ K (τ q)) μ := by
  have hK_map : Integrable K (μ.map τ) := by rwa [hmp.map_eq]
  exact (integrable_map_measure hK_map.aestronglyMeasurable hmp.measurable.aemeasurable).mp hK_map
private lemma integral_comp_of_measurePreserving {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {τ : α → α}
    (hmp : MeasurePreserving τ μ μ) {K : α → F} (hK : Integrable K μ) :
    (∫ q, K (τ q) ∂μ) = ∫ q, K q ∂μ := by
  have hK_map : Integrable K (μ.map τ) := by rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hK_map.aestronglyMeasurable, hmp.map_eq]

/-- Preservation of Bochner integrability under precomposition with `sigmaCarlemanSwap`. -/
theorem integrable_comp_sigmaCarlemanSwap {F : Type*} [NormedAddCommGroup F]
    {K : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × EuclideanSpace ℝ (Fin D) → F}
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    Integrable (fun q ↦ K (sigmaCarlemanSwap q))
      ((volume.prod volume).prod (sphereSurfaceMeasure D)) :=
  integrable_comp_of_measurePreserving (measurePreserving_sigmaCarlemanSwap D) hK

/-- Invariance of Bochner integrals under `sigmaCarlemanSwap`. -/
theorem integral_comp_sigmaCarlemanSwap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) × EuclideanSpace ℝ (Fin D) → F}
    (hK : Integrable K ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ q, K (sigmaCarlemanSwap q) ∂((volume.prod volume).prod (sphereSurfaceMeasure D))) =
      ∫ q, K q ∂((volume.prod volume).prod (sphereSurfaceMeasure D)) :=
  integral_comp_of_measurePreserving (measurePreserving_sigmaCarlemanSwap D) hK

private lemma ae_ne_and_norm_eq_one (D : ℕ) :
    ∀ᵐ q : ColTriple D ∂colMeas D, q.1.1 ≠ q.1.2 ∧ ‖q.2‖ = 1 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hs0 : sphereSurfaceMeasure 0 = 0 := by rw [sphereSurfaceMeasure_def]; simp
    have h0 : colMeas 0 = 0 := by simp [colMeas, hs0, Measure.prod_zero]
    rw [h0]; simp
  · have : Nontrivial (Vec D) := ⟨⟨EuclideanSpace.single ⟨0, hD⟩ 1, 0, fun h ↦ by
      have h1 := congr_arg (fun w : Vec D ↦ w ⟨0, hD⟩) h; simp at h1⟩⟩
    have h0_ae : ∀ᵐ g : Vec D ∂volume, g ≠ 0 := by rw [ae_iff]; simp
    let μV : Measure (Vec D) := volume
    have hqmp₁ : QuasiMeasurePreserving Prod.fst (colMeas D) (μV.prod μV) :=
      Measure.quasiMeasurePreserving_fst
    have hqmp₂ : QuasiMeasurePreserving Prod.snd (μV.prod μV) μV :=
      Measure.quasiMeasurePreserving_snd
    have hqmp := hqmp₂.comp
      ((measurePreserving_cmRelHomeomorph D).quasiMeasurePreserving.comp hqmp₁)
    have hqmp_sph : QuasiMeasurePreserving Prod.snd (colMeas D) (sphereSurfaceMeasure D) :=
      Measure.quasiMeasurePreserving_snd
    filter_upwards [hqmp.ae h0_ae, hqmp_sph.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := D))]
      with q hq hσ using ⟨sub_ne_zero.mp hq, hσ⟩

private lemma sigmaPostVel_carleman_involutive {v vStar σ : Vec D} (hv : v ≠ vStar)
    (hσ : ‖σ‖ = 1) :
    sigmaPostVel (sigmaPostVel v vStar σ) (sigmaPostVelStar v vStar σ)
        (‖v - vStar‖⁻¹ • (v - vStar)) = v ∧
      sigmaPostVelStar (sigmaPostVel v vStar σ) (sigmaPostVelStar v vStar σ)
        (‖v - vStar‖⁻¹ • (v - vStar)) = vStar := by
  have hgn : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  refine ⟨?_, ?_⟩ <;> [rw [sigmaPostVel_def]; rw [sigmaPostVelStar_def]] <;>
    (rw [sigmaPostVel_add_sigmaPostVelStar, norm_sigmaPostVel_sub_sigmaPostVelStar v vStar hσ,
      smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hgn]; ext i; simp; ring)

/-- Almost everywhere on `(volume.prod volume).prod (sphereSurfaceMeasure D)`, `sigmaCarlemanSwap`
negates `quantumCollisionBracket θ₀ f`. -/
theorem quantumCollisionBracket_sigmaCarlemanSwap_ae (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure D)),
      quantumCollisionBracket θ₀ f (sigmaCarlemanSwap q).1.1 (sigmaCarlemanSwap q).1.2
          (sigmaCarlemanSwap q).2 = -quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 := by
  filter_upwards [ae_ne_and_norm_eq_one D] with q ⟨hv, hσ⟩
  obtain ⟨hp1, hp2⟩ := sigmaPostVel_carleman_involutive hv hσ
  simp only [sigmaCarlemanSwap_apply, quantumCollisionBracket_def, hp1, hp2]; ring

private noncomputable def fourTermSymIntegrand (θ₀ : ℝ) (B : Vec D → Vec D → ℝ)
    (f ψ : Vec D → ℝ) (q : ColTriple D) : ℝ :=
  B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 *
    (ψ q.1.1 + ψ q.1.2 - ψ (sigmaPostVel q.1.1 q.1.2 q.2) - ψ (sigmaPostVelStar q.1.1 q.1.2 q.2))

private lemma integrable_and_integral_quantumBoltzmannFourTerm {θ₀ : ℝ}
    {B : Vec D → Vec D → ℝ} (hB : IsSigmaCollisionKernel B) {f ψ : Vec D → ℝ}
    (hint : Integrable (fun q : ColTriple D ↦
      B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * ψ q.1.1) (colMeas D)) :
    Integrable (fourTermSymIntegrand θ₀ B f ψ) (colMeas D) ∧
      (∫ v, quantumBoltzmannOp θ₀ B f v * ψ v) =
        (1 / 4 : ℝ) * ∫ q, fourTermSymIntegrand θ₀ B f ψ q ∂colMeas D := by
  let K : ColTriple D → ℝ :=
    fun q ↦ B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * ψ q.1.1
  let τ₁ : ColTriple D → ColTriple D := fun q ↦ ((q.1.2, q.1.1), -q.2)
  have hτ₁_mp : MeasurePreserving τ₁ (colMeas D) (colMeas D) :=
    Measure.measurePreserving_swap.prod (measurePreserving_neg_sphereSurfaceMeasure D)
  have hK₂ : Integrable (fun q ↦ K (τ₁ q)) (colMeas D) :=
    integrable_comp_of_measurePreserving hτ₁_mp hint
  have hK₂_int : (∫ q, K (τ₁ q) ∂colMeas D) = ∫ q, K q ∂colMeas D :=
    integral_comp_of_measurePreserving hτ₁_mp hint
  have hK₃ : Integrable (fun q ↦ K (sigmaCarlemanSwap q)) (colMeas D) :=
    integrable_comp_sigmaCarlemanSwap hint
  have hK₄ : Integrable (fun q ↦ K (τ₁ (sigmaCarlemanSwap q))) (colMeas D) :=
    integrable_comp_sigmaCarlemanSwap hK₂
  have hae : (fun q ↦ (K q + K (τ₁ q)) + (K (sigmaCarlemanSwap q) + K (τ₁ (sigmaCarlemanSwap q))))
      =ᵐ[colMeas D] fourTermSymIntegrand θ₀ B f ψ := by
    filter_upwards [ae_ne_and_norm_eq_one D] with q ⟨hv, hσ⟩
    obtain ⟨hp1, hp2⟩ := sigmaPostVel_carleman_involutive hv hσ
    have hgn : ‖q.1.1 - q.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
    have hσ' : ‖‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn]
    have hB_carl : B (sigmaPostVel q.1.1 q.1.2 q.2 - sigmaPostVelStar q.1.1 q.1.2 q.2)
        (‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)) = B (q.1.1 - q.1.2) q.2 := by
      rw [sigmaPostVel_sub_sigmaPostVelStar, hB.smul_radial_swap (sub_ne_zero.mpr hv) hσ]
    have hbr_carl : quantumCollisionBracket θ₀ f (sigmaPostVel q.1.1 q.1.2 q.2)
        (sigmaPostVelStar q.1.1 q.1.2 q.2) (‖q.1.1 - q.1.2‖⁻¹ • (q.1.1 - q.1.2)) =
          -quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 := by
      rw [quantumCollisionBracket_def, quantumCollisionBracket_def, hp1, hp2]; ring
    dsimp only [K, fourTermSymIntegrand, τ₁, sigmaCarlemanSwap_apply]
    rw [← neg_sub q.1.1 q.1.2, hB.neg_neg _ hσ, quantumCollisionBracket_swap_neg,
      ← neg_sub (sigmaPostVel q.1.1 q.1.2 q.2) (sigmaPostVelStar q.1.1 q.1.2 q.2),
      hB.neg_neg _ hσ', hB_carl, hbr_carl,
      (quantumCollisionBracket_swap_neg _ _ _ _ _).trans hbr_carl]; ring
  have h12 : Integrable (fun q ↦ K q + K (τ₁ q)) (colMeas D) := hint.add hK₂
  have h34 : Integrable (fun q ↦ K (sigmaCarlemanSwap q) + K (τ₁ (sigmaCarlemanSwap q)))
      (colMeas D) := hK₃.add hK₄
  have hS_int : Integrable (fourTermSymIntegrand θ₀ B f ψ) (colMeas D) := (h12.add h34).congr hae
  have hS_val : (∫ q, fourTermSymIntegrand θ₀ B f ψ q ∂colMeas D) = 4 * ∫ q, K q ∂colMeas D := by
    rw [← integral_congr_ae hae, integral_add h12 h34, integral_add hint hK₂, integral_add hK₃ hK₄,
      hK₂_int, integral_comp_sigmaCarlemanSwap hint,
      (integral_comp_sigmaCarlemanSwap hK₂).trans hK₂_int]; ring
  have hLHS : (∫ q, K q ∂colMeas D) = ∫ v, quantumBoltzmannOp θ₀ B f v * ψ v := by
    rw [integral_prod _ hint, integral_prod _ hint.integral_prod_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [K]; rw [quantumBoltzmannOp_def, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ integral_mul_const (ψ v) _)
  exact ⟨hS_int, by rw [← hLHS, hS_val]; ring⟩

/-- Four-term Darrozès–Guiraud weak symmetrization identity for `quantumBoltzmannOp` in the
$\sigma$-representation: for any `IsSigmaCollisionKernel B` and jointly integrable collision
integrand, $\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v) \psi(v) \, \mathrm{d}v =
\frac{1}{4} \iint_{\mathbb{R}^{2D}} \int_{\mathbb{S}^{D-1}} B(v - v_*, \sigma)
\mathcal{C}_{\theta_0}[f](v, v_*, \sigma) (\psi(v) + \psi(v_*) - \psi(v') - \psi(v_*')) \,
\mathrm{d}\sigma \, \mathrm{d}(v, v_*)$. -/
theorem integral_quantumBoltzmannOp_mul_eq {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hint : Integrable (fun q ↦
      B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * ψ q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v * ψ v) =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D),
        ∫ σ, B (p.1 - p.2) σ * quantumCollisionBracket θ₀ f p.1 p.2 σ *
          (ψ p.1 + ψ p.2 - ψ (sigmaPostVel p.1 p.2 σ) - ψ (sigmaPostVelStar p.1 p.2 σ))
          ∂sphereSurfaceMeasure D := by
  obtain ⟨hS_int, hval⟩ := integrable_and_integral_quantumBoltzmannFourTerm hB hint
  rw [hval, Measure.volume_eq_prod, integral_prod _ hS_int]; rfl

/-- Collisional conservation of total mass
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v) \, \mathrm{d}v = 0$ for `quantumBoltzmannOp`. -/
theorem integral_quantumBoltzmannOp_eq_zero {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hint : Integrable (fun q ↦
      B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v) = 0 := by
  have hint1 : Integrable (fun q : ColTriple D ↦
      B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * (1 : ℝ))
      (colMeas D) := by simpa only [mul_one] using hint
  simpa only [mul_one, add_sub_cancel_right, sub_self, mul_zero, integral_zero] using
    integral_quantumBoltzmannOp_mul_eq hB (ψ := fun _ ↦ 1) hint1

/-- Coordinatewise collisional conservation of momentum
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v) v_i \, \mathrm{d}v = 0$ for $i \in
\mathrm{Fin}\, D$. -/
theorem integral_quantumBoltzmannOp_mul_coord_eq_zero {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (i : Fin D)
    (hint : Integrable (fun q ↦
      B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * q.1.1 i)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v * v i) = 0 := by
  rw [integral_quantumBoltzmannOp_mul_eq hB (ψ := fun v ↦ v i) hint]
  have hzero : ∀ (p : Vec D × Vec D) (σ : Vec D),
      p.1 i + p.2 i - sigmaPostVel p.1 p.2 σ i - sigmaPostVelStar p.1 p.2 σ i = 0 := fun p σ ↦ by
    have hsum := congr_arg (· i) (sigmaPostVel_add_sigmaPostVelStar p.1 p.2 σ)
    simp only [PiLp.add_apply] at hsum; linarith
  simp_rw [hzero, mul_zero, integral_zero, mul_zero]

/-- Vector collisional conservation of total momentum
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v) v \, \mathrm{d}v = 0$ for
`quantumBoltzmannOp`. -/
theorem integral_quantumBoltzmannOp_smul_eq_zero {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hint : Integrable (fun q ↦
      (B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2) • q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v • v) = 0 := by
  have hG_int : Integrable (fun v ↦ quantumBoltzmannOp θ₀ B f v • v) volume := by
    refine hint.integral_prod_left.integral_prod_left.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [quantumBoltzmannOp_def, ← integral_smul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ integral_smul_const _ v)
  ext i; let L : Vec D →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ v, quantumBoltzmannOp θ₀ B f v • v) = 0
  rw [← L.integral_comp_comm hG_int]
  exact integral_quantumBoltzmannOp_mul_coord_eq_zero hB i (L.integrable_comp hint)

/-- Collisional conservation of total kinetic energy
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v) \lVert v \rVert^2 \, \mathrm{d}v = 0$ for
`quantumBoltzmannOp`. -/
theorem integral_quantumBoltzmannOp_mul_norm_sq_eq_zero {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hint : Integrable (fun q ↦
      B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * ‖q.1.1‖ ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v * ‖v‖ ^ 2) = 0 := by
  rw [integral_quantumBoltzmannOp_mul_eq hB (ψ := fun v ↦ ‖v‖ ^ 2) hint]
  have hinner : ∀ p : Vec D × Vec D,
      (∫ σ, B (p.1 - p.2) σ * quantumCollisionBracket θ₀ f p.1 p.2 σ *
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 -
          ‖sigmaPostVel p.1 p.2 σ‖ ^ 2 - ‖sigmaPostVelStar p.1 p.2 σ‖ ^ 2)
        ∂sphereSurfaceMeasure D) = 0 := fun p ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := D)] with σ hσ
    have hdiff : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 -
        ‖sigmaPostVel p.1 p.2 σ‖ ^ 2 - ‖sigmaPostVelStar p.1 p.2 σ‖ ^ 2 = 0 := by
      linarith [norm_sq_sigmaPostVel_add_norm_sq p.1 p.2 hσ]
    rw [hdiff, mul_zero]; rfl
  simp_rw [hinner, integral_zero, mul_zero]

private lemma entropyFourTermIntegrand_nonpos {θ₀ : ℝ} {B : Vec D → Vec D → ℝ}
    (hB : IsSigmaCollisionKernel B) {f : Vec D → ℝ} (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (q : ColTriple D) : fourTermSymIntegrand θ₀ B f (quantumEntropyVarphi θ₀ f) q ≤ 0 := by
  dsimp only [fourTermSymIntegrand]; rw [mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (hB.nonneg _ _)
    (quantumCollisionBracket_mul_quantumEntropyVarphi_fourTerm_nonpos θ₀
      (hadm q.1.1).1 (hadm q.1.1).2 (hadm q.1.2).1 (hadm q.1.2).2
      (hadm (sigmaPostVel q.1.1 q.1.2 q.2)).1 (hadm (sigmaPostVel q.1.1 q.1.2 q.2)).2
      (hadm (sigmaPostVelStar q.1.1 q.1.2 q.2)).1 (hadm (sigmaPostVelStar q.1.1 q.1.2 q.2)).2)

/-- Velocity-integral quantum Boltzmann $H$-theorem: for any `IsSigmaCollisionKernel B` and
strictly admissible distribution $f$ ($f(v) > 0$ and $1 - \theta_0 f(v) > 0$ everywhere),
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v) \varphi(v) \, \mathrm{d}v \le 0$. -/
theorem integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_nonpos {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hint : Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 *
      quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * quantumEntropyVarphi θ₀ f q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v * quantumEntropyVarphi θ₀ f v) ≤ 0 := by
  obtain ⟨_, hval⟩ := integrable_and_integral_quantumBoltzmannFourTerm hB hint
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (integral_nonpos (entropyFourTermIntegrand_nonpos hB hadm))

/-- Detailed-balance equality characterization for the quantum Boltzmann $H$-theorem: for any
`IsSigmaCollisionKernel B` and strictly admissible distribution $f$, entropy dissipation vanishes
if and only if `quantumCollisionBracket θ₀ f` vanishes almost everywhere on
$\{B(v - v_*, \sigma) > 0\}$. -/
theorem integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff {θ₀ : ℝ}
    {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hB : IsSigmaCollisionKernel B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hint : Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 *
      quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * quantumEntropyVarphi θ₀ f q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v * quantumEntropyVarphi θ₀ f v) = 0 ↔
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure D)),
        0 < B (q.1.1 - q.1.2) q.2 → quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 = 0 := by
  obtain ⟨hS_int, hval⟩ := integrable_and_integral_quantumBoltzmannFourTerm hB hint
  have hnegS_nn : ∀ q : ColTriple D,
      0 ≤ -fourTermSymIntegrand θ₀ B f (quantumEntropyVarphi θ₀ f) q := fun q ↦
    neg_nonneg.mpr (entropyFourTermIntegrand_nonpos hB hadm q)
  rw [hval, mul_eq_zero, or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0), ← neg_eq_zero,
    ← integral_neg, integral_eq_zero_iff_of_nonneg hnegS_nn hS_int.neg]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Pi.neg_apply, fourTermSymIntegrand]
  simp only [Pi.zero_apply, neg_eq_zero, mul_assoc, mul_eq_zero,
    quantumCollisionBracket_mul_quantumEntropyVarphi_fourTerm_eq_zero_iff θ₀
      (hadm q.1.1).1 (hadm q.1.1).2 (hadm q.1.2).1 (hadm q.1.2).2
      (hadm (sigmaPostVel q.1.1 q.1.2 q.2)).1 (hadm (sigmaPostVel q.1.1 q.1.2 q.2)).2
      (hadm (sigmaPostVelStar q.1.1 q.1.2 q.2)).1 (hadm (sigmaPostVelStar q.1.1 q.1.2 q.2)).2]
  exact ⟨fun h hpos ↦ h.resolve_left hpos.ne', fun h ↦
    (eq_or_lt_of_le (hB.nonneg _ _)).elim (fun h0 ↦ Or.inl h0.symm) (fun hpos ↦ Or.inr (h hpos))⟩

/-- Equilibrium vanishing of quantum Boltzmann entropy production: for $z > 0$, $T > 0$, and
$z^{-1} + \theta_0 > 0$, $\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[\mathcal{M}_q](v)
\varphi_{\mathcal{M}_q}(v) \, \mathrm{d}v = 0$. -/
theorem integral_quantumBoltzmannOp_quantumMaxwellian_mul_quantumEntropyVarphi_eq_zero
    {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀)
    (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (u : EuclideanSpace ℝ (Fin D)) :
    (∫ v, quantumBoltzmannOp θ₀ B (quantumMaxwellian z u T θ₀) v *
      quantumEntropyVarphi θ₀ (quantumMaxwellian z u T θ₀) v) = 0 := by
  simp_rw [quantumBoltzmannOp_quantumMaxwellian hz hT hθz B u, zero_mul, integral_zero]

private lemma sphereSurfaceMeasure_open_pos {D : ℕ} (hD : 1 ≤ D) {σ₀ : Vec D} (hσ : ‖σ₀‖ = 1)
    {U : Set (Vec D)} (hU : IsOpen U) (hmem : σ₀ ∈ U) : 0 < sphereSurfaceMeasure D U := by
  let π : Vec D → Vec D := fun x ↦ ‖x‖⁻¹ • x
  have hπ_meas : Measurable π := continuous_norm.measurable.inv.smul measurable_id
  have hP_open : IsOpen (puncturedUnitBall D) := by
    rw [puncturedUnitBall_def]; exact Metric.isOpen_ball.sdiff isClosed_singleton
  let V : Set (Vec D) := π ⁻¹' U ∩ puncturedUnitBall D
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxP⟩
    have hx0 : x ≠ 0 := (mem_puncturedUnitBall.mp hxP).2
    have hcont : ContinuousAt π x :=
      ((continuousAt_inv₀ (norm_ne_zero_iff.mpr hx0)).comp continuous_norm.continuousAt).smul
        continuousAt_id
    exact Filter.inter_mem (hcont.preimage_mem_nhds (hU.mem_nhds hxU)) (hP_open.mem_nhds hxP)
  have hV_ne : V.Nonempty := by
    let x₀ : Vec D := (1 / 2 : ℝ) • σ₀
    have hx₀_norm : ‖x₀‖ = 1 / 2 := by simp [x₀, norm_smul, hσ]
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx₀_norm; norm_num at hx₀_norm
    have hx₀_P : x₀ ∈ puncturedUnitBall D := mem_puncturedUnitBall.mpr ⟨by linarith, hx₀_ne⟩
    have hπx₀ : π x₀ = σ₀ := by
      dsimp [π, x₀]; rw [hx₀_norm, smul_smul]; norm_num
    exact ⟨x₀, by rwa [Set.mem_preimage, hπx₀], hx₀_P⟩
  have hvol_pos : 0 < volume V := hV_open.measure_pos volume hV_ne
  rw [sphereSurfaceMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply hπ_meas hU.measurableSet, Measure.restrict_apply' hP_open.measurableSet]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hD)).ne' hvol_pos.ne'

private lemma quantumCollisionBracket_eq_zero_of_ae (hD : 1 ≤ D) {θ₀ : ℝ}
    {B : Vec D → Vec D → ℝ} (hB_pos : ∀ᵐ q ∂colMeas D, 0 < B (q.1.1 - q.1.2) q.2)
    {f : Vec D → ℝ} (hf_cont : Continuous f)
    (hbr_ae : ∀ᵐ q ∂colMeas D, 0 < B (q.1.1 - q.1.2) q.2 →
      quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 = 0)
    (v vStar : Vec D) {σ : Vec D} (hσ : ‖σ‖ = 1) :
    quantumCollisionBracket θ₀ f v vStar σ = 0 := by
  by_contra hne
  have hae0 : ∀ᵐ q ∂colMeas D, quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 = 0 := by
    filter_upwards [hB_pos, hbr_ae] with q h1 h2 using h2 h1
  have hnull : colMeas D
      {q : ColTriple D | quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 ≠ 0} = 0 := ae_iff.mp hae0
  have hsp1 : Continuous (fun q : ColTriple D ↦ sigmaPostVel q.1.1 q.1.2 q.2) := by
    simp_rw [sigmaPostVel_def]; fun_prop
  have hsp2 : Continuous (fun q : ColTriple D ↦ sigmaPostVelStar q.1.1 q.1.2 q.2) := by
    simp_rw [sigmaPostVelStar_def]; fun_prop
  have hf1 : Continuous (fun q : ColTriple D ↦ f q.1.1) :=
    hf_cont.comp (continuous_fst.comp continuous_fst)
  have hf2 : Continuous (fun q : ColTriple D ↦ f q.1.2) :=
    hf_cont.comp (continuous_snd.comp continuous_fst)
  have hbr_cont : Continuous (fun q : ColTriple D ↦
      quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2) := by
    simp_rw [quantumCollisionBracket_def]
    exact (((((hf_cont.comp hsp1).mul (hf_cont.comp hsp2)).mul
      (continuous_const.sub (continuous_const.mul hf1))).mul
      (continuous_const.sub (continuous_const.mul hf2))).sub
      ((((hf1.mul hf2).mul
        (continuous_const.sub (continuous_const.mul (hf_cont.comp hsp1)))).mul
        (continuous_const.sub (continuous_const.mul (hf_cont.comp hsp2))))))
  let W : Set (ColTriple D) :=
    {q : ColTriple D | quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 ≠ 0}
  have hW_open : IsOpen W := isClosed_singleton.isOpen_compl.preimage hbr_cont
  have hW_nhds : W ∈ nhds ((v, vStar), σ) := hW_open.mem_nhds hne
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hW_nhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU₁
  obtain ⟨U₁₁, hU₁₁, U₁₂, hU₁₂, hU₁_sub⟩ := hU₁
  obtain ⟨V₁₁, hV₁₁_sub, hV₁₁_open, hv_mem⟩ := mem_nhds_iff.mp hU₁₁
  obtain ⟨V₁₂, hV₁₂_sub, hV₁₂_open, hvStar_mem⟩ := mem_nhds_iff.mp hU₁₂
  obtain ⟨V₂, hV₂_sub, hV₂_open, hσ_mem⟩ := mem_nhds_iff.mp hU₂
  have hprod_sub : (V₁₁ ×ˢ V₁₂) ×ˢ V₂ ⊆ W := fun q ⟨⟨hq1, hq2⟩, hq3⟩ ↦
    hU_sub ⟨hU₁_sub ⟨hV₁₁_sub hq1, hV₁₂_sub hq2⟩, hV₂_sub hq3⟩
  have hpos11 : 0 < volume V₁₁ := hV₁₁_open.measure_pos volume ⟨v, hv_mem⟩
  have hpos12 : 0 < volume V₁₂ := hV₁₂_open.measure_pos volume ⟨vStar, hvStar_mem⟩
  have hpos2 : 0 < sphereSurfaceMeasure D V₂ :=
    sphereSurfaceMeasure_open_pos hD hσ hV₂_open hσ_mem
  have hpos_prod : 0 < colMeas D ((V₁₁ ×ˢ V₁₂) ×ˢ V₂) := by
    dsimp only [colMeas]
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (ENNReal.mul_pos hpos11.ne' hpos12.ne').ne' hpos2.ne'
  exact hpos_prod.not_ge ((measure_mono hprod_sub).trans_eq hnull)

private lemma quantumEntropyVarphi_collision_eq_of_bracket_eq_zero {θ₀ : ℝ}
    {f : Vec D → ℝ} (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    {v vStar σ : Vec D} (hbr : quantumCollisionBracket θ₀ f v vStar σ = 0) :
    quantumEntropyVarphi θ₀ f v + quantumEntropyVarphi θ₀ f vStar =
      quantumEntropyVarphi θ₀ f (sigmaPostVel v vStar σ) +
        quantumEntropyVarphi θ₀ f (sigmaPostVelStar v vStar σ) := by
  let v' := sigmaPostVel v vStar σ
  let vStar' := sigmaPostVelStar v vStar σ
  obtain ⟨ha, haθ⟩ := hadm v
  obtain ⟨hb, hbθ⟩ := hadm vStar
  obtain ⟨hc, hcθ⟩ := hadm v'
  obtain ⟨hd, hdθ⟩ := hadm vStar'
  let P : ℝ := (1 - θ₀ * f v) * (1 - θ₀ * f vStar) * (1 - θ₀ * f v') * (1 - θ₀ * f vStar')
  let A : ℝ := (f v' / (1 - θ₀ * f v')) * (f vStar' / (1 - θ₀ * f vStar'))
  let B₀ : ℝ := (f v / (1 - θ₀ * f v)) * (f vStar / (1 - θ₀ * f vStar))
  have hP_pos : 0 < P := mul_pos (mul_pos (mul_pos haθ hbθ) hcθ) hdθ
  have hfact : quantumCollisionBracket θ₀ f v vStar σ = P * (A - B₀) := by
    rw [quantumCollisionBracket_def]
    dsimp only [P, A, B₀, v', vStar']
    calc f v' * f vStar' * (1 - θ₀ * f v) * (1 - θ₀ * f vStar) -
          f v * f vStar * (1 - θ₀ * f v') * (1 - θ₀ * f vStar')
        = (1 - θ₀ * f v) * (1 - θ₀ * f vStar) * ((1 - θ₀ * f v') * (f v' / (1 - θ₀ * f v'))) *
            ((1 - θ₀ * f vStar') * (f vStar' / (1 - θ₀ * f vStar'))) -
          ((1 - θ₀ * f v) * (f v / (1 - θ₀ * f v))) *
            ((1 - θ₀ * f vStar) * (f vStar / (1 - θ₀ * f vStar))) *
            (1 - θ₀ * f v') * (1 - θ₀ * f vStar') := by
          rw [mul_div_cancel₀ _ hcθ.ne', mul_div_cancel₀ _ hdθ.ne',
            mul_div_cancel₀ _ haθ.ne', mul_div_cancel₀ _ hbθ.ne']; ring
      _ = P * (A - B₀) := by dsimp only [P, A, B₀]; ring
  have hAB : A = B₀ := by
    rw [hfact, mul_eq_zero, or_iff_right hP_pos.ne', sub_eq_zero] at hbr
    exact hbr
  have hlog := congr_arg Real.log hAB
  simp only [A, B₀, Real.log_mul (div_pos hc hcθ).ne' (div_pos hd hdθ).ne',
    Real.log_mul (div_pos ha haθ).ne' (div_pos hb hbθ).ne'] at hlog
  simp only [quantumEntropyVarphi_def]
  exact hlog.symm

private lemma prepost_invariant_of_collision_invariant {ψ : Vec D → ℝ}
    (hcol : ∀ v vStar σ : Vec D, ‖σ‖ = 1 →
      ψ v + ψ vStar = ψ (sigmaPostVel v vStar σ) + ψ (sigmaPostVelStar v vStar σ))
    {v₁ v₂ w₁ w₂ : Vec D} (hsum : v₁ + v₂ = w₁ + w₂)
    (hsq : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) :
    ψ v₁ + ψ v₂ = ψ w₁ + ψ w₂ := by
  have hpara : ∀ x y : Vec D, 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) = ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 :=
    fun x y ↦ by rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hdiff_sq : ‖v₁ - v₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    have h1 := hpara v₁ v₂
    have h2 := hpara w₁ w₂
    rw [hsum, hsq] at h1
    linarith
  have hdiff : ‖v₁ - v₂‖ = ‖w₁ - w₂‖ := by
    nlinarith [norm_nonneg (v₁ - v₂), norm_nonneg (w₁ - w₂)]
  by_cases hw : w₁ = w₂
  · have hv : v₁ = v₂ :=
      sub_eq_zero.mp (norm_eq_zero.mp (by rw [hdiff, hw, sub_self, norm_zero]))
    have hv₁ : v₁ = w₁ := by
      ext i
      have hs := congr_arg (· i) hsum
      have hvi := congr_arg (· i) hv
      have hwi := congr_arg (· i) hw
      simp only [PiLp.add_apply] at hs
      linarith
    rw [← hv, ← hw, hv₁]
  · have hwn : ‖w₁ - w₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
    let σ : Vec D := ‖w₁ - w₂‖⁻¹ • (w₁ - w₂)
    have hσ : ‖σ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
    have hp1 : sigmaPostVel v₁ v₂ σ = w₁ := by
      rw [sigmaPostVel_def, hsum, hdiff]
      dsimp only [σ]
      rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hwn, one_div]
      ext i; simp; ring
    have hp2 : sigmaPostVelStar v₁ v₂ σ = w₂ := by
      rw [sigmaPostVelStar_def, hsum, hdiff]
      dsimp only [σ]
      rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hwn, one_div]
      ext i; simp; ring
    simpa only [hp1, hp2] using hcol v₁ v₂ σ hσ

private lemma orthog_add_of_prepost {g : Vec D → ℝ} (hg0 : g 0 = 0)
    (hinv : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 → g v₁ + g v₂ = g w₁ + g w₂)
    (x y : Vec D) (hxy : inner ℝ x y = 0) : g (x + y) = g x + g y := by
  have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖x + y‖ ^ 2 + ‖(0 : Vec D)‖ ^ 2 := by
    rw [norm_add_sq_real, hxy, norm_zero]; ring
  have h := hinv x y (x + y) 0 (add_zero (x + y)).symm hsq
  rw [hg0, add_zero] at h
  exact h.symm

private lemma sum_basis_of_orthog_add {g : Vec D → ℝ} (hg0 : g 0 = 0)
    (horth : ∀ x y : Vec D, inner ℝ x y = 0 → g (x + y) = g x + g y) (v : Vec D) :
    g v = ∑ i : Fin D, g ((v i) • EuclideanSpace.single i 1) := by
  classical
  let e : Fin D → Vec D := fun i ↦ EuclideanSpace.single i 1
  have hfin : ∀ s : Finset (Fin D),
      g (∑ i ∈ s, (v i) • e i) = ∑ i ∈ s, g ((v i) • e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hg0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hinner : inner ℝ ((v a) • e a) (∑ i ∈ s, (v i) • e i) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
        rw [real_inner_smul_left, real_inner_smul_right]
        have he : inner ℝ (e a) (e i) = 0 := by
          simp [e, EuclideanSpace.inner_single_left, hne]
        rw [he, mul_zero, mul_zero]
      rw [horth _ _ hinner, ih]
  have hv : v = ∑ i : Fin D, (v i) • e i := by
    ext k; simp [e, Pi.single_apply]
  conv_lhs => rw [hv]
  exact hfin Finset.univ

private def addMonoidHomOfAddNonnegOfNeg (k : ℝ → ℝ)
    (hneg : ∀ x : ℝ, k (-x) = -k x)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → k (x + y) = k x + k y) : ℝ →+ ℝ where
  toFun := k
  map_zero' := by have h0 := hneg 0; rw [neg_zero] at h0; linarith
  map_add' x y := by
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · exact hadd x y hx hy
    · rcases le_or_gt 0 (x + y) with hxy | hxy
      · have h := hadd (x + y) (-y) hxy (neg_pos.mpr hy).le
        rw [add_neg_cancel_right, hneg] at h; linarith
      · have h := hadd x (-(x + y)) hx (neg_pos.mpr hxy).le
        rw [show x + -(x + y) = -y by ring, hneg, hneg] at h; linarith
    · rcases le_or_gt 0 (x + y) with hxy | hxy
      · have h := hadd (x + y) (-x) hxy (neg_pos.mpr hx).le
        rw [show x + y + -x = y by ring, hneg] at h; linarith
      · have h := hadd y (-(x + y)) hy (neg_pos.mpr hxy).le
        rw [show y + -(x + y) = -x by ring, hneg, hneg] at h; linarith
    · have h := hadd (-x) (-y) (neg_pos.mpr hx).le (neg_pos.mpr hy).le
      rw [show -x + -y = -(x + y) by ring, hneg, hneg, hneg] at h; linarith

private lemma even_collisional_invariant_eq (hD : 2 ≤ D) {g : Vec D → ℝ} (hg0 : g 0 = 0)
    (hg_cont : Continuous g) (hg_even : ∀ v, g (-v) = g v)
    (hg_inv : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 → g v₁ + g v₂ = g w₁ + g w₂) :
    ∃ c : ℝ, ∀ v : Vec D, g v = c * ‖v‖ ^ 2 := by
  have horth : ∀ x y : Vec D, inner ℝ x y = 0 → g (x + y) = g x + g y :=
    orthog_add_of_prepost hg0 hg_inv
  let e : Fin D → Vec D := fun i ↦ EuclideanSpace.single i 1
  have he_norm : ∀ i : Fin D, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have hnorm_smul_sq : ∀ (i : Fin D) (x : ℝ), ‖x • e i‖ ^ 2 = x ^ 2 := fun i x ↦ by
    rw [norm_smul, he_norm i, mul_one, Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i j : Fin D, ∀ x : ℝ, g (x • e i) = g (x • e j) := fun i j x ↦ by
    have hsum : x • e i + (-(x • e i)) = x • e j + (-(x • e j)) := by simp
    have hsq : ‖x • e i‖ ^ 2 + ‖-(x • e i)‖ ^ 2 = ‖x • e j‖ ^ 2 + ‖-(x • e j)‖ ^ 2 := by
      simp only [norm_neg, hnorm_smul_sq]
    have h := hg_inv _ _ _ _ hsum hsq
    rw [hg_even, hg_even] at h
    linarith
  let i₀ : Fin D := ⟨0, by omega⟩
  let i₁ : Fin D := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let h : ℝ → ℝ := fun x ↦ g (x • e i₀)
  have h_cont : Continuous h := hg_cont.comp (continuous_id.smul continuous_const)
  have h_even : ∀ x : ℝ, h (-x) = h x := fun x ↦ by
    dsimp only [h]; rw [neg_smul, hg_even]
  have h_orth : inner ℝ (e i₀) (e i₁) = 0 := by simp [e, EuclideanSpace.inner_single_left, hi01]
  have h_pyth : ∀ a b : ℝ, h (Real.sqrt (a ^ 2 + b ^ 2)) = h a + h b := fun a b ↦ by
    let u : Vec D := a • e i₀ + b • e i₁
    let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hinner : inner ℝ (a • e i₀) (b • e i₁) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, h_orth, mul_zero, mul_zero]
    have hu_sq : ‖u‖ ^ 2 = r ^ 2 := by
      dsimp only [u, r]
      rw [norm_add_sq_real, hinner, hnorm_smul_sq, hnorm_smul_sq, Real.sq_sqrt (by positivity)]
      ring
    have hsum : u + (-u) = r • e i₀ + (-(r • e i₀)) := by simp
    have hsq : ‖u‖ ^ 2 + ‖-u‖ ^ 2 = ‖r • e i₀‖ ^ 2 + ‖-(r • e i₀)‖ ^ 2 := by
      simp only [norm_neg, hnorm_smul_sq, hu_sq]
    have h1 := hg_inv _ _ _ _ hsum hsq
    rw [hg_even, hg_even] at h1
    have hu_eq : g u = h r := by linarith
    have hu_add : g u = g (a • e i₀) + g (b • e i₁) := horth _ _ hinner
    rw [hu_add, hcoord i₁ i₀ b] at hu_eq
    exact hu_eq.symm
  let Hfun : ℝ → ℝ := fun t ↦ if 0 ≤ t then h (Real.sqrt t) else -h (Real.sqrt (-t))
  have hHneg : ∀ t : ℝ, Hfun (-t) = -Hfun t := fun t ↦ by
    dsimp only [Hfun]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hnt : 0 ≤ -t := by linarith
      have hnt' : ¬ 0 ≤ t := by linarith
      simp [hnt, hnt']
    · simp [h, hg0]
    · have hnt : ¬ 0 ≤ -t := by linarith
      have ht' : 0 ≤ t := by linarith
      simp [hnt, ht']
  have hHadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Hfun (x + y) = Hfun x + Hfun y := fun x y hx hy ↦ by
    dsimp only [Hfun]
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    simp only [hxy, hx, hy, ↓reduceIte]
    have hsq : (Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2 = x + y := by
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hpy := h_pyth (Real.sqrt x) (Real.sqrt y)
    rwa [hsq] at hpy
  let H : ℝ →+ ℝ := addMonoidHomOfAddNonnegOfNeg Hfun hHneg hHadd
  have hHcont : Continuous H := by
    change Continuous (fun t : ℝ ↦ if 0 ≤ t then h (Real.sqrt t) else -h (Real.sqrt (-t)))
    exact Continuous.if_le (h_cont.comp Real.continuous_sqrt)
      (h_cont.comp (Real.continuous_sqrt.comp continuous_neg)).neg
      continuous_const continuous_id fun x hx ↦ by
        rw [← hx, neg_zero, Real.sqrt_zero]; dsimp only [h]; simp [hg0]
  let c : ℝ := H 1
  have hHlin : ∀ t : ℝ, H t = c * t := fun t ↦ Real.eq_mul_one_of_continuous hHcont t
  refine ⟨c, fun v ↦ ?_⟩
  have hsingle : ∀ (i : Fin D) (x : ℝ), g (x • e i) = c * x ^ 2 := fun i x ↦ by
    rw [hcoord i i₀ x]
    have hxa : h x = h |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, h_even]
    change h x = c * x ^ 2
    rw [hxa, ← Real.sqrt_sq_eq_abs x]
    have hHx : H (x ^ 2) = h (Real.sqrt (x ^ 2)) := by
      change Hfun (x ^ 2) = _; dsimp only [Hfun]
      exact ite_eq_left_iff.mpr fun hsq ↦ (hsq (sq_nonneg x)).elim
    rw [← hHx, hHlin (x ^ 2)]
  rw [sum_basis_of_orthog_add hg0 horth v]
  simp_rw [show ∀ i : Fin D, g (v i • EuclideanSpace.single i 1) = c * (v i) ^ 2 from
    fun i ↦ hsingle i (v i), ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

private lemma odd_collisional_invariant_eq (hD : 2 ≤ D) {g : Vec D → ℝ} (hg0 : g 0 = 0)
    (hg_cont : Continuous g) (hg_odd : ∀ v, g (-v) = -g v)
    (hg_inv : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 → g v₁ + g v₂ = g w₁ + g w₂) :
    ∃ b₀ : Vec D, ∀ v : Vec D, g v = inner ℝ b₀ v := by
  have horth : ∀ x y : Vec D, inner ℝ x y = 0 → g (x + y) = g x + g y :=
    orthog_add_of_prepost hg0 hg_inv
  let e : Fin D → Vec D := fun i ↦ EuclideanSpace.single i 1
  have he_norm : ∀ i : Fin D, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have hnorm_smul_sq : ∀ (i : Fin D) (x : ℝ), ‖x • e i‖ ^ 2 = x ^ 2 := fun i x ↦ by
    rw [norm_smul, he_norm i, mul_one, Real.norm_eq_abs, sq_abs]
  have hsingle : ∀ i : Fin D, ∀ x : ℝ, g (x • e i) = g (e i) * x := fun i x ↦ by
    let j : Fin D := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      by_cases hi : i = ⟨0, by omega⟩
      · simp [j, hi, Fin.ext_iff]
      · simp [j, hi, Ne.symm hi]
    have hij_orth : inner ℝ (e i) (e j) = 0 := by
      simp [e, EuclideanSpace.inner_single_left, hji.symm]
    have hneg_k : ∀ t : ℝ, g ((-t) • e i) = -g (t • e i) := fun t ↦ by
      rw [neg_smul, hg_odd]
    have hadd_k : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        g ((a + b) • e i) = g (a • e i) + g (b • e i) := fun a b ha hb ↦ by
      let r : ℝ := Real.sqrt (a * b)
      have hr_sq : r ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
      have h1_orth : inner ℝ (a • e i) (r • e j) = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hij_orth, mul_zero, mul_zero]
      have h2_orth : inner ℝ (b • e i) (-(r • e j)) = 0 := by
        rw [inner_neg_right, real_inner_smul_left, real_inner_smul_right, hij_orth]; ring
      have hsum : (a + b) • e i + 0 = (a • e i + r • e j) + (b • e i - r • e j) := by
        rw [add_zero, add_smul]; abel
      have hsq : ‖(a + b) • e i‖ ^ 2 + ‖(0 : Vec D)‖ ^ 2 =
          ‖a • e i + r • e j‖ ^ 2 + ‖b • e i - r • e j‖ ^ 2 := by
        rw [norm_zero, zero_pow (by norm_num), add_zero, hnorm_smul_sq,
          norm_add_sq_real, h1_orth, sub_eq_add_neg, norm_add_sq_real, h2_orth,
          norm_neg, hnorm_smul_sq, hnorm_smul_sq, hnorm_smul_sq, hr_sq]; ring
      have hinv := hg_inv _ _ _ _ hsum hsq
      rw [hg0, add_zero, horth _ _ h1_orth, sub_eq_add_neg, horth _ _ h2_orth, hg_odd] at hinv
      linarith
    let gi : ℝ →+ ℝ := addMonoidHomOfAddNonnegOfNeg (fun t ↦ g (t • e i)) hneg_k hadd_k
    have hgi_cont : Continuous gi := hg_cont.comp (continuous_id.smul continuous_const)
    have hgi_eq := Real.eq_mul_one_of_continuous hgi_cont x
    change g (x • e i) = g ((1 : ℝ) • e i) * x at hgi_eq
    rwa [one_smul] at hgi_eq
  let b₀ : Vec D := ∑ i : Fin D, g (e i) • e i
  refine ⟨b₀, fun v ↦ ?_⟩
  rw [sum_basis_of_orthog_add hg0 horth v]
  simp_rw [show ∀ i : Fin D, g (v i • EuclideanSpace.single i 1) = g (e i) * v i from
    fun i ↦ hsingle i (v i)]
  dsimp only [b₀]
  rw [sum_inner]
  simp_rw [real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : inner ℝ (e i) v = v i := by simp [e, EuclideanSpace.inner_single_left]
  rw [hev]

private lemma collisional_invariant_continuous_eq (hD : 2 ≤ D) {φ : Vec D → ℝ}
    (hφ_cont : Continuous φ)
    (hcol : ∀ v vStar σ : Vec D, ‖σ‖ = 1 →
      φ v + φ vStar = φ (sigmaPostVel v vStar σ) + φ (sigmaPostVelStar v vStar σ)) :
    ∃ (a₀ c : ℝ) (b₀ : Vec D), ∀ v : Vec D, φ v = a₀ + c * ‖v‖ ^ 2 + inner ℝ b₀ v := by
  let ψ : Vec D → ℝ := fun v ↦ φ v - φ 0
  have hψ0 : ψ 0 = 0 := sub_self (φ 0)
  have hψ_cont : Continuous ψ := hφ_cont.sub continuous_const
  have hψ_col : ∀ v vStar σ : Vec D, ‖σ‖ = 1 →
      ψ v + ψ vStar = ψ (sigmaPostVel v vStar σ) + ψ (sigmaPostVelStar v vStar σ) :=
    fun v vStar σ hσ ↦ by dsimp only [ψ]; linarith [hcol v vStar σ hσ]
  have hψ_inv : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 → ψ v₁ + ψ v₂ = ψ w₁ + ψ w₂ :=
    fun v₁ v₂ w₁ w₂ ↦ prepost_invariant_of_collision_invariant hψ_col
  let ψ_even : Vec D → ℝ := fun v ↦ (ψ v + ψ (-v)) / 2
  let ψ_odd : Vec D → ℝ := fun v ↦ (ψ v - ψ (-v)) / 2
  have heven0 : ψ_even 0 = 0 := by simp [ψ_even, hψ0]
  have hodd0 : ψ_odd 0 = 0 := by simp [ψ_odd, hψ0]
  have heven_cont : Continuous ψ_even := ((hψ_cont.add (hψ_cont.comp continuous_neg)).div_const 2)
  have hodd_cont : Continuous ψ_odd := ((hψ_cont.sub (hψ_cont.comp continuous_neg)).div_const 2)
  have heven_sym : ∀ v, ψ_even (-v) = ψ_even v := fun v ↦ by
    simp only [ψ_even, neg_neg]; ring
  have hodd_sym : ∀ v, ψ_odd (-v) = -ψ_odd v := fun v ↦ by
    simp only [ψ_odd, neg_neg]; ring
  have hinv_pair : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 →
      ψ v₁ + ψ v₂ = ψ w₁ + ψ w₂ ∧ ψ (-v₁) + ψ (-v₂) = ψ (-w₁) + ψ (-w₂) :=
    fun v₁ v₂ w₁ w₂ hsum hsq ↦ ⟨hψ_inv v₁ v₂ w₁ w₂ hsum hsq,
      hψ_inv (-v₁) (-v₂) (-w₁) (-w₂) (by rw [← neg_add, ← neg_add, hsum])
        (by simpa only [norm_neg] using hsq)⟩
  have heven_inv : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 →
      ψ_even v₁ + ψ_even v₂ = ψ_even w₁ + ψ_even w₂ := fun v₁ v₂ w₁ w₂ hsum hsq ↦ by
    obtain ⟨h1, h2⟩ := hinv_pair v₁ v₂ w₁ w₂ hsum hsq
    dsimp only [ψ_even]; linarith
  have hodd_inv : ∀ v₁ v₂ w₁ w₂ : Vec D, v₁ + v₂ = w₁ + w₂ →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 →
      ψ_odd v₁ + ψ_odd v₂ = ψ_odd w₁ + ψ_odd w₂ := fun v₁ v₂ w₁ w₂ hsum hsq ↦ by
    obtain ⟨h1, h2⟩ := hinv_pair v₁ v₂ w₁ w₂ hsum hsq
    dsimp only [ψ_odd]; linarith
  obtain ⟨c, hc⟩ := even_collisional_invariant_eq hD heven0 heven_cont heven_sym heven_inv
  obtain ⟨b₀, hb₀⟩ := odd_collisional_invariant_eq hD hodd0 hodd_cont hodd_sym hodd_inv
  refine ⟨φ 0, c, b₀, fun v ↦ ?_⟩
  have hsplit : φ v = φ 0 + (ψ_even v + ψ_odd v) := by
    dsimp only [ψ_even, ψ_odd, ψ]; ring
  rw [hsplit, hc v, hb₀ v]; ring

private lemma volume_univ_vec_eq_top (hD : 1 ≤ D) :
    (volume : Measure (Vec D)) Set.univ = ⊤ := by
  have hmp := PiLp.volume_preserving_toLp (Fin D)
  have huniv : (volume : Measure (Vec D)) Set.univ =
      (volume : Measure (Fin D → ℝ)) Set.univ := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [huniv]
  change (Measure.pi fun _ : Fin D ↦ (volume : Measure ℝ)) Set.univ = ⊤
  rw [Measure.pi_univ, Real.volume_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.top_pow (by omega)

private lemma f_eq_inv_exp_neg_varphi {θ₀ : ℝ} {f : Vec D → ℝ}
    (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v) (v : Vec D) :
    f v = (Real.exp (-quantumEntropyVarphi θ₀ f v) + θ₀)⁻¹ := by
  obtain ⟨hf_pos, hfθ_pos⟩ := hadm v
  rw [quantumEntropyVarphi_def, Real.exp_neg, Real.exp_log (div_pos hf_pos hfθ_pos), inv_div]
  have hden : (1 - θ₀ * f v) / f v + θ₀ = (f v)⁻¹ := by
    field_simp [hf_pos.ne']; ring
  rw [hden, inv_inv]

private lemma c_neg_of_integrable_quantumEntropyVarphi (hD : 1 ≤ D) {θ₀ a₀ c : ℝ}
    {b₀ : Vec D} {f : Vec D → ℝ} (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hf_int : Integrable f)
    (hφ : ∀ v : Vec D, quantumEntropyVarphi θ₀ f v = a₀ + c * ‖v‖ ^ 2 + inner ℝ b₀ v) :
    c < 0 := by
  by_contra hc_nonneg
  push Not at hc_nonneg
  let H : Set (Vec D) := {v : Vec D | 0 ≤ inner ℝ b₀ v}
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const (innerSL ℝ b₀).continuous).measurableSet
  have hH_cov : H ∪ Neg.neg ⁻¹' H = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    change 0 ≤ inner ℝ b₀ v ∨ 0 ≤ inner ℝ b₀ (-v)
    rw [inner_neg_right, neg_nonneg]
    exact le_total 0 (inner ℝ b₀ v)
  have hH_neg_vol : volume (Neg.neg ⁻¹' H) = volume H := by
    rw [← Measure.map_apply measurable_neg hH_meas, map_neg_volume_euc D]
  have hH_top : volume H = ⊤ := by
    by_contra hne
    have huniv_lt : volume (Set.univ : Set (Vec D)) < ⊤ := by
      rw [← hH_cov]
      exact (measure_union_le H (Neg.neg ⁻¹' H)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne,
          by rw [hH_neg_vol]; exact lt_top_iff_ne_top.mpr hne⟩)
    rw [volume_univ_vec_eq_top hD] at huniv_lt
    exact lt_irrefl ⊤ huniv_lt
  have hden0 : 0 < Real.exp (-a₀) + θ₀ := by
    have hf0 : 0 < Real.exp (-quantumEntropyVarphi θ₀ f 0) + θ₀ := by
      have hpos : 0 < f 0 := (hadm 0).1
      rw [f_eq_inv_exp_neg_varphi hadm 0, inv_pos] at hpos
      exact hpos
    have hφ0 : quantumEntropyVarphi θ₀ f 0 = a₀ := by simpa using hφ 0
    rwa [hφ0] at hf0
  let δ : ℝ := (Real.exp (-a₀) + θ₀)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hden0
  have hlow : ∀ v ∈ H, ENNReal.ofReal δ ≤ ‖f v‖ₑ := fun v hv ↦ by
    have hφ_ge : a₀ ≤ quantumEntropyVarphi θ₀ f v := by
      rw [hφ v]
      have h1 : 0 ≤ c * ‖v‖ ^ 2 := mul_nonneg hc_nonneg (sq_nonneg _)
      have h2 : 0 ≤ inner ℝ b₀ v := hv
      linarith
    have hexp_le : Real.exp (-quantumEntropyVarphi θ₀ f v) ≤ Real.exp (-a₀) :=
      Real.exp_le_exp.mpr (neg_le_neg hφ_ge)
    have hfv_pos : 0 < f v := (hadm v).1
    have hdenv_pos : 0 < Real.exp (-quantumEntropyVarphi θ₀ f v) + θ₀ := by
      have h := hfv_pos
      rw [f_eq_inv_exp_neg_varphi hadm v, inv_pos] at h
      exact h
    have hfv_ge : δ ≤ f v := by
      rw [f_eq_inv_exp_neg_varphi hadm v]
      exact inv_anti₀ hdenv_pos (by linarith [hexp_le])
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hfv_pos]
    exact ENNReal.ofReal_le_ofReal hfv_ge
  have htop_le : ⊤ ≤ ∫⁻ v, ‖f v‖ₑ ∂volume := by
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal δ * volume H := by
          rw [hH_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ_pos).ne']
      _ = ∫⁻ _ in H, ENNReal.ofReal δ ∂volume := (setLIntegral_const H _).symm
      _ ≤ ∫⁻ v in H, ‖f v‖ₑ ∂volume := setLIntegral_mono' hH_meas hlow
      _ ≤ ∫⁻ v in Set.univ, ‖f v‖ₑ ∂volume := lintegral_mono_set (Set.subset_univ H)
      _ = ∫⁻ v, ‖f v‖ₑ ∂volume := by rw [Measure.restrict_univ]
  exact hf_int.2.not_ge htop_le

/-- Full forward-and-backward equilibrium characterization for the quantum Boltzmann $H$-theorem
(`article_ansatz.tex`, Section 2, `\eqref{eq:H-thm}`): in velocity dimension $D \ge 2$, for any
almost-everywhere strictly positive `IsSigmaCollisionKernel B` and any continuous, integrable,
strictly admissible distribution $f$ ($f(v) > 0$ and $1 - \theta_0 f(v) > 0$ everywhere) with
integrable entropy-dissipation integrand, $\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{q}}[f](v)
\varphi(v) \, \mathrm{d}v = 0$ if and only if $f = \mathrm{quantumMaxwellian}\, z\, u\, T\,
\theta_0$ everywhere for some $z > 0$, $T > 0$, $u \in \mathbb{R}^D$ with $z^{-1} + \theta_0 > 0$.
-/
theorem integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff_quantumMaxwellian
    {θ₀ : ℝ} {B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hD : 2 ≤ D) (hB : IsSigmaCollisionKernel B)
    (hB_pos : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure D)),
      0 < B (q.1.1 - q.1.2) q.2)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_cont : Continuous f)
    (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v) (hf_int : Integrable f)
    (hint : Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 *
      quantumCollisionBracket θ₀ f q.1.1 q.1.2 q.2 * quantumEntropyVarphi θ₀ f q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure D))) :
    (∫ v, quantumBoltzmannOp θ₀ B f v * quantumEntropyVarphi θ₀ f v) = 0 ↔
      ∃ (z T : ℝ) (u : EuclideanSpace ℝ (Fin D)),
        0 < z ∧ 0 < T ∧ 0 < z⁻¹ + θ₀ ∧ f = quantumMaxwellian z u T θ₀ := by
  constructor
  · intro hzero
    have hbr_ae := (integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff
      hB hadm hint).mp hzero
    have hbr_all : ∀ v vStar σ : Vec D, ‖σ‖ = 1 →
        quantumCollisionBracket θ₀ f v vStar σ = 0 := fun v vStar σ hσ ↦
      quantumCollisionBracket_eq_zero_of_ae (by omega) hB_pos hf_cont hbr_ae v vStar hσ
    have hφ_col : ∀ v vStar σ : Vec D, ‖σ‖ = 1 →
        quantumEntropyVarphi θ₀ f v + quantumEntropyVarphi θ₀ f vStar =
          quantumEntropyVarphi θ₀ f (sigmaPostVel v vStar σ) +
            quantumEntropyVarphi θ₀ f (sigmaPostVelStar v vStar σ) := fun v vStar σ hσ ↦
      quantumEntropyVarphi_collision_eq_of_bracket_eq_zero hadm (hbr_all v vStar σ hσ)
    have hφ_cont : Continuous (quantumEntropyVarphi θ₀ f) := by
      rw [show quantumEntropyVarphi θ₀ f = fun v ↦ Real.log (f v / (1 - θ₀ * f v)) from
        funext (quantumEntropyVarphi_def θ₀ f)]
      exact (hf_cont.div (continuous_const.sub (continuous_const.mul hf_cont))
        fun v ↦ (hadm v).2.ne').log fun v ↦ (div_pos (hadm v).1 (hadm v).2).ne'
    obtain ⟨a₀, c, b₀, hφ_eq⟩ := collisional_invariant_continuous_eq hD hφ_cont hφ_col
    have hc_neg : c < 0 :=
      c_neg_of_integrable_quantumEntropyVarphi (by omega) hadm hf_int hφ_eq
    let T : ℝ := (-2 * c)⁻¹
    have hT_pos : 0 < T := inv_pos.mpr (by linarith)
    let u : Vec D := T • b₀
    let z : ℝ := Real.exp (a₀ + ‖u‖ ^ 2 / (2 * T))
    have hz_pos : 0 < z := Real.exp_pos _
    have h2Tc : 2 * T * (-c) = 1 := by
      dsimp only [T]
      rw [show (-2 * c)⁻¹ = (2 * (-c))⁻¹ by ring, mul_assoc, mul_comm (2 * (-c))⁻¹ (-c),
        ← mul_assoc, mul_inv_cancel₀ (by linarith : 2 * (-c) ≠ 0)]
    have hexp_eq : ∀ v : Vec D,
        z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) = Real.exp (-quantumEntropyVarphi θ₀ f v) := by
      intro v
      dsimp only [z]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      have hinner_uv : inner ℝ v u / T = inner ℝ b₀ v := by
        dsimp only [u]
        rw [real_inner_smul_right, mul_div_cancel_left₀ _ hT_pos.ne', real_inner_comm]
      have hnorm_c : ‖v‖ ^ 2 / (2 * T) = -c * ‖v‖ ^ 2 := by
        calc ‖v‖ ^ 2 / (2 * T) = (2 * T * (-c)) * (‖v‖ ^ 2 / (2 * T)) := by rw [h2Tc, one_mul]
          _ = -c * ‖v‖ ^ 2 := by field_simp [hT_pos.ne']
      rw [norm_sub_sq_real, hφ_eq v]
      calc -(a₀ + ‖u‖ ^ 2 / (2 * T)) + (‖v‖ ^ 2 - 2 * inner ℝ v u + ‖u‖ ^ 2) / (2 * T)
          = -a₀ + ‖v‖ ^ 2 / (2 * T) - inner ℝ v u / T := by ring
        _ = -(a₀ + c * ‖v‖ ^ 2 + inner ℝ b₀ v) := by rw [hnorm_c, hinner_uv]; ring
    have hθz : 0 < z⁻¹ + θ₀ := by
      have hu0 := hexp_eq u
      rw [sub_self, norm_zero, zero_pow (by norm_num), zero_div, Real.exp_zero, mul_one] at hu0
      have hpos : 0 < f u := (hadm u).1
      rw [f_eq_inv_exp_neg_varphi hadm u, ← hu0, inv_pos] at hpos
      exact hpos
    refine ⟨z, T, u, hz_pos, hT_pos, hθz, funext fun v ↦ ?_⟩
    rw [quantumMaxwellian_def, hexp_eq v, f_eq_inv_exp_neg_varphi hadm v]
  · rintro ⟨z, T, u, hz, hT, hθz, rfl⟩
    exact integral_quantumBoltzmannOp_quantumMaxwellian_mul_quantumEntropyVarphi_eq_zero
      hz hT hθz B u

/-- Intended-domain joint non-vacuity witness for
`integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff_quantumMaxwellian` at $D = 3$,
$\theta_0 = 1$, $B = \mathrm{anisotropicSigmaKernel}$, and $f = \mathcal{M}_q(1/2, 0, 1, 1)$:
all hypotheses of the equilibrium characterization theorem hold simultaneously, and the entropy
production vanishes. -/
theorem quantumBoltzmann_hTheorem_full_eq_zero_iff_nonvacuity :
    let B := anisotropicSigmaKernel
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := quantumMaxwellian (1 / 2) 0 1 1
    2 ≤ (3 : ℕ) ∧ IsSigmaCollisionKernel B ∧
      (∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure 3)), 0 < B (q.1.1 - q.1.2) q.2) ∧
      Continuous f ∧ (∀ v, 0 < f v ∧ 0 < 1 - (1 : ℝ) * f v) ∧ Integrable f ∧
      Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket 1 f q.1.1 q.1.2 q.2 *
        quantumEntropyVarphi 1 f q.1.1) ((volume.prod volume).prod (sphereSurfaceMeasure 3)) ∧
      (∫ v, quantumBoltzmannOp 1 B f v * quantumEntropyVarphi 1 f v) = 0 := by
  let B := anisotropicSigmaKernel
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := quantumMaxwellian (1 / 2) 0 1 1
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hT : (0 : ℝ) < 1 := one_pos
  have hθz : (0 : ℝ) < (1 / 2 : ℝ)⁻¹ + 1 := by norm_num
  have hB_pos : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure 3)),
      0 < B (q.1.1 - q.1.2) q.2 :=
    Filter.Eventually.of_forall fun q ↦ by
      dsimp only [B]
      rw [anisotropicSigmaKernel_apply, angularCollisionKernel_apply]
      positivity
  have hadm : ∀ v, 0 < f v ∧ 0 < 1 - (1 : ℝ) * f v := fun v ↦ by
    obtain ⟨hpos, hlt⟩ := quantumMaxwellian_pos_and_lt_inv_of_fermi one_pos hz hT 0 v
    exact ⟨hpos, by linarith⟩
  have hint : Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 *
      quantumCollisionBracket 1 f q.1.1 q.1.2 q.2 * quantumEntropyVarphi 1 f q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
    have hqmp : QuasiMeasurePreserving (Prod.snd : (Vec 3 × Vec 3) × Vec 3 → Vec 3)
        ((volume.prod volume).prod (sphereSurfaceMeasure 3)) (sphereSurfaceMeasure 3) :=
      Measure.quasiMeasurePreserving_snd
    have hae0 : (fun q ↦ B (q.1.1 - q.1.2) q.2 * quantumCollisionBracket 1 f q.1.1 q.1.2 q.2 *
          quantumEntropyVarphi 1 f q.1.1)
        =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure 3)] 0 := by
      filter_upwards [hqmp.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := 3))] with q hσ
      dsimp only [f]
      rw [quantumCollisionBracket_quantumMaxwellian_eq_zero hz hT hθz 0 q.1.1 q.1.2 hσ,
        mul_zero, zero_mul]; rfl
    exact (integrable_zero _ _
      ((volume.prod volume).prod (sphereSurfaceMeasure 3))).congr hae0.symm
  refine ⟨by norm_num, isSigmaCollisionKernel_anisotropicSigmaKernel, hB_pos,
    continuous_quantumMaxwellian hz hT hθz 0, hadm, integrable_quantumMaxwellian hz hT hθz 0,
    hint, ?_⟩
  exact (integral_quantumBoltzmannOp_mul_quantumEntropyVarphi_eq_zero_iff_quantumMaxwellian
    (by norm_num) isSigmaCollisionKernel_anisotropicSigmaKernel hB_pos
    (continuous_quantumMaxwellian hz hT hθz 0) hadm (integrable_quantumMaxwellian hz hT hθz 0)
    hint).mpr ⟨1 / 2, 1, 0, hz, hT, hθz, rfl⟩

end SymmetriesAndHTheorem
end Papers.arxiv_2312_16585

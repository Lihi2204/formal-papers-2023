module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.KreinResolvent
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Free Dirichlet Resolvent and Real-Space Hilbert–Schmidt Factorization

Constructs the bounded free half-line Dirichlet resolvent `R_0^D(\zeta^2)` on
`L^2((0, \infty); \mathbb{C})` for `\mathrm{Im}(\zeta) > 0`, proves its first resolvent identity,
and establishes an exact real-space Hilbert–Schmidt factorization of `u R_0^D(\zeta^2) v` for real
`L^1` potentials `V = u v` (along with auxiliary exponential norm helper `norm_exp_I_ofReal`),
yielding trace-class bounds, diagonal trace, differentiability, and `L^1`-truncation convergence
under standard Lean axioms.
-/

public section
open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace
namespace Papers.arxiv_2301_11388
open ContinuousLinearMap (adjoint adjoint_inner_left comp_apply eq_adjoint_iff
  hilbertSchmidtEnergy_eq_tsum_tsum hilbertSchmidtNorm_eq_sqrt
  hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq hilbertSchmidtNorm_nonneg
  sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq nuclearENorm_def singularValue_comp_add_le_mul
  antitone_singularValue nuclearENorm_smulRight hilbertSchmidtEnergy_def nuclearENorm_smul
  nuclearENorm_add_le sub_comp norm_id id_apply)
open InnerProductSpace (rankOne_apply)

/-! ### Section 0: Hilbert–Schmidt Integral Operators, Nuclear Bounds, and Diagonal Trace -/
local notation "μH" => halfLineMeasure
local notation "μH2" => (halfLineMeasure.prod halfLineMeasure)
local notation "rk1" => InnerProductSpace.rankOne ℂ
local notation "Ioi0" => Ioi (0 : ℝ)
local notation "eIz(" ζ ", " t ")" => exp (I * ζ * ((t : ℝ) : ℂ))
private abbrev HL2 : Type := Lp ℂ 2 μH2
private lemma ae_pos_μH : ∀ᵐ x ∂μH, 0 < x := halfLineMeasure_def ▸ ae_restrict_mem measurableSet_Ioi
private lemma ae_pos_μH2 : ∀ᵐ p : ℝ × ℝ ∂μH2, 0 < p.1 ∧ 0 < p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_pos_μH).and
    (Measure.quasiMeasurePreserving_snd.ae ae_pos_μH)
private lemma lp_norm_sq_eq_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))
theorem norm_toLp_sq_eq_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := (lp_norm_sq_eq_int _).trans
  (integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h]))
theorem memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  simpa only [Complex.norm_conj] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
private noncomputable def conjLp (f : HalfLineL2) : HalfLineL2 := (memLp_conj (Lp.memLp f)).toLp _
private lemma coeFn_conjLp (f : HalfLineL2) :
    (conjLp f : ℝ → ℂ) =ᵐ[μH] fun x ↦ starRingEnd ℂ (f x) := MemLp.coeFn_toLp _
private lemma norm_conjLp (f : HalfLineL2) : ‖conjLp f‖ = ‖f‖ := by
  have hsq : ‖conjLp f‖ ^ 2 = ‖f‖ ^ 2 := (lp_norm_sq_eq_int _).trans <|
    (integral_congr_ae ((coeFn_conjLp f).mono fun _ h ↦ by
      rw [h, Complex.norm_conj])).trans (lp_norm_sq_eq_int f).symm
  nlinarith [norm_nonneg (conjLp f), norm_nonneg f]
private lemma inner_conjLp (f g : HalfLineL2) :
    ⟪conjLp f, conjLp g⟫_ℂ = starRingEnd ℂ ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLp f, coeFn_conjLp g] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply', RCLike.inner_apply', map_mul, starRingEnd_self_apply]
private noncomputable def adjointKernel (K : HL2) : HL2 :=
  (memLp_conj ((Lp.memLp K).comp_measurePreserving Measure.measurePreserving_swap)).toLp _
private lemma coeFn_adjointKernel (K : HL2) :
    (adjointKernel K : ℝ × ℝ → ℂ) =ᵐ[μH2] fun p ↦ starRingEnd ℂ (K p.swap) := MemLp.coeFn_toLp _
theorem ae_memLp_kernel_row (K : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    ∀ᵐ x ∂μH, MemLp (fun y ↦ K (x, y)) 2 μH := by
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  filter_upwards [(integrable_prod_iff hsq.aestronglyMeasurable).mp hsq |>.1,
    (Lp.aestronglyMeasurable K).prodMk_left] with x h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
private lemma hs_row_sq_bound (K : HL2) (f : HalfLineL2) :
    ∀ᵐ x ∂μH, ‖∫ y, K (x, y) * f y ∂μH‖ ^ 2 ≤ (∫ y, ‖K (x, y)‖ ^ 2 ∂μH) * ‖f‖ ^ 2 := by
  filter_upwards [ae_memLp_kernel_row K] with x hx
  set gx : HalfLineL2 := hx.toLp (fun y ↦ K (x, y))
  have hcs : ‖∫ y, K (x, y) * f y ∂μH‖ ≤ ‖gx‖ * ‖f‖ := by
    rw [show ∫ y, K (x, y) * f y ∂μH = ⟪conjLp gx, f⟫_ℂ from by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_conjLp gx, hx.coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply', starRingEnd_self_apply]]
    exact (norm_inner_le_norm (conjLp gx) f).trans_eq (by rw [norm_conjLp])
  exact (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq (by rw [mul_pow, norm_toLp_sq_eq_int hx])
private lemma memLp_hs_integral (K : HL2) (f : HalfLineL2) :
    MemLp (fun x ↦ ∫ y, K (x, y) * f y ∂μH) 2 μH := by
  have ham : AEStronglyMeasurable (fun x ↦ ∫ y, K (x, y) * f y ∂μH) μH :=
    ((Lp.aestronglyMeasurable K).mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  have hK_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  rw [memLp_two_iff_integrable_sq_norm ham]
  refine (hK_sq.integral_prod_left.mul_const (‖f‖ ^ 2)).mono' (ham.norm.pow 2) ?_
  filter_upwards [hs_row_sq_bound K f] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]
/-- Hilbert–Schmidt integral operator on `HalfLineL2` for an `L^2((0, \infty)^2)` kernel `K`. -/
noncomputable def hsIntegralCLM (K : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    HalfLineL2 →L[ℂ] HalfLineL2 := LinearMap.mkContinuous
  { toFun := fun f ↦ (memLp_hs_integral K f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂μH)
    map_add' := fun f g ↦ Lp.ext (by
      filter_upwards [(memLp_hs_integral K (f + g)).coeFn_toLp,
        Lp.coeFn_add ((memLp_hs_integral K f).toLp _) ((memLp_hs_integral K g).toLp _),
        (memLp_hs_integral K f).coeFn_toLp, (memLp_hs_integral K g).coeFn_toLp,
        ae_memLp_kernel_row K] with x h1 h2 h3 h4 hx
      rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add (f := fun y ↦ K (x, y) * f y)
        (g := fun y ↦ K (x, y) * g y) (hx.integrable_mul (Lp.memLp f))
        (hx.integrable_mul (Lp.memLp g))]
      exact integral_congr_ae ((Lp.coeFn_add f g).mono fun _ hy ↦ by
        dsimp only; rw [Pi.add_apply] at hy; rw [hy, mul_add]))
    map_smul' := fun c f ↦ Lp.ext (by
      filter_upwards [(memLp_hs_integral K (c • f)).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_hs_integral K f).toLp _),
        (memLp_hs_integral K f).coeFn_toLp] with x h1 h2 h3
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
      rw [h1, h2, h3, ← integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun _ hy ↦ by
        dsimp only; rw [Pi.smul_apply, smul_eq_mul] at hy; rw [hy]; ring)) } ‖K‖ fun f ↦ by
    have hK_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
    set T := (memLp_hs_integral K f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂μH)
    have hsq : ‖T‖ ^ 2 ≤ (‖K‖ * ‖f‖) ^ 2 := by
      rw [norm_toLp_sq_eq_int (memLp_hs_integral K f), mul_pow, lp_norm_sq_eq_int K,
        integral_prod _ hK_sq, ← integral_mul_const]
      exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm
        (memLp_hs_integral K f).aestronglyMeasurable).mp (memLp_hs_integral K f))
        (hK_sq.integral_prod_left.mul_const _) (hs_row_sq_bound K f)
    change ‖T‖ ≤ _; nlinarith [norm_nonneg T, mul_nonneg (norm_nonneg K) (norm_nonneg f)]
local notation "hsOp" => hsIntegralCLM
/-- Pointwise a.e. integral representation of `hsIntegralCLM K f`. -/
theorem hsIntegralCLM_ae_eq (K : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) (f : HalfLineL2) :
    (hsIntegralCLM K f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x ↦ ∫ y, K (x, y) * f y ∂halfLineMeasure := (memLp_hs_integral K f).coeFn_toLp
/-- Linearity of `hsIntegralCLM` under subtraction of kernels. -/
theorem hsIntegralCLM_sub (K₁ K₂ : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    hsIntegralCLM (K₁ - K₂) = hsIntegralCLM K₁ - hsIntegralCLM K₂ := by
  ext1 f; refine Lp.ext ?_
  filter_upwards [hsIntegralCLM_ae_eq (K₁ - K₂) f, Lp.coeFn_sub (hsOp K₁ f) (hsOp K₂ f),
    hsIntegralCLM_ae_eq K₁ f, hsIntegralCLM_ae_eq K₂ f, ae_memLp_kernel_row K₁,
    ae_memLp_kernel_row K₂, Measure.ae_ae_of_ae_prod (Lp.coeFn_sub K₁ K₂)] with x a b c d k1 k2 e
  change hsOp (K₁ - K₂) f x = (hsOp K₁ f - hsOp K₂ f) x
  rw [a, b, Pi.sub_apply, c, d, ← integral_sub (f := fun y ↦ K₁ (x, y) * f y)
    (g := fun y ↦ K₂ (x, y) * f y) (k1.integrable_mul (Lp.memLp f))
    (k2.integrable_mul (Lp.memLp f))]
  exact integral_congr_ae (e.mono fun _ hy ↦ by dsimp only; rw [hy, Pi.sub_apply, sub_mul])
theorem hsIntegralCLM_comp_ae_eq (K₁ K₂ : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure))
    (f : HalfLineL2) :
    ((hsOp K₁ ∘L hsOp K₂) f : ℝ → ℂ) =ᵐ[μH]
      fun x ↦ ∫ y, (∫ s, K₁ (x, s) * K₂ (s, y) ∂μH) * f y ∂μH := by
  filter_upwards [hsIntegralCLM_ae_eq K₁ (hsOp K₂ f), ae_memLp_kernel_row K₁] with x hx hKx
  rw [comp_apply, hx]; have hcongr : (∫ s, K₁ (x, s) * hsOp K₂ f s ∂μH) =
      ∫ s, ∫ y, K₁ (x, s) * (K₂ (s, y) * f y) ∂μH ∂μH := integral_congr_ae
    ((hsIntegralCLM_ae_eq K₂ f).mono fun _ hs ↦ by dsimp only; rw [hs, ← integral_const_mul])
  rw [hcongr, integral_integral_swap (((hKx.mul_prod (Lp.memLp f)).integrable_mul (Lp.memLp K₂)
    ).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply, Function.uncurry]; ring))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
private lemma inner_hs_eq_prodMul (K : HL2) (u v : HalfLineL2) :
    ⟪u, hsOp K v⟫_ℂ = ⟪Lp.prodMul u (conjLp v), K⟫_ℂ := by
  have hae : (fun p : ℝ × ℝ ↦ ⟪(Lp.prodMul u (conjLp v)) p, K p⟫_ℂ) =ᵐ[μH2]
      fun p ↦ starRingEnd ℂ (u p.1) * (K p * v p.2) := by
    filter_upwards [Lp.coeFn_prodMul u (conjLp v),
      Measure.quasiMeasurePreserving_snd.ae (coeFn_conjLp v)] with p hp hvp
    rw [hp, hvp, RCLike.inner_apply', map_mul, starRingEnd_self_apply]; ring
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hae,
    integral_prod _ ((L2.integrable_inner (Lp.prodMul u (conjLp v)) K).congr hae)]
  exact integral_congr_ae ((hsIntegralCLM_ae_eq K v).mono fun _ hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply', ← integral_const_mul])
private lemma adjoint_hsIntegralCLM (K : HL2) : adjoint (hsOp K) = hsOp (adjointKernel K) := by
  symm; refine (eq_adjoint_iff _ _).mpr fun u v ↦ ?_
  have hsw := Measure.measurePreserving_swap (μ := μH) (ν := μH)
  rw [inner_hs_eq_prodMul K u v, ← inner_conj_symm, inner_hs_eq_prodMul (adjointKernel K) v u,
    L2.inner_def, L2.inner_def, ← integral_conj,
    ← hsw.integral_comp' (f := MeasurableEquiv.prodComm) (g := fun p : ℝ × ℝ ↦
      starRingEnd ℂ ⟪(Lp.prodMul v (conjLp u)) p, adjointKernel K p⟫_ℂ)]
  refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_prodMul u (conjLp v),
    hsw.quasiMeasurePreserving.ae (Lp.coeFn_prodMul v (conjLp u)),
    hsw.quasiMeasurePreserving.ae (coeFn_adjointKernel K),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_conjLp u),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_conjLp v)] with p h1 h2 h3 h4 h5
  change starRingEnd ℂ ⟪(Lp.prodMul v (conjLp u)) (p.2, p.1), adjointKernel K (p.2, p.1)⟫_ℂ = _
  change (Lp.prodMul v (conjLp u)) (p.2, p.1) = v p.2 * conjLp u p.1 at h2
  change adjointKernel K (p.2, p.1) = starRingEnd ℂ (K (p.1, p.2)) at h3
  rw [h1, h2, h3, h4, h5, RCLike.inner_apply', RCLike.inner_apply']
  simp only [map_mul, starRingEnd_self_apply]; ring
private noncomputable def hilbertBasisConj {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2) :
    HilbertBasis ι ℂ HalfLineL2 := HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ conjLp (b i))
  (by classical
      rw [orthonormal_iff_ite]; intro i j
      rw [inner_conjLp, orthonormal_iff_ite.mp b.orthonormal i j]; split_ifs <;> simp)
  (by ext w; simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
      refine ⟨fun hw ↦ ?_, by rintro rfl _ _; simp⟩
      have hcc : ∀ g : HalfLineL2, conjLp (conjLp g) = g := fun g ↦ Lp.ext (by
        filter_upwards [coeFn_conjLp (conjLp g), coeFn_conjLp g] with x h1 h2
        rw [h1, h2, starRingEnd_self_apply])
      have h0 : conjLp w = 0 := b.repr.injective (by
        ext i; rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        have h1 : ⟪conjLp (b i), conjLp (conjLp w)⟫_ℂ = 0 := by
          rw [hcc]; exact hw (conjLp (b i)) (Submodule.subset_span ⟨i, rfl⟩)
        rw [inner_conjLp, inner_conj_symm] at h1; exact inner_eq_zero_symm.mp h1)
      rw [← hcc w, h0]; refine Lp.ext ?_
      filter_upwards [coeFn_conjLp 0, Lp.coeFn_zero ℂ 2 μH] with x h1 h2
      rw [h1, h2, Pi.zero_apply, map_zero])
/-- Exact Hilbert–Schmidt energy of `hsIntegralCLM K` in any Hilbert basis. -/
theorem hilbertSchmidtEnergy_hsIntegralCLM {ι : Type*}
    (b : HilbertBasis ι ℂ HalfLineL2) (K : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    (hsIntegralCLM K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_eq_tsum_tsum _ b b]; set bC := hilbertBasisConj b
  have hterm : ∀ i j : ι, ‖⟪b j, hsOp K (b i)⟫_ℂ‖ₑ ^ 2 = ‖⟪(b.prod bC) (j, i), K⟫_ℂ‖ₑ ^ 2 := by
    intro i j; rw [inner_hs_eq_prodMul, HilbertBasis.prod_apply]
    change ‖⟪Lp.prodMul (b j) (conjLp (b i)), K⟫_ℂ‖ₑ ^ 2 =
      ‖⟪Lp.prodMul (b j) (hilbertBasisConj b i), K⟫_ℂ‖ₑ ^ 2
    rw [hilbertBasisConj, HilbertBasis.coe_mkOfOrthogonalEqBot]
  simp_rw [hterm]; rw [← tsum_prod' (f := fun q : ι × ι ↦ ‖⟪(b.prod bC) (q.2, q.1), K⟫_ℂ‖ₑ ^ 2)]
  have heq : (∑' q : ι × ι, ‖⟪(b.prod bC) (q.2, q.1), K⟫_ℂ‖ₑ ^ 2) =
      ∑' p : ι × ι, ‖⟪(b.prod bC) p, K⟫_ℂ‖ₑ ^ 2 :=
    Equiv.tsum_eq (Equiv.prodComm ι ι) (fun p : ι × ι ↦ ‖⟪(b.prod bC) p, K⟫_ℂ‖ₑ ^ 2)
  rw [heq]; exact HilbertBasis.tsum_enorm_sq_inner (b.prod bC) K
/-- Exact Hilbert–Schmidt norm `\|hsIntegralCLM K\|_{\mathfrak{S}_2} = \|K\|_{L^2}`. -/
theorem hilbertSchmidtNorm_hsIntegralCLM (K : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    (hsIntegralCLM K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ HalfLineL2
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtEnergy_hsIntegralCLM b K, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg K), ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg K)]
/-- Nuclear norm bound for a composition of two Hilbert–Schmidt operators via singular values. -/
theorem nuclearENorm_comp_le_two_mul_hs {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2)
    {A B : HalfLineL2 →L[ℂ] HalfLineL2} (hA : A.hilbertSchmidtEnergy b ≠ ∞)
    (hB : B.hilbertSchmidtEnergy b ≠ ∞) :
    (A ∘L B).nuclearENorm ≤ ENNReal.ofReal (2 * (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm)) := by
  have hsa := (hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq A b).mp hA
  have hsb := (hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq B b).mp hB
  set sA := fun n ↦ (A.singularValue n : ℝ); set sB := fun n ↦ (B.singularValue n : ℝ)
  have hsab : Summable fun n ↦ sA n * sB n := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ by nlinarith [sq_nonneg (sA n - sB n)]) ((hsa.add hsb).mul_left (1 / 2 : ℝ))
  have hcs : ∑' n, sA n * sB n ≤ A.hilbertSchmidtNorm * B.hilbertSchmidtNorm := by
    set α := A.hilbertSchmidtNorm; set β := B.hilbertSchmidtNorm
    have hz : ∀ {T : HalfLineL2 →L[ℂ] HalfLineL2}, Summable (fun n ↦ (T.singularValue n : ℝ) ^ 2) →
        T.hilbertSchmidtNorm = 0 → ∀ n, (T.singularValue n : ℝ) = 0 := fun {T} hst ht0 n ↦
      sq_eq_zero_iff.mp (le_antisymm (by have h := hst.le_tsum n (fun _ _ ↦ sq_nonneg _); rwa
        [← sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq T, ht0, zero_pow (by norm_num)] at h)
        (sq_nonneg _))
    by_cases hα0 : α = 0; · simp [sA, hz hsa hα0, hα0]
    by_cases hβ0 : β = 0; · simp [sB, hz hsb hβ0, hβ0]
    have hαp : 0 < α := lt_of_le_of_ne (hilbertSchmidtNorm_nonneg A) (Ne.symm hα0)
    have hβp : 0 < β := lt_of_le_of_ne (hilbertSchmidtNorm_nonneg B) (Ne.symm hβ0)
    refine (hsab.tsum_le_tsum (fun n ↦ by
      have hdiv := div_le_div_of_nonneg_right
        (show 2 * α * β * (sA n * sB n) ≤ β ^ 2 * sA n ^ 2 + α ^ 2 * sB n ^ 2 by
          nlinarith [sq_nonneg (β * sA n - α * sB n)]) (by positivity : (0 : ℝ) ≤ 2 * α * β)
      field_simp [hαp.ne', hβp.ne'] at hdiv ⊢; linarith)
      ((hsa.mul_left (β / (2 * α))).add (hsb.mul_left (α / (2 * β))))).trans_eq ?_
    rw [(hsa.mul_left _).tsum_add (hsb.mul_left _), tsum_mul_left, tsum_mul_left,
      ← sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq A,
      ← sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq B]; field_simp [hαp.ne', hβp.ne']; ring
  rw [nuclearENorm_def, tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_; set N : ℕ := s.sup id + 1
  have hpair : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M), ((A ∘L B).singularValue k : ℝ≥0∞) =
      ∑ n ∈ Finset.range M, (((A ∘L B).singularValue (2 * n) : ℝ≥0∞) +
        ((A ∘L B).singularValue (2 * n + 1) : ℝ≥0∞)) := fun M ↦ by
    induction M with | zero => simp | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        add_assoc]
  calc ∑ k ∈ s, ((A ∘L B).singularValue k : ℝ≥0∞)
      ≤ ∑ n ∈ Finset.range N, (((A ∘L B).singularValue (2 * n) : ℝ≥0∞) +
          ((A ∘L B).singularValue (2 * n + 1) : ℝ≥0∞)) :=
        (Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr
          (by have hle : k ≤ s.sup id := Finset.le_sup (f := id) hk; omega)).trans_eq (hpair N)
    _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (2 * (sA n * sB n)) := Finset.sum_le_sum fun n _ ↦ by
          have h1 : (A ∘L B).singularValue (2 * n) ≤ A.singularValue n * B.singularValue n := by
            simpa [two_mul] using singularValue_comp_add_le_mul A B n n
          have h2 := (antitone_singularValue (A ∘L B) (Nat.le_succ _)).trans h1
          rw [show ENNReal.ofReal (2 * (sA n * sB n)) =
            ((A.singularValue n * B.singularValue n : NNReal) : ℝ≥0∞) +
            ((A.singularValue n * B.singularValue n : NNReal) : ℝ≥0∞) by
            rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul
              (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
              ENNReal.coe_mul]]
          exact add_le_add (ENNReal.coe_le_coe.mpr h1) (ENNReal.coe_le_coe.mpr h2)
    _ = ENNReal.ofReal (2 * ∑ n ∈ Finset.range N, sA n * sB n) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
    _ ≤ ENNReal.ofReal (2 * (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm)) := by
        gcongr; exact (hsab.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans hcs
theorem nuclearENorm_hs_comp_le (K₁ K₂ : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    (hsOp K₁ ∘L hsOp K₂).nuclearENorm ≤ ENNReal.ofReal (2 * (‖K₁‖ * ‖K₂‖)) := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ HalfLineL2
  have h := nuclearENorm_comp_le_two_mul_hs b
    (by rw [hilbertSchmidtEnergy_hsIntegralCLM b K₁]; exact ENNReal.pow_ne_top eNorm_ne_top)
    (by rw [hilbertSchmidtEnergy_hsIntegralCLM b K₂]; exact ENNReal.pow_ne_top eNorm_ne_top)
  rwa [hilbertSchmidtNorm_hsIntegralCLM, hilbertSchmidtNorm_hsIntegralCLM] at h
private lemma nuclearENorm_rankOne_eq (v u : HalfLineL2) :
    (InnerProductSpace.rankOne ℂ v u).nuclearENorm = ‖v‖ₑ * ‖u‖ₑ := by
  rw [show rk1 v u = (innerSL ℂ u).smulRight v by ext1 x; simp [rankOne_apply, innerSL_apply_apply],
    nuclearENorm_smulRight, ← ofReal_norm, innerSL_apply_norm, ofReal_norm, mul_comm]
/-- Basis-independent diagonal trace of `hsIntegralCLM K₁ ∘L hsIntegralCLM K₂`. -/
theorem tsum_inner_comp_hsIntegralCLM {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2)
    (K₁ K₂ : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    ∑' i : ι, ⟪b i, (hsIntegralCLM K₁ ∘L hsIntegralCLM K₂) (b i)⟫_ℂ =
      ∫ p : ℝ × ℝ, K₁ p.swap * K₂ p ∂(halfLineMeasure.prod halfLineMeasure) := by
  set bC := hilbertBasisConj b; set P := b.prod bC; set K₁' := adjointKernel K₁
  have hbC : ∀ i, bC i = conjLp (b i) := fun i ↦ by
    dsimp only [bC]; rw [hilbertBasisConj, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hdiag : ∀ i : ι, ⟪b i, (hsOp K₁ ∘L hsOp K₂) (b i)⟫_ℂ =
      ∑' j : ι, ⟪K₁', P (j, i)⟫_ℂ * ⟪P (j, i), K₂⟫_ℂ := fun i ↦ by
    rw [comp_apply, ← adjoint_inner_left, adjoint_hsIntegralCLM, ← b.tsum_inner_mul_inner]
    refine tsum_congr fun j ↦ ?_; congr 1
    · rw [← inner_conj_symm, inner_hs_eq_prodMul, HilbertBasis.prod_apply, hbC, inner_conj_symm]
    · rw [inner_hs_eq_prodMul, HilbertBasis.prod_apply, hbC]
  have hsum_prod : Summable fun p : ι × ι ↦ ⟪K₁', P p⟫_ℂ * ⟪P p, K₂⟫_ℂ :=
    Summable.of_norm_bounded (((HilbertBasis.summable_norm_sq_inner P K₁').add
      (HilbertBasis.summable_norm_sq_inner P K₂)).div_const 2) fun p ↦ by
        rw [norm_mul, norm_inner_symm]; nlinarith [sq_nonneg (‖⟪P p, K₁'⟫_ℂ‖ - ‖⟪P p, K₂⟫_ℂ‖)]
  have hsum_swap : Summable fun q : ι × ι ↦ ⟪K₁', P (q.2, q.1)⟫_ℂ * ⟪P (q.2, q.1), K₂⟫_ℂ :=
    hsum_prod.comp_injective (Equiv.prodComm ι ι).injective
  simp_rw [hdiag]
  rw [← hsum_swap.tsum_prod' (fun _ ↦ hsum_swap.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)]
  have heq : (∑' q : ι × ι, ⟪K₁', P (q.2, q.1)⟫_ℂ * ⟪P (q.2, q.1), K₂⟫_ℂ) =
      ∑' p : ι × ι, ⟪K₁', P p⟫_ℂ * ⟪P p, K₂⟫_ℂ :=
    Equiv.tsum_eq (Equiv.prodComm ι ι) (fun p : ι × ι ↦ ⟪K₁', P p⟫_ℂ * ⟪P p, K₂⟫_ℂ)
  rw [heq, P.tsum_inner_mul_inner K₁' K₂, L2.inner_def]
  exact integral_congr_ae ((coeFn_adjointKernel K₁).mono fun _ hp ↦ by
    dsimp only; rw [hp, RCLike.inner_apply', starRingEnd_self_apply])
/-- Summability of the diagonal trace of `hsIntegralCLM K₁ ∘L hsIntegralCLM K₂`. -/
theorem summable_inner_comp_hsIntegralCLM {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2)
    (K₁ K₂ : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure)) :
    Summable fun i : ι ↦ ⟪b i, (hsIntegralCLM K₁ ∘L hsIntegralCLM K₂) (b i)⟫_ℂ := by
  have hsq : ∀ K : HL2, Summable fun i : ι ↦ ‖hsOp K (b i)‖ ^ 2 := fun K ↦ by
    have he := hilbertSchmidtEnergy_hsIntegralCLM b K; rw [hilbertSchmidtEnergy_def] at he
    let g : ι → ℝ≥0 := fun i ↦ ⟨‖hsOp K (b i)‖ ^ 2, sq_nonneg _⟩
    refine (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := g)).mp ?_
    rw [show (fun i : ι ↦ (g i : ℝ≥0∞)) = fun i : ι ↦ ‖hsOp K (b i)‖ₑ ^ 2 from
      funext fun i ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; rfl, he]
    exact ENNReal.pow_ne_top eNorm_ne_top
  refine Summable.of_norm_bounded (((hsq (adjointKernel K₁)).add (hsq K₂)).div_const 2) fun i ↦ ?_
  rw [comp_apply, ← adjoint_inner_left, adjoint_hsIntegralCLM]
  nlinarith [norm_inner_le_norm (𝕜 := ℂ) (hsOp (adjointKernel K₁) (b i)) (hsOp K₂ (b i)),
    sq_nonneg (‖hsOp (adjointKernel K₁) (b i)‖ - ‖hsOp K₂ (b i)‖)]
/-- Basis-independent diagonal trace of a rank-one operator. -/
theorem tsum_inner_rankOne {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2) (v u : HalfLineL2) :
    ∑' i : ι, ⟪b i, InnerProductSpace.rankOne ℂ v u (b i)⟫_ℂ = ⟪u, v⟫_ℂ := by
  simpa only [rankOne_apply, inner_smul_right, mul_comm] using b.tsum_inner_mul_inner u v
/-- Summability of the diagonal trace of a rank-one operator. -/
theorem summable_inner_rankOne {ι : Type*} (b : HilbertBasis ι ℂ HalfLineL2) (v u : HalfLineL2) :
    Summable fun i : ι ↦ ⟪b i, InnerProductSpace.rankOne ℂ v u (b i)⟫_ℂ := by
  simpa only [rankOne_apply, inner_smul_right, mul_comm] using
    (b.hasSum_inner_mul_inner u v).summable

/-! ### Section 1: Signed and Unsigned Square-Root Potential Factors -/
theorem int_absV {V : ℝ → ℝ} (hV : IsL1Potential V) : Integrable (fun x ↦ |V x|) μH :=
  halfLineMeasure_def ▸ (isL1Potential_iff.mp hV).norm
/-- Signed square-root factor `u(x) = \mathrm{sgn}(V(x))\sqrt{|V(x)|}` of a real potential `V`. -/
noncomputable def potFactorU (V : ℝ → ℝ) (x : ℝ) : ℂ := by
  classical exact Complex.ofReal (if 0 ≤ V x then Real.sqrt (V x) else -Real.sqrt (-V x))
/-- Unsigned square-root factor `v(x) = \sqrt{|V(x)|}` of a real potential `V`. -/
noncomputable def potFactorV (V : ℝ → ℝ) (x : ℝ) : ℂ := (Real.sqrt |V x| : ℝ)
local notation "uF" => potFactorU
local notation "vF" => potFactorV
/-- Definitional unfolding of `potFactorV`. -/
theorem potFactorV_def (V : ℝ → ℝ) (x : ℝ) : potFactorV V x = (Real.sqrt |V x| : ℝ) := by
  rw [potFactorV]
/-- Value of `potFactorU` where `0 ≤ V x`. -/
theorem potFactorU_of_nonneg {V : ℝ → ℝ} {x : ℝ} (h : 0 ≤ V x) :
    potFactorU V x = (Real.sqrt (V x) : ℝ) := by
  classical rw [potFactorU]; exact congrArg Complex.ofReal (ite_eq_left_iff.mpr fun n ↦ absurd h n)
/-- Value of `potFactorU` where `V x < 0`. -/
theorem potFactorU_of_neg {V : ℝ → ℝ} {x : ℝ} (h : V x < 0) :
    potFactorU V x = (-Real.sqrt (-V x) : ℝ) := by
  classical rw [potFactorU]
  exact congrArg Complex.ofReal (ite_eq_right_iff.mpr fun hn ↦ absurd h (not_lt.mpr hn))
/-- Exact pointwise factorization `u(x) v(x) = V(x)`. -/
theorem potFactorU_mul_potFactorV (V : ℝ → ℝ) (x : ℝ) :
    potFactorU V x * potFactorV V x = (V x : ℂ) := by
  rw [potFactorV_def]; by_cases h : 0 ≤ V x
  · rw [potFactorU_of_nonneg h, ← Complex.ofReal_mul, abs_of_nonneg h, Real.mul_self_sqrt h]
  · push Not at h; rw [potFactorU_of_neg h, ← Complex.ofReal_mul, abs_of_neg h, neg_mul,
      Real.mul_self_sqrt (neg_nonneg.mpr h.le), neg_neg]
/-- Pointwise norm `\|u(x)\| = \sqrt{|V(x)|}`. -/
theorem norm_potFactorU (V : ℝ → ℝ) (x : ℝ) : ‖potFactorU V x‖ = Real.sqrt |V x| := by
  by_cases h : 0 ≤ V x
  · rw [potFactorU_of_nonneg h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · push Not at h; rw [potFactorU_of_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
/-- Pointwise norm `\|v(x)\| = \sqrt{|V(x)|}`. -/
theorem norm_potFactorV (V : ℝ → ℝ) (x : ℝ) : ‖potFactorV V x‖ = Real.sqrt |V x| := by
  rw [potFactorV_def, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
/-- Squared pointwise norm `\|u(x)\|^2 = |V(x)|`. -/
theorem norm_potFactorU_sq (V : ℝ → ℝ) (x : ℝ) : ‖potFactorU V x‖ ^ 2 = |V x| := by
  rw [norm_potFactorU, Real.sq_sqrt (abs_nonneg _)]
/-- Squared pointwise norm `\|v(x)\|^2 = |V(x)|`. -/
theorem norm_potFactorV_sq (V : ℝ → ℝ) (x : ℝ) : ‖potFactorV V x‖ ^ 2 = |V x| := by
  rw [norm_potFactorV, Real.sq_sqrt (abs_nonneg _)]
private lemma aem_V {V : ℝ → ℝ} (hV : IsL1Potential V) : AEMeasurable V μH :=
  halfLineMeasure_def ▸ (isL1Potential_iff.mp hV).aestronglyMeasurable.aemeasurable
theorem asm_u {V : ℝ → ℝ} (hV : IsL1Potential V) : AEStronglyMeasurable (uF V) μH := by
  classical
  rw [show uF V = fun x ↦ (((if 0 ≤ V x then Real.sqrt (V x) else -Real.sqrt (-V x)) : ℝ) : ℂ) from
    funext fun x ↦ by
      by_cases h : 0 ≤ V x; · rw [potFactorU_of_nonneg h, ite_eq_left_iff.mpr fun n ↦ absurd h n]
      · push Not at h
        rw [potFactorU_of_neg h, ite_eq_right_iff.mpr fun n ↦ absurd h (not_lt.mpr n)]]
  exact ((Complex.continuous_ofReal.measurable.comp (Measurable.ite measurableSet_Ici
    Real.continuous_sqrt.measurable (Real.continuous_sqrt.measurable.comp measurable_neg).neg)
    ).comp_aemeasurable (aem_V hV)).aestronglyMeasurable
theorem asm_v {V : ℝ → ℝ} (hV : IsL1Potential V) : AEStronglyMeasurable (vF V) μH := by
  rw [show vF V = fun x ↦ (Real.sqrt |V x| : ℂ) from funext (potFactorV_def V)]
  exact ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    continuous_abs.measurable)).comp_aemeasurable (aem_V hV)).aestronglyMeasurable
/-- For an `L^1` potential `V`, `u` lies in `L^2((0, \infty))`. -/
theorem memLp_potFactorU {V : ℝ → ℝ} (hV : IsL1Potential V) :
    MemLp (potFactorU V) 2 halfLineMeasure := (memLp_two_iff_integrable_sq_norm (asm_u hV)).mpr
  (by simpa only [norm_potFactorU_sq] using int_absV hV)
/-- For an `L^1` potential `V`, `v` lies in `L^2((0, \infty))`. -/
theorem memLp_potFactorV {V : ℝ → ℝ} (hV : IsL1Potential V) :
    MemLp (potFactorV V) 2 halfLineMeasure := (memLp_two_iff_integrable_sq_norm (asm_v hV)).mpr
  (by simpa only [norm_potFactorV_sq] using int_absV hV)

/-! ### Section 2: Free Dirichlet Green's Kernel, Real-Space Factorization, and Resolvent -/
/-- Free (`V = 0`) half-line Dirichlet Green's kernel `R_0^D(x, y; \zeta^2)`. -/
noncomputable def freeDirichletKernel (ζ : ℂ) (x y : ℝ) : ℂ :=
  dirichletKernel (freeJost ζ) (freeRegular ζ) 1 x y
local notation "fK" => freeDirichletKernel
/-- Definitional unfolding of `freeDirichletKernel`. -/
theorem freeDirichletKernel_def (ζ : ℂ) (x y : ℝ) : freeDirichletKernel ζ x y =
    dirichletKernel (freeJost ζ) (freeRegular ζ) 1 x y := by rw [freeDirichletKernel]
/-- Symmetry `R_0^D(x, y; \zeta^2) = R_0^D(y, x; \zeta^2)`. -/
theorem freeDirichletKernel_symm (ζ : ℂ) (x y : ℝ) : freeDirichletKernel ζ x y =
    freeDirichletKernel ζ y x := dirichletKernel_symm (freeJost ζ) (freeRegular ζ) 1 x y
/-- Explicit exponential formula for the free Dirichlet Green's kernel when `\zeta \neq 0`. -/
theorem freeDirichletKernel_eq {ζ : ℂ} (hζ : ζ ≠ 0) (x y : ℝ) : freeDirichletKernel ζ x y =
    (exp (I * ζ * ((x + y : ℝ) : ℂ)) - exp (I * ζ * ((|x - y| : ℝ) : ℂ))) / (2 * I * ζ) := by
  have hle : ∀ {a b : ℝ}, a ≤ b → fK ζ a b = (eIz(ζ, a + b) - eIz(ζ, |a - b|)) / (2 * I * ζ) :=
    fun {a b} hab ↦ by
      rw [freeDirichletKernel_def, dirichletKernel_of_le _ _ _ hab, div_one, freeRegular_def,
        freeJost_def, Complex.sin, abs_of_nonpos (sub_nonpos.mpr hab),
        show eIz(ζ, a + b) = exp (ζ * (a : ℂ) * I) * eIz(ζ, b) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring,
        show eIz(ζ, -(a - b)) = exp (-(ζ * (a : ℂ)) * I) * eIz(ζ, b) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
      field_simp [hζ, I_ne_zero]; rw [I_sq]; ring
  rcases le_total x y with h | h; · exact hle h
  rw [freeDirichletKernel_symm, hle h, add_comm y x, abs_sub_comm]
private lemma ζ_ne_zero {ζ : ℂ} (hζ : 0 < ζ.im) : ζ ≠ 0 := by rintro rfl; simp at hζ
theorem norm_exp_I_ofReal (ζ : ℂ) (t : ℝ) : ‖eIz(ζ, t)‖ = Real.exp (-ζ.im * t) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
/-- Pointwise exponential decay bound on `freeDirichletKernel`. -/
theorem norm_freeDirichletKernel_le {ζ : ℂ} (hζ : 0 < ζ.im) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖freeDirichletKernel ζ x y‖ ≤ Real.exp (-ζ.im * |x - y|) / ‖ζ‖ := by
  have hne := ζ_ne_zero hζ; rw [freeDirichletKernel_eq hne x y, norm_div,
    show ‖(2 * I * ζ : ℂ)‖ = 2 * ‖ζ‖ by simp [Complex.norm_I]]
  have habs : |x - y| ≤ x + y := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : ‖eIz(ζ, x + y)‖ ≤ Real.exp (-ζ.im * |x - y|) := by
    rw [norm_exp_I_ofReal]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hnum : ‖eIz(ζ, x + y) - eIz(ζ, |x - y|)‖ ≤ 2 * Real.exp (-ζ.im * |x - y|) := by
    linarith [norm_sub_le (eIz(ζ, x + y)) (eIz(ζ, |x - y|)), norm_exp_I_ofReal ζ |x - y|]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [(norm_pos_iff.mpr hne).ne'])
theorem ae_Ici_eq_Ioi {E : Type*} [Zero E] (g : ℝ → E) (x : ℝ) :
    (Ici x).indicator g =ᵐ[volume.restrict Ioi0] (Ioi x).indicator g := by
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ s ∂volume, s ≠ x by simp [ae_iff])] with s hs
  by_cases h : x < s
  · rw [Set.indicator_of_mem (mem_Ici.mpr h.le), Set.indicator_of_mem (mem_Ioi.mpr h)]
  · rw [Set.indicator_of_notMem (fun h' ↦ h (lt_of_le_of_ne h' hs.symm)), Set.indicator_of_notMem h]
/-- Exact real-space integral factorization of the free Dirichlet Green's kernel. -/
theorem freeDirichletKernel_eq_integral_add {ζ : ℂ} (hζ : 0 < ζ.im) {x y : ℝ}
    (hx : 0 ≤ x) (_hy : 0 ≤ y) : freeDirichletKernel ζ x y = (∫ s in Ioi (0 : ℝ),
      (Ici x).indicator (fun s ↦ exp (I * ζ * ((s - x : ℝ) : ℂ))) s *
      (Ici y).indicator (fun s ↦ exp (I * ζ * ((s - y : ℝ) : ℂ))) s) +
      exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ)) / (2 * I * ζ) := by
  have hne := ζ_ne_zero hζ; set m : ℝ := max x y
  have hre : (2 * I * ζ).re < 0 := by simp [Complex.mul_re, Complex.mul_im]; linarith
  have hprod : (fun s : ℝ ↦ (Ici x).indicator (fun s ↦ eIz(ζ, s - x)) s *
      (Ici y).indicator (fun s ↦ eIz(ζ, s - y)) s) = (Ici m).indicator (fun s : ℝ ↦
        exp (-(I * ζ * ((x + y : ℝ) : ℂ))) * exp (2 * I * ζ * (s : ℂ))) := by
    ext s; by_cases hms : m ≤ s
    · rw [Set.indicator_of_mem ((le_max_left x y).trans hms),
        Set.indicator_of_mem ((le_max_right x y).trans hms), Set.indicator_of_mem hms,
        ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    · symm; rw [Set.indicator_of_notMem hms]
      rcases lt_max_iff.mp (not_le.mp hms) with h | h <;>
        simp [Set.indicator_of_notMem, not_le.mpr h]
  have hm_eq : 2 * m - (x + y) = |x - y| := by
    dsimp only [m]; rcases le_total x y with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [hprod, integral_congr_ae (ae_Ici_eq_Ioi _ m), setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right (le_max_of_le_left hx), integral_const_mul,
    integral_exp_mul_complex_Ioi hre m, freeDirichletKernel_eq hne x y,
    show eIz(ζ, x) * eIz(ζ, y) = eIz(ζ, x + y) by rw [← Complex.exp_add]; congr 1; push_cast; ring,
    mul_div_assoc', mul_neg,
    show exp (-(I * ζ * ((x + y : ℝ) : ℂ))) * exp (2 * I * ζ * (m : ℂ)) = eIz(ζ, |x - y|) by
      rw [← Complex.exp_add]; congr 1; rw [← hm_eq]; push_cast; ring]; ring
theorem int_exp_neg_abs {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |x - y|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := x)]; exact IntegrableOn.union
    (IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hc x).const_mul (Real.exp (-c * x)))
      (fun y hy ↦ by rw [← Real.exp_add, abs_of_nonneg (sub_nonneg.mpr hy)]; congr 1; ring)
      measurableSet_Iic)
    (IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) x).const_mul
      (Real.exp (c * x))) (fun y hy ↦ by
        rw [← Real.exp_add, abs_of_neg (sub_neg.mpr hy)]; congr 1; ring) measurableSet_Ioi)
theorem integral_exp_neg_abs_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∫ y in Ioi0, Real.exp (-c * |x - y|) ≤ 2 / c := by
  have hf := int_exp_neg_abs hc x
  refine (setIntegral_le_integral hf (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := x), setIntegral_union (Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi hf.integrableOn hf.integrableOn,
    setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hy), show -c * (x - y) = -c * x + c * y by ring,
        Real.exp_add],
    integral_const_mul, integral_exp_mul_Iic hc x, mul_div_assoc', ← Real.exp_add,
    show -c * x + c * x = 0 by ring, Real.exp_zero,
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [abs_of_neg (sub_neg.mpr hy), show -c * -(x - y) = c * x + -c * y by ring, Real.exp_add],
    integral_const_mul, integral_exp_mul_Ioi (a := -c) (by linarith) x, mul_div_assoc', mul_neg,
    ← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]; field_simp [hc.ne']; ring
private lemma cont_freeJost (ζ : ℂ) : Continuous (freeJost ζ) := by
  rw [show freeJost ζ = fun x : ℝ ↦ eIz(ζ, x) from funext (freeJost_def ζ)]; fun_prop
private lemma cont_freeRegular (ζ : ℂ) : Continuous (freeRegular ζ) := by
  rw [show freeRegular ζ = fun x : ℝ ↦ sin (ζ * (x : ℂ)) / ζ from funext (freeRegular_def ζ)]
  fun_prop
theorem meas_fK (ζ : ℂ) : Measurable (Function.uncurry (fK ζ)) := by
  classical
  rw [show Function.uncurry (fK ζ) = fun p : ℝ × ℝ ↦
      if p.1 ≤ p.2 then freeRegular ζ p.1 * freeJost ζ p.2 / 1
      else freeJost ζ p.1 * freeRegular ζ p.2 / 1 from funext fun p ↦ by
        simp [Function.uncurry, freeDirichletKernel_def, dirichletKernel_def]]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    ((((cont_freeRegular ζ).measurable.comp measurable_fst).mul
      ((cont_freeJost ζ).measurable.comp measurable_snd)).div_const _)
    ((((cont_freeJost ζ).measurable.comp measurable_fst).mul
      ((cont_freeRegular ζ).measurable.comp measurable_snd)).div_const _)
private noncomputable def schurB (ζ : ℂ) (hζ : 0 < ζ.im) : ℝ≥0 :=
  ⟨2 / (ζ.im * ‖ζ‖), by have := ζ_ne_zero hζ; positivity⟩
private lemma schur_row_fK {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∀ᵐ x ∂μH, ∫⁻ y : ℝ, ‖fK ζ x y • ContinuousLinearMap.id ℂ ℂ‖ₑ ∂μH ≤ (schurB ζ hζ : ℝ≥0∞) := by
  have hne := ζ_ne_zero hζ; filter_upwards [ae_pos_μH] with x hx
  have hle : ∫⁻ y : ℝ, ‖fK ζ x y • ContinuousLinearMap.id ℂ ℂ‖ₑ ∂μH ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (‖ζ‖⁻¹) * ENNReal.ofReal (Real.exp (-ζ.im * |x - y|)) ∂μH :=
    lintegral_mono_ae (ae_pos_μH.mono fun y hy ↦ by
      rw [← ofReal_norm, norm_smul, norm_id, mul_one, ← ENNReal.ofReal_mul (by positivity),
        ← div_eq_inv_mul]
      exact ENNReal.ofReal_le_ofReal (norm_freeDirichletKernel_le hζ hx.le hy.le))
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-ζ.im * |x - y|)) ∂μH ≤
      ENNReal.ofReal (2 / ζ.im) := by
    rw [halfLineMeasure_def, ← ofReal_integral_eq_lintegral_ofReal
      (int_exp_neg_abs hζ x).integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (integral_exp_neg_abs_le hζ x)
  calc ∫⁻ y : ℝ, ‖fK ζ x y • ContinuousLinearMap.id ℂ ℂ‖ₑ ∂μH
      ≤ ENNReal.ofReal (‖ζ‖⁻¹) * ENNReal.ofReal (2 / ζ.im) :=
        (hle.trans_eq (lintegral_const_mul _ (by fun_prop))).trans (mul_le_mul_right hlint _)
    _ = (schurB ζ hζ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        congr 1; apply Subtype.ext; change ‖ζ‖⁻¹ * (2 / ζ.im) = 2 / (ζ.im * ‖ζ‖); ring
private lemma schur_col_fK {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∀ᵐ y ∂μH, ∫⁻ x : ℝ, ‖fK ζ x y • ContinuousLinearMap.id ℂ ℂ‖ₑ ∂μH ≤ (schurB ζ hζ : ℝ≥0∞) :=
  (schur_row_fK hζ).mono fun y hy ↦ by simpa only [freeDirichletKernel_symm ζ _ y] using hy
private lemma asm_fK_clm (ζ : ℂ) : AEStronglyMeasurable
    (Function.uncurry fun x y : ℝ ↦ fK ζ x y • ContinuousLinearMap.id ℂ ℂ) μH2 :=
  ((continuous_id.smul continuous_const).measurable.comp (meas_fK ζ)).aestronglyMeasurable
/-- Bounded free Dirichlet resolvent operator `R_0^D(\zeta^2)` on `HalfLineL2`. -/
noncomputable def freeDirichletResOp (ζ : ℂ) : HalfLineL2 →L[ℂ] HalfLineL2 := by
  classical
  exact if hζ : 0 < ζ.im then TauCeti.integralOperatorLp
    (fun x y : ℝ ↦ fK ζ x y • ContinuousLinearMap.id ℂ ℂ) 2 (asm_fK_clm ζ)
    (schur_row_fK hζ) (schur_col_fK hζ) else 0
/-- Integral representation of `freeDirichletResOp ζ f` for `0 < \mathrm{Im}(\zeta)`. -/
theorem freeDirichletResOp_ae_eq {ζ : ℂ} (hζ : 0 < ζ.im) (f : HalfLineL2) :
    (freeDirichletResOp ζ f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x ↦ ∫ y in Ioi (0 : ℝ), freeDirichletKernel ζ x y * f y := by
  classical rw [freeDirichletResOp, dite_eq_left_of_eq_true (eq_true hζ)]
  filter_upwards [TauCeti.coeFn_integralOperatorLp (u := f) (hK := asm_fK_clm ζ)
    (hA := schur_row_fK hζ) (hB := schur_col_fK hζ)] with x hx
  rw [hx]; change ∫ y in Ioi0, _ = _; simp only [smul_apply, id_apply, smul_eq_mul]
/-- Operator-norm bound `\|R_0^D(\zeta^2)\| \le 2 / (\mathrm{Im}(\zeta)\|\zeta\|)`. -/
theorem norm_freeDirichletResOp_le {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖freeDirichletResOp ζ‖ ≤ 2 / (ζ.im * ‖ζ‖) := by
  classical rw [freeDirichletResOp, dite_eq_left_of_eq_true (eq_true hζ)]
  exact (TauCeti.norm_integralOperatorLp_le_max (p := 2) (hK := asm_fK_clm ζ)
    (hA := schur_row_fK hζ) (hB := schur_col_fK hζ)).trans_eq (by rw [max_self]; rfl)
private lemma hasDerivAt_W2 {ζ₁ ζ₂ : ℂ} {u u' v v' : ℝ → ℂ}
    (hu : IsSchrodingerSolOn (fun _ ↦ 0) ζ₁ u u' univ)
    (hv : IsSchrodingerSolOn (fun _ ↦ 0) ζ₂ v v' univ) (s : ℝ) :
    HasDerivAt (wronskian u u' v v') ((ζ₁ ^ 2 - ζ₂ ^ 2) * (u s * v s)) s := by
  rw [show wronskian u u' v v' = fun t ↦ u t * v' t - u' t * v t from
    funext (wronskian_apply _ _ _ _)]
  exact (((hasDerivWithinAt_univ.mp (isSchrodingerSolOn_iff.mp hu s (mem_univ s)).1).mul
      (hasDerivWithinAt_univ.mp (isSchrodingerSolOn_iff.mp hv s (mem_univ s)).2)).sub
    ((hasDerivWithinAt_univ.mp (isSchrodingerSolOn_iff.mp hu s (mem_univ s)).2).mul
      (hasDerivWithinAt_univ.mp (isSchrodingerSolOn_iff.mp hv s (mem_univ s)).1))).congr_deriv
    (by simp only [Complex.ofReal_zero]; ring)
private lemma fK_resolvent_of_le {ζ₁ ζ₂ : ℂ} (hζ₁ : 0 < ζ₁.im) (hζ₂ : 0 < ζ₂.im)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    fK ζ₁ x y - fK ζ₂ x y = (ζ₁ ^ 2 - ζ₂ ^ 2) * ∫ s in Ioi0, fK ζ₁ x s * fK ζ₂ s y := by
  have hne₁ := ζ_ne_zero hζ₁; have hne₂ := ζ_ne_zero hζ₂
  have hcθ₁ := cont_freeJost ζ₁; have hcφ₁ := cont_freeRegular ζ₁; have hcφ₂ := cont_freeRegular ζ₂
  have hJ : IntegrableOn (fun s : ℝ ↦ freeJost ζ₁ s * freeJost ζ₂ s) (Ioi y) volume := by
    rw [show (fun s : ℝ ↦ freeJost ζ₁ s * freeJost ζ₂ s) = fun s : ℝ ↦ eIz(ζ₁ + ζ₂, s) from
      funext fun s ↦ by rw [freeJost_def, freeJost_def, ← Complex.exp_add]; congr 1; ring]
    exact integrableOn_exp_mul_complex_Ioi (by simp [Complex.mul_re, Complex.add_im]; linarith) y
  have hWt : Tendsto (wronskian (freeJost ζ₁) (freeJostDeriv ζ₁) (freeJost ζ₂) (freeJostDeriv ζ₂))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    rw [show (fun s : ℝ ↦ ‖wronskian (freeJost ζ₁) (freeJostDeriv ζ₁) (freeJost ζ₂)
        (freeJostDeriv ζ₂) s‖) = fun s ↦ ‖I * (ζ₂ - ζ₁)‖ * Real.exp (-(ζ₁.im + ζ₂.im) * s) from
      funext fun s ↦ by
        rw [wronskian_apply, freeJost_def, freeJostDeriv_def, freeJost_def, freeJostDeriv_def,
          show eIz(ζ₁, s) * (I * ζ₂ * eIz(ζ₂, s)) - I * ζ₁ * eIz(ζ₁, s) * eIz(ζ₂, s) =
            (I * (ζ₂ - ζ₁)) * eIz(ζ₁ + ζ₂, s) by
            rw [show eIz(ζ₁ + ζ₂, s) = eIz(ζ₁, s) * eIz(ζ₂, s) by
              rw [← Complex.exp_add]; congr 1; ring]; ring,
          norm_mul, norm_exp_I_ofReal, Complex.add_im]]
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -(ζ₁.im + ζ₂.im) < 0))).const_mul _)
  have hk1 : ∀ s ∈ Ioc 0 x, fK ζ₁ x s * fK ζ₂ s y =
      freeJost ζ₁ x * freeJost ζ₂ y * (freeRegular ζ₁ s * freeRegular ζ₂ s) := fun s hs ↦ by
    rw [freeDirichletKernel_def, freeDirichletKernel_def, dirichletKernel_symm _ _ 1 x s,
      dirichletKernel_of_le _ _ _ hs.2, dirichletKernel_of_le _ _ _ (hs.2.trans hxy)]; simp; ring
  have hk2 : ∀ s ∈ Ioc x y, fK ζ₁ x s * fK ζ₂ s y =
      freeRegular ζ₁ x * freeJost ζ₂ y * (freeJost ζ₁ s * freeRegular ζ₂ s) := fun s hs ↦ by
    rw [freeDirichletKernel_def, freeDirichletKernel_def, dirichletKernel_of_le _ _ _ hs.1.le,
      dirichletKernel_of_le _ _ _ hs.2]; simp; ring
  have hk3 : ∀ s ∈ Ioi y, fK ζ₁ x s * fK ζ₂ s y =
      freeRegular ζ₁ x * freeRegular ζ₂ y * (freeJost ζ₁ s * freeJost ζ₂ s) := fun s hs ↦ by
    rw [freeDirichletKernel_def, freeDirichletKernel_def,
      dirichletKernel_of_le _ _ _ (hxy.trans hs.le), dirichletKernel_of_gt _ _ _ hs]; simp; ring
  have hIoc : ∀ {a b : ℝ} {g : ℝ → ℂ}, Continuous g →
      (∀ s ∈ Ioc a b, fK ζ₁ x s * fK ζ₂ s y = g s) →
      IntegrableOn (fun s ↦ fK ζ₁ x s * fK ζ₂ s y) (Ioc a b) volume := fun hc h ↦
    IntegrableOn.congr_fun (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun s hs ↦ (h s hs).symm) measurableSet_Ioc
  have hi1 := hIoc ((hcφ₁.mul hcφ₂).const_mul _) hk1
  have hi2 := hIoc ((hcθ₁.mul hcφ₂).const_mul _) hk2
  have hi3 : IntegrableOn (fun s ↦ fK ζ₁ x s * fK ζ₂ s y) (Ioi y) volume :=
    IntegrableOn.congr_fun (hJ.const_mul _) (fun s hs ↦ (hk3 s hs).symm) measurableSet_Ioi
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_W2
    (isSchrodingerSolOn_freeRegular hne₁) (isSchrodingerSolOn_freeRegular hne₂) s)
    (((hcφ₁.mul hcφ₂).const_mul _).intervalIntegrable 0 x)
  rw [intervalIntegral.integral_const_mul, show wronskian (freeRegular ζ₁) (freeRegularDeriv ζ₁)
    (freeRegular ζ₂) (freeRegularDeriv ζ₂) 0 = 0 by simp [wronskian_apply], sub_zero] at hftc1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_W2
    (isSchrodingerSolOn_freeJost ζ₁) (isSchrodingerSolOn_freeRegular hne₂) s)
    (((hcθ₁.mul hcφ₂).const_mul _).intervalIntegrable x y)
  have hftc3 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hasDerivAt_W2
    (isSchrodingerSolOn_freeJost ζ₁) (isSchrodingerSolOn_freeJost ζ₂) s) (hJ.const_mul _) hWt
  rw [intervalIntegral.integral_const_mul] at hftc2; rw [integral_const_mul, zero_sub] at hftc3
  rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1
      (by rw [← Ioc_union_Ioi_eq_Ioi hxy]; exact hi2.union hi3),
    ← Ioc_union_Ioi_eq_Ioi hxy, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi2 hi3,
    setIntegral_congr_fun measurableSet_Ioc hk1, integral_const_mul,
    ← intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc hk2,
    integral_const_mul, ← intervalIntegral.integral_of_le hxy,
    setIntegral_congr_fun measurableSet_Ioi hk3, integral_const_mul, freeDirichletKernel_def,
    freeDirichletKernel_def, dirichletKernel_of_le _ _ _ hxy, dirichletKernel_of_le _ _ _ hxy]
  have hW1 := wronskian_freeJost_freeRegular ζ₁ x; have hW2 := wronskian_freeJost_freeRegular ζ₂ y
  simp only [div_one, wronskian_apply] at hW1 hW2 hftc1 hftc2 hftc3 ⊢
  linear_combination -freeJost ζ₁ x * freeJost ζ₂ y * hftc1 -
    freeRegular ζ₁ x * freeJost ζ₂ y * hftc2 - freeRegular ζ₁ x * freeRegular ζ₂ y * hftc3 -
    freeRegular ζ₁ x * freeJost ζ₁ y * hW2 + freeJost ζ₂ y * freeRegular ζ₂ x * hW1
/-- Kernel-level first resolvent identity for `freeDirichletKernel`. -/
theorem freeDirichletKernel_first_resolvent {ζ₁ ζ₂ : ℂ} (hζ₁ : 0 < ζ₁.im) (hζ₂ : 0 < ζ₂.im)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    freeDirichletKernel ζ₁ x y - freeDirichletKernel ζ₂ x y =
      (ζ₁ ^ 2 - ζ₂ ^ 2) * ∫ s in Ioi (0 : ℝ),
        freeDirichletKernel ζ₁ x s * freeDirichletKernel ζ₂ s y := by
  rcases le_total x y with h | h; · exact fK_resolvent_of_le hζ₁ hζ₂ hx h
  have h' := fK_resolvent_of_le hζ₂ hζ₁ hy h
  rw [freeDirichletKernel_symm ζ₂ y x, freeDirichletKernel_symm ζ₁ y x,
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [freeDirichletKernel_symm ζ₂ y s, freeDirichletKernel_symm ζ₁ s x, mul_comm]] at h'
  linear_combination -h'
private lemma memLp_fK_row {ζ : ℂ} (hζ : 0 < ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    MemLp (fun y : ℝ ↦ fK ζ x y) 2 μH := by
  have ham : AEStronglyMeasurable (fun y : ℝ ↦ fK ζ x y) μH :=
    ((meas_fK ζ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm ham]
  refine (show Integrable (fun y : ℝ ↦ Real.exp (-(2 * ζ.im) * |x - y|) / ‖ζ‖ ^ 2) μH by
    rw [halfLineMeasure_def]; exact ((int_exp_neg_abs (by linarith) x).div_const _).integrableOn
    ).mono' (ham.norm.pow 2) (ae_pos_μH.mono fun y hy ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_freeDirichletKernel_le hζ hx hy.le) 2).trans_eq
    (by rw [div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
/-- First resolvent identity for the bounded free Dirichlet resolvent operator. -/
theorem freeDirichletResOp_first_resolvent {ζ₁ ζ₂ : ℂ} (hζ₁ : 0 < ζ₁.im) (hζ₂ : 0 < ζ₂.im) :
    freeDirichletResOp ζ₁ - freeDirichletResOp ζ₂ =
      (ζ₁ ^ 2 - ζ₂ ^ 2) • (freeDirichletResOp ζ₁ ∘L freeDirichletResOp ζ₂) := by
  ext1 f; refine Lp.ext ?_; set R₁ := freeDirichletResOp ζ₁; set R₂ := freeDirichletResOp ζ₂
  have h1 := freeDirichletResOp_ae_eq hζ₁ f; have h2 := freeDirichletResOp_ae_eq hζ₂ f
  have h12 := freeDirichletResOp_ae_eq hζ₁ (R₂ f)
  have hsm : (((ζ₁ ^ 2 - ζ₂ ^ 2) • (R₁ ∘L R₂)) f : ℝ → ℂ) =ᵐ[μH]
      fun x ↦ (ζ₁ ^ 2 - ζ₂ ^ 2) * R₁ (R₂ f) x :=
    (Lp.coeFn_smul (ζ₁ ^ 2 - ζ₂ ^ 2) (R₁ (R₂ f))).mono fun _ h ↦ by
      simpa only [smul_apply, comp_apply, Pi.smul_apply, smul_eq_mul] using h
  have hK2_abs : MemLp (fun s : ℝ ↦ ∫ y : ℝ, ‖fK ζ₂ s y‖ * ‖f y‖ ∂μH) 2 μH := by
    have hK2_am : AEStronglyMeasurable
        (Function.uncurry fun s y : ℝ ↦ ‖fK ζ₂ s y‖ • ContinuousLinearMap.id ℝ ℝ) μH2 :=
      ((continuous_id.smul continuous_const).measurable.comp (meas_fK ζ₂).norm).aestronglyMeasurable
    have hA : ∀ᵐ s ∂μH, ∫⁻ y : ℝ, ‖‖fK ζ₂ s y‖ • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂μH ≤
        (schurB ζ₂ hζ₂ : ℝ≥0∞) := (schur_row_fK hζ₂).mono fun s hs ↦
      le_trans (le_of_eq (lintegral_congr fun y ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_smul, norm_smul, norm_id, norm_id, mul_one, mul_one,
          Real.norm_of_nonneg (norm_nonneg _)])) hs
    simpa only [smul_apply, id_apply, smul_eq_mul] using
      TauCeti.memLp_integral_apply hK2_am (Lp.memLp f).norm (by norm_num) hA
        (hA.mono fun y hy ↦ by simpa only [freeDirichletKernel_symm ζ₂ _ y] using hy)
  filter_upwards [Lp.coeFn_sub (R₁ f) (R₂ f), h1, h2, hsm, h12, ae_pos_μH] with x hsub h1x h2x
      hsmx h12x hxp
  change (R₁ f - R₂ f) x = _; rw [hsub, Pi.sub_apply, h1x, h2x, hsmx, h12x]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ fK ζ₁ x p.1 * (fK ζ₂ p.1 p.2 * f p.2)) μH2 := by
    have ham_p : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fK ζ₁ x p.1 * (fK ζ₂ p.1 p.2 * f p.2)) μH2 :=
      (((meas_fK ζ₁).comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable).mul
        ((meas_fK ζ₂).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd)
    rw [integrable_prod_iff ham_p]
    refine ⟨ae_pos_μH.mono fun s hs ↦ ((memLp_fK_row hζ₂ hs.le).integrable_mul (Lp.memLp f)
        |>.const_mul (fK ζ₁ x s)).congr (ae_of_all _ fun _ ↦ rfl),
      ((memLp_fK_row hζ₁ hxp.le).norm.integrable_mul hK2_abs).congr (ae_of_all _ fun s ↦ by
        dsimp only [Pi.mul_apply]; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [norm_mul]))⟩
  have hrhs : (∫ s in Ioi0, fK ζ₁ x s * R₂ f s) =
      ∫ y in Ioi0, (∫ s in Ioi0, fK ζ₁ x s * fK ζ₂ s y) * f y := by
    change (∫ s, fK ζ₁ x s * R₂ f s ∂μH) = ∫ y, (∫ s, fK ζ₁ x s * fK ζ₂ s y ∂μH) * f y ∂μH
    have hcongr : (∫ s, fK ζ₁ x s * R₂ f s ∂μH) =
        ∫ s, ∫ y, fK ζ₁ x s * (fK ζ₂ s y * f y) ∂μH ∂μH :=
      integral_congr_ae (h2.mono fun s hs ↦ by
        dsimp only; rw [hs, ← halfLineMeasure_def, ← integral_const_mul])
    rw [hcongr, integral_integral_swap (f := fun s y ↦ fK ζ₁ x s * (fK ζ₂ s y * f y)) hprod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hi : ∀ {ζ : ℂ}, 0 < ζ.im → Integrable (fun y ↦ fK ζ x y * f y) (volume.restrict Ioi0) :=
    fun hζ ↦ halfLineMeasure_def ▸ (memLp_fK_row hζ hxp.le).integrable_mul (Lp.memLp f)
  rw [hrhs, ← integral_const_mul, ← integral_sub (hi hζ₁) (hi hζ₂)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  linear_combination freeDirichletKernel_first_resolvent hζ₁ hζ₂ hxp.le hy.le * f y


end Papers.arxiv_2301_11388

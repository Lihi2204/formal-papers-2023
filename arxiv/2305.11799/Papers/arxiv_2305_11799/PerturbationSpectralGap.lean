module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v4), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import PaperLib.Analysis.Spectral.NeumannSpectrum.IntervalRectangle
public import Papers.arxiv_2305_11799.Perturbation

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Spectral Gap of `2π²` Beyond the Double Eigenvalue `μ₂(Q) = μ₃(Q) = π²`

Constructs the `W^{1,2}(Q)` eigenfunctions `squareEig1W1p` (`√2 cos(π x)`) and
`squareEig2W1p` (`√2 cos(π y)`), proves their weak Neumann eigenvalue equations via Meyers–Serrin
approximation and Fubini + 1D integration by parts, proves `2π² ≤ μ₄(Q)`, and deduces the
Poincaré-type spectral gap `2π² ‖w‖²_{L²(Q)} ≤ ‖∇w‖²_{L²(Q)}` for every `w ∈ W^{1,2}(Q)`
orthogonal in `L²(Q)` to `{1, u₁, u₂}`.

## Main declarations

* `Papers.arxiv_2305_11799.squareEig1W1p`, `squareEig2W1p`: Sobolev `W^{1,2}(Q)` eigenfunctions
  for `μ₂(Q) = μ₃(Q) = π²`.
* `Papers.arxiv_2305_11799.two_mul_pi_sq_le_grad_sq_of_ortho`: `2π²` orthogonal-complement
  spectral gap on `W^{1,2}(Q)`.

## Source correspondence

Rigorizes the spectral-gap step in Section 5 (`main.tex:960-1003`) of
`main.tex` (`arXiv:2305.11799v4`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

section SquareSpectralGap

/-- First `L²(Q)`-normalized Neumann eigenfunction `u₁(x, y) = √2 cos(π x)` as a `W^{1,2}(Q)`
element. -/
def squareEig1W1p : W1p volume unitSquareOpen 2 := cosTrial (Real.sqrt 2) 0

/-- Almost-everywhere value representative of `squareEig1W1p` on `unitSquareOpen`. -/
theorem value_squareEig1W1p_ae :
    W1p.value squareEig1W1p =ᵐ[volume.restrict (unitSquareOpen : Set E2)] squareEig1 := by
  refine (value_cosTrial_ae (Real.sqrt 2) 0).mono fun y hy ↦ ?_
  dsimp only [squareEig1W1p]
  rw [hy]; simp [squareEig1_apply]

/-- Almost-everywhere weak gradient representative of `squareEig1W1p` on `unitSquareOpen`. -/
theorem gradient_squareEig1W1p_ae :
    W1p.gradient squareEig1W1p =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ !₂[-Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 0), 0] := by
  refine (gradient_cosTrial_ae (Real.sqrt 2) 0).mono fun y hy ↦ ?_
  dsimp only [squareEig1W1p]
  rw [hy]; ext i; fin_cases i <;> simp

/-- Second `L²(Q)`-normalized Neumann eigenfunction `u₂(x, y) = √2 cos(π y)` as a `W^{1,2}(Q)`
element. -/
def squareEig2W1p : W1p volume unitSquareOpen 2 := cosTrial 0 (Real.sqrt 2)

/-- Almost-everywhere value representative of `squareEig2W1p` on `unitSquareOpen`. -/
theorem value_squareEig2W1p_ae :
    W1p.value squareEig2W1p =ᵐ[volume.restrict (unitSquareOpen : Set E2)] squareEig2 := by
  refine (value_cosTrial_ae 0 (Real.sqrt 2)).mono fun y hy ↦ ?_
  dsimp only [squareEig2W1p]
  rw [hy]; simp [squareEig2_apply]

/-- Almost-everywhere weak gradient representative of `squareEig2W1p` on `unitSquareOpen`. -/
theorem gradient_squareEig2W1p_ae :
    W1p.gradient squareEig2W1p =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ !₂[0, -Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 1)] := by
  refine (gradient_cosTrial_ae 0 (Real.sqrt 2)).mono fun y hy ↦ ?_
  dsimp only [squareEig2W1p]
  rw [hy]; ext i; fin_cases i <;> simp

private theorem unitSquareOpen_eq_rectangleOpen :
    unitSquareOpen = NeumannSpectrum.rectangleOpen 0 1 0 1 :=
  Opens.ext ((squareOpen_def 1).trans (NeumannSpectrum.coe_rectangleOpen 0 1 0 1).symm)

private theorem isCompactOperator_valueL_unitSquareOpen :
    IsCompactOperator
      (W1p.valueL (mu := volume) (Omega := unitSquareOpen) (p := 2)) := by
  rw [unitSquareOpen_eq_rectangleOpen]
  exact NeumannSpectrum.isCompactOperator_valueL_rectangleOpen zero_lt_one zero_lt_one

/-- Fourth Neumann eigenvalue lower bound `2π² ≤ μ₄(Q)` (`0`-indexed `neumannEigenvalue Q 3`). -/
theorem two_mul_pi_sq_le_neumannEigenvalue_unitSquareOpen_three :
    2 * Real.pi ^ 2 ≤ TauCeti.PDE.neumannEigenvalue unitSquareOpen 3 := by
  rw [unitSquareOpen_eq_rectangleOpen]
  by_contra hlt
  push Not at hlt
  have hcnt_ge : 4 ≤ TauCeti.PDE.neumannCounting
      (NeumannSpectrum.rectangleOpen 0 1 0 1) (2 * Real.pi ^ 2) := by
    rw [TauCeti.PDE.neumannEigenvalue_lt_iff (n := 2) (by decide)
      (NeumannSpectrum.nonempty_rectangleOpen zero_lt_one zero_lt_one)
      (by convert NeumannSpectrum.isCompactOperator_valueL_rectangleOpen zero_lt_one zero_lt_one)
      3 (2 * Real.pi ^ 2)] at hlt
    exact hlt
  have hcnt_eq : TauCeti.PDE.neumannCounting
      (NeumannSpectrum.rectangleOpen 0 1 0 1) (2 * Real.pi ^ 2) =
      ({p : ℕ × ℕ |
        ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * Real.pi ^ 2 < 2 * Real.pi ^ 2}).ncard := by
    rw [NeumannSpectrum.rectangleOpen_def, TauCeti.PDE.neumannCounting_prodOpen le_rfl le_rfl
      (NeumannSpectrum.nonempty_intervalOpen zero_lt_one)
      (NeumannSpectrum.nonempty_intervalOpen zero_lt_one)
      (NeumannSpectrum.isCompactOperator_valueL_intervalOpen zero_lt_one)
      (NeumannSpectrum.isCompactOperator_valueL_intervalOpen zero_lt_one)
      (2 * Real.pi ^ 2)]
    congr 1; ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, NeumannSpectrum.neumannEigenvalue_intervalOpen zero_lt_one,
      sub_zero, div_one, mul_pow]
    ring_nf
  rw [hcnt_eq] at hcnt_ge
  let T : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}
  have hsub : {p : ℕ × ℕ | ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * Real.pi ^ 2 < 2 * Real.pi ^ 2} ⊆
      (T : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ hp; simp only [Set.mem_ofPred_eq] at hp
    have hsum_lt : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 < 2 :=
      lt_of_mul_lt_mul_right hp (sq_pos_of_pos Real.pi_pos).le
    have hi_lt : i < 2 := by
      by_contra h
      have h2 : (4 : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (not_lt.mp h) 2
      linarith [sq_nonneg (j : ℝ)]
    have hj_lt : j < 2 := by
      by_contra h
      have h2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (not_lt.mp h) 2
      linarith [sq_nonneg (i : ℝ)]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [T]
    · simp [T]
    · simp [T]
    · norm_num at hsum_lt
  have hle3 :
      ({p : ℕ × ℕ | ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * Real.pi ^ 2 < 2 * Real.pi ^ 2}).ncard
        ≤ 3 := by
    refine (Set.ncard_le_ncard hsub T.finite_toSet).trans_eq ?_
    rw [Set.ncard_coe_finset]; decide
  omega

private def sqEquivProd : E2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun y ↦ WithLp.toLp 2 (y 0, y 1)
      invFun := fun p ↦ !₂[p.ofLp.1, p.ofLp.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun y ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
    (fun y ↦ by rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl)
    (fun p ↦ by rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl)

private def sqMeasEquivProd : E2 ≃ᵐ ℝ × ℝ where
  toFun y := (y 0, y 1)
  invFun p := !₂[p.1, p.2]
  left_inv y := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurable
  measurable_invFun := by
    change Measurable (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : E2))
    have heq : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : E2)) =
        fun p ↦ p.1 • (!₂[1, 0] : E2) + p.2 • (!₂[0, 1] : E2) := by
      ext p i; fin_cases i <;> simp
    rw [heq]; fun_prop

private theorem measurePreserving_sqMeasEquivProd_symm_restrict :
    MeasurePreserving sqMeasEquivProd.symm
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
      (volume.restrict (unitSquareOpen : Set E2)) := by
  have hmp : MeasurePreserving sqMeasEquivProd.symm (volume.prod volume) volume :=
    sqEquivProd.symm.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)
  have hpre : sqMeasEquivProd.symm ⁻¹' (unitSquareOpen : Set E2) =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext p; simp [sqMeasEquivProd, squareOpen_def, mem_prod, mem_Ioo]; tauto
  rw [Measure.prod_restrict, ← hpre]
  exact hmp.restrict_preimage unitSquareOpen.isOpen.measurableSet

private theorem tendsto_Ioc_eps_prod {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    {ε : ℕ → ℝ} (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ,
        (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ F (x, p.2)) p.1 ∂
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
      atTop (𝓝 (∫ p : ℝ × ℝ, F p ∂
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))) := by
  have h1mε_tend : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_tend
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖F p‖)
    (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ .of_forall fun p ↦ ?_) hF.norm ?_
  · have hpre :
        (fun p : ℝ × ℝ ↦ (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ F (x, p.2)) p.1) =
          (Ioc (ε n) (1 - ε n) ×ˢ univ).indicator F := by
      ext p; by_cases hp : p.1 ∈ Ioc (ε n) (1 - ε n) <;> simp [hp]
    rw [hpre]
    exact hF.aestronglyMeasurable.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  · by_cases hp : p.1 ∈ Ioc (ε n) (1 - ε n)
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hev : ∀ᶠ n in atTop, p.1 ∈ Ioc (ε n) (1 - ε n) := by
      have h1 : ∀ᶠ n in atTop, ε n < p.1 := (tendsto_order.mp hε_tend).2 p.1 hp.1.1
      have h2 : ∀ᶠ n in atTop, p.1 < 1 - ε n := (tendsto_order.mp h1mε_tend).1 p.1 hp.1.2
      filter_upwards [h1, h2] with n hn1 hn2
      exact ⟨hn1, hn2.le⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [Set.indicator_of_mem hn]

private theorem abs_intervalIntegral_le_integral_abs_restrict {g : ℝ → ℝ} {x₀ x : ℝ}
    (hg : Integrable g (volume.restrict (Ioo (0 : ℝ) 1)))
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |∫ t in x₀..x, g t| ≤ ∫ t, |g t| ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hsub : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b →
      Ioc a b ⊆ Ioo (0 : ℝ) 1 := fun a b ha hb _ t ht ↦
    ⟨lt_of_lt_of_le ha.1 ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩
  rcases le_total x₀ x with hle | hle
  · rw [intervalIntegral.integral_of_le hle]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_set hg.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (hsub x₀ x hx₀ hx hle)))
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_set hg.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (hsub x x₀ hx hx₀ hle)))

/-- Weak Neumann equation for `squareEig1W1p` on `Q = (0, 1)²` with eigenvalue `π²`. -/
theorem neumannDirichletBilin_squareEig1W1p (v : W1p volume unitSquareOpen 2) :
    TauCeti.PDE.neumannDirichletBilin unitSquareOpen squareEig1W1p v =
      Real.pi ^ 2 * TauCeti.PDE.neumannL2Bilin unitSquareOpen squareEig1W1p v := by
  let μQ := volume.restrict (unitSquareOpen : Set E2)
  let μ01 := volume.restrict (Ioo (0 : ℝ) 1)
  let mp := measurePreserving_sqMeasEquivProd_symm_restrict
  let L : W1p volume unitSquareOpen 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient squareEig1W1p)).comp W1p.gradientL -
      (Real.pi ^ 2) • ((innerSL ℝ (W1p.value squareEig1W1p)).comp W1p.valueL)
  suffices hL0 : L v = 0 by
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.gradientL_apply, W1p.valueL_apply, smul_eq_mul] at hL0
    rw [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.PDE.neumannL2Bilin_apply]
    linarith
  exact closure_minimal (fun (w' : TauCeti.Wkp volume unitSquareOpen 2 1) hw' ↦ by
    obtain ⟨f, hf, hwf⟩ := hw'
    rw [TauCeti.Wkp.value_one] at hwf
    let w1 : W1p volume unitSquareOpen 2 := w'
    have hf1 : ContDiffOn ℝ 1 f unitSquareOpen := hf.of_le (by simp)
    have hfd_on : ∀ z ∈ (unitSquareOpen : Set E2), DifferentiableAt ℝ f z := fun z hz ↦
      (hf1.differentiableOn one_ne_zero z hz).differentiableAt
        (unitSquareOpen.isOpen.mem_nhds hz)
    have hgrad_w1 : ∀ᵐ z ∂μQ, innerSL ℝ (W1p.gradient w1 z) = fderiv ℝ f z :=
      ((W1p.hasWeakFDerivOn w1).congr_ae hwf).ae_eq_fderiv
        ((hf1.continuousOn_fderiv_of_isOpen unitSquareOpen.isOpen le_rfl).locallyIntegrableOn
          unitSquareOpen.isOpen.measurableSet) hfd_on
    let φ : ℝ → ℝ → ℝ := fun x y ↦ f !₂[x, y]
    let ψx : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ f !₂[x, y] !₂[1, 0]
    have hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ φ t y) (ψx x y) x := fun x hx y hy ↦ by
      have hz : (!₂[x, y] : E2) ∈ (unitSquareOpen : Set E2) := by
        rw [squareOpen_def]; exact ⟨hx.1, hx.2, hy.1, hy.2⟩
      have hd1 : HasDerivAt (fun t : ℝ ↦ (!₂[t, y] : E2)) (!₂[1, 0] : E2) x := by
        have hvec : (fun t : ℝ ↦ (!₂[t, y] : E2)) =
            fun t ↦ t • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
          ext t i; fin_cases i <;> simp
        have hdv : (!₂[1, 0] : E2) = (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp
        rw [hvec, hdv]
        exact ((hasDerivAt_id x).smul_const _).add_const _
      exact (hfd_on _ hz).hasFDerivAt.comp_hasDerivAt x hd1
    have hφ_memLp : MemLp (fun p : ℝ × ℝ ↦ φ p.1 p.2) 2 (μ01.prod μ01) :=
      ((Lp.memLp (W1p.value w1)).ae_eq hwf).comp_measurePreserving mp
    have hψ_memLp : MemLp (fun p : ℝ × ℝ ↦ ψx p.1 p.2) 2 (μ01.prod μ01) := by
      have h1 : MemLp (fun p : ℝ × ℝ ↦
          innerSL ℝ (W1p.gradient w1 (sqMeasEquivProd.symm p)) !₂[1, 0]) 2 (μ01.prod μ01) :=
        ((innerSL ℝ (!₂[1, 0] : E2)).comp_memLp'
          ((Lp.memLp (W1p.gradient w1)).comp_measurePreserving mp)).ae_eq
          (.of_forall fun p ↦ by simp [real_inner_comm])
      refine h1.ae_eq ?_
      filter_upwards [mp.quasiMeasurePreserving.ae hgrad_w1] with p hgp
      exact congrArg (fun T : E2 →L[ℝ] ℝ ↦ T !₂[1, 0]) hgp
    have : IsFiniteMeasure μ01 := by
      rw [isFiniteMeasure_restrict, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hφ_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 p.2) (μ01.prod μ01) :=
      hφ_memLp.integrable one_le_two
    have hψ_int : Integrable (fun p : ℝ × ℝ ↦ ψx p.1 p.2) (μ01.prod μ01) :=
      hψ_memLp.integrable one_le_two
    have hφ_prod := (integrable_prod_iff hφ_int.aestronglyMeasurable).mp hφ_int
    have hψ_swap : Integrable (fun p : ℝ × ℝ ↦ ψx p.2 p.1) (μ01.prod μ01) := hψ_int.swap
    have hψ_prod := (integrable_prod_iff hψ_swap.aestronglyMeasurable).mp hψ_swap
    have hμ01_ne : μ01 ≠ 0 := by
      intro h
      have hu := congrArg (fun m ↦ m univ) h
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hu
      exact one_ne_zero hu
    have : (ae μ01).NeBot := ae_neBot.mpr hμ01_ne
    obtain ⟨x₀, hx₀_oo, hx₀_int⟩ : ∃ x₀ ∈ Ioo (0 : ℝ) 1, Integrable (fun y ↦ φ x₀ y) μ01 :=
      ((ae_restrict_mem measurableSet_Ioo).and hφ_prod.1).exists
    let M₀ : ℝ := (∫ y, |φ x₀ y| ∂μ01) + ∫ y, (∫ x, |ψx x y| ∂μ01) ∂μ01
    have hM₀_int : Integrable (fun y ↦ |φ x₀ y| + ∫ x, |ψx x y| ∂μ01) μ01 :=
      hx₀_int.abs.add (by simpa only [Real.norm_eq_abs] using hψ_prod.2)
    have hφ_int_x : ∀ x ∈ Ioo (0 : ℝ) 1,
        Integrable (fun y ↦ φ x y) μ01 ∧ (∫ y, |φ x y| ∂μ01) ≤ M₀ := fun x hx ↦ by
      have hae_y : ∀ᵐ y ∂μ01, ‖φ x y‖ ≤ |φ x₀ y| + ∫ t, |ψx t y| ∂μ01 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hψ_prod.1] with y hy hy_int
        have hsub : uIcc x₀ x ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ by
          rw [mem_uIcc] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨lt_of_lt_of_le (by linarith [hx₀_oo.1, hx.1]) h1,
              lt_of_le_of_lt h2 (by linarith [hx₀_oo.2, hx.2])⟩
        have hy_int' : Integrable (fun t ↦ ψx t y) μ01 := hy_int
        have hint_sub : IntervalIntegrable (fun t ↦ ψx t y) volume x₀ x :=
          intervalIntegrable_iff.mpr
            (IntegrableOn.mono_set (s := uIoc x₀ x) (t := Ioo 0 1) hy_int'
              (uIoc_subset_uIcc.trans hsub))
        have hftc : ∫ t in x₀..x, ψx t y = φ x y - φ x₀ y :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hφ_deriv t (hsub ht) y hy) hint_sub
        have habs_int : |∫ t in x₀..x, ψx t y| ≤ ∫ t, |ψx t y| ∂μ01 :=
          abs_intervalIntegral_le_integral_abs_restrict hy_int' hx₀_oo hx
        rw [Real.norm_eq_abs]
        calc |φ x y| = |φ x₀ y + (φ x y - φ x₀ y)| := by ring_nf
          _ ≤ |φ x₀ y| + |∫ t in x₀..x, ψx t y| := by rw [← hftc]; exact abs_add_le _ _
          _ ≤ |φ x₀ y| + ∫ t, |ψx t y| ∂μ01 := by linarith
      have hmeas_y : AEStronglyMeasurable (fun y ↦ φ x y) μ01 := by
        refine (hf1.continuousOn.comp (Continuous.continuousOn (by
          have : (fun y : ℝ ↦ (!₂[x, y] : E2)) =
              fun y ↦ x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
            ext y i; fin_cases i <;> simp
          rw [this]; fun_prop)) fun y hy ↦ by
            rw [squareOpen_def]; exact ⟨hx.1, hx.2, hy.1, hy.2⟩).aestronglyMeasurable
          measurableSet_Ioo
      have hint_yx : Integrable (fun y ↦ φ x y) μ01 := hM₀_int.mono' hmeas_y hae_y
      refine ⟨hint_yx, ?_⟩
      have hae_abs : ∀ᵐ y ∂μ01, |φ x y| ≤ |φ x₀ y| + ∫ t, |ψx t y| ∂μ01 :=
        hae_y.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using hy
      exact (integral_mono_ae hint_yx.abs hM₀_int hae_abs).trans_eq
        (integral_add hx₀_int.abs (by simpa only [Real.norm_eq_abs] using hψ_prod.2))
    let u₀ : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * x)
    let u₁ : ℝ → ℝ := fun x ↦ -Real.sqrt 2 * Real.pi * Real.sin (Real.pi * x)
    have hu₀_cont : Continuous u₀ := by dsimp only [u₀]; fun_prop
    have hu₁_cont : Continuous u₁ := by dsimp only [u₁]; fun_prop
    have hu₁_deriv : ∀ x : ℝ, HasDerivAt u₁ (-Real.pi ^ 2 * u₀ x) x := fun x ↦ by
      have hd := ((Real.hasDerivAt_sin (Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul Real.pi)).const_mul (-Real.sqrt 2 * Real.pi)
      refine hd.congr_deriv ?_; dsimp only [u₀]; ring
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
    have hε_pos (n : ℕ) : 0 < ε n := by positivity
    have hε_half (n : ℕ) : ε n < 1 / 2 := by
      dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
        fun n ↦ ?_
      dsimp only [Function.comp_apply, ε]; push_cast; ring
    have h1mε_tend : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hε_tend
    have hu₁_bd : ∀ x : ℝ, |u₁ x| ≤ Real.sqrt 2 * Real.pi := fun x ↦ by
      dsimp only [u₁]
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg Real.pi_pos.le]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le)
        (Real.abs_sin_le_one _)
    have hu₀_bd : ∀ x : ℝ, |u₀ x| ≤ Real.sqrt 2 := fun x ↦ by
      dsimp only [u₀]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    have hF1_int : Integrable (fun p : ℝ × ℝ ↦ u₁ p.1 * ψx p.1 p.2) (μ01.prod μ01) :=
      hψ_int.bdd_mul (hu₁_cont.comp continuous_fst).aestronglyMeasurable
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hu₁_bd p.1)
    have hF0_int : Integrable (fun p : ℝ × ℝ ↦ u₀ p.1 * φ p.1 p.2) (μ01.prod μ01) :=
      hφ_int.bdd_mul (hu₀_cont.comp continuous_fst).aestronglyMeasurable
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hu₀_bd p.1)
    have hibp_n (n : ℕ) :
        (∫ p : ℝ × ℝ,
            (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₁ x * ψx x p.2) p.1 ∂(μ01.prod μ01)) =
          (u₁ (1 - ε n) * ∫ y, φ (1 - ε n) y ∂μ01 - u₁ (ε n) * ∫ y, φ (ε n) y ∂μ01) +
            Real.pi ^ 2 * ∫ p : ℝ × ℝ,
              (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x p.2) p.1 ∂(μ01.prod μ01) := by
      have hab : ε n ≤ 1 - ε n := by linarith [hε_half n]
      have hε_oo : ε n ∈ Ioo (0 : ℝ) 1 := ⟨hε_pos n, by linarith [hε_half n]⟩
      have h1mε_oo : 1 - ε n ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε_half n], by linarith [hε_pos n]⟩
      have hsub_oo : Ioc (ε n) (1 - ε n) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
        ⟨lt_of_lt_of_le (hε_pos n) hx.1.le, lt_of_le_of_lt hx.2 (by linarith [hε_pos n])⟩
      have hsub_uIcc : uIcc (ε n) (1 - ε n) ⊆ Ioo (0 : ℝ) 1 := by
        rw [uIcc_of_le hab]
        exact fun x hx ↦
          ⟨lt_of_lt_of_le (hε_pos n) hx.1, lt_of_le_of_lt hx.2 (by linarith [hε_pos n])⟩
      have hF1_ind : Integrable
          (fun p : ℝ × ℝ ↦ (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₁ x * ψx x p.2) p.1)
          (μ01.prod μ01) := by
        have hpre :
            (fun p : ℝ × ℝ ↦ (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₁ x * ψx x p.2) p.1) =
              (Ioc (ε n) (1 - ε n) ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ u₁ p.1 * ψx p.1 p.2) := by
          ext p; by_cases hp : p.1 ∈ Ioc (ε n) (1 - ε n) <;> simp [hp]
        rw [hpre]; exact hF1_int.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
      have hF0_ind : Integrable
          (fun p : ℝ × ℝ ↦ (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x p.2) p.1)
          (μ01.prod μ01) := by
        have hpre :
            (fun p : ℝ × ℝ ↦ (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x p.2) p.1) =
              (Ioc (ε n) (1 - ε n) ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ u₀ p.1 * φ p.1 p.2) := by
          ext p; by_cases hp : p.1 ∈ Ioc (ε n) (1 - ε n) <;> simp [hp]
        rw [hpre]; exact hF0_int.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
      rw [integral_prod_symm _ hF1_ind, integral_prod_symm _ hF0_ind]
      have hibp_y : ∀ y ∈ Ioo (0 : ℝ) 1,
          (∫ x, (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₁ x * ψx x y) x ∂μ01) =
            (u₁ (1 - ε n) * φ (1 - ε n) y - u₁ (ε n) * φ (ε n) y) +
              Real.pi ^ 2 *
                ∫ x, (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x y) x ∂μ01 := by
        intro y hy
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr hsub_oo, ← intervalIntegral.integral_of_le hab,
          integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr hsub_oo, ← intervalIntegral.integral_of_le hab]
        have hcont_ψ : ContinuousOn (fun x ↦ ψx x y) (Icc (ε n) (1 - ε n)) := by
          have h1 : ContinuousOn (fun x ↦ fderiv ℝ f !₂[x, y]) (Icc (ε n) (1 - ε n)) :=
            (hf1.continuousOn_fderiv_of_isOpen unitSquareOpen.isOpen le_rfl).comp
              (Continuous.continuousOn (by
                have : (fun x : ℝ ↦ (!₂[x, y] : E2)) =
                    fun x ↦ x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
                  ext x i; fin_cases i <;> simp
                rw [this]; fun_prop))
              fun x hx ↦ by
                have hxoo := hsub_uIcc (uIcc_of_le hab ▸ hx)
                rw [squareOpen_def]; exact ⟨hxoo.1, hxoo.2, hy.1, hy.2⟩
          exact h1.clm_apply continuousOn_const
        have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun x _ ↦ hu₁_deriv x)
          (fun x hx ↦ hφ_deriv x (hsub_uIcc hx) y hy)
          ((continuous_const.mul hu₀_cont).intervalIntegrable (ε n) (1 - ε n))
          (hcont_ψ.intervalIntegrable_of_Icc hab)
        rw [hmul]
        have hneg : (∫ x in ε n..(1 - ε n), -Real.pi ^ 2 * u₀ x * φ x y) =
            -Real.pi ^ 2 * ∫ x in ε n..(1 - ε n), u₀ x * φ x y := by
          simp_rw [show ∀ x, -Real.pi ^ 2 * u₀ x * φ x y =
            (-Real.pi ^ 2) * (u₀ x * φ x y) from fun _ ↦ by ring]
          exact intervalIntegral.integral_const_mul _ _
        rw [hneg]; ring
      have hint1_y := (hφ_int_x (1 - ε n) h1mε_oo).1
      have hint0_y := (hφ_int_x (ε n) hε_oo).1
      have hF0_yint : Integrable
          (fun y ↦ ∫ x, (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x y) x ∂μ01) μ01 :=
        hF0_ind.swap.integral_prod_left
      have hcongr : (∫ y, ∫ x,
            (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₁ x * ψx x y) x ∂μ01 ∂μ01) =
          ∫ y, ((u₁ (1 - ε n) * φ (1 - ε n) y - u₁ (ε n) * φ (ε n) y) +
            Real.pi ^ 2 *
              ∫ x, (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x y) x ∂μ01) ∂μ01 :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ hibp_y y hy)
      have hsub_y : Integrable (fun y ↦ u₁ (1 - ε n) * φ (1 - ε n) y - u₁ (ε n) * φ (ε n) y)
          μ01 := (hint1_y.const_mul _).sub (hint0_y.const_mul _)
      rw [hcongr, integral_add hsub_y (hF0_yint.const_mul _),
        integral_sub (hint1_y.const_mul _) (hint0_y.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hM₀_nn : 0 ≤ M₀ :=
      add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
        (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    have hbnd_tend : Tendsto (fun n : ℕ ↦
        u₁ (1 - ε n) * ∫ y, φ (1 - ε n) y ∂μ01 - u₁ (ε n) * ∫ y, φ (ε n) y ∂μ01) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ (|u₁ (1 - ε n)| + |u₁ (ε n)|) * M₀)
        (fun n ↦ ?_) ?_
      · have hε_oo : ε n ∈ Ioo (0 : ℝ) 1 := ⟨hε_pos n, by linarith [hε_half n]⟩
        have h1mε_oo : 1 - ε n ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hε_half n], by linarith [hε_pos n]⟩
        have hbd1 : |∫ y, φ (1 - ε n) y ∂μ01| ≤ M₀ :=
          abs_integral_le_integral_abs.trans (hφ_int_x (1 - ε n) h1mε_oo).2
        have hbd0 : |∫ y, φ (ε n) y ∂μ01| ≤ M₀ :=
          abs_integral_le_integral_abs.trans (hφ_int_x (ε n) hε_oo).2
        rw [Real.norm_eq_abs]
        calc |u₁ (1 - ε n) * ∫ y, φ (1 - ε n) y ∂μ01 - u₁ (ε n) * ∫ y, φ (ε n) y ∂μ01|
            ≤ |u₁ (1 - ε n) * ∫ y, φ (1 - ε n) y ∂μ01| + |u₁ (ε n) * ∫ y, φ (ε n) y ∂μ01| :=
              abs_sub _ _
          _ = |u₁ (1 - ε n)| * |∫ y, φ (1 - ε n) y ∂μ01| +
              |u₁ (ε n)| * |∫ y, φ (ε n) y ∂μ01| := by
              rw [abs_mul (u₁ (1 - ε n)), abs_mul (u₁ (ε n))]
          _ ≤ |u₁ (1 - ε n)| * M₀ + |u₁ (ε n)| * M₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hbd1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hbd0 (abs_nonneg _))
          _ = (|u₁ (1 - ε n)| + |u₁ (ε n)|) * M₀ := by ring
      · have hlim1 : Tendsto (fun n ↦ |u₁ (1 - ε n)|) atTop (𝓝 |u₁ 1|) :=
          (continuous_abs.comp hu₁_cont).tendsto 1 |>.comp h1mε_tend
        have hlim0 : Tendsto (fun n ↦ |u₁ (ε n)|) atTop (𝓝 |u₁ 0|) :=
          (continuous_abs.comp hu₁_cont).tendsto 0 |>.comp hε_tend
        have h01 : |u₁ 1| = 0 := by simp [u₁]
        have h00 : |u₁ 0| = 0 := by simp [u₁]
        simpa [h01, h00] using (hlim1.add hlim0).mul_const M₀
    have htend_lhs := tendsto_Ioc_eps_prod hF1_int hε_tend
    have htend_rhs_prod := tendsto_Ioc_eps_prod hF0_int hε_tend
    have htend_rhs : Tendsto (fun n : ℕ ↦
        (u₁ (1 - ε n) * ∫ y, φ (1 - ε n) y ∂μ01 - u₁ (ε n) * ∫ y, φ (ε n) y ∂μ01) +
          Real.pi ^ 2 * ∫ p : ℝ × ℝ,
            (Ioc (ε n) (1 - ε n)).indicator (fun x ↦ u₀ x * φ x p.2) p.1 ∂(μ01.prod μ01))
        atTop (𝓝 (Real.pi ^ 2 * ∫ p : ℝ × ℝ, u₀ p.1 * φ p.1 p.2 ∂(μ01.prod μ01))) := by
      simpa using hbnd_tend.add (htend_rhs_prod.const_mul (Real.pi ^ 2))
    have hint_eq : (∫ p : ℝ × ℝ, u₁ p.1 * ψx p.1 p.2 ∂(μ01.prod μ01)) =
        Real.pi ^ 2 * ∫ p : ℝ × ℝ, u₀ p.1 * φ p.1 p.2 ∂(μ01.prod μ01) :=
      tendsto_nhds_unique (htend_lhs.congr hibp_n) htend_rhs
    have hL_grad : ⟪W1p.gradient squareEig1W1p, W1p.gradient w1⟫_ℝ =
        ∫ p : ℝ × ℝ, u₁ p.1 * ψx p.1 p.2 ∂(μ01.prod μ01) := by
      rw [L2.inner_def, ← mp.integral_comp sqMeasEquivProd.symm.measurableEmbedding]
      refine integral_congr_ae ?_
      filter_upwards [mp.quasiMeasurePreserving.ae gradient_squareEig1W1p_ae,
        mp.quasiMeasurePreserving.ae hgrad_w1] with p hgu hgw
      have hg_eval : ⟪W1p.gradient w1 (sqMeasEquivProd.symm p), !₂[1, 0]⟫_ℝ =
          fderiv ℝ f !₂[p.1, p.2] !₂[1, 0] :=
        congrArg (fun T : E2 →L[ℝ] ℝ ↦ T !₂[1, 0]) hgw
      have hsq_p : sqMeasEquivProd.symm p = !₂[p.1, p.2] := rfl
      have hvec : W1p.gradient squareEig1W1p (sqMeasEquivProd.symm p) = u₁ p.1 • !₂[1, 0] := by
        rw [hgu, hsq_p]; apply WithLp.ofLp_injective; ext i
        fin_cases i <;> dsimp [u₁] <;> ring
      rw [hvec, real_inner_smul_left, real_inner_comm, hg_eval]
    have hL_val : ⟪W1p.value squareEig1W1p, W1p.value w1⟫_ℝ =
        ∫ p : ℝ × ℝ, u₀ p.1 * φ p.1 p.2 ∂(μ01.prod μ01) := by
      rw [L2.inner_def, ← mp.integral_comp sqMeasEquivProd.symm.measurableEmbedding]
      refine integral_congr_ae ?_
      filter_upwards [mp.quasiMeasurePreserving.ae value_squareEig1W1p_ae,
        mp.quasiMeasurePreserving.ae hwf] with p hvu hvw
      have hsq_p : sqMeasEquivProd.symm p = !₂[p.1, p.2] := rfl
      rw [hvu, hvw, hsq_p]
      simp only [squareEig1_apply, u₀, φ, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
      ring
    change L w1 = 0
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.gradientL_apply, W1p.valueL_apply, smul_eq_mul, hL_grad, hL_val, hint_eq, sub_self])
    (ContinuousLinearMap.isClosed_ker L)
    (TauCeti.Wkp.dense_contDiffOn_representatives ENNReal.ofNat_ne_top 1 v)

private def coordSwapIso : E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := !₂[x 1, x 0]
  invFun x := !₂[x 1, x 0]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv x := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
  right_inv x := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      add_comm]; rfl

private theorem coordSwapIso_mapsTo :
    MapsTo coordSwapIso (unitSquareOpen : Set E2) (unitSquareOpen : Set E2) := fun x hx ↦ by
  rw [squareOpen_def] at hx ⊢
  exact ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩

private theorem coordSwapIso_invOn :
    LeftInvOn coordSwapIso coordSwapIso (unitSquareOpen : Set E2) := fun x _ ↦
  coordSwapIso.left_inv x

private theorem coordSwapIso_fderiv (x : E2) :
    fderiv ℝ coordSwapIso x = coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap :=
  coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv

private theorem coordSwapIso_toMatrix :
    LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap) =
      !![0, 1; 1, 0] := by
  ext i j
  have h := congrFun (Matrix.toLin'_apply (LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap))
    (Pi.single j (1 : ℝ))) i
  rw [Matrix.toLin'_toMatrix'] at h
  have hmv : (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap) *ᵥ
      Pi.single j (1 : ℝ)) i =
    LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap) i j := by
    fin_cases j <;> simp [Matrix.mulVec, dotProduct]
  rw [← hmv, ← h]; fin_cases i <;> fin_cases j <;> simp [coordSwapIso]

private theorem coordSwapIso_det :
    (coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap).det = -1 := by
  change LinearMap.det
    (coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap : E2 →ₗ[ℝ] E2) = -1
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b₂, Matrix.det_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [b₂, coordSwapIso, EuclideanSpace.basisFun_apply]

private theorem coordSwapIso_fderiv_bound :
    ∀ x ∈ (unitSquareOpen : Set E2), ‖fderiv ℝ coordSwapIso x‖ ≤ (1 : ℝ) := fun x _ ↦ by
  rw [coordSwapIso_fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact (coordSwapIso.norm_map v).le

private theorem coordSwapIso_det_bound :
    ∀ x ∈ (unitSquareOpen : Set E2), (1 : ℝ) ≤ |(fderiv ℝ coordSwapIso x).det| := fun x _ ↦ by
  rw [coordSwapIso_fderiv, coordSwapIso_det, abs_neg, abs_one]

private theorem coordSwapIso_contDiffOn :
    ContDiffOn ℝ (1 : ℕ∞) coordSwapIso (unitSquareOpen : Set E2) :=
  coordSwapIso.contDiff.contDiffOn

private noncomputable def coordSwapT :
    W1p volume unitSquareOpen 2 →L[ℝ] W1p volume unitSquareOpen 2 :=
  W1p.compL (mu := volume) coordSwapIso (by norm_num)
    (coordSwapIso_contDiffOn.differentiableOn one_ne_zero) coordSwapIso_invOn.injOn
    coordSwapIso_mapsTo coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound

private theorem coordSwap_dirichlet_eq (u v : W1p volume unitSquareOpen 2) :
    TauCeti.PDE.neumannDirichletBilin unitSquareOpen (coordSwapT u) (coordSwapT v) =
      TauCeti.PDE.neumannDirichletBilin unitSquareOpen u v := by
  have hD := neumannDirichletBilin_compL_eq coordSwapIso_contDiffOn coordSwapIso_contDiffOn
    coordSwapIso_mapsTo coordSwapIso_mapsTo coordSwapIso_invOn coordSwapIso_invOn
    coordSwapIso_fderiv_bound coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound u v
  refine hD.trans ?_
  rw [weightedDirichletBilin_apply, TauCeti.PDE.neumannDirichletBilin_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y _
  have hmat : pullbackMatrix coordSwapIso coordSwapIso y = 1 := by
    rw [pullbackMatrix_apply, coordSwapIso_fderiv, coordSwapIso_det, abs_neg, abs_one, inv_one,
      one_smul, coordSwapIso_toMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hmat]; simp [Matrix.one_mulVec]

private theorem coordSwap_l2_eq (u v : W1p volume unitSquareOpen 2) :
    TauCeti.PDE.neumannL2Bilin unitSquareOpen (coordSwapT u) (coordSwapT v) =
      TauCeti.PDE.neumannL2Bilin unitSquareOpen u v := by
  have hL := neumannL2Bilin_compL_eq coordSwapIso_contDiffOn coordSwapIso_contDiffOn
    coordSwapIso_mapsTo coordSwapIso_mapsTo coordSwapIso_invOn coordSwapIso_invOn
    coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound u v
  refine hL.trans ?_
  rw [weightedL2Bilin_apply, TauCeti.PDE.neumannL2Bilin_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y _
  have hwt : pullbackWeight coordSwapIso coordSwapIso y = 1 := by
    rw [pullbackWeight_apply, coordSwapIso_fderiv, coordSwapIso_det, abs_neg, abs_one]
  rw [hwt, inv_one, one_mul, RCLike.inner_apply, conj_trivial]; ring

private theorem value_coordSwapT_squareEig1 :
    W1p.value (coordSwapT squareEig1W1p) = W1p.value squareEig2W1p := by
  have hpre : (coordSwapIso : E2 → E2) ⁻¹' (unitSquareOpen : Set E2) =
      (unitSquareOpen : Set E2) := by
    ext x; simp only [mem_preimage, SetLike.mem_coe, mem_squareOpen_iff]
    change 0 < (coordSwapIso x) 0 ∧ (coordSwapIso x) 0 < 1 ∧
        0 < (coordSwapIso x) 1 ∧ (coordSwapIso x) 1 < 1 ↔
      0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1
    simp only [coordSwapIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]; tauto
  have hmp : MeasurePreserving coordSwapIso (volume.restrict (unitSquareOpen : Set E2))
      (volume.restrict (unitSquareOpen : Set E2)) := by
    have h1 := coordSwapIso.measurePreserving.restrict_preimage unitSquareOpen.isOpen.measurableSet
    rwa [hpre] at h1
  refine Lp.ext ?_
  filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
    W1p.value_compL_ae coordSwapIso (by norm_num)
      (coordSwapIso_contDiffOn.differentiableOn one_ne_zero) coordSwapIso_invOn.injOn
      coordSwapIso_mapsTo coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound
      squareEig1W1p,
    hmp.quasiMeasurePreserving.ae value_squareEig1W1p_ae,
    value_squareEig2W1p_ae] with x _ hvalT hval1 hval2
  dsimp only [coordSwapT]; rw [hvalT, hval1, hval2]; simp [coordSwapIso, squareEig1_apply]

private theorem gradient_coordSwapT_squareEig1 :
    W1p.gradient (coordSwapT squareEig1W1p) = W1p.gradient squareEig2W1p := by
  have hpre : (coordSwapIso : E2 → E2) ⁻¹' (unitSquareOpen : Set E2) =
      (unitSquareOpen : Set E2) := by
    ext x; simp only [mem_preimage, SetLike.mem_coe, mem_squareOpen_iff]
    change 0 < (coordSwapIso x) 0 ∧ (coordSwapIso x) 0 < 1 ∧
        0 < (coordSwapIso x) 1 ∧ (coordSwapIso x) 1 < 1 ↔
      0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1
    simp only [coordSwapIso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]; tauto
  have hmp : MeasurePreserving coordSwapIso (volume.restrict (unitSquareOpen : Set E2))
      (volume.restrict (unitSquareOpen : Set E2)) := by
    have h1 := coordSwapIso.measurePreserving.restrict_preimage unitSquareOpen.isOpen.measurableSet
    rwa [hpre] at h1
  refine Lp.ext ?_
  filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
    W1p.gradient_compL_ae coordSwapIso (by norm_num)
      (coordSwapIso_contDiffOn.differentiableOn one_ne_zero) coordSwapIso_invOn.injOn
      coordSwapIso_mapsTo coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound
      squareEig1W1p,
    hmp.quasiMeasurePreserving.ae gradient_squareEig1W1p_ae,
    gradient_squareEig2W1p_ae] with x _ hgrT hgr1 hgr2
  dsimp only [coordSwapT]; rw [hgrT, hgr1, hgr2, coordSwapIso_fderiv]
  have hadj : ContinuousLinearMap.adjoint
      coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap =
      coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (coordSwapIso.inner_map_map u (coordSwapIso w)).symm
  rw [hadj]; ext i; fin_cases i <;> simp [coordSwapIso]

private theorem coordSwapT_invol (v : W1p volume unitSquareOpen 2) :
    coordSwapT (coordSwapT v) = v :=
  W1p.compL_compL_of_leftInvOn coordSwapIso (by norm_num)
    (coordSwapIso_contDiffOn.differentiableOn one_ne_zero) coordSwapIso_invOn.injOn
    coordSwapIso_mapsTo coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound
    (coordSwapIso_contDiffOn.differentiableOn one_ne_zero) coordSwapIso_invOn.injOn
    coordSwapIso_mapsTo coordSwapIso_fderiv_bound zero_lt_one coordSwapIso_det_bound
    coordSwapIso_invOn v

/-- Weak Neumann equation for `squareEig2W1p` on `Q = (0, 1)²` with eigenvalue `π²`. -/
theorem neumannDirichletBilin_squareEig2W1p (v : W1p volume unitSquareOpen 2) :
    TauCeti.PDE.neumannDirichletBilin unitSquareOpen squareEig2W1p v =
      Real.pi ^ 2 * TauCeti.PDE.neumannL2Bilin unitSquareOpen squareEig2W1p v := by
  have hLHS : TauCeti.PDE.neumannDirichletBilin unitSquareOpen squareEig2W1p v =
      TauCeti.PDE.neumannDirichletBilin unitSquareOpen squareEig1W1p (coordSwapT v) := by
    have h1 : TauCeti.PDE.neumannDirichletBilin unitSquareOpen squareEig2W1p v =
        TauCeti.PDE.neumannDirichletBilin unitSquareOpen
          (coordSwapT squareEig1W1p) (coordSwapT (coordSwapT v)) := by
      rw [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.PDE.neumannDirichletBilin_apply]
      exact congr_arg₂ (fun a b ↦ ⟪a, b⟫_ℝ) gradient_coordSwapT_squareEig1.symm
        (congrArg W1p.gradient (coordSwapT_invol v).symm)
    exact h1.trans (coordSwap_dirichlet_eq squareEig1W1p (coordSwapT v))
  have hRHS : TauCeti.PDE.neumannL2Bilin unitSquareOpen squareEig2W1p v =
      TauCeti.PDE.neumannL2Bilin unitSquareOpen squareEig1W1p (coordSwapT v) := by
    have h1 : TauCeti.PDE.neumannL2Bilin unitSquareOpen squareEig2W1p v =
        TauCeti.PDE.neumannL2Bilin unitSquareOpen
          (coordSwapT squareEig1W1p) (coordSwapT (coordSwapT v)) := by
      rw [TauCeti.PDE.neumannL2Bilin_apply, TauCeti.PDE.neumannL2Bilin_apply]
      exact congr_arg₂ (fun a b ↦ ⟪a, b⟫_ℝ) value_coordSwapT_squareEig1.symm
        (congrArg W1p.value (coordSwapT_invol v).symm)
    exact h1.trans (coordSwap_l2_eq squareEig1W1p (coordSwapT v))
  exact hLHS.trans
    ((neumannDirichletBilin_squareEig1W1p (coordSwapT v)).trans
      (congrArg (Real.pi ^ 2 * ·) hRHS.symm))

/-- **Spectral gap `2π²` on `Q = (0, 1)²`**: every `w ∈ W^{1,2}(Q)` that is `L²(Q)`-orthogonal
to the constant mode `1` and to the `π²`-eigenmodes `u₁, u₂` satisfies
`2π² ‖w‖²_{L²(Q)} ≤ ‖∇w‖²_{L²(Q)}`. -/
theorem two_mul_pi_sq_le_grad_sq_of_ortho (w : W1p volume unitSquareOpen 2)
    (h0 : ∫ y in (unitSquareOpen : Set E2), W1p.value w y = 0)
    (h1 : ∫ y in (unitSquareOpen : Set E2), squareEig1 y * W1p.value w y = 0)
    (h2 : ∫ y in (unitSquareOpen : Set E2), squareEig2 y * W1p.value w y = 0) :
    2 * Real.pi ^ 2 * ‖W1p.value w‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 := by
  have hne_Q : (unitSquareOpen : Set E2).Nonempty :=
    ⟨!₂[1 / 2, 1 / 2], by rw [squareOpen_def]; norm_num⟩
  obtain ⟨basis, μ, eigvec, _, hmono, _, hval, heig, hμ_eq⟩ :=
    TauCeti.PDE.exists_neumann_hilbertBasis (n := 2) (by decide) hne_Q
      isCompactOperator_valueL_unitSquareOpen
  have h2pi_le_μ : ∀ j : ℕ, 3 ≤ j → 2 * Real.pi ^ 2 ≤ μ j := fun j hj ↦
    two_mul_pi_sq_le_neumannEigenvalue_unitSquareOpen_three.trans
      ((hμ_eq 3).symm.le.trans (hmono hj))
  have hortho_ge3 : ∀ (u : W1p volume unitSquareOpen 2) (lam : ℝ), lam < 2 * Real.pi ^ 2 →
      (∀ v, TauCeti.PDE.neumannDirichletBilin unitSquareOpen u v =
        lam * TauCeti.PDE.neumannL2Bilin unitSquareOpen u v) →
      ∀ j : ℕ, 3 ≤ j → ⟪basis j, W1p.value u⟫_ℝ = 0 := fun u lam hlam hu j hj ↦ by
    have hju := heig j u
    rw [(TauCeti.PDE.neumannDirichletBilin_symm _).eq, hu (eigvec j),
      TauCeti.PDE.neumannL2Bilin_apply, TauCeti.PDE.neumannL2Bilin_apply, hval j] at hju
    have huv_sym : ⟪W1p.value u, basis j⟫_ℝ = ⟪basis j, W1p.value u⟫_ℝ := real_inner_comm _ _
    rw [huv_sym] at hju
    have hne0 : μ j - lam ≠ 0 := by linarith [h2pi_le_μ j hj]
    exact (mul_eq_zero.mp (by linarith : (μ j - lam) * ⟪basis j, W1p.value u⟫_ℝ = 0)).resolve_left
      hne0
  have : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) := by
    rw [isFiniteMeasure_restrict, volume_unitSquareOpen_eq_one]; exact ENNReal.one_ne_top
  let e0 : W1p volume unitSquareOpen 2 := W1p.const (1 : ℝ)
  have he0_eq : ∀ v, TauCeti.PDE.neumannDirichletBilin unitSquareOpen e0 v =
      0 * TauCeti.PDE.neumannL2Bilin unitSquareOpen e0 v := fun v ↦ by
    rw [TauCeti.PDE.neumannDirichletBilin_apply, W1p.gradient_const, inner_zero_left, zero_mul]
  have hpi_lt : Real.pi ^ 2 < 2 * Real.pi ^ 2 := by nlinarith [sq_pos_of_pos Real.pi_pos]
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2))) :=
    Submodule.span ℝ (Set.range (fun i : Fin 3 ↦ basis i.1))
  have hmem_S : ∀ x : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)),
      (∀ j : ℕ, 3 ≤ j → ⟪basis j, x⟫_ℝ = 0) → x ∈ S := fun x hx ↦ by
    let s : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) :=
      ∑ i : Fin 3, ⟪basis i.1, x⟫_ℝ • basis i.1
    have hs_mem : s ∈ S := Submodule.sum_mem S fun i _ ↦
      Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩)
    have hs_eq : x = s := by
      have hrepr := basis.hasSum_repr x
      have hfin_sum : HasSum (fun j : ℕ ↦ basis.repr x j • basis j)
          (∑ j ∈ Finset.range 3, basis.repr x j • basis j) :=
        hasSum_sum_of_ne_finset_zero fun j hj ↦ by
          have hj3 : 3 ≤ j := by simp only [Finset.mem_range, not_lt] at hj; exact hj
          rw [basis.repr_apply_apply, hx j hj3, zero_smul]
      rw [hrepr.unique hfin_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [basis.repr_apply_apply]
    exact hs_eq ▸ hs_mem
  let x₀ : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) := W1p.value e0
  let x₁ : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) := W1p.value squareEig1W1p
  let x₂ : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) := W1p.value squareEig2W1p
  have hx₀S : x₀ ∈ S := hmem_S x₀ (hortho_ge3 e0 0 (by positivity) he0_eq)
  have hx₁S : x₁ ∈ S :=
    hmem_S x₁ (hortho_ge3 squareEig1W1p (Real.pi ^ 2) hpi_lt neumannDirichletBilin_squareEig1W1p)
  have hx₂S : x₂ ∈ S :=
    hmem_S x₂ (hortho_ge3 squareEig2W1p (Real.pi ^ 2) hpi_lt neumannDirichletBilin_squareEig2W1p)
  have hx₀_ae : (x₀ : E2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set E2)] fun _ ↦ (1 : ℝ) := by
    have h1 := W1p.value_const (mu := volume) (Omega := unitSquareOpen) (p := 2) (1 : ℝ)
    have h2 := Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (unitSquareOpen : Set E2)) (1 : ℝ)
    exact (ae_restrict_mem unitSquareOpen.isOpen.measurableSet).mp
      (h2.mono fun x hx _ ↦ by dsimp only [x₀]; rw [h1]; exact hx)
  have h00 : ⟪x₀, x₀⟫_ℝ = 1 := by
    have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (x₀ : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun _ ↦ (1 : ℝ) :=
      hx₀_ae.mono fun y hy ↦ by simp [hy]
    rw [L2.inner_def, integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real,
      volume_unitSquareOpen_eq_one, ENNReal.toReal_one, one_mul]
  have h01 : ⟪x₀, x₁⟫_ℝ = 0 := by
    have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (x₁ : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] squareEig1 :=
      hx₀_ae.mp (value_squareEig1W1p_ae.mono fun y hy1 hy0 ↦ by
        dsimp only [x₁]; rw [hy0, hy1]; simp [RCLike.inner_apply])
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig1]
  have h02 : ⟪x₀, x₂⟫_ℝ = 0 := by
    have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (x₂ : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] squareEig2 :=
      hx₀_ae.mp (value_squareEig2W1p_ae.mono fun y hy2 hy0 ↦ by
        dsimp only [x₂]; rw [hy0, hy2]; simp [RCLike.inner_apply])
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig2]
  have h11 : ⟪x₁, x₁⟫_ℝ = 1 := by
    have hae : (fun y : E2 ↦ ⟪(x₁ : E2 → ℝ) y, (x₁ : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun y ↦ squareEig1 y ^ 2 :=
      value_squareEig1W1p_ae.mono fun y hy ↦ by
        dsimp only [x₁]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig1_sq]
  have h12 : ⟪x₁, x₂⟫_ℝ = 0 := by
    have hae : (fun y : E2 ↦ ⟪(x₁ : E2 → ℝ) y, (x₂ : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun y ↦ squareEig1 y * squareEig2 y :=
      value_squareEig1W1p_ae.mp (value_squareEig2W1p_ae.mono fun y hy2 hy1 ↦ by
        dsimp only [x₁, x₂]; rw [hy1, hy2]; simp only [RCLike.inner_apply, conj_trivial]; ring)
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig1_mul_squareEig2]
  have h22 : ⟪x₂, x₂⟫_ℝ = 1 := by
    have hae : (fun y : E2 ↦ ⟪(x₂ : E2 → ℝ) y, (x₂ : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun y ↦ squareEig2 y ^ 2 :=
      value_squareEig2W1p_ae.mono fun y hy ↦ by
        dsimp only [x₂]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig2_sq]
  have hx_ortho : Orthonormal ℝ ![x₀, x₁, x₂] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [↓reduceIte, Fin.reduceEq]
    · exact h00
    · exact h01
    · exact h02
    · rw [real_inner_comm]; exact h01
    · exact h11
    · exact h12
    · rw [real_inner_comm]; exact h02
    · rw [real_inner_comm]; exact h12
    · exact h22
  let T : Submodule ℝ (Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2))) :=
    Submodule.span ℝ (Set.range ![x₀, x₁, x₂])
  have hTS : T ≤ S := Submodule.span_le.mpr fun y hy ↦ by
    rcases hy with ⟨i, rfl⟩
    fin_cases i
    · exact hx₀S
    · exact hx₁S
    · exact hx₂S
  have hfin_S : Module.Finite ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hdim_T : Module.finrank ℝ T = 3 := by
    rw [finrank_span_eq_card hx_ortho.linearIndependent, Fintype.card_fin]
  have hdim_S : Module.finrank ℝ S = 3 := by
    have hli : LinearIndependent ℝ (fun i : Fin 3 ↦ basis i.1) :=
      (basis.orthonormal.comp _ Fin.val_injective).linearIndependent
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hTS_eq : T = S := Submodule.eq_of_le_of_finrank_eq hTS (by omega)
  have hw0 : ⟪x₀, W1p.value w⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (W1p.value w : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun y ↦ W1p.value w y :=
      hx₀_ae.mono fun y hy ↦ by simp [hy]
    rw [integral_congr_ae hae, h0]
  have hw1 : ⟪x₁, W1p.value w⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun y : E2 ↦ ⟪(x₁ : E2 → ℝ) y, (W1p.value w : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun y ↦ squareEig1 y * W1p.value w y :=
      value_squareEig1W1p_ae.mono fun y hy ↦ by
        dsimp only [x₁]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae, h1]
  have hw2 : ⟪x₂, W1p.value w⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun y : E2 ↦ ⟪(x₂ : E2 → ℝ) y, (W1p.value w : E2 → ℝ) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)] fun y ↦ squareEig2 y * W1p.value w y :=
      value_squareEig2W1p_ae.mono fun y hy ↦ by
        dsimp only [x₂]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae, h2]
  have hwT : ∀ y ∈ T, ⟪y, W1p.value w⟫_ℝ = 0 := fun y hy ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    rw [Fin.sum_univ_three]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change c 0 * ⟪x₀, W1p.value w⟫_ℝ + c 1 * ⟪x₁, W1p.value w⟫_ℝ + c 2 * ⟪x₂, W1p.value w⟫_ℝ = 0
    rw [hw0, hw1, hw2]; ring
  have hw_basis : ∀ i : ℕ, i < 3 → ⟪basis i, W1p.value w⟫_ℝ = 0 := fun i hi ↦
    hwT (basis i) (hTS_eq ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hlow := TauCeti.PDE.mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig 3 w
    hw_basis
  exact (mul_le_mul_of_nonneg_right (h2pi_le_μ 3 le_rfl) (sq_nonneg _)).trans hlow

end SquareSpectralGap

end Papers.arxiv_2305_11799


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongzhichao Wan, Jieao Zhu, Linglong Dai,
   "Can Continuous Aperture MIMO Achieve Much Better Performance than Discrete MIMO?",
   arXiv:2301.08411 (v1), https://arxiv.org/abs/2301.08411. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_08411/README.md.
-/

public import PaperLib.Analysis.FredholmDeterminant.KernelSeries
public import PaperLib.NumericalAnalysis.Quadrature.ProductMidpoint
public import Papers.arxiv_2301_08411.ChannelModel

import PaperLib.Analysis.FredholmDeterminant.Carleman
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3: Performance Comparison between Discrete and Continuous Receivers

This module formalizes Section 3 (eqs. (19)–(35), **Lemma 2**, **Lemma 3**, and **Theorem 1**) of
Wan–Zhu–Dai (`arXiv:2301.08411v1`) under standard Lean axioms:

1. **Measure bridge and Nyström determinant (`Lemma 2`)**: pushforward identification of the
   product Lebesgue subtype measure on `[0, l]^n` with `Quadrature.boxMeasure`, and exact
   specialization of Bornemann's Fredholm–Nyström determinant comparison (`equ_lemma2`) to
   `transceiverOp` and `rxNystromDet`.
2. **Multivariate quadrature & Hadamard $C^2$ bound**: smooth minor integrand
   `kernelEDetIntegrand`, second-derivative Hadamard bound
   `norm_integral_kernelEDetIntegrand_sub_productMidpointSum_le`, and uniform $O(m^{-2})$ error
   bound.
3. **Uniform noise-power lower bound and `Lemma 3`**: strictly positive $m$-independent lower
   bound on `(l / m) * rxNoisePower`, Bornemann series summability, and the $O(m^{-2})$
   convergence rate $|I_1 - I_0'| \le C / m^2$.
4. **Fredholm determinant MVT Lipschitz bound and `Theorem 1`**: mean-value Lipschitz bound on
   `[0, z_max]` for `t ↦ ((t : ℂ) • transceiverOp ...).fredholmDet.re`, $O(m^{-2})$ convergence
   $|I_1 - I_0| \le C / m^2$, and limit `I_1 → I_0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08411

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff Topology

/-! ### 1. Measure Bridge, Nyström Determinant, and Lemma 2 -/

section NystromAndLemma2

/-- Pushforward of the product Lebesgue subtype measure on `(Fin n → Set.Icc 0 l)` along
coordinatewise coercion equals `Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)`. -/
theorem iccMeasure_pi_map_eq_boxMeasure (l : ℝ) (n : ℕ) :
    Measure.map (fun x : Fin n → Set.Icc (0 : ℝ) l ↦ fun i ↦ (x i).1)
        (Measure.pi fun _ ↦ iccMeasure l) =
      Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l) := by
  have hsingle : (iccMeasure l).map (Subtype.val : Set.Icc (0 : ℝ) l → ℝ) =
      volume.restrict (Set.Icc 0 l) := by
    rw [iccMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
      Subtype.range_coe]
  rw [Measure.pi_map_pi (fun _ ↦ measurable_subtype_coe.aemeasurable)]
  simp only [hsingle]
  rw [Quadrature.boxMeasure_def]

/-- Principal-minor integrand $K_n(x_1, \dots, x_n) = \det(K_E(x_i, x_j))_{i,j=1}^n$. -/
def kernelEDetIntegrand (l d lam Z₀ P : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℂ :=
  (Matrix.of fun i j ↦ kernelE l d lam Z₀ P (x i) (x j)).det

theorem kernelEDetIntegrand_def (l d lam Z₀ P : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    kernelEDetIntegrand l d lam Z₀ P n x =
      (Matrix.of fun i j ↦ kernelE l d lam Z₀ P (x i) (x j)).det := by
  rw [kernelEDetIntegrand]

private lemma contDiff_kernelEDetIntegrand {l d lam Z₀ P : ℝ} (hd : d ≠ 0) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (kernelEDetIntegrand l d lam Z₀ P n) := by
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ kernelE l d lam Z₀ P p.1 p.2) :=
    contDiff_kernelE hd
  have hdet : kernelEDetIntegrand l d lam Z₀ P n = fun x : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ j : Fin n, kernelE l d lam Z₀ P (x (σ j)) (x j) := by
    ext x
    rw [kernelEDetIntegrand_def, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply]
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul <| contDiff_prod fun j _ ↦ ?_
  exact hk.comp
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (σ j)).contDiff).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff))

theorem kernelDetIntegral_kernelE_eq_boxIntegral {l d lam Z₀ P : ℝ} (hd : d ≠ 0) (n : ℕ) :
    MeasureTheory.kernelDetIntegral
        (fun p : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l ↦ kernelE l d lam Z₀ P p.1.1 p.2.1)
        (iccMeasure l) n =
      ∫ x : Fin n → ℝ, kernelEDetIntegrand l d lam Z₀ P n x
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l) := by
  rw [MeasureTheory.kernelDetIntegral_def, ← iccMeasure_pi_map_eq_boxMeasure l n]
  have hmeas : AEMeasurable (fun x : Fin n → Set.Icc (0 : ℝ) l ↦ fun i ↦ (x i).1)
      (Measure.pi fun _ ↦ iccMeasure l) :=
    (measurable_pi_iff.2 fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)).aemeasurable
  have hf_meas : AEStronglyMeasurable (kernelEDetIntegrand l d lam Z₀ P n)
      (Measure.map (fun x : Fin n → Set.Icc (0 : ℝ) l ↦ fun i ↦ (x i).1)
        (Measure.pi fun _ ↦ iccMeasure l)) :=
    (contDiff_kernelEDetIntegrand hd n).continuous.aestronglyMeasurable
  rw [MeasureTheory.integral_map hmeas hf_meas]
  rfl

/-- Nyström determinant $d_Q(z) = \det(\mathbf{I}_m + z \cdot (l/m) \mathbf{K}_E')$ using the
uniform midpoint antenna nodes on $[0, l]$. -/
def rxNystromDet (l d lam Z₀ P : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (1 + z • Matrix.of fun i j : Fin m ↦
    ((l / m : ℝ) : ℂ) * kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m j)).det

theorem rxNystromDet_def (l d lam Z₀ P : ℝ) (m : ℕ) (z : ℂ) :
    rxNystromDet l d lam Z₀ P m z =
      (1 + z • Matrix.of fun i j : Fin m ↦
        ((l / m : ℝ) : ℂ) *
          kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m j)).det := by
  rw [rxNystromDet]

private lemma rxNystromDet_scaled_eq {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ} (hm : 1 ≤ m) :
    rxNystromDet l d lam Z₀ P m
        ((2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) : ℝ) : ℂ) =
      (1 + ((2 / rxNoisePower l d lam Z₀ P n₀ m : ℝ) •
        rxCorrelationMatrix l d lam Z₀ P m)).det := by
  have hn₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [rxNystromDet_def]
  congr 2; ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, Complex.real_smul, smul_eq_mul,
    rxCorrelationMatrix_apply]
  rw [← mul_assoc]; congr 1
  rw [← Complex.ofReal_mul]; congr 1; field_simp [hl.ne', hm_ne, hn₁.ne']

/-- Identity relating discrete receiver mutual information to `rxNystromDet`. -/
theorem rxDiscreteMutualInfo_eq_log_re_rxNystromDet {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l)
    (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ}
    (hm : 1 ≤ m) :
    rxDiscreteMutualInfo l d lam Z₀ P n₀ m =
      Real.log (Complex.re (rxNystromDet l d lam Z₀ P m
        ((2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) : ℝ) : ℂ))) := by
  rw [rxDiscreteMutualInfo_eq_mimoInstCapacityNats hl hd hlam hZ₀ hP hn₀ hm,
    PaperLib.InformationTheory.mimoInstCapacityNats_def,
    rxNystromDet_scaled_eq hl hd hlam hZ₀ hP hn₀ hm]

/-- Positivity lower bound `1 ≤ (rxNystromDet ... z₁).re` for the discrete receiver
determinant. -/
theorem one_le_re_rxNystromDet {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ Complex.re (rxNystromDet l d lam Z₀ P m
      ((2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) : ℝ) : ℂ)) := by
  have hn₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  have hnonneg : (0 : ℝ) ≤ 2 / rxNoisePower l d lam Z₀ P n₀ m := by positivity
  rw [rxNystromDet_scaled_eq hl hd hlam hZ₀ hP hn₀ hm]
  exact PaperLib.InformationTheory.one_le_re_det_one_add
    ((rxCorrelationMatrix_posSemidef hl.le hd.ne' hP.le m).smul hnonneg)

private lemma productMidpointSum_kernelEDetIntegrand_eq (l d lam Z₀ P : ℝ) (m k : ℕ) :
    Quadrature.productMidpointSum (kernelEDetIntegrand l d lam Z₀ P k)
        (fun _ ↦ 0) (fun _ ↦ l) (fun _ ↦ m) =
      ∑ f : Fin k → Fin m, (∏ _a : Fin k, ((l / m : ℝ) : ℂ)) *
        (Matrix.of fun a b ↦ kernelE l d lam Z₀ P
          (antennaNode l m (f a)) (antennaNode l m (f b))).det := by
  rw [Quadrature.productMidpointSum_def, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [sub_zero, Finset.prod_const, Finset.card_fin, Complex.ofReal_pow,
    kernelEDetIntegrand_def, Quadrature.midpointNode_def, zero_add, antennaNode_def]

/-- Bornemann's Nyström determinant difference expansion specialized to `transceiverOp` and
`rxNystromDet`. -/
theorem lemma2_fredholmDet_sub_rxNystromDet {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (hP : 0 ≤ P) (m : ℕ) (z : ℂ) :
    (z • transceiverOp l d lam Z₀ P).fredholmDet - rxNystromDet l d lam Z₀ P m z =
      ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        ((∫ x : Fin (n + 1) → ℝ, kernelEDetIntegrand l d lam Z₀ P (n + 1) x
            ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
          Quadrature.productMidpointSum (kernelEDetIntegrand l d lam Z₀ P (n + 1))
            (fun _ ↦ 0) (fun _ ↦ l) (fun _ ↦ m)) := by
  let K : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l → ℂ :=
    fun p ↦ kernelE l d lam Z₀ P p.1.1 p.2.1
  have hK_cont : Continuous K :=
    (contDiff_kernelE hd).continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have hK_bd : ∃ C : ℝ, ∀ p : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l, ‖K p‖ ≤ C := by
    let S : Set (ℝ × ℝ) := Set.Icc 0 l ×ˢ Set.Icc 0 l
    have hKc : Continuous (fun p : ℝ × ℝ ↦ kernelE l d lam Z₀ P p.1 p.2) :=
      (contDiff_kernelE hd).continuous
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact S).exists_isMaxOn
      ⟨(0, 0), ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩⟩ hKc.norm.continuousOn
    exact ⟨‖kernelE l d lam Z₀ P p₀.1 p₀.2‖, fun p ↦ hp₀ (Set.mk_mem_prod p.1.2 p.2.2)⟩
  have hT_tc : (hilbertSchmidtIntegralCLM (kernelEL2 l d lam Z₀ P)).nuclearENorm < ⊤ := by
    rw [← transceiverOp_eq_hilbertSchmidtIntegralCLM hl hd hP]
    exact transceiverOp_nuclearENorm_lt_top l d lam Z₀ P
  have hT_tr : (hilbertSchmidtIntegralCLM (kernelEL2 l d lam Z₀ P)).operatorTrace =
      ∫ x : Set.Icc (0 : ℝ) l, K (x, x) ∂(iccMeasure l) := by
    rw [← transceiverOp_eq_hilbertSchmidtIntegralCLM hl hd hP,
      transceiverOp_operatorTrace_eq_integral_diag hl hd hP, iccMeasure_def]
    exact (MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hl
      (g' := fun r ↦ kernelE l d lam Z₀ P r r) fun _ ↦ rfl).symm
  have hborn := MeasureTheory.fredholmDet_sub_nystromDet_eq_tsum hK_cont.measurable hK_bd
    (kernelEL2 l d lam Z₀ P) (coeFn_kernelEL2 hd) hT_tc hT_tr
    (fun i : Fin m ↦ ⟨antennaNode l m i, antennaNode_mem_Icc hl i⟩)
    (fun _ : Fin m ↦ ((l / m : ℝ) : ℂ)) z
  rw [← transceiverOp_eq_hilbertSchmidtIntegralCLM hl hd hP] at hborn
  change (z • transceiverOp l d lam Z₀ P).fredholmDet - rxNystromDet l d lam Z₀ P m z = _ at hborn
  rw [hborn]
  refine tsum_congr fun n ↦ ?_
  rw [kernelDetIntegral_kernelE_eq_boxIntegral hd (n + 1),
    productMidpointSum_kernelEDetIntegrand_eq]

end NystromAndLemma2

/-! ### 2. Multivariate Quadrature Error and Hadamard Second-Derivative Bound -/

section MultivariateQuadratureBound

private lemma hasDerivAt_fst_pair {g : ℝ × ℝ → ℂ} (hg : Differentiable ℝ g) (u v : ℝ) :
    HasDerivAt (fun z ↦ g (z, v)) (fderiv ℝ g (u, v) (1, 0)) u := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (z, v)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  exact (hg (u, v)).hasFDerivAt.comp_hasDerivAt u h1

private lemma hasDerivAt_snd_pair {g : ℝ × ℝ → ℂ} (hg : Differentiable ℝ g) (u v : ℝ) :
    HasDerivAt (fun z ↦ g (u, z)) (fderiv ℝ g (u, v) (0, 1)) v := by
  have h2 : HasDerivAt (fun z : ℝ ↦ (u, z)) (0, 1) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact (hg (u, v)).hasFDerivAt.comp_hasDerivAt v h2

private lemma fderiv_apply_eq_snd_fderiv {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (w₁ w₂ p : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂ = fderiv ℝ (fderiv ℝ g) p w₂ w₁ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  have hcomp := (ContinuousLinearMap.apply ℝ ℂ w₁).hasFDerivAt.comp p hdf.hasFDerivAt
  exact congrArg (fun L ↦ L w₂) hcomp.fderiv

private lemma norm_dir_pair_fst : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]

private lemma norm_dir_pair_snd : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]

private lemma norm_snd_fderiv_le_iteratedFDeriv_two {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    {w₁ w₂ : ℝ × ℝ} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂‖ ≤ ‖iteratedFDeriv ℝ 2 g p‖ := by
  rw [fderiv_apply_eq_snd_fderiv hg w₁ w₂ p]
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) g p ![w₂, w₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
  rw [← h2]
  calc ‖iteratedFDeriv ℝ 2 g p ![w₂, w₁]‖
      ≤ ‖iteratedFDeriv ℝ 2 g p‖ * ∏ i : Fin 2, ‖(![w₂, w₁] : Fin 2 → ℝ × ℝ) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 g p‖ := by simp [Fin.prod_univ_two, hw₁, hw₂]

/-- Multivariate $C^2$ composite midpoint error bound for `kernelEDetIntegrand` on `[0, l]^n`. -/
theorem norm_integral_kernelEDetIntegrand_sub_productMidpointSum_le
    {l d lam Z₀ P A : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0) (hA : 0 ≤ A)
    (hbound : ∀ k ≤ 2, ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ kernelE l d lam Z₀ P p.1 p.2) (u, v)‖ ≤ A)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ‖(∫ x : Fin n → ℝ, kernelEDetIntegrand l d lam Z₀ P n x
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
      Quadrature.productMidpointSum (kernelEDetIntegrand l d lam Z₀ P n)
        (fun _ ↦ 0) (fun _ ↦ l) (fun _ ↦ m)‖ ≤
      l ^ (n + 2) * (n : ℝ) ^ ((n : ℝ) / 2 + 1) * A ^ n / (6 * (m : ℝ) ^ 2) := by
  let F : ℝ × ℝ → ℂ := fun p ↦ kernelE l d lam Z₀ P p.1 p.2
  have hF_inf : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_kernelE hd
  have hF3 : ContDiff ℝ 3 F := hF_inf.of_le (by simp)
  have hF2 : ContDiff ℝ 2 F := hF3.of_le (by norm_num)
  have hDF2 : ContDiff ℝ 2 (fderiv ℝ F) := hF3.fderiv_right (m := 2) (by norm_num)
  have hDF1 : ContDiff ℝ 1 (fderiv ℝ F) := hDF2.of_le (by norm_num)
  let K : ℝ → ℝ → ℂ := fun u v ↦ F (u, v)
  let K₁₀ : ℝ → ℝ → ℂ := fun u v ↦ fderiv ℝ F (u, v) (1, 0)
  let K₀₁ : ℝ → ℝ → ℂ := fun u v ↦ fderiv ℝ F (u, v) (0, 1)
  let K₂₀ : ℝ → ℝ → ℂ := fun u v ↦ fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) (u, v) (1, 0)
  let K₁₁ : ℝ → ℝ → ℂ := fun u v ↦ fderiv ℝ (fun p ↦ fderiv ℝ F p (1, 0)) (u, v) (0, 1)
  let K₀₂ : ℝ → ℝ → ℂ := fun u v ↦ fderiv ℝ (fun p ↦ fderiv ℝ F p (0, 1)) (u, v) (0, 1)
  have hK_diff : Differentiable ℝ F := hF2.differentiable (by norm_num)
  have hK₁₀_diff : Differentiable ℝ (fun p ↦ fderiv ℝ F p (1, 0)) :=
    (hDF1.clm_apply contDiff_const).differentiable one_ne_zero
  have hK₀₁_diff : Differentiable ℝ (fun p ↦ fderiv ℝ F p (0, 1)) :=
    (hDF1.clm_apply contDiff_const).differentiable one_ne_zero
  have hK₁₁_cont : Continuous (Function.uncurry K₁₁) :=
    (((hDF2.clm_apply contDiff_const).fderiv_right (m := 0)
      (by norm_num)).continuous.clm_apply continuous_const)
  have hK_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ‖K u v‖ ≤ A := fun u hu v hv ↦
    (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := F) (x := (u, v))).symm.trans_le
      (hbound 0 (by omega) u hu v hv)
  have hK₁₀_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ‖K₁₀ u v‖ ≤ A := fun u hu v hv ↦
    ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by
      rw [norm_dir_pair_fst, mul_one, norm_iteratedFDeriv_one])).trans
      (hbound 1 (by omega) u hu v hv)
  have hK₀₁_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ‖K₀₁ u v‖ ≤ A := fun u hu v hv ↦
    ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by
      rw [norm_dir_pair_snd, mul_one, norm_iteratedFDeriv_one])).trans
      (hbound 1 (by omega) u hu v hv)
  have hK₂₀_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ‖K₂₀ u v‖ ≤ A := fun u hu v hv ↦
    (norm_snd_fderiv_le_iteratedFDeriv_two hF2 norm_dir_pair_fst norm_dir_pair_fst (u, v)).trans
      (hbound 2 le_rfl u hu v hv)
  have hK₁₁_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ‖K₁₁ u v‖ ≤ A := fun u hu v hv ↦
    (norm_snd_fderiv_le_iteratedFDeriv_two hF2 norm_dir_pair_fst norm_dir_pair_snd (u, v)).trans
      (hbound 2 le_rfl u hu v hv)
  have hK₀₂_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ‖K₀₂ u v‖ ≤ A := fun u hu v hv ↦
    (norm_snd_fderiv_le_iteratedFDeriv_two hF2 norm_dir_pair_snd norm_dir_pair_snd (u, v)).trans
      (hbound 2 le_rfl u hu v hv)
  have hslice_smooth (i : Fin n) (x : Fin n → ℝ) :
      ContDiff ℝ 2 (fun t ↦ kernelEDetIntegrand l d lam Z₀ P n (Function.update x i t)) := by
    have hupd : ContDiff ℝ 2 (fun t : ℝ ↦ Function.update x i t) := by
      rw [contDiff_pi]; intro j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne hj]; exact contDiff_const
    exact ((contDiff_kernelEDetIntegrand hd n).of_le (by simp)).comp hupd
  have hderiv2 (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j ≠ i, x j ∈ Set.Icc 0 l)
      (t : ℝ) (ht : t ∈ Set.Ioo 0 l) :
      ‖iteratedDeriv 2 (fun s ↦ kernelEDetIntegrand l d lam Z₀ P n (Function.update x i s)) t‖ ≤
        4 * (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n := by
    have h10 : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun z ↦ K z v) (K₁₀ u v) u := fun u _ v _ ↦ hasDerivAt_fst_pair hK_diff u v
    have h01 : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun z ↦ K u z) (K₀₁ u v) v := fun u _ v _ ↦ hasDerivAt_snd_pair hK_diff u v
    have h20 : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun z ↦ K₁₀ z v) (K₂₀ u v) u :=
      fun u _ v _ ↦ hasDerivAt_fst_pair hK₁₀_diff u v
    have h11_row : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun z ↦ K₁₀ u z) (K₁₁ u v) v :=
      fun u _ v _ ↦ hasDerivAt_snd_pair hK₁₀_diff u v
    have h11_col : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun z ↦ K₀₁ z v) (K₁₁ u v) u := fun u _ v _ ↦ by
      have hd0 := hasDerivAt_fst_pair hK₀₁_diff u v
      have hsymm : fderiv ℝ (fun p ↦ fderiv ℝ F p (0, 1)) (u, v) (1, 0) = K₁₁ u v := by
        rw [fderiv_apply_eq_snd_fderiv hF2 (0, 1) (1, 0) (u, v),
          (hF2.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
        exact (fderiv_apply_eq_snd_fderiv hF2 (1, 0) (0, 1) (u, v)).symm
      rwa [hsymm] at hd0
    have h02 : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun z ↦ K₀₁ u z) (K₀₂ u v) v :=
      fun u _ v _ ↦ hasDerivAt_snd_pair hK₀₁_diff u v
    have hd1 : ∀ s : ℝ, HasDerivAt
        (fun u ↦ kernelEDetIntegrand l d lam Z₀ P n (Function.update x i u))
        (Matrix.updateKernelRowColDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁) x i s) s :=
      fun s ↦ Matrix.hasDerivAt_det_updateKernel K K₁₀ K₀₁ isOpen_univ subset_rfl i
        h10 h01 (hK₁₀_diff.continuous.continuousOn) (fun _ _ ↦ trivial) trivial
    have hd2 : HasDerivAt
        (Matrix.updateKernelRowColDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁) x i)
        (Matrix.updateKernelRowColSecondDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁)
          (fun _ ↦ K₂₀) (fun _ ↦ K₁₁) (fun _ ↦ K₀₂) x i t) t :=
      Matrix.hasDerivAt_second_det_updateKernel K K₁₀ K₀₁ K₂₀ K₁₁ K₀₂ isOpen_univ subset_rfl i
        h10 h01 h20 h11_row h11_col h02 hK₁₁_cont.continuousOn (fun _ _ ↦ trivial) trivial
    have hiter : iteratedDeriv 2
        (fun s ↦ kernelEDetIntegrand l d lam Z₀ P n (Function.update x i s)) t =
        Matrix.updateKernelRowColSecondDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁)
          (fun _ ↦ K₂₀) (fun _ ↦ K₁₁) (fun _ ↦ K₀₂) x i t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun u ↦ kernelEDetIntegrand l d lam Z₀ P n (Function.update x i u)) =
          Matrix.updateKernelRowColDeriv (fun _ ↦ K) (fun _ ↦ K₁₀) (fun _ ↦ K₀₁) x i from
          funext fun s ↦ (hd1 s).deriv,
        hd2.deriv]
    rw [hiter]
    exact Matrix.norm_det_updateKernel_secondDeriv_le K K₁₀ K₀₁ K₂₀ K₁₁ K₀₂ i
      hx (Set.Ioo_subset_Icc_self ht) hA hK_bd hK₁₀_bd hK₀₁_bd hK₂₀_bd hK₁₁_bd hK₀₂_bd
  have hquad := Quadrature.norm_integral_sub_productMidpointSum_uniform_cube_le
    (f := kernelEDetIntegrand l d lam Z₀ P n) (a₀ := 0) (b₀ := l)
    (M := 4 * (n : ℝ) ^ ((n : ℝ) / 2) * A ^ n) hl hm
    ((contDiff_kernelEDetIntegrand hd n).continuous.continuousOn)
    (fun i x _ ↦ (hslice_smooth i x).contDiffOn)
    (fun i x hx t ht ↦ hderiv2 i x (fun j _ ↦ hx j (Set.mem_univ j)) t ht)
  refine hquad.trans_eq ?_
  rw [sub_zero]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    ring

/-- Existence of a uniform $C^2$ bound `A ≥ 0` on `kernelE` yielding the $O(m^{-2})$ multivariate
quadrature error bound for `kernelEDetIntegrand` on `[0, l]^n`. -/
theorem exists_kernelEDetIntegrand_quadrature_bound {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n m : ℕ, 1 ≤ m →
      ‖(∫ x : Fin n → ℝ, kernelEDetIntegrand l d lam Z₀ P n x
          ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
        Quadrature.productMidpointSum (kernelEDetIntegrand l d lam Z₀ P n)
          (fun _ ↦ 0) (fun _ ↦ l) (fun _ ↦ m)‖ ≤
        l ^ (n + 2) * (n : ℝ) ^ ((n : ℝ) / 2 + 1) * A ^ n / (6 * (m : ℝ) ^ 2) := by
  obtain ⟨A₀, hA₀, h0⟩ := exists_bound_iteratedFDeriv_kernelE (l := l) (lam := lam) (Z₀ := Z₀)
    (P := P) hl hd 0
  obtain ⟨A₁, hA₁, h1⟩ := exists_bound_iteratedFDeriv_kernelE (l := l) (lam := lam) (Z₀ := Z₀)
    (P := P) hl hd 1
  obtain ⟨A₂, hA₂, h2⟩ := exists_bound_iteratedFDeriv_kernelE (l := l) (lam := lam) (Z₀ := Z₀)
    (P := P) hl hd 2
  let A : ℝ := max A₀ (max A₁ A₂)
  refine ⟨A, le_trans hA₀ (le_max_left _ _), fun n m hm ↦ ?_⟩
  refine norm_integral_kernelEDetIntegrand_sub_productMidpointSum_le hl hd
    (le_trans hA₀ (le_max_left _ _)) (fun k hk u hu v hv ↦ ?_) n hm
  interval_cases k
  · exact (h0 u hu v hv).trans (le_max_left _ _)
  · exact (h1 u hu v hv).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (h2 u hu v hv).trans (le_trans (le_max_right _ _) (le_max_right _ _))

end MultivariateQuadratureBound

/-! ### 3. Uniform Noise-Power Lower Bound, Bornemann Series Summability, and Lemma 3 -/

section UniformLowerBoundAndLemma3

/-- Uniform positive lower bound on `(l / m) * rxNoisePower l d lam Z₀ P n₀ m` valid for all
`m ≥ 1`. -/
theorem rxNoisePower_scaled_ge {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ} (hm : 1 ≤ m) :
    let gmin := Z₀ * d ^ 2 / (4 * lam * (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3) *
      min 1 (2 * Real.pi * d / lam)
    n₀ * P * l ^ 2 * gmin ^ 2 / (∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re) ≤
      (l / m) * rxNoisePower l d lam Z₀ P n₀ m := by
  intro gmin
  have hg_nonneg : 0 ≤ gmin := by positivity
  have hI_pos : 0 < ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re :=
    intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ hP
  have hdiag_ge (r : ℝ) (hr : r ∈ Set.Icc 0 l) :
      P * l * gmin ^ 2 ≤ (kernelE l d lam Z₀ P r r).re := by
    rw [re_kernelE_diag_eq]
    have hcont : Continuous (fun s : ℝ ↦ ‖greenScalar d lam Z₀ r s‖ ^ 2) := by
      have hg := (contDiff_greenScalar (lam := lam) (Z₀ := Z₀) hd.ne').continuous
      exact (hg.comp (continuous_const.prodMk continuous_id)).norm.pow 2
    have hint := intervalIntegral.integral_mono_on hl.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ gmin ^ 2) volume 0 l)
      (hcont.intervalIntegrable 0 l) fun s hs ↦
        pow_le_pow_left₀ hg_nonneg (norm_greenScalar_ge_on_Icc hl.le hd hlam hZ₀ hr hs) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    exact (mul_le_mul_of_nonneg_left hint hP.le).trans_eq' (by ring)
  have hsum_ge : (m : ℝ) * (P * l * gmin ^ 2) ≤
      ∑ i : Fin m, (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re := by
    calc (m : ℝ) * (P * l * gmin ^ 2)
        = ∑ _i : Fin m, P * l * gmin ^ 2 := by simp
      _ ≤ ∑ i : Fin m, (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re :=
          Finset.sum_le_sum fun i _ ↦ hdiag_ge _ (antennaNode_mem_Icc hl.le i)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  rw [rxNoisePower_def]
  calc n₀ * P * l ^ 2 * gmin ^ 2 / (∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re)
      = (l / m) * (n₀ * ((m : ℝ) * (P * l * gmin ^ 2)) /
          (∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re)) := by
        field_simp [hm_pos.ne', hI_pos.ne']
    _ ≤ (l / m) * (n₀ * (∑ i : Fin m,
            (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re) /
          (∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re)) := by
        gcongr

/-- Uniform positive lower bound `0 < c_low ≤ (l / m) * rxNoisePower` and matching upper bound
`2 * m / (l * rxNoisePower) ≤ 2 / c_low` for all `m ≥ 1`. -/
theorem exists_pos_le_div_rxNoisePower {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ m : ℕ, 1 ≤ m →
      c_low ≤ (l / m) * rxNoisePower l d lam Z₀ P n₀ m ∧
        2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) ≤ 2 / c_low := by
  let gmin := Z₀ * d ^ 2 / (4 * lam * (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3) *
    min 1 (2 * Real.pi * d / lam)
  have hg_pos : 0 < gmin := by
    have hmin : 0 < min 1 (2 * Real.pi * d / lam) := lt_min zero_lt_one (by positivity)
    have hrt : 0 < Real.sqrt (l ^ 2 + d ^ 2) := Real.sqrt_pos.2 (by positivity)
    exact mul_pos (div_pos (by positivity) (by positivity)) hmin
  have hI_pos : 0 < ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re :=
    intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ hP
  let c_low := n₀ * P * l ^ 2 * gmin ^ 2 / (∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re)
  refine ⟨c_low, by positivity, fun m hm ↦ ?_⟩
  have hge := rxNoisePower_scaled_ge hl hd hlam hZ₀ hP hn₀ hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hn₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  have hdiv_eq : 2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) =
      2 / ((l / m) * rxNoisePower l d lam Z₀ P n₀ m) := by
    field_simp [hl.ne', hm_pos.ne', hn₁.ne']
  refine ⟨hge, hdiv_eq ▸ div_le_div_of_nonneg_left zero_le_two (by positivity) hge⟩

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by have := nat_lt_two_pow n; rw [pow_succ]; omega

/-- Core summability of the Bornemann series factor
`n ↦ ((n + 1) ^ ((n + 1) / 2 + 1) / (n + 1)!) * c ^ (n + 1)`. -/
theorem summable_bornemann_factor (c : ℝ) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) / ((n + 1).factorial : ℝ)) * c ^ (n + 1) := by
  have hnonneg : ∀ b : ℝ, 0 ≤ b → Summable fun n : ℕ ↦
      ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) / ((n + 1).factorial : ℝ)) * b ^ (n + 1) := by
    intro b hb
    let K₀ : ℝ := Real.exp 1 * b
    have hK₀ : 0 ≤ K₀ := mul_nonneg (Real.exp_pos 1).le hb
    let N : ℕ := Nat.ceil ((4 * K₀) ^ 2) + 1
    rw [← summable_nat_add_iff N]
    have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + N) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom
    let k : ℕ := m + N + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hpow_fac : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)
      exact (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_self k))).trans hsum
    have hsqrt_ge : 4 * K₀ ≤ Real.sqrt (k : ℝ) := by
      rw [Real.le_sqrt (by positivity) hk_pos.le]
      have hceil : (4 * K₀) ^ 2 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      exact hceil.trans (by exact_mod_cast (by omega : N ≤ k))
    have hrpow_sq : (k : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) = (k : ℝ) ^ k := by
      rw [← Real.rpow_add hk_pos, add_halves, Real.rpow_natCast]
    have hrpow_sqrt : (k : ℝ) ^ ((k : ℝ) / 2) = (Real.sqrt (k : ℝ)) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (((k : ℝ) ^ (1 / 2 : ℝ))) k,
        ← Real.rpow_mul hk_pos.le]; ring_nf
    have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    have hdiv_le : (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) ≤
        (Real.exp 1) ^ k / (Real.sqrt (k : ℝ)) ^ k := by
      rw [← hrpow_sqrt, ← hexp,
        div_le_div_iff₀ hfac_pos (Real.rpow_pos_of_pos hk_pos _), hrpow_sq]
      exact (div_le_iff₀ hfac_pos).1 hpow_fac
    have hk_two : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (nat_lt_two_pow k).le
    have hquarter : K₀ / Real.sqrt (k : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hk_pos)]; linarith
    have hstep1 : ((k : ℝ) ^ ((k : ℝ) / 2 + 1) / (k.factorial : ℝ)) * b ^ k =
        (k : ℝ) * (((k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * b ^ k) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]; ring
    have hstep2 : (k : ℝ) * (((k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * b ^ k) ≤
        (k : ℝ) * (K₀ / Real.sqrt (k : ℝ)) ^ k := by
      refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
      calc ((k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * b ^ k
          ≤ ((Real.exp 1) ^ k / (Real.sqrt (k : ℝ)) ^ k) * b ^ k :=
            mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hb k)
        _ = (K₀ / Real.sqrt (k : ℝ)) ^ k := by
            dsimp [K₀]; rw [div_mul_eq_mul_div, ← mul_pow, ← div_pow]
    have hstep3 : (k : ℝ) * (K₀ / Real.sqrt (k : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      calc (k : ℝ) * (K₀ / Real.sqrt (k : ℝ)) ^ k
          ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k :=
            mul_le_mul hk_two (pow_le_pow_left₀ (by positivity) hquarter k) (by positivity)
              (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hstep4 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (m + N) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ (m + N))
    have hk_cast : ((m + N : ℕ) : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    rw [hk_cast, show m + N + 1 = k from rfl]
    exact hstep1.trans_le (hstep2.trans (hstep3.trans hstep4))
  refine .of_norm ((hnonneg |c| (abs_nonneg c)).congr fun n ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_pow, Real.norm_eq_abs]

/-- Summability of the Bornemann $O(m^{-2})$ error series for the discrete receiver. -/
theorem summable_bornemann_bound (z_max l A : ℝ) :
    Summable fun n : ℕ ↦
      (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1)) := by
  refine ((summable_bornemann_factor (z_max * l * A)).mul_left (l ^ 2)).congr fun n ↦ ?_
  rw [mul_pow, mul_pow, show n + 3 = (n + 1) + 2 by omega, pow_add]; ring

/-- Summability of the bivariate Bornemann $O(m^{-2})$ error series (`2n` quadrature variables)
for the discrete transceiver. -/
theorem summable_bornemann_bound_bivar (z_max l A : ℝ) :
    Summable fun n : ℕ ↦
      (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        (l ^ (2 * (n + 1) + 2) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1)) := by
  refine ((summable_bornemann_factor (z_max * l ^ 2 * A)).mul_left (l ^ 2)).congr fun n ↦ ?_
  rw [pow_add l (2 * (n + 1)) 2, pow_mul l 2 (n + 1), mul_pow, mul_pow]; ring

/-- Quantitative $O(m^{-2})$ bound for `|I_1 - I_0'|` valid for all `m ≥ 1`. -/
theorem abs_rxDiscreteMutualInfo_sub_rxIntermediateMutualInfo_le
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |rxDiscreteMutualInfo l d lam Z₀ P n₀ m -
        rxIntermediateMutualInfo l d lam Z₀ P n₀ m| ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨c_low, hc_low, hc_bd⟩ := exists_pos_le_div_rxNoisePower hl hd hlam hZ₀ hP hn₀
  obtain ⟨A, hA, hquad⟩ := exists_kernelEDetIntegrand_quadrature_bound (d := d) (lam := lam)
    (Z₀ := Z₀) (P := P) hl.le hd.ne'
  let z_max : ℝ := 2 / c_low
  let C : ℝ := (1 / 6) * ∑' n : ℕ, (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
    (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1))
  have hsum : Summable fun n : ℕ ↦ (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
      (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1)) :=
    summable_bornemann_bound z_max l A
  refine ⟨C, mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity), fun m hm ↦ ?_⟩
  let n₁ := rxNoisePower l d lam Z₀ P n₀ m
  let z₁ : ℝ := 2 * (m : ℝ) / (l * n₁)
  have hn₁ : 0 < n₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  have hz₁_nonneg : 0 ≤ z₁ := by positivity
  have hz₁_le : z₁ ≤ z_max := (hc_bd m hm).2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let a : ℝ := (rxNystromDet l d lam Z₀ P m (z₁ : ℂ)).re
  let b : ℝ := (((z₁ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re
  have ha1 : 1 ≤ a := one_le_re_rxNystromDet hl hd hlam hZ₀ hP hn₀ hm
  have hb1 : 1 ≤ b := (one_le_re_fredholmDet_smul_transceiverOp hz₁_nonneg).1
  have hlog : |rxDiscreteMutualInfo l d lam Z₀ P n₀ m -
      rxIntermediateMutualInfo l d lam Z₀ P n₀ m| ≤ |a - b| := by
    rw [rxDiscreteMutualInfo_eq_log_re_rxNystromDet hl hd hlam hZ₀ hP hn₀ hm,
      rxIntermediateMutualInfo_def]
    change |Real.log a - Real.log b| ≤ |a - b|
    exact (Real.abs_log_sub_log_le_div_min (by positivity) (by positivity)).trans
      (div_le_self (abs_nonneg _) (le_min ha1 hb1))
  have hdet_diff : |a - b| ≤
      ‖((z₁ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet -
        rxNystromDet l d lam Z₀ P m (z₁ : ℂ)‖ := by
    rw [abs_sub_comm]
    simpa [a, b] using Complex.abs_re_le_norm
      (((z₁ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet -
        rxNystromDet l d lam Z₀ P m (z₁ : ℂ))
  let term : ℕ → ℂ := fun n ↦ ((z₁ : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
    ((∫ x : Fin (n + 1) → ℝ, kernelEDetIntegrand l d lam Z₀ P (n + 1) x
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
      Quadrature.productMidpointSum (kernelEDetIntegrand l d lam Z₀ P (n + 1))
        (fun _ ↦ 0) (fun _ ↦ l) (fun _ ↦ m))
  let maj : ℕ → ℝ := fun n ↦ (1 / (6 * (m : ℝ) ^ 2)) *
    ((z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
      (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1)))
  have hterm_le (n : ℕ) : ‖term n‖ ≤ maj n := by
    dsimp only [term, maj]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hz₁_nonneg, Complex.norm_natCast]
    have hq := hquad (n + 1) m hm
    rw [show n + 1 + 2 = n + 3 by omega] at hq
    simp only [Nat.cast_add, Nat.cast_one] at hq
    calc (z₁ ^ (n + 1) / ((n + 1).factorial : ℝ)) * _
        ≤ (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1) /
              (6 * (m : ℝ) ^ 2)) :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz₁_nonneg hz₁_le _)
              (by positivity))
            hq (norm_nonneg _) (by positivity)
      _ = (1 / (6 * (m : ℝ) ^ 2)) *
            ((z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1))) := by ring
  have hmaj_sum : Summable maj := hsum.mul_left (1 / (6 * (m : ℝ) ^ 2))
  have hterm_sum : Summable (fun n ↦ ‖term n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
  have htsum_bd : ‖∑' n : ℕ, term n‖ ≤ C / (m : ℝ) ^ 2 := by
    calc ‖∑' n : ℕ, term n‖ ≤ ∑' n : ℕ, ‖term n‖ := norm_tsum_le_tsum_norm hterm_sum
      _ ≤ ∑' n : ℕ, maj n := hterm_sum.tsum_le_tsum hterm_le hmaj_sum
      _ = (1 / (6 * (m : ℝ) ^ 2)) * ∑' n : ℕ, (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            (l ^ (n + 3) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * A ^ (n + 1)) := tsum_mul_left
      _ = C / (m : ℝ) ^ 2 := by dsimp [C]; ring
  rw [lemma2_fredholmDet_sub_rxNystromDet hl.le hd.ne' hP.le m (z₁ : ℂ)] at hdet_diff
  exact hlog.trans (hdet_diff.trans htsum_bd)

/-- Convergence `I_1 - I_0' → 0` as `m → ∞`. -/
theorem tendsto_rxDiscreteMutualInfo_sub_rxIntermediateMutualInfo
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) :
    Tendsto (fun m : ℕ ↦ rxDiscreteMutualInfo l d lam Z₀ P n₀ m -
        rxIntermediateMutualInfo l d lam Z₀ P n₀ m)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    abs_rxDiscreteMutualInfo_sub_rxIntermediateMutualInfo_le hl hd hlam hZ₀ hP hn₀
  exact squeeze_zero_norm'
    (eventually_atTop.2 ⟨1, fun m hm ↦ by simpa [Real.norm_eq_abs] using hbd m hm⟩)
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))

end UniformLowerBoundAndLemma3

/-! ### 4. Fredholm Determinant Lipschitz Bound and Theorem 1 -/

section Theorem1

/-- Mean-value Lipschitz bound on `[0, z_max]` for the real Fredholm determinant
`t ↦ ((t : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet.re`. -/
theorem abs_re_fredholmDet_smul_transceiverOp_sub_le
    (l d lam Z₀ P : ℝ) {z_max : ℝ} (hz : 0 ≤ z_max) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc 0 z_max, ∀ y ∈ Set.Icc 0 z_max,
      |(((x : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re -
          (((y : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re| ≤ M * |x - y| := by
  let f : ℂ → ℂ := fun z ↦ (z • transceiverOp l d lam Z₀ P).fredholmDet
  have hf : Differentiable ℂ f :=
    ContinuousLinearMap.differentiable_fredholmDet_smul
      (transceiverOp_nuclearENorm_lt_top l d lam Z₀ P)
  have hcont_df : Continuous (fun t : ℝ ↦ ‖deriv f (t : ℂ)‖) :=
    (hf.deriv.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hz⟩⟩ hcont_df.continuousOn
  let M : ℝ := ‖deriv f (t₀ : ℂ)‖
  refine ⟨M, norm_nonneg _, fun x hx y hy ↦ ?_⟩
  have hderiv : ∀ t ∈ Set.Icc 0 z_max,
      HasDerivWithinAt (fun u : ℝ ↦ f (u : ℂ)) (deriv f (t : ℂ)) (Set.Icc 0 z_max) t :=
    fun t _ ↦ ((hf (t : ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hmvt := (convex_Icc 0 z_max).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (fun t ht ↦ ht₀ ht) hy hx
  have hre : |(f (x : ℂ)).re - (f (y : ℂ)).re| ≤ ‖f (x : ℂ) - f (y : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (f (x : ℂ) - f (y : ℂ))
  exact hre.trans (by simpa [Real.norm_eq_abs] using hmvt)

/-- Quantitative $O(m^{-2})$ bound for `|I_0' - I_0|` valid for all `m ≥ 1`. -/
theorem abs_rxIntermediateMutualInfo_sub_continuousMutualInfo_le
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |rxIntermediateMutualInfo l d lam Z₀ P n₀ m -
        continuousMutualInfo l d lam Z₀ P n₀| ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨c_low, hc_low, hc_bd⟩ := exists_pos_le_div_rxNoisePower hl hd hlam hZ₀ hP hn₀
  obtain ⟨C₁, hC₁, hlem1⟩ := exists_rxNoisePower_convergence hl hd hlam hZ₀ hP hn₀.le
  let z : ℝ := 2 / n₀
  let z_max : ℝ := max z (2 / c_low)
  have hz_nonneg : 0 ≤ z := by positivity
  have hz_max : 0 ≤ z_max := le_trans hz_nonneg (le_max_left _ _)
  obtain ⟨M, hM, hlip⟩ := abs_re_fredholmDet_smul_transceiverOp_sub_le l d lam Z₀ P hz_max
  let C : ℝ := M * (2 / (n₀ * c_low)) * C₁
  refine ⟨C, by positivity, fun m hm ↦ ?_⟩
  let n₁ := rxNoisePower l d lam Z₀ P n₀ m
  let z₁ : ℝ := 2 * (m : ℝ) / (l * n₁)
  have hn₁ : 0 < n₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  have hz₁_nonneg : 0 ≤ z₁ := by positivity
  have hz_mem : z ∈ Set.Icc 0 z_max := ⟨hz_nonneg, le_max_left _ _⟩
  have hz₁_mem : z₁ ∈ Set.Icc 0 z_max := ⟨hz₁_nonneg, (hc_bd m hm).2.trans (le_max_right _ _)⟩
  let a : ℝ := (((z₁ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re
  let b : ℝ := (((z : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re
  have ha1 : 1 ≤ a := (one_le_re_fredholmDet_smul_transceiverOp hz₁_nonneg).1
  have hb1 : 1 ≤ b := (one_le_re_fredholmDet_smul_transceiverOp hz_nonneg).1
  have hlog : |rxIntermediateMutualInfo l d lam Z₀ P n₀ m -
      continuousMutualInfo l d lam Z₀ P n₀| ≤ |a - b| := by
    rw [rxIntermediateMutualInfo_def, continuousMutualInfo_def]
    change |Real.log a - Real.log b| ≤ |a - b|
    exact (Real.abs_log_sub_log_le_div_min (by positivity) (by positivity)).trans
      (div_le_self (abs_nonneg _) (le_min ha1 hb1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hscaled_pos : 0 < (l / m) * n₁ := by positivity
  have hz_diff : |z₁ - z| ≤ (2 / (n₀ * c_low)) * |(l / m) * n₁ - n₀| := by
    have heq : z₁ - z = -(2 * ((l / m) * n₁ - n₀)) / (n₀ * ((l / m) * n₁)) := by
      dsimp only [z₁, z]; field_simp [hl.ne', hm_pos.ne', hn₁.ne', hn₀.ne']; ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (mul_pos hn₀ hscaled_pos)]
    calc 2 * |(l / m) * n₁ - n₀| / (n₀ * ((l / m) * n₁))
        ≤ 2 * |(l / m) * n₁ - n₀| / (n₀ * c_low) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (hc_bd m hm).1 hn₀.le)
      _ = (2 / (n₀ * c_low)) * |(l / m) * n₁ - n₀| := by ring
  calc |rxIntermediateMutualInfo l d lam Z₀ P n₀ m - continuousMutualInfo l d lam Z₀ P n₀|
      ≤ |a - b| := hlog
    _ ≤ M * |z₁ - z| := hlip z₁ hz₁_mem z hz_mem
    _ ≤ M * ((2 / (n₀ * c_low)) * |(l / m) * n₁ - n₀|) := mul_le_mul_of_nonneg_left hz_diff hM
    _ ≤ M * ((2 / (n₀ * c_low)) * (C₁ / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlem1 m hm).1 (by positivity)) hM
    _ = C / (m : ℝ) ^ 2 := by dsimp [C]; ring

/-- **Theorem 1** (convergence rate): for all `m ≥ 1`, `|I_1 - I_0| ≤ C / m^2` with `C`
independent of `m`. -/
theorem abs_rxDiscreteMutualInfo_sub_continuousMutualInfo_le
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |rxDiscreteMutualInfo l d lam Z₀ P n₀ m -
        continuousMutualInfo l d lam Z₀ P n₀| ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨C₃, hC₃, hlem3⟩ :=
    abs_rxDiscreteMutualInfo_sub_rxIntermediateMutualInfo_le hl hd hlam hZ₀ hP hn₀
  obtain ⟨C₀, hC₀, hlem0⟩ :=
    abs_rxIntermediateMutualInfo_sub_continuousMutualInfo_le hl hd hlam hZ₀ hP hn₀
  refine ⟨C₃ + C₀, add_nonneg hC₃ hC₀, fun m hm ↦ ?_⟩
  calc |rxDiscreteMutualInfo l d lam Z₀ P n₀ m - continuousMutualInfo l d lam Z₀ P n₀|
      ≤ |rxDiscreteMutualInfo l d lam Z₀ P n₀ m - rxIntermediateMutualInfo l d lam Z₀ P n₀ m| +
          |rxIntermediateMutualInfo l d lam Z₀ P n₀ m -
            continuousMutualInfo l d lam Z₀ P n₀| := abs_sub_le _ _ _
    _ ≤ C₃ / (m : ℝ) ^ 2 + C₀ / (m : ℝ) ^ 2 := add_le_add (hlem3 m hm) (hlem0 m hm)
    _ = (C₃ + C₀) / (m : ℝ) ^ 2 := by ring

/-- **Theorem 1** (convergence limit): `I_1 → I_0` as `m → ∞`. -/
theorem tendsto_rxDiscreteMutualInfo
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) :
    Tendsto (fun m : ℕ ↦ rxDiscreteMutualInfo l d lam Z₀ P n₀ m)
      atTop (𝓝 (continuousMutualInfo l d lam Z₀ P n₀)) := by
  obtain ⟨C, _, hbd⟩ :=
    abs_rxDiscreteMutualInfo_sub_continuousMutualInfo_le hl hd hlam hZ₀ hP hn₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm'
    (eventually_atTop.2 ⟨1, fun m hm ↦ by simpa [Real.norm_eq_abs] using hbd m hm⟩)
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))

end Theorem1

end Papers.arxiv_2301_08411

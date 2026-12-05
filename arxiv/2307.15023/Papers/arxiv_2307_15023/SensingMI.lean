module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2307_15023.Defs

import PaperLib.Probability.RandomMatrix.ComplexGaussianConcentration
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Sensing Mutual Information and Sensing Rate (Lemma 1)

This module formalizes the sensing echo signal model and **Lemma 1** (`SR_Def_Lemma`, Appendix A
`Proof_SR_Def_Lemma`) of Ouyang, Liu, and Zhang, *Revealing the Impact of Beamforming in ISAC*
(`arXiv:2307.15023v1`), proving under standard Lean axioms that the sensing mutual information
between the reflected echo matrix `Y_s = G X + N_s` and the complex target reflection coefficient
`β ~ CN(0, α_s)` (or equivalently the rank-one target response matrix `G = β a(θ) b(θ)^H`), both
for a fixed DFSAC signal and conditioned on a random DFSAC signal `X = √p w s^H` satisfying
`‖s‖^2 = L` almost surely, equals `log(1 + p N L α_s |w^H h_s|^2)` in nats and yields
`R_s = L⁻¹ log_2(1 + p N L α_s |w^H h_s|^2) = sensingRate N L p αs hs w` in bits per symbol.

## Main declarations

- `targetResponseMatrix`, `dfsacSignalMatrix`, `sensingNoiseMeasure`, `sensingJointMeasure`,
  `sensingEchoVec`, `sensingEchoMatrix`: canonical sensing signal model on
  `TauCeti.Probability.properComplexGaussianMeasure` and `InformationTheory.complexGaussian1D`.
- `sensingMI_beta_eq`, `sensingRate_eq_mutualInfoRV_beta`: exact fixed-signal sensing mutual
  information `I(Y_s; β)` and sensing rate `R_s`.
- `sensingMI_targetMatrix_eq`, `sensingRate_eq_mutualInfoRV_targetMatrix`: exact fixed-signal
  sensing mutual information `I(Y_s; G)` and sensing rate `R_s`.
- `sensingMI_matrix_beta_eq`, `sensingMI_matrix_targetMatrix_eq`: matrix-valued `Y_s` versions of
  `I(Y_s; β)` and `I(Y_s; G)`.
- `condSensingMI_beta_eq`, `sensingRate_eq_condMutualInfoRV_beta`,
  `condSensingMI_targetMatrix_eq`, `sensingRate_eq_condMutualInfoRV_targetMatrix`: conditional
  sensing mutual information `I(Y_s; β | X)` and `I(Y_s; G | X)` for a random DFSAC signal `X`.
- `sensingMI_nonvacuous_witness`: concrete non-degenerate witness (`M = 4, N = 5, L = 20, p = 1,
  α_s = 1`, uniform linear array steering vectors, unit `w = scBeamformer h_s`) verifying all
  hypotheses jointly with strictly positive sensing rate.

## Source correspondence

- `Manuscript.tex`, Section II-B (`Sensing Model`, Eqs. (2)–(4),
  Lemma 1 `SR_Def_Lemma`) and Appendix A (`Proof_SR_Def_Lemma`).
-/

namespace Papers.arxiv_2307_15023

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal InnerProductSpace Matrix ComplexOrder

public section

/-! ### Canonical Sensing Echo Signal Model -/

/-- The rank-one target response matrix `G = β a(θ) b(θ)^H ∈ ℂ^{N × M}` with receive steering
vector `a`, transmit steering vector `h_s = b(θ)`, and complex reflection coefficient `β`. -/
noncomputable def targetResponseMatrix {M N : ℕ} (a : EuclideanSpace ℂ (Fin N))
    (hs : EuclideanSpace ℂ (Fin M)) (β : ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun i j ↦ β * a.ofLp i * star (hs.ofLp j)

lemma targetResponseMatrix_def {M N : ℕ} (a : EuclideanSpace ℂ (Fin N))
    (hs : EuclideanSpace ℂ (Fin M)) (β : ℂ) :
    targetResponseMatrix a hs β = Matrix.of fun i j ↦ β * a.ofLp i * star (hs.ofLp j) := by
  rfl

@[simp]
lemma targetResponseMatrix_apply {M N : ℕ} (a : EuclideanSpace ℂ (Fin N))
    (hs : EuclideanSpace ℂ (Fin M)) (β : ℂ) (i : Fin N) (j : Fin M) :
    targetResponseMatrix a hs β i j = β * a.ofLp i * star (hs.ofLp j) := by
  rfl

/-- The transmitted DFSAC signal matrix `X = √p w s^H ∈ ℂ^{M × L}` with power budget `p`,
beamforming vector `w`, and data stream vector `s`. -/
noncomputable def dfsacSignalMatrix {M L : ℕ} (p : ℝ) (w : EuclideanSpace ℂ (Fin M))
    (s : EuclideanSpace ℂ (Fin L)) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun j l ↦ (Real.sqrt p : ℂ) * w.ofLp j * star (s.ofLp l)

lemma dfsacSignalMatrix_def {M L : ℕ} (p : ℝ) (w : EuclideanSpace ℂ (Fin M))
    (s : EuclideanSpace ℂ (Fin L)) :
    dfsacSignalMatrix p w s =
      Matrix.of fun j l ↦ (Real.sqrt p : ℂ) * w.ofLp j * star (s.ofLp l) := by
  rfl

@[simp]
lemma dfsacSignalMatrix_apply {M L : ℕ} (p : ℝ) (w : EuclideanSpace ℂ (Fin M))
    (s : EuclideanSpace ℂ (Fin L)) (j : Fin M) (l : Fin L) :
    dfsacSignalMatrix p w s j l = (Real.sqrt p : ℂ) * w.ofLp j * star (s.ofLp l) := by
  rfl

/-- The vectorized i.i.d. unit-variance proper complex AWGN measure `CN(0, I_{NL})` on
`Fin N × Fin L → ℂ`. -/
noncomputable def sensingNoiseMeasure (N L : ℕ) : Measure (Fin N × Fin L → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N × Fin L → ℂ)
    (1 : Matrix (Fin N × Fin L) (Fin N × Fin L) ℂ)

lemma sensingNoiseMeasure_def (N L : ℕ) :
    sensingNoiseMeasure N L =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N × Fin L → ℂ)
        (1 : Matrix (Fin N × Fin L) (Fin N × Fin L) ℂ) := by
  rfl

instance isProbabilityMeasure_sensingNoiseMeasure (N L : ℕ) :
    IsProbabilityMeasure (sensingNoiseMeasure N L) := by
  rw [sensingNoiseMeasure_def]
  infer_instance

/-- The joint probability law of the independent pair `(β, vec(N_s))`, where
`β ~ CN(0, α_s)` and `vec(N_s) ~ CN(0, I_{NL})`. -/
noncomputable def sensingJointMeasure (N L : ℕ) (αs : ℝ) :
    Measure (ℂ × (Fin N × Fin L → ℂ)) :=
  (complexGaussian1D 0 αs).prod (sensingNoiseMeasure N L)

lemma sensingJointMeasure_def (N L : ℕ) (αs : ℝ) :
    sensingJointMeasure N L αs = (complexGaussian1D 0 αs).prod (sensingNoiseMeasure N L) := by
  rfl

instance isProbabilityMeasure_sensingJointMeasure (N L : ℕ) (αs : ℝ) :
    IsProbabilityMeasure (sensingJointMeasure N L αs) := by
  rw [sensingJointMeasure_def]
  infer_instance

/-- The vectorized reflected echo signal `vec(Y_s) = vec(G X + N_s)` on `Fin N × Fin L → ℂ`. -/
noncomputable def sensingEchoVec {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) : Fin N × Fin L → ℂ :=
  fun ij ↦ (targetResponseMatrix a hs β * dfsacSignalMatrix p w s) ij.1 ij.2 + ns ij

lemma sensingEchoVec_def {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) :
    sensingEchoVec p a hs w s β ns =
      fun ij ↦ (targetResponseMatrix a hs β * dfsacSignalMatrix p w s) ij.1 ij.2 + ns ij := by
  rfl

@[simp]
lemma sensingEchoVec_apply {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) (ij : Fin N × Fin L) :
    sensingEchoVec p a hs w s β ns ij =
      (targetResponseMatrix a hs β * dfsacSignalMatrix p w s) ij.1 ij.2 + ns ij := by
  rfl

/-- Matrix-valued reflected echo signal `Y_s = G X + N_s ∈ ℂ^{N × L}`. -/
noncomputable def sensingEchoMatrix {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) : Matrix (Fin N) (Fin L) ℂ :=
  targetResponseMatrix a hs β * dfsacSignalMatrix p w s + Matrix.of (Function.curry ns)

lemma sensingEchoMatrix_def {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) :
    sensingEchoMatrix p a hs w s β ns =
      targetResponseMatrix a hs β * dfsacSignalMatrix p w s + Matrix.of (Function.curry ns) := by
  rfl

@[simp]
lemma sensingEchoMatrix_apply {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) (i : Fin N) (l : Fin L) :
    sensingEchoMatrix p a hs w s β ns i l = sensingEchoVec p a hs w s β ns (i, l) := by
  rfl

/-- Explicit rank-one factorization of the vectorized echo signal:
`vec(Y_s)_{i,l} = √p (h_s^H w) β a_i s_l^* + (N_s)_{i,l}`. -/
theorem sensingEchoVec_eq_add_mul {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) (β : ℂ)
    (ns : Fin N × Fin L → ℂ) (ij : Fin N × Fin L) :
    sensingEchoVec p a hs w s β ns ij =
      (Real.sqrt p : ℂ) * inner ℂ hs w * β * (a.ofLp ij.1 * star (s.ofLp ij.2)) + ns ij := by
  simp only [sensingEchoVec_apply, Matrix.mul_apply, targetResponseMatrix_apply,
    dfsacSignalMatrix_apply]
  congr 1
  have hinner : inner ℂ hs w = ∑ j : Fin M, star (hs.ofLp j) * w.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hinner, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Helper Lemmas: Orthogonal Decomposition and Scalar AWGN Reduction -/

section Helpers

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_star_mul_self_of_unit {ι : Type*} [Fintype ι] {e : ι → ℂ}
    (he : ∑ i : ι, ‖e i‖ ^ 2 = 1) :
    ∑ i : ι, star (e i) * e i = 1 := by
  simp_rw [star_mul_self_complex, ← Complex.ofReal_sum, he, Complex.ofReal_one]

private lemma map_inner_properComplexGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ℂ} (he : ∑ i : ι, ‖e i‖ ^ 2 = 1) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ)
        (1 : Matrix ι ι ℂ)).map (fun z : ι → ℂ ↦ ∑ i : ι, star (e i) * z i) =
      complexGaussian1D 0 1 := by
  let Lmat : Matrix Unit ι ℂ := Matrix.of fun _ j ↦ star (e j)
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : ι → ℂ) h1 Lmat 0
  have hcov : Lmat * (1 : Matrix ι ι ℂ) * Lmatᴴ = Matrix.of fun _ _ : Unit ↦ ((1 : ℝ) : ℂ) := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_one, Matrix.mul_apply]
    simp only [Lmat, Matrix.of_apply, Matrix.conjTranspose_apply, star_star]
    simpa [Complex.ofReal_one] using sum_star_mul_self_of_unit he
  have hmean : Lmat *ᵥ (0 : ι → ℂ) + 0 = fun _ : Unit ↦ (0 : ℂ) := by
    ext ⟨⟩
    simp
  have hcomp : (fun z : ι → ℂ ↦ ∑ i : ι, star (e i) * z i) =
      (fun u : Unit → ℂ ↦ u ()) ∘ (fun z : ι → ℂ ↦ Lmat *ᵥ z + 0) := by
    funext z
    simp [Lmat, Matrix.mulVec, dotProduct]
  have hmeas_aff : Measurable (fun z : ι → ℂ ↦ Lmat *ᵥ z + 0) := by
    refine Measurable.of_eval fun _ ↦ ?_
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  rw [hcomp, ← Measure.map_map (measurable_pi_apply ()) hmeas_aff, haff, hmean, hcov,
    ← complexGaussian1D_def]

private lemma indepFun_inner_orth_properComplexGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ℂ} (he : ∑ i : ι, ‖e i‖ ^ 2 = 1) :
    let Pmat : Matrix ι ι ℂ := Matrix.of fun i j ↦ e i * star (e j)
    IndepFun (fun g : ι → ℂ ↦ (1 - Pmat) *ᵥ g) (fun g : ι → ℂ ↦ ∑ i : ι, star (e i) * g i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  intro Pmat
  let Lmat : Matrix Unit ι ℂ := Matrix.of fun _ j ↦ star (e j)
  have hsum : ∑ k : ι, star (e k) * e k = 1 := sum_star_mul_self_of_unit he
  have hAB : (1 - Pmat) * Lmatᴴ = 0 := by
    ext i ⟨⟩
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pmat, Lmat, Matrix.of_apply, star_star]
    have hfactor : ∑ k : ι, e i * star (e k) * e k = e i * ∑ k : ι, star (e k) * e k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor, hsum, mul_one, sub_self]
  have hind :=
    indepFun_mulVec_properComplexGaussianMeasure_of_mul_conjTranspose_eq_zero
      (ι := ι) (κ := ι) (τ := Unit) (σsq := 1) zero_le_one hAB
  have h1eq : (((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = (1 : Matrix ι ι ℂ) := by simp
  rw [h1eq] at hind
  have hcomp := hind.comp measurable_id (measurable_pi_apply ())
  have hfun : ((fun u : Unit → ℂ ↦ u ()) ∘ fun g : ι → ℂ ↦ Lmat *ᵥ g) =
      fun g : ι → ℂ ↦ ∑ i : ι, star (e i) * g i := by
    funext g
    simp [Lmat, Matrix.mulVec, dotProduct]
  simpa [hfun] using hcomp

private lemma orth_decomp_vec {ι : Type*} [Fintype ι] [DecidableEq ι] (e g : ι → ℂ) :
    let Pmat : Matrix ι ι ℂ := Matrix.of fun i j ↦ e i * star (e j)
    (∑ j : ι, star (e j) * g j) • e + (1 - Pmat) *ᵥ g = g := by
  intro Pmat
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Matrix.mulVec, dotProduct, Pmat, Matrix.of_apply]
  have hfactor : ∑ j : ι, e i * star (e j) * g j = (∑ j : ι, star (e j) * g j) * e i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor]
  ring

private lemma indepFun_snd_prod_of_indepFun {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g ν) :
    IndepFun (fun q : α × β ↦ f q.2) (fun q : α × β ↦ (q.1, g q.2)) (μ.prod ν) := by
  have hf2 : Measurable (fun q : α × β ↦ f q.2) := hf.comp measurable_snd
  have hg2 : Measurable (fun q : α × β ↦ (q.1, g q.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map hf2.aemeasurable hg2.aemeasurable]
  have hfg : ν.map (fun b ↦ (f b, g b)) = (ν.map f).prod (ν.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 hind
  have hm1 : (μ.prod ν).map (fun q : α × β ↦ f q.2) = ν.map f := by
    have hcomp : (fun q : α × β ↦ f q.2) = f ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hm2 : (μ.prod ν).map (fun q : α × β ↦ (q.1, g q.2)) = μ.prod (ν.map g) := by
    have hcomp : (fun q : α × β ↦ (q.1, g q.2)) = Prod.map id g := rfl
    rw [hcomp, ← Measure.map_prod_map μ ν measurable_id hg, Measure.map_id]
  rw [hm1, hm2]
  let φ : α × (γ × δ) → γ × (α × δ) := fun p ↦ (p.2.1, (p.1, p.2.2))
  have hφ : Measurable φ :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have hjoint : (fun q : α × β ↦ (f q.2, (q.1, g q.2))) =
      φ ∘ Prod.map id (fun b ↦ (f b, g b)) := rfl
  rw [hjoint, ← Measure.map_map hφ (measurable_id.prodMap (hf.prodMk hg)),
    ← Measure.map_prod_map μ ν measurable_id (hf.prodMk hg), Measure.map_id, hfg]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hφ (hs.prod ht), Measure.prod_apply (hφ (hs.prod ht))]
  have hinner : ∀ a : α,
      ((ν.map f).prod (ν.map g)) (Prod.mk a ⁻¹' (φ ⁻¹' (s ×ˢ t))) =
        (ν.map f) s * (ν.map g) (Prod.mk a ⁻¹' t) := fun a ↦ by
    have hset : Prod.mk a ⁻¹' (φ ⁻¹' (s ×ˢ t)) = s ×ˢ (Prod.mk a ⁻¹' t) := by
      ext ⟨c, d⟩
      simp [φ]
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht), ← Measure.prod_apply ht]

private lemma map_add_const_complexGaussian1D_zero (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D 0 v).map (fun z : ℂ ↦ m + z) = complexGaussian1D m v := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosSemidef := by
    have hdiag : C = Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
      ext ⟨⟩ ⟨⟩
      simp [C]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) hC (1 : Matrix Unit Unit ℂ) (fun _ : Unit ↦ m)
  have hcomp : (fun z : ℂ ↦ m + z) ∘ (fun u : Unit → ℂ ↦ u ()) =
      (fun u : Unit → ℂ ↦ u ()) ∘
        (fun u : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ u + fun _ ↦ m) := by
    funext u
    simp [add_comm]
  have hmean : (1 : Matrix Unit Unit ℂ) *ᵥ (fun _ : Unit ↦ (0 : ℂ)) + (fun _ : Unit ↦ m) =
      fun _ : Unit ↦ m := by
    ext ⟨⟩
    simp
  have hcov : (1 : Matrix Unit Unit ℂ) * C * (1 : Matrix Unit Unit ℂ)ᴴ = C := by
    simp
  have hm : Measurable (fun u : Unit → ℂ ↦ u ()) := measurable_pi_apply ()
  have hmaff : Measurable (fun u : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ u + fun _ ↦ m) := by
    refine Measurable.of_eval fun _ ↦ ?_
    simp only [Matrix.one_mulVec, Pi.add_apply]
    exact (measurable_pi_apply ()).add measurable_const
  rw [complexGaussian1D_def, Measure.map_map (measurable_const_add m) hm, hcomp,
    ← Measure.map_map hm hmaff, haff, hmean, hcov, ← complexGaussian1D_def]

private lemma mutualInfoRV_scalar_awgn (c : ℂ) {αs : ℝ} (hαs : 0 ≤ αs) :
    let P : Measure (ℂ × ℂ) := (complexGaussian1D 0 αs).prod (complexGaussian1D 0 1)
    mutualInfoRV (fun q : ℂ × ℂ ↦ c * q.1 + q.2) Prod.fst P =
      ENNReal.ofReal (Real.log (1 + αs * ‖c‖ ^ 2)) := by
  intro P
  have hmS : Measurable (fun q : ℂ × ℂ ↦ c * q.1 + q.2) :=
    (measurable_const.mul measurable_fst).add measurable_snd
  have hjoint : P.map (fun q : ℂ × ℂ ↦ (q.1, c * q.1 + q.2)) =
      (complexGaussian1D 0 αs) ⊗ₘ (complexAWGNKernel c 1) := by
    ext A hA
    rw [Measure.map_apply (measurable_fst.prodMk hmS) hA,
      Measure.prod_apply (measurable_fst.prodMk hmS hA), Measure.compProd_apply hA]
    refine lintegral_congr fun b ↦ ?_
    rw [complexAWGNKernel_apply, ← map_add_const_complexGaussian1D_zero (c * b) zero_le_one,
      Measure.map_apply (measurable_const_add (c * b)) (measurable_prodMk_left hA)]
    rfl
  rw [mutualInfoRV_comm hmS.aemeasurable measurable_fst.aemeasurable, mutualInfoRV_def, hjoint,
    ← channelMutualInfo_def,
    channelMutualInfo_complexGaussian1D_complexAWGNKernel c hαs zero_lt_one,
    complexAWGNCapacityNats_def, div_one]

private lemma mutualInfoRV_rankOne_vector_awgn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) {αs : ℝ} (hαs : 0 ≤ αs) {e : ι → ℂ} (he : ∑ i : ι, ‖e i‖ ^ 2 = 1) :
    let P : Measure (ℂ × (ι → ℂ)) :=
      (complexGaussian1D 0 αs).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ))
    mutualInfoRV (fun q : ℂ × (ι → ℂ) ↦ (c * q.1) • e + q.2) Prod.fst P =
      ENNReal.ofReal (Real.log (1 + αs * ‖c‖ ^ 2)) := by
  intro P
  let Pmat : Matrix ι ι ℂ := Matrix.of fun i j ↦ e i * star (e j)
  let T : (ι → ℂ) → ℂ := fun z ↦ ∑ i : ι, star (e i) * z i
  let Zpar : ℂ × (ι → ℂ) → ℂ := fun q ↦ T q.2
  let Zorth : ℂ × (ι → ℂ) → (ι → ℂ) := fun q ↦ (1 - Pmat) *ᵥ q.2
  let Y : ℂ × (ι → ℂ) → (ι → ℂ) := fun q ↦ (c * q.1) • e + q.2
  let S : ℂ × (ι → ℂ) → ℂ := fun q ↦ c * q.1 + Zpar q
  have hT_meas : Measurable T :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hOrth_meas : Measurable (fun g : ι → ℂ ↦ (1 - Pmat) *ᵥ g) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hY_meas : Measurable Y := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((measurable_const.mul measurable_fst).mul measurable_const).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hZpar_meas : Measurable Zpar := hT_meas.comp measurable_snd
  have hZorth_meas : Measurable Zorth := hOrth_meas.comp measurable_snd
  have hS_meas : Measurable S := (measurable_const.mul measurable_fst).add hZpar_meas
  have hT_Y : T ∘ Y = S := by
    funext q
    simp only [Function.comp_apply, T, Y, S, Zpar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i : ι, star (e i) * (c * q.1 * e i) = (c * q.1) * ∑ i : ι, star (e i) * e i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, sum_star_mul_self_of_unit he, mul_one]
  have hrecon : (fun p : (ι → ℂ) × ℂ ↦ p.2 • e + p.1) ∘ (fun q ↦ (Zorth q, S q)) = Y := by
    funext q
    simp only [Function.comp_apply, Y, S, Zpar, Zorth, T]
    have hdecomp := orth_decomp_vec e q.2
    rw [add_smul, add_assoc]
    congr 1
  have hrecon_meas : Measurable (fun p : (ι → ℂ) × ℂ ↦ p.2 • e + p.1) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (measurable_snd.mul measurable_const).add ((measurable_pi_apply i).comp measurable_fst)
  have hind_Z : IndepFun Zorth (fun q ↦ (q.1, Zpar q)) P :=
    indepFun_snd_prod_of_indepFun hOrth_meas hT_meas
      (indepFun_inner_orth_properComplexGaussian_one he)
  have hind_S : IndepFun Zorth (fun q ↦ (q.1, S q)) P := by
    have hmap : Measurable (fun p : ℂ × ℂ ↦ (p.1, c * p.1 + p.2)) :=
      measurable_fst.prodMk ((measurable_const.mul measurable_fst).add measurable_snd)
    exact hind_Z.comp measurable_id hmap
  have hle1 : mutualInfoRV S Prod.fst P ≤ mutualInfoRV Y Prod.fst P := by
    have h := mutualInfoRV_comp_le (P := P) hY_meas.aemeasurable measurable_fst.aemeasurable
      hT_meas measurable_id
    simpa [hT_Y] using h
  have hle2 : mutualInfoRV Y Prod.fst P ≤ mutualInfoRV S Prod.fst P := by
    calc
      mutualInfoRV Y Prod.fst P
        ≤ mutualInfoRV (fun q ↦ (Zorth q, S q)) Prod.fst P := by
          have h := mutualInfoRV_comp_le (P := P) (hZorth_meas.prodMk hS_meas).aemeasurable
            measurable_fst.aemeasurable hrecon_meas measurable_id
          simpa [hrecon] using h
      _ = mutualInfoRV S Prod.fst P + condMutualInfoRV Zorth Prod.fst S P :=
          mutualInfoRV_prod_left_eq_add hZorth_meas.aemeasurable measurable_fst.aemeasurable
            hS_meas.aemeasurable
      _ = mutualInfoRV S Prod.fst P := by
          rw [condMutualInfoRV_eq_zero_of_indepFun hZorth_meas.aemeasurable
            measurable_fst.aemeasurable hS_meas.aemeasurable hind_S, add_zero]
  have hYS : mutualInfoRV Y Prod.fst P = mutualInfoRV S Prod.fst P := le_antisymm hle2 hle1
  have hS_law : P.map (fun q ↦ (S q, q.1)) =
      ((complexGaussian1D 0 αs).prod (complexGaussian1D 0 1)).map
        (fun p : ℂ × ℂ ↦ (c * p.1 + p.2, p.1)) := by
    have hcomp : (fun q : ℂ × (ι → ℂ) ↦ (S q, q.1)) =
        (fun p : ℂ × ℂ ↦ (c * p.1 + p.2, p.1)) ∘ Prod.map id T := rfl
    have hfm : Measurable (fun p : ℂ × ℂ ↦ (c * p.1 + p.2, p.1)) :=
      ((measurable_const.mul measurable_fst).add measurable_snd).prodMk measurable_fst
    rw [hcomp, ← Measure.map_map hfm (measurable_id.prodMap hT_meas),
      ← Measure.map_prod_map _ _ measurable_id hT_meas, Measure.map_id,
      map_inner_properComplexGaussian_one he]
  rw [hYS, mutualInfoRV_def, hS_law, ← mutualInfoRV_def]
  exact mutualInfoRV_scalar_awgn c hαs

private lemma norm_sq_outer_product {N L : ℕ} (a : EuclideanSpace ℂ (Fin N))
    (s : EuclideanSpace ℂ (Fin L)) :
    ∑ ij : Fin N × Fin L, ‖a.ofLp ij.1 * star (s.ofLp ij.2)‖ ^ 2 = ‖a‖ ^ 2 * ‖s‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, norm_star, ← Finset.mul_sum, ← Finset.sum_mul,
    ← EuclideanSpace.norm_sq_eq]

private lemma measurable_targetResponseMatrix {M N : ℕ} (a : EuclideanSpace ℂ (Fin N))
    (hs : EuclideanSpace ℂ (Fin M)) :
    Measurable (targetResponseMatrix a hs) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [targetResponseMatrix_apply]
  exact (measurable_id.mul measurable_const).mul measurable_const

private lemma measurable_targetResponseEntries {M N : ℕ} (a : EuclideanSpace ℂ (Fin N))
    (hs : EuclideanSpace ℂ (Fin M)) :
    Measurable (fun β : ℂ ↦ (fun i j ↦ targetResponseMatrix a hs β i j : Fin N → Fin M → ℂ)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [targetResponseMatrix_apply]
  exact (measurable_id.mul measurable_const).mul measurable_const

private lemma measurable_dfsacSignalMatrix {M : ℕ} (L : ℕ) (p : ℝ)
    (w : EuclideanSpace ℂ (Fin M)) :
    Measurable (dfsacSignalMatrix (L := L) p w) := by
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun l ↦ ?_
  simp only [dfsacSignalMatrix_apply]
  have hstar : Measurable (fun s : EuclideanSpace ℂ (Fin L) ↦ star (s.ofLp l)) :=
    continuous_star.measurable.comp
      ((continuous_apply l).comp (PiLp.continuous_ofLp 2 (fun _ : Fin L ↦ ℂ))).measurable
  exact measurable_const.mul hstar

private lemma measurable_sensingEchoVec_all {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) :
    Measurable (fun x : EuclideanSpace ℂ (Fin L) × (ℂ × (Fin N × Fin L → ℂ)) ↦
      sensingEchoVec p a hs w x.1 x.2.1 x.2.2) := by
  refine Measurable.of_eval fun ij ↦ ?_
  simp_rw [sensingEchoVec_eq_add_mul]
  have hs_eval : Measurable (fun x : EuclideanSpace ℂ (Fin L) × (ℂ × (Fin N × Fin L → ℂ)) ↦
      star (x.1.ofLp ij.2)) :=
    continuous_star.measurable.comp
      (((continuous_apply ij.2).comp (PiLp.continuous_ofLp 2 (fun _ : Fin L ↦ ℂ))).measurable.comp
        measurable_fst)
  have hsig : Measurable (fun x : EuclideanSpace ℂ (Fin L) × (ℂ × (Fin N × Fin L → ℂ)) ↦
      (Real.sqrt p : ℂ) * inner ℂ hs w * x.2.1 * (a.ofLp ij.1 * star (x.1.ofLp ij.2))) :=
    (measurable_const.mul measurable_snd.fst).mul (measurable_const.mul hs_eval)
  have hns : Measurable (fun x : EuclideanSpace ℂ (Fin L) × (ℂ × (Fin N × Fin L → ℂ)) ↦
      x.2.2 ij) :=
    (measurable_pi_apply ij).comp measurable_snd.snd
  exact hsig.add hns

private lemma measurable_sensingEchoVec_fixed {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N))
    (hs w : EuclideanSpace ℂ (Fin M)) (s : EuclideanSpace ℂ (Fin L)) :
    Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) := by
  refine Measurable.of_eval fun ij ↦ ?_
  simp_rw [sensingEchoVec_eq_add_mul]
  exact ((measurable_const.mul measurable_fst).mul measurable_const).add
    ((measurable_pi_apply ij).comp measurable_snd)

private lemma aemeasurable_sensingEchoVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N L : ℕ} (p : ℝ) (a : EuclideanSpace ℂ (Fin N)) (hs w : EuclideanSpace ℂ (Fin M))
    {s : Ω → EuclideanSpace ℂ (Fin L)} {β : Ω → ℂ} {ns : Ω → (Fin N × Fin L → ℂ)}
    (hs_meas : AEMeasurable s P) (hβns : AEMeasurable (fun ω ↦ (β ω, ns ω)) P) :
    AEMeasurable (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω)) P := by
  have hcomp : (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω)) =
      (fun x : EuclideanSpace ℂ (Fin L) × (ℂ × (Fin N × Fin L → ℂ)) ↦
        sensingEchoVec p a hs w x.1 x.2.1 x.2.2) ∘ fun ω ↦ (s ω, (β ω, ns ω)) := rfl
  rw [hcomp]
  exact (measurable_sensingEchoVec_all p a hs w).comp_aemeasurable (hs_meas.prodMk hβns)

private lemma aemeasurable_dfsacSignalMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L : ℕ} (p : ℝ) (w : EuclideanSpace ℂ (Fin M))
    {s : Ω → EuclideanSpace ℂ (Fin L)} (hs_meas : AEMeasurable s P) :
    AEMeasurable (fun ω ↦ dfsacSignalMatrix p w (s ω)) P := by
  have hcomp : (fun ω ↦ dfsacSignalMatrix p w (s ω)) = dfsacSignalMatrix (L := L) p w ∘ s := rfl
  rw [hcomp]
  exact (measurable_dfsacSignalMatrix L p w).comp_aemeasurable hs_meas

private lemma exists_leftInv_targetResponseMatrix {M N : ℕ} {a : EuclideanSpace ℂ (Fin N)}
    {hs : EuclideanSpace ℂ (Fin M)} (ha : a ≠ 0) (hhs : hs ≠ 0) :
    ∃ g : (Fin N → Fin M → ℂ) → ℂ, Measurable g ∧
      ∀ β : ℂ, g (fun i j ↦ targetResponseMatrix a hs β i j) = β := by
  let denom : ℝ := ‖a‖ ^ 2 * ‖hs‖ ^ 2
  have hdenom_pos : 0 < denom :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_pos_of_pos (norm_pos_iff.mpr hhs))
  let g : (Fin N → Fin M → ℂ) → ℂ := fun A ↦
    ((denom⁻¹ : ℝ) : ℂ) *
      ∑ i : Fin N, ∑ j : Fin M, star (a.ofLp i) * A i j * hs.ofLp j
  refine ⟨g, ?_, fun β ↦ ?_⟩
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)
    have hAij : Measurable (fun A : Fin N → Fin M → ℂ ↦ A i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (measurable_const.mul hAij).mul measurable_const
  · dsimp only [g]
    have hsum_a : ∑ i : Fin N, star (a.ofLp i) * a.ofLp i = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ star_mul_self_complex (a.ofLp i)
    have hsum_h : ∑ j : Fin M, star (hs.ofLp j) * hs.ofLp j = ((‖hs‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ star_mul_self_complex (hs.ofLp j)
    have hsum : ∑ i : Fin N, ∑ j : Fin M,
        star (a.ofLp i) * targetResponseMatrix a hs β i j * hs.ofLp j =
        β * (denom : ℂ) := by
      simp only [targetResponseMatrix_apply]
      calc
        ∑ i : Fin N, ∑ j : Fin M,
            star (a.ofLp i) * (β * a.ofLp i * star (hs.ofLp j)) * hs.ofLp j
          = ∑ i : Fin N, (β * (star (a.ofLp i) * a.ofLp i)) *
              ∑ j : Fin M, star (hs.ofLp j) * hs.ofLp j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = β * (∑ i : Fin N, star (a.ofLp i) * a.ofLp i) *
              (∑ j : Fin M, star (hs.ofLp j) * hs.ofLp j) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = β * (denom : ℂ) := by
              rw [hsum_a, hsum_h, Complex.ofReal_mul]
              ring
    rw [hsum]
    have hinv : ((denom⁻¹ : ℝ) : ℂ) * (denom : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hdenom_pos.ne'
    calc
      ((denom⁻¹ : ℝ) : ℂ) * (β * (denom : ℂ)) = β * (((denom⁻¹ : ℝ) : ℂ) * (denom : ℂ)) := by
        ring
      _ = β := by rw [hinv, mul_one]

private lemma exists_leftInv_dfsacSignalMatrix {M L : ℕ} {p : ℝ} (hp : 0 < p)
    {w : EuclideanSpace ℂ (Fin M)} (hw : w ≠ 0) :
    ∃ g : Matrix (Fin M) (Fin L) ℂ → EuclideanSpace ℂ (Fin L), Measurable g ∧
      ∀ s : EuclideanSpace ℂ (Fin L), g (dfsacSignalMatrix p w s) = s := by
  let denom : ℝ := Real.sqrt p * ‖w‖ ^ 2
  have hdenom_pos : 0 < denom :=
    mul_pos (Real.sqrt_pos.mpr hp) (sq_pos_of_pos (norm_pos_iff.mpr hw))
  let g : Matrix (Fin M) (Fin L) ℂ → EuclideanSpace ℂ (Fin L) := fun X ↦
    WithLp.toLp 2 fun l : Fin L ↦
      ((denom⁻¹ : ℝ) : ℂ) * star (∑ j : Fin M, star (w.ofLp j) * X j l)
  refine ⟨g, ?_, fun s ↦ ?_⟩
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin L ↦ ℂ)).measurable.comp
      (Measurable.of_eval fun l ↦ ?_)
    refine measurable_const.mul (continuous_star.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦ ?_))
    have hXjl : Measurable (fun X : Matrix (Fin M) (Fin L) ℂ ↦ X j l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply j)
    exact measurable_const.mul hXjl
  · ext l
    dsimp only [g]
    have hsum_w : ∑ j : Fin M, star (w.ofLp j) * w.ofLp j = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ star_mul_self_complex (w.ofLp j)
    have hsum : ∑ j : Fin M, star (w.ofLp j) * dfsacSignalMatrix p w s j l =
        (denom : ℂ) * star (s.ofLp l) := by
      simp only [dfsacSignalMatrix_apply]
      calc
        ∑ j : Fin M, star (w.ofLp j) * ((Real.sqrt p : ℂ) * w.ofLp j * star (s.ofLp l))
          = (Real.sqrt p : ℂ) * (∑ j : Fin M, star (w.ofLp j) * w.ofLp j) * star (s.ofLp l) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (denom : ℂ) * star (s.ofLp l) := by
              rw [hsum_w, Complex.ofReal_mul]
    rw [hsum, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
    have hinv : ((denom⁻¹ : ℝ) : ℂ) * (denom : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hdenom_pos.ne'
    calc
      ((denom⁻¹ : ℝ) : ℂ) * (s.ofLp l * (denom : ℂ)) =
          s.ofLp l * (((denom⁻¹ : ℝ) : ℂ) * (denom : ℂ)) := by ring
      _ = s.ofLp l := by rw [hinv, mul_one]

private lemma toReal_log_div_eq_sensingRate {M : ℕ} (N L : ℕ) {p αs : ℝ}
    (hp : 0 ≤ p) (hαs : 0 ≤ αs) (hs w : EuclideanSpace ℂ (Fin M)) :
    (ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2))).toReal /
        ((L : ℝ) * Real.log 2) =
      sensingRate N L p αs hs w := by
  have hnn : 0 ≤ Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [ENNReal.toReal_ofReal hnn, sensingRate_apply, Real.logb]
  ring

end Helpers

/-! ### Lemma 1: Fixed-Signal Sensing Mutual Information and Sensing Rate -/

/-- Fixed-signal sensing mutual information with respect to `β`: for `N ≥ 1`, `L ≥ 1`, `p ≥ 0`,
`α_s ≥ 0`, `‖a‖^2 = N`, and `‖s‖^2 = L`, the mutual information between the reflected echo
`vec(Y_s) = vec(G X + N_s)` and the target reflection coefficient `β ~ CN(0, α_s)` equals
`log(1 + p N L α_s |w^H h_s|^2)` in nats. -/
theorem sensingMI_beta_eq {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : EuclideanSpace ℂ (Fin L)} (hs_norm : ‖s‖ ^ 2 = (L : ℝ)) :
    mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        Prod.fst (sensingJointMeasure N L αs) =
      ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
  have hNL_pos : 0 < (N : ℝ) * (L : ℝ) := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hL)
  set r : ℝ := Real.sqrt ((N : ℝ) * (L : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hNL_pos
  have hr_sq : r ^ 2 = (N : ℝ) * (L : ℝ) := Real.sq_sqrt hNL_pos.le
  set e : Fin N × Fin L → ℂ := fun ij ↦ ((r⁻¹ : ℝ) : ℂ) * (a.ofLp ij.1 * star (s.ofLp ij.2))
  have he : ∑ ij : Fin N × Fin L, ‖e ij‖ ^ 2 = 1 := by
    have hnorm : ∀ ij : Fin N × Fin L,
        ‖e ij‖ ^ 2 = r⁻¹ ^ 2 * ‖a.ofLp ij.1 * star (s.ofLp ij.2)‖ ^ 2 := fun ij ↦ by
      simp [e, mul_pow]
    simp_rw [hnorm, ← Finset.mul_sum, norm_sq_outer_product, ha, hs_norm, ← hr_sq]
    field_simp [hr_pos.ne']
  set c : ℂ := (Real.sqrt p : ℂ) * inner ℂ hs w * (r : ℂ)
  have hY_eq : (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) =
      fun q : ℂ × (Fin N × Fin L → ℂ) ↦ (c * q.1) • e + q.2 := by
    funext q
    ext ij
    rw [sensingEchoVec_eq_add_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, e]
    congr 1
    have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hr_pos.ne'
    calc
      (Real.sqrt p : ℂ) * inner ℂ hs w * q.1 * (a.ofLp ij.1 * star (s.ofLp ij.2))
        = (Real.sqrt p : ℂ) * inner ℂ hs w * q.1 * ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) *
            (a.ofLp ij.1 * star (s.ofLp ij.2)) := by rw [hrr, mul_one]
      _ = (Real.sqrt p : ℂ) * inner ℂ hs w * (r : ℂ) * q.1 *
            (((r⁻¹ : ℝ) : ℂ) * (a.ofLp ij.1 * star (s.ofLp ij.2))) := by ring
  have hc_sq : αs * ‖c‖ ^ 2 = p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2 := by
    simp only [c, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p),
      Real.norm_of_nonneg hr_pos.le, Real.sq_sqrt hp, hr_sq, norm_inner_symm hs w]
    ring
  rw [hY_eq, sensingJointMeasure_def, sensingNoiseMeasure_def,
    mutualInfoRV_rankOne_vector_awgn c hαs he, hc_sq]

/-- Sensing rate from `I(Y_s; β)`: converting `sensingMI_beta_eq` from nats to bits per symbol
recovers `sensingRate N L p αs hs w`. -/
theorem sensingRate_eq_mutualInfoRV_beta {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : EuclideanSpace ℂ (Fin L)} (hs_norm : ‖s‖ ^ 2 = (L : ℝ)) :
    (mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        Prod.fst (sensingJointMeasure N L αs)).toReal / ((L : ℝ) * Real.log 2) =
      sensingRate N L p αs hs w := by
  rw [sensingMI_beta_eq hN hL hp hαs ha hs w hs_norm, toReal_log_div_eq_sensingRate N L hp hαs]

/-- Fixed-signal sensing mutual information with respect to the target response matrix `G`:
`I(Y_s; G) = log(1 + p N L α_s |w^H h_s|^2)` in nats. -/
theorem sensingMI_targetMatrix_eq {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : EuclideanSpace ℂ (Fin L)} (hs_norm : ‖s‖ ^ 2 = (L : ℝ)) :
    mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
        (sensingJointMeasure N L αs) =
      ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
  have hY_meas : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) :=
    measurable_sensingEchoVec_fixed p a hs w s
  by_cases hhs : hs = 0
  · subst hhs
    have hG_const : (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a 0 q.1) =
        fun _ ↦ (0 : Matrix (Fin N) (Fin M) ℂ) := by
      funext q
      ext i j
      simp
    rw [hG_const, (mutualInfoRV_eq_zero_iff_indepFun hY_meas.aemeasurable
      measurable_const.aemeasurable).2 (indepFun_const_right _ _)]
    simp
  · have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at ha
      exact (Nat.cast_pos.mpr hN).ne ha
    obtain ⟨invG, hinvG_meas, hinvG⟩ := exists_leftInv_targetResponseMatrix ha_ne hhs
    have hG_meas : Measurable (targetResponseMatrix a hs) := measurable_targetResponseMatrix a hs
    have hle1 : mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
        (sensingJointMeasure N L αs) ≤
        mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        Prod.fst (sensingJointMeasure N L αs) :=
      mutualInfoRV_comp_le hY_meas.aemeasurable measurable_fst.aemeasurable measurable_id hG_meas
    have hle2 : mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        Prod.fst (sensingJointMeasure N L αs) ≤
        mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
        (sensingJointMeasure N L αs) := by
      have hinvM : Measurable (fun A : Matrix (Fin N) (Fin M) ℂ ↦ invG (fun i j ↦ A i j)) :=
        hinvG_meas.comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          (measurable_pi_apply j).comp (measurable_pi_apply i))
      have h := mutualInfoRV_comp_le (P := sensingJointMeasure N L αs) hY_meas.aemeasurable
        (hG_meas.comp measurable_fst).aemeasurable measurable_id hinvM
      have hcomp :
          ((fun A : Matrix (Fin N) (Fin M) ℂ ↦ invG (fun i j ↦ A i j)) ∘
            targetResponseMatrix a hs ∘ (Prod.fst : ℂ × (Fin N × Fin L → ℂ) → ℂ)) = Prod.fst := by
        funext q
        exact hinvG q.1
      rw [hcomp] at h
      exact h
    rw [le_antisymm hle1 hle2]
    exact sensingMI_beta_eq hN hL hp hαs ha hs w hs_norm

/-- Sensing rate from `I(Y_s; G)`: converting `sensingMI_targetMatrix_eq` from nats to bits per
symbol recovers `sensingRate N L p αs hs w`. -/
theorem sensingRate_eq_mutualInfoRV_targetMatrix {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : EuclideanSpace ℂ (Fin L)} (hs_norm : ‖s‖ ^ 2 = (L : ℝ)) :
    (mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
        (sensingJointMeasure N L αs)).toReal / ((L : ℝ) * Real.log 2) =
      sensingRate N L p αs hs w := by
  rw [sensingMI_targetMatrix_eq hN hL hp hαs ha hs w hs_norm,
    toReal_log_div_eq_sensingRate N L hp hαs]

/-- Matrix-valued version of `sensingMI_beta_eq` for `Y_s ∈ Matrix (Fin N) (Fin L) ℂ`. -/
theorem sensingMI_matrix_beta_eq {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : EuclideanSpace ℂ (Fin L)} (hs_norm : ‖s‖ ^ 2 = (L : ℝ)) :
    mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2)
        Prod.fst (sensingJointMeasure N L αs) =
      ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
  let toMat : (Fin N × Fin L → ℂ) → Matrix (Fin N) (Fin L) ℂ := fun v ↦ Matrix.of (Function.curry v)
  let toVec : Matrix (Fin N) (Fin L) ℂ → (Fin N × Fin L → ℂ) := fun A ij ↦ A ij.1 ij.2
  have htoMat : Measurable toMat :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun l ↦ measurable_pi_apply (i, l)
  have htoVec : Measurable toVec :=
    Measurable.of_eval fun ij ↦ (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have hY_meas : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) :=
    measurable_sensingEchoVec_fixed p a hs w s
  have hM_eq : (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2) =
      toMat ∘ fun q ↦ sensingEchoVec p a hs w s q.1 q.2 := by
    funext q; ext i l; rfl
  have hV_eq : (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) =
      toVec ∘ fun q ↦ sensingEchoMatrix p a hs w s q.1 q.2 := by
    funext q; ext ij; rfl
  have hle1 : mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2)
      Prod.fst (sensingJointMeasure N L αs) ≤
      mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
      Prod.fst (sensingJointMeasure N L αs) := by
    rw [hM_eq]
    exact mutualInfoRV_comp_le hY_meas.aemeasurable measurable_fst.aemeasurable htoMat measurable_id
  have hle2 : mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
      Prod.fst (sensingJointMeasure N L αs) ≤
      mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2)
      Prod.fst (sensingJointMeasure N L αs) := by
    rw [hV_eq]
    exact mutualInfoRV_comp_le (htoMat.comp hY_meas).aemeasurable measurable_fst.aemeasurable
      htoVec measurable_id
  rw [le_antisymm hle1 hle2]
  exact sensingMI_beta_eq hN hL hp hαs ha hs w hs_norm

/-- Matrix-valued version of `sensingMI_targetMatrix_eq` for `Y_s ∈ Matrix (Fin N) (Fin L) ℂ`. -/
theorem sensingMI_matrix_targetMatrix_eq {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : EuclideanSpace ℂ (Fin L)} (hs_norm : ‖s‖ ^ 2 = (L : ℝ)) :
    mutualInfoRV
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2)
        (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
        (sensingJointMeasure N L αs) =
      ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
  let toMat : (Fin N × Fin L → ℂ) → Matrix (Fin N) (Fin L) ℂ := fun v ↦ Matrix.of (Function.curry v)
  let toVec : Matrix (Fin N) (Fin L) ℂ → (Fin N × Fin L → ℂ) := fun A ij ↦ A ij.1 ij.2
  have htoMat : Measurable toMat :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun l ↦ measurable_pi_apply (i, l)
  have htoVec : Measurable toVec :=
    Measurable.of_eval fun ij ↦ (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have hY_meas : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) :=
    measurable_sensingEchoVec_fixed p a hs w s
  have hG_meas : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1) :=
    (measurable_targetResponseMatrix a hs).comp measurable_fst
  have hM_eq : (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2) =
      toMat ∘ fun q ↦ sensingEchoVec p a hs w s q.1 q.2 := by
    funext q; ext i l; rfl
  have hV_eq : (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2) =
      toVec ∘ fun q ↦ sensingEchoMatrix p a hs w s q.1 q.2 := by
    funext q; ext ij; rfl
  have hle1 : mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2)
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
      (sensingJointMeasure N L αs) ≤
      mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
      (sensingJointMeasure N L αs) := by
    rw [hM_eq]
    exact mutualInfoRV_comp_le hY_meas.aemeasurable hG_meas.aemeasurable htoMat measurable_id
  have hle2 : mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoVec p a hs w s q.1 q.2)
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
      (sensingJointMeasure N L αs) ≤
      mutualInfoRV
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ sensingEchoMatrix p a hs w s q.1 q.2)
      (fun q : ℂ × (Fin N × Fin L → ℂ) ↦ targetResponseMatrix a hs q.1)
      (sensingJointMeasure N L αs) := by
    rw [hV_eq]
    exact mutualInfoRV_comp_le (htoMat.comp hY_meas).aemeasurable hG_meas.aemeasurable
      htoVec measurable_id
  rw [le_antisymm hle1 hle2]
  exact sensingMI_targetMatrix_eq hN hL hp hαs ha hs w hs_norm

/-! ### Lemma 1: Conditional Sensing Mutual Information Given Random DFSAC Signal `X` -/

/-- Conditional sensing mutual information `I(Y_s; β | X)`: for any probability space `(Ω, P)`
carrying a random DFSAC data stream `s` with `‖s‖^2 = L` almost surely, independent of
`(β, vec(N_s))` having joint law `CN(0, α_s) ⊗ CN(0, I_{NL})`, the conditional mutual information
between `vec(Y_s)` and `β` given `X = √p w s^H` equals `log(1 + p N L α_s |w^H h_s|^2)` in nats. -/
theorem condSensingMI_beta_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : Ω → EuclideanSpace ℂ (Fin L)} {β : Ω → ℂ} {ns : Ω → (Fin N × Fin L → ℂ)}
    (hs_meas : AEMeasurable s P)
    (hs_norm : ∀ᵐ ω ∂P, ‖s ω‖ ^ 2 = (L : ℝ))
    (hlaw : HasLaw (fun ω ↦ (β ω, ns ω)) (sensingJointMeasure N L αs) P)
    (hind : IndepFun s (fun ω ↦ (β ω, ns ω)) P) :
    condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        β
        (fun ω ↦ dfsacSignalMatrix p w (s ω))
        P =
      ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
  have hβ_meas : AEMeasurable β P := measurable_fst.comp_aemeasurable hlaw.aemeasurable
  have hns_meas : AEMeasurable ns P := measurable_snd.comp_aemeasurable hlaw.aemeasurable
  have hY_meas : AEMeasurable (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω)) P :=
    aemeasurable_sensingEchoVec p a hs w hs_meas hlaw.aemeasurable
  have hX_meas : AEMeasurable (fun ω ↦ dfsacSignalMatrix p w (s ω)) P :=
    aemeasurable_dfsacSignalMatrix p w hs_meas
  by_cases hzero : p = 0 ∨ w = 0
  · have hX_zero : (fun ω ↦ dfsacSignalMatrix p w (s ω)) = fun _ ↦ 0 := by
      funext ω; ext j l
      rcases hzero with rfl | rfl <;> simp
    have hY_ns : (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω)) = ns := by
      funext ω; ext ij
      rw [sensingEchoVec_eq_add_mul]
      rcases hzero with rfl | rfl <;> simp
    have hind_ns_β : IndepFun ns β P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hns_meas hβ_meas]
      have hswap : P.map (fun ω ↦ (ns ω, β ω)) =
          (sensingJointMeasure N L αs).map Prod.swap := by
        rw [← hlaw.map_eq,
          AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hlaw.aemeasurable]
        rfl
      have hmap_ns : P.map ns = sensingNoiseMeasure N L := by
        have h : P.map ns = (P.map fun ω ↦ (β ω, ns ω)).map Prod.snd := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.aemeasurable]
          rfl
        rw [h, hlaw.map_eq, sensingJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
      have hmap_β : P.map β = complexGaussian1D 0 αs := by
        have h : P.map β = (P.map fun ω ↦ (β ω, ns ω)).map Prod.fst := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.aemeasurable]
          rfl
        rw [h, hlaw.map_eq, sensingJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
      rw [hswap, sensingJointMeasure_def, Measure.prod_swap, hmap_ns, hmap_β]
    have hind_all : IndepFun ns (fun ω ↦ (β ω, (0 : Matrix (Fin M) (Fin L) ℂ))) P :=
      hind_ns_β.comp measurable_id (measurable_id.prodMk measurable_const)
    rw [hY_ns, hX_zero,
      condMutualInfoRV_eq_zero_of_indepFun hns_meas hβ_meas measurable_const.aemeasurable hind_all]
    rcases hzero with rfl | rfl <;> simp
  · push Not at hzero
    obtain ⟨hp_ne, hw_ne⟩ := hzero
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp_ne)
    obtain ⟨invX, hinvX_meas, hinvX⟩ := exists_leftInv_dfsacSignalMatrix (L := L) hp_pos hw_ne
    set P₀ : Measure (ℂ × (Fin N × Fin L → ℂ)) := sensingJointMeasure N L αs
    set μs : Measure (EuclideanSpace ℂ (Fin L)) := P.map s
    have : IsProbabilityMeasure μs :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hs_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    set μX : Measure (Matrix (Fin M) (Fin L) ℂ) := P.map (fun ω ↦ dfsacSignalMatrix p w (s ω))
    have : IsProbabilityMeasure μX :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hX_meas MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hμX_eq : μX = μs.map (dfsacSignalMatrix p w) := by
      dsimp only [μX, μs]
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_dfsacSignalMatrix L p w).aemeasurable
        hs_meas]
      rfl
    have hpair_meas : Measurable (fun x : EuclideanSpace ℂ (Fin L) ×
        (ℂ × (Fin N × Fin L → ℂ)) ↦
        (sensingEchoVec p a hs w x.1 x.2.1 x.2.2, x.2.1)) :=
      (measurable_sensingEchoVec_all p a hs w).prodMk measurable_snd.fst
    let κs : Kernel (EuclideanSpace ℂ (Fin L)) ((Fin N × Fin L → ℂ) × ℂ) :=
      { toFun := fun s₀ ↦ P₀.map (fun q ↦ (sensingEchoVec p a hs w s₀ q.1 q.2, q.1))
        measurable' := by
          refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
          have hset : MeasurableSet ((fun x : EuclideanSpace ℂ (Fin L) ×
              (ℂ × (Fin N × Fin L → ℂ)) ↦
              (sensingEchoVec p a hs w x.1 x.2.1 x.2.2, x.2.1)) ⁻¹' E) := hpair_meas hE
          have hfn : (fun s₀ : EuclideanSpace ℂ (Fin L) ↦
              (P₀.map fun q ↦ (sensingEchoVec p a hs w s₀ q.1 q.2, q.1)) E) =
              fun s₀ ↦ P₀ (Prod.mk s₀ ⁻¹' ((fun x : EuclideanSpace ℂ (Fin L) ×
                (ℂ × (Fin N × Fin L → ℂ)) ↦
                (sensingEchoVec p a hs w x.1 x.2.1 x.2.2, x.2.1)) ⁻¹' E)) := by
            funext s₀
            have hm0 : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦
                (sensingEchoVec p a hs w s₀ q.1 q.2, q.1)) :=
              (measurable_sensingEchoVec_fixed p a hs w s₀).prodMk measurable_fst
            rw [Measure.map_apply hm0 hE]
            rfl
          rw [hfn]
          exact measurable_measure_prodMk_left hset }
    have : IsMarkovKernel κs := ⟨fun s₀ ↦ by
      have hm0 : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦
          (sensingEchoVec p a hs w s₀ q.1 q.2, q.1)) :=
        (measurable_sensingEchoVec_fixed p a hs w s₀).prodMk measurable_fst
      exact ⟨by
        change (P₀.map fun q ↦ (sensingEchoVec p a hs w s₀ q.1 q.2, q.1)) Set.univ = 1
        rw [Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
    let κX : Kernel (Matrix (Fin M) (Fin L) ℂ) ((Fin N × Fin L → ℂ) × ℂ) :=
      κs.comap invX hinvX_meas
    let ρ : Measure (Matrix (Fin M) (Fin L) ℂ × ((Fin N × Fin L → ℂ) × ℂ)) :=
      P.map fun ω ↦
        (dfsacSignalMatrix p w (s ω),
          (sensingEchoVec p a hs w (s ω) (β ω) (ns ω), β ω))
    have hρ_fst : ρ.fst = μX :=
      Measure.fst_map_prodMk₀ hX_meas (hY_meas.prodMk hβ_meas)
    have hind_map : P.map (fun ω ↦ (s ω, (β ω, ns ω))) = μs.prod P₀ := by
      have h := (indepFun_iff_map_prod_eq_prod_map_map hs_meas hlaw.aemeasurable).1 hind
      rwa [hlaw.map_eq] at h
    have hcomp : ρ = ρ.fst ⊗ₘ κX := by
      rw [hρ_fst, hμX_eq]
      let φ : EuclideanSpace ℂ (Fin L) × (ℂ × (Fin N × Fin L → ℂ)) →
          Matrix (Fin M) (Fin L) ℂ × ((Fin N × Fin L → ℂ) × ℂ) :=
        fun x ↦ (dfsacSignalMatrix p w x.1, (sensingEchoVec p a hs w x.1 x.2.1 x.2.2, x.2.1))
      have hφ : Measurable φ :=
        ((measurable_dfsacSignalMatrix L p w).comp measurable_fst).prodMk hpair_meas
      have hρ_eq : ρ = (μs.prod P₀).map φ := by
        rw [← hind_map,
          AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hs_meas.prodMk hlaw.aemeasurable)]
        rfl
      rw [hρ_eq]
      ext E hE
      rw [Measure.map_apply hφ hE, Measure.prod_apply (hφ hE), Measure.compProd_apply hE,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hE)
          (measurable_dfsacSignalMatrix L p w)]
      refine lintegral_congr fun s₀ ↦ ?_
      rw [Kernel.comap_apply, hinvX s₀]
      have hm0 : Measurable (fun q : ℂ × (Fin N × Fin L → ℂ) ↦
          (sensingEchoVec p a hs w s₀ q.1 q.2, q.1)) :=
        (measurable_sensingEchoVec_fixed p a hs w s₀).prodMk measurable_fst
      change P₀ (Prod.mk s₀ ⁻¹' (φ ⁻¹' E)) =
        (P₀.map fun q ↦ (sensingEchoVec p a hs w s₀ q.1 q.2, q.1))
          (Prod.mk (dfsacSignalMatrix p w s₀) ⁻¹' E)
      rw [Measure.map_apply hm0 (measurable_prodMk_left hE)]
      rfl
    have hae_ck := eq_condKernel_of_measure_eq_compProd κX hcomp
    have hnorm_μX : ∀ᵐ x ∂μX, ‖invX x‖ ^ 2 = (L : ℝ) := by
      have hm_set : MeasurableSet {x : Matrix (Fin M) (Fin L) ℂ | ‖invX x‖ ^ 2 ≠ (L : ℝ)} :=
        (measurableSet_eq_fun ((continuous_norm.pow 2).measurable.comp hinvX_meas)
          measurable_const).compl
      rw [ae_iff]
      change μX {x : Matrix (Fin M) (Fin L) ℂ | ‖invX x‖ ^ 2 ≠ (L : ℝ)} = 0
      dsimp only [μX]
      rw [Measure.map_apply_of_aemeasurable hX_meas hm_set]
      have hpre : (fun ω ↦ dfsacSignalMatrix p w (s ω)) ⁻¹'
          {x : Matrix (Fin M) (Fin L) ℂ | ‖invX x‖ ^ 2 ≠ (L : ℝ)} =
          {ω : Ω | ¬ ‖s ω‖ ^ 2 = (L : ℝ)} := by
        ext ω
        simp [hinvX]
      rw [hpre]
      exact ae_iff.1 hs_norm
    rw [condMutualInfoRV_def]
    change ∫⁻ x, mutualInfo (ρ.condKernel x) ∂ρ.fst = _
    have hae_val : ∀ᵐ x ∂ρ.fst,
        mutualInfo (ρ.condKernel x) =
          ENNReal.ofReal
            (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
      filter_upwards [hae_ck, hρ_fst ▸ hnorm_μX] with x hx hnx
      rw [← hx, Kernel.comap_apply]
      change mutualInfo (P₀.map fun q ↦ (sensingEchoVec p a hs w (invX x) q.1 q.2, q.1)) = _
      rw [← mutualInfoRV_def]
      exact sensingMI_beta_eq hN hL hp hαs ha hs w hnx
    rw [lintegral_congr_ae hae_val, lintegral_const, hρ_fst, measure_univ, mul_one]

/-- Sensing rate from `I(Y_s; β | X)`: dividing `condSensingMI_beta_eq` by `L * Real.log 2`
recovers `sensingRate N L p αs hs w`. -/
theorem sensingRate_eq_condMutualInfoRV_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : Ω → EuclideanSpace ℂ (Fin L)} {β : Ω → ℂ} {ns : Ω → (Fin N × Fin L → ℂ)}
    (hs_meas : AEMeasurable s P)
    (hs_norm : ∀ᵐ ω ∂P, ‖s ω‖ ^ 2 = (L : ℝ))
    (hlaw : HasLaw (fun ω ↦ (β ω, ns ω)) (sensingJointMeasure N L αs) P)
    (hind : IndepFun s (fun ω ↦ (β ω, ns ω)) P) :
    (condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        β
        (fun ω ↦ dfsacSignalMatrix p w (s ω))
        P).toReal / ((L : ℝ) * Real.log 2) =
      sensingRate N L p αs hs w := by
  rw [condSensingMI_beta_eq hN hL hp hαs ha hs w hs_meas hs_norm hlaw hind,
    toReal_log_div_eq_sensingRate N L hp hαs]

/-- Conditional sensing mutual information `I(Y_s; G | X)`: the conditional mutual information
between `vec(Y_s)` and the entry map `(i, j) ↦ G_{i,j}` of the rank-one target response matrix
`G = β a(θ) b(θ)^H` given the random DFSAC signal `X = √p w s^H` equals
`log(1 + p N L α_s |w^H h_s|^2)` in nats. -/
theorem condSensingMI_targetMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : Ω → EuclideanSpace ℂ (Fin L)} {β : Ω → ℂ} {ns : Ω → (Fin N × Fin L → ℂ)}
    (hs_meas : AEMeasurable s P)
    (hs_norm : ∀ᵐ ω ∂P, ‖s ω‖ ^ 2 = (L : ℝ))
    (hlaw : HasLaw (fun ω ↦ (β ω, ns ω)) (sensingJointMeasure N L αs) P)
    (hind : IndepFun s (fun ω ↦ (β ω, ns ω)) P) :
    condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        (fun ω ↦ (fun i j ↦ targetResponseMatrix a hs (β ω) i j : Fin N → Fin M → ℂ))
        (fun ω ↦ dfsacSignalMatrix p w (s ω))
        P =
      ENNReal.ofReal
        (Real.log (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)) := by
  have hβ_meas : AEMeasurable β P := measurable_fst.comp_aemeasurable hlaw.aemeasurable
  have hY_meas : AEMeasurable (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω)) P :=
    aemeasurable_sensingEchoVec p a hs w hs_meas hlaw.aemeasurable
  have hX_meas : AEMeasurable (fun ω ↦ dfsacSignalMatrix p w (s ω)) P :=
    aemeasurable_dfsacSignalMatrix p w hs_meas
  by_cases hhs : hs = 0
  · subst hhs
    have hG_const :
        (fun ω ↦ (fun i j ↦ targetResponseMatrix a 0 (β ω) i j : Fin N → Fin M → ℂ)) =
          fun _ ↦ (0 : Fin N → Fin M → ℂ) := by
      funext ω i j; simp
    rw [hG_const, condMutualInfoRV_comm hY_meas measurable_const.aemeasurable hX_meas,
      condMutualInfoRV_eq_zero_of_indepFun measurable_const.aemeasurable hY_meas hX_meas
        (indepFun_const_left _ _)]
    simp
  · have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at ha
      exact (Nat.cast_pos.mpr hN).ne ha
    obtain ⟨invG, hinvG_meas, hinvG⟩ := exists_leftInv_targetResponseMatrix ha_ne hhs
    have hG_meas : Measurable
        (fun b : ℂ ↦ (fun i j ↦ targetResponseMatrix a hs b i j : Fin N → Fin M → ℂ)) :=
      measurable_targetResponseEntries a hs
    have hle1 : condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        (fun ω ↦ (fun i j ↦ targetResponseMatrix a hs (β ω) i j : Fin N → Fin M → ℂ))
        (fun ω ↦ dfsacSignalMatrix p w (s ω)) P ≤
        condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        β
        (fun ω ↦ dfsacSignalMatrix p w (s ω)) P :=
      condMutualInfoRV_comp_right_le hY_meas hβ_meas hX_meas
        (hG_meas.comp measurable_fst)
    have hle2 : condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        β
        (fun ω ↦ dfsacSignalMatrix p w (s ω)) P ≤
        condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        (fun ω ↦ (fun i j ↦ targetResponseMatrix a hs (β ω) i j : Fin N → Fin M → ℂ))
        (fun ω ↦ dfsacSignalMatrix p w (s ω)) P := by
      have hGβ : AEMeasurable
          (fun ω ↦ (fun i j ↦ targetResponseMatrix a hs (β ω) i j : Fin N → Fin M → ℂ)) P :=
        hG_meas.comp_aemeasurable hβ_meas
      have h := condMutualInfoRV_comp_right_le hY_meas hGβ hX_meas (hinvG_meas.comp measurable_fst)
      have hcomp : (fun ω ↦ invG (fun i j ↦ targetResponseMatrix a hs (β ω) i j)) = β := by
        funext ω
        exact hinvG (β ω)
      simpa only [Function.comp_apply, hcomp] using h
    rw [le_antisymm hle1 hle2]
    exact condSensingMI_beta_eq hN hL hp hαs ha hs w hs_meas hs_norm hlaw hind

/-- Sensing rate from `I(Y_s; G | X)`: dividing `condSensingMI_targetMatrix_eq` by
`L * Real.log 2` recovers `sensingRate N L p αs hs w`. -/
theorem sensingRate_eq_condMutualInfoRV_targetMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {p αs : ℝ} (hp : 0 ≤ p) (hαs : 0 ≤ αs)
    {a : EuclideanSpace ℂ (Fin N)} (ha : ‖a‖ ^ 2 = (N : ℝ))
    (hs w : EuclideanSpace ℂ (Fin M))
    {s : Ω → EuclideanSpace ℂ (Fin L)} {β : Ω → ℂ} {ns : Ω → (Fin N × Fin L → ℂ)}
    (hs_meas : AEMeasurable s P)
    (hs_norm : ∀ᵐ ω ∂P, ‖s ω‖ ^ 2 = (L : ℝ))
    (hlaw : HasLaw (fun ω ↦ (β ω, ns ω)) (sensingJointMeasure N L αs) P)
    (hind : IndepFun s (fun ω ↦ (β ω, ns ω)) P) :
    (condMutualInfoRV
        (fun ω ↦ sensingEchoVec p a hs w (s ω) (β ω) (ns ω))
        (fun ω ↦ (fun i j ↦ targetResponseMatrix a hs (β ω) i j : Fin N → Fin M → ℂ))
        (fun ω ↦ dfsacSignalMatrix p w (s ω))
        P).toReal / ((L : ℝ) * Real.log 2) =
      sensingRate N L p αs hs w := by
  rw [condSensingMI_targetMatrix_eq hN hL hp hαs ha hs w hs_meas hs_norm hlaw hind,
    toReal_log_div_eq_sensingRate N L hp hαs]

/-! ### Non-Vacuity Witness -/

/-- Concrete non-degenerate witness (`M = 4`, `N = 5`, `L = 20`, `p = 1`, `α_s = 1`, ULA steering
vectors `a = 1`, `h_s = 1`, unit beamformer `w = scBeamformer h_s`, and random antipodal BPSK
signal `s ∈ {±1}`), jointly realizing all sensing MI hypotheses with strictly positive sensing rate
`(20 : ℝ)⁻¹ * Real.logb 2 401 > 0`. -/
theorem sensingMI_nonvacuous_witness :
    let a : EuclideanSpace ℂ (Fin 5) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let hs : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let s₀ : EuclideanSpace ℂ (Fin 20) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let w : EuclideanSpace ℂ (Fin 4) := scBeamformer hs
    let P : Measure (Bool × (ℂ × (Fin 5 × Fin 20 → ℂ))) :=
      uniformBoolMeasure.prod (sensingJointMeasure 5 20 1)
    let s : Bool × (ℂ × (Fin 5 × Fin 20 → ℂ)) → EuclideanSpace ℂ (Fin 20) :=
      fun ω ↦ if ω.1 then s₀ else -s₀
    ‖a‖ ^ 2 = (5 : ℝ) ∧
    ‖s₀‖ ^ 2 = (20 : ℝ) ∧
    ‖w‖ = 1 ∧
    (mutualInfoRV
      (fun q : ℂ × (Fin 5 × Fin 20 → ℂ) ↦ sensingEchoVec 1 a hs w s₀ q.1 q.2)
      Prod.fst (sensingJointMeasure 5 20 1)).toReal / ((20 : ℝ) * Real.log 2) =
      sensingRate 5 20 1 1 hs w ∧
    (condMutualInfoRV
      (fun ω : Bool × (ℂ × (Fin 5 × Fin 20 → ℂ)) ↦
        sensingEchoVec 1 a hs w (s ω) ω.2.1 ω.2.2)
      (fun ω ↦ (fun i j ↦ targetResponseMatrix a hs ω.2.1 i j : Fin 5 → Fin 4 → ℂ))
      (fun ω ↦ dfsacSignalMatrix 1 w (s ω))
      P).toReal / ((20 : ℝ) * Real.log 2) =
      sensingRate 5 20 1 1 hs w ∧
    0 < sensingRate 5 20 1 1 hs w := by
  intro a hs s₀ w P s
  have ha : ‖a‖ ^ 2 = (5 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [a]
  have hs₀ : ‖s₀‖ ^ 2 = (20 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [s₀]
  have hhs_sq : ‖hs‖ ^ 2 = (4 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hs]
  have hhs_norm : ‖hs‖ = 2 := by
    nlinarith [norm_nonneg hs, hhs_sq]
  have hw_eq : w = (‖hs‖⁻¹ : ℝ) • hs := scBeamformer_apply hs
  have hw_norm : ‖w‖ = 1 := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg hs)), hhs_norm]
    norm_num
  have hs_meas : Measurable s :=
    (measurable_of_countable (fun b : Bool ↦ if b then s₀ else -s₀)).comp measurable_fst
  have hs_ae : ∀ᵐ ω ∂P, ‖s ω‖ ^ 2 = (20 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [s]
      split_ifs <;> simp [norm_neg, hs₀]
  have hlaw : HasLaw (fun ω : Bool × (ℂ × (Fin 5 × Fin 20 → ℂ)) ↦ (ω.2.1, ω.2.2))
      (sensingJointMeasure 5 20 1) P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    exact Measure.map_snd_prod.trans (by rw [measure_univ, one_smul])
  have hind_fst_snd : IndepFun (Prod.fst : Bool × (ℂ × (Fin 5 × Fin 20 → ℂ)) → Bool)
      (fun ω ↦ (ω.2.1, ω.2.2)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hfst : P.map Prod.fst = uniformBoolMeasure := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hsnd : P.map Prod.snd = sensingJointMeasure 5 20 1 := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hid : (fun ω : Bool × (ℂ × (Fin 5 × Fin 20 → ℂ)) ↦ (ω.1, (ω.2.1, ω.2.2))) = id := rfl
    rw [hid, Measure.map_id, hfst, hsnd]
  have hind : IndepFun s (fun ω ↦ (ω.2.1, ω.2.2)) P :=
    hind_fst_snd.comp (measurable_of_countable (fun b : Bool ↦ if b then s₀ else -s₀)) measurable_id
  have hrate_pos : 0 < sensingRate 5 20 1 1 hs w := by
    rw [sensingRate_apply]
    have hinner : ‖inner ℂ w hs‖ ^ 2 = 4 := by
      rw [hw_eq, ← Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, hhs_norm]
      norm_num
    rw [hinner]
    exact mul_pos (by norm_num) (Real.logb_pos one_lt_two (by norm_num))
  refine ⟨ha, hs₀, hw_norm,
    sensingRate_eq_mutualInfoRV_beta (by norm_num) (by norm_num) zero_le_one zero_le_one
      ha hs w hs₀,
    sensingRate_eq_condMutualInfoRV_targetMatrix (by norm_num) (by norm_num) zero_le_one
      zero_le_one ha hs w hs_meas.aemeasurable hs_ae hlaw hind,
    hrate_pos⟩

end

end Papers.arxiv_2307_15023

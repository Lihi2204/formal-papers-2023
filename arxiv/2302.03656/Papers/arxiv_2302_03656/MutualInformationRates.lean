module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Revealing the Impact of SIC in NOMA-ISAC", arXiv:2302.03656 (v1),
   https://arxiv.org/abs/2302.03656. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_03656/README.md.
-/
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2302_03656.ChannelModel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
/-!
# Worst-Case Gaussian Covariance Identities and Sensing Mutual Information Rate

Formalizes the C-SIC and S-SIC effective interference-plus-noise second-order covariance
identities (Appendix A and Appendix C / Lemma 2) and the complex MIMO Gaussian sensing mutual
information rate (Section III-A.1 / Lemma 1) for Chongjun Ouyang, Yuanwei Liu, and Hongwen
Yang, "Revealing the Impact of SIC in NOMA-ISAC", `arXiv:2302.03656` (v1).

Main declarations: `csicEffNoise`, `integral_csicEffNoise_eq_zero`,
`integral_csicEffNoise_mul_conj_eq`, `sumArrowMeasurableEquiv`, `complexMimoJointCov`,
`complexMimoJointLaw`, `mutualInfo_complexMimoJointLaw`,
`mutualInfo_pi_complexMimoJointLaw_bits_per_slot`, `ssicEffNoise`, `integral_ssicEffNoise_eq_zero`,
`integral_ssicEffNoise_mul_conj_eq`, and `mutualInfo_ssicMacJointLaw_bits`.
-/
public section
noncomputable section
open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix RealInnerProductSpace
namespace Papers.arxiv_2302_03656
/-! ### Helper Integration and Proper Complex Gaussian Lemmas -/

private lemma integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma memLp_two_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sum_mul_star_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f g : ι → Ω → ℂ}
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ f i ω * star (g j ω)) P) :
    ∫ ω, (∑ i ∈ s, f i ω) * star (∑ j ∈ s, g j ω) ∂P =
      ∑ i ∈ s, ∑ j ∈ s, ∫ ω, f i ω * star (g j ω) ∂P := by
  have hexp : (fun ω ↦ (∑ i ∈ s, f i ω) * star (∑ j ∈ s, g j ω)) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, f i ω * star (g j ω) := by
    ext ω; rw [star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hexp, integral_sum_eq s fun i hi ↦ integrable_sum s fun j hj ↦ hint i hi j hj]
  exact Finset.sum_congr rfl fun i hi ↦ integral_sum_eq s fun j hj ↦ hint i hi j hj
private lemma integral_add_mul_star_add_of_indep_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S S' N N' : Ω → ℂ} (hS : MemLp S 2 P) (hS' : MemLp S' 2 P)
    (hN : MemLp N 2 P) (hN' : MemLp N' 2 P)
    (hind : IndepFun (fun ω ↦ (S ω, S' ω)) (fun ω ↦ (N ω, N' ω)) P)
    (hN0 : ∫ ω, N ω ∂P = 0) (hN'0 : ∫ ω, N' ω ∂P = 0) :
    ∫ ω, (S ω + N ω) * star (S' ω + N' ω) ∂P =
      (∫ ω, S ω * star (S' ω) ∂P) + (∫ ω, N ω * star (N' ω) ∂P) := by
  have h1 : IndepFun S (fun ω ↦ star (N' ω)) P :=
    hind.comp measurable_fst (continuous_star.measurable.comp measurable_snd)
  have h2 : IndepFun N (fun ω ↦ star (S' ω)) P :=
    hind.symm.comp measurable_fst (continuous_star.measurable.comp measurable_snd)
  have i1 : Integrable (fun ω ↦ S ω * star (S' ω)) P := hS.integrable_mul hS'.star
  have i2 : Integrable (fun ω ↦ S ω * star (N' ω)) P := hS.integrable_mul hN'.star
  have i3 : Integrable (fun ω ↦ N ω * star (S' ω)) P := hN.integrable_mul hS'.star
  have i4 : Integrable (fun ω ↦ N ω * star (N' ω)) P := hN.integrable_mul hN'.star
  have hexp : (fun ω ↦ (S ω + N ω) * star (S' ω + N' ω)) =
      fun ω ↦ (S ω * star (S' ω) + S ω * star (N' ω)) +
        (N ω * star (S' ω) + N ω * star (N' ω)) := by ext ω; simp only [star_add]; ring
  rw [hexp, integral_add (f := fun ω ↦ S ω * star (S' ω) + S ω * star (N' ω))
    (g := fun ω ↦ N ω * star (S' ω) + N ω * star (N' ω)) (i1.add i2) (i3.add i4),
    integral_add i1 i2, integral_add i3 i4,
    h1.integral_fun_mul_eq_mul_integral hS.aestronglyMeasurable hN'.star.aestronglyMeasurable,
    h2.integral_fun_mul_eq_mul_integral hN.aestronglyMeasurable hS'.star.aestronglyMeasurable]
  simp only [RCLike.star_def]
  rw [integral_conj, hN'0, hN0, map_zero, mul_zero, zero_mul, add_zero, zero_add]
private lemma memLp_eval_properComplexGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin n → ℂ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i : Fin n) : MemLp (fun ω ↦ Z ω i) 2 P :=
  hZ.memLp_fun_comp (memLp_apply_properComplexGaussianMeasure 0 C i 2 (by simp))
private lemma integral_eval_properComplexGaussian_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin n → ℂ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i : Fin n) : ∫ ω, Z ω i ∂P = 0 := by
  change ∫ ω, ((fun z : Fin n → ℂ ↦ z i) ∘ Z) ω ∂P = 0
  have hproj : (fun z : Fin n → ℂ ↦ z i) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i) := rfl
  rw [hZ.integral_comp (measurable_pi_apply i).aestronglyMeasurable, hproj,
    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_properComplexGaussianMeasure, map_zero]
private lemma integral_mul_conj_eval_properComplexGaussian {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin n → ℂ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i j : Fin n) :
    ∫ ω, Z ω i * star (Z ω j) ∂P = C i j := by
  have hmul : (fun ω ↦ Z ω i * star (Z ω j)) =
      (fun w : Fin n → ℂ ↦ (w i - (0 : Fin n → ℂ) i) * star (w j - (0 : Fin n → ℂ) j)) ∘ Z := by
    ext ω; simp
  rw [hmul, hZ.integral_comp (by fun_prop),
    integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j]
private lemma integral_iIndep_properComplexGaussian_mul_conj {I N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin I → Fin N → ℂ} {C : Fin I → Matrix (Fin N) (Fin N) ℂ} (hC : ∀ i, (C i).PosSemidef)
    (hX_law : ∀ i, HasLaw (fun ω ↦ X ω i) (properComplexGaussianMeasure 0 (C i)) P)
    (hX_indep : iIndepFun (fun i ω ↦ X ω i) P) (i j : Fin I) (a b : Fin N) :
    ∫ ω, X ω i a * star (X ω j b) ∂P = if i = j then C i a b else 0 := by
  by_cases hij : i = j
  · subst hij; rw [integral_mul_conj_eval_properComplexGaussian (hC i) (hX_law i) a b]; simp
  · have hind : IndepFun (fun ω ↦ X ω i a) (fun ω ↦ star (X ω j b)) P :=
      (hX_indep.indepFun hij).comp (measurable_pi_apply a)
        (continuous_star.measurable.comp (measurable_pi_apply b))
    rw [hind.integral_fun_mul_eq_mul_integral
      (memLp_eval_properComplexGaussian (hX_law i) a).aestronglyMeasurable
      (memLp_eval_properComplexGaussian (hX_law j) b).star.aestronglyMeasurable,
      integral_eval_properComplexGaussian_zero (hX_law i) a, zero_mul]; simp [hij]
private lemma integral_sum_star_properComplexGaussian_mul_const {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hg : HasLaw g (properComplexGaussianMeasure 0 R) P)
    (s : Fin N → ℂ) : ∫ ω, ∑ j : Fin N, star (g ω j) * s j ∂P = 0 := by
  rw [integral_sum_eq Finset.univ (f := fun j ω ↦ star (g ω j) * s j) fun j _ ↦
    ((memLp_eval_properComplexGaussian hg j).star.integrable one_le_two).mul_const _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; simp only [RCLike.star_def]
  rw [integral_mul_const, integral_conj, integral_eval_properComplexGaussian_zero hg j,
    map_zero, zero_mul]
private lemma posDef_ofReal_smul_one {L : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosDef := by
  have hsmul : ((c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      c • (1 : Matrix (Fin L) (Fin L) ℂ) := by ext i j; simp [Complex.real_smul]
  rw [hsmul]; exact Matrix.PosDef.one.smul hc

/-! ### 1. C-SIC Interference Covariance and Sensing Mutual Information Rate (Lemma 1) -/

section CSICSensing

/-- Effective C-SIC interference-plus-noise vector $\mathbf{z}_m = \sum_{k=1}^K h_{k,m}^*
\mathbf{x}_k + \mathbf{n}_m \in \mathbb{C}^L$ at receive antenna `m`. -/
def csicEffNoise {M K L : ℕ} {Ω : Type*} (h : Ω → Fin K → Fin M → ℂ)
    (x : Ω → Fin K → Fin L → ℂ) (n : Ω → Fin M → Fin L → ℂ) (m : Fin M) (ω : Ω) (l : Fin L) : ℂ :=
  (∑ k : Fin K, star (h ω k m) * x ω k l) + n ω m l
/-- Definitional unfolding of `csicEffNoise`. -/
theorem csicEffNoise_def {M K L : ℕ} {Ω : Type*} (h : Ω → Fin K → Fin M → ℂ)
    (x : Ω → Fin K → Fin L → ℂ) (n : Ω → Fin M → Fin L → ℂ) (m : Fin M) (ω : Ω) (l : Fin L) :
    csicEffNoise h x n m ω l = (∑ k : Fin K, star (h ω k m) * x ω k l) + n ω m l := (rfl)
/-- Under zero-mean proper complex Gaussian channels $\mathbf{h}_k \sim
\mathcal{CN}(\mathbf{0}, \alpha_k \mathbf{I}_M)$, square-integrable user signals $\mathbf{x}_k$,
and standard complex Gaussian noise $\mathbf{n}_m \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_L)$,
the effective C-SIC interference-plus-noise vector $\mathbf{z}_m$ has zero mean. -/
theorem integral_csicEffNoise_eq_zero {M K L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fin K → Fin M → ℂ} {x : Ω → Fin K → Fin L → ℂ} {n : Ω → Fin M → Fin L → ℂ}
    {α : Fin K → ℝ}
    (hh_law : ∀ k, HasLaw (fun ω ↦ h ω k) (properComplexGaussianMeasure 0 ((α k : ℂ) • 1)) P)
    (hx_mem : ∀ k l, MemLp (fun ω ↦ x ω k l) 2 P)
    (hn_law : ∀ m, HasLaw (fun ω ↦ n ω m) (properComplexGaussianMeasure 0 1) P)
    (hhx_indep : IndepFun h x P) (m : Fin M) (l : Fin L) :
    ∫ ω, csicEffNoise h x n m ω l ∂P = 0 := by
  have hind (k : Fin K) : IndepFun (fun ω ↦ star (h ω k m)) (fun ω ↦ x ω k l) P :=
    hhx_indep.comp (by fun_prop : Measurable fun f : Fin K → Fin M → ℂ ↦ star (f k m))
      (by fun_prop : Measurable fun f : Fin K → Fin L → ℂ ↦ f k l)
  have hterm_int (k : Fin K) : Integrable (fun ω ↦ star (h ω k m) * x ω k l) P :=
    (hind k).integrable_mul
      ((memLp_eval_properComplexGaussian (hh_law k) m).star.integrable one_le_two)
      ((hx_mem k l).integrable one_le_two)
  simp only [csicEffNoise_def]
  rw [integral_add (integrable_sum Finset.univ (f := fun k ω ↦ star (h ω k m) * x ω k l)
      fun k _ ↦ hterm_int k)
    ((memLp_eval_properComplexGaussian (hn_law m) l).integrable one_le_two),
    integral_sum_eq Finset.univ (f := fun k ω ↦ star (h ω k m) * x ω k l) fun k _ ↦ hterm_int k,
    integral_eval_properComplexGaussian_zero (hn_law m) l, add_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [(hind k).integral_fun_mul_eq_mul_integral
    (memLp_eval_properComplexGaussian (hh_law k) m).star.aestronglyMeasurable
    (hx_mem k l).aestronglyMeasurable]
  simp only [RCLike.star_def]
  rw [integral_conj, integral_eval_properComplexGaussian_zero (hh_law k) m, map_zero, zero_mul]
/-- **Appendix A Covariance Identity**: for mutually independent Rayleigh fading channels
$\mathbf{h}_k \sim \mathcal{CN}(\mathbf{0}, \alpha_k \mathbf{I}_M)$, temporally uncorrelated user
symbols with $\mathbb{E}[x_{k,l}x_{k,l'}^*] = p_{\mathrm{c}}\delta_{l,l'}$, and i.i.d. standard
complex Gaussian noise $\mathbf{n}_m \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_L)$,
$\mathbb{E}[z_{m,l} z_{m',l'}^*] = \sigma_{\mathrm{c}}^2 \delta_{m,m'}\delta_{l,l'}$. -/
theorem integral_csicEffNoise_mul_conj_eq {M K L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {h : Ω → Fin K → Fin M → ℂ} {x : Ω → Fin K → Fin L → ℂ} {n : Ω → Fin M → Fin L → ℂ}
    {p_c : ℝ} {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hh_law : ∀ k, HasLaw (fun ω ↦ h ω k) (properComplexGaussianMeasure 0 ((α k : ℂ) • 1)) P)
    (hh_indep : iIndepFun (fun k ω ↦ h ω k) P) (hx_mem : ∀ k l, MemLp (fun ω ↦ x ω k l) 2 P)
    (hx_cov : ∀ k l l', ∫ ω, x ω k l * star (x ω k l') ∂P = if l = l' then (p_c : ℂ) else 0)
    (hn_law : ∀ m, HasLaw (fun ω ↦ n ω m) (properComplexGaussianMeasure 0 1) P)
    (hn_indep : iIndepFun (fun m ω ↦ n ω m) P) (hhx_indep : IndepFun h x P)
    (hnhx_indep : IndepFun n (fun ω ↦ (h ω, x ω)) P) (m m' : Fin M) (l l' : Fin L) :
    ∫ ω, csicEffNoise h x n m ω l * star (csicEffNoise h x n m' ω l') ∂P =
      if m = m' ∧ l = l' then (csicInterfNoiseVar p_c α : ℂ) else 0 := by
  have hh_mem (k : Fin K) (m₀ : Fin M) := memLp_eval_properComplexGaussian (hh_law k) m₀
  have hh_cov (k k' : Fin K) :
      ∫ ω, star (h ω k m) * h ω k' m' ∂P = if k = k' ∧ m = m' then (α k : ℂ) else 0 := by
    have hcomm : (fun ω ↦ star (h ω k m) * h ω k' m') =
        fun ω ↦ h ω k' m' * star (h ω k m) := funext fun ω ↦ mul_comm _ _
    rw [hcomm, integral_iIndep_properComplexGaussian_mul_conj
      (fun i ↦ posSemidef_ofReal_smul (hα i) Matrix.PosSemidef.one) hh_law hh_indep k' k m' m]
    by_cases hkk : k = k' <;> by_cases hmm : m = m' <;> simp [hkk, hmm, eq_comm]
  let mh_fn (k k' : Fin K) (f : Fin K → Fin M → ℂ) : ℂ := star (f k m) * f k' m'
  let mx_fn (k k' : Fin K) (f : Fin K → Fin L → ℂ) : ℂ := f k l * star (f k' l')
  have heq_term (k k' : Fin K) :
      (fun ω ↦ (star (h ω k m) * x ω k l) * star (star (h ω k' m') * x ω k' l')) =
        fun ω ↦ (mh_fn k k' ∘ h) ω * (mx_fn k k' ∘ x) ω := by
    ext ω; simp only [Function.comp_apply, mh_fn, mx_fn, star_mul, star_star]; ring
  have hterm_int (k k' : Fin K) :
      Integrable (fun ω ↦ (star (h ω k m) * x ω k l) * star (star (h ω k' m') * x ω k' l')) P := by
    rw [heq_term]
    exact (hhx_indep.comp (by dsimp [mh_fn]; fun_prop) (by dsimp [mx_fn]; fun_prop)).integrable_mul
      ((hh_mem k m).star.integrable_mul (hh_mem k' m'))
      ((hx_mem k l).integrable_mul (hx_mem k' l').star)
  have hterm_eq (k k' : Fin K) :
      ∫ ω, (star (h ω k m) * x ω k l) * star (star (h ω k' m') * x ω k' l') ∂P =
        if k = k' ∧ m = m' ∧ l = l' then (α k : ℂ) * (p_c : ℂ) else 0 := by
    have hmh_meas : AEStronglyMeasurable (mh_fn k k' ∘ h) P :=
      ((hh_mem k m).star.integrable_mul (hh_mem k' m')).aestronglyMeasurable
    have hmx_meas : AEStronglyMeasurable (mx_fn k k' ∘ x) P :=
      ((hx_mem k l).integrable_mul (hx_mem k' l').star).aestronglyMeasurable
    rw [heq_term, (hhx_indep.comp (by dsimp [mh_fn]; fun_prop)
      (by dsimp [mx_fn]; fun_prop)).integral_fun_mul_eq_mul_integral hmh_meas hmx_meas]
    simp only [Function.comp_apply, mh_fn, mx_fn]; rw [hh_cov k k']
    by_cases hkk : k = k'
    · subst hkk; rw [hx_cov k l l']
      by_cases hmm : m = m' <;> by_cases hll : l = l' <;> simp [hmm, hll]
    · simp [hkk]
  have hsig_mem (k : Fin K) (m₀ : Fin M) (l₀ : Fin L) :
      MemLp (fun ω ↦ star (h ω k m₀) * x ω k l₀) 2 P := by
    refine (memLp_two_iff_integrable_sq_norm
      ((hh_mem k m₀).star.aestronglyMeasurable.mul (hx_mem k l₀).aestronglyMeasurable)).mpr ?_
    have heq : (fun ω ↦ ‖(star (h ω k m₀) * x ω k l₀)‖ ^ 2) =
        fun ω ↦ ((fun f : Fin K → Fin M → ℂ ↦ ‖f k m₀‖ ^ 2) ∘ h) ω *
          ((fun f : Fin K → Fin L → ℂ ↦ ‖f k l₀‖ ^ 2) ∘ x) ω := by ext ω; simp [mul_pow]
    change Integrable (fun ω ↦ ‖(star (h ω k m₀) * x ω k l₀)‖ ^ 2) P; rw [heq]
    exact (hhx_indep.comp (by fun_prop) (by fun_prop)).integrable_mul
      ((memLp_two_iff_integrable_sq_norm (hh_mem k m₀).aestronglyMeasurable).mp (hh_mem k m₀))
      ((memLp_two_iff_integrable_sq_norm (hx_mem k l₀).aestronglyMeasurable).mp (hx_mem k l₀))
  have hsum_mem (m₀ : Fin M) (l₀ : Fin L) := memLp_two_sum Finset.univ fun k _ ↦ hsig_mem k m₀ l₀
  have hsum_indep : IndepFun
      (fun ω ↦ (∑ k : Fin K, star (h ω k m) * x ω k l, ∑ k' : Fin K, star (h ω k' m') * x ω k' l'))
      (fun ω ↦ (n ω m l, n ω m' l')) P :=
    hnhx_indep.symm.comp
      (by fun_prop : Measurable fun p : (Fin K → Fin M → ℂ) × (Fin K → Fin L → ℂ) ↦
        (∑ k : Fin K, star (p.1 k m) * p.2 k l, ∑ k' : Fin K, star (p.1 k' m') * p.2 k' l'))
      (by fun_prop : Measurable fun q : Fin M → Fin L → ℂ ↦ (q m l, q m' l'))
  have hn_cov : ∫ ω, n ω m l * star (n ω m' l') ∂P = if m = m' ∧ l = l' then 1 else 0 := by
    rw [integral_iIndep_properComplexGaussian_mul_conj
      (fun _ ↦ Matrix.PosSemidef.one) hn_law hn_indep m m' l l']
    by_cases hmm : m = m' <;> by_cases hll : l = l' <;> simp [hmm, hll, Matrix.one_apply]
  simp only [csicEffNoise_def]
  rw [integral_add_mul_star_add_of_indep_zero (hsum_mem m l) (hsum_mem m' l')
    (memLp_eval_properComplexGaussian (hn_law m) l)
    (memLp_eval_properComplexGaussian (hn_law m') l')
    hsum_indep (integral_eval_properComplexGaussian_zero (hn_law m) l)
    (integral_eval_properComplexGaussian_zero (hn_law m') l'),
    integral_sum_mul_star_sum _ fun k _ k' _ ↦ hterm_int k k', hn_cov]
  simp_rw [hterm_eq]
  by_cases hml : m = m' ∧ l = l'
  · simp [hml, csicInterfNoiseVar_def, Finset.mul_sum, mul_comm, add_comm]
  · simp [hml]

/-- Measurable equivalence splitting a sum-indexed complex vector into its two blocks. -/
def sumArrowMeasurableEquiv (N L : ℕ) :
    (Fin N ⊕ Fin L → ℂ) ≃ᵐ (Fin N → ℂ) × (Fin L → ℂ) where
  toEquiv := Equiv.sumArrowEquivProdArrow (Fin N) (Fin L) ℂ
  measurable_toFun := Measurable.prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i))
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i))
  measurable_invFun := Measurable.of_eval fun i ↦ by
    rcases i with i | i
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
/-- Joint complex covariance matrix of $(\mathbf{g}, \mathbf{y})$ for a single receive antenna
$\mathbf{y} = \mathbf{S}^{\mathsf{H}}\mathbf{g} + \mathbf{z}$. -/
def complexMimoJointCov {N L : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (S : Matrix (Fin N) (Fin L) ℂ) : Matrix (Fin N ⊕ Fin L) (Fin N ⊕ Fin L) ℂ :=
  Matrix.fromBlocks R (R * S) (Sᴴ * R) (Sᴴ * R * S + (σ_c_sq : ℂ) • 1)
/-- Joint probability law of $(\mathbf{g}, \mathbf{y})$ on `(Fin N → ℂ) × (Fin L → ℂ)`. -/
def complexMimoJointLaw {N L : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (σ_c_sq : ℝ)
    (S : Matrix (Fin N) (Fin L) ℂ) : Measure ((Fin N → ℂ) × (Fin L → ℂ)) :=
  (properComplexGaussianMeasure 0 (complexMimoJointCov R σ_c_sq S)).map
    (sumArrowMeasurableEquiv N L)
private lemma complexMimoJointCov_eq_conj_mul {N L : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (σ_c_sq : ℝ) (S : Matrix (Fin N) (Fin L) ℂ) :
    complexMimoJointCov R σ_c_sq S =
      Matrix.fromBlocks 1 0 Sᴴ 1 * Matrix.fromBlocks R 0 0 ((σ_c_sq : ℂ) • 1) *
        (Matrix.fromBlocks 1 0 Sᴴ 1)ᴴ := by
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [complexMimoJointCov, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]; congr 1; simp
private lemma star_dotProduct_fromBlocks_diag_mulVec {N L : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin L) (Fin L) ℂ) (x : Fin N ⊕ Fin L → ℂ) :
    star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
private lemma posSemidef_fromBlocks_diag {N L : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, by simp, by simp, hB.isHermitian⟩)
    fun x ↦ ?_
  rw [star_dotProduct_fromBlocks_diag_mulVec]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)
private lemma posDef_fromBlocks_diag {N L : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {B : Matrix (Fin L) (Fin L) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, by simp, by simp, hB.isHermitian⟩)
    fun x hx ↦ ?_
  rw [star_dotProduct_fromBlocks_diag_mulVec]
  have hne : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
    by_contra! hall; apply hx; funext i
    rcases i with i | i
    · exact congr_fun hall.1 i
    · exact congr_fun hall.2 i
  rcases hne with hl | hr
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
      (hB.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hB.dotProduct_mulVec_pos hr)
private lemma posDef_complexMimoJointCov {N L : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {σ_c_sq : ℝ} (hσ : 0 < σ_c_sq) (S : Matrix (Fin N) (Fin L) ℂ) :
    (complexMimoJointCov R σ_c_sq S).PosDef := by
  let T : Matrix (Fin N ⊕ Fin L) (Fin N ⊕ Fin L) ℂ := Matrix.fromBlocks 1 0 Sᴴ 1
  have hT_det : IsUnit T.det := by simp [T]
  have hT_inj : Function.Injective fun v ↦ v ᵥ* T := fun v₁ v₂ h ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv T hT_det] using congrArg (· ᵥ* T⁻¹) h
  rw [complexMimoJointCov_eq_conj_mul]
  exact (posDef_fromBlocks_diag hR (posDef_ofReal_smul_one hσ)).mul_mul_conjTranspose_same hT_inj
private lemma det_complexMimoJointCov {N L : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (σ_c_sq : ℝ) (S : Matrix (Fin N) (Fin L) ℂ) :
    (complexMimoJointCov R σ_c_sq S).det = R.det * ((σ_c_sq : ℂ) ^ L) := by
  have hT_det : (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 Sᴴ
      (1 : Matrix (Fin L) (Fin L) ℂ)).det = 1 := by simp
  rw [complexMimoJointCov_eq_conj_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    hT_det, star_one, one_mul, mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin]
private lemma complexMimoJointLaw_fst {N L : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {σ_c_sq : ℝ} (hσ : 0 < σ_c_sq) (S : Matrix (Fin N) (Fin L) ℂ) :
    (complexMimoJointLaw R σ_c_sq S).fst = properComplexGaussianMeasure 0 R := by
  rw [complexMimoJointLaw, Measure.fst,
    Measure.map_map measurable_fst (sumArrowMeasurableEquiv N L).measurable]
  change (properComplexGaussianMeasure 0 (complexMimoJointCov R σ_c_sq S)).map (· ∘ Sum.inl) = _
  rw [map_comp_properComplexGaussianMeasure 0 (posDef_complexMimoJointCov hR hσ S).posSemidef
    Sum.inl]; congr 1
private lemma complexMimoJointLaw_snd {N L : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {σ_c_sq : ℝ} (hσ : 0 < σ_c_sq) (S : Matrix (Fin N) (Fin L) ℂ) :
    (complexMimoJointLaw R σ_c_sq S).snd =
      properComplexGaussianMeasure 0 (Sᴴ * R * S + (σ_c_sq : ℂ) • 1) := by
  rw [complexMimoJointLaw, Measure.snd,
    Measure.map_map measurable_snd (sumArrowMeasurableEquiv N L).measurable]
  change (properComplexGaussianMeasure 0 (complexMimoJointCov R σ_c_sq S)).map (· ∘ Sum.inr) = _
  rw [map_comp_properComplexGaussianMeasure 0 (posDef_complexMimoJointCov hR hσ S).posSemidef
    Sum.inr]; congr 1
private lemma properComplexGaussianMeasure_fromBlocks_diag {N L : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (properComplexGaussianMeasure 0 (Matrix.fromBlocks A 0 0 B)).map (sumArrowMeasurableEquiv N L) =
      (properComplexGaussianMeasure 0 A).prod (properComplexGaussianMeasure 0 B) := by
  let ρ₀ := properComplexGaussianMeasure 0 (Matrix.fromBlocks A 0 0 B)
  let P₁ : Matrix (Fin N ⊕ Fin N) ((Fin N ⊕ Fin L) ⊕ (Fin N ⊕ Fin L)) ℝ := Matrix.of fun a b ↦
    match a with | Sum.inl i => if b = Sum.inl (Sum.inl i) then 1 else 0
                 | Sum.inr i => if b = Sum.inr (Sum.inl i) then 1 else 0
  let P₂ : Matrix (Fin L ⊕ Fin L) ((Fin N ⊕ Fin L) ⊕ (Fin N ⊕ Fin L)) ℝ := Matrix.of fun a b ↦
    match a with | Sum.inl j => if b = Sum.inl (Sum.inr j) then 1 else 0
                 | Sum.inr j => if b = Sum.inr (Sum.inr j) then 1 else 0
  have hP₁ (z : Fin N ⊕ Fin L → ℂ) : P₁.toEuclideanLin (complexToRealEuclidean _ z) =
      complexToRealEuclidean (Fin N) (z ∘ Sum.inl) := by
    ext a; rcases a with i | i <;>
      simp [P₁, Matrix.mulVec, dotProduct, complexToRealEuclidean_apply]
  have hP₂ (z : Fin N ⊕ Fin L → ℂ) : P₂.toEuclideanLin (complexToRealEuclidean _ z) =
      complexToRealEuclidean (Fin L) (z ∘ Sum.inr) := by
    ext a; rcases a with j | j <;>
      simp [P₂, Matrix.mulVec, dotProduct, complexToRealEuclidean_apply]
  have hcross : P₁ * complexGaussianRealCovariance (Matrix.fromBlocks A 0 0 B) * P₂ᵀ = 0 := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;>
      simp [P₁, P₂, Matrix.mul_apply, Matrix.fromBlocks]
  have hlaw_real : HasLaw (complexToRealEuclidean (Fin N ⊕ Fin L))
      (multivariateGaussian 0 (complexGaussianRealCovariance (Matrix.fromBlocks A 0 0 B))) ρ₀ :=
    HasLaw.mk (complexToRealEuclidean (Fin N ⊕ Fin L)).continuous.aemeasurable
      (by rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero])
  have hind_real := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    ((posSemidef_complexGaussianRealCovariance_iff _).mpr (posSemidef_fromBlocks_diag hA hB))
    hlaw_real P₁ P₂).mpr hcross
  simp_rw [hP₁, hP₂] at hind_real
  have hind_blocks : IndepFun (fun z : Fin N ⊕ Fin L → ℂ ↦ fun i ↦ z (Sum.inl i))
      (fun z : Fin N ⊕ Fin L → ℂ ↦ fun j ↦ z (Sum.inr j)) ρ₀ := by
    simpa [Function.comp_def] using hind_real.comp
      (complexToRealEuclidean (Fin N)).symm.continuous.measurable
      (complexToRealEuclidean (Fin L)).symm.continuous.measurable
  have hprod : ρ₀.map (sumArrowMeasurableEquiv N L) =
      (ρ₀.map fun z ↦ fun i ↦ z (Sum.inl i)).prod (ρ₀.map fun z ↦ fun j ↦ z (Sum.inr j)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (μ := ρ₀)
      (f := fun z : Fin N ⊕ Fin L → ℂ ↦ fun i ↦ z (Sum.inl i))
      (g := fun z : Fin N ⊕ Fin L → ℂ ↦ fun j ↦ z (Sum.inr j))
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)).aemeasurable
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j)).aemeasurable).mp hind_blocks
  rw [hprod]; congr 1
  · change (properComplexGaussianMeasure 0 (Matrix.fromBlocks A 0 0 B)).map
      (fun z ↦ z ∘ Sum.inl) = _
    rw [map_comp_properComplexGaussianMeasure 0 (posSemidef_fromBlocks_diag hA hB) Sum.inl]; congr 1
  · change (properComplexGaussianMeasure 0 (Matrix.fromBlocks A 0 0 B)).map
      (fun z ↦ z ∘ Sum.inr) = _
    rw [map_comp_properComplexGaussianMeasure 0 (posSemidef_fromBlocks_diag hA hB) Sum.inr]; congr 1
private lemma klDiv_map_measurableEquiv {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : Ω ≃ᵐ Ω') :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have _ := Measure.isFiniteMeasure_map μ e; have _ := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
private lemma mutualInfo_map_prodCongr {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (ρ : Measure (α₁ × β₁)) [IsProbabilityMeasure ρ] (eA : α₁ ≃ᵐ α₂) (eB : β₁ ≃ᵐ β₂) :
    InformationTheory.mutualInfo (ρ.map (eA.prodCongr eB)) = InformationTheory.mutualInfo ρ := by
  have hfst : (ρ.map (eA.prodCongr eB)).fst = ρ.fst.map eA := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (eA.prodCongr eB).measurable,
      Measure.map_map eA.measurable measurable_fst]; rfl
  have hsnd : (ρ.map (eA.prodCongr eB)).snd = ρ.snd.map eB := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (eA.prodCongr eB).measurable,
      Measure.map_map eB.measurable measurable_snd]; rfl
  rw [InformationTheory.mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ eA.measurable eB.measurable]
  change klDiv (ρ.map (eA.prodCongr eB)) ((ρ.fst.prod ρ.snd).map (eA.prodCongr eB)) = _
  rw [klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) (eA.prodCongr eB),
    InformationTheory.mutualInfo_def]

/-- Single-antenna complex MIMO Gaussian mutual information (in nats):
$I(\mathbf{g}; \mathbf{y}) = \ln \det(\mathbf{I}_L + \sigma_{\mathrm{c}}^{-2}
\mathbf{S}^{\mathsf{H}}\mathbf{R}\mathbf{S})$. -/
theorem mutualInfo_complexMimoJointLaw {N L : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {σ_c_sq : ℝ} (hσ : 0 < σ_c_sq) (S : Matrix (Fin N) (Fin L) ℂ) :
    (InformationTheory.mutualInfo (complexMimoJointLaw R σ_c_sq S)).toReal =
      Real.log (((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_c_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det.re) := by
  let Cy := Sᴴ * R * S + (σ_c_sq : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  have hCy : Cy.PosDef := by
    simpa [Cy, add_comm] using
      (posDef_ofReal_smul_one hσ).add_posSemidef (posSemidef_conjTranspose_mul_mul hR.posSemidef S)
  let φ : ((Fin N → ℂ) × (Fin L → ℂ)) ≃ᵐ EuclideanSpace ℝ ((Fin N ⊕ Fin L) ⊕ (Fin N ⊕ Fin L)) :=
    (sumArrowMeasurableEquiv N L).symm.trans
      (complexToRealEuclidean (Fin N ⊕ Fin L)).toHomeomorph.toMeasurableEquiv
  have hcomp : (φ : _ → _) ∘ (sumArrowMeasurableEquiv N L) =
      complexToRealEuclidean (Fin N ⊕ Fin L) := by ext z; simp [φ]
  have hmap_joint : (complexMimoJointLaw R σ_c_sq S).map φ =
      multivariateGaussian 0 (complexGaussianRealCovariance (complexMimoJointCov R σ_c_sq S)) := by
    rw [complexMimoJointLaw, Measure.map_map φ.measurable (sumArrowMeasurableEquiv N L).measurable,
      hcomp, map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have hmap_prod :
      ((complexMimoJointLaw R σ_c_sq S).fst.prod (complexMimoJointLaw R σ_c_sq S).snd).map φ =
        multivariateGaussian 0 (complexGaussianRealCovariance (Matrix.fromBlocks R 0 0 Cy)) := by
    rw [complexMimoJointLaw_fst hR hσ S, complexMimoJointLaw_snd hR hσ S,
      ← properComplexGaussianMeasure_fromBlocks_diag hR.posSemidef hCy.posSemidef,
      Measure.map_map φ.measurable (sumArrowMeasurableEquiv N L).measurable, hcomp,
      map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have hkl_eq : InformationTheory.mutualInfo (complexMimoJointLaw R σ_c_sq S) =
      klDiv
        (multivariateGaussian 0 (complexGaussianRealCovariance (complexMimoJointCov R σ_c_sq S)))
        (multivariateGaussian 0 (complexGaussianRealCovariance (Matrix.fromBlocks R 0 0 Cy))) := by
    have _ : IsProbabilityMeasure (complexMimoJointLaw R σ_c_sq S) := by
      rw [complexMimoJointLaw]; infer_instance
    rw [InformationTheory.mutualInfo_def, ← hmap_joint, ← hmap_prod]
    exact (klDiv_map_measurableEquiv _ _ φ).symm
  rw [hkl_eq, InformationTheory.toReal_klDiv_multivariateGaussian_same_mean 0
    ((posDef_complexGaussianRealCovariance_iff _).mpr (posDef_complexMimoJointCov hR hσ S))
    ((posDef_complexGaussianRealCovariance_iff _).mpr (posDef_fromBlocks_diag hR hCy))]
  have hC_prod_inv : (Matrix.fromBlocks R 0 0 Cy)⁻¹ = Matrix.fromBlocks R⁻¹ 0 0 Cy⁻¹ :=
    Matrix.inv_eq_right_inv (by
      simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr hR.det_pos.ne'), Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr hCy.det_pos.ne'), ← Matrix.fromBlocks_one])
  have hprod_mul : (Matrix.fromBlocks R 0 0 Cy)⁻¹ * complexMimoJointCov R σ_c_sq S =
      Matrix.fromBlocks 1 S (Cy⁻¹ * (Sᴴ * R)) 1 := by
    rw [hC_prod_inv]; simp only [complexMimoJointCov, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'), Matrix.one_mul]
    congr 1; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCy.det_pos.ne')
  have hS2_inv : (complexGaussianRealCovariance (Matrix.fromBlocks R 0 0 Cy))⁻¹ =
      (2 : ℝ) • ((Matrix.fromBlocks R 0 0 Cy)⁻¹).realify := by
    refine Matrix.inv_eq_right_inv ?_
    rw [complexGaussianRealCovariance_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.realify_mul, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (posDef_fromBlocks_diag hR hCy).det_pos.ne'),
      Matrix.realify_one]; norm_num
  have htrace : ((complexGaussianRealCovariance (Matrix.fromBlocks R 0 0 Cy))⁻¹ *
      complexGaussianRealCovariance (complexMimoJointCov R σ_c_sq S)).trace =
      (Fintype.card ((Fin N ⊕ Fin L) ⊕ (Fin N ⊕ Fin L)) : ℝ) := by
    rw [hS2_inv, complexGaussianRealCovariance_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.realify_mul, hprod_mul]; norm_num
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]
  have hCy_eq : Cy =
      (σ_c_sq : ℂ) • ((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_c_sq⁻¹ : ℂ) • (Sᴴ * R * S)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'), one_smul,
      add_comm]
  have hD_psd : ((σ_c_sq⁻¹ : ℂ) • (Sᴴ * R * S)).PosSemidef := by
    rw [← Complex.ofReal_inv]
    exact posSemidef_ofReal_smul (inv_nonneg.mpr hσ.le)
      (posSemidef_conjTranspose_mul_mul hR.posSemidef S)
  have hratio : (complexGaussianRealCovariance (Matrix.fromBlocks R 0 0 Cy)).det /
      (complexGaussianRealCovariance (complexMimoJointCov R σ_c_sq S)).det =
      ((1 : Matrix (Fin L) (Fin L) ℂ) + (σ_c_sq⁻¹ : ℂ) • (Sᴴ * R * S)).det.re ^ 2 := by
    simp only [complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify,
      Matrix.det_fromBlocks_zero₁₂, hCy_eq, Fintype.card_fin]
    rw [mul_div_mul_left _ _ (by positivity), det_complexMimoJointCov R σ_c_sq S, ← mul_assoc]
    change Complex.normSq _ / Complex.normSq _ = _; rw [map_mul, map_mul, map_pow]
    have hR0 : Complex.normSq R.det ≠ 0 := (Complex.normSq_pos.mpr hR.det_pos.ne').ne'
    have hσ0 : Complex.normSq (σ_c_sq : ℂ) ≠ 0 :=
      (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hσ.ne')).ne'
    rw [mul_div_cancel_left₀ _ (mul_ne_zero hR0 (pow_ne_zero L hσ0))]
    simp [Complex.normSq_apply, im_det_one_add_posSemidef hD_psd, sq]
  rw [htrace, sub_add_cancel, hratio, Real.log_pow]; push_cast; ring

private def prodProdProdCommMeasurableEquiv (α β α' β' : Type*)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β'] :
    ((α × β) × (α' × β')) ≃ᵐ ((α × α') × (β × β')) where
  toEquiv := Equiv.prodProdProdComm α β α' β'
  measurable_toFun := by
    change Measurable fun p : (α × β) × (α' × β') ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)); fun_prop
  measurable_invFun := by
    change Measurable fun p : (α × α') × (β × β') ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)); fun_prop
private lemma prod_rearrange_eq {α β α' β' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure α') (ν₂ : Measure β')
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map (prodProdProdCommMeasurableEquiv α β α' β') =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let e := prodProdProdCommMeasurableEquiv α β α' β'
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply e.measurable (hs.prod ht), Measure.prod_apply (e.measurable (hs.prod ht))]
  have hinner (p : α × β) : (μ₂.prod ν₂) (Prod.mk p ⁻¹' (e ⁻¹' (s ×ˢ t))) =
      μ₂ (Prod.mk p.1 ⁻¹' s) * ν₂ (Prod.mk p.2 ⁻¹' t) := by
    change (μ₂.prod ν₂) ((Prod.mk p.1 ⁻¹' s) ×ˢ (Prod.mk p.2 ⁻¹' t)) = _; rw [Measure.prod_prod]
  simp_rw [hinner]
  rw [MeasureTheory.lintegral_prod
      (fun p : α × β ↦ μ₂ (Prod.mk p.1 ⁻¹' s) * ν₂ (Prod.mk p.2 ⁻¹' t))
      (((measurable_measure_prodMk_left hs).comp measurable_fst).mul
        ((measurable_measure_prodMk_left ht).comp measurable_snd)).aemeasurable,
    Measure.prod_apply hs, Measure.prod_apply ht]
  simp_rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht),
    lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
private lemma isProbabilityMeasure_map_of_measurable {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Ω'}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
private lemma dirac_of_subsingleton {Ω : Type*} [MeasurableSpace Ω] [Subsingleton Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω) : μ = Measure.dirac x := by
  refine Measure.ext fun s _ ↦ ?_
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
  · simp
  · simp [Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z y ▸ hy]
private lemma mutualInfo_subsingleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Subsingleton α] [Subsingleton β] (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    InformationTheory.mutualInfo μ = 0 := by
  obtain ⟨⟨x₀, y₀⟩⟩ := Measure.nonempty_of_neZero μ
  rw [InformationTheory.mutualInfo_def, dirac_of_subsingleton μ.fst x₀,
    dirac_of_subsingleton μ.snd y₀, dirac_of_subsingleton μ (x₀, y₀),
    Measure.dirac_prod_dirac, InformationTheory.klDiv_self]
private lemma mutualInfo_pi_iid {M : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    InformationTheory.mutualInfoRV (fun ω : Fin M → α × β ↦ fun m ↦ (ω m).1)
      (fun ω : Fin M → α × β ↦ fun m ↦ (ω m).2) (Measure.pi fun _ : Fin M ↦ ρ) =
      (M : ℝ≥0∞) * InformationTheory.mutualInfo ρ := by
  induction M with
  | zero =>
    rw [Nat.cast_zero, zero_mul, InformationTheory.mutualInfoRV_def]
    have _ := isProbabilityMeasure_map_of_measurable (Measure.pi fun _ : Fin 0 ↦ ρ)
      (by fun_prop : Measurable fun ω : Fin 0 → α × β ↦ ((fun m ↦ (ω m).1), (fun m ↦ (ω m).2)))
    exact mutualInfo_subsingleton _
  | succ M ih =>
    let splitPi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α × β) 0
    have hsplit_map : (Measure.pi fun _ : Fin (M + 1) ↦ ρ).map splitPi =
        ρ.prod (Measure.pi fun _ : Fin M ↦ ρ) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ρ) 0).map_eq
    let rearrange := prodProdProdCommMeasurableEquiv α β (Fin M → α) (Fin M → β)
    let splitA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) 0
    let splitB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ β) 0
    let pairPi : (Fin M → α × β) → (Fin M → α) × (Fin M → β) :=
      fun ω ↦ ((fun m ↦ (ω m).1), (fun m ↦ (ω m).2))
    let σ := (Measure.pi fun _ : Fin M ↦ ρ).map pairPi
    have _ : IsProbabilityMeasure σ := isProbabilityMeasure_map_of_measurable _ (by fun_prop)
    have hjoint_eq : ((Measure.pi fun _ : Fin (M + 1) ↦ ρ).map
        fun ω ↦ ((fun m ↦ (ω m).1), (fun m ↦ (ω m).2))).map (splitA.prodCongr splitB) =
        (ρ.prod σ).map rearrange := by
      conv_rhs => rw [← Measure.map_id (μ := ρ)]
      rw [Measure.map_map (splitA.prodCongr splitB).measurable (by fun_prop),
        Measure.map_prod_map ρ _ measurable_id (by fun_prop : Measurable pairPi), ← hsplit_map,
        Measure.map_map (measurable_id.prodMap (by fun_prop : Measurable pairPi))
          splitPi.measurable,
        Measure.map_map rearrange.measurable
          ((measurable_id.prodMap (by fun_prop : Measurable pairPi)).comp splitPi.measurable)]; rfl
    have hmut_step : InformationTheory.mutualInfo ((ρ.prod σ).map rearrange) =
        InformationTheory.mutualInfo ρ + InformationTheory.mutualInfo σ := by
      have hfst : ((ρ.prod σ).map rearrange).fst = ρ.fst.prod σ.fst := by
        rw [Measure.fst, Measure.map_map measurable_fst rearrange.measurable]
        change (ρ.prod σ).map (Prod.map Prod.fst Prod.fst) = _
        rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst]; rfl
      have hsnd : ((ρ.prod σ).map rearrange).snd = ρ.snd.prod σ.snd := by
        rw [Measure.snd, Measure.map_map measurable_snd rearrange.measurable]
        change (ρ.prod σ).map (Prod.map Prod.snd Prod.snd) = _
        rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd]; rfl
      rw [InformationTheory.mutualInfo_def, hfst, hsnd, ← prod_rearrange_eq ρ.fst ρ.snd σ.fst σ.snd,
        klDiv_map_measurableEquiv (ρ.prod σ) ((ρ.fst.prod ρ.snd).prod (σ.fst.prod σ.snd)) rearrange,
        InformationTheory.klDiv_prod_eq_mutualInfo_add (ρ.prod σ)
          (ρ.fst.prod ρ.snd) (σ.fst.prod σ.snd), InformationTheory.mutualInfo_prod, zero_add,
        Measure.fst_prod, Measure.snd_prod,
        ← InformationTheory.mutualInfo_def, ← InformationTheory.mutualInfo_def]
    have _ := isProbabilityMeasure_map_of_measurable (Measure.pi fun _ : Fin (M + 1) ↦ ρ)
      (by fun_prop : Measurable fun ω : Fin (M + 1) → α × β ↦
        ((fun m ↦ (ω m).1), (fun m ↦ (ω m).2)))
    rw [InformationTheory.mutualInfoRV_def, ← mutualInfo_map_prodCongr _ splitA splitB, hjoint_eq,
      hmut_step, ← InformationTheory.mutualInfoRV_def, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm]

/-- **Lemma 1 (C-SIC Sensing Mutual Information Rate)**: across `M` independent receive antennas,
$L^{-1} I(\mathbf{Y}; \mathbf{G} \mid \mathbf{S})$ in bits equals `sensingRateCSIC M σ_c_sq R S`. -/
theorem mutualInfo_pi_complexMimoJointLaw_bits_per_slot {N M L : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef) {σ_c_sq : ℝ} (hσ : 0 < σ_c_sq)
    (S : Matrix (Fin N) (Fin L) ℂ) :
    ((InformationTheory.mutualInfoRV
      (fun ω : Fin M → (Fin N → ℂ) × (Fin L → ℂ) ↦ fun m ↦ (ω m).2)
      (fun ω : Fin M → (Fin N → ℂ) × (Fin L → ℂ) ↦ fun m ↦ (ω m).1)
      (Measure.pi fun _ : Fin M ↦ complexMimoJointLaw R σ_c_sq S)).toReal / Real.log 2) /
      (L : ℝ) = sensingRateCSIC M σ_c_sq R S := by
  have _ : IsProbabilityMeasure (complexMimoJointLaw R σ_c_sq S) := by
    rw [complexMimoJointLaw]; infer_instance
  rw [InformationTheory.mutualInfoRV_comm (by fun_prop : Measurable _).aemeasurable
    (by fun_prop : Measurable _).aemeasurable, mutualInfo_pi_iid, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, mutualInfo_complexMimoJointLaw hR hσ S, sensingRateCSIC_def,
    Real.logb]; ring

end CSICSensing

/-! ### 2. S-SIC Interference Covariance Identity (Appendix C / Lemma 2) -/

section SSICNoise

/-- Effective S-SIC interference-plus-noise vector $\mathbf{a}_l = \mathbf{G}^{\mathsf{H}}
\mathbf{s}_l + \mathbf{n}_l \in \mathbb{C}^M$ at a time slot with waveform $\mathbf{s}_l$. -/
def ssicEffNoise {M N : ℕ} {Ω : Type*} (g : Ω → Fin M → Fin N → ℂ)
    (n : Ω → Fin M → ℂ) (s : Fin N → ℂ) (ω : Ω) (m : Fin M) : ℂ :=
  (∑ j : Fin N, star (g ω m j) * s j) + n ω m
/-- Definitional unfolding of `ssicEffNoise`. -/
theorem ssicEffNoise_def {M N : ℕ} {Ω : Type*} (g : Ω → Fin M → Fin N → ℂ)
    (n : Ω → Fin M → ℂ) (s : Fin N → ℂ) (ω : Ω) (m : Fin M) :
    ssicEffNoise g n s ω m = (∑ j : Fin N, star (g ω m j) * s j) + n ω m := (rfl)
/-- Under zero-mean proper complex Gaussian target response columns
$\mathbf{g}_m \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ and standard complex Gaussian noise
$\mathbf{n}_l \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$, $\mathbf{a}_l$ has zero mean. -/
theorem integral_ssicEffNoise_eq_zero {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Fin M → Fin N → ℂ} {n : Ω → Fin M → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hg_law : ∀ m, HasLaw (fun ω ↦ g ω m) (properComplexGaussianMeasure 0 R) P)
    (hn_law : HasLaw n (properComplexGaussianMeasure 0 1) P)
    (s : Fin N → ℂ) (m : Fin M) : ∫ ω, ssicEffNoise g n s ω m ∂P = 0 := by
  simp only [ssicEffNoise_def]
  rw [integral_add
    (integrable_sum Finset.univ (f := fun j ω ↦ star (g ω m j) * s j) fun j _ ↦
      ((memLp_eval_properComplexGaussian (hg_law m) j).star.integrable one_le_two).mul_const _)
    ((memLp_eval_properComplexGaussian hn_law m).integrable one_le_two),
    integral_sum_star_properComplexGaussian_mul_const (hg_law m) s,
    integral_eval_properComplexGaussian_zero hn_law m, add_zero]
/-- **Appendix C Covariance Identity (Lemma 2)**: for independent target response columns
$\mathbf{g}_m \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ (`R.PosSemidef`) and independent
standard complex Gaussian noise $\mathbf{n}_l \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$,
$\mathbb{E}[a_{l,m} a_{l,m'}^*] = \varrho_l^2 \delta_{m,m'}$. -/
theorem integral_ssicEffNoise_mul_conj_eq {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → Fin M → Fin N → ℂ}
    {n : Ω → Fin M → ℂ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    (hg_law : ∀ m, HasLaw (fun ω ↦ g ω m) (properComplexGaussianMeasure 0 R) P)
    (hg_indep : iIndepFun (fun m ω ↦ g ω m) P)
    (hn_law : HasLaw n (properComplexGaussianMeasure 0 1) P)
    (hgn_indep : IndepFun g n P) (s : Fin N → ℂ) (m m' : Fin M) :
    ∫ ω, ssicEffNoise g n s ω m * star (ssicEffNoise g n s ω m') ∂P =
      if m = m' then (ssicSlotNoiseVar R s : ℂ) else 0 := by
  have hg_mem (m₀ : Fin M) (j : Fin N) := memLp_eval_properComplexGaussian (hg_law m₀) j
  have hsig_mem (m₀ : Fin M) : MemLp (fun ω ↦ ∑ j : Fin N, star (g ω m₀ j) * s j) 2 P :=
    memLp_two_sum _ fun j _ ↦ (hg_mem m₀ j).star.mul_const (s j)
  have hsig_cov :
      ∫ ω, (∑ j : Fin N, star (g ω m j) * s j) * star (∑ j' : Fin N, star (g ω m' j') * s j') ∂P =
        if m = m' then (‖star s ⬝ᵥ (R *ᵥ s)‖ : ℂ) else 0 := by
    by_cases hmm : m = m'
    · subst hmm
      rw [integral_sum_mul_star_sum (f := fun j ω ↦ star (g ω m j) * s j)
        (g := fun j' ω ↦ star (g ω m j') * s j') _ fun j _ j' _ ↦
        ((hg_mem m j).star.mul_const _).integrable_mul ((hg_mem m j').star.mul_const _).star]
      have hterm (j j' : Fin N) :
          ∫ ω, (star (g ω m j) * s j) * star (star (g ω m j') * s j') ∂P =
            s j * star (s j') * R j' j := by
        have heq : (fun ω ↦ (star (g ω m j) * s j) * star (star (g ω m j') * s j')) =
            fun ω ↦ (s j * star (s j')) * (g ω m j' * star (g ω m j)) := by
          ext ω; simp only [star_mul, star_star]; ring
        rw [heq, integral_const_mul,
          integral_mul_conj_eval_properComplexGaussian hR (hg_law m) j' j]
      simp_rw [hterm]
      have hcz : star s ⬝ᵥ (R *ᵥ s) = ((star s ⬝ᵥ (R *ᵥ s)).re : ℂ) :=
        Complex.ext rfl (im_star_dotProduct_mulVec_eq_zero hR.isHermitian s)
      have hre_norm : ‖star s ⬝ᵥ (R *ᵥ s)‖ = (star s ⬝ᵥ (R *ᵥ s)).re := by
        conv_lhs => rw [hcz]
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_of_nonneg (hR.re_dotProduct_nonneg s)
      have hsum_quad :
          ∑ j : Fin N, ∑ j' : Fin N, s j * star (s j') * R j' j = star s ⬝ᵥ (R *ᵥ s) := by
        rw [Finset.sum_comm]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm]
      rw [hsum_quad, hre_norm, ← hcz]; simp
    · have hind : IndepFun (fun ω ↦ ∑ j : Fin N, star (g ω m j) * s j)
          (fun ω ↦ star (∑ j' : Fin N, star (g ω m' j') * s j')) P :=
        (hg_indep.indepFun hmm).comp
          (by fun_prop : Measurable fun f : Fin N → ℂ ↦ ∑ j : Fin N, star (f j) * s j)
          (by fun_prop : Measurable fun f : Fin N → ℂ ↦ star (∑ j' : Fin N, star (f j') * s j'))
      rw [hind.integral_fun_mul_eq_mul_integral (hsig_mem m).aestronglyMeasurable
        (hsig_mem m').star.aestronglyMeasurable,
        integral_sum_star_properComplexGaussian_mul_const (hg_law m) s, zero_mul]; simp [hmm]
  simp only [ssicEffNoise_def]
  rw [integral_add_mul_star_add_of_indep_zero (hsig_mem m) (hsig_mem m')
    (memLp_eval_properComplexGaussian hn_law m) (memLp_eval_properComplexGaussian hn_law m')
    (hgn_indep.comp
      (by fun_prop : Measurable fun f : Fin M → Fin N → ℂ ↦
        (∑ j : Fin N, star (f m j) * s j, ∑ j' : Fin N, star (f m' j') * s j'))
      (by fun_prop : Measurable fun f : Fin M → ℂ ↦ (f m, f m')))
    (integral_eval_properComplexGaussian_zero hn_law m)
    (integral_eval_properComplexGaussian_zero hn_law m'), hsig_cov,
    integral_mul_conj_eval_properComplexGaussian Matrix.PosSemidef.one hn_law m m']
  by_cases hmm : m = m'
  · simp [hmm, ssicSlotNoiseVar_def, Matrix.one_apply, add_comm]
  · simp [hmm]

/-- **Lemma 2 (S-SIC Per-Slot Communication Mutual Information Rate)**: at time slot `l`, for
i.i.d. complex Gaussian user symbols $\mathbf{x}_l \sim \mathcal{CN}(\mathbf{0}, p_{\mathrm{c}}
\mathbf{I}_K)$ (`p_c > 0`) and worst-case Gaussian interference-plus-noise $\mathbf{a}_l \sim
\mathcal{CN}(\mathbf{0}, \varrho_l^2 \mathbf{I}_M)$, the mutual information $I(\mathbf{x}_l;
\mathbf{y}_l \mid \mathbf{H})$ in bits equals `sumCommRateSSICSlot p_c R H s_l`. -/
theorem mutualInfo_ssicMacJointLaw_bits {M N K : ℕ} {p_c : ℝ} (hp : 0 < p_c)
    (R : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin M) (Fin K) ℂ) (s_l : Fin N → ℂ) :
    (InformationTheory.mutualInfo
      (complexMimoJointLaw ((p_c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))
        (ssicSlotNoiseVar R s_l) Hᴴ)).toReal / Real.log 2 =
      sumCommRateSSICSlot p_c R H s_l := by
  have hP : ((p_c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosDef := posDef_ofReal_smul_one hp
  rw [mutualInfo_complexMimoJointLaw hP (ssicSlotNoiseVar_pos R s_l) Hᴴ,
    sumCommRateSSICSlot_def, Real.logb]
  congr 3
  have hmat : ((ssicSlotNoiseVar R s_l)⁻¹ : ℂ) •
      (Hᴴᴴ * ((p_c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) * Hᴴ) =
      ((p_c * (ssicSlotNoiseVar R s_l)⁻¹ : ℝ) : ℂ) • (H * Hᴴ) := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_comm]
  rw [hmat]

end SSICNoise

end Papers.arxiv_2302_03656

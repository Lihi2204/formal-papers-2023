module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2301_07448.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Alternate and Oblique MG-Duals and Rank Characterizations

Formalization of Propositions 2.3–2.6 of S. Sarkar and N. K. Shukla, *A characterization of MG
Dual frames using infimum cosine angle* (`arXiv:2301.07448v1`), including the fiberwise
Moore–Penrose matrix bridges, local-global inner product bridge, Gramian characterizations of
alternate and oblique MG-duals, and the exact basis-free infimum cosine angle norm formula and
four-way oblique direct-sum decomposition.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section Helpers

private lemma integrable_finset_sum' {X ι E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {X ι E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end Helpers

section MoorePenroseHelper

private lemma measurable_matrix_mul {p q r : Type*} [Fintype q]
    {α : Type*} [MeasurableSpace α] {f : α → Matrix p q ℂ} {g : α → Matrix q r ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x * g x) :=
  Matrix.measurable_iff.2 fun i j ↦ by
    simpa [Matrix.mul_apply] using Finset.measurable_sum Finset.univ fun k _ ↦
      (hf.eval_matrix (i := i) (j := k)).mul (hg.eval_matrix (i := k) (j := j))

/-- Spectral-calculus representation `M.pinv = (Mᴴ * M).hermitianPseudoInverse * Mᴴ` of the
canonical Moore–Penrose pseudoinverse. -/
theorem matrix_pinv_eq_hermitianPseudoInverse_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) :
    M.pinv = (Mᴴ * M).hermitianPseudoInverse * Mᴴ := by
  classical
  let G : Matrix n m ℂ := (Mᴴ * M).hermitianPseudoInverse * Mᴴ
  set T := M.toEuclideanLin
  set H := (Mᴴ * M).toEuclideanLin
  set Hp := (Mᴴ * M).hermitianPseudoInverse.toEuclideanLin
  have hH_herm : (Mᴴ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hH_eq : H = T.adjoint ∘ₗ T := by
    dsimp [H, T]; rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hMP : H.IsMoorePenroseInverse Hp :=
    Matrix.isMoorePenroseInverse_hermitianPseudoInverse hH_herm
  have hHp_symm : Hp.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_hermitianPseudoInverse _)
  have hS_mp : T.IsMoorePenroseInverse (Hp ∘ₗ T.adjoint) := by
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_, fun y₁ y₂ ↦ ?_, ?_⟩
    · set z := x - Hp (H x)
      have hHz : H z = 0 := by
        simp only [z, map_sub, hMP.apply_apply_apply x, sub_self]
      have hTz_norm : ‖T z‖ ^ 2 = 0 := by
        have h1 : (0 : ℂ) = ⟪z, H z⟫_ℂ := by rw [hHz, inner_zero_right]
        rw [hH_eq, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K] at h1
        have h2 : (‖T z‖ ^ 2 : ℂ) = 0 := by simpa using h1.symm
        exact_mod_cast h2
      have hTz : T z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hTz_norm)
      have hsub := sub_eq_zero.mp (by simpa [z, map_sub] using hTz)
      simpa [LinearMap.comp_apply, hH_eq] using hsub.symm
    · have h2 := hMP.apply_apply_apply' (T.adjoint y)
      simpa [LinearMap.comp_apply, hH_eq] using h2
    · calc ⟪T (Hp (T.adjoint y₁)), y₂⟫_ℂ
          = ⟪Hp (T.adjoint y₁), T.adjoint y₂⟫_ℂ := (LinearMap.adjoint_inner_right T _ y₂).symm
        _ = ⟪T.adjoint y₁, Hp (T.adjoint y₂)⟫_ℂ := hHp_symm _ _
        _ = starRingEnd ℂ ⟪Hp (T.adjoint y₂), T.adjoint y₁⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪T (Hp (T.adjoint y₂)), y₁⟫_ℂ := by rw [LinearMap.adjoint_inner_right]
        _ = ⟪y₁, T (Hp (T.adjoint y₂))⟫_ℂ := inner_conj_symm _ _
    · simpa [LinearMap.comp_assoc, ← hH_eq] using hMP.isSymmetric_comp'
  have hG_lin : G.toEuclideanLin = Hp ∘ₗ T.adjoint := by
    dsimp [G, Hp, T]
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hG_mp_lin : M.toEuclideanLin.IsMoorePenroseInverse G.toEuclideanLin := by
    rwa [hG_lin]
  have hG_mp : Matrix.IsMoorePenroseInverse M G := by
    refine ⟨Matrix.toEuclideanLin.injective ?_, Matrix.toEuclideanLin.injective ?_,
      Matrix.isSymmetric_toEuclideanLin_iff.mp ?_, Matrix.isSymmetric_toEuclideanLin_iff.mp ?_⟩
    · rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]
      exact hG_mp_lin.comp_comp_self
    · rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]
      exact hG_mp_lin.comp_comp_self'
    · rw [Matrix.toLpLin_mul_same]
      exact hG_mp_lin.isSymmetric_comp
    · rw [Matrix.toLpLin_mul_same]
      exact hG_mp_lin.isSymmetric_comp'
  exact hG_mp.eq_pinv.symm

/-- The Euclidean linear map of `M.pinv` equals `M.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_matrix_pinv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) :
    M.pinv.toEuclideanLin = M.toEuclideanLin.moorePenroseInverse := by
  have hmp := Matrix.isMoorePenroseInverse_pinv M
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse M.toEuclideanLin).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
      hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2)

/-- `Matrix.pinv` is Borel measurable on `Matrix m n ℂ`. -/
theorem measurable_matrix_pinv {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.pinv : Matrix m n ℂ → Matrix n m ℂ) := by
  classical
  have heq : (Matrix.pinv : Matrix m n ℂ → Matrix n m ℂ) =
      fun M : Matrix m n ℂ ↦ (Mᴴ * M).hermitianPseudoInverse * Mᴴ := by
    funext M
    exact matrix_pinv_eq_hermitianPseudoInverse_mul M
  rw [heq]
  have hm_conj : Measurable (fun M : Matrix m n ℂ ↦ Mᴴ) :=
    Matrix.measurable_iff.2 fun i j ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hm_gram : Measurable (fun M : Matrix m n ℂ ↦ Mᴴ * M) :=
    measurable_matrix_mul hm_conj measurable_id
  exact measurable_matrix_mul (Matrix.measurable_hermitianPseudoInverse.comp hm_gram) hm_conj

end MoorePenroseHelper

section LocalGlobalInner

private lemma ae_sectR_of_ae_prod_count {M ι E : Type*} [MeasurableSpace M] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] {μM : Measure M} {F G : M × ι → E}
    (h : F =ᵐ[μM.prod Measure.count] G) (i : ι) :
    ∀ᵐ s ∂μM, F (s, i) = G (s, i) := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hS_meas : MeasurableSet {s : M | (s, i) ∈ N} :=
    hN_meas.preimage (measurable_id.prodMk measurable_const)
  have hS_null : μM {s : M | (s, i) ∈ N} = 0 := by
    have hprod : (μM.prod Measure.count) ({s : M | (s, i) ∈ N} ×ˢ ({i} : Set ι)) = 0 :=
      measure_mono_null (fun ⟨s, j⟩ ⟨hs, hj⟩ ↦ by
        rw [Set.mem_singleton_iff] at hj; subst hj; exact hs) hN_null
    rw [Measure.prod_prod, Measure.count_singleton, mul_one] at hprod
    exact hprod
  rw [ae_iff]
  exact measure_mono_null (fun s hs ↦ hN_sub hs) hS_null

private lemma inner_mgSystem_eq_integral {X M H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} (g : M → Lp ℂ ∞ μX)
    (A : ι → Lp H 2 μX) (f : Lp H 2 μX) (s : M) (i : ι) :
    ⟪mgSystem g A (s, i), f⟫_ℂ =
      ∫ x : X, ⟪(A i : X → H) x, (f : X → H) x⟫_ℂ * star ((g s : X → ℂ) x) ∂μX := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [mgSystem_ae g A (s, i)] with x hx
  rw [hx, inner_smul_left, starRingEnd_apply, mul_comm]

private lemma memLp_inner_of_isContinuousBessel {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} {μM : Measure M}
    [SigmaFinite μM] {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    {A : ι → Lp H 2 μX} {B : ℝ}
    (hA : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A) B)
    (f : Lp H 2 μX) (i : ι) :
    MemLp (fun x : X ↦ ⟪(A i : X → H) x, (f : X → H) x⟫_ℂ) 2 μX := by
  cases nonempty_fintype ι
  let F : X → ℂ := fun x ↦ ⟪(A i : X → H) x, (f : X → H) x⟫_ℂ
  have hF_int : Integrable F μX := L2.integrable_inner (A i) f
  have hslice : ∀ j : ι,
      AEStronglyMeasurable (fun s : M ↦ ⟪mgSystem g A (s, j), f⟫_ℂ) μM ∧
      (∫⁻ s : M, ‖⟪mgSystem g A (s, j), f⟫_ℂ‖ₑ ^ 2 ∂μM) =
        ∫⁻ x : X, ‖⟪(A j : X → H) x, (f : X → H) x⟫_ℂ‖ₑ ^ 2 ∂μX := fun j ↦ by
    simp_rw [fun s ↦ inner_mgSystem_eq_integral g A f s j]
    exact (isParsevalDetermining_iff.1 hg) _ (L2.integrable_inner (A j) f)
  have hlin_sum : (∫⁻ p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ₑ ^ 2 ∂(μM.prod Measure.count)) =
      ∑ j : ι, ∫⁻ s : M, ‖⟪mgSystem g A (s, j), f⟫_ℂ‖ₑ ^ 2 ∂μM :=
    lintegral_prod_count fun j ↦ (hslice j).1.eNorm.pow_const 2
  have hle : (∫⁻ x : X, ‖F x‖ₑ ^ 2 ∂μX) < ∞ := by
    rw [← (hslice i).2]
    refine (Finset.single_le_sum (f := fun j ↦ ∫⁻ s : M, ‖⟪mgSystem g A (s, j), f⟫_ℂ‖ₑ ^ 2 ∂μM)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt ?_
    rw [← hlin_sum]
    exact (hA.lintegral_le f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top eNorm_lt_top))
  refine (memLp_two_iff_integrable_sq_norm hF_int.aestronglyMeasurable).2
    ⟨hF_int.aestronglyMeasurable.norm.pow 2, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using hle

/-- **Proposition 2.3** (`\label{BesselCharrecterisation}`): Global-to-local inner product formula
for the mixed frame operator `T_{E_D(A)}^* ∘ T_{E_D(A')}` of two continuous Bessel MG systems. -/
theorem prop_2_3_inner_synthesisCLM_analysisCLM {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {B B' : ℝ}
    (hA : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A) B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B')
    (f g₀ : Lp H 2 μX) :
    ⟪hA.synthesisCLM (hA'.analysisCLM f), g₀⟫_ℂ =
      ∫ x : X, ⟪localSynthesis A x (localAnalysis A' x ((f : X → H) x)),
        (g₀ : X → H) x⟫_ℂ ∂μX := by
  let F : ι → X → ℂ := fun i x ↦ ⟪(A' i : X → H) x, (f : X → H) x⟫_ℂ
  let G : ι → X → ℂ := fun i x ↦ ⟪(A i : X → H) x, (g₀ : X → H) x⟫_ℂ
  have hF_int : ∀ i, Integrable (F i) μX := fun i ↦ L2.integrable_inner (A' i) f
  have hG_int : ∀ i, Integrable (G i) μX := fun i ↦ L2.integrable_inner (A i) g₀
  have hF_mem : ∀ i, MemLp (F i) 2 μX := fun i ↦ memLp_inner_of_isContinuousBessel hg hA' f i
  have hG_mem : ∀ i, MemLp (G i) 2 μX := fun i ↦ memLp_inner_of_isContinuousBessel hg hA g₀ i
  have hF_ft : ∀ i : ι, (parsevalFourier hg ((hF_mem i).toLp (F i)) : M → ℂ) =ᵐ[μM]
      fun s ↦ (hA'.analysisCLM f : M × ι → ℂ) (s, i) := fun i ↦ by
    filter_upwards [parsevalFourier_apply_of_integrable hg (hF_int i) (hF_mem i),
      ae_sectR_of_ae_prod_count (hA'.analysisCLM_coeFn_ae f) i] with s hs1 hs2
    rw [hs1, hs2, inner_mgSystem_eq_integral]
  have hG_ft : ∀ i : ι, (parsevalFourier hg ((hG_mem i).toLp (G i)) : M → ℂ) =ᵐ[μM]
      fun s ↦ (hA.analysisCLM g₀ : M × ι → ℂ) (s, i) := fun i ↦ by
    filter_upwards [parsevalFourier_apply_of_integrable hg (hG_int i) (hG_mem i),
      ae_sectR_of_ae_prod_count (hA.analysisCLM_coeFn_ae g₀) i] with s hs1 hs2
    rw [hs1, hs2, inner_mgSystem_eq_integral]
  calc ⟪hA.synthesisCLM (hA'.analysisCLM f), g₀⟫_ℂ
      = ⟪hA'.analysisCLM f, hA.analysisCLM g₀⟫_ℂ := by
          rw [hA.synthesisCLM_def, hA.analysisCLM.adjoint_inner_left]
    _ = ∫ p : M × ι, ⟪(hA'.analysisCLM f : M × ι → ℂ) p,
          (hA.analysisCLM g₀ : M × ι → ℂ) p⟫_ℂ ∂(μM.prod Measure.count) := L2.inner_def _ _
    _ = ∑ i : ι, ∫ s : M, ⟪(hA'.analysisCLM f : M × ι → ℂ) (s, i),
          (hA.analysisCLM g₀ : M × ι → ℂ) (s, i)⟫_ℂ ∂μM :=
          integral_prod_count (L2.integrable_inner _ _)
    _ = ∑ i : ι, ∫ s : M, ⟪(parsevalFourier hg ((hF_mem i).toLp (F i)) : M → ℂ) s,
          (parsevalFourier hg ((hG_mem i).toLp (G i)) : M → ℂ) s⟫_ℂ ∂μM := by
          refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
          filter_upwards [hF_ft i, hG_ft i] with s hs1 hs2; rw [hs1, hs2]
    _ = ∑ i : ι, ⟪parsevalFourier hg ((hF_mem i).toLp (F i)),
          parsevalFourier hg ((hG_mem i).toLp (G i))⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ (L2.inner_def _ _).symm
    _ = ∑ i : ι, ⟪(hF_mem i).toLp (F i), (hG_mem i).toLp (G i)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ inner_parsevalFourier hg _ _
    _ = ∑ i : ι, ∫ x : X, ⟪F i x, G i x⟫_ℂ ∂μX := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [(hF_mem i).coeFn_toLp, (hG_mem i).coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2]
    _ = ∫ x : X, ∑ i : ι, ⟪F i x, G i x⟫_ℂ ∂μX :=
          (integral_finset_sum' Finset.univ fun i _ ↦
            ((L2.integrable_inner ((hF_mem i).toLp (F i)) ((hG_mem i).toLp (G i))).congr <| by
              filter_upwards [(hF_mem i).coeFn_toLp, (hG_mem i).coeFn_toLp] with x hx1 hx2
              rw [hx1, hx2])).symm
    _ = ∫ x : X, ⟪localSynthesis A x (localAnalysis A' x ((f : X → H) x)),
          (g₀ : X → H) x⟫_ℂ ∂μX := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [inner_localSynthesis_left, PiLp.inner_apply]
          simp only [F, G, localAnalysis_apply]

end LocalGlobalInner

section AlternateDual

/-- Pointwise equivalence between local alternate duality on `rangeFunction A x` and the Gramian
identity `G_A(x) * G_{A, A'}(x) = G_A(x)`. -/
theorem localSynthesis_localAnalysis_eq_self_iff_gramMatrix_mul_mixedGramMatrix {X H ι : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    [Fintype ι] (A A' : ι → Lp H 2 μX) (x : X) :
    (∀ u ∈ rangeFunction A x, localSynthesis A x (localAnalysis A' x u) = u) ↔
      gramMatrix A x * mixedGramMatrix A A' x = gramMatrix A x := by
  have hmul : ∀ i j : ι, (gramMatrix A x * mixedGramMatrix A A' x) i j =
      ⟪(A i : X → H) x, localSynthesis A x (localAnalysis A' x ((A j : X → H) x))⟫_ℂ := by
    intro i j
    simp only [Matrix.mul_apply, gramMatrix_apply, mixedGramMatrix_apply,
      localSynthesis_apply, localAnalysis_apply, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [hmul, h _ (generator_mem_rangeFunction A x j), gramMatrix_apply]
  · have hgen : ∀ j : ι, localSynthesis A x (localAnalysis A' x ((A j : X → H) x)) =
        (A j : X → H) x := fun j ↦ by
      set w := localSynthesis A x (localAnalysis A' x ((A j : X → H) x)) - (A j : X → H) x
      have hw_mem : w ∈ rangeFunction A x := by
        refine Submodule.sub_mem _ ?_ (generator_mem_rangeFunction A x j)
        rw [localSynthesis_apply]
        exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction A x k)
      have hw_orth : ∀ i : ι, ⟪(A i : X → H) x, w⟫_ℂ = 0 := fun i ↦ by
        have hij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) h
        rw [hmul, gramMatrix_apply] at hij
        rw [inner_sub_right, hij, sub_self]
      have hw_self : ⟪w, w⟫_ℂ = 0 := by
        have hall : ∀ u ∈ rangeFunction A x, ⟪u, w⟫_ℂ = 0 := by
          intro u hu
          rw [rangeFunction_def] at hu
          induction hu using Submodule.span_induction with
          | mem _ hx => rcases hx with ⟨i, rfl⟩; exact hw_orth i
          | zero => simp
          | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
          | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
        exact hall w hw_mem
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hw_self)
    rw [rangeFunction_def] at hu
    induction hu using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨j, rfl⟩; exact hgen j
    | zero => simp
    | add _ _ _ _ ha hb => simp [map_add, ha, hb]
    | smul _ _ _ ha => simp [map_smul, ha]

/-- **Proposition 2.4** (`\label{AlternateDual}`): Characterization of alternate MG-duals via
a.e. fiberwise alternate duality and the Gramian matrix equation
`G_A(x) * G_{A, A'}(x) = G_A(x)`. -/
theorem prop_2_4_isAlternateMGDual_tfae {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM]
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX}
    {A₀ B B' : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B') :
    [IsAlternateMGDual μM g A A',
     ∀ᵐ x ∂μX, ∀ u ∈ rangeFunction A x, localSynthesis A x (localAnalysis A' x u) = u,
     ∀ᵐ x ∂μX, gramMatrix A x * mixedGramMatrix A A' x = gramMatrix A x].TFAE := by
  tfae_have 2 ↔ 3 := eventually_congr (Eventually.of_forall
    (localSynthesis_localAnalysis_eq_self_iff_gramMatrix_mul_mixedGramMatrix A A'))
  tfae_have 2 → 1 := by
    intro hae
    rw [isAlternateMGDual_iff_of_bessel hA hA']
    intro f hf
    refine ext_inner_right ℂ fun g₀ ↦ ?_
    rw [prop_2_3_inner_synthesisCLM_analysisCLM hg hA.isContinuousBessel hA' f g₀, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae, (mem_mgSpace_iff_ae hg A f).1 hf] with x hx hfx
    rw [hx _ hfx]
  tfae_have 1 → 3 := by
    intro halt
    rw [isAlternateMGDual_iff_of_bessel hA hA'] at halt
    have hij : ∀ i j : ι, ∀ᵐ x ∂μX,
        (gramMatrix A x * mixedGramMatrix A A' x) i j = gramMatrix A x i j := fun i j ↦ by
      let lhs : X → ℂ := fun x ↦
        ⟪localSynthesis A x (localAnalysis A' x ((A j : X → H) x)), (A i : X → H) x⟫_ℂ
      let rhs : X → ℂ := fun x ↦ ⟪(A j : X → H) x, (A i : X → H) x⟫_ℂ
      have hlhs_eq : lhs = fun x ↦ ∑ k : ι,
          star (⟪(A' k : X → H) x, (A j : X → H) x⟫_ℂ) * ⟪(A k : X → H) x, (A i : X → H) x⟫_ℂ := by
        ext x
        simp only [lhs, inner_localSynthesis_left, PiLp.inner_apply, localAnalysis_apply,
          RCLike.inner_apply, starRingEnd_apply, mul_comm]
      have hlhs_int : Integrable lhs μX := by
        rw [hlhs_eq]
        exact integrable_finset_sum' Finset.univ fun k _ ↦ by
          have h1 : MemLp (fun x : X ↦ star ⟪(A' k : X → H) x, (A j : X → H) x⟫_ℂ) 2 μX :=
            (memLp_inner_of_isContinuousBessel hg hA' (A j) k).star
          have h2 : MemLp (fun x : X ↦ ⟪(A k : X → H) x, (A i : X → H) x⟫_ℂ) 2 μX :=
            memLp_inner_of_isContinuousBessel hg hA.isContinuousBessel (A i) k
          exact h2.integrable_mul h1 |>.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
      have hrhs_int : Integrable rhs μX := L2.integrable_inner (A j) (A i)
      have hae_eq : lhs =ᵐ[μX] rhs := by
        refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
          (fun _ _ _ ↦ hlhs_int.integrableOn) (fun _ _ _ ↦ hrhs_int.integrableOn)
          fun S hS _ ↦ ?_
        have hmem_S : MemLp (S.indicator (A j : X → H)) 2 μX :=
          (Lp.memLp (A j)).of_le_mul ((Lp.aestronglyMeasurable (A j)).indicator hS)
            (Eventually.of_forall fun x ↦ by
              rw [one_mul]; by_cases hx : x ∈ S <;> simp [hx])
        let fS := hmem_S.toLp (S.indicator (A j : X → H))
        have hfS_mg : fS ∈ mgSpace g A := by
          rw [mem_mgSpace_iff_ae hg A fS]
          filter_upwards [hmem_S.coeFn_toLp] with x hx
          rw [hx]; by_cases hxS : x ∈ S
          · rw [Set.indicator_of_mem hxS]; exact generator_mem_rangeFunction A x j
          · rw [Set.indicator_of_notMem hxS]; exact Submodule.zero_mem _
        have heq := congrArg (fun u ↦ ⟪u, A i⟫_ℂ) (halt fS hfS_mg)
        rw [prop_2_3_inner_synthesisCLM_analysisCLM hg hA.isContinuousBessel hA' fS (A i),
          L2.inner_def] at heq
        rw [← integral_indicator hS, ← integral_indicator hS]
        have heq1 : (fun x : X ↦ ⟪localSynthesis A x (localAnalysis A' x ((fS : X → H) x)),
              (A i : X → H) x⟫_ℂ) =ᵐ[μX] S.indicator lhs := by
          filter_upwards [hmem_S.coeFn_toLp] with x hx
          rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS, lhs]
        have heq3 : (fun x : X ↦ ⟪(fS : X → H) x, (A i : X → H) x⟫_ℂ) =ᵐ[μX] S.indicator rhs := by
          filter_upwards [hmem_S.coeFn_toLp] with x hx
          rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS, rhs]
        rw [← integral_congr_ae heq1, ← integral_congr_ae heq3]; exact heq
      filter_upwards [hae_eq] with x hx
      have hconj := congrArg (starRingEnd ℂ) hx
      simp only [lhs, rhs, inner_conj_symm] at hconj
      rw [Matrix.mul_apply]
      simp only [gramMatrix_apply, mixedGramMatrix_apply]
      rw [← hconj, localSynthesis_apply, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [localAnalysis_apply, inner_smul_right, mul_comm]
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hij i j] with x hx
    exact Matrix.ext fun i j ↦ hx i j
  tfae_finish

end AlternateDual

section ObliqueDual

/-- Rank of the mixed Gramian matrix equals the dimension of the range of the restricted
orthogonal projection `P_{J_{A'}(x)|_{J_A(x)}}`. -/
theorem rank_mixedGramMatrix_eq_finrank_range_restrictedOrthogonalProj {X H ι κ : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    [Fintype ι] [Finite κ] (A : ι → Lp H 2 μX) (A' : κ → Lp H 2 μX) (x : X) :
    (mixedGramMatrix A A' x).rank = Module.finrank ℂ
      (LinearMap.range (Submodule.restrictedOrthogonalProj
        (rangeFunction A x) (rangeFunction A' x)).toLinearMap) := by
  classical
  cases nonempty_fintype κ
  let V := rangeFunction A x
  let W := rangeFunction A' x
  let S_V : EuclideanSpace ℂ ι →ₗ[ℂ] V :=
    (localSynthesis A x).toLinearMap.codRestrict V fun c ↦ by
      rw [localSynthesis_toLinearMap, TauCeti.synthesisMap_apply]
      exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction A x i)
  have hSV_surj : LinearMap.range S_V = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨v, hv⟩
    have hv_range : v ∈ LinearMap.range (localSynthesis A x).toLinearMap := by
      rw [localSynthesis_toLinearMap, TauCeti.range_synthesisMap, ← rangeFunction_def]
      exact hv
    obtain ⟨c, hc⟩ := hv_range
    exact ⟨c, Subtype.ext hc⟩
  let P : V →ₗ[ℂ] W := (Submodule.restrictedOrthogonalProj V W).toLinearMap
  let T_W : W →ₗ[ℂ] EuclideanSpace ℂ κ := (localAnalysis A' x).toLinearMap.comp W.subtype
  have hTW_inj : Function.Injective T_W := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, hw⟩ hw0
    have hw_orth : w ∈ Wᗮ := by
      dsimp [W]
      rw [rangeFunction_def, Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hi =>
        rcases hi with ⟨i, rfl⟩
        have h0 := congrArg (fun c : EuclideanSpace ℂ κ ↦ c i) hw0
        simpa [T_W, localAnalysis_apply] using h0
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
    exact Subtype.ext (inner_self_eq_zero.mp ((W.mem_orthogonal w).1 hw_orth w hw))
  have hcomp : (mixedGramOp A A' x).toLinearMap = T_W ∘ₗ P ∘ₗ S_V := by
    ext c i
    change ((mixedGramOp A A' x) c) i = T_W (P (S_V c)) i
    have hmem : (A' i : X → H) x ∈ W := generator_mem_rangeFunction A' x i
    simp only [mixedGramOp_def, ContinuousLinearMap.comp_apply, localAnalysis_apply, T_W,
      LinearMap.comp_apply, Submodule.coe_subtype, P, ContinuousLinearMap.coe_coe,
      Submodule.coe_restrictedOrthogonalProj_apply, S_V, LinearMap.codRestrict_apply]
    rw [← Submodule.inner_starProjection_left_eq_right W,
      Submodule.starProjection_eq_self_iff.2 hmem]
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, ← mixedGramOp_eq_toEuclideanLin, hcomp,
    LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hSV_surj]
  have hrange : P.range.map T_W = (T_W.comp P.range.subtype).range := by ext y; simp
  rw [hrange]
  exact LinearMap.finrank_range_of_inj (hTW_inj.comp Subtype.val_injective)

/-- Bijectivity of `restrictedOrthogonalProj (rangeFunction A x) (rangeFunction A' x)` holds if
and only if `rank G_{A, A'}(x) = dim J_A(x) = dim J_{A'}(x)`. -/
theorem bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix {X H ι κ : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    [Fintype ι] [Finite κ] (A : ι → Lp H 2 μX) (A' : κ → Lp H 2 μX) (x : X) :
    Function.Bijective
        (Submodule.restrictedOrthogonalProj (rangeFunction A x) (rangeFunction A' x)) ↔
      (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
        Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x) := by
  cases nonempty_fintype κ
  let V := rangeFunction A x
  let W := rangeFunction A' x
  let P := Submodule.restrictedOrthogonalProj V W
  have hrank := rank_mixedGramMatrix_eq_finrank_range_restrictedOrthogonalProj A A' x
  refine ⟨fun hbij ↦ ?_, fun ⟨hr1, hr2⟩ ↦ ?_⟩
  · have htop : LinearMap.range P.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hbij.2
    have hdim : Module.finrank ℂ V = Module.finrank ℂ W :=
      (LinearEquiv.ofBijective P.toLinearMap hbij).finrank_eq
    rw [hrank, htop, finrank_top]
    exact ⟨hdim.symm, hdim⟩
  · have htop : LinearMap.range P.toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrank.symm.trans (hr1.trans hr2))
    have hsurj : Function.Surjective P := LinearMap.range_eq_top.1 htop
    have hinj : Function.Injective P :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr2).2 hsurj
    exact ⟨hinj, hsurj⟩

/-- **Proposition 2.5** (`\label{Oblique-Dual}`): If `E_D(A)` and `E_D(A')` are frames for
`S_D(A)` and `S_D(A')`, `E_D(A')` is an alternate MG-dual for `E_D(A)`, and
`rank G_{A, A'}(x) = dim J_A(x) = dim J_{A'}(x)` a.e., then `E_D(A')` is an oblique MG-dual for
`E_D(A)`. -/
theorem prop_2_5_isObliqueMGDual {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X} {μM : Measure M}
    [SigmaFinite μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {A₀ B A₀' B' : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A') (mgSpace g A') A₀' B')
    (halt : IsAlternateMGDual μM g A A')
    (hrank : ∀ᵐ x ∂μX, (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x)) :
    IsObliqueMGDual μM g A A' := by
  rw [isObliqueMGDual_iff]
  refine ⟨halt, ?_⟩
  have halt_ae : ∀ᵐ x ∂μX,
      ∀ v ∈ rangeFunction A x, localSynthesis A x (localAnalysis A' x v) = v :=
    ((prop_2_4_isAlternateMGDual_tfae hg hA hA'.isContinuousBessel).out 1 2).1 halt
  refine ((prop_2_4_isAlternateMGDual_tfae hg hA' hA.isContinuousBessel).out 1 2).2 ?_
  filter_upwards [halt_ae, hrank] with x hx_alt hx_rank w hw
  have hbij := (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).2 hx_rank
  let V := rangeFunction A x
  let W := rangeFunction A' x
  set z : H := localSynthesis A' x (localAnalysis A x w) - w
  have hz_mem : z ∈ W := by
    refine Submodule.sub_mem _ ?_ hw
    rw [localSynthesis_apply]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction A' x i)
  obtain ⟨v, hv⟩ := hbij.2 ⟨z, hz_mem⟩
  have hv_proj : W.starProjection (v : H) = z := by
    have h1 := congrArg Subtype.val hv
    rwa [Submodule.coe_restrictedOrthogonalProj_apply] at h1
  have hz_self : ⟪z, z⟫_ℂ = 0 := by
    calc ⟪z, z⟫_ℂ
        = ⟪W.starProjection (v : H), z⟫_ℂ := by rw [hv_proj]
      _ = ⟪(v : H), z⟫_ℂ := by
          rw [W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hz_mem]
      _ = ⟪(v : H), localSynthesis A' x (localAnalysis A x w)⟫_ℂ - ⟪(v : H), w⟫_ℂ :=
          inner_sub_right _ _ _
      _ = ⟪localAnalysis A' x (v : H), localAnalysis A x w⟫_ℂ - ⟪(v : H), w⟫_ℂ := by
          rw [← inner_conj_symm _ (localSynthesis A' x _), inner_localSynthesis_left,
            inner_conj_symm]
      _ = ⟪localSynthesis A x (localAnalysis A' x (v : H)), w⟫_ℂ - ⟪(v : H), w⟫_ℂ := by
          rw [inner_localSynthesis_left]
      _ = ⟪(v : H), w⟫_ℂ - ⟪(v : H), w⟫_ℂ := by rw [hx_alt (v : H) v.2]
      _ = 0 := sub_self _
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz_self)

end ObliqueDual

section ObliqueDecomposition

private lemma posSemidef_gramMatrix {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Finite ι] (A : ι → Lp H 2 μX) (x : X) :
    (gramMatrix A x).PosSemidef := by
  have h : gramMatrix A x = Matrix.gram ℂ fun i ↦ (A i : X → H) x :=
    Matrix.ext fun i j ↦ by simp [Matrix.gram]
  rw [h]; exact Matrix.posSemidef_gram ℂ fun i ↦ (A i : X → H) x

private lemma isSymmetric_sqrt_gramMatrix {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) :
    (CFC.sqrt (gramMatrix A x)).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (gramMatrix A x))).isHermitian

private lemma norm_sqrt_gramMatrix_eq_norm_localSynthesis {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) (c : EuclideanSpace ℂ ι) :
    ‖(CFC.sqrt (gramMatrix A x)).toEuclideanLin c‖ = ‖localSynthesis A x c‖ := by
  set M := (CFC.sqrt (gramMatrix A x)).toEuclideanLin
  have hS_mul : CFC.sqrt (gramMatrix A x) * CFC.sqrt (gramMatrix A x) = gramMatrix A x :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_gramMatrix A x).nonneg
  have hsq : ‖M c‖ ^ 2 = ‖localSynthesis A x c‖ ^ 2 := by
    have h1 : (‖M c‖ ^ 2 : ℂ) = (‖localSynthesis A x c‖ ^ 2 : ℂ) := by
      calc (‖M c‖ ^ 2 : ℂ) = ⟪M c, M c⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M c)).symm
        _ = ⟪c, M (M c)⟫_ℂ := isSymmetric_sqrt_gramMatrix A x c (M c)
        _ = ⟪c, (gramOp A x).toLinearMap c⟫_ℂ := by
            rw [gramOp_eq_toEuclideanLin, ← hS_mul, Matrix.toLpLin_mul_same]; rfl
        _ = ⟪localSynthesis A x c, localSynthesis A x c⟫_ℂ := by
            rw [gramOp_def]
            change ⟪c, localAnalysis A x (localSynthesis A x c)⟫_ℂ = _
            exact (inner_localSynthesis_left A x c _).symm
        _ = (‖localSynthesis A x c‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
    exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def sqrtRangeSelfEquiv {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) :
    LinearMap.range (CFC.sqrt (gramMatrix A x)).toEuclideanLin ≃ₗ[ℂ]
      LinearMap.range (CFC.sqrt (gramMatrix A x)).toEuclideanLin :=
  let M := (CFC.sqrt (gramMatrix A x)).toEuclideanLin
  let R : M.range →ₗ[ℂ] M.range := M.restrict fun y _ ↦ LinearMap.mem_range_self M y
  LinearEquiv.ofInjectiveEndo R (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, c, rfl⟩ hy
    have h0 : M (M c) = 0 := congrArg Subtype.val hy
    have hnorm : ‖M c‖ ^ 2 = 0 := by
      have h1 : (‖M c‖ ^ 2 : ℂ) = 0 := by
        calc (‖M c‖ ^ 2 : ℂ) = ⟪M c, M c⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M c)).symm
          _ = ⟪c, M (M c)⟫_ℂ := isSymmetric_sqrt_gramMatrix A x c (M c)
          _ = 0 := by rw [h0, inner_zero_right]
      exact_mod_cast h1
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))

private lemma sqrtRangeSelfEquiv_apply {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) (y : LinearMap.range (CFC.sqrt (gramMatrix A x)).toEuclideanLin) :
    (sqrtRangeSelfEquiv A x y : EuclideanSpace ℂ ι) =
      (CFC.sqrt (gramMatrix A x)).toEuclideanLin (y : EuclideanSpace ℂ ι) := rfl

private lemma sqrt_gramMatrix_orth_proj {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) (c : EuclideanSpace ℂ ι) :
    (sqrtRangeSelfEquiv A x
        ((LinearMap.range (CFC.sqrt (gramMatrix A x)).toEuclideanLin).orthogonalProjectionOnto
          c) : EuclideanSpace ℂ ι) =
      (CFC.sqrt (gramMatrix A x)).toEuclideanLin c := by
  set M := (CFC.sqrt (gramMatrix A x)).toEuclideanLin
  set E := LinearMap.range M
  let q := E.orthogonalProjectionOnto c
  have hz_orth : c - (q : EuclideanSpace ℂ ι) ∈ Eᗮ := by
    rw [E.coe_orthogonalProjectionOnto_apply]
    exact Submodule.sub_starProjection_mem_orthogonal c
  have hMz0 : M (c - (q : EuclideanSpace ℂ ι)) = 0 := by
    have hmem : M (c - (q : EuclideanSpace ℂ ι)) ∈ E := ⟨_, rfl⟩
    have hperp : M (c - (q : EuclideanSpace ℂ ι)) ∈ Eᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro u ⟨d, rfl⟩
      rw [(isSymmetric_sqrt_gramMatrix A x (M d) (c - (q : EuclideanSpace ℂ ι))).symm]
      exact (E.mem_orthogonal _).1 hz_orth _ ⟨M d, rfl⟩
    exact inner_self_eq_zero.mp ((E.mem_orthogonal _).1 hperp _ hmem)
  rw [sqrtRangeSelfEquiv_apply]
  change M (q : EuclideanSpace ℂ ι) = M c
  rw [map_sub, sub_eq_zero] at hMz0
  exact hMz0.symm

private def sqrtRangeIso {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) :
    LinearMap.range (CFC.sqrt (gramMatrix A x)).toEuclideanLin ≃ₗᵢ[ℂ] rangeFunction A x :=
  let M := (CFC.sqrt (gramMatrix A x)).toEuclideanLin
  let e := sqrtRangeSelfEquiv A x
  let φ : M.range →ₗᵢ[ℂ] rangeFunction A x :=
    { toFun := fun y ↦ ⟨localSynthesis A x (e.symm y : EuclideanSpace ℂ ι), by
        rw [rangeFunction_def, ← TauCeti.range_synthesisMap, ← localSynthesis_toLinearMap]
        exact LinearMap.mem_range_self _ _⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r y ↦ Subtype.ext (by simp [map_smul])
      norm_map' := fun y ↦ by
        change ‖localSynthesis A x (e.symm y : EuclideanSpace ℂ ι)‖ = ‖(y : EuclideanSpace ℂ ι)‖
        rw [← norm_sqrt_gramMatrix_eq_norm_localSynthesis]
        have hy : M (e.symm y : EuclideanSpace ℂ ι) = (y : EuclideanSpace ℂ ι) := by
          rw [← sqrtRangeSelfEquiv_apply A x (e.symm y)]
          exact congrArg Subtype.val (e.apply_symm_apply y)
        rw [hy] }
  LinearIsometryEquiv.ofSurjective φ (fun ⟨v, hv⟩ ↦ by
    have hv_range : v ∈ LinearMap.range (localSynthesis A x).toLinearMap := by
      rw [localSynthesis_toLinearMap, TauCeti.range_synthesisMap, ← rangeFunction_def]; exact hv
    obtain ⟨c, hc⟩ := hv_range
    refine ⟨⟨M c, c, rfl⟩, Subtype.ext ?_⟩
    set c' := (e.symm ⟨M c, c, rfl⟩ : EuclideanSpace ℂ ι)
    have hMc' : M c' = M c := by
      rw [← sqrtRangeSelfEquiv_apply A x (e.symm ⟨M c, c, rfl⟩)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨M c, c, rfl⟩)
    have hdiff0 : localSynthesis A x (c' - c) = 0 := by
      rw [← norm_eq_zero, ← norm_sqrt_gramMatrix_eq_norm_localSynthesis, map_sub, hMc', sub_self,
        norm_zero]
    rw [map_sub, sub_eq_zero] at hdiff0
    exact hdiff0.trans hc)

private lemma sqrtRangeIso_apply_sqrt {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) (c : EuclideanSpace ℂ ι) :
    ((sqrtRangeIso A x ⟨(CFC.sqrt (gramMatrix A x)).toEuclideanLin c, c, rfl⟩ :
      rangeFunction A x) : H) = localSynthesis A x c := by
  set M := (CFC.sqrt (gramMatrix A x)).toEuclideanLin
  set e := sqrtRangeSelfEquiv A x
  set c' := (e.symm ⟨M c, c, rfl⟩ : EuclideanSpace ℂ ι)
  have hMc' : M c' = M c := by
    rw [← sqrtRangeSelfEquiv_apply A x (e.symm ⟨M c, c, rfl⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨M c, c, rfl⟩)
  have hdiff0 : localSynthesis A x (c' - c) = 0 := by
    rw [← norm_eq_zero, ← norm_sqrt_gramMatrix_eq_norm_localSynthesis, map_sub, hMc', sub_self,
      norm_zero]
  rw [map_sub, sub_eq_zero] at hdiff0
  exact hdiff0

private lemma localAnalysis_sqrtRangeIso {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A : ι → Lp H 2 μX) (x : X) (y : LinearMap.range (CFC.sqrt (gramMatrix A x)).toEuclideanLin) :
    localAnalysis A x ((sqrtRangeIso A x y : rangeFunction A x) : H) =
      (CFC.sqrt (gramMatrix A x)).toEuclideanLin (y : EuclideanSpace ℂ ι) := by
  rcases y with ⟨_, c, rfl⟩
  rw [sqrtRangeIso_apply_sqrt A x c]
  have hop : localAnalysis A x (localSynthesis A x c) = (gramOp A x).toLinearMap c := by
    rw [← ContinuousLinearMap.comp_apply, ← gramOp_def]; rfl
  rw [hop, gramOp_eq_toEuclideanLin]
  conv_lhs =>
    rw [← CFC.sqrt_mul_sqrt_self _ (posSemidef_gramMatrix A x).nonneg, Matrix.toLpLin_mul_same]
  rfl

/-- Exact basis-free operator norm formula (`\label{ObliqueDecomp}`): when
`rank G_{A, A'}(x) = dim J_A(x) = dim J_{A'}(x)` and `J_A(x) ≠ ⊥`,
`‖G_A(x)^{1/2} G_{A, A'}(x)^† G_{A'}(x)^{1/2}‖ = R(J_A(x), J_{A'}(x))⁻¹`. -/
theorem norm_sqrt_gram_comp_moorePenrose_mixedGram_comp_sqrt_gram {X H ι κ : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : ι → Lp H 2 μX)
    (A' : κ → Lp H 2 μX) (x : X)
    (hrank : (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x))
    (hne : rangeFunction A x ≠ ⊥) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A x))).comp
        (((mixedGramOp A A' x).toLinearMap.moorePenroseInverse.toContinuousLinearMap).comp
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A' x))))‖ =
      ((rangeFunction A x).infCosineAngle (rangeFunction A' x))⁻¹ := by
  classical
  let V := rangeFunction A x
  let W := rangeFunction A' x
  have hbij := (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).2 hrank
  obtain ⟨hVW, hWV⟩ := (Submodule.bijective_restrictedOrthogonalProj_iff V W).1 hbij
  let P : V ≃L[ℂ] W := Submodule.restrictedOrthogonalProjEquiv hVW hWV
  let MA := (CFC.sqrt (gramMatrix A x)).toEuclideanLin
  let MA' := (CFC.sqrt (gramMatrix A' x)).toEuclideanLin
  let EA := LinearMap.range MA
  let EA' := LinearMap.range MA'
  let eA := sqrtRangeSelfEquiv A x
  let eA' := sqrtRangeSelfEquiv A' x
  let UA := sqrtRangeIso A x
  let UA' := sqrtRangeIso A' x
  let Φ : EA ≃ₗ[ℂ] EA' :=
    UA.toLinearEquiv.trans (P.toLinearEquiv.trans UA'.symm.toLinearEquiv)
  let QA : EuclideanSpace ℂ ι →ₗ[ℂ] EA := EA.orthogonalProjectionOnto.toLinearMap
  let QA' : EuclideanSpace ℂ κ →ₗ[ℂ] EA' := EA'.orthogonalProjectionOnto.toLinearMap
  let G : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ := (mixedGramOp A A' x).toLinearMap
  have hG_eq : G = EA'.subtype ∘ₗ eA'.toLinearMap ∘ₗ Φ.toLinearMap ∘ₗ eA.toLinearMap ∘ₗ QA := by
    ext c i
    have hGc : (G c).ofLp i = (localAnalysis A' x (localSynthesis A x c)).ofLp i := by
      dsimp [G]; rw [mixedGramOp_def]; rfl
    rw [hGc]
    have hQA_c : (eA (QA c) : EuclideanSpace ℂ ι) = MA c := sqrt_gramMatrix_orth_proj A x c
    have hUA_c : ((UA (eA (QA c)) : V) : H) = localSynthesis A x c := by
      have he : eA (QA c) = ⟨MA c, c, rfl⟩ := Subtype.ext hQA_c
      rw [he, sqrtRangeIso_apply_sqrt]
    have h_ana : localAnalysis A' x (localSynthesis A x c) =
        localAnalysis A' x ((P (UA (eA (QA c))) : W) : H) := by
      ext k
      rw [localAnalysis_apply, localAnalysis_apply,
        Submodule.coe_restrictedOrthogonalProjEquiv_apply, ← hUA_c,
        ← Submodule.inner_starProjection_left_eq_right W,
        Submodule.starProjection_eq_self_iff.2 (generator_mem_rangeFunction A' x k)]
    rw [h_ana]
    have hP_eq : ((P (UA (eA (QA c))) : W) : H) =
        ((UA' (UA'.symm (P (UA (eA (QA c))))) : W) : H) := by simp
    rw [hP_eq, localAnalysis_sqrtRangeIso]
    rfl
  let S : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι :=
    EA.subtype ∘ₗ eA.symm.toLinearMap ∘ₗ Φ.symm.toLinearMap ∘ₗ eA'.symm.toLinearMap ∘ₗ QA'
  have hQA_val : ∀ y : EA, QA (y : EuclideanSpace ℂ ι) = y := fun ⟨y, hy⟩ ↦ by
    apply Subtype.ext
    change ((EA.orthogonalProjectionOnto y : EA) : EuclideanSpace ℂ ι) = y
    rw [EA.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hy]
  have hQA'_val : ∀ y : EA', QA' (y : EuclideanSpace ℂ κ) = y := fun ⟨y, hy⟩ ↦ by
    apply Subtype.ext
    change ((EA'.orthogonalProjectionOnto y : EA') : EuclideanSpace ℂ κ) = y
    rw [EA'.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hy]
  have hGS : G ∘ₗ S = EA'.subtype ∘ₗ QA' := by
    rw [hG_eq]; ext d i
    simp [S, hQA_val]
  have hSG : S ∘ₗ G = EA.subtype ∘ₗ QA := by
    rw [hG_eq]; ext c i
    simp [S, hQA'_val]
  have hMP : G.IsMoorePenroseInverse S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext c i
      have h1 : (G (S (G c))) = G c := by
        calc (G (S (G c))) = (G ∘ₗ S) (G c) := rfl
          _ = (EA'.subtype ∘ₗ QA') (G c) := LinearMap.congr_fun hGS (G c)
          _ = G c := by
              rw [hG_eq]; simp [hQA'_val]
      exact congrArg (fun x : EuclideanSpace ℂ κ ↦ x.ofLp i) h1
    · ext d i
      have h1 : (S (G (S d))) = S d := by
        calc (S (G (S d))) = (S ∘ₗ G) (S d) := rfl
          _ = (EA.subtype ∘ₗ QA) (S d) := LinearMap.congr_fun hSG (S d)
          _ = S d := by simp [S, hQA_val]
      exact congrArg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp i) h1
    · rw [hGS]
      intro u v
      change ⟪((EA'.orthogonalProjectionOnto u : EA') : EuclideanSpace ℂ κ), v⟫_ℂ =
        ⟪u, ((EA'.orthogonalProjectionOnto v : EA') : EuclideanSpace ℂ κ)⟫_ℂ
      simp only [EA'.coe_orthogonalProjectionOnto_apply, EA'.inner_starProjection_left_eq_right]
    · rw [hSG]
      intro u v
      change ⟪((EA.orthogonalProjectionOnto u : EA) : EuclideanSpace ℂ ι), v⟫_ℂ =
        ⟪u, ((EA.orthogonalProjectionOnto v : EA) : EuclideanSpace ℂ ι)⟫_ℂ
      simp only [EA.coe_orthogonalProjectionOnto_apply, EA.inner_starProjection_left_eq_right]
  have hS_eq : G.moorePenroseInverse = S :=
    ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse G).mp hMP).symm
  let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A x))).comp
    ((G.moorePenroseInverse.toContinuousLinearMap).comp
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A' x))))
  have hT_apply : ∀ d : EuclideanSpace ℂ κ,
      T d = (UA.symm (P.symm (UA' (QA' d))) : EuclideanSpace ℂ ι) := fun d ↦ by
    change MA (G.moorePenroseInverse (MA' d)) = _
    rw [hS_eq]
    have hQA'_MA' : QA' (MA' d) = eA' (QA' d) := by
      apply Subtype.ext
      rw [← sqrt_gramMatrix_orth_proj A' x d]
      change (EA'.orthogonalProjectionOnto (eA' (QA' d) : EuclideanSpace ℂ κ) :
        EuclideanSpace ℂ κ) = _
      rw [EA'.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.2 (eA' (QA' d)).2]
    change MA ((eA.symm (Φ.symm (eA'.symm (QA' (MA' d)))) : EA) : EuclideanSpace ℂ ι) = _
    rw [hQA'_MA', eA'.symm_apply_apply, ← sqrtRangeSelfEquiv_apply A x, eA.apply_symm_apply]
    rfl
  have hnorm_T : ‖T‖ = ‖(P.symm : W →L[ℂ] V)‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun d ↦ ?_
      rw [hT_apply d]
      change ‖(UA.symm (P.symm (UA' (QA' d))) : EA)‖ ≤ _
      rw [UA.symm.norm_map]
      refine ((P.symm : W →L[ℂ] V).le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [UA'.norm_map]
      change ‖((EA'.orthogonalProjectionOnto d : EA') : EuclideanSpace ℂ κ)‖ ≤ ‖d‖
      rw [EA'.coe_orthogonalProjectionOnto_apply]
      exact EA'.norm_starProjection_apply_le d
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      let d : EuclideanSpace ℂ κ := (UA'.symm w : EuclideanSpace ℂ κ)
      have hd_norm : ‖d‖ = ‖w‖ := by
        change ‖UA'.symm w‖ = ‖w‖; exact UA'.symm.norm_map w
      have hQA'_d : QA' d = UA'.symm w := Subtype.ext <| by
        change ((EA'.orthogonalProjectionOnto d : EA') : EuclideanSpace ℂ κ) = d
        rw [EA'.coe_orthogonalProjectionOnto_apply,
          Submodule.starProjection_eq_self_iff.2 (UA'.symm w).2]
      have hTd : ‖T d‖ = ‖P.symm w‖ := by
        rw [hT_apply d, hQA'_d, UA'.apply_symm_apply]
        change ‖(UA.symm (P.symm w) : EA)‖ = ‖P.symm w‖
        exact UA.symm.norm_map (P.symm w)
      change ‖P.symm w‖ ≤ ‖T‖ * ‖w‖
      rw [← hTd, ← hd_norm]
      exact T.le_opNorm d
  rw [hnorm_T,
    Submodule.infCosineAngle_eq_inv_norm_restrictedOrthogonalProjEquiv_symm V W hne hVW hWV,
    inv_inv]

private lemma toEuclideanCLM_matrix_pinv_mixedGram {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A A' : ι → Lp H 2 μX) (x : X) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv =
      (mixedGramOp A A' x).toLinearMap.moorePenroseInverse.toContinuousLinearMap := by
  ext c i
  change (((mixedGramMatrix A A' x).pinv).toEuclideanLin c) i = _
  rw [toEuclideanLin_matrix_pinv, ← mixedGramOp_eq_toEuclideanLin]
  rfl

/-- **Proposition 2.6** (`\label{ObliqueDecomp}`): Four-way equivalence between the a.e. rank +
uniformly bounded `‖G_A(x)^{1/2} G_{A, A'}(x)^† G_{A'}(x)^{1/2}‖` condition, the two oblique
direct-sum decompositions of `Lp H 2 μX`, and positivity of both infimum cosine angles. -/
theorem prop_2_6_obliqueDecomp_tfae {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} [SigmaFinite μX] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) [Fintype ι] [DecidableEq ι] (A A' : ι → Lp H 2 μX) :
    [(∀ᵐ x ∂μX, (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
        Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x)) ∧
      ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A x))).comp
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv).comp
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A' x))))‖ ≤ C,
     (mgSpace g A) ⊔ (mgSpace g A')ᗮ = ⊤ ∧ Disjoint (mgSpace g A) (mgSpace g A')ᗮ,
     (mgSpace g A') ⊔ (mgSpace g A)ᗮ = ⊤ ∧ Disjoint (mgSpace g A') (mgSpace g A)ᗮ,
     0 < (mgSpace g A).infCosineAngle (mgSpace g A') ∧
       0 < (mgSpace g A').infCosineAngle (mgSpace g A)].TFAE := by
  have hSub := Submodule.infCosineAngle_pos_and_pos_tfae (mgSpace g A) (mgSpace g A')
  tfae_have 4 ↔ 2 := hSub.out 1 2
  tfae_have 4 ↔ 3 := hSub.out 1 3
  tfae_have 4 → 1 := by
    rintro ⟨h12, h21⟩
    obtain ⟨δ₁, hδ₁, hae₁⟩ := (infCosineAngle_mgSpace_pos_iff hg A A').1 h12
    obtain ⟨δ₂, hδ₂, hae₂⟩ := (infCosineAngle_mgSpace_pos_iff hg A' A).1 h21
    have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    refine ⟨?_, (min δ₁ δ₂)⁻¹, inv_pos.mpr hδ, ?_⟩
    · filter_upwards [hae₁, hae₂] with x hx₁ hx₂
      have hpos₁ : 0 < (rangeFunction A x).infCosineAngle (rangeFunction A' x) := hδ₁.trans_le hx₁
      have hpos₂ : 0 < (rangeFunction A' x).infCosineAngle (rangeFunction A x) := hδ₂.trans_le hx₂
      exact (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).1
        ((Submodule.bijective_restrictedOrthogonalProj_iff _ _).2 ⟨hpos₁, hpos₂⟩)
    · filter_upwards [hae₁, hae₂] with x hx₁ hx₂ hxsupp
      have hpos₁ : 0 < (rangeFunction A x).infCosineAngle (rangeFunction A' x) := hδ₁.trans_le hx₁
      have hpos₂ : 0 < (rangeFunction A' x).infCosineAngle (rangeFunction A x) := hδ₂.trans_le hx₂
      have hrank := (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).1
        ((Submodule.bijective_restrictedOrthogonalProj_iff _ _).2 ⟨hpos₁, hpos₂⟩)
      rw [toEuclideanCLM_matrix_pinv_mixedGram,
        norm_sqrt_gram_comp_moorePenrose_mixedGram_comp_sqrt_gram A A' x hrank
          ((mem_mgSupport_iff A x).mp hxsupp)]
      exact inv_anti₀ hδ ((min_le_left δ₁ δ₂).trans hx₁)
  tfae_have 1 → 4 := by
    rintro ⟨hrank, C, hC, hbound⟩
    have hae_pos : ∀ᵐ x ∂μX,
        0 < (rangeFunction A x).infCosineAngle (rangeFunction A' x) ∧
          0 < (rangeFunction A' x).infCosineAngle (rangeFunction A x) := by
      filter_upwards [hrank] with x hx
      exact (Submodule.bijective_restrictedOrthogonalProj_iff _ _).1
        ((bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).2 hx)
    have hδ : 0 < min C⁻¹ 1 := lt_min (inv_pos.mpr hC) zero_lt_one
    have hlow₁ : ∀ᵐ x ∂μX,
        min C⁻¹ 1 ≤ (rangeFunction A x).infCosineAngle (rangeFunction A' x) := by
      filter_upwards [hrank, hbound, hae_pos] with x hrx hbx ⟨hpos₁, _⟩
      by_cases hsupp : x ∈ mgSupport A
      · have hnorm_le := hbx hsupp
        rw [toEuclideanCLM_matrix_pinv_mixedGram,
          norm_sqrt_gram_comp_moorePenrose_mixedGram_comp_sqrt_gram A A' x hrx
            ((mem_mgSupport_iff A x).mp hsupp)] at hnorm_le
        have hC_le : C⁻¹ ≤ (rangeFunction A x).infCosineAngle (rangeFunction A' x) := by
          rw [← inv_inv ((rangeFunction A x).infCosineAngle (rangeFunction A' x))]
          exact inv_anti₀ (inv_pos.mpr hpos₁) hnorm_le
        exact (min_le_left _ _).trans hC_le
      · rw [mem_mgSupport_iff, not_not] at hsupp
        rw [hsupp, Submodule.infCosineAngle_bot_left]
        exact min_le_right _ _
    have hlow₂ : ∀ᵐ x ∂μX,
        min C⁻¹ 1 ≤ (rangeFunction A' x).infCosineAngle (rangeFunction A x) := by
      filter_upwards [hlow₁, hae_pos] with x hx ⟨hpos₁, hpos₂⟩
      rwa [← Submodule.infCosineAngle_comm_of_pos _ _ hpos₁ hpos₂]
    exact ⟨(infCosineAngle_mgSpace_pos_iff hg A A').2 ⟨min C⁻¹ 1, hδ, hlow₁⟩,
      (infCosineAngle_mgSpace_pos_iff hg A' A).2 ⟨min C⁻¹ 1, hδ, hlow₂⟩⟩
  tfae_finish

end ObliqueDecomposition

end Papers.arxiv_2301_07448

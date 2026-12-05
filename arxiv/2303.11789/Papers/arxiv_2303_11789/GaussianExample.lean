module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_11789.RKHS

import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation

/-!
# Section 5 Gaussian RKHS Graph and Non-Vacuity Witness (`arXiv:2303.11789v12`, Section 5)

This module formalizes the Section 5 10-node weighted communication graph (`L1326`) and constructs
a joint infinite-dimensional Gaussian RKHS non-vacuity witness on `[-2, 4]` (`L1326–1399`)
simultaneously satisfying every hypothesis and conclusion of `theorem_rkhsdingli`,
`corollary_vnlllleleeemmem`, and `corollary_rkhsdinglijjjjj`:

- `Papers.arxiv_2303_11789.sec5Adj`, `sec5Adj_apply`, `isWeightedAdjMatrix_sec5Adj`,
  `connected_supportGraph_sec5Adj`: Section 5 10-node symmetric weighted adjacency matrix and
  connectivity proof.
- `Papers.arxiv_2303_11789.sec5_gaussian_nonvacuity`: joint non-vacuity theorem instantiating the
  infinite-dimensional Gaussian RKHS `H` with `K(x, y) = e^{-(x-y)^2}` on `[-2, 4]`,
  `f₀(x) = e^{-(x-1)^2} ≠ 0`, i.i.d. uniform inputs on `[-2, 4]`, independent i.i.d. mean-zero
  uniform noises on `[-1, 1]`, and equal gains `a(k) = b(k) = 1/(16(k+1))`.

## Formalization notes

In `ZLCL-arXiv-2026-3-30.tex` L1326, `a_{5,6} = a_{6,5} = 0.7` is misprinted as
`a_{5,6} = a_{5,6} = 0.7`, and the Section 5 simulation gains `a(k) = (k+1)^(-0.6)`,
`b(k) = (k+1)^(-1)` at L1389 (and `a(k) = (k+1)^(-0.8)`, `b(k) = (k+1)^(-0.9)` at L1395) satisfy
`Condition3Unabs` but violate repaired `Condition3` (see `Errata.lean` and
`Papers/arxiv_2303_11789/README.md`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open ContinuousLinearMap (adjoint_inner_left comp_apply id_apply isSelfAdjoint_iff_isSymmetric
  le_opNorm opNorm_le_bound reApplyInnerSelf_apply)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Section 5 10-node communication graph (`ZLCL-arXiv-2026-3-30.tex` L1326) -/

/-- The 10-node undirected weighted adjacency matrix from Section 5
(`ZLCL-arXiv-2026-3-30.tex` L1326), indexed by `Fin 10` (`i - 1` for node `i = 1, ..., 10`),
with `a_{5,6} = a_{6,5} = 0.7` (`sec5Adj 4 5 = sec5Adj 5 4 = 0.7`). -/
def sec5Adj : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let u := min i.1 j.1
    let v := max i.1 j.1
    if u = 0 ∧ v = 1 then 0.2
    else if u = 0 ∧ v = 3 then 0.4
    else if u = 1 ∧ v = 2 then 0.1
    else if u = 1 ∧ v = 3 then 0.3
    else if u = 2 ∧ v = 4 then 0.5
    else if u = 3 ∧ v = 4 then 0.6
    else if u = 3 ∧ v = 5 then 0.8
    else if u = 4 ∧ v = 5 then 0.7
    else if u = 5 ∧ v = 6 then 0.3
    else if u = 6 ∧ v = 7 then 0.2
    else if u = 7 ∧ v = 8 then 0.9
    else if u = 8 ∧ v = 9 then 0.1
    else 0

theorem sec5Adj_apply (i j : Fin 10) :
    sec5Adj i j =
      let u := min i.1 j.1
      let v := max i.1 j.1
      if u = 0 ∧ v = 1 then 0.2
      else if u = 0 ∧ v = 3 then 0.4
      else if u = 1 ∧ v = 2 then 0.1
      else if u = 1 ∧ v = 3 then 0.3
      else if u = 2 ∧ v = 4 then 0.5
      else if u = 3 ∧ v = 4 then 0.6
      else if u = 3 ∧ v = 5 then 0.8
      else if u = 4 ∧ v = 5 then 0.7
      else if u = 5 ∧ v = 6 then 0.3
      else if u = 6 ∧ v = 7 then 0.2
      else if u = 7 ∧ v = 8 then 0.9
      else if u = 8 ∧ v = 9 then 0.1
      else 0 := by
  rfl

private lemma sec5_ite_nonneg {p : Prop} [Decidable p] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ if p then a else b := by
  split_ifs <;> assumption

/-- `sec5Adj` is a valid symmetric nonnegative loopless weighted adjacency matrix. -/
theorem isWeightedAdjMatrix_sec5Adj : IsWeightedAdjMatrix sec5Adj := by
  refine isWeightedAdjMatrix_iff.mpr ⟨fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> dsimp only [sec5Adj, Matrix.of_apply] <;> norm_num
  · ext i j; dsimp only [sec5Adj, Matrix.transpose_apply, Matrix.of_apply]
    rw [min_comm j.1 i.1, max_comm j.1 i.1]
  · dsimp only [sec5Adj, Matrix.of_apply]
    repeat' apply sec5_ite_nonneg
    all_goals norm_num

/-- The 10-node Section 5 communication graph `supportGraph sec5Adj isWeightedAdjMatrix_sec5Adj` is
connected. -/
theorem connected_supportGraph_sec5Adj :
    (supportGraph sec5Adj isWeightedAdjMatrix_sec5Adj).Connected := by
  let G := supportGraph sec5Adj isWeightedAdjMatrix_sec5Adj
  have hadj {a b : Fin 10} (h : 0 < sec5Adj a b) : G.Reachable a b :=
    SimpleGraph.Adj.reachable ((supportGraph_adj isWeightedAdjMatrix_sec5Adj a b).mpr h)
  have h01 : G.Reachable 0 1 := hadj (by dsimp [sec5Adj]; norm_num)
  have h12 : G.Reachable 1 2 := hadj (by dsimp [sec5Adj]; norm_num)
  have h03 : G.Reachable 0 3 := hadj (by dsimp [sec5Adj]; norm_num)
  have h24 : G.Reachable 2 4 := hadj (by dsimp [sec5Adj]; norm_num)
  have h45 : G.Reachable 4 5 := hadj (by dsimp [sec5Adj]; norm_num)
  have h56 : G.Reachable 5 6 := hadj (by dsimp [sec5Adj]; norm_num)
  have h67 : G.Reachable 6 7 := hadj (by dsimp [sec5Adj]; norm_num)
  have h78 : G.Reachable 7 8 := hadj (by dsimp [sec5Adj]; norm_num)
  have h89 : G.Reachable 8 9 := hadj (by dsimp [sec5Adj]; norm_num)
  have hreach (i : Fin 10) : G.Reachable 0 i := by
    fin_cases i
    · exact .refl 0
    · exact h01
    · exact h01.trans h12
    · exact h03
    · exact (h01.trans h12).trans h24
    · exact ((h01.trans h12).trans h24).trans h45
    · exact (((h01.trans h12).trans h24).trans h45).trans h56
    · exact ((((h01.trans h12).trans h24).trans h45).trans h56).trans h67
    · exact (((((h01.trans h12).trans h24).trans h45).trans h56).trans h67).trans h78
    · exact ((((((h01.trans h12).trans h24).trans h45).trans h56).trans h67).trans h78).trans h89
  exact ⟨fun i j ↦ (hreach i).symm.trans (hreach j)⟩

/-! ### 2. Gaussian RKHS kernel on `[-2, 4]` and probability-space helpers -/

private noncomputable def gaussKernelIcc :
    Matrix (Set.Icc (-2 : ℝ) 4) (Set.Icc (-2 : ℝ) 4) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ Real.exp (-((x.1 - y.1) ^ 2)) • ContinuousLinearMap.id ℝ ℝ

private local instance instFactPosSemidefGaussIcc : Fact gaussKernelIcc.PosSemidef := ⟨by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · refine Matrix.ext fun x y ↦ ?_
    refine ContinuousLinearMap.ext fun (c : ℝ) ↦ ?_
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint, gaussKernelIcc,
      Matrix.of_apply, Matrix.of_apply, ContinuousLinearMap.adjoint_inner_left]
    simp only [smul_apply, id_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
    rw [show (y.1 - x.1) ^ 2 = (x.1 - y.1) ^ 2 by ring]; ring
  · simp only [RCLike.re_to_real]
    by_cases hne : vv.support.Nonempty
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
      let e : Fin (m + 1) ≃ vv.support := (Fintype.equivFinOfCardEq (by simp [hm])).symm
      let xEmb : Fin (m + 1) → EuclideanSpace ℝ (Fin 1) :=
        fun k ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (e k).1.1)
      have hx_inj : Function.Injective xEmb := fun k₁ k₂ hk ↦ by
        refine e.injective (Subtype.ext (Subtype.ext ?_))
        simpa [xEmb] using congr_fun (congr_arg (EuclideanSpace.equiv (Fin 1) ℝ) hk) 0
      let c : Fin (m + 1) → ℝ := fun k ↦ vv (e k).1
      have hc_quad : 0 ≤ ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          c a * c b * RadialBasis.gaussianKernel 1 (xEmb a) (xEmb b) := by
        by_cases hc0 : c = 0
        · simp [hc0]
        · exact ((Matrix.isStrictlyCPD_iff.mp
            (RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) (t := 1)
              zero_lt_one)).2 m xEmb hx_inj c hc0 (by simp)).le
      refine hc_quad.trans_eq ?_
      have hsum_eq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪gaussKernelIcc x' x w, w'⟫_ℝ) =
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            c a * c b * RadialBasis.gaussianKernel 1 (xEmb a) (xEmb b) := by
        simp only [Finsupp.sum]
        rw [← Finset.sum_coe_sort vv.support, ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_coe_sort vv.support, ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [gaussKernelIcc, Matrix.of_apply, smul_apply, id_apply, smul_eq_mul,
          RCLike.inner_apply, RCLike.conj_to_real, RadialBasis.gaussianKernel_def, c, xEmb]
        have hnorm : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (e a).1.1) -
            (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (e b).1.1)‖ ^ 2 =
            ((e a).1.1 - (e b).1.1) ^ 2 := by
          rw [← map_sub, PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm, show -1 * ((e a).1.1 - (e b).1.1) ^ 2 = -(((e b).1.1 - (e a).1.1) ^ 2) by ring]
        ring
      exact hsum_eq.symm
    · simp only [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, le_rfl]⟩

private noncomputable def sec5MuX : Measure ℝ :=
  (1 / 6 : ℝ≥0∞) • volume.restrict (Set.Icc (-2 : ℝ) 4)

private noncomputable def sec5MuV : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma isProb_sec5MuX : IsProbabilityMeasure sec5MuX := ⟨by
  rw [sec5MuX, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show (4 : ℝ) - (-2) = 6 by norm_num, ENNReal.ofReal_ofNat, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma isProb_sec5MuV : IsProbabilityMeasure sec5MuV := ⟨by
  rw [sec5MuV, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma continuous_kernel_of_continuous_one_sec5 {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X] [RKHS ℝ H X ℝ]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2) := by
  have heq : (fun p : X × X ↦ RKHS.kernel H p.1 p.2) =
      fun p : X × X ↦ (RKHS.kernel H p.1 p.2 1) • ContinuousLinearMap.id ℝ ℝ := by
    refine funext fun p ↦ ContinuousLinearMap.ext fun c ↦ ?_
    have h1 : RKHS.kernel H p.1 p.2 c = RKHS.kernel H p.1 p.2 (c • (1 : ℝ)) := by simp
    have h2 : RKHS.kernel H p.1 p.2 (c • (1 : ℝ)) = c • RKHS.kernel H p.1 p.2 1 :=
      map_smul (RKHS.kernel H p.1 p.2) c 1
    simpa [smul_apply, id_apply, smul_eq_mul, mul_comm] using h1.trans h2
  rw [heq]
  exact hker.smul continuous_const

private lemma isRandomElement_comp_continuous_sec5 {Ω U₁ U₂ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {τ₁ : TopologicalSpace U₁} {τ₂ : TopologicalSpace U₂} {φ : U₁ → U₂}
    (hφ : Continuous[τ₁, τ₂] φ) {f : Ω → U₁} (hf : IsRandomElement P τ₁ f) :
    IsRandomElement P τ₂ (fun ω ↦ φ (f ω)) := by
  let : TopologicalSpace U₁ := τ₁
  let : TopologicalSpace U₂ := τ₂
  rcases isRandomElement_iff.mp hf with ⟨hfm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, hUs, _, Ω₀, hΩm, hPΩ, hm⟩
  exact isRandomElement_iff.mpr ⟨hφ.borel_measurable.comp hfm, isAlmostSeparablyValued_iff.mpr
    ⟨closure (φ '' U₀), (hUs.image hφ).closure, isClosed_closure, Ω₀, hΩm, hPΩ,
      fun _ hω ↦ subset_closure (mem_image_of_mem φ (hm hω))⟩⟩

private lemma genSigma_comp_continuous_le_sec5 {Ω U₁ U₂ : Type*} {τ₁ : TopologicalSpace U₁}
    {τ₂ : TopologicalSpace U₂} {φ : U₁ → U₂} (hφ : Continuous[τ₁, τ₂] φ) (f : Ω → U₁) :
    genSigma τ₂ (φ ∘ f) ≤ genSigma τ₁ f := by
  rw [genSigma_def, genSigma_def, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (@Continuous.borel_measurable _ _ τ₁ τ₂ _ hφ).comap_le

private lemma indep_of_areMutuallyIndep_prefix_sec5 {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : TopologicalSpace U} {f : ℕ → Ω → U}
    (hf : AreMutuallyIndep P (fun _ ↦ τ) f) (k : ℕ) :
    Indep (genSigma τ (f k)) (⨆ i < k, genSigma τ (f i)) P := by
  obtain ⟨hf_rand, hf_ind⟩ := areMutuallyIndep_iff.mp hf
  let σ : ℕ → MeasurableSpace Ω := fun i ↦ genSigma τ (f i)
  have hσ_le (i : ℕ) : σ i ≤ mΩ := by
    change genSigma τ (f i) ≤ mΩ
    rw [genSigma_def]
    exact (isRandomElement_iff.mp (hf_rand i)).1.comap_le
  have hpre_le : (⨆ i < k, σ i) ≤ mΩ := iSup₂_le fun i _ ↦ hσ_le i
  let S : Set (Set Ω) := {E | ∃ A : Fin k → Set Ω, (∀ i : Fin k, MeasurableSet[σ i] (A i)) ∧
    E = ⋂ i : Fin k, A i}
  have hgen : (⨆ i < k, σ i) = MeasurableSpace.generateFrom S := by
    refine le_antisymm (iSup₂_le fun i hi E hE ↦ MeasurableSpace.measurableSet_generateFrom ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · refine ⟨fun j ↦ if j.1 = i then E else univ, fun j ↦ by
        dsimp only; split_ifs with hj
        · subst hj; exact hE
        · exact MeasurableSet.univ, ?_⟩
      ext ω; simp only [mem_iInter]
      exact ⟨fun h j ↦ by split_ifs with hj <;> [exact h; exact mem_univ ω],
        fun h ↦ by simpa using h ⟨i, hi⟩⟩
    · rintro E ⟨A, hA, rfl⟩
      exact MeasurableSet.iInter fun j ↦ le_iSup₂ (f := fun i (_ : i < k) ↦ σ i) j.1 j.2 _ (hA j)
  have hpi : IsPiSystem S := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    exact ⟨fun i ↦ (A₁ i) ∩ (A₂ i), fun i ↦ (hA₁ i).inter (hA₂ i), by
      ext ω; simp only [mem_inter_iff, mem_iInter]; exact forall_and.symm⟩
  have hrec : ∀ {E₁ E₂ : Set Ω}, MeasurableSet[σ k] E₁ → E₂ ∈ S →
      P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    rintro E₁ _ hE₁ ⟨A, hA, rfl⟩
    have chooseB : ∀ i : ℕ, ∃ B : Set U, @MeasurableSet U (@borel U τ) B ∧
        (if h : i < k then A ⟨i, h⟩ else if i = k then E₁ else univ) = f i ⁻¹' B := by
      intro i
      by_cases hi : i < k
      · have hAi := hA ⟨i, hi⟩
        rw [show σ i = MeasurableSpace.comap (f i) (@borel U τ) from genSigma_def τ (f i)] at hAi
        obtain ⟨B, hBm, hBe⟩ := hAi
        exact ⟨B, hBm, by simpa [hi] using hBe.symm⟩
      · by_cases hik : i = k
        · have hEk := hE₁
          rw [show σ k = MeasurableSpace.comap (f k) (@borel U τ) from genSigma_def τ (f k)] at hEk
          obtain ⟨B, hBm, hBe⟩ := hEk
          exact ⟨B, hBm, by simpa [hi, hik] using hBe.symm⟩
        · exact ⟨univ, MeasurableSet.univ, by simp [hi, hik]⟩
    choose B hBm hBe using chooseB
    have hk_eq : E₁ = f k ⁻¹' B k := by simpa [lt_irrefl] using hBe k
    have hi_eq {i : ℕ} (hi : i < k) : A ⟨i, hi⟩ = f i ⁻¹' B i := by simpa [hi] using hBe i
    have hP1 : P (E₁ ∩ ⋂ i : Fin k, A i) =
        P (⋂ i ∈ insert k (Finset.range k), f i ⁻¹' B i) := by
      congr 1; ext ω
      simp only [mem_inter_iff, mem_iInter, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩ i (rfl | hi)
        · rwa [← hk_eq]
        · rw [← hi_eq hi]; exact h2 ⟨i, hi⟩
      · intro h; refine ⟨hk_eq ▸ h k (Or.inl rfl), fun j ↦ (hi_eq j.2) ▸ h j.1 (Or.inr j.2)⟩
    have hP2 : P (⋂ i : Fin k, A i) = P (⋂ i ∈ Finset.range k, f i ⁻¹' B i) := by
      congr 1; ext ω; simp only [mem_iInter, Finset.mem_range]
      exact ⟨fun h i hi ↦ (hi_eq hi) ▸ h ⟨i, hi⟩, fun h j ↦ (hi_eq j.2) ▸ h j.1 j.2⟩
    have hP3 : P E₁ = P (f k ⁻¹' B k) := by rw [hk_eq]
    rw [hP1, hf_ind (insert k (Finset.range k)) B (fun i _ ↦ hBm i),
      Finset.prod_insert (by simp), hP2, hf_ind (Finset.range k) B (fun i _ ↦ hBm i), hP3]
  refine (Indep_iff _ _ P).mpr fun E₁ E₂ hE₁ hE₂ ↦ ?_
  refine @MeasurableSpace.induction_on_inter Ω (⨆ i < k, σ i)
    (fun s _ ↦ P (E₁ ∩ s) = P E₁ * P s) S hgen hpi (by simp) (fun _ ht ↦ hrec hE₁ ht)
    (fun t ht hih ↦ ?_) (fun u hd hu hih ↦ ?_) E₂ hE₂
  · have htm : MeasurableSet[mΩ] t := hpre_le _ ht
    have hsplit := measure_inter_add_sdiff E₁ htm (μ := P)
    rw [Set.sdiff_eq] at hsplit
    have h2 : P (E₁ ∩ t) + P (E₁ ∩ tᶜ) = P E₁ := by simpa [Set.inter_comm] using hsplit
    rw [hih] at h2
    have hmul : P E₁ * P t + P E₁ * P tᶜ = P E₁ := by
      rw [← mul_add, measure_add_measure_compl htm, measure_univ, mul_one]
    exact WithTop.add_left_cancel (ENNReal.mul_ne_top (measure_ne_top P E₁) (measure_ne_top P t))
      (h2.trans hmul.symm)
  · rw [Set.inter_iUnion, measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i ↦ (hσ_le k _ hE₁).inter (hpre_le _ (hu i))),
      measure_iUnion hd (fun i ↦ hpre_le _ (hu i)), ← ENNReal.tsum_mul_left, tsum_congr hih]

private lemma indep_sup_of_indep_left_sec5 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒜 ℬ 𝒞 : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ) (h𝒞 : 𝒞 ≤ mΩ)
    (h𝒜ℬ : Indep 𝒜 ℬ P) (h𝒜ℬ𝒞 : Indep (𝒜 ⊔ ℬ) 𝒞 P) : Indep 𝒜 (ℬ ⊔ 𝒞) P := by
  let S : Set (Set Ω) := {E | ∃ B C, MeasurableSet[ℬ] B ∧ MeasurableSet[𝒞] C ∧ E = B ∩ C}
  have hgen : ℬ ⊔ 𝒞 = MeasurableSpace.generateFrom S := le_antisymm
    (sup_le (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, .univ,
        (inter_univ B).symm⟩)
      (fun C hC ↦ MeasurableSpace.measurableSet_generateFrom ⟨univ, C, .univ, hC,
        (univ_inter C).symm⟩))
    (MeasurableSpace.generateFrom_le (by rintro _ ⟨B, C, hB, hC, rfl⟩; exact
      ((le_sup_left : ℬ ≤ ℬ ⊔ 𝒞) _ hB).inter ((le_sup_right : 𝒞 ≤ ℬ ⊔ 𝒞) _ hC)))
  have hpi : IsPiSystem S := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by ext; simp; tauto⟩
  have hBC_le : ℬ ⊔ 𝒞 ≤ mΩ := sup_le hℬ h𝒞
  refine (Indep_iff _ _ P).mpr fun A E hA hE ↦ ?_
  refine @MeasurableSpace.induction_on_inter Ω (ℬ ⊔ 𝒞) (fun s _ ↦ P (A ∩ s) = P A * P s)
    S hgen hpi (by simp) ?_ (fun t ht hih ↦ ?_) (fun u hd hu hih ↦ ?_) E hE
  · rintro _ ⟨B, C, hB, hC, rfl⟩
    rw [← Set.inter_assoc,
      (Indep_iff _ _ P).mp h𝒜ℬ𝒞 _ _ (((le_sup_left : 𝒜 ≤ 𝒜 ⊔ ℬ) _ hA).inter
        ((le_sup_right : ℬ ≤ 𝒜 ⊔ ℬ) _ hB)) hC,
      (Indep_iff _ _ P).mp h𝒜ℬ _ _ hA hB, mul_assoc,
      ← (Indep_iff _ _ P).mp h𝒜ℬ𝒞 _ _ ((le_sup_right : ℬ ≤ 𝒜 ⊔ ℬ) _ hB) hC]
  · have htm : MeasurableSet[mΩ] t := hBC_le _ ht
    have hsplit := measure_inter_add_sdiff A htm (μ := P)
    rw [Set.sdiff_eq] at hsplit
    have h2 : P (A ∩ t) + P (A ∩ tᶜ) = P A := by simpa [Set.inter_comm] using hsplit
    rw [hih] at h2
    have hmul : P A * P t + P A * P tᶜ = P A := by
      rw [← mul_add, measure_add_measure_compl htm, measure_univ, mul_one]
    exact WithTop.add_left_cancel
      (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P t)) (h2.trans hmul.symm)
  · rw [Set.inter_iUnion, measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i ↦ (h𝒜 _ hA).inter (hBC_le _ (hu i))),
      measure_iUnion hd (fun i ↦ hBC_le _ (hu i)), ← ENNReal.tsum_mul_left, tsum_congr hih]

private lemma sec5_indep_fst_snd {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    Indep (MeasurableSpace.comap Prod.fst m₁) (MeasurableSpace.comap Prod.snd m₂)
      (μ₁.prod μ₂) := by
  refine (Indep_iff _ _ (μ₁.prod μ₂)).mpr ?_
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [show Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B by ext ⟨a, b⟩; simp,
    Measure.prod_prod, ← Measure.map_apply measurable_fst hA, Measure.map_fst_prod,
    measure_univ, one_smul, ← Measure.map_apply measurable_snd hB, Measure.map_snd_prod,
    measure_univ, one_smul]

private lemma sec5_iid_infinitePi_prod_fst {Ω₁ Ω₂ U : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] {τ : TopologicalSpace U} [SeparableSpace U]
    {g : Ω₁ → U} (hg : @Measurable Ω₁ U m₁ (@borel U τ) g) :
    IsIIDRandomElemSeq ((Measure.infinitePi fun _ : ℕ ↦ μ₁).prod μ₂) τ
      (fun (k : ℕ) (ω : (ℕ → Ω₁) × Ω₂) ↦ g (ω.1 k)) := by
  let P := (Measure.infinitePi fun _ : ℕ ↦ μ₁).prod μ₂
  let : TopologicalSpace U := τ
  have hmeas (k : ℕ) : @Measurable ((ℕ → Ω₁) × Ω₂) U (MeasurableSpace.pi.prod m₂) (@borel U τ)
      (fun ω ↦ g (ω.1 k)) :=
    hg.comp ((measurable_pi_apply k).comp measurable_fst)
  have hsep : @TopologicalSpace.IsSeparable U τ univ :=
    let ⟨D, hDc, hDd⟩ := exists_countable_dense U; ⟨D, hDc, fun z _ ↦ hDd z⟩
  have hre (k : ℕ) : IsRandomElement P τ (fun ω ↦ g (ω.1 k)) :=
    isRandomElement_iff.mpr ⟨hmeas k, isAlmostSeparablyValued_iff.mpr
      ⟨univ, hsep, isClosed_univ, univ, MeasurableSet.univ, measure_univ, mapsTo_univ _ _⟩⟩
  refine isIIDRandomElemSeq_iff.mpr ⟨areMutuallyIndep_iff.mpr ⟨hre, fun s B hBm ↦ ?_⟩, fun k ↦ ?_⟩
  · have hpi_eq : (⋂ j ∈ s, (fun ω : (ℕ → Ω₁) × Ω₂ ↦ g (ω.1 j)) ⁻¹' B j) =
        ((s : Set ℕ).pi (fun j ↦ g ⁻¹' B j)) ×ˢ univ := by
      ext ⟨u, _⟩; simp [Set.mem_pi]
    have hsingle (j : ℕ) (hj : j ∈ s) :
        P ((fun ω : (ℕ → Ω₁) × Ω₂ ↦ g (ω.1 j)) ⁻¹' B j) = μ₁ (g ⁻¹' B j) := by
      rw [show (fun ω : (ℕ → Ω₁) × Ω₂ ↦ g (ω.1 j)) ⁻¹' B j =
          ((fun u : ℕ → Ω₁ ↦ u j) ⁻¹' (g ⁻¹' B j)) ×ˢ univ by ext ⟨u, _⟩; simp,
        Measure.prod_prod, measure_univ, mul_one,
        ← Measure.map_apply (measurable_pi_apply j) (hg (hBm j hj)),
        Measure.infinitePi_map_eval]
    rw [hpi_eq, Measure.prod_prod, measure_univ, mul_one,
      Measure.infinitePi_pi _ (fun j hj ↦ hg (hBm j hj)), Finset.prod_congr rfl hsingle]
  · let : MeasurableSpace U := @borel U τ
    refine Measure.ext fun B hB ↦ ?_
    rw [elemDist_def, elemDist_def]
    change (P.map (fun ω ↦ g (ω.1 k))) B = (P.map (fun ω ↦ g (ω.1 0))) B
    rw [Measure.map_apply (hmeas k) hB, Measure.map_apply (hmeas 0) hB]
    have heq (m : ℕ) : P ((fun ω : (ℕ → Ω₁) × Ω₂ ↦ g (ω.1 m)) ⁻¹' B) = μ₁ (g ⁻¹' B) := by
      rw [show (fun ω : (ℕ → Ω₁) × Ω₂ ↦ g (ω.1 m)) ⁻¹' B =
          ((fun u : ℕ → Ω₁ ↦ u m) ⁻¹' (g ⁻¹' B)) ×ˢ univ by ext ⟨u, _⟩; simp,
        Measure.prod_prod, measure_univ, mul_one,
        ← Measure.map_apply (measurable_pi_apply m) (hg hB), Measure.infinitePi_map_eval]
    rw [heq k, heq 0]

private lemma sec5_iid_infinitePi_prod_snd {Ω₁ Ω₂ U : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] {τ : TopologicalSpace U} [SeparableSpace U]
    {g : Ω₂ → U} (hg : @Measurable Ω₂ U m₂ (@borel U τ) g) :
    IsIIDRandomElemSeq (μ₁.prod (Measure.infinitePi fun _ : ℕ ↦ μ₂)) τ
      (fun (k : ℕ) (ω : Ω₁ × (ℕ → Ω₂)) ↦ g (ω.2 k)) := by
  let P := μ₁.prod (Measure.infinitePi fun _ : ℕ ↦ μ₂)
  let : TopologicalSpace U := τ
  have hmeas (k : ℕ) : @Measurable (Ω₁ × (ℕ → Ω₂)) U (m₁.prod MeasurableSpace.pi) (@borel U τ)
      (fun ω ↦ g (ω.2 k)) :=
    hg.comp ((measurable_pi_apply k).comp measurable_snd)
  have hsep : @TopologicalSpace.IsSeparable U τ univ :=
    let ⟨D, hDc, hDd⟩ := exists_countable_dense U; ⟨D, hDc, fun z _ ↦ hDd z⟩
  have hre (k : ℕ) : IsRandomElement P τ (fun ω ↦ g (ω.2 k)) :=
    isRandomElement_iff.mpr ⟨hmeas k, isAlmostSeparablyValued_iff.mpr
      ⟨univ, hsep, isClosed_univ, univ, MeasurableSet.univ, measure_univ, mapsTo_univ _ _⟩⟩
  refine isIIDRandomElemSeq_iff.mpr ⟨areMutuallyIndep_iff.mpr ⟨hre, fun s B hBm ↦ ?_⟩, fun k ↦ ?_⟩
  · have hpi_eq : (⋂ j ∈ s, (fun ω : Ω₁ × (ℕ → Ω₂) ↦ g (ω.2 j)) ⁻¹' B j) =
        univ ×ˢ ((s : Set ℕ).pi (fun j ↦ g ⁻¹' B j)) := by
      ext ⟨_, v⟩; simp [Set.mem_pi]
    have hsingle (j : ℕ) (hj : j ∈ s) :
        P ((fun ω : Ω₁ × (ℕ → Ω₂) ↦ g (ω.2 j)) ⁻¹' B j) = μ₂ (g ⁻¹' B j) := by
      rw [show (fun ω : Ω₁ × (ℕ → Ω₂) ↦ g (ω.2 j)) ⁻¹' B j =
          univ ×ˢ ((fun v : ℕ → Ω₂ ↦ v j) ⁻¹' (g ⁻¹' B j)) by ext ⟨_, v⟩; simp,
        Measure.prod_prod, measure_univ, one_mul,
        ← Measure.map_apply (measurable_pi_apply j) (hg (hBm j hj)),
        Measure.infinitePi_map_eval]
    rw [hpi_eq, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi _ (fun j hj ↦ hg (hBm j hj)), Finset.prod_congr rfl hsingle]
  · let : MeasurableSpace U := @borel U τ
    refine Measure.ext fun B hB ↦ ?_
    rw [elemDist_def, elemDist_def]
    change (P.map (fun ω ↦ g (ω.2 k))) B = (P.map (fun ω ↦ g (ω.2 0))) B
    rw [Measure.map_apply (hmeas k) hB, Measure.map_apply (hmeas 0) hB]
    have heq (m : ℕ) : P ((fun ω : Ω₁ × (ℕ → Ω₂) ↦ g (ω.2 m)) ⁻¹' B) = μ₂ (g ⁻¹' B) := by
      rw [show (fun ω : Ω₁ × (ℕ → Ω₂) ↦ g (ω.2 m)) ⁻¹' B =
          univ ×ˢ ((fun v : ℕ → Ω₂ ↦ v m) ⁻¹' (g ⁻¹' B)) by ext ⟨_, v⟩; simp,
        Measure.prod_prod, measure_univ, one_mul,
        ← Measure.map_apply (measurable_pi_apply m) (hg hB), Measure.infinitePi_map_eval]
    rw [heq k, heq 0]

/-! ### 3. Joint Gaussian RKHS witness (`ZLCL-arXiv-2026-3-30.tex` L1326, L1350–1399) -/

/-- **Section 5 Joint Non-Vacuity Witness (`ZLCL-arXiv-2026-3-30.tex` L1326, L1350–1399)**:
on the exact 10-node Section 5 graph `sec5Adj`, domain `X = Set.Icc (-2 : ℝ) 4`,
infinite-dimensional RKHS `H` with `K(x, y) = e^{-(x-y)^2}`, true target
`f₀(x) = e^{-(x-1)^2} ≠ 0`, i.i.d. uniform inputs on `[-2, 4]`, independent i.i.d. mean-zero
noises on `[-1, 1]`, and equal gains `a(k) = b(k) = 1/(16(k+1))`, every hypothesis and
conclusion of `theorem_rkhsdingli`, `corollary_vnlllleleeemmem`, and
`corollary_rkhsdinglijjjjj` holds simultaneously. -/
theorem sec5_gaussian_nonvacuity :
    let μX : Measure ℝ := (1 / 6 : ℝ≥0∞) • volume.restrict (Set.Icc (-2 : ℝ) 4)
    let μV : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
    let PX : Measure (ℕ → Fin 10 → ℝ) := Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ μX
    let PV : Measure (ℕ → Fin 10 → ℝ) := Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ μV
    let Ω : Type := (ℕ → Fin 10 → ℝ) × (ℕ → Fin 10 → ℝ)
    let P : Measure Ω := PX.prod PV
    let X : Type := Set.Icc (-2 : ℝ) 4
    let a : ℕ → ℝ := fun k ↦ 1 / (16 * ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k ↦ 1 / (16 * ((k : ℝ) + 1))
    let x : ℕ → Fin 10 → Ω → X := fun k i ω ↦ Set.projIcc (-2 : ℝ) 4 (by norm_num) (ω.1 k i)
    let v : ℕ → Fin 10 → Ω → ℝ := fun k i ω ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) (ω.2 k i)).1
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ) (f₀ : H) (fInit : NodeSpace (Fin 10) H)
      (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
      (hA3 : Assumption3 P x v),
      let ℱ := rkhsFiltration x v (rkhs_eval_measurable_of_continuous_kernel hker hA3)
        (fun s i ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
          ((assumption3_iff.mp hA3).2.1 s i))).1)
      ¬FiniteDimensional ℝ H ∧ f₀ ≠ 0 ∧
      (∀ z : X, f₀ z = Real.exp (-((z.1 - 1) ^ 2))) ∧
      (∀ u w : X, RKHS.kernel H u w 1 = Real.exp (-((u.1 - w.1) ^ 2))) ∧
      IsProbabilityMeasure P ∧ (supportGraph sec5Adj isWeightedAdjMatrix_sec5Adj).Connected ∧
      Condition1 a b ∧ Condition2 a b ∧ Condition3 a b ∧
      Assumption4 P ℱ v ∧ Assumption5 H ∧
      IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (Fin 10 → X))
        (fun k ω i ↦ x k i ω) ∧
      IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (Fin 10 → ℝ))
        (fun k ω i ↦ v k i ω) ∧
      Indep (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (Fin 10 → X))
          (fun ω i ↦ x k i ω))
        (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (Fin 10 → ℝ))
          (fun ω i ↦ v k i ω)) P ∧
      IsStrictlyPositive (bochnerExpect P fun ω ↦
        ∑ j : Fin 10, rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))) ∧
      (∃ (N : Fin 10 → H →L[ℝ] H) (h : ℕ) (μ₀ : ℝ) (τ : ℕ → ℝ),
        (∀ j, (N j).IsPositive) ∧ IsStrictlyPositive (∑ j : Fin 10, N j) ∧ 0 < h ∧
        0 < μ₀ ∧ (∀ k, 0 ≤ τ k) ∧ Summable τ ∧
        ∀ (k : ℕ) (j : Fin 10), (fun ω ↦ ‖N j - ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
            prevSigma ℱ (k * h)] ω‖ ^ 2) ≤ᵐ[P] fun _ ↦ μ₀ * τ k) ∧
      (∃ (N : Fin 10 → H →L[ℝ] H) (h : ℕ), (∀ j, (N j).IsPositive) ∧
        IsStrictlyPositive (∑ j : Fin 10, N j) ∧ 0 < h ∧
        ∀ g : ℕ → Ω → H, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) g → IsLpBounded P 2 g →
          ∀ j : Fin 10, Summable fun k : ℕ ↦ ∫ ω, ‖(N j -
            ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
              P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
                prevSigma ℱ (k * h)] ω) (g k ω)‖ ^ 2 ∂P) ∧
      IsMeanSquareConsistent P (rkhsIter sec5Adj a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ ∧
      IsAlmostSurelyConsistent P
        (rkhsIter sec5Adj a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ ∧
      ∀ (i : Fin 10) (z : X), ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ (rkhsIter sec5Adj a b x
          (rkhsMeasurementSeq x f₀ v) fInit k ω).ofLp i z) atTop (𝓝 (f₀ z)) := by
  intro μX μV PX PV Ω P X a b x v
  let : IsProbabilityMeasure μX := isProb_sec5MuX
  let : IsProbabilityMeasure μV := isProb_sec5MuV
  let : IsProbabilityMeasure (Measure.infinitePi fun _ : Fin 10 ↦ μX) := inferInstance
  let : IsProbabilityMeasure (Measure.infinitePi fun _ : Fin 10 ↦ μV) := inferInstance
  let : IsProbabilityMeasure PX := inferInstance
  let : IsProbabilityMeasure PV := inferInstance
  let : IsProbabilityMeasure P := inferInstance
  let H := RKHS.OfKernel gaussKernelIcc
  let z1 : X := ⟨(1 : ℝ), by norm_num⟩
  let f₀ : H := rkhsSec H z1
  have hker_eq (u w : X) : RKHS.kernel H u w 1 = Real.exp (-((u.1 - w.1) ^ 2)) := by
    dsimp only [H]
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [gaussKernelIcc]
  have hf0_eq (z : X) : f₀ z = Real.exp (-((z.1 - 1) ^ 2)) := by
    simp [f₀, rkhsSec_apply, hker_eq, z1]
  have hf0_ne : f₀ ≠ 0 := fun h ↦ by
    have hz := congrArg (fun f : H ↦ f z1) h
    simp only [hf0_eq, z1, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero, RKHS.coe_zero, Pi.zero_apply, one_ne_zero] at hz
  have hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1) := by
    rw [show (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1) =
        fun p : X × X ↦ Real.exp (-((p.1.1 - p.2.1) ^ 2)) from funext fun p ↦ hker_eq p.1 p.2]
    exact Real.continuous_exp.comp
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).pow 2).neg
  have hinf : ¬FiniteDimensional ℝ H := fun hfd ↦ by
    let n : ℕ := Module.finrank ℝ H + 1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
    let pts : Fin n → X := fun k ↦ ⟨-2 + 6 * (k.1 : ℝ) / (n : ℝ), by
      constructor <;> [nlinarith [show (0 : ℝ) ≤ 6 * (k.1 : ℝ) / (n : ℝ) by positivity];
        nlinarith [show 6 * (k.1 : ℝ) / (n : ℝ) ≤ 6 by
          rw [div_le_iff₀ hn]; nlinarith [show (k.1 : ℝ) ≤ n by
            exact_mod_cast k.isLt.le]]]⟩
    have hpts_inj : Function.Injective pts := fun k₁ k₂ h ↦ Fin.ext <| by
      have hv := congrArg Subtype.val h
      dsimp only [pts] at hv
      have hdiv : 6 * (k₁.1 : ℝ) / (n : ℝ) = 6 * (k₂.1 : ℝ) / (n : ℝ) := by linarith
      have hmul := congrArg (· * (n : ℝ)) hdiv
      simp only [div_mul_cancel₀ _ hn.ne'] at hmul
      exact_mod_cast (by linarith : (k₁.1 : ℝ) = (k₂.1 : ℝ))
    have hli : LinearIndependent ℝ (fun k : Fin n ↦ rkhsSec H (pts k)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hc0
      let xEmb : Fin n → EuclideanSpace ℝ (Fin 1) :=
        fun k ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (pts k).1)
      have hx_inj : Function.Injective xEmb := fun k₁ k₂ hk ↦ hpts_inj <| Subtype.ext <| by
        simpa [xEmb] using congr_fun (congr_arg (EuclideanSpace.equiv (Fin 1) ℝ) hk) 0
      have hquad : 0 = ∑ k : Fin n, ∑ l : Fin n,
          c k * c l * RadialBasis.gaussianKernel 1 (xEmb k) (xEmb l) := by
        have hnrm : ‖∑ k : Fin n, c k • rkhsSec H (pts k)‖ ^ 2 = 0 := by
          rw [hc, norm_zero, sq, mul_zero]
        rw [← real_inner_self_eq_norm_sq, sum_inner] at hnrm
        refine hnrm.symm.trans ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right, inner_rkhsSec, rkhsSec_apply,
          hker_eq, RadialBasis.gaussianKernel_def]
        have hnorm : ‖xEmb k - xEmb l‖ ^ 2 = ((pts l).1 - (pts k).1) ^ 2 := by
          rw [← map_sub, PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs]; ring
        rw [hnorm,
          show -1 * ((pts l).1 - (pts k).1) ^ 2 = -(((pts l).1 - (pts k).1) ^ 2) by ring]
        ring
      have hpos := (Matrix.isStrictlyCPD_iff.mp
        (RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) (t := 1)
          zero_lt_one)).2 (Module.finrank ℝ H) xEmb hx_inj c (fun h ↦ hc0 (fun i ↦ congr_fun h i))
        (by simp)
      linarith
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, n] at hle
    omega
  have hpos_den (k : ℕ) : (0 : ℝ) < 16 * ((k : ℝ) + 1) := by positivity
  have hc1 : Condition1 a b := condition1_iff.mpr ⟨fun k ↦ one_div_pos.mpr (hpos_den k),
    fun k ↦ one_div_pos.mpr (hpos_den k),
    fun m _ hmn ↦ one_div_le_one_div_of_le (hpos_den m)
      (by linarith [Nat.cast_le (α := ℝ).mpr hmn]),
    fun m _ hmn ↦ one_div_le_one_div_of_le (hpos_den m)
      (by linarith [Nat.cast_le (α := ℝ).mpr hmn])⟩
  have hc2 : Condition2 a b := by
    have hsum : Summable fun k : ℕ ↦ (1 / (16 * ((k : ℝ) + 1))) ^ 2 :=
      (((Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).comp_injective
        (add_left_injective 1)).mul_left (1 / 256 : ℝ)).congr fun k ↦ by
        dsimp; rw [Real.rpow_neg (by positivity), Real.rpow_two]; push_cast; field_simp; ring
    exact condition2_iff.mpr ⟨hsum, hsum⟩
  have hc3 : Condition3 a b := condition3_iff.mpr ⟨fun hs ↦ by
    have h16 := hs.mul_left 16
    rw [show (fun k : ℕ ↦ 16 * a k) = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) from
        funext fun k ↦ by dsimp only [a]; rw [Real.rpow_neg_one]; push_cast; field_simp,
      summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))), Real.summable_nat_rpow]
      at h16
    linarith, 16, by norm_num, fun k ↦ by
      rw [show |b k - a k| = 0 by simp [a, b], max_eq_left (by
        dsimp only [a]; exact sub_nonneg.mpr (one_div_le_one_div_of_le (hpos_den k) (by
          push_cast; linarith)))]
      have hdiff : a k - a (k + 1) ≤ 16 * a k ^ 2 := by
        dsimp only [a]; push_cast
        rw [div_sub_div 1 1 (hpos_den k).ne' (by positivity),
          show 16 * (1 / (16 * ((k : ℝ) + 1))) ^ 2 = 1 / (16 * ((k : ℝ) + 1) ^ 2) by field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [sq_nonneg (b k)]⟩
  have hgx_meas : @Measurable (Fin 10 → ℝ) (Fin 10 → X) MeasurableSpace.pi
      (@borel (Fin 10 → X) inferInstance)
      (fun u i ↦ Set.projIcc (-2 : ℝ) 4 (by norm_num) (u i)) := by
    rw [← BorelSpace.measurable_eq (α := Fin 10 → X)]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    rw [BorelSpace.measurable_eq (α := X)]
    exact (continuous_projIcc.borel_measurable).comp
      ((BorelSpace.measurable_eq (α := ℝ) ▸ measurable_pi_apply i))
  have hgv_meas : @Measurable (Fin 10 → ℝ) (Fin 10 → ℝ) MeasurableSpace.pi
      (@borel (Fin 10 → ℝ) inferInstance)
      (fun u i ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) (u i)).1) := by
    rw [← BorelSpace.measurable_eq (α := Fin 10 → ℝ)]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (continuous_subtype_val.comp continuous_projIcc).measurable.comp (measurable_pi_apply i)
  have hX_iid : IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (Fin 10 → X))
      (fun k ω i ↦ x k i ω) :=
    sec5_iid_infinitePi_prod_fst (Measure.infinitePi fun _ : Fin 10 ↦ μX) PV hgx_meas
  have hV_iid : IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (Fin 10 → ℝ))
      (fun k ω i ↦ v k i ω) :=
    sec5_iid_infinitePi_prod_snd PX (Measure.infinitePi fun _ : Fin 10 ↦ μV) hgv_meas
  have hx_re (k : ℕ) (i : Fin 10) : IsRandomElement P inferInstance (x k i) :=
    isRandomElement_comp_continuous_sec5 (continuous_apply i)
      ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hX_iid).1).1 k)
  have hv_re (k : ℕ) (i : Fin 10) : IsNormRandomElement P (v k i) :=
    isNormRandomElement_iff.mpr
      (isRandomElement_comp_continuous_sec5 (continuous_apply i)
        ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hV_iid).1).1 k))
  have hXV_ind : Indep
      (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (Fin 10 → X)) (fun ω i ↦ x k i ω))
      (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (Fin 10 → ℝ)) (fun ω i ↦ v k i ω))
      P := by
    refine indep_of_indep_of_le (sec5_indep_fst_snd PX PV) (iSup_le fun k ↦ ?_)
      (iSup_le fun k ↦ ?_)
    · rw [genSigma_def]
      change MeasurableSpace.comap
          (((fun u : Fin 10 → ℝ ↦ fun i ↦ Set.projIcc (-2 : ℝ) 4 (by norm_num) (u i)) ∘
            (fun u : ℕ → Fin 10 → ℝ ↦ u k)) ∘ Prod.fst) (@borel (Fin 10 → X) inferInstance) ≤
        MeasurableSpace.comap Prod.fst MeasurableSpace.pi
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hgx_meas.comp (measurable_pi_apply k)).comap_le
    · rw [genSigma_def]
      change MeasurableSpace.comap
          (((fun u : Fin 10 → ℝ ↦ fun i ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) (u i)).1) ∘
            (fun u : ℕ → Fin 10 → ℝ ↦ u k)) ∘ Prod.snd) (@borel (Fin 10 → ℝ) inferInstance) ≤
        MeasurableSpace.comap Prod.snd MeasurableSpace.pi
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hgv_meas.comp (measurable_pi_apply k)).comap_le
  have hA3 : Assumption3 P x v := by
    refine assumption3_iff.mpr ⟨hx_re, hv_re, indep_of_indep_of_le hXV_ind
      (iSup₂_le fun k i ↦ ?_) (iSup₂_le fun k i ↦ ?_)⟩
    · have hcmp : x k i = (fun u : Fin 10 → X ↦ u i) ∘ (fun ω j ↦ x k j ω) := by ext; rfl
      rw [hcmp]
      exact (genSigma_comp_continuous_le_sec5 (continuous_apply i) _).trans
        (le_iSup (fun s ↦ genSigma (inferInstance : TopologicalSpace (Fin 10 → X))
          (fun ω j ↦ x s j ω)) k)
    · have hcmp : v k i = (fun u : Fin 10 → ℝ ↦ u i) ∘ (fun ω j ↦ v k j ω) := by ext; rfl
      rw [hcmp]
      exact (genSigma_comp_continuous_le_sec5 (continuous_apply i) _).trans
        (le_iSup (fun s ↦ genSigma (inferInstance : TopologicalSpace (Fin 10 → ℝ))
          (fun ω j ↦ v s j ω)) k)
  let ℱ := rkhsFiltration x v (rkhs_eval_measurable_of_continuous_kernel hker hA3)
    (fun s i ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
      ((assumption3_iff.mp hA3).2.1 s i))).1)
  have hA4 : Assumption4 P ℱ v := by
    have hv_mem (k : ℕ) (i : Fin 10) : MemLp (v k i) 2 P :=
      MemLp.of_bound (hv_re k i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        have hmem := (Set.projIcc (-1 : ℝ) 1 (by norm_num) (ω.2 k i)).2
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hmem.1, hmem.2])
    have hv_adapt (i : Fin 10) : IsAdaptiveSeq P ℱ (fun k ↦ v k i) :=
      isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨ℱ.le, fun _ _ h ↦ ℱ.mono h⟩, fun k ↦
        (hv_re k i).inL0Sub_genSigma.mono (by
          dsimp only [ℱ]; rw [rkhsFiltration_apply]
          exact le_iSup₂_of_le k le_rfl (le_iSup_of_le i le_sup_right)) (ℱ.le k)⟩
    have hv_int0 (k : ℕ) (i : Fin 10) : ∫ ω, v k i ω ∂P = 0 := by
      have hm_law : P.map (fun ω : Ω ↦ ω.2 k i) = μV := by
        have hcmp : (fun ω : Ω ↦ ω.2 k i) = (fun u : Fin 10 → ℝ ↦ u i) ∘
            (fun u : ℕ → Fin 10 → ℝ ↦ u k) ∘ Prod.snd := rfl
        rw [hcmp, ← Measure.map_map (measurable_pi_apply i)
            ((measurable_pi_apply k).comp measurable_snd),
          ← Measure.map_map (measurable_pi_apply k) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval,
          Measure.infinitePi_map_eval]
      have hm_eval : Measurable (fun ω : Ω ↦ ω.2 k i) :=
        (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd)
      have hsub_asm : AEStronglyMeasurable
          (fun u : ℝ ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) u).1) μV :=
        (continuous_subtype_val.comp continuous_projIcc).measurable.aestronglyMeasurable
      have hv_eq_int : ∫ ω, v k i ω ∂P =
          ∫ u : ℝ, (Set.projIcc (-1 : ℝ) 1 (by norm_num) u).1 ∂μV := by
        change ∫ ω, (fun u : ℝ ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) u).1) (ω.2 k i) ∂P = _
        rw [← hm_law, MeasureTheory.integral_map hm_eval.aemeasurable (hm_law ▸ hsub_asm)]
      have hμV_zero : ∫ u : ℝ, (Set.projIcc (-1 : ℝ) 1 (by norm_num) u).1 ∂μV = 0 := by
        have heq : μV = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1) := rfl
        rw [heq, integral_smul_measure]
        have hvol : ∫ u in Set.Icc (-1 : ℝ) 1,
            (Set.projIcc (-1 : ℝ) 1 (by norm_num) u).1 ∂volume = 0 := by
          have hcongr : ∫ u in Set.Icc (-1 : ℝ) 1,
              (Set.projIcc (-1 : ℝ) 1 (by norm_num) u).1 ∂volume =
              ∫ u in Set.Icc (-1 : ℝ) 1, u ∂volume :=
            setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
              rw [Set.projIcc_of_mem (by norm_num) hu]
          rw [hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
          norm_num
        rw [hvol, smul_zero]
      exact hv_eq_int.trans hμV_zero
    let Xk (m : ℕ) (ω : Ω) : Fin 10 → X := fun j ↦ x m j ω
    let Vk (m : ℕ) (ω : Ω) : Fin 10 → ℝ := fun j ↦ v m j ω
    have hmd (i : Fin 10) : IsMartingaleDiffSeq P ℱ (fun k ↦ v k i) := by
      refine isMartingaleDiffSeq_iff.mpr ⟨hv_adapt i, fun k ↦ (hv_mem k i).integrable one_le_two,
        fun k ↦ ?_⟩
      have hind_v : Indep (genSigma inferInstance (v k i)) (prevSigma ℱ k) P := by
        cases k with
        | zero => rw [prevSigma_zero]; exact indep_bot_right _
        | succ n =>
          rw [prevSigma_succ]
          have hV_pre := indep_of_areMutuallyIndep_prefix_sec5
            (isIIDRandomElemSeq_iff.mp hV_iid).1 (n + 1)
          have hVX' : Indep (genSigma inferInstance (Vk (n + 1)) ⊔
                ⨆ s < n + 1, genSigma inferInstance (Vk s))
              (⨆ s ≤ n, genSigma inferInstance (Xk s)) P :=
            indep_of_indep_of_le hXV_ind.symm
              (sup_le (le_iSup (fun s ↦ genSigma inferInstance (Vk s)) (n + 1))
                (iSup₂_le fun s _ ↦ le_iSup (fun s' ↦ genSigma inferInstance (Vk s')) s))
              (iSup₂_le fun s _ ↦ le_iSup (fun s' ↦ genSigma inferInstance (Xk s')) s)
          have hV_meas (m : ℕ) : genSigma (inferInstance : TopologicalSpace (Fin 10 → ℝ))
              (Vk m) ≤ MeasurableSpace.pi.prod MeasurableSpace.pi :=
            (genSigma_def _ _).symm ▸ (isRandomElement_iff.mp
              ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hV_iid).1).1 m)).1.comap_le
          have hX_meas (m : ℕ) : genSigma (inferInstance : TopologicalSpace (Fin 10 → X))
              (Xk m) ≤ MeasurableSpace.pi.prod MeasurableSpace.pi :=
            (genSigma_def _ _).symm ▸ (isRandomElement_iff.mp
              ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hX_iid).1).1 m)).1.comap_le
          have hsup_ind := indep_sup_of_indep_left_sec5 (hV_meas (n + 1))
            (iSup₂_le fun s _ ↦ hV_meas s) (iSup₂_le fun s _ ↦ hX_meas s) hV_pre hVX'
          have hv_le : genSigma (inferInstance : TopologicalSpace ℝ) (v (n + 1) i) ≤
              genSigma (inferInstance : TopologicalSpace (Fin 10 → ℝ)) (Vk (n + 1)) := by
            have hcmp : v (n + 1) i = (fun u : Fin 10 → ℝ ↦ u i) ∘ Vk (n + 1) := by ext; rfl
            rw [hcmp]
            exact genSigma_comp_continuous_le_sec5 (continuous_apply i) (Vk (n + 1))
          refine indep_of_indep_of_le hsup_ind hv_le ?_
          dsimp only [ℱ]; rw [rkhsFiltration_apply]
          refine iSup₂_le fun s hs ↦ iSup_le fun j ↦ sup_le (iSup_le fun f ↦ ?_) ?_
          · have hker_full : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2) :=
              continuous_kernel_of_continuous_one_sec5 hker
            have hfc := RKHS.continuous_of_continuous_kernel hker_full f
            have hcmp : (fun ω ↦ f (x s j ω)) = (fun u : Fin 10 → X ↦ f (u j)) ∘ Xk s := by
              ext; rfl
            rw [hcmp]
            exact (genSigma_comp_continuous_le_sec5 (hfc.comp (continuous_apply j)) (Xk s)).trans
              ((le_iSup₂ (f := fun s' (_ : s' ≤ n) ↦
                genSigma (inferInstance : TopologicalSpace (Fin 10 → X)) (Xk s')) s hs).trans
                  le_sup_right)
          · have hcmp : v s j = (fun u : Fin 10 → ℝ ↦ u j) ∘ Vk s := by ext; rfl
            rw [hcmp]
            exact (genSigma_comp_continuous_le_sec5 (continuous_apply j) (Vk s)).trans
              ((le_iSup₂ (f := fun s' (_ : s' < n + 1) ↦
                genSigma (inferInstance : TopologicalSpace (Fin 10 → ℝ)) (Vk s')) s
                (Nat.lt_succ_of_le hs)).trans le_sup_left)
      have hv_meas_g : @Measurable Ω ℝ (genSigma inferInstance (v k i)) inferInstance (v k i) := by
        rw [BorelSpace.measurable_eq (α := ℝ), measurable_iff_comap_le, genSigma_def]
      have hv_le_amb : genSigma inferInstance (v k i) ≤
          MeasurableSpace.pi.prod MeasurableSpace.pi :=
        (genSigma_def _ _).symm ▸ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
          (hv_re k i))).1.comap_le
      have hce := condExp_indep_eq hv_le_amb (prevSigma_le_ambient ℱ k)
        hv_meas_g.stronglyMeasurable hind_v
      filter_upwards [hce] with ω hω
      rw [hω, hv_int0 k i]; rfl
    refine assumption4_iff.mpr ⟨hmd, hv_mem, 1, zero_lt_one, fun i k ↦ ?_⟩
    have hsq_int : Integrable (fun ω' ↦ ‖v k i ω'‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hv_re k i).aestronglyMeasurable).mp (hv_mem k i)
    have hle : (fun ω' ↦ ‖v k i ω'‖ ^ 2) ≤ᵐ[P] fun _ ↦ (1 : ℝ) := Eventually.of_forall fun ω' ↦ by
      have hmem := (Set.projIcc (-1 : ℝ) 1 (by norm_num) (ω'.2 k i)).2
      have hab : |v k i ω'| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (v k i ω'), abs_nonneg (v k i ω')]
    filter_upwards [condExp_mono hsq_int (integrable_const 1) hle] with ω hω
    rwa [condExp_const (prevSigma_le_ambient ℱ k)] at hω
  have hA5 : Assumption5 H := by
    rw [assumption5_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [hker_eq]
    simp
  have hker_full : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2) :=
    continuous_kernel_of_continuous_one_sec5 hker
  have hsec_cont : Continuous (rkhsSec H (X := X)) := by
    have hkf := (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hker_full
    rw [show rkhsSec H (X := X) = (fun T : ℝ →L[ℝ] H ↦ T 1) ∘ RKHS.kerFun H from
      funext fun z ↦ rkhsSec_def H z]
    exact (ContinuousLinearMap.apply ℝ H 1).continuous.comp hkf
  have hnorm_sec (z : X) : ‖rkhsSec H z‖ = 1 := by
    have hsq : ‖rkhsSec H z‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_rkhsSec, rkhsSec_apply, hker_eq]; simp
    nlinarith [norm_nonneg (rkhsSec H z)]
  have hdiag_cont : Continuous (fun z : X ↦ rkhsRankOne (rkhsSec H z) (rkhsSec H z)) := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp (hsec_cont.tendsto z₀)) (ε / 2) (half_pos hε)] with
      z hz
    rw [dist_eq_norm] at hz ⊢
    refine (opNorm_le_bound _ (by positivity) fun f ↦ ?_).trans_lt
      (mul_lt_mul_of_pos_left hz two_pos |>.trans_eq (mul_div_cancel₀ ε two_ne_zero))
    rw [sub_apply, rkhsRankOne_apply, rkhsRankOne_apply]
    have hsp : ⟪f, rkhsSec H z⟫_ℝ • rkhsSec H z - ⟪f, rkhsSec H z₀⟫_ℝ • rkhsSec H z₀ =
        ⟪f, rkhsSec H z⟫_ℝ • (rkhsSec H z - rkhsSec H z₀) +
          ⟪f, rkhsSec H z - rkhsSec H z₀⟫_ℝ • rkhsSec H z₀ := by
      simp only [inner_sub_right, smul_sub, sub_smul]; abel
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hc1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (rkhsSec H z))
      (norm_nonneg (rkhsSec H z - rkhsSec H z₀))
    have hc2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (rkhsSec H z - rkhsSec H z₀))
      (norm_nonneg (rkhsSec H z₀))
    rw [hnorm_sec z, mul_one] at hc1
    rw [hnorm_sec z₀, mul_one] at hc2 ⊢
    linarith
  have hTj_int (j : Fin 10) :
      Integrable (fun ω ↦ rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))) P := by
    have hre : IsNormRandomElement P
        (fun ω ↦ rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))) :=
      isNormRandomElement_iff.mpr (isRandomElement_comp_continuous_sec5 hdiag_cont (hx_re 0 j))
    exact (MemLp.of_bound hre.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      refine opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [rkhsRankOne_apply, norm_smul, Real.norm_eq_abs, hnorm_sec (x 0 j ω), mul_one, one_mul]
      exact (abs_real_inner_le_norm f (rkhsSec H (x 0 j ω))).trans_eq
        (by rw [hnorm_sec (x 0 j ω), mul_one]))).integrable one_le_two
  let T₀ : Ω → H →L[ℝ] H := fun ω ↦
    ∑ j : Fin 10, rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))
  have hT₀_int : Integrable T₀ P := integrable_finsetSum Finset.univ fun j _ ↦ hTj_int j
  have hC₀_inner (f g : H) :
      ⟪bochnerExpect P T₀ f, g⟫_ℝ = ∑ j : Fin 10, ∫ ω, f (x 0 j ω) * g (x 0 j ω) ∂P := by
    have hf_bd (u : H) (z : X) : |u z| ≤ ‖u‖ := by
      rw [← inner_rkhsSec]
      exact (abs_real_inner_le_norm u (rkhsSec H z)).trans_eq (by rw [hnorm_sec z, mul_one])
    have hint_fg (j : Fin 10) : Integrable (fun ω ↦ f (x 0 j ω) * g (x 0 j ω)) P := by
      have hm1 := rkhs_eval_measurable_of_continuous_kernel hker hA3 0 j f
      have hm2 := rkhs_eval_measurable_of_continuous_kernel hker hA3 0 j g
      have hmeas : @Measurable Ω ℝ (MeasurableSpace.pi.prod MeasurableSpace.pi)
          inferInstance (fun ω ↦ f (x 0 j ω) * g (x 0 j ω)) := by
        rw [BorelSpace.measurable_eq (α := ℝ)]
        exact hm1.mul hm2
      exact Integrable.of_mem_Icc (-(‖f‖ * ‖g‖)) (‖f‖ * ‖g‖) hmeas.aemeasurable
        (Eventually.of_forall fun ω ↦ by
          have hab : |f (x 0 j ω) * g (x 0 j ω)| ≤ ‖f‖ * ‖g‖ := by
            rw [abs_mul]
            exact mul_le_mul (hf_bd f _) (hf_bd g _) (abs_nonneg _) (norm_nonneg _)
          exact abs_le.mp hab)
    have hcomm := ((ContinuousLinearMap.apply ℝ H f).integral_comp_comm hT₀_int).symm
    dsimp only [ContinuousLinearMap.apply_apply] at hcomm
    have hTf : Integrable (fun ω ↦ (T₀ ω) f) P :=
      (ContinuousLinearMap.apply ℝ H f).integrable_comp hT₀_int
    rw [bochnerExpect_apply, hcomm, real_inner_comm, ← integral_inner hTf g]
    have hpt : (fun ω ↦ ⟪g, (T₀ ω) f⟫_ℝ) =
        fun ω ↦ ∑ j : Fin 10, f (x 0 j ω) * g (x 0 j ω) := funext fun ω ↦ by
      simp only [T₀, sum_apply, rkhsRankOne_apply, inner_sum, real_inner_smul_right,
        inner_rkhsSec]
    rw [hpt]
    exact integral_finsetSum Finset.univ fun j _ ↦ hint_fg j
  have hpos_cov : IsStrictlyPositive (bochnerExpect P T₀) := by
    refine isStrictlyPositive_iff.mpr
      ⟨isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ by
        change ⟪bochnerExpect P T₀ f, g⟫_ℝ = ⟪f, bochnerExpect P T₀ g⟫_ℝ
        have h2 := hC₀_inner g f
        rw [real_inner_comm] at h2
        rw [hC₀_inner f g, h2]
        refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _),
      fun f hf0 ↦ ?_⟩
    rw [hC₀_inner f f]
    refine Finset.sum_pos' (fun j _ ↦ integral_nonneg fun _ ↦ mul_self_nonneg _)
      ⟨0, Finset.mem_univ 0, ?_⟩
    have hmX_law : P.map (fun ω : Ω ↦ ω.1 0 0) = μX := by
      have hcmp : (fun ω : Ω ↦ ω.1 0 0) = (fun u : Fin 10 → ℝ ↦ u 0) ∘
          (fun u : ℕ → Fin 10 → ℝ ↦ u 0) ∘ Prod.fst := rfl
      rw [hcmp, ← Measure.map_map (measurable_pi_apply 0)
          ((measurable_pi_apply 0).comp measurable_fst),
        ← Measure.map_map (measurable_pi_apply 0) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval,
        Measure.infinitePi_map_eval]
    have hmX_eval : Measurable (fun ω : Ω ↦ ω.1 0 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_fst)
    let φ : ℝ → ℝ := fun u ↦
      f (Set.projIcc (-2 : ℝ) 4 (by norm_num) u) * f (Set.projIcc (-2 : ℝ) 4 (by norm_num) u)
    have hf_cont : Continuous (f : X → ℝ) := RKHS.continuous_of_continuous_kernel hker_full f
    have hφ_cont : Continuous φ :=
      (hf_cont.comp continuous_projIcc).mul (hf_cont.comp continuous_projIcc)
    have hint_eq : ∫ ω, f (x 0 0 ω) * f (x 0 0 ω) ∂P = ∫ u, φ u ∂μX := by
      change ∫ ω, φ (ω.1 0 0) ∂P = _
      rw [← hmX_law, MeasureTheory.integral_map hmX_eval.aemeasurable
        (hmX_law ▸ hφ_cont.stronglyMeasurable.aestronglyMeasurable)]
    rw [hint_eq, show μX = (1 / 6 : ℝ≥0∞) • volume.restrict (Set.Icc (-2 : ℝ) 4) from rfl,
      integral_smul_measure, smul_eq_mul]
    have hsix_pos : (0 : ℝ) < (1 / 6 : ℝ≥0∞).toReal := by norm_num
    refine mul_pos hsix_pos ?_
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : X, f z₀ ≠ 0 := by
      by_contra h; push Not at h; exact hf0 (RKHS.ext fun z ↦ by simpa using h z)
    let c : ℝ := (f z₀) ^ 2 / 2
    have hc_pos : 0 < c := by positivity
    let U : Set ℝ := φ ⁻¹' Set.Ioi c
    have hU_open : IsOpen U := isOpen_Ioi.preimage hφ_cont
    have hz₀_inU : z₀.1 ∈ U := by
      change c < φ z₀.1
      dsimp only [φ, c]
      rw [Set.projIcc_of_mem (by norm_num) z₀.2, Subtype.coe_eta, ← sq]
      linarith [sq_pos_of_ne_zero hz₀]
    have hz₀_cl : z₀.1 ∈ closure (Set.Ioo (-2 : ℝ) 4) := by
      rw [closure_Ioo (by norm_num)]; exact z₀.2
    obtain ⟨u₁, hu₁_U, hu₁_Ioo⟩ := mem_closure_iff.mp hz₀_cl U hU_open hz₀_inU
    obtain ⟨δ, hδ_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp (hU_open.inter isOpen_Ioo) u₁ ⟨hu₁_U, hu₁_Ioo⟩
    have hball_icc : Metric.ball u₁ δ ⊆ Set.Icc (-2 : ℝ) 4 :=
      hball_sub.trans (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)
    have hφ_int : IntegrableOn φ (Set.Icc (-2 : ℝ) 4) volume :=
      hφ_cont.continuousOn.integrableOn_Icc
    have hball_vol : volume (Metric.ball u₁ δ) = ENNReal.ofReal (2 * δ) := Real.volume_ball u₁ δ
    have hball_ne_top : volume (Metric.ball u₁ δ) ≠ ⊤ := by
      rw [hball_vol]; exact ENNReal.ofReal_ne_top
    have hball_real_pos : 0 < (volume (Metric.ball u₁ δ)).toReal := by
      rw [hball_vol, ENNReal.toReal_ofReal (by positivity)]; positivity
    have hconst_le :
        c * (volume (Metric.ball u₁ δ)).toReal ≤ ∫ u in Metric.ball u₁ δ, φ u ∂volume := by
      have h1 : ∫ _ in Metric.ball u₁ δ, c ∂volume = c * (volume (Metric.ball u₁ δ)).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      rw [← h1]
      refine setIntegral_mono_on (integrableOn_const (by exact hball_ne_top))
        (hφ_int.mono_set hball_icc) measurableSet_ball fun u hu ↦ ?_
      exact (hball_sub hu).1.le
    have hball_le_icc :
        ∫ u in Metric.ball u₁ δ, φ u ∂volume ≤ ∫ u in Set.Icc (-2 : ℝ) 4, φ u ∂volume :=
      setIntegral_mono_set hφ_int (ae_of_all _ fun u ↦ mul_self_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hball_icc hx)
    exact lt_of_lt_of_le (mul_pos hc_pos hball_real_pos) (hconst_le.trans hball_le_icc)
  obtain ⟨hN_pos, hN_strict, hrate⟩ :=
    rkhs_iid_covOp_properties hker hA3 hA5 hX_iid hV_iid hXV_ind hpos_cov
  obtain ⟨hmsc, hasc, hpw⟩ := corollary_vnlllleleeemmem isWeightedAdjMatrix_sec5Adj
    connected_supportGraph_sec5Adj hc1 hc2 hc3 f₀ 0 hker hA3 hA4 hA5 hN_pos hN_strict Nat.one_pos
    zero_lt_one (fun _ ↦ le_rfl) summable_zero hrate
  let N : Fin 10 → H →L[ℝ] H := fun j ↦
    bochnerExpect P fun ω ↦ rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, f₀, 0, hker, hA3,
    hinf, hf0_ne, hf0_eq, hker_eq, inferInstance, connected_supportGraph_sec5Adj,
    hc1, hc2, hc3, hA4, hA5, hX_iid, hV_iid, hXV_ind, hpos_cov,
    ⟨N, 1, 1, fun _ ↦ 0, hN_pos, hN_strict, Nat.one_pos, zero_lt_one, fun _ ↦ le_rfl,
      summable_zero, hrate⟩,
    ⟨N, 1, hN_pos, hN_strict, Nat.one_pos, fun g hg_ad hg_bdd j ↦ ?_⟩,
    hmsc, hasc, hpw⟩
  refine summable_zero.congr fun k ↦ (integral_eq_zero_of_ae ?_).symm
  filter_upwards [hrate k j] with ω hω
  let D : H →L[ℝ] H := N j - ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1),
    P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
      prevSigma ℱ (k * 1)] ω
  change ‖D (g k ω)‖ ^ 2 = 0
  have hop : ‖D‖ ^ 2 ≤ 0 := by simpa only [one_mul] using hω
  have hD0 : ‖D‖ = 0 := by nlinarith [norm_nonneg D]
  have h1 : ‖D (g k ω)‖ ≤ 0 := by simpa [hD0] using D.le_opNorm (g k ω)
  have hnorm0 : ‖D (g k ω)‖ = 0 := le_antisymm h1 (norm_nonneg _)
  rw [hnorm0, sq, mul_zero]

end Papers.arxiv_2303_11789

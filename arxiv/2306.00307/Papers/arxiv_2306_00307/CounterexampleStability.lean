module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00307.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to Lemma 3.6 Without Lipschitz Dependence on `f` (`arXiv:2306.00307v3`)

This module proves that Lemma 3.6 (`MinibatchGP.tex:665-677`, Eq. (3.11)) requires explicit
dependence on a uniform Lipschitz modulus `G_f` of `f` on `X`: even on the infinite-dimensional
2D Gaussian RBF RKHS `GaussianRKHS2D` with `0 ∈ X`, `y = 0`, `diam X = 2`, `BoundedDualOps`
(`L = 1`), `RegularObservations` (`U_f = 3`, `H_f = 1`, `μ = 3`), and `M ≤ N` (`N = 16 * M`),
there is no constant `C > 0` depending only on `(lam, beta, r, L, U_f, H_f)` making `modelProx`
`ε`-stable with `ε = C / (M * min lam (gamma - U_f * H_f))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators ProbabilityTheory RealInnerProductSpace Topology

section CounterexampleNLSTLES

private lemma norm_euclid1_sq' (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private def coord0CLM' : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap

private lemma coord0CLM'_apply (v : EuclideanSpace ℝ (Fin 1)) : coord0CLM' v = v 0 := rfl

private lemma hasGradientAt_euclid1_of_hasDerivAt' {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hd : HasDerivAt g g' (x 0)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ g (v 0))
      (WithLp.toLp 2 fun _ ↦ g') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (g ∘ coord0CLM') (g' • coord0CLM') x :=
    HasDerivAt.comp_hasFDerivAt x hd coord0CLM'.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, smul_apply,
    coord0CLM'_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply, mul_comm]

private lemma integrable_of_finite' {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (g : α → ℝ) :
    Integrable g P :=
  Integrable.of_finite

/-- **Counterexample to Lemma 3.6 without Lipschitz dependence on `f`**
(`MinibatchGP.tex:672`, Eq. (3.11)):
even with `0 ∈ X`, `y = 0`, `diam X = 2`, `BoundedDualOps` (`L = 1`),
`RegularObservations` (`U_f = 3`, `H_f = 1`, `μ = 3`), and `M ≤ N`, there is NO constant `C > 0`
depending only on `(lam, beta, r, L, U_f, H_f)` (independent of `(f, X)`) such that
`modelProx` is `ε`-stable with `ε = C / (M * min lam (gamma - U_f * H_f))`. -/
theorem counterexample_nlstles_without_lip :
    ¬ (∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ} (hN : 0 < N) {n : Fin N → ℕ}
        (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ GaussianRKHS2D)
        {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
        {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))},
        BoundedDualOps phi 1 →
        (∀ i, Convex ℝ (X i)) →
        (∀ i, IsCompact (X i)) →
        (∀ i, (0 : EuclideanSpace ℝ (Fin (n i))) ∈ X i) →
        Metric.diam (Optimization.productSet X) = 2 →
        RegularObservations f y X 3 1 →
        ∀ {M : ℕ} (hM : 0 < M), M ≤ N → ∀ {gamma : ℝ}, (3 : ℝ) * 1 < gamma →
          IsModelProxStable hN (sampleObj phi f y 1 1) X gamma M hM
            (C / ((M : ℝ) * min 1 (gamma - 3 * 1)))) := by
  rintro ⟨C, hC, hforall⟩
  let M : ℕ := Nat.ceil (4 * C) + 1
  have hM : 0 < M := Nat.succ_pos _
  let N : ℕ := 16 * M
  have hN : 0 < N := Nat.mul_pos (by decide) hM
  have hMN : M ≤ N := by omega
  let δ : ℝ := 1 / Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge_16 : (16 : ℝ) ≤ N := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp [N]
    push_cast
    linarith
  have hsqrtN_ge_1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := lt_of_lt_of_le zero_lt_one hsqrtN_ge_1
  have hδ_pos : 0 < δ := div_pos zero_lt_one hsqrtN_pos
  have hδ_le_one : δ ≤ 1 := div_le_one_of_le₀ hsqrtN_ge_1 hsqrtN_pos.le
  have hδ_sq : δ ^ 2 = ((N : ℝ))⁻¹ := by
    dsimp [δ]
    rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le, one_div]
  let n : Fin N → ℕ := fun _ ↦ 1
  let phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ GaussianRKHS2D := fun _ _ ↦ 0
  let X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))) :=
    fun _ ↦ {v | v 0 ∈ Set.Icc (-δ) δ}
  let f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ :=
    fun _ v ↦ 1 + v 0 / δ + (v 0) ^ 2 / 2
  have hL : BoundedDualOps phi 1 := by
    rw [boundedDualOps_iff]
    refine ⟨zero_lt_one, fun i ↦ ?_⟩
    rw [dualVecNorm_def, Fin.sum_univ_one]
    simp [phi]
  have hXconv : ∀ i, Convex ℝ (X i) := fun _ _ hx _ hy _ _ ha hb hab ↦
    convex_Icc (-δ) δ hx hy ha hb hab
  have hXc : ∀ i, IsCompact (X i) := by
    intro i
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
    have he_cont : Continuous e :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have heq : X i = e '' Set.Icc (-δ) δ := by
      ext v
      constructor
      · intro hv
        refine ⟨v 0, hv, ?_⟩
        ext j
        fin_cases j
        rfl
      · rintro ⟨t, ht, rfl⟩
        exact ht
    rw [heq]
    exact isCompact_Icc.image he_cont
  have hX0 : ∀ i, (0 : EuclideanSpace ℝ (Fin (n i))) ∈ X i := fun i ↦ by
    simp only [X, Set.mem_Icc]
    exact ⟨neg_nonpos.mpr hδ_pos.le, hδ_pos.le⟩
  have hdiam_le : Metric.diam (Optimization.productSet X) ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [dist_eq_norm]
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin N, ‖(z₁ - z₂) i‖ ^ 2 ≤ 4 * δ ^ 2 := fun i ↦ by
        rcases hz₁ i with ⟨h1l, h1r⟩
        rcases hz₂ i with ⟨h2l, h2r⟩
        rw [PiLp.sub_apply, norm_euclid1_sq', PiLp.sub_apply]
        have habs : |z₁ i 0 - z₂ i 0| ≤ 2 * δ := by
          rw [abs_le]
          constructor <;> linarith
        nlinarith [sq_abs (z₁ i 0 - z₂ i 0), sq_nonneg (|z₁ i 0 - z₂ i 0| - 2 * δ)]
      calc ∑ i : Fin N, ‖(z₁ - z₂) i‖ ^ 2
          ≤ ∑ _i : Fin N, 4 * δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (N : ℝ) * (4 * δ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 4 := by
          rw [hδ_sq]
          field_simp [hN_pos.ne']
        _ = (2 : ℝ) ^ 2 := by norm_num
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hdiam : Metric.diam (Optimization.productSet X) = 2 := by
    refine le_antisymm hdiam_le ?_
    let zPlus : LatentSpace n :=
      WithLp.toLp 2 fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ δ
    let zMinus : LatentSpace n :=
      WithLp.toLp 2 fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ -δ
    have hzPlus : zPlus ∈ Optimization.productSet X := fun _ ↦ by
      simp only [X, Set.mem_Icc, zPlus]
      exact ⟨by linarith, le_refl _⟩
    have hzMinus : zMinus ∈ Optimization.productSet X := fun _ ↦ by
      simp only [X, Set.mem_Icc, zMinus]
      exact ⟨le_refl _, by linarith⟩
    have hdist_sq : dist zPlus zMinus ^ 2 = (2 : ℝ) ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin N, ‖(zPlus - zMinus) i‖ ^ 2 = 4 * δ ^ 2 := fun i ↦ by
        rw [PiLp.sub_apply, norm_euclid1_sq', PiLp.sub_apply]
        simp only [zPlus, zMinus]
        change (δ - -δ) ^ 2 = 4 * δ ^ 2
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hδ_sq]
      field_simp [hN_pos.ne']
      norm_num
    have hdist : dist zPlus zMinus = 2 := by
      nlinarith [dist_nonneg (x := zPlus) (y := zMinus)]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isCompact_productSet hXc).isBounded hzPlus hzMinus
  have hf : RegularObservations f 0 X 3 1 := by
    rw [regularObservations_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro i
      have hfun : f i = fun v ↦ 1 + coord0CLM' v / δ + (coord0CLM' v) ^ 2 / 2 := rfl
      rw [hfun]
      exact (contDiff_const.add (coord0CLM'.contDiff.div_const δ)).add
        ((coord0CLM'.contDiff.pow 2).div_const 2)
    · intro i x hx
      rcases hx with ⟨hxl, hxr⟩
      simp only [f, Pi.zero_apply, sub_zero]
      have hx_abs : |x 0| ≤ δ := abs_le.mpr ⟨hxl, hxr⟩
      have hdiv : |x 0 / δ| ≤ 1 := by
        rw [abs_div, abs_of_pos hδ_pos, div_le_one hδ_pos]
        exact hx_abs
      have hdiv_bounds := abs_le.mp hdiv
      have hsq_le : (x 0) ^ 2 / 2 ≤ 1 / 2 := by
        have h1 : |x 0| ≤ 1 := hx_abs.trans hδ_le_one
        nlinarith [sq_abs (x 0), sq_nonneg (|x 0|)]
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (x 0)]
    · intro i x _ w _
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t / δ + t ^ 2 / 2) (1 / δ + x 0) (x 0) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t / δ) (1 / δ) (x 0) :=
          (hasDerivAt_id (x 0)).div_const δ
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x 0) (x 0) := by
          convert (hasDerivAt_pow 2 (x 0)).div_const 2 using 1
          ring
        convert ((hasDerivAt_const (x 0) (1 : ℝ)).add h1).add h2 using 1
        ring
      have hgrad := (hasGradientAt_euclid1_of_hasDerivAt' (x := x) hd).gradient
      change |f i w - f i x -
          ⟪gradient (fun v : EuclideanSpace ℝ (Fin 1) ↦ 1 + v 0 / δ + (v 0) ^ 2 / 2) x,
            w - x⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖w - x‖ ^ 2
      rw [hgrad, PiLp.inner_apply, Fin.sum_univ_one, norm_euclid1_sq']
      simp only [f, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      have hid :
          (1 + w 0 / δ + w 0 ^ 2 / 2) - (1 + x 0 / δ + x 0 ^ 2 / 2) -
              (w 0 - x 0) * (1 / δ + x 0) =
            (1 / 2 : ℝ) * (w 0 - x 0) ^ 2 := by
        ring
      rw [hid, abs_of_nonneg (by positivity)]
  have hstab := hforall hN phi hL hXconv hXc hX0 hdiam hf hM hMN (gamma := 4) (by norm_num)
  rw [isModelProxStable_def] at hstab
  have hzero_mem : (0 : LatentSpace n) ∈ Optimization.productSet X := fun i ↦ hX0 i
  have hstab0 := hstab 0 hzero_mem
  rw [isModelProxStableAt_def] at hstab0
  have hXn : ∀ i, (X i).Nonempty := fun i ↦ ⟨0, hX0 i⟩
  have hcont : ∀ i, ContinuousOn (f i) (X i) :=
    fun i ↦ ((regularObservations_iff.mp hf).2.2.1 i).continuous.continuousOn
  have hsample_eq : ∀ (u : GaussianRKHS2D) (z : LatentSpace n) (ξ : Fin N),
      sampleObj phi f 0 1 1 u z ξ =
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * (z ξ 0) ^ 2 +
          (1 / 2 : ℝ) * (1 + z ξ 0 / δ + (z ξ 0) ^ 2 / 2) ^ 2 := fun u z ξ ↦ by
    rw [sampleObj_def]
    have hev : evalVec (phi ξ) u = 0 := by
      ext j
      simp [phi]
    rw [hev, zero_sub, norm_neg, norm_euclid1_sq']
    simp only [f, Pi.zero_apply, sub_zero]
  have hsample_nn : ∀ (u : GaussianRKHS2D) (z : LatentSpace n) (ξ : Fin N),
      0 ≤ sampleObj phi f 0 1 1 u z ξ := fun u z ξ ↦ by
    rw [hsample_eq]
    positivity
  have houtside_ge : ∀ (batch : Fin M → Fin N) (ξ' : Fin N), ξ' ∉ Set.range batch →
      (1 / 2 : ℝ) ≤
        sampleObj phi f 0 1 1
          (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).1
          (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).2 ξ' := by
    intro batch ξ' hnot
    obtain ⟨u0, z0, hz0, hmin0⟩ := exists_isMinOn_miniBatchTupleObj phi f 0 batch hM zero_lt_one
      zero_lt_one 4 0 hXc hXn hcont
    have hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
        IsMinOn (fun q ↦ tupleAvgModel (sampleObj phi f 0 1 1) batch q.1 q.2 +
          (4 / 2 : ℝ) * ‖q.2 - 0‖ ^ 2) (Set.univ ×ˢ Optimization.productSet X) p := by
      refine ⟨(u0, z0), ⟨Set.mem_univ _, hz0⟩, ?_⟩
      intro q hq
      have h :
          miniBatchTupleObj phi f 0 1 1 batch u0 z0 + (4 / 2 : ℝ) * ‖z0 - 0‖ ^ 2 ≤
            miniBatchTupleObj phi f 0 1 1 batch q.1 q.2 + (4 / 2 : ℝ) * ‖q.2 - 0‖ ^ 2 :=
        hmin0 hq
      rw [← tupleAvgModel_sampleObj phi f 0 1 1 hM batch u0 z0,
        ← tupleAvgModel_sampleObj phi f 0 1 1 hM batch q.1 q.2] at h
      exact h
    set p := modelProx (sampleObj phi f 0 1 1) X 4 batch 0
    let zAlt : LatentSpace n := WithLp.toLp 2 (Function.update p.2.ofLp ξ' 0)
    have hzAlt_mem : zAlt ∈ Optimization.productSet X := by
      intro i
      by_cases hi : i = ξ'
      · subst hi
        simpa [zAlt] using hX0 i
      · simpa [zAlt, hi] using (modelProx_snd_mem hex) i
    have hmin :
        tupleAvgModel (sampleObj phi f 0 1 1) batch p.1 p.2 + (4 / 2 : ℝ) * ‖p.2 - 0‖ ^ 2 ≤
          tupleAvgModel (sampleObj phi f 0 1 1) batch p.1 zAlt + (4 / 2 : ℝ) * ‖zAlt - 0‖ ^ 2 :=
      isMinOn_modelProx hex (Set.mk_mem_prod (Set.mem_univ p.1) hzAlt_mem)
    have havg_eq :
        tupleAvgModel (sampleObj phi f 0 1 1) batch p.1 zAlt =
          tupleAvgModel (sampleObj phi f 0 1 1) batch p.1 p.2 := by
      rw [tupleAvgModel_def, tupleAvgModel_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjne : batch j ≠ ξ' := fun heq ↦ hnot ⟨j, heq⟩
      rw [hsample_eq, hsample_eq]
      simp [zAlt, Function.update_of_ne hjne]
    rw [havg_eq] at hmin
    have hprox_le : ‖p.2 - 0‖ ^ 2 ≤ ‖zAlt - 0‖ ^ 2 := by linarith only [hmin]
    simp only [sub_zero] at hprox_le
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hprox_le
    have hsum_diff :
        ∑ i : Fin N, ‖zAlt i‖ ^ 2 = (∑ i : Fin N, ‖p.2 i‖ ^ 2) - ‖p.2 ξ'‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ξ'),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖p.2 i‖ ^ 2) (Finset.mem_univ ξ')]
      have h0 : ‖zAlt ξ'‖ ^ 2 = 0 := by simp [zAlt]
      have hrest :
          ∑ i ∈ Finset.univ.erase ξ', ‖zAlt i‖ ^ 2 =
            ∑ i ∈ Finset.univ.erase ξ', ‖p.2 i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [zAlt, Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [h0, hrest]
      ring
    rw [hsum_diff] at hprox_le
    have hpξ : p.2 ξ' 0 = 0 := by
      have hnorm0 : ‖p.2 ξ'‖ ^ 2 = 0 := le_antisymm (by linarith only [hprox_le]) (sq_nonneg _)
      rw [norm_euclid1_sq'] at hnorm0
      exact sq_eq_zero_iff.mp hnorm0
    rw [hsample_eq, hpξ]
    have hu_nn : 0 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 := by positivity
    have heq : (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * (0 : ℝ) ^ 2 +
        (1 / 2 : ℝ) * (1 + 0 / δ + (0 : ℝ) ^ 2 / 2) ^ 2 = (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + 1 / 2 := by
      ring
    rw [heq]
    linarith only [hu_nn]
  have hreplace_le : ∀ (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N),
      sampleObj phi f 0 1 1
          (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry batch i ξ') 0).1
          (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry batch i ξ') 0).2 ξ' ≤
        3 / 16 := by
    intro batch i ξ'
    let b' := replaceEntry batch i ξ'
    obtain ⟨u0, z0, hz0, hmin0⟩ := exists_isMinOn_miniBatchTupleObj phi f 0 b' hM zero_lt_one
      zero_lt_one 4 0 hXc hXn hcont
    have hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
        IsMinOn (fun q ↦ tupleAvgModel (sampleObj phi f 0 1 1) b' q.1 q.2 +
          (4 / 2 : ℝ) * ‖q.2 - 0‖ ^ 2) (Set.univ ×ˢ Optimization.productSet X) p := by
      refine ⟨(u0, z0), ⟨Set.mem_univ _, hz0⟩, ?_⟩
      intro q hq
      have h :
          miniBatchTupleObj phi f 0 1 1 b' u0 z0 + (4 / 2 : ℝ) * ‖z0 - 0‖ ^ 2 ≤
            miniBatchTupleObj phi f 0 1 1 b' q.1 q.2 + (4 / 2 : ℝ) * ‖q.2 - 0‖ ^ 2 :=
        hmin0 hq
      rw [← tupleAvgModel_sampleObj phi f 0 1 1 hM b' u0 z0,
        ← tupleAvgModel_sampleObj phi f 0 1 1 hM b' q.1 q.2] at h
      exact h
    set p_i := modelProx (sampleObj phi f 0 1 1) X 4 b' 0
    have hp_i_mem : p_i.2 ∈ Optimization.productSet X := modelProx_snd_mem hex
    have hmin_u0 :
        tupleAvgModel (sampleObj phi f 0 1 1) b' p_i.1 p_i.2 + (4 / 2 : ℝ) * ‖p_i.2 - 0‖ ^ 2 ≤
          tupleAvgModel (sampleObj phi f 0 1 1) b' 0 p_i.2 + (4 / 2 : ℝ) * ‖p_i.2 - 0‖ ^ 2 :=
      isMinOn_modelProx hex (Set.mk_mem_prod (Set.mem_univ (0 : GaussianRKHS2D)) hp_i_mem)
    have havg_u0 :
        tupleAvgModel (sampleObj phi f 0 1 1) b' p_i.1 p_i.2 =
          (1 / 2 : ℝ) * ‖p_i.1‖ ^ 2 + tupleAvgModel (sampleObj phi f 0 1 1) b' 0 p_i.2 := by
      rw [tupleAvgModel_def, tupleAvgModel_def]
      have hterm : ∀ j : Fin M,
          sampleObj phi f 0 1 1 p_i.1 p_i.2 (b' j) =
            (1 / 2 : ℝ) * ‖p_i.1‖ ^ 2 + sampleObj phi f 0 1 1 0 p_i.2 (b' j) := fun j ↦ by
        rw [hsample_eq, hsample_eq]
        simp [norm_zero]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      field_simp [hMne]
    rw [havg_u0] at hmin_u0
    have hu_zero : ‖p_i.1‖ = 0 := by
      have hsq : ‖p_i.1‖ ^ 2 ≤ 0 := by linarith only [hmin_u0]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -δ
    have hw₀_mem : w₀ ∈ X ξ' := by
      simp only [X, Set.mem_Icc, w₀]
      exact ⟨le_refl _, by linarith⟩
    let zAlt : LatentSpace n := WithLp.toLp 2 (Function.update p_i.2.ofLp ξ' w₀)
    have hzAlt_mem : zAlt ∈ Optimization.productSet X := by
      intro k
      by_cases hk : k = ξ'
      · subst hk
        simpa [zAlt] using hw₀_mem
      · simpa [zAlt, hk] using hp_i_mem k
    have hmin_w :
        tupleAvgModel (sampleObj phi f 0 1 1) b' p_i.1 p_i.2 + (4 / 2 : ℝ) * ‖p_i.2 - 0‖ ^ 2 ≤
          tupleAvgModel (sampleObj phi f 0 1 1) b' 0 zAlt + (4 / 2 : ℝ) * ‖zAlt - 0‖ ^ 2 :=
      isMinOn_modelProx hex (Set.mk_mem_prod (Set.mem_univ (0 : GaussianRKHS2D)) hzAlt_mem)
    let g1d : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * (1 + t / δ + t ^ 2 / 2) ^ 2
    have hsample_u0 : ∀ (z : LatentSpace n) (ξ : Fin N),
        sampleObj phi f 0 1 1 0 z ξ = g1d (z ξ 0) := fun z ξ ↦ by
      rw [hsample_eq]
      simp [g1d]
    have hp_i_sample0 : sampleObj phi f 0 1 1 p_i.1 p_i.2 ξ' = g1d (p_i.2 ξ' 0) := by
      rw [hsample_eq, hu_zero]
      simp [g1d]
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ b' j = ξ'
    have hi_mem : i ∈ S := by
      simp [S, b']
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi_mem⟩)
    have hS_ge_one : (1 : ℝ) ≤ S.card := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨i, hi_mem⟩)
    have havg_diff :
        tupleAvgModel (sampleObj phi f 0 1 1) b' p_i.1 p_i.2 -
            tupleAvgModel (sampleObj phi f 0 1 1) b' 0 zAlt ≥
          ((S.card : ℝ) / (M : ℝ)) * (g1d (p_i.2 ξ' 0) - g1d (-δ)) := by
      rw [havg_u0, tupleAvgModel_def, tupleAvgModel_def]
      have hu_sq : 0 ≤ (1 / 2 : ℝ) * ‖p_i.1‖ ^ 2 := by positivity
      have hsum_sub :
          ∑ j : Fin M, (sampleObj phi f 0 1 1 0 p_i.2 (b' j) -
              sampleObj phi f 0 1 1 0 zAlt (b' j)) =
            (S.card : ℝ) * (g1d (p_i.2 ξ' 0) - g1d (-δ)) := by
        have hcongr : ∀ j : Fin M,
            sampleObj phi f 0 1 1 0 p_i.2 (b' j) - sampleObj phi f 0 1 1 0 zAlt (b' j) =
              if b' j = ξ' then g1d (p_i.2 ξ' 0) - g1d (-δ) else 0 := fun j ↦ by
          by_cases hj : b' j = ξ'
          · simp [hj, hsample_u0, zAlt, w₀]
          · simp [hj, hsample_u0, zAlt]
        simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hM_nn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
      have hdiff_eq :
          (M : ℝ)⁻¹ * ∑ j : Fin M, sampleObj phi f 0 1 1 0 p_i.2 (b' j) -
              (M : ℝ)⁻¹ * ∑ j : Fin M, sampleObj phi f 0 1 1 0 zAlt (b' j) =
            ((S.card : ℝ) / (M : ℝ)) * (g1d (p_i.2 ξ' 0) - g1d (-δ)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, hsum_sub]
        ring
      linarith only [hu_sq, hdiff_eq]
    have hprox_diff :
        (4 / 2 : ℝ) * ‖p_i.2 - 0‖ ^ 2 - (4 / 2 : ℝ) * ‖zAlt - 0‖ ^ 2 =
          2 * (p_i.2 ξ' 0) ^ 2 - 2 * δ ^ 2 := by
      simp only [sub_zero]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have h1 :
          ∑ k : Fin N, ‖p_i.2 k‖ ^ 2 =
            ‖p_i.2 ξ'‖ ^ 2 + ∑ k ∈ Finset.univ.erase ξ', ‖p_i.2 k‖ ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ ‖p_i.2 k‖ ^ 2) (Finset.mem_univ ξ')).symm
      have h2 :
          ∑ k : Fin N, ‖zAlt k‖ ^ 2 =
            ‖zAlt ξ'‖ ^ 2 + ∑ k ∈ Finset.univ.erase ξ', ‖zAlt k‖ ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ ‖zAlt k‖ ^ 2) (Finset.mem_univ ξ')).symm
      have hrest :
          ∑ k ∈ Finset.univ.erase ξ', ‖zAlt k‖ ^ 2 =
            ∑ k ∈ Finset.univ.erase ξ', ‖p_i.2 k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [zAlt, Function.update_of_ne (Finset.mem_erase.mp hk).1]
      have hw_sq : ‖zAlt ξ'‖ ^ 2 = δ ^ 2 := by
        have hzξ : zAlt ξ' = w₀ := by simp [zAlt]
        rw [hzξ, norm_euclid1_sq']
        simp [w₀]
      have hp_sq : ‖p_i.2 ξ'‖ ^ 2 = (p_i.2 ξ' 0) ^ 2 := norm_euclid1_sq' _
      rw [h1, h2, hrest, hw_sq, hp_sq]
      ring
    have hcomb : ((S.card : ℝ) / (M : ℝ)) * (g1d (p_i.2 ξ' 0) - g1d (-δ)) ≤ 2 * δ ^ 2 := by
      have hp_sq_nn : 0 ≤ 2 * (p_i.2 ξ' 0) ^ 2 := by positivity
      linarith only [hmin_w, havg_diff, hprox_diff, hp_sq_nn]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hscale : g1d (p_i.2 ξ' 0) - g1d (-δ) ≤ ((M : ℝ) / (S.card : ℝ)) * (2 * δ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hcomb (div_nonneg hM_pos.le hS_pos.le)
      have hcancel :
          ((M : ℝ) / (S.card : ℝ)) * (((S.card : ℝ) / (M : ℝ)) * (g1d (p_i.2 ξ' 0) - g1d (-δ))) =
            g1d (p_i.2 ξ' 0) - g1d (-δ) := by
        field_simp [hM_pos.ne', hS_pos.ne']
      rwa [hcancel] at h1
    have hMS_le : (M : ℝ) / (S.card : ℝ) ≤ M := div_le_self hM_pos.le hS_ge_one
    have hM_delta : (M : ℝ) * (2 * δ ^ 2) = 1 / 8 := by
      rw [hδ_sq]
      dsimp [N]
      push_cast
      field_simp [hM_pos.ne']
      ring
    have hg1d_neg : g1d (-δ) ≤ 1 / 16 := by
      dsimp [g1d]
      have hcancel : 1 + (-δ) / δ + (-δ) ^ 2 / 2 = δ ^ 2 / 2 := by
        field_simp [hδ_pos.ne']
        ring
      rw [hcancel]
      have hδ_sq_le : δ ^ 2 ≤ 1 / 16 := by
        rw [hδ_sq, one_div]
        exact inv_anti₀ (by norm_num) hN_ge_16
      have hsq_sq : (δ ^ 2 / 2) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
        have ha : 0 ≤ δ ^ 2 / 2 := by positivity
        have hb : δ ^ 2 / 2 ≤ 1 / 32 := by linarith only [hδ_sq_le]
        nlinarith only [ha, hb]
      rw [neg_sq]
      linarith only [hδ_sq_le, hsq_sq]
    have hbd1 : ((M : ℝ) / (S.card : ℝ)) * (2 * δ ^ 2) ≤ 1 / 8 := by
      calc ((M : ℝ) / (S.card : ℝ)) * (2 * δ ^ 2)
          ≤ (M : ℝ) * (2 * δ ^ 2) := mul_le_mul_of_nonneg_right hMS_le (by positivity)
        _ = 1 / 8 := hM_delta
    rw [hp_i_sample0]
    linarith only [hscale, hg1d_neg, hbd1]
  let μ := ((uniformBatchMeasure N M hN).prod (uniformBatchMeasure N M hN)).prod
    (ProbabilityTheory.uniformFinMeasure M hM)
  let g : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M → ℝ := fun q ↦
    sampleObj phi f 0 1 1
        (modelProx (sampleObj phi f 0 1 1) X 4 q.1.1 0).1
        (modelProx (sampleObj phi f 0 1 1) X 4 q.1.1 0).2 (q.1.2 q.2) -
      sampleObj phi f 0 1 1
        (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry q.1.1 q.2 (q.1.2 q.2)) 0).1
        (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry q.1.1 q.2 (q.1.2 q.2)) 0).2
        (q.1.2 q.2)
  have hinner_ge : ∀ (batch : Fin M → Fin N) (i : Fin M),
      (9 / 32 : ℝ) ≤
        ∫ batch' : Fin M → Fin N,
          (sampleObj phi f 0 1 1
              (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).1
              (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).2 (batch' i) -
            sampleObj phi f 0 1 1
              (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry batch i (batch' i)) 0).1
              (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry batch i (batch' i)) 0).2
              (batch' i))
          ∂(uniformBatchMeasure N M hN) := by
    intro batch i
    let F : Fin N → ℝ := fun ξ' ↦
      sampleObj phi f 0 1 1
          (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).1
          (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).2 ξ' -
        sampleObj phi f 0 1 1
          (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry batch i ξ') 0).1
          (modelProx (sampleObj phi f 0 1 1) X 4 (replaceEntry batch i ξ') 0).2 ξ'
    have hmp : MeasurePreserving (fun batch' : Fin M → Fin N ↦ batch' i)
        (uniformBatchMeasure N M hN) (ProbabilityTheory.uniformFinMeasure N hN) := by
      rw [uniformBatchMeasure_def]
      exact MeasureTheory.measurePreserving_eval
        (fun _ : Fin M ↦ ProbabilityTheory.uniformFinMeasure N hN) i
    have hmap : ∫ batch' : Fin M → Fin N, F (batch' i) ∂(uniformBatchMeasure N M hN) =
        ∫ ξ' : Fin N, F ξ' ∂(ProbabilityTheory.uniformFinMeasure N hN) := by
      rw [← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    change (9 / 32 : ℝ) ≤ ∫ batch' : Fin M → Fin N, F (batch' i) ∂(uniformBatchMeasure N M hN)
    rw [hmap, ProbabilityTheory.integral_uniformFinMeasure N hN]
    let R : Finset (Fin N) := Finset.univ.image batch
    have hR_card : R.card ≤ M := by
      calc R.card ≤ Finset.univ.card := Finset.card_image_le
        _ = M := Fintype.card_fin M
    have hF_out : ∀ ξ' ∈ Finset.univ \ R, (5 / 16 : ℝ) ≤ F ξ' := fun ξ' hξ' ↦ by
      have hnot : ξ' ∉ Set.range batch := by
        rintro ⟨j, rfl⟩
        exact (Finset.mem_sdiff.mp hξ').2 (Finset.mem_image_of_mem batch (Finset.mem_univ j))
      have h1 := houtside_ge batch ξ' hnot
      have h2 := hreplace_le batch i ξ'
      dsimp [F]
      linarith only [h1, h2]
    have hF_in : ∀ ξ' ∈ R, (-3 / 16 : ℝ) ≤ F ξ' := fun ξ' _ ↦ by
      have h1 := hsample_nn (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).1
        (modelProx (sampleObj phi f 0 1 1) X 4 batch 0).2 ξ'
      have h2 := hreplace_le batch i ξ'
      dsimp [F]
      linarith only [h1, h2]
    have hsplit : ∑ ξ' : Fin N, F ξ' = (∑ ξ' ∈ Finset.univ \ R, F ξ') + ∑ ξ' ∈ R, F ξ' := by
      rw [← Finset.sum_sdiff (Finset.subset_univ R), add_comm]
    have hs1 : ((Finset.univ \ R).card : ℝ) * (5 / 16 : ℝ) ≤ ∑ ξ' ∈ Finset.univ \ R, F ξ' := by
      calc ((Finset.univ \ R).card : ℝ) * (5 / 16 : ℝ)
          = ∑ _ξ' ∈ Finset.univ \ R, (5 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ' ∈ Finset.univ \ R, F ξ' := Finset.sum_le_sum hF_out
    have hs2 : (R.card : ℝ) * (-3 / 16 : ℝ) ≤ ∑ ξ' ∈ R, F ξ' := by
      calc (R.card : ℝ) * (-3 / 16 : ℝ)
          = ∑ _ξ' ∈ R, (-3 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ' ∈ R, F ξ' := Finset.sum_le_sum hF_in
    have hcard_sdiff : ((Finset.univ \ R).card : ℝ) = (N : ℝ) - (R.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub (by calc R.card ≤ Finset.univ.card := Finset.card_image_le
        _ = M := Fintype.card_fin M
        _ ≤ N := hMN)]
    have hR_le : (R.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR_card
    have hN_eq : (N : ℝ) = 16 * (M : ℝ) := by
      dsimp [N]
      push_cast
      rfl
    have hsum_ge : (9 / 32 : ℝ) * (N : ℝ) ≤ ∑ ξ' : Fin N, F ξ' := by
      rw [hsplit]
      have : ((Finset.univ \ R).card : ℝ) * (5 / 16 : ℝ) + (R.card : ℝ) * (-3 / 16 : ℝ) ≥
          (9 / 32 : ℝ) * (N : ℝ) := by
        rw [hcard_sdiff, hN_eq]
        linarith only [hR_le]
      linarith only [hs1, hs2, this]
    calc (9 / 32 : ℝ) = (N : ℝ)⁻¹ * ((9 / 32 : ℝ) * (N : ℝ)) := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * ∑ ξ' : Fin N, F ξ' :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hint_ge : (9 / 32 : ℝ) ≤ ∫ q, g q ∂μ := by
    let P_B := uniformBatchMeasure N M hN
    let P_i := ProbabilityTheory.uniformFinMeasure M hM
    have hint1 : Integrable g μ := integrable_of_finite' μ g
    have hint_g :
        ∫ q, g q ∂μ =
          ∫ i : Fin M, ∫ batch : Fin M → Fin N, ∫ batch' : Fin M → Fin N,
            g ((batch, batch'), i) ∂P_B ∂P_B ∂P_i := by
      dsimp [μ, P_B, P_i]
      rw [integral_prod_symm _ hint1]
      refine integral_congr_ae (Eventually.of_forall fun i ↦ ?_)
      exact integral_prod (fun p ↦ g (p, i)) (integrable_of_finite' (P_B.prod P_B) _)
    rw [hint_g]
    have hstep1 : ∀ (i : Fin M) (batch : Fin M → Fin N),
        (9 / 32 : ℝ) ≤ ∫ batch' : Fin M → Fin N, g ((batch, batch'), i) ∂P_B :=
      fun i batch ↦ hinner_ge batch i
    have hstep2 : ∀ i : Fin M,
        (9 / 32 : ℝ) ≤ ∫ batch : Fin M → Fin N, ∫ batch' : Fin M → Fin N,
          g ((batch, batch'), i) ∂P_B ∂P_B := fun i ↦ by
      have hm := integral_mono (integrable_const (9 / 32 : ℝ))
        (integrable_of_finite' P_B _) (hstep1 i)
      rwa [integral_const, probReal_univ, one_smul] at hm
    have hm := integral_mono (integrable_const (9 / 32 : ℝ))
      (integrable_of_finite' P_i _) hstep2
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hstab_bd := hstab0.2
  change |∫ q, g q ∂μ| ≤ C / ((M : ℝ) * min 1 (4 - 3 * 1)) at hstab_bd
  have hmin1 : min (1 : ℝ) (4 - 3 * 1) = 1 := min_eq_left (by norm_num)
  rw [hmin1, mul_one] at hstab_bd
  have hM_ge : 4 * C + 1 ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith only [Nat.le_ceil (4 * C)]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hCM : C / (M : ℝ) < 9 / 32 := by
    rw [div_lt_iff₀ hM_pos]
    linarith only [hC, hM_ge]
  have hle_abs : (9 / 32 : ℝ) ≤ |∫ q, g q ∂μ| := hint_ge.trans (le_abs_self _)
  linarith only [hstab_bd, hCM, hle_abs]

end CounterexampleNLSTLES

end Papers.arxiv_2306_00307

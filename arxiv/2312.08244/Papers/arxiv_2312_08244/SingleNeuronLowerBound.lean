module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08244.Defs

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GordonMinimaxTail
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2312_08244.RandomDual
import Papers.arxiv_2312_08244.RandomDualComparison
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Single-Neuron (`d = 1`) Gordon Lower Bound and Almost-Sure Capacity Sharpness

Gordan–Farkas hemisphere duality, finite-scale exponential decay of memorization failure for
sample-to-dimension ratios below `2`, and the Borel–Cantelli almost-sure lower bound
`2 ≤ asymptoticScaledCapacity 1 ω` on `stdGaussianScaleArray 1`, all proved under standard Lean
axioms.

## Main declarations

* `exists_exp_bound_and_tendsto_memorizesAllOnes_one`.
* `ae_two_le_asymptoticScaledCapacity_one`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  `\label{sec:ubrdt}`, `\label{eq:ta37}`.
-/

public section

namespace Papers.arxiv_2312_08244

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

@[local fun_prop]
private lemma continuous_finset_sum_sn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs]; simp [Measure.real]

private lemma memLp_two_stdGaussian_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) : MemLp f 2 (stdGaussian E) := by
  have h := ((ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    hf).memLp 2).add (memLp_const (∫ y, f y ∂stdGaussian E))
  have hfn : (fun x : E ↦ f x - ∫ y, f y ∂stdGaussian E) +
      (fun _ : E ↦ ∫ y, f y ∂stdGaussian E) = f := by
    ext x; simp [Pi.add_apply]
  exact hfn ▸ h

private abbrev NonnegUnitSphere (m : ℕ) : Type :=
  {lam : Fin m → ℝ // (∀ k : Fin m, 0 ≤ lam k) ∧ ‖WithLp.toLp 2 lam‖ = 1}

private lemma nonempty_nonnegUnitSphere {m : ℕ} (hm : 1 ≤ m) : Nonempty (NonnegUnitSphere m) := by
  let k₀ : Fin m := ⟨0, hm⟩
  refine ⟨⟨fun k ↦ if k = k₀ then 1 else 0, fun k ↦ by dsimp; split_ifs <;> positivity, ?_⟩⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private def finToEuclidean (m : ℕ) : (Fin m → ℝ) ≃ₜ EuclideanSpace ℝ (Fin m) where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_toLp 2 _
  continuous_invFun := PiLp.continuous_ofLp 2 _

private instance instCompactSpaceNonnegUnitSphere (m : ℕ) :
    CompactSpace (NonnegUnitSphere m) := by
  have heq : {lam : Fin m → ℝ | (∀ k : Fin m, 0 ≤ lam k) ∧ ‖WithLp.toLp 2 lam‖ = 1} =
      (⋂ k : Fin m, {lam : Fin m → ℝ | 0 ≤ lam k}) ∩
        ((finToEuclidean m) ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      mem_sphere_zero_iff_norm, finToEuclidean, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  have hcomp : IsCompact
      {lam : Fin m → ℝ | (∀ k : Fin m, 0 ≤ lam k) ∧ ‖WithLp.toLp 2 lam‖ = 1} := by
    rw [heq]
    exact ((finToEuclidean m).isCompact_preimage.mpr (isCompact_sphere 0 1)).inter_left
      (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
  exact ⟨isCompact_iff_isCompact_univ.mp hcomp⟩

private lemma gordan_not_memorizesAllOnes_one_iff {δ m : ℕ} (hm : 1 ≤ m)
    (X : Matrix (Fin m) (Fin (1 * δ)) ℝ) :
    ¬ MemorizesAllOnes 1 δ m X ↔
      ∃ lam : NonnegUnitSphere m,
        ∑ k : Fin m, lam.1 k • (WithLp.toLp 2 fun u : Fin δ ↦ X k (blockIndex 0 u)) = 0 := by
  let rowVec : Fin m → EuclideanSpace ℝ (Fin δ) :=
    fun k ↦ WithLp.toLp 2 fun u : Fin δ ↦ X k (blockIndex 0 u)
  have hmem_iff : MemorizesAllOnes 1 δ m X ↔
      ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin δ)) 1,
        ∀ k : Fin m, 0 < @inner ℝ _ _ (rowVec k) w.1 := by
    rw [memorizesAllOnes_iff]
    constructor
    · rintro ⟨z, hz⟩; refine ⟨z 0, fun k ↦ ?_⟩
      have hk := hz k; rw [committeeOutput_apply, Fin.sum_univ_one] at hk
      have hpos : 0 < (tcmWeightMatrix z *ᵥ X k) 0 := by
        by_contra! hle; rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Real.sign_of_neg hlt, Real.sign_neg, Real.sign_one] at hk; linarith
        · rw [heq, Real.sign_zero, Real.sign_zero] at hk; linarith
      rw [tcmWeightMatrix_mulVec_apply] at hpos
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have hc : (∑ u : Fin δ, (z 0).1 u * X k (blockIndex 0 u)) =
          ∑ u : Fin δ, X k (blockIndex 0 u) * (z 0).1 u :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    · rintro ⟨w, hw⟩; refine ⟨fun _ ↦ w, fun k ↦ ?_⟩
      rw [committeeOutput_apply, Fin.sum_univ_one, tcmWeightMatrix_mulVec_apply]
      have hk : 0 < ∑ u : Fin δ, w.1 u * X k (blockIndex 0 u) := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, rowVec] using hw k
      have hc : (∑ u : Fin δ, w.1 u * X k (blockIndex 0 u)) =
          ∑ u : Fin δ, X k (blockIndex 0 u) * w.1 u :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hpos : 0 < ∑ u : Fin δ, X k (blockIndex 0 u) * w.1 u := hc ▸ hk
      rw [Real.sign_of_pos hpos, Real.sign_one]
  rw [hmem_iff]
  constructor
  · intro hnot
    let Δ : Set (Fin m → ℝ) := {μ | (∀ k : Fin m, 0 ≤ μ k) ∧ ∑ k : Fin m, μ k = 1}
    have hΔ_conv : Convex ℝ Δ := fun μ₁ ⟨h₁0, h₁1⟩ μ₂ ⟨h₂0, h₂1⟩ a b ha hb hab ↦
      ⟨fun k ↦ add_nonneg (mul_nonneg ha (h₁0 k)) (mul_nonneg hb (h₂0 k)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, h₁1, h₂1, mul_one, hab]⟩
    have hΔ_eq : Δ = (⋂ k : Fin m, {μ : Fin m → ℝ | 0 ≤ μ k}) ∩
        {μ : Fin m → ℝ | ∑ k : Fin m, μ k = 1} := by
      ext μ; simp [Δ]
    have hΔ_comp : IsCompact Δ := by
      rw [hΔ_eq]
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc
      refine hbox.of_isClosed_subset
        ((isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
          (isClosed_eq (continuous_finset_sum_sn Finset.univ fun k _ ↦ continuous_apply k)
            continuous_const))
        fun μ hμ k _ ↦ by
          simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hμ
          exact ⟨hμ.1 k,
            (Finset.single_le_sum (fun i _ ↦ hμ.1 i) (Finset.mem_univ k)).trans_eq hμ.2⟩
    let L : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin δ) :=
      ∑ k : Fin m, (ContinuousLinearMap.proj k).smulRight (rowVec k)
    have hL_apply (μ : Fin m → ℝ) : L μ = ∑ k : Fin m, μ k • rowVec k := by simp [L]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin δ)) ∈ L '' Δ := by
      by_contra h0_not
      obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed
        (hΔ_conv.linear_image L.toLinearMap) (hΔ_comp.image L.continuous).isClosed h0_not
      rw [map_zero] at hf0
      let y : EuclideanSpace ℝ (Fin δ) := (InnerProductSpace.toDual ℝ _).symm f
      have hy_pos (k : Fin m) : 0 < @inner ℝ _ _ (rowVec k) y := by
        have he_mem : Pi.single k (1 : ℝ) ∈ Δ := ⟨fun i ↦ by
          by_cases hik : i = k <;> [subst hik; skip] <;> simp [*], by simp⟩
        have hLk : L (Pi.single k 1) = rowVec k := by
          rw [hL_apply, Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · simp
        have hfk := hfu (rowVec k) ⟨Pi.single k 1, he_mem, hLk⟩
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; linarith
      have hy_ne : y ≠ 0 := fun hy0 ↦
        lt_irrefl 0 (by simpa [hy0] using hy_pos ⟨0, hm⟩)
      exact hnot ⟨⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]⟩, fun k ↦ by
        change 0 < @inner ℝ _ _ (rowVec k) (‖y‖⁻¹ • y); rw [inner_smul_right]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hy_ne)) (hy_pos k)⟩
    rcases h0_mem with ⟨μ, ⟨hμ0, hμ1⟩, hLμ⟩; rw [hL_apply] at hLμ
    have hμ_ne : WithLp.toLp 2 μ ≠ 0 := fun h0 ↦ by
      have hz : μ = 0 := funext fun k ↦ congr_fun (congr_arg WithLp.ofLp h0) k
      simp [hz] at hμ1
    let c := ‖WithLp.toLp 2 μ‖; have hc_pos : 0 < c := norm_pos_iff.mpr hμ_ne
    refine ⟨⟨fun k ↦ c⁻¹ * μ k, fun k ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hμ0 k), ?_⟩, ?_⟩
    · rw [show (WithLp.toLp 2 fun k ↦ c⁻¹ * μ k) = c⁻¹ • WithLp.toLp 2 μ from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_pos.ne']
    · change ∑ k : Fin m, (c⁻¹ * μ k) • rowVec k = 0
      simp_rw [mul_smul, ← Finset.smul_sum, hLμ, smul_zero]
  · rintro ⟨lam, hlam⟩ ⟨w, hw⟩
    obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀ : Fin m, lam.1 k₀ ≠ 0 := by
      by_contra! hall
      have h0 : WithLp.toLp 2 lam.1 = 0 := by ext k; exact hall k
      have hn := lam.2.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hsum_pos : 0 < ∑ k : Fin m, lam.1 k * @inner ℝ _ _ (rowVec k) w.1 :=
      Finset.sum_pos' (fun k _ ↦ mul_nonneg (lam.2.1 k) (hw k).le)
        ⟨k₀, Finset.mem_univ k₀, mul_pos (lt_of_le_of_ne (lam.2.1 k₀) hk₀_ne.symm) (hw k₀)⟩
    have hsum_zero : ∑ k : Fin m, lam.1 k * @inner ℝ _ _ (rowVec k) w.1 = 0 := by
      simp_rw [← real_inner_smul_left]; rw [← sum_inner, hlam, inner_zero_left]
    linarith

private lemma integrable_sq_gaussianReal_zero_one :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
  (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq

private lemma integral_sq_negPart_gaussianReal :
    ∫ x : ℝ, (max (-x) 0) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  let eNeg : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hneg : MeasurePreserving eNeg (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨eNeg.measurable,
      by simpa [eNeg] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hint_neg : Integrable (fun x : ℝ ↦ (max (-x) 0) ^ 2) (gaussianReal 0 1) := by
    refine integrable_sq_gaussianReal_zero_one.mono'
      ((continuous_neg.max continuous_const).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left (neg_nonneg.mpr hx)]; ring_nf; rfl
    · rw [max_eq_right (neg_nonpos.mpr hx), zero_pow two_ne_zero]; exact sq_nonneg x
  have hint_pos : Integrable (fun x : ℝ ↦ (max x 0) ^ 2) (gaussianReal 0 1) :=
    (hneg.integrable_comp_of_integrable hint_neg).congr
      (Eventually.of_forall fun x ↦ by simp [eNeg])
  have hsymm : ∫ x : ℝ, (max x 0) ^ 2 ∂gaussianReal 0 1 =
      ∫ x : ℝ, (max (-x) 0) ^ 2 ∂gaussianReal 0 1 := by
    simpa [eNeg] using hneg.integral_comp' (fun x : ℝ ↦ (max (-x) 0) ^ 2)
  have hsum_pt (x : ℝ) : (max x 0) ^ 2 + (max (-x) 0) ^ 2 = x ^ 2 := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  have htot : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hadd := integral_add hint_pos hint_neg
  change (∫ x, ((max x 0) ^ 2 + (max (-x) 0) ^ 2) ∂gaussianReal 0 1) = _ at hadd
  simp_rw [hsum_pt] at hadd; linarith

private lemma gordon_failure_bound_one {δ m₀ : ℕ} (hδ1 : 1 ≤ δ) {η : ℝ} (hη : 0 < η)
    (hgap : 2 * η * √(δ : ℝ) ≤ √(max 0 ((δ : ℝ) - 1)) - √((m₀ : ℝ) / 2)) :
    (TauCeti.Probability.stdGaussianMatrix m₀ (1 * δ)).real
      {X | ¬ MemorizesAllOnes 1 δ m₀ X} ≤ 4 * Real.exp (-(η ^ 2 / 4) * (δ : ℝ)) := by
  rcases Nat.eq_zero_or_pos m₀ with rfl | hm1
  · have hemp : {X : Matrix (Fin 0) (Fin (1 * δ)) ℝ | ¬ MemorizesAllOnes 1 δ 0 X} = ∅ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact memorizesAllOnes_zero hδ1 X
    rw [hemp, measureReal_empty]; positivity
  · have : Nonempty (NonnegUnitSphere m₀) := nonempty_nonnegUnitSphere hm1
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin δ)) 1) :=
      ⟨⟨EuclideanSpace.single ⟨0, hδ1⟩ 1, by simp⟩⟩
    let I := NonnegUnitSphere m₀
    let J := Metric.sphere (0 : EuclideanSpace ℝ (Fin δ)) 1
    let ι₁ := (Fin m₀ × Fin δ) ⊕ Fin 1
    let ι₂ := Fin m₀ ⊕ Fin δ
    let A : I → J → ι₁ → ℝ := fun lam w a ↦ match a with
      | Sum.inl ⟨k, u⟩ => lam.1 k * w.1 u
      | Sum.inr _ => 1
    let B : I → J → ι₂ → ℝ := fun lam w b ↦ match b with
      | Sum.inl k => lam.1 k
      | Sum.inr u => w.1 u
    let c₀ : I → J → ℝ := fun _ _ ↦ 0
    have hA_cont (a : ι₁) : Continuous fun q : I × J ↦ A q.1 q.2 a := by
      cases a with
      | inl r =>
        rcases r with ⟨k, u⟩
        exact (((continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)).mul
          (((continuous_apply u).comp (PiLp.continuous_ofLp 2 _)).comp
            (continuous_subtype_val.comp continuous_snd)))
      | inr _ => exact continuous_const
    have hB_cont (b : ι₂) : Continuous fun q : I × J ↦ B q.1 q.2 b := by
      cases b with
      | inl k => exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
      | inr u =>
        exact ((continuous_apply u).comp (PiLp.continuous_ofLp 2 _)).comp
          (continuous_subtype_val.comp continuous_snd)
    have hcov_eq (lam₁ lam₂ : I) (w₁ w₂ : J) :
        (∑ a : ι₁, A lam₁ w₁ a * A lam₂ w₂ a) - (∑ b : ι₂, B lam₁ w₁ b * B lam₂ w₂ b) =
          (1 - ∑ k : Fin m₀, lam₁.1 k * lam₂.1 k) * (1 - ∑ u : Fin δ, w₁.1 u * w₂.1 u) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one]
      have hprod : (∑ k : Fin m₀, ∑ u : Fin δ, (lam₁.1 k * w₁.1 u) * (lam₂.1 k * w₂.1 u)) =
          (∑ k : Fin m₀, lam₁.1 k * lam₂.1 k) * (∑ u : Fin δ, w₁.1 u * w₂.1 u) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      dsimp [A, B]; rw [hprod]; ring
    have hlam_self (lam : I) : ∑ k : Fin m₀, lam.1 k * lam.1 k = 1 := by
      have hn : ‖WithLp.toLp 2 lam.1‖ ^ 2 = 1 := by rw [lam.2.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Real.norm_eq_abs, sq_abs, sq] using hn
    have hw_self (w : J) : ∑ u : Fin δ, w.1 u * w.1 u = 1 := by
      have hn : ‖w.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Real.norm_eq_abs, sq_abs, sq] using hn
    have hvar (lam : I) (w : J) : ∑ a : ι₁, (A lam w a) ^ 2 = ∑ b : ι₂, (B lam w b) ^ 2 := by
      refine sub_eq_zero.mp ?_
      simpa only [sq] using (hcov_eq lam lam w w).trans (by rw [hlam_self lam, sub_self, zero_mul])
    have hcov_same (lam : I) (w₁ w₂ : J) (_ : w₁ ≠ w₂) :
        ∑ a : ι₁, A lam w₁ a * A lam w₂ a ≤ ∑ b : ι₂, B lam w₁ b * B lam w₂ b :=
      sub_nonpos.mp ((hcov_eq lam lam w₁ w₂).trans_le (by rw [hlam_self lam, sub_self, zero_mul]))
    have hcov_diff (lam₁ lam₂ : I) (w₁ w₂ : J) (_ : lam₁ ≠ lam₂) :
        ∑ b : ι₂, B lam₁ w₁ b * B lam₂ w₂ b ≤ ∑ a : ι₁, A lam₁ w₁ a * A lam₂ w₂ a := by
      refine sub_nonneg.mp ((hcov_eq lam₁ lam₂ w₁ w₂).trans_ge (mul_nonneg ?_ ?_))
      · have hcs := real_inner_le_norm (WithLp.toLp 2 lam₁.1) (WithLp.toLp 2 lam₂.1)
        rw [lam₁.2.2, lam₂.2.2, mul_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct] at hcs
        have hc : (∑ k : Fin m₀, lam₂.1 k * lam₁.1 k) = ∑ k : Fin m₀, lam₁.1 k * lam₂.1 k :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
      · have hcs := real_inner_le_norm w₁.1 w₂.1
        rw [mem_sphere_zero_iff_norm.mp w₁.2, mem_sphere_zero_iff_norm.mp w₂.2, mul_one,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hcs
        have hc : (∑ u : Fin δ, w₂.1 u * w₁.1 u) = ∑ u : Fin δ, w₁.1 u * w₂.1 u :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
    have hbdd_compact {ι : Type} [Fintype ι] (C : I → J → ι → ℝ)
        (hC : ∀ a, Continuous fun q : I × J ↦ C q.1 q.2 a) (x : ι → ℝ) :
        BddBelow (Set.range fun lam : I ↦ ⨆ w : J, (∑ a : ι, C lam w a * x a + c₀ lam w)) := by
      obtain ⟨w₀⟩ := ‹Nonempty J›
      have hcont : Continuous fun lam : I ↦ ∑ a : ι, C lam w₀ a * x a + 0 :=
        (continuous_finset_sum_sn _ fun a _ ↦
          ((hC a).comp (Continuous.prodMk_left w₀)).mul continuous_const).add continuous_const
      obtain ⟨L, hL⟩ := (isCompact_range hcont).bddBelow
      refine ⟨L, ?_⟩; rintro _ ⟨lam, rfl⟩
      have hcont_w : Continuous fun w : J ↦ ∑ a : ι, C lam w a * x a + c₀ lam w :=
        (continuous_finset_sum_sn _ fun a _ ↦
          ((hC a).comp (Continuous.prodMk_right lam)).mul continuous_const).add continuous_const
      exact (hL ⟨lam, rfl⟩).trans (le_ciSup (isCompact_range hcont_w).bddAbove w₀)
    let s : ℝ := η * √(δ : ℝ)
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
    have hs_pos : 0 < s := mul_pos hη (Real.sqrt_pos.mpr hδ_pos)
    have hgordon := ProbabilityTheory.measureReal_iInf_iSup_real_gt_le_pi_gaussianReal
      A B c₀ s hA_cont hB_cont continuous_const hvar hcov_same hcov_diff
      (hbdd_compact A hA_cont) (hbdd_compact B hB_cont)
    let μX := TauCeti.Probability.stdGaussianMatrix m₀ (1 * δ)
    let μg₀ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let μ₁ := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
    let μ₂ := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
    let eb : Fin m₀ × Fin δ ≃ Fin m₀ × Fin (1 * δ) :=
      Equiv.prodCongr (Equiv.refl (Fin m₀))
        { toFun := fun u ↦ blockIndex 0 u
          invFun := fun c ↦ ⟨c.1, by have hc := c.2; omega⟩
          left_inv := fun u ↦ Fin.ext (by simp)
          right_inv := fun c ↦ Fin.ext (by simp) }
    let eX : Matrix (Fin m₀) (Fin (1 * δ)) ℝ ≃ᵐ (Fin m₀ × Fin δ → ℝ) :=
      { toFun := fun X q ↦ X q.1 (blockIndex 0 q.2)
        invFun := fun x ↦ Matrix.of fun k col ↦ x (eb.symm (k, col))
        left_inv := fun X ↦ by
          ext k col; simpa [eb] using congr_arg (fun p ↦ X p.1 p.2) (eb.right_inv (k, col))
        right_inv := fun x ↦ by ext ⟨k, u⟩; exact congr_arg x (eb.left_inv (k, u))
        measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
        measurable_invFun := by
          change Measurable fun x : Fin m₀ × Fin δ → ℝ ↦
            Matrix.of fun k col ↦ x (eb.symm (k, col)); fun_prop }
    have hmp_eX : MeasurePreserving eX μX (Measure.pi fun _ : Fin m₀ × Fin δ ↦ gaussianReal 0 1) :=
      (TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin m₀ × Fin (1 * δ) ↦ gaussianReal 0 1) eb.toEmbedding).comp
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m₀ (1 * δ))
    let e₁ : (Matrix (Fin m₀) (Fin (1 * δ)) ℝ × (Fin 1 → ℝ)) ≃ᵐ (ι₁ → ℝ) :=
      (eX.prodCongr (MeasurableEquiv.refl (Fin 1 → ℝ))).trans
        (MeasurableEquiv.sumPiEquivProdPi fun _ : ι₁ ↦ ℝ).symm
    have hmp₁ : MeasurePreserving e₁ (μX.prod μg₀) μ₁ :=
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ↦ gaussianReal 0 1)).symm.comp
        (hmp_eX.prod (MeasurePreserving.id _))
    have hsubX : e₁ ⁻¹' {g | s < ⨅ lam : I, ⨆ w : J, (∑ a : ι₁, A lam w a * g a + c₀ lam w)} ⊆
        ({X | MemorizesAllOnes 1 δ m₀ X} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {g₀ : Fin 1 → ℝ | s < g₀ 0}) := by
      rintro ⟨X, g₀⟩ hmem
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
        not_or, not_lt] at hnot
      rcases hnot with ⟨hnm, hg₀⟩
      obtain ⟨lam₀, hlam₀⟩ := (gordan_not_memorizesAllOnes_one_iff hm1 X).mp hnm
      have hFA_lam₀ (w : J) :
          (∑ a : ι₁, A lam₀ w a * e₁ (X, g₀) a + c₀ lam₀ w) = g₀ 0 := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one]
        have hzero : (∑ k : Fin m₀, ∑ u : Fin δ,
            (lam₀.1 k * w.1 u) * X k (blockIndex 0 u)) = 0 := by
          have hip : @inner ℝ _ _
              (∑ k : Fin m₀, lam₀.1 k • WithLp.toLp 2 (fun u : Fin δ ↦ X k (blockIndex 0 u)))
              w.1 = 0 := by rw [hlam₀, inner_zero_left]
          rw [sum_inner] at hip
          simp_rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct, Finset.mul_sum] at hip
          exact (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring).trans hip
        have he₁_inl (k : Fin m₀) (u : Fin δ) :
            e₁ (X, g₀) (.inl (k, u)) = X k (blockIndex 0 u) := rfl
        have he₁_inr : e₁ (X, g₀) (.inr 0) = g₀ 0 := rfl
        simp_rw [A, c₀, he₁_inl, he₁_inr, one_mul, add_zero]
        rw [hzero, zero_add]
      have hinf_le : (⨅ lam : I, ⨆ w : J, (∑ a : ι₁, A lam w a * e₁ (X, g₀) a + c₀ lam w)) ≤
          g₀ 0 := (ciInf_le (hbdd_compact A hA_cont (e₁ (X, g₀))) lam₀).trans
        (ciSup_le fun w ↦ (hFA_lam₀ w).le)
      have hmem' : s < ⨅ lam : I, ⨆ w : J, (∑ a : ι₁, A lam w a * e₁ (X, g₀) a + c₀ lam w) := hmem
      linarith
    have hμ₁_le : μ₁.real {g | s < ⨅ lam : I, ⨆ w : J, (∑ a : ι₁, A lam w a * g a + c₀ lam w)} ≤
        μX.real {X | MemorizesAllOnes 1 δ m₀ X} + μg₀.real {g₀ | s < g₀ 0} := by
      rw [← hmp₁.map_eq, Measure.real, e₁.map_apply, ← Measure.real]
      exact (measureReal_mono hsubX).trans ((measureReal_union_le _ _).trans_eq (by
        simp [Measure.real, Measure.prod_prod]))
    let Ψ : (ι₂ → ℝ) → ℝ := fun h ↦
      ‖WithLp.toLp 2 fun u : Fin δ ↦ h (.inr u)‖ -
        ‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖
    have hΨ_le (h : ι₂ → ℝ) :
        Ψ h ≤ ⨅ lam : I, ⨆ w : J, (∑ b : ι₂, B lam w b * h b + c₀ lam w) := by
      refine le_ciInf fun lam ↦ ?_
      have hcont_w : Continuous fun w : J ↦ ∑ b : ι₂, B lam w b * h b + c₀ lam w :=
        (continuous_finset_sum_sn _ fun b _ ↦
          ((hB_cont b).comp (Continuous.prodMk_right lam)).mul continuous_const).add
          continuous_const
      let hVec : EuclideanSpace ℝ (Fin δ) := WithLp.toLp 2 fun u : Fin δ ↦ h (.inr u)
      have hsup_ge : (∑ k : Fin m₀, lam.1 k * h (.inl k)) + ‖hVec‖ ≤
          ⨆ w : J, (∑ b : ι₂, B lam w b * h b + c₀ lam w) := by
        by_cases hv : hVec = 0
        · obtain ⟨w₀⟩ := ‹Nonempty J›
          refine (le_ciSup (isCompact_range hcont_w).bddAbove w₀).trans_eq' ?_
          have hz (u : Fin δ) : h (.inr u) = 0 := congr_fun (congr_arg WithLp.ofLp hv) u
          rw [hv, norm_zero, Fintype.sum_sum_type]; simp [B, c₀, hz]
        · let w₀ : J := ⟨‖hVec‖⁻¹ • hVec, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
          refine (le_ciSup (isCompact_range hcont_w).bddAbove w₀).trans_eq' ?_
          rw [Fintype.sum_sum_type]; dsimp [B, c₀, w₀]
          have hnorm_eq : (∑ u : Fin δ, (‖hVec‖⁻¹ * h (.inr u)) * h (.inr u)) = ‖hVec‖ := by
            have hsq : ∑ u : Fin δ, (h (.inr u)) ^ 2 = ‖hVec‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [hVec, Real.norm_eq_abs, sq_abs]
            have hmul : (∑ u : Fin δ, (‖hVec‖⁻¹ * h (.inr u)) * h (.inr u)) =
                ‖hVec‖⁻¹ * ∑ u : Fin δ, (h (.inr u)) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
            rw [hmul, hsq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]
          rw [hnorm_eq, add_zero]
      have hlam_ge : -‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖ ≤
          ∑ k : Fin m₀, lam.1 k * h (.inl k) := by
        have hstep1 : -(∑ k : Fin m₀, lam.1 k * max (-h (.inl k)) 0) ≤
            ∑ k : Fin m₀, lam.1 k * h (.inl k) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun k _ ↦ by
            have hm : -max (-h (.inl k)) 0 ≤ h (.inl k) := by
              linarith [le_max_left (-h (.inl k)) 0]
            nlinarith [lam.2.1 k]
        have hcs := real_inner_le_norm (WithLp.toLp 2 lam.1)
          (WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0)
        rw [lam.2.2, one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct] at hcs
        have hc : (∑ k : Fin m₀, max (-h (.inl k)) 0 * lam.1 k) =
            ∑ k : Fin m₀, lam.1 k * max (-h (.inl k)) 0 :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
      dsimp [Ψ]; linarith
    have hΨ_lip : LipschitzWith (NNReal.sqrt 2) (fun v : EuclideanSpace ℝ ι₂ ↦ Ψ v.ofLp) := by
      refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      let h₁ : EuclideanSpace ℝ (Fin δ) := WithLp.toLp 2 fun u ↦ v₁.ofLp (.inr u)
      let h₂ : EuclideanSpace ℝ (Fin δ) := WithLp.toLp 2 fun u ↦ v₂.ofLp (.inr u)
      let g₁ : EuclideanSpace ℝ (Fin m₀) := WithLp.toLp 2 fun k ↦ max (-v₁.ofLp (.inl k)) 0
      let g₂ : EuclideanSpace ℝ (Fin m₀) := WithLp.toLp 2 fun k ↦ max (-v₂.ofLp (.inl k)) 0
      let dg : EuclideanSpace ℝ (Fin m₀) :=
        WithLp.toLp 2 fun k ↦ v₁.ofLp (.inl k) - v₂.ofLp (.inl k)
      have hd1 : |‖h₁‖ - ‖h₂‖| ≤ ‖h₁ - h₂‖ := abs_norm_sub_norm_le h₁ h₂
      have hd2 : |‖g₁‖ - ‖g₂‖| ≤ ‖dg‖ := by
        refine (abs_norm_sub_norm_le g₁ g₂).trans ?_
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg dg)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [g₁, g₂, dg, PiLp.sub_apply, Real.norm_eq_abs]
        refine sq_le_sq.mpr ?_; rw [abs_abs, abs_abs]
        rcases le_total (-v₁.ofLp (.inl k)) 0 with a1 | a1 <;>
          rcases le_total (-v₂.ofLp (.inl k)) 0 with a2 | a2
        · rw [max_eq_right a1, max_eq_right a2]; simp
        · rw [max_eq_right a1, max_eq_left a2, abs_le]
          have h1 := le_abs_self (v₁.ofLp (.inl k) - v₂.ofLp (.inl k))
          have h2 := neg_le_abs (v₁.ofLp (.inl k) - v₂.ofLp (.inl k))
          constructor <;> linarith
        · rw [max_eq_left a1, max_eq_right a2, abs_le]
          have h1 := le_abs_self (v₁.ofLp (.inl k) - v₂.ofLp (.inl k))
          have h2 := neg_le_abs (v₁.ofLp (.inl k) - v₂.ofLp (.inl k))
          constructor <;> linarith
        · rw [max_eq_left a1, max_eq_left a2, abs_le]
          have h1 := le_abs_self (v₁.ofLp (.inl k) - v₂.ofLp (.inl k))
          have h2 := neg_le_abs (v₁.ofLp (.inl k) - v₂.ofLp (.inl k))
          constructor <;> linarith
      have htri : |Ψ v₁.ofLp - Ψ v₂.ofLp| ≤ ‖h₁ - h₂‖ + ‖dg‖ := by
        dsimp [Ψ]; change |(‖h₁‖ - ‖g₁‖) - (‖h₂‖ - ‖g₂‖)| ≤ _
        rw [show (‖h₁‖ - ‖g₁‖) - (‖h₂‖ - ‖g₂‖) = (‖h₁‖ - ‖h₂‖) - (‖g₁‖ - ‖g₂‖) by ring]
        exact (abs_sub _ _).trans (add_le_add hd1 hd2)
      refine htri.trans ?_
      have hsq : ‖dg‖ ^ 2 + ‖h₁ - h₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_sum_type]
        congr 1
      have h2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by exact_mod_cast NNReal.sq_sqrt 2
      have hcs : (‖h₁ - h₂‖ + ‖dg‖) ^ 2 ≤ (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
        rw [mul_pow, h2, ← hsq]; nlinarith [sq_nonneg (‖h₁ - h₂‖ - ‖dg‖)]
      exact le_of_sq_le_sq hcs (by positivity)
    have hΨ_mean : 2 * s ≤ ∫ h, Ψ h ∂μ₂ := by
      let μm := Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1
      let μδ := Measure.pi fun _ : Fin δ ↦ gaussianReal 0 1
      have hmp_sum := MeasureTheory.measurePreserving_sumPiEquivProdPi
        (fun _ : ι₂ ↦ gaussianReal 0 1)
      have hint1 : Integrable (fun h : ι₂ → ℝ ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ h (.inr u)‖) μ₂ := by
        have hlip1 : LipschitzWith 1 (fun v : EuclideanSpace ℝ ι₂ ↦
            ‖WithLp.toLp 2 fun u : Fin δ ↦ v.ofLp (.inr u)‖) := by
          refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
          rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
          refine (abs_norm_sub_norm_le _ _).trans ?_
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (v₁ - v₂))]
          refine Real.sqrt_le_sqrt ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          have hnn : 0 ≤ ∑ k : Fin m₀, ‖(v₁ - v₂).ofLp (.inl k)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have heq : (∑ u : Fin δ,
              ‖(WithLp.toLp 2 (fun u ↦ v₁.ofLp (.inr u)) -
                WithLp.toLp 2 (fun u ↦ v₂.ofLp (.inr u))).ofLp u‖ ^ 2) =
              ∑ u : Fin δ, ‖(v₁ - v₂).ofLp (.inr u)‖ ^ 2 := rfl
          linarith
        have hmp_std : MeasurePreserving (WithLp.toLp 2 : (ι₂ → ℝ) → EuclideanSpace ℝ ι₂)
            μ₂ (stdGaussian (EuclideanSpace ℝ ι₂)) :=
          ⟨(PiLp.continuous_toLp 2 _).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
        exact ((memLp_two_stdGaussian_of_lipschitz hlip1).comp_measurePreserving
          hmp_std).integrable one_le_two
      have hint_Ψ : Integrable Ψ μ₂ := by
        have hmp_std : MeasurePreserving (WithLp.toLp 2 : (ι₂ → ℝ) → EuclideanSpace ℝ ι₂)
            μ₂ (stdGaussian (EuclideanSpace ℝ ι₂)) :=
          ⟨(PiLp.continuous_toLp 2 _).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
        exact ((memLp_two_stdGaussian_of_lipschitz hΨ_lip).comp_measurePreserving
          hmp_std).integrable one_le_two
      have hint2 : Integrable (fun h : ι₂ → ℝ ↦
          ‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖) μ₂ := by
        have heq : (fun h : ι₂ → ℝ ↦ ‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖) =
            fun h ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ h (.inr u)‖ - Ψ h := by ext h; dsimp [Ψ]; ring
        rw [heq]; exact hint1.sub hint_Ψ
      have hI1 : ∫ h, ‖WithLp.toLp 2 fun u : Fin δ ↦ h (.inr u)‖ ∂μ₂ =
          ∫ hVec, ‖WithLp.toLp 2 hVec‖ ∂μδ := by
        have hmp_inr : MeasurePreserving (fun h : ι₂ → ℝ ↦ fun u : Fin δ ↦ h (.inr u)) μ₂ μδ :=
          (MeasureTheory.measurePreserving_snd (μ := μm) (ν := μδ)).comp hmp_sum
        rw [← hmp_inr.map_eq, integral_map]
        · exact (continuous_pi fun u : Fin δ ↦ continuous_apply (Sum.inr u)).aemeasurable
        · exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
      have hI2_le : ∫ h, ‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖ ∂μ₂ ≤
          √((m₀ : ℝ) / 2) := by
        have hmp_inl : MeasurePreserving (fun h : ι₂ → ℝ ↦ fun k : Fin m₀ ↦ h (.inl k)) μ₂ μm :=
          (MeasureTheory.measurePreserving_fst (μ := μm) (ν := μδ)).comp hmp_sum
        let fn : (Fin m₀ → ℝ) → ℝ := fun gVec ↦ ‖WithLp.toLp 2 fun k ↦ max (-gVec k) 0‖
        have hI2_eq : ∫ h, ‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖ ∂μ₂ =
            ∫ gVec, fn gVec ∂μm := by
          rw [← hmp_inl.map_eq, integral_map]
          · exact (continuous_pi fun k : Fin m₀ ↦ continuous_apply (Sum.inl k)).aemeasurable
          · exact (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
              (continuous_pi fun k ↦ (continuous_apply k).neg.max
                continuous_const))).aestronglyMeasurable
        rw [hI2_eq]
        have hfn_sq_eq (gVec : Fin m₀ → ℝ) :
            (fn gVec) ^ 2 = ∑ k : Fin m₀, (max (-gVec k) 0) ^ 2 := by
          dsimp [fn]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        have hint_neg : Integrable (fun x : ℝ ↦ (max (-x) 0) ^ 2) (gaussianReal 0 1) := by
          refine integrable_sq_gaussianReal_zero_one.mono'
            ((continuous_neg.max continuous_const).pow 2).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rcases le_total x 0 with hx | hx
          · rw [max_eq_left (neg_nonneg.mpr hx)]; ring_nf; rfl
          · rw [max_eq_right (neg_nonpos.mpr hx), zero_pow two_ne_zero]; exact sq_nonneg x
        have hint_k (k : Fin m₀) :
            Integrable (fun gVec : Fin m₀ → ℝ ↦ (max (-gVec k) 0) ^ 2) μm :=
          (measurePreserving_eval
            (fun _ : Fin m₀ ↦ gaussianReal 0 1) k).integrable_comp_of_integrable hint_neg
        have hmem2_fn : MemLp fn 2 μm := by
          refine (memLp_two_iff_integrable_sq ?_).mpr ?_
          · refine (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
              (continuous_pi fun k ↦ ?_))).aestronglyMeasurable
            exact ((continuous_apply k).neg.max continuous_const)
          · simp_rw [hfn_sq_eq]; exact integrable_finsetSum _ fun k _ ↦ hint_k k
        have hvar_sub := variance_eq_sub hmem2_fn
        change Var[fn; μm] = (∫ gVec, (fn gVec) ^ 2 ∂μm) - (∫ gVec, fn gVec ∂μm) ^ 2 at hvar_sub
        have hsq_val : ∫ gVec, (fn gVec) ^ 2 ∂μm = (m₀ : ℝ) / 2 := by
          simp_rw [hfn_sq_eq]
          rw [integral_finsetSum _ fun k _ ↦ hint_k k]
          have hk (k : Fin m₀) : ∫ gVec : Fin m₀ → ℝ, (max (-gVec k) 0) ^ 2 ∂μm = 1 / 2 := by
            have hmap := (measurePreserving_eval (fun _ : Fin m₀ ↦ gaussianReal 0 1) k).map_eq
            calc ∫ gVec : Fin m₀ → ℝ, (max (-gVec k) 0) ^ 2 ∂μm
                = ∫ x : ℝ, (max (-x) 0) ^ 2 ∂(μm.map (Function.eval k)) :=
                  (integral_map (μ := μm) (φ := Function.eval k)
                    (f := fun x : ℝ ↦ (max (-x) 0) ^ 2)
                    (measurable_pi_apply k).aemeasurable
                    ((continuous_neg.max continuous_const).pow 2).aestronglyMeasurable).symm
              _ = ∫ x : ℝ, (max (-x) 0) ^ 2 ∂gaussianReal 0 1 := by rw [hmap]
              _ = 1 / 2 := integral_sq_negPart_gaussianReal
          simp [hk, div_eq_mul_inv]
        rw [hsq_val] at hvar_sub
        have hvar_nn := variance_nonneg fn μm
        have hint_nn : 0 ≤ ∫ gVec, fn gVec ∂μm := integral_nonneg fun _ ↦ norm_nonneg _
        rw [← Real.sqrt_sq hint_nn]; exact Real.sqrt_le_sqrt (by linarith)
      have hI1_ge := (integral_norm_pi_gaussianReal_bounds δ).1
      have hΨ_int_eq : ∫ h, Ψ h ∂μ₂ =
          (∫ h, ‖WithLp.toLp 2 fun u : Fin δ ↦ h (.inr u)‖ ∂μ₂) -
          (∫ h, ‖WithLp.toLp 2 fun k : Fin m₀ ↦ max (-h (.inl k)) 0‖ ∂μ₂) :=
        integral_sub hint1 hint2
      rw [hΨ_int_eq, hI1]; dsimp [s]; linarith
    have hΨ_cont : Continuous Ψ := by
      have heq : Ψ = (fun v : EuclideanSpace ℝ ι₂ ↦ Ψ v.ofLp) ∘ WithLp.toLp 2 := rfl
      rw [heq]; exact hΨ_lip.continuous.comp (PiLp.continuous_toLp 2 _)
    have hμ₂_compl : 1 - μ₂.real {h | s < ⨅ lam : I, ⨆ w : J,
        (∑ b : ι₂, B lam w b * h b + c₀ lam w)} ≤ μ₂.real {h | Ψ h ≤ s} := by
      have hsub : {h : ι₂ → ℝ | s < Ψ h} ⊆
          {h | s < ⨅ lam : I, ⨆ w : J, (∑ b : ι₂, B lam w b * h b + c₀ lam w)} :=
        fun h hh ↦ lt_of_lt_of_le hh (hΨ_le h)
      have hmono := measureReal_mono (μ := μ₂) hsub
      have hc : μ₂.real {h | Ψ h ≤ s} = 1 - μ₂.real {h | s < Ψ h} := by
        have heq : {h : ι₂ → ℝ | Ψ h ≤ s} = {h | s < Ψ h}ᶜ := by ext h; simp [not_lt]
        rw [heq, probReal_compl_eq μ₂ (isOpen_lt continuous_const hΨ_cont).measurableSet]
      linarith
    have hΨ_tail : μ₂.real {h | Ψ h ≤ s} ≤ 2 * Real.exp (-(η ^ 2 / 4) * (δ : ℝ)) := by
      have hsub : {h : ι₂ → ℝ | Ψ h ≤ s} ⊆ {h | s ≤ |Ψ h - ∫ y, Ψ y ∂μ₂|} := by
        intro h hh
        have hh' : Ψ h ≤ s := hh
        exact le_trans (by linarith : s ≤ -(Ψ h - ∫ y, Ψ y ∂μ₂)) (neg_le_abs _)
      refine (measureReal_mono hsub).trans
        ((ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
          hΨ_lip hs_pos.le).trans_eq ?_)
      have h2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by exact_mod_cast NNReal.sq_sqrt 2
      congr 2; dsimp [s]; rw [h2, mul_pow, Real.sq_sqrt hδ_pos.le]; ring
    have hg₀_tail : μg₀.real {g₀ | s < g₀ 0} ≤ 2 * Real.exp (-(η ^ 2 / 4) * (δ : ℝ)) := by
      have hlip0 : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) := by
        refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (v₁ - v₂) 0
      have hmean0 : ∫ y : Fin 1 → ℝ, y 0 ∂μg₀ = 0 := by
        have hmap := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
        calc ∫ y : Fin 1 → ℝ, y 0 ∂μg₀
            = ∫ x : ℝ, x ∂(μg₀.map (Function.eval (0 : Fin 1))) :=
              (integral_map (μ := μg₀) (φ := Function.eval (0 : Fin 1)) (f := fun x : ℝ ↦ x)
                (measurable_pi_apply (0 : Fin 1)).aemeasurable
                continuous_id.aestronglyMeasurable).symm
          _ = ∫ x : ℝ, x ∂gaussianReal 0 1 := by rw [hmap]
          _ = 0 := by simp [integral_id_gaussianReal]
      have hsub : {g₀ : Fin 1 → ℝ | s < g₀ 0} ⊆ {g₀ | s ≤ g₀ 0 - ∫ y, y 0 ∂μg₀} := by
        intro g₀ hg₀; simp only [Set.mem_ofPred_eq, hmean0, sub_zero] at hg₀ ⊢; exact hg₀.le
      refine (measureReal_mono hsub).trans
        ((ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
          hlip0 hs_pos.le).trans ?_)
      have hexp_le : Real.exp (-s ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤
          Real.exp (-(η ^ 2 / 4) * (δ : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp [s]; rw [one_pow, mul_one, mul_pow, Real.sq_sqrt hδ_pos.le]
        have hnn : 0 ≤ η ^ 2 * (δ : ℝ) := by positivity
        linarith
      linarith [Real.exp_pos (-(η ^ 2 / 4) * (δ : ℝ))]
    have hX_compl := probReal_compl_eq μX (measurableSet_memorizesAllOnes 1 δ m₀)
    change μX.real {X | ¬ MemorizesAllOnes 1 δ m₀ X} = 1 - μX.real {X | MemorizesAllOnes 1 δ m₀ X}
      at hX_compl
    linarith

/-- Single-neuron (`d = 1`) dual Gordon lower bound: for any sample-size sequence `m : ℕ → ℕ`
with `(m δ : ℝ) / (δ : ℝ) → α` and `0 ≤ α < 2`, the failure probability of `MemorizesAllOnes 1 δ`
decays exponentially as `O(exp(-c * δ))`, and the memorization probability converges to `1`. -/
theorem exists_exp_bound_and_tendsto_memorizesAllOnes_one {m : ℕ → ℕ} {α : ℝ}
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (δ : ℝ)) atTop (𝓝 α))
    (hα0 : 0 ≤ α) (hα2 : α < 2) :
    (∃ c > 0, ∃ δ₀ : ℕ, ∀ δ ≥ δ₀,
      (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ)).real
        {X | ¬ MemorizesAllOnes 1 δ (m δ) X} ≤ 4 * Real.exp (-c * (δ : ℝ))) ∧
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ)).real
      {X | MemorizesAllOnes 1 δ (m δ) X}) atTop (𝓝 1) := by
  have hgap : 0 < 1 - √(α / 2) := by
    have hlt : √(α / 2) < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  let η : ℝ := (1 - √(α / 2)) / 3; have hη : 0 < η := by positivity
  let c : ℝ := η ^ 2 / 4; have hc : 0 < c := by positivity
  have htend_rhs : Tendsto
      (fun δ : ℕ ↦ √(1 - 1 / (δ : ℝ)) - √(((m δ : ℝ) / (δ : ℝ)) / 2))
      atTop (𝓝 (1 - √(α / 2))) := by
    have h1 : Tendsto (fun δ : ℕ ↦ √(1 - 1 / (δ : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun δ : ℕ ↦ 1 - 1 / (δ : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at hinv
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hinv
      rw [Real.sqrt_one] at hsqrt
      exact hsqrt.congr (by intro δ; dsimp [Function.comp_def])
    exact h1.sub (Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.div_const 2))
  have hev : ∀ᶠ δ : ℕ in atTop,
      1 ≤ δ ∧ 2 * η ≤ √(1 - 1 / (δ : ℝ)) - √(((m δ : ℝ) / (δ : ℝ)) / 2) :=
    (eventually_ge_atTop 1).and
      (((tendsto_order.mp htend_rhs).1 (2 * η) (by dsimp [η]; linarith)).mono fun _ ↦ le_of_lt)
  obtain ⟨δ₀, hδ₀⟩ := eventually_atTop.mp hev
  have hbound (δ : ℕ) (hδ : δ₀ ≤ δ) :
      (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ)).real
        {X | ¬ MemorizesAllOnes 1 δ (m δ) X} ≤ 4 * Real.exp (-c * (δ : ℝ)) := by
    rcases hδ₀ δ hδ with ⟨hδ1, hineq⟩
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
    have hmul := mul_le_mul_of_nonneg_right hineq (Real.sqrt_nonneg (δ : ℝ))
    rw [sub_mul, ← Real.sqrt_mul (sub_nonneg.mpr (div_le_one_of_le₀
        (by exact_mod_cast hδ1) hδ_pos.le)) (δ : ℝ),
      ← Real.sqrt_mul (by positivity) (δ : ℝ)] at hmul
    have h1 : (1 - 1 / (δ : ℝ)) * (δ : ℝ) = max 0 ((δ : ℝ) - 1) := by
      have hge1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
      rw [max_eq_right (sub_nonneg.mpr hge1)]
      field_simp
    have h2 : (((m δ : ℝ) / (δ : ℝ)) / 2) * (δ : ℝ) = (m δ : ℝ) / 2 := by field_simp
    rw [h1, h2] at hmul
    exact gordon_failure_bound_one hδ1 hη hmul
  refine ⟨⟨c, hc, δ₀, hbound⟩, ?_⟩
  have hexp0 : Tendsto (fun δ : ℕ ↦ 1 - 4 * Real.exp (-c * (δ : ℝ))) atTop (𝓝 1) := by
    have hneg : Tendsto (fun δ : ℕ ↦ -(c * (δ : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    have hexp : Tendsto (fun δ : ℕ ↦ Real.exp (-c * (δ : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hneg.congr fun _ ↦ by ring)
    simpa using tendsto_const_nhds.sub (hexp.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp0 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop δ₀] with δ hδ
  have hb := hbound δ hδ
  have hc_eq := probReal_compl_eq (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ))
    (measurableSet_memorizesAllOnes 1 δ (m δ))
  change (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ)).real
    {X | ¬ MemorizesAllOnes 1 δ (m δ) X} = _ at hc_eq
  linarith

/-- Almost surely under `stdGaussianScaleArray 1`, the asymptotic scaled memory capacity of a
single spherical sign perceptron (`d = 1`) is at least `2`. -/
theorem ae_two_le_asymptoticScaledCapacity_one :
    ∀ᵐ ω ∂stdGaussianScaleArray 1, (2 : ℝ≥0∞) ≤ asymptoticScaledCapacity 1 ω := by
  have h_all : ∀ᵐ ω ∂stdGaussianScaleArray 1,
      ∀ k : ℕ, ENNReal.ofReal (2 - 1 / ((k : ℝ) + 1)) ≤ asymptoticScaledCapacity 1 ω := by
    refine ae_all_iff.mpr fun k ↦ ?_
    let α : ℝ := 2 - 1 / ((k : ℝ) + 1)
    have hinv_le : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hinv_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα2 : α < 2 := by dsimp [α]; linarith
    let m : ℕ → ℕ := fun δ ↦ ⌈α * (δ : ℝ)⌉₊
    have hm_lim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (δ : ℝ)) atTop (𝓝 α) := by
      have hlow : ∀ᶠ δ : ℕ in atTop, α ≤ (m δ : ℝ) / (δ : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with δ hδ1
        have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
        exact (le_div_iff₀ hδ_pos).mpr (Nat.le_ceil (α * (δ : ℝ)))
      have hhigh : ∀ᶠ δ : ℕ in atTop, (m δ : ℝ) / (δ : ℝ) ≤ α + 1 / (δ : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with δ hδ1
        have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
        have hlt := Nat.ceil_lt_add_one (mul_nonneg hα0 hδ_pos.le)
        rw [div_le_iff₀ hδ_pos]
        calc (m δ : ℝ) ≤ α * (δ : ℝ) + 1 := hlt.le
          _ = (α + 1 / (δ : ℝ)) * (δ : ℝ) := by field_simp
      have htend_hi : Tendsto (fun δ : ℕ ↦ α + 1 / (δ : ℝ)) atTop (𝓝 α) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlow hhigh
    obtain ⟨c, hc, δ₀, hbound⟩ :=
      (exists_exp_bound_and_tendsto_memorizesAllOnes_one hm_lim hα0 hα2).1
    let bad : ℕ → Set ((δ' : ℕ) → ℕ → Fin (1 * δ') → ℝ) := fun δ ↦
      {ω | ¬ MemorizesAllOnes 1 δ (m δ) (prefixMatrix (1 * δ) (m δ) (ω δ))}
    have hbad_le (δ : ℕ) (hδ : δ₀ ≤ δ) :
        stdGaussianScaleArray 1 (bad δ) ≤ ENNReal.ofReal (4 * Real.exp (-c * (δ : ℝ))) := by
      have hmp_eval : MeasurePreserving
          (Function.eval δ : ((δ' : ℕ) → ℕ → Fin (1 * δ') → ℝ) → ℕ → Fin (1 * δ) → ℝ)
          (stdGaussianScaleArray 1) (stdGaussianStream (1 * δ)) := by
        rw [stdGaussianScaleArray_def]
        exact measurePreserving_eval_infinitePi (fun δ' ↦ stdGaussianStream (1 * δ')) δ
      have hmp_δ : MeasurePreserving
          (fun ω : (δ' : ℕ) → ℕ → Fin (1 * δ') → ℝ ↦ prefixMatrix (1 * δ) (m δ) (ω δ))
          (stdGaussianScaleArray 1) (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ)) :=
        (measurePreserving_prefixMatrix (1 * δ) (m δ)).comp hmp_eval
      have hpre : bad δ = (fun ω ↦ prefixMatrix (1 * δ) (m δ) (ω δ)) ⁻¹'
          {X | MemorizesAllOnes 1 δ (m δ) X}ᶜ := rfl
      have hset : {X : Matrix (Fin (m δ)) (Fin (1 * δ)) ℝ | ¬ MemorizesAllOnes 1 δ (m δ) X} =
          {X | MemorizesAllOnes 1 δ (m δ) X}ᶜ := rfl
      have hm_eq : stdGaussianScaleArray 1 (bad δ) =
          (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ))
            {X | ¬ MemorizesAllOnes 1 δ (m δ) X} := by
        rw [hpre, hmp_δ.measure_preimage
          (measurableSet_memorizesAllOnes 1 δ (m δ)).compl.nullMeasurableSet, hset]
      have htoReal : ENNReal.ofReal
          ((TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ)).real
            {X | ¬ MemorizesAllOnes 1 δ (m δ) X}) =
          (TauCeti.Probability.stdGaussianMatrix (m δ) (1 * δ))
            {X | ¬ MemorizesAllOnes 1 δ (m δ) X} :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [hm_eq, ← htoReal]
      exact ENNReal.ofReal_le_ofReal (hbound δ hδ)
    have hsum_ne_top : (∑' δ : ℕ, stdGaussianScaleArray 1 (bad δ)) ≠ ⊤ := by
      let boundFun : ℕ → ℝ := fun δ ↦
        (if δ < δ₀ then (1 : ℝ) else 0) + 4 * Real.exp (-c * (δ : ℝ))
      have hsumm_fin : Summable (fun δ : ℕ ↦ if δ < δ₀ then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range δ₀) fun δ hδ ↦
          ite_eq_right_iff.mpr fun hlt ↦ False.elim (hδ (Finset.mem_range.mpr hlt))
      have hsumm_exp : Summable (fun δ : ℕ ↦ 4 * Real.exp (-c * (δ : ℝ))) := by
        have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
        have hg := (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left 4
        refine hg.congr fun δ ↦ ?_
        rw [← Real.exp_nat_mul]; congr 2; ring
      have hsumm : Summable boundFun := hsumm_fin.add hsumm_exp
      have hle (δ : ℕ) : stdGaussianScaleArray 1 (bad δ) ≤ ENNReal.ofReal (boundFun δ) := by
        by_cases hδ : δ < δ₀
        · have h1 : stdGaussianScaleArray 1 (bad δ) ≤ 1 := prob_le_one
          refine h1.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ?_)
          dsimp [boundFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ h]
          linarith [Real.exp_pos (-c * (δ : ℝ))]
        · refine (hbad_le δ (not_lt.mp hδ)).trans (ENNReal.ofReal_le_ofReal ?_)
          dsimp [boundFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ, zero_add]
      exact ne_top_of_le_ne_top hsumm.tsum_ofReal_ne_top (tsum_le_tsum hle)
    have hae_not : ∀ᵐ ω ∂stdGaussianScaleArray 1, ∀ᶠ δ in atTop, ω ∉ bad δ :=
      MeasureTheory.ae_eventually_notMem hsum_ne_top
    filter_upwards [hae_not] with ω hω
    have hev_ge : ∀ᶠ δ in atTop, ENNReal.ofReal α ≤
        (memoryCapacity 1 δ (ω δ) : ℝ≥0∞) / ((1 * δ : ℕ) : ℝ≥0∞) := by
      filter_upwards [hω, eventually_ge_atTop 1] with δ hnot hδ1
      have hmem : MemorizesAllOnes 1 δ (m δ) (prefixMatrix (1 * δ) (m δ) (ω δ)) :=
        not_not.mp hnot
      have hcap : ((m δ : ℕ) : ℕ∞) ≤ memoryCapacity 1 δ (ω δ) := by
        rw [memoryCapacity_def]
        exact le_sSup ⟨m δ, rfl, hmem⟩
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
      calc ENNReal.ofReal α
          ≤ ENNReal.ofReal ((m δ : ℝ) / (δ : ℝ)) :=
            ENNReal.ofReal_le_ofReal ((le_div_iff₀ hδ_pos).mpr (Nat.le_ceil (α * (δ : ℝ))))
        _ = ENNReal.ofReal (m δ : ℝ) / ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_div_of_pos hδ_pos
        _ = (((m δ : ℕ) : ℕ∞) : ℝ≥0∞) / ((1 * δ : ℕ) : ℝ≥0∞) := by
            simp [ENat.toENNReal_coe]
        _ ≤ (memoryCapacity 1 δ (ω δ) : ℝ≥0∞) / ((1 * δ : ℕ) : ℝ≥0∞) :=
            ENNReal.div_le_div_right (ENat.toENNReal_mono hcap) _
    rw [asymptoticScaledCapacity_def]
    exact Filter.le_limsup_of_frequently_le hev_ge.frequently
  have hlim_seq :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 - 1 / ((k : ℝ) + 1))) atTop (𝓝 (2 : ℝ≥0∞)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hreal : Tendsto (fun k : ℕ ↦ (2 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinv
    have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [← h2]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  filter_upwards [h_all] with ω hω
  exact le_of_tendsto hlim_seq (Eventually.of_forall hω)

end Papers.arxiv_2312_08244

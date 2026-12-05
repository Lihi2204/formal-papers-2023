module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.BulkConductanceTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integer Quantization of the Bulk Conductance via Fredholm Index

This module proves Remark `\label{rmk: interger_conductance}` (`\cite{EGS05}*{Proposition 3}`)
under standard Lean axioms: for any exponentially localized orthogonal projection $P$ on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$, the Kubo bulk Hall conductance equals the Fredholm index
of $P U_0 P$ on $\mathrm{Ran}(P)$ and is therefore an integer. In particular, this holds for
`spectralProj H lam` whenever `Assumption4 ν H lam δ` holds with $\nu \in (0, 1]$.

## Main declarations

- `bulkConductance_eq_index_of_exp_decay`, `exists_int_bulkConductance_of_exp_decay`:
  equality of the Kubo bulk conductance $-2\pi i \, \mathrm{Tr}(P [[P, \Lambda_1], [P, \Lambda_2]])$
  and $\mathrm{ind}(P U_0 P)$, and integer quantization for exponentially localized orthogonal
  projections.
- `bulkConductance_eq_index_of_assumption4`, `exists_int_bulkConductance_of_assumption4`:
  equality of `bulkConductance H lam` and $\mathrm{ind}(P_\lambda(H) U_0 P_\lambda(H))$ and
  integer quantization under `Assumption4 ν H lam δ`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 1.2 & Remark 1 (citing `[EGS05, Proposition 3]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Box-Averaged Crescent Integral and Switch Kernel -/

private def tripleFiberTrace {d : ℕ} (P : LatticeL2 d →L[ℂ] LatticeL2 d)
    (x y z : ℤ × ℤ) : ℂ :=
  ∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
    (opBlock P x y * opBlock P y z * opBlock P z x)
      (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ

private lemma norm_poly_mul_tripleFiberTrace_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (x y z : ℤ × ℤ) :
    (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        ‖tripleFiberTrace P x y z‖ ≤
      (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹)) *
        (Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) :=
  norm_poly_mul_fiberTrace_le hC hβ0 hP x y z

private lemma integrableOn_invCubeWeight_shift (x : ℤ × ℤ) (N : ℕ) :
    IntegrableOn (fun ξ : ℝ × ℝ ↦ invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2))
      (Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N) := by
  have hcont : Continuous fun ξ : ℝ × ℝ ↦ invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) := by
    simp_rw [invCubeWeight_def]
    refine Continuous.inv₀ (Continuous.pow ?_ 3) fun ξ ↦ pow_ne_zero 3 ?_
    · exact (continuous_const.add (continuous_const.sub continuous_fst).abs).add
        (continuous_const.sub continuous_snd).abs
    · have := abs_nonneg ((x.1 : ℝ) - ξ.1); have := abs_nonneg ((x.2 : ℝ) - ξ.2); positivity
  exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma integral_invCubeWeight_shift_Icc_le (x : ℤ × ℤ) (N : ℕ) :
    ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
        invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) ≤
      4 * (N : ℝ) ^ 2 * (1 + 2 * (N : ℝ)) ^ 3 * ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹ := by
  let B : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N
  have hc : ∫ ξ in B, invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) ≤
      ∫ _ξ in B, (1 + 2 * (N : ℝ)) ^ 3 * ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹ := by
    refine setIntegral_mono_on (integrableOn_invCubeWeight_shift x N)
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
      (measurableSet_Icc.prod measurableSet_Icc) fun ξ hξ ↦ ?_
    have hξ_bd : 1 + |ξ.1| + |ξ.2| ≤ 1 + 2 * (N : ℝ) := by
      have := abs_le.2 hξ.1; have := abs_le.2 hξ.2; linarith
    have h1 : 1 + (l1Norm x : ℝ) ≤
        (1 + 2 * (N : ℝ)) * (1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|) :=
      (one_add_l1Norm_le_mul_shift ξ x).trans (mul_le_mul_of_nonneg_right hξ_bd (by
        have := abs_nonneg ((x.1 : ℝ) - ξ.1); have := abs_nonneg ((x.2 : ℝ) - ξ.2); positivity))
    rw [invCubeWeight_def, ← inv_pow, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h1.trans_eq (mul_comm _ _)
  refine hc.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, volume_real_Icc_prod_Icc (N : ℝ) (Nat.cast_nonneg N)]; ring

private lemma integral_norm_crescent_mul_Icc_le (x y z : ℤ × ℤ) (N : ℕ) :
    ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N, ‖crescentFactor ξ x y z‖ ≤
      216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
          invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2) := by
  let C0 : ℝ := 216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrable_crescentFactor x y z).norm.integrableOn
    ((integrableOn_invCubeWeight_shift x N).const_mul C0)
    (measurableSet_Icc.prod measurableSet_Icc) fun ξ _ ↦ ?_
  rw [invCubeWeight_def]
  exact (norm_crescentFactor_le ξ x y z).trans_eq (div_eq_mul_inv _ _)

private lemma integral_norm_crescent_mul_fiberTrace_le {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (x y z : ℤ × ℤ) (N : ℕ) :
    (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N, ‖crescentFactor ξ x y z‖) *
        ‖tripleFiberTrace P x y z‖ ≤
      216 * ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
        (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
          invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2)) *
        (Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) := by
  set I := ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
    invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2)
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ invCubeWeight_nonneg _
  set Φ := ‖tripleFiberTrace P x y z‖
  calc (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N, ‖crescentFactor ξ x y z‖) * Φ
      ≤ (216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) * I) * Φ :=
        mul_le_mul_of_nonneg_right (integral_norm_crescent_mul_Icc_le x y z N) (norm_nonneg _)
    _ = 216 * I * ((1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) * Φ) := by ring
    _ ≤ 216 * I * ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹)) *
          (Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x))) :=
        mul_le_mul_of_nonneg_left (norm_poly_mul_tripleFiberTrace_le hC hβ0 hP x y z)
          (by positivity)
    _ = _ := by ring

private lemma setIntegral_Icc_index_eq_tsum {d N : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP_proj : IsStarProjection P) {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) *
        ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) =
      ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
            crescentFactor ξ t.1 t.2.1 t.2.2) *
          tripleFiberTrace P t.1 t.2.1 t.2.2 := by
  let B : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N
  let F : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → (ℝ × ℝ) → ℂ := fun t ξ ↦
    crescentFactor ξ t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2
  have hLHS : ∫ _ξ in B,
      ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) =
      ((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) *
        ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, volume_real_Icc_prod_Icc (N : ℝ) (Nat.cast_nonneg N)]
  have hF_int (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Integrable (F t) (volume.restrict B) :=
    ((integrable_crescentFactor t.1 t.2.1 t.2.2).mul_const _).integrableOn
  let K0 : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  have hK0 : 0 ≤ K0 := by dsimp [K0]; have := hβ.1; positivity
  let KN : ℝ := 4 * (N : ℝ) ^ 2 * (1 + 2 * (N : ℝ)) ^ 3 * (216 * K0)
  have hF_int_norm (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ∫ ξ in B, ‖F t ξ‖ ≤ KN * (((1 + (l1Norm t.1 : ℝ)) ^ 3)⁻¹ *
        Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
    simp_rw [F, norm_mul, integral_mul_const]
    refine (integral_norm_crescent_mul_fiberTrace_le hC hβ.1 hP t.1 t.2.1 t.2.2 N).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_invCubeWeight_shift_Icc_le t.1 N) (by positivity))
      (by positivity)).trans_eq (by dsimp [KN, K0]; ring)
  have hF_sum : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦ ∫ ξ in B, ‖F t ξ‖ :=
    .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_int_norm
      ((summable_invCube_mul_exp_triple hβ.1).mul_left KN)
  have hcongr : ∫ ξ in B, ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) =
      ∫ ξ in B, ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), F t ξ :=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ξ _ ↦ by
      rw [← operatorTrace_laughlinConj_sub_cube_eq_index hP_proj hC hβ hP ξ]
      exact operatorTrace_laughlinConj_sub_cube_eq_tsum hC hβ hP ξ
  rw [← hLHS, hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun t ↦ integral_mul_const _ _

/-! ### 2. Box Averaging Estimates and Integer Quantization -/

private def finBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(N : ℤ)) N ×ˢ Finset.Ico (-(N : ℤ)) N

private lemma card_finBox (N : ℕ) : ((finBox N).card : ℝ) = 4 * (N : ℝ) ^ 2 := by
  have h1 : (Finset.Ico (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ico]; omega
  rw [finBox, Finset.card_product, h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring

private lemma sum_Ico_ite_sub_eq {N : ℕ} {a b : ℤ}
    (ha1 : -(N : ℤ) ≤ a) (ha2 : a < N) (hb1 : -(N : ℤ) ≤ b) (hb2 : b < N) :
    (∑ k ∈ Finset.Ico (-(N : ℤ)) N, ((if k ≤ a then (1 : ℂ) else 0) - if k ≤ b then 1 else 0)) =
      ((a - b : ℤ) : ℂ) := by
  have hside {c : ℤ} (hc1 : -(N : ℤ) ≤ c) (hc2 : c < N) :
      (∑ k ∈ Finset.Ico (-(N : ℤ)) N, if k ≤ c then (1 : ℂ) else 0) = ((c + 1 + N : ℤ) : ℂ) := by
    have hf : (Finset.Ico (-(N : ℤ)) N).filter (· ≤ c) = Finset.Icc (-(N : ℤ)) c := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Finset.sum_boole, hf, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  rw [Finset.sum_sub_distrib, hside ha1 ha2, hside hb1 hb2]; push_cast; ring

private lemma norm_sum_Ico_ite_sub_le_of_le (N : ℕ) {a b : ℤ} (hab : a ≤ b) :
    ‖∑ k ∈ Finset.Ico (-(N : ℤ)) N, ((if k ≤ a then (1 : ℂ) else 0) - if k ≤ b then 1 else 0)‖ ≤
      |(a : ℝ) - b| := by
  have heq : (∑ k ∈ Finset.Ico (-(N : ℤ)) N,
        ((if k ≤ a then (1 : ℂ) else 0) - if k ≤ b then 1 else 0)) =
      -((Finset.Ico (-(N : ℤ)) N).filter (fun k ↦ a < k ∧ k ≤ b)).card := by
    rw [← Finset.sum_boole, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k ≤ a
    · have h2 : k ≤ b := h1.trans hab
      simp [h1, h2]
    · by_cases h2 : k ≤ b
      · have h3 : a < k ∧ k ≤ b := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
  have hsub : (Finset.Ico (-(N : ℤ)) N).filter (fun k ↦ a < k ∧ k ≤ b) ⊆ Finset.Ioc a b :=
    fun k hk ↦ Finset.mem_Ioc.2 (Finset.mem_filter.1 hk).2
  rw [heq, norm_neg, Complex.norm_natCast]
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans_eq ?_
  rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub,
    abs_sub_comm, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ b - a))]

private lemma norm_sum_Ico_ite_sub_le (N : ℕ) (a b : ℤ) :
    ‖∑ k ∈ Finset.Ico (-(N : ℤ)) N, ((if k ≤ a then (1 : ℂ) else 0) - if k ≤ b then 1 else 0)‖ ≤
      |(a : ℝ) - b| := by
  rcases le_or_gt a b with hab | hba
  · exact norm_sum_Ico_ite_sub_le_of_le N hab
  · rw [← norm_neg, ← Finset.sum_neg_distrib, abs_sub_comm]
    simpa only [neg_sub] using norm_sum_Ico_ite_sub_le_of_le N hba.le

private lemma sum_finBox_switchAreaFactor_eq (N : ℕ) (x y z : ℤ × ℤ) :
    (∑ n ∈ finBox N, switchAreaFactor n x y z) =
      (∑ n₁ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₁ ≤ z.1 then (1 : ℂ) else 0) - if n₁ ≤ y.1 then 1 else 0)) *
        (∑ n₂ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₂ ≤ x.2 then (1 : ℂ) else 0) - if n₂ ≤ z.2 then 1 else 0)) -
      (∑ n₂ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₂ ≤ z.2 then (1 : ℂ) else 0) - if n₂ ≤ y.2 then 1 else 0)) *
        (∑ n₁ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₁ ≤ x.1 then (1 : ℂ) else 0) - if n₁ ≤ z.1 then 1 else 0)) := by
  conv_lhs =>
    simp only [finBox, switchAreaFactor_def, Finset.sum_sub_distrib, Finset.sum_product]
  conv_rhs =>
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_comm

private lemma mul_sum_finBox_switchAreaFactor_eq_integral {N : ℕ} {x y z : ℤ × ℤ}
    (hx : x ∈ finBox N) (hy : y ∈ finBox N) (hz : z ∈ finBox N) :
    (-2 * (Real.pi : ℂ) * Complex.I) * (∑ n ∈ finBox N, switchAreaFactor n x y z) =
      ∫ ξ : ℝ × ℝ, crescentFactor ξ x y z := by
  simp only [finBox, Finset.mem_product, Finset.mem_Ico] at hx hy hz
  rw [sum_finBox_switchAreaFactor_eq,
    sum_Ico_ite_sub_eq hz.1.1 hz.1.2 hy.1.1 hy.1.2,
    sum_Ico_ite_sub_eq hx.2.1 hx.2.2 hz.2.1 hz.2.2,
    sum_Ico_ite_sub_eq hz.2.1 hz.2.2 hy.2.1 hy.2.2,
    sum_Ico_ite_sub_eq hx.1.1 hx.1.2 hz.1.1 hz.1.2,
    integral_crescentFactor x y z]
  push_cast; ring

private lemma norm_sum_finBox_switchAreaFactor_le (N : ℕ) (x y z : ℤ × ℤ) :
    ‖∑ n ∈ finBox N, switchAreaFactor n x y z‖ ≤ l1Dist y z * l1Dist z x := by
  rw [sum_finBox_switchAreaFactor_eq]
  have h1 := norm_sum_Ico_ite_sub_le N z.1 y.1
  have h2 := norm_sum_Ico_ite_sub_le N x.2 z.2
  have h3 := norm_sum_Ico_ite_sub_le N z.2 y.2
  have h4 := norm_sum_Ico_ite_sub_le N x.1 z.1
  calc ‖_‖
      ≤ ‖∑ n₁ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₁ ≤ z.1 then (1 : ℂ) else 0) - if n₁ ≤ y.1 then 1 else 0)‖ *
        ‖∑ n₂ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₂ ≤ x.2 then (1 : ℂ) else 0) - if n₂ ≤ z.2 then 1 else 0)‖ +
        ‖∑ n₂ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₂ ≤ z.2 then (1 : ℂ) else 0) - if n₂ ≤ y.2 then 1 else 0)‖ *
        ‖∑ n₁ ∈ Finset.Ico (-(N : ℤ)) N,
          ((if n₁ ≤ x.1 then (1 : ℂ) else 0) - if n₁ ≤ z.1 then 1 else 0)‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ |(z.1 : ℝ) - y.1| * |(x.2 : ℝ) - z.2| + |(z.2 : ℝ) - y.2| * |(x.1 : ℝ) - z.1| := by gcongr
    _ ≤ (|(y.1 : ℝ) - z.1| + |(y.2 : ℝ) - z.2|) * (|(z.1 : ℝ) - x.1| + |(z.2 : ℝ) - x.2|) := by
        rw [abs_sub_comm (z.1 : ℝ) y.1, abs_sub_comm (x.2 : ℝ) z.2,
          abs_sub_comm (z.2 : ℝ) y.2, abs_sub_comm (x.1 : ℝ) z.1]
        have := abs_nonneg ((y.1 : ℝ) - z.1); have := abs_nonneg ((y.2 : ℝ) - z.2)
        have := abs_nonneg ((z.1 : ℝ) - x.1); have := abs_nonneg ((z.2 : ℝ) - x.2); nlinarith
    _ = l1Dist y z * l1Dist z x := by rw [l1Dist_eq_abs_add_abs, l1Dist_eq_abs_add_abs]

private lemma abs_sub_le_of_ite_sub_ne_zero {k a b : ℤ}
    (h : ((if k ≤ a then (1 : ℂ) else 0) - if k ≤ b then 1 else 0) ≠ 0) :
    |(a : ℝ) - k| ≤ |(a : ℝ) - b| := by
  by_cases ha : k ≤ a <;> by_cases hb : k ≤ b
  · exfalso; exact h (by simp [ha, hb])
  · rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ a - k)),
      abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ a - b))]
    exact_mod_cast (by omega : a - k ≤ a - b)
  · rw [abs_of_neg (by exact_mod_cast (by omega : a - k < 0)),
      abs_of_neg (by exact_mod_cast (by omega : a - b < 0))]
    exact_mod_cast (by omega : -(a - k) ≤ -(a - b))
  · exfalso; exact h (by simp [ha, hb])

private lemma norm_switchAreaFactor_le (n x y z : ℤ × ℤ) : ‖switchAreaFactor n x y z‖ ≤ 2 := by
  have hd (p q : Prop) [Decidable p] [Decidable q] :
      ‖(if p then (1 : ℂ) else 0) - (if q then 1 else 0)‖ ≤ 1 := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [switchAreaFactor_def]
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul, norm_mul]
    linarith [mul_le_mul (hd (n.1 ≤ z.1) (n.1 ≤ y.1)) (hd (n.2 ≤ x.2) (n.2 ≤ z.2))
        (norm_nonneg _) zero_le_one,
      mul_le_mul (hd (n.2 ≤ z.2) (n.2 ≤ y.2)) (hd (n.1 ≤ x.1) (n.1 ≤ z.1))
        (norm_nonneg _) zero_le_one])

private lemma l1Dist_le_of_switchAreaFactor_ne_zero {n x y z : ℤ × ℤ}
    (h : switchAreaFactor n x y z ≠ 0) : l1Dist x n ≤ l1Dist y z + l1Dist z x := by
  rw [switchAreaFactor_def, sub_ne_zero] at h
  have h1 : (((if n.1 ≤ z.1 then (1 : ℂ) else 0) - if n.1 ≤ y.1 then 1 else 0) ≠ 0 ∧
      ((if n.2 ≤ x.2 then (1 : ℂ) else 0) - if n.2 ≤ z.2 then 1 else 0) ≠ 0) ∨
      (((if n.2 ≤ z.2 then (1 : ℂ) else 0) - if n.2 ≤ y.2 then 1 else 0) ≠ 0 ∧
      ((if n.1 ≤ x.1 then (1 : ℂ) else 0) - if n.1 ≤ z.1 then 1 else 0) ≠ 0) := by
    by_contra hc; push Not at hc
    by_cases hA1 : ((if n.1 ≤ z.1 then (1 : ℂ) else 0) - if n.1 ≤ y.1 then 1 else 0) = 0 <;>
      by_cases hB1 : ((if n.2 ≤ z.2 then (1 : ℂ) else 0) - if n.2 ≤ y.2 then 1 else 0) = 0
    · apply h; simp [hA1, hB1]
    · apply h; simp [hA1, hc.2 hB1]
    · apply h; simp [hc.1 hA1, hB1]
    · apply h; simp [hc.1 hA1, hc.2 hB1]
  rw [l1Dist_eq_abs_add_abs, l1Dist_eq_abs_add_abs, l1Dist_eq_abs_add_abs]
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have htri : |(x.1 : ℝ) - n.1| ≤ |(x.1 : ℝ) - z.1| + |(z.1 : ℝ) - n.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((x.1 : ℝ) - z.1) ((z.1 : ℝ) - n.1)
    have ha' := abs_sub_le_of_ite_sub_ne_zero ha
    have hb' := abs_sub_le_of_ite_sub_ne_zero hb
    rw [abs_sub_comm (z.1 : ℝ) x.1, abs_sub_comm (z.2 : ℝ) x.2, abs_sub_comm (z.1 : ℝ) y.1] at *
    linarith [abs_nonneg ((y.2 : ℝ) - z.2)]
  · have htri : |(x.2 : ℝ) - n.2| ≤ |(x.2 : ℝ) - z.2| + |(z.2 : ℝ) - n.2| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((x.2 : ℝ) - z.2) ((z.2 : ℝ) - n.2)
    have ha' := abs_sub_le_of_ite_sub_ne_zero ha
    have hb' := abs_sub_le_of_ite_sub_ne_zero hb
    rw [abs_sub_comm (z.1 : ℝ) x.1, abs_sub_comm (z.2 : ℝ) x.2, abs_sub_comm (z.2 : ℝ) y.2] at *
    linarith [abs_nonneg ((y.1 : ℝ) - z.1)]

private lemma le_l1Dist_of_mem_finBox {N R₀ : ℕ} {n x : ℤ × ℤ} (hn : n ∈ finBox N)
    (hx : N + R₀ ≤ max x.1.natAbs x.2.natAbs) : (R₀ : ℝ) ≤ l1Dist x n := by
  simp only [finBox, Finset.mem_product, Finset.mem_Ico] at hn
  rw [l1Dist_def, l1Norm_def, Prod.fst_sub, Prod.snd_sub]
  exact_mod_cast (by omega : R₀ ≤ (x.1 - n.1).natAbs + (x.2 - n.2).natAbs)

private def bdFinset (N R₀ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N + R₀ : ℤ)) (N + R₀) ×ˢ Finset.Icc (-(N + R₀ : ℤ)) (N + R₀)).filter
    fun x ↦ N ≤ max x.1.natAbs x.2.natAbs + R₀ ∧ max x.1.natAbs x.2.natAbs < N + R₀

private lemma card_bdFinset_le {N R₀ : ℕ} (hR₀ : 1 ≤ R₀) (hRN : R₀ < N) :
    ((bdFinset N R₀).card : ℝ) ≤ 24 * (N : ℝ) * (R₀ : ℝ) := by
  let L : ℕ := N - R₀
  let Outer := Finset.Icc (-(N + R₀ : ℤ)) (N + R₀) ×ˢ Finset.Icc (-(N + R₀ : ℤ)) (N + R₀)
  let Inner := Finset.Icc (-(L : ℤ) + 1) (L - 1) ×ˢ Finset.Icc (-(L : ℤ) + 1) (L - 1)
  have hIO : Inner ⊆ Outer := fun x hx ↦ by
    simp only [Inner, Outer, Finset.mem_product, Finset.mem_Icc] at hx ⊢; omega
  have hsub : bdFinset N R₀ ⊆ Outer \ Inner := fun x hx ↦ by
    rw [Finset.mem_sdiff]; refine ⟨(Finset.mem_filter.1 hx).1, fun hix ↦ ?_⟩
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [Inner, Finset.mem_product, Finset.mem_Icc] at hix; omega
  have hO_card : Outer.card = (2 * (N + R₀) + 1) ^ 2 := by
    have h1 : (Finset.Icc (-(N + R₀ : ℤ)) (N + R₀)).card = 2 * (N + R₀) + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.card_product, h1, sq]
  have hI_card : Inner.card = (2 * L - 1) ^ 2 := by
    have h1 : (Finset.Icc (-(L : ℤ) + 1) (L - 1)).card = 2 * L - 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.card_product, h1, sq]
  have hnat : (bdFinset N R₀).card ≤ 24 * N * R₀ := by
    have hL : (L : ℤ) = (N : ℤ) - R₀ := by omega
    have hdiff : (2 * L - 1) ^ 2 + (16 * N * R₀ + 8 * N) = (2 * (N + R₀) + 1) ^ 2 := by
      zify [show 1 ≤ 2 * L by omega]; rw [hL]; ring
    have hsub_eq : (2 * (N + R₀) + 1) ^ 2 - (2 * L - 1) ^ 2 = 16 * N * R₀ + 8 * N :=
      Nat.sub_eq_of_eq_add (hdiff.symm.trans (add_comm _ _))
    have h1 : 8 * N ≤ 8 * N * R₀ := Nat.le_mul_of_pos_right _ hR₀
    calc (bdFinset N R₀).card ≤ (Outer \ Inner).card := Finset.card_le_card hsub
      _ = Outer.card - Inner.card := Finset.card_sdiff_of_subset hIO
      _ = 16 * N * R₀ + 8 * N := by rw [hO_card, hI_card, hsub_eq]
      _ ≤ 16 * N * R₀ + 8 * N * R₀ := Nat.add_le_add_left h1 _
      _ = 24 * N * R₀ := by ring
  exact_mod_cast hnat

private lemma tsum_exp_triple_localized_le {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (n : ℤ × ℤ) :
    (∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), Real.exp (-β * l1Dist t.1 n) *
        Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) ≤
      (4 / (β / 2) ^ 2) ^ 3 := by
  have hws : Summable fun x : ℤ × ℤ ↦ Real.exp (-β * l1Dist x n) :=
    (summable_exp_neg_l1Dist hβ.1 n).congr fun x ↦ by rw [l1Dist_comm]
  have h1 := tsum_weight_mul_exp_triple_le hβ (fun _ ↦ by positivity) hws
  have h2 : (∑' x : ℤ × ℤ, Real.exp (-β * l1Dist x n)) ≤ 4 / (β / 2) ^ 2 := by
    simpa only [l1Dist_comm] using tsum_exp_neg_l1Dist_le hβ.1 hβ.2 n
  calc _ = ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), Real.exp (-β * l1Dist t.1 n) *
          (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) :=
        tsum_congr fun _ ↦ mul_assoc _ _ _
    _ ≤ (∑' x : ℤ × ℤ, Real.exp (-β * l1Dist x n)) * (4 / (β / 2) ^ 2) ^ 2 := h1
    _ ≤ (4 / (β / 2) ^ 2) * (4 / (β / 2) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = (4 / (β / 2) ^ 2) ^ 3 := by ring

private lemma norm_switchAreaFactor_mul_fiberTrace_le {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n x y z : ℤ × ℤ) :
    ‖switchAreaFactor n x y z * tripleFiberTrace P x y z‖ ≤
      2 * (d : ℝ) * C ^ 3 * (Real.exp (-β * l1Dist x n) *
        Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) := by
  by_cases h0 : switchAreaFactor n x y z = 0
  · rw [h0, zero_mul, norm_zero]; positivity
  · have htri := l1Dist_le_of_switchAreaFactor_ne_zero h0
    have hΦ := (norm_fiberTrace_triple_le (opBlock P x y) (opBlock P y z) (opBlock P z x)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (hP x y) (hP y z) (norm_nonneg _)
        (by positivity)) (hP z x) (norm_nonneg _) (by positivity)) (Nat.cast_nonneg d))
    have hexp : Real.exp (-2 * β * l1Dist x y) * Real.exp (-2 * β * l1Dist y z) *
        Real.exp (-2 * β * l1Dist z x) ≤
        Real.exp (-β * l1Dist x n) * Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by
        have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x
        have := l1Dist_nonneg x n; nlinarith)
    rw [norm_mul]
    calc ‖switchAreaFactor n x y z‖ * ‖tripleFiberTrace P x y z‖
        ≤ 2 * ((d : ℝ) * ((C * Real.exp (-2 * β * l1Dist x y)) *
            (C * Real.exp (-2 * β * l1Dist y z)) * (C * Real.exp (-2 * β * l1Dist z x)))) :=
          mul_le_mul (norm_switchAreaFactor_le n x y z) hΦ (norm_nonneg _) (by positivity)
      _ = 2 * (d : ℝ) * C ^ 3 * (Real.exp (-2 * β * l1Dist x y) * Real.exp (-2 * β * l1Dist y z) *
            Real.exp (-2 * β * l1Dist z x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma tsum_ite_norm_le_weight {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {f : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ} {w : ℤ × ℤ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ x, 0 ≤ w x) (hws : Summable w)
    (hf : ∀ t, ‖f t‖ ≤ c * w t.1 *
      (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1))) :
    ‖∑' t, f t‖ ≤ c * (∑' x, w x) * (4 / (β / 2) ^ 2) ^ 2 := by
  have hs_w := (summable_weight_mul_exp_triple hβ.1 hws).mul_left c
  have hs_f : Summable fun t ↦ ‖f t‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ (hf t).trans_eq (by ring)) hs_w
  have h1 : ‖∑' t, f t‖ ≤ ∑' t, ‖f t‖ := norm_tsum_le_tsum_norm hs_f
  have h2 : (∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), ‖f t‖) ≤
      c * ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        w t.1 * (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) :=
    (hs_f.tsum_le_tsum (fun t ↦ (hf t).trans_eq (by ring)) hs_w).trans_eq tsum_mul_left
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left
    (tsum_weight_mul_exp_triple_le hβ hw hws) hc).trans_eq (by ring)))

private lemma tsum_ite_finset_norm_le {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {f : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ} {S : Finset (ℤ × ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ t, ‖f t‖ ≤ (if t.1 ∈ S then c else 0) *
      (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1))) :
    ‖∑' t, f t‖ ≤ c * (S.card : ℝ) * (4 / (β / 2) ^ 2) ^ 2 := by
  let w : ℤ × ℤ → ℝ := fun x ↦ if x ∈ S then (1 : ℝ) else 0
  have hws : Summable w := summable_of_ne_finset_zero (s := S) fun x hx ↦ by simp [w, hx]
  have hsum : (∑' x, w x) = (S.card : ℝ) := by
    rw [tsum_eq_sum (s := S) fun x hx ↦ by simp [w, hx]]
    simp [w]
  rw [← hsum]
  refine tsum_ite_norm_le_weight hβ hc (fun x ↦ by dsimp [w]; split_ifs <;> norm_num) hws
    fun t ↦ (hf t).trans_eq ?_
  dsimp [w]; split_ifs <;> ring

private def boxTermA {d : ℕ} (P : LatticeL2 d →L[ℂ] LatticeL2 d) (N : ℕ)
    (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℂ :=
  (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N, crescentFactor ξ t.1 t.2.1 t.2.2) *
    tripleFiberTrace P t.1 t.2.1 t.2.2

private def boxTermG {d : ℕ} (P : LatticeL2 d →L[ℂ] LatticeL2 d) (N : ℕ)
    (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℂ :=
  (-2 * (Real.pi : ℂ) * Complex.I) * (∑ n ∈ finBox N, switchAreaFactor n t.1 t.2.1 t.2.2) *
    tripleFiberTrace P t.1 t.2.1 t.2.2

private lemma norm_two_mul_pi_mul_I : ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private lemma norm_boxTermA_le_invCube {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (N : ℕ) (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    ‖boxTermA P N t‖ ≤
      216 * ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
        (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
          invCubeWeight ((t.1.1 : ℝ) - ξ.1, (t.1.2 : ℝ) - ξ.2)) *
        (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
  rw [boxTermA, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)).trans
    (integral_norm_crescent_mul_fiberTrace_le hC hβ0 hP t.1 t.2.1 t.2.2 N)

private lemma summable_norm_boxTermA {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) (N : ℕ) :
    Summable fun t ↦ ‖boxTermA P N t‖ := by
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    ((summable_invCube_mul_exp_triple hβ0).mul_left
      (4 * (N : ℝ) ^ 2 * (216 * Kpoly * (1 + 2 * (N : ℝ)) ^ 3)))
  refine (norm_boxTermA_le_invCube hC hβ0 hP N t).trans ?_
  calc 216 * Kpoly *
        (∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
          invCubeWeight ((t.1.1 : ℝ) - ξ.1, (t.1.2 : ℝ) - ξ.2)) *
        (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1))
      ≤ 216 * Kpoly *
          (4 * (N : ℝ) ^ 2 * (1 + 2 * (N : ℝ)) ^ 3 * ((1 + (l1Norm t.1 : ℝ)) ^ 3)⁻¹) *
          (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
        have := integral_invCubeWeight_shift_Icc_le t.1 N; gcongr
    _ = (4 * (N : ℝ) ^ 2 * (216 * Kpoly * (1 + 2 * (N : ℝ)) ^ 3)) *
          (((1 + (l1Norm t.1 : ℝ)) ^ 3)⁻¹ *
            Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by ring

private lemma summable_norm_switch_site {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) (n : ℤ × ℤ) :
    Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_switchAreaFactor_mul_fiberTrace_le hC hβ0 hP n t.1 t.2.1 t.2.2)
    ((summable_exp_triple_localized hβ0 n).mul_left (2 * (d : ℝ) * C ^ 3))

private lemma summable_norm_boxTermG {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) (N : ℕ) :
    Summable fun t ↦ ‖boxTermG P N t‖ := by
  have hG_bd (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖boxTermG P N t‖ ≤ ∑ n ∈ finBox N, (2 * Real.pi) *
        ‖switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2‖ := by
    have heq : boxTermG P N t = ∑ n ∈ finBox N,
        (-2 * (Real.pi : ℂ) * Complex.I) *
          (switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2) := by
      rw [boxTermG, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [norm_mul, norm_two_mul_pi_mul_I]
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hG_bd
    (summable_sum fun n _ ↦ (summable_norm_switch_site hC hβ0 hP n).mul_left (2 * Real.pi))

private lemma norm_boxTermA_sub_boxTermG_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (N : ℕ) (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    ‖boxTermA P N t - boxTermG P N t‖ ≤
      (432 + 2 * Real.pi) *
        ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
        (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
  let B : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  have hpoly := norm_poly_mul_tripleFiberTrace_le hC hβ0 hP t.1 t.2.1 t.2.2
  have h12 : (1 : ℝ) ≤ (1 + l1Dist t.1 t.2.1) ^ 2 :=
    one_le_pow₀ (by linarith [l1Dist_nonneg t.1 t.2.1])
  have hA_le : ‖boxTermA P N t‖ ≤ 432 * Kpoly *
      (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
    rw [boxTermA, norm_mul]
    calc ‖∫ ξ in B, crescentFactor ξ t.1 t.2.1 t.2.2‖ * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖
        ≤ (432 * (1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
            (1 + l1Dist t.2.2 t.1)) * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖ :=
          mul_le_mul_of_nonneg_right (norm_setIntegral_crescentFactor_le t.1 t.2.1 t.2.2 B)
            (norm_nonneg _)
      _ = 432 * ((1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
            (1 + l1Dist t.2.2 t.1) * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖) := by ring
      _ ≤ 432 * (Kpoly * (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1))) :=
          mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = _ := by ring
  have hG_le : ‖boxTermG P N t‖ ≤ (2 * Real.pi) * Kpoly *
      (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
    have hsw : l1Dist t.2.1 t.2.2 * l1Dist t.2.2 t.1 ≤
        (1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) * (1 + l1Dist t.2.2 t.1) := by
      have := l1Dist_nonneg t.2.1 t.2.2; have := l1Dist_nonneg t.2.2 t.1
      calc l1Dist t.2.1 t.2.2 * l1Dist t.2.2 t.1
          = 1 * l1Dist t.2.1 t.2.2 * l1Dist t.2.2 t.1 := by ring
        _ ≤ (1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) * (1 + l1Dist t.2.2 t.1) := by
            gcongr <;> linarith
    rw [boxTermG, norm_mul, norm_mul, norm_two_mul_pi_mul_I]
    calc 2 * Real.pi * ‖∑ n ∈ finBox N, switchAreaFactor n t.1 t.2.1 t.2.2‖ *
          ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖
        ≤ 2 * Real.pi * (l1Dist t.2.1 t.2.2 * l1Dist t.2.2 t.1) *
            ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖ := by
          have := Real.pi_pos; have := norm_sum_finBox_switchAreaFactor_le N t.1 t.2.1 t.2.2
          gcongr
      _ ≤ 2 * Real.pi * ((1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
            (1 + l1Dist t.2.2 t.1)) * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖ := by
          have := Real.pi_pos; gcongr
      _ = (2 * Real.pi) * ((1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
            (1 + l1Dist t.2.2 t.1) * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖) := by ring
      _ ≤ (2 * Real.pi) * (Kpoly * (Real.exp (-β * l1Dist t.1 t.2.1) *
            Real.exp (-β * l1Dist t.2.2 t.1))) :=
          mul_le_mul_of_nonneg_left hpoly (by have := Real.pi_pos; positivity)
      _ = _ := by ring
  exact (norm_sub_le _ _).trans ((add_le_add hA_le hG_le).trans_eq (by ring))

private lemma tsum_boxInterior_norm_le {d N R₀ : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hR₀ : 1 ≤ R₀) :
    ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
            l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀ then
          boxTermA P N t - boxTermG P N t else 0‖ ≤
      4 * (N : ℝ) ^ 2 *
        ((864 * ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
          (4 / (β / 2) ^ 2) ^ 2) * (R₀ : ℝ)⁻¹) := by
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  have hKpoly0 : 0 ≤ Kpoly := by dsimp [Kpoly]; have := hβ.1; positivity
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hpt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
          l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀ then
          boxTermA P N t - boxTermG P N t else 0‖ ≤
        (if t.1 ∈ finBox N then 864 * Kpoly * (R₀ : ℝ)⁻¹ else 0) *
          (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
    split_ifs with hI hmem
    · rcases hI with ⟨hxN, hxy, hzx⟩
      have hxyN : (t.1.1 - t.2.1.1).natAbs + (t.1.2 - t.2.1.2).natAbs < R₀ := by
        have : (((t.1.1 - t.2.1.1).natAbs + (t.1.2 - t.2.1.2).natAbs : ℕ) : ℝ) < (R₀ : ℝ) := by
          simpa [l1Dist_def, l1Norm_def] using hxy
        exact_mod_cast this
      have hzxN : (t.2.2.1 - t.1.1).natAbs + (t.2.2.2 - t.1.2).natAbs < R₀ := by
        have : (((t.2.2.1 - t.1.1).natAbs + (t.2.2.2 - t.1.2).natAbs : ℕ) : ℝ) < (R₀ : ℝ) := by
          simpa [l1Dist_def, l1Norm_def] using hzx
        exact_mod_cast this
      have hy_mem : t.2.1 ∈ finBox N := by
        simp only [finBox, Finset.mem_product, Finset.mem_Ico]; omega
      have hz_mem : t.2.2 ∈ finBox N := by
        simp only [finBox, Finset.mem_product, Finset.mem_Ico]; omega
      have hGt : boxTermG P N t =
          (∫ ξ : ℝ × ℝ, crescentFactor ξ t.1 t.2.1 t.2.2) * tripleFiberTrace P t.1 t.2.1 t.2.2 := by
        rw [boxTermG, mul_sum_finBox_switchAreaFactor_eq_integral hmem hy_mem hz_mem]
      have hmax_le : max |(t.1.1 : ℝ)| |(t.1.2 : ℝ)| + (R₀ : ℝ) ≤ (N : ℝ) := by
        have h1 : |(t.1.1 : ℝ)| = (t.1.1.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h2 : |(t.1.2 : ℝ)| = (t.1.2.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, h2]; exact_mod_cast (by omega : max t.1.1.natAbs t.1.2.natAbs + R₀ ≤ N)
      have hN_ge : max |(t.1.1 : ℝ)| |(t.1.2 : ℝ)| + 1 ≤ (N : ℝ) := by
        have : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
        linarith
      have hsub_inv : ((N : ℝ) - max |(t.1.1 : ℝ)| |(t.1.2 : ℝ)|)⁻¹ ≤ (R₀ : ℝ)⁻¹ :=
        inv_anti₀ hR₀pos (by linarith)
      have hdiff_bd := norm_setIntegral_Icc_crescentFactor_sub_le t.1 t.2.1 t.2.2 (N : ℝ) hN_ge
      have hpoly := norm_poly_mul_tripleFiberTrace_le hC hβ.1 hP t.1 t.2.1 t.2.2
      rw [boxTermA, hGt, ← sub_mul, norm_mul, norm_sub_rev]
      calc ‖(∫ ξ : ℝ × ℝ, crescentFactor ξ t.1 t.2.1 t.2.2) -
              ∫ ξ in Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N,
                crescentFactor ξ t.1 t.2.1 t.2.2‖ * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖
          ≤ (864 * (1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
              (1 + l1Dist t.2.2 t.1) / ((N : ℝ) - max |(t.1.1 : ℝ)| |(t.1.2 : ℝ)|)) *
              ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖ :=
            mul_le_mul_of_nonneg_right hdiff_bd (norm_nonneg _)
        _ = 864 * ((N : ℝ) - max |(t.1.1 : ℝ)| |(t.1.2 : ℝ)|)⁻¹ *
              ((1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
                (1 + l1Dist t.2.2 t.1) * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ 864 * (R₀ : ℝ)⁻¹ * (Kpoly * (Real.exp (-β * l1Dist t.1 t.2.1) *
              Real.exp (-β * l1Dist t.2.2 t.1))) := by
            have hnn : 0 ≤ (1 + l1Dist t.1 t.2.1) ^ 2 * (1 + l1Dist t.2.1 t.2.2) *
                (1 + l1Dist t.2.2 t.1) * ‖tripleFiberTrace P t.1 t.2.1 t.2.2‖ := by
              have := l1Dist_nonneg t.1 t.2.1; have := l1Dist_nonneg t.2.1 t.2.2
              have := l1Dist_nonneg t.2.2 t.1; positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsub_inv (by norm_num)) hpoly hnn
              (by positivity)
        _ = _ := by ring
    · exfalso; apply hmem
      simp only [finBox, Finset.mem_product, Finset.mem_Ico]; have := hI.1; omega
    · rw [norm_zero]; positivity
    · rw [norm_zero, zero_mul]
  exact (tsum_ite_finset_norm_le hβ (by positivity) hpt).trans_eq (by rw [card_finBox N]; ring)

private lemma tsum_boxFar_norm_le {d N R₀ : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
            ¬ (l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀) then
          boxTermA P N t - boxTermG P N t else 0‖ ≤
      4 * (N : ℝ) ^ 2 *
        (((432 + 2 * Real.pi) *
          ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
          (4 / (β / 4) ^ 2) ^ 2) * Real.exp (-(β / 2) * (R₀ : ℝ))) := by
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  have hKpoly0 : 0 ≤ Kpoly := by dsimp [Kpoly]; have := hβ.1; positivity
  have hβh : β / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hpt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
          ¬ (l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀) then
          boxTermA P N t - boxTermG P N t else 0‖ ≤
        (if t.1 ∈ finBox N then
            (432 + 2 * Real.pi) * Kpoly * Real.exp (-(β / 2) * (R₀ : ℝ)) else 0) *
          (Real.exp (-(β / 2) * l1Dist t.1 t.2.1) * Real.exp (-(β / 2) * l1Dist t.2.2 t.1)) := by
    split_ifs with hF hmem
    · have hfar : (R₀ : ℝ) ≤ l1Dist t.1 t.2.1 + l1Dist t.2.2 t.1 := by
        have := l1Dist_nonneg t.1 t.2.1; have := l1Dist_nonneg t.2.2 t.1
        by_contra hc; exact hF.2 ⟨by linarith, by linarith⟩
      have hexp : Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1) ≤
          Real.exp (-(β / 2) * (R₀ : ℝ)) *
            (Real.exp (-(β / 2) * l1Dist t.1 t.2.1) *
              Real.exp (-(β / 2) * l1Dist t.2.2 t.1)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by have := hβ.1; nlinarith)
      exact (norm_boxTermA_sub_boxTermG_le hC hβ.1 hP N t).trans
        ((mul_le_mul_of_nonneg_left hexp (by have := Real.pi_pos; positivity)).trans_eq
          (by ring))
    · exfalso; apply hmem
      simp only [finBox, Finset.mem_product, Finset.mem_Ico]; have := hF.1; omega
    · rw [norm_zero]; have := Real.pi_pos; positivity
    · rw [norm_zero, zero_mul]
  have h2 := tsum_ite_finset_norm_le hβh (by have := Real.pi_pos; positivity) hpt
  rw [card_finBox N, show β / 2 / 2 = β / 4 by ring] at h2
  exact h2.trans_eq (by dsimp [Kpoly]; ring)

private lemma tsum_boxBoundary_norm_le {d N R₀ : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hR₀ : 1 ≤ R₀) (hRN : R₀ < N) :
    ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        if N ≤ max t.1.1.natAbs t.1.2.natAbs + R₀ ∧ max t.1.1.natAbs t.1.2.natAbs < N + R₀ then
          boxTermA P N t - boxTermG P N t else 0‖ ≤
      4 * (N : ℝ) ^ 2 *
        ((6 * (432 + 2 * Real.pi) *
          ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
          (4 / (β / 2) ^ 2) ^ 2) * ((R₀ : ℝ) / (N : ℝ))) := by
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  have hKpoly0 : 0 ≤ Kpoly := by dsimp [Kpoly]; have := hβ.1; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖if N ≤ max t.1.1.natAbs t.1.2.natAbs + R₀ ∧ max t.1.1.natAbs t.1.2.natAbs < N + R₀ then
          boxTermA P N t - boxTermG P N t else 0‖ ≤
        (if t.1 ∈ bdFinset N R₀ then (432 + 2 * Real.pi) * Kpoly else 0) *
          (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
    split_ifs with hB hmem
    · exact norm_boxTermA_sub_boxTermG_le hC hβ.1 hP N t
    · exfalso; apply hmem
      simp only [bdFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hB⟩
    · rw [norm_zero]; have := Real.pi_pos; positivity
    · rw [norm_zero, zero_mul]
  have h3 := tsum_ite_finset_norm_le hβ (by have := Real.pi_pos; positivity) hpt
  have hcard := card_bdFinset_le hR₀ hRN
  calc ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), _‖
      ≤ (432 + 2 * Real.pi) * Kpoly * ((bdFinset N R₀).card : ℝ) * (4 / (β / 2) ^ 2) ^ 2 := h3
    _ ≤ (432 + 2 * Real.pi) * Kpoly * (24 * (N : ℝ) * (R₀ : ℝ)) * (4 / (β / 2) ^ 2) ^ 2 := by
        have := Real.pi_pos; gcongr
    _ = 4 * (N : ℝ) ^ 2 * ((6 * (432 + 2 * Real.pi) * Kpoly * (4 / (β / 2) ^ 2) ^ 2) *
          ((R₀ : ℝ) / (N : ℝ))) := by field_simp [hNpos.ne']; ring

private lemma tsum_boxExteriorA_norm_le {d N R₀ : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hR₀ : 1 ≤ R₀) :
    ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermA P N t else 0‖ ≤
      4 * (N : ℝ) ^ 2 *
        ((23328 * ((d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))) *
          (4 / (β / 2) ^ 2) ^ 2) * (R₀ : ℝ)⁻¹) := by
  let B : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) N ×ˢ Set.Icc (-(N : ℝ)) N
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  have hKpoly0 : 0 ≤ Kpoly := by dsimp [Kpoly]; have := hβ.1; positivity
  let Sext : Set (ℤ × ℤ) := {x : ℤ × ℤ | N + R₀ ≤ max x.1.natAbs x.2.natAbs}
  let w : ℤ × ℤ → ℝ := Sext.indicator fun x ↦
    ∫ ξ in B, invCubeWeight ((x.1 : ℝ) - ξ.1, (x.2 : ℝ) - ξ.2)
  have hcompl := tsum_setIntegral_Icc_invCubeWeight_compl_le (N := N) hR₀
  have hws : Summable w := (summable_subtype_iff_indicator (s := Sext)).1 hcompl.1
  have hwnn (x : ℤ × ℤ) : 0 ≤ w x := by
    dsimp [w]; by_cases hx : x ∈ Sext
    · rw [Set.indicator_of_mem hx]; exact integral_nonneg fun _ ↦ invCubeWeight_nonneg _
    · rw [Set.indicator_of_notMem hx]
  have hw_sum : (∑' x, w x) ≤ 4 * (N : ℝ) ^ 2 * (108 / (R₀ : ℝ)) := by
    rw [show (∑' x, w x) = ∑' x : Sext,
        ∫ ξ in B, invCubeWeight ((x.1.1 : ℝ) - ξ.1, (x.1.2 : ℝ) - ξ.2) from
      (tsum_subtype Sext _).symm]
    exact hcompl.2
  have hpt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermA P N t else 0‖ ≤
        216 * Kpoly * w t.1 *
          (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
    split_ifs with hE
    · have hmem : t.1 ∈ Sext := hE
      rw [show w t.1 = ∫ ξ in B, invCubeWeight ((t.1.1 : ℝ) - ξ.1, (t.1.2 : ℝ) - ξ.2) from
        Set.indicator_of_mem hmem _]
      exact norm_boxTermA_le_invCube hC hβ.1 hP N t
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg (by positivity) (hwnn t.1)) (by positivity)
  calc ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), _‖
      ≤ 216 * Kpoly * (∑' x, w x) * (4 / (β / 2) ^ 2) ^ 2 :=
        tsum_ite_norm_le_weight hβ (by positivity) hwnn hws hpt
    _ ≤ 216 * Kpoly * (4 * (N : ℝ) ^ 2 * (108 / (R₀ : ℝ))) * (4 / (β / 2) ^ 2) ^ 2 := by gcongr
    _ = 4 * (N : ℝ) ^ 2 * ((23328 * Kpoly * (4 / (β / 2) ^ 2) ^ 2) * (R₀ : ℝ)⁻¹) := by
        rw [div_eq_mul_inv]; ring

private lemma tsum_ite_finBox_switch_norm_le {d N R₀ : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermG P N t else 0‖ ≤
      4 * (N : ℝ) ^ 2 *
        (4 * Real.pi * (d : ℝ) * C ^ 3 * (4 / (β / 4) ^ 2) ^ 3 *
          Real.exp (-(β / 2) * (R₀ : ℝ))) := by
  have hβh : β / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  let c0 : ℝ := 4 * Real.pi * (d : ℝ) * C ^ 3 * Real.exp (-(β / 2) * (R₀ : ℝ))
  have hc0 : 0 ≤ c0 := by dsimp [c0]; have := Real.pi_pos; positivity
  let dom : (ℤ × ℤ) → ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → ℝ := fun n t ↦
    c0 * (Real.exp (-(β / 2) * l1Dist t.1 n) * Real.exp (-(β / 2) * l1Dist t.1 t.2.1) *
      Real.exp (-(β / 2) * l1Dist t.2.2 t.1))
  have hdom_sum (n : ℤ × ℤ) : Summable (dom n) :=
    (summable_exp_triple_localized hβh.1 n).mul_left c0
  have hpt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermG P N t else 0‖ ≤
        ∑ n ∈ finBox N, dom n t := by
    split_ifs with hExt
    · have hrew : boxTermG P N t =
          ∑ n ∈ finBox N, (-2 * (Real.pi : ℂ) * Complex.I) *
            (switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2) := by
        rw [boxTermG, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hrew]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      have hdist : (R₀ : ℝ) ≤ l1Dist t.1 n := le_l1Dist_of_mem_finBox hn hExt
      have hexp : Real.exp (-β * l1Dist t.1 n) * Real.exp (-β * l1Dist t.1 t.2.1) *
          Real.exp (-β * l1Dist t.2.2 t.1) ≤ Real.exp (-(β / 2) * (R₀ : ℝ)) *
            (Real.exp (-(β / 2) * l1Dist t.1 n) * Real.exp (-(β / 2) * l1Dist t.1 t.2.1) *
              Real.exp (-(β / 2) * l1Dist t.2.2 t.1)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by
          have := l1Dist_nonneg t.1 t.2.1; have := l1Dist_nonneg t.2.2 t.1
          have := hβ.1; nlinarith)
      rw [norm_mul, norm_two_mul_pi_mul_I]
      calc (2 * Real.pi) * ‖switchAreaFactor n t.1 t.2.1 t.2.2 *
              tripleFiberTrace P t.1 t.2.1 t.2.2‖
          ≤ (2 * Real.pi) * (2 * (d : ℝ) * C ^ 3 * (Real.exp (-β * l1Dist t.1 n) *
              Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1))) :=
            mul_le_mul_of_nonneg_left
              (norm_switchAreaFactor_mul_fiberTrace_le hC hβ.1 hP n t.1 t.2.1 t.2.2)
              (by have := Real.pi_pos; positivity)
        _ ≤ (2 * Real.pi) * (2 * (d : ℝ) * C ^ 3 * (Real.exp (-(β / 2) * (R₀ : ℝ)) *
              (Real.exp (-(β / 2) * l1Dist t.1 n) * Real.exp (-(β / 2) * l1Dist t.1 t.2.1) *
                Real.exp (-(β / 2) * l1Dist t.2.2 t.1)))) := by
            have := Real.pi_pos; gcongr
        _ = dom n t := by dsimp [dom, c0]; ring
    · rw [norm_zero]; exact Finset.sum_nonneg fun n _ ↦ by dsimp [dom]; positivity
  have hs_dom : Summable fun t ↦ ∑ n ∈ finBox N, dom n t := summable_sum fun n _ ↦ hdom_sum n
  have hs_f : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermG P N t else 0‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hs_dom
  calc ‖∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), _‖
      ≤ ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), ‖_‖ := norm_tsum_le_tsum_norm hs_f
    _ ≤ ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), ∑ n ∈ finBox N, dom n t :=
        hs_f.tsum_le_tsum hpt hs_dom
    _ = ∑ n ∈ finBox N, ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), dom n t :=
        Summable.tsum_finsetSum fun n _ ↦ hdom_sum n
    _ ≤ ∑ _n ∈ finBox N, c0 * (4 / (β / 4) ^ 2) ^ 3 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [show (∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), dom n t) =
            c0 * ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), Real.exp (-(β / 2) * l1Dist t.1 n) *
              Real.exp (-(β / 2) * l1Dist t.1 t.2.1) *
              Real.exp (-(β / 2) * l1Dist t.2.2 t.1) from tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        simpa only [show β / 2 / 2 = β / 4 by ring] using tsum_exp_triple_localized_le hβh n
    _ = 4 * (N : ℝ) ^ 2 *
          (4 * Real.pi * (d : ℝ) * C ^ 3 * (4 / (β / 4) ^ 2) ^ 3 *
            Real.exp (-(β / 2) * (R₀ : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_finBox N]; dsimp [c0]; ring

private lemma summable_ite_of_summable_norm {α : Type*} (f : α → ℂ)
    (hf : Summable fun t ↦ ‖f t‖) (p : α → Prop) [DecidablePred p] :
    Summable fun t ↦ if p t then f t else 0 :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun t ↦ by split_ifs <;> simp [norm_nonneg]) hf)

private lemma sum_finBox_boxTermG_eq {d N : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP_proj : IsStarProjection P) {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) *
        ((-2 * (Real.pi : ℂ) * Complex.I) *
          (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace) =
      ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), boxTermG P N t := by
  let σ₀ : ℂ := (-2 * (Real.pi : ℂ) * Complex.I) *
    (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace
  have hσ_n (n : ℤ × ℤ) : σ₀ = ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
      (-2 * (Real.pi : ℂ) * Complex.I) *
        (switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2) := by
    have hinv := (operatorTrace_proj_comm_switch_eq_of_exp_decay hP_proj
      ⟨C, hC, β, hβ, hP⟩ n).2
    have hts := operatorTrace_proj_comm_switch_eq_tsum hC hβ hP n
    dsimp only [σ₀]; rw [← hinv, hts, ← tsum_mul_left]; rfl
  calc ((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) * σ₀
      = ∑ _n ∈ finBox N, σ₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast, card_finBox N]
    _ = ∑ n ∈ finBox N, ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
          (-2 * (Real.pi : ℂ) * Complex.I) *
            (switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2) :=
        Finset.sum_congr rfl fun n _ ↦ hσ_n n
    _ = ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), ∑ n ∈ finBox N,
          (-2 * (Real.pi : ℂ) * Complex.I) *
            (switchAreaFactor n t.1 t.2.1 t.2.2 * tripleFiberTrace P t.1 t.2.1 t.2.2) :=
        (Summable.tsum_finsetSum fun n _ ↦
          (summable_norm_switch_site hC hβ.1 hP n).of_norm.mul_left _).symm
    _ = ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), boxTermG P N t := tsum_congr fun t ↦ by
        rw [boxTermG, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma boxTerm_decomp_eq {d : ℕ} (P : LatticeL2 d →L[ℂ] LatticeL2 d) (N R₀ : ℕ)
    (hsA : Summable fun t ↦ ‖boxTermA P N t‖)
    (hsG : Summable fun t ↦ ‖boxTermG P N t‖) :
    (∑' t, boxTermA P N t) - (∑' t, boxTermG P N t) =
      (∑' t, if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
          l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀ then
          boxTermA P N t - boxTermG P N t else 0) +
        (∑' t, if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
            ¬ (l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀) then
            boxTermA P N t - boxTermG P N t else 0) +
        (∑' t, if N ≤ max t.1.1.natAbs t.1.2.natAbs + R₀ ∧
            max t.1.1.natAbs t.1.2.natAbs < N + R₀ then
            boxTermA P N t - boxTermG P N t else 0) +
        ((∑' t, if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermA P N t else 0) -
          (∑' t, if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermG P N t else 0)) := by
  let A := boxTermA P N
  let G := boxTermG P N
  let pInt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
    max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧ l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀
  let pFar (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
    max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧ ¬ (l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀)
  let pBd (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
    N ≤ max t.1.1.natAbs t.1.2.natAbs + R₀ ∧ max t.1.1.natAbs t.1.2.natAbs < N + R₀
  let pExt (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Prop := N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs
  let f1 : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun t ↦ if pInt t then A t - G t else 0
  let f2 : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun t ↦ if pFar t then A t - G t else 0
  let f3 : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun t ↦ if pBd t then A t - G t else 0
  let f4 : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun t ↦ if pExt t then A t else 0
  let f5 : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun t ↦ if pExt t then G t else 0
  have hsAG : Summable fun t ↦ ‖A t - G t‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ norm_sub_le _ _) (hsA.add hsG)
  have hs1 : Summable f1 := summable_ite_of_summable_norm (fun t ↦ A t - G t) hsAG pInt
  have hs2 : Summable f2 := summable_ite_of_summable_norm (fun t ↦ A t - G t) hsAG pFar
  have hs3 : Summable f3 := summable_ite_of_summable_norm (fun t ↦ A t - G t) hsAG pBd
  have hs4 : Summable f4 := summable_ite_of_summable_norm A hsA pExt
  have hs5 : Summable f5 := summable_ite_of_summable_norm G hsG pExt
  rw [← hsA.of_norm.tsum_sub hsG.of_norm, ← hs4.tsum_sub hs5, ← hs1.tsum_add hs2,
    ← (hs1.add hs2).tsum_add hs3, ← ((hs1.add hs2).add hs3).tsum_add (hs4.sub hs5)]
  refine tsum_congr fun t ↦ ?_
  by_cases h1 : max t.1.1.natAbs t.1.2.natAbs + R₀ < N
  · by_cases h2 : l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀
    · have hp1 : pInt t := ⟨h1, h2.1, h2.2⟩
      have hp2 : ¬ pFar t := fun h ↦ h.2 h2
      have hp3 : ¬ pBd t := fun h ↦ by omega
      have hp4 : ¬ pExt t := fun h ↦ by omega
      simp [A, G, f1, f2, f3, f4, f5, hp1, hp2, hp3, hp4]
    · have hp1 : ¬ pInt t := fun h ↦ h2 ⟨h.2.1, h.2.2⟩
      have hp2 : pFar t := ⟨h1, h2⟩
      have hp3 : ¬ pBd t := fun h ↦ by omega
      have hp4 : ¬ pExt t := fun h ↦ by omega
      simp [A, G, f1, f2, f3, f4, f5, hp1, hp2, hp3, hp4]
  · by_cases h3 : max t.1.1.natAbs t.1.2.natAbs < N + R₀
    · have hp1 : ¬ pInt t := fun h ↦ h1 h.1
      have hp2 : ¬ pFar t := fun h ↦ h1 h.1
      have hp3 : pBd t := ⟨by omega, h3⟩
      have hp4 : ¬ pExt t := fun h ↦ by omega
      simp [A, G, f1, f2, f3, f4, f5, hp1, hp2, hp3, hp4]
    · have hp1 : ¬ pInt t := fun h ↦ h1 h.1
      have hp2 : ¬ pFar t := fun h ↦ h1 h.1
      have hp3 : ¬ pBd t := fun h ↦ h3 h.2
      have hp4 : pExt t := by omega
      simp [A, G, f1, f2, f3, f4, f5, hp1, hp2, hp3, hp4]

private lemma norm_le_of_four_N_sq_mul_le {N : ℕ} (hN : 0 < N)
    {x M1 M2 M3 M4 M5 r1 r2 r3 : ℝ}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (h5 : 0 ≤ M5)
    (hx : 4 * (N : ℝ) ^ 2 * x ≤
      4 * (N : ℝ) ^ 2 * (M1 * r1) + 4 * (N : ℝ) ^ 2 * (M2 * r3) +
      4 * (N : ℝ) ^ 2 * (M3 * r2) +
      (4 * (N : ℝ) ^ 2 * (M4 * r1) + 4 * (N : ℝ) ^ 2 * (M5 * r3))) :
    x ≤ (M1 + M2 + M3 + M4 + M5) * (r1 + r2 + r3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow : 0 < 4 * (N : ℝ) ^ 2 := by positivity
  have hmul : 4 * (N : ℝ) ^ 2 * x ≤
      4 * (N : ℝ) ^ 2 * ((M1 + M2 + M3 + M4 + M5) * (r1 + r2 + r3)) := by
    calc 4 * (N : ℝ) ^ 2 * x
        ≤ 4 * (N : ℝ) ^ 2 * (M1 * r1 + M2 * r3 + M3 * r2 + M4 * r1 + M5 * r3) := by
          linarith only [hx]
      _ ≤ 4 * (N : ℝ) ^ 2 * ((M1 + M2 + M3 + M4 + M5) * (r1 + r2 + r3)) := by
          refine mul_le_mul_of_nonneg_left ?_ hpow.le
          nlinarith only [hr1, hr2, hr3, h1, h2, h3, h4, h5]
  exact le_of_mul_le_mul_left hmul hpow

private lemma norm_index_sub_bulk_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP_proj : IsStarProjection P) {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N R₀ : ℕ}, 1 ≤ R₀ → R₀ < N →
      ‖((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) -
          (-2 * (Real.pi : ℂ) * Complex.I) *
            (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace‖ ≤
        K * ((R₀ : ℝ)⁻¹ + (R₀ : ℝ) / (N : ℝ) + Real.exp (-(β / 2) * (R₀ : ℝ))) := by
  let Kpoly : ℝ := (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹))
  let M1 : ℝ := 864 * Kpoly * (4 / (β / 2) ^ 2) ^ 2
  let M2 : ℝ := (432 + 2 * Real.pi) * Kpoly * (4 / (β / 4) ^ 2) ^ 2
  let M3 : ℝ := 6 * (432 + 2 * Real.pi) * Kpoly * (4 / (β / 2) ^ 2) ^ 2
  let M4 : ℝ := 23328 * Kpoly * (4 / (β / 2) ^ 2) ^ 2
  let M5 : ℝ := 4 * Real.pi * (d : ℝ) * C ^ 3 * (4 / (β / 4) ^ 2) ^ 3
  have hKpoly0 : 0 ≤ Kpoly := by dsimp [Kpoly]; have := hβ.1; positivity
  have hM1 : 0 ≤ M1 := by dsimp [M1]; positivity
  have hM2 : 0 ≤ M2 := by dsimp [M2]; have := Real.pi_pos; positivity
  have hM3 : 0 ≤ M3 := by dsimp [M3]; have := Real.pi_pos; positivity
  have hM4 : 0 ≤ M4 := by dsimp [M4]; positivity
  have hM5 : 0 ≤ M5 := by dsimp [M5]; have := Real.pi_pos; positivity
  refine ⟨M1 + M2 + M3 + M4 + M5, by linarith only [hM1, hM2, hM3, hM4, hM5],
    fun {N R₀} hR₀ hRN ↦ ?_⟩
  let I₀ : ℂ := ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ)
  let σ₀ : ℂ := (-2 * (Real.pi : ℂ) * Complex.I) *
    (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace
  have hLHS_eq : ((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) * I₀ = ∑' t, boxTermA P N t := by
    simpa only [I₀, boxTermA, tripleFiberTrace] using
      setIntegral_Icc_index_eq_tsum (N := N) hP_proj hC hβ hP
  have hRHS_eq : ((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) * σ₀ = ∑' t, boxTermG P N t :=
    sum_finBox_boxTermG_eq hP_proj hC hβ hP
  have hf1_bd := tsum_boxInterior_norm_le (P := P) (N := N) hC hβ hP hR₀
  have hf2_bd := tsum_boxFar_norm_le (P := P) (N := N) (R₀ := R₀) hC hβ hP
  have hf3_bd := tsum_boxBoundary_norm_le (P := P) hC hβ hP hR₀ hRN
  have hf4_bd := tsum_boxExteriorA_norm_le (P := P) (N := N) hC hβ hP hR₀
  have hf5_bd := tsum_ite_finBox_switch_norm_le (P := P) (N := N) (R₀ := R₀) hC hβ hP
  have hLHS_norm : ‖((4 * (N : ℝ) ^ 2 : ℝ) : ℂ) * (I₀ - σ₀)‖ = 4 * (N : ℝ) ^ 2 * ‖I₀ - σ₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri : 4 * (N : ℝ) ^ 2 * ‖I₀ - σ₀‖ ≤
      ‖∑' t, if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
          l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀ then
          boxTermA P N t - boxTermG P N t else 0‖ +
        ‖∑' t, if max t.1.1.natAbs t.1.2.natAbs + R₀ < N ∧
            ¬ (l1Dist t.1 t.2.1 < R₀ ∧ l1Dist t.2.2 t.1 < R₀) then
            boxTermA P N t - boxTermG P N t else 0‖ +
        ‖∑' t, if N ≤ max t.1.1.natAbs t.1.2.natAbs + R₀ ∧
            max t.1.1.natAbs t.1.2.natAbs < N + R₀ then
            boxTermA P N t - boxTermG P N t else 0‖ +
        (‖∑' t, if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermA P N t else 0‖ +
          ‖∑' t, if N + R₀ ≤ max t.1.1.natAbs t.1.2.natAbs then boxTermG P N t else 0‖) := by
    rw [← hLHS_norm, mul_sub, hLHS_eq, hRHS_eq, boxTerm_decomp_eq P N R₀
      (summable_norm_boxTermA hC hβ.1 hP N) (summable_norm_boxTermG hC hβ.1 hP N)]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) (norm_sub_le _ _))
  have hx : 4 * (N : ℝ) ^ 2 * ‖I₀ - σ₀‖ ≤
      4 * (N : ℝ) ^ 2 * (M1 * (R₀ : ℝ)⁻¹) +
      4 * (N : ℝ) ^ 2 * (M2 * Real.exp (-(β / 2) * (R₀ : ℝ))) +
      4 * (N : ℝ) ^ 2 * (M3 * ((R₀ : ℝ) / (N : ℝ))) +
      (4 * (N : ℝ) ^ 2 * (M4 * (R₀ : ℝ)⁻¹) +
        4 * (N : ℝ) ^ 2 * (M5 * Real.exp (-(β / 2) * (R₀ : ℝ)))) :=
    htri.trans (add_le_add (add_le_add (add_le_add hf1_bd hf2_bd) hf3_bd)
      (add_le_add hf4_bd hf5_bd))
  exact norm_le_of_four_N_sq_mul_le (by omega) (by positivity) (by positivity) (by positivity)
    hM1 hM2 hM3 hM4 hM5 hx

/-- For any orthogonal projection $P$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ with exponentially
decaying off-diagonal blocks, its Kubo bulk conductance
$-2\pi i \, \mathrm{Tr}(P [[P, \Lambda_1], [P, \Lambda_2]])$ equals the Fredholm index of the
Laughlin projection-pair operator $P U_0 P$. -/
theorem bulkConductance_eq_index_of_exp_decay {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP_proj : IsStarProjection P) {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    (-2 * (Real.pi : ℂ) * Complex.I) *
        (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace =
      ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) := by
  obtain ⟨K, hK, hbd⟩ := norm_index_sub_bulk_le hP_proj hC hβ hP
  let err : ℕ → ℝ := fun m ↦
    K * (((m ^ 3 : ℕ) : ℝ)⁻¹ + ((m ^ 3 : ℕ) : ℝ) / ((m ^ 4 : ℕ) : ℝ) +
      Real.exp (-(β / 2) * ((m ^ 3 : ℕ) : ℝ)))
  have hm3 : Tendsto (fun m : ℕ ↦ ((m ^ 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Nat.le_self_pow (by decide) m) tendsto_id)
  have ht1 : Tendsto (fun m : ℕ ↦ (((m ^ 3 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hm3
  have ht2 : Tendsto (fun m : ℕ ↦ ((m ^ 3 : ℕ) : ℝ) / ((m ^ 4 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
      (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only [Function.comp_apply]; push_cast; field_simp [hm0]
  have ht3 : Tendsto (fun m : ℕ ↦ Real.exp (-(β / 2) * ((m ^ 3 : ℕ) : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hm3.const_mul_atTop_of_neg (by linarith [hβ.1] : -(β / 2) < 0))
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, add_zero, mul_zero] using ((ht1.add ht2).add ht3).const_mul K
  have hle : ‖((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) -
      (-2 * (Real.pi : ℂ) * Complex.I) *
        (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds herr (eventually_atTop.2 ⟨2, fun m hm ↦ by
      have h1 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
      have h2 : m ^ 3 < m ^ 4 := Nat.pow_lt_pow_right (by omega) (by decide)
      exact hbd h1 h2⟩)
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm

/-- Integer quantization of the Kubo bulk conductance for any exponentially localized orthogonal
projection $P$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$. -/
theorem exists_int_bulkConductance_of_exp_decay {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP_proj : IsStarProjection P) {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ∃ k : ℤ, (-2 * (Real.pi : ℂ) * Complex.I) *
      (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace = (k : ℂ) :=
  ⟨(ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index,
    bulkConductance_eq_index_of_exp_decay hP_proj hC hβ hP⟩

/-- Under Assumption 4 (`\label{a4}`), the bulk Hall conductance $\sigma(H, \lambda)$ equals the
Fredholm index of $P_\lambda(H) U_0 P_\lambda(H)$ (`\label{rmk: interger_conductance}`). -/
theorem bulkConductance_eq_index_of_assumption4 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ} (hA4 : Assumption4 ν H lam δ) :
    bulkConductance H lam =
      ((ContinuousLinearMap.projConjMap (spectralProj H lam) (laughlinUnitary d)).index : ℂ) := by
  have hC : 0 < 32 / (ν ^ 4 * δ) := by
    have := hν.1; have := hA4.δ_mem.1; positivity
  have hβ : ν ^ 4 * δ / 64 ∈ Set.Ioc (0 : ℝ) 1 := by
    have hν1 : ν ^ 4 ≤ 1 := pow_le_one₀ hν.1.le hν.2
    have hδ1 : δ ≤ 1 := hA4.δ_mem.2.le
    refine ⟨by have := hν.1; have := hA4.δ_mem.1; positivity, ?_⟩
    have : ν ^ 4 * δ ≤ 1 := by nlinarith [hA4.δ_mem.1]
    linarith
  have hP (x y : ℤ × ℤ) : ‖opBlock (spectralProj H lam) x y‖ ≤
      (32 / (ν ^ 4 * δ)) * Real.exp (-2 * (ν ^ 4 * δ / 64) * l1Dist x y) := by
    simpa only [show -2 * (ν ^ 4 * δ / 64) = -(ν ^ 4 * δ / 32) by ring] using
      norm_opBlock_spectralProj_le_of_assumption4 hν hA4 x y
  rw [bulkConductance_def, bulkConductanceOp_def]
  exact bulkConductance_eq_index_of_exp_decay (isStarProjection_spectralProj H lam) hC hβ hP

/-- Under Assumption 4 (`\label{a4}`), the bulk Hall conductance $\sigma(H, \lambda)$ is an integer
(`\label{rmk: interger_conductance}`). -/
theorem exists_int_bulkConductance_of_assumption4 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ} (hA4 : Assumption4 ν H lam δ) :
    ∃ k : ℤ, bulkConductance H lam = (k : ℂ) :=
  ⟨(ContinuousLinearMap.projConjMap (spectralProj H lam) (laughlinUnitary d)).index,
    bulkConductance_eq_index_of_assumption4 hν hA4⟩

end Papers.arxiv_2311_00918

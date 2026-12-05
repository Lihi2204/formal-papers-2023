module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18092.CascadeBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Tilted

/-!
# Endpoint Identities, Zero-Temperature Ground-State Limits, and Concrete Spin-Glass Examples

This module formalizes the $t = 1$ endpoint identities, zero-temperature ($\beta \to \infty$)
ground-state limits, and concrete random-optimization models (Hopfield, asymmetric Little, and
spherical and binary perceptrons) from `arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.psiInterp_one_level1_eq_coupledFreeEnergy`,
  `Papers.arxiv_2311_18092.unliftedFreeEnergy`,
  `Papers.arxiv_2311_18092.psiInterp_one_unit_norm`,
  `Papers.arxiv_2311_18092.psiInterp_one_unit_norm_of_p0_mul_q0_eq_zero`: $t = 1$ endpoint and
  Gaussian MGF cascade identities.
- `Papers.arxiv_2311_18092.maxMaxEnergy`, `Papers.arxiv_2311_18092.minMaxEnergy`,
  `Papers.arxiv_2311_18092.parisiScale`, `Papers.arxiv_2311_18092.unliftedSample_bounds_pos`,
  `Papers.arxiv_2311_18092.unliftedSample_bounds_neg`,
  `Papers.arxiv_2311_18092.tendsto_unliftedFreeEnergy_pos`,
  `Papers.arxiv_2311_18092.tendsto_unliftedFreeEnergy_neg`,
  `Papers.arxiv_2311_18092.tendsto_psiInterp_one_parisiScale_pos`,
  `Papers.arxiv_2311_18092.tendsto_psiInterp_one_parisiScale_neg`: zero-temperature limits.
- `Papers.arxiv_2311_18092.hypercubeVec`, `Papers.arxiv_2311_18092.sup_inner_hypercubeVec`,
  `Papers.arxiv_2311_18092.maxMaxEnergy_little_eq`,
  `Papers.arxiv_2311_18092.tendsto_little_pos`,
  `Papers.arxiv_2311_18092.isGreatest_inner_sphere`, `Papers.arxiv_2311_18092.posSphere`,
  `Papers.arxiv_2311_18092.posPartVec`, `Papers.arxiv_2311_18092.isGreatest_inner_posSphere`:
  Hopfield, asymmetric Little, and perceptron ground-state characterizations.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`): `\label{eq:genanal2}`–`\label{eq:genanal3}`,
  `\label{eq:exampleseq1}`–`\label{eq:exampleseq8}`, `\label{sec:binperc}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Endpoint identity at $t = 1$ for the first lifting level ($r = 1$) -/

private lemma bilinearProcess_one {I₁ I₂ : Type*} {n m r : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n))
    (y : I₂ → EuclideanSpace ℝ (Fin m)) (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ : I₂) :
    bilinearProcess x y 1 G U i₁ i₂ =
      ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ + ‖x i₁‖ * ‖y i₂‖ * ∑ k : Fin (r + 1), (U k).1 := by
  rw [bilinearProcess_def]; simp

/-- At $r = 1$ with $m_0 = 1$ and $p_2 = q_2 = 0$, `psiInterp` at $t = 1$ recovers
`coupledFreeEnergy`. -/
theorem psiInterp_one_level1_eq_coupledFreeEnergy {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {n m : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {p q mVec : Fin 3 → ℝ} (hm0 : mVec 0 = 1) (hp2 : p 2 = 0) (hq2 : q 2 = 0) (β s : ℝ) :
    psiInterp x y p q mVec β s 1 = coupledFreeEnergy x y p q (mVec 1) β s := by
  rw [psiInterp_def, expectOuter_def, coupledFreeEnergy_def]
  change ∫ ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n, (1 / (β * |s| * Real.sqrt (n : ℝ) *
      mVec 1)) * Real.log (zetaCascade x y p q mVec β s 1 1 le_rfl ω.1 (Function.update 0 1 ω.2))
      ∂(matrixStdGaussian m n).prod (levelMeasure m n p q 1) = _
  have hinner (G : Matrix (Fin m) (Fin n) ℝ) (u1 : LevelSample m n) :
      zetaCascade x y p q mVec β s 1 1 le_rfl G (Function.update 0 1 u1) = ∫ u41 : ℝ,
        (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * (⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
          ‖x i₁‖ * ‖y i₂‖ * (u41 + u1.1)))) ^ s) ^ (mVec 1)
          ∂gaussianReal 0 (p 0 * q 0 - p 1 * q 1).toNNReal := by
    let g : ℝ → ℝ := fun u41 ↦ (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β *
      (⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ + ‖x i₁‖ * ‖y i₂‖ * (u41 + u1.1)))) ^ s) ^ (mVec 1)
    rw [zetaCascade_succ]; dsimp only
    refine (integral_congr_ae (ae_of_all _ fun u0 : LevelSample m n ↦
      show _ = g u0.1 from ?_)).trans ?_
    · change (zetaCascade x y p q mVec β s 1 0 _ G _) ^ (mVec 1 / mVec 0) = g u0.1
      rw [hm0, div_one, zetaCascade_zero, partitionZ_def]; dsimp only [g]; congr 1
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [innerPartition_def]; congr 1
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      have h0 (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl
      rw [boltzmannWeight_def, bilinearProcess_one, Fin.sum_univ_two, h0, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
    · rw [levelMeasure_def, levelGaussian_def, integral_fun_fst g, probReal_univ, one_smul]; rfl
  simp_rw [hinner]; rw [levelMeasure_def, levelGaussian_def, show p (1 : Fin 2).castSucc *
    q (1 : Fin 2).castSucc - p (1 : Fin 2).succ * q (1 : Fin 2).succ = p 1 * q 1 from by
      change p 1 * q 1 - p 2 * q 2 = p 1 * q 1; rw [hp2, hq2, mul_zero, sub_zero]]
  let H : Matrix (Fin m) (Fin n) ℝ × ℝ → ℝ := fun ω ↦ (1 / (β * |s| * Real.sqrt (n : ℝ) *
    mVec 1)) * Real.log (∫ u41 : ℝ, (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β *
      (⟪y i₂, ω.1.toEuclideanLin (x i₁)⟫_ℝ + ‖x i₁‖ * ‖y i₂‖ * (u41 + ω.2)))) ^ s) ^ (mVec 1)
      ∂gaussianReal 0 (p 0 * q 0 - p 1 * q 1).toNNReal)
  exact ((measurePreserving_prodAssoc (matrixStdGaussian m n)
    (gaussianReal 0 (p 1 * q 1).toNNReal) _).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding (fun w ↦ H w.1)).trans
    (by rw [integral_fun_fst, probReal_univ, one_smul])

/-! ### 2. Unlifted bilinear free energy and zero-temperature ($\beta \to \infty$) limits -/

/-- Unlifted quenched bilinear free energy without auxiliary Gaussian scalar fields. -/
noncomputable def unliftedFreeEnergy {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (β s : ℝ) : ℝ :=
  ∫ G : Matrix (Fin m) (Fin n) ℝ, (1 / (β * |s| * Real.sqrt (n : ℝ))) *
    Real.log (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s)
    ∂(matrixStdGaussian m n)

lemma unliftedFreeEnergy_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (β s : ℝ) :
    unliftedFreeEnergy x y β s = ∫ G : Matrix (Fin m) (Fin n) ℝ,
      (1 / (β * |s| * Real.sqrt (n : ℝ))) *
        Real.log (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s)
        ∂(matrixStdGaussian m n) := rfl

private noncomputable def unliftedZ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (β s : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s

private lemma unliftedZ_pos {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂]
    {n m : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (β s : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) : 0 < unliftedZ x y β s G :=
  Finset.sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) s) Finset.univ_nonempty

private lemma aestronglyMeasurable_unliftedSample {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n))
    (y : I₂ → EuclideanSpace ℝ (Fin m)) (β s : ℝ) :
    AEStronglyMeasurable (fun G ↦ (1 / (β * |s| * Real.sqrt (n : ℝ))) *
      Real.log (unliftedZ x y β s G)) (matrixStdGaussian m n) := by
  have h2 (i₁ : I₁) : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s) :=
    (by simp only [inner_toEuclideanLin_eq_sum]; fun_prop : Continuous _).rpow_const fun _ ↦
      Or.inl (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hc : Continuous (unliftedZ x y β s) := by unfold unliftedZ; fun_prop
  exact ((hc.log fun G ↦ (unliftedZ_pos x y β s G).ne').const_mul _).aestronglyMeasurable

private lemma rpow_antitone_of_neg {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : s < 0) :
    b ^ s ≤ a ^ s := by
  rw [← neg_neg s, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha (-s))
    (Real.rpow_le_rpow ha.le hab (neg_nonneg.mpr hs.le))

private lemma innerSum_exp_bounds {I₁ I₂ : Type*} [Fintype I₂] [Nonempty I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) (i₁ : I₁) :
    let M₁ := Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
    Real.exp (β * M₁) ≤ ∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ) ∧
      (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ≤
        (Fintype.card I₂ : ℝ) * Real.exp (β * M₁) := by
  intro M₁; obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)
  have hEq : M₁ = ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ := hi₂
  refine ⟨hEq ▸ Finset.single_le_sum (f := fun j₂ : I₂ ↦
      Real.exp (β * ⟪y j₂, G.toEuclideanLin (x i₁)⟫_ℝ)) (fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ i₂), ?_⟩
  have hle (j₂ : I₂) : ⟪y j₂, G.toEuclideanLin (x i₁)⟫_ℝ ≤ M₁ :=
    Finset.le_sup' (f := fun k₂ ↦ ⟪y k₂, G.toEuclideanLin (x i₁)⟫_ℝ) (Finset.mem_univ j₂)
  exact (Finset.sum_le_sum fun j₂ _ ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle j₂) hβ.le)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

private lemma log_exp_sandwich {c₁ c₂ A Z d : ℝ} (hc₁ : 0 < c₁) (hd : 0 < d)
    (hlo : c₁ * Real.exp A ≤ Z) (hhi : Z ≤ c₂ * Real.exp A) :
    (1 / d) * (Real.log c₁ + A) ≤ (1 / d) * Real.log Z ∧
      (1 / d) * Real.log Z ≤ (1 / d) * (Real.log c₂ + A) := by
  have hZ : 0 < Z := lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos A)) hlo
  have hc₂ : 0 < c₂ := pos_of_mul_pos_left (hZ.trans_le hhi) (Real.exp_pos A).le
  refine ⟨mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hd).le,
    mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hd).le⟩
  · simpa [Real.log_mul hc₁.ne' (Real.exp_pos A).ne'] using
      Real.log_le_log (mul_pos hc₁ (Real.exp_pos A)) hlo
  · simpa [Real.log_mul hc₂.ne' (Real.exp_pos A).ne'] using Real.log_le_log hZ hhi

private lemma integrable_of_attained_entry {I₁ I₂ : Type*} [Finite I₁] [Finite I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hcont : Continuous f)
    (hatt : ∀ G, ∃ i₁ i₂, f G = ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ) :
    Integrable f (matrixStdGaussian m n) := by
  let _ : Fintype I₁ := Fintype.ofFinite I₁; let _ : Fintype I₂ := Fintype.ofFinite I₂
  have hL1 : Integrable (matrixL1Norm (m := m) (n := n)) (matrixStdGaussian m n) :=
    (integrable_exp_matrixL1Norm m n 1).mono' continuous_matrixL1Norm.aestronglyMeasurable
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (matrixL1Norm_nonneg G), one_mul]
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (hL1.const_mul ((∑ j₁ : I₁, ‖x j₁‖) * ∑ j₂ : I₂, ‖y j₂‖)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  obtain ⟨i₁, i₂, hEq⟩ := hatt G; rw [Real.norm_eq_abs, hEq]
  exact (abs_inner_toEuclideanLin_le (y i₂) G (x i₁)).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₁))
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₂))
      (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (matrixL1Norm_nonneg G)

private lemma tendsto_of_inv_sandwich {f : ℝ → ℝ} {L c₁ c₂ : ℝ}
    (hlo : ∀ ⦃β : ℝ⦄, 0 < β → L + c₁ * β⁻¹ ≤ f β) (hhi : ∀ ⦃β : ℝ⦄, 0 < β → f β ≤ L + c₂ * β⁻¹) :
    Tendsto f atTop (𝓝 L) := by
  have ht (c : ℝ) : Tendsto (fun β : ℝ ↦ L + c * β⁻¹) atTop (𝓝 L) := by
    simpa [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht c₁) (ht c₂)
    ((eventually_gt_atTop 0).mono fun _ hβ ↦ hlo hβ)
    ((eventually_gt_atTop 0).mono fun _ hβ ↦ hhi hβ)

private lemma integrable_of_sandwich {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} {c₁ c₂ : ℝ} (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (hlo : ∀ a, g a + c₁ ≤ f a) (hhi : ∀ a, f a ≤ g a + c₂) :
    Integrable f μ :=
  (hg.norm.add (integrable_const (|c₁| + |c₂|))).mono' hf (ae_of_all _ fun a ↦ by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [hlo a, hhi a, neg_le_abs (g a), le_abs_self (g a),
      neg_le_abs c₁, le_abs_self c₂, abs_nonneg c₁, abs_nonneg c₂])

private lemma tendsto_integral_of_inv_sandwich {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : ℝ → α → ℝ} {g : α → ℝ} {c₁ c₂ : ℝ} (hg : Integrable g μ)
    (hf : ∀ ⦃β : ℝ⦄, 0 < β → AEStronglyMeasurable (f β) μ)
    (hlo : ∀ ⦃β : ℝ⦄, 0 < β → ∀ a, g a + c₁ * β⁻¹ ≤ f β a)
    (hhi : ∀ ⦃β : ℝ⦄, 0 < β → ∀ a, f β a ≤ g a + c₂ * β⁻¹) :
    Tendsto (fun β ↦ ∫ a, f β a ∂μ) atTop (𝓝 (∫ a, g a ∂μ)) := by
  have hsh (c : ℝ) : (∫ a, (g a + c) ∂μ) = (∫ a, g a ∂μ) + c := by
    rw [integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul]
  exact tendsto_of_inv_sandwich (c₁ := c₁) (c₂ := c₂)
    (fun β hβ ↦ (hsh _).symm.trans_le <| integral_mono (hg.add (integrable_const _))
      (integrable_of_sandwich hg (hf hβ) (hlo hβ) (hhi hβ)) (hlo hβ))
    (fun β hβ ↦ (integral_mono (integrable_of_sandwich hg (hf hβ) (hlo hβ) (hhi hβ))
      (hg.add (integrable_const _)) (hhi hβ)).trans_eq (hsh _))

section GroundState

variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))

/-- Sample max-max bilinear energy $\max_{i_1} \max_{i_2} \langle y_{i_2}, G x_{i_1} \rangle$. -/
noncomputable def maxMaxEnergy (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i₁ ↦
    Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ

lemma maxMaxEnergy_def (G : Matrix (Fin m) (Fin n) ℝ) :
    maxMaxEnergy x y G = Finset.univ.sup' Finset.univ_nonempty fun i₁ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ := rfl

/-- Sample min-max bilinear energy $\min_{i_1} \max_{i_2} \langle y_{i_2}, G x_{i_1} \rangle$. -/
noncomputable def minMaxEnergy (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i₁ ↦
    Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ

lemma minMaxEnergy_def (G : Matrix (Fin m) (Fin n) ℝ) :
    minMaxEnergy x y G = Finset.univ.inf' Finset.univ_nonempty fun i₁ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ := rfl

/-- Deterministic two-sided sandwich bounds for the unlifted sample free energy when $s > 0$. -/
theorem unliftedSample_bounds_pos (G : Matrix (Fin m) (Fin n) ℝ) {β s : ℝ} (hs : 0 < s)
    (hβ : 0 < β) (hn : 0 < n) :
    maxMaxEnergy x y G / Real.sqrt (n : ℝ) ≤ (1 / (β * |s| * Real.sqrt (n : ℝ))) *
        Real.log (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s) ∧
      (1 / (β * |s| * Real.sqrt (n : ℝ))) *
        Real.log (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s) ≤
        maxMaxEnergy x y G / Real.sqrt (n : ℝ) +
          (Real.log (Fintype.card I₁ : ℝ) / s + Real.log (Fintype.card I₂ : ℝ)) /
            (β * Real.sqrt (n : ℝ)) := by
  have hN₁ : 0 < (Fintype.card I₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN₂ : 0 < (Fintype.card I₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨i₁_opt, _, hi₁_opt⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i₁ : I₁ ↦
    Finset.univ.sup' Finset.univ_nonempty fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
  have hM : maxMaxEnergy x y G = _ := hi₁_opt
  have hZ_lo : 1 * Real.exp (s * β * maxMaxEnergy x y G) ≤ unliftedZ x y β s G := by
    rw [one_mul]
    exact ((by rw [hM, ← Real.exp_mul]; congr 1; ring : _ = (Real.exp (β * _)) ^ s).trans_le
      (Real.rpow_le_rpow (Real.exp_pos _).le (innerSum_exp_bounds x y G hβ i₁_opt).1 hs.le)).trans
      (Finset.single_le_sum (f := fun i₁ : I₁ ↦
        (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s)
        (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) s)
        (Finset.mem_univ i₁_opt))
  have hZ_hi : unliftedZ x y β s G ≤ ((Fintype.card I₁ : ℝ) * (Fintype.card I₂ : ℝ) ^ s) *
      Real.exp (s * β * maxMaxEnergy x y G) := by
    refine (Finset.sum_le_sum fun i₁ _ ↦ show _ ≤
        (Fintype.card I₂ : ℝ) ^ s * Real.exp (s * β * maxMaxEnergy x y G) from ?_).trans_eq
      (by simp [Finset.sum_const, mul_assoc])
    have hle : (Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦
        ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ) ≤ maxMaxEnergy x y G :=
      Finset.le_sup' (f := fun j₁ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x j₁)⟫_ℝ) (Finset.mem_univ i₁)
    exact (Real.rpow_le_rpow (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
      ((innerSum_exp_bounds x y G hβ i₁).2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hβ.le)) hN₂.le)) hs.le).trans_eq
      (by rw [Real.mul_rpow hN₂.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring)
  have hlog := log_exp_sandwich zero_lt_one (mul_pos (mul_pos hβ (abs_pos.mpr hs.ne')) hsqn)
    hZ_lo hZ_hi
  rw [Real.log_one, zero_add, Real.log_mul hN₁.ne' (Real.rpow_pos_of_pos hN₂ s).ne',
    Real.log_rpow hN₂] at hlog
  rw [abs_of_pos hs] at hlog ⊢
  exact ⟨le_of_eq_of_le (by field_simp [hβ.ne', hs.ne', hsqn.ne']) hlog.1,
    hlog.2.trans_eq (by field_simp [hβ.ne', hs.ne', hsqn.ne']; ring)⟩

/-- Deterministic two-sided sandwich bounds for the unlifted sample free energy when $s < 0$. -/
theorem unliftedSample_bounds_neg (G : Matrix (Fin m) (Fin n) ℝ) {β s : ℝ} (hs : s < 0)
    (hβ : 0 < β) (hn : 0 < n) :
    -minMaxEnergy x y G / Real.sqrt (n : ℝ) -
        Real.log (Fintype.card I₂ : ℝ) / (β * Real.sqrt (n : ℝ)) ≤
      (1 / (β * |s| * Real.sqrt (n : ℝ))) *
        Real.log (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s) ∧
    (1 / (β * |s| * Real.sqrt (n : ℝ))) *
        Real.log (∑ i₁ : I₁, (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s) ≤
      -minMaxEnergy x y G / Real.sqrt (n : ℝ) +
        Real.log (Fintype.card I₁ : ℝ) / (β * |s| * Real.sqrt (n : ℝ)) := by
  have hN₂ : 0 < (Fintype.card I₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨i₁_opt, _, hi₁_opt⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i₁ : I₁ ↦
    Finset.univ.sup' Finset.univ_nonempty fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
  have hm : minMaxEnergy x y G = _ := hi₁_opt
  have hZ_lo : (Fintype.card I₂ : ℝ) ^ s * Real.exp (s * β * minMaxEnergy x y G) ≤
      unliftedZ x y β s G := by
    have hC_pos : 0 < ∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁_opt)⟫_ℝ) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    refine ((by rw [Real.mul_rpow hN₂.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring :
      _ = ((Fintype.card I₂ : ℝ) * Real.exp (β * minMaxEnergy x y G)) ^ s).trans_le
      (rpow_antitone_of_neg hC_pos (hm ▸ (innerSum_exp_bounds x y G hβ i₁_opt).2) hs)).trans
      (Finset.single_le_sum (f := fun i₁ : I₁ ↦
        (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s)
        (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) s)
        (Finset.mem_univ i₁_opt))
  have hZ_hi : unliftedZ x y β s G ≤
      (Fintype.card I₁ : ℝ) * Real.exp (s * β * minMaxEnergy x y G) := by
    refine (Finset.sum_le_sum fun i₁ _ ↦ show _ ≤
        Real.exp (s * β * minMaxEnergy x y G) from ?_).trans_eq (by simp [Finset.sum_const])
    let M₁ := Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
    have hm_le : minMaxEnergy x y G ≤ M₁ := Finset.inf'_le (f := fun j₁ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i₂ ↦ ⟪y i₂, G.toEuclideanLin (x j₁)⟫_ℝ)
      (Finset.mem_univ i₁)
    refine (rpow_antitone_of_neg (Real.exp_pos _) (innerSum_exp_bounds x y G hβ i₁).1 hs).trans ?_
    rw [← Real.exp_mul, show β * M₁ * s = s * β * M₁ by ring]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hm_le (mul_nonpos_of_nonpos_of_nonneg hs.le hβ.le))
  have hlog := log_exp_sandwich (Real.rpow_pos_of_pos hN₂ s)
    (mul_pos (mul_pos hβ (abs_pos.mpr hs.ne)) hsqn) hZ_lo hZ_hi
  rw [Real.log_rpow hN₂] at hlog
  rw [abs_of_neg hs] at hlog ⊢
  exact ⟨le_of_eq_of_le (by field_simp [hβ.ne', hs.ne, hsqn.ne']; ring) hlog.1,
    hlog.2.trans_eq (by field_simp [hβ.ne', hs.ne, hsqn.ne']; ring)⟩

private lemma integrable_maxMaxEnergy : Integrable (maxMaxEnergy x y) (matrixStdGaussian m n) :=
  integrable_of_attained_entry x y (f := maxMaxEnergy x y) (by
    rw [funext (maxMaxEnergy_def x y)]; refine Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i₁ _ ↦ Continuous.finset_sup'_apply Finset.univ_nonempty fun i₂ _ ↦ ?_
    simp only [inner_toEuclideanLin_eq_sum]; fun_prop) fun G ↦ by
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i₁ : I₁ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
      obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
      exact ⟨i₁, i₂, hi₁.trans hi₂⟩

private lemma integrable_minMaxEnergy : Integrable (minMaxEnergy x y) (matrixStdGaussian m n) :=
  integrable_of_attained_entry x y (f := minMaxEnergy x y) (by
    rw [funext (minMaxEnergy_def x y)]; refine Continuous.finset_inf'_apply Finset.univ_nonempty
      fun i₁ _ ↦ Continuous.finset_sup'_apply Finset.univ_nonempty fun i₂ _ ↦ ?_
    simp only [inner_toEuclideanLin_eq_sum]; fun_prop) fun G ↦ by
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i₁ : I₁ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
      obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun i₂ : I₂ ↦ ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ
      exact ⟨i₁, i₂, hi₁.trans hi₂⟩

/-- Pointwise $\beta \to \infty$ limit of the unlifted sample free energy for $s > 0$. -/
theorem tendsto_unliftedSample_pos (G : Matrix (Fin m) (Fin n) ℝ) {s : ℝ} (hs : 0 < s)
    (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ (1 / (β * |s| * Real.sqrt (n : ℝ))) * Real.log (∑ i₁ : I₁,
      (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s))
      atTop (𝓝 (maxMaxEnergy x y G / Real.sqrt (n : ℝ))) :=
  tendsto_of_inv_sandwich (c₁ := 0)
    (c₂ := (Real.log (Fintype.card I₁ : ℝ) / s + Real.log (Fintype.card I₂ : ℝ)) / Real.sqrt n)
    (fun _ hβ ↦ by simpa using (unliftedSample_bounds_pos x y G hs hβ hn).1)
    (fun _ hβ ↦ (unliftedSample_bounds_pos x y G hs hβ hn).2.trans_eq (by ring))

/-- Zero-temperature ($\beta \to \infty$) limit of `unliftedFreeEnergy` for $s > 0$. -/
theorem tendsto_unliftedFreeEnergy_pos {s : ℝ} (hs : 0 < s) (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ unliftedFreeEnergy x y β s) atTop
      (𝓝 (∫ G, maxMaxEnergy x y G / Real.sqrt (n : ℝ) ∂(matrixStdGaussian m n))) := by
  simp_rw [unliftedFreeEnergy_def]; exact tendsto_integral_of_inv_sandwich (c₁ := 0)
    (c₂ := (Real.log (Fintype.card I₁ : ℝ) / s + Real.log (Fintype.card I₂ : ℝ)) / Real.sqrt n)
    ((integrable_maxMaxEnergy x y).div_const _)
    (fun β _ ↦ aestronglyMeasurable_unliftedSample x y β s)
    (fun _ hβ G ↦ by simpa using (unliftedSample_bounds_pos x y G hs hβ hn).1)
    (fun _ hβ G ↦ (unliftedSample_bounds_pos x y G hs hβ hn).2.trans_eq (by ring))

/-- Pointwise $\beta \to \infty$ limit of the unlifted sample free energy for $s < 0$. -/
theorem tendsto_unliftedSample_neg (G : Matrix (Fin m) (Fin n) ℝ) {s : ℝ} (hs : s < 0)
    (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ (1 / (β * |s| * Real.sqrt (n : ℝ))) * Real.log (∑ i₁ : I₁,
      (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) ^ s))
      atTop (𝓝 (-minMaxEnergy x y G / Real.sqrt (n : ℝ))) :=
  tendsto_of_inv_sandwich (c₁ := -(Real.log (Fintype.card I₂ : ℝ) / Real.sqrt (n : ℝ)))
    (c₂ := Real.log (Fintype.card I₁ : ℝ) / (|s| * Real.sqrt (n : ℝ)))
    (fun _ hβ ↦ (le_of_eq (by ring)).trans (unliftedSample_bounds_neg x y G hs hβ hn).1)
    (fun _ hβ ↦ (unliftedSample_bounds_neg x y G hs hβ hn).2.trans_eq (by ring))

/-- Zero-temperature ($\beta \to \infty$) limit of `unliftedFreeEnergy` for $s < 0$. -/
theorem tendsto_unliftedFreeEnergy_neg {s : ℝ} (hs : s < 0) (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ unliftedFreeEnergy x y β s) atTop
      (𝓝 (∫ G, -minMaxEnergy x y G / Real.sqrt (n : ℝ) ∂(matrixStdGaussian m n))) := by
  simp_rw [unliftedFreeEnergy_def]; exact tendsto_integral_of_inv_sandwich
    (c₁ := -(Real.log (Fintype.card I₂ : ℝ) / Real.sqrt (n : ℝ)))
    (c₂ := Real.log (Fintype.card I₁ : ℝ) / (|s| * Real.sqrt (n : ℝ)))
    ((integrable_minMaxEnergy x y).neg.div_const _)
    (fun β _ ↦ aestronglyMeasurable_unliftedSample x y β s)
    (fun _ hβ G ↦ (le_of_eq (by ring)).trans (unliftedSample_bounds_neg x y G hs hβ hn).1)
    (fun _ hβ G ↦ (unliftedSample_bounds_neg x y G hs hβ hn).2.trans_eq (by ring))

end GroundState

/-! ### 3. Exact unit-norm $t = 1$ evaluation and Parisi zero-temperature scaling -/

private def varTelescope {r : ℕ} (p q mVec : Fin (r + 2) → ℝ) (k : ℕ) (hk : k ≤ r) : ℝ :=
  ∑ j : Fin k, mVec ⟨j.1 + 1, by omega⟩ *
    (p ⟨j.1, by omega⟩ * q ⟨j.1, by omega⟩ - p ⟨j.1 + 1, by omega⟩ * q ⟨j.1 + 1, by omega⟩)

/-- Parisi zero-temperature scaling vector $m(\beta)$ on `Fin (r + 2)`, fixing $m_0 = 1$,
$m_{r+1} = 0$, and $m_k = c_k / \beta$ at intermediate levels $1 \le k \le r$. -/
noncomputable def parisiScale {r : ℕ} (c : Fin (r + 2) → ℝ) (β : ℝ) (k : Fin (r + 2)) : ℝ :=
  if k = 0 then 1 else if k = Fin.last (r + 1) then 0 else c k / β

lemma parisiScale_def {r : ℕ} (c : Fin (r + 2) → ℝ) (β : ℝ) (k : Fin (r + 2)) :
    parisiScale c β k = if k = 0 then 1 else if k = Fin.last (r + 1) then 0 else c k / β := rfl

@[simp] lemma parisiScale_zero {r : ℕ} (c : Fin (r + 2) → ℝ) (β : ℝ) : parisiScale c β 0 = 1 := by
  simp [parisiScale_def]

@[simp] lemma parisiScale_last {r : ℕ} (c : Fin (r + 2) → ℝ) (β : ℝ) :
    parisiScale c β (Fin.last (r + 1)) = 0 := by
  simp [parisiScale_def, show Fin.last (r + 1) ≠ (0 : Fin (r + 2)) from fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv]

@[simp] lemma parisiScale_castSucc_succ {r : ℕ} (c : Fin (r + 2) → ℝ) (β : ℝ) (k : Fin r) :
    parisiScale c β k.castSucc.succ = c k.castSucc.succ / β := by
  simp [parisiScale_def, Fin.succ_ne_zero, show k.castSucc.succ ≠ Fin.last (r + 1) from fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega]

private lemma parisiScale_castSucc_ne_zero {r : ℕ} {c : Fin (r + 2) → ℝ}
    (hc : ∀ k : Fin r, c k.castSucc.succ ≠ 0) {β : ℝ} (hβ : 0 < β) (j : Fin (r + 1)) :
    parisiScale c β j.castSucc ≠ 0 := by
  rcases Nat.eq_zero_or_pos j.1 with hj | hj
  · rw [show j.castSucc = 0 from Fin.ext hj, parisiScale_zero]; exact one_ne_zero
  · rw [show j.castSucc = (⟨j.1 - 1, by omega⟩ : Fin r).castSucc.succ from
      Fin.ext (by simp; omega), parisiScale_castSucc_succ]
    exact div_ne_zero (hc _) hβ.ne'

section UnitNorm

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
  {x : I₁ → EuclideanSpace ℝ (Fin n)} {y : I₂ → EuclideanSpace ℝ (Fin m)}

private lemma zetaCascade_one_unit_norm [Nonempty I₁] [Nonempty I₂]
    (hx : ∀ i₁, ‖x i₁‖ = 1) (hy : ∀ i₂, ‖y i₂‖ = 1) {p q mVec : Fin (r + 2) → ℝ}
    (hp : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0) (hq : Antitone q)
    (hq_last : q (Fin.last (r + 1)) = 0) (hm0 : mVec 0 = 1)
    (hm_ne : ∀ k : Fin (r + 1), mVec k.castSucc ≠ 0) (β s : ℝ) (k : ℕ) (hk : k ≤ r)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    let mk := mVec ⟨k, by omega⟩
    zetaCascade x y p q mVec β s 1 k hk G U = (unliftedZ x y β s G) ^ mk *
      Real.exp (mk * s * β * (∑ c : Fin (r + 1), if k ≤ c.1 then (U c).1 else 0) +
        mk * ((s * β) ^ 2 / 2) * varTelescope p q mVec k hk) := by
  induction k generalizing U with
  | zero =>
    have hm0' : mVec ⟨0, by omega⟩ = 1 := hm0
    simp only [zetaCascade_zero, partitionZ_def, hm0', varTelescope, Finset.univ_eq_empty,
      Finset.sum_empty, Real.rpow_one, Nat.zero_le, ↓reduceIte, mul_zero, add_zero, one_mul]
    unfold unliftedZ; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have hinner : innerPartition x y β 1 G U i₁ =
        (∑ i₂ : I₂, Real.exp (β * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)) *
          Real.exp (β * ∑ c : Fin (r + 1), (U c).1) := by
      rw [innerPartition_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [boltzmannWeight_def, bilinearProcess_one, hx i₁, hy i₂, one_mul, one_mul, mul_add,
        Real.exp_add]
    rw [hinner, Real.mul_rpow (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
      (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  | succ k ih =>
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let mk : ℝ := mVec idx.castSucc; let mk1 : ℝ := mVec idx.succ
    have hmk_ne : mk ≠ 0 := hm_ne idx
    have hZ_pos : 0 < unliftedZ x y β s G := unliftedZ_pos x y β s G
    let pref : ℝ := (unliftedZ x y β s G) ^ mk1 *
      Real.exp (mk1 * s * β * (∑ c : Fin (r + 1), if k + 1 ≤ c.1 then (U c).1 else 0) +
        mk1 * ((s * β) ^ 2 / 2) * varTelescope p q mVec k (Nat.le_of_succ_le hk))
    rw [zetaCascade_succ]; dsimp only
    refine (integral_congr_ae (ae_of_all _ fun uk : LevelSample m n ↦
      show (zetaCascade x y p q mVec β s 1 k (Nat.le_of_succ_le hk) G
        (Function.update U idx uk)) ^ (mk1 / mk) = pref * Real.exp ((mk1 * s * β) * uk.1) from
        ?_)).trans ?_
    · rw [ih (Nat.le_of_succ_le hk) (Function.update U idx uk),
        show mVec ⟨k, by omega⟩ = mk from rfl,
        Real.mul_rpow (Real.rpow_pos_of_pos hZ_pos mk).le (Real.exp_pos _).le,
        ← Real.rpow_mul hZ_pos.le, mul_div_cancel₀ mk1 hmk_ne, ← Real.exp_mul]
      have hsum_u : (∑ c : Fin (r + 1), if k ≤ c.1 then (Function.update U idx uk c).1 else 0) =
          (∑ c : Fin (r + 1), if k + 1 ≤ c.1 then (U c).1 else 0) + uk.1 := by
        rw [← Fintype.sum_ite_eq' idx (fun _ ↦ uk.1), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c = idx
        · subst hc; simp [idx]
        · simp [hc, show (k ≤ c.1) ↔ (k + 1 ≤ c.1) from
            have : c.1 ≠ k := fun hv ↦ hc (Fin.ext hv); by omega]
      rw [hsum_u]; dsimp only [pref]; symm
      rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hmk_ne]; ring
    · rw [integral_const_mul, levelMeasure_def, levelGaussian_def,
        integral_fun_fst (fun z : ℝ ↦ Real.exp ((mk1 * s * β) * z)), probReal_univ, one_smul,
        ← setIntegral_univ, TauCeti.Probability.setIntegral_exp_mul_gaussianReal, probReal_univ,
        mul_one, zero_mul, zero_add]
      have hv_nn : 0 ≤ p idx.castSucc * q idx.castSucc - p idx.succ * q idx.succ := by
        linarith [mul_le_mul (hp (Fin.castSucc_le_succ idx)) (hq (Fin.castSucc_le_succ idx))
          (hq_last ▸ hq (Fin.le_last idx.succ)) (hp_last ▸ hp (Fin.le_last idx.castSucc))]
      dsimp only [pref]; rw [Real.coe_toNNReal _ hv_nn, mul_assoc, ← Real.exp_add,
        show mVec ⟨k + 1, by omega⟩ = mk1 from rfl]; congr 2
      have hv_succ : varTelescope p q mVec (k + 1) hk =
          varTelescope p q mVec k (Nat.le_of_succ_le hk) +
            mk1 * (p idx.castSucc * q idx.castSucc - p idx.succ * q idx.succ) := by
        unfold varTelescope; rw [Fin.sum_univ_castSucc]; rfl
      rw [hv_succ]; ring

/-- On unit-norm index sets (`‖x i₁‖ = 1` and `‖y i₂‖ = 1`), `psiInterp` at $t = 1$ evaluates via
the $r$-level Gaussian MGF cascade to `unliftedFreeEnergy` plus the quadratic variance shift. -/
theorem psiInterp_one_unit_norm [Nonempty I₁] [Nonempty I₂]
    (hx : ∀ i₁, ‖x i₁‖ = 1) (hy : ∀ i₂, ‖y i₂‖ = 1) {p q mVec : Fin (r + 2) → ℝ}
    (hp : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0) (hq : Antitone q)
    (hq_last : q (Fin.last (r + 1)) = 0) (hm0 : mVec 0 = 1)
    (hm_ne : ∀ k : Fin (r + 1), mVec k.castSucc ≠ 0) {β s : ℝ} (hβ : 0 < β) (hs : s ≠ 0)
    (hn : 0 < n) :
    psiInterp x y p q mVec β s 1 = unliftedFreeEnergy x y β s +
      (|s| * β / (2 * Real.sqrt (n : ℝ))) * ∑ k : Fin r, mVec k.castSucc.succ *
        (p k.castSucc.castSucc * q k.castSucc.castSucc -
          p k.castSucc.succ * q k.castSucc.succ) := by
  rw [psiInterp_def, expectOuter_def, unliftedFreeEnergy_def]
  let mr : ℝ := mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩
  have hmr_ne : mr ≠ 0 := hm_ne (Fin.last r)
  let f₀ : Matrix (Fin m) (Fin n) ℝ → ℝ := fun G ↦
    (1 / (β * |s| * Real.sqrt (n : ℝ))) * Real.log (unliftedZ x y β s G)
  let c₁ : ℝ := s / (|s| * Real.sqrt (n : ℝ))
  let C_shift : ℝ := (|s| * β / (2 * Real.sqrt (n : ℝ))) * varTelescope p q mVec r le_rfl
  refine (integral_congr_ae (ae_of_all _ fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦
    show _ = (f₀ ω.1 + c₁ * ω.2.1) + C_shift from ?_)).trans ?_
  · rw [zetaCascade_one_unit_norm hx hy hp hp_last hq hq_last hm0 hm_ne β s r le_rfl]
    have hZ_pos : 0 < unliftedZ x y β s ω.1 := unliftedZ_pos x y β s ω.1
    change (1 / (β * |s| * Real.sqrt (n : ℝ) * mr)) * Real.log _ = _
    rw [show mVec ⟨r, by omega⟩ = mr from rfl,
      Real.log_mul (Real.rpow_pos_of_pos hZ_pos mr).ne' (Real.exp_pos _).ne',
      Real.log_rpow hZ_pos, Real.log_exp]
    have htail : (∑ c : Fin (r + 1), if r ≤ c.1 then
        (Function.update (0 : Fin (r + 1) → LevelSample m n) (Fin.last r) ω.2 c).1 else 0) =
        ω.2.1 := by
      rw [Fintype.sum_eq_single (Fin.last r)]; · simp [Fin.val_last]
      exact fun c hc ↦ ite_eq_right_iff.mpr fun hr ↦
        absurd hr (Nat.not_le.mpr (lt_of_le_of_ne (Fin.le_last c) fun hv ↦ hc (Fin.ext hv)))
    rw [htail]; dsimp only [f₀, c₁, C_shift]
    field_simp [hmr_ne, hβ.ne', abs_ne_zero.mpr hs,
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']; rw [sq_abs]; ring
  · let μG := matrixStdGaussian m n; let μr := levelMeasure m n p q (Fin.last r)
    have hint_f₀ : Integrable (fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦ f₀ ω.1)
        (μG.prod μr) := (show Integrable f₀ μG by
      rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
      · exact integrable_of_sandwich ((integrable_minMaxEnergy x y).neg.div_const _)
          (aestronglyMeasurable_unliftedSample x y β s)
          (fun G ↦ (unliftedSample_bounds_neg x y G hs_neg hβ hn).1)
          (fun G ↦ (unliftedSample_bounds_neg x y G hs_neg hβ hn).2)
      · exact integrable_of_sandwich (c₁ := 0) ((integrable_maxMaxEnergy x y).div_const _)
          (aestronglyMeasurable_unliftedSample x y β s)
          (fun G ↦ (add_zero _).trans_le (unliftedSample_bounds_pos x y G hs_pos hβ hn).1)
          (fun G ↦ (unliftedSample_bounds_pos x y G hs_pos hβ hn).2)).comp_fst μr
    have hint_u1 : Integrable (fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦ c₁ * ω.2.1)
        (μG.prod μr) := (((integrable_exp_levelL1Norm p q (Fin.last r) 1).mono'
      continuous_fst.aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, one_mul]; refine (?_ : |u.1| ≤ levelL1Norm u).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        rw [levelL1Norm_def]; exact (le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))).const_mul c₁).comp_snd μG
    have hint_sum : Integrable (fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦
        f₀ ω.1 + c₁ * ω.2.1) (μG.prod μr) := hint_f₀.add hint_u1
    rw [integral_add hint_sum (integrable_const C_shift), integral_add hint_f₀ hint_u1,
      integral_fun_fst f₀, integral_fun_snd (fun u : LevelSample m n ↦ c₁ * u.1),
      integral_const C_shift, probReal_univ, one_smul, probReal_univ, one_smul, probReal_univ,
      one_smul, integral_const_mul c₁, show μr = levelMeasure m n p q (Fin.last r) from rfl,
      levelMeasure_def, levelGaussian_def, integral_fun_fst (fun z : ℝ ↦ z), probReal_univ,
      one_smul, integral_id_gaussianReal, mul_zero, add_zero]; rfl

/-- When `p 0 * q 0 = 0`, `psiInterp` at $t = 1$ on unit-norm index sets equals
`unliftedFreeEnergy`. -/
theorem psiInterp_one_unit_norm_of_p0_mul_q0_eq_zero [Nonempty I₁] [Nonempty I₂]
    (hx : ∀ i₁, ‖x i₁‖ = 1) (hy : ∀ i₂, ‖y i₂‖ = 1) {p q mVec : Fin (r + 2) → ℝ}
    (hp : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0) (hq : Antitone q)
    (hq_last : q (Fin.last (r + 1)) = 0) (hpq0 : p 0 * q 0 = 0) (hm0 : mVec 0 = 1)
    (hm_ne : ∀ k : Fin (r + 1), mVec k.castSucc ≠ 0) {β s : ℝ} (hβ : 0 < β) (hs : s ≠ 0)
    (hn : 0 < n) : psiInterp x y p q mVec β s 1 = unliftedFreeEnergy x y β s := by
  rw [psiInterp_one_unit_norm hx hy hp hp_last hq hq_last hm0 hm_ne hβ hs hn]
  have hzero (i : Fin (r + 2)) : p i * q i = 0 := by
    have hp_nn : 0 ≤ p i := hp_last ▸ hp (Fin.le_last i)
    have hq_nn : 0 ≤ q i := hq_last ▸ hq (Fin.le_last i)
    linarith [mul_nonneg hp_nn hq_nn,
      mul_le_mul (hp (Fin.zero_le i)) (hq (Fin.zero_le i)) hq_nn (hp_last ▸ hp (Fin.le_last 0))]
  simp [hzero]

/-- Under Parisi scaling `parisiScale c β`, `psiInterp` at $t = 1$ for $s > 0$ on unit-norm index
sets converges as $\beta \to \infty$ to the ground-state expectation plus the Parisi shift. -/
theorem tendsto_psiInterp_one_parisiScale_pos [Nonempty I₁] [Nonempty I₂]
    (hx : ∀ i₁, ‖x i₁‖ = 1) (hy : ∀ i₂, ‖y i₂‖ = 1) {p q c : Fin (r + 2) → ℝ}
    (hp : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0) (hq : Antitone q)
    (hq_last : q (Fin.last (r + 1)) = 0) (hc : ∀ k : Fin r, c k.castSucc.succ ≠ 0)
    {s : ℝ} (hs : 0 < s) (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ psiInterp x y p q (parisiScale c β) β s 1) atTop
      (𝓝 ((∫ G, maxMaxEnergy x y G / Real.sqrt (n : ℝ) ∂(matrixStdGaussian m n)) +
        (|s| / (2 * Real.sqrt (n : ℝ))) * ∑ k : Fin r, c k.castSucc.succ *
          (p k.castSucc.castSucc * q k.castSucc.castSucc -
            p k.castSucc.succ * q k.castSucc.succ))) := by
  refine ((tendsto_unliftedFreeEnergy_pos x y hs hn).add_const _).congr'
    ((eventually_gt_atTop 0).mono fun β hβ ↦ ?_)
  dsimp only
  rw [psiInterp_one_unit_norm hx hy hp hp_last hq hq_last (parisiScale_zero c β)
    (parisiScale_castSucc_ne_zero hc hβ) hβ hs.ne' hn]; congr 1
  simp only [parisiScale_castSucc_succ, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hβ.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']

/-- Under Parisi scaling `parisiScale c β`, `psiInterp` at $t = 1$ for $s < 0$ on unit-norm index
sets converges as $\beta \to \infty$ to `-minMaxEnergy / √n` expectation plus the Parisi shift. -/
theorem tendsto_psiInterp_one_parisiScale_neg [Nonempty I₁] [Nonempty I₂]
    (hx : ∀ i₁, ‖x i₁‖ = 1) (hy : ∀ i₂, ‖y i₂‖ = 1) {p q c : Fin (r + 2) → ℝ}
    (hp : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0) (hq : Antitone q)
    (hq_last : q (Fin.last (r + 1)) = 0) (hc : ∀ k : Fin r, c k.castSucc.succ ≠ 0)
    {s : ℝ} (hs : s < 0) (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦ psiInterp x y p q (parisiScale c β) β s 1) atTop
      (𝓝 ((∫ G, -minMaxEnergy x y G / Real.sqrt (n : ℝ) ∂(matrixStdGaussian m n)) +
        (|s| / (2 * Real.sqrt (n : ℝ))) * ∑ k : Fin r, c k.castSucc.succ *
          (p k.castSucc.castSucc * q k.castSucc.castSucc -
            p k.castSucc.succ * q k.castSucc.succ))) := by
  refine ((tendsto_unliftedFreeEnergy_neg x y hs hn).add_const _).congr'
    ((eventually_gt_atTop 0).mono fun β hβ ↦ ?_)
  dsimp only
  rw [psiInterp_one_unit_norm hx hy hp hp_last hq hq_last (parisiScale_zero c β)
    (parisiScale_castSucc_ne_zero hc hβ) hβ hs.ne hn]; congr 1
  simp only [parisiScale_castSucc_succ, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hβ.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']

end UnitNorm

/-! ### 4. Concrete optimization models: Hopfield, Little, and Perceptrons -/

/-- Normalized hypercube vector in $\{-1/\sqrt{d}, 1/\sqrt{d}\}^d \subset \mathbb{R}^d$. -/
noncomputable def hypercubeVec (d : ℕ) (σ : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ if σ i then 1 / Real.sqrt (d : ℝ) else -(1 / Real.sqrt (d : ℝ)))

lemma hypercubeVec_def (d : ℕ) (σ : Fin d → Bool) : hypercubeVec d σ =
    WithLp.toLp 2 (fun i ↦ if σ i then 1 / Real.sqrt (d : ℝ) else -(1 / Real.sqrt (d : ℝ))) := rfl

@[simp] lemma hypercubeVec_ofLp (d : ℕ) (σ : Fin d → Bool) (i : Fin d) :
    (hypercubeVec d σ).ofLp i =
      if σ i then 1 / Real.sqrt (d : ℝ) else -(1 / Real.sqrt (d : ℝ)) := rfl

/-- Every normalized hypercube vector `hypercubeVec d σ` has unit Euclidean norm when `0 < d`. -/
theorem norm_hypercubeVec {d : ℕ} (hd : 0 < d) (σ : Fin d → Bool) : ‖hypercubeVec d σ‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq (i : Fin d) : ‖(hypercubeVec d σ).ofLp i‖ ^ 2 = 1 / (d : ℝ) := by
    rw [hypercubeVec_ofLp]; cases σ i <;> simp [Real.sq_sqrt hd_pos.le]
  rw [EuclideanSpace.norm_eq]; simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hd_pos.ne', Real.sqrt_one]

/-- Maximizing `⟪hypercubeVec m σ₂, v⟫_ℝ` over `σ₂ : Fin m → Bool` evaluates `(1 / √m) * ‖v‖₁`. -/
theorem sup_inner_hypercubeVec {m : ℕ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin m)) :
    Finset.univ.sup' Finset.univ_nonempty (fun σ₂ : Fin m → Bool ↦ ⟪hypercubeVec m σ₂, v⟫_ℝ) =
      (1 / Real.sqrt (m : ℝ)) * ∑ j : Fin m, |v.ofLp j| := by
  have hc : 0 < 1 / Real.sqrt (m : ℝ) := one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun σ₂ _ ↦ ?_) ?_
  · rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hypercubeVec_ofLp]
    cases σ₂ j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (by ring : v.ofLp j * -(1 / Real.sqrt (m : ℝ)) = (1 / Real.sqrt (m : ℝ)) * -v.ofLp j) ▸
        mul_le_mul_of_nonneg_left (neg_le_abs _) hc.le
    · exact (mul_comm (v.ofLp j) _) ▸ mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
  · let σ_opt : Fin m → Bool := fun j ↦ decide (0 ≤ v.ofLp j)
    refine (le_of_eq ?_).trans (Finset.le_sup'
      (fun σ₂ : Fin m → Bool ↦ ⟪hypercubeVec m σ₂, v⟫_ℝ) (Finset.mem_univ σ_opt))
    rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hypercubeVec_ofLp]
    by_cases hv : 0 ≤ v.ofLp j
    · simp [σ_opt, hv, abs_of_nonneg hv, mul_comm]
    · simp [σ_opt, hv, abs_of_neg (not_le.mp hv)]; ring

/-- In the asymmetric Little model, `maxMaxEnergy` equals `(1 / √m) * max_{σ₁} ‖G x_{σ₁}‖₁`. -/
theorem maxMaxEnergy_little_eq {n m : ℕ} (hm : 0 < m) (G : Matrix (Fin m) (Fin n) ℝ) :
    maxMaxEnergy (hypercubeVec n) (hypercubeVec m) G = (1 / Real.sqrt (m : ℝ)) *
      Finset.univ.sup' Finset.univ_nonempty (fun σ₁ : Fin n → Bool ↦
        ∑ j : Fin m, |(G.toEuclideanLin (hypercubeVec n σ₁)).ofLp j|) := by
  have hc : 0 < 1 / Real.sqrt (m : ℝ) := one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  rw [maxMaxEnergy_def]; simp_rw [sup_inner_hypercubeVec hm]
  obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun τ : Fin n → Bool ↦ ∑ j : Fin m, |(G.toEuclideanLin (hypercubeVec n τ)).ofLp j|)
  exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun τ _ ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun ρ ↦ ∑ j, |(G.toEuclideanLin (hypercubeVec n ρ)).ofLp j|)
      (Finset.mem_univ τ)) hc.le) (hσ₁ ▸ Finset.le_sup' (fun τ : Fin n → Bool ↦
      (1 / Real.sqrt (m : ℝ)) * ∑ j, |(G.toEuclideanLin (hypercubeVec n τ)).ofLp j|)
      (Finset.mem_univ σ₁))

/-- In the asymmetric Little model, `minMaxEnergy` equals `(1 / √m) * min_{σ₁} ‖G x_{σ₁}‖₁`. -/
theorem minMaxEnergy_little_eq {n m : ℕ} (hm : 0 < m) (G : Matrix (Fin m) (Fin n) ℝ) :
    minMaxEnergy (hypercubeVec n) (hypercubeVec m) G = (1 / Real.sqrt (m : ℝ)) *
      Finset.univ.inf' Finset.univ_nonempty (fun σ₁ : Fin n → Bool ↦
        ∑ j : Fin m, |(G.toEuclideanLin (hypercubeVec n σ₁)).ofLp j|) := by
  have hc : 0 < 1 / Real.sqrt (m : ℝ) := one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  rw [minMaxEnergy_def]; simp_rw [sup_inner_hypercubeVec hm]
  obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ : Fin n → Bool ↦ ∑ j : Fin m, |(G.toEuclideanLin (hypercubeVec n τ)).ofLp j|)
  exact le_antisymm (hσ₁ ▸ Finset.inf'_le (fun τ : Fin n → Bool ↦
      (1 / Real.sqrt (m : ℝ)) * ∑ j, |(G.toEuclideanLin (hypercubeVec n τ)).ofLp j|)
      (Finset.mem_univ σ₁)) (Finset.le_inf' Finset.univ_nonempty _ fun τ _ ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le
      (fun ρ ↦ ∑ j, |(G.toEuclideanLin (hypercubeVec n ρ)).ofLp j|) (Finset.mem_univ τ)) hc.le)

/-- Zero-temperature limit of the positive asymmetric Little model ($s = 1$). -/
theorem tendsto_little_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Tendsto (fun β : ℝ ↦ unliftedFreeEnergy (hypercubeVec n) (hypercubeVec m) β 1) atTop
      (𝓝 (∫ G, (Finset.univ.sup' Finset.univ_nonempty fun σ₁ : Fin n → Bool ↦
          ∑ j : Fin m, |(G.toEuclideanLin (hypercubeVec n σ₁)).ofLp j|) /
          Real.sqrt ((n : ℝ) * (m : ℝ)) ∂(matrixStdGaussian m n))) := by
  refine (tendsto_unliftedFreeEnergy_pos (hypercubeVec n) (hypercubeVec m) zero_lt_one hn).trans
    (le_of_eq (congrArg nhds (integral_congr_ae (ae_of_all _ fun G ↦ ?_))))
  dsimp only; rw [maxMaxEnergy_little_eq hm G, Real.sqrt_mul (Nat.cast_nonneg n)]; ring

/-- Zero-temperature limit of the negative asymmetric Little model ($s = -1$). -/
theorem tendsto_little_neg {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Tendsto (fun β : ℝ ↦ unliftedFreeEnergy (hypercubeVec n) (hypercubeVec m) β (-1)) atTop
      (𝓝 (∫ G, -(Finset.univ.inf' Finset.univ_nonempty fun σ₁ : Fin n → Bool ↦
          ∑ j : Fin m, |(G.toEuclideanLin (hypercubeVec n σ₁)).ofLp j|) /
          Real.sqrt ((n : ℝ) * (m : ℝ)) ∂(matrixStdGaussian m n))) := by
  refine (tendsto_unliftedFreeEnergy_neg (hypercubeVec n) (hypercubeVec m)
    (by norm_num : (-1 : ℝ) < 0) hn).trans
    (le_of_eq (congrArg nhds (integral_congr_ae (ae_of_all _ fun G ↦ ?_))))
  dsimp only; rw [minMaxEnergy_little_eq hm G, Real.sqrt_mul (Nat.cast_nonneg n)]; ring

/-- Hopfield inner maximization: for `0 < m`, `max_{‖y‖=1} ⟪y, v⟫_ℝ = ‖v‖`. -/
theorem isGreatest_inner_sphere {m : ℕ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin m)) :
    IsGreatest ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪y, v⟫_ℝ) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ‖v‖ := by
  refine ⟨?_, fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ (real_inner_le_norm y v).trans_eq
    (by rw [mem_sphere_zero_iff_norm.mp hy, one_mul])⟩
  by_cases hv : v = 0
  · exact ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ),
      by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one], by simp [hv]⟩
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne'], ?_⟩
    dsimp only; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', one_mul]

/-- Positive-orthant portion $\mathbb{S}_+^{m-1} = \{y \in \mathbb{R}^m : \|y\|_2 = 1,\; y \ge 0\}$
of the Euclidean unit sphere. -/
def posSphere (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ‖y‖ = 1 ∧ ∀ j : Fin m, 0 ≤ y.ofLp j}

lemma posSphere_def (m : ℕ) : posSphere m = {y | ‖y‖ = 1 ∧ ∀ j : Fin m, 0 ≤ y.ofLp j} := rfl

/-- `posSphere m` is contained in the Euclidean unit sphere `Metric.sphere 0 1`. -/
theorem posSphere_subset_sphere (m : ℕ) :
    posSphere m ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun _ hy ↦
  mem_sphere_zero_iff_norm.mpr hy.1

private lemma single_one_mem_posSphere {m : ℕ} (j₀ : Fin m) :
    EuclideanSpace.single j₀ (1 : ℝ) ∈ posSphere m := by
  rw [posSphere_def]; refine ⟨by rw [PiLp.norm_single, Real.norm_eq_abs, abs_one], fun j ↦ ?_⟩
  rw [PiLp.ofLp_single]; by_cases hj : j = j₀ <;> simp [hj]

/-- For `0 < m`, `posSphere m` is nonempty (witnessed by the first standard basis vector). -/
theorem posSphere_nonempty {m : ℕ} (hm : 0 < m) : (posSphere m).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), single_one_mem_posSphere ⟨0, hm⟩⟩

/-- Coordinatewise positive part $v_+ = (\max(v_j, 0))_{j=1}^m$ in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def posPartVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ max (v.ofLp j) 0)

lemma posPartVec_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    posPartVec v = WithLp.toLp 2 (fun j ↦ max (v.ofLp j) 0) := rfl

@[simp] lemma posPartVec_ofLp {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (posPartVec v).ofLp j = max (v.ofLp j) 0 := rfl

/-- For any `y ∈ posSphere m` and `v : EuclideanSpace ℝ (Fin m)`, `⟪y, v⟫_ℝ ≤ ‖posPartVec v‖`. -/
theorem inner_le_norm_posPartVec_of_mem_posSphere {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ posSphere m) (v : EuclideanSpace ℝ (Fin m)) : ⟪y, v⟫_ℝ ≤ ‖posPartVec v‖ :=
  (show ⟪y, v⟫_ℝ ≤ ⟪y, posPartVec v⟫_ℝ by
    rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, posPartVec_ofLp]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hy.2 j)).trans
    ((real_inner_le_norm y (posPartVec v)).trans_eq (by rw [hy.1, one_mul]))

/-- Perceptron inner maximization over $\mathbb{S}_+^{m-1}$: whenever `v` has at least one
nonnegative coordinate, the maximum of `⟪y, v⟫_ℝ` over `posSphere m` equals `‖posPartVec v‖`. -/
theorem isGreatest_inner_posSphere {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∃ j : Fin m, 0 ≤ v.ofLp j) :
    IsGreatest ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪y, v⟫_ℝ) '' posSphere m) ‖posPartVec v‖ := by
  refine ⟨?_, fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ inner_le_norm_posPartVec_of_mem_posSphere hy v⟩
  by_cases hp : posPartVec v = 0
  · obtain ⟨j₀, hj₀⟩ := hv
    have hj₀_le : v.ofLp j₀ ≤ 0 := by
      have h0 : (posPartVec v).ofLp j₀ = 0 := by rw [hp]; rfl
      rwa [posPartVec_ofLp, max_eq_right_iff] at h0
    refine ⟨EuclideanSpace.single j₀ (1 : ℝ), single_one_mem_posSphere j₀, ?_⟩
    dsimp only; rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, hp, norm_zero]
    exact le_antisymm hj₀_le hj₀
  · have hnorm_pos : 0 < ‖posPartVec v‖ := norm_pos_iff.mpr hp
    have hself : ⟪posPartVec v, v⟫_ℝ = ‖posPartVec v‖ ^ 2 := by
      rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, posPartVec_ofLp, Real.norm_eq_abs, sq_abs]
      rcases le_or_gt 0 (v.ofLp j) with hj | hj
      · rw [max_eq_left hj, sq]
      · rw [max_eq_right hj.le]; ring
    refine ⟨‖posPartVec v‖⁻¹ • posPartVec v, ⟨by rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne'], fun j ↦ ?_⟩, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, posPartVec_ofLp]
      exact mul_nonneg (inv_pos.mpr hnorm_pos).le (le_max_right _ _)
    · dsimp only
      rw [real_inner_smul_left, hself, sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]

end Papers.arxiv_2311_18092

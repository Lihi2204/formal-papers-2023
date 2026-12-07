module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v2), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hessian Spectrum, $H_\eta(u) = H_0(u) + D_\eta$, and Global Optimality of $a_\eta^*(u)$

Spectral lower bound and quadratic minimization structure of the outer-layer Gram/Hessian matrix
$H_\eta(u)$ for Pierre Marion and Raphaël Berthier, *"Leveraging the two-timescale regime to
demonstrate convergence of neural networks"* (`arXiv:2304.09576v2`):

1. **Domain and integrability helpers** (`validPosSet_subset_zero`,
   `neuronGap_zero_pos_of_mem_validPosSet`,
   `intervalIntegrable_sq_of_mem_piecewiseConstantClass`): for $\eta \ge 0$,
   $\mathcal{U}_\eta \subseteq \mathcal{U}_0$ and $\Delta_0(u) > 0$.
2. **Hessian shift decomposition** (`hessianDiagShift`, `abs_hessianDiagShift_le`,
   `hessianMat_zero_apply`, `hessianMat_eq_zero_add`): Lemma 2,
   showing $H_0(u)_{ij} = 1 - \max(u_i, u_j)$ and $H_\eta(u) = H_0(u) + D_\eta$ on
   $\mathcal{U}_\eta$ with $D_\eta$ diagonal, independent of $u$, and $|D_{\eta,ii}| \le \eta/2$.
3. **Coercivity and spectral bound** (`dotProduct_hessianMat_mulVec_ge`,
   `dotProduct_hessianMat_mulVec_gt`, `posDef_hessianMat`, `isUnit_hessianMat`,
   `eigenvalues_hessianMat_gt`, `norm_hessianMat_inv_mulVec_le`,
   `opNorm_toEuclideanCLM_hessianMat_inv_le`, `opNorm_hessianMat_inv_le`): Proposition 1,
   proving $\lambda_{\min}(H_\eta(u)) > \Delta_\eta(u)/8$ and
   $\|H_\eta(u)^{-1}\| \le 8/\Delta_\eta(u)$ without assuming $u$ is sorted.
4. **Unique global minimizer** (`hessianMat_mulVec_aStar`, `norm_aStar_le`,
   `loss_eq_loss_aStar_add`, `loss_aStar_le`, `loss_aStar_lt`): exact quadratic expansion around
   $a_\eta^*(u) = H_\eta(u)^{-1} b_\eta(u)$, establishing strict unique global minimality.

## Source correspondence

- `main.tex` (`arXiv:2304.09576v2`): Proposition 1
  (`\label{prop:unicity-minimizer}`, `main.tex:382-384, 1032-1065`) and Appendix A Lemma 2
  (`\label{lemma:h-equal-h0}`, `main.tex:677-701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix Topology

/-! ## 1. Domain and Integrability Helpers -/

private lemma fin_succ_succ_eq {m : ℕ} (j : Fin (m + 2)) :
    j = 0 ∨ (∃ k : Fin m, j = k.castSucc.succ) ∨ j = Fin.last (m + 1) := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · exact Or.inr (Or.inl ⟨k, rfl⟩)
    · exact Or.inr (Or.inr (Fin.succ_last m))

private lemma extPos_castSucc_mem_Icc {m : ℕ} {u : PosVec m} (hu : u ∈ unitCubePos m)
    (i : Fin (m + 1)) : extPos 0 u i.castSucc ∈ Icc (0 : ℝ) 1 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [extPos_zero]
  · rw [extPos_succ_castSucc]; exact mem_unitCubePos_iff.mp hu j

private lemma coord_mem_Ioo_zero_one {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {u : PosVec m}
    (hu : u ∈ validPosSet η) (k : Fin m) : 0 < u k ∧ u k < 1 := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hc := mem_unitCubePos_iff.mp (mem_validPosSet_iff.mp hu).1 k
    have hgap := (mem_validPosSet_iff.mp hu).2
    have h0 := lt_neuronGap_iff.mp hgap k.succ.castSucc 0 (by simp [Fin.ext_iff])
    have h1 := lt_neuronGap_iff.mp hgap (Fin.last (m + 1)) k.succ.castSucc
      (by simp [Fin.ext_iff, Fin.last]; omega)
    simp only [extPos_succ_castSucc, extPos_zero, extPos_last, mul_zero, neg_zero, zero_div,
      add_zero] at h0 h1
    rw [sub_zero, abs_of_nonneg hc.1] at h0; rw [abs_of_nonneg (sub_nonneg.mpr hc.2)] at h1
    exact ⟨h0, sub_pos.mp h1⟩
  · have hioo := coord_mem_Ioo_of_mem_validPosSet hη hu k
    exact ⟨by linarith [hioo.1], by linarith [hioo.2]⟩

/-- For $\eta \ge 0$ and $u \in \mathcal{U}_\eta$, the separation $\Delta_\eta(u)$ is positive. -/
theorem neuronGap_pos_of_mem_validPosSet {m : ℕ} {η : ℝ} {u : PosVec m} (hη : 0 ≤ η)
    (hu : u ∈ validPosSet η) : 0 < neuronGap η u :=
  lt_of_le_of_lt (by linarith) (mem_validPosSet_iff.mp hu).2

/-- For $\eta \ge 0$ and $u \in \mathcal{U}_\eta$, the Heaviside separation $\Delta_0(u) > 0$. -/
theorem neuronGap_zero_pos_of_mem_validPosSet {m : ℕ} {η : ℝ} {u : PosVec m} (hη : 0 ≤ η)
    (hu : u ∈ validPosSet η) : 0 < neuronGap 0 u := by
  rcases eq_or_lt_of_le hη with rfl | _
  · exact neuronGap_pos_of_mem_validPosSet le_rfl hu
  · have h01 := coord_mem_Ioo_zero_one hη hu
    refine lt_neuronGap_iff.mpr fun j k hjk ↦ abs_sub_pos.mpr fun heq ↦ ?_
    rcases fin_succ_succ_eq j with rfl | ⟨j', rfl⟩ | rfl <;>
      rcases fin_succ_succ_eq k with rfl | ⟨k', rfl⟩ | rfl <;>
      simp only [extPos_zero, extPos_castSucc_succ, extPos_last, neg_zero, zero_div] at heq
    · exact hjk rfl
    · linarith [(h01 k').1]
    · linarith
    · linarith [(h01 j').1]
    · have hlt := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hu).2 j'.castSucc.succ
        k'.castSucc.succ fun h ↦ hjk (congrArg (Fin.succ ∘ Fin.castSucc)
          (Fin.ext (by simpa using congrArg Fin.val h)))
      simp only [extPos_castSucc_succ] at hlt; rw [heq, sub_self, abs_zero] at hlt; linarith
    · linarith [(h01 j').2]
    · linarith
    · linarith [(h01 k').2]
    · exact hjk rfl

/-- For $\eta \ge 0$, $\mathcal{U}_\eta \subseteq \mathcal{U}_0$. -/
theorem validPosSet_subset_zero {m : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    validPosSet (m := m) η ⊆ validPosSet 0 := fun u hu ↦
  mem_validPosSet_iff.mpr
    ⟨(mem_validPosSet_iff.mp hu).1, by simpa using neuronGap_zero_pos_of_mem_validPosSet hη hu⟩

private lemma sigmaEta_abs_le_one {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η x : ℝ) :
    |sigmaEta σ η x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sigmaEta_nonneg hσ η x], sigmaEta_le_one hσ η x⟩

private lemma aesm_sigmaEta_sub {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η c : ℝ) (s : Set ℝ) :
    AEStronglyMeasurable (fun x ↦ sigmaEta σ η (x - c)) (volume.restrict s) :=
  ((measurable_sigmaEta hσ η).comp (measurable_id.sub measurable_const)).aestronglyMeasurable

private lemma intervalIntegrable_sigmaEta_sub {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η c a b : ℝ) : IntervalIntegrable (fun x ↦ sigmaEta σ η (x - c)) volume a b :=
  intervalIntegrable_iff.mpr <| IntegrableOn.of_bound measure_Ioc_lt_top
    (aesm_sigmaEta_sub hσ η c _) 1 <| Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using sigmaEta_abs_le_one hσ η (x - c)

private lemma intervalIntegrable_sigmaEta_mul {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η c₁ c₂ a b : ℝ) :
    IntervalIntegrable (fun x ↦ sigmaEta σ η (x - c₁) * sigmaEta σ η (x - c₂)) volume a b :=
  intervalIntegrable_iff.mpr <| IntegrableOn.of_bound measure_Ioc_lt_top
    ((aesm_sigmaEta_sub hσ η c₁ _).mul (aesm_sigmaEta_sub hσ η c₂ _)) 1 <|
      Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul (sigmaEta_abs_le_one hσ η (x - c₁))
          (sigmaEta_abs_le_one hσ η (x - c₂)) (abs_nonneg _) zero_le_one

private lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_fun_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma aesm_linComb {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η : ℝ)
    (u : PosVec m) (w : WeightVec m) (s : Set ℝ) :
    AEStronglyMeasurable (fun x ↦ ∑ k : Fin (m + 1),
      w k * sigmaEta σ η (x - extPos η u k.castSucc)) (volume.restrict s) :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun _ _ ↦
    aestronglyMeasurable_const.mul (aesm_sigmaEta_sub hσ η _ _)

private lemma abs_linComb_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η : ℝ)
    (u : PosVec m) (w : WeightVec m) (x : ℝ) :
    |∑ k : Fin (m + 1), w k * sigmaEta σ η (x - extPos η u k.castSucc)| ≤ ∑ k, |w k| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (sigmaEta_abs_le_one hσ η _)

private lemma evalNet_eq_sum_extPos_of_mem_Ioc {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) (a : WeightVec m) (u : PosVec m) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    evalNet σ η a u x =
      ∑ k : Fin (m + 1), a k * sigmaEta σ η (x - extPos η u k.castSucc) := by
  rw [Fin.sum_univ_succ, Fin.castSucc_zero, extPos_zero, evalNet_apply]
  have hzero : sigmaEta σ η (x - -η / 2) = 1 := by
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simp [sigmaEta_zero, sigma0_of_gt_zero hx.1]
    · exact sigmaEta_eq_one_of_ge hσ hη_pos (by linarith [hx.1])
  rw [hzero, mul_one]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [extPos_succ_castSucc]

/-- Every target $f^* \in \mathcal{F}_{n, \Delta v, \Delta f, M}$ is square-integrable on
$[0, 1]$. -/
theorem intervalIntegrable_sq_of_mem_piecewiseConstantClass {n : ℕ} {Δv Δf M : ℝ}
    {fStar : ℝ → ℝ} (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    IntervalIntegrable (fun x ↦ fStar x ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hf_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_of_mem_piecewiseConstantClass hf)
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hf_int.aestronglyMeasurable.pow 2) (M ^ 2) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_abs_le_of_mem_piecewiseConstantClass hf] with x hx_bdd hx_ioc
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx_bdd (Ioc_subset_Icc_self hx_ioc)) 2

/-! ## 2. Lemma 2: Hessian Shift $H_\eta(u) = H_0(u) + D_\eta$ -/

/-- Constant diagonal shift $D_\eta$ separating $H_\eta(u)$ from $H_0(u)$ (`main.tex:678,689`). -/
noncomputable def hessianDiagShift (σ : ℝ → ℝ) (η : ℝ) {m : ℕ} :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun i ↦
    if i = 0 then 0 else η * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ x ^ 2 - 1 / 2)

/-- Defining formula for `hessianDiagShift`. -/
theorem hessianDiagShift_def (σ : ℝ → ℝ) (η : ℝ) {m : ℕ} :
    hessianDiagShift (m := m) σ η = Matrix.diagonal (fun i ↦
      if i = 0 then 0 else η * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ x ^ 2 - 1 / 2)) := by
  rfl

@[simp]
theorem hessianDiagShift_apply (σ : ℝ → ℝ) (η : ℝ) {m : ℕ} (i j : Fin (m + 1)) :
    hessianDiagShift σ η i j = if i = j then
      (if i = 0 then 0 else η * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ x ^ 2 - 1 / 2)) else 0 := by
  simp [hessianDiagShift, Matrix.diagonal_apply]

/-- Every diagonal entry of $D_\eta$ satisfies $|D_{\eta,ii}| \le \eta / 2$ (`main.tex:678`). -/
theorem abs_hessianDiagShift_le {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {m : ℕ} (i : Fin (m + 1)) :
    |hessianDiagShift σ η i i| ≤ η / 2 := by
  rw [hessianDiagShift_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  split_ifs with hi
  · simpa using div_nonneg hη zero_le_two
  · rw [abs_mul, abs_of_nonneg hη]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (a := (-1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun x ↦ σ x ^ 2 - 1 / 2) (μ := volume) (by norm_num)
    have h2 : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |σ x ^ 2 - 1 / 2| ≤
        ∫ _x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((((hσ.continuous.pow 2).sub continuous_const).abs).intervalIntegrable _ _)
        intervalIntegrable_const fun x _ ↦ abs_le.mpr ⟨by linarith [sq_nonneg (σ x)],
          by linarith [pow_le_one₀ (n := 2) (hσ.nonneg x) (hσ.le_one x)]⟩
    have h3 : (∫ _x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ)) = 1 / 2 := by
      simp [intervalIntegral.integral_const]; norm_num
    nlinarith

/-- Explicit Heaviside Gram matrix formula $H_0(u)_{ij} = 1 - \max(u_{0,i}, u_{0,j})$
(`main.tex:683`). -/
theorem hessianMat_zero_apply {m : ℕ} (σ : ℝ → ℝ) {u : PosVec m} (hu : u ∈ unitCubePos m)
    (i j : Fin (m + 1)) :
    hessianMat σ 0 u i j = 1 - max (extPos 0 u i.castSucc) (extPos 0 u j.castSucc) := by
  rw [hessianMat_apply, intervalIntegral.integral_of_le zero_le_one]
  set a := extPos 0 u i.castSucc; set b := extPos 0 u j.castSucc; set c := max a b
  have ha := extPos_castSucc_mem_Icc hu i; have hb := extPos_castSucc_mem_Icc hu j
  have hae : (fun x ↦ sigmaEta σ 0 (x - a) * sigmaEta σ 0 (x - b)) =ᵐ[volume.restrict (Ioc 0 1)]
      (Ioc c 1).indicator (fun _ ↦ (1 : ℝ)) := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 1),
      sigmaEta σ 0 (x - a) * sigmaEta σ 0 (x - b) = (Ioc c 1).indicator (fun _ ↦ (1 : ℝ)) x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with x hx_ne hx_ioc
    rw [sigmaEta_zero, sigmaEta_zero]
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hnot : x ∉ Ioc c 1 := fun hm ↦ not_lt_of_ge hlt.le hm.1
      rw [indicator_of_notMem hnot]
      rcases lt_max_iff.mp hlt with hxlt | hxlt <;> simp [sigma0_of_lt_zero (sub_neg.mpr hxlt)]
    · have hmem : x ∈ Ioc c 1 := ⟨hgt, hx_ioc.2⟩
      rw [indicator_of_mem hmem]
      simp [sigma0_of_gt_zero (sub_pos.mpr (lt_of_le_of_lt (le_max_left a b) hgt)),
        sigma0_of_gt_zero (sub_pos.mpr (lt_of_le_of_lt (le_max_right a b) hgt))]
  have hinter : Ioc (0 : ℝ) 1 ∩ Ioc c 1 = Ioc c 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(le_max_of_le_left ha.1).trans_lt h.1, h.2⟩, h⟩⟩
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc, hinter, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (max_le ha.2 hb.2)]

private lemma integral_comp_sigmaEta_sub {σ g : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (hg : Continuous g) (hg0 : g 0 = 0) (hg1 : g 1 = 1) {η c : ℝ} (hη : 0 < η)
    (hc1 : 0 ≤ c - η / 2) (hc2 : c + η / 2 ≤ 1) :
    ∫ x in (0 : ℝ)..1, g (sigmaEta σ η (x - c)) =
      1 - (c + η / 2) + η * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (σ y) := by
  have hint : ∀ a b, IntervalIntegrable (fun x ↦ g (sigmaEta σ η (x - c))) volume a b :=
    fun a b ↦
      (hg.comp ((continuous_sigmaEta hσ hη).comp
        (continuous_id.sub continuous_const))).intervalIntegrable a b
  have hL : ∫ x in (0 : ℝ)..(c - η / 2), g (sigmaEta σ η (x - c)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro x hx; rw [uIcc_of_le hc1] at hx; dsimp only
      rw [sigmaEta_eq_zero_of_le hσ hη (by linarith [hx.2]), hg0]
  have hR : ∫ x in (c + η / 2)..1, g (sigmaEta σ η (x - c)) = 1 - (c + η / 2) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp [intervalIntegral.integral_const]
    · intro x hx; rw [uIcc_of_le hc2] at hx; dsimp only
      rw [sigmaEta_eq_one_of_ge hσ hη (by linarith [hx.1]), hg1]
  have hM : ∫ x in (c - η / 2)..(c + η / 2), g (sigmaEta σ η (x - c)) =
      η * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (σ y) := by
    have heq : ∫ x in (c - η / 2)..(c + η / 2), g (sigmaEta σ η (x - c)) =
        ∫ x in (c - η / 2)..(c + η / 2), g (σ (η⁻¹ * (x - c))) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [sigmaEta_of_pos σ hη]
    rw [heq, intervalIntegral.integral_comp_sub_right (f := fun z ↦ g (σ (η⁻¹ * z))) c,
      show c - η / 2 - c = -η / 2 from by ring, show c + η / 2 - c = η / 2 from by ring,
      intervalIntegral.integral_comp_mul_left (fun y ↦ g (σ y)) (inv_ne_zero hη.ne'),
      smul_eq_mul, inv_inv, show η⁻¹ * (-η / 2) = -1 / 2 from by field_simp [hη.ne'],
      show η⁻¹ * (η / 2) = 1 / 2 from by field_simp [hη.ne']]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (c + η / 2)) (hint (c + η / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (c - η / 2))
      (hint (c - η / 2) (c + η / 2)), hL, hM, hR]; ring

private lemma integral_sigmaEta_sub_eq {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η c : ℝ}
    (hη : 0 < η) (hc1 : 0 ≤ c - η / 2) (hc2 : c + η / 2 ≤ 1) :
    ∫ x in (0 : ℝ)..1, sigmaEta σ η (x - c) = 1 - c := by
  have hint : IntervalIntegrable σ volume (-1 / 2 : ℝ) (1 / 2) :=
    hσ.continuous.intervalIntegrable (-1 / 2 : ℝ) (1 / 2)
  have hneg : ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ y =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 - σ y) := by
    calc ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ y
        = ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ (-y) := by
          rw [intervalIntegral.integral_comp_neg]; congr 2 <;> norm_num
      _ = ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 - σ y) :=
          intervalIntegral.integral_congr fun y _ ↦ hσ.apply_neg y
  have hsub := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) hint
  have h1 : (∫ _y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 : ℝ)) = 1 := by
    simp [intervalIntegral.integral_const]; norm_num
  have hhalf : ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ y = 1 / 2 := by linarith
  have hmain := integral_comp_sigmaEta_sub hσ continuous_id rfl rfl hη hc1 hc2
  dsimp only [id] at hmain; rw [hhalf] at hmain; linarith

private lemma integral_sigmaEta_sub_sq_eq {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η c : ℝ}
    (hη : 0 < η) (hc1 : 0 ≤ c - η / 2) (hc2 : c + η / 2 ≤ 1) :
    ∫ x in (0 : ℝ)..1, sigmaEta σ η (x - c) * sigmaEta σ η (x - c) =
      (1 - c) + η * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), σ x ^ 2 - 1 / 2) := by
  have hmain := integral_comp_sigmaEta_sub hσ (continuous_pow 2)
    (by norm_num) (by norm_num) hη hc1 hc2
  have hsub := intervalIntegral.integral_sub (f := fun x ↦ σ x ^ 2)
    ((hσ.continuous.pow 2).intervalIntegrable (-1 / 2) (1 / 2))
    (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ)))
  have h12 : (∫ _x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ)) = 1 / 2 := by
    simp [intervalIntegral.integral_const]; norm_num
  have hsq : ∫ x in (0 : ℝ)..1, sigmaEta σ η (x - c) * sigmaEta σ η (x - c) =
      ∫ x in (0 : ℝ)..1, (sigmaEta σ η (x - c)) ^ 2 := by simp_rw [sq]
  rw [hsq, hmain, hsub, h12]; ring

private lemma max_extPos_of_ne {m : ℕ} {η : ℝ} (hη : 0 < η) {u : PosVec m}
    (hu : u ∈ validPosSet η) {i j : Fin (m + 1)} (hij : i ≠ j) :
    ∃ k : Fin m,
      max (extPos η u i.castSucc) (extPos η u j.castSucc) = u k ∧
      max (extPos 0 u i.castSucc) (extPos 0 u j.castSucc) = u k := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
  · exact absurd rfl hij
  · have := (coord_mem_Ioo_zero_one hη.le hu k₂).1
    refine ⟨k₂, ?_, ?_⟩ <;>
      · simp only [Fin.castSucc_zero, extPos_zero, extPos_succ_castSucc]
        exact max_eq_right (by linarith)
  · have := (coord_mem_Ioo_zero_one hη.le hu k₁).1
    refine ⟨k₁, ?_, ?_⟩ <;>
      · simp only [Fin.castSucc_zero, extPos_zero, extPos_succ_castSucc]
        exact max_eq_left (by linarith)
  · rcases le_total (u k₁) (u k₂) with h | h <;>
      [exact ⟨k₂, by simp [h], by simp [h]⟩; exact ⟨k₁, by simp [h], by simp [h]⟩]

/-- Lemma 2 (`\label{lemma:h-equal-h0}`, `main.tex:677-701`): for $\eta \ge 0$ and
$u \in \mathcal{U}_\eta$, $H_\eta(u) = H_0(u) + D_\eta$. -/
theorem hessianMat_eq_zero_add {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) :
    hessianMat σ η u = hessianMat σ 0 u + hessianDiagShift σ η := by
  ext i j; simp only [Matrix.add_apply]
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · simp [hessianDiagShift_apply]
  rw [hessianMat_zero_apply σ (mem_validPosSet_iff.mp hu).1 i j, hessianDiagShift_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp only [↓reduceIte, Fin.castSucc_zero, extPos_zero, neg_zero, zero_div, max_self,
        sub_zero, add_zero, hessianMat_apply]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
      · simp [intervalIntegral.integral_const]
      · intro x hx; rw [uIcc_of_le zero_le_one] at hx; dsimp only
        rw [sigmaEta_eq_one_of_ge hσ hη_pos (by linarith [hx.1]), mul_one]
    · simp only [Fin.succ_ne_zero k, ↓reduceIte, hessianMat_apply, extPos_succ_castSucc, max_self]
      have hioo := coord_mem_Ioo_of_mem_validPosSet hη hu k
      exact integral_sigmaEta_sub_sq_eq hσ hη_pos (by linarith [hioo.1]) (by linarith [hioo.2])
  · simp only [hij, ↓reduceIte, add_zero, hessianMat_apply]
    have hgap := lt_neuronGap_iff.mp (mem_validPosSet_iff.mp hu).2 i.castSucc j.castSucc
      fun heq ↦ hij (Fin.castSucc_injective _ heq)
    set a := extPos η u i.castSucc; set b := extPos η u j.castSucc
    set c := max a b; set d := min a b
    have hcd : η < c - d := by
      rcases le_total a b with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hgap
        simp only [c, d, max_eq_right h, min_eq_left h]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hgap
        simp only [c, d, max_eq_left h, min_eq_right h]; linarith
    have hprod : ∀ x : ℝ, sigmaEta σ η (x - a) * sigmaEta σ η (x - b) =
        sigmaEta σ η (x - c) := fun x ↦ by
      rw [show sigmaEta σ η (x - a) * sigmaEta σ η (x - b) =
          sigmaEta σ η (x - c) * sigmaEta σ η (x - d) from by
        rcases le_total a b with h | h <;> simp [c, d, h, mul_comm]]
      rcases le_or_gt x (c - η / 2) with hx | hx
      · rw [sigmaEta_eq_zero_of_le hσ hη_pos (by linarith), zero_mul]
      · rw [sigmaEta_eq_one_of_ge hσ hη_pos (x := x - d) (by linarith), mul_one]
    rcases max_extPos_of_ne hη_pos hu hij with ⟨k, hck, hck0⟩
    have hioo := coord_mem_Ioo_of_mem_validPosSet hη hu k
    rw [intervalIntegral.integral_congr (fun x _ ↦ hprod x),
      integral_sigmaEta_sub_eq hσ hη_pos (by linarith [hck, hioo.1]) (by linarith [hck, hioo.2])]
    dsimp only [c]; rw [hck, hck0]

/-! ## 3. Proposition 1: Spectrum & Coercivity -/

private lemma dotProduct_hessianMat_mulVec_eq_integral {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (η : ℝ) (u : PosVec m) (a : Fin (m + 1) → ℝ) :
    a ⬝ᵥ (hessianMat σ η u *ᵥ a) = ∫ x in (0 : ℝ)..1,
      (∑ k : Fin (m + 1), a k * sigmaEta σ η (x - extPos η u k.castSucc)) ^ 2 := by
  have hint : ∀ i j : Fin (m + 1), IntervalIntegrable (fun x ↦
      (a i * sigmaEta σ η (x - extPos η u i.castSucc)) *
        (a j * sigmaEta σ η (x - extPos η u j.castSucc))) volume 0 1 := fun i j ↦
    IntervalIntegrable.congr (fun x _ ↦ by ring) ((intervalIntegrable_sigmaEta_mul hσ η
      (extPos η u i.castSucc) (extPos η u j.castSucc) 0 1).const_mul (a i * a j))
  rw [show (fun x ↦ (∑ k : Fin (m + 1), a k * sigmaEta σ η (x - extPos η u k.castSucc)) ^ 2) =
      fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (a i * sigmaEta σ η (x - extPos η u i.castSucc)) *
          (a j * sigmaEta σ η (x - extPos η u j.castSucc)) from by
    ext x; rw [sq, Finset.sum_mul_sum],
    intervalIntegral_finset_sum Finset.univ fun i _ ↦
      intervalIntegrable_fun_sum Finset.univ fun j _ ↦ hint i j]
  simp_rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hint _ j]
  simp only [dotProduct, Matrix.mulVec, hessianMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private def liftSuccPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (π j).succ)
  invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
  left_inv := Fin.cases (by simp) (fun _ ↦ by simp)
  right_inv := Fin.cases (by simp) (fun _ ↦ by simp)

private def liftExtPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.cases 0 (Fin.lastCases (Fin.last (m + 1)) (fun k ↦ (π k).castSucc.succ))
  invFun := Fin.cases 0 (Fin.lastCases (Fin.last (m + 1)) (fun k ↦ (π.symm k).castSucc.succ))
  left_inv j := by
    rcases fin_succ_succ_eq j with rfl | ⟨_, rfl⟩ | rfl <;>
      simp [Fin.lastCases_castSucc, ← Fin.succ_last]
  right_inv j := by
    rcases fin_succ_succ_eq j with rfl | ⟨_, rfl⟩ | rfl <;>
      simp [Fin.lastCases_castSucc, ← Fin.succ_last]

private lemma liftExtPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    liftExtPerm π i.castSucc = (liftSuccPerm π i).castSucc := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩ <;>
    simp [liftExtPerm, liftSuccPerm, Fin.castSucc_succ, Fin.lastCases_castSucc]

private lemma extPos_sorted_eq {m : ℕ} (η : ℝ) (u : PosVec m) (π : Equiv.Perm (Fin m))
    (j : Fin (m + 2)) :
    extPos η (WithLp.toLp 2 (fun k : Fin m ↦ u (π k))) j = extPos η u (liftExtPerm π j) := by
  rcases fin_succ_succ_eq j with rfl | ⟨_, rfl⟩ | rfl
  · simp [liftExtPerm, extPos_zero]
  · simp [liftExtPerm, extPos_castSucc_succ, Fin.lastCases_castSucc]
  · have hlast : liftExtPerm π (Fin.last (m + 1)) = Fin.last (m + 1) := by
      dsimp only [liftExtPerm, Equiv.coe_fn_mk]
      conv_lhs => rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
      rw [Fin.succ_last]
    rw [hlast, extPos_last, extPos_last]

private lemma monotone_extPos_sorted {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {u : PosVec m}
    (hu : u ∈ validPosSet η) :
    Monotone (extPos η (WithLp.toLp 2 (fun k : Fin m ↦ u (Tuple.sort (fun r ↦ u r) k)))) := by
  set π := Tuple.sort (fun r : Fin m ↦ u r)
  set u' : PosVec m := WithLp.toLp 2 (fun k : Fin m ↦ u (π k))
  have hmono_u' : Monotone (fun k : Fin m ↦ u' k) := Tuple.monotone_sort (fun r ↦ u r)
  have hmem : ∀ k : Fin m, u' k ∈ Ioo (0 : ℝ) 1 := fun k ↦ coord_mem_Ioo_zero_one hη hu (π k)
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩
  · rcases fin_succ_succ_eq (0 : Fin (m + 1)).succ with h0 | ⟨k₂, hk₂⟩ | hlast
    · exact absurd h0 (Fin.succ_ne_zero _)
    · rw [Fin.castSucc_zero, hk₂, extPos_zero, extPos_castSucc_succ]; linarith [(hmem k₂).1]
    · rw [Fin.castSucc_zero, hlast, extPos_zero, extPos_last]; linarith
  · rcases fin_succ_succ_eq k₁.succ.succ with h0 | ⟨k₂, hk₂⟩ | hlast
    · exact absurd h0 (Fin.succ_ne_zero _)
    · rw [extPos_succ_castSucc, hk₂, extPos_castSucc_succ]
      apply hmono_u'; rw [Fin.le_def]; have := congrArg Fin.val hk₂; simp at this; omega
    · rw [extPos_succ_castSucc, hlast, extPos_last]; linarith [(hmem k₁).2]

private lemma sum_sq_le_and_lt_four_mul_partial_sum_sq {m : ℕ} (a : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), a i ^ 2 ≤
      4 * ∑ i : Fin (m + 1), (∑ k ∈ Finset.univ.filter (· ≤ i), a k) ^ 2) ∧
    (a ≠ 0 → ∑ i : Fin (m + 1), a i ^ 2 <
      4 * ∑ i : Fin (m + 1), (∑ k ∈ Finset.univ.filter (· ≤ i), a k) ^ 2) := by
  let c : Fin (m + 2) → ℝ := fun j ↦ ∑ k : Fin (m + 1), if (k : ℕ) < (j : ℕ) then a k else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc_succ : ∀ i : Fin (m + 1), c i.succ = ∑ k ∈ Finset.univ.filter (· ≤ i), a k := fun i ↦ by
    dsimp only [c]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Fin.val_succ, Nat.lt_succ_iff, Fin.val_fin_le]
  have hdiff : ∀ i : Fin (m + 1), c i.succ - c i.castSucc = a i := fun i ↦ by
    dsimp only [c]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [Fin.val_castSucc, Fin.val_succ]
    · intro k _ hki; have hne : (k : ℕ) ≠ i := Fin.val_ne_of_ne hki
      simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> simp <;> omega
    · simp
  have hsum_c : ∑ j : Fin (m + 2), c j ^ 2 = ∑ i : Fin (m + 1), c i.succ ^ 2 := by
    rw [Fin.sum_univ_succ, hc0]; simp
  have hid : 4 * ∑ j : Fin (m + 2), c j ^ 2 =
      (∑ i : Fin (m + 1), (c i.succ - c i.castSucc) ^ 2) +
        (2 * c 0 ^ 2 + 2 * c (Fin.last (m + 1)) ^ 2 +
          ∑ i : Fin (m + 1), (c i.succ + c i.castSucc) ^ 2) := by
    have hc₂ : (∑ i : Fin (m + 1), (c i.succ - c i.castSucc) ^ 2) +
        (∑ i : Fin (m + 1), (c i.succ + c i.castSucc) ^ 2) =
        2 * (∑ i : Fin (m + 1), c i.succ ^ 2) + 2 * (∑ i : Fin (m + 1), c i.castSucc ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [Fin.sum_univ_succ (fun j : Fin (m + 2) ↦ c j ^ 2),
      Fin.sum_univ_castSucc (fun j : Fin (m + 2) ↦ c j ^ 2)]
  have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (c i.succ + c i.castSucc) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq0 : 0 ≤ 2 * c 0 ^ 2 + 2 * c (Fin.last (m + 1)) ^ 2 := by positivity
  refine ⟨?_, fun ha ↦ ?_⟩
  · have hle : ∑ i : Fin (m + 1), (c i.succ - c i.castSucc) ^ 2 ≤
        4 * ∑ j : Fin (m + 2), c j ^ 2 := by linarith
    rw [hsum_c] at hle; simp_rw [hdiff, hc_succ] at hle; exact hle
  · have hnot_all : ¬ ∀ i : Fin (m + 1), c i.succ + c i.castSucc = 0 := fun hall ↦ by
      have hcz : ∀ k : ℕ, (hk : k < m + 2) → c ⟨k, hk⟩ = 0 := fun k ↦ by
        induction k with
        | zero => intro _; exact hc0
        | succ k ih =>
          intro hk; have hs := hall ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          change c ⟨k + 1, hk⟩ + c ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 at hs
          linarith [ih (Nat.lt_of_succ_lt hk)]
      apply ha; ext i
      rw [← hdiff i, hcz i.succ.1 i.succ.isLt, hcz i.castSucc.1 i.castSucc.isLt, sub_zero]; rfl
    obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot_all
    have hpos : 0 < ∑ i : Fin (m + 1), (c i.succ + c i.castSucc) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
    have hlt : ∑ i : Fin (m + 1), (c i.succ - c i.castSucc) ^ 2 <
        4 * ∑ j : Fin (m + 2), c j ^ 2 := by linarith
    rw [hsum_c] at hlt; simp_rw [hdiff, hc_succ] at hlt; exact hlt

private lemma dotProduct_hessianMat_mulVec_bound {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η)
    (a : Fin (m + 1) → ℝ) :
    ((neuronGap η u / 8) * ∑ i, a i ^ 2 ≤ a ⬝ᵥ (hessianMat σ η u *ᵥ a)) ∧
    (a ≠ 0 → (neuronGap η u / 8) * ∑ i, a i ^ 2 < a ⬝ᵥ (hessianMat σ η u *ᵥ a)) := by
  let π := Tuple.sort (fun r : Fin m ↦ u r)
  let u' : PosVec m := WithLp.toLp 2 (fun k : Fin m ↦ u (π k))
  let π' := liftSuccPerm π; let a' : WeightVec m := WithLp.toLp 2 (a ∘ π')
  have heq_int : a ⬝ᵥ (hessianMat σ η u *ᵥ a) = ∫ x in (0 : ℝ)..1,
      (∑ k : Fin (m + 1), a' k * sigmaEta σ η (x - extPos η u' k.castSucc)) ^ 2 := by
    rw [dotProduct_hessianMat_mulVec_eq_integral hσ η u a]
    refine intervalIntegral.integral_congr fun x _ ↦ congrArg (· ^ 2) <| symm <|
      (Finset.sum_congr rfl fun k _ ↦ by rw [extPos_sorted_eq, liftExtPerm_castSucc]; rfl).trans
        (Equiv.sum_comp π' (fun k ↦ a k * sigmaEta σ η (x - extPos η u k.castSucc)))
  have hmono := monotone_extPos_sorted hη hu
  have hgap_pos := neuronGap_pos_of_mem_validPosSet hη hu
  let lo : Fin (m + 1) → ℝ := fun i ↦ extPos η u' i.castSucc + η / 2
  let hi : Fin (m + 1) → ℝ := fun i ↦ extPos η u' i.succ - η / 2
  have hlen : ∀ i : Fin (m + 1), neuronGap η u / 2 < hi i - lo i := fun i ↦ by
    have hsub := neuronGap_le_abs_sub η u (j := liftExtPerm π i.castSucc)
      (k := liftExtPerm π i.succ) fun h ↦ Fin.castSucc_lt_succ.ne ((liftExtPerm π).injective h)
    rw [← extPos_sorted_eq, ← extPos_sorted_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i)))] at hsub
    have h2η := (mem_validPosSet_iff.mp hu).2; dsimp only [lo, hi]; linarith
  have hbounds : ∀ i : Fin (m + 1), 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1 := fun i ↦ by
    have h0 := hmono (Fin.zero_le i.castSucc); have h1 := hmono (Fin.le_last i.succ)
    rw [extPos_zero] at h0; rw [extPos_last] at h1
    exact ⟨by dsimp only [lo]; linarith, by linarith [hlen i], by dsimp only [hi]; linarith⟩
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin (m + 1))))
      (Disjoint on fun i ↦ Ioo (lo i) (hi i)) := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_iff]; intro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt <;>
      [have := hmono (Fin.succ_le_castSucc_iff.mpr hlt);
       have := hmono (Fin.succ_le_castSucc_iff.mpr hgt)] <;>
      dsimp only [lo, hi] at hxi hxj <;> linarith [hxi.1, hxi.2, hxj.1, hxj.2]
  let g : ℝ → ℝ := fun x ↦
    (∑ k : Fin (m + 1), a' k * sigmaEta σ η (x - extPos η u' k.castSucc)) ^ 2
  let S : Fin (m + 1) → ℝ := fun i ↦ ∑ k ∈ Finset.univ.filter (· ≤ i), a' k
  have hg_eq : ∀ i : Fin (m + 1), ∀ x ∈ Ioo (lo i) (hi i), g x = S i ^ 2 := fun i x hx ↦ by
    dsimp only [g, S]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i)]
    have h1 : ∑ k ∈ Finset.univ.filter (· ≤ i),
        a' k * sigmaEta σ η (x - extPos η u' k.castSucc) = S i :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hle := hmono (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_filter.mp hk).2)
        have hgt : η / 2 < x - extPos η u' k.castSucc := by dsimp only [lo] at hx; linarith [hx.1]
        rcases eq_or_lt_of_le hη with rfl | hp
        · rw [sigmaEta_zero, sigma0_of_gt_zero (by linarith), mul_one]
        · rw [sigmaEta_eq_one_of_ge hσ hp hgt.le, mul_one]
    have h2 : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k ≤ i),
        a' k * sigmaEta σ η (x - extPos η u' k.castSucc) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hle := hmono (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2))
        have hlt : x - extPos η u' k.castSucc < -η / 2 := by dsimp only [hi] at hx; linarith [hx.2]
        rcases eq_or_lt_of_le hη with rfl | hp
        · rw [sigmaEta_zero, sigma0_of_lt_zero (by linarith), mul_zero]
        · rw [sigmaEta_eq_zero_of_le hσ hp hlt.le, mul_zero]
    rw [h1, h2, add_zero]
  have hint_g : IntegrableOn g (Ioc 0 1) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top ((aesm_linComb hσ η u' a' _).pow 2)
      ((∑ k : Fin (m + 1), |a' k|) ^ 2) <| Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_linComb_le hσ η u' a' x) 2
  have hsub_ioc : (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), Ioo (lo i) (hi i)) ⊆ Ioc 0 1 := by
    intro x hx; rcases mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
    exact ⟨lt_of_le_of_lt (hbounds i).1 hxi.1, le_trans hxi.2.le (hbounds i).2.2⟩
  have hmono_int := setIntegral_mono_set hint_g (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
    (Eventually.of_forall hsub_ioc)
  have hsum_int : ∑ i : Fin (m + 1), (hi i - lo i) * S i ^ 2 =
      ∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), Ioo (lo i) (hi i), g x := by
    rw [integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioo) hdisj fun i _ ↦
      hint_g.mono_set fun x hx ↦
        ⟨lt_of_le_of_lt (hbounds i).1 hx.1, le_trans hx.2.le (hbounds i).2.2⟩]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo (hg_eq i), setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (hbounds i).2.1.le]
  have hcomp_int : (neuronGap η u / 2) * ∑ i : Fin (m + 1), S i ^ 2 ≤
      a ⬝ᵥ (hessianMat σ η u *ᵥ a) := by
    rw [Finset.mul_sum, heq_int, intervalIntegral.integral_of_le zero_le_one]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlen i).le
      (sq_nonneg _)).trans (hsum_int.symm ▸ hmono_int)
  have hsum_sq : ∑ i : Fin (m + 1), (a'.ofLp i) ^ 2 = ∑ i : Fin (m + 1), a i ^ 2 :=
    Equiv.sum_comp π' (fun i ↦ a i ^ 2)
  have hcore := sum_sq_le_and_lt_four_mul_partial_sum_sq a'.ofLp
  refine ⟨?_, fun ha ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hsum_sq ▸ hcore.1)
      (by positivity : 0 ≤ neuronGap η u / 8)
    linarith [h1, hcomp_int]
  · have ha' : a'.ofLp ≠ 0 := fun hzero ↦ ha (by
      ext i; have := congrFun hzero (π'.symm i); simpa [a'] using this)
    have h1 := mul_lt_mul_of_pos_left (hsum_sq ▸ hcore.2 ha')
      (by positivity : 0 < neuronGap η u / 8)
    linarith [h1, hcomp_int]

/-- Rayleigh quotient lower bound $a^\top H_\eta(u) a \ge \frac{\Delta_\eta(u)}{8} \|a\|^2$. -/
theorem dotProduct_hessianMat_mulVec_ge {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) (a : Fin (m + 1) → ℝ) :
    (neuronGap η u / 8) * ∑ i, a i ^ 2 ≤ a ⬝ᵥ (hessianMat σ η u *ᵥ a) :=
  (dotProduct_hessianMat_mulVec_bound hσ hη hu a).1

/-- Strict Rayleigh quotient bound $a^\top H_\eta(u) a > \frac{\Delta_\eta(u)}{8} \|a\|^2$
for $a \ne 0$. -/
theorem dotProduct_hessianMat_mulVec_gt {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) {a : Fin (m + 1) → ℝ}
    (ha : a ≠ 0) :
    (neuronGap η u / 8) * ∑ i, a i ^ 2 < a ⬝ᵥ (hessianMat σ η u *ᵥ a) :=
  (dotProduct_hessianMat_mulVec_bound hσ hη hu a).2 ha

/-- Proposition 1 (`\label{prop:unicity-minimizer}`, `main.tex:382-384`): $H_\eta(u)$ is positive
definite for $u \in \mathcal{U}_\eta$. -/
theorem posDef_hessianMat {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) :
    (hessianMat σ η u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hessianMat σ η u) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hsum : 0 < ∑ j : Fin (m + 1), x j ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hgap : 0 < neuronGap η u / 8 :=
    div_pos (neuronGap_pos_of_mem_validPosSet hη hu) (by norm_num)
  have hgt := dotProduct_hessianMat_mulVec_gt hσ hη hu hx
  simpa [star_trivial] using lt_trans (mul_pos hgap hsum) hgt

/-- $H_\eta(u)$ is invertible for $u \in \mathcal{U}_\eta$. -/
theorem isUnit_hessianMat {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) :
    IsUnit (hessianMat σ η u) :=
  (posDef_hessianMat hσ hη hu).isUnit

/-- Every eigenvalue of $H_\eta(u)$ exceeds $\Delta_\eta(u) / 8$
(`\label{prop:unicity-minimizer}`, `main.tex:383`). -/
theorem eigenvalues_hessianMat_gt {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) (i : Fin (m + 1)) :
    neuronGap η u / 8 < (isHermitian_hessianMat σ η u).eigenvalues i := by
  let hH := isHermitian_hessianMat σ η u; let v : WeightVec m := hH.eigenvectorBasis i
  have hsum : ∑ j : Fin (m + 1), (v.ofLp j) ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hH.eigenvectorBasis.orthonormal.norm_eq_one i] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hv_ne : v.ofLp ≠ 0 := fun hzero ↦ by simp [hzero] at hsum
  have heig := hH.eigenvalues_eq i; simp only [RCLike.re_to_real, star_trivial] at heig
  have hgt := dotProduct_hessianMat_mulVec_gt hσ hη hu hv_ne
  rwa [hsum, mul_one, ← heig] at hgt

/-- Euclidean norm bound $\|H_\eta(u)^{-1} v\|_2 \le \frac{8}{\Delta_\eta(u)} \|v\|_2$. -/
theorem norm_hessianMat_inv_mulVec_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) (v : WeightVec m) :
    ‖WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ v.ofLp)‖ ≤ (8 / neuronGap η u) * ‖v‖ := by
  set y : WeightVec m := WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ v.ofLp)
  have hgap := neuronGap_pos_of_mem_validPosSet hη hu
  have hdet := (Matrix.isUnit_iff_isUnit_det (hessianMat σ η u)).mp (isUnit_hessianMat hσ hη hu)
  have hmul : hessianMat σ η u *ᵥ y.ofLp = v.ofLp := by
    change hessianMat σ η u *ᵥ ((hessianMat σ η u)⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hge := dotProduct_hessianMat_mulVec_ge hσ hη hu y.ofLp
  have hsum_y : ∑ i : Fin (m + 1), (y.ofLp i) ^ 2 = ‖y‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq y).symm
  have hdot : y.ofLp ⬝ᵥ v.ofLp ≤ ‖y‖ * ‖v‖ := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using real_inner_le_norm y v
  rw [hmul, hsum_y] at hge
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]; positivity
  · have hlin := le_of_mul_le_mul_right
      (by linarith [hge.trans hdot] : (neuronGap η u / 8) * ‖y‖ * ‖y‖ ≤ ‖v‖ * ‖y‖) hy_pos
    have hmul8 := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 8 / neuronGap η u)
    have hcancel : (8 / neuronGap η u) * ((neuronGap η u / 8) * ‖y‖) = ‖y‖ := by
      field_simp [hgap.ne']
    linarith

/-- Euclidean operator norm bound $\|H_\eta(u)^{-1}\| \le 8 / \Delta_\eta(u)$ via
`Matrix.toEuclideanCLM`. -/
theorem opNorm_toEuclideanCLM_hessianMat_inv_le {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η) {u : PosVec m}
    (hu : u ∈ validPosSet η) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMat σ η u)⁻¹‖ ≤ 8 / neuronGap η u := by
  have hgap := neuronGap_pos_of_mem_validPosSet hη hu
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMat σ η u)⁻¹ v =
      WithLp.toLp 2 ((hessianMat σ η u)⁻¹ *ᵥ v.ofLp) from by
    simpa using Matrix.toEuclideanCLM_toLp (hessianMat σ η u)⁻¹ v.ofLp]
  exact norm_hessianMat_inv_mulVec_le hσ hη hu v

/-- $\ell^2$ operator norm bound $\|H_\eta(u)^{-1}\| \le 8 / \Delta_\eta(u)$. -/
theorem opNorm_hessianMat_inv_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) :
    open scoped Matrix.Norms.L2Operator in ‖(hessianMat σ η u)⁻¹‖ ≤ 8 / neuronGap η u := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact opNorm_toEuclideanCLM_hessianMat_inv_le hσ hη hu

/-! ## 4. Unique Global Minimizer $a_\eta^*(u)$ -/

/-- Normal equation $H_\eta(u) a_\eta^*(u) = b_\eta(u)$ (`main.tex:649,712`). -/
theorem hessianMat_mulVec_aStar {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) (fStar : ℝ → ℝ) :
    hessianMat σ η u *ᵥ (aStar σ η fStar u).ofLp = (corrVec σ η fStar u).ofLp := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (hessianMat σ η u)).mp (isUnit_hessianMat hσ hη hu)
  rw [aStar_apply_vec]
  change hessianMat σ η u *ᵥ ((hessianMat σ η u)⁻¹ *ᵥ (corrVec σ η fStar u).ofLp) =
    (corrVec σ η fStar u).ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Bound $\|a_\eta^*(u)\|_2 \le \frac{8}{\Delta_\eta(u)} \|b_\eta(u)\|_2$. -/
theorem norm_aStar_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) (fStar : ℝ → ℝ) :
    ‖aStar σ η fStar u‖ ≤ (8 / neuronGap η u) * ‖corrVec σ η fStar u‖ := by
  rw [aStar_apply_vec]; exact norm_hessianMat_inv_mulVec_le hσ hη hu (corrVec σ η fStar u)

private lemma intervalIntegrable_fStar_mul_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {fStar : ℝ → ℝ} (hint : IntervalIntegrable fStar volume 0 1) (η c : ℝ) :
    IntervalIntegrable (fun x ↦ fStar x * sigmaEta σ η (x - c)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint ⊢
  exact (Integrable.bdd_mul hint (aesm_sigmaEta_sub hσ η c _)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using sigmaEta_abs_le_one hσ η (x - c))).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Exact quadratic expansion of $L_\eta(a, u)$ around $a_\eta^*(u)$ (`main.tex:383,649`). -/
theorem loss_eq_loss_aStar_add {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 ≤ η) {u : PosVec m} (hu : u ∈ validPosSet η) {fStar : ℝ → ℝ}
    (hint : IntervalIntegrable fStar volume 0 1)
    (hint2 : IntervalIntegrable (fun x ↦ fStar x ^ 2) volume 0 1) (a : WeightVec m) :
    loss σ η fStar a u =
      loss σ η fStar (aStar σ η fStar u) u +
        (1 / 2 : ℝ) * ((a - aStar σ η fStar u).ofLp ⬝ᵥ
          (hessianMat σ η u *ᵥ (a - aStar σ η fStar u).ofLp)) := by
  set aS := aStar σ η fStar u; set d := a - aS
  let φ : ℝ → Fin (m + 1) → ℝ := fun x k ↦ sigmaEta σ η (x - extPos η u k.castSucc)
  let gS : ℝ → ℝ := fun x ↦ ∑ k : Fin (m + 1), aS k * φ x k
  let gd : ℝ → ℝ := fun x ↦ ∑ k : Fin (m + 1), d k * φ x k
  have hint_prod : ∀ w : WeightVec m,
      IntervalIntegrable (fun x ↦ fStar x * ∑ k : Fin (m + 1), w k * φ x k) volume 0 1 :=
    fun w ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (Integrable.bdd_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint)
      (aesm_linComb hσ η u w _) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_linComb_le hσ η u w x)).congr
      (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hint_g2 : ∀ w₁ w₂ : WeightVec m, IntervalIntegrable
      (fun x ↦ (∑ k : Fin (m + 1), w₁ k * φ x k) * (∑ k : Fin (m + 1), w₂ k * φ x k))
      volume 0 1 := fun w₁ w₂ ↦ intervalIntegrable_iff.mpr <|
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((aesm_linComb hσ η u w₁ _).mul (aesm_linComb hσ η u w₂ _))
      ((∑ k, |w₁ k|) * (∑ k, |w₂ k|)) <| Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_linComb_le hσ η u w₁ x) (abs_linComb_le hσ η u w₂ x)
          (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hint_res : IntervalIntegrable (fun x ↦ (fStar x - gS x) ^ 2) volume 0 1 :=
    (show (fun x ↦ (fStar x - gS x) ^ 2) = fun x ↦ fStar x ^ 2 - 2 * (fStar x * gS x) +
      gS x * gS x from by ext x; ring) ▸ (hint2.sub ((hint_prod aS).const_mul 2)).add
        (hint_g2 aS aS)
  have hint_cross : IntervalIntegrable (fun x ↦ (fStar x - gS x) * gd x) volume 0 1 :=
    (show (fun x ↦ (fStar x - gS x) * gd x) = fun x ↦ fStar x * gd x - gS x * gd x from by
      ext x; ring) ▸ (hint_prod d).sub (hint_g2 aS d)
  have hloss_eval : ∀ w : WeightVec m, loss σ η fStar w u =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (fStar x - ∑ k : Fin (m + 1), w k * φ x k) ^ 2 :=
    fun w ↦ by
    rw [loss_apply, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [evalNet_eq_sum_extPos_of_mem_Ioc hσ hη w u hx]
  have hsum_a : ∀ x, ∑ k : Fin (m + 1), a k * φ x k = gS x + gd x := fun x ↦ by
    dsimp only [gS, gd, d]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [PiLp.sub_apply]; ring
  have hexpand : ∫ x in (0 : ℝ)..1, (fStar x - (gS x + gd x)) ^ 2 =
      (∫ x in (0 : ℝ)..1, (fStar x - gS x) ^ 2) -
        2 * (∫ x in (0 : ℝ)..1, (fStar x - gS x) * gd x) + (∫ x in (0 : ℝ)..1, gd x ^ 2) := by
    rw [show (fun x ↦ (fStar x - (gS x + gd x)) ^ 2) =
        fun x ↦ (fStar x - gS x) ^ 2 - 2 * ((fStar x - gS x) * gd x) + gd x ^ 2 from by ext x; ring,
      intervalIntegral.integral_add (hint_res.sub (hint_cross.const_mul 2))
        (by simpa [sq] using hint_g2 d d),
      intervalIntegral.integral_sub hint_res (hint_cross.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hcross_zero : ∫ x in (0 : ℝ)..1, (fStar x - gS x) * gd x = 0 := by
    have hterm_j : ∀ k j : Fin (m + 1),
        IntervalIntegrable (fun x ↦ aS j * (φ x j * φ x k)) volume 0 1 := fun k j ↦
      (intervalIntegrable_sigmaEta_mul hσ η (extPos η u j.castSucc) (extPos η u k.castSucc)
        0 1).const_mul (aS j)
    have hgk_eq : ∀ k : Fin (m + 1),
        (fun x ↦ gS x * φ x k) = fun x ↦ ∑ j : Fin (m + 1), aS j * (φ x j * φ x k) := fun k ↦ by
      ext x; dsimp only [gS]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_gk : ∀ k : Fin (m + 1), IntervalIntegrable (fun x ↦ gS x * φ x k) volume 0 1 :=
      fun k ↦ hgk_eq k ▸ intervalIntegrable_fun_sum Finset.univ fun j _ ↦ hterm_j k j
    rw [show (fun x ↦ (fStar x - gS x) * gd x) =
        fun x ↦ ∑ k : Fin (m + 1), d k * (fStar x * φ x k - gS x * φ x k) from by
      ext x; dsimp only [gd]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      intervalIntegral_finset_sum Finset.univ fun k _ ↦
        ((intervalIntegrable_fStar_mul_sigmaEta hσ hint η
          (extPos η u k.castSucc)).sub (hint_gk k)).const_mul (d k)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hg_k : ∫ x in (0 : ℝ)..1, gS x * φ x k = (hessianMat σ η u *ᵥ aS.ofLp) k := by
      rw [hgk_eq k, intervalIntegral_finset_sum Finset.univ fun j _ ↦ hterm_j k j]
      simp only [Matrix.mulVec, dotProduct, hessianMat_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [intervalIntegral.integral_const_mul, mul_comm (aS j)]; simp only [φ, mul_comm]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (intervalIntegrable_fStar_mul_sigmaEta hσ hint η _) (hint_gk k), hg_k, ← corrVec_apply,
      congrFun (hessianMat_mulVec_aStar hσ hη hu fStar) k, sub_self, mul_zero]
  rw [hloss_eval a, hloss_eval aS]; simp_rw [hsum_a]
  rw [hexpand, hcross_zero, (dotProduct_hessianMat_mulVec_eq_integral hσ η u d.ofLp).symm]; ring

/-- Global minimality: $L_\eta(a_\eta^*(u), u) \le L_\eta(a, u)$ (`main.tex:383,625`). -/
theorem loss_aStar_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    {u : PosVec m} (hu : u ∈ validPosSet η) {fStar : ℝ → ℝ}
    (hint : IntervalIntegrable fStar volume 0 1)
    (hint2 : IntervalIntegrable (fun x ↦ fStar x ^ 2) volume 0 1) (a : WeightVec m) :
    loss σ η fStar (aStar σ η fStar u) u ≤ loss σ η fStar a u := by
  rw [loss_eq_loss_aStar_add hσ hη hu hint hint2 a]
  have hge := dotProduct_hessianMat_mulVec_ge hσ hη hu (a - aStar σ η fStar u).ofLp
  have hgap := neuronGap_pos_of_mem_validPosSet hη hu
  have hnn : 0 ≤ ∑ i : Fin (m + 1), ((a - aStar σ η fStar u).ofLp i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [le_trans (by positivity) hge]

/-- Strict uniqueness of $a_\eta^*(u)$ (`\label{prop:unicity-minimizer}`, `main.tex:383`). -/
theorem loss_aStar_lt {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    {u : PosVec m} (hu : u ∈ validPosSet η) {fStar : ℝ → ℝ}
    (hint : IntervalIntegrable fStar volume 0 1)
    (hint2 : IntervalIntegrable (fun x ↦ fStar x ^ 2) volume 0 1) {a : WeightVec m}
    (ha : a ≠ aStar σ η fStar u) :
    loss σ η fStar (aStar σ η fStar u) u < loss σ η fStar a u := by
  rw [loss_eq_loss_aStar_add hσ hη hu hint hint2 a]
  have hne : (a - aStar σ η fStar u).ofLp ≠ 0 := fun hzero ↦
    ha (sub_eq_zero.mp (WithLp.ofLp_injective 2 (by simpa using hzero)))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hsum : 0 < ∑ j : Fin (m + 1), ((a - aStar σ η fStar u).ofLp j) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hgap : 0 < neuronGap η u / 8 :=
    div_pos (neuronGap_pos_of_mem_validPosSet hη hu) (by norm_num)
  linarith [lt_trans (mul_pos hgap hsum) (dotProduct_hessianMat_mulVec_gt hσ hη hu hne)]

end Papers.arxiv_2304_09576

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02223.Recourse

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Measurable Primal and Dual Optimal LP Selectors and $L^2$ Moment Bounds

Constructs Borel-measurable optimal primal and dual selectors for the second-stage recourse linear
program under complete recourse and dual feasibility, together with $L^2$ integrability guarantees
used in the persistency and exact distributionally-robust semidefinite bounds of He and Mak
(`arXiv:2306.02223v1`).

## Main declarations

- `exists_measurable_primal_selector`: Borel-measurable linearly-bounded primal optimal selector
  `y_sel : EuclideanSpace ℝ n → (m → ℝ)`.
- `exists_measurable_dual_selector_id`: Borel-measurable dual optimal selector
  `w_sel : EuclideanSpace ℝ n → (n → ℝ)` attaining `recourseValue A b z`.
- `exists_measurable_dual_selector`: Borel-measurable dual optimal selector attaining
  `recourseValue A b (projVec V z)`.
- `memLp_two_of_measurable_norm_le_mul`, `memLp_two_of_measurable_norm_le`: $L^2$ transfer
  lemmas for linearly-bounded and uniformly-bounded measurable maps of $L^2$ random vectors.

## Source correspondence

Supports the proof of Proposition `\label{prop:persistency}` and Lemma `\label{lm:relax}` of
`main.tex` (`arXiv:2306.02223v1`).
-/

@[expose] public section

open scoped Matrix NNReal
open MeasureTheory

namespace Papers.arxiv_2306_02223

section MeasurableSelectors

private lemma exists_measurable_piecewise_of_list {ι α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (y₀ : β)
    (L : List ι) (E : ι → Set α) (f : ι → α → β)
    (hE : ∀ i ∈ L, MeasurableSet (E i))
    (hf : ∀ i ∈ L, Measurable (f i)) :
    ∃ g : α → β, Measurable g ∧
      ∀ x : α, (∃ i ∈ L, x ∈ E i) → ∃ i ∈ L, x ∈ E i ∧ g x = f i x := by
  classical
  induction L with
  | nil => exact ⟨fun _ ↦ y₀, measurable_const, fun _ ⟨_, hi, _⟩ ↦ by simp at hi⟩
  | cons i rest ih =>
    obtain ⟨g_rest, hg_rest, h_rest⟩ := ih
      (fun j hj ↦ hE j (List.mem_cons_of_mem i hj))
      (fun j hj ↦ hf j (List.mem_cons_of_mem i hj))
    refine ⟨(E i).piecewise (f i) g_rest,
      Measurable.piecewise (hE i List.mem_cons_self) (hf i List.mem_cons_self) hg_rest, ?_⟩
    intro x hx
    by_cases hxi : x ∈ E i
    · exact ⟨i, List.mem_cons_self, hxi, Set.piecewise_eq_of_mem _ _ _ hxi⟩
    · have hx_rest : ∃ j ∈ rest, x ∈ E j := by
        rcases hx with ⟨j, hj, hxj⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact absurd hxj hxi
        · exact ⟨j, hj', hxj⟩
      obtain ⟨j, hj, hxj, heq⟩ := h_rest x hx_rest
      exact ⟨j, List.mem_cons_of_mem i hj, hxj,
        (Set.piecewise_eq_of_notMem _ _ _ hxi).trans heq⟩

private noncomputable def activeRowLinearMap {m n : Type*} [Fintype m]
    (A : Matrix n m ℝ) (K' : Submodule ℝ (m → ℝ)) (S : Finset n) : K' →ₗ[ℝ] (S → ℝ) where
  toFun u i := (A *ᵥ u.1) i.1
  map_add' u v := funext fun i ↦ by simp [Matrix.mulVec_add]
  map_smul' r u := funext fun i ↦ by simp [Matrix.mulVec_smul]

private noncomputable def restrictCoordsLinearMap {n : Type*} (S : Finset n) :
    EuclideanSpace ℝ n →ₗ[ℝ] (S → ℝ) where
  toFun z i := z.ofLp i.1
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

private noncomputable def primalCandidateLinearMap {m n : Type*} [Fintype m]
    (A : Matrix n m ℝ) (K' : Submodule ℝ (m → ℝ)) (S : Finset n) :
    EuclideanSpace ℝ n →ₗ[ℝ] (m → ℝ) :=
  if LinearMap.ker (activeRowLinearMap A K' S) = ⊥ then
    K'.subtype ∘ₗ (activeRowLinearMap A K' S).leftInverse ∘ₗ restrictCoordsLinearMap S
  else 0

private lemma exists_strict_superset_active_primal_opt {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {K' : Submodule ℝ (m → ℝ)}
    (hcompl : IsCompl (LinearMap.ker A.mulVecLin) K')
    {z : EuclideanSpace ℝ n} {y : m → ℝ} {w₀ : n → ℝ}
    (hyK' : y ∈ K') (hy_feas : y ∈ recoursePrimalFeasible A z)
    (hw₀ : w₀ ∈ dualPolyhedron A b)
    (hy_val : recoursePrimalObj b y = recourseValue A b z)
    (hw₀_val : recourseDualObj z w₀ = recourseValue A b z)
    (hker : LinearMap.ker (activeRowLinearMap A K'
      (Finset.univ.filter (fun i : n ↦ (A *ᵥ y) i = z.ofLp i))) ≠ ⊥) :
    ∃ y' ∈ K', y' ∈ recoursePrimalFeasible A z ∧
      recoursePrimalObj b y' = recourseValue A b z ∧
      (Finset.univ.filter (fun i : n ↦ (A *ᵥ y) i = z.ofLp i)) ⊂
        (Finset.univ.filter (fun i : n ↦ (A *ᵥ y') i = z.ofLp i)) := by
  classical
  let S := Finset.univ.filter (fun i : n ↦ (A *ᵥ y) i = z.ofLp i)
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hu_not_ker : u.1 ∉ LinearMap.ker A.mulVecLin := fun huK ↦ by
    have hbot : u.1 ∈ LinearMap.ker A.mulVecLin ⊓ K' := ⟨huK, u.2⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hu_ne (Subtype.ext hbot)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, (A *ᵥ u.1) i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_not_ker (LinearMap.mem_ker.mpr (funext hall))
  let d : m → ℝ := if (A *ᵥ u.1) i₀ < 0 then u.1 else -u.1
  have hdK' : d ∈ K' := by
    dsimp only [d]; split_ifs
    · exact u.2
    · exact K'.neg_mem u.2
  have hAd_S : ∀ i ∈ S, (A *ᵥ d) i = 0 := fun i hi ↦ by
    have hui : (A *ᵥ u.1) i = 0 := congrFun (LinearMap.mem_ker.mp hu_ker) ⟨i, hi⟩
    dsimp only [d]; split_ifs <;> simp [Matrix.mulVec_neg, hui]
  have hAd_i₀ : (A *ᵥ d) i₀ < 0 := by
    dsimp only [d]; split_ifs with hlt
    · exact hlt
    · rw [Matrix.mulVec_neg, Pi.neg_apply, neg_lt_zero]
      exact lt_of_le_of_ne (not_lt.mp hlt) hi₀.symm
  have hcs : ∀ i : n, ((A *ᵥ y) i - z.ofLp i) * w₀ i = 0 :=
    (LinearProgramming.unrestrictedIneq_complementary_slackness_iff hy_feas hw₀).mp
      (by rw [← recoursePrimalObj_apply, hy_val, ← hw₀_val, recourseDualObj_apply,
        dotProduct_comm])
  have hbd : b ⬝ᵥ d = 0 := by
    rw [← hw₀.transpose_mulVec_eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      dotProduct_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hiS : i ∈ S
    · rw [hAd_S i hiS, zero_mul]
    · have hne : (A *ᵥ y) i - z.ofLp i ≠ 0 :=
        sub_ne_zero.mpr fun h0 ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      rw [(mul_eq_zero.mp (hcs i)).resolve_left hne, mul_zero]
  let Ineg : Finset n := Finset.univ.filter (fun i : n ↦ (A *ᵥ d) i < 0)
  have hIneg_ne : Ineg.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hAd_i₀⟩⟩
  let r : n → ℝ := fun i ↦ ((A *ᵥ y) i - z.ofLp i) / (-(A *ᵥ d) i)
  have hr_pos : ∀ i ∈ Ineg, 0 < r i := fun i hi ↦ by
    have hdi : (A *ᵥ d) i < 0 := (Finset.mem_filter.mp hi).2
    have hi_not_S : i ∉ S := fun hiS ↦ (ne_of_lt hdi) (hAd_S i hiS)
    exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hy_feas.le_mulVec i)
      fun h0 ↦ hi_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0.symm⟩))) (neg_pos.mpr hdi)
  let t : ℝ := Ineg.inf' hIneg_ne r
  have ht_pos : 0 < t := (Finset.lt_inf'_iff hIneg_ne).mpr hr_pos
  obtain ⟨i_star, hi_star_mem, hi_star_eq⟩ := Finset.exists_mem_eq_inf' hIneg_ne r
  let y' : m → ℝ := y + t • d
  refine ⟨y', K'.add_mem hyK' (K'.smul_mem t hdK'), fun i ↦ ?_, ?_, ?_⟩
  · have hrow : (A *ᵥ y') i = (A *ᵥ y) i + t * (A *ᵥ d) i := by
      simp [y', Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hrow]
    by_cases hdi : (A *ᵥ d) i < 0
    · have hmul : t * (-(A *ᵥ d) i) ≤ (A *ᵥ y) i - z.ofLp i :=
        (le_div_iff₀ (neg_pos.mpr hdi)).mp
          (Finset.inf'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩))
      linarith
    · linarith [hy_feas.le_mulVec i, mul_nonneg ht_pos.le (not_lt.mp hdi)]
  · rw [recoursePrimalObj_apply, show y' = y + t • d from rfl, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hbd, mul_zero, add_zero, ← recoursePrimalObj_apply, hy_val]
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, fun heq ↦ ?_⟩
    · have hi_eq : (A *ᵥ y) i = z.ofLp i := (Finset.mem_filter.mp hi).2
      simp [y', Matrix.mulVec_add, Matrix.mulVec_smul, hi_eq, hAd_S i hi]
    · have hi_star_neg : (A *ᵥ d) i_star < 0 := (Finset.mem_filter.mp hi_star_mem).2
      have hi_star_in : i_star ∈ Finset.univ.filter (fun i : n ↦ (A *ᵥ y') i = z.ofLp i) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i_star, ?_⟩
        have hrow : (A *ᵥ y') i_star = (A *ᵥ y) i_star + t * (A *ᵥ d) i_star := by
          simp [y', Matrix.mulVec_add, Matrix.mulVec_smul]
        have ht_eq : t = r i_star := hi_star_eq
        have hneg_ne : -(A *ᵥ d) i_star ≠ 0 := ne_of_gt (neg_pos.mpr hi_star_neg)
        rw [hrow, ht_eq]
        dsimp only [r]
        have hdiv : ((A *ᵥ y) i_star - z.ofLp i_star) / (-(A *ᵥ d) i_star) *
            (A *ᵥ d) i_star = -((A *ᵥ y) i_star - z.ofLp i_star) := by
          calc
            ((A *ᵥ y) i_star - z.ofLp i_star) / (-(A *ᵥ d) i_star) * (A *ᵥ d) i_star
                = -(((A *ᵥ y) i_star - z.ofLp i_star) / (-(A *ᵥ d) i_star) *
                    (-(A *ᵥ d) i_star)) := by ring
            _ = -((A *ᵥ y) i_star - z.ofLp i_star) := by rw [div_mul_cancel₀ _ hneg_ne]
        linarith
      rw [← heq] at hi_star_in
      exact (ne_of_lt hi_star_neg) (hAd_S i_star hi_star_in)

private lemma exists_active_inj_primal_opt {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    {K' : Submodule ℝ (m → ℝ)} (hcompl : IsCompl (LinearMap.ker A.mulVecLin) K')
    (z : EuclideanSpace ℝ n) :
    ∃ (S : Finset n) (y : m → ℝ),
      LinearMap.ker (activeRowLinearMap A K' S) = ⊥ ∧ y ∈ K' ∧
      y ∈ recoursePrimalFeasible A z ∧ recoursePrimalObj b y = recourseValue A b z ∧
      ∀ i ∈ S, (A *ᵥ y) i = z.ofLp i := by
  classical
  obtain ⟨y₀, w₀, hy₀, hw₀, hy₀_val, hw₀_val⟩ := exists_primal_dual_optimal_recourse hcr hd z
  let K := LinearMap.ker A.mulVecLin
  let y₁ : m → ℝ := K'.projection K hcompl.symm y₀
  have hdiff_ker : y₀ - y₁ ∈ K := by
    have hsum := Submodule.projection_add_projection_eq_self hcompl y₀
    rw [show y₀ - y₁ = K.projection K' hcompl y₀ from sub_eq_of_eq_add hsum.symm]
    exact Submodule.projection_apply_mem hcompl y₀
  have hAy_diff : A *ᵥ (y₀ - y₁) = 0 := LinearMap.mem_ker.mp hdiff_ker
  have hAy₁ : A *ᵥ y₁ = A *ᵥ y₀ := by
    have h0 := hAy_diff; rw [Matrix.mulVec_sub, sub_eq_zero] at h0; exact h0.symm
  have hy₁_feas : y₁ ∈ recoursePrimalFeasible A z := fun i ↦ by rw [hAy₁]; exact hy₀.le_mulVec i
  have hy₁_val : recoursePrimalObj b y₁ = recourseValue A b z := by
    have hb_diff : b ⬝ᵥ (y₀ - y₁) = 0 := by
      rw [← hw₀.transpose_mulVec_eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        dotProduct_comm, hAy_diff, zero_dotProduct]
    rw [recoursePrimalObj_apply, ← hy₀_val, recoursePrimalObj_apply]
    linarith [show b ⬝ᵥ (y₀ - y₁) = b ⬝ᵥ y₀ - b ⬝ᵥ y₁ from dotProduct_sub b y₀ y₁]
  suffices hrec : ∀ k : ℕ, ∀ y : m → ℝ,
      Fintype.card n - (Finset.univ.filter (fun i : n ↦ (A *ᵥ y) i = z.ofLp i)).card = k →
      y ∈ K' → y ∈ recoursePrimalFeasible A z → recoursePrimalObj b y = recourseValue A b z →
      ∃ (S : Finset n) (y' : m → ℝ),
        LinearMap.ker (activeRowLinearMap A K' S) = ⊥ ∧ y' ∈ K' ∧
        y' ∈ recoursePrimalFeasible A z ∧ recoursePrimalObj b y' = recourseValue A b z ∧
        ∀ i ∈ S, (A *ᵥ y') i = z.ofLp i from
    hrec _ y₁ rfl (Submodule.projection_apply_mem hcompl.symm y₀) hy₁_feas hy₁_val
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y hk hyK' hy_feas hy_val
    let S := Finset.univ.filter (fun i : n ↦ (A *ᵥ y) i = z.ofLp i)
    by_cases hker : LinearMap.ker (activeRowLinearMap A K' S) = ⊥
    · exact ⟨S, y, hker, hyK', hy_feas, hy_val, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
    · obtain ⟨y', hy'K', hy'_feas, hy'_val, hSS'⟩ :=
        exists_strict_superset_active_primal_opt hcompl hyK' hy_feas hw₀ hy_val hw₀_val hker
      let S' := Finset.univ.filter (fun i : n ↦ (A *ᵥ y') i = z.ofLp i)
      have hlt : S.card < S'.card := Finset.card_lt_card hSS'
      have hle : S'.card ≤ Fintype.card n := Finset.card_le_univ S'
      have hk_S : Fintype.card n - S.card = k := hk
      exact ih (Fintype.card n - S'.card) (by omega) y' rfl hy'K' hy'_feas hy'_val

/-- Under complete recourse and dual feasibility, there exists a Borel-measurable,
linearly-bounded primal optimal selector `y_sel : EuclideanSpace ℝ n → (m → ℝ)`. -/
theorem exists_measurable_primal_selector {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) :
    ∃ (y_sel : EuclideanSpace ℝ n → (m → ℝ)) (C : ℝ),
      0 ≤ C ∧ Measurable y_sel ∧
      (∀ z, y_sel z ∈ recoursePrimalFeasible A z ∧
        recoursePrimalObj b (y_sel z) = recourseValue A b z) ∧
      (∀ z, ‖y_sel z‖ ≤ C * ‖z‖) := by
  classical
  let K := LinearMap.ker A.mulVecLin
  obtain ⟨K', hcompl⟩ := Submodule.exists_isCompl K
  let T : Finset n → EuclideanSpace ℝ n →ₗ[ℝ] (m → ℝ) := primalCandidateLinearMap A K'
  let E : Finset n → Set (EuclideanSpace ℝ n) := fun S ↦
    {z | T S z ∈ recoursePrimalFeasible A z ∧ recoursePrimalObj b (T S z) = recourseValue A b z}
  have hT_cont : ∀ S : Finset n, Continuous (T S) := fun S ↦
    (T S).continuous_of_finiteDimensional
  have hE_meas : ∀ S : Finset n, MeasurableSet (E S) := fun S ↦ by
    have hfeas : IsClosed {z : EuclideanSpace ℝ n | T S z ∈ recoursePrimalFeasible A z} := by
      have heq : {z : EuclideanSpace ℝ n | T S z ∈ recoursePrimalFeasible A z} =
          ⋂ i : n, {z : EuclideanSpace ℝ n | z.ofLp i ≤ (A *ᵥ T S z) i} := by
        ext z
        simp [mem_recoursePrimalFeasible_iff,
          LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_le ?_ ?_
      · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
      · have hmul : Continuous (fun z : EuclideanSpace ℝ n ↦ A *ᵥ T S z) := by
          refine continuous_pi fun j ↦ ?_
          simp only [Matrix.mulVec, dotProduct]
          have hTS := hT_cont S
          fun_prop
        exact (continuous_apply i).comp hmul
    have hobj : IsClosed {z : EuclideanSpace ℝ n |
        recoursePrimalObj b (T S z) = recourseValue A b z} := by
      have hcont : Continuous (fun z : EuclideanSpace ℝ n ↦ recoursePrimalObj b (T S z)) := by
        simp only [recoursePrimalObj_apply, dotProduct]
        have hTS := hT_cont S
        fun_prop
      exact isClosed_eq hcont (continuous_recourseValue hcr hd)
    exact (hfeas.inter hobj).measurableSet
  have hcov : ∀ z : EuclideanSpace ℝ n,
      ∃ S ∈ (Finset.univ : Finset (Finset n)).toList, z ∈ E S := by
    intro z
    obtain ⟨S, y, hker, hyK', hy_feas, hy_val, hact⟩ :=
      exists_active_inj_primal_opt hcr hd hcompl z
    have hTz : T S z = y := by
      dsimp only [T, primalCandidateLinearMap]
      simp only [hker, ↓reduceIte]
      have harg : restrictCoordsLinearMap S z = activeRowLinearMap A K' S ⟨y, hyK'⟩ := by
        ext i; exact (hact i.1 i.2).symm
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, harg,
        LinearMap.leftInverse_apply_of_inj hker]
    exact ⟨S, Finset.mem_toList.mpr (Finset.mem_univ S),
      by simpa [E, hTz] using ⟨hy_feas, hy_val⟩⟩
  obtain ⟨y_sel, hy_meas, hy_prop⟩ := exists_measurable_piecewise_of_list (0 : m → ℝ)
    (Finset.univ : Finset (Finset n)).toList E (fun S z ↦ T S z)
    (fun S _ ↦ hE_meas S) (fun S _ ↦ (hT_cont S).measurable)
  let C : ℝ := ∑ S : Finset n, ‖(T S).toContinuousLinearMap‖
  refine ⟨y_sel, C, Finset.sum_nonneg fun S _ ↦ norm_nonneg _, hy_meas, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨S, _, hzS, heq⟩ := hy_prop z (hcov z); rw [heq]; exact hzS
  · obtain ⟨S, _, _, heq⟩ := hy_prop z (hcov z)
    rw [heq]
    have hTS : ‖T S z‖ ≤ ‖(T S).toContinuousLinearMap‖ * ‖z‖ :=
      (T S).toContinuousLinearMap.le_opNorm z
    have hCle : ‖(T S).toContinuousLinearMap‖ ≤ C :=
      Finset.single_le_sum (f := fun S' : Finset n ↦ ‖(T S').toContinuousLinearMap‖)
        (fun S' _ ↦ norm_nonneg _) (Finset.mem_univ S)
    exact hTS.trans (mul_le_mul_of_nonneg_right hCle (norm_nonneg z))

private noncomputable def supportColLinearMap {m n : Type*}
    (A : Matrix n m ℝ) (S : Finset n) : (S → ℝ) →ₗ[ℝ] (m → ℝ) where
  toFun u j := ∑ i : S, A i.1 j * u i
  map_add' u v := funext fun j ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r u := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def dualCandidateVec {m n : Type*}
    (A : Matrix n m ℝ) (b : m → ℝ) (S : Finset n) : n → ℝ := by
  classical
  exact if LinearMap.ker (supportColLinearMap A S) = ⊥ then
    fun i ↦ if hi : i ∈ S then (supportColLinearMap A S).leftInverse b ⟨i, hi⟩ else 0
  else 0

private lemma exists_extreme_dual_opt {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (z : EuclideanSpace ℝ n) :
    ∃ w ∈ (dualPolyhedron A b).extremePoints ℝ,
      recourseDualObj z w = recourseValue A b z := by
  let l : (n → ℝ) →L[ℝ] ℝ :=
    ∑ i : n, (z.ofLp i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i
  have hl_apply : ∀ w : n → ℝ, l w = recourseDualObj z w := fun w ↦ by
    simp [l, recourseDualObj_apply, dotProduct, mul_comm]
  have hcomp := isCompact_dualPolyhedron hcr b
  obtain ⟨w₀, hw₀, hw₀_max⟩ := hcomp.exists_isMaxOn hd l.continuous.continuousOn
  let F : Set (n → ℝ) := {w ∈ dualPolyhedron A b | ∀ w' ∈ dualPolyhedron A b, l w' ≤ l w}
  have hF_exp : IsExposed ℝ (dualPolyhedron A b) F := fun _ ↦ ⟨l, rfl⟩
  obtain ⟨w, hwF, hw_extF⟩ := (hF_exp.isCompact hcomp).extremePoints_nonempty ⟨w₀, hw₀, hw₀_max⟩
  refine ⟨w, hF_exp.isExtreme.extremePoints_subset_extremePoints ⟨hwF, hw_extF⟩,
    le_antisymm (recourseDualObj_le_recourseValue hcr hwF.1) ?_⟩
  refine csSup_le (hd.image _) ?_
  rintro _ ⟨w', hw', rfl⟩
  simpa only [hl_apply] using hwF.2 w' hw'

private lemma ker_supportColLinearMap_eq_bot {m n : Type*} [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {w : n → ℝ}
    (hw : w ∈ (dualPolyhedron A b).extremePoints ℝ) :
    LinearMap.ker (supportColLinearMap A (Finset.univ.filter (fun i : n ↦ w i ≠ 0))) = ⊥ := by
  classical
  let S : Finset n := Finset.univ.filter (fun i : n ↦ w i ≠ 0)
  rw [Submodule.eq_bot_iff]
  intro u hu
  ext ⟨i₀, hi₀S⟩
  by_contra hui₀
  have hSne : S.Nonempty := ⟨i₀, hi₀S⟩
  let d : n → ℝ := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0
  have hAd : Aᵀ *ᵥ d = 0 := by
    ext j
    have hj := congrFun (LinearMap.mem_ker.mp hu) j
    simp only [supportColLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
    have hsub : (∑ i : S, A i.1 j * u i) = ∑ i ∈ S, A i j * d i := by
      rw [Finset.sum_subtype S (p := fun k : n ↦ k ∈ S) (fun _ ↦ Iff.rfl)
        (fun k ↦ A k j * d k)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [d, k.2]
    have htot : (∑ i ∈ S, A i j * d i) = ∑ i : n, A i j * d i :=
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi_not ↦ by simp [d, hi_not]
    simpa [Matrix.mulVec, dotProduct, ← htot, ← hsub] using hj
  let t : ℝ := S.inf' hSne (fun i ↦ w i / (|d i| + 1))
  have ht_pos : 0 < t := by
    rw [Finset.lt_inf'_iff hSne]
    intro i hi
    exact div_pos (lt_of_le_of_ne (hw.1.nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2))
      (by positivity)
  have hpert : ∀ s : ℝ, (∀ i ∈ S, |s * d i| ≤ w i) → w + s • d ∈ dualPolyhedron A b := by
    intro s hs
    rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd, smul_zero, add_zero,
        hw.1.transpose_mulVec_eq]
    · by_cases hi : i ∈ S
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [(abs_le.mp (hs i hi)).1]
      · have hwi0 : w i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [d, hi, hwi0]
  have ht_bound : ∀ i ∈ S, |t * d i| ≤ w i := fun i hi ↦ by
    have h1 : t * (|d i| + 1) ≤ w i := (le_div_iff₀ (by positivity)).mp (Finset.inf'_le _ hi)
    rw [abs_mul, abs_of_pos ht_pos]
    nlinarith
  have hplus : w + t • d ∈ dualPolyhedron A b := hpert t ht_bound
  have hminus : w - t • d ∈ dualPolyhedron A b := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hpert (-t) fun i hi ↦ by simpa [neg_mul] using ht_bound i hi
  have hseg : w ∈ openSegment ℝ (w + t • d) (w - t • d) :=
    ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, funext fun i ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hi₀S' : i₀ ∈ S := hi₀S
  have heq := congrFun (hw.2 hplus hminus hseg) i₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left, mul_eq_zero, d, hi₀S',
    ↓reduceDIte] at heq
  exact hui₀ (heq.resolve_left ht_pos.ne')

private lemma eq_dualCandidateVec_of_mem_extremePoints {m n : Type*} [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {w : n → ℝ}
    (hw : w ∈ (dualPolyhedron A b).extremePoints ℝ) :
    ∃ S : Finset n, w = dualCandidateVec A b S := by
  classical
  let S : Finset n := Finset.univ.filter (fun i : n ↦ w i ≠ 0)
  have hker : LinearMap.ker (supportColLinearMap A S) = ⊥ :=
    ker_supportColLinearMap_eq_bot hw
  refine ⟨S, ?_⟩
  dsimp only [dualCandidateVec]
  simp only [hker, ↓reduceIte]
  ext i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceDIte]
    have hsupp : supportColLinearMap A S (fun k : S ↦ w k.1) = b := by
      ext j
      have hj := congrFun hw.1.transpose_mulVec_eq j
      have hsub : (∑ k : S, A k.1 j * w k.1) = ∑ k ∈ S, A k j * w k :=
        (Finset.sum_subtype S (p := fun k : n ↦ k ∈ S) (fun _ ↦ Iff.rfl)
          (fun k ↦ A k j * w k)).symm
      have htot : (∑ k ∈ S, A k j * w k) = ∑ k : n, A k j * w k :=
        Finset.sum_subset (Finset.subset_univ S) fun k _ hk_not ↦ by
          have hwk0 : w k = 0 := by
            by_contra hne; exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          simp [hwk0]
      simpa [supportColLinearMap, Matrix.mulVec, dotProduct, ← htot, ← hsub] using hj
    have hinv := LinearMap.leftInverse_apply_of_inj hker (fun k : S ↦ w k.1)
    rw [hsupp] at hinv
    exact (congrFun hinv ⟨i, hi⟩).symm
  · have hwi0 : w i = 0 := by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hi, hwi0]

/-- Under complete recourse and dual feasibility, there exists a Borel-measurable dual optimal
selector `w_sel : EuclideanSpace ℝ n → (n → ℝ)`. -/
theorem exists_measurable_dual_selector_id {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) :
    ∃ w_sel : EuclideanSpace ℝ n → (n → ℝ),
      Measurable w_sel ∧
      ∀ z, w_sel z ∈ dualPolyhedron A b ∧
        recourseDualObj z (w_sel z) = recourseValue A b z := by
  classical
  let wCand : Finset n → n → ℝ := dualCandidateVec A b
  let E : Finset n → Set (EuclideanSpace ℝ n) := fun S ↦
    {z | wCand S ∈ dualPolyhedron A b ∧
      recourseDualObj z (wCand S) = recourseValue A b z}
  have hE_meas : ∀ S : Finset n, MeasurableSet (E S) := fun S ↦ by
    have hconst : MeasurableSet {z : EuclideanSpace ℝ n | wCand S ∈ dualPolyhedron A b} := by
      by_cases hmem : wCand S ∈ dualPolyhedron A b <;> simp [hmem]
    have hobj : IsClosed {z : EuclideanSpace ℝ n |
        recourseDualObj z (wCand S) = recourseValue A b z} := by
      have hcont : Continuous (fun z : EuclideanSpace ℝ n ↦ recourseDualObj z (wCand S)) := by
        simp only [recourseDualObj_apply, dotProduct]
        have hof := PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)
        fun_prop
      exact isClosed_eq hcont (continuous_recourseValue hcr hd)
    exact hconst.inter hobj.measurableSet
  have hcov : ∀ z : EuclideanSpace ℝ n,
      ∃ S ∈ (Finset.univ : Finset (Finset n)).toList, z ∈ E S := by
    intro z
    obtain ⟨w, hw_ext, hw_val⟩ := exists_extreme_dual_opt hcr hd z
    obtain ⟨S, rfl⟩ := eq_dualCandidateVec_of_mem_extremePoints hw_ext
    exact ⟨S, Finset.mem_toList.mpr (Finset.mem_univ S), hw_ext.1, hw_val⟩
  obtain ⟨w_sel, hw_meas, hw_prop⟩ := exists_measurable_piecewise_of_list (0 : n → ℝ)
    (Finset.univ : Finset (Finset n)).toList E (fun S _ ↦ wCand S)
    (fun S _ ↦ hE_meas S) (fun _ _ ↦ measurable_const)
  refine ⟨w_sel, hw_meas, fun z ↦ ?_⟩
  obtain ⟨S, _, hzS, heq⟩ := hw_prop z (hcov z)
  rw [heq]; exact hzS

/-- Under complete recourse and dual feasibility, for any matrix `V : Matrix n k ℝ` there exists
a Borel-measurable dual optimal selector `w_sel : EuclideanSpace ℝ n → (n → ℝ)` attaining
`recourseValue A b (projVec V z)`. -/
theorem exists_measurable_dual_selector {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype k]
    {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (V : Matrix n k ℝ) :
    ∃ w_sel : EuclideanSpace ℝ n → (n → ℝ),
      Measurable w_sel ∧
      ∀ z, w_sel z ∈ dualPolyhedron A b ∧
        recourseDualObj (projVec V z) (w_sel z) = recourseValue A b (projVec V z) := by
  obtain ⟨w₀, hw₀_meas, hw₀_prop⟩ := exists_measurable_dual_selector_id hcr hd
  let P_lin : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := (V * Vᵀ).toEuclideanLin
  refine ⟨fun z ↦ w₀ (P_lin z), hw₀_meas.comp P_lin.continuous_of_finiteDimensional.measurable,
    fun z ↦ hw₀_prop (P_lin z)⟩

/-- Any Borel-measurable function `f : EuclideanSpace ℝ n → E` with linear norm growth
`‖f z‖ ≤ C * ‖z‖` pushes an `L²` random vector `Z : Ω → EuclideanSpace ℝ n` into `L²`. -/
theorem memLp_two_of_measurable_norm_le_mul {n Ω E : Type*} [Fintype n]
    [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : EuclideanSpace ℝ n → E} (hf_meas : Measurable f)
    {C : ℝ} (hf_bound : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 ℙ) :
    MemLp (fun ω ↦ f (Z ω)) 2 ℙ := by
  have hfZ_meas : AEStronglyMeasurable (fun ω ↦ f (Z ω)) ℙ :=
    hf_meas.comp_aemeasurable hZ.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  refine (hZ.norm.const_mul |C|).mono' hfZ_meas ?_
  filter_upwards with ω
  simpa [norm_norm] using
    (hf_bound (Z ω)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))

/-- Any uniformly bounded Borel-measurable function `f : EuclideanSpace ℝ n → E` composes with
any a.e.-measurable `Z` on a finite measure space into `L²`. -/
theorem memLp_two_of_measurable_norm_le {n Ω E : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : EuclideanSpace ℝ n → E} (hf_meas : Measurable f)
    {R : ℝ} (hf_bound : ∀ z, ‖f z‖ ≤ R)
    {Z : Ω → EuclideanSpace ℝ n} (hZ : AEMeasurable Z ℙ) :
    MemLp (fun ω ↦ f (Z ω)) 2 ℙ := by
  have hfZ_meas : AEStronglyMeasurable (fun ω ↦ f (Z ω)) ℙ :=
    hf_meas.comp_aemeasurable hZ |>.aestronglyMeasurable
  exact MemLp.of_bound hfZ_meas R (Filter.Eventually.of_forall fun ω ↦ hf_bound (Z ω))

end MeasurableSelectors

end Papers.arxiv_2306_02223

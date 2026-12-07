module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471,
   https://arxiv.org/abs/2301.08471v2, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08471.PreparatoryLemmas

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Range-Kernel Complementarity via Generalized Amplitude (`arXiv:2301.08471v2`, Section 2)

Formalization of the main range-kernel complementarity characterization and Section 2 corollaries
from Dimosthenis Drivaliaris and Nikos Yannakakis, *A geometric characterization of range-kernel
complementarity* (`main.tex`, building on
`Papers.arxiv_2301_08471.PreparatoryLemmas`):

1. **Main characterization (`Theorem `, Note 3)**: Banach-space sufficiency without
   uniform convexity `generalizedAmplitude A s < π → A.range.IsTopCompl A.ker` (proved by
   descending the pencil through `X ⧸ A.ker`), counterexample on `(Fin 2 → ℂ, ‖·‖_∞)` and
   disproof when uniform convexity is omitted, and repaired equivalence under
   `[UniformConvexSpace X]`.
2. **Invertible pencil elements (`Remark`, `main.tex:241-247`, Note 5)**: repaired reduction
   when `T(ker A) = ker A` and `IsUnit T`, plus counterexample and disproof when `T(ker A) = ker A`
   is omitted.
3. **Closed-range quasinilpotent operators (`Corollary `, Note 4)**:
   spectral-radius equivalence, `Q = 0` counterexample and disproof, repaired nonzero closed-range
   quasinilpotent theorems (`generalizedAmplitude Q s = π` and `kreinAmplitude Q s = π`) without
   uniform convexity, and an infinite-dimensional witness on `WithLp 2 (ℓ²(ℤ) × ℓ²(ℤ))`.

## Main declarations and source correspondence

From `main.tex`:

* Theorem  (`main.tex:116-121`, Note 3):
  `Papers.arxiv_2301_08471.isTopCompl_range_ker_of_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.isCompl_range_ker_of_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.exists_isTopCompl_range_ker_generalizedAmplitude_eq_pi`,
  `Papers.arxiv_2301_08471.not_theorem_main_without_uniformConvex`,
  `Papers.arxiv_2301_08471.generalizedAmplitude_lt_pi_of_isTopCompl_range_ker`,
  `Papers.arxiv_2301_08471.isTopCompl_range_ker_iff_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.isCompl_range_ker_iff_generalizedAmplitude_lt_pi`.
* Remark (`main.tex:241-247`, Note 5):
  `Papers.arxiv_2301_08471.isUnit_add_of_isUnit`,
  `Papers.arxiv_2301_08471.mem_pencilClass_of_isUnit_of_map_ker`,
  `Papers.arxiv_2301_08471.isTopCompl_range_ker_of_isUnit_of_operatorAngle_lt_pi`,
  `Papers.arxiv_2301_08471.exists_isUnit_operatorAngle_lt_pi_not_isCompl`,
  `Papers.arxiv_2301_08471.not_remark_invertible_without_ker_map`.
* Corollary  and Remark (`main.tex:253-268`, Note 4):
  `Papers.arxiv_2301_08471.spectrum_subset_singleton_zero_iff_tendsto_norm_pow_rpow_zero`,
  `Papers.arxiv_2301_08471.generalizedAmplitude_zero_ne_pi_quasinilpotent`,
  `Papers.arxiv_2301_08471.not_corollary_quasinilpotent_without_ne_zero`,
  `Papers.arxiv_2301_08471.generalizedAmplitude_eq_pi_of_quasinilpotent`,
  `Papers.arxiv_2301_08471.generalizedAmplitude_eq_pi_of_spectrum_subset_zero`,
  `Papers.arxiv_2301_08471.kreinAmplitude_eq_generalizedAmplitude_of_quasinilpotent`,
  `Papers.arxiv_2301_08471.kreinAmplitude_eq_pi_of_quasinilpotent`,
  `Papers.arxiv_2301_08471.lpTwoIntUpperRightShift_quasinilpotent_witness`.
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Metric Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

section MainCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Range-kernel complementarity from generalized amplitude `< π`**: on any complex Banach space
`X` (without assuming uniform convexity), if `A.range` is closed and `generalizedAmplitude A s < π`
for some compatible Lumer--Giles semi-inner product `s`, then `A.range.IsTopCompl A.ker`
(`X = R(A) ⊕ N(A)`).

Proved by descending `(A, T)` to the Banach quotient `X ⧸ A.ker` using `T(ker A) = ker A`, avoiding
restricting `T` to non-invariant `A.range`. -/
theorem isTopCompl_range_ker_of_generalizedAmplitude_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X))
    (hAm : generalizedAmplitude A s < Real.pi) :
    A.range.IsTopCompl A.ker := by
  obtain ⟨T, hT, hφ⟩ := (generalizedAmplitude_lt_pi_iff A s).mp hAm
  obtain ⟨hdisj, hsup_closed⟩ := isClosed_sup_range_ker_of_operatorAngle_lt_pi hs hT hφ hclosed
  obtain ⟨c_est, hc_est, hgap_est⟩ :=
    exists_pos_mul_norm_le_norm_add_of_operatorAngle_lt_pi hs hφ
  obtain ⟨c_cls, hc_cls, hgap_cls⟩ :=
    exists_pos_gap_range_ker_of_operatorAngle_lt_pi hs hT hφ
  obtain ⟨hmap, t₀, ht₀, hu₀⟩ := (mem_pencilClass_iff).mp hT
  have hAker_closed : IsClosed (A.ker : Set X) := A.isClosed_ker
  let Q := X ⧸ A.ker
  let q : X →L[ℂ] Q := A.ker.mkQL
  have hsurj : Function.Surjective q := Submodule.Quotient.mk_surjective A.ker
  have hq_zero : ∀ z : X, q z = 0 ↔ z ∈ A.ker := fun _ ↦ Submodule.Quotient.mk_eq_zero A.ker
  have hq_eq : ∀ a b : X, q a = q b ↔ a - b ∈ A.ker := fun a b ↦ by
    rw [← sub_eq_zero, ← map_sub, hq_zero]
  let A_bar : Q →L[ℂ] Q := A.ker.liftQL (q ∘L A) fun x (hx : A x = 0) ↦ by
    change q (A x) = 0; rw [hx, map_zero]
  let T_bar : Q →L[ℂ] Q := A.ker.liftQL (q ∘L T) fun x hx ↦
    (hq_zero (T x)).mpr (hmap ▸ Submodule.mem_map_of_mem hx)
  have hA_bar_mk : ∀ x : X, A_bar (q x) = q (A x) := fun _ ↦ rfl
  have hT_bar_mk : ∀ x : X, T_bar (q x) = q (T x) := fun _ ↦ rfl
  have hlin : ∀ (t : ℝ) (x : X),
      (A_bar + (t : ℂ) • T_bar) (q x) = q ((A + (t : ℂ) • T) x) := fun t x ↦ by
    simp [hA_bar_mk, hT_bar_mk]
  have hA_bar_ker : A_bar.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨x, rfl⟩ := hsurj v
    have hbot : A x ∈ A.range ⊓ A.ker := ⟨⟨x, rfl⟩, (hq_zero (A x)).mp hv⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hbot
    exact (hq_zero x).mpr hbot
  have hA_bar_closed : IsClosed (A_bar.range : Set Q) := by
    have hpre : q ⁻¹' (A_bar.range : Set Q) =
        ((A.range ⊔ A.ker : Submodule ℂ X) : Set X) := by
      ext y
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range, coe_coe,
        Submodule.mem_sup]
      refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨_, ⟨x, rfl⟩, k, hk, hsum⟩ ↦
        ⟨q x, by rw [hA_bar_mk, ← hsum, map_add, (hq_zero k).mpr hk, add_zero]⟩⟩
      obtain ⟨x, rfl⟩ := hsurj v
      have hkx : y - A x ∈ A.ker := by simpa using A.ker.neg_mem ((hq_eq (A x) y).mp hv)
      exact ⟨A x, ⟨x, rfl⟩, y - A x, hkx, by abel⟩
    exact (isQuotientMap_iff_isClosed.mp (Submodule.isQuotientMap_mkQL A.ker)).2 _ |>.mpr
      (hpre ▸ hsup_closed)
  let c' : ℝ := min c_est c_cls
  have hc' : 0 < c' := lt_min hc_est hc_cls
  have hbar_gap : ∀ (v : Q) {t : ℝ}, 0 ≤ t →
      c' * ‖A_bar v‖ ≤ ‖(A_bar + (t : ℂ) • T_bar) v‖ := by
    intro v t ht
    obtain ⟨x, rfl⟩ := hsurj v
    rw [hA_bar_mk, hlin t x]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm_eq, hm_norm⟩ :=
      Submodule.Quotient.norm_mk_lt (q ((A + (t : ℂ) • T) x)) hε
    let k : X := m - (A + (t : ℂ) • T) x
    have hk_mem : k ∈ A.ker := (hq_eq m _).mp hm_eq
    have hm_eq_add : m = (A + (t : ℂ) • T) x + k := by dsimp [k]; abel
    have hAx_le_m : c' * ‖A x‖ ≤ ‖m‖ := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have h1 := hgap_cls (A x) ⟨x, rfl⟩ k hk_mem
        have hm0 : A x + k = m := by simpa using hm_eq_add.symm
        rw [hm0] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h1
      · obtain ⟨w, (hw : A w = 0), (hTw : T w = k)⟩ := Submodule.mem_map.mp
          (hmap.symm ▸ hk_mem : k ∈ A.ker.map (T : X →ₗ[ℂ] X))
        let z : X := x + ((t : ℂ)⁻¹) • w
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        have hAz : A z = A x := by
          dsimp [z]; rw [map_add, map_smul, hw, smul_zero, add_zero]
        have hz_eq : (A + (t : ℂ) • T) z = m := by
          change A z + (t : ℂ) • T z = m
          have hTz : T z = T x + ((t : ℂ)⁻¹) • k := by
            dsimp [z]; rw [map_add, map_smul, hTw]
          rw [hAz, hTz, smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul, hm_eq_add]
          change A x + ((t : ℂ) • T x + k) = (A x + (t : ℂ) • T x) + k
          abel
        have h1 := hgap_est z ht
        rw [hAz, hz_eq] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans h1
    calc c' * ‖q (A x)‖ ≤ c' * ‖A x‖ :=
          mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le A.ker (A x)) hc'.le
      _ ≤ ‖m‖ := hAx_le_m
      _ ≤ ‖q ((A + (t : ℂ) • T) x)‖ + ε := hm_norm.le
  obtain ⟨μ, hμ, hstep⟩ :=
    exists_pos_isUnit_add_of_forall_norm_le hA_bar_closed hA_bar_ker hc' hbar_gap
  have hbar_unit0 : IsUnit (A_bar + (t₀ : ℂ) • T_bar) := by
    rw [isUnit_iff_bijective]
    obtain ⟨u, hu⟩ := hu₀
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun w ↦ ?_⟩
    · have hsub : (A_bar + (t₀ : ℂ) • T_bar) (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      obtain ⟨x, hx⟩ := hsurj (v₁ - v₂)
      have hkx : (A + (t₀ : ℂ) • T) x ∈ A.ker :=
        (hq_zero _).mp (by rw [← hlin t₀ x, hx, hsub])
      obtain ⟨w, (hw : A w = 0), (hTw : T w = (A + (t₀ : ℂ) • T) x)⟩ := Submodule.mem_map.mp
        (hmap.symm ▸ hkx : (A + (t₀ : ℂ) • T) x ∈ A.ker.map (T : X →ₗ[ℂ] X))
      have ht₀0 : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
      have heq_w : (A + (t₀ : ℂ) • T) (((t₀ : ℂ)⁻¹) • w) = (A + (t₀ : ℂ) • T) x := by
        change A (((t₀ : ℂ)⁻¹) • w) + (t₀ : ℂ) • T (((t₀ : ℂ)⁻¹) • w) = _
        rw [map_smul, map_smul, hw, smul_zero, zero_add, smul_smul,
          mul_inv_cancel₀ ht₀0, one_smul, hTw]
      have hu_inj : Function.Injective (A + (t₀ : ℂ) • T) := fun a b hab ↦ by
        have h1 := DFunLike.congr_fun u.inv_mul a
        have h2 := DFunLike.congr_fun u.inv_mul b
        change (↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) a) = a at h1
        change (↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) b) = b at h2
        rw [← h1, ← h2, hu, hab]
      have hx_mem : x ∈ A.ker := hu_inj heq_w ▸ A.ker.smul_mem _ hw
      exact sub_eq_zero.mp (hx ▸ (hq_zero x).mpr hx_mem)
    · obtain ⟨y, rfl⟩ := hsurj w
      let x := (↑u⁻¹ : X →L[ℂ] X) y
      have hx_eq : (A + (t₀ : ℂ) • T) x = y := by
        have h := DFunLike.congr_fun u.mul_inv y
        rwa [← hu]
      exact ⟨q x, by rw [hlin t₀ x, hx_eq]⟩
  have hA_bar_unit : IsUnit A_bar := isUnit_of_exists_pos_step_down hμ hstep ht₀ hbar_unit0
  have hcodisj : Codisjoint A.range A.ker := by
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    obtain ⟨u_bar, hu_bar⟩ := hA_bar_unit
    obtain ⟨w, hw⟩ := hsurj ((↑u_bar⁻¹ : Q →L[ℂ] Q) (q x))
    have hAw_q : q (A w) = q x := by
      have h := DFunLike.congr_fun u_bar.mul_inv (q x)
      change (u_bar : Q →L[ℂ] Q) ((↑u_bar⁻¹ : Q →L[ℂ] Q) (q x)) = q x at h
      rwa [hu_bar, ← hw, hA_bar_mk] at h
    exact ⟨A w, x - A w, ⟨w, rfl⟩, (hq_zero _).mp (by rw [map_sub, hAw_q, sub_self]),
      add_sub_cancel (A w) x⟩
  exact Submodule.IsCompl.isTopCompl_of_isClosed ⟨hdisj, hcodisj⟩ hclosed A.isClosed_ker

/-- **Algebraic range-kernel complementarity from generalized amplitude `< π`**: on any complex
Banach space `X`, if `A.range` is closed and `generalizedAmplitude A s < π` for some compatible
Lumer--Giles semi-inner product `s`, then `IsCompl A.range A.ker`. -/
theorem isCompl_range_ker_of_generalizedAmplitude_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X))
    (hAm : generalizedAmplitude A s < Real.pi) :
    IsCompl A.range A.ker :=
  (isTopCompl_range_ker_of_generalizedAmplitude_lt_pi hs hclosed hAm).isCompl

/-- **Counterexample omitting uniform convexity for range-kernel complementarity**: on the complex
Banach space `(Fin 2 → ℂ, ‖·‖_∞)` (which is finite-dimensional and reflexive, but not uniformly
convex), the oblique idempotent `P(z₀, z₁) = (z₀ - 3 z₁, 0)` has closed range and range-kernel
complementarity, yet satisfies `generalizedAmplitude P s = π` for every compatible Lumer--Giles
semi-inner product `s`. -/
theorem exists_isTopCompl_range_ker_generalizedAmplitude_eq_pi :
    ∃ A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ),
      IsIdempotentElem A ∧
      IsClosed (A.range : Set (Fin 2 → ℂ)) ∧
      A.range.IsTopCompl A.ker ∧
      ∀ s : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
        NormedSpace.IsSemiInnerProduct ℂ s → generalizedAmplitude A s = Real.pi := by
  have hcompl := IsIdempotentElem.isTopCompl isIdempotentElem_finTwoObliqueIdempotent
  refine ⟨finTwoObliqueIdempotent, isIdempotentElem_finTwoObliqueIdempotent,
    hcompl.isClosed, hcompl, fun s hs ↦ ?_⟩
  exact (generalizedAmplitude_eq_pi_iff finTwoObliqueIdempotent s).mpr
    fun _ hT ↦ finTwoObliqueIdempotent_operatorAngle_eq_pi hs hT

/-- **Formal disproof of unguarded Theorem  (Note 3)**: omitting uniform
convexity renders the necessity direction of Theorem  false on complex Banach
spaces. -/
theorem not_theorem_main_without_uniformConvex :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (A : X →L[ℂ] X),
      IsClosed (A.range : Set X) →
      (A.range.IsTopCompl A.ker ↔ generalizedAmplitude A s < Real.pi)) := by
  intro h
  obtain ⟨A, _, hclosed, hcompl, hs⟩ := exists_isTopCompl_range_ker_generalizedAmplitude_eq_pi
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ (Fin 2 → ℂ)
  exact (hs s hsemi).not_lt ((h (Fin 2 → ℂ) s hsemi A hclosed).mp hcompl)

/-- **Generalized amplitude `< π` from range-kernel complementarity under uniform convexity**: on a
uniformly convex complex Banach space `X`, if `A.range.IsTopCompl A.ker`, then
`generalizedAmplitude A s < π` for every compatible Lumer--Giles semi-inner product `s`. -/
theorem generalizedAmplitude_lt_pi_of_isTopCompl_range_ker [CompleteSpace X]
    [UniformConvexSpace X] {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A : X →L[ℂ] X} (h : A.range.IsTopCompl A.ker) :
    generalizedAmplitude A s < Real.pi := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  obtain ⟨S, P, hS, hP, _, hA, hSker, _⟩ :=
    exists_isUnit_isIdempotentElem_commute_of_isTopCompl_range_ker A h
  have hS_mem : S ∈ pencilClass A := by
    refine (mem_pencilClass_iff).mpr ⟨?_, 1, zero_lt_one, ?_⟩
    · ext y
      simp only [Submodule.mem_map, coe_coe]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, hSker x hx]; exact hx,
        fun hy ↦ ⟨y, hy, hSker y hy⟩⟩
    · have hsum : A + ((1 : ℝ) : ℂ) • S = S * (1 + P) := by
        rw [Complex.ofReal_one, one_smul, hA, mul_add, mul_one, add_comm]
      have hP_id : (1 - (2⁻¹ : ℂ) • P) + (P - (2⁻¹ : ℂ) • P) = 1 := by
        have hhalf : (2⁻¹ : ℂ) • P + (2⁻¹ : ℂ) • P = P := by rw [← add_smul]; norm_num
        calc (1 - (2⁻¹ : ℂ) • P) + (P - (2⁻¹ : ℂ) • P)
            = 1 + (P - ((2⁻¹ : ℂ) • P + (2⁻¹ : ℂ) • P)) := by abel
          _ = 1 := by rw [hhalf, sub_self, add_zero]
      have h1P_r : (1 + P) * (1 - (2⁻¹ : ℂ) • P) = 1 := by
        rw [add_mul, one_mul, mul_sub, mul_one, mul_smul_comm, hP.eq, hP_id]
      have h1P_l : (1 - (2⁻¹ : ℂ) • P) * (1 + P) = 1 := by
        rw [mul_add, mul_one, sub_mul, one_mul, smul_mul_assoc, hP.eq, hP_id]
      rw [hsum]
      exact hS.mul ⟨⟨1 + P, 1 - (2⁻¹ : ℂ) • P, h1P_r, h1P_l⟩, rfl⟩
  obtain ⟨δ, hδ, hsep⟩ :=
    hs.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem_comp_isUnit hS hP
  have hφ : operatorAngle A s S < Real.pi := by
    refine (operatorAngle_lt_pi_iff hs).mpr ⟨δ, hδ, fun x hAx _ ↦ ?_⟩
    have hPx : P x ≠ 0 := fun h0 ↦ hAx (by rw [hA]; change S (P x) = 0; rw [h0, map_zero])
    simpa [hA, mul_apply] using hsep x hPx
  exact (generalizedAmplitude_le_operatorAngle s hS_mem).trans_lt hφ

/-- **Range-kernel complementarity characterization under uniform convexity**: on a uniformly convex
complex Banach space `X`, a bounded linear operator `A : X →L[ℂ] X` with closed range satisfies
`A.range.IsTopCompl A.ker` if and only if `generalizedAmplitude A s < π`. -/
theorem isTopCompl_range_ker_iff_generalizedAmplitude_lt_pi [CompleteSpace X]
    [UniformConvexSpace X] {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X)) :
    A.range.IsTopCompl A.ker ↔ generalizedAmplitude A s < Real.pi :=
  ⟨fun h ↦ generalizedAmplitude_lt_pi_of_isTopCompl_range_ker hs h,
    fun hAm ↦ isTopCompl_range_ker_of_generalizedAmplitude_lt_pi hs hclosed hAm⟩

/-- **Algebraic range-kernel complementarity equivalence under uniform convexity**: on a uniformly
convex complex Banach space `X`, a closed-range operator `A : X →L[ℂ] X` satisfies
`IsCompl A.range A.ker` if and only if `generalizedAmplitude A s < π`. -/
theorem isCompl_range_ker_iff_generalizedAmplitude_lt_pi [CompleteSpace X]
    [UniformConvexSpace X] {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X)) :
    IsCompl A.range A.ker ↔ generalizedAmplitude A s < Real.pi := by
  rw [← isTopCompl_range_ker_iff_generalizedAmplitude_lt_pi hs hclosed]
  exact ⟨fun h ↦ Submodule.IsCompl.isTopCompl_of_isClosed h hclosed A.isClosed_ker,
    fun h ↦ h.isCompl⟩

end MainCharacterization

section InvertiblePencilAndQuasinilpotent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `T : X →L[ℂ] X` is invertible on a complex Banach space `X`, then `A + (t : ℂ) • T` is
invertible for sufficiently large real `t > 0`. -/
theorem isUnit_add_of_isUnit [CompleteSpace X] (A : X →L[ℂ] X) {T : X →L[ℂ] X} (hT : IsUnit T) :
    ∃ t : ℝ, 0 < t ∧ IsUnit (A + (t : ℂ) • T) := by
  obtain ⟨u, hu⟩ := hT
  let uInv : X →L[ℂ] X := ↑u⁻¹
  let t : ℝ := ‖uInv * A‖ + 1
  have ht : 0 < t := by positivity
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨t, ht, ?_⟩
  have hfac : A + (t : ℂ) • T =
      ((t : ℂ) • T) * (1 - (-(((t : ℂ)⁻¹) • (uInv * A)))) := by
    ext x
    have hTu : T (uInv (A x)) = A x := by rw [← hu]; exact DFunLike.congr_fun u.mul_inv (A x)
    calc (A + (t : ℂ) • T) x = (t : ℂ) • T x + T (uInv (A x)) := by
          rw [hTu]; simp only [add_apply, smul_apply]; abel
      _ = ((t : ℂ) • T) (x + ((t : ℂ)⁻¹) • (uInv (A x))) := by
          change (t : ℂ) • T x + T (uInv (A x)) = (t : ℂ) • T (x + ((t : ℂ)⁻¹) • (uInv (A x)))
          rw [map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
      _ = (((t : ℂ) • T) * (1 - (-(((t : ℂ)⁻¹) • (uInv * A))))) x := by simp [sub_neg_eq_add]
  have hnorm_lt : ‖-(((t : ℂ)⁻¹) • (uInv * A))‖ < 1 := by
    rw [norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
    exact (div_lt_one ht).mpr (by dsimp [t]; linarith)
  have htT_unit : IsUnit ((t : ℂ) • T) := by
    refine ⟨⟨(t : ℂ) • T, ((t : ℂ)⁻¹) • uInv, ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ ht0, one_smul, ← hu, u.mul_inv]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ ht0, one_smul, ← hu, u.inv_mul]
  rw [hfac]
  exact htT_unit.mul (isUnit_one_sub_of_norm_lt_one hnorm_lt)

/-- An invertible operator `T` preserving `A.ker` (`T(ker A) = ker A`) on a complex Banach space
`X` automatically belongs to `pencilClass A`. -/
theorem mem_pencilClass_of_isUnit_of_map_ker [CompleteSpace X] {A T : X →L[ℂ] X}
    (hT : IsUnit T) (hker : A.ker.map (T : X →ₗ[ℂ] X) = A.ker) : T ∈ pencilClass A :=
  (mem_pencilClass_iff).mpr ⟨hker, isUnit_add_of_isUnit A hT⟩

/-- **Invertible-pencil range-kernel complementarity**: on a complex Banach space `X`, if `A` has
closed range, `T` is invertible with `A.ker.map (T : X →ₗ[ℂ] X) = A.ker`, and
`operatorAngle A s T < π`, then `A.range.IsTopCompl A.ker`. -/
theorem isTopCompl_range_ker_of_isUnit_of_operatorAngle_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A T : X →L[ℂ] X} (hclosed : IsClosed (A.range : Set X))
    (hT : IsUnit T) (hker : A.ker.map (T : X →ₗ[ℂ] X) = A.ker)
    (hφ : operatorAngle A s T < Real.pi) :
    A.range.IsTopCompl A.ker :=
  isTopCompl_range_ker_of_generalizedAmplitude_lt_pi hs hclosed
    ((generalizedAmplitude_le_operatorAngle s
      (mem_pencilClass_of_isUnit_of_map_ker hT hker)).trans_lt hφ)

/-- **Counterexample omitting kernel invariance for an invertible pencil operator**: on
`EuclideanSpace ℂ (Fin 2)`, the nonzero nilpotent operator `A(x₀, x₁) = (x₁, 0)` and unitary
swap `T(x₀, x₁) = (x₁, x₀)` satisfy `IsUnit T`, `IsClosed A.range`, `T⁻¹ * A` is an orthogonal
projection with `operatorAngle (T⁻¹ * A) s 1 ≤ π / 2 < π`, and `operatorAngle A s T ≤ π / 2 < π`
for every compatible semi-inner product `s`, yet `¬ IsCompl A.range A.ker` (because
`T(ker A) ≠ ker A`). -/
theorem exists_isUnit_operatorAngle_lt_pi_not_isCompl :
    ∃ A T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∃ u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ,
        (u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = T ∧
        IsClosed (A.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
        ((↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * A).range.IsTopCompl
          ((↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * A).ker ∧
        (∀ s : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → ℂ,
          NormedSpace.IsSemiInnerProduct ℂ s →
            operatorAngle
              ((↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * A) s 1 ≤
              Real.pi / 2 ∧
            operatorAngle
              ((↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * A) s 1 <
              Real.pi ∧
            operatorAngle A s T ≤ Real.pi / 2 ∧
            operatorAngle A s T < Real.pi) ∧
        ¬ IsCompl A.range A.ker := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 1
  let e₁ : H := EuclideanSpace.single 1 1
  let A : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₀
  let T : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₀ + (innerSL ℂ e₀).smulRight e₁
  have h00 : inner ℂ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have h01 : inner ℂ e₀ e₁ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have h11 : inner ℂ e₁ e₁ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have hAe₀ : A e₀ = 0 := by change (inner ℂ e₁ e₀) • e₀ = 0; rw [h10, zero_smul]
  have hAe₁ : A e₁ = e₀ := by change (inner ℂ e₁ e₁) • e₀ = e₀; rw [h11, one_smul]
  have hTe₀ : T e₀ = e₁ := by
    change (inner ℂ e₁ e₀) • e₀ + (inner ℂ e₀ e₀) • e₁ = e₁
    rw [h10, h00, zero_smul, zero_add, one_smul]
  have hTe₁ : T e₁ = e₀ := by
    change (inner ℂ e₁ e₁) • e₀ + (inner ℂ e₀ e₁) • e₁ = e₀
    rw [h11, h01, one_smul, zero_smul, add_zero]
  have hT_apply : ∀ x : H, T x = (inner ℂ e₁ x) • e₀ + (inner ℂ e₀ x) • e₁ := fun _ ↦ rfl
  have hTT : T * T = 1 := by
    ext x : 1
    change T (T x) = x
    rw [hT_apply x, map_add, map_smul, map_smul, hTe₀, hTe₁]
    refine PiLp.ext fun i ↦ ?_
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp [e₀, e₁]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    fin_cases i <;> simp
  let u : (H →L[ℂ] H)ˣ := ⟨T, T, hTT, hTT⟩
  have hP_eq : (↑u⁻¹ : H →L[ℂ] H) * A = (innerSL ℂ e₁).smulRight e₁ := by
    ext x : 1
    change T ((inner ℂ e₁ x) • e₀) = (inner ℂ e₁ x) • e₁
    rw [map_smul, hTe₀]
  have hP_idem : IsIdempotentElem ((↑u⁻¹ : H →L[ℂ] H) * A) := by
    rw [hP_eq, IsIdempotentElem]
    ext x : 1
    change (inner ℂ e₁ ((inner ℂ e₁ x) • e₁)) • e₁ = (inner ℂ e₁ x) • e₁
    rw [inner_smul_right, h11, mul_one]
  have hA_range : A.range = Submodule.span ℂ ({e₀} : Set H) := by
    ext y
    simp only [LinearMap.mem_range, coe_coe]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
    · exact hx ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨c • e₁, by change A (c • e₁) = c • e₀; rw [map_smul, hAe₁]⟩
  have hA_closed : IsClosed (A.range : Set H) := hA_range ▸ Submodule.isClosed_of_finiteDimensional
    _
  have he₀_mem : e₀ ∈ A.range ⊓ A.ker := ⟨⟨e₁, hAe₁⟩, (hAe₀ : A e₀ = 0)⟩
  have hnot_compl : ¬ IsCompl A.range A.ker := fun hc ↦ by
    have hbot := hc.disjoint.eq_bot
    rw [hbot, Submodule.mem_bot] at he₀_mem
    have h1 := congrArg (fun z : H ↦ z 0) he₀_mem
    simp [e₀] at h1
  have inner_eq : ∀ {s : H → H → ℂ}, NormedSpace.IsSemiInnerProduct ℂ s →
      ∀ x y : H, s x y = ⟪y, x⟫_ℂ := fun {s} hs x y ↦ by
    let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
    let : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H
    let : NormedSpace.IsSmoothNorm H := NormedSpace.isSmoothNorm_of_innerProductSpace ℂ
    rw [hs.eq_smoothSemiInnerProduct, NormedSpace.smoothSemiInnerProduct_eq_inner]
  have hre_mul_conj : ∀ z : ℂ, RCLike.re (z * (starRingEnd ℂ) z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [mul_comm, RCLike.conj_mul]
    have h := Complex.ofReal_re (‖z‖ ^ 2)
    push_cast at h
    exact h
  refine ⟨A, T, u, rfl, hA_closed, IsIdempotentElem.isTopCompl hP_idem, fun s hs ↦ ?_, hnot_compl⟩
  have hP_re_proj :
      ∀ x : H, 0 ≤ RCLike.re (s (((↑u⁻¹ : H →L[ℂ] H) * A) x) ((1 : H →L[ℂ] H) x)) := fun x ↦ by
    rw [inner_eq hs, hP_eq]
    have hval : ⟪(1 : H →L[ℂ] H) x, ((innerSL ℂ e₁).smulRight e₁) x⟫_ℂ =
        inner ℂ e₁ x * (starRingEnd ℂ) (inner ℂ e₁ x) := by
      change ⟪x, (inner ℂ e₁ x) • e₁⟫_ℂ = _
      rw [inner_smul_right, inner_conj_symm x e₁]
    rw [hval, hre_mul_conj]
    positivity
  have hP_ang : operatorAngle ((↑u⁻¹ : H →L[ℂ] H) * A) s 1 ≤ Real.pi / 2 :=
    operatorAngle_le_pi_div_two_of_re_nonneg hs fun x _ _ ↦ hP_re_proj x
  have hP_re : ∀ x : H, 0 ≤ RCLike.re (s (A x) (T x)) := fun x ↦ by
    rw [inner_eq hs]
    have hT_e0 : inner ℂ (T x) e₀ = inner ℂ x e₁ := by
      rw [hT_apply x, inner_add_left, inner_smul_left, inner_smul_left, h00, h10, mul_one,
        mul_zero, add_zero, inner_conj_symm]
    have hval : ⟪T x, A x⟫_ℂ = inner ℂ e₁ x * (starRingEnd ℂ) (inner ℂ e₁ x) := by
      change ⟪T x, (inner ℂ e₁ x) • e₀⟫_ℂ = _
      rw [inner_smul_right, hT_e0, inner_conj_symm x e₁]
    rw [hval, hre_mul_conj]
    positivity
  have hAT_le : operatorAngle A s T ≤ Real.pi / 2 :=
    operatorAngle_le_pi_div_two_of_re_nonneg hs fun x _ _ ↦ hP_re x
  exact ⟨hP_ang, hP_ang.trans_lt (by linarith [Real.pi_pos]),
    hAT_le, hAT_le.trans_lt (by linarith [Real.pi_pos])⟩

/-- **Formal disproof of unguarded Remark (`main.tex:241-247`, Note 5)**: omitting the kernel
invariance condition `T(ker A) = ker A` renders the invertible-pencil sufficiency remark false on
complex Hilbert spaces. -/
theorem not_remark_invertible_without_ker_map :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (A T : X →L[ℂ] X),
      IsClosed (A.range : Set X) → IsUnit T → operatorAngle A s T < Real.pi →
      IsCompl A.range A.ker) := by
  intro h
  obtain ⟨A, T, u, hu, hclosed, _, hs, hnot_compl⟩ := exists_isUnit_operatorAngle_lt_pi_not_isCompl
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ (EuclideanSpace ℂ (Fin 2))
  exact hnot_compl (h (EuclideanSpace ℂ (Fin 2)) s hsemi A T hclosed ⟨u, hu⟩ (hs s hsemi).2.2.2)

/-- **Spectral characterization of quasinilpotency**: on any complex Banach space `X`,
`spectrum ℂ Q ⊆ {0}` if and only if `‖Q ^ n‖ ^ (n : ℝ)⁻¹ → 0` as `n → ∞`. -/
theorem spectrum_subset_singleton_zero_iff_tendsto_norm_pow_rpow_zero [CompleteSpace X]
    (Q : X →L[ℂ] X) :
    spectrum ℂ Q ⊆ ({0} : Set ℂ) ↔
      Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) = fun n : ℕ ↦ ‖Q ^ n‖ ^ (1 / (n : ℝ)) := by
    ext n; simp only [one_div]
  rw [heq]
  have hrad_iff : spectrum ℂ Q ⊆ ({0} : Set ℂ) ↔ spectralRadius ℂ Q = 0 := by
    constructor
    · intro hspec
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm ?_ bot_le
      refine iSup₂_le fun z hz ↦ ?_
      rcases Set.mem_singleton_iff.mp (hspec hz) with rfl
      simp
    · intro hrad z hz
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Q := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) z hz
      rw [hrad, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero] at hle
      exact Set.mem_singleton_iff.mpr hle
  rw [hrad_iff]
  have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Q
  constructor
  · intro hrad
    rw [hrad] at hgelf
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgelf
    simp only [Function.comp_def] at ht
    exact ht.congr fun n ↦ ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  · intro ht
    have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖Q ^ n‖ ^ (1 / (n : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal ht
    simpa using tendsto_nhds_unique hgelf hof

/-- **Counterexample omitting `Q ≠ 0` for quasinilpotents**: on any complex Banach space `X`, the
zero operator `0` is quasinilpotent with closed range, yet
`generalizedAmplitude (0 : X →L[ℂ] X) s = 0 ≠ π` for every pairing `s`
(showing `Q ≠ 0` is necessary). -/
theorem generalizedAmplitude_zero_ne_pi_quasinilpotent [CompleteSpace X] (s : X → X → ℂ) :
    let Q : X →L[ℂ] X := 0
    spectrum ℂ Q ⊆ ({0} : Set ℂ) ∧
      Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) ∧
      IsClosed (Q.range : Set X) ∧
      generalizedAmplitude Q s = 0 ∧
      generalizedAmplitude Q s ≠ Real.pi := by
  intro Q
  have hspec : spectrum ℂ Q ⊆ ({0} : Set ℂ) := fun z hz ↦ by
    rw [spectrum.mem_iff] at hz
    by_contra hzne
    exact hz (by simp only [Q, sub_zero]; exact (IsUnit.mk0 z hzne).map (algebraMap ℂ (X →L[ℂ] X)))
  have hlim : Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (spectrum_subset_singleton_zero_iff_tendsto_norm_pow_rpow_zero Q).mp hspec
  have hclosed : IsClosed (Q.range : Set X) := by
    have hbot : (Q.range : Set X) = ({0} : Set X) := by ext y; simp [Q]
    rw [hbot]
    exact isClosed_singleton
  have hzero : generalizedAmplitude Q s = 0 := generalizedAmplitude_zero s
  exact ⟨hspec, hlim, hclosed, hzero, by rw [hzero]; exact Real.pi_ne_zero.symm⟩

/-- **Formal disproof of unguarded Corollary  (Note 4)**: omitting
`Q ≠ 0` renders Corollary  false on complex Banach spaces. -/
theorem not_corollary_quasinilpotent_without_ne_zero :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (Q : X →L[ℂ] X),
      spectrum ℂ Q ⊆ ({0} : Set ℂ) → IsClosed (Q.range : Set X) →
      generalizedAmplitude Q s = Real.pi) := by
  intro h
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ ℂ
  have h0 := generalizedAmplitude_zero_ne_pi_quasinilpotent (X := ℂ) s
  exact h0.2.2.2.2 (h ℂ s hsemi 0 h0.1 h0.2.2.1)

/-- **Generalized amplitude `= π` for nonzero closed-range quasinilpotents (Gelfand-limit form)**:
on any complex Banach space `X` (without assuming uniform convexity), if `Q ≠ 0` has closed range
and `‖Q ^ n‖ ^ (n : ℝ)⁻¹ → 0`, then `generalizedAmplitude Q s = π` for every compatible
Lumer--Giles semi-inner product `s`. -/
theorem generalizedAmplitude_eq_pi_of_quasinilpotent [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {Q : X →L[ℂ] X} (hQ : Q ≠ 0) (hclosed : IsClosed (Q.range : Set X))
    (hlim : Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0)) :
    generalizedAmplitude Q s = Real.pi := by
  refine le_antisymm (generalizedAmplitude_mem_Icc Q s).2 ?_
  by_contra hlt
  push Not at hlt
  have hcompl := isTopCompl_range_ker_of_generalizedAmplitude_lt_pi hs hclosed hlt
  exact hQ (eq_zero_of_isTopCompl_range_ker_of_tendsto_norm_pow_rpow_zero Q hcompl hlim)

/-- **Generalized amplitude `= π` for nonzero closed-range quasinilpotents (spectrum form)**: on
any complex Banach space `X` (without assuming uniform convexity), if `Q ≠ 0` has closed range and
`spectrum ℂ Q ⊆ {0}`, then `generalizedAmplitude Q s = π` for every compatible Lumer--Giles
semi-inner product `s`. -/
theorem generalizedAmplitude_eq_pi_of_spectrum_subset_zero [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {Q : X →L[ℂ] X} (hQ : Q ≠ 0) (hclosed : IsClosed (Q.range : Set X))
    (hspec : spectrum ℂ Q ⊆ ({0} : Set ℂ)) :
    generalizedAmplitude Q s = Real.pi :=
  generalizedAmplitude_eq_pi_of_quasinilpotent hs hQ hclosed
    ((spectrum_subset_singleton_zero_iff_tendsto_norm_pow_rpow_zero Q).mp hspec)

/-- For every quasinilpotent operator `Q` with closed range on a complex Banach space `X`,
`kreinAmplitude Q s = generalizedAmplitude Q s` (both equal `0` when `Q = 0` and both equal `π`
when `Q ≠ 0`). -/
theorem kreinAmplitude_eq_generalizedAmplitude_of_quasinilpotent [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {Q : X →L[ℂ] X} (hclosed : IsClosed (Q.range : Set X))
    (hlim : Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0)) :
    kreinAmplitude Q s = generalizedAmplitude Q s := by
  by_cases hQ : Q = 0
  · subst hQ
    have hkrein0 : kreinAmplitude (0 : X →L[ℂ] X) s = 0 := by
      refine le_antisymm ?_ (kreinAmplitude_mem_Icc (0 : X →L[ℂ] X) s).1
      calc kreinAmplitude (0 : X →L[ℂ] X) s ≤ operatorAngle (0 : X →L[ℂ] X) s 1 :=
            kreinAmplitude_le_operatorAngle_one (0 : X →L[ℂ] X) s
        _ = 0 := operatorAngle_zero_left s 1
    rw [hkrein0, generalizedAmplitude_zero s]
  · have hpi := generalizedAmplitude_eq_pi_of_quasinilpotent hs hQ hclosed hlim
    rw [hpi]
    refine le_antisymm (kreinAmplitude_mem_Icc Q s).2 ?_
    rw [← hpi]
    exact generalizedAmplitude_le_kreinAmplitude Q s

/-- For any nonzero quasinilpotent operator `Q ≠ 0` with closed range on a complex Banach space `X`,
`kreinAmplitude Q s = π`. -/
theorem kreinAmplitude_eq_pi_of_quasinilpotent [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {Q : X →L[ℂ] X} (hQ : Q ≠ 0) (hclosed : IsClosed (Q.range : Set X))
    (hlim : Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0)) :
    kreinAmplitude Q s = Real.pi := by
  rw [kreinAmplitude_eq_generalizedAmplitude_of_quasinilpotent hs hclosed hlim,
    generalizedAmplitude_eq_pi_of_quasinilpotent hs hQ hclosed hlim]

end InvertiblePencilAndQuasinilpotent

section InfiniteDimensionalWitnesses

private noncomputable def lpTwoIntUpperRightShift :
    WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ]
      WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ
    (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2)).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.inl ℂ (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2) ∘L
      bilateralShift) ∘L WithLp.sndL 2 ℂ (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2))

/-- Intended-domain infinite-dimensional quasinilpotent witness: on `WithLp 2 (ℓ²(ℤ) × ℓ²(ℤ))`,
`Q(x, y) = (U y, 0)` (where `U` is the bilateral shift) is nonzero, nilpotent of index `2` (hence
quasinilpotent), and has closed range, so `generalizedAmplitude Q s = π` and
`kreinAmplitude Q s = π`. -/
theorem lpTwoIntUpperRightShift_quasinilpotent_witness
    {s : WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →
      WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    ∃ Q : WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ]
        WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2),
      Q ≠ 0 ∧ Q ^ 2 = 0 ∧
        IsClosed (Q.range : Set (WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2))) ∧
        generalizedAmplitude Q s = Real.pi ∧
        kreinAmplitude Q s = Real.pi := by
  let H := WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2)
  let Q : H →L[ℂ] H := lpTwoIntUpperRightShift
  have hQ_apply : ∀ p : H, Q p = WithLp.toLp 2 (bilateralShift p.snd, 0) := fun _ ↦ rfl
  have hQ2 : Q ^ 2 = 0 := by
    rw [sq]
    ext p
    change Q (Q p) = 0
    rw [hQ_apply p, hQ_apply, WithLp.toLp_snd, map_zero]
    rfl
  have hQ_ne : Q ≠ 0 := by
    intro h0
    let p : H := WithLp.toLp 2 (0, lp.single 2 (0 : ℤ) (1 : ℂ))
    have hp := congrArg (fun z : H ↦ (z.fst : ℤ → ℂ) (1 : ℤ)) (DFunLike.congr_fun h0 p)
    rw [hQ_apply] at hp
    change bilateralShift (lp.single 2 (0 : ℤ) (1 : ℂ)) (1 : ℤ) = 0 at hp
    rw [ContinuousLinearMap.bilateralShift_apply] at hp
    simp at hp
  have hQ_range :
      Q.range = (WithLp.sndL 2 ℂ (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2)).ker := by
    ext p
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    constructor
    · rintro ⟨q, rfl⟩
      change (WithLp.sndL 2 ℂ _ _) (Q q) = 0
      rw [hQ_apply]
      rfl
    · intro hp
      obtain ⟨u, hu⟩ :=
        Unitary.isUnit_coe (U := ⟨bilateralShift, ContinuousLinearMap.bilateralShift_mem_unitary⟩)
      refine ⟨WithLp.toLp 2 (0, (↑u⁻¹ : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) p.fst), ?_⟩
      rw [hQ_apply]
      refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
      · simp only [WithLp.toLp_snd]
        change (↑u : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) = bilateralShift at hu
        rw [← hu]
        exact DFunLike.congr_fun u.mul_inv p.fst
      · have hp' : p.snd = 0 := hp
        rw [WithLp.toLp_snd]
        exact hp'.symm
  have hclosed : IsClosed (Q.range : Set H) := by
    rw [hQ_range]
    exact (WithLp.sndL 2 ℂ _ _).isClosed_ker
  have hlim : Tendsto (fun n : ℕ ↦ ‖Q ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    have hpow : Q ^ n = 0 := by rw [← Nat.sub_add_cancel hn, pow_add, hQ2, mul_zero]
    rw [hpow, norm_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  exact ⟨Q, hQ_ne, hQ2, hclosed,
    generalizedAmplitude_eq_pi_of_quasinilpotent hs hQ_ne hclosed hlim,
    kreinAmplitude_eq_pi_of_quasinilpotent hs hQ_ne hclosed hlim⟩

end InfiniteDimensionalWitnesses

end Papers.arxiv_2301_08471

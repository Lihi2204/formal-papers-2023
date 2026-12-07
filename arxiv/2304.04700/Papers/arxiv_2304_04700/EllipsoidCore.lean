module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700v1, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04700.SubMaxOracle
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Core Geometry: Dimension-Only Cramer Bound and Central-Cut Ellipsoid Test

This module provides the geometric and polyhedral core for Section 4 of *Achieving Long-term
Fairness in Submodular Maximization through Randomization* (`arXiv:2304.04700v1`,
`main.tex:370-495`):

## Main definitions

- `dualZ`, `dualU`, `dualW`: block projections from `DualIdx ι → ℝ` (`ℝ^{2m+1}`).
- `dualPolytope`: the bounded dual feasibility polytope `C_R^{F'}(L)` in `ℝ^{2m+1}`.
- `slackScale`: perturbation scale `1 + m b + ∑ max(β_t, 0) + ∑ max(-α_t, 0)`.
- `ellipsoidTest`: central-cut Ellipsoid feasibility test built on
  `CslibFrontier.Foundations.Analysis.Convex.Ellipsoid` (`Matrix.centralCutCenter`,
  `Matrix.centralCutShape`).
- `ellipsoidIterCount`: explicit iteration count `K` ensuring volume shrinkage below `ρ^d`.

## Main results

- `exists_bounded_vertex_nonneg`: Cramer's-rule vertex bound `y_j ≤ d! · (max B 1)^d` depending
  only on the dimension `d = 2m + 1` and per-row integer bound `B` (independent of `|F'|`).
- `volume_dualPolytope_ge_of_mem`: axis-aligned cube lower bound `ρ^d ≤ volume (C_R^{F'}(L))`
  from any point in `C_{R₀}^{F'}(L - η)`.
- `ellipsoidTest_spec`: soundness of `ellipsoidTest` returning either a dual feasibility
  certificate or a polynomial-sized set of separating hyperplanes certifying bounded emptiness.
- `ellipsoidIterCount_poly_bound`: explicit polynomial bound on `ellipsoidIterCount` in terms
  of dimension `d` and bit-lengths of `R` and `1 / ρ`.
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators Matrix
open MeasureTheory

/-! ## Dimension-Only Cramer Vertex Bound for Nonnegative Polyhedra -/

section CramerVertexBound

variable {κ I : Type*} [Fintype κ] [DecidableEq κ] [Fintype I]

private theorem abs_det_le_factorial_mul_pow {M : Matrix κ κ ℤ} {C : ℕ}
    (hM : ∀ i j, |M i j| ≤ (C : ℤ)) :
    |M.det| ≤ (Nat.factorial (Fintype.card κ) * C ^ Fintype.card κ : ℕ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℤ) • ∏ i : κ, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm κ, |(Equiv.Perm.sign σ : ℤ) • ∏ i : κ, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm κ, (C : ℤ) ^ Fintype.card κ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hprod_le : ∏ i : κ, |M (σ i) i| ≤ (C : ℤ) ^ Fintype.card κ :=
          calc ∏ i : κ, |M (σ i) i|
              ≤ ∏ _i : κ, (C : ℤ) := by
                gcongr with i _
                exact hM (σ i) i
            _ = (C : ℤ) ^ Fintype.card κ := by simp
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h]
          simpa [Finset.abs_prod] using hprod_le
        · rw [h]
          simpa [Finset.abs_prod] using hprod_le
    _ = (Nat.factorial (Fintype.card κ) * C ^ Fintype.card κ : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
        push_cast
        rfl

omit [DecidableEq κ] [Fintype I] in
private def tightSubmodule (A : Matrix I κ ℝ) (r : I → ℝ) (y : κ → ℝ) :
    Submodule ℝ (κ → ℝ) where
  carrier := {v | (∀ j, y j = 0 → v j = 0) ∧ ∀ i, (A *ᵥ y) i = r i → (A *ᵥ v) i = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun i _ ↦ by simp⟩
  add_mem' := fun {u v} hu hv ↦
    ⟨fun j hj ↦ by simp [hu.1 j hj, hv.1 j hj],
     fun i hi ↦ by rw [Matrix.mulVec_add]; simp [hu.2 i hi, hv.2 i hi]⟩
  smul_mem' := fun c {v} hv ↦
    ⟨fun j hj ↦ by simp [hv.1 j hj],
     fun i hi ↦ by rw [Matrix.mulVec_smul]; simp [hv.2 i hi]⟩

omit [DecidableEq κ] [Fintype I] in
private theorem exists_basic_nonneg_mulVec_le [Finite I] (A : Matrix I κ ℝ) (r : I → ℝ) :
    ∀ (k : ℕ) (y : κ → ℝ), 0 ≤ y → A *ᵥ y ≤ r →
      Module.finrank ℝ (tightSubmodule A r y) = k →
      ∃ y' : κ → ℝ, 0 ≤ y' ∧ A *ᵥ y' ≤ r ∧ tightSubmodule A r y' = ⊥ := by
  classical
  have : Fintype I := Fintype.ofFinite I
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy hAy hdim
    by_cases hbot : tightSubmodule A r y = ⊥
    · exact ⟨y, hy, hAy, hbot⟩
    · have hne : ∃ v : κ → ℝ, v ∈ tightSubmodule A r y ∧ v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext v
        refine ⟨fun hv ↦ hall v hv, fun hv ↦ ?_⟩
        simp only [Submodule.mem_bot] at hv
        rw [hv]
        exact zero_mem _
      obtain ⟨v, hv_mem, hv_ne⟩ := hne
      have hexj : ∃ j₀ : κ, v j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hexj
      let w : κ → ℝ := if 0 < v j₀ then -v else v
      have hw_mem : w ∈ tightSubmodule A r y := by
        dsimp only [w]
        split_ifs
        · exact neg_mem hv_mem
        · exact hv_mem
      have hwj₀ : w j₀ < 0 := by
        dsimp only [w]
        split_ifs with hpos
        · simp only [Pi.neg_apply]; linarith
        · exact lt_of_le_of_ne (le_of_not_gt hpos) hj₀
      let Jneg : Finset κ := Finset.univ.filter fun j ↦ w j < 0
      let Ipos : Finset I := Finset.univ.filter fun i ↦ 0 < (A *ᵥ w) i
      let S : Finset ℝ :=
        Jneg.image (fun j ↦ y j / (-w j)) ∪
          Ipos.image (fun i ↦ (r i - (A *ᵥ y) i) / (A *ᵥ w) i)
      have hSne : S.Nonempty := by
        refine ⟨y j₀ / (-w j₀), Finset.mem_union_left _ ?_⟩
        exact Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj₀⟩, rfl⟩
      set t : ℝ := S.min' hSne
      have ht_pos : 0 < t := by
        have hmem : t ∈ S := Finset.min'_mem S hSne
        rcases Finset.mem_union.mp hmem with hJ | hI
        · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hJ
          have hwj : w j < 0 := (Finset.mem_filter.mp hj).2
          have hyj_ne : y j ≠ 0 := fun h0 ↦ hwj.ne (hw_mem.1 j h0)
          have hyj_pos : 0 < y j := lt_of_le_of_ne (hy j) hyj_ne.symm
          rw [← hEq]
          exact div_pos hyj_pos (neg_pos.mpr hwj)
        · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hI
          have hwi : 0 < (A *ᵥ w) i := (Finset.mem_filter.mp hi).2
          have hAi_ne : (A *ᵥ y) i ≠ r i := fun h0 ↦ hwi.ne' (hw_mem.2 i h0)
          have hAi_lt : (A *ᵥ y) i < r i := lt_of_le_of_ne (hAy i) hAi_ne
          rw [← hEq]
          exact div_pos (sub_pos.mpr hAi_lt) hwi
      let y' : κ → ℝ := y + t • w
      have hy'_nonneg : 0 ≤ y' := fun j ↦ by
        change 0 ≤ y j + t * w j
        by_cases hwj : w j < 0
        · have ht_le : t ≤ y j / (-w j) := Finset.min'_le S _
            (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩, rfl⟩))
          have hmul := mul_le_mul_of_nonneg_right ht_le (neg_pos.mpr hwj).le
          rw [div_mul_cancel₀ _ (neg_pos.mpr hwj).ne'] at hmul
          linarith
        · have hwj0 : 0 ≤ w j := le_of_not_gt hwj
          have hyj : 0 ≤ y j := hy j
          linarith [mul_nonneg ht_pos.le hwj0]
      have hAy'_le : A *ᵥ y' ≤ r := fun i ↦ by
        have hlin : (A *ᵥ y') i = (A *ᵥ y) i + t * (A *ᵥ w) i := by
          simp [y', Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [hlin]
        by_cases hwi : 0 < (A *ᵥ w) i
        · have ht_le : t ≤ (r i - (A *ᵥ y) i) / (A *ᵥ w) i := Finset.min'_le S _
            (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, rfl⟩))
          have hmul := mul_le_mul_of_nonneg_right ht_le hwi.le
          rw [div_mul_cancel₀ _ hwi.ne'] at hmul
          linarith
        · have hwi0 : (A *ᵥ w) i ≤ 0 := le_of_not_gt hwi
          linarith [hAy i, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hwi0]
      have hsub : tightSubmodule A r y' ≤ tightSubmodule A r y := by
        intro u hu
        refine ⟨fun j hj ↦ hu.1 j ?_, fun i hi ↦ hu.2 i ?_⟩
        · simp [y', hj, hw_mem.1 j hj]
        · simp [y', Matrix.mulVec_add, Matrix.mulVec_smul, hi, hw_mem.2 i hi]
      have hw_not_mem : w ∉ tightSubmodule A r y' := by
        intro hw'
        have hmem : t ∈ S := Finset.min'_mem S hSne
        rcases Finset.mem_union.mp hmem with hJ | hI
        · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hJ
          have hwj : w j < 0 := (Finset.mem_filter.mp hj).2
          have hy'j : y' j = 0 := by
            simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← hEq]
            field_simp [hwj.ne]
            ring
          exact hwj.ne (hw'.1 j hy'j)
        · obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp hI
          have hwi : 0 < (A *ᵥ w) i := (Finset.mem_filter.mp hi).2
          have hAy'i : (A *ᵥ y') i = r i := by
            have hlin : (A *ᵥ y') i = (A *ᵥ y) i + t * (A *ᵥ w) i := by
              simp [y', Matrix.mulVec_add, Matrix.mulVec_smul]
            rw [hlin, ← hEq, div_mul_cancel₀ _ hwi.ne']
            ring
          exact hwi.ne' (hw'.2 i hAy'i)
      have hlt : tightSubmodule A r y' < tightSubmodule A r y :=
        lt_of_le_of_ne hsub fun hEq ↦ hw_not_mem (hEq.symm ▸ hw_mem)
      have hdim_lt : Module.finrank ℝ (tightSubmodule A r y') < k :=
        hdim ▸ Submodule.finrank_lt_finrank_of_lt hlt
      exact ih _ hdim_lt y' hy'_nonneg hAy'_le rfl

omit [DecidableEq κ] [Fintype I] in
/-- **Dimension-only Cramer vertex bound**: if an integer inequality system `A *ᵥ y ≤ r` in
`d = Fintype.card κ` nonnegative variables with per-entry bound `|A i j|, |r i| ≤ B` has a real
solution `y ≥ 0`, then it has a real solution `y* ≥ 0` bounded coordinatewise by
`d! · (max B 1)^d` — completely independent of the number of constraints `|I|`. -/
theorem exists_bounded_vertex_nonneg [Finite I] {A : Matrix I κ ℤ} {r : I → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hr : ∀ i, |r i| ≤ (B : ℤ))
    {y₀ : κ → ℝ} (hy₀ : 0 ≤ y₀)
    (hAy₀ : A.map (Int.cast : ℤ → ℝ) *ᵥ y₀ ≤ fun i ↦ (r i : ℝ)) :
    ∃ y : κ → ℝ, 0 ≤ y ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ (fun i ↦ (r i : ℝ)) ∧
      ∀ j : κ, y j ≤ (Nat.factorial (Fintype.card κ) * (max B 1) ^ Fintype.card κ : ℕ) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  set AR : Matrix I κ ℝ := A.map (Int.cast : ℤ → ℝ)
  set rR : I → ℝ := fun i ↦ (r i : ℝ)
  obtain ⟨y, hy, hAy, hbot⟩ :=
    exists_basic_nonneg_mulVec_le AR rR _ y₀ hy₀ hAy₀ rfl
  let RowIdx := {i : I // (AR *ᵥ y) i = rR i} ⊕ {j : κ // y j = 0}
  let rowZ : RowIdx → κ → ℤ := fun p k ↦ match p with
    | Sum.inl i => A i.1 k
    | Sum.inr j => if k = j.1 then 1 else 0
  let rhsZ : RowIdx → ℤ := fun p ↦ match p with
    | Sum.inl i => r i.1
    | Sum.inr _ => 0
  let rowR : RowIdx → κ → ℝ := fun p k ↦ (rowZ p k : ℝ)
  have hrow_eq : ∀ p : RowIdx, rowR p ⬝ᵥ y = (rhsZ p : ℝ) := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · simpa [rowR, rowZ, rhsZ, AR, rR, Matrix.mulVec, dotProduct] using hi
    · simp only [rowR, rowZ, rhsZ, dotProduct, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hj
  have hspan_top : Submodule.span ℝ (Set.range rowR) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℝ (Set.range rowR) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let v : κ → ℝ := fun k ↦ φ (Pi.single k 1)
    have hφ_dot : ∀ u : κ → ℝ, φ u = u ⬝ᵥ v := by
      intro u
      have hu : u = ∑ k : κ, u k • Pi.single k (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hu]
      simp [map_sum, map_smul, v, dotProduct]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hφ_ne
      ext u
      simp [hφ_dot, hv0]
    have hv_mem : v ∈ tightSubmodule AR rR y := by
      refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · have h0 : φ (rowR (Sum.inr ⟨j, hj⟩)) = 0 :=
          hker (Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩)
        rw [hφ_dot] at h0
        simpa [rowR, rowZ, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq'] using h0
      · have h0 : φ (rowR (Sum.inl ⟨i, hi⟩)) = 0 :=
          hker (Submodule.subset_span ⟨Sum.inl ⟨i, hi⟩, rfl⟩)
        rw [hφ_dot] at h0
        simpa [rowR, rowZ, AR, Matrix.mulVec, dotProduct] using h0
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range rowR)
  rw [hspan_top] at hs_span
  have : Finite RowIdx := Finite.of_fintype RowIdx
  have hs_fin : s.Finite := (Set.finite_range rowR).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let bBasis : Module.Basis s ℝ (κ → ℝ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
  have hcard : Fintype.card κ = Fintype.card s := by
    have h1 := Module.finrank_eq_card_basis bBasis
    have h2 : Module.finrank ℝ (κ → ℝ) = Fintype.card κ := Module.finrank_fintype_fun_eq_card ℝ
    omega
  let e : κ ≃ s := Fintype.equivOfCardEq hcard
  have hex_idx : ∀ k : κ, ∃ p : RowIdx, rowR p = (e k).1 := fun k ↦ hs_sub (e k).2
  let idx : κ → RowIdx := fun k ↦ Classical.choose (hex_idx k)
  have hidx_eq : ∀ k : κ, rowR (idx k) = (e k).1 := fun k ↦ Classical.choose_spec (hex_idx k)
  let M : Matrix κ κ ℤ := Matrix.of fun k j ↦ rowZ (idx k) j
  let r' : κ → ℤ := fun k ↦ rhsZ (idx k)
  let MR : Matrix κ κ ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMR_y : MR *ᵥ y = fun k ↦ (r' k : ℝ) := by
    funext k
    simpa [MR, M, r', rowR, Matrix.mulVec, dotProduct] using hrow_eq (idx k)
  have hMR_li : LinearIndependent ℝ (fun k : κ ↦ MR k) := by
    have hcomp : LinearIndependent ℝ (fun k : κ ↦ (e k).1) := hs_li.comp e e.injective
    have heq : (fun k : κ ↦ MR k) = (fun k : κ ↦ (e k).1) := by
      funext k j
      have := congrFun (hidx_eq k) j
      simpa [MR, M, rowR] using this
    rwa [heq]
  have hMR_det_ne : MR.det ≠ 0 := by
    intro hdet0
    have hT0 : MRᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hT0
    have hlin0 : ∑ k : κ, c k • MR k = 0 := by
      funext j
      have hj := congrFun hc_mul j
      simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hj
    have hc_all0 := Fintype.linearIndependent_iff.mp hMR_li c hlin0
    exact hc_ne (funext hc_all0)
  have hdet_cast : (M.det : ℝ) = MR.det := by
    simpa [MR] using (Int.castRingHom ℝ).map_det M
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    apply hMR_det_ne
    rw [← hdet_cast, h0, Int.cast_zero]
  have hdet_ge1 : (1 : ℝ) ≤ |(M.det : ℝ)| := by
    have hz : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hM_det_ne
    exact_mod_cast hz
  have hcramer : ∀ j : κ, (M.det : ℝ) * y j = (M.cramer r' j : ℝ) := by
    intro j
    have hadj : MR.cramer (fun k ↦ (r' k : ℝ)) = MR.det • y := by
      rw [Matrix.cramer_eq_adjugate_mulVec, ← hMR_y, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hcast : MR.cramer (fun k ↦ (r' k : ℝ)) j = (M.cramer r' j : ℝ) := by
      rw [Matrix.cramer_apply, Matrix.cramer_apply]
      have hupd : MR.updateCol j (fun k ↦ (r' k : ℝ)) =
          (M.updateCol j r').map (Int.cast : ℤ → ℝ) := by
        ext p q
        by_cases hqj : q = j
        · subst hqj; simp [MR]
        · simp [MR, hqj]
      rw [hupd]
      simpa using ((Int.castRingHom ℝ).map_det (M.updateCol j r')).symm
    have hj := congrFun hadj j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    rw [← hcast, hj, hdet_cast]
  set C : ℕ := max B 1
  have hMC : ∀ p q : κ, |M p q| ≤ (C : ℤ) := by
    intro p q
    dsimp only [M, Matrix.of_apply, rowZ]
    cases hidx : idx p with
    | inl i => exact (hA i.1 q).trans (by exact_mod_cast le_max_left B 1)
    | inr j =>
      dsimp only
      split_ifs
      · exact_mod_cast le_max_right B 1
      · simp
  have hr'C : ∀ p : κ, |r' p| ≤ (C : ℤ) := by
    intro p
    dsimp only [r', rhsZ]
    cases idx p with
    | inl i => exact (hr i.1).trans (by exact_mod_cast le_max_left B 1)
    | inr _ => simp
  refine ⟨y, hy, hAy, fun j ↦ ?_⟩
  have hcr_le : |M.cramer r' j| ≤ (Nat.factorial (Fintype.card κ) * C ^ Fintype.card κ : ℕ) := by
    rw [Matrix.cramer_apply]
    refine abs_det_le_factorial_mul_pow fun p q ↦ ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hr'C p
    · exact hMC p q
  have hcr_real : |(M.cramer r' j : ℝ)| ≤
      (Nat.factorial (Fintype.card κ) * C ^ Fintype.card κ : ℕ) := by
    exact_mod_cast hcr_le
  calc y j = 1 * y j := (one_mul _).symm
    _ ≤ |(M.det : ℝ)| * y j := mul_le_mul_of_nonneg_right hdet_ge1 (hy j)
    _ = |(M.det : ℝ) * y j| := by rw [abs_mul, abs_of_nonneg (hy j)]
    _ = |(M.cramer r' j : ℝ)| := by rw [hcramer j]
    _ ≤ (Nat.factorial (Fintype.card κ) * C ^ Fintype.card κ : ℕ) := hcr_real

end CramerVertexBound

/-! ## Dual Feasibility Polytope, Cube Volume, and Central-Cut Ellipsoid -/

section EllipsoidCore

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Extract the `z : ι → ℝ` block from a dual vector `y : DualIdx ι → ℝ`. -/
def dualZ (y : DualIdx ι → ℝ) : ι → ℝ := fun t ↦ y (Sum.inl t)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem dualZ_apply (y : DualIdx ι → ℝ) (t : ι) : dualZ y t = y (Sum.inl t) := by rfl

/-- Extract the `u : ι → ℝ` block from a dual vector `y : DualIdx ι → ℝ`. -/
def dualU (y : DualIdx ι → ℝ) : ι → ℝ := fun t ↦ y (Sum.inr (Sum.inl t))

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem dualU_apply (y : DualIdx ι → ℝ) (t : ι) : dualU y t = y (Sum.inr (Sum.inl t)) := by rfl

/-- Extract the scalar `w : ℝ` component from a dual vector `y : DualIdx ι → ℝ`. -/
def dualW (y : DualIdx ι → ℝ) : ℝ := y (Sum.inr (Sum.inr ()))

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem dualW_eq (y : DualIdx ι → ℝ) : dualW y = y (Sum.inr (Sum.inr ())) := by rfl

/-- Bounded dual feasibility polytope `C_R^{F'}(L)` in `DualIdx ι → ℝ`: points `y ∈ [0, R]^{2m+1}`
with `dualP0Objective α β z u w ≤ L` and `subMaxObjective f groups z u S ≤ w` for all `S ∈ F'`. -/
def dualPolytope (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    (F' : Finset (Finset V)) (R L : ℝ) : Set (DualIdx ι → ℝ) :=
  {y | (∀ r, 0 ≤ y r ∧ y r ≤ R) ∧
       dualP0Objective α β (dualZ y) (dualU y) (dualW y) ≤ L ∧
       ∀ S ∈ F', subMaxObjective f groups (dualZ y) (dualU y) S ≤ dualW y}

omit [Fintype V] in
theorem mem_dualPolytope_iff {f : Finset V → ℝ} {groups : ι → Finset V} {α β : ι → ℝ}
    {F' : Finset (Finset V)} {R L : ℝ} {y : DualIdx ι → ℝ} :
    y ∈ dualPolytope f groups α β F' R L ↔
      (∀ r, 0 ≤ y r ∧ y r ≤ R) ∧
      dualP0Objective α β (dualZ y) (dualU y) (dualW y) ≤ L ∧
      ∀ S ∈ F', subMaxObjective f groups (dualZ y) (dualU y) S ≤ dualW y := by
  rfl

omit [Fintype V] in
private theorem dualPolytope_anti {f : Finset V → ℝ} {groups : ι → Finset V} {α β : ι → ℝ}
    {F₁ F₂ : Finset (Finset V)} (hsub : F₁ ⊆ F₂) (R L : ℝ) :
    dualPolytope f groups α β F₂ R L ⊆ dualPolytope f groups α β F₁ R L :=
  fun _ hy ↦ ⟨hy.1, hy.2.1, fun S hS ↦ hy.2.2 S (hsub hS)⟩

/-- Scaling factor `1 + m b + ∑ max(β_t, 0) + ∑ max(-α_t, 0)` used to convert an `η`-slack
dual point into an axis-aligned cube of side `ρ = η / slackScale` inside `C_R^{F'}(L)`. -/
def slackScale (α β : ι → ℝ) (b : ℕ) : ℝ :=
  1 + (Fintype.card ι : ℝ) * (b : ℝ) +
    (∑ t : ι, max (β t) 0) + (∑ t : ι, max (-α t) 0)

omit [Fintype V] [DecidableEq V] in
theorem slackScale_eq (α β : ι → ℝ) (b : ℕ) :
    slackScale α β b =
      1 + (Fintype.card ι : ℝ) * (b : ℝ) +
        (∑ t : ι, max (β t) 0) + (∑ t : ι, max (-α t) 0) := by rfl

theorem slackScale_ge_one (α β : ι → ℝ) (b : ℕ) : 1 ≤ slackScale α β b := by
  unfold slackScale
  have h1 : 0 ≤ (Fintype.card ι : ℝ) * (b : ℝ) := by positivity
  have h2 : 0 ≤ ∑ t : ι, max (β t) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have h3 : 0 ≤ ∑ t : ι, max (-α t) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  linarith

theorem slackScale_pos (α β : ι → ℝ) (b : ℕ) : 0 < slackScale α β b :=
  lt_of_lt_of_le zero_lt_one (slackScale_ge_one α β b)

/-- **Cube-volume lower bound for `dualPolytope`**: if `F' ⊆ feasibleSets V b` and
`C_{R₀}^{F'}(L - η)` is nonempty (`η > 0`), then `C_R^{F'}(L)` (for
`R = R₀ + (m b + 1) ρ + 1`, `ρ = η / slackScale α β b`) contains an axis-aligned cube of side
`ρ`, so `ENNReal.ofReal (ρ ^ (2m + 1)) ≤ volume (C_R^{F'}(L))`. -/
theorem volume_dualPolytope_ge_of_mem {f : Finset V → ℝ} {groups : ι → Finset V} {α β : ι → ℝ}
    {b : ℕ} {F' : Finset (Finset V)} (hF' : F' ⊆ feasibleSets V b)
    {R₀ L η : ℝ} (hη : 0 < η)
    {y₀ : DualIdx ι → ℝ} (hy₀ : y₀ ∈ dualPolytope f groups α β F' R₀ (L - η)) :
    let ρ := η / slackScale α β b
    let R := R₀ + ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ + 1
    ENNReal.ofReal (ρ ^ Fintype.card (DualIdx ι)) ≤
      volume (dualPolytope f groups α β F' R L) := by
  intro ρ R
  have hρ_pos : 0 < ρ := div_pos hη (slackScale_pos α β b)
  let loVec : DualIdx ι → ℝ := fun r ↦ match r with
    | Sum.inl t => y₀ (Sum.inl t)
    | Sum.inr (Sum.inl t) => y₀ (Sum.inr (Sum.inl t))
    | Sum.inr (Sum.inr ()) => y₀ (Sum.inr (Sum.inr ())) +
        (Fintype.card ι : ℝ) * (b : ℝ) * ρ
  let hiVec : DualIdx ι → ℝ := fun r ↦ loVec r + ρ
  have hcube_sub : Set.Icc loVec hiVec ⊆ dualPolytope f groups α β F' R L := by
    intro y hy
    have hlo : ∀ r, loVec r ≤ y r := hy.1
    have hhi : ∀ r, y r ≤ hiVec r := hy.2
    have hdz : ∀ t, 0 ≤ dualZ y t - dualZ y₀ t ∧ dualZ y t - dualZ y₀ t ≤ ρ := fun t ↦ by
      have h1 := hlo (Sum.inl t); have h2 := hhi (Sum.inl t)
      simp only [loVec, hiVec] at h1 h2
      exact ⟨by unfold dualZ; linarith, by unfold dualZ; linarith⟩
    have hdu : ∀ t, 0 ≤ dualU y t - dualU y₀ t ∧ dualU y t - dualU y₀ t ≤ ρ := fun t ↦ by
      have h1 := hlo (Sum.inr (Sum.inl t)); have h2 := hhi (Sum.inr (Sum.inl t))
      simp only [loVec, hiVec] at h1 h2
      exact ⟨by unfold dualU; linarith, by unfold dualU; linarith⟩
    have hdw : (Fintype.card ι : ℝ) * (b : ℝ) * ρ ≤ dualW y - dualW y₀ ∧
        dualW y - dualW y₀ ≤ ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ := by
      have h1 := hlo (Sum.inr (Sum.inr ())); have h2 := hhi (Sum.inr (Sum.inr ()))
      simp only [loVec, hiVec] at h1 h2
      exact ⟨by unfold dualW; linarith, by unfold dualW; linarith⟩
    have hbox : ∀ r, 0 ≤ y r ∧ y r ≤ R := by
      rintro (t | t | ⟨⟩)
      · have h0 := hy₀.1 (Sum.inl t)
        have h1 := hlo (Sum.inl t); have h2 := hhi (Sum.inl t)
        simp only [loVec, hiVec] at h1 h2
        have hmb : 0 ≤ (Fintype.card ι : ℝ) * (b : ℝ) * ρ := by positivity
        exact ⟨by linarith, by dsimp only [R]; linarith⟩
      · have h0 := hy₀.1 (Sum.inr (Sum.inl t))
        have h1 := hlo (Sum.inr (Sum.inl t)); have h2 := hhi (Sum.inr (Sum.inl t))
        simp only [loVec, hiVec] at h1 h2
        have hmb : 0 ≤ (Fintype.card ι : ℝ) * (b : ℝ) * ρ := by positivity
        exact ⟨by linarith, by dsimp only [R]; linarith⟩
      · have h0 := hy₀.1 (Sum.inr (Sum.inr ()))
        have h1 := hlo (Sum.inr (Sum.inr ())); have h2 := hhi (Sum.inr (Sum.inr ()))
        simp only [loVec, hiVec] at h1 h2
        have hmb : 0 ≤ (Fintype.card ι : ℝ) * (b : ℝ) * ρ := by positivity
        exact ⟨by linarith, by dsimp only [R]; linarith⟩
    have hobj : dualP0Objective α β (dualZ y) (dualU y) (dualW y) ≤ L := by
      rw [dualP0Objective_eq]
      have h0 := hy₀.2.1
      rw [dualP0Objective_eq] at h0
      have hdiff :
          ∑ t : ι, (β t * dualU y t - α t * dualZ y t) -
            ∑ t : ι, (β t * dualU y₀ t - α t * dualZ y₀ t) ≤
            (∑ t : ι, max (β t) 0 + ∑ t : ι, max (-α t) 0) * ρ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hβ : β t * (dualU y t - dualU y₀ t) ≤ max (β t) 0 * ρ := by
          calc β t * (dualU y t - dualU y₀ t)
              ≤ max (β t) 0 * (dualU y t - dualU y₀ t) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (hdu t).1
            _ ≤ max (β t) 0 * ρ :=
                mul_le_mul_of_nonneg_left (hdu t).2 (le_max_right _ _)
        have hα : (-α t) * (dualZ y t - dualZ y₀ t) ≤ max (-α t) 0 * ρ := by
          calc (-α t) * (dualZ y t - dualZ y₀ t)
              ≤ max (-α t) 0 * (dualZ y t - dualZ y₀ t) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (hdz t).1
            _ ≤ max (-α t) 0 * ρ :=
                mul_le_mul_of_nonneg_left (hdz t).2 (le_max_right _ _)
        linarith
      have hscale : slackScale α β b * ρ = η :=
        mul_div_cancel₀ η (slackScale_pos α β b).ne'
      unfold slackScale at hscale
      linarith [hdw.2]
    have hfeas : ∀ S ∈ F', subMaxObjective f groups (dualZ y) (dualU y) S ≤ dualW y := by
      intro S hS
      have hScard : S.card ≤ b := mem_feasibleSets.mp (hF' hS)
      have h0 := hy₀.2.2 S hS
      rw [subMaxObjective_eq] at h0 ⊢
      have hdiff :
          ∑ t : ι, ((S ∩ groups t).card : ℝ) * (dualZ y t - dualU y t) -
            ∑ t : ι, ((S ∩ groups t).card : ℝ) * (dualZ y₀ t - dualU y₀ t) ≤
            (Fintype.card ι : ℝ) * (b : ℝ) * ρ := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ t : ι, (((S ∩ groups t).card : ℝ) * (dualZ y t - dualU y t) -
                ((S ∩ groups t).card : ℝ) * (dualZ y₀ t - dualU y₀ t))
            ≤ ∑ _t : ι, (b : ℝ) * ρ := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hcard_le : ((S ∩ groups t).card : ℝ) ≤ (b : ℝ) := by
                exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hScard
              have hdz_le : dualZ y t - dualU y t - (dualZ y₀ t - dualU y₀ t) ≤ ρ := by
                linarith [(hdz t).2, (hdu t).1]
              have h1 : ((S ∩ groups t).card : ℝ) *
                  (dualZ y t - dualU y t - (dualZ y₀ t - dualU y₀ t)) ≤
                  ((S ∩ groups t).card : ℝ) * ρ :=
                mul_le_mul_of_nonneg_left hdz_le (Nat.cast_nonneg _)
              have h2 : ((S ∩ groups t).card : ℝ) * ρ ≤ (b : ℝ) * ρ :=
                mul_le_mul_of_nonneg_right hcard_le hρ_pos.le
              linarith
          _ = (Fintype.card ι : ℝ) * (b : ℝ) * ρ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      linarith [hdw.1]
    exact ⟨hbox, hobj, hfeas⟩
  have hvol_cube : volume (Set.Icc loVec hiVec) =
      ENNReal.ofReal (ρ ^ Fintype.card (DualIdx ι)) := by
    rw [Real.volume_Icc_pi]
    have hsub : ∀ r : DualIdx ι, hiVec r - loVec r = ρ := fun r ↦ by
      dsimp only [hiVec]; ring
    simp_rw [hsub]
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hρ_pos.le]
  rw [← hvol_cube]
  exact measure_mono hcube_sub

omit [Fintype V] [DecidableEq V] in
/-- The unit Euclidean ball `ellipsoid 1 0` is contained in `[-1, 1]^d`, so its volume is at most
`2^d`. -/
theorem volume_ellipsoid_one_zero_le_two_pow [DecidableEq ι] :
    volume (Matrix.ellipsoid (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ) 0) ≤
      ENNReal.ofReal (2 ^ Fintype.card (DualIdx ι)) := by
  have hsub : Matrix.ellipsoid (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ) 0 ⊆
      Set.Icc (fun _ : DualIdx ι ↦ (-1 : ℝ)) (fun _ : DualIdx ι ↦ (1 : ℝ)) := by
    intro x hx
    rw [Matrix.mem_ellipsoid] at hx
    simp only [sub_zero, inv_one, Matrix.one_mulVec, dotProduct] at hx
    have hsq : ∀ r : DualIdx ι, x r * x r ≤ 1 := fun r ↦
      (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ r)).trans hx
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩ <;> nlinarith [hsq r]
  have hbox : volume (Set.Icc (fun _ : DualIdx ι ↦ (-1 : ℝ)) (fun _ : DualIdx ι ↦ (1 : ℝ))) =
      ENNReal.ofReal (2 ^ Fintype.card (DualIdx ι)) := by
    rw [Real.volume_Icc_pi]
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    simp_rw [h2]
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  exact (measure_mono hsub).trans hbox.le

/-- Outcome of the Ellipsoid feasibility test on `C_R(L)`. -/
inductive EllipsoidResult (V ι : Type*) where
  /-- Found a dual point `c ∈ [0, R]^{2m+1}` with objective `≤ L` and oracle set `A ∈ F`
  certifying `SubMax(z, u, A) ≤ w`. -/
  | feasible (c : DualIdx ι → ℝ) (A : Finset V)
  /-- Completed `K` central cuts without finding a feasible point, collecting separating
  hyperplanes `F' ⊆ F` with `|F'| ≤ K`. -/
  | infeasible (F' : Finset (Finset V))

/-- Separating hyperplane vector for a violated `SubMax` subset `A`:
`a ⬝ᵥ y = ∑ t, |A ∩ V_t| (z_t - u_t) - w`, so `A` is satisfied iff `a ⬝ᵥ y ≤ -f(A)`. -/
def subsetCutVec (groups : ι → Finset V) (A : Finset V) : DualIdx ι → ℝ := fun r ↦
  match r with
  | Sum.inl t => ((A ∩ groups t).card : ℝ)
  | Sum.inr (Sum.inl t) => -(((A ∩ groups t).card : ℝ))
  | Sum.inr (Sum.inr ()) => -1

omit [Fintype V] [Fintype ι] in
private theorem subsetCutVec_ne_zero (groups : ι → Finset V) (A : Finset V) :
    subsetCutVec groups A ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inr (Sum.inr ()))
  simp [subsetCutVec] at h1

omit [Fintype V] in
private theorem subsetCutVec_dot (groups : ι → Finset V) (A : Finset V) (y : DualIdx ι → ℝ) :
    subsetCutVec groups A ⬝ᵥ y =
      ∑ t : ι, ((A ∩ groups t).card : ℝ) * (dualZ y t - dualU y t) - dualW y := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, subsetCutVec, dualZ, dualU, dualW]
  have h1 : ∑ t : ι, ((A ∩ groups t).card : ℝ) * (y (Sum.inl t) - y (Sum.inr (Sum.inl t))) =
      ∑ t : ι, ((A ∩ groups t).card : ℝ) * y (Sum.inl t) +
        ∑ t : ι, -((A ∩ groups t).card : ℝ) * y (Sum.inr (Sum.inl t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem polyP0Rhs_ne_zero (α β : ι → ℝ) : polyP0Rhs α β ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inr (Sum.inr ()))
  rw [polyP0Rhs_inr_inr] at h1
  norm_num at h1

omit [Fintype V] [DecidableEq V] in
private theorem polyP0Rhs_dot (α β : ι → ℝ) (y : DualIdx ι → ℝ) :
    polyP0Rhs α β ⬝ᵥ y = dualP0Objective α β (dualZ y) (dualU y) (dualW y) := by
  rw [dualP0Objective_eq, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, polyP0Rhs_inl, polyP0Rhs_inr_inl, dualZ, dualU, dualW]
  have hdef : (default : Unit) = () := rfl
  rw [hdef, polyP0Rhs_inr_inr]
  have h1 : ∑ t : ι, (β t * y (Sum.inr (Sum.inl t)) - α t * y (Sum.inl t)) =
      ∑ t : ι, -α t * y (Sum.inl t) + ∑ t : ι, β t * y (Sum.inr (Sum.inl t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

/-- Coordinate separating vector `s · e_j` in `DualIdx ι → ℝ` (classical equality, no
`[DecidableEq]` binder needed). -/
private noncomputable def coordCutVec (j : DualIdx ι) (s : ℝ) : DualIdx ι → ℝ :=
  fun r ↦ by classical exact if r = j then s else 0

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem coordCutVec_ne_zero (j : DualIdx ι) {s : ℝ} (hs : s ≠ 0) :
    coordCutVec j s ≠ 0 := by
  intro h
  have h1 := congrFun h j
  simp only [coordCutVec, ↓reduceIte, Pi.zero_apply] at h1
  exact hs h1

omit [Fintype V] [DecidableEq V] in
private theorem coordCutVec_dot (j : DualIdx ι) (s : ℝ) (x : DualIdx ι → ℝ) :
    coordCutVec j s ⬝ᵥ x = s * x j := by
  classical
  simp [coordCutVec, dotProduct]

/-- Recursive central-cut Ellipsoid loop using `Matrix.centralCutCenter` and
`Matrix.centralCutShape` from `CslibFrontier.Foundations.Analysis.Convex.Ellipsoid`. -/
noncomputable def ellipsoidLoop (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    (oracle : (ι → ℝ) → (ι → ℝ) → Finset V) (R L : ℝ) :
    ℕ → Matrix (DualIdx ι) (DualIdx ι) ℝ → (DualIdx ι → ℝ) → Finset (Finset V) →
      EllipsoidResult V ι
  | 0, _, _, F' => EllipsoidResult.infeasible F'
  | k + 1, E, c, F' =>
    by
      classical
      exact if hneg : ∃ j : DualIdx ι, c j < 0 then
        let j := Classical.choose hneg
        let a : DualIdx ι → ℝ := coordCutVec j (-1)
        ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) F'
      else if hhi : ∃ j : DualIdx ι, R < c j then
        let j := Classical.choose hhi
        let a : DualIdx ι → ℝ := coordCutVec j 1
        ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) F'
      else if L < dualP0Objective α β (dualZ c) (dualU c) (dualW c) then
        let a : DualIdx ι → ℝ := polyP0Rhs α β
        ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) F'
      else
        let A := oracle (dualZ c) (dualU c)
        if subMaxObjective f groups (dualZ c) (dualU c) A ≤ dualW c then
          EllipsoidResult.feasible c A
        else
          let a : DualIdx ι → ℝ := subsetCutVec groups A
          ellipsoidLoop f groups α β oracle R L k
            (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) (insert A F')

/-- Full Ellipsoid feasibility test starting from the ball `E_0 = ((R √d)^2 • 1, 0)` enclosing
`[0, R]^{2m+1}` and running at most `K` central cuts. -/
noncomputable def ellipsoidTest (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    (oracle : (ι → ℝ) → (ι → ℝ) → Finset V) (R L : ℝ) (K : ℕ) : EllipsoidResult V ι :=
  let r₀ : ℝ := R * Real.sqrt (Fintype.card (DualIdx ι) : ℝ)
  ellipsoidLoop f groups α β oracle R L K
    (Matrix.of fun i j ↦ by classical exact if i = j then r₀ ^ 2 else 0) 0 ∅

private theorem ellipsoidLoop_spec [DecidableEq ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) {b : ℕ} (oracle : (ι → ℝ) → (ι → ℝ) → Finset V)
    (horacle_mem : ∀ z u, oracle z u ∈ feasibleSets V b) (R L : ℝ) :
    ∀ (k : ℕ) (E : Matrix (DualIdx ι) (DualIdx ι) ℝ) (c : DualIdx ι → ℝ)
      (F₀ : Finset (Finset V)),
      E.PosDef → F₀ ⊆ feasibleSets V b →
      dualPolytope f groups α β F₀ R L ⊆ Matrix.ellipsoid E c →
      match ellipsoidLoop f groups α β oracle R L k E c F₀ with
      | EllipsoidResult.feasible c' A =>
          (∀ r, 0 ≤ c' r ∧ c' r ≤ R) ∧
          dualP0Objective α β (dualZ c') (dualU c') (dualW c') ≤ L ∧
          A = oracle (dualZ c') (dualU c') ∧
          subMaxObjective f groups (dualZ c') (dualU c') A ≤ dualW c'
      | EllipsoidResult.infeasible F' =>
          F₀ ⊆ F' ∧ F' ⊆ feasibleSets V b ∧ F'.card ≤ F₀.card + k ∧
          volume (dualPolytope f groups α β F' R L) ≤
            ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card (DualIdx ι) : ℝ) + 1)))) ^ k *
              volume (Matrix.ellipsoid E c) := by
  classical
  intro k
  induction k with
  | zero =>
    intro E c F₀ _ hF₀ hsub
    simp only [ellipsoidLoop, pow_zero, one_mul, add_zero]
    exact ⟨Finset.Subset.rfl, hF₀, le_rfl, measure_mono hsub⟩
  | succ k ih =>
    intro E c F₀ hE hF₀ hsub
    simp only [ellipsoidLoop]
    split_ifs with hneg hhi hobj hsep
    · -- Cut 1: `c j < 0`, cut with `-e_j`.
      set j := Classical.choose hneg
      have hj : c j < 0 := Classical.choose_spec hneg
      set a : DualIdx ι → ℝ := coordCutVec j (-1)
      have ha : a ≠ 0 := coordCutVec_ne_zero j (by norm_num)
      have hE' : (Matrix.centralCutShape E a).PosDef := hE.centralCutShape ha
      have hsub' : dualPolytope f groups α β F₀ R L ⊆
          Matrix.ellipsoid (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) := by
        refine (Set.subset_inter hsub fun x hx ↦ ?_).trans
          (Matrix.ellipsoid_inter_halfspace_subset hE ha c)
        change a ⬝ᵥ x ≤ a ⬝ᵥ c
        rw [coordCutVec_dot, coordCutVec_dot]
        linarith [(hx.1 j).1]
      have hrec := ih _ _ F₀ hE' hF₀ hsub'
      have hvol_lt := (Matrix.volume_ellipsoid_centralCut_lt hE ha c).le
      cases hres : ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) F₀ with
      | feasible c' A => simpa [hres] using hrec
      | infeasible F' =>
        simp only [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, by omega, hrec.2.2.2.trans ?_⟩
        rw [pow_succ, mul_assoc]
        gcongr
    · -- Cut 2: `R < c j`, cut with `+e_j`.
      set j := Classical.choose hhi
      have hj : R < c j := Classical.choose_spec hhi
      set a : DualIdx ι → ℝ := coordCutVec j 1
      have ha : a ≠ 0 := coordCutVec_ne_zero j one_ne_zero
      have hE' : (Matrix.centralCutShape E a).PosDef := hE.centralCutShape ha
      have hsub' : dualPolytope f groups α β F₀ R L ⊆
          Matrix.ellipsoid (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) := by
        refine (Set.subset_inter hsub fun x hx ↦ ?_).trans
          (Matrix.ellipsoid_inter_halfspace_subset hE ha c)
        change a ⬝ᵥ x ≤ a ⬝ᵥ c
        rw [coordCutVec_dot, coordCutVec_dot]
        linarith [(hx.1 j).2]
      have hrec := ih _ _ F₀ hE' hF₀ hsub'
      have hvol_lt := (Matrix.volume_ellipsoid_centralCut_lt hE ha c).le
      cases hres : ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) F₀ with
      | feasible c' A => simpa [hres] using hrec
      | infeasible F' =>
        simp only [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, by omega, hrec.2.2.2.trans ?_⟩
        rw [pow_succ, mul_assoc]
        gcongr
    · -- Cut 3: `dualP0Objective > L`, cut with `polyP0Rhs α β`.
      set a : DualIdx ι → ℝ := polyP0Rhs α β
      have ha : a ≠ 0 := polyP0Rhs_ne_zero α β
      have hE' : (Matrix.centralCutShape E a).PosDef := hE.centralCutShape ha
      have hsub' : dualPolytope f groups α β F₀ R L ⊆
          Matrix.ellipsoid (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) := by
        refine (Set.subset_inter hsub fun x hx ↦ ?_).trans
          (Matrix.ellipsoid_inter_halfspace_subset hE ha c)
        change a ⬝ᵥ x ≤ a ⬝ᵥ c
        rw [polyP0Rhs_dot, polyP0Rhs_dot]
        linarith [hx.2.1]
      have hrec := ih _ _ F₀ hE' hF₀ hsub'
      have hvol_lt := (Matrix.volume_ellipsoid_centralCut_lt hE ha c).le
      cases hres : ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) F₀ with
      | feasible c' A => simpa [hres] using hrec
      | infeasible F' =>
        simp only [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, by omega, hrec.2.2.2.trans ?_⟩
        rw [pow_succ, mul_assoc]
        gcongr
    · -- Feasible certificate found!
      push Not at hneg hhi hobj
      exact ⟨fun r ↦ ⟨hneg r, hhi r⟩, hobj, rfl, hsep⟩
    · -- Cut 4: `SubMax` constraint for `A` violated, add `A` to `F₀` and cut with `subsetCutVec`.
      set A := oracle (dualZ c) (dualU c)
      set a : DualIdx ι → ℝ := subsetCutVec groups A
      have ha : a ≠ 0 := subsetCutVec_ne_zero groups A
      have hE' : (Matrix.centralCutShape E a).PosDef := hE.centralCutShape ha
      have hF₁ : insert A F₀ ⊆ feasibleSets V b :=
        Finset.insert_subset_iff.mpr ⟨horacle_mem _ _, hF₀⟩
      have hsub' : dualPolytope f groups α β (insert A F₀) R L ⊆
          Matrix.ellipsoid (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) := by
        have hsub0 : dualPolytope f groups α β (insert A F₀) R L ⊆ Matrix.ellipsoid E c :=
          (dualPolytope_anti (Finset.subset_insert A F₀) R L).trans hsub
        refine (Set.subset_inter hsub0 fun x hx ↦ ?_).trans
          (Matrix.ellipsoid_inter_halfspace_subset hE ha c)
        change a ⬝ᵥ x ≤ a ⬝ᵥ c
        rw [subsetCutVec_dot, subsetCutVec_dot]
        have hxA := hx.2.2 A (Finset.mem_insert_self A F₀)
        rw [subMaxObjective_eq] at hxA hsep
        linarith
      have hrec := ih _ _ (insert A F₀) hE' hF₁ hsub'
      have hvol_lt := (Matrix.volume_ellipsoid_centralCut_lt hE ha c).le
      cases hres : ellipsoidLoop f groups α β oracle R L k
          (Matrix.centralCutShape E a) (Matrix.centralCutCenter E c a) (insert A F₀) with
      | feasible c' A' => simpa [hres] using hrec
      | infeasible F' =>
        simp only [hres] at hrec
        have hcard_ins : (insert A F₀).card ≤ F₀.card + 1 := Finset.card_insert_le A F₀
        refine ⟨(Finset.subset_insert A F₀).trans hrec.1, hrec.2.1, by omega, hrec.2.2.2.trans ?_⟩
        rw [pow_succ, mul_assoc]
        gcongr

/-- Explicit Ellipsoid iteration count `K` ensuring the final ellipsoid volume is strictly smaller
than `ρ^d`. Depends only on `d = 2m + 1`, `R`, and `ρ` (logarithmic in `R / ρ`, polynomial in `m`,
independent of `|\mathcal{F}|`). -/
noncomputable def ellipsoidIterCount (d : ℕ) (R ρ : ℝ) : ℕ :=
  ⌈2 * ((d : ℝ) + 1) * (d : ℝ) * Real.log (2 * R * Real.sqrt (d : ℝ) / ρ)⌉₊ + 1

/-- **Ellipsoid test soundness**: with `K = ellipsoidIterCount (2m + 1) R ρ`,
- if `ellipsoidTest` returns `.feasible c A`, then `c ∈ [0, R]^{2m+1}`, `dualObj(c) ≤ L`, and
  `SubMax(z, u, A) ≤ w`;
- if `ellipsoidTest` returns `.infeasible F'`, then `F' ⊆ feasibleSets V b`, `|F'| ≤ K`, and
  `dualPolytope f groups α β F' R₀ (L - η) = ∅`. -/
theorem ellipsoidTest_spec (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    {b : ℕ} (oracle : (ι → ℝ) → (ι → ℝ) → Finset V)
    (horacle_mem : ∀ z u, oracle z u ∈ feasibleSets V b)
    {R₀ L η : ℝ} (hR₀ : 0 ≤ R₀) (hη : 0 < η) :
    let d := Fintype.card (DualIdx ι)
    let ρ := η / slackScale α β b
    let R := R₀ + ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ + 1
    let K := ellipsoidIterCount d R ρ
    match ellipsoidTest f groups α β oracle R L K with
    | EllipsoidResult.feasible c A =>
        (∀ r, 0 ≤ c r ∧ c r ≤ R) ∧
        dualP0Objective α β (dualZ c) (dualU c) (dualW c) ≤ L ∧
        A = oracle (dualZ c) (dualU c) ∧
        subMaxObjective f groups (dualZ c) (dualU c) A ≤ dualW c
    | EllipsoidResult.infeasible F' =>
        F' ⊆ feasibleSets V b ∧ F'.card ≤ K ∧
        dualPolytope f groups α β F' R₀ (L - η) = ∅ := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  intro d ρ R K
  have hd_pos : 0 < d := by
    have hcard : d = 2 * Fintype.card ι + 1 := card_dualIdx
    omega
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hρ_pos : 0 < ρ := div_pos hη (slackScale_pos α β b)
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ := by positivity
    dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  set r₀ : ℝ := R * Real.sqrt (d : ℝ)
  have hr₀_pos : 0 < r₀ := mul_pos hR_pos (Real.sqrt_pos.mpr hd_real)
  have hE0_pd : ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)).PosDef :=
    Matrix.PosDef.sq_smul_one hr₀_pos.ne'
  have hE0_sub : dualPolytope f groups α β ∅ R L ⊆
      Matrix.ellipsoid ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)) 0 := by
    intro x hx
    rw [Matrix.ellipsoid_sq_smul_one hr₀_pos.ne' 0]
    change (x - 0) ⬝ᵥ (x - 0) ≤ r₀ ^ 2
    simp only [sub_zero, dotProduct]
    calc ∑ r : DualIdx ι, x r * x r
        ≤ ∑ _r : DualIdx ι, R ^ 2 := Finset.sum_le_sum fun r _ ↦ by
          have := hx.1 r; nlinarith
      _ = (d : ℝ) * R ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = r₀ ^ 2 := by
          dsimp only [r₀]
          rw [mul_pow, Real.sq_sqrt hd_real.le]
          ring
  have hloop := ellipsoidLoop_spec f groups α β oracle horacle_mem R L K
    ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)) 0 ∅ hE0_pd (Finset.empty_subset _) hE0_sub
  have hE0_eq : (Matrix.of fun i j : DualIdx ι ↦ by classical exact if i = j then r₀ ^ 2 else 0) =
      (r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  dsimp only [ellipsoidTest]
  rw [hE0_eq]
  cases hres : ellipsoidLoop f groups α β oracle R L K
      ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)) 0 ∅ with
  | feasible c A =>
    simpa [hres] using hloop
  | infeasible F' =>
    simp only [hres, Finset.card_empty, zero_add] at hloop
    refine ⟨hloop.2.1, hloop.2.2.1, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro y₀ hy₀
    have hvol_lb := volume_dualPolytope_ge_of_mem hloop.2.1 hη hy₀
    have hvol_E0 : volume (Matrix.ellipsoid ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)) 0) ≤
        ENNReal.ofReal ((2 * r₀) ^ d) := by
      rw [Matrix.volume_ellipsoid_sq_smul_one hr₀_pos 0]
      have h1 : volume (Matrix.ellipsoid (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ) 0) ≤
          ENNReal.ofReal (2 ^ d) := volume_ellipsoid_one_zero_le_two_pow
      calc ENNReal.ofReal (r₀ ^ d) *
              volume (Matrix.ellipsoid (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ) 0)
          ≤ ENNReal.ofReal (r₀ ^ d) * ENNReal.ofReal (2 ^ d) := by gcongr
        _ = ENNReal.ofReal ((2 * r₀) ^ d) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr₀_pos.le _), ← mul_pow, mul_comm]
    have hK_strict : 2 * ((d : ℝ) + 1) * (d : ℝ) * Real.log (2 * r₀ / ρ) < (K : ℝ) := by
      have harg_eq : 2 * r₀ / ρ = 2 * R * Real.sqrt (d : ℝ) / ρ := by
        dsimp only [r₀]; ring
      have hceil : 2 * ((d : ℝ) + 1) * (d : ℝ) * Real.log (2 * R * Real.sqrt (d : ℝ) / ρ) ≤
          (⌈2 * ((d : ℝ) + 1) * (d : ℝ) * Real.log (2 * R * Real.sqrt (d : ℝ) / ρ)⌉₊ : ℝ) :=
        Nat.le_ceil _
      rw [harg_eq]
      dsimp only [K, ellipsoidIterCount]
      push_cast
      linarith
    have hexp_lt : Real.exp (-(K : ℝ) / (2 * ((d : ℝ) + 1))) * (2 * r₀) ^ d < ρ ^ d := by
      have h2d1 : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
      have hlog_lt : (d : ℝ) * Real.log (2 * r₀ / ρ) < (K : ℝ) / (2 * ((d : ℝ) + 1)) := by
        rw [lt_div_iff₀ h2d1]
        linarith
      have hrat_pos : 0 < 2 * r₀ / ρ := div_pos (by positivity) hρ_pos
      have hpow_lt : (2 * r₀ / ρ) ^ d < Real.exp ((K : ℝ) / (2 * ((d : ℝ) + 1))) := by
        have h1 : (2 * r₀ / ρ) ^ d = Real.exp ((d : ℝ) * Real.log (2 * r₀ / ρ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hrat_pos]
          ring_nf
        rw [h1]
        exact Real.exp_lt_exp.mpr hlog_lt
      have hneg : Real.exp (-(K : ℝ) / (2 * ((d : ℝ) + 1))) *
          Real.exp ((K : ℝ) / (2 * ((d : ℝ) + 1))) = 1 := by
        rw [← Real.exp_add]
        have : -(K : ℝ) / (2 * ((d : ℝ) + 1)) + (K : ℝ) / (2 * ((d : ℝ) + 1)) = 0 := by ring
        rw [this, Real.exp_zero]
      have hmul := mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos (-(K : ℝ) / (2 * ((d : ℝ) + 1))))
      rw [hneg, div_pow] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul (pow_pos hρ_pos d)
      rw [mul_assoc, div_mul_cancel₀ _ (pow_pos hρ_pos d).ne', one_mul] at hmul2
      exact hmul2
    have hvol_lt : ENNReal.ofReal (Real.exp (-1 / (2 * ((d : ℝ) + 1)))) ^ K *
        volume (Matrix.ellipsoid ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)) 0) <
        ENNReal.ofReal (ρ ^ d) := by
      have hpow_eq : ENNReal.ofReal (Real.exp (-1 / (2 * ((d : ℝ) + 1)))) ^ K =
          ENNReal.ofReal (Real.exp (-(K : ℝ) / (2 * ((d : ℝ) + 1)))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        ring
      rw [hpow_eq]
      calc ENNReal.ofReal (Real.exp (-(K : ℝ) / (2 * ((d : ℝ) + 1)))) *
              volume (Matrix.ellipsoid ((r₀ ^ 2) • (1 : Matrix (DualIdx ι) (DualIdx ι) ℝ)) 0)
          ≤ ENNReal.ofReal (Real.exp (-(K : ℝ) / (2 * ((d : ℝ) + 1)))) *
              ENNReal.ofReal ((2 * r₀) ^ d) := by gcongr
        _ = ENNReal.ofReal (Real.exp (-(K : ℝ) / (2 * ((d : ℝ) + 1))) * (2 * r₀) ^ d) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
        _ < ENNReal.ofReal (ρ ^ d) := ENNReal.ofReal_lt_ofReal_iff (pow_pos hρ_pos d) |>.mpr hexp_lt
    exact not_le_of_gt hvol_lt (hvol_lb.trans hloop.2.2.2)

/-- **Explicit polynomial complexity bound for `ellipsoidIterCount`**: if `d = 2m + 1`,
`R ≤ 2^P`, and `1 / ρ ≤ 2^Q`, then `ellipsoidIterCount d R ρ ≤ 2(d + 1) d (P + Q + d + 2) + 2`
— polynomial in `m` and the bit-lengths `P, Q`, with zero dependence on `|\mathcal{F}|`. -/
theorem ellipsoidIterCount_poly_bound {d P Q : ℕ} {R ρ : ℝ}
    (hd : 1 ≤ d) (hR : 0 < R) (hρ : 0 < ρ)
    (hR_le : R ≤ (2 : ℝ) ^ P) (hρ_inv : 1 / ρ ≤ (2 : ℝ) ^ Q) :
    ellipsoidIterCount d R ρ ≤ 2 * (d + 1) * d * (P + Q + d + 2) + 2 := by
  unfold ellipsoidIterCount
  have hsqrt : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have h1 : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsq : (Real.sqrt (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    exact h1.trans h2
  have harg : 2 * R * Real.sqrt (d : ℝ) / ρ ≤ (2 : ℝ) ^ (P + Q + d + 1) := by
    have hmul1 : 2 * R * Real.sqrt (d : ℝ) ≤ 2 * (2 : ℝ) ^ P * (2 : ℝ) ^ d := by
      have h1 : 2 * R ≤ 2 * (2 : ℝ) ^ P := by linarith
      exact mul_le_mul h1 hsqrt (Real.sqrt_nonneg _) (by positivity)
    have hmul2 : 2 * R * Real.sqrt (d : ℝ) / ρ = (2 * R * Real.sqrt (d : ℝ)) * (1 / ρ) := by ring
    rw [hmul2]
    calc (2 * R * Real.sqrt (d : ℝ)) * (1 / ρ)
        ≤ (2 * (2 : ℝ) ^ P * (2 : ℝ) ^ d) * (2 : ℝ) ^ Q :=
          mul_le_mul hmul1 hρ_inv (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (P + Q + d + 1) := by
          simp only [pow_add, pow_one]; ring
  have hlog : Real.log (2 * R * Real.sqrt (d : ℝ) / ρ) ≤ ((P + Q + d + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (2 * R * Real.sqrt (d : ℝ) / ρ) ≤ Real.log ((2 : ℝ) ^ (P + Q + d + 1)) :=
      Real.log_le_log (by positivity) harg
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (P + Q + d + 1))
    linarith
  have hceil_le : ⌈2 * ((d : ℝ) + 1) * (d : ℝ) * Real.log (2 * R * Real.sqrt (d : ℝ) / ρ)⌉₊ ≤
      2 * (d + 1) * d * (P + Q + d + 2) + 1 := by
    apply Nat.ceil_le.mpr
    have hnonneg : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) * (d : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog hnonneg
    push_cast at hmul ⊢
    nlinarith
  omega

end EllipsoidCore

end Papers.arxiv_2304_04700

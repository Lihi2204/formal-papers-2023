module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2309_06220.CoordinateChange
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Isotropic Subspace Normal Forms and Congruence Stabilizers

Constructive `GL_4(k)` normal forms for `1`-, `2`-, and `3`-dimensional totally `G`-isotropic
subspaces of `k⁶`, characterization of rank-`1` quadratic forms `PGL_4`-equivalent to `z_{34}^2`,
and the congruence stabilizer criterion over discrete valuation rings, proved under standard Lean
axioms from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2 Jacobians*
(`arXiv:2309.06220`, Sections 2, 3, and 5).
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2309_06220
open scoped Matrix

/-! ### 1. Constructive `GL_4` Normal Forms for Totally `G`-Isotropic Subspaces -/
section IsotropicNormalForms

private theorem span01_eq {k : Type*} [Field k] :
    Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} = spanFin6 {0, 1} := by
  rw [spanFin6_def]; congr 1; ext; simp

private theorem span4_2_eq {k : Type*} [Field k] :
    Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} = spanFin4 2 := by
  rw [spanFin4_def]; congr 1; ext v
  exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩],
    by rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp at hi ⊢⟩

private theorem wedge2_inv_mulVec {k : Type*} [Field k] (P : GL (Fin 4) k) (z : Fin 6 → k) :
    wedge2 P⁻¹.1 *ᵥ (wedge2 P.1 *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, ← wedge2_mul, P.inv_mul, wedge2_one, Matrix.one_mulVec]

/-- Mapping a subspace by `wedge2 P` preserves total `G`-isotropy. -/
theorem isTotallyIsotropic_map_wedge2 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) (P : GL (Fin 4) k) :
    QuadraticMap.IsTotallyIsotropic (kleinG k) (W.map (wedge2 P.1).mulVecLin) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]; rintro _ ⟨w, hw, rfl⟩
  simpa [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hiso.apply_eq_zero hw] using
    congrArg (fun Q : QuadraticForm k (Fin 6 → k) ↦ Q w) (kleinG_comp_wedge2 P.1)

private theorem exists_gl_map_eq_span_e0_e1 {k : Type*} [Field k]
    (V : Submodule k (Fin 4 → k)) (hV : Module.finrank k V = 2) :
    ∃ P : GL (Fin 4) k, V.map P.1.mulVecLin = Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
  obtain ⟨U, hVU⟩ := Submodule.exists_isCompl V; have hU : Module.finrank k U = 2 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq V U
    rw [hVU.sup_eq_top, hVU.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hV]
      at this; omega
  let eV := LinearEquiv.ofFinrankEq V (Fin 2 → k) (by rw [hV, Module.finrank_fin_fun])
  let eU := LinearEquiv.ofFinrankEq U (Fin 2 → k) (by rw [hU, Module.finrank_fin_fun])
  let f4 : ((Fin 2 → k) × (Fin 2 → k)) ≃ₗ[k] (Fin 4 → k) :=
    { toFun := fun p ↦ ![p.1 0, p.1 1, p.2 0, p.2 1], invFun := fun v ↦ (![v 0, v 1], ![v 2, v 3])
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl)
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }
  let e := (Submodule.prodEquivOfIsCompl V U hVU).symm.trans ((eV.prodCongr eU).trans f4)
  let P := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hP : P.1.mulVecLin = e.toLinearMap := LinearMap.ext fun x ↦ LinearMap.congr_fun
    (congrArg (fun g : LinearMap.GeneralLinearGroup k (Fin 4 → k) ↦
      (g : (Fin 4 → k) →ₗ[k] (Fin 4 → k))) (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)) x
  have hs (a : V) : (Submodule.prodEquivOfIsCompl V U hVU).symm a.1 = (a, 0) :=
    (Submodule.prodEquivOfIsCompl V U hVU).symm_apply_eq.mpr (by simp)
  refine ⟨P, ?_⟩; rw [hP, span4_2_eq]; ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_spanFin4_iff]; constructor
  · rintro ⟨x, hx, rfl⟩ i hi; fin_cases i <;> simp at hi <;> simp [e, hs ⟨x, hx⟩, f4]
  · intro hy; refine ⟨(eV.symm ![y 0, y 1]).1, (eV.symm ![y 0, y 1]).2, ?_⟩
    ext i; fin_cases i <;>
      simp [e, hs (eV.symm ![y 0, y 1]), f4, hy 2 (by decide), hy 3 (by decide)]

/-- Constructive coordinate change for a `1`-dimensional totally `G`-isotropic subspace. -/
theorem exists_gl_wedge2_map_eq_e0 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 1) (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) :
    ∃ P : GL (Fin 4) k, W.map (wedge2 P.1).mulVecLin = Submodule.span k {Pi.single 0 1} := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hW; omega)
  have hWspan : W = Submodule.span k {w} := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)
    (by rw [finrank_span_singleton hw_ne, hW])).symm
  have hV0 : subspaceV0 W = LinearMap.ker (altMatrix (bG k *ᵥ w)).mulVecLin := by
    ext v; rw [mem_subspaceV0_iff, hWspan]; simp only [Submodule.mem_span_singleton,
      forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ← ι_mul_bivectorToExt_eq_zero_iff]
    exact ⟨fun h ↦ by simpa using h 1, fun h c ↦ by rw [map_smul, Algebra.mul_smul_comm, h,
      smul_zero]⟩
  have hrange : LinearMap.range (altMatrix w).mulVecLin ≤ subspaceV0 W := by
    have halt : altMatrix (bG k *ᵥ w) * altMatrix w = -(kleinG k w) • 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, bG_mulVec]
      fin_cases i <;> fin_cases j <;> simp [altMatrix_apply, kleinG_apply] <;> ring
    rw [hV0]; rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      halt, hiso.apply_eq_zero hw_mem, neg_zero, zero_smul, Matrix.zero_mulVec]
  have two_le (u : Fin 6 → k) (hu : u ≠ 0) :
      2 ≤ Module.finrank k (LinearMap.range (altMatrix u).mulVecLin) := by
    obtain ⟨p, hp⟩ : ∃ p : Fin 6, u p ≠ 0 := by by_contra! h0; exact hu (funext h0)
    let a := (pairOfFin6 p).1.1; let b := (pairOfFin6 p).1.2
    let v := ![altMatrix u *ᵥ Pi.single a 1, altMatrix u *ᵥ Pi.single b 1]
    have hli : LinearIndependent k v := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h1 : g 0 • v 0 + g 1 • v 1 = 0 := by simpa [Fin.sum_univ_two] using hg
      have ha := congrFun h1 a; have hb := congrFun h1 b
      fin_cases i
      · simpa [v, a, b, hp] using hb
      · simpa [v, a, b, hp] using ha
    exact (by rw [Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin] :
      2 = Module.finrank k (Submodule.span k (Set.range v))).trans_le <| Submodule.finrank_mono
      (Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; fin_cases i <;> exact ⟨_, rfl⟩)
  have hbw_ne : bG k *ᵥ w ≠ 0 :=
    fun h ↦ hw_ne <| by simpa [Matrix.mulVec_mulVec] using congrArg (bG k *ᵥ ·) h
  have hge2 := (two_le w hw_ne).trans (Submodule.finrank_mono hrange)
  have hle2 : Module.finrank k (subspaceV0 W) ≤ 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (altMatrix (bG k *ᵥ w)).mulVecLin
    rw [Module.finrank_fin_fun, ← hV0] at hrk; have := two_le (bG k *ᵥ w) hbw_ne; omega
  obtain ⟨P, hP⟩ := exists_gl_map_eq_span_e0_e1 (subspaceV0 W) (by omega)
  exact ⟨P, (lemma_cc_one W hW P).mpr hP⟩

/-- Constructive coordinate change for a `2`-dimensional totally `G`-isotropic subspace. -/
theorem exists_gl_wedge2_map_eq_e01 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 2) (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) :
    ∃ P : GL (Fin 4) k,
      W.map (wedge2 P.1).mulVecLin = Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
  obtain ⟨w₁, hw₁_mem, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hW; omega)
  let W₀ := Submodule.span k {w₁}
  have hW₀_le : W₀ ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hw₁_mem
  obtain ⟨P₁, hP₁⟩ :=
    exists_gl_wedge2_map_eq_e0 W₀ (finrank_span_singleton hw₁_ne) (hiso.mono hW₀_le)
  let W₁ := W.map (wedge2 P₁.1).mulVecLin
  have hW₁_dim : Module.finrank k W₁ = 2 := by dsimp [W₁]; rw [finrank_map_wedge2, hW]
  have hW₁_iso := isTotallyIsotropic_map_wedge2 W hiso P₁
  have he0_mem : Pi.single 0 (1 : k) ∈ W₁ :=
    (hP₁ ▸ Submodule.map_mono hW₀_le) (Submodule.mem_span_singleton_self _)
  obtain ⟨w, hw_mem, hw_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle : W₁ ≤ _ ↦ by
    have := (Submodule.finrank_mono hle).trans
      (finrank_span_singleton (by simp : (Pi.single 0 (1 : k) : Fin 6 → k) ≠ 0)).le; omega)
  let w' := w - w 0 • Pi.single 0 1
  have hw'_mem : w' ∈ W₁ := W₁.sub_mem hw_mem (W₁.smul_mem _ he0_mem)
  have hw'_ne : w' ≠ 0 := fun h ↦ hw_nmem <|
    by rw [sub_eq_zero.mp h]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hw'0 : w' 0 = 0 := by simp [w']
  have hw'5 : w' 5 = 0 := by simpa [polar_kleinG] using hW₁_iso.polar_eq_zero he0_mem hw'_mem
  have hdet0 : w' 1 * w' 4 = w' 2 * w' 3 := by
    have hg := hW₁_iso.apply_eq_zero hw'_mem
    simp only [kleinG_apply, hw'0, hw'5, mul_zero, zero_sub] at hg
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hg]; ring)
  have hfact : ∃ u₀ u₁ v₂ v₃ : k, (u₀ ≠ 0 ∨ u₁ ≠ 0) ∧ (v₂ ≠ 0 ∨ v₃ ≠ 0) ∧
      w' 1 = u₀ * v₂ ∧ w' 2 = u₁ * v₂ ∧ w' 3 = u₀ * v₃ ∧ w' 4 = u₁ * v₃ := by
    by_cases h1 : w' 1 ≠ 0
    · exact ⟨w' 1, w' 2, 1, w' 3 / w' 1, Or.inl h1, Or.inl one_ne_zero, by simp, by simp,
        by field_simp, by field_simp; rw [mul_comm, hdet0]⟩
    · by_cases h2 : w' 2 ≠ 0
      · exact ⟨w' 1, w' 2, 1, w' 4 / w' 2, Or.inr h2, Or.inl one_ne_zero, by simp, by simp,
          by field_simp; rw [mul_comm, hdet0], by field_simp⟩
      · have h34 : w' 3 ≠ 0 ∨ w' 4 ≠ 0 := by
          by_contra! h0; exact hw'_ne (by ext i; fin_cases i <;> simp [hw'0, hw'5,
            not_not.mp h1, not_not.mp h2, h0.1, h0.2])
        exact ⟨w' 3, w' 4, 0, 1, h34, Or.inr one_ne_zero, by simp [not_not.mp h1],
          by simp [not_not.mp h2], by simp, by simp⟩
  rcases hfact with ⟨u₀, u₁, v₂, v₃, hu, hv, e1, e2, e3, e4⟩
  have hbez (a b : k) (hab : a ≠ 0 ∨ b ≠ 0) : ∃ p q : k, a * q - b * p = 1 :=
    hab.elim (fun ha ↦ ⟨0, a⁻¹, by simp [ha]⟩) fun hb ↦ ⟨-b⁻¹, 0, by simp [hb]⟩
  obtain ⟨p₀, p₁, hp⟩ := hbez u₀ u₁ hu; obtain ⟨q₂, q₃, hq⟩ := hbez v₂ v₃ hv
  let Q₀ : Matrix (Fin 4) (Fin 4) k :=
    ![![u₀, p₀, 0, 0], ![u₁, p₁, 0, 0], ![0, 0, v₂, q₂], ![0, 0, v₃, q₃]]
  have hQ₀_det : Q₀.det = 1 := by
    have hblk : Q₀.reindex (@finSumFinEquiv 2 2).symm (@finSumFinEquiv 2 2).symm =
        Matrix.fromBlocks (Matrix.of ![![u₀, p₀], ![u₁, p₁]]) 0 0
          (Matrix.of ![![v₂, q₂], ![v₃, q₃]]) := by
      ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.det_reindex_self (@finSumFinEquiv 2 2).symm Q₀, hblk, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fin_two, Matrix.det_fin_two]
    dsimp; rw [mul_comm p₀ u₁, mul_comm q₂ v₃, hp, hq, one_mul]
  let Q := Matrix.GeneralLinearGroup.mk'' Q₀ (by rw [isUnit_iff_ne_zero, hQ₀_det]; simp)
  have hQ0 : wedge2 Q.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    ext i; rw [show Q.1 = Q₀ from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp_rw [wedge2_apply]
    fin_cases i
    · simpa [Q₀, mul_comm p₀ u₁] using hp
    all_goals simp [Q₀]
  have hQ1 : wedge2 Q.1 *ᵥ Pi.single 1 1 = w' := by
    ext i; rw [show Q.1 = Q₀ from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp_rw [wedge2_apply]; fin_cases i <;> simp [Q₀, hw'0, hw'5, e1, e2, e3, e4]
  refine ⟨Q⁻¹ * P₁, ?_⟩
  rw [show W.map (wedge2 (Q⁻¹ * P₁).1).mulVecLin = W₁.map (wedge2 (Q⁻¹).1).mulVecLin by
    simp [wedge2_mul, Matrix.mulVecLin_mul, Submodule.map_comp, W₁]]
  refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    (by rw [span01_eq, finrank_spanFin6, finrank_map_wedge2, hW₁_dim]; decide)).symm
  rintro _ (rfl | rfl)
  · exact ⟨Pi.single 0 1, he0_mem, (congrArg (wedge2 (Q⁻¹).1 *ᵥ ·) hQ0.symm).trans
      (wedge2_inv_mulVec Q _)⟩
  · exact ⟨w', hw'_mem, (congrArg (wedge2 (Q⁻¹).1 *ᵥ ·) hQ1.symm).trans (wedge2_inv_mulVec Q _)⟩

/-- Constructive coordinate change for a `3`-dimensional totally `G`-isotropic subspace. -/
theorem exists_gl_wedge2_map_eq_e012_or_e013 {k : Type*} [Field k] (W : Submodule k (Fin 6 → k))
    (hW : Module.finrank k W = 3) (hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) W) :
    ∃ P : GL (Fin 4) k, W.map (wedge2 P.1).mulVecLin =
          Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} ∨
        W.map (wedge2 P.1).mulVecLin =
          Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 3 1} := by
  let bW := Module.finBasisOfFinrankEq k W hW
  let W₀ : Submodule k (Fin 6 → k) := Submodule.span k {(bW 0).1, (bW 1).1}
  have hW₀_le : W₀ ≤ W := Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> exact (bW _).2)
  have hli₀ : LinearIndependent k ![(bW 0).1, (bW 1).1] := Fintype.linearIndependent_iff.mpr
    fun g hg i ↦ by
      have hc := (Fintype.linearIndependent_iff.mp bW.linearIndependent) ![g 0, g 1, 0]
        (Subtype.ext <| by simpa [Fin.sum_univ_three, Fin.sum_univ_two, add_assoc] using hg)
      fin_cases i <;> [exact hc 0; exact hc 1]
  have hW₀_dim : Module.finrank k W₀ = 2 := by
    have hr : ({(bW 0).1, (bW 1).1} : Set (Fin 6 → k)) = Set.range ![(bW 0).1, (bW 1).1] := by
      ext x; simp [or_comm]
    change Module.finrank k (Submodule.span k {(bW 0).1, (bW 1).1}) = 2
    rw [hr, Module.finrank_eq_card_basis (Module.Basis.span hli₀), Fintype.card_fin]
  obtain ⟨P, hP⟩ := exists_gl_wedge2_map_eq_e01 W₀ hW₀_dim (hiso.mono hW₀_le)
  let W₁ := W.map (wedge2 P.1).mulVecLin
  have hW₁_dim : Module.finrank k W₁ = 3 := by dsimp [W₁]; rw [finrank_map_wedge2, hW]
  have hW₁_iso := isTotallyIsotropic_map_wedge2 W hiso P
  have hsub01 : Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} ≤ W₁ :=
    hP ▸ Submodule.map_mono hW₀_le
  have he0 : Pi.single 0 (1 : k) ∈ W₁ := hsub01 (Submodule.subset_span (by simp))
  have he1 : Pi.single 1 (1 : k) ∈ W₁ := hsub01 (Submodule.subset_span (by simp))
  obtain ⟨w, hw_mem, hw_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle : W₁ ≤ _ ↦ by
    have h2 : Module.finrank k
        (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1}) ≤ 2 := by
      rw [span01_eq, finrank_spanFin6]; decide
    have := (Submodule.finrank_mono hle).trans h2; omega)
  let w' := w - w 0 • Pi.single 0 1 - w 1 • Pi.single 1 1
  have hw'_mem : w' ∈ W₁ := W₁.sub_mem (W₁.sub_mem hw_mem (W₁.smul_mem _ he0)) (W₁.smul_mem _ he1)
  have hw'_ne : w' ≠ 0 := fun h ↦ hw_nmem <| by
    rw [show w = w' + w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 from by dsimp [w']; abel, h,
      zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hw'0 : w' 0 = 0 := by simp [w']
  have hw'1 : w' 1 = 0 := by simp [w']
  have hw'5 : w' 5 = 0 := by simpa [polar_kleinG] using hW₁_iso.polar_eq_zero he0 hw'_mem
  have hw'4 : w' 4 = 0 := by simpa [polar_kleinG] using hW₁_iso.polar_eq_zero he1 hw'_mem
  have h23 : w' 2 * w' 3 = 0 := by
    simpa [kleinG_apply, hw'0, hw'1, hw'4, hw'5] using hW₁_iso.apply_eq_zero hw'_mem
  have hfinish (j : Fin 6) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hj : Pi.single j (1 : k) ∈ W₁) :
      W₁ = Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single j 1} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro _ (rfl | rfl | rfl) <;> assumption)) ?_).symm
    rw [show Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1, Pi.single j 1} =
        spanFin6 {0, 1, j} by rw [spanFin6_def]; congr 1; ext; simp,
      finrank_spanFin6, hW₁_dim, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hj0.symm, hj1.symm]
  refine ⟨P, ?_⟩; rcases mul_eq_zero.mp h23 with h2 | h3
  · have hne3 : w' 3 ≠ 0 :=
      fun h3 ↦ hw'_ne (by ext i; fin_cases i <;> simp [hw'0, hw'1, h2, h3, hw'4, hw'5])
    exact Or.inr (hfinish 3 (by decide) (by decide) ((by ext i; fin_cases i <;>
      simp [hw'0, hw'1, h2, hw'4, hw'5, hne3] : (w' 3)⁻¹ • w' = Pi.single 3 1) ▸
      W₁.smul_mem _ hw'_mem))
  · have hne2 : w' 2 ≠ 0 :=
      fun h2 ↦ hw'_ne (by ext i; fin_cases i <;> simp [hw'0, hw'1, h2, h3, hw'4, hw'5])
    exact Or.inl (hfinish 2 (by decide) (by decide) ((by ext i; fin_cases i <;>
      simp [hw'0, hw'1, h3, hw'4, hw'5, hne2] : (w' 2)⁻¹ • w' = Pi.single 2 1) ▸
      W₁.smul_mem _ hw'_mem))

/-- Characterization of rank-`1` forms `PGL_4`-equivalent to `z_{34}^2`. -/
theorem exists_gl_pglAct_eq_z34_sq_iff {k : Type*} [Field k]
    (H : QuadraticForm k (Fin 6 → k)) (h1 : rankQuad H = 1) :
    (∃ P : GL (Fin 4) k, (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin = QuadraticMap.proj 5 5) ↔
      QuadraticMap.IsTotallyIsotropic (kleinG k) (orthoG (kerQuad H)) := by
  have hker_proj : kerQuad (QuadraticMap.proj (R := k) (n := Fin 6) 5 5) =
      spanFin6 {0, 1, 2, 3, 4} := by
    ext z; simp only [mem_kerQuad_iff, QuadraticMap.proj_apply, mul_eq_zero, or_self,
      LinearMap.ext_iff, LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar, Pi.add_apply, mem_spanFin6_iff]
    exact ⟨fun ⟨hz, _⟩ i hi ↦ by fin_cases i <;> simp at hi; exact hz,
      fun hz ↦ ⟨hz 5 (by decide), fun y ↦ by simp [hz 5 (by decide)]⟩⟩
  constructor
  · rintro ⟨P, hP⟩
    have hmap : (kerQuad H).map (wedge2 P⁻¹.1).mulVecLin = spanFin6 {0, 1, 2, 3, 4} := by
      rw [← comap_wedge2_eq_map_inv, ← kerQuad_comp_wedge2, ← hker_proj, ← hP]
      ext z; simp [QuadraticMap.polar_smul, LinearMap.ext_iff,
        inv_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P)]
    have hback := isTotallyIsotropic_map_wedge2 _ ((by rw [← orthoG_map_wedge2, hmap,
      orthoG_span04] : (orthoG (kerQuad H)).map
      (wedge2 P⁻¹.1).mulVecLin = Submodule.span k {Pi.single 0 1}) ▸
      (QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr (by simp) :
        QuadraticMap.IsTotallyIsotropic (kleinG k) (Submodule.span k {Pi.single 0 (1 : k)}))) P
    rwa [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul, P.mul_inv, wedge2_one,
      Matrix.mulVecLin_one, Submodule.map_id] at hback
  · intro hiso
    obtain ⟨Q, hQ⟩ := exists_gl_wedge2_map_eq_e0 (orthoG (kerQuad H)) (by
      have := finrank_kerQuad_add_rankQuad_eq_six H; have := finrank_orthoG_add (kerQuad H)
      omega) hiso
    let P₀ := Q⁻¹; let H₀ := H.comp (wedge2 P₀.1).mulVecLin
    have hker_H0 : kerQuad H₀ = spanFin6 {0, 1, 2, 3, 4} := by
      rw [show H₀ = H.comp (wedge2 P₀.1).mulVecLin from rfl, kerQuad_comp_wedge2,
        show (kerQuad H).comap (wedge2 P₀.1).mulVecLin = (kerQuad H).map (wedge2 Q.1).mulVecLin by
          simpa [P₀] using comap_wedge2_eq_map_inv (kerQuad H) P₀]
      have h' := congrArg orthoG (by rw [orthoG_map_wedge2, hQ, ← orthoG_span04] :
        orthoG ((kerQuad H).map (wedge2 Q.1).mulVecLin) = orthoG (spanFin6 {0, 1, 2, 3, 4}))
      rwa [orthoG_orthoG, orthoG_orthoG] at h'
    obtain ⟨ℓ, c₀, hℓ_ne, hker_ℓ, hform⟩ := kerQuad_rankQuad_eq_one_exists_sq H₀
      (by dsimp [H₀]; rw [rankQuad_comp_wedge2]; exact h1)
    have hℓ_eq (z : Fin 6 → k) : ℓ z = z 5 * ℓ (Pi.single 5 1) := by
      have hz : z - z 5 • Pi.single 5 (1 : k) ∈ LinearMap.ker ℓ := by
        rw [hker_ℓ, hker_H0, mem_spanFin6_iff]; intro i hi; fin_cases i <;> simp at hi; simp
      simpa [sub_eq_zero] using hz
    have hℓ5_ne : ℓ (Pi.single 5 1) ≠ 0 :=
      fun h0 ↦ hℓ_ne <| LinearMap.ext fun z ↦ by rw [hℓ_eq z, h0, mul_zero]; rfl
    let a := Units.mk0 (c₀.1 * (ℓ (Pi.single 5 1)) ^ 2)
      (mul_ne_zero c₀.ne_zero (pow_ne_zero 2 hℓ5_ne))
    let u := P₀.det⁻¹ * a; let D₀ : Matrix (Fin 4) (Fin 4) k := Matrix.diagonal ![u.1, 1, 1, 1]
    have hD₀_det : D₀.det = u.1 := by simp [D₀, Fin.prod_univ_four]
    let D := Matrix.GeneralLinearGroup.mk'' D₀
      (by rw [isUnit_iff_ne_zero, hD₀_det]; exact u.ne_zero)
    refine ⟨P₀ * D, ?_⟩; have hdetP : (P₀ * D).1.det = a.1 := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, show D.1 = D₀ from rfl, hD₀_det,
        show u.1 = P₀.1.det⁻¹ * a.1 by simp [u]]
      have : P₀.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero P₀; field_simp
    ext z; have hD5 : (wedge2 D.1 *ᵥ z) 5 = z 5 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [D, D₀, wedge2_apply]
    simp only [smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul,
      QuadraticMap.proj_apply]
    rw [show (↑(P₀ * D) : Matrix (Fin 4) (Fin 4) k).det = a.1 from hdetP,
      Matrix.GeneralLinearGroup.coe_mul, wedge2_mul,
      show H ((wedge2 P₀.1 * wedge2 D.1) *ᵥ z) = H₀ (wedge2 D.1 *ᵥ z) by
        simp [H₀, Matrix.mulVec_mulVec],
      hform, hℓ_eq, hD5, show c₀.1 * (z 5 * ℓ (Pi.single 5 1)) ^ 2 = a.1 * (z 5) ^ 2 by
        simp only [a, Units.val_mk0]; ring, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul, sq]

end IsotropicNormalForms

/-! ### 2. Congruence Stabilizer Characterization -/
section CongruenceStabilizer

/-- Diagonal prefix matrix `diag(1, ..., 1, π, ..., π)` over `K` (`r` ones followed by `π`). -/
noncomputable def diagPrefixPi (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (r : ℕ) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < r then 1 else algebraMap 𝒪 K π
/-- Definitional unfolding of `diagPrefixPi`. -/
theorem diagPrefixPi_def (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K] (π : 𝒪) (r : ℕ) :
    diagPrefixPi 𝒪 K π r =
      Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < r then 1 else algebraMap 𝒪 K π := by rfl
/-- Entrywise formula for `diagPrefixPi`. -/
@[simp] theorem diagPrefixPi_apply (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (r : ℕ) (i j : Fin 4) : diagPrefixPi 𝒪 K π r i j =
      if i = j then if (i : ℕ) < r then 1 else algebraMap 𝒪 K π else 0 := by
  rw [diagPrefixPi_def, Matrix.diagonal_apply]

/-- Inverse diagonal prefix matrix `diag(1, ..., 1, π⁻¹, ..., π⁻¹)` over `K`. -/
noncomputable def diagPrefixPiInv (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (r : ℕ) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < r then 1 else (algebraMap 𝒪 K π)⁻¹
/-- Definitional unfolding of `diagPrefixPiInv`. -/
theorem diagPrefixPiInv_def (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (r : ℕ) : diagPrefixPiInv 𝒪 K π r =
      Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < r then 1 else (algebraMap 𝒪 K π)⁻¹ := by rfl
/-- Entrywise formula for `diagPrefixPiInv`. -/
@[simp] theorem diagPrefixPiInv_apply (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (r : ℕ) (i j : Fin 4) : diagPrefixPiInv 𝒪 K π r i j =
      if i = j then if (i : ℕ) < r then 1 else (algebraMap 𝒪 K π)⁻¹ else 0 := by
  rw [diagPrefixPiInv_def, Matrix.diagonal_apply]

/-- For `α = diag(I_r, π I_{4-r})` and `P ∈ GL_4(𝒪)`, `P ∈ α GL_4(𝒪) α⁻¹` iff the reduction of
`P` mod `π` preserves `⟨e₁, ..., e_r⟩`. -/
theorem keylemma {𝒪 K : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] {π : 𝒪} (hπ : Irreducible π)
    (r : ℕ) (P : GL (Fin 4) 𝒪) :
    (∃ Q : GL (Fin 4) 𝒪, P.1.map (algebraMap 𝒪 K) =
          diagPrefixPi 𝒪 K π r * Q.1.map (algebraMap 𝒪 K) * diagPrefixPiInv 𝒪 K π r) ↔
      (Submodule.span (IsLocalRing.ResidueField 𝒪)
          {v | ∃ i : Fin 4, (i : ℕ) < r ∧ v = Pi.single i 1}).map
          (P.1.map (IsLocalRing.residue 𝒪)).mulVecLin ≤
        Submodule.span (IsLocalRing.ResidueField 𝒪)
          {v | ∃ i : Fin 4, (i : ℕ) < r ∧ v = Pi.single i 1} := by classical
  have hinj := IsFractionRing.injective 𝒪 K; have hpi_ne : algebraMap 𝒪 K π ≠ 0 :=
    fun h0 ↦ hπ.ne_zero (hinj (h0.trans (map_zero (algebraMap 𝒪 K)).symm))
  have hmul_inv : diagPrefixPi 𝒪 K π r * diagPrefixPiInv 𝒪 K π r = 1 := by
    rw [diagPrefixPi_def, diagPrefixPiInv_def, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp [hpi_ne]
  have hinv_mul : diagPrefixPiInv 𝒪 K π r * diagPrefixPi 𝒪 K π r = 1 := by
    rw [diagPrefixPi_def, diagPrefixPiInv_def, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp [hpi_ne]
  let k := IsLocalRing.ResidueField 𝒪; let Er : Submodule k (Fin 4 → k) := spanFin4 r
  rw [show Submodule.span k {v | ∃ i : Fin 4, (i : ℕ) < r ∧ v = Pi.single i 1} = Er from
    (spanFin4_def r).symm]
  have hrhs_iff : Er.map (P.1.map (IsLocalRing.residue 𝒪)).mulVecLin ≤ Er ↔
      ∀ i j : Fin 4, r ≤ (i : ℕ) → (j : ℕ) < r → π ∣ P.1 i j := by
    rw [Submodule.map_le_iff_le_comap]; constructor
    · intro h i j hi hj
      have hj_mem : Pi.single j (1 : k) ∈ Er :=
        (mem_spanFin4_iff r _).mpr fun m hm ↦ Pi.single_eq_of_ne (by omega) 1
      have hres := (mem_spanFin4_iff r _).mp (h hj_mem) i hi
      have hcol : ((P.1.map (IsLocalRing.residue 𝒪)).mulVecLin (Pi.single j 1)) i =
          IsLocalRing.residue 𝒪 (P.1 i j) := by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j] <;>
          simp +contextual [Matrix.map_apply]
      rwa [hcol, IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq,
        Ideal.mem_span_singleton] at hres
    · intro h v hv; rw [Submodule.mem_comap, mem_spanFin4_iff]; intro i hi
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < r
      · refine mul_eq_zero_of_left ?_ _
        rw [Matrix.map_apply, IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq,
          Ideal.mem_span_singleton]; exact h i j hi hj
      · exact mul_eq_zero_of_right _ ((mem_spanFin4_iff r v).mp hv j (Nat.le_of_not_lt hj))
  rw [hrhs_iff]; constructor
  · rintro ⟨Q, hQ⟩ i j hi hj
    have hconj : Q.1.map (algebraMap 𝒪 K) =
        diagPrefixPiInv 𝒪 K π r * P.1.map (algebraMap 𝒪 K) * diagPrefixPi 𝒪 K π r := by
      rw [hQ]; simp only [Matrix.mul_assoc]; rw [hinv_mul, Matrix.mul_one,
        ← Matrix.mul_assoc (diagPrefixPiInv 𝒪 K π r), hinv_mul, Matrix.one_mul]
    have hij := congrFun (congrFun hconj i) j; rw [diagPrefixPiInv_def, diagPrefixPi_def] at hij
    simp only [Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      not_lt.mpr hi, ↓reduceIte, hj] at hij
    exact ⟨Q.1 i j, (hinj (by rw [map_mul, hij, mul_one, ← mul_assoc, mul_inv_cancel₀ hpi_ne,
      one_mul])).symm⟩
  · intro hdiv
    let Q₀ : Matrix (Fin 4) (Fin 4) 𝒪 := Matrix.of fun i j ↦
      if (i : ℕ) < r ∧ r ≤ (j : ℕ) then π * P.1 i j
      else if h : r ≤ (i : ℕ) ∧ (j : ℕ) < r then Classical.choose (hdiv i j h.1 h.2)
      else P.1 i j
    have hQ₀_map : Q₀.map (algebraMap 𝒪 K) =
        diagPrefixPiInv 𝒪 K π r * P.1.map (algebraMap 𝒪 K) * diagPrefixPi 𝒪 K π r := by
      ext i j; rw [diagPrefixPiInv_def, diagPrefixPi_def]
      simp only [Q₀, Matrix.map_apply, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
      · simp [hi, hj, not_le.mpr hj]
      · simp [hi, hj, Nat.le_of_not_lt hj, map_mul, mul_comm]
      · have hi' := Nat.le_of_not_lt hi; have hspec := Classical.choose_spec (hdiv i j hi' hj)
        simp only [hi, hj, hi', false_and, ↓reduceIte, and_self, ↓reduceDIte, mul_one]
        rw [← inv_mul_cancel_left₀ hpi_ne (algebraMap 𝒪 K (Classical.choose (hdiv i j hi' hj))),
          ← map_mul, ← hspec]
      · simp only [hi, hj, Nat.le_of_not_lt hi, false_and, and_false, ↓reduceIte, ↓reduceDIte]
        rw [mul_assoc, mul_comm (algebraMap 𝒪 K (P.1 i j)), ← mul_assoc, inv_mul_cancel₀ hpi_ne,
          one_mul]
    have hdet_eq : Q₀.det = P.1.det := hinj <| by
      have hdp : (diagPrefixPiInv 𝒪 K π r).det * (diagPrefixPi 𝒪 K π r).det = 1 :=
        (by rw [← Matrix.det_mul, hinv_mul, Matrix.det_one])
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hQ₀_map, Matrix.det_mul, Matrix.det_mul,
        mul_assoc, mul_comm (P.1.map (algebraMap 𝒪 K)).det, ← mul_assoc, hdp, one_mul,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine ⟨Matrix.GeneralLinearGroup.mk'' Q₀ (hdet_eq ▸ P.det.isUnit), ?_⟩
    rw [show (Matrix.GeneralLinearGroup.mk'' Q₀ (hdet_eq ▸ P.det.isUnit)).1 = Q₀ from rfl, hQ₀_map]
    simp only [Matrix.mul_assoc]; rw [hmul_inv, Matrix.mul_one,
      ← Matrix.mul_assoc (diagPrefixPi 𝒪 K π r), hmul_inv, Matrix.one_mul]

end CongruenceStabilizer
end Papers.arxiv_2309_06220

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2307_07937.Defs
public import Papers.arxiv_2307_07937.SkewTriangularLorentz

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous Triangularization in Trans-Lorentz Signature

This module establishes the trans-Lorentz simultaneous triangularization normal form (`eq:ip'ug1`)
used in Sections 3 and 4 of Chen–Nikolayevsky–Wolf–Zhang (`arXiv:2307.07937`) under standard Lean
axioms, building on `Papers.arxiv_2307_07937.SkewTriangularLorentz`.

## Main declarations

* `Papers.arxiv_2307_07937.exists_transLorentz_triangular_basis`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Simultaneous triangularization in trans-Lorentz signature (`eq:ip'ug1`) -/

section TransLorentzTriangular

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Simultaneous triangularization in trans-Lorentz signature (`eq:ip'ug1`): any Lie subalgebra
of nilpotent skew-adjoint endomorphisms of a trans-Lorentz space of dimension $m \ge 4$ admits a
Witt basis $(e_1, e_2, e_3, \dots, e_{m-2}, e_{m-1}, e_m)$ with Gram matrix `eq:ip'ug1` on which
every $f \in K$ lies in the upper-triangular nilpotent subalgebra of `eq:ip'ug1`. -/
theorem exists_transLorentz_triangular_basis [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} (hB : IsTransLorentzMetric B)
    (hdim : 4 ≤ Module.finrank ℝ V)
    (K : LieSubalgebra ℝ (Module.End ℝ V))
    (hnilp : ∀ f ∈ K, IsNilpotent (f : Module.End ℝ V))
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0) :
    ∃ (e₁ e₂ em₁ em : V) (eMid : Fin (Module.finrank ℝ V - 4) → V),
      B e₁ e₁ = 0 ∧ B e₂ e₂ = 0 ∧ B em₁ em₁ = 0 ∧ B em em = 0 ∧
      B e₁ e₂ = 0 ∧ B e₁ em = 0 ∧ B e₂ em₁ = 0 ∧ B em₁ em = 0 ∧
      B e₁ em₁ = 1 ∧ B e₂ em = 1 ∧
      (∀ i, B e₁ (eMid i) = 0 ∧ B e₂ (eMid i) = 0 ∧
            B em₁ (eMid i) = 0 ∧ B em (eMid i) = 0) ∧
      (∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤ ∧
      ∀ f ∈ K, ∃ (α β : ℝ) (u v : Fin (Module.finrank ℝ V - 4) → ℝ),
        f e₁ = α • e₂ + (∑ i, u i • eMid i) + (-β) • em ∧
        f e₂ = (∑ i, v i • eMid i) + β • em₁ ∧
        (∀ i, f (eMid i) = (-u i) • em₁ + (-v i) • em) ∧
        f em₁ = 0 ∧
        f em = (-α) • em₁ := by
  suffices h : ∀ (n : ℕ), 4 ≤ n →
      ∀ (W : Type _) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (BW : BilinForm ℝ W), IsTransLorentzMetric BW → Module.finrank ℝ W = n →
        ∀ (KW : LieSubalgebra ℝ (Module.End ℝ W)),
          (∀ f ∈ KW, IsNilpotent (f : Module.End ℝ W)) →
          (∀ f ∈ KW, ∀ x y : W, BW (f x) y + BW x (f y) = 0) →
          ∃ (e₁ e₂ em₁ em : W) (eMid : Fin (n - 4) → W),
            BW e₁ e₁ = 0 ∧ BW e₂ e₂ = 0 ∧ BW em₁ em₁ = 0 ∧ BW em em = 0 ∧
            BW e₁ e₂ = 0 ∧ BW e₁ em = 0 ∧ BW e₂ em₁ = 0 ∧ BW em₁ em = 0 ∧
            BW e₁ em₁ = 1 ∧ BW e₂ em = 1 ∧
            (∀ i, BW e₁ (eMid i) = 0 ∧ BW e₂ (eMid i) = 0 ∧
                  BW em₁ (eMid i) = 0 ∧ BW em (eMid i) = 0) ∧
            (∀ i j, BW (eMid i) (eMid j) = if i = j then 1 else 0) ∧
            Submodule.span ℝ ({e₁, e₂, em₁, em} ∪ Set.range eMid) = ⊤ ∧
            ∀ f ∈ KW, ∃ (α β : ℝ) (u v : Fin (n - 4) → ℝ),
              f e₁ = α • e₂ + (∑ i, u i • eMid i) + (-β) • em ∧
              f e₂ = (∑ i, v i • eMid i) + β • em₁ ∧
              (∀ i, f (eMid i) = (-u i) • em₁ + (-v i) • em) ∧
              f em₁ = 0 ∧
              f em = (-α) • em₁ by
    exact h (Module.finrank ℝ V) hdim V B hB rfl K hnilp hskew
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn4 W _ _ _ BW hBW hdimW KW hnilpW hskewW
    obtain ⟨hSymm, hnd, hsig⟩ := isTransLorentzMetric_iff.mp hBW
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv0, hKv⟩ := exists_ne_zero_common_ker_of_lieSubalgebra_isNilpotent KW hnilpW
    rcases lt_trichotomy (BW v v) 0 with hneg | hzero | hpos
    · -- Case 1: BW v v < 0; U = v^⊥ is Lorentz of dim n - 1 ≥ 3
      let U := BW.orthogonal (ℝ ∙ v)
      have ⟨hcompl, hndU, hdimU, _, hsigU⟩ :=
        orth_span_nonnull_props hSymm hnd hneg.ne
      have hdimU' : Module.finrank ℝ U + 1 = n := by simpa [U, hdimW] using hdimU
      have hU_sig' : sigNeg (BW.restrict U).toQuadraticMap + 1 = 2 := by
        simpa [U, hsig] using (hsigU hneg).1
      have hU_lor : IsLorentzMetric (BW.restrict U) :=
        isLorentzMetric_iff.mpr ⟨hSymm.restrict U, hndU, by omega⟩
      have hU_inv : ∀ f ∈ KW, ∀ u ∈ U, f u ∈ U := by
        intro f hf u hu
        rw [BW.mem_orthogonal_iff]
        intro z hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have h := hskewW f hf u v
        rw [hKv f hf, map_zero, add_zero, hSymm.eq] at h
        simp [map_smul, h]
      let KU : LieSubalgebra ℝ (Module.End ℝ U) := (restrictLieHom KW hU_inv).range
      have hnilpU : ∀ g ∈ KU, IsNilpotent (g : Module.End ℝ U) := by
        rintro _ ⟨f, rfl⟩; exact restrictLieHom_isNilpotent hU_inv (hnilpW f.1 f.2)
      have hskewU : ∀ g ∈ KU, ∀ x y : U,
          BW.restrict U (g x) y + BW.restrict U x (g y) = 0 := by
        rintro _ ⟨f, rfl⟩ x y; exact restrictLieHom_skew hU_inv hskewW f x y
      obtain ⟨a₁, aLast, aMid, ha11, haLL, ha1L, haOrth, haON, haSpan, haAct⟩ :=
        exists_lorentz_triangular_basis hU_lor (by omega) KU hnilpU hskewU
      let i0 : Fin (Module.finrank ℝ U - 2) := ⟨0, by omega⟩
      let a0 : U := aMid i0
      let v' : W := (Real.sqrt (-BW v v))⁻¹ • v
      have hv'v' : BW v' v' = -1 := by
        have hp : 0 < -BW v v := by linarith
        have hsq : Real.sqrt (-BW v v) * Real.sqrt (-BW v v) = -BW v v := Real.mul_self_sqrt hp.le
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, hsq]
        calc (-BW v v)⁻¹ * BW v v = -((-BW v v)⁻¹ * (-BW v v)) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ hp.ne']
      have hv'U : ∀ u : U, BW v' u.1 = 0 := fun u ↦ by
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [(BW.mem_orthogonal_iff.mp u.2) v (Submodule.mem_span_singleton_self v), mul_zero]
      have hUv' : ∀ u : U, BW u.1 v' = 0 := fun u ↦ by rw [hSymm.eq]; exact hv'U u
      let s2 : ℝ := (Real.sqrt 2)⁻¹
      have hs2_sq : s2 * s2 = 1 / 2 := by
        simp only [s2]
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hne]; linarith
      have ha00 : BW a0.1 a0.1 = 1 := by simpa [a0] using haON i0 i0
      let e₁ : W := a₁.1
      let em₁ : W := aLast.1
      let e₂ : W := s2 • (a0.1 + v')
      let em : W := s2 • (a0.1 - v')
      let eMid : Fin (n - 4) → W := fun i ↦ (aMid ⟨i.1 + 1, by omega⟩).1
      refine ⟨e₁, e₂, em₁, em, eMid, ha11, ?_, haLL, ?_, ?_, ?_, ?_, ?_, ha1L, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [e₂, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
          ha00, hv'v', hv'U, hUv']; ring
      · simp only [em, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
          ha00, hv'v', hv'U, hUv']; ring
      · have h10 : BW a₁.1 a0.1 = 0 := (haOrth i0).1
        simp [e₁, e₂, h10, hUv']
      · have h10 : BW a₁.1 a0.1 = 0 := (haOrth i0).1
        simp [e₁, em, h10, hUv']
      · have h0L : BW a0.1 aLast.1 = 0 := by rw [hSymm.eq]; exact (haOrth i0).2
        simp [e₂, em₁, h0L, hv'U]
      · have hL0 : BW aLast.1 a0.1 = 0 := (haOrth i0).2
        simp [em₁, em, hL0, hUv']
      · simp only [e₂, em, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
          smul_eq_mul, ha00, hv'v', hv'U, hUv']
        linear_combination 2 * hs2_sq
      · intro i
        have hne : i0 ≠ ⟨i.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [i0] at this
        have h0i : BW a0.1 (eMid i) = 0 := by
          simpa [a0, eMid, hne] using haON i0 ⟨i.1 + 1, by omega⟩
        exact ⟨(haOrth ⟨i.1 + 1, by omega⟩).1, by simp [e₂, h0i, eMid, hv'U],
          (haOrth ⟨i.1 + 1, by omega⟩).2, by simp [em, h0i, eMid, hv'U]⟩
      · intro i j
        have hiff : (⟨i.1 + 1, by omega⟩ : Fin (Module.finrank ℝ U - 2)) =
            ⟨j.1 + 1, by omega⟩ ↔ i = j := by
          constructor
          · intro h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
          · rintro rfl; rfl
        simpa [eMid, hiff] using haON ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
      · rw [eq_top_iff, ← hcompl.sup_eq_top]
        refine sup_le ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          have hne_sq : Real.sqrt (-BW v v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
          have hne2 : Real.sqrt 2 ≠ 0 := by positivity
          have hv'_eq : v' = (Real.sqrt 2 / 2) • (e₂ - em) := by
            have hdiff : e₂ - em = (2 * s2) • v' := by simp only [e₂, em]; module
            rw [hdiff, smul_smul]
            have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
            rw [h1, one_smul]
          have hv_eq : v = Real.sqrt (-BW v v) • v' := by
            simp only [v', smul_smul, mul_inv_cancel₀ hne_sq, one_smul]
          rw [hv_eq, hv'_eq]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
        · intro u hu
          have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ ({a₁, aLast} ∪ Set.range aMid) := by
            rw [haSpan]; trivial
          have hu_mem : u ∈ (Submodule.span ℝ ({a₁, aLast} ∪ Set.range aMid)).map U.subtype :=
            ⟨⟨u, hu⟩, hmem, rfl⟩
          rw [Submodule.map_span] at hu_mem
          refine (Submodule.span_le.mpr ?_) hu_mem
          rintro _ ⟨x, hx, rfl⟩
          rcases hx with (rfl | rfl) | ⟨j, rfl⟩
          · exact Submodule.subset_span (by simp [e₁])
          · exact Submodule.subset_span (by simp [em₁])
          · rcases j with ⟨_ | k, hk⟩
            · have ha0_eq : a0.1 = (Real.sqrt 2 / 2) • (e₂ + em) := by
                have hne2 : Real.sqrt 2 ≠ 0 := by positivity
                have hsum : e₂ + em = (2 * s2) • a0.1 := by simp only [e₂, em]; module
                rw [hsum, smul_smul]
                have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
                rw [h1, one_smul]
              change a0.1 ∈ _
              rw [ha0_eq]
              exact Submodule.smul_mem _ _ (Submodule.add_mem _
                (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
            · exact Submodule.subset_span (Or.inr ⟨⟨k, by omega⟩, rfl⟩)
      · intro f hf
        obtain ⟨hfL, hfa1, hfamid⟩ := haAct _ ⟨⟨f, hf⟩, rfl⟩
        have hfa1_exp : f e₁ = ∑ j : Fin (Module.finrank ℝ U - 2),
            BW (f e₁) (aMid j).1 • (aMid j).1 := by
          have hexp := eq_sum_of_mem_span_orthonormal haON hfa1
          have := congrArg Subtype.val hexp
          simpa [e₁] using this
        have hsplit : (∑ j : Fin (Module.finrank ℝ U - 2),
            BW (f e₁) (aMid j).1 • (aMid j).1) =
            BW (f e₁) a0.1 • a0.1 + ∑ i : Fin (n - 4), BW (f e₁) (eMid i) • eMid i := by
          let eFin : Fin (Module.finrank ℝ U - 2) ≃ Fin ((n - 4) + 1) :=
            finCongr (by omega)
          rw [← eFin.symm.sum_comp, Fin.sum_univ_succ]
          rfl
        let c0 : ℝ := BW (f e₁) a0.1
        refine ⟨c0 * s2, -(c0 * s2), fun i ↦ BW (f e₁) (eMid i), fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
        · have ha0_eq : a0.1 = s2 • e₂ + s2 • em := by
            have hsum : e₂ + em = (2 * s2) • a0.1 := by simp only [e₂, em]; module
            calc a0.1 = (1 : ℝ) • a0.1 := (one_smul _ _).symm
              _ = (s2 * (2 * s2)) • a0.1 := by congr 1; linear_combination -2 * hs2_sq
              _ = s2 • (e₂ + em) := by rw [← smul_smul, hsum]
              _ = s2 • e₂ + s2 • em := smul_add _ _ _
          have hfa1_c0 : f e₁ = c0 • a0.1 + ∑ i : Fin (n - 4), BW (f e₁) (eMid i) • eMid i :=
            hfa1_exp.trans hsplit
          conv_lhs => rw [hfa1_c0, ha0_eq]
          simp only [smul_add, smul_smul, neg_neg]
          abel
        · have hfv' : f v' = 0 := by simp [v', map_smul, hKv f hf]
          have hfa0 : f a0.1 = (-c0) • em₁ := by
            simpa [a0, c0, e₁, em₁] using congrArg Subtype.val (hfamid i0)
          simp only [e₂, map_smul, map_add, hfa0, hfv', add_zero, smul_smul, zero_smul,
            Finset.sum_const_zero, zero_add]
          congr 1; ring
        · intro i
          have hfi := congrArg Subtype.val (hfamid ⟨i.1 + 1, by omega⟩)
          simpa [eMid, e₁, em₁] using hfi
        · simpa [em₁] using congrArg Subtype.val hfL
        · have hfv' : f v' = 0 := by simp [v', map_smul, hKv f hf]
          have hfa0 : f a0.1 = (-c0) • em₁ := by
            simpa [a0, c0, e₁, em₁] using congrArg Subtype.val (hfamid i0)
          simp only [em, map_smul, map_sub, hfa0, hfv', sub_zero, smul_smul]
          congr 1; ring
    · -- Case 2: BW v v = 0; U = {e₁, v}^⊥ is Lorentz of dim n - 2 ≥ 2
      obtain ⟨e₁, h11, hv1⟩ := exists_hyperbolic_complement hSymm hnd hv0 hzero
      have h1v : BW e₁ v = 1 := by rw [hSymm.eq]; exact hv1
      let H := Submodule.span ℝ ({e₁, v} : Set W)
      let U := BW.orthogonal H
      have ⟨hcompl, hndU, hdimU, hsigU⟩ := hyperbolic_plane_props hSymm hnd h11 hzero h1v
      have hdimU' : Module.finrank ℝ U + 2 = n := by simpa [U, H, hdimW] using hdimU
      have hsigU' : sigNeg (BW.restrict U).toQuadraticMap + 1 = 2 := by
        simpa [U, H, hsig] using hsigU
      have hU_lor : IsLorentzMetric (BW.restrict U) :=
        isLorentzMetric_iff.mpr ⟨hSymm.restrict U, hndU, by omega⟩
      let φ := projNullLieHom hSymm hzero h1v KW hKv hskewW
      let KU : LieSubalgebra ℝ (Module.End ℝ U) := φ.range
      have hnilpU : ∀ g ∈ KU, IsNilpotent (g : Module.End ℝ U) := by
        rintro _ ⟨f, rfl⟩
        change IsNilpotent (φ f)
        simp only [φ, projNullLieHom_apply]
        exact projNullEnd_isNilpotent hSymm hzero h1v (hKv f.1 f.2) (hskewW f.1 f.2)
          (hnilpW f.1 f.2)
      have hskewU : ∀ g ∈ KU, ∀ x y : U,
          BW.restrict U (g x) y + BW.restrict U x (g y) = 0 := by
        rintro _ ⟨f, rfl⟩ x y
        change BW (φ f x).1 y.1 + BW x.1 (φ f y).1 = 0
        simp only [φ, projNullLieHom_apply]
        exact projNullEnd_skew hSymm hzero h1v (hKv f.1 f.2) (hskewW f.1 f.2) x y
      obtain ⟨e₂U, emU, eMidU, h22, hmm, h2m, horthU, honU, hspanU, hactU⟩ :=
        exists_lorentz_triangular_basis hU_lor (by omega) KU hnilpU hskewU
      let eMid : Fin (n - 4) → W := fun i ↦ (eMidU ⟨i.1, by omega⟩).1
      have hU_e1 : ∀ u : U, BW e₁ u.1 = 0 := fun u ↦
        (BW.mem_orthogonal_iff.mp u.2) e₁ (Submodule.subset_span (by simp))
      have hU_v : ∀ u : U, BW v u.1 = 0 := fun u ↦
        (BW.mem_orthogonal_iff.mp u.2) v (Submodule.subset_span (by simp))
      have hspan_top : Submodule.span ℝ ({e₁, e₂U.1, v, emU.1} ∪ Set.range eMid) = ⊤ := by
        rw [eq_top_iff, ← hcompl.sup_eq_top]
        refine sup_le ?_ ?_
        · refine Submodule.span_le.mpr ?_
          rintro x (rfl | rfl) <;> exact Submodule.subset_span (by simp)
        · intro u hu
          have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ ({e₂U, emU} ∪ Set.range eMidU) := by
            rw [hspanU]; trivial
          have hu_mem : u ∈ (Submodule.span ℝ ({e₂U, emU} ∪ Set.range eMidU)).map U.subtype :=
            ⟨⟨u, hu⟩, hmem, rfl⟩
          rw [Submodule.map_span] at hu_mem
          refine Submodule.span_mono ?_ hu_mem
          rintro _ ⟨x, hx, rfl⟩
          rcases hx with (rfl | rfl) | ⟨j, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr ⟨⟨j.1, by omega⟩, rfl⟩
      have hU_e1' : ∀ u : U, BW u.1 e₁ = 0 := fun u ↦ by rw [hSymm.eq]; exact hU_e1 u
      have hU_v' : ∀ u : U, BW u.1 v = 0 := fun u ↦ by rw [hSymm.eq]; exact hU_v u
      have h2m' : BW emU.1 e₂U.1 = 1 := by rw [hSymm.eq]; exact h2m
      refine ⟨e₁, e₂U.1, v, emU.1, eMid, h11, h22, hzero, hmm,
        hU_e1 e₂U, hU_e1 emU, hU_v' e₂U, hU_v emU, h1v, h2m, ?_, ?_, hspan_top, ?_⟩
      · intro i
        exact ⟨hU_e1 _, (horthU ⟨i.1, by omega⟩).1, hU_v _, (horthU ⟨i.1, by omega⟩).2⟩
      · intro i j
        have hiff : (⟨i.1, by omega⟩ : Fin (Module.finrank ℝ U - 2)) =
            ⟨j.1, by omega⟩ ↔ i = j := by
          constructor
          · intro h'; exact Fin.ext (by simpa using congrArg Fin.val h')
          · rintro rfl; rfl
        simpa [eMid, hiff] using honU ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      · intro f hf
        obtain ⟨hfem, hfe2, hfmid⟩ := hactU _ ⟨⟨f, hf⟩, rfl⟩
        let α : ℝ := BW (f e₁) emU.1
        let β : ℝ := BW (f e₂U.1) e₁
        let uf : Fin (n - 4) → ℝ := fun i ↦ BW (f e₁) (eMid i)
        let vf : Fin (n - 4) → ℝ := fun i ↦ BW (f e₂U.1) (eMid i)
        refine ⟨α, β, uf, vf, ?_, ?_, ?_, hKv f hf, ?_⟩
        · -- Expand f e₁ via nondegeneracy on the spanning Witt basis
          apply sub_eq_zero.mp
          apply hnd.1
          intro z
          have hz : z ∈ Submodule.span ℝ ({e₁, e₂U.1, v, emU.1} ∪ Set.range eMid) := by
            rw [hspan_top]; trivial
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
            (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
          rintro x ((hx | hx | hx | hx) | ⟨i, rfl⟩)
          · rw [hx]
            have h1 : BW (f e₁) e₁ = 0 := isSymm_skew_self hSymm (hskewW f hf) e₁
            have hsum : BW (∑ j, uf j • eMid j) e₁ = 0 := by
              simp [map_sum, map_smul, eMid, hU_e1']
            simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, h1, hU_e1', hsum]
            ring
          · rw [hx]
            have h1 : BW (f e₁) e₂U.1 = -β := by
              have h := hskewW f hf e₁ e₂U.1; rw [hSymm.eq e₁ (f e₂U.1)] at h; linarith
            have h22' : BW e₂U.1 e₂U.1 = 0 := h22
            have hj2 : ∀ j : Fin (n - 4), BW (eMid j) e₂U.1 = 0 := fun j ↦ by
              rw [hSymm.eq]; exact (horthU ⟨j.1, by omega⟩).1
            have hsum : BW (∑ j, uf j • eMid j) e₂U.1 = 0 := by
              simp [map_sum, map_smul, hj2]
            simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, h1, h22', h2m', hsum]
            ring
          · rw [hx]
            have h1 : BW (f e₁) v = 0 := by
              have h := hskewW f hf e₁ v; rw [hKv f hf, map_zero, add_zero] at h; exact h
            have hsum : BW (∑ j, uf j • eMid j) v = 0 := by
              simp [map_sum, map_smul, eMid, hU_v']
            simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, h1, hU_v', hsum]
            ring
          · rw [hx]
            have h2m'' : BW e₂U.1 emU.1 = 1 := h2m
            have hmm' : BW emU.1 emU.1 = 0 := hmm
            have hjm : ∀ j : Fin (n - 4), BW (eMid j) emU.1 = 0 := fun j ↦ by
              rw [hSymm.eq]; exact (horthU ⟨j.1, by omega⟩).2
            have hsum : BW (∑ j, uf j • eMid j) emU.1 = 0 := by
              simp [map_sum, map_smul, hjm]
            simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, α, h2m'', hmm', hsum]
            ring
          · have hsum : BW (∑ j, uf j • eMid j) (eMid i) = uf i := by
              simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
              have hdiag : ∀ j : Fin (n - 4), BW (eMid j) (eMid i) = if j = i then 1 else 0 := by
                intro j
                have hiff : (⟨j.1, by omega⟩ : Fin (Module.finrank ℝ U - 2)) =
                    ⟨i.1, by omega⟩ ↔ j = i := by
                  constructor
                  · intro h'; exact Fin.ext (by simpa using congrArg Fin.val h')
                  · rintro rfl; rfl
                simpa [eMid, hiff] using honU ⟨j.1, by omega⟩ ⟨i.1, by omega⟩
              simp [hdiag]
            have h2i : BW e₂U.1 (eMid i) = 0 := (horthU ⟨i.1, by omega⟩).1
            have hmi : BW emU.1 (eMid i) = 0 := (horthU ⟨i.1, by omega⟩).2
            simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, h2i, hmi, hsum]
            simp [uf]
        · have hφe2 : (φ ⟨f, hf⟩ e₂U).1 = f e₂U.1 - β • v :=
            projNullLieHom_apply_val hSymm hzero h1v hKv hskewW ⟨f, hf⟩ e₂U
          have hexp := congrArg Subtype.val (eq_sum_of_mem_span_orthonormal honU hfe2)
          have hsum_eq : (∑ j : Fin (Module.finrank ℝ U - 2),
              BW (φ ⟨f, hf⟩ e₂U).1 (eMidU j).1 • (eMidU j).1) =
              ∑ i : Fin (n - 4), vf i • eMid i := by
            let eFin : Fin (Module.finrank ℝ U - 2) ≃ Fin (n - 4) := finCongr (by omega)
            rw [← eFin.symm.sum_comp]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hB : BW (φ ⟨f, hf⟩ e₂U).1 (eMid i) = vf i := by
              rw [hφe2, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
                hU_v, mul_zero, sub_zero]
            exact congrArg₂ (· • ·) hB rfl
          have hsub : f e₂U.1 - β • v = ∑ i : Fin (n - 4), vf i • eMid i := by
            rw [← hφe2, ← hsum_eq]; simpa using hexp
          exact eq_add_of_sub_eq hsub
        · intro i
          have hφi : f (eMid i) - BW (f (eMid i)) e₁ • v =
              (-BW (φ ⟨f, hf⟩ e₂U).1 (eMid i)) • emU.1 := by
            have h1 : (φ ⟨f, hf⟩ (eMidU ⟨i.1, by omega⟩)).1 =
                (-BW (φ ⟨f, hf⟩ e₂U).1 (eMidU ⟨i.1, by omega⟩).1) • emU.1 :=
              congrArg Subtype.val (hfmid ⟨i.1, by omega⟩)
            rw [projNullLieHom_apply_val hSymm hzero h1v hKv hskewW ⟨f, hf⟩] at h1
            exact h1
          have hB1 : BW (f (eMid i)) e₁ = -uf i := by
            have h := hskewW f hf (eMid i) e₁; rw [hSymm.eq (eMid i) (f e₁)] at h; linarith
          have hB2 : BW (φ ⟨f, hf⟩ e₂U).1 (eMid i) = vf i := by
            rw [projNullLieHom_apply_val hSymm hzero h1v hKv hskewW ⟨f, hf⟩ e₂U,
              map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
              hU_v, mul_zero, sub_zero]
          rw [hB1, hB2] at hφi
          have := eq_add_of_sub_eq hφi
          rw [this, add_comm]
        · have hφm : f emU.1 - BW (f emU.1) e₁ • v = 0 := by
            have h1 : (φ ⟨f, hf⟩ emU).1 = 0 := congrArg Subtype.val hfem
            rwa [projNullLieHom_apply_val hSymm hzero h1v hKv hskewW ⟨f, hf⟩] at h1
          have hB : BW (f emU.1) e₁ = -α := by
            have h := hskewW f hf emU.1 e₁; rw [hSymm.eq emU.1 (f e₁)] at h; linarith
          rw [sub_eq_zero.mp hφm, hB]
    · -- Case 3: BW v v > 0; U = v^⊥ has dim n - 1
      let U := BW.orthogonal (ℝ ∙ v)
      have ⟨hcompl, hndU, hdimU, hsigU, _⟩ :=
        orth_span_nonnull_props hSymm hnd hpos.ne'
      have hdimU' : Module.finrank ℝ U + 1 = n := by simpa [U, hdimW] using hdimU
      have hU_sig' : sigNeg (BW.restrict U).toQuadraticMap = 2 := by
        simpa [U, hsig] using (hsigU hpos).1
      have hU_pos' : sigPos (BW.restrict U).toQuadraticMap + 1 = sigPos BW.toQuadraticMap := by
        simpa [U] using (hsigU hpos).2
      have hU_inv : ∀ f ∈ KW, ∀ u ∈ U, f u ∈ U := by
        intro f hf u hu
        rw [BW.mem_orthogonal_iff]
        intro z hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have h := hskewW f hf u v
        rw [hKv f hf, map_zero, add_zero, hSymm.eq] at h
        simp [map_smul, h]
      let KU : LieSubalgebra ℝ (Module.End ℝ U) := (restrictLieHom KW hU_inv).range
      have hnilpU : ∀ g ∈ KU, IsNilpotent (g : Module.End ℝ U) := by
        rintro _ ⟨f, rfl⟩; exact restrictLieHom_isNilpotent hU_inv (hnilpW f.1 f.2)
      have hskewU : ∀ g ∈ KU, ∀ x y : U,
          BW.restrict U (g x) y + BW.restrict U x (g y) = 0 := by
        rintro _ ⟨f, rfl⟩ x y; exact restrictLieHom_skew hU_inv hskewW f x y
      let v' : W := (Real.sqrt (BW v v))⁻¹ • v
      have hv'v' : BW v' v' = 1 := by
        have hsq : Real.sqrt (BW v v) * Real.sqrt (BW v v) = BW v v := Real.mul_self_sqrt hpos.le
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hpos.ne']
      have hv'U : ∀ u : U, BW v' u.1 = 0 := fun u ↦ by
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [(BW.mem_orthogonal_iff.mp u.2) v (Submodule.mem_span_singleton_self v), mul_zero]
      have hUv' : ∀ u : U, BW u.1 v' = 0 := fun u ↦ by rw [hSymm.eq]; exact hv'U u
      by_cases hn4eq : n = 4
      · -- Subcase n = 4: dim U = 3, (-BW)|_U is Lorentz
        subst hn4eq
        have htotW := sigPos_add_sigNeg_eq hSymm hnd
        have hU_neg_lor : IsLorentzMetric (-(BW.restrict U)) := by
          refine isLorentzMetric_iff.mpr ⟨(hSymm.restrict U).neg, nondegenerate_neg hndU, ?_⟩
          rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]
          omega
        have hskewU_neg : ∀ g ∈ KU, ∀ x y : U,
            (-(BW.restrict U)) (g x) y + (-(BW.restrict U)) x (g y) = 0 := by
          intro g hg x y
          have h := hskewU g hg x y
          change BW (g x).1 y.1 + BW x.1 (g y).1 = 0 at h
          change -(BW (g x).1 y.1) + -(BW x.1 (g y).1) = 0
          linarith
        obtain ⟨a₁, a₃, aMid, ha11, ha33, ha13, haOrth, haON, haSpan, haAct⟩ :=
          exists_lorentz_triangular_basis hU_neg_lor (by omega) KU hnilpU hskewU_neg
        let i0 : Fin (Module.finrank ℝ U - 2) := ⟨0, by omega⟩
        let a₂ : U := aMid i0
        have hb11 : BW a₁.1 a₁.1 = 0 := by change -(BW a₁.1 a₁.1) = 0 at ha11; linarith
        have hb33 : BW a₃.1 a₃.1 = 0 := by change -(BW a₃.1 a₃.1) = 0 at ha33; linarith
        have hb13 : BW a₁.1 a₃.1 = -1 := by change -(BW a₁.1 a₃.1) = 1 at ha13; linarith
        have hb12 : BW a₁.1 a₂.1 = 0 := by
          have := (haOrth i0).1; change -(BW a₁.1 a₂.1) = 0 at this; linarith
        have hb32 : BW a₃.1 a₂.1 = 0 := by
          have := (haOrth i0).2; change -(BW a₃.1 a₂.1) = 0 at this; linarith
        have hb22 : BW a₂.1 a₂.1 = -1 := by
          have := haON i0 i0; change -(BW a₂.1 a₂.1) = 1 at this; linarith
        let s2 : ℝ := (Real.sqrt 2)⁻¹
        have hs2_sq : s2 * s2 = 1 / 2 := by
          simp only [s2]
          have hne : Real.sqrt 2 ≠ 0 := by positivity
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp [hne]; linarith
        let e₁ : W := a₁.1
        let em₁ : W := -a₃.1
        let e₂ : W := s2 • (v' + a₂.1)
        let em : W := s2 • (v' - a₂.1)
        refine ⟨e₁, e₂, em₁, em, Fin.elim0, hb11, ?_, by simp [em₁, hb33], ?_, ?_, ?_, ?_, ?_,
          by simp [e₁, em₁, hb13], ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
        · simp only [e₂, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
            hv'v', hb22, hv'U, hUv']; ring
        · simp only [em, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
            hv'v', hb22, hv'U, hUv']; ring
        · simp [e₁, e₂, hUv', hb12]
        · simp [e₁, em, hUv', hb12]
        · have hb23 : BW a₂.1 a₃.1 = 0 := by rw [hSymm.eq]; exact hb32
          simp [e₂, em₁, hv'U, hb23]
        · simp [em₁, em, hUv', hb32]
        · simp only [e₂, em, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
            smul_eq_mul, hv'v', hb22, hv'U, hUv']
          linear_combination 2 * hs2_sq
        · rw [eq_top_iff, ← hcompl.sup_eq_top]
          refine sup_le ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            have hne_sq : Real.sqrt (BW v v) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hne2 : Real.sqrt 2 ≠ 0 := by positivity
            have hv'_eq : v' = (Real.sqrt 2 / 2) • (e₂ + em) := by
              have hsum : e₂ + em = (2 * s2) • v' := by simp only [e₂, em]; module
              rw [hsum, smul_smul]
              have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
              rw [h1, one_smul]
            have hv_eq : v = Real.sqrt (BW v v) • v' := by
              simp only [v', smul_smul, mul_inv_cancel₀ hne_sq, one_smul]
            rw [hv_eq, hv'_eq]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _
              (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
          · intro u hu
            have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ ({a₁, a₃} ∪ Set.range aMid) := by
              rw [haSpan]; trivial
            have hu_mem : u ∈ (Submodule.span ℝ ({a₁, a₃} ∪ Set.range aMid)).map U.subtype :=
              ⟨⟨u, hu⟩, hmem, rfl⟩
            rw [Submodule.map_span] at hu_mem
            refine (Submodule.span_le.mpr ?_) hu_mem
            rintro _ ⟨x, hx, rfl⟩
            rcases hx with (hx | hx) | ⟨j, rfl⟩
            · rw [hx]; exact Submodule.subset_span (by simp [e₁])
            · rw [hx]
              have ha3_eq : a₃.1 = -em₁ := by simp [em₁]
              change a₃.1 ∈ _
              rw [ha3_eq]
              exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
            · have hj0 : j = i0 := Fin.ext (by omega)
              rw [hj0]
              have ha2_eq : a₂.1 = (Real.sqrt 2 / 2) • (e₂ - em) := by
                have hne2 : Real.sqrt 2 ≠ 0 := by positivity
                have hdiff : e₂ - em = (2 * s2) • a₂.1 := by simp only [e₂, em]; module
                rw [hdiff, smul_smul]
                have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
                rw [h1, one_smul]
              change a₂.1 ∈ _
              rw [ha2_eq]
              exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
        · intro f hf
          obtain ⟨hfa3, hfa1, hfamid⟩ := haAct _ ⟨⟨f, hf⟩, rfl⟩
          have hfa1_exp : f a₁.1 = (-BW (f a₁.1) a₂.1) • a₂.1 := by
            have hexp := eq_sum_of_mem_span_orthonormal haON hfa1
            rw [Finset.sum_eq_single i0] at hexp
            · simpa [a₂] using congrArg Subtype.val hexp
            · intro j _ hji; exact absurd (Fin.ext (by omega)) hji
            · intro hi0; exact absurd (Finset.mem_univ i0) hi0
          let c : ℝ := -BW (f a₁.1) a₂.1
          have hfa2 : f a₂.1 = (-c) • a₃.1 := by
            simpa [a₂, c] using congrArg Subtype.val (hfamid i0)
          have hfv' : f v' = 0 := by simp [v', map_smul, hKv f hf]
          have hsum0 : (∑ i : Fin (4 - 4), (Fin.elim0 i : ℝ) • (Fin.elim0 i : W)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
          refine ⟨c * s2, c * s2, Fin.elim0, Fin.elim0, ?_, ?_, fun i ↦ Fin.elim0 i, ?_, ?_⟩
          · have ha2_eq : a₂.1 = s2 • e₂ + (-s2) • em := by
              have hdiff : e₂ - em = (2 * s2) • a₂.1 := by simp only [e₂, em]; module
              calc a₂.1 = (1 : ℝ) • a₂.1 := (one_smul _ _).symm
                _ = (s2 * (2 * s2)) • a₂.1 := by congr 1; linear_combination -2 * hs2_sq
                _ = s2 • (e₂ - em) := by rw [← smul_smul, hdiff]
                _ = s2 • e₂ + (-s2) • em := by module
            have hfa1_c : f a₁.1 = c • a₂.1 := hfa1_exp
            change f a₁.1 = _
            rw [hfa1_c, ha2_eq, hsum0, add_zero]
            simp only [smul_add, smul_smul]
            module
          · rw [hsum0, zero_add]
            simp only [e₂, map_smul, map_add, hfv', zero_add, hfa2, smul_smul, em₁, smul_neg]
            module
          · have hfa3' : f a₃.1 = 0 := by simpa using congrArg Subtype.val hfa3
            simp [em₁, hfa3']
          · simp only [em, map_smul, map_sub, hfv', zero_sub, hfa2, smul_smul, em₁, smul_neg]
            module
      · -- Subcase n ≥ 5: apply IH to U and prepend v' to eMid
        have hU_tl : IsTransLorentzMetric (BW.restrict U) :=
          isTransLorentzMetric_iff.mpr ⟨hSymm.restrict U, hndU, hU_sig'⟩
        obtain ⟨e₁U, e₂U, em₁U, emU, eMidU, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m, h1m1, h2m,
          horthU, honU, hspanU, hactU⟩ :=
          ih (n - 1) (by omega) (by omega) U (BW.restrict U) hU_tl (by omega) KU hnilpU hskewU
        let eMid : Fin (n - 4) → W := fun i ↦
          if h0 : i.1 = 0 then v' else (eMidU ⟨i.1 - 1, by omega⟩).1
        refine ⟨e₁U.1, e₂U.1, em₁U.1, emU.1, eMid, h11, h22, hm11, hmm, h12, h1m, h2m1, hm1m,
          h1m1, h2m, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases h0 : i.1 = 0
          · simp [eMid, h0, hUv']
          · simpa [eMid, h0] using horthU ⟨i.1 - 1, by omega⟩
        · intro i j
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · have hij : i = j := Fin.ext (by omega)
            subst hij
            simp [eMid, hi, hv'v']
          · have hij : i ≠ j := fun h ↦ hj (by rw [← h]; exact hi)
            simp [eMid, hi, hj, hij, hv'U]
          · have hij : i ≠ j := fun h ↦ hi (by rw [h]; exact hj)
            simp [eMid, hi, hj, hij, hUv']
          · have hiff : (⟨i.1 - 1, by omega⟩ : Fin (n - 1 - 4)) =
                ⟨j.1 - 1, by omega⟩ ↔ i = j := by
              constructor
              · intro h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
              · rintro rfl; rfl
            simpa [eMid, hi, hj, hiff] using honU ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        · rw [eq_top_iff, ← hcompl.sup_eq_top]
          refine sup_le ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            have hne_sq : Real.sqrt (BW v v) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hv_eq : v = Real.sqrt (BW v v) • eMid ⟨0, by omega⟩ := by
              simp [eMid, v', smul_smul, mul_inv_cancel₀ hne_sq]
            rw [hv_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨⟨0, by omega⟩, rfl⟩))
          · intro u hu
            have hmem : (⟨u, hu⟩ : U) ∈
                Submodule.span ℝ ({e₁U, e₂U, em₁U, emU} ∪ Set.range eMidU) := by
              rw [hspanU]; trivial
            have hu_mem : u ∈
                (Submodule.span ℝ ({e₁U, e₂U, em₁U, emU} ∪ Set.range eMidU)).map U.subtype :=
              ⟨⟨u, hu⟩, hmem, rfl⟩
            rw [Submodule.map_span] at hu_mem
            refine Submodule.span_mono ?_ hu_mem
            rintro _ ⟨x, hx, rfl⟩
            rcases hx with (rfl | rfl | rfl | rfl) | ⟨j, rfl⟩
            · exact Or.inl (by simp)
            · exact Or.inl (by simp)
            · exact Or.inl (by simp)
            · exact Or.inl (by simp)
            · exact Or.inr ⟨⟨j.1 + 1, by omega⟩, by simp [eMid]⟩
        · intro f hf
          obtain ⟨α, β, uU, vU, hfe1, hfe2, hfmid, hfem1, hfem⟩ := hactU _ ⟨⟨f, hf⟩, rfl⟩
          let uf : Fin (n - 4) → ℝ := fun i ↦ if h0 : i.1 = 0 then 0 else uU ⟨i.1 - 1, by omega⟩
          let vf : Fin (n - 4) → ℝ := fun i ↦ if h0 : i.1 = 0 then 0 else vU ⟨i.1 - 1, by omega⟩
          have hsum_u : (∑ i : Fin (n - 4), uf i • eMid i) =
              ∑ j : Fin (n - 1 - 4), uU j • (eMidU j).1 := by
            let eFin : Fin (n - 4) ≃ Fin ((n - 1 - 4) + 1) := finCongr (by omega)
            rw [← eFin.symm.sum_comp, Fin.sum_univ_succ]
            have h0 : uf (eFin.symm 0) = 0 := by simp [uf, eFin]
            rw [h0, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [uf, eMid, eFin]
          have hsum_v : (∑ i : Fin (n - 4), vf i • eMid i) =
              ∑ j : Fin (n - 1 - 4), vU j • (eMidU j).1 := by
            let eFin : Fin (n - 4) ≃ Fin ((n - 1 - 4) + 1) := finCongr (by omega)
            rw [← eFin.symm.sum_comp, Fin.sum_univ_succ]
            have h0 : vf (eFin.symm 0) = 0 := by simp [vf, eFin]
            rw [h0, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [vf, eMid, eFin]
          refine ⟨α, β, uf, vf, ?_, ?_, ?_, by simpa using congrArg Subtype.val hfem1,
            by simpa using congrArg Subtype.val hfem⟩
          · rw [hsum_u]; simpa using congrArg Subtype.val hfe1
          · rw [hsum_v]; simpa using congrArg Subtype.val hfe2
          · intro i
            by_cases h0 : i.1 = 0
            · simp [eMid, uf, vf, h0, v', map_smul, hKv f hf]
            · simpa [eMid, uf, vf, h0] using congrArg Subtype.val (hfmid ⟨i.1 - 1, by omega⟩)

end TransLorentzTriangular

end Papers.arxiv_2307_07937

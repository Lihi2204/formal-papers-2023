module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02301.FoxQuadCone

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Fox's Upper-c.e. Operator-Norm Theorem for c.e. Presentations

This module proves Fox's upper-c.e. operator-norm theorem (Fox, *On computable analogies between
C\*-algebras and groups*, Theorem 3.3, cited at `main.tex:259, 317, 483` of `arXiv:2303.02301`)
under standard Lean axioms, both for a single `CEPresentation` and uniformly across any computable
family `E : α → CEPresentation` (used in Lemma `\label{robust}`, `main.tex:317`):

For every computably enumerable presentation `E : CEPresentation`, the strict upper-norm predicate
`‖q(E.gen)‖ < r` (`(q, r) : RatStarPoly ℕ × RatCode`) is recursively enumerable (`REPred`).
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra
open scoped ComplexOrder InnerProductSpace

section FoxUpperNormTheorem

private lemma CReal_conj {E : CEPresentation} {X : TauCeti.StarPolynomial ℂ ℕ}
    (hX : CReal E X) (W : TauCeti.StarPolynomial ℂ ℕ) :
    CReal E (star W * X * W) := by
  induction hX generalizing W with
  | zero => simpa using CReal.zero
  | add _ _ ha hb => simpa [mul_add, add_mul] using CReal.add (ha W) (hb W)
  | smul hc0 _ ha =>
    simpa [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using CReal.smul hc0 (ha W)
  | sos R => simpa [mul_assoc] using CReal.sos (R * W)
  | gen n R => simpa [mul_assoc] using CReal.gen n (R * W)
  | enum hrr R => simpa [mul_assoc] using CReal.enum hrr (R * W)

private lemma exists_CReal_order_unit (E : CEPresentation)
    (H : selfAdjoint (TauCeti.StarPolynomial ℂ ℕ)) :
    ∃ M : ℝ, 0 ≤ M ∧
      CReal E ((M : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - H.1) := by
  let S := TauCeti.StarPolynomial ℂ ℕ
  suffices ∀ P : S, ∃ M : ℝ, 0 ≤ M ∧ CReal E ((M : ℂ) • (1 : S) - star P * P) by
    obtain ⟨M, hM0, hM⟩ := this H.1
    refine ⟨(M + 1) / 2, by positivity, ?_⟩
    have h1 : CReal E (star ((1 : S) - H.1) * ((1 : S) - H.1)) := CReal.sos _
    have hsum := CReal.smul (by positivity : (0 : ℝ) ≤ 2⁻¹) (CReal.add hM h1)
    convert hsum using 1
    rw [star_sub, star_one, H.2.star_eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_add, smul_sub, smul_smul]
    push_cast
    module
  intro P
  induction P using TauCeti.StarPolynomial.induction with
  | algebraMap z =>
    refine ⟨‖z‖ ^ 2, sq_nonneg _, ?_⟩
    have heq : ((‖z‖ ^ 2 : ℝ) : ℂ) • (1 : S) -
        star ((algebraMap ℂ S) z) * (algebraMap ℂ S) z = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_smul_comm, mul_one,
        Complex.star_def, mul_comm, Complex.mul_conj']
      simp
    rw [heq]
    exact CReal.zero
  | X n =>
    let M : ℝ := (monomOrderBound E [(n, false)] : ℝ)
    have hM := CReal_of_CRat (monomOrderBound_mem_CRat E [(n, false)])
    refine ⟨M, ?_, by simpa [M] using hM⟩
    have := one_le_monomOrderBound E [(n, false)]
    have hq : (0 : ℚ) ≤ monomOrderBound E [(n, false)] := by linarith
    dsimp [M]
    exact_mod_cast hq
  | star_X n =>
    let M : ℝ := (monomOrderBound E [(n, true)] : ℝ)
    have hM := CReal_of_CRat (monomOrderBound_mem_CRat E [(n, true)])
    refine ⟨M, ?_, by simpa [M] using hM⟩
    have := one_le_monomOrderBound E [(n, true)]
    have hq : (0 : ℚ) ≤ monomOrderBound E [(n, true)] := by linarith
    dsimp [M]
    exact_mod_cast hq
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁0, hM₁⟩ := ih₁
    obtain ⟨M₂, hM₂0, hM₂⟩ := ih₂
    refine ⟨2 * (M₁ + M₂), by positivity, ?_⟩
    have hsum := CReal.add (CReal.smul zero_le_two (CReal.add hM₁ hM₂)) (CReal.sos (P₁ - P₂))
    convert hsum using 1
    simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub,
      smul_smul]
    push_cast
    module
  | mul P₁ P₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁0, hM₁⟩ := ih₁
    obtain ⟨M₂, hM₂0, hM₂⟩ := ih₂
    refine ⟨M₁ * M₂, mul_nonneg hM₁0 hM₂0, ?_⟩
    have hsum := CReal.add (CReal.smul hM₁0 hM₂) (CReal_conj hM₁ P₂)
    convert hsum using 1
    simp only [smul_sub, mul_sub, sub_mul, star_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, mul_one, mul_assoc]
    push_cast
    abel

private structure CRealState (E : CEPresentation) where
  toFun : TauCeti.StarPolynomial ℂ ℕ →ₗ[ℂ] ℂ
  map_one : toFun 1 = 1
  map_star : ∀ x, toFun (star x) = star (toFun x)
  eq_re_of_isSelfAdjoint : ∀ {X}, IsSelfAdjoint X → toFun X = ((toFun X).re : ℂ)
  re_nonneg_of_CReal : ∀ {X}, CReal E X → 0 ≤ (toFun X).re

private lemma exists_cRealState_of_not_CReal (E : CEPresentation)
    (Q : TauCeti.StarPolynomial ℂ ℕ) {c : ℝ}
    (hnot : ¬ CReal E ((c : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - star Q * Q)) :
    ∃ ω : CRealState E, c ≤ (ω.toFun (star Q * Q)).re := by
  let S := TauCeti.StarPolynomial ℂ ℕ
  have hnot_neg_one : ¬ CReal E (-1 : S) := by
    intro hneg1
    apply hnot
    let H₀ : selfAdjoint S :=
      ⟨(c : ℂ) • (1 : S) - star Q * Q, by
        rw [selfAdjoint.mem_iff, star_sub, star_smul, star_one, star_mul, star_star,
          Complex.star_def, Complex.conj_ofReal]⟩
    obtain ⟨M, hM0, hM⟩ := exists_CReal_order_unit E (-H₀)
    have hpad := CReal.smul hM0 hneg1
    have hsum := CReal.add hM hpad
    convert hsum using 1
    dsimp [H₀]
    module
  let coneSet (H : selfAdjoint S) : Set ℝ := {t : ℝ | CReal E ((t : ℂ) • (1 : S) - H.1)}
  have hcone_ne : ∀ H : selfAdjoint S, (coneSet H).Nonempty := fun H ↦ by
    obtain ⟨M, -, hM⟩ := exists_CReal_order_unit E H
    exact ⟨M, hM⟩
  have hcone_bdd : ∀ H : selfAdjoint S, BddBelow (coneSet H) := fun H ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_CReal_order_unit E (-H)
    refine ⟨-M, fun t ht ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -(t + M) := by linarith
    have hsum := CReal.add ht hM
    have heq : ((t : ℂ) • (1 : S) - H.1) + ((M : ℂ) • (1 : S) - (-H).1) =
        ((t + M : ℝ) : ℂ) • (1 : S) := by
      push_cast
      change ((t : ℂ) • (1 : S) - H.1) + ((M : ℂ) • (1 : S) - (-H.1)) = _
      module
    rw [heq] at hsum
    have hneg := CReal.smul (inv_nonneg.mpr hpos.le) hsum
    have hneg_eq : (((-(t + M))⁻¹ : ℝ) : ℂ) • (((t + M : ℝ) : ℂ) • (1 : S)) = (-1 : S) := by
      rw [smul_smul]
      have hne : (t : ℂ) + (M : ℂ) ≠ 0 := by
        exact_mod_cast (show t + M ≠ 0 by linarith)
      have hprod : (((-(t + M))⁻¹ : ℝ) : ℂ) * ((t + M : ℝ) : ℂ) = -1 := by
        push_cast; field_simp [hne]
      rw [hprod, neg_one_smul]
    rw [hneg_eq] at hneg
    exact hnot_neg_one hneg
  let N (H : selfAdjoint S) : ℝ := sInf (coneSet H)
  have hN_add : ∀ H₁ H₂ : selfAdjoint S, N (H₁ + H₂) ≤ N H₁ + N H₂ := by
    intro H₁ H₂
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨t₁, ht₁, hlt₁⟩ := (csInf_lt_iff (hcone_bdd H₁) (hcone_ne H₁)).mp
      (lt_add_of_pos_right (N H₁) (half_pos hε))
    obtain ⟨t₂, ht₂, hlt₂⟩ := (csInf_lt_iff (hcone_bdd H₂) (hcone_ne H₂)).mp
      (lt_add_of_pos_right (N H₂) (half_pos hε))
    have ht12 : t₁ + t₂ ∈ coneSet (H₁ + H₂) := by
      change CReal E (((t₁ + t₂ : ℝ) : ℂ) • (1 : S) - (H₁ + H₂).1)
      have h := CReal.add ht₁ ht₂
      convert h using 1
      change ((t₁ + t₂ : ℝ) : ℂ) • (1 : S) - (H₁.1 + H₂.1) = _
      push_cast
      module
    exact (csInf_le (hcone_bdd (H₁ + H₂)) ht12).trans_lt (by linarith)
  have hN_hom : ∀ (r : ℝ), 0 < r → ∀ H : selfAdjoint S, N (r • H) = r * N H := by
    intro r hr H
    have hle : ∀ (s : ℝ), 0 < s → ∀ X : selfAdjoint S, N (s • X) ≤ s * N X := by
      intro s hs X
      apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨t, ht, hlt⟩ := (csInf_lt_iff (hcone_bdd X) (hcone_ne X)).mp
        (lt_add_of_pos_right (N X) (div_pos hε hs))
      have hst : s * t ∈ coneSet (s • X) := by
        change CReal E (((s * t : ℝ) : ℂ) • (1 : S) - (s • X).1)
        have h := CReal.smul hs.le ht
        convert h using 1
        change ((s * t : ℝ) : ℂ) • (1 : S) - ((s : ℝ) : ℂ) • X.1 = _
        rw [smul_sub, smul_smul]
        push_cast
        rfl
      calc
        N (s • X) ≤ s * t := csInf_le (hcone_bdd (s • X)) hst
        _ < s * (N X + ε / s) := mul_lt_mul_of_pos_left hlt hs
        _ = s * N X + ε := by rw [mul_add, mul_div_cancel₀ _ hs.ne']
    apply le_antisymm (hle r hr H)
    have hinv := hle r⁻¹ (inv_pos.mpr hr) (r • H)
    rw [inv_smul_smul₀ hr.ne'] at hinv
    calc
      r * N H ≤ r * (r⁻¹ * N (r • H)) := mul_le_mul_of_nonneg_left hinv hr.le
      _ = N (r • H) := mul_inv_cancel_left₀ hr.ne' _
  have hN_zero : N 0 = 0 := by
    have := hN_hom 2 zero_lt_two 0
    rw [smul_zero] at this
    linarith
  let H_Q : selfAdjoint S := ⟨star Q * Q, IsSelfAdjoint.star_mul_self Q⟩
  have hc_le_NQ : c ≤ N H_Q := by
    refine le_csInf (hcone_ne H_Q) fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    have hpad : CReal E (((c - t : ℝ) : ℂ) • (star (1 : S) * (1 : S))) :=
      CReal.smul (sub_nonneg.mpr hlt.le) (CReal.sos (1 : S))
    have hsum := CReal.add ht hpad
    apply hnot
    convert hsum using 1
    rw [star_one, one_mul]
    dsimp [H_Q]; module
  let dom : Submodule ℝ (selfAdjoint S) := Submodule.span ℝ {H_Q}
  have hf_wd : ∀ t₁ t₂ : ℝ, t₁ • H_Q = t₂ • H_Q → t₁ * N H_Q = t₂ * N H_Q := by
    intro t₁ t₂ heq
    by_cases hH0 : H_Q = 0
    · rw [hH0, hN_zero, mul_zero, mul_zero]
    · have hsub : (t₁ - t₂) • H_Q = 0 := by rw [sub_smul, heq, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h0
      · rw [sub_eq_zero.mp h0]
      · exact absurd h0 hH0
  let f_pmap : selfAdjoint S →ₗ.[ℝ] ℝ :=
    { domain := dom
      toFun :=
        { toFun := fun x ↦ (Submodule.mem_span_singleton.mp x.2).choose * N H_Q
          map_add' := fun x y ↦ by
            have hx := (Submodule.mem_span_singleton.mp x.2).choose_spec
            have hy := (Submodule.mem_span_singleton.mp y.2).choose_spec
            have hxy := (Submodule.mem_span_singleton.mp (x + y).2).choose_spec
            have heq : ((Submodule.mem_span_singleton.mp x.2).choose +
                (Submodule.mem_span_singleton.mp y.2).choose) • H_Q =
                (Submodule.mem_span_singleton.mp (x + y).2).choose • H_Q := by
              rw [add_smul, hx, hy]; exact hxy.symm
            linarith [hf_wd _ _ heq]
          map_smul' := fun r x ↦ by
            have hx := (Submodule.mem_span_singleton.mp x.2).choose_spec
            have hrx := (Submodule.mem_span_singleton.mp (r • x).2).choose_spec
            have heq : (r * (Submodule.mem_span_singleton.mp x.2).choose) • H_Q =
                (Submodule.mem_span_singleton.mp (r • x).2).choose • H_Q := by
              rw [mul_smul, hx]; exact hrx.symm
            dsimp
            linarith [hf_wd _ _ heq] } }
  have hf_le : ∀ x : f_pmap.domain, f_pmap x ≤ N x := by
    intro x
    let t := (Submodule.mem_span_singleton.mp x.2).choose
    have ht : t • H_Q = (x : selfAdjoint S) :=
      (Submodule.mem_span_singleton.mp x.2).choose_spec
    change t * N H_Q ≤ N (x : selfAdjoint S)
    rw [← ht]
    rcases lt_trichotomy t 0 with hneg | ht0 | hpos
    · have hs : 0 < -t := neg_pos.mpr hneg
      have h0 : (0 : ℝ) ≤ N ((-t) • H_Q) + N (t • H_Q) := by
        have := hN_add ((-t) • H_Q) (t • H_Q)
        rwa [← add_smul, neg_add_cancel, zero_smul, hN_zero] at this
      rw [hN_hom (-t) hs] at h0
      linarith
    · rw [ht0]; simp [hN_zero]
    · rw [hN_hom t hpos]
  obtain ⟨φ, hφ_eq, hφ_le⟩ := exists_extension_of_le_sublinear f_pmap N hN_hom hN_add hf_le
  have hφ_Q : φ H_Q = N H_Q := by
    have hmem : H_Q ∈ dom := Submodule.mem_span_singleton_self H_Q
    have h1 := hφ_eq ⟨H_Q, hmem⟩
    have h2 := hf_wd (Submodule.mem_span_singleton.mp hmem).choose 1
      ((Submodule.mem_span_singleton.mp hmem).choose_spec.trans (one_smul ℝ H_Q).symm)
    change φ H_Q = (Submodule.mem_span_singleton.mp hmem).choose * N H_Q at h1
    linarith
  have hφ_nonneg : ∀ X : selfAdjoint S, CReal E X.1 → 0 ≤ φ X := by
    intro X hX
    have h0_mem : (0 : ℝ) ∈ coneSet (-X) := by
      change CReal E (((0 : ℝ) : ℂ) • (1 : S) - (-X).1)
      have : ((0 : ℝ) : ℂ) • (1 : S) - (-X).1 = X.1 := by
        change ((0 : ℝ) : ℂ) • (1 : S) - (-X.1) = X.1; simp
      rwa [this]
    have hle0 : φ (-X) ≤ 0 := (hφ_le (-X)).trans (csInf_le (hcone_bdd (-X)) h0_mem)
    rw [map_neg] at hle0
    linarith
  let H_one : selfAdjoint S := ⟨1, IsSelfAdjoint.one S⟩
  have hφ_one : φ H_one = 1 := by
    have h1_le : φ H_one ≤ 1 := by
      have hm : (1 : ℝ) ∈ coneSet H_one := by
        change CReal E (((1 : ℝ) : ℂ) • (1 : S) - H_one.1)
        simpa [H_one] using CReal.zero
      exact (hφ_le H_one).trans (csInf_le (hcone_bdd H_one) hm)
    have hm1_le : φ (-H_one) ≤ -1 := by
      have hm : (-1 : ℝ) ∈ coneSet (-H_one) := by
        change CReal E (((-1 : ℝ) : ℂ) • (1 : S) - (-H_one).1)
        have : ((-1 : ℝ) : ℂ) • (1 : S) - (-H_one).1 = 0 := by
          change ((-1 : ℝ) : ℂ) • (1 : S) - (-1 : S) = 0
          push_cast; module
        rw [this]; exact CReal.zero
      exact (hφ_le (-H_one)).trans (csInf_le (hcone_bdd (-H_one)) hm)
    rw [map_neg] at hm1_le
    linarith
  let reSA (x : S) : selfAdjoint S :=
    ⟨((2⁻¹ : ℝ) : ℂ) • (x + star x), by
      rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, add_comm]; simp⟩
  let imSA (x : S) : selfAdjoint S :=
    ⟨((-(2⁻¹ : ℝ) * Complex.I) : ℂ) • (x - star x), by
      rw [selfAdjoint.mem_iff, star_smul, star_sub, star_star, Complex.star_def]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]
      module⟩
  let ωFun (x : S) : ℂ := (φ (reSA x) : ℂ) + (φ (imSA x) : ℂ) * Complex.I
  have hω_sa : ∀ H : selfAdjoint S, ωFun H.1 = (φ H : ℂ) := by
    intro H
    have hre : reSA H.1 = H := by ext; dsimp [reSA]; rw [H.2.star_eq]; module
    have him : imSA H.1 = 0 := by ext; dsimp [imSA]; rw [H.2.star_eq, sub_self, smul_zero]
    dsimp [ωFun]; rw [hre, him, map_zero]; simp
  have hω_add : ∀ x y : S, ωFun (x + y) = ωFun x + ωFun y := by
    intro x y
    have hre : reSA (x + y) = reSA x + reSA y := by ext; dsimp [reSA]; simp [star_add]; module
    have him : imSA (x + y) = imSA x + imSA y := by ext; dsimp [imSA]; simp [star_add]; module
    dsimp [ωFun]; rw [hre, him, map_add, map_add]; push_cast; ring
  have hω_star : ∀ x : S, ωFun (star x) = star (ωFun x) := by
    intro x
    have hre : reSA (star x) = reSA x := by ext; dsimp [reSA]; rw [star_star, add_comm]
    have him : imSA (star x) = -imSA x := by
      ext; dsimp [imSA]; rw [star_star]; module
    dsimp [ωFun]; rw [hre, him, map_neg]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hω_smul : ∀ (z : ℂ) (x : S), ωFun (z • x) = z * ωFun x := by
    intro z x
    have hre : reSA (z • x) = z.re • reSA x - z.im • imSA x := by
      ext
      change ((2⁻¹ : ℝ) : ℂ) • (z • x + star (z • x)) =
        ((z.re : ℝ) : ℂ) • (((2⁻¹ : ℝ) : ℂ) • (x + star x)) -
          ((z.im : ℝ) : ℂ) • (((-(2⁻¹ : ℝ) * Complex.I) : ℂ) • (x - star x))
      rw [star_smul, Complex.star_def]
      conv_lhs => rw [← Complex.re_add_im z]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, smul_add, smul_sub,
        smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      have h1 : (2⁻¹ : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) =
          (z.re : ℂ) * (2⁻¹ : ℂ) - (z.im : ℂ) * (-(2⁻¹ : ℂ) * Complex.I) := by ring
      have h2 : (2⁻¹ : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * (-Complex.I)) =
          (z.re : ℂ) * (2⁻¹ : ℂ) + (z.im : ℂ) * (-(2⁻¹ : ℂ) * Complex.I) := by ring
      rw [h1, h2]
      module
    have him : imSA (z • x) = z.im • reSA x + z.re • imSA x := by
      ext
      change ((-(2⁻¹ : ℝ) * Complex.I) : ℂ) • (z • x - star (z • x)) =
        ((z.im : ℝ) : ℂ) • (((2⁻¹ : ℝ) : ℂ) • (x + star x)) +
          ((z.re : ℝ) : ℂ) • (((-(2⁻¹ : ℝ) * Complex.I) : ℂ) • (x - star x))
      rw [star_smul, Complex.star_def]
      conv_lhs => rw [← Complex.re_add_im z]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, smul_add, smul_sub,
        smul_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      have hI1 : (-(2⁻¹ : ℂ) * Complex.I) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) =
          (z.im : ℂ) * (2⁻¹ : ℂ) + (z.re : ℂ) * (-(2⁻¹ : ℂ) * Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      have hI2 : -((-(2⁻¹ : ℂ) * Complex.I) * ((z.re : ℂ) + (z.im : ℂ) * (-Complex.I))) =
          (z.im : ℂ) * (2⁻¹ : ℂ) - (z.re : ℂ) * (-(2⁻¹ : ℂ) * Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [sub_eq_add_neg, ← neg_smul, hI1, hI2]
      module
    dsimp [ωFun]
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  let ω : CRealState E :=
    { toFun :=
        { toFun := ωFun
          map_add' := hω_add
          map_smul' := fun z x ↦ by simp [hω_smul] }
      map_one := by
        change ωFun H_one.1 = 1
        rw [hω_sa H_one, hφ_one, Complex.ofReal_one]
      map_star := hω_star
      eq_re_of_isSelfAdjoint := fun {X} hX ↦ by
        have h := hω_sa ⟨X, hX⟩
        change ωFun X = ((ωFun X).re : ℂ)
        rw [h, Complex.ofReal_re]
      re_nonneg_of_CReal := fun {X} hX ↦ by
        have hsa : IsSelfAdjoint X := CReal_isSelfAdjoint hX
        change 0 ≤ (ωFun X).re
        rw [hω_sa ⟨X, hsa⟩, Complex.ofReal_re]
        exact hφ_nonneg ⟨X, hsa⟩ hX }
  refine ⟨ω, ?_⟩
  change c ≤ (ωFun H_Q.1).re
  rw [hω_sa H_Q, Complex.ofReal_re, hφ_Q]
  exact hc_le_NQ

@[ext]
private structure GNSVec {E : CEPresentation} (ω : CRealState E) where
  toPoly : TauCeti.StarPolynomial ℂ ℕ

private def gnsVec {E : CEPresentation} (ω : CRealState E)
    (P : TauCeti.StarPolynomial ℂ ℕ) : GNSVec ω :=
  ⟨P⟩

private noncomputable instance instGNSVecAddCommGroup {E : CEPresentation} (ω : CRealState E) :
    AddCommGroup (GNSVec ω) where
  add a b := ⟨a.toPoly + b.toPoly⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toPoly⟩
  sub a b := ⟨a.toPoly - b.toPoly⟩
  nsmul n a := ⟨n • a.toPoly⟩
  zsmul n a := ⟨n • a.toPoly⟩
  add_assoc a b c := GNSVec.ext (add_assoc a.toPoly b.toPoly c.toPoly)
  zero_add a := GNSVec.ext (zero_add a.toPoly)
  add_zero a := GNSVec.ext (add_zero a.toPoly)
  neg_add_cancel a := GNSVec.ext (neg_add_cancel a.toPoly)
  add_comm a b := GNSVec.ext (add_comm a.toPoly b.toPoly)
  sub_eq_add_neg a b := GNSVec.ext (sub_eq_add_neg a.toPoly b.toPoly)
  nsmul_zero a := GNSVec.ext (zero_nsmul a.toPoly)
  nsmul_succ n a := GNSVec.ext (succ_nsmul a.toPoly n)
  zsmul_zero' a := GNSVec.ext (zero_zsmul a.toPoly)
  zsmul_succ' n a := GNSVec.ext (SubNegMonoid.zsmul_succ' n a.toPoly)
  zsmul_neg' n a := GNSVec.ext (SubNegMonoid.zsmul_neg' n a.toPoly)

private noncomputable instance instGNSVecModule {E : CEPresentation} (ω : CRealState E) :
    Module ℂ (GNSVec ω) where
  smul z a := ⟨z • a.toPoly⟩
  one_smul a := GNSVec.ext (one_smul ℂ a.toPoly)
  mul_smul z w a := GNSVec.ext (mul_smul z w a.toPoly)
  smul_zero z := GNSVec.ext (smul_zero z)
  smul_add z a b := GNSVec.ext (smul_add z a.toPoly b.toPoly)
  add_smul z w a := GNSVec.ext (add_smul z w a.toPoly)
  zero_smul a := GNSVec.ext (zero_smul ℂ a.toPoly)

private noncomputable instance instGNSVecCore {E : CEPresentation} (ω : CRealState E) :
    PreInnerProductSpace.Core ℂ (GNSVec ω) where
  inner a b := ω.toFun (star a.toPoly * b.toPoly)
  conj_inner_symm a b := by
    change star (ω.toFun (star b.toPoly * a.toPoly)) = ω.toFun (star a.toPoly * b.toPoly)
    rw [← ω.map_star, star_mul, star_star]
  re_inner_nonneg a := ω.re_nonneg_of_CReal (CReal.sos a.toPoly)
  add_left a b c := by
    change ω.toFun (star (a.toPoly + b.toPoly) * c.toPoly) = _
    rw [star_add, add_mul, map_add]
  smul_left a b z := by
    change ω.toFun (star (z • a.toPoly) * b.toPoly) = _
    rw [star_smul, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def]

private noncomputable instance instGNSVecSeminormed {E : CEPresentation} (ω : CRealState E) :
    SeminormedAddCommGroup (GNSVec ω) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (GNSVec ω) _ _ _ (instGNSVecCore ω)

private noncomputable instance instGNSVecInner {E : CEPresentation} (ω : CRealState E) :
    InnerProductSpace ℂ (GNSVec ω) :=
  InnerProductSpace.ofCore (instGNSVecCore ω)

private lemma gnsVec_inner {E : CEPresentation} (ω : CRealState E) (a b : GNSVec ω) :
    ⟪a, b⟫_ℂ = ω.toFun (star a.toPoly * b.toPoly) := rfl

private lemma gnsVec_norm_sq {E : CEPresentation} (ω : CRealState E) (x : GNSVec ω) :
    ‖x‖ ^ 2 = (ω.toFun (star x.toPoly * x.toPoly)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) x, gnsVec_inner]
  rfl

private lemma gnsVec_mul_bound {E : CEPresentation} (ω : CRealState E)
    (P : TauCeti.StarPolynomial ℂ ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hP : CReal E (((M ^ 2 : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - star P * P))
    (x : GNSVec ω) :
    ‖gnsVec ω (P * x.toPoly)‖ ≤ M * ‖x‖ := by
  have hconj := CReal_conj hP x.toPoly
  have hre := ω.re_nonneg_of_CReal hconj
  have hexp : star x.toPoly *
      (((M ^ 2 : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - star P * P) * x.toPoly =
      ((M ^ 2 : ℝ) : ℂ) • (star x.toPoly * x.toPoly) -
        star (P * x.toPoly) * (P * x.toPoly) := by
    simp [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
  rw [hexp, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hre
  have hsq : ‖gnsVec ω (P * x.toPoly)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [mul_pow, gnsVec_norm_sq, gnsVec_norm_sq]
    exact hre
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM0 (norm_nonneg x))).2

private noncomputable def gnsLeftMulCLM {E : CEPresentation} (ω : CRealState E)
    (P : TauCeti.StarPolynomial ℂ ℕ) : GNSVec ω →L[ℂ] GNSVec ω :=
  let hord := exists_CReal_order_unit E ⟨star P * P, IsSelfAdjoint.star_mul_self P⟩
  let M := hord.choose
  LinearMap.mkContinuous
    { toFun := fun x ↦ gnsVec ω (P * x.toPoly)
      map_add' := fun x y ↦ GNSVec.ext (mul_add P x.toPoly y.toPoly)
      map_smul' := fun z x ↦ GNSVec.ext (mul_smul_comm z P x.toPoly) }
    (Real.sqrt M)
    (fun x ↦ gnsVec_mul_bound ω P (Real.sqrt_nonneg M)
      (by
        have hM := hord.choose_spec
        have hsq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM.1
        rw [hsq]
        exact hM.2) x)

private abbrev GNSHilbert {E : CEPresentation} (ω : CRealState E) : Type :=
  UniformSpace.Completion (GNSVec ω)

private noncomputable def gnsLeftCLM {E : CEPresentation} (ω : CRealState E)
    (P : TauCeti.StarPolynomial ℂ ℕ) : GNSHilbert ω →L[ℂ] GNSHilbert ω :=
  (gnsLeftMulCLM ω P).completion

private lemma gnsLeftCLM_coe {E : CEPresentation} (ω : CRealState E)
    (P : TauCeti.StarPolynomial ℂ ℕ) (x : GNSVec ω) :
    gnsLeftCLM ω P (x : GNSHilbert ω) = (gnsVec ω (P * x.toPoly) : GNSHilbert ω) := by
  rw [gnsLeftCLM, ContinuousLinearMap.completion_apply_coe]
  rfl

private lemma gnsCLM_ext {E : CEPresentation} {ω : CRealState E}
    {f g : GNSHilbert ω →L[ℂ] GNSHilbert ω}
    (h : ∀ x : GNSVec ω, f (x : GNSHilbert ω) = g (x : GNSHilbert ω)) :
    f = g :=
  DFunLike.coe_injective <|
    UniformSpace.Completion.denseRange_coe.equalizer f.continuous g.continuous (funext h)

private noncomputable def gnsStarAlgHom {E : CEPresentation} (ω : CRealState E) :
    TauCeti.StarPolynomial ℂ ℕ →⋆ₐ[ℂ] (GNSHilbert ω →L[ℂ] GNSHilbert ω) where
  toFun := gnsLeftCLM ω
  map_one' := by
    apply gnsCLM_ext; intro x
    change gnsLeftCLM ω 1 (x : GNSHilbert ω) = (x : GNSHilbert ω)
    rw [gnsLeftCLM_coe]
    exact congrArg UniformSpace.Completion.coe' (GNSVec.ext (one_mul x.toPoly))
  map_mul' P₁ P₂ := by
    apply gnsCLM_ext; intro x
    change gnsLeftCLM ω (P₁ * P₂) (x : GNSHilbert ω) =
      gnsLeftCLM ω P₁ (gnsLeftCLM ω P₂ (x : GNSHilbert ω))
    rw [gnsLeftCLM_coe, gnsLeftCLM_coe, gnsLeftCLM_coe]
    exact congrArg UniformSpace.Completion.coe' (GNSVec.ext (mul_assoc P₁ P₂ x.toPoly))
  map_zero' := by
    apply gnsCLM_ext; intro x
    change gnsLeftCLM ω 0 (x : GNSHilbert ω) = 0
    rw [gnsLeftCLM_coe, ← UniformSpace.Completion.coe_zero]
    exact congrArg UniformSpace.Completion.coe' (GNSVec.ext (zero_mul x.toPoly))
  map_add' P₁ P₂ := by
    apply gnsCLM_ext; intro x
    change gnsLeftCLM ω (P₁ + P₂) (x : GNSHilbert ω) =
      gnsLeftCLM ω P₁ (x : GNSHilbert ω) + gnsLeftCLM ω P₂ (x : GNSHilbert ω)
    rw [gnsLeftCLM_coe, gnsLeftCLM_coe, gnsLeftCLM_coe, ← UniformSpace.Completion.coe_add]
    exact congrArg UniformSpace.Completion.coe' (GNSVec.ext (add_mul P₁ P₂ x.toPoly))
  commutes' z := by
    apply gnsCLM_ext; intro x
    change gnsLeftCLM ω ((algebraMap ℂ _) z) (x : GNSHilbert ω) =
      ((algebraMap ℂ (GNSHilbert ω →L[ℂ] GNSHilbert ω)) z) (x : GNSHilbert ω)
    rw [gnsLeftCLM_coe, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ← UniformSpace.Completion.coe_smul]
    rfl
  map_star' P := by
    apply gnsCLM_ext; intro x
    apply ext_inner_left ℂ
    have hfun :
        (fun η : GNSHilbert ω ↦ ⟪η, gnsLeftCLM ω (star P) (x : GNSHilbert ω)⟫_ℂ) =
          (fun η : GNSHilbert ω ↦
            ⟪η, (ContinuousLinearMap.adjoint (gnsLeftCLM ω P)) (x : GNSHilbert ω)⟫_ℂ) := by
      refine UniformSpace.Completion.denseRange_coe.equalizer
        (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_
      funext y
      dsimp only [Function.comp_def]
      rw [ContinuousLinearMap.adjoint_inner_right, gnsLeftCLM_coe, gnsLeftCLM_coe,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
        gnsVec_inner, gnsVec_inner]
      change ω.toFun (star y.toPoly * (star P * x.toPoly)) =
        ω.toFun (star (P * y.toPoly) * x.toPoly)
      rw [star_mul, mul_assoc]
    exact fun η ↦ congrFun hfun η

private lemma gnsStarAlgHom_isRepresentation {E : CEPresentation} (ω : CRealState E) :
    IsRepresentation E.relations (fun n ↦ gnsStarAlgHom ω (TauCeti.StarPolynomial.X n)) := by
  have hlift_eq :
      TauCeti.StarPolynomial.lift (fun n ↦ gnsStarAlgHom ω (TauCeti.StarPolynomial.X n)) =
        gnsStarAlgHom ω :=
    TauCeti.StarPolynomial.hom_ext fun n ↦ TauCeti.StarPolynomial.lift_X _ n
  rintro r (⟨n, rfl⟩ | ⟨m, rr, hrr, rfl⟩)
  · rw [hlift_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (E.genBound n).toReal_nonneg fun ξ ↦ ?_
    refine UniformSpace.Completion.denseRange_coe.induction_on ξ
      (isClosed_le ((gnsLeftCLM ω _).continuous.norm) (continuous_const.mul continuous_norm))
      fun x ↦ ?_
    change ‖gnsLeftCLM ω (TauCeti.StarPolynomial.X n) (x : GNSHilbert ω)‖ ≤
      (E.genBound n).toReal * ‖(x : GNSHilbert ω)‖
    rw [gnsLeftCLM_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    apply gnsVec_mul_bound ω _ (E.genBound n).toReal_nonneg
    have hg := CReal_of_CRat (genRel_mem_CRat E n)
    rwa [toStarPolynomial_genRelPoly] at hg
  · rw [hlift_eq, RatCStarRelation.toCStarRelation_poly, RatCStarRelation.toCStarRelation_bound]
    refine ContinuousLinearMap.opNorm_le_bound _ rr.bound.toReal_nonneg fun ξ ↦ ?_
    refine UniformSpace.Completion.denseRange_coe.induction_on ξ
      (isClosed_le ((gnsLeftCLM ω _).continuous.norm) (continuous_const.mul continuous_norm))
      fun x ↦ ?_
    change ‖gnsLeftCLM ω rr.poly.toStarPolynomial (x : GNSHilbert ω)‖ ≤
      rr.bound.toReal * ‖(x : GNSHilbert ω)‖
    rw [gnsLeftCLM_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    apply gnsVec_mul_bound ω _ rr.bound.toReal_nonneg
    have he := CReal_of_CRat (enumRel_mem_CRat E hrr)
    rwa [toStarPolynomial_enumRelPoly] at he

private lemma norm_polyHom_sq_ge_of_not_CReal (E : CEPresentation)
    (Q : TauCeti.StarPolynomial ℂ ℕ) {c : ℝ}
    (hnot : ¬ CReal E ((c : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - star Q * Q)) :
    c ≤ ‖UniversalCStarAlgebra.polyHom E.relations E.hasGeneratorBounds Q‖ ^ 2 := by
  obtain ⟨ω, hc_le⟩ := exists_cRealState_of_not_CReal E Q hnot
  let v₁ : GNSHilbert ω := (gnsVec ω 1 : GNSHilbert ω)
  have hnorm_1 : ‖v₁‖ = 1 := by
    dsimp [v₁]
    rw [UniformSpace.Completion.norm_coe]
    have hsq := gnsVec_norm_sq ω (gnsVec ω 1)
    change ‖gnsVec ω 1‖ ^ 2 = (ω.toFun (star (1 : TauCeti.StarPolynomial ℂ ℕ) * 1)).re at hsq
    simp only [star_one, one_mul, ω.map_one, Complex.one_re] at hsq
    nlinarith [norm_nonneg (gnsVec ω 1)]
  have hnorm_Q1 : ‖gnsStarAlgHom ω Q v₁‖ ^ 2 = (ω.toFun (star Q * Q)).re := by
    change ‖gnsLeftCLM ω Q (gnsVec ω 1 : GNSHilbert ω)‖ ^ 2 = _
    rw [gnsLeftCLM_coe, UniformSpace.Completion.norm_coe, gnsVec_norm_sq]
    change (ω.toFun (star (Q * 1) * (Q * 1))).re = _
    rw [mul_one]
  have hle_op : ‖gnsStarAlgHom ω Q v₁‖ ≤ ‖gnsStarAlgHom ω Q‖ := by
    simpa [hnorm_1] using (gnsStarAlgHom ω Q).le_opNorm v₁
  have hle_univ : ‖gnsStarAlgHom ω Q‖ ≤
      ‖UniversalCStarAlgebra.polyHom E.relations E.hasGeneratorBounds Q‖ := by
    rw [UniversalCStarAlgebra.norm_polyHom]
    have hlift_eq :
        TauCeti.StarPolynomial.lift (fun n ↦ gnsStarAlgHom ω (TauCeti.StarPolynomial.X n)) Q =
          gnsStarAlgHom ω Q := by
      have hc0 :
          TauCeti.StarPolynomial.lift (fun n ↦ gnsStarAlgHom ω (TauCeti.StarPolynomial.X n)) =
            gnsStarAlgHom ω :=
        TauCeti.StarPolynomial.hom_ext fun n ↦ TauCeti.StarPolynomial.lift_X _ n
      exact DFunLike.congr_fun hc0 Q
    rw [← hlift_eq]
    exact norm_lift_le_univSeminorm E.hasGeneratorBounds (gnsStarAlgHom_isRepresentation ω) Q
  calc
    c ≤ (ω.toFun (star Q * Q)).re := hc_le
    _ = ‖gnsStarAlgHom ω Q v₁‖ ^ 2 := hnorm_Q1.symm
    _ ≤ ‖UniversalCStarAlgebra.polyHom E.relations E.hasGeneratorBounds Q‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hle_op.trans hle_univ) 2

/-- **Uniform Fox Upper-c.e. Norm Theorem**: for any computable family `E : α → CEPresentation`
over a `Primcodable` parameter type `α`, the strict rational upper-norm relation
`‖q((E a).gen)‖ < r` is recursively enumerable (`REPred`) in `(a, q, r)`. -/
theorem rePred_norm_lt_of_cePresentation_family {α : Type*} [Primcodable α]
    (E : α → CEPresentation)
    (hgb : _root_.Computable₂ fun (a : α) (n : ℕ) ↦ (E a).genBound n)
    (hrel : _root_.Computable₂ fun (a : α) (m : ℕ) ↦ (E a).relEnum m) :
    REPred (fun aqr : α × RatStarPoly ℕ × RatCode ↦
      ‖aqr.2.1.eval (E aqr.1).gen‖ < (aqr.2.2.val : ℝ)) := by
  let checkCert (aqr : α × RatStarPoly ℕ × RatCode) (w : RatCode × QuadCert) : Prop :=
    0 < aqr.2.2.val ∧ 0 < w.1.val ∧ validQuadCert w.2 ∧
      (evalQuadCert (E aqr.1) w.2).toStarPolynomial =
        (RatStarPoly.sub (RatStarPoly.const ⟨aqr.2.2.val ^ 2 - w.1.val, 0⟩)
          (RatStarPoly.mul (RatStarPoly.starPoly aqr.2.1) aqr.2.1)).toStarPolynomial
  have hcomp_check : ComputablePred (Function.uncurry checkCert) := by
    let X := (α × RatStarPoly ℕ × RatCode) × (RatCode × QuadCert)
    have ha : _root_.Computable (fun x : X ↦ x.1.1) :=
      _root_.Computable.fst.comp _root_.Computable.fst
    have hq : _root_.Computable (fun x : X ↦ x.1.2.1) :=
      _root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.fst)
    have hr : _root_.Computable (fun x : X ↦ x.1.2.2) :=
      _root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.fst)
    have hε : _root_.Computable (fun x : X ↦ x.2.1) :=
      _root_.Computable.fst.comp _root_.Computable.snd
    have hcert : _root_.Computable (fun x : X ↦ x.2.2) :=
      _root_.Computable.snd.comp _root_.Computable.snd
    have hr_pos : ComputablePred (fun x : X ↦ 0 < x.1.2.2.val) :=
      RatCode.computablePred_lt.comp
        (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) hr)
    have hε_pos : ComputablePred (fun x : X ↦ 0 < x.2.1.val) :=
      RatCode.computablePred_lt.comp
        (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) hε)
    have hval : ComputablePred (fun x : X ↦ validQuadCert x.2.2) :=
      computablePred_validQuadCert.comp hcert
    have hr2_sub : _root_.Computable
        (fun x : X ↦ (⟨x.1.2.2.val ^ 2 - x.2.1.val⟩ : RatCode)) :=
      (RatCode.computable_sub.comp (RatCode.computable_mul.comp hr hr) hε).of_eq fun _ ↦ by
        ext; ring
    have hrhs_poly : _root_.Computable (fun x : X ↦
        RatStarPoly.sub (RatStarPoly.const ⟨x.1.2.2.val ^ 2 - x.2.1.val, 0⟩)
          (RatStarPoly.mul (RatStarPoly.starPoly x.1.2.1) x.1.2.1)) := by
      have hconst : _root_.Computable (fun x : X ↦
          RatStarPoly.const (ι := ℕ) ⟨x.1.2.2.val ^ 2 - x.2.1.val, 0⟩) :=
        RatStarPoly.primrec_const.to_comp.comp
          (GaussianRat.computable_mkCode.comp hr2_sub
            (_root_.Computable.const (⟨0⟩ : RatCode)))
      exact RatStarPoly.computable_sub.comp hconst
        (RatStarPoly.computable_mul.comp (RatStarPoly.computable_starPoly.comp hq) hq)
    have heq_poly : ComputablePred (fun x : X ↦
        (evalQuadCert (E x.1.1) x.2.2).toStarPolynomial =
          (RatStarPoly.sub (RatStarPoly.const ⟨x.1.2.2.val ^ 2 - x.2.1.val, 0⟩)
            (RatStarPoly.mul (RatStarPoly.starPoly x.1.2.1) x.1.2.1)).toStarPolynomial) :=
      RatStarPoly.computablePred_toStarPolynomial_eq.comp
        (_root_.Computable.pair
          ((computable_evalQuadCert_family E hgb hrel).comp ha hcert) hrhs_poly)
    exact hr_pos.and (hε_pos.and (hval.and heq_poly))
  refine (ComputablePred.rePred_exists hcomp_check).of_eq fun ⟨a, q, r⟩ ↦ ?_
  dsimp [Function.uncurry, checkCert]
  constructor
  · rintro ⟨⟨ε, cert⟩, hr_pos, hε_pos, hvalid, hpoly_eq⟩
    let _ := CStarAlgebra.spectralOrder (E a).Algebra
    have _ := CStarAlgebra.spectralOrderedRing (E a).Algebra
    have hnn := evalQuadCert_nonneg (E a) hvalid
    have halg_const :
        GaussianRat.toComplex ⟨r.val ^ 2 - ε.val, 0⟩ • (1 : (E a).Algebra) =
          algebraMap ℝ (E a).Algebra ((r.val : ℝ) ^ 2 - (ε.val : ℝ)) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (E a).Algebra, Algebra.algebraMap_eq_smul_one]
      congr 1
      simp
    have heval_eq : (evalQuadCert (E a) cert).eval (E a).gen =
        algebraMap ℝ (E a).Algebra ((r.val : ℝ) ^ 2 - (ε.val : ℝ)) -
          star (q.eval (E a).gen) * q.eval (E a).gen := by
      rw [RatStarPoly.eval_eq_lift_toStarPolynomial, hpoly_eq]
      simp only [RatStarPoly.toStarPolynomial_sub, RatStarPoly.toStarPolynomial_const,
        RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly,
        map_sub, map_smul, map_one, map_mul, map_star, ← RatStarPoly.eval_eq_lift_toStarPolynomial]
      rw [halg_const, map_sub]
    rw [heval_eq, sub_nonneg] at hnn
    have hr_pos_r : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast hr_pos
    have hε_pos_r : (0 : ℝ) < (ε.val : ℝ) := by exact_mod_cast hε_pos
    by_cases hdiff_nn : 0 ≤ (r.val : ℝ) ^ 2 - (ε.val : ℝ)
    · have hnorm_sq : ‖star (q.eval (E a).gen) * q.eval (E a).gen‖ ≤
          (r.val : ℝ) ^ 2 - (ε.val : ℝ) :=
        (CStarAlgebra.norm_le_iff_le_algebraMap _ hdiff_nn (star_mul_self_nonneg _)).mpr hnn
      rw [CStarRing.norm_star_mul_self, ← sq] at hnorm_sq
      nlinarith [norm_nonneg (q.eval (E a).gen)]
    · push Not at hdiff_nn
      let p : ℝ := (ε.val : ℝ) - (r.val : ℝ) ^ 2
      have hp_pos : 0 < p := by dsimp [p]; linarith
      have h0_le_neg : (0 : (E a).Algebra) ≤ algebraMap ℝ (E a).Algebra (-p) := by
        have heq_p : (r.val : ℝ) ^ 2 - (ε.val : ℝ) = -p := by dsimp [p]; ring
        rw [← heq_p]
        exact (star_mul_self_nonneg _).trans hnn
      have h1_le_0 : (1 : (E a).Algebra) ≤ 0 := by
        have hscaled := smul_nonneg (inv_nonneg.mpr hp_pos.le) h0_le_neg
        have halg_eq : (p⁻¹ : ℝ) • algebraMap ℝ (E a).Algebra (-p) = (-1 : (E a).Algebra) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg,
            inv_mul_cancel₀ hp_pos.ne', neg_one_smul]
        rw [halg_eq] at hscaled
        have := add_le_add hscaled (le_refl (1 : (E a).Algebra))
        simpa using this
      have h1_eq_0 : (1 : (E a).Algebra) = 0 := le_antisymm h1_le_0 zero_le_one
      have hx0 : q.eval (E a).gen = 0 := by rw [← one_mul (q.eval (E a).gen), h1_eq_0, zero_mul]
      rw [hx0, norm_zero]
      exact hr_pos_r
  · intro hlt
    have hr_pos_r : (0 : ℝ) < (r.val : ℝ) := (norm_nonneg _).trans_lt hlt
    have hr_pos : 0 < r.val := by exact_mod_cast hr_pos_r
    have hsq_lt : ‖q.eval (E a).gen‖ ^ 2 < (r.val : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr_pos_r]; exact hlt)
    let gap : ℝ := (r.val : ℝ) ^ 2 - ‖q.eval (E a).gen‖ ^ 2
    have hgap_pos : 0 < gap := sub_pos.mpr hsq_lt
    obtain ⟨_, ⟨ε_q, rfl⟩, hε_dist⟩ := Metric.mem_closure_iff.mp
      (Rat.denseRange_cast (𝕜 := ℝ) (gap / 4)) (gap / 8) (by positivity)
    rw [Real.dist_eq] at hε_dist
    have hε_bounds := abs_lt.mp hε_dist
    have hε_pos_r : (0 : ℝ) < (ε_q : ℝ) := by linarith
    have hε_pos : 0 < ε_q := by exact_mod_cast hε_pos_r
    have h2ε_lt : 2 * (ε_q : ℝ) < gap := by linarith
    have hCReal : CReal (E a) ((((r.val ^ 2 - 2 * ε_q : ℚ) : ℝ) : ℂ) •
        (1 : TauCeti.StarPolynomial ℂ ℕ) - star q.toStarPolynomial * q.toStarPolynomial) := by
      by_contra hnot
      have hge := norm_polyHom_sq_ge_of_not_CReal (E a) q.toStarPolynomial hnot
      have hpoly_eq_eval :
          UniversalCStarAlgebra.polyHom (E a).relations (E a).hasGeneratorBounds
            q.toStarPolynomial = q.eval (E a).gen := by
        rw [← UniversalCStarAlgebra.lift_ι_eq_polyHom]; rfl
      rw [hpoly_eq_eval] at hge
      push_cast at hge
      dsimp [gap] at h2ε_lt
      linarith
    have hCRat : ((((r.val ^ 2 - ε_q : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        star q.toStarPolynomial * q.toStarPolynomial) ∈ CRat (E a) := by
      have := round_CReal_to_CRat (E a) q hε_pos hCReal
      have hsum_q : r.val ^ 2 - 2 * ε_q + ε_q = r.val ^ 2 - ε_q := by ring
      rwa [hsum_q] at this
    obtain ⟨cert, hvalid, hcert_eq⟩ := hCRat
    refine ⟨(⟨ε_q⟩, cert), hr_pos, hε_pos, hvalid, ?_⟩
    rw [hcert_eq]
    simp only [RatStarPoly.toStarPolynomial_sub, RatStarPoly.toStarPolynomial_const,
      RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly]
    congr 2
    simp

/-- **Fox's Upper-c.e. Norm Theorem** (Fox, Theorem 3.3, cited at `main.tex:259, 317, 483`): for
every c.e. presentation `E : CEPresentation`, the strict rational upper-norm relation
`‖q(E.gen)‖ < r` is recursively enumerable (`REPred`). -/
theorem rePred_norm_lt_of_cePresentation (E : CEPresentation) :
    REPred (fun qr : RatStarPoly ℕ × RatCode ↦ ‖qr.1.eval E.gen‖ < (qr.2.val : ℝ)) :=
  (rePred_norm_lt_of_cePresentation_family (fun _ : Unit ↦ E)
    (_root_.Computable.to₂ (E.computable_genBound.comp _root_.Computable.snd))
    (_root_.Computable.to₂ (E.computable_relEnum.comp _root_.Computable.snd))).comp
    (_root_.Computable.pair (_root_.Computable.const ()) _root_.Computable.id)

end FoxUpperNormTheorem

section PrimcodableEncodingHelpers

/-- Canonical `Primcodable`-backed `ℕ`-encoding avoiding `Encodable.Prod` diamonds. -/
@[expose] def primEncode {α : Type*} [Primcodable α] (a : α) : ℕ :=
  @Encodable.encode α Primcodable.toEncodable a

/-- Canonical `Primcodable`-backed `ℕ`-decoding avoiding `Encodable.Prod` diamonds. -/
@[expose] def primDecode (α : Type*) [Primcodable α] (n : ℕ) : Option α :=
  @Encodable.decode α Primcodable.toEncodable n

theorem primEncodek {α : Type*} [Primcodable α] (a : α) :
    primDecode α (primEncode a) = some a :=
  @Encodable.encodek α Primcodable.toEncodable a

theorem computable_primEncode {α : Type*} [Primcodable α] :
    _root_.Computable (primEncode (α := α)) :=
  _root_.Computable.encode

theorem computable_primDecode (α : Type*) [Primcodable α] :
    _root_.Computable (primDecode α) :=
  _root_.Computable.decode

theorem computablePred_of_bool {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : _root_.Computable f) : ComputablePred (fun a : α ↦ f a = true) :=
  _root_.Computable.computablePred (p := fun a : α ↦ f a = true) (hf.of_eq fun _ ↦ by simp)

theorem computablePred_forall_mem_list_of {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → List β} (hg : _root_.Computable g) {p : α × β → Prop}
    (hp : ComputablePred p) : ComputablePred (fun a : α ↦ ∀ b ∈ g a, p (a, b)) := by
  classical
  let f (a : α) : Bool := (g a).foldr (fun b acc ↦ decide (p (a, b)) && acc) true
  have hstep : _root_.Computable (fun x : α × (β × Bool) ↦
      decide (p (x.1, x.2.1)) && x.2.2) :=
    Primrec.and.to_comp.comp
      (hp.decide.comp (_root_.Computable.pair _root_.Computable.fst
        (_root_.Computable.fst.comp _root_.Computable.snd)))
      (_root_.Computable.snd.comp _root_.Computable.snd)
  have hf : _root_.Computable f :=
    computable_list_foldr hg (_root_.Computable.const true) (_root_.Computable.to₂ hstep)
  refine (computablePred_of_bool hf).of_eq fun a ↦ ?_
  dsimp [f]
  generalize g a = L
  induction L with
  | nil => simp
  | cons hd tl ih => simp [Bool.and_eq_true, decide_eq_true_eq, ih]

/-- Evaluate `coeffs : List RatCode` at `t : ℚ` as a `RatCode`. -/
def evalUniRatCode (coeffs : List RatCode) (t : RatCode) : RatCode :=
  ⟨coeffs.foldr (fun c acc ↦ c.val + t.val * acc) 0⟩

@[simp] theorem evalUniRatCode_val_nil (t : RatCode) :
    (evalUniRatCode [] t).val = 0 := by
  dsimp [evalUniRatCode]

@[simp] theorem evalUniRatCode_val_cons (c : RatCode) (tl : List RatCode) (t : RatCode) :
    (evalUniRatCode (c :: tl) t).val = c.val + t.val * (evalUniRatCode tl t).val := by
  dsimp [evalUniRatCode]

/-- Certified rational Lipschitz constant of `evalUniRatCode coeffs` on `[0, R]` (`0 ≤ R`). -/
def uniRatLipBound (coeffs : List RatCode) (R : RatCode) : RatCode :=
  ⟨((coeffs.zipIdx).map fun (c, d) ↦
    if d = 0 then (0 : ℚ) else (d : ℚ) * |c.val| * R.val ^ (d - 1)).sum⟩

theorem uniRatLipBound_val (coeffs : List RatCode) (R : RatCode) :
    (uniRatLipBound coeffs R).val =
      ((coeffs.zipIdx).map fun (c, d) ↦
        if d = 0 then (0 : ℚ) else (d : ℚ) * |c.val| * R.val ^ (d - 1)).sum := by
  dsimp [uniRatLipBound]

/-- Certified rational upper bound on `sup_{t ∈ [0, R]} |P(t)|` using `N + 1` grid points. -/
def certUniSupBound (coeffs : List RatCode) (R : RatCode) (N : ℕ) : RatCode :=
  let Npos : ℕ := N + 1
  let gridMax : ℚ := ((List.range (Npos + 1)).map fun (m : ℕ) ↦
    |(evalUniRatCode coeffs ⟨(m : ℚ) * R.val / (Npos : ℚ)⟩).val|).foldr max 0
  ⟨gridMax + (uniRatLipBound coeffs R).val * (R.val / (Npos : ℚ))⟩

theorem certUniSupBound_val (coeffs : List RatCode) (R : RatCode) (N : ℕ) :
    (certUniSupBound coeffs R N).val =
      ((List.range (N + 1 + 1)).map fun (m : ℕ) ↦
        |(evalUniRatCode coeffs ⟨(m : ℚ) * R.val / ((N + 1 : ℕ) : ℚ)⟩).val|).foldr max 0 +
        (uniRatLipBound coeffs R).val * (R.val / ((N + 1 : ℕ) : ℚ)) := by
  dsimp [certUniSupBound]

theorem computable_evalUniRatCode : _root_.Computable₂ evalUniRatCode := by
  have hstep : _root_.Computable
      (fun x : (List RatCode × RatCode) × (RatCode × RatCode) ↦
        (⟨x.2.1.val + x.1.2.val * x.2.2.val⟩ : RatCode)) :=
    RatCode.computable_add.comp (_root_.Computable.fst.comp _root_.Computable.snd)
      (RatCode.computable_mul.comp (_root_.Computable.snd.comp _root_.Computable.fst)
        (_root_.Computable.snd.comp _root_.Computable.snd))
  have hmain : _root_.Computable (fun p : List RatCode × RatCode ↦ evalUniRatCode p.1 p.2) := by
    refine (computable_list_foldr _root_.Computable.fst (_root_.Computable.const (⟨0⟩ : RatCode))
      (_root_.Computable.to₂ hstep)).of_eq fun ⟨L, t⟩ ↦ ?_
    ext
    dsimp [evalUniRatCode]
    induction L with
    | nil => rfl
    | cons hd tl ih => simp [← ih]
  exact _root_.Computable.to₂ hmain

private lemma computable_ratPow :
    _root_.Computable₂ (fun (r : RatCode) (d : ℕ) ↦ (⟨r.val ^ d⟩ : RatCode)) := by
  have hstep : _root_.Computable
      (fun x : (RatCode × ℕ) × (ℕ × RatCode) ↦ (⟨x.1.1.val * x.2.2.val⟩ : RatCode)) :=
    RatCode.computable_mul.comp (_root_.Computable.fst.comp _root_.Computable.fst)
      (_root_.Computable.snd.comp _root_.Computable.snd)
  have hmain : _root_.Computable (fun p : RatCode × ℕ ↦ (⟨p.1.val ^ p.2⟩ : RatCode)) := by
    refine (_root_.Computable.nat_rec _root_.Computable.snd
      (_root_.Computable.const (⟨1⟩ : RatCode))
      (_root_.Computable.to₂ hstep)).of_eq fun ⟨r, d⟩ ↦ ?_
    ext
    induction d with
    | zero => simp
    | succ d ih => simp [pow_succ', ih]
  exact _root_.Computable.to₂ hmain

theorem computable_uniRatLipBound : _root_.Computable₂ uniRatLipBound := by
  have hrange : Primrec (fun p : List RatCode × RatCode ↦ List.range p.1.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)
  let X := (List RatCode × RatCode) × (ℕ × RatCode)
  have hstep : _root_.Computable (fun x : X ↦
      if decide (x.2.1 = 0) then x.2.2
      else ⟨((x.2.1 : ℚ) * |((x.1.1[x.2.1]?).getD ⟨0⟩).val| *
        x.1.2.val ^ (x.2.1 - 1)) + x.2.2.val⟩) := by
    have hd : _root_.Computable (fun x : X ↦ x.2.1) :=
      _root_.Computable.fst.comp _root_.Computable.snd
    have hacc : _root_.Computable (fun x : X ↦ x.2.2) :=
      _root_.Computable.snd.comp _root_.Computable.snd
    have hR : _root_.Computable (fun x : X ↦ x.1.2) :=
      _root_.Computable.snd.comp _root_.Computable.fst
    have hget : _root_.Computable (fun x : X ↦ x.1.1[x.2.1]?) :=
      _root_.Computable.list_getElem?.comp
        (_root_.Computable.fst.comp _root_.Computable.fst) hd
    have hc : _root_.Computable (fun x : X ↦ (x.1.1[x.2.1]?).getD ⟨0⟩) :=
      _root_.Computable.option_getD hget (_root_.Computable.const (⟨0⟩ : RatCode))
    have hd0 : _root_.Computable (fun x : X ↦ decide (x.2.1 = 0)) :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).decide.to_comp
    have hterm : _root_.Computable (fun x : X ↦
        (⟨(x.2.1 : ℚ) * |((x.1.1[x.2.1]?).getD ⟨0⟩).val| *
          x.1.2.val ^ (x.2.1 - 1)⟩ : RatCode)) := by
      have h1 := RatCode.computable_mul.comp (RatCode.computable_ofNat.comp hd)
        (RatCode.computable_abs.comp hc)
      have h2 := computable_ratPow.comp hR
        ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).to_comp)
      exact (RatCode.computable_mul.comp h1 h2).of_eq fun x ↦ by ext; rfl
    exact (_root_.Computable.cond hd0 hacc (RatCode.computable_add.comp hterm hacc)).of_eq
      fun x ↦ by cases decide (x.2.1 = 0) <;> rfl
  have hmain : _root_.Computable (fun p : List RatCode × RatCode ↦ uniRatLipBound p.1 p.2) := by
    refine (computable_list_foldr hrange.to_comp (_root_.Computable.const (⟨0⟩ : RatCode))
      (_root_.Computable.to₂ hstep)).of_eq fun ⟨coeffs, R⟩ ↦ ?_
    ext
    dsimp [uniRatLipBound]
    have hzip : ((coeffs.zipIdx).map fun (c, d) ↦
        if d = 0 then (0 : ℚ) else (d : ℚ) * |c.val| * R.val ^ (d - 1)).sum =
        ((List.range coeffs.length).map fun (d : ℕ) ↦
          if d = 0 then (0 : ℚ)
          else (d : ℚ) * |(coeffs[d]?.getD ⟨0⟩).val| * R.val ^ (d - 1)).sum := by
      congr 1
      apply List.ext_getElem
      · simp
      · intro d h1 h2
        rw [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_map, List.getElem_range]
        have hlt : d < coeffs.length := by simpa using h1
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hzip]
    generalize List.range coeffs.length = D
    induction D with
    | nil => rfl
    | cons d tl ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      by_cases hd0 : d = 0
      · have hdec : decide (d = 0) = true := decide_eq_true hd0
        rw [ite_eq_left hdec, ite_eq_left hd0, zero_add, ih]
      · have hdec : ¬(decide (d = 0) = true) := by simpa using hd0
        rw [ite_eq_right hdec, ite_eq_right hd0, ← ih]
  exact _root_.Computable.to₂ hmain

theorem computable_certUniSupBound :
    _root_.Computable fun p : (List RatCode × RatCode) × ℕ ↦
      certUniSupBound p.1.1 p.1.2 p.2 := by
  let P := (List RatCode × RatCode) × ℕ
  have hcoeffs : _root_.Computable (fun p : P ↦ p.1.1) :=
    _root_.Computable.fst.comp _root_.Computable.fst
  have hR : _root_.Computable (fun p : P ↦ p.1.2) :=
    _root_.Computable.snd.comp _root_.Computable.fst
  have hNpos : Primrec (fun p : P ↦ p.2 + 1) := Primrec.succ.comp Primrec.snd
  have hrange : Primrec (fun p : P ↦ List.range (p.2 + 1 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp hNpos)
  have hsm : _root_.Computable₂ (fun (p : P) (m : ℕ) ↦
      (⟨(m : ℚ) * p.1.2.val / ((p.2 + 1 : ℕ) : ℚ)⟩ : RatCode)) := by
    have hparts : Primrec (fun x : P × ℕ ↦ (x.1.1.2.posPart, x.1.1.2.negPart, x.1.1.2.den)) :=
      RatCode.primrec_parts.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hp1 : Primrec (fun x : P × ℕ ↦ x.2 * x.1.1.2.posPart) :=
      Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp hparts)
    have hm1 : Primrec (fun x : P × ℕ ↦ x.2 * x.1.1.2.negPart) :=
      Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp hparts))
    have hd1 : Primrec (fun x : P × ℕ ↦ x.1.1.2.den * (x.1.2 + 1)) :=
      Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp hparts))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
    have hsm_main : _root_.Computable (fun x : P × ℕ ↦
        (⟨(x.2 : ℚ) * x.1.1.2.val / ((x.1.2 + 1 : ℕ) : ℚ)⟩ : RatCode)) := by
      refine (RatCode.computable_ofFrac.comp
        (Primrec.pair hp1 (Primrec.pair hm1 hd1)).to_comp).of_eq fun ⟨p, m⟩ ↦ ?_
      ext
      have hd_ne : p.1.2.den * (p.2 + 1) ≠ 0 :=
        mul_ne_zero p.1.2.den_pos.ne' (Nat.succ_ne_zero p.2)
      rw [RatCode.val_ofFrac_of_ne_zero hd_ne, p.1.2.val_eq_div]
      have hden_q : (p.1.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.2.den_pos.ne'
      have hN_q : ((p.2 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p.2)
      push_cast
      field_simp [hden_q, hN_q]
    exact _root_.Computable.to₂ hsm_main
  have hmax_rat : _root_.Computable₂ (fun a b : RatCode ↦ (⟨max a.val b.val⟩ : RatCode)) := by
    have hle := (RatCode.computablePred_le.comp
      (_root_.Computable.pair _root_.Computable.fst _root_.Computable.snd)).decide
    have hmax_main : _root_.Computable (fun x : RatCode × RatCode ↦
        (⟨max x.1.val x.2.val⟩ : RatCode)) :=
      (_root_.Computable.cond hle _root_.Computable.snd _root_.Computable.fst).of_eq
        fun ⟨a, b⟩ ↦ by
          by_cases h : a.val ≤ b.val
          · rw [max_eq_right h]; simp [h]
          · rw [max_eq_left (le_of_not_ge h)]; simp [h]
    exact _root_.Computable.to₂ hmax_main
  have hgrid : _root_.Computable (fun p : P ↦
      (⟨((List.range (p.2 + 1 + 1)).map fun (m : ℕ) ↦
        |(evalUniRatCode p.1.1 ⟨(m : ℚ) * p.1.2.val / ((p.2 + 1 : ℕ) : ℚ)⟩).val|).foldr
          max 0⟩ : RatCode)) := by
    have hstepG : _root_.Computable (fun x : P × (ℕ × RatCode) ↦
        (⟨max |(evalUniRatCode x.1.1.1
          ⟨(x.2.1 : ℚ) * x.1.1.2.val / ((x.1.2 + 1 : ℕ) : ℚ)⟩).val| x.2.2.val⟩ : RatCode)) :=
      hmax_rat.comp
        (RatCode.computable_abs.comp
          (computable_evalUniRatCode.comp
            (hcoeffs.comp _root_.Computable.fst)
            (hsm.comp _root_.Computable.fst
              (_root_.Computable.fst.comp _root_.Computable.snd))))
        (_root_.Computable.snd.comp _root_.Computable.snd)
    refine (computable_list_foldr hrange.to_comp (_root_.Computable.const (⟨0⟩ : RatCode))
      (_root_.Computable.to₂ hstepG)).of_eq fun p ↦ ?_
    generalize List.range (p.2 + 1 + 1) = L
    induction L with
    | nil => rfl
    | cons m tl ih =>
      rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih]
  have hR_div_N : _root_.Computable (fun p : P ↦
      (⟨p.1.2.val / ((p.2 + 1 : ℕ) : ℚ)⟩ : RatCode)) :=
    (hsm.comp _root_.Computable.id (_root_.Computable.const 1)).of_eq fun p ↦ by ext; simp
  exact (RatCode.computable_add.comp hgrid
    (RatCode.computable_mul.comp (computable_uniRatLipBound.comp hcoeffs hR) hR_div_N)).of_eq
    fun p ↦ by ext; rfl

/-- Tuple `(u, v, q_u, q_v)` encoding a rational two-sided ideal certificate term `u * r * v` with
upper norm bounds `q_u` and `q_v`. -/
abbrev IdealTerm : Type := RatStarPoly ℕ × RatStarPoly ℕ × RatCode × RatCode

/-- Decidable bounded-step check that `c_up` halts within `t` steps on `(u, q_u)` and `(v, q_v)`
with `0 < q_u` and `0 < q_v`. -/
@[expose] def checkTermUp (c_up : Nat.Partrec.Code) (xt : ℕ × IdealTerm) : Prop :=
  0 < xt.2.2.2.1.val ∧ 0 < xt.2.2.2.2.val ∧
    (Nat.Partrec.Code.evaln xt.1 c_up (primEncode (xt.2.1, xt.2.2.2.1))).isSome = true ∧
    (Nat.Partrec.Code.evaln xt.1 c_up (primEncode (xt.2.2.1, xt.2.2.2.2))).isSome = true

theorem computablePred_allTermsUp (c_up : Nat.Partrec.Code) :
    ComputablePred (fun p : ℕ × List IdealTerm ↦ ∀ t ∈ p.2, checkTermUp c_up (p.1, t)) := by
  have hterm : ComputablePred (checkTermUp c_up) := by
    let Y := ℕ × IdealTerm
    have hU_pos : ComputablePred (fun y : Y ↦ 0 < y.2.2.2.1.val) :=
      RatCode.computablePred_lt.comp
        (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode))
          (_root_.Computable.fst.comp
            (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd))))
    have hV_pos : ComputablePred (fun y : Y ↦ 0 < y.2.2.2.2.val) :=
      RatCode.computablePred_lt.comp
        (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode))
          (_root_.Computable.snd.comp
            (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd))))
    have hu_ok : ComputablePred (fun y : Y ↦
        (Nat.Partrec.Code.evaln y.1 c_up (primEncode (y.2.1, y.2.2.2.1))).isSome = true) :=
      computablePred_of_bool <|
        Primrec.option_isSome.to_comp.comp
          (Nat.Partrec.Code.primrec_evaln.to_comp.comp
            (_root_.Computable.pair
              (_root_.Computable.pair _root_.Computable.fst (_root_.Computable.const c_up))
              (computable_primEncode.comp
                (_root_.Computable.pair (_root_.Computable.fst.comp _root_.Computable.snd)
                  (_root_.Computable.fst.comp (_root_.Computable.snd.comp
                    (_root_.Computable.snd.comp _root_.Computable.snd)))))))
    have hv_ok : ComputablePred (fun y : Y ↦
        (Nat.Partrec.Code.evaln y.1 c_up (primEncode (y.2.2.1, y.2.2.2.2))).isSome = true) :=
      computablePred_of_bool <|
        Primrec.option_isSome.to_comp.comp
          (Nat.Partrec.Code.primrec_evaln.to_comp.comp
            (_root_.Computable.pair
              (_root_.Computable.pair _root_.Computable.fst (_root_.Computable.const c_up))
              (computable_primEncode.comp
                (_root_.Computable.pair
                  (_root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.snd))
                  (_root_.Computable.snd.comp (_root_.Computable.snd.comp
                    (_root_.Computable.snd.comp _root_.Computable.snd)))))))
    exact hU_pos.and (hV_pos.and (hu_ok.and hv_ok))
  exact computablePred_forall_mem_list_of _root_.Computable.snd
    (hterm.comp
      (_root_.Computable.pair (_root_.Computable.fst.comp _root_.Computable.fst)
        _root_.Computable.snd))

end PrimcodableEncodingHelpers

end Papers.arxiv_2303_02301

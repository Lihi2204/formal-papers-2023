module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.SymplecticDualClassification

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Linearity Characterization and Reciprocal Irreducible Factor Involution

Formalization of the Section 3 linearity remark (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`,
line 344) and the reciprocal irreducible factor involution `f ↦ f*` (`Section 4`, lines 437–523)
of Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **Linearity characterization (`IsLinearCyclicCode`, Section 3 line 344)**:
   - `isLinearCyclicCode_of_genTriple_eq`: `g = h ∧ k = 0` always implies `𝔽_{p^2}`-linearity;
   - `isLinearCyclicCode_iff_component_condition`: exact componentwise characterization for all `n`;
   - `isLinearCyclicCode_iff_canonicalGenTriple_of_odd_natDegree`:
     `IsLinearCyclicCode C ↔ g = h ∧ k = 0` whenever every irreducible factor of `X^n - 1` over
     `ZMod p` has odd degree.
2. **Reciprocal irreducible factor involution (`recipIrredFactor`)**:
   - `recipIrredFactor f = C (f.coeff 0)⁻¹ * f.reverse` defines an involution on `irredFactors p n`
     corresponding to negation `Z_i ↦ -Z_i` of `p`-cyclotomic cosets modulo `n`, together with the
     cofactor reciprocity identity `mkPolyQuot_cofactor_recipIrredFactor`.

## Formalization Notes

* **Section 3 linearity remark (line 344 of `AdditiveCyclicCodes_Dastbasteh-Shivji.tex`)**: States
  that an additive cyclic code `C = ⟨g(X) + ω k(X), ω h(X)⟩_{(ZMod p)[X]}` is `𝔽_{p^2}`-linear if
  and only if `g(X) = h(X)` and `k(X) = 0`. While `g = h ∧ k = 0` is always sufficient, when
  `X^n - 1` has an irreducible factor `f` over `ZMod p` of even degree (so `f` splits over
  `𝔽_{p^2}`), `N_f` contains two `𝔽_{p^2}`-linear single-generator subcodes
  `⟨(A(X) + ω) u_f(X)⟩` with `f ∣ c₀ A^2 - c₁ A - 1` (where `ω^2 = c₀ + c₁ ω`) for which
  `h(X) = 0 ≠ g(X)` and `k(X) ≠ 0` (e.g. `n = 3, p = 2, f = X^2 + X + 1, C = ⟨(X + ω)(X - 1)⟩`).
-/

@[expose] public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

private theorem mem_fpSpan_iff₃ {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {x y : PolyQuot F n} :
    y ∈ fpSpan (p := p) x ↔ ∃ Q : (ZMod p)[X], Q • x = y :=
  Submodule.mem_span_singleton

private theorem polyQuot_eq_zero_iff_dvd₃ {R : Type*} [CommRing R] (n : ℕ) (P : R[X]) :
    mkPolyQuot n P = 0 ↔ (X ^ n - 1 : R[X]) ∣ P := by
  change Ideal.Quotient.mk _ P = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem mkPolyQuot_X_pow_self₃ {R : Type*} [CommRing R] (n : ℕ) :
    mkPolyQuot (R := R) n (X ^ n) = 1 :=
  ((mkPolyQuot_eq_iff (R := R) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)

/-! ### Section 3 Linearity Remark (line 344) -/

section LinearityRemark

/-- An additive cyclic code `C ≤ PolyQuot F n` is **linear** (`𝔽_{p^2}`-linear) if it is closed
under multiplication by constants from `F`. -/
def IsLinearCyclicCode {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (C : Submodule (ZMod p)[X] (PolyQuot F n)) : Prop :=
  ∀ (a : F) (x : PolyQuot F n), x ∈ C → mkPolyQuot n (Polynomial.C a) * x ∈ C

theorem isLinearCyclicCode_iff_mul_omega {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    IsLinearCyclicCode C ↔
      ∀ x : PolyQuot F n, x ∈ C → mkPolyQuot n (Polynomial.C ω) * x ∈ C := by
  constructor
  · intro h x hx
    exact h ω x hx
  · intro hω a x hx
    have ha : a = algebraMap (ZMod p) F (coordZero p F ω a) +
        algebraMap (ZMod p) F (coordOne p F ω a) * ω :=
      eq_coordZero_add_coordOne_mul (p := p) (ω := ω) a
    have hmul : mkPolyQuot n (Polynomial.C a) * x =
        (Polynomial.C (coordZero p F ω a)) • x +
          (Polynomial.C (coordOne p F ω a)) • (mkPolyQuot n (Polynomial.C ω) * x) := by
      conv_lhs => rw [ha]
      simp only [zmodPoly_smul_def, mkPolyQuot_apply,
        Polynomial.map_C, map_add, map_mul, add_mul, mul_assoc]
    rw [hmul]
    exact C.add_mem (C.smul_mem _ hx) (C.smul_mem _ (hω x hx))

/-- Sufficiency of `g = h ∧ k = 0` for `𝔽_{p^2}`-linearity (Section 3, line 344). -/
theorem isLinearCyclicCode_of_genTriple_eq {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (t : ComponentGenTriple p)
    (hgh : t.g = t.h) (hk0 : t.k = 0) :
    IsLinearCyclicCode (polyTripleCode F ω n t) := by
  rw [isLinearCyclicCode_iff_mul_omega (ω := ω)]
  let c₀ : ZMod p := coordZero p F ω (ω ^ 2)
  let c₁ : ZMod p := coordOne p F ω (ω ^ 2)
  have hω2 : ω ^ 2 = algebraMap (ZMod p) F c₀ + algebraMap (ZMod p) F c₁ * ω :=
    eq_coordZero_add_coordOne_mul (p := p) (ω := ω) (ω ^ 2)
  let u : PolyQuot F n := mkPolyQuot n (t.h.map (algebraMap (ZMod p) F))
  have hcode : polyTripleCode F ω n t =
      fpSpan (p := p) u ⊔ fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * u) := by
    rw [polyTripleCode_def, hgh, hk0]
    congr 1
    congr 1
    simp [u, mkPolyQuot_apply]
  rw [hcode]
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨_, hx₁, _, hx₂, rfl⟩
  rw [mul_add]
  refine Submodule.add_mem _ ?_ ?_
  · rcases mem_fpSpan_iff₃.mp hx₁ with ⟨Q, rfl⟩
    refine Submodule.mem_sup_right (mem_fpSpan_iff₃.mpr ⟨Q, ?_⟩)
    simp only [zmodPoly_smul_def, mkPolyQuot_apply]
    ring
  · rcases mem_fpSpan_iff₃.mp hx₂ with ⟨Q, rfl⟩
    have hmul2 : mkPolyQuot n (Polynomial.C ω) *
        (Q • (mkPolyQuot n (Polynomial.C ω) * u)) =
        (Q * Polynomial.C c₀) • u +
          (Q * Polynomial.C c₁) • (mkPolyQuot n (Polynomial.C ω) * u) := by
      have hCω2 : mkPolyQuot n (Polynomial.C ω) * mkPolyQuot n (Polynomial.C ω) =
          mkPolyQuot n (Polynomial.C (ω ^ 2)) := by
        simp [mkPolyQuot_apply, ← map_mul, sq]
      calc
        mkPolyQuot n (Polynomial.C ω) * (Q • (mkPolyQuot n (Polynomial.C ω) * u))
            = Q • ((mkPolyQuot n (Polynomial.C ω) * mkPolyQuot n (Polynomial.C ω)) * u) := by
                simp only [zmodPoly_smul_def, mkPolyQuot_apply]; ring
        _ = Q • (mkPolyQuot n (Polynomial.C (ω ^ 2)) * u) := by rw [hCω2]
        _ = (Q * Polynomial.C c₀) • u +
              (Q * Polynomial.C c₁) • (mkPolyQuot n (Polynomial.C ω) * u) := by
              rw [hω2]
              simp only [zmodPoly_smul_def, mkPolyQuot_apply,
                Polynomial.map_mul, Polynomial.map_C, map_add, map_mul, add_mul, mul_add]
              ring
    rw [hmul2]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (mem_fpSpan_iff₃.mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_right (mem_fpSpan_iff₃.mpr ⟨_, rfl⟩))

/-- Exact componentwise characterization of `𝔽_{p^2}`-linearity for any `n` (`Nat.Coprime n p`):
`C` is `𝔽_{p^2}`-linear iff for every `f ∈ irredFactors p n`, either `C ⊓ N_f = ⊥`,
`C ⊓ N_f = N_f`, or `C ⊓ N_f = canonicalIrredSubcode (some A)` with
`f ∣ C c₀ * A^2 - C c₁ * A - 1` where `ω^2 = c₀ + c₁ * ω`. -/
theorem isLinearCyclicCode_iff_component_condition {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    let c₀ : ZMod p := coordZero p F ω (ω ^ 2)
    let c₁ : ZMod p := coordOne p F ω (ω ^ 2)
    IsLinearCyclicCode C ↔
      ∀ f : irredFactors p n,
        C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
        C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1 ∨
        ∃ A : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          C ⊓ componentSubmodule p F n f.1 =
            canonicalIrredSubcode p F ω n f.1 (some A) ∧
          f.1 ∣ Polynomial.C c₀ * A.1 ^ 2 - Polynomial.C c₁ * A.1 - 1 := by
  intro c₀ c₁
  have hω2 : ω ^ 2 = algebraMap (ZMod p) F c₀ + algebraMap (ZMod p) F c₁ * ω :=
    eq_coordZero_add_coordOne_mul (p := p) (ω := ω) (ω ^ 2)
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hli := QuadraticBasis.linearIndependent_one_ω (p := p) (F := F) (ω := ω)
    have h01 := Fintype.linearIndependent_iff.mp hli ![0, 1] (by
      rw [Fin.sum_univ_two]; simp [h0]) 1
    exact one_ne_zero h01
  have hNf_lin : ∀ f : (ZMod p)[X], IsLinearCyclicCode (componentSubmodule p F n f) := by
    intro f a x hx
    change x ∈ Ideal.span _ at hx
    rcases Ideal.mem_span_singleton.mp hx with ⟨Q, hQ⟩
    change mkPolyQuot n (Polynomial.C a) * x ∈ Ideal.span _
    rw [Ideal.mem_span_singleton]
    refine ⟨mkPolyQuot n (Polynomial.C a) * Q, ?_⟩
    rw [hQ]
    ring
  have hfu : ∀ f : irredFactors p n, f.1 • componentGen p F n f.1 = 0 :=
    fun f ↦ (mem_componentSubmodule_iff_smul_eq_zero hcop f.2 _).mp
      (componentGen_mem_componentSubmodule F n f.1)
  have hCω2 : mkPolyQuot n (Polynomial.C ω) * mkPolyQuot n (Polynomial.C ω) =
      mkPolyQuot n (Polynomial.C (ω ^ 2)) := by
    simp [mkPolyQuot_apply, ← map_mul, sq]
  have hmul_gen : ∀ (f : irredFactors p n) (A : (ZMod p)[X]),
      mkPolyQuot n (Polynomial.C ω) *
        (componentGen p F n f.1 +
          A • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)) =
      (Polynomial.C c₀ * A) • componentGen p F n f.1 +
        (1 + Polynomial.C c₁ * A) •
          (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1) := by
    intro f A
    have h2 : mkPolyQuot n (Polynomial.C ω) *
        (A • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)) =
        (Polynomial.C c₀ * A) • componentGen p F n f.1 +
          (Polynomial.C c₁ * A) •
            (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1) := by
      calc
        mkPolyQuot n (Polynomial.C ω) *
            (A • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1))
            = A • ((mkPolyQuot n (Polynomial.C ω) * mkPolyQuot n (Polynomial.C ω)) *
                componentGen p F n f.1) := by
                simp only [zmodPoly_smul_def, mkPolyQuot_apply]; ring
        _ = A • (mkPolyQuot n (Polynomial.C (ω ^ 2)) * componentGen p F n f.1) := by rw [hCω2]
        _ = _ := by
              rw [hω2]
              simp only [zmodPoly_smul_def, mkPolyQuot_apply,
                Polynomial.map_mul, Polynomial.map_C, map_add, map_mul, add_mul, mul_add]
              ring
    rw [mul_add, h2, add_smul, one_smul]
    abel
  have hdvd_of_smul : ∀ (f : irredFactors p n) (Q : (ZMod p)[X]),
      Q • componentGen p F n f.1 = 0 → f.1 ∣ Q := by
    intro f Q hQ0
    by_contra hndvd
    rcases ((irreducible_of_mem_irredFactors f.2).coprime_iff_not_dvd.mpr hndvd).symm with
      ⟨U, V, hUV⟩
    have hli := linearIndependent_pow_smul_of_mem_componentSubmodule hcop f.2
      (componentGen_mem_componentSubmodule F n f.1) (by
        intro h0
        have hcof : f.1 * cofactor n f.1 = X ^ n - 1 := mul_cofactor_eq hcop f.2
        rw [componentGen_def, mkPolyQuot_apply, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at h0
        have h0' : (X ^ n - 1 : (ZMod p)[X]) ∣ cofactor n f.1 :=
          ((map_dvd_map_add_C_mul_map_iff (p := p) (ω := ω) (X ^ n - 1)
            (cofactor n f.1) 0).mp (by simpa using h0)).1
        have hn0 : n ≠ 0 := fun h ↦ by
          subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
        have hcof_ne : cofactor n f.1 ≠ 0 := fun hc0 ↦ by
          rw [hc0, mul_zero] at hcof
          exact (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero hcof.symm
        have hdeg_xn : (X ^ n - 1 : (ZMod p)[X]).natDegree = n := by
          simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod p)
        have hdeg1 := Polynomial.natDegree_le_of_dvd h0' hcof_ne
        have hdeg2 : f.1.natDegree + (cofactor n f.1).natDegree = n := by
          rw [← Polynomial.natDegree_mul (monic_of_mem_irredFactors f.2).ne_zero hcof_ne, hcof,
            hdeg_xn]
        have hfpos := natDegree_pos_of_mem_irredFactors f.2
        rw [hdeg_xn] at hdeg1
        omega)
    have hu0 : componentGen p F n f.1 ≠ 0 := by
      simpa using hli.ne_zero ⟨0, natDegree_pos_of_mem_irredFactors f.2⟩
    apply hu0
    calc
      componentGen p F n f.1 = (U * Q + V * f.1) • componentGen p F n f.1 := by rw [hUV, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, hQ0, mul_smul, hfu f, smul_zero, smul_zero, add_zero]
  constructor
  · intro hlin f
    classical
    by_cases hbot : C ⊓ componentSubmodule p F n f.1 = ⊥
    · exact Or.inl hbot
    by_cases hlt : C ⊓ componentSubmodule p F n f.1 < componentSubmodule p F n f.1
    · obtain ⟨idx, hidx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop f.2 hlt hbot
      cases idx with
      | none =>
        exfalso
        have hmem_w : mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1 ∈
            C ⊓ componentSubmodule p F n f.1 := by
          rw [hidx]; exact mem_fpSpan_iff₃.mpr ⟨1, one_smul _ _⟩
        have hmem_u : componentGen p F n f.1 ∈ C ⊓ componentSubmodule p F n f.1 := by
          have h1 := hlin ω⁻¹ _ hmem_w.1
          have h2 := hNf_lin f.1 ω⁻¹ _ hmem_w.2
          have heq : mkPolyQuot n (Polynomial.C ω⁻¹) *
              (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1) =
              componentGen p F n f.1 := by
            simp [mkPolyQuot_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hω_ne]
          rw [heq] at h1 h2
          exact ⟨h1, h2⟩
        apply hlt.ne
        apply le_antisymm hlt.le
        rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop f.2] at hmem_u hmem_w ⊢
        refine sup_le ?_ ?_
        · intro y hy; rcases mem_fpSpan_iff₃.mp hy with ⟨Q, rfl⟩
          exact ⟨C.smul_mem Q hmem_u.1, Submodule.smul_mem _ Q hmem_u.2⟩
        · intro y hy; rcases mem_fpSpan_iff₃.mp hy with ⟨Q, rfl⟩
          exact ⟨C.smul_mem Q hmem_w.1, Submodule.smul_mem _ Q hmem_w.2⟩
      | some A =>
        refine Or.inr (Or.inr ⟨A, hidx, ?_⟩)
        have hgen_mem : canonicalIrredGenElem p F ω n f.1 (some A) ∈
            C ⊓ componentSubmodule p F n f.1 := by
          rw [hidx]; exact mem_fpSpan_iff₃.mpr ⟨1, one_smul _ _⟩
        have hmul_mem : mkPolyQuot n (Polynomial.C ω) *
            canonicalIrredGenElem p F ω n f.1 (some A) ∈
            C ⊓ componentSubmodule p F n f.1 :=
          ⟨hlin ω _ hgen_mem.1, hNf_lin f.1 ω _ hgen_mem.2⟩
        rw [hidx] at hmul_mem
        rcases mem_fpSpan_iff₃.mp hmul_mem with ⟨Q, hQ⟩
        have hdiff : (Q - Polynomial.C c₀ * A.1) • componentGen p F n f.1 +
            (Q * A.1 - (1 + Polynomial.C c₁ * A.1)) •
              (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1) = 0 := by
          have h1 : Q • canonicalIrredGenElem p F ω n f.1 (some A) -
              mkPolyQuot n (Polynomial.C ω) * canonicalIrredGenElem p F ω n f.1 (some A) = 0 :=
            sub_eq_zero.mpr hQ
          simp only [canonicalIrredGenElem_def, smul_add, ← mul_smul, hmul_gen] at h1
          calc
            (Q - Polynomial.C c₀ * A.1) • componentGen p F n f.1 +
                (Q * A.1 - (1 + Polynomial.C c₁ * A.1)) •
                  (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)
                = (Q • componentGen p F n f.1 +
                    (Q * A.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)) -
                  ((Polynomial.C c₀ * A.1) • componentGen p F n f.1 +
                    (1 + Polynomial.C c₁ * A.1) •
                      (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)) := by
                  simp only [sub_smul]; abel
            _ = 0 := h1
        have hdisj := disjoint_iff.mp (disjoint_fpSpan_componentGen (ω := ω) hcop f.2)
        have hbot_mem : (Q - Polynomial.C c₀ * A.1) • componentGen p F n f.1 ∈
            fpSpan (p := p) (componentGen p F n f.1) ⊓
              fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1) := by
          refine ⟨mem_fpSpan_iff₃.mpr ⟨_, rfl⟩, mem_fpSpan_iff₃.mpr
            ⟨-(Q * A.1 - (1 + Polynomial.C c₁ * A.1)), ?_⟩⟩
          calc
            (-(Q * A.1 - (1 + Polynomial.C c₁ * A.1))) •
                (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)
                = -((Q * A.1 - (1 + Polynomial.C c₁ * A.1)) •
                    (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)) :=
                  neg_smul _ _
            _ = -(-((Q - Polynomial.C c₀ * A.1) • componentGen p F n f.1)) := by
                  rw [eq_neg_of_add_eq_zero_right hdiff]
            _ = (Q - Polynomial.C c₀ * A.1) • componentGen p F n f.1 := neg_neg _
        rw [hdisj] at hbot_mem
        change (Q - Polynomial.C c₀ * A.1) • componentGen p F n f.1 = 0 at hbot_mem
        have hdvd1 : f.1 ∣ Q - Polynomial.C c₀ * A.1 := hdvd_of_smul f _ hbot_mem
        have hdvd2 : f.1 ∣ Q * A.1 - (1 + Polynomial.C c₁ * A.1) :=
          hdvd_of_smul f _ (by
            have h0 := hdiff
            rw [hbot_mem, zero_add] at h0
            have h0' := congrArg (fun z ↦ mkPolyQuot n (Polynomial.C ω⁻¹) * z) h0
            simp only [mul_zero] at h0'
            have heq : mkPolyQuot n (Polynomial.C ω⁻¹) *
                ((Q * A.1 - (1 + Polynomial.C c₁ * A.1)) •
                  (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1)) =
                (Q * A.1 - (1 + Polynomial.C c₁ * A.1)) • componentGen p F n f.1 := by
              simp only [zmodPoly_smul_def, mkPolyQuot_apply]
              have hinv : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X]))
                    (Polynomial.C ω⁻¹) *
                  Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (Polynomial.C ω) = 1 := by
                rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hω_ne, map_one, map_one]
              rw [mul_left_comm (Ideal.Quotient.mk _ (Polynomial.C ω⁻¹)),
                ← mul_assoc (Ideal.Quotient.mk _ (Polynomial.C ω⁻¹)), hinv, one_mul]
            rwa [heq] at h0')
        have hcomb : f.1 ∣ (Q * A.1 - (1 + Polynomial.C c₁ * A.1)) -
            (Q - Polynomial.C c₀ * A.1) * A.1 :=
          dvd_sub hdvd2 (dvd_mul_of_dvd_left hdvd1 A.1)
        have hid : (Q * A.1 - (1 + Polynomial.C c₁ * A.1)) -
            (Q - Polynomial.C c₀ * A.1) * A.1 =
            Polynomial.C c₀ * A.1 ^ 2 - Polynomial.C c₁ * A.1 - 1 := by ring
        rwa [hid] at hcomb
    · exact Or.inr (Or.inl (eq_of_le_of_not_lt inf_le_right hlt))
  · intro hall
    rw [isLinearCyclicCode_iff_mul_omega (ω := ω)]
    have hint := iSupIndep_component_inf hcop F C
    intro x hx
    have hxsup : x ∈ ⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1 := by
      rw [hint.2]; exact hx
    induction hxsup using Submodule.iSup_induction' with
    | mem f y hy =>
      have hy_lin : mkPolyQuot n (Polynomial.C ω) * y ∈ C ⊓ componentSubmodule p F n f.1 := by
        rcases hall f with hbot | htop | ⟨A, hidx, hdvd⟩
        · rw [hbot] at hy
          simp only [Submodule.mem_bot] at hy
          rw [hy, mul_zero]
          exact zero_mem _
        · rw [htop] at hy ⊢
          exact hNf_lin f.1 ω y hy
        · rw [hidx] at hy ⊢
          rcases mem_fpSpan_iff₃.mp hy with ⟨R, rfl⟩
          have hcomm : mkPolyQuot n (Polynomial.C ω) *
              (R • canonicalIrredGenElem p F ω n f.1 (some A)) =
              R • (mkPolyQuot n (Polynomial.C ω) *
                canonicalIrredGenElem p F ω n f.1 (some A)) := by
            simp only [zmodPoly_smul_def, mkPolyQuot_apply]; ring
          rw [hcomm]
          refine Submodule.smul_mem _ R (mem_fpSpan_iff₃.mpr ⟨Polynomial.C c₀ * A.1, ?_⟩)
          simp only [canonicalIrredGenElem_def, smul_add, ← mul_smul, hmul_gen]
          congr 1
          rw [← sub_eq_zero, ← sub_smul]
          rcases hdvd with ⟨W, hW⟩
          have hid : Polynomial.C c₀ * A.1 * A.1 - (1 + Polynomial.C c₁ * A.1) = f.1 * W := by
            linear_combination hW
          have hcomm_f : f.1 • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f.1) =
              mkPolyQuot n (Polynomial.C ω) * (f.1 • componentGen p F n f.1) := by
            simp only [zmodPoly_smul_def, mkPolyQuot_apply]; ring
          rw [hid, mul_comm, mul_smul, hcomm_f, hfu f, mul_zero, smul_zero]
      exact (hint.2 ▸ Submodule.mem_iSup_of_mem f hy_lin : mkPolyQuot n (Polynomial.C ω) * y ∈ C)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z hy hz ihy ihz => rw [mul_add]; exact C.add_mem (ihy (hint.2 ▸ hy)) (ihz (hint.2 ▸ hz))

/-- **Section 3 Linearity Remark (line 344)**: When every monic irreducible factor `f ∣ X^n - 1`
over `ZMod p` has odd degree, an additive cyclic code `C` is `𝔽_{p^2}`-linear if and only if
its canonical generator triple `t = canonicalGenTriple hcop C` satisfies `t.g = t.h ∧ t.k = 0`. -/
theorem isLinearCyclicCode_iff_canonicalGenTriple_of_odd_natDegree {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    (hodd : ∀ f ∈ irredFactors p n, Odd f.natDegree)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    IsLinearCyclicCode C ↔
      (canonicalGenTriple (ω := ω) hcop C).g = (canonicalGenTriple (ω := ω) hcop C).h ∧
        (canonicalGenTriple (ω := ω) hcop C).k = 0 := by
  constructor
  · intro hlin
    let c₀ : ZMod p := coordZero p F ω (ω ^ 2)
    let c₁ : ZMod p := coordOne p F ω (ω ^ 2)
    have hω2 : ω ^ 2 = algebraMap (ZMod p) F c₀ + algebraMap (ZMod p) F c₁ * ω :=
      eq_coordZero_add_coordOne_mul (p := p) (ω := ω) (ω ^ 2)
    have hc₀_ne : c₀ ≠ 0 := by
      intro hc0
      rw [hc0, map_zero, zero_add] at hω2
      have h1 : (ω - algebraMap (ZMod p) F c₁) * ω = 0 := by
        rw [sub_mul, ← sq, hω2, sub_self]
      rcases mul_eq_zero.mp h1 with hsub | h0
      · have hω_in : ω = algebraMap (ZMod p) F c₁ := sub_eq_zero.mp hsub
        have h01 := Fintype.linearIndependent_iff.mp
          (QuadraticBasis.linearIndependent_one_ω (p := p) (F := F) (ω := ω))
          ![-c₁, 1] (by rw [Fin.sum_univ_two]; simp [Algebra.smul_def, hω_in]) 1
        exact one_ne_zero h01
      · have h01 := Fintype.linearIndependent_iff.mp
          (QuadraticBasis.linearIndependent_one_ω (p := p) (F := F) (ω := ω))
          ![0, 1] (by rw [Fin.sum_univ_two]; simp [h0]) 1
        exact one_ne_zero h01
    let P : (ZMod p)[X] := X ^ 2 - Polynomial.C c₁ * X - Polynomial.C c₀
    have hP_monic : P.Monic := by
      dsimp only [P]
      monicity!
    have hP_deg : P.natDegree = 2 := by
      dsimp only [P]
      compute_degree!
    have hP_irred : Irreducible P := by
      have hno_root : ∀ r : ZMod p, ¬ P.IsRoot r := by
        intro r hr
        simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hr
        have hprod : (ω - algebraMap (ZMod p) F r) *
            (ω + algebraMap (ZMod p) F r - algebraMap (ZMod p) F c₁) = 0 := by
          have h1 : (ω - algebraMap (ZMod p) F r) *
              (ω + algebraMap (ZMod p) F r - algebraMap (ZMod p) F c₁) =
              (ω ^ 2 - algebraMap (ZMod p) F c₀ - algebraMap (ZMod p) F c₁ * ω) -
                algebraMap (ZMod p) F (r ^ 2 - c₁ * r - c₀) := by
            simp only [map_sub, map_mul, map_pow]
            ring
          rw [h1, hr, map_zero, sub_zero, hω2]
          ring
        rcases mul_eq_zero.mp hprod with h1 | h2
        · have hω_in : ω = algebraMap (ZMod p) F r := sub_eq_zero.mp h1
          have h01 := Fintype.linearIndependent_iff.mp
            (QuadraticBasis.linearIndependent_one_ω (p := p) (F := F) (ω := ω))
            ![-r, 1] (by rw [Fin.sum_univ_two]; simp [Algebra.smul_def, hω_in]) 1
          exact one_ne_zero h01
        · have hω_in : ω = algebraMap (ZMod p) F (c₁ - r) := by
            rw [map_sub]
            linear_combination h2
          have h01 := Fintype.linearIndependent_iff.mp
            (QuadraticBasis.linearIndependent_one_ω (p := p) (F := F) (ω := ω))
            ![-(c₁ - r), 1] (by rw [Fin.sum_univ_two]; simp [Algebra.smul_def, hω_in]) 1
          exact one_ne_zero h01
      refine ⟨fun hu ↦ by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
        fun a b hab ↦ ?_⟩
      have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
      have hdeg_ab : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
      by_cases ha_deg : a.natDegree = 0
      · left
        have ha_eq : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
        have hac0 : a.coeff 0 ≠ 0 := fun h0 ↦ ha0 (by rw [ha_eq, h0, map_zero])
        exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0, hac0.isUnit, ha_eq.symm⟩
      by_cases hb_deg : b.natDegree = 0
      · right
        have hb_eq : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
        have hbc0 : b.coeff 0 ≠ 0 := fun h0 ↦ hb0 (by rw [hb_eq, h0, map_zero])
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0, hbc0.isUnit, hb_eq.symm⟩
      exfalso
      have ha1 : a.natDegree = 1 := by omega
      let r : ZMod p := -(a.coeff 0) * (a.coeff 1)⁻¹
      have ha1_ne : a.coeff 1 ≠ 0 := by
        rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
      have haroot : a.IsRoot r := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range, ha1,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, r]
        field_simp [ha1_ne]
        ring
      exact hno_root r (by rw [hab, Polynomial.IsRoot.def, Polynomial.eval_mul, haroot, zero_mul])
    have hcomp : ∀ f : irredFactors p n,
        (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).g =
          (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).h ∧
        (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).k = 0 := by
      intro f
      rcases (isLinearCyclicCode_iff_component_condition (ω := ω) hcop C).mp hlin f with
        hbot | htop | ⟨A, _, hdvd⟩
      · simp [componentGenTriple_def, hbot]
      · have hnot_lt : ¬ (C ⊓ componentSubmodule p F n f.1 < componentSubmodule p F n f.1) := by
          rw [htop]; exact lt_irrefl _
        have hnot_bot : C ⊓ componentSubmodule p F n f.1 ≠ ⊥ := by
          rw [htop]
          intro h0
          have hdim := finrank_componentSubmodule (ω := ω) hcop f.2
          have hbot0 : submoduleToZModSubmodule
              (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) = ⊥ := by
            ext z; simp
          rw [h0, hbot0, finrank_bot] at hdim
          have hfpos := natDegree_pos_of_mem_irredFactors f.2
          omega
        simp [componentGenTriple_def, hnot_bot, hnot_lt]
      · exfalso
        have hirr_f := irreducible_of_mem_irredFactors f.2
        have hmon_f := monic_of_mem_irredFactors f.2
        let _ : Fact (Irreducible f.1) := ⟨hirr_f⟩
        let K := (ZMod p)[X] ⧸ Ideal.span ({f.1} : Set (ZMod p)[X])
        let _ : Field K := Ideal.Quotient.field (Ideal.span ({f.1} : Set (ZMod p)[X]))
        let aBar : K := Ideal.Quotient.mk (Ideal.span ({f.1} : Set (ZMod p)[X])) A.1
        have hrel : algebraMap (ZMod p) K c₀ * aBar ^ 2 -
            algebraMap (ZMod p) K c₁ * aBar - 1 = 0 := by
          have h0 : Ideal.Quotient.mk (Ideal.span ({f.1} : Set (ZMod p)[X]))
              (Polynomial.C c₀ * A.1 ^ 2 - Polynomial.C c₁ * A.1 - 1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
          change Ideal.Quotient.mk (Ideal.span ({f.1} : Set (ZMod p)[X])) (Polynomial.C c₀) *
              aBar ^ 2 -
            Ideal.Quotient.mk (Ideal.span ({f.1} : Set (ZMod p)[X])) (Polynomial.C c₁) *
              aBar - 1 = 0
          dsimp only [aBar]
          simpa using h0
        have haBar_ne : aBar ≠ 0 := by
          intro ha0
          rw [ha0] at hrel
          simp at hrel
        let β : K := -aBar⁻¹
        have hβ_root : Polynomial.aeval β P = 0 := by
          simp only [P, β, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
          have hmul_a2 : (algebraMap (ZMod p) K c₀ * aBar ^ 2 -
              algebraMap (ZMod p) K c₁ * aBar - 1) * (aBar ^ 2)⁻¹ = 0 := by
            rw [hrel, zero_mul]
          calc
            (-aBar⁻¹) ^ 2 - algebraMap (ZMod p) K c₁ * (-aBar⁻¹) - algebraMap (ZMod p) K c₀
                = -((algebraMap (ZMod p) K c₀ * aBar ^ 2 -
                    algebraMap (ZMod p) K c₁ * aBar - 1) * (aBar ^ 2)⁻¹) := by
                  field_simp [haBar_ne]
                  ring
            _ = 0 := by rw [hmul_a2, neg_zero]
        have hminpoly : minpoly (ZMod p) β = P :=
          (minpoly.eq_of_irreducible_of_monic hP_irred hβ_root hP_monic).symm
        have hint_β : IsIntegral (ZMod p) β :=
          ⟨P, hP_monic, hβ_root⟩
        have hfin_adj : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({β} : Set K)) =
            2 := by
          rw [IntermediateField.adjoin.finrank hint_β, hminpoly, hP_deg]
        have hfin_K : Module.finrank (ZMod p) K = f.1.natDegree := by
          change Module.finrank (ZMod p) (AdjoinRoot f.1) = f.1.natDegree
          exact (AdjoinRoot.powerBasis hmon_f.ne_zero).finrank
        have hdvd_deg : 2 ∣ f.1.natDegree := by
          have hm := Module.finrank_mul_finrank (ZMod p)
            (IntermediateField.adjoin (ZMod p) ({β} : Set K)) K
          rw [hfin_adj, hfin_K] at hm
          exact ⟨_, hm.symm⟩
        rcases hodd f.1 f.2 with ⟨k, hk⟩
        omega
    refine ⟨?_, ?_⟩
    · rw [canonicalGenTriple_def]
      exact Finset.sum_congr rfl fun f _ ↦ (hcomp f).1
    · rw [canonicalGenTriple_def]
      exact Finset.sum_eq_zero fun f _ ↦ (hcomp f).2
  · rintro ⟨hgh, hk0⟩
    rw [eq_polyTripleCode_canonicalGenTriple (ω := ω) hcop C]
    exact isLinearCyclicCode_of_genTriple_eq (canonicalGenTriple (ω := ω) hcop C) hgh hk0

end LinearityRemark

/-! ### Reciprocal Irreducible Factor Involution (`f ↦ f*`) -/

section ReciprocalFactor

/-- The **reciprocal irreducible factor** `f*(X) = f(0)⁻¹ X^{deg f} f(X⁻¹)` of a polynomial `f`
over `ZMod p`, normalized to be monic when `f(0) ≠ 0`. -/
noncomputable def recipIrredFactor {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : (ZMod p)[X] :=
  Polynomial.C (f.coeff 0)⁻¹ * f.reverse

theorem recipIrredFactor_def {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    recipIrredFactor f = Polynomial.C (f.coeff 0)⁻¹ * f.reverse := rfl

theorem coeff_zero_ne_zero_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : n ≠ 0) {f : R[X]} (hdvd : f ∣ X ^ n - 1) :
    f.coeff 0 ≠ 0 := by
  intro hf0
  have hXdvd : X ∣ f := Polynomial.X_dvd_iff.mpr hf0
  have hXxn : X ∣ (X ^ n - 1 : R[X]) := dvd_trans hXdvd hdvd
  have heval := congrArg (Polynomial.eval (0 : R)) (Classical.choose_spec hXxn)
  simp [hn] at heval

private theorem finset_sum_coeff₃ {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (g : ι → R[X]) (m : ℕ) : (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

theorem natDegree_reverse_eq_of_coeff_zero_ne_zero {R : Type*} [Semiring R]
    {P : R[X]} (hP0 : P.coeff 0 ≠ 0) :
    P.reverse.natDegree = P.natDegree ∧ P.reverse.leadingCoeff = P.coeff 0 := by
  have hcoeff_top : P.reverse.coeff P.natDegree = P.coeff 0 := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
  have hle : P.reverse.natDegree ≤ P.natDegree := Polynomial.reverse_natDegree_le P
  have hge : P.natDegree ≤ P.reverse.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hcoeff_top ▸ hP0)
  have hdeg : P.reverse.natDegree = P.natDegree := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]

theorem reverse_reverse_eq_of_coeff_zero_ne_zero {R : Type*} [Semiring R]
    {P : R[X]} (hP0 : P.coeff 0 ≠ 0) :
    P.reverse.reverse = P := by
  have hdeg := (natDegree_reverse_eq_of_coeff_zero_ne_zero hP0).1
  ext i
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hi : i ≤ P.natDegree
  · rw [Polynomial.revAt_le hi, Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hi]
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), Polynomial.coeff_reverse,
      Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

theorem recipIrredFactor_monic {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf0 : f.coeff 0 ≠ 0) : (recipIrredFactor f).Monic := by
  obtain ⟨hdeg, hlc⟩ := natDegree_reverse_eq_of_coeff_zero_ne_zero hf0
  rw [Polynomial.Monic, Polynomial.leadingCoeff, recipIrredFactor,
    Polynomial.natDegree_C_mul (inv_ne_zero hf0), Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff,
    hlc, inv_mul_cancel₀ hf0]

theorem recipIrredFactor_natDegree {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf0 : f.coeff 0 ≠ 0) : (recipIrredFactor f).natDegree = f.natDegree := by
  rw [recipIrredFactor, Polynomial.natDegree_C_mul (inv_ne_zero hf0),
    (natDegree_reverse_eq_of_coeff_zero_ne_zero hf0).1]

theorem recipIrredFactor_involutive {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hmon : f.Monic) (hf0 : f.coeff 0 ≠ 0) :
    recipIrredFactor (recipIrredFactor f) = f := by
  have hrev_deg := (natDegree_reverse_eq_of_coeff_zero_ne_zero hf0).1
  have hcoeff0 : (recipIrredFactor f).coeff 0 = (f.coeff 0)⁻¹ := by
    rw [recipIrredFactor, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse,
      hmon.leadingCoeff, mul_one]
  have hrev_C : (recipIrredFactor f).reverse = Polynomial.C (f.coeff 0)⁻¹ * f := by
    ext i
    rw [recipIrredFactor, Polynomial.coeff_reverse, Polynomial.natDegree_C_mul (inv_ne_zero hf0),
      Polynomial.coeff_C_mul]
    by_cases hi : i ≤ f.reverse.natDegree
    · rw [Polynomial.revAt_le hi, Polynomial.coeff_C_mul, Polynomial.coeff_reverse, hrev_deg,
        Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self (hrev_deg ▸ hi)]
    · have hgt : f.natDegree < i := hrev_deg ▸ Nat.lt_of_not_ge hi
      rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi),
        Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hgt,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  rw [recipIrredFactor, hcoeff0, inv_inv, hrev_C, ← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel₀ hf0, map_one, one_mul]

theorem recipIrredFactor_irreducible {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hirr : Irreducible f) (hf0 : f.coeff 0 ≠ 0) :
    Irreducible (recipIrredFactor f) := by
  have hrev_ne : f.reverse ≠ 0 := by
    simpa [Polynomial.reverse_eq_zero] using hirr.ne_zero
  have hrev_irred : Irreducible f.reverse := by
    refine ⟨fun hu ↦ hirr.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hu
      have hdeg0 : f.reverse.natDegree = 0 := by
        rw [← hc.2, Polynomial.natDegree_C]
      have hf_eq : f.reverse = Polynomial.C (f.reverse.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hf_rev0 : f.reverse.coeff 0 = f.coeff 0 := by
        have hlc := (natDegree_reverse_eq_of_coeff_zero_ne_zero hf0).2
        rw [Polynomial.leadingCoeff, hdeg0] at hlc
        exact hlc
      rw [hf_rev0] at hf_eq
      rw [← reverse_reverse_eq_of_coeff_zero_ne_zero hf0, hf_eq, Polynomial.reverse_C]
      exact Polynomial.isUnit_iff.mpr ⟨f.coeff 0, hf0.isUnit, rfl⟩
    · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hrev_ne)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hrev_ne)
      have ha_c0 : a.coeff 0 ≠ 0 := fun h0 ↦ by
        have hmul0 : (a * b).coeff 0 = 0 := by rw [Polynomial.mul_coeff_zero, h0, zero_mul]
        rw [← hab, Polynomial.coeff_zero_reverse] at hmul0
        exact hirr.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hmul0)
      have hb_c0 : b.coeff 0 ≠ 0 := fun h0 ↦ by
        have hmul0 : (a * b).coeff 0 = 0 := by rw [Polynomial.mul_coeff_zero, h0, mul_zero]
        rw [← hab, Polynomial.coeff_zero_reverse] at hmul0
        exact hirr.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hmul0)
      have hrev_mul : f = a.reverse * b.reverse := by
        rw [← reverse_reverse_eq_of_coeff_zero_ne_zero hf0, hab, Polynomial.reverse_mul_of_domain]
      rcases hirr.isUnit_or_isUnit hrev_mul with hua | hub
      · left
        obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hua
        have hdeg0 : a.reverse.natDegree = 0 := by rw [← hc.2, Polynomial.natDegree_C]
        have ha_eq : a.reverse = Polynomial.C (a.reverse.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have ha_rev0 : a.reverse.coeff 0 = a.coeff 0 := by
          have hlc := (natDegree_reverse_eq_of_coeff_zero_ne_zero ha_c0).2
          rw [Polynomial.leadingCoeff, hdeg0] at hlc
          exact hlc
        rw [ha_rev0] at ha_eq
        rw [← reverse_reverse_eq_of_coeff_zero_ne_zero ha_c0, ha_eq, Polynomial.reverse_C]
        exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0, ha_c0.isUnit, rfl⟩
      · right
        obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hub
        have hdeg0 : b.reverse.natDegree = 0 := by rw [← hc.2, Polynomial.natDegree_C]
        have hb_eq : b.reverse = Polynomial.C (b.reverse.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hb_rev0 : b.reverse.coeff 0 = b.coeff 0 := by
          have hlc := (natDegree_reverse_eq_of_coeff_zero_ne_zero hb_c0).2
          rw [Polynomial.leadingCoeff, hdeg0] at hlc
          exact hlc
        rw [hb_rev0] at hb_eq
        rw [← reverse_reverse_eq_of_coeff_zero_ne_zero hb_c0, hb_eq, Polynomial.reverse_C]
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0, hb_c0.isUnit, rfl⟩
  have hunit_C : IsUnit (Polynomial.C (f.coeff 0)⁻¹ : (ZMod p)[X]) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero hf0).isUnit
  rw [recipIrredFactor, mul_comm]
  exact (associated_mul_unit_left f.reverse _ hunit_C).symm.irreducible hrev_irred

theorem mk_X_pow_natDegree_mul_polyInvQuot {R : Type*} [CommRing R] (n : ℕ) [NeZero n]
    (P : R[X]) :
    mkPolyQuot n (X ^ P.natDegree) * polyInvQuot n (mkPolyQuot n P) =
      mkPolyQuot n P.reverse := by
  have hterm : ∀ j : ℕ, j ≤ P.natDegree →
      mkPolyQuot n (X ^ P.natDegree) *
        polyInvQuot n (mkPolyQuot n (Polynomial.monomial j (P.coeff j))) =
      mkPolyQuot n (Polynomial.C (P.coeff j) * X ^ (P.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul]
    have hC : polyInvQuot n (mkPolyQuot (R := R) n (Polynomial.C (P.coeff j))) =
        mkPolyQuot n (Polynomial.C (P.coeff j)) := by
      rw [polyInvQuot_mk_apply]
      simp
    have hXj : polyInvQuot n (mkPolyQuot (R := R) n (X ^ j)) =
        mkPolyQuot n (X ^ ((n - 1) * j)) := by
      rw [map_pow, map_pow, polyInvQuot_mk_X, ← map_pow, ← pow_mul]
    rw [hC, hXj]
    have hcomm : mkPolyQuot n (X ^ P.natDegree) *
        (mkPolyQuot n (Polynomial.C (P.coeff j)) * mkPolyQuot n (X ^ ((n - 1) * j))) =
        mkPolyQuot n (Polynomial.C (P.coeff j)) *
          (mkPolyQuot n (X ^ P.natDegree) * mkPolyQuot n (X ^ ((n - 1) * j))) := by ring
    rw [hcomm, map_mul]
    congr 1
    rw [← map_mul, ← pow_add]
    have hsplit : P.natDegree + (n - 1) * j = (P.natDegree - j) + n * j := by
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      zify [hj, hn1]
      ring
    rw [hsplit, pow_add, pow_mul, map_mul, map_pow, map_pow, mkPolyQuot_X_pow_self₃,
      one_pow, mul_one]
  conv_lhs =>
    arg 2
    arg 2
    rw [Polynomial.as_sum_range_C_mul_X_pow P]
  simp only [Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j hj ↦ hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    ← map_sum]
  congr 1
  ext m
  rw [Polynomial.coeff_reverse, finset_sum_coeff₃]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ P.natDegree
  · rw [Polynomial.revAt_le hm, Finset.sum_eq_single (P.natDegree - m)]
    · have hsub : P.natDegree - (P.natDegree - m) = m := Nat.sub_sub_self hm
      simp [hsub]
    · intro j hj hjne
      have hjle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : P.natDegree - j ≠ m := by omega
      simp [hne.symm]
    · intro hnotmem
      exfalso
      apply hnotmem
      exact Finset.mem_range.mpr (by omega)
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hm),
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hm), eq_comm, Finset.sum_eq_zero]
    intro j hj
    have hjle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : P.natDegree - j ≠ m := by omega
    simp [hne.symm]

private theorem reverse_X_pow_sub_one_zmod {p n : ℕ} [Fact p.Prime] (hn0 : n ≠ 0) :
    (X ^ n - 1 : (ZMod p)[X]).reverse = -(X ^ n - 1) := by
  have hdeg_xn : (X ^ n - 1 : (ZMod p)[X]).natDegree = n := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod p)
  ext i
  rw [Polynomial.coeff_reverse, hdeg_xn]
  by_cases hi : i ≤ n
  · rw [Polynomial.revAt_le hi]
    cases i with
    | zero =>
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hn0, Ne.symm hn0]
    | succ k =>
      by_cases hkn : k + 1 = n
      · subst hkn
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
      · have hk2 : n - (k + 1) ≠ n := by omega
        have hk3 : n - (k + 1) ≠ 0 := by omega
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hk2, hk3, hkn]
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]
    have hi0 : i ≠ 0 := by omega
    have hin : i ≠ n := by omega
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hi0, hin]

theorem recipIrredFactor_mem_irredFactors {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    recipIrredFactor f ∈ irredFactors p n := by
  have hn0 : n ≠ 0 := fun h ↦ by
    subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
  have hdvd : f ∣ X ^ n - 1 := dvd_X_pow_sub_one_of_mem_irredFactors hcop hf
  have hirr : Irreducible f := irreducible_of_mem_irredFactors hf
  have hf0 : f.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 hdvd
  have hmon_star : (recipIrredFactor f).Monic := recipIrredFactor_monic hf0
  have hirr_star : Irreducible (recipIrredFactor f) := recipIrredFactor_irreducible hirr hf0
  have h1 : f * cofactor n f = X ^ n - 1 := mul_cofactor_eq hcop hf
  have hcof_ne : cofactor n f ≠ 0 := fun hc0 ↦ by
    rw [hc0, mul_zero] at h1
    exact (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero h1.symm
  have hlc_prod : f.leadingCoeff * (cofactor n f).leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (monic_of_mem_irredFactors hf).ne_zero)
      (Polynomial.leadingCoeff_ne_zero.mpr hcof_ne)
  have hrev_prod : f.reverse * (cofactor n f).reverse = -(X ^ n - 1) := by
    rw [← Polynomial.reverse_mul hlc_prod, h1, reverse_X_pow_sub_one_zmod hn0]
  have hdvd_star : recipIrredFactor f ∣ (X ^ n - 1 : (ZMod p)[X]) := by
    refine ⟨-Polynomial.C (f.coeff 0) * (cofactor n f).reverse, ?_⟩
    have hcc : Polynomial.C (f.coeff 0)⁻¹ * Polynomial.C (f.coeff 0) = (1 : (ZMod p)[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hf0, map_one]
    refine (?_ : recipIrredFactor f * (-Polynomial.C (f.coeff 0) * (cofactor n f).reverse) =
      X ^ n - 1).symm
    calc
      recipIrredFactor f * (-Polynomial.C (f.coeff 0) * (cofactor n f).reverse)
          = -((Polynomial.C (f.coeff 0)⁻¹ * Polynomial.C (f.coeff 0)) *
              (f.reverse * (cofactor n f).reverse)) := by
            rw [recipIrredFactor]; ring
      _ = -(f.reverse * (cofactor n f).reverse) := by rw [hcc, one_mul]
      _ = X ^ n - 1 := by rw [hrev_prod, neg_neg]
  have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero
  obtain ⟨q, hq_mem, hq_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hxn_ne hirr_star hdvd_star
  have hq_monic : q.Monic := by
    have hnorm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq_mem
    rw [← hnorm]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem).ne_zero
  have hq_eq : q = recipIrredFactor f :=
    Polynomial.eq_of_monic_of_associated hq_monic hmon_star hq_assoc.symm
  rw [irredFactors_def, Multiset.mem_toFinset]
  exact hq_eq ▸ hq_mem

theorem recipIrredFactor_involutive_of_mem {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    recipIrredFactor (recipIrredFactor f) = f := by
  have hn0 : n ≠ 0 := fun h ↦ by
    subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
  exact recipIrredFactor_involutive (monic_of_mem_irredFactors hf)
    (coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf))

theorem cofactor_recipIrredFactor_eq {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    cofactor n (recipIrredFactor f) =
      -Polynomial.C (f.coeff 0) * (cofactor n f).reverse := by
  have hn0 : n ≠ 0 := fun h ↦ by
    subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
  have hf0 : f.coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf)
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  have h1 : f * cofactor n f = X ^ n - 1 := mul_cofactor_eq hcop hf
  have h2 : recipIrredFactor f * cofactor n (recipIrredFactor f) = X ^ n - 1 :=
    mul_cofactor_eq hcop hfstar
  have hrev_prod : f.reverse * (cofactor n f).reverse = -(X ^ n - 1) := by
    have hcof_ne : cofactor n f ≠ 0 := fun hc0 ↦ by
      rw [hc0, mul_zero] at h1
      exact (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero h1.symm
    have hlc_prod : f.leadingCoeff * (cofactor n f).leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (monic_of_mem_irredFactors hf).ne_zero)
        (Polynomial.leadingCoeff_ne_zero.mpr hcof_ne)
    rw [← Polynomial.reverse_mul hlc_prod, h1, reverse_X_pow_sub_one_zmod hn0]
  have hmul_eq : recipIrredFactor f * cofactor n (recipIrredFactor f) =
      recipIrredFactor f * (-Polynomial.C (f.coeff 0) * (cofactor n f).reverse) := by
    rw [h2, recipIrredFactor]
    calc
      X ^ n - 1 = -(-(X ^ n - 1)) := (neg_neg _).symm
      _ = -(f.reverse * (cofactor n f).reverse) := by rw [hrev_prod]
      _ = (Polynomial.C (f.coeff 0)⁻¹ * f.reverse) *
            (-Polynomial.C (f.coeff 0) * (cofactor n f).reverse) := by
          have hcc : Polynomial.C (f.coeff 0)⁻¹ * Polynomial.C (f.coeff 0) = (1 : (ZMod p)[X]) := by
            rw [← Polynomial.C_mul, inv_mul_cancel₀ hf0, map_one]
          calc
            -(f.reverse * (cofactor n f).reverse)
                = -(1 * (f.reverse * (cofactor n f).reverse)) := by rw [one_mul]
            _ = -((Polynomial.C (f.coeff 0)⁻¹ * Polynomial.C (f.coeff 0)) *
                  (f.reverse * (cofactor n f).reverse)) := by rw [hcc]
            _ = (Polynomial.C (f.coeff 0)⁻¹ * f.reverse) *
                  (-Polynomial.C (f.coeff 0) * (cofactor n f).reverse) := by ring
  exact mul_left_cancel₀ (monic_of_mem_irredFactors hfstar).ne_zero hmul_eq

theorem mkPolyQuot_cofactor_recipIrredFactor {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    ∃ u : (PolyQuot (ZMod p) n)ˣ,
      mkPolyQuot n (cofactor n (recipIrredFactor f)) =
        (u : PolyQuot (ZMod p) n) * polyInvQuot n (mkPolyQuot n (cofactor n f)) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hf0 : f.coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf)
  let d := (cofactor n f).natDegree
  have hinv_X : mkPolyQuot n (X ^ d : (ZMod p)[X]) *
      (mkPolyQuot n (X ^ (n - 1) : (ZMod p)[X])) ^ d = 1 := by
    rw [← map_pow, ← pow_mul, ← map_mul, ← pow_add]
    have hsplit : d + (n - 1) * d = n * d := by
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      zify [hn1]; ring
    rw [hsplit, pow_mul, map_pow, mkPolyQuot_X_pow_self₃, one_pow]
  have hinv_C : mkPolyQuot n (-Polynomial.C (f.coeff 0)) *
      mkPolyQuot n (-Polynomial.C (f.coeff 0)⁻¹) = 1 := by
    rw [← map_mul, neg_mul_neg, ← Polynomial.C_mul, mul_inv_cancel₀ hf0, map_one, map_one]
  let u : (PolyQuot (ZMod p) n)ˣ :=
    { val := mkPolyQuot n (-Polynomial.C (f.coeff 0)) * mkPolyQuot n (X ^ d)
      inv := (mkPolyQuot n (X ^ (n - 1))) ^ d * mkPolyQuot n (-Polynomial.C (f.coeff 0)⁻¹)
      val_inv := by
        calc
          (mkPolyQuot n (-Polynomial.C (f.coeff 0)) * mkPolyQuot n (X ^ d)) *
              ((mkPolyQuot n (X ^ (n - 1))) ^ d * mkPolyQuot n (-Polynomial.C (f.coeff 0)⁻¹))
              = mkPolyQuot n (-Polynomial.C (f.coeff 0)) *
                  ((mkPolyQuot n (X ^ d) * (mkPolyQuot n (X ^ (n - 1))) ^ d) *
                    mkPolyQuot n (-Polynomial.C (f.coeff 0)⁻¹)) := by ring
          _ = 1 := by rw [hinv_X, one_mul, hinv_C]
      inv_val := by
        calc
          ((mkPolyQuot n (X ^ (n - 1))) ^ d * mkPolyQuot n (-Polynomial.C (f.coeff 0)⁻¹)) *
              (mkPolyQuot n (-Polynomial.C (f.coeff 0)) * mkPolyQuot n (X ^ d))
              = mkPolyQuot n (-Polynomial.C (f.coeff 0)) *
                  ((mkPolyQuot n (X ^ d) * (mkPolyQuot n (X ^ (n - 1))) ^ d) *
                    mkPolyQuot n (-Polynomial.C (f.coeff 0)⁻¹)) := by ring
          _ = 1 := by rw [hinv_X, one_mul, hinv_C] }
  refine ⟨u, ?_⟩
  rw [cofactor_recipIrredFactor_eq hcop hf, map_mul]
  change mkPolyQuot n (-Polynomial.C (f.coeff 0)) * mkPolyQuot n (cofactor n f).reverse =
    (mkPolyQuot n (-Polynomial.C (f.coeff 0)) * mkPolyQuot n (X ^ d)) *
      polyInvQuot n (mkPolyQuot n (cofactor n f))
  rw [mul_assoc, mk_X_pow_natDegree_mul_polyInvQuot]

end ReciprocalFactor

end Papers.arxiv_2301_00753

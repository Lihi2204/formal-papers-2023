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

public import Papers.arxiv_2301_00753.SymplecticDualStructure

/-!
# Classification of Symplectic Self-Orthogonal and Self-Dual Additive Cyclic Codes

Formalization of Section 4 (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`, lines 519–580) of
Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **Theorem 4.6**: Componentwise classification of symplectic
   self-orthogonal additive cyclic codes over `𝔽_{p^2}` (`isSymplecticSelfOrthogonal_poly_iff`).
2. **Corollary 4.7**: Componentwise classification of symplectic self-dual additive cyclic codes
   over `𝔽_{p^2}` (`isSymplecticSelfDual_poly_iff`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

/-! ### Theorem 4.6 & Corollary 4.7 (Self-Dual Codes) -/

section SelfOrthogonalAndSelfDual

/-- Self-orthogonality condition on a single self-reciprocal component `C_f = C ⊓ N_f`
(`recipIrredFactor f = f`, corresponding to `Z_k = -Z_k` in Theorem 4.6(1)):
1. `C_f = ⊥`, or
2. `C_f = canonicalIrredSubcode f (some s)` with `dualIrredSubcodeIndex hcop hf (some s) = some s`
   (i.e. `s(X⁻¹) ≡ s(X) (mod f)`), or
3. `C_f = canonicalIrredSubcode f none` (`⟨(X^n - 1)/f⟩`). -/
def IsSelfOrthogonalSelfRecipComponent {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) (hf_eq : recipIrredFactor f = f)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : Prop :=
  let Cf := C ⊓ componentSubmodule p F n f
  Cf = ⊥ ∨
  (∃ s : {A : (ZMod p)[X] // A.natDegree < f.natDegree},
    Cf = canonicalIrredSubcode p F ω n f (some s) ∧
      (hf_eq ▸ dualIrredSubcodeIndex hcop hf (some s)) = some s) ∨
  Cf = canonicalIrredSubcode p F ω n f none

/-- Self-orthogonality condition on a reciprocal pair of distinct components `(C_f, C_{f*})`
(`f* = recipIrredFactor f ≠ f`, corresponding to `(Z'_j, -Z'_j)` in Theorem 4.6(2)):
1. `C_f = ⊥ ∨ C_{f*} = ⊥`, or
2. `C_f = canonicalIrredSubcode f (some s)` and
   `C_{f*} = canonicalIrredSubcode f* (dualIrredSubcodeIndex hcop hf (some s))`
   (`C_{f*} = ⟨u_{f*}(s(X⁻¹) + ω)⟩`), or
3. `C_f = canonicalIrredSubcode f none` and `C_{f*} = canonicalIrredSubcode f* none`. -/
def IsSelfOrthogonalRecipPairComponent {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : Prop :=
  let Cf := C ⊓ componentSubmodule p F n f
  let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f)
  (Cf = ⊥ ∨ Cfstar = ⊥) ∨
  (∃ s : {A : (ZMod p)[X] // A.natDegree < f.natDegree},
    Cf = canonicalIrredSubcode p F ω n f (some s) ∧
      Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f)
        (dualIrredSubcodeIndex hcop hf (some s))) ∨
  (Cf = canonicalIrredSubcode p F ω n f none ∧
    Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f) none)

theorem componentSubmodule_ne_bot_of_mem {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    componentSubmodule p F n f ≠ ⊥ := by
  intro h0
  have hdim := finrank_componentSubmodule (ω := ω) hcop hf
  have hbot0 : submoduleToZModSubmodule (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) = ⊥ := by
    ext z; simp
  rw [h0, hbot0, finrank_bot] at hdim
  have hfpos := natDegree_pos_of_mem_irredFactors hf
  omega

private theorem subtype_cast_val {α : Type*} {P Q : α → Prop} (h : P = Q) (x : Subtype P) :
    (h ▸ x).1 = x.1 := by
  subst h; rfl

private theorem irredSubcodeIndex_cast_none {p : ℕ} [Fact p.Prime]
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂) :
    (hg ▸ (none : IrredSubcodeIndex p g₁)) = none := by
  subst hg; rfl

private theorem irredSubcodeIndex_cast_isSome {p : ℕ} [Fact p.Prime]
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂)
    (z : IrredSubcodeIndex p g₁) :
    (hg ▸ z).isSome = z.isSome := by
  subst hg; rfl

private theorem canonicalIrredSubcode_cast_index {p n : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂) (z : IrredSubcodeIndex p g₁) :
    canonicalIrredSubcode p F ω n g₂ (hg ▸ z) = canonicalIrredSubcode p F ω n g₁ z := by
  subst hg; rfl

private theorem dualIrredSubcodeIndex_cast {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {g₁ g₂ : (ZMod p)[X]}
    (hg₁ : g₁ ∈ irredFactors p n) (hg₂ : g₂ ∈ irredFactors p n)
    (heq : g₁ = g₂) (z : IrredSubcodeIndex p g₁) :
    dualIrredSubcodeIndex hcop hg₂ (heq ▸ z) =
      (congrArg recipIrredFactor heq ▸ dualIrredSubcodeIndex hcop hg₁ z) := by
  subst heq; rfl

private theorem eq_of_cast_eq_cast {p : ℕ} [Fact p.Prime]
    {g₁ g₂ g₃ : (ZMod p)[X]} (h₁ : g₁ = g₂) (h₂ : g₃ = g₂) (h₃ : g₁ = g₃)
    (x : IrredSubcodeIndex p g₁) (y : IrredSubcodeIndex p g₃)
    (h : (h₁ ▸ x) = (h₂ ▸ y)) : (h₃ ▸ x) = y := by
  subst h₁; subst h₂; exact h

private theorem finrank_canonicalIrredSubcode_eq {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (idx : IrredSubcodeIndex p f) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx)) =
      f.natDegree :=
  finrank_fpSpan_eq_natDegree p hcop hf
    (canonicalIrredGenElem_mem (ω := ω) F f idx)
    (canonicalIrredGenElem_ne_zero (ω := ω) hcop hf idx)

theorem le_polySympDual_inf_component_iff {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    C ⊓ componentSubmodule p F n f ≤
      polySympDual (ω := ω) C ⊓ componentSubmodule p F n f ↔
    let Cf := C ⊓ componentSubmodule p F n f
    let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f)
    Cf = ⊥ ∨ Cfstar = ⊥ ∨
      ∃ idxStar : IrredSubcodeIndex p (recipIrredFactor f),
        Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f) idxStar ∧
          Cf = canonicalIrredSubcode p F ω n f
            (recipIrredFactor_involutive_of_mem hcop hf ▸
              dualIrredSubcodeIndex hcop (recipIrredFactor_mem_irredFactors hcop hf) idxStar) := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  have hinv := recipIrredFactor_involutive_of_mem hcop hf
  let Cf := C ⊓ componentSubmodule p F n f
  let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f)
  have hdual_comp : polySympDual (ω := ω) C ⊓ componentSubmodule p F n f =
      polyTripleCode F ω n (dualComponentGenTriple (ω := ω) hcop hf C) :=
    polySympDual_inf_componentSubmodule (ω := ω) hcop hf C
  have htriple_eq : ∀ idx : IrredSubcodeIndex p f,
      polyTripleCode F ω n
        ((match idx with
        | none => { g := 0, k := cofactor n f, h := 0 }
        | some t => { g := cofactor n f, k := t.1 * cofactor n f, h := 0 }) :
          ComponentGenTriple p) =
      canonicalIrredSubcode p F ω n f idx := by
    intro idx
    have hbot0 : fpSpan (p := p) (0 : PolyQuot F n) = ⊥ := by
      ext z; simp [fpSpan_def]
    cases idx with
    | none =>
      simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, polyTripleCode_def,
        componentGen_def, Polynomial.map_zero, map_zero, map_mul, mul_zero, zero_add, hbot0,
        sup_bot_eq]
    | some t =>
      simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, polyTripleCode_def,
        componentGen_def, zmodPoly_smul_def, Polynomial.map_zero, map_zero, mul_zero,
        Polynomial.map_mul, map_add, map_mul, hbot0, sup_bot_eq]
      congr 1
      ring
  rw [hdual_comp, dualComponentGenTriple_def]
  by_cases hbot_star : Cfstar = ⊥
  · rw [dite_eq_left hbot_star]
    have htop : polyTripleCode F ω n { g := cofactor n f, k := 0, h := cofactor n f } =
        componentSubmodule p F n f := by
      rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf,
        polyTripleCode_def, componentGen_def]
      simp [mkPolyQuot_apply]
    rw [htop]
    exact ⟨fun _ ↦ Or.inr (Or.inl hbot_star), fun _ ↦ inf_le_right⟩
  · rw [dite_eq_right hbot_star]
    by_cases hlt_star : Cfstar < componentSubmodule p F n (recipIrredFactor f)
    · rw [dite_eq_left hlt_star]
      dsimp only
      set idxStar := Classical.choose
        (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt_star hbot_star)
      have hCfstar : Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f) idxStar :=
        Classical.choose_spec
          (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt_star hbot_star)
      let idx := hinv ▸ dualIrredSubcodeIndex hcop hfstar idxStar
      have hle_iff : (C ⊓ componentSubmodule p F n f ≤
          polyTripleCode F ω n
            ((match recipIrredFactor_involutive_of_mem hcop hf ▸
                dualIrredSubcodeIndex hcop (recipIrredFactor_mem_irredFactors hcop hf) idxStar with
            | none => { g := 0, k := cofactor n f, h := 0 }
            | some t => { g := cofactor n f, k := t.1 * cofactor n f, h := 0 }) :
              ComponentGenTriple p)) ↔
          (C ⊓ componentSubmodule p F n f ≤ canonicalIrredSubcode p F ω n f idx) :=
        Iff.of_eq (congrArg (C ⊓ componentSubmodule p F n f ≤ ·) (htriple_eq idx))
      refine hle_iff.trans ?_
      have hM_lt := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx
      have hdim_M : Module.finrank (ZMod p)
          (submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx)) = f.natDegree :=
        finrank_canonicalIrredSubcode_eq (ω := ω) hcop hf idx
      constructor
      · intro hle
        by_cases hbot_f : Cf = ⊥
        · exact Or.inl hbot_f
        · right; right
          refine ⟨idxStar, hCfstar, ?_⟩
          have hCf_lt : Cf < componentSubmodule p F n f := lt_of_le_of_lt hle hM_lt.1
          have hex_r : ∃ r ∈ Cf, r ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hbot_f (eq_bot_iff.mpr fun r hr ↦ by simp [hall r hr])
          obtain ⟨r, hrCf, hr0⟩ := hex_r
          have hdim_Cf : Module.finrank (ZMod p) (submoduleToZModSubmodule Cf) = f.natDegree :=
            (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop hf hCf_lt hrCf hr0).2
          have hle_zmod : submoduleToZModSubmodule Cf ≤
              submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx) := fun z hz ↦ hle hz
          ext z
          change z ∈ submoduleToZModSubmodule Cf ↔
            z ∈ submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx)
          rw [Submodule.eq_of_le_of_finrank_eq hle_zmod (hdim_Cf.trans hdim_M.symm)]
      · rintro (hbot_f | hbot_s | ⟨idxStar', hCfstar', hCf_eq⟩)
        · rw [hbot_f]; exact bot_le
        · exact absurd hbot_s hbot_star
        · have hidx_eq : idxStar' = idxStar :=
            canonicalIrredSubcode_injective (ω := ω) hcop hfstar (hCfstar'.symm.trans hCfstar)
          subst hidx_eq
          rw [hCf_eq]
    · rw [dite_eq_right hlt_star]
      have hbot_triple : polyTripleCode F ω n ({ g := 0, k := 0, h := 0 } : ComponentGenTriple p) =
          ⊥ := by
        ext z; simp [polyTripleCode_def, fpSpan_def, mkPolyQuot_apply]
      rw [hbot_triple, le_bot_iff]
      have htop_star : Cfstar = componentSubmodule p F n (recipIrredFactor f) :=
        eq_of_le_of_not_lt inf_le_right hlt_star
      dsimp only [Cfstar] at htop_star
      constructor
      · intro hbot_f
        exact Or.inl hbot_f
      · rintro (hbot_f | hbot_s | ⟨idxStar', hCfstar', _⟩)
        · exact hbot_f
        · exact absurd hbot_s hbot_star
        · exfalso
          have hlt' := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hfstar idxStar').1
          rw [← hCfstar', htop_star] at hlt'
          exact lt_irrefl _ hlt'

theorem dualIrredSubcodeIndex_involutive {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hfstar : recipIrredFactor f ∈ irredFactors p n)
    (hinv : recipIrredFactor (recipIrredFactor f) = f)
    (s : {A : (ZMod p)[X] // A.natDegree < f.natDegree}) :
    (hinv ▸ dualIrredSubcodeIndex hcop hfstar (dualIrredSubcodeIndex hcop hf (some s))) =
      some s := by
  obtain ⟨t, ht_eq, ht_mul⟩ := mkPolyQuot_dualIrredSubcodeIndex_mul_cofactor hcop hf s
  obtain ⟨s', hs'_eq, hs'_mul⟩ := mkPolyQuot_dualIrredSubcodeIndex_mul_cofactor hcop hfstar t
  rw [ht_eq, hs'_eq]
  have hcof_eq : cofactor n (recipIrredFactor (recipIrredFactor f)) = cofactor n f :=
    congrArg (cofactor n) hinv
  have h1 : mkPolyQuot n s'.1 * mkPolyQuot n (cofactor n f) =
      mkPolyQuot n s.1 * mkPolyQuot n (cofactor n f) := by
    have hs'_mul' : mkPolyQuot n s'.1 * mkPolyQuot n (cofactor n f) =
        polyInvQuot n (mkPolyQuot n t.1) * mkPolyQuot n (cofactor n f) := by
      rwa [hcof_eq] at hs'_mul
    obtain ⟨u, hu⟩ := mkPolyQuot_cofactor_recipIrredFactor hcop hf
    have hinv_ht := congrArg (polyInvQuot n) ht_mul
    simp only [map_mul, polyInvQuot_involutive] at hinv_ht
    have hinv_hu := congrArg (polyInvQuot n) hu
    simp only [map_mul, polyInvQuot_involutive] at hinv_hu
    rw [hinv_hu] at hinv_ht
    have hinv_u : polyInvQuot n (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) *
        polyInvQuot n (u : PolyQuot (ZMod p) n) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc
      mkPolyQuot n s'.1 * mkPolyQuot n (cofactor n f)
          = polyInvQuot n (mkPolyQuot n t.1) * mkPolyQuot n (cofactor n f) := hs'_mul'
      _ = 1 * (polyInvQuot n (mkPolyQuot n t.1) * mkPolyQuot n (cofactor n f)) := (one_mul _).symm
      _ = (polyInvQuot n (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) *
            polyInvQuot n (u : PolyQuot (ZMod p) n)) *
            (polyInvQuot n (mkPolyQuot n t.1) * mkPolyQuot n (cofactor n f)) := by rw [hinv_u]
      _ = polyInvQuot n (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) *
            (polyInvQuot n (mkPolyQuot n t.1) *
              (polyInvQuot n (u : PolyQuot (ZMod p) n) * mkPolyQuot n (cofactor n f))) := by ring
      _ = polyInvQuot n (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) *
            (mkPolyQuot n s.1 *
              (polyInvQuot n (u : PolyQuot (ZMod p) n) * mkPolyQuot n (cofactor n f))) := by
            rw [hinv_ht]
      _ = (polyInvQuot n (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) *
            polyInvQuot n (u : PolyQuot (ZMod p) n)) *
            (mkPolyQuot n s.1 * mkPolyQuot n (cofactor n f)) := by ring
      _ = mkPolyQuot n s.1 * mkPolyQuot n (cofactor n f) := by rw [hinv_u, one_mul]
  have hdeg_eq :
      (fun A : (ZMod p)[X] ↦ A.natDegree < (recipIrredFactor (recipIrredFactor f)).natDegree) =
      (fun A : (ZMod p)[X] ↦ A.natDegree < f.natDegree) := by
    rw [hinv]
  have hcast_eq : (hinv ▸ (some s' : IrredSubcodeIndex p (recipIrredFactor (recipIrredFactor f)))) =
      some (hdeg_eq ▸ s') := by
    have h1_cast : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂)
        (hd : (fun A : (ZMod p)[X] ↦ A.natDegree < g₁.natDegree) =
              (fun A : (ZMod p)[X] ↦ A.natDegree < g₂.natDegree))
        (x : {A : (ZMod p)[X] // A.natDegree < g₁.natDegree}),
        (hg ▸ (some x : IrredSubcodeIndex p g₁)) = some (hd ▸ x) := by
      intro g₁ g₂ hg _ x
      subst hg
      rfl
    exact h1_cast _ _ hinv hdeg_eq s'
  rw [hcast_eq]
  have hsub_eq : canonicalIrredSubcode p F ω n f (some (hdeg_eq ▸ s')) =
      canonicalIrredSubcode p F ω n f (some s) := by
    simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, componentGen_def,
      zmodPoly_smul_def, mkPolyQuot_apply]
    have h1' : mkPolyQuot n (hdeg_eq ▸ s').1 * mkPolyQuot n (cofactor n f) =
        mkPolyQuot n s.1 * mkPolyQuot n (cofactor n f) := by
      rw [subtype_cast_val hdeg_eq s']
      exact h1
    congr 2
    let liftHom : PolyQuot (ZMod p) n →+* PolyQuot F n :=
      Ideal.Quotient.lift (Ideal.span {X ^ n - 1})
        ((Ideal.Quotient.mk (Ideal.span {X ^ n - 1})).comp
          (Polynomial.mapRingHom (algebraMap (ZMod p) F))) (by
            intro P hP; rw [Ideal.mem_span_singleton] at hP; rcases hP with ⟨Q, rfl⟩
            simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
              Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
    have hlift1 := congrArg (fun z : PolyQuot (ZMod p) n ↦
      mkPolyQuot n (Polynomial.C ω) * liftHom z) h1'
    simp only [map_mul, liftHom, mkPolyQuot_apply, Ideal.Quotient.lift_mk,
      RingHom.comp_apply, Polynomial.coe_mapRingHom] at hlift1
    calc
      Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) ((hdeg_eq ▸ s').1.map (algebraMap (ZMod p) F)) *
          (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C ω) *
            Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) ((cofactor n f).map (algebraMap (ZMod p) F)))
          = Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C ω) *
              (Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
                ((hdeg_eq ▸ s').1.map (algebraMap (ZMod p) F)) *
                Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
                  ((cofactor n f).map (algebraMap (ZMod p) F))) := by ring
      _ = Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C ω) *
            (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (s.1.map (algebraMap (ZMod p) F)) *
              Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
                ((cofactor n f).map (algebraMap (ZMod p) F))) := hlift1
      _ = Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (s.1.map (algebraMap (ZMod p) F)) *
            (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C ω) *
              Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
                ((cofactor n f).map (algebraMap (ZMod p) F))) := by ring
  exact canonicalIrredSubcode_injective (ω := ω) hcop hf hsub_eq

/-- **Theorem 4.6**:
An additive cyclic code `C ≤ PolyQuot F n` (`Nat.Coprime n p`) is symplectic self-orthogonal
if and only if:
1. for every self-reciprocal factor `f ∈ irredFactors p n` (`recipIrredFactor f = f`),
   `IsSelfOrthogonalSelfRecipComponent hcop hf hf_eq C` holds; and
2. for every reciprocal pair `(f, recipIrredFactor f)` with `recipIrredFactor f ≠ f`,
   `IsSelfOrthogonalRecipPairComponent hcop hf C` holds. -/
theorem isSymplecticSelfOrthogonal_poly_iff {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    C ≤ polySympDual (ω := ω) C ↔
      (∀ (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1),
        IsSelfOrthogonalSelfRecipComponent (ω := ω) hcop f.2 hf_eq C) ∧
      (∀ f : irredFactors p n, recipIrredFactor f.1 ≠ f.1 →
        IsSelfOrthogonalRecipPairComponent (ω := ω) hcop f.2 C) := by
  have hcomp_iff : C ≤ polySympDual (ω := ω) C ↔
      ∀ f : irredFactors p n,
        C ⊓ componentSubmodule p F n f.1 ≤
          polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1 := by
    constructor
    · intro hle f
      exact inf_le_inf_right _ hle
    · intro hall
      have hint := iSupIndep_component_inf hcop F C
      intro x hx
      have hxsup : x ∈ ⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1 := by
        rw [hint.2]; exact hx
      clear hx
      induction hxsup using Submodule.iSup_induction' with
      | mem f y hy => exact (hall f hy).1
      | zero => exact zero_mem _
      | add a b _ _ iha ihb => exact Submodule.add_mem _ iha ihb
  rw [hcomp_iff]
  constructor
  · intro hall
    refine ⟨fun f hf_eq ↦ ?_, fun f hf_ne ↦ ?_⟩
    · have h1 := (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mp (hall f)
      dsimp only [IsSelfOrthogonalSelfRecipComponent]
      have hrew : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
          C ⊓ componentSubmodule p F n f.1 := by rw [hf_eq]
      rw [hrew] at h1
      rcases h1 with hbot | hbot | ⟨idx, hCf1, hCf2⟩
      · exact Or.inl hbot
      · exact Or.inl hbot
      · cases idx with
        | none =>
          right; right
          have hcast_none : (recipIrredFactor_involutive_of_mem hcop f.2 ▸
              dualIrredSubcodeIndex hcop (recipIrredFactor_mem_irredFactors hcop f.2) none) =
              (none : IrredSubcodeIndex p f.1) := by
            have hdn :
                dualIrredSubcodeIndex hcop (recipIrredFactor_mem_irredFactors hcop f.2) none =
                none := rfl
            rw [hdn]
            have h1_none : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂),
                (hg ▸ (none : IrredSubcodeIndex p g₁)) = none := by
              intro g₁ g₂ hg; subst hg; rfl
            exact h1_none _ _ _
          rwa [hcast_none] at hCf2
        | some sStar =>
          right; left
          have hdeg_eq :
              (fun A : (ZMod p)[X] ↦ A.natDegree < (recipIrredFactor f.1).natDegree) =
              (fun A : (ZMod p)[X] ↦ A.natDegree < f.1.natDegree) := by
            rw [hf_eq]
          let s := hdeg_eq ▸ sStar
          have hCf1' : C ⊓ componentSubmodule p F n f.1 =
              canonicalIrredSubcode p F ω n f.1 (some s) := by
            rw [hCf1]
            have h1_sub : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂)
                (hd : (fun A : (ZMod p)[X] ↦ A.natDegree < g₁.natDegree) =
                      (fun A : (ZMod p)[X] ↦ A.natDegree < g₂.natDegree))
                (x : {A : (ZMod p)[X] // A.natDegree < g₁.natDegree}),
                canonicalIrredSubcode p F ω n g₁ (some x) =
                  canonicalIrredSubcode p F ω n g₂ (some (hd ▸ x)) := by
              intro g₁ g₂ hg _ x; subst hg; rfl
            exact h1_sub _ _ hf_eq hdeg_eq sStar
          refine ⟨s, hCf1', ?_⟩
          have hinj : (recipIrredFactor_involutive_of_mem hcop f.2 ▸
              dualIrredSubcodeIndex hcop (recipIrredFactor_mem_irredFactors hcop f.2)
                (some sStar)) = some s :=
            canonicalIrredSubcode_injective (ω := ω) hcop f.2 (hCf2.symm.trans hCf1')
          have hsome_sStar : (hf_eq ▸ (some sStar : IrredSubcodeIndex p (recipIrredFactor f.1))) =
              some s := by
            have h1_cast : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂)
                (hd : (fun A : (ZMod p)[X] ↦ A.natDegree < g₁.natDegree) =
                      (fun A : (ZMod p)[X] ↦ A.natDegree < g₂.natDegree))
                (x : {A : (ZMod p)[X] // A.natDegree < g₁.natDegree}),
                (hg ▸ (some x : IrredSubcodeIndex p g₁)) = some (hd ▸ x) := by
              intro g₁ g₂ hg _ x; subst hg; rfl
            exact h1_cast _ _ hf_eq hdeg_eq sStar
          have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
          have hinv := recipIrredFactor_involutive_of_mem hcop f.2
          have hstep : (hf_eq ▸ dualIrredSubcodeIndex hcop f.2 (some s)) =
              (hf_eq ▸ (some sStar : IrredSubcodeIndex p (recipIrredFactor f.1))) := by
            have h_eq1 : dualIrredSubcodeIndex hcop f.2 (some s) = some sStar := by
              have h_du3 := dualIrredSubcodeIndex_cast hcop hfstar f.2 hf_eq (some sStar)
              rw [hsome_sStar] at h_du3
              rw [h_du3]
              exact eq_of_cast_eq_cast hinv hf_eq (congrArg recipIrredFactor hf_eq)
                (dualIrredSubcodeIndex hcop hfstar (some sStar)) (some sStar)
                (hinj.trans hsome_sStar.symm)
            rw [h_eq1]
          exact hstep.trans hsome_sStar
    · have h1 := (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mp (hall f)
      dsimp only [IsSelfOrthogonalRecipPairComponent]
      rcases h1 with hbot_f | hbot_star | ⟨idxStar, hCfstar, hCf⟩
      · exact Or.inl (Or.inl hbot_f)
      · exact Or.inl (Or.inr hbot_star)
      · have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hinv := recipIrredFactor_involutive_of_mem hcop f.2
        cases idxStar with
        | none =>
          right; right
          have hCf_none : C ⊓ componentSubmodule p F n f.1 =
              canonicalIrredSubcode p F ω n f.1 none := by
            have hdn : dualIrredSubcodeIndex hcop hfstar none = none := rfl
            rw [hCf, hdn, irredSubcodeIndex_cast_none hinv]
          exact ⟨hCf_none, hCfstar⟩
        | some sStar =>
          right; left
          let idx := hinv ▸ dualIrredSubcodeIndex hcop hfstar (some sStar)
          cases hidx : idx with
          | none =>
            exfalso
            have his : idx.isSome = true := by
              dsimp only [idx]
              rw [irredSubcodeIndex_cast_isSome]
              rfl
            rw [hidx] at his
            exact Bool.false_ne_true his
          | some s =>
            have hCf_eq : C ⊓ componentSubmodule p F n f.1 =
                canonicalIrredSubcode p F ω n f.1 (some s) := by
              change C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 idx at hCf
              rw [hCf, hidx]
            refine ⟨s, hCf_eq, ?_⟩
            have hinv_s : dualIrredSubcodeIndex hcop f.2 (some s) = some sStar := by
              have h2 := (le_polySympDual_inf_component_iff (ω := ω) hcop hfstar C).mp
                (hall ⟨recipIrredFactor f.1, hfstar⟩)
              rcases h2 with hbot_s | hbot_f | ⟨idxF, hCf', hCfstar'⟩
              · exfalso
                have hne :=
                  (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hfstar (some sStar)).2
                exact hne (hCfstar.symm.trans hbot_s)
              · exfalso
                have hne := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 (some s)).2
                rw [hinv] at hbot_f
                exact hne (hCf_eq.symm.trans hbot_f)
              · conv_lhs at hCf' => rw [hinv]
                rw [← canonicalIrredSubcode_cast_index (ω := ω) hinv] at hCf'
                have hidxF_eq : (hinv ▸ idxF) = some s :=
                  canonicalIrredSubcode_injective (ω := ω) hcop f.2 (hCf'.symm.trans hCf_eq)
                have hdu_eq : dualIrredSubcodeIndex hcop f.2 (some s) =
                    (congrArg recipIrredFactor hinv ▸ dualIrredSubcodeIndex hcop
                      (recipIrredFactor_mem_irredFactors hcop hfstar) idxF) := by
                  rw [← hidxF_eq]
                  exact dualIrredSubcodeIndex_cast hcop
                    (recipIrredFactor_mem_irredFactors hcop hfstar) f.2 hinv idxF
                have h_pf : congrArg recipIrredFactor hinv =
                    recipIrredFactor_involutive_of_mem hcop hfstar := Subsingleton.elim _ _
                rw [h_pf] at hdu_eq
                rw [hdu_eq]
                exact canonicalIrredSubcode_injective (ω := ω) hcop hfstar
                  (hCfstar'.symm.trans hCfstar)
            rw [hinv_s]
            exact hCfstar
  · rintro ⟨hself, hpair⟩ f
    rw [le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C]
    by_cases hf_eq : recipIrredFactor f.1 = f.1
    · have hrew : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
          C ⊓ componentSubmodule p F n f.1 := by rw [hf_eq]
      rw [hrew]
      rcases hself f hf_eq with hbot | ⟨s, hCf, hdual⟩ | hnone
      · exact Or.inl hbot
      · right; right
        have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hinv := recipIrredFactor_involutive_of_mem hcop f.2
        refine ⟨hf_eq.symm ▸ (some s : IrredSubcodeIndex p f.1), ?_, ?_⟩
        · rw [canonicalIrredSubcode_cast_index (ω := ω) hf_eq.symm]
          exact hCf
        · have h_du := dualIrredSubcodeIndex_cast hcop f.2 hfstar hf_eq.symm (some s)
          rw [h_du]
          have h_cast : ∀ (g₁ g₂ g₃ : (ZMod p)[X]) (h₁ : g₁ = g₂) (h₂ : g₂ = g₃) (h₃ : g₁ = g₃)
              (z : IrredSubcodeIndex p g₁), (h₂ ▸ (h₁ ▸ z)) = (h₃ ▸ z) := by
            intro g₁ g₂ g₃ h₁ h₂ _ z; subst h₁; subst h₂; rfl
          rw [h_cast (recipIrredFactor f.1) (recipIrredFactor (recipIrredFactor f.1)) f.1
            (congrArg recipIrredFactor hf_eq.symm) hinv hf_eq _, hdual]
          exact hCf
      · right; right
        have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hinv := recipIrredFactor_involutive_of_mem hcop f.2
        refine ⟨none, ?_, ?_⟩
        · have h1 : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂),
              canonicalIrredSubcode p F ω n g₁ none = canonicalIrredSubcode p F ω n g₂ none := by
            intro g₁ g₂ hg; subst hg; rfl
          rw [h1 (recipIrredFactor f.1) f.1 hf_eq]
          exact hnone
        · have hdn : dualIrredSubcodeIndex hcop hfstar none = none := rfl
          rw [hdn, irredSubcodeIndex_cast_none hinv]
          exact hnone
    · rcases hpair f hf_eq with (hbot_f | hbot_star) | ⟨s, hCf, hCfstar⟩ | ⟨hCf, hCfstar⟩
      · exact Or.inl hbot_f
      · exact Or.inr (Or.inl hbot_star)
      · right; right
        refine ⟨dualIrredSubcodeIndex hcop f.2 (some s), hCfstar, ?_⟩
        have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hinv := recipIrredFactor_involutive_of_mem hcop f.2
        have h2 := dualIrredSubcodeIndex_involutive (ω := ω) hcop f.2 hfstar hinv s
        rw [h2, hCf]
      · right; right
        refine ⟨none, hCfstar, ?_⟩
        have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hinv := recipIrredFactor_involutive_of_mem hcop f.2
        have hdn : dualIrredSubcodeIndex hcop hfstar none = none := rfl
        rw [hdn, irredSubcodeIndex_cast_none hinv]
        exact hCf

/-- **Corollary 4.7**:
An additive cyclic code `C ≤ PolyQuot F n` (`Nat.Coprime n p`) is symplectic self-dual
(`polySympDual C = C`) if and only if:
1. for every self-reciprocal factor `f ∈ irredFactors p n` (`recipIrredFactor f = f`),
   `C_f = canonicalIrredSubcode f (some s)` with `dualIrredSubcodeIndex hcop hf (some s) = some s`,
   or `C_f = canonicalIrredSubcode f none`; and
2. for every reciprocal pair `(f, recipIrredFactor f)` with `recipIrredFactor f ≠ f`,
   either `(C_f = ⊥ ∧ C_{f*} = N_{f*})`, or `(C_{f*} = ⊥ ∧ C_f = N_f)`, or
   `(C_f = canonicalIrredSubcode f (some s) ∧`
   `C_{f*} = canonicalIrredSubcode f* (dualIrredSubcodeIndex hcop hf (some s)))`,
   or `(C_f = canonicalIrredSubcode f none ∧ C_{f*} = canonicalIrredSubcode f* none)`. -/
theorem isSymplecticSelfDual_poly_iff {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polySympDual (ω := ω) C = C ↔
      (∀ (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1),
        (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
            (hf_eq ▸ dualIrredSubcodeIndex hcop f.2 (some s)) = some s) ∨
        C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none) ∧
      (∀ f : irredFactors p n, recipIrredFactor f.1 ≠ f.1 →
        (C ⊓ componentSubmodule p F n f.1 = ⊥ ∧
          C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            componentSubmodule p F n (recipIrredFactor f.1)) ∨
        (C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = ⊥ ∧
          C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1) ∨
        (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
            C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
              canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
                (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
        (C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none ∧
          C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none)) := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  constructor
  · intro hsd
    have hso : C ≤ polySympDual (ω := ω) C := by rw [hsd]
    obtain ⟨hself, hpair⟩ := (isSymplecticSelfOrthogonal_poly_iff (ω := ω) hcop C).mp hso
    refine ⟨fun f hf_eq ↦ ?_, fun f hf_ne ↦ ?_⟩
    · rcases hself f hf_eq with hbot | h1 | h2
      · exfalso
        have hcomp : polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1 =
            C ⊓ componentSubmodule p F n f.1 := by rw [hsd]
        rw [polySympDual_inf_componentSubmodule (ω := ω) hcop f.2 C,
          dualComponentGenTriple_def] at hcomp
        have hbot_star : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = ⊥ := by
          rw [hf_eq]; exact hbot
        rw [dite_eq_left hbot_star, hbot] at hcomp
        have htop : polyTripleCode F ω n { g := cofactor n f.1, k := 0, h := cofactor n f.1 } =
            componentSubmodule p F n f.1 := by
          rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop f.2,
            polyTripleCode_def, componentGen_def]
          simp [mkPolyQuot_apply]
        rw [htop] at hcomp
        exact componentSubmodule_ne_bot_of_mem (ω := ω) hcop f.2 hcomp
      · exact Or.inl h1
      · exact Or.inr h2
    · rcases hpair f hf_ne with (hbot_f | hbot_star) | h1 | h2
      · left
        refine ⟨hbot_f, ?_⟩
        have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hinv := recipIrredFactor_involutive_of_mem hcop f.2
        have hcomp : polySympDual (ω := ω) C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            C ⊓ componentSubmodule p F n (recipIrredFactor f.1) := by rw [hsd]
        rw [polySympDual_inf_componentSubmodule (ω := ω) hcop hfstar C,
          dualComponentGenTriple_def] at hcomp
        have hbot_star2 : C ⊓ componentSubmodule p F n (recipIrredFactor (recipIrredFactor f.1)) =
            ⊥ := by
          rw [hinv]; exact hbot_f
        rw [dite_eq_left hbot_star2] at hcomp
        have htop : polyTripleCode F ω n
            { g := cofactor n (recipIrredFactor f.1), k := 0,
              h := cofactor n (recipIrredFactor f.1) } =
            componentSubmodule p F n (recipIrredFactor f.1) := by
          rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hfstar,
            polyTripleCode_def, componentGen_def]
          simp [mkPolyQuot_apply]
        rw [htop] at hcomp
        exact hcomp.symm
      · right; left
        refine ⟨hbot_star, ?_⟩
        have hcomp : polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1 =
            C ⊓ componentSubmodule p F n f.1 := by rw [hsd]
        rw [polySympDual_inf_componentSubmodule (ω := ω) hcop f.2 C,
          dualComponentGenTriple_def] at hcomp
        rw [dite_eq_left hbot_star] at hcomp
        have htop : polyTripleCode F ω n { g := cofactor n f.1, k := 0, h := cofactor n f.1 } =
            componentSubmodule p F n f.1 := by
          rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop f.2,
            polyTripleCode_def, componentGen_def]
          simp [mkPolyQuot_apply]
        rw [htop] at hcomp
        exact hcomp.symm
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
  · rintro ⟨hself, hpair⟩
    have hso : C ≤ polySympDual (ω := ω) C := by
      rw [isSymplecticSelfOrthogonal_poly_iff (ω := ω) hcop C]
      refine ⟨fun f hf_eq ↦ ?_, fun f hf_ne ↦ ?_⟩
      · rcases hself f hf_eq with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · rcases hpair f hf_ne with ⟨hbot_f, _⟩ | ⟨hbot_star, _⟩ | h1 | h2
        · exact Or.inl (Or.inl hbot_f)
        · exact Or.inl (Or.inr hbot_star)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
    have hle_zmod : submoduleToZModSubmodule C ≤
        submoduleToZModSubmodule (polySympDual (ω := ω) C) := fun z hz ↦ hso hz
    have hdim_C : Module.finrank (ZMod p) (submoduleToZModSubmodule C) = n := by
      rw [finrank_eq_sum_natDegree_mul_numNonzeroGens (ω := ω) hcop C]
      have hfin_comp : ∀ f : irredFactors p n,
          f.1.natDegree *
            (componentGenTriple (ω := ω) hcop f.2
              (C ⊓ componentSubmodule p F n f.1)).numNonzeroGens =
          Module.finrank (ZMod p)
            (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) :=
        fun f ↦ (finrank_component_eq_natDegree_mul_numNonzeroGens
          (ω := ω) hcop f.2 inf_le_right).symm
      simp_rw [hfin_comp]
      have hcomp_dim : ∀ f : irredFactors p n,
          Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) +
            Module.finrank (ZMod p)
              (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n (recipIrredFactor f.1))) =
          2 * f.1.natDegree := by
        intro f
        have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
        have hn0 : n ≠ 0 := NeZero.ne n
        have hf0 : f.1.coeff 0 ≠ 0 :=
          coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0
            (dvd_X_pow_sub_one_of_mem_irredFactors hcop f.2)
        have hdeg_star : (recipIrredFactor f.1).natDegree = f.1.natDegree :=
          recipIrredFactor_natDegree hf0
        have hbot0 : Module.finrank (ZMod p)
            (submoduleToZModSubmodule (⊥ : Submodule (ZMod p)[X] (PolyQuot F n))) = 0 := by
          have : submoduleToZModSubmodule (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) = ⊥ := by
            ext z; simp
          rw [this, finrank_bot]
        by_cases hf_eq : recipIrredFactor f.1 = f.1
        · have hrew : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
              C ⊓ componentSubmodule p F n f.1 := by rw [hf_eq]
          rw [hrew]
          rcases hself f hf_eq with ⟨s, hCf, _⟩ | hCf
          · have hd := finrank_canonicalIrredSubcode_eq (ω := ω) hcop f.2 (some s)
            rw [hCf, hd]; omega
          · have hd := finrank_canonicalIrredSubcode_eq (ω := ω) hcop f.2 none
            rw [hCf, hd]; omega
        · rcases hpair f hf_eq with ⟨hbot_f, htop_star⟩ | ⟨hbot_star, htop_f⟩ |
              ⟨s, hCf, hCfstar⟩ | ⟨hCf, hCfstar⟩
          · rw [hbot_f, htop_star, hbot0, finrank_componentSubmodule (ω := ω) hcop hfstar,
              hdeg_star]
            omega
          · rw [hbot_star, htop_f, hbot0, finrank_componentSubmodule (ω := ω) hcop f.2]
            omega
          · have hd1 := finrank_canonicalIrredSubcode_eq (ω := ω) hcop f.2 (some s)
            have hd2 := finrank_canonicalIrredSubcode_eq (ω := ω) hcop hfstar
              (dualIrredSubcodeIndex hcop f.2 (some s))
            rw [hCf, hCfstar, hd1, hd2, hdeg_star]
            omega
          · have hd1 := finrank_canonicalIrredSubcode_eq (ω := ω) hcop f.2 none
            have hd2 := finrank_canonicalIrredSubcode_eq (ω := ω) hcop hfstar none
            rw [hCf, hCfstar, hd1, hd2, hdeg_star]
            omega
      have hsum_pair :
          ∑ f : irredFactors p n,
            (Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) +
              Module.finrank (ZMod p)
                (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n (recipIrredFactor f.1)))) =
          2 * (∑ f : irredFactors p n, Module.finrank (ZMod p)
            (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1))) := by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        refine Finset.sum_bij (fun f _ ↦
          (⟨recipIrredFactor f.1, recipIrredFactor_mem_irredFactors hcop f.2⟩ : irredFactors p n))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro f₁ _ f₂ _ heq
          have heq' : recipIrredFactor f₁.1 = recipIrredFactor f₂.1 := congrArg Subtype.val heq
          apply Subtype.ext
          rw [← recipIrredFactor_involutive_of_mem hcop f₁.2,
            ← recipIrredFactor_involutive_of_mem hcop f₂.2, heq']
        · intro g _
          refine ⟨⟨recipIrredFactor g.1, recipIrredFactor_mem_irredFactors hcop g.2⟩,
            Finset.mem_univ _, ?_⟩
          exact Subtype.ext (recipIrredFactor_involutive_of_mem hcop g.2)
      have hsum_deg : ∑ f : irredFactors p n, 2 * f.1.natDegree = 2 * n := by
        rw [← Finset.mul_sum]
        have hprod : ∏ f ∈ irredFactors p n, id f = X ^ n - 1 := by
          simpa using prod_irredFactors (p := p) hcop
        have hdeg_prod := congrArg Polynomial.natDegree hprod
        have hdeg_xn : (X ^ n - 1 : (ZMod p)[X]).natDegree = n := by
          simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod p)
        rw [Polynomial.natDegree_prod_of_monic (s := irredFactors p n) (f := id)
              (fun f hf ↦ monic_of_mem_irredFactors hf), hdeg_xn] at hdeg_prod
        simp only [id_eq] at hdeg_prod
        rw [← Finset.sum_coe_sort] at hdeg_prod
        rw [hdeg_prod]
      rw [Finset.sum_congr rfl fun f _ ↦ hcomp_dim f, hsum_deg] at hsum_pair
      omega
    have hdim_dual : Module.finrank (ZMod p)
        (submoduleToZModSubmodule (polySympDual (ω := ω) C)) = n := by
      have hsum := finrank_add_finrank_polySympDual (ω := ω) C
      omega
    ext z
    change z ∈ submoduleToZModSubmodule (polySympDual (ω := ω) C) ↔
      z ∈ submoduleToZModSubmodule C
    rw [Submodule.eq_of_le_of_finrank_eq hle_zmod (hdim_C.trans hdim_dual.symm)]

end SelfOrthogonalAndSelfDual

end Papers.arxiv_2301_00753

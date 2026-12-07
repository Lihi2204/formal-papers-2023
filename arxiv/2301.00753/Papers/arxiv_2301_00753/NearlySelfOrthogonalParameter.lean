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

public import Papers.arxiv_2301_00753.SelfOrthogonalClassification

/-!
# Nearly Self-Orthogonality Parameter `e(C)` and Parity

Formalization of Section 4 (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`, lines 581–629) of
Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **Theorem 4.8 (Eq. (4.2))**: Explicit formula for the
   nearly self-orthogonality parameter `e(C) = dim_{𝔽_p}(C) - dim_{𝔽_p}(C ∩ C^{⊥_s})` as the sum
   of per-component defects `polyNearlySelfOrthogonalParam_eq_sum`.
2. **Parity of `e(C)` (lines 626–629)**: Any self-reciprocal irreducible factor `f* = f` either
   has degree `1` (singleton `p`-cyclotomic coset, where `B₂` cannot occur) or even degree
   (`natDegree_eq_one_or_even_of_recipIrredFactor_eq`), and non-self-reciprocal factors pair up
   under `f ↦ f*` (`componentDefect_recipIrredFactor`), so `e(C)` is always even
   (`even_polyNearlySelfOrthogonalParam`).
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

/-! ### Theorem 4.8 and Evenness of `e(C)` -/

section NearlySelfOrthogonalParameter

/-- Nearly self-orthogonality parameter `e(C) = dim_{𝔽_p}(C) - dim_{𝔽_p}(C ∩ C^{⊥_s})`
for an additive cyclic code `C ≤ PolyQuot F n`. -/
@[expose] noncomputable def polyNearlySelfOrthogonalParam {p n : ℕ} [Fact p.Prime] [NeZero n]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : ℕ :=
  Module.finrank (ZMod p) (submoduleToZModSubmodule C) -
    Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C))

theorem polyNearlySelfOrthogonalParam_def {p n : ℕ} [Fact p.Prime] [NeZero n]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polyNearlySelfOrthogonalParam (ω := ω) C =
      Module.finrank (ZMod p) (submoduleToZModSubmodule C) -
        Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C)) := by rfl

private theorem canonicalIrredSubcode_cast_idx {p n : ℕ} [Fact p.Prime]
    (F : Type*) [Field F] [Algebra (ZMod p) F] (ω : F)
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂) (z : IrredSubcodeIndex p g₁) :
    canonicalIrredSubcode p F ω n g₂ (hg ▸ z) = canonicalIrredSubcode p F ω n g₁ z := by
  subst hg; rfl

private theorem irredSubcodeIndex_cast_isSome' {p : ℕ} [Fact p.Prime]
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂) (z : IrredSubcodeIndex p g₁) :
    (hg ▸ z).isSome = z.isSome := by
  subst hg; rfl

private theorem eq_of_cast_eq_cast' {p : ℕ} [Fact p.Prime]
    {g₁ g₂ g₃ : (ZMod p)[X]} (h₁ : g₁ = g₂) (h₂ : g₃ = g₂) (h₃ : g₁ = g₃)
    (x : IrredSubcodeIndex p g₁) (y : IrredSubcodeIndex p g₃)
    (h : (h₁ ▸ x) = (h₂ ▸ y)) : (h₃ ▸ x) = y := by
  subst h₁; subst h₂; exact h

private theorem irredSubcodeIndex_cast_none' {p : ℕ} [Fact p.Prime]
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂) :
    (hg ▸ (none : IrredSubcodeIndex p g₁)) = none := by
  subst hg; rfl

private theorem dualIrredSubcodeIndex_cast' {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {g₁ g₂ : (ZMod p)[X]} (hg₁ : g₁ ∈ irredFactors p n)
    (hg₂ : g₂ ∈ irredFactors p n) (hg : g₁ = g₂) (z : IrredSubcodeIndex p g₁) :
    (congrArg recipIrredFactor hg ▸ dualIrredSubcodeIndex hcop hg₁ z) =
      dualIrredSubcodeIndex hcop hg₂ (hg ▸ z) := by
  subst hg; rfl

private theorem dualIrredSubcodeIndex_map_val_eq_iff {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hf_eq : recipIrredFactor f = f) (s : {A : (ZMod p)[X] // A.natDegree < f.natDegree}) :
    (dualIrredSubcodeIndex hcop hf (some s)).map Subtype.val = some s.1 ↔
      dualIrredSubcodeIndex hcop hf (some s) =
        (hf_eq.symm ▸ (some s : IrredSubcodeIndex p f)) := by
  cases hidx : dualIrredSubcodeIndex hcop hf (some s) with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro h
    have h1 : (none : IrredSubcodeIndex p (recipIrredFactor f)).isSome =
        (hf_eq.symm ▸ (some s : IrredSubcodeIndex p f)).isSome := congrArg Option.isSome h
    rw [irredSubcodeIndex_cast_isSome'] at h1
    simp at h1
  | some t =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro ht
      have ht_sub : t = ⟨s.1, hf_eq.symm ▸ s.2⟩ := Subtype.ext ht
      rw [ht_sub]
      have hcast : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂)
          (u : {A : (ZMod p)[X] // A.natDegree < g₂.natDegree}),
          (some ⟨u.1, hg ▸ u.2⟩ : IrredSubcodeIndex p g₁) =
            (hg ▸ (some u : IrredSubcodeIndex p g₂)) := by
        intro g₁ g₂ hg u; subst hg; rfl
      exact hcast (recipIrredFactor f) f hf_eq s
    · intro h
      have hval := congrArg (Option.map Subtype.val) h
      have hmap_cast : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂) (z : IrredSubcodeIndex p g₂),
          (hg ▸ z).map Subtype.val = z.map Subtype.val := by
        intro g₁ g₂ hg z; subst hg; rfl
      rw [hmap_cast (recipIrredFactor f) f hf_eq (some s)] at hval
      simpa using hval

private theorem dualIrredSubcodeIndex_self_eq_iff {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hfstar : recipIrredFactor f ∈ irredFactors p n)
    (hinv : recipIrredFactor (recipIrredFactor f) = f)
    (hf_eq : recipIrredFactor f = f) (z : IrredSubcodeIndex p f) :
    (hinv ▸ dualIrredSubcodeIndex hcop hfstar (hf_eq.symm ▸ z)) = z ↔
      dualIrredSubcodeIndex hcop hf z = (hf_eq.symm ▸ z) := by
  have h1 : (hf_eq ▸ (hf_eq.symm ▸ z)) = z := by
    have haux : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂) (w : IrredSubcodeIndex p g₂),
        (hg ▸ (hg.symm ▸ w)) = w := by intro g₁ g₂ hg w; subst hg; rfl
    exact haux _ _ hf_eq z
  have h2 := dualIrredSubcodeIndex_cast' hcop hfstar hf hf_eq (hf_eq.symm ▸ z)
  rw [h1] at h2
  constructor
  · intro h
    have h3 := eq_of_cast_eq_cast' hinv hf_eq (congrArg recipIrredFactor hf_eq)
      (dualIrredSubcodeIndex hcop hfstar (hf_eq.symm ▸ z)) (hf_eq.symm ▸ z) (h.trans h1.symm)
    exact h2.symm.trans h3
  · intro h
    rw [h] at h2
    exact eq_of_cast_eq_cast' (congrArg recipIrredFactor hf_eq) hf_eq.symm hinv
      (dualIrredSubcodeIndex hcop hfstar (hf_eq.symm ▸ z)) z h2

private theorem dualIrredSubcodeIndex_symm_some_iff {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hfstar : recipIrredFactor f ∈ irredFactors p n)
    (hinv : recipIrredFactor (recipIrredFactor f) = f)
    (s : {A : (ZMod p)[X] // A.natDegree < f.natDegree})
    (sStar : {A : (ZMod p)[X] // A.natDegree < (recipIrredFactor f).natDegree}) :
    (hinv ▸ dualIrredSubcodeIndex hcop hfstar (some sStar)) = some s ↔
      dualIrredSubcodeIndex hcop hf (some s) = some sStar := by
  constructor
  · intro hcast
    have hfstarstar : recipIrredFactor (recipIrredFactor f) ∈ irredFactors p n := by
      rw [hinv]; exact hf
    have haux := dualIrredSubcodeIndex_involutive (ω := ω) hcop hfstar hfstarstar
      (recipIrredFactor_involutive_of_mem hcop hfstar) sStar
    have hcast' : dualIrredSubcodeIndex hcop hfstar (some sStar) = hinv.symm ▸ some s := by
      have h1 : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂) (x : IrredSubcodeIndex p g₁)
          (y : IrredSubcodeIndex p g₂), (hg ▸ x) = y → x = (hg.symm ▸ y) := by
        intro g₁ g₂ hg x y h; subst hg; exact h
      exact h1 _ _ hinv _ _ hcast
    rw [hcast'] at haux
    have hd := dualIrredSubcodeIndex_cast' hcop hf hfstarstar hinv.symm (some s)
    rw [← hd] at haux
    have hcombine : ∀ (g₁ g₂ : (ZMod p)[X]) (hg : g₁ = g₂) (x : IrredSubcodeIndex p g₁),
        (hg.symm ▸ (hg ▸ x)) = x := by intro g₁ g₂ hg x; subst hg; rfl
    exact (hcombine _ _ (congrArg recipIrredFactor hinv.symm)
      (dualIrredSubcodeIndex hcop hf (some s))).symm.trans haux
  · intro hdual
    have haux := dualIrredSubcodeIndex_involutive (ω := ω) hcop hf hfstar hinv s
    rw [hdual] at haux
    exact haux

/-- When `g* = g` has degree `1`, every proper nonzero subcode `⟨(s + ω) u_g⟩` (`s ∈ 𝔽_p`)
is self-reciprocal (`s(X⁻¹) ≡ s(X) (mod g)`), so case `B₂` cannot occur (lines 626–627). -/
theorem dualIrredSubcodeIndex_map_val_eq_self_of_deg_one {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {g : (ZMod p)[X]} (hg : g ∈ irredFactors p n)
    (hg_eq : recipIrredFactor g = g) (hdeg1 : g.natDegree = 1)
    (s : {A : (ZMod p)[X] // A.natDegree < g.natDegree}) :
    (dualIrredSubcodeIndex hcop hg (some s)).map Subtype.val = some s.1 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hs_deg0 : s.1.natDegree = 0 := by have := s.2; omega
  have hs_const : s.1 = Polynomial.C (s.1.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hs_deg0
  have hinv_s : polyInvQuot (R := ZMod p) n (mkPolyQuot n s.1) = mkPolyQuot n s.1 := by
    rw [hs_const, polyInvQuot_mk_apply]
    simp only [Polynomial.eval₂_C, RingHom.comp_apply, mkPolyQuot_apply]
  obtain ⟨t, ht_eq, ht_mul⟩ := mkPolyQuot_dualIrredSubcodeIndex_mul_cofactor hcop hg s
  have hcof_eq : cofactor n (recipIrredFactor g) = cofactor n g := congrArg (cofactor n) hg_eq
  rw [hcof_eq, hinv_s] at ht_mul
  rw [ht_eq, Option.map_some]
  congr 1
  have hquot0 : mkPolyQuot n ((t.1 - s.1) * cofactor n g) = 0 := by
    rw [map_mul, map_sub, sub_mul, ht_mul, sub_self]
  change Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (ZMod p)[X])) _ = 0 at hquot0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hquot0
  have hmul_g : g * cofactor n g = X ^ n - 1 := mul_cofactor_eq hcop hg
  have hcof_ne : cofactor n g ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hmul_g
    exact (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero hmul_g.symm
  have hdvd_g : g ∣ t.1 - s.1 := by
    rcases hquot0 with ⟨Q, hQ⟩
    refine ⟨Q, mul_right_cancel₀ hcof_ne ?_⟩
    calc
      (t.1 - s.1) * cofactor n g = (X ^ n - 1) * Q := hQ
      _ = (g * cofactor n g) * Q := by rw [hmul_g]
      _ = (g * Q) * cofactor n g := by ring
  have hsub_zero : t.1 - s.1 = 0 := by
    by_contra hne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_g hne
    have ht_lt : t.1.natDegree < g.natDegree :=
      congrArg Polynomial.natDegree hg_eq ▸ t.2
    have hsub_lt : (t.1 - s.1).natDegree < g.natDegree :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le t.1 s.1) (max_lt ht_lt s.2)
    omega
  exact sub_eq_zero.mp hsub_zero

/-- Per-factor defect `dim_{𝔽_p}(C_f) - dim_{𝔽_p}(C_f ∩ C^{⊥_s} ∩ N_f)` in Theorem 4.8:
- `2 * deg f` when `recipIrredFactor f = f` and `C_f = N_f` (set `B₁`),
- `deg f` when `recipIrredFactor f = f` and `C_f = ⟨(s + ω) u_f⟩` with `s* ≢ s mod f` (set `B₂`),
- `2 * deg f` when `recipIrredFactor f ≠ f` with `C_f = N_f` and `C_{f*} = N_{f*}`
  (contributing `2|Z_κ|` to each half of `4|Z_κ|` in `B₄`),
- `deg f` when `recipIrredFactor f ≠ f` and either `C_f = N_f` with `C_{f*}` a proper nonzero
  subcode (`B₃`), or `C_f` has 1 generator with `C_{f*} ≠ ⊥` and `C_f ≠ (polySympDual C) ⊓ N_f`
  (contributing `|Z_γ|` in `B₃` or `|Z_σ|` in `B₅`),
- `0` otherwise. -/
@[expose] noncomputable def componentDefect {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) (f : irredFactors p n) : ℕ := by
  classical
  let Cf := C ⊓ componentSubmodule p F n f.1
  let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f.1)
  exact if recipIrredFactor f.1 = f.1 then
    if Cf = componentSubmodule p F n f.1 then 2 * f.1.natDegree
    else if Cf = ⊥ ∨ Cf = canonicalIrredSubcode p F ω n f.1 none then 0
    else if ∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
        Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
          (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val = some s.1 then 0
    else f.1.natDegree
  else
    if Cf = componentSubmodule p F n f.1 then
      if Cfstar = ⊥ then 0
      else if Cfstar = componentSubmodule p F n (recipIrredFactor f.1) then 2 * f.1.natDegree
      else f.1.natDegree
    else if Cf = ⊥ ∨ Cfstar = ⊥ then 0
    else if (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
        Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
          Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
            (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
        (Cf = canonicalIrredSubcode p F ω n f.1 none ∧
          Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none) then 0
    else f.1.natDegree

theorem componentDefect_def {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) (f : irredFactors p n) :
    componentDefect (ω := ω) hcop C f =
      by
        classical
        let Cf := C ⊓ componentSubmodule p F n f.1
        let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f.1)
        exact if recipIrredFactor f.1 = f.1 then
          if Cf = componentSubmodule p F n f.1 then 2 * f.1.natDegree
          else if Cf = ⊥ ∨ Cf = canonicalIrredSubcode p F ω n f.1 none then 0
          else if ∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
              Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
                (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val = some s.1 then 0
          else f.1.natDegree
        else
          if Cf = componentSubmodule p F n f.1 then
            if Cfstar = ⊥ then 0
            else if Cfstar = componentSubmodule p F n (recipIrredFactor f.1) then 2 * f.1.natDegree
            else f.1.natDegree
          else if Cf = ⊥ ∨ Cfstar = ⊥ then 0
          else if (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
              Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
                Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
                  (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
              (Cf = canonicalIrredSubcode p F ω n f.1 none ∧
                Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none) then 0
          else f.1.natDegree := by rfl

private theorem finrank_submodule_eq_sum_comp {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (D : Submodule (ZMod p)[X] (PolyQuot F n)) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule D) =
      ∑ f : irredFactors p n,
        Module.finrank (ZMod p) (submoduleToZModSubmodule (D ⊓ componentSubmodule p F n f.1)) := by
  rw [finrank_eq_sum_natDegree_mul_numNonzeroGens (ω := ω) hcop D]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact (finrank_component_eq_natDegree_mul_numNonzeroGens (ω := ω) hcop f.2 inf_le_right).symm

private theorem finrank_canonicalIrredSubcode_of_idx {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (idx : IrredSubcodeIndex p f) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx)) =
      f.natDegree :=
  finrank_fpSpan_eq_natDegree p hcop hf
    (canonicalIrredGenElem_mem (ω := ω) F f idx)
    (canonicalIrredGenElem_ne_zero (ω := ω) hcop hf idx)

private theorem finrank_submoduleToZModSubmodule_bot {p n : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] :
    Module.finrank (ZMod p)
      (submoduleToZModSubmodule (⊥ : Submodule (ZMod p)[X] (PolyQuot F n))) = 0 := by
  have : submoduleToZModSubmodule (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) = ⊥ := by
    ext z; simp
  rw [this, finrank_bot]

private theorem polyTripleCode_match_idx_eq_canonical {p n : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    (f : (ZMod p)[X]) (idx : IrredSubcodeIndex p f) :
    polyTripleCode F ω n
      ((match idx with
      | none => { g := cofactor n f, k := 0, h := 0 }
      | some t => { g := t.1 * cofactor n f, k := cofactor n f, h := 0 }) :
        ComponentGenTriple p) =
    canonicalIrredSubcode p F ω n f idx := by
  have hb0 : fpSpan (p := p) (0 : PolyQuot F n) = ⊥ := by ext z; simp [fpSpan_def]
  cases idx with
  | none =>
    simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, polyTripleCode_def,
      componentGen_def, Polynomial.map_zero, map_zero, mul_zero, add_zero, hb0,
      sup_bot_eq]
  | some t =>
    simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, polyTripleCode_def,
      componentGen_def, zmodPoly_smul_def, Polynomial.map_zero, map_zero, mul_zero,
      Polynomial.map_mul, map_add, map_mul, hb0, sup_bot_eq]

private theorem dualComp_eq_bot_of_top {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n))
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (htop : C ⊓ componentSubmodule p F n (recipIrredFactor f) =
      componentSubmodule p F n (recipIrredFactor f)) :
    polySympDual (ω := ω) C ⊓ componentSubmodule p F n f = ⊥ := by
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  rw [polySympDual_inf_componentSubmodule (ω := ω) hcop hf C, dualComponentGenTriple_def]
  have hne_bot : C ⊓ componentSubmodule p F n (recipIrredFactor f) ≠ ⊥ := by
    rw [htop]; exact componentSubmodule_ne_bot_of_mem (ω := ω) hcop hfstar
  have hnot_lt : ¬ (C ⊓ componentSubmodule p F n (recipIrredFactor f) <
      componentSubmodule p F n (recipIrredFactor f)) := by
    rw [htop]; exact lt_irrefl _
  rw [dite_eq_right hne_bot, dite_eq_right hnot_lt]
  ext z; simp [polyTripleCode_def, fpSpan_def, mkPolyQuot_apply]

private theorem dualComp_eq_top_of_bot {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n))
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hb : C ⊓ componentSubmodule p F n (recipIrredFactor f) = ⊥) :
    polySympDual (ω := ω) C ⊓ componentSubmodule p F n f = componentSubmodule p F n f := by
  rw [polySympDual_inf_componentSubmodule (ω := ω) hcop hf C, dualComponentGenTriple_def,
    dite_eq_left hb, componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf,
    polyTripleCode_def, componentGen_def]
  simp [mkPolyQuot_apply]

private theorem exists_dualComp_eq_canonical_of_lt {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n))
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hb : C ⊓ componentSubmodule p F n (recipIrredFactor f) ≠ ⊥)
    (hlt : C ⊓ componentSubmodule p F n (recipIrredFactor f) <
      componentSubmodule p F n (recipIrredFactor f)) :
    ∃ idx : IrredSubcodeIndex p f,
      polySympDual (ω := ω) C ⊓ componentSubmodule p F n f =
        canonicalIrredSubcode p F ω n f idx := by
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  rw [polySympDual_inf_componentSubmodule (ω := ω) hcop hf C, dualComponentGenTriple_def,
    dite_eq_right hb, dite_eq_left hlt]
  let idx : IrredSubcodeIndex p f :=
    recipIrredFactor_involutive_of_mem hcop hf ▸ dualIrredSubcodeIndex hcop hfstar
      (Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt hb))
  exact ⟨idx, polyTripleCode_match_idx_eq_canonical f idx⟩

private theorem canonicalIrredSubcode_disjoint_of_ne {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {idx₁ idx₂ : IrredSubcodeIndex p f} (hne : idx₁ ≠ idx₂) :
    canonicalIrredSubcode p F ω n f idx₁ ⊓ canonicalIrredSubcode p F ω n f idx₂ = ⊥ := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  by_contra hnbot
  have hlt1 := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx₁
  have hlt2 := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx₂
  have hdim1 := finrank_canonicalIrredSubcode_of_idx (ω := ω) hcop hf idx₁
  have hdim2 := finrank_canonicalIrredSubcode_of_idx (ω := ω) hcop hf idx₂
  have hlt_inter : canonicalIrredSubcode p F ω n f idx₁ ⊓
      canonicalIrredSubcode p F ω n f idx₂ < componentSubmodule p F n f :=
    lt_of_le_of_lt inf_le_left hlt1.1
  have hex_r : ∃ r ∈ canonicalIrredSubcode p F ω n f idx₁ ⊓
      canonicalIrredSubcode p F ω n f idx₂, r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnbot (eq_bot_iff.mpr fun r hr ↦ by simp [hall r hr])
  obtain ⟨r, hr_inter, hr0⟩ := hex_r
  have hdim_inter := (eq_fpSpan_and_finrank_of_lt_componentSubmodule
    (ω := ω) hcop hf hlt_inter hr_inter hr0).2
  have heq_of_dim : ∀ idx : IrredSubcodeIndex p f,
      canonicalIrredSubcode p F ω n f idx₁ ⊓ canonicalIrredSubcode p F ω n f idx₂ ≤
        canonicalIrredSubcode p F ω n f idx →
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        (canonicalIrredSubcode p F ω n f idx)) = f.natDegree →
      canonicalIrredSubcode p F ω n f idx₁ ⊓ canonicalIrredSubcode p F ω n f idx₂ =
        canonicalIrredSubcode p F ω n f idx := by
    intro idx hle hdim
    have hzmod_eq := Submodule.eq_of_le_of_finrank_eq
      (fun z hz ↦ hle hz) (hdim_inter.trans hdim.symm)
    ext z
    change z ∈ submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx₁ ⊓
        canonicalIrredSubcode p F ω n f idx₂) ↔
      z ∈ submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx)
    rw [hzmod_eq]
  have heq1 := heq_of_dim idx₁ inf_le_left hdim1
  have heq2 := heq_of_dim idx₂ inf_le_right hdim2
  exact hne (canonicalIrredSubcode_injective (ω := ω) hcop hf (heq1.symm.trans heq2))

private theorem componentDefect_selfRecip_of_top {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1) :
    componentDefect (ω := ω) hcop C f = 2 * f.1.natDegree := by
  rw [componentDefect_def]; dsimp only; split_ifs; simp_all

private theorem componentDefect_selfRecip_of_bot_or_none {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 ≠ componentSubmodule p F n f.1)
    (hbot : C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
      C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none) :
    componentDefect (ω := ω) hcop C f = 0 := by
  rw [componentDefect_def]; dsimp only; split_ifs; simp_all

private theorem componentDefect_selfRecip_of_some_fixed {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 ≠ componentSubmodule p F n f.1)
    (hbot : ¬ (C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
      C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none))
    (hex : ∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
      C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
        (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val = some s.1) :
    componentDefect (ω := ω) hcop C f = 0 := by
  rw [componentDefect_def]; dsimp only; split_ifs; simp_all

private theorem componentDefect_selfRecip_of_some_not_fixed {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 ≠ componentSubmodule p F n f.1)
    (hbot : ¬ (C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
      C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none))
    (hex : ¬ ∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
      C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
        (dualIrredSubcodeIndex hcop f.2 (some s)).map Subtype.val = some s.1) :
    componentDefect (ω := ω) hcop C f = f.1.natDegree := by
  rw [componentDefect_def]; dsimp only; split_ifs; simp_all

private theorem componentDefect_ne_selfRecip_of_top_bot {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1)
    (hb_star : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = ⊥) :
    componentDefect (ω := ω) hcop C f = 0 := by
  rw [componentDefect_def]; dsimp only; split_ifs <;> simp_all

private theorem componentDefect_ne_selfRecip_of_top_lt {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1)
    (hb_star : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) ≠ ⊥)
    (htop_star : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) ≠
      componentSubmodule p F n (recipIrredFactor f.1)) :
    componentDefect (ω := ω) hcop C f = f.1.natDegree := by
  rw [componentDefect_def]; dsimp only; split_ifs <;> simp_all

private theorem componentDefect_ne_selfRecip_of_top_top {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 = componentSubmodule p F n f.1)
    (hb_star : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) ≠ ⊥)
    (htop_star : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
      componentSubmodule p F n (recipIrredFactor f.1)) :
    componentDefect (ω := ω) hcop C f = 2 * f.1.natDegree := by
  rw [componentDefect_def]; dsimp only; split_ifs <;> simp_all

private theorem componentDefect_ne_selfRecip_of_bot {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 ≠ componentSubmodule p F n f.1)
    (hb : C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
      C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = ⊥) :
    componentDefect (ω := ω) hcop C f = 0 := by
  rw [componentDefect_def]; dsimp only; split_ifs <;> simp_all

private theorem componentDefect_ne_selfRecip_of_match {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 ≠ componentSubmodule p F n f.1)
    (hb : ¬ (C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
      C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = ⊥))
    (hmatch : (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
        C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
          C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
              (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
        (C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none ∧
          C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none)) :
    componentDefect (ω := ω) hcop C f = 0 := by
  rw [componentDefect_def]; dsimp only; split_ifs <;> simp_all

private theorem componentDefect_ne_selfRecip_of_not_match {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1)
    (htop : C ⊓ componentSubmodule p F n f.1 ≠ componentSubmodule p F n f.1)
    (hb : ¬ (C ⊓ componentSubmodule p F n f.1 = ⊥ ∨
      C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = ⊥))
    (hmatch : ¬ ((∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
        C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 (some s) ∧
          C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
              (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
        (C ⊓ componentSubmodule p F n f.1 = canonicalIrredSubcode p F ω n f.1 none ∧
          C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
            canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none))) :
    componentDefect (ω := ω) hcop C f = f.1.natDegree := by
  rw [componentDefect_def]; dsimp only; split_ifs <;> simp_all

private theorem componentDefect_eq_finrank_sub_of_selfRecip {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 = f.1) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) -
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        ((C ⊓ polySympDual (ω := ω) C) ⊓ componentSubmodule p F n f.1)) =
    componentDefect (ω := ω) hcop C f := by
  have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
  have hinv := recipIrredFactor_involutive_of_mem hcop f.2
  let Cf := C ⊓ componentSubmodule p F n f.1
  have hinter_eq : (C ⊓ polySympDual (ω := ω) C) ⊓ componentSubmodule p F n f.1 =
      Cf ⊓ (polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1) := by
    ext z; simp [Cf]; tauto
  have hCfstar_eq : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) = Cf := by
    dsimp [Cf]; rw [hf_eq]
  rw [hinter_eq]
  change Module.finrank (ZMod p) (submoduleToZModSubmodule Cf) -
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        (Cf ⊓ (polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1))) =
    componentDefect (ω := ω) hcop C f
  by_cases htop : Cf = componentSubmodule p F n f.1
  · have hCfstar_top : C ⊓ componentSubmodule p F n (recipIrredFactor f.1) =
        componentSubmodule p F n (recipIrredFactor f.1) := by
      rw [hCfstar_eq, htop, hf_eq]
    rw [componentDefect_selfRecip_of_top (ω := ω) hcop C f hf_eq htop,
      dualComp_eq_bot_of_top (ω := ω) hcop C f.2 hCfstar_top,
      inf_bot_eq, finrank_submoduleToZModSubmodule_bot, htop,
      finrank_componentSubmodule (ω := ω) hcop f.2, Nat.sub_zero]
  · have hlt : Cf < componentSubmodule p F n f.1 := lt_of_le_of_ne inf_le_right htop
    by_cases hbot_none : Cf = ⊥ ∨ Cf = canonicalIrredSubcode p F ω n f.1 none
    · rw [componentDefect_selfRecip_of_bot_or_none (ω := ω) hcop C f hf_eq htop hbot_none]
      rcases hbot_none with hb | hnone
      · rw [hb, bot_inf_eq, Nat.sub_self]
      · have hsub_le : Cf ≤ polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1 := by
          refine (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mpr ?_
          right; right
          refine ⟨hf_eq.symm ▸ none, ?_, ?_⟩
          · rw [hCfstar_eq, hnone]
            exact (canonicalIrredSubcode_cast_idx (n := n) F ω hf_eq.symm none).symm
          · change Cf = _
            rw [hnone]
            have hcast_eq : (hinv ▸ dualIrredSubcodeIndex hcop hfstar (hf_eq.symm ▸ none)) =
                none :=
              (dualIrredSubcodeIndex_self_eq_iff hcop f.2 hfstar hinv hf_eq none).mpr
                (irredSubcodeIndex_cast_none' hf_eq.symm).symm
            rw [hcast_eq]
        rw [inf_of_le_left hsub_le, Nat.sub_self]
    · have hne_bot : Cf ≠ ⊥ := fun hb ↦ hbot_none (Or.inl hb)
      obtain ⟨idx, hCf_idx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop f.2 hlt hne_bot
      cases idx with
      | none => exact absurd hCf_idx (fun hn ↦ hbot_none (Or.inr hn))
      | some s =>
        have hdim_Cf : Module.finrank (ZMod p) (submoduleToZModSubmodule Cf) = f.1.natDegree := by
          rw [hCf_idx]; exact finrank_canonicalIrredSubcode_of_idx (ω := ω) hcop f.2 (some s)
        by_cases hex : ∃ s' : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
            Cf = canonicalIrredSubcode p F ω n f.1 (some s') ∧
              (dualIrredSubcodeIndex hcop f.2 (some s')).map Subtype.val = some s'.1
        · rw [componentDefect_selfRecip_of_some_fixed (ω := ω) hcop C f hf_eq htop hbot_none hex]
          rcases hex with ⟨s', hCf', hdual'_map⟩
          have hdual' := (dualIrredSubcodeIndex_map_val_eq_iff hcop f.2 hf_eq s').mp hdual'_map
          have hsub_le : Cf ≤ polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1 := by
            refine (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mpr ?_
            right; right
            refine ⟨hf_eq.symm ▸ (some s' : IrredSubcodeIndex p f.1), ?_, ?_⟩
            · rw [hCfstar_eq, hCf']
              exact (canonicalIrredSubcode_cast_idx (n := n) F ω hf_eq.symm (some s')).symm
            · change Cf = _
              rw [hCf']
              have hcast_eq : (hinv ▸ dualIrredSubcodeIndex hcop hfstar
                  (hf_eq.symm ▸ (some s' : IrredSubcodeIndex p f.1))) = some s' :=
                (dualIrredSubcodeIndex_self_eq_iff hcop f.2 hfstar hinv hf_eq (some s')).mpr
                  hdual'
              rw [hcast_eq]
          rw [inf_of_le_left hsub_le, Nat.sub_self]
        · rw [componentDefect_selfRecip_of_some_not_fixed
              (ω := ω) hcop C f hf_eq htop hbot_none hex]
          have hnot_le : ¬ (Cf ≤ polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1) := by
            intro hle
            have h1 := (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mp hle
            rw [hCfstar_eq] at h1
            rcases h1 with hb | hb | ⟨idxStar, hCf1, hCf2⟩
            · exact hne_bot hb
            · exact hne_bot hb
            · have hidxStar_eq : idxStar = hf_eq.symm ▸ (some s) := by
                apply canonicalIrredSubcode_injective (ω := ω) hcop hfstar
                rw [← hCf1, hCf_idx,
                  ← canonicalIrredSubcode_cast_idx (n := n) F ω hf_eq.symm (some s)]
              subst hidxStar_eq
              apply hex
              refine ⟨s, hCf_idx, (dualIrredSubcodeIndex_map_val_eq_iff hcop f.2 hf_eq s).mpr ?_⟩
              have hcast_eq := canonicalIrredSubcode_injective (ω := ω) hcop f.2
                (hCf_idx.symm.trans hCf2)
              exact (dualIrredSubcodeIndex_self_eq_iff hcop f.2 hfstar hinv hf_eq (some s)).mp
                hcast_eq.symm
          obtain ⟨idxD, hDf_idx⟩ := exists_dualComp_eq_canonical_of_lt (ω := ω) hcop C f.2
            (hf_eq.symm ▸ hne_bot) (hf_eq.symm ▸ hlt)
          have hidx_ne : some s ≠ idxD := by
            intro heq; apply hnot_le; rw [hCf_idx, hDf_idx, heq]
          rw [hCf_idx, hDf_idx, canonicalIrredSubcode_disjoint_of_ne (ω := ω) hcop f.2 hidx_ne,
            finrank_submoduleToZModSubmodule_bot, ← hCf_idx, hdim_Cf, Nat.sub_zero]

private theorem componentDefect_eq_finrank_sub_of_ne_selfRecip {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) (hf_eq : recipIrredFactor f.1 ≠ f.1) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) -
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        ((C ⊓ polySympDual (ω := ω) C) ⊓ componentSubmodule p F n f.1)) =
    componentDefect (ω := ω) hcop C f := by
  have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
  have hinv := recipIrredFactor_involutive_of_mem hcop f.2
  let Cf := C ⊓ componentSubmodule p F n f.1
  let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f.1)
  have hinter_eq : (C ⊓ polySympDual (ω := ω) C) ⊓ componentSubmodule p F n f.1 =
      Cf ⊓ (polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1) := by
    ext z; simp [Cf]; tauto
  rw [hinter_eq]
  change Module.finrank (ZMod p) (submoduleToZModSubmodule Cf) -
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        (Cf ⊓ (polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1))) =
    componentDefect (ω := ω) hcop C f
  by_cases htop : Cf = componentSubmodule p F n f.1
  · by_cases hb_star : Cfstar = ⊥
    · rw [componentDefect_ne_selfRecip_of_top_bot (ω := ω) hcop C f hf_eq htop hb_star,
        dualComp_eq_top_of_bot (ω := ω) hcop C f.2 hb_star, htop, inf_idem, Nat.sub_self]
    · by_cases hlt_star : Cfstar < componentSubmodule p F n (recipIrredFactor f.1)
      · rw [componentDefect_ne_selfRecip_of_top_lt (ω := ω) hcop C f hf_eq htop hb_star hlt_star.ne]
        obtain ⟨idxD, hDf_idx⟩ := exists_dualComp_eq_canonical_of_lt (ω := ω) hcop C f.2
          hb_star hlt_star
        rw [htop, hDf_idx,
          inf_of_le_right (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 idxD).1.le,
          finrank_componentSubmodule (ω := ω) hcop f.2,
          finrank_canonicalIrredSubcode_of_idx (ω := ω) hcop f.2 idxD]
        omega
      · have htop_star : Cfstar = componentSubmodule p F n (recipIrredFactor f.1) :=
          eq_of_le_of_not_lt inf_le_right hlt_star
        rw [componentDefect_ne_selfRecip_of_top_top (ω := ω) hcop C f hf_eq htop hb_star htop_star,
          htop, dualComp_eq_bot_of_top (ω := ω) hcop C f.2 htop_star,
          inf_bot_eq, finrank_submoduleToZModSubmodule_bot,
          finrank_componentSubmodule (ω := ω) hcop f.2, Nat.sub_zero]
  · have hlt : Cf < componentSubmodule p F n f.1 := lt_of_le_of_ne inf_le_right htop
    by_cases hb_either : Cf = ⊥ ∨ Cfstar = ⊥
    · rw [componentDefect_ne_selfRecip_of_bot (ω := ω) hcop C f hf_eq htop hb_either]
      rcases hb_either with hb_f | hb_star
      · rw [hb_f, bot_inf_eq, Nat.sub_self]
      · rw [dualComp_eq_top_of_bot (ω := ω) hcop C f.2 hb_star,
          inf_of_le_left inf_le_right, Nat.sub_self]
    · have hne_f : Cf ≠ ⊥ := fun hb ↦ hb_either (Or.inl hb)
      have hne_star : Cfstar ≠ ⊥ := fun hb ↦ hb_either (Or.inr hb)
      obtain ⟨idxF, hCf_idx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop f.2 hlt hne_f
      have hdim_Cf : Module.finrank (ZMod p) (submoduleToZModSubmodule Cf) = f.1.natDegree := by
        rw [hCf_idx]; exact finrank_canonicalIrredSubcode_of_idx (ω := ω) hcop f.2 idxF
      by_cases hmatch : (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
            Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
              (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
          (Cf = canonicalIrredSubcode p F ω n f.1 none ∧
            Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none)
      · rw [componentDefect_ne_selfRecip_of_match (ω := ω) hcop C f hf_eq htop hb_either hmatch]
        have hsub_le : Cf ≤ polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1 := by
          refine (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mpr ?_
          rcases hmatch with ⟨s, hCf1, hCfstar1⟩ | ⟨hCf1, hCfstar1⟩
          · right; right
            refine ⟨dualIrredSubcodeIndex hcop f.2 (some s), hCfstar1, ?_⟩
            change Cf = _
            rw [dualIrredSubcodeIndex_involutive (ω := ω) hcop f.2 hfstar hinv s, hCf1]
          · right; right
            refine ⟨none, hCfstar1, ?_⟩
            change Cf = _
            rw [hCf1]
            have hnone_cast : (hinv ▸ dualIrredSubcodeIndex hcop hfstar none) = none :=
              irredSubcodeIndex_cast_none' hinv
            rw [hnone_cast]
        rw [inf_of_le_left hsub_le, Nat.sub_self]
      · rw [componentDefect_ne_selfRecip_of_not_match (ω := ω) hcop C f hf_eq htop hb_either hmatch]
        have hnot_le : ¬ (Cf ≤ polySympDual (ω := ω) C ⊓ componentSubmodule p F n f.1) := by
          intro hle
          have h1 := (le_polySympDual_inf_component_iff (ω := ω) hcop f.2 C).mp hle
          rcases h1 with hb | hb | ⟨idxStar, hCfstar1, hCf1⟩
          · exact hne_f hb
          · exact hne_star hb
          · cases idxStar with
            | none =>
              apply hmatch
              right
              refine ⟨?_, hCfstar1⟩
              change C ⊓ componentSubmodule p F n f.1 = _
              rw [hCf1]
              have hnone_cast : (hinv ▸ dualIrredSubcodeIndex hcop hfstar none) = none :=
                irredSubcodeIndex_cast_none' hinv
              rw [hnone_cast]
            | some sStar =>
              apply hmatch
              left
              let idx := hinv ▸ dualIrredSubcodeIndex hcop hfstar (some sStar)
              cases hidx : idx with
              | none =>
                exfalso
                have hsome : (hinv ▸ dualIrredSubcodeIndex hcop hfstar (some sStar)).isSome =
                    true := by
                  rw [irredSubcodeIndex_cast_isSome']; rfl
                change idx.isSome = true at hsome
                rw [hidx] at hsome; simp at hsome
              | some s =>
                have hCf_s : Cf = canonicalIrredSubcode p F ω n f.1 (some s) :=
                  hCf1.trans (by change canonicalIrredSubcode p F ω n f.1 idx = _; rw [hidx])
                have hdual_s : dualIrredSubcodeIndex hcop f.2 (some s) = some sStar :=
                  (dualIrredSubcodeIndex_symm_some_iff (ω := ω) hcop f.2 hfstar hinv s sStar).mp
                    hidx
                exact ⟨s, hCf_s, by rw [hdual_s]; exact hCfstar1⟩
        by_cases hlt_star : Cfstar < componentSubmodule p F n (recipIrredFactor f.1)
        · obtain ⟨idxD, hDf_idx⟩ := exists_dualComp_eq_canonical_of_lt (ω := ω) hcop C f.2
            hne_star hlt_star
          have hidx_ne : idxF ≠ idxD := by
            intro heq; apply hnot_le; rw [hCf_idx, hDf_idx, heq]
          rw [hCf_idx, hDf_idx, canonicalIrredSubcode_disjoint_of_ne (ω := ω) hcop f.2 hidx_ne,
            finrank_submoduleToZModSubmodule_bot, ← hCf_idx, hdim_Cf, Nat.sub_zero]
        · have htop_star : Cfstar = componentSubmodule p F n (recipIrredFactor f.1) :=
            eq_of_le_of_not_lt inf_le_right hlt_star
          rw [dualComp_eq_bot_of_top (ω := ω) hcop C f.2 htop_star, inf_bot_eq,
            finrank_submoduleToZModSubmodule_bot, hdim_Cf, Nat.sub_zero]

private theorem componentDefect_eq_finrank_sub {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n))
    (f : irredFactors p n) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) -
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        ((C ⊓ polySympDual (ω := ω) C) ⊓ componentSubmodule p F n f.1)) =
    componentDefect (ω := ω) hcop C f := by
  by_cases hf_eq : recipIrredFactor f.1 = f.1
  · exact componentDefect_eq_finrank_sub_of_selfRecip (ω := ω) hcop C f hf_eq
  · exact componentDefect_eq_finrank_sub_of_ne_selfRecip (ω := ω) hcop C f hf_eq

/-- **Theorem 4.8 (Eq. (4.2))**:
For any additive cyclic code `C ≤ PolyQuot F n` (`Nat.Coprime n p`),
`e(C) = ∑_{f ∈ irredFactors p n} componentDefect hcop C f`,
which sums `2|Z_α|` (`B₁`), `|Z_β|` (`B₂`), `2|Z_γ|` (`B₃`, split as `|Z_γ| + |Z_γ|`),
`4|Z_κ|` (`B₄`, split as `2|Z_κ| + 2|Z_κ|`), and `2|Z_σ|` (`B₅`, split as `|Z_σ| + |Z_σ|`). -/
theorem polyNearlySelfOrthogonalParam_eq_sum {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polyNearlySelfOrthogonalParam (ω := ω) C =
      ∑ f : irredFactors p n, componentDefect (ω := ω) hcop C f := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  have hdim_C := finrank_submodule_eq_sum_comp (ω := ω) hcop C
  have hdim_inter := finrank_submodule_eq_sum_comp (ω := ω) hcop (C ⊓ polySympDual (ω := ω) C)
  have hle_comp : ∀ f : irredFactors p n,
      Module.finrank (ZMod p) (submoduleToZModSubmodule
        ((C ⊓ polySympDual (ω := ω) C) ⊓ componentSubmodule p F n f.1)) ≤
      Module.finrank (ZMod p) (submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)) :=
    fun f ↦ Submodule.finrank_mono fun z hz ↦ ⟨hz.1.1, hz.2⟩
  rw [polyNearlySelfOrthogonalParam_def, hdim_C, hdim_inter,
    ← Finset.sum_tsub_distrib _ fun f _ ↦ hle_comp f]
  exact Finset.sum_congr rfl fun f _ ↦ componentDefect_eq_finrank_sub (ω := ω) hcop C f

/-- Any self-reciprocal irreducible factor `f ∈ irredFactors p n` (`recipIrredFactor f = f`)
either has degree `1` (corresponding to a singleton `p`-cyclotomic coset) or even degree
(lines 626–629). -/
theorem natDegree_eq_one_or_even_of_recipIrredFactor_eq {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (hf_eq : recipIrredFactor f = f) :
    f.natDegree = 1 ∨ Even f.natDegree := by
  by_cases hd1 : f.natDegree = 1
  · exact Or.inl hd1
  · right
    have hn0 : n ≠ 0 := fun h ↦ by
      subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
    have hfpos : 0 < f.natDegree := natDegree_pos_of_mem_irredFactors hf
    have hd_ge2 : 2 ≤ f.natDegree := by omega
    have hirr : Irreducible f := irreducible_of_mem_irredFactors hf
    have hmon : f.Monic := monic_of_mem_irredFactors hf
    have hf0 : f.coeff 0 ≠ 0 :=
      coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf)
    let _ : Fact (Irreducible f) := ⟨hirr⟩
    let K := AdjoinRoot f
    let α : K := AdjoinRoot.root f
    let hpb := AdjoinRoot.powerBasis hmon.ne_zero
    have hfin_K : Module.finrank (ZMod p) K = f.natDegree :=
      hpb.finrank.trans (AdjoinRoot.powerBasis_dim hmon.ne_zero)
    let _ : FiniteDimensional (ZMod p) K := hpb.finite
    let _ : Finite K := Module.finite_of_finite (ZMod p)
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    let _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    have hα_root : Polynomial.aeval α f = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    have hα_ne : α ≠ 0 := by
      intro hα0
      have hdvd_X : f ∣ X := AdjoinRoot.mk_eq_zero.mp (by simpa [α] using hα0)
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_X Polynomial.X_ne_zero
      rw [Polynomial.natDegree_X] at hdeg_le
      omega
    have hα_inv_root : Polynomial.aeval α⁻¹ f = 0 := by
      have hrev_root : Polynomial.aeval α⁻¹ (recipIrredFactor f) = 0 := by
        rw [recipIrredFactor_def, map_mul, Polynomial.aeval_C, mul_eq_zero]
        right
        have hmul_rev :
            α ^ f.natDegree * Polynomial.aeval α⁻¹ f.reverse = Polynomial.aeval α f := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
            Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
          have hdeg_rev : f.reverse.natDegree = f.natDegree :=
            (natDegree_reverse_eq_of_coeff_zero_ne_zero hf0).1
          rw [hdeg_rev]
          refine Finset.sum_bij (fun i hi ↦ f.natDegree - i)
            (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have h1 := Finset.mem_range.mp hi₁
              have h2 := Finset.mem_range.mp hi₂
              omega)
            (fun j hj ↦ ⟨f.natDegree - j,
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              Nat.sub_sub_self (by have := Finset.mem_range.mp hj; omega)⟩)
            (fun i hi ↦ ?_)
          have hle : i ≤ f.natDegree := by have := Finset.mem_range.mp hi; omega
          rw [Polynomial.coeff_reverse, Polynomial.revAt_le hle, inv_pow]
          have hpow_cancel : α ^ f.natDegree * (α ^ i)⁻¹ = α ^ (f.natDegree - i) := by
            have hi_ne : α ^ i ≠ 0 := pow_ne_zero i hα_ne
            rw [mul_inv_eq_iff_eq_mul₀ hi_ne, ← pow_add, Nat.sub_add_cancel hle]
          calc
            α ^ f.natDegree * (algebraMap (ZMod p) K (f.coeff (f.natDegree - i)) * (α ^ i)⁻¹)
                = algebraMap (ZMod p) K (f.coeff (f.natDegree - i)) *
                    (α ^ f.natDegree * (α ^ i)⁻¹) := by ring
            _ = algebraMap (ZMod p) K (f.coeff (f.natDegree - i)) * α ^ (f.natDegree - i) := by
                  rw [hpow_cancel]
        have h0 : α ^ f.natDegree * Polynomial.aeval α⁻¹ f.reverse = 0 := hmul_rev.trans hα_root
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα_ne)
      rwa [hf_eq] at hrev_root
    have hcard_K : Fintype.card K = p ^ f.natDegree := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
      rw [ZMod.card, hfin_K] at h1
      exact h1
    have hpow_pr_sum : ∀ (r : ℕ) (s : Finset ℕ) (g : ℕ → K),
        (∑ i ∈ s, g i) ^ (p ^ r) = ∑ i ∈ s, (g i) ^ (p ^ r) := by
      intro r
      induction r with
      | zero => intro s g; simp
      | succ r ih =>
        intro s g
        rw [pow_succ, pow_mul, ih, sum_pow_char]
        exact Finset.sum_congr rfl fun i _ ↦ (pow_mul (g i) (p ^ r) p).symm
    have hZMod_pow_pr : ∀ (r : ℕ) (c : ZMod p), c ^ (p ^ r) = c := by
      intro r c
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hroot_frob : ∀ m : ℕ, Polynomial.aeval (α ^ (p ^ m)) f = 0 := by
      intro m
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      have h1 : (Polynomial.aeval α f) ^ (p ^ m) = 0 := by
        rw [hα_root, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out))]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hpow_pr_sum] at h1
      convert h1 using 2 with i _
      rw [mul_pow, ← map_pow, hZMod_pow_pr, ← pow_mul, mul_comm (p ^ m) i, pow_mul]
    have hex_fixed_of_eq : ∀ {r : ℕ}, 0 < r → α ^ (p ^ r) = α → f.natDegree ≤ r := by
      intro r hr hfix
      have hall_fix : ∀ x : K, x ^ (p ^ r) = x := by
        intro x
        obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
        have hP_eval : AdjoinRoot.mk f P = Polynomial.aeval α P := by
          induction P using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
              AdjoinRoot.mk_C, AdjoinRoot.mk_X, Polynomial.aeval_C, Polynomial.aeval_X]
            rfl
        rw [hP_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hpow_pr_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, ← map_pow, hZMod_pow_pr, ← pow_mul, mul_comm i (p ^ r), pow_mul, hfix]
      let poly : K[X] := X ^ (p ^ r) - X
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun Q : K[X] ↦ Q.coeff 1) h0
        have hpr_gt1 : 1 < p ^ r := Nat.one_lt_pow hr.ne' (Nat.Prime.one_lt Fact.out)
        simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
          Polynomial.coeff_zero] at hcoeff
        rw [ite_eq_right (by omega), zero_sub] at hcoeff
        exact neg_ne_zero.mpr one_ne_zero hcoeff
      have hroots_sub : (Finset.univ : Finset K).val ≤ poly.roots := by
        rw [Multiset.le_iff_count]
        intro x
        have hx_mem : x ∈ poly.roots := by
          rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
          simp [poly, hall_fix x]
        have hc1 : Multiset.count x (Finset.univ : Finset K).val = 1 :=
          Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ x)
        rw [hc1]
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hx_mem)
      have h1_le : 1 ≤ p ^ r := Nat.one_le_pow r p (Nat.Prime.pos Fact.out)
      have hcard_le : Fintype.card K ≤ p ^ r := by
        calc
          Fintype.card K = Multiset.card (Finset.univ : Finset K).val := rfl
          _ ≤ Multiset.card poly.roots := Multiset.card_le_card hroots_sub
          _ ≤ poly.natDegree := Polynomial.card_roots' poly
          _ ≤ p ^ r := by
            dsimp only [poly]
            compute_degree!
      rw [hcard_K] at hcard_le
      exact (Nat.pow_le_pow_iff_right (Nat.Prime.one_lt Fact.out)).mp hcard_le
    have hinj_frob : Set.InjOn (fun m : ℕ ↦ α ^ (p ^ m)) (Finset.range f.natDegree) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
      wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
      · exact (this hm₂ hm₁ heq.symm (le_of_not_ge hle)).symm
      by_cases hlt : m₁ < m₂
      · exfalso
        have hfix_d : α ^ (p ^ f.natDegree) = α := by
          have h1 := FiniteField.pow_card α
          rwa [hcard_K] at h1
        have hshift := congrArg (fun x : K ↦ x ^ (p ^ (f.natDegree - m₂))) heq
        dsimp only at hshift
        rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add,
          Nat.add_sub_cancel' hm₂.le, hfix_d] at hshift
        have hdeg_le := hex_fixed_of_eq (r := m₁ + (f.natDegree - m₂)) (by omega) hshift
        omega
      · omega
    let S_roots : Finset K := (Finset.range f.natDegree).image (fun m : ℕ ↦ α ^ (p ^ m))
    have hS_card : S_roots.card = f.natDegree := by
      rw [Finset.card_image_of_injOn hinj_frob, Finset.card_range]
    let fK : K[X] := f.map (algebraMap (ZMod p) K)
    have hfK_ne : fK ≠ 0 := Polynomial.map_ne_zero hirr.ne_zero
    have hS_sub : S_roots.val ≤ fK.roots := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ S_roots
      · dsimp only [S_roots] at hx
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
        have hmem : α ^ (p ^ m) ∈ fK.roots := by
          rw [Polynomial.mem_roots hfK_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
          exact hroot_frob m
        have hc1 : Multiset.count (α ^ (p ^ m)) S_roots.val = 1 :=
          Multiset.count_eq_one_of_mem S_roots.nodup hx
        rw [hc1]
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
      · have hc0 : Multiset.count x S_roots.val = 0 := Multiset.count_eq_zero.mpr hx
        rw [hc0]
        exact Nat.zero_le _
    have hroots_eq : fK.roots = S_roots.val := by
      refine (Multiset.eq_of_le_of_card_le hS_sub ?_).symm
      have hcard_roots : Multiset.card fK.roots ≤ f.natDegree := by
        have h1 := Polynomial.card_roots' fK
        rwa [Polynomial.natDegree_map] at h1
      rw [Finset.card_val, hS_card]
      exact hcard_roots
    have hα_inv_mem : α⁻¹ ∈ S_roots := by
      have hmem : α⁻¹ ∈ fK.roots := by
        rw [Polynomial.mem_roots hfK_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hα_inv_root
      rw [hroots_eq] at hmem
      exact hmem
    dsimp only [S_roots] at hα_inv_mem
    obtain ⟨m, hm_range, hm_eq⟩ := Finset.mem_image.mp hα_inv_mem
    have hm_lt : m < f.natDegree := Finset.mem_range.mp hm_range
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_zero : m = 0 := by omega
      subst hm_zero
      simp only [pow_zero, pow_one] at hm_eq
      have hα2 : α ^ 2 = 1 := by
        calc
          α ^ 2 = α * α := sq α
          _ = α * α⁻¹ := congrArg (α * ·) hm_eq
          _ = 1 := mul_inv_cancel₀ hα_ne
      have hdvd_x2 : f ∣ X ^ 2 - 1 := by
        rw [← AdjoinRoot.mk_eq_zero]
        simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]
        exact hα2
      have hfactor : (X ^ 2 - 1 : (ZMod p)[X]) = (X - 1) * (X + 1) := by ring
      rw [hfactor] at hdvd_x2
      rcases hirr.prime.dvd_or_dvd hdvd_x2 with hd1' | hd2'
      · have hxm1 : (X - 1 : (ZMod p)[X]) = X - Polynomial.C 1 := by simp
        rw [hxm1] at hd1'
        have := Polynomial.natDegree_le_of_dvd hd1' (Polynomial.X_sub_C_ne_zero 1)
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have hxp1 : (X + 1 : (ZMod p)[X]) = X - Polynomial.C (-1) := by simp [sub_eq_add_neg]
        rw [hxp1] at hd2'
        have := Polynomial.natDegree_le_of_dvd hd2' (Polynomial.X_sub_C_ne_zero (-1))
        rw [Polynomial.natDegree_X_sub_C] at this; omega
    have hfix_2m : α ^ (p ^ (2 * m)) = α := by
      calc
        α ^ (p ^ (2 * m)) = (α ^ (p ^ m)) ^ (p ^ m) := by
          rw [two_mul, pow_add, pow_mul]
        _ = (α⁻¹) ^ (p ^ m) := by rw [hm_eq]
        _ = (α ^ (p ^ m))⁻¹ := inv_pow α (p ^ m)
        _ = (α⁻¹)⁻¹ := by rw [hm_eq]
        _ = α := inv_inv α
    have hfix_d : α ^ (p ^ f.natDegree) = α := by
      have h1 := FiniteField.pow_card α
      rwa [hcard_K] at h1
    let q := (2 * m) % f.natDegree
    have hfix_q : α ^ (p ^ q) = α := by
      have hdiv : f.natDegree * (2 * m / f.natDegree) + q = 2 * m :=
        Nat.div_add_mod (2 * m) f.natDegree
      have h1 : α ^ (p ^ (2 * m)) = α ^ (p ^ q) := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
        have hiter_mul : ∀ k : ℕ, α ^ (p ^ (f.natDegree * k)) = α := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [mul_add, mul_one, pow_add, pow_mul, ih, hfix_d]
        rw [hiter_mul]
      rw [← h1, hfix_2m]
    have hq_zero : q = 0 := by
      by_contra hq_ne
      have hdeg_le := hex_fixed_of_eq (r := q) (Nat.pos_of_ne_zero hq_ne) hfix_q
      have hq_lt : q < f.natDegree := Nat.mod_lt _ hfpos
      omega
    have hdvd_2m : f.natDegree ∣ 2 * m := Nat.dvd_of_mod_eq_zero hq_zero
    rcases hdvd_2m with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    subst hk1
    exact ⟨m, by omega⟩

private theorem componentDefect_congr_of_eq {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F}
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) (f₁ f₂ : irredFactors p n) (h : f₁.1 = f₂.1) :
    componentDefect (ω := ω) hcop C f₁ = componentDefect (ω := ω) hcop C f₂ := by
  have heq : f₁ = f₂ := Subtype.ext h
  subst heq
  rfl

private theorem canonicalIrredSubcode_none_congr {p n : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}
    {g₁ g₂ : (ZMod p)[X]} (hg : g₁ = g₂) :
    canonicalIrredSubcode p F ω n g₁ none = canonicalIrredSubcode p F ω n g₂ none := by
  subst hg; rfl

/-- Symmetry of `componentDefect` under the reciprocal irreducible factor involution `f ↦ f*`:
`componentDefect hcop C f* = componentDefect hcop C f`. -/
theorem componentDefect_recipIrredFactor {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) (f : irredFactors p n) :
    componentDefect (ω := ω) hcop C
      ⟨recipIrredFactor f.1, recipIrredFactor_mem_irredFactors hcop f.2⟩ =
      componentDefect (ω := ω) hcop C f := by
  classical
  have hn0 : n ≠ 0 := NeZero.ne n
  have hf0 : f.1.coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop f.2)
  have hdeg_star : (recipIrredFactor f.1).natDegree = f.1.natDegree :=
    recipIrredFactor_natDegree hf0
  have hinv := recipIrredFactor_involutive_of_mem hcop f.2
  have hfstar := recipIrredFactor_mem_irredFactors hcop f.2
  by_cases hf_eq : recipIrredFactor f.1 = f.1
  · exact componentDefect_congr_of_eq (ω := ω) hcop C _ f hf_eq
  · have hfstar_ne : recipIrredFactor (recipIrredFactor f.1) ≠ recipIrredFactor f.1 := by
      rw [hinv]; exact Ne.symm hf_eq
    rw [componentDefect_def, componentDefect_def]
    dsimp only
    rw [ite_eq_right hfstar_ne, ite_eq_right hf_eq]
    let Cf := C ⊓ componentSubmodule p F n f.1
    let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f.1)
    have hcomp_inv : componentSubmodule p F n (recipIrredFactor (recipIrredFactor f.1)) =
        componentSubmodule p F n f.1 := by rw [hinv]
    have hcan_dual : ∀ s : {A : (ZMod p)[X] // A.natDegree < (recipIrredFactor f.1).natDegree},
        canonicalIrredSubcode p F ω n (recipIrredFactor (recipIrredFactor f.1))
          (dualIrredSubcodeIndex hcop hfstar (some s)) =
        canonicalIrredSubcode p F ω n f.1 (hinv ▸ dualIrredSubcodeIndex hcop hfstar (some s)) :=
      fun s ↦ (canonicalIrredSubcode_cast_idx F ω hinv _).symm
    simp only [hcomp_inv, hcan_dual, canonicalIrredSubcode_none_congr hinv]
    change (if Cfstar = componentSubmodule p F n (recipIrredFactor f.1) then
        if Cf = ⊥ then 0
        else if Cf = componentSubmodule p F n f.1 then 2 * (recipIrredFactor f.1).natDegree
        else (recipIrredFactor f.1).natDegree
      else if Cfstar = ⊥ ∨ Cf = ⊥ then 0
      else if (∃ s : {A : (ZMod p)[X] // A.natDegree < (recipIrredFactor f.1).natDegree},
          Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) (some s) ∧
            Cf = canonicalIrredSubcode p F ω n f.1
              (hinv ▸ dualIrredSubcodeIndex hcop hfstar (some s))) ∨
          (Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none ∧
            Cf = canonicalIrredSubcode p F ω n f.1 none) then 0
      else (recipIrredFactor f.1).natDegree) =
      (if Cf = componentSubmodule p F n f.1 then
        if Cfstar = ⊥ then 0
        else if Cfstar = componentSubmodule p F n (recipIrredFactor f.1) then 2 * f.1.natDegree
        else f.1.natDegree
      else if Cf = ⊥ ∨ Cfstar = ⊥ then 0
      else if (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
          Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
            Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
              (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
          (Cf = canonicalIrredSubcode p F ω n f.1 none ∧
            Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none) then 0
      else f.1.natDegree)
    by_cases htop_f : Cf = componentSubmodule p F n f.1
    · conv_rhs => rw [ite_eq_left htop_f]
      have hne_f : Cf ≠ ⊥ := by
        rw [htop_f]; exact componentSubmodule_ne_bot_of_mem (ω := ω) hcop f.2
      by_cases htop_s : Cfstar = componentSubmodule p F n (recipIrredFactor f.1)
      · conv_lhs => rw [ite_eq_left htop_s, ite_eq_right hne_f, ite_eq_left htop_f]
        have hne_s : Cfstar ≠ ⊥ := by
          rw [htop_s]; exact componentSubmodule_ne_bot_of_mem (ω := ω) hcop hfstar
        conv_rhs => rw [ite_eq_right hne_s, ite_eq_left htop_s]
        rw [hdeg_star]
      · conv_lhs => rw [ite_eq_right htop_s]
        by_cases hbot_s : Cfstar = ⊥
        · conv_lhs => rw [ite_eq_left (Or.inl hbot_s)]
          conv_rhs => rw [ite_eq_left hbot_s]
        · conv_lhs =>
            rw [ite_eq_right (not_or.mpr ⟨hbot_s, hne_f⟩), ite_eq_right (fun h ↦ by
              rcases h with ⟨s, _, hCf_sub⟩ | ⟨_, hCf_sub⟩
              · exact (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 _).1.ne
                  (hCf_sub.symm.trans htop_f)
              · exact (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 none).1.ne
                  (hCf_sub.symm.trans htop_f))]
          conv_rhs => rw [ite_eq_right hbot_s, ite_eq_right htop_s]
          exact hdeg_star
    · conv_rhs => rw [ite_eq_right htop_f]
      by_cases htop_s : Cfstar = componentSubmodule p F n (recipIrredFactor f.1)
      · conv_lhs => rw [ite_eq_left htop_s]
        have hne_s : Cfstar ≠ ⊥ := by
          rw [htop_s]; exact componentSubmodule_ne_bot_of_mem (ω := ω) hcop hfstar
        by_cases hbot_f : Cf = ⊥
        · conv_lhs => rw [ite_eq_left hbot_f]
          conv_rhs => rw [ite_eq_left (Or.inl hbot_f)]
        · conv_lhs => rw [ite_eq_right hbot_f, ite_eq_right htop_f]
          conv_rhs =>
            rw [ite_eq_right (not_or.mpr ⟨hbot_f, hne_s⟩), ite_eq_right (fun h ↦ by
              rcases h with ⟨s, _, hCfstar_sub⟩ | ⟨_, hCfstar_sub⟩
              · exact (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hfstar _).1.ne
                  (hCfstar_sub.symm.trans htop_s)
              · exact (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hfstar none).1.ne
                  (hCfstar_sub.symm.trans htop_s))]
          exact hdeg_star
      · conv_lhs => rw [ite_eq_right htop_s]
        by_cases hb : Cf = ⊥ ∨ Cfstar = ⊥
        · have hb' : Cfstar = ⊥ ∨ Cf = ⊥ := hb.symm
          conv_lhs => rw [ite_eq_left hb']
          conv_rhs => rw [ite_eq_left hb]
        · have hb' : ¬ (Cfstar = ⊥ ∨ Cf = ⊥) := fun h ↦ hb h.symm
          conv_lhs => rw [ite_eq_right hb']
          conv_rhs => rw [ite_eq_right hb]
          have hequiv :
              ((∃ s : {A : (ZMod p)[X] // A.natDegree < (recipIrredFactor f.1).natDegree},
                Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) (some s) ∧
                  Cf = canonicalIrredSubcode p F ω n f.1
                    (hinv ▸ dualIrredSubcodeIndex hcop hfstar (some s))) ∨
                (Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none ∧
                  Cf = canonicalIrredSubcode p F ω n f.1 none)) ↔
              ((∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
                Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
                  Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
                    (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
                (Cf = canonicalIrredSubcode p F ω n f.1 none ∧
                  Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none)) := by
            constructor
            · rintro (⟨sStar, h1, h2⟩ | ⟨h1, h2⟩)
              · left
                let idx := hinv ▸ dualIrredSubcodeIndex hcop hfstar (some sStar)
                cases hidx : idx with
                | none =>
                  exfalso
                  have hsome : (hinv ▸ dualIrredSubcodeIndex hcop hfstar (some sStar)).isSome =
                      true := by
                    rw [irredSubcodeIndex_cast_isSome']; rfl
                  change idx.isSome = true at hsome
                  rw [hidx] at hsome; simp at hsome
                | some s =>
                  have hCf_s : Cf = canonicalIrredSubcode p F ω n f.1 (some s) :=
                    h2.trans (by change canonicalIrredSubcode p F ω n f.1 idx = _; rw [hidx])
                  have hdual_s := (dualIrredSubcodeIndex_symm_some_iff
                    (ω := ω) hcop f.2 hfstar hinv s sStar).mp hidx
                  exact ⟨s, hCf_s, by rw [hdual_s]; exact h1⟩
              · exact Or.inr ⟨h2, h1⟩
            · rintro (⟨s, h1, h2⟩ | ⟨h1, h2⟩)
              · left
                let idxStar := dualIrredSubcodeIndex hcop f.2 (some s)
                cases hidx : idxStar with
                | none =>
                  exfalso
                  have hsome : (dualIrredSubcodeIndex hcop f.2 (some s)).isSome = true := rfl
                  change idxStar.isSome = true at hsome
                  rw [hidx] at hsome; simp at hsome
                | some sStar =>
                  have hCfstar_s : Cfstar =
                      canonicalIrredSubcode p F ω n (recipIrredFactor f.1) (some sStar) :=
                    h2.trans (by
                      change canonicalIrredSubcode p F ω n (recipIrredFactor f.1) idxStar = _
                      rw [hidx])
                  have hdual_sStar := (dualIrredSubcodeIndex_symm_some_iff
                    (ω := ω) hcop f.2 hfstar hinv s sStar).mpr hidx
                  exact ⟨sStar, hCfstar_s, by rw [hdual_sStar]; exact h1⟩
              · exact Or.inr ⟨h2, h1⟩
          by_cases hcond : (∃ s : {A : (ZMod p)[X] // A.natDegree < f.1.natDegree},
              Cf = canonicalIrredSubcode p F ω n f.1 (some s) ∧
                Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1)
                  (dualIrredSubcodeIndex hcop f.2 (some s))) ∨
              (Cf = canonicalIrredSubcode p F ω n f.1 none ∧
                Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f.1) none)
          · conv_lhs => rw [ite_eq_left (hequiv.mpr hcond)]
            conv_rhs => rw [ite_eq_left hcond]
          · conv_lhs => rw [ite_eq_right (fun h ↦ hcond (hequiv.mp h))]
            conv_rhs => rw [ite_eq_right hcond]
            exact hdeg_star

/-- Any sum of an involution-invariant weight over a finite set on which the involution has no
fixed points is even. -/
theorem even_sum_of_fixedPointFree_invol {α : Type*}
    (S : Finset α) (star : α → α) (hmem : ∀ x ∈ S, star x ∈ S)
    (hinv : ∀ x ∈ S, star (star x) = x) (hne : ∀ x ∈ S, star x ≠ x)
    (w : α → ℕ) (hw : ∀ x ∈ S, w (star x) = w x) :
    Even (∑ x ∈ S, w x) := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ x < star x)]
  have hbij : ∑ x ∈ S.filter (fun x ↦ ¬x < star x), w x =
      ∑ x ∈ S.filter (fun x ↦ x < star x), w x := by
    refine Finset.sum_bij (fun x _ ↦ star x) ?_ ?_ ?_
      (fun x hx ↦ (hw x (Finset.mem_filter.mp hx).1).symm)
    · intro x hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hinv x hx.1]; exact lt_of_le_of_ne (not_lt.mp hx.2) (hne x hx.1)⟩
    · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_filter] at hx₁ hx₂
      rw [← hinv x₁ hx₁.1, ← hinv x₂ hx₂.1, heq]
    · intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨star y, Finset.mem_filter.mpr ⟨hmem y hy.1,
        by rw [hinv y hy.1]; exact not_lt_of_gt hy.2⟩, hinv y hy.1⟩
  rw [hbij, ← two_mul]; exact even_two_mul _

/-- **Evenness of `e(C)` (lines 626–629)**: For every additive cyclic code `C ≤ PolyQuot F n`
(`Nat.Coprime n p`), the nearly self-orthogonality parameter `e(C)` is an even integer. -/
theorem even_polyNearlySelfOrthogonalParam {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    Even (polyNearlySelfOrthogonalParam (ω := ω) C) := by
  classical
  rw [polyNearlySelfOrthogonalParam_eq_sum (ω := ω) hcop C,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : irredFactors p n ↦ recipIrredFactor f.1 = f.1)]
  refine Even.add ?_ ?_
  · refine Finset.even_sum _ fun g hg ↦ ?_
    rw [Finset.mem_filter] at hg
    have hg_eq : recipIrredFactor g.1 = g.1 := hg.2
    rw [componentDefect_def, ite_eq_left hg_eq]
    split_ifs with htop hbot hex
    · exact even_two_mul _
    · exact Even.zero
    · exact Even.zero
    · rcases natDegree_eq_one_or_even_of_recipIrredFactor_eq hcop g.2 hg_eq with hd1 | hev
      · exfalso
        have hne_bot : C ⊓ componentSubmodule p F n g.1 ≠ ⊥ := fun hb ↦ hbot (Or.inl hb)
        have hlt : C ⊓ componentSubmodule p F n g.1 < componentSubmodule p F n g.1 :=
          lt_of_le_of_ne inf_le_right htop
        obtain ⟨idx, hidx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop g.2 hlt hne_bot
        cases idx with
        | none => exact hbot (Or.inr hidx)
        | some s =>
          exact hex ⟨s, hidx, dualIrredSubcodeIndex_map_val_eq_self_of_deg_one hcop g.2 hg_eq hd1 s⟩
      · exact hev
  · refine even_sum_of_fixedPointFree_invol
      (Finset.univ.filter fun f : irredFactors p n ↦ ¬recipIrredFactor f.1 = f.1)
      (fun f ↦ ⟨recipIrredFactor f.1, recipIrredFactor_mem_irredFactors hcop f.2⟩) ?_ ?_ ?_
      (componentDefect (ω := ω) hcop C)
      (fun f _ ↦ componentDefect_recipIrredFactor (ω := ω) hcop C f)
    · intro f hf; rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, fun h ↦ hf.2 ?_⟩
      have h1 : recipIrredFactor (recipIrredFactor f.1) = recipIrredFactor f.1 := h
      rw [recipIrredFactor_involutive_of_mem hcop f.2] at h1; exact h1.symm
    · intro f _; exact Subtype.ext (recipIrredFactor_involutive_of_mem hcop f.2)
    · intro f hf; rw [Finset.mem_filter] at hf; exact fun h ↦ hf.2 (congrArg Subtype.val h)

end NearlySelfOrthogonalParameter

end Papers.arxiv_2301_00753

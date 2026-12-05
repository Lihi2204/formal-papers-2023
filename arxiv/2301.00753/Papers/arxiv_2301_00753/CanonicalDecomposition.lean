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

public import Papers.arxiv_2301_00753.IrredComponentStructure
public import Papers.arxiv_2301_00753.SymplecticCodes

import Mathlib.RingTheory.Polynomial.Content

/-!
# Canonical Decomposition and Minimum Distance Bounds (Section 3.1–3.2)

Formalization of Remark `\label{R: the gen}`, Theorem 3.5,
Proposition 3.6, Remark `\label{R: gen form}`, Theorem 3.7,
and Corollaries 3.8 and 3.9 of Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **Component decomposition (`isInternal_component_inf`, Theorem 3.5(i))**:
   Every additive cyclic code `C ≤ PolyQuot F n` decomposes as the internal direct sum
   `⨁ f ∈ irredFactors p n, (C ⊓ componentSubmodule p F n f)`.
2. **Canonical generator polynomials (`ComponentGenTriple`, `canonicalGenTriple`,
   Remark `\label{R: the gen}`, Theorem 3.5(ii)–(iii), Remark `\label{R: gen form}`)**:
   Unique canonical generator polynomials `(g, k, h)` over `(ZMod p)[X]` such that
   `C = fpSpan (g + ω * k) ⊔ fpSpan (ω * h)` and
   `finrank_{ZMod p} C = ∑ f, deg f * numNonzeroGens_f`.
3. **Irreducible additive cyclic codes (Proposition 3.6)**:
   Characterization of irreducible additive cyclic codes as single-generator subcodes inside a
   single component `N_f`, with total count `∑ f ∈ irredFactors p n, (p ^ f.natDegree + 1)`.
4. **Linear cyclic minimum distance lower bounds (Theorem 3.7 `\label{distance bound 1}`,
   Corollaries 3.8 and 3.9)**:
   Lower bound `min {d(D_3), d(D_4), max {d(D_1), d(D_2)}} ≤ d(C)` in terms of four linear
   cyclic codes `D_1, D_2, D_3, D_4` over `ZMod p`, together with its specializations to
   single-generator codes (`h = 0`, Corollary 3.8) and `k = 0` codes (Corollary 3.9).

## Formalization Notes

* Proposition 3.6 (line 327 of `AdditiveCyclicCodes_Dastbasteh-Shivji.tex`) states
  `∑_{i=1}^s (2^{deg f_i} + 1)` for the number of irreducible additive cyclic codes over
  `𝔽_{p^2}`; for a general prime `p`, the exact count is `∑_{i=1}^s (p^{deg f_i} + 1)`
  (`card_irreducibleAdditiveCyclicCodes`).
-/

@[expose] public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section CanonicalDecomposition

private theorem mem_fpSpan_iff' {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {x y : PolyQuot F n} :
    y ∈ fpSpan (p := p) x ↔ ∃ Q : (ZMod p)[X], Q • x = y :=
  Submodule.mem_span_singleton

/-- **Theorem 3.5(i)**: Every additive cyclic code `C ≤ PolyQuot F n`
decomposes as the internal direct sum `⨁ f ∈ irredFactors p n, (C ⊓ componentSubmodule p F n f)`. -/
theorem iSupIndep_component_inf {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    (F : Type*) [Field F] [Algebra (ZMod p) F] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    iSupIndep (fun f : irredFactors p n ↦ C ⊓ componentSubmodule p F n f.1) ∧
      (⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1) = C := by
  have hintN := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (isInternal_componentSubmodule hcop F)
  have hindep : iSupIndep (fun f : irredFactors p n ↦ C ⊓ componentSubmodule p F n f.1) :=
    hintN.1.mono fun _ ↦ inf_le_right
  have hex_bezout : ∀ f ∈ irredFactors p n,
      ∃ u v : (ZMod p)[X], u * f + v * (∏ g ∈ (irredFactors p n).erase f, g) = 1 := by
    intro f hf
    exact IsCoprime.prod_right fun g hg ↦
      pairwise_isCoprime_irredFactors hf (Finset.mem_of_mem_erase hg)
        (Finset.ne_of_mem_erase hg).symm
  choose u v huv using hex_bezout
  let e : ∀ f ∈ irredFactors p n, (ZMod p)[X] :=
    fun f hf ↦ v f hf * ∏ g ∈ (irredFactors p n).erase f, g
  have hprod_eq : ∏ f ∈ irredFactors p n, f = X ^ n - 1 := prod_irredFactors hcop
  have hann : ∀ x : PolyQuot F n, (X ^ n - 1 : (ZMod p)[X]) • x = 0 := by
    intro x
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (((X ^ n - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F)) * Q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hmap : (X ^ n - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F) = X ^ n - 1 := by simp
    rw [hmap]
    exact dvd_mul_right _ Q
  have hdvd_sum : (X ^ n - 1 : (ZMod p)[X]) ∣
      (1 - ∑ f ∈ (irredFactors p n).attach, e f.1 f.2) := by
    rw [← hprod_eq]
    refine Finset.prod_dvd_of_coprime pairwise_isCoprime_irredFactors fun k hk ↦ ?_
    have hsplit : ∑ f ∈ (irredFactors p n).attach, e f.1 f.2 =
        e k hk + ∑ f ∈ (irredFactors p n).attach.erase ⟨k, hk⟩, e f.1 f.2 :=
      (Finset.add_sum_erase _ (fun f ↦ e f.1 f.2) (Finset.mem_attach _ ⟨k, hk⟩)).symm
    rw [hsplit, ← sub_sub]
    refine dvd_sub ?_ (Finset.dvd_sum fun f hf ↦ ?_)
    · have h1ek : 1 - e k hk = u k hk * k := sub_eq_of_eq_add (huv k hk).symm
      rw [h1ek]
      exact dvd_mul_left k (u k hk)
    · have hne : f.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hf (Subtype.ext h)
      dsimp only [e]
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hk⟩)) _
  have hsup_eq : (⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1) = C := by
    apply le_antisymm
    · exact iSup_le fun _ ↦ inf_le_left
    · intro x hx
      rcases hdvd_sum with ⟨c, hc⟩
      have hx_eq : x = ∑ f ∈ (irredFactors p n).attach, e f.1 f.2 • x := by
        have h0 : (1 - ∑ f ∈ (irredFactors p n).attach, e f.1 f.2) • x = 0 := by
          rw [hc, mul_comm, mul_smul, hann x, smul_zero]
        rw [sub_smul, one_smul, sub_eq_zero, Finset.sum_smul] at h0
        exact h0
      rw [hx_eq]
      refine Submodule.sum_mem _ fun f _ ↦ ?_
      have hmem_f : e f.1 f.2 • x ∈ C ⊓ componentSubmodule p F n f.1 := by
        refine ⟨C.smul_mem _ hx, ?_⟩
        rw [SetLike.mem_coe, mem_componentSubmodule_iff_smul_eq_zero hcop f.2, ← mul_smul]
        have hdvd_f : (X ^ n - 1 : (ZMod p)[X]) ∣ (f.1 * e f.1 f.2) := by
          rw [← hprod_eq]
          dsimp only [e]
          have hmul : f.1 * ∏ g ∈ (irredFactors p n).erase f.1, g = ∏ g ∈ irredFactors p n, g :=
            Finset.mul_prod_erase (irredFactors p n) id f.2
          rw [← mul_assoc, mul_comm f.1 (v f.1 f.2), mul_assoc, hmul]
          exact dvd_mul_left _ _
        rcases hdvd_f with ⟨d, hd⟩
        rw [hd, mul_comm, mul_smul, hann x, smul_zero]
      exact Submodule.mem_iSup_of_mem f hmem_f
  exact ⟨hindep, hsup_eq⟩

/-- **Theorem 3.5(i) (`\label{decomposition}` — internal direct sum)**:
`DirectSum.IsInternal` form inside `C`. -/
theorem isInternal_component_inf {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    (F : Type*) [Field F] [Algebra (ZMod p) F] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    DirectSum.IsInternal (fun f : irredFactors p n ↦
      (C ⊓ componentSubmodule p F n f.1).comap C.subtype) := by
  have hint := iSupIndep_component_inf hcop F C
  have hindep := iSupIndep_def.mp hint.1
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    ext ⟨x, hxC⟩
    have h0 := Submodule.ext_iff.mp (disjoint_iff.mp (hindep i)) x
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_bot] at h0 ⊢
    refine ⟨fun ⟨hxi, hxsup⟩ ↦ Subtype.ext (h0.mp ⟨hxi, ?_⟩), fun hx ↦ ?_⟩
    · have hle : (⨆ (j : irredFactors p n) (_ : j ≠ i),
          (C ⊓ componentSubmodule p F n j.1).comap C.subtype) ≤
          (⨆ (j : irredFactors p n) (_ : j ≠ i),
            C ⊓ componentSubmodule p F n j.1).comap C.subtype :=
        iSup_le fun j ↦ iSup_le fun hji z hz ↦
          Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hz)
      exact hle hxsup
    · have hx0 : x = 0 := congrArg Subtype.val hx
      subst hx0
      exact ⟨⟨zero_mem _, zero_mem _⟩, zero_mem _⟩
  · rw [eq_top_iff]
    rintro ⟨x, hxC⟩ _
    have hxsup : x ∈ ⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1 := by
      rw [hint.2]; exact hxC
    induction hxsup using Submodule.iSup_induction' with
    | mem f y hy =>
      exact Submodule.mem_iSup_of_mem f (hy : (⟨y, hy.1⟩ : C) ∈
        (C ⊓ componentSubmodule p F n f.1).comap C.subtype)
    | zero => exact zero_mem _
    | add y z hy hz ihy ihz =>
      have hyC : y ∈ C := by
        have : y ∈ ⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1 := hy
        rw [hint.2] at this; exact this
      have hzC : z ∈ C := by
        have : z ∈ ⨆ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1 := hz
        rw [hint.2] at this; exact this
      exact (⨆ f : irredFactors p n,
        (C ⊓ componentSubmodule p F n f.1).comap C.subtype).add_mem
        (ihy hyC trivial) (ihz hzC trivial)

/-- **Remark**: Canonical component generator triple `(g_f, k_f, h_f)` over
`(ZMod p)[X]` for a `(ZMod p)[X]`-submodule `C_f ≤ N_f`:
- `C_f = ⊥`: `(0, 0, 0)`;
- `C_f = ⟨ω * u_f⟩`: `(0, u_f, 0)`;
- `C_f = ⟨(A + ω) * u_f⟩`: `(u_f, A * u_f, 0)`;
- `C_f = N_f`: `(u_f, 0, u_f)`. -/
structure ComponentGenTriple (p : ℕ) [Fact p.Prime] where
  /-- First generator polynomial `g` over `𝔽_p`. -/
  g : (ZMod p)[X]
  /-- Second generator polynomial `k` over `𝔽_p`. -/
  k : (ZMod p)[X]
  /-- Third generator polynomial `h` over `𝔽_p`. -/
  h : (ZMod p)[X]

/-- The `(ZMod p)[X]`-submodule of `PolyQuot F n` generated by `g + ω * k` and `ω * h`. -/
noncomputable def polyTripleCode {p : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (n : ℕ) (t : ComponentGenTriple p) :
    Submodule (ZMod p)[X] (PolyQuot F n) :=
  fpSpan (p := p)
      (mkPolyQuot n (t.g.map (algebraMap (ZMod p) F) +
        Polynomial.C ω * t.k.map (algebraMap (ZMod p) F))) ⊔
    fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω * t.h.map (algebraMap (ZMod p) F)))

theorem polyTripleCode_def {p : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (n : ℕ) (t : ComponentGenTriple p) :
    polyTripleCode F ω n t =
      fpSpan (p := p)
          (mkPolyQuot n (t.g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * t.k.map (algebraMap (ZMod p) F))) ⊔
        fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω * t.h.map (algebraMap (ZMod p) F))) := rfl

/-- Number of nonzero generators among `{g + ω * k, ω * h}` (`0`, `1`, or `2`). -/
noncomputable def ComponentGenTriple.numNonzeroGens {p : ℕ} [Fact p.Prime]
    (t : ComponentGenTriple p) : ℕ :=
  (if t.g = 0 ∧ t.k = 0 then 0 else 1) + (if t.h = 0 then 0 else 1)

/-- Canonical generator triple `(g_f, k_f, h_f)` of a `(ZMod p)[X]`-submodule `C_f ≤ N_f`. -/
noncomputable def componentGenTriple {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (Cf : Submodule (ZMod p)[X] (PolyQuot F n)) : ComponentGenTriple p := by
  classical
  exact if hbot : Cf = ⊥ then ⟨0, 0, 0⟩
  else if htop : Cf < componentSubmodule p F n f then
    match Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot) with
    | none => ⟨0, cofactor n f, 0⟩
    | some A => ⟨cofactor n f, A.1 * cofactor n f, 0⟩
  else ⟨cofactor n f, 0, cofactor n f⟩

theorem componentGenTriple_def {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (Cf : Submodule (ZMod p)[X] (PolyQuot F n)) :
    componentGenTriple (ω := ω) hcop hf Cf =
      by
        classical
        exact if hbot : Cf = ⊥ then ⟨0, 0, 0⟩
        else if htop : Cf < componentSubmodule p F n f then
          match Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot) with
          | none => ⟨0, cofactor n f, 0⟩
          | some A => ⟨cofactor n f, A.1 * cofactor n f, 0⟩
        else ⟨cofactor n f, 0, cofactor n f⟩ := rfl

theorem polyTripleCode_componentGenTriple {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {Cf : Submodule (ZMod p)[X] (PolyQuot F n)} (hCf : Cf ≤ componentSubmodule p F n f) :
    polyTripleCode F ω n (componentGenTriple (ω := ω) hcop hf Cf) = Cf := by
  classical
  dsimp only [componentGenTriple]
  split_ifs with hbot htop
  · subst hbot
    apply le_antisymm
    · refine sup_le ?_ ?_ <;>
      · intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
        simp [mkPolyQuot_apply]
    · exact bot_le
  · generalize hidx : Classical.choose
      (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot) = idx
    have hCf_eq : Cf = canonicalIrredSubcode p F ω n f idx := by
      rw [← hidx]
      exact Classical.choose_spec (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot)
    cases idx with
    | none =>
      rw [hCf_eq, polyTripleCode_def, canonicalIrredSubcode_def, canonicalIrredGenElem_def,
        componentGen_def]
      have h2 : fpSpan (p := p)
          (mkPolyQuot n (Polynomial.C ω * (0 : (ZMod p)[X]).map (algebraMap (ZMod p) F))) = ⊥ := by
        rw [eq_bot_iff]
        intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
        simp [mkPolyQuot_apply]
      rw [h2, sup_bot_eq]
      congr 1
      simp [mkPolyQuot_apply]
    | some A =>
      rw [hCf_eq, polyTripleCode_def, canonicalIrredSubcode_def, canonicalIrredGenElem_def,
        componentGen_def]
      have h2 : fpSpan (p := p)
          (mkPolyQuot n (Polynomial.C ω * (0 : (ZMod p)[X]).map (algebraMap (ZMod p) F))) = ⊥ := by
        rw [eq_bot_iff]
        intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
        simp [mkPolyQuot_apply]
      rw [h2, sup_bot_eq]
      congr 1
      simp only [zmodPoly_smul_def, mkPolyQuot_apply, ← map_mul, ← map_add]
      apply congrArg (Ideal.Quotient.mk _)
      simp only [Polynomial.map_mul]
      ring
  · have hCf_eq : Cf = componentSubmodule p F n f := eq_of_le_of_not_lt hCf htop
    rw [hCf_eq, componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf,
      polyTripleCode_def, componentGen_def]
    congr 1
    · congr 1; simp [mkPolyQuot_apply]

theorem finrank_component_eq_natDegree_mul_numNonzeroGens {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {Cf : Submodule (ZMod p)[X] (PolyQuot F n)} (hCf : Cf ≤ componentSubmodule p F n f) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule Cf) =
      f.natDegree * (componentGenTriple (ω := ω) hcop hf Cf).numNonzeroGens := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  have hcof_ne : cofactor n f ≠ 0 := by
    intro h0
    have hmul := mul_cofactor_eq hcop hf
    rw [h0, mul_zero] at hmul
    have hn0 : n ≠ 0 := fun h ↦ by
      subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
    exact (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero hmul.symm
  dsimp only [componentGenTriple]
  split_ifs with hbot htop
  · subst hbot
    have hbot0 : submoduleToZModSubmodule (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) = ⊥ := by
      ext x; simp
    rw [hbot0, finrank_bot]
    dsimp only [ComponentGenTriple.numNonzeroGens]
    simp
  · generalize hidx : Classical.choose
      (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot) = idx
    have hCf_eq : Cf = canonicalIrredSubcode p F ω n f idx := by
      rw [← hidx]
      exact Classical.choose_spec (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot)
    have hlt := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx).1
    have hmem : canonicalIrredGenElem p F ω n f idx ∈ canonicalIrredSubcode p F ω n f idx :=
      mem_fpSpan_iff'.mpr ⟨1, one_smul _ _⟩
    have hne0 := canonicalIrredGenElem_ne_zero (ω := ω) hcop hf idx
    have hdim := (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop hf hlt hmem hne0).2
    rw [hCf_eq, hdim]
    cases idx with
    | none =>
      dsimp only [ComponentGenTriple.numNonzeroGens]
      simp [hcof_ne]
    | some A =>
      dsimp only [ComponentGenTriple.numNonzeroGens]
      simp [hcof_ne]
  · have hCf_eq : Cf = componentSubmodule p F n f := eq_of_le_of_not_lt hCf htop
    rw [hCf_eq, finrank_componentSubmodule (ω := ω) hcop hf]
    dsimp only [ComponentGenTriple.numNonzeroGens]
    simp [hcof_ne]
    omega

theorem cofactor_dvd_componentGenTriple {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (Cf : Submodule (ZMod p)[X] (PolyQuot F n)) :
    cofactor n f ∣ (componentGenTriple (ω := ω) hcop hf Cf).g ∧
      cofactor n f ∣ (componentGenTriple (ω := ω) hcop hf Cf).k ∧
      cofactor n f ∣ (componentGenTriple (ω := ω) hcop hf Cf).h := by
  classical
  dsimp only [componentGenTriple]
  split_ifs with hbot htop
  · exact ⟨dvd_zero _, dvd_zero _, dvd_zero _⟩
  · cases Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf htop hbot) with
    | none => exact ⟨dvd_zero _, dvd_refl _, dvd_zero _⟩
    | some A => exact ⟨dvd_refl _, dvd_mul_left _ _, dvd_zero _⟩
  · exact ⟨dvd_refl _, dvd_zero _, dvd_refl _⟩

/-- Canonical global generator triple `(g(X), k(X), h(X))` of `C` summed over all irreducible
components `f ∈ irredFactors p n` (`Theorem 3.5(ii)`). -/
noncomputable def canonicalGenTriple {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : ComponentGenTriple p where
  g := ∑ f ∈ (irredFactors p n).attach,
    (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).g
  k := ∑ f ∈ (irredFactors p n).attach,
    (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).k
  h := ∑ f ∈ (irredFactors p n).attach,
    (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).h

theorem canonicalGenTriple_def {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    canonicalGenTriple (ω := ω) hcop C =
      { g := ∑ f ∈ (irredFactors p n).attach,
          (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).g
        k := ∑ f ∈ (irredFactors p n).attach,
          (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).k
        h := ∑ f ∈ (irredFactors p n).attach,
          (componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)).h } := rfl

/-- **Theorem 3.5(ii)**: Every additive cyclic code `C` of length `n`
over `𝔽_{p^2}` satisfies `C = ⟨g(X) + ω k(X), ω h(X)⟩_{(ZMod p)[X]}` where `(g, k, h)` is the
sum of the canonical component generator triples `(g_f, k_f, h_f)`. -/
theorem eq_polyTripleCode_canonicalGenTriple {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    C = polyTripleCode F ω n (canonicalGenTriple (ω := ω) hcop C) := by
  let t : irredFactors p n → ComponentGenTriple p :=
    fun f ↦ componentGenTriple (ω := ω) hcop f.2 (C ⊓ componentSubmodule p F n f.1)
  have ht_eq : ∀ f : irredFactors p n, polyTripleCode F ω n (t f) =
      C ⊓ componentSubmodule p F n f.1 :=
    fun f ↦ polyTripleCode_componentGenTriple (ω := ω) hcop f.2 inf_le_right
  have hintC := iSupIndep_component_inf hcop F C
  let mkF : F[X] →+* PolyQuot F n := Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
  apply le_antisymm
  · conv_lhs => rw [← hintC.2]
    rw [iSup_le_iff]
    intro f
    rw [← ht_eq f]
    have hmulf : f.1 * cofactor n f.1 = X ^ n - 1 := mul_cofactor_eq hcop f.2
    have hcop_f : IsCoprime f.1 (cofactor n f.1) := by
      have hsep := separable_X_pow_sub_one_zmod hcop
      have hsq : Squarefree (X ^ n - 1 : (ZMod p)[X]) := hsep.squarefree
      rw [(irreducible_of_mem_irredFactors f.2).coprime_iff_not_dvd]
      intro hdvd
      have hdvd2 : f.1 * f.1 ∣ X ^ n - 1 := by
        rw [← hmulf]; exact mul_dvd_mul_left f.1 hdvd
      exact (irreducible_of_mem_irredFactors f.2).not_isUnit (hsq f.1 hdvd2)
    rcases hcop_f with ⟨U, V, hUV⟩
    have hcof_ann : ∀ (g' : irredFactors p n), g' ≠ f →
        ∀ (P : (ZMod p)[X]), cofactor n g'.1 ∣ P →
        (cofactor n f.1 * P) • (1 : PolyQuot F n) = 0 := by
      intro g' hg' P ⟨Q, hQ⟩
      have hdvd_xn : (X ^ n - 1 : (ZMod p)[X]) ∣ cofactor n f.1 * P := by
        have hg'_dvd : g'.1 ∣ cofactor n f.1 := by
          have hg'_xn : g'.1 ∣ f.1 * cofactor n f.1 := by
            rw [hmulf]; exact dvd_X_pow_sub_one_of_mem_irredFactors hcop g'.2
          exact ((irreducible_of_mem_irredFactors g'.2).coprime_iff_not_dvd.mpr fun hd ↦
            hg' (Subtype.ext (Polynomial.eq_of_monic_of_associated
              (monic_of_mem_irredFactors g'.2) (monic_of_mem_irredFactors f.2)
              ((irreducible_of_mem_irredFactors g'.2).associated_of_dvd
                (irreducible_of_mem_irredFactors f.2) hd)))).dvd_of_dvd_mul_left hg'_xn
        rcases hg'_dvd with ⟨W, hW⟩
        refine ⟨W * Q, ?_⟩
        calc
          cofactor n f.1 * P = (g'.1 * W) * (cofactor n g'.1 * Q) := by rw [hW, hQ]
          _ = (g'.1 * cofactor n g'.1) * (W * Q) := by ring
          _ = (X ^ n - 1) * (W * Q) := by rw [mul_cofactor_eq hcop g'.2]
      rcases hdvd_xn with ⟨R, hR⟩
      rw [zmodPoly_smul_def, mul_one, hR, mkPolyQuot_apply]
      change mkF (((X ^ n - 1 : (ZMod p)[X]) * R).map (algebraMap (ZMod p) F)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one]
      exact dvd_mul_right _ _
    have hproj1 : (V * cofactor n f.1) •
        mkPolyQuot n ((canonicalGenTriple (ω := ω) hcop C).g.map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (canonicalGenTriple (ω := ω) hcop C).k.map (algebraMap (ZMod p) F)) =
        mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) := by
      have hg_sum : (cofactor n f.1) •
          mkPolyQuot n ((canonicalGenTriple (ω := ω) hcop C).g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (canonicalGenTriple (ω := ω) hcop C).k.map (algebraMap (ZMod p) F)) =
          (cofactor n f.1) •
          mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) := by
        dsimp only [canonicalGenTriple, t]
        change (cofactor n f.1) • mkF _ = (cofactor n f.1) • mkF _
        simp only [Polynomial.map_sum, map_add, map_sum, Finset.mul_sum, smul_add, Finset.smul_sum]
        congr 1
        · refine Finset.sum_eq_single f (fun g' _ hg' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ f) h)
          have hd := (cofactor_dvd_componentGenTriple (ω := ω) hcop g'.2
            (C ⊓ componentSubmodule p F n g'.1)).1
          have h0 := hcof_ann g' hg' _ hd
          simpa [zmodPoly_smul_def, mkPolyQuot_apply, mkF] using h0
        · refine Finset.sum_eq_single f (fun g' _ hg' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ f) h)
          have hd := (cofactor_dvd_componentGenTriple (ω := ω) hcop g'.2
            (C ⊓ componentSubmodule p F n g'.1)).2.1
          have h0 := hcof_ann g' hg' _ hd
          have h1 : cofactor n f.1 • mkF (Polynomial.C ω *
              ((componentGenTriple (ω := ω) hcop g'.2
                (C ⊓ componentSubmodule p F n g'.1)).k.map (algebraMap (ZMod p) F))) =
              mkF (Polynomial.C ω) *
                ((cofactor n f.1 * (componentGenTriple (ω := ω) hcop g'.2
                  (C ⊓ componentSubmodule p F n g'.1)).k) • (1 : PolyQuot F n)) := by
            simp only [zmodPoly_smul_def, mkPolyQuot_apply, mkF, Polynomial.map_mul,
              map_mul, mul_one]
            ring
          rw [h1, h0, mul_zero]
      rw [mul_smul, hg_sum]
      have hf_ann : f.1 • mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) = 0 := by
        rw [← mem_componentSubmodule_iff_smul_eq_zero hcop f.2]
        have hmem : mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) ∈ polyTripleCode F ω n (t f) :=
          Submodule.mem_sup_left (mem_fpSpan_iff'.mpr ⟨1, one_smul _ _⟩)
        rw [ht_eq f] at hmem
        exact hmem.2
      calc
        V • (cofactor n f.1 • mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)))
            = (U * f.1 + V * cofactor n f.1) •
                mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
                  Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) := by
                rw [add_smul, mul_smul, mul_smul, hf_ann, smul_zero, zero_add]
        _ = mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
              Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) := by
              rw [hUV, one_smul]
    have hproj2 : (V * cofactor n f.1) •
        mkPolyQuot n (Polynomial.C ω *
          (canonicalGenTriple (ω := ω) hcop C).h.map (algebraMap (ZMod p) F)) =
        mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) := by
      have hh_sum : (cofactor n f.1) •
          mkPolyQuot n (Polynomial.C ω *
            (canonicalGenTriple (ω := ω) hcop C).h.map (algebraMap (ZMod p) F)) =
          (cofactor n f.1) •
          mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) := by
        dsimp only [canonicalGenTriple, t]
        change (cofactor n f.1) • mkF _ = (cofactor n f.1) • mkF _
        simp only [Polynomial.map_sum, Finset.mul_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_eq_single f (fun g' _ hg' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ f) h)
        have hd := (cofactor_dvd_componentGenTriple (ω := ω) hcop g'.2
          (C ⊓ componentSubmodule p F n g'.1)).2.2
        have h0 := hcof_ann g' hg' _ hd
        have h1 : cofactor n f.1 • mkF (Polynomial.C ω *
            ((componentGenTriple (ω := ω) hcop g'.2
              (C ⊓ componentSubmodule p F n g'.1)).h.map (algebraMap (ZMod p) F))) =
            mkF (Polynomial.C ω) *
              ((cofactor n f.1 * (componentGenTriple (ω := ω) hcop g'.2
                (C ⊓ componentSubmodule p F n g'.1)).h) • (1 : PolyQuot F n)) := by
          simp only [zmodPoly_smul_def, mkPolyQuot_apply, mkF, Polynomial.map_mul,
            map_mul, mul_one]
          ring
        rw [h1, h0, mul_zero]
      rw [mul_smul, hh_sum]
      have hf_ann : f.1 • mkPolyQuot n (Polynomial.C ω *
          (t f).h.map (algebraMap (ZMod p) F)) = 0 := by
        rw [← mem_componentSubmodule_iff_smul_eq_zero hcop f.2]
        have hmem : mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) ∈
            polyTripleCode F ω n (t f) :=
          Submodule.mem_sup_right (mem_fpSpan_iff'.mpr ⟨1, one_smul _ _⟩)
        rw [ht_eq f] at hmem
        exact hmem.2
      calc
        V • (cofactor n f.1 • mkPolyQuot n (Polynomial.C ω *
            (t f).h.map (algebraMap (ZMod p) F)))
            = (U * f.1 + V * cofactor n f.1) •
                mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) := by
                rw [add_smul, mul_smul, mul_smul, hf_ann, smul_zero, zero_add]
        _ = mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) := by
              rw [hUV, one_smul]
    refine sup_le ?_ ?_
    · intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
      rw [← hproj1, ← mul_smul]
      exact Submodule.mem_sup_left (mem_fpSpan_iff'.mpr ⟨Q * (V * cofactor n f.1), rfl⟩)
    · intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
      rw [← hproj2, ← mul_smul]
      exact Submodule.mem_sup_right (mem_fpSpan_iff'.mpr ⟨Q * (V * cofactor n f.1), rfl⟩)
  · refine sup_le ?_ ?_
    · intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
      refine C.smul_mem Q ?_
      have hsum_mem : ∑ f : irredFactors p n,
          mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) ∈ C := by
        refine C.sum_mem fun f _ ↦ ?_
        have hm : mkPolyQuot n ((t f).g.map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (t f).k.map (algebraMap (ZMod p) F)) ∈ polyTripleCode F ω n (t f) :=
          Submodule.mem_sup_left (mem_fpSpan_iff'.mpr ⟨1, one_smul _ _⟩)
        rw [ht_eq f] at hm
        exact hm.1
      convert hsum_mem using 1
      dsimp only [canonicalGenTriple, t]
      change mkF _ = ∑ x : irredFactors p n, mkF _
      simp [Polynomial.map_sum, map_add, map_sum, Finset.sum_add_distrib, Finset.mul_sum]
    · intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
      refine C.smul_mem Q ?_
      have hsum_mem : ∑ f : irredFactors p n,
          mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) ∈ C := by
        refine C.sum_mem fun f _ ↦ ?_
        have hm : mkPolyQuot n (Polynomial.C ω * (t f).h.map (algebraMap (ZMod p) F)) ∈
            polyTripleCode F ω n (t f) :=
          Submodule.mem_sup_right (mem_fpSpan_iff'.mpr ⟨1, one_smul _ _⟩)
        rw [ht_eq f] at hm
        exact hm.1
      convert hsum_mem using 1
      dsimp only [canonicalGenTriple, t]
      change mkF _ = ∑ x : irredFactors p n, mkF _
      simp [Polynomial.map_sum, map_sum, Finset.mul_sum]

/-- **Theorem 3.5(iii)**:
`dim_{𝔽_p}(C) = ∑_{i=1}^s deg(f_i) * (# of nonzero generators of C_i)`. -/
theorem finrank_eq_sum_natDegree_mul_numNonzeroGens {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule C) =
      ∑ f : irredFactors p n,
        f.1.natDegree *
          (componentGenTriple (ω := ω) hcop f.2
            (C ⊓ componentSubmodule p F n f.1)).numNonzeroGens := by
  have hn0 : n ≠ 0 := fun h ↦ by
    subst h; rw [Nat.coprime_zero_left] at hcop; exact Nat.Prime.ne_one Fact.out hcop
  have : NeZero n := ⟨hn0⟩
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  have hint := iSupIndep_component_inf hcop F C
  let M : irredFactors p n → Submodule (ZMod p) (PolyQuot F n) :=
    fun f ↦ submoduleToZModSubmodule (C ⊓ componentSubmodule p F n f.1)
  have hindep : iSupIndep M := by
    rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    ext x
    have h0 := Submodule.ext_iff.mp (disjoint_iff.mp (hint.1 i)) x
    simp only [M, Submodule.mem_inf, Submodule.mem_bot, mem_submoduleToZModSubmodule] at h0 ⊢
    refine ⟨fun ⟨hxi, hxsup⟩ ↦ h0.mp ⟨hxi, ?_⟩,
      fun hx ↦ by subst hx; exact ⟨⟨zero_mem _, zero_mem _⟩, zero_mem _⟩⟩
    have hle : (⨆ (j : irredFactors p n) (_ : j ≠ i), M j) ≤
        submoduleToZModSubmodule
          (⨆ (j : irredFactors p n) (_ : j ≠ i), C ⊓ componentSubmodule p F n j.1) :=
      iSup_le fun j ↦ iSup_le fun hji y hy ↦
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hy)
    exact hle hxsup
  have hsup_C : (⨆ f : irredFactors p n, M f) = submoduleToZModSubmodule C := by
    apply le_antisymm
    · refine iSup_le fun f x hx ↦ ?_
      exact (hx : x ∈ C ⊓ componentSubmodule p F n f.1).1
    · let S_poly : Submodule (ZMod p)[X] (PolyQuot F n) :=
        { carrier := (⨆ f : irredFactors p n, M f : Submodule (ZMod p) (PolyQuot F n))
          zero_mem' := zero_mem _
          add_mem' := add_mem
          smul_mem' := fun Q {x} hx ↦ by
            induction hx using Submodule.iSup_induction' with
            | mem f y hy =>
              exact Submodule.mem_iSup_of_mem f
                ((C ⊓ componentSubmodule p F n f.1).smul_mem Q hy)
            | zero => rw [smul_zero]; exact zero_mem _
            | add y z _ _ ihy ihz => rw [smul_add]; exact add_mem ihy ihz }
      have hle_S : C ≤ S_poly := by
        rw [← hint.2]
        exact iSup_le fun f x hx ↦ Submodule.mem_iSup_of_mem f hx
      exact fun x hx ↦ hle_S hx
  have hsum_fin : ∀ s : Finset (irredFactors p n),
      Module.finrank (ZMod p) ↥(⨆ f ∈ s, M f) = ∑ f ∈ s, Module.finrank (ZMod p) (M f) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (M a) (⨆ f ∈ s, M f) := hindep.disjoint_biSup ha
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (M a) (⨆ f ∈ s, M f)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
      rw [hsup, ih]
  have huniv : (⨆ f ∈ (Finset.univ : Finset (irredFactors p n)), M f) =
      submoduleToZModSubmodule C := by
    rw [← hsup_C]
    simp
  rw [← huniv, hsum_fin]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact finrank_component_eq_natDegree_mul_numNonzeroGens (ω := ω) hcop f.2 inf_le_right

/-- **Remark**: Uniqueness of the canonical generator triple: two additive
cyclic codes have the same canonical generator triple if and only if they are equal. -/
theorem canonicalGenTriple_injective {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {C₁ C₂ : Submodule (ZMod p)[X] (PolyQuot F n)}
    (h : canonicalGenTriple (ω := ω) hcop C₁ = canonicalGenTriple (ω := ω) hcop C₂) :
    C₁ = C₂ := by
  rw [eq_polyTripleCode_canonicalGenTriple (ω := ω) hcop C₁,
    eq_polyTripleCode_canonicalGenTriple (ω := ω) hcop C₂, h]

end CanonicalDecomposition

section IrreducibleCodes

/-- An additive cyclic code `C ≤ PolyQuot F n` is irreducible (a minimal nonzero `(ZMod p)[X]`-
submodule, i.e., `IsAtom C`). -/
def IsIrreducibleAdditiveCyclicCode {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (C : Submodule (ZMod p)[X] (PolyQuot F n)) : Prop :=
  IsAtom C

/-- **Proposition 3.6 (Classification of irreducible additive cyclic codes)**:
An additive cyclic code `C` of length `n` over `𝔽_{p^2}` is irreducible if and only if
`C = canonicalIrredSubcode p F ω n f idx` for some monic irreducible factor `f ∣ X^n - 1`
and `idx : IrredSubcodeIndex p f`. -/
theorem isIrreducibleAdditiveCyclicCode_iff {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    IsIrreducibleAdditiveCyclicCode C ↔
      ∃ (f : irredFactors p n) (idx : IrredSubcodeIndex p f.1),
        C = canonicalIrredSubcode p F ω n f.1 idx := by
  constructor
  · rintro ⟨hC_ne, hC_min⟩
    have hint := iSupIndep_component_inf hcop F C
    have hex_f : ∃ f : irredFactors p n, C ⊓ componentSubmodule p F n f.1 ≠ ⊥ := by
      by_contra hall
      push Not at hall
      apply hC_ne
      rw [← hint.2]
      exact iSup_eq_bot.mpr hall
    obtain ⟨f, hf_ne⟩ := hex_f
    have hinf_eq : C ⊓ componentSubmodule p F n f.1 = C := by
      by_contra hne
      exact hf_ne (hC_min _ (lt_of_le_of_ne inf_le_left hne))
    have hC_le_N : C ≤ componentSubmodule p F n f.1 := hinf_eq ▸ inf_le_right
    have hC_lt_N : C < componentSubmodule p F n f.1 := by
      refine lt_of_le_of_ne hC_le_N fun heq ↦ ?_
      have hsub := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 none)
      rw [← heq] at hsub
      exact hsub.2 (hC_min _ hsub.1)
    obtain ⟨idx, hidx⟩ := exists_canonicalIrredSubcode_eq (ω := ω) hcop f.2 hC_lt_N hC_ne
    exact ⟨f, idx, hidx⟩
  · rintro ⟨f, idx, rfl⟩
    have hsub := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f.2 idx
    refine ⟨hsub.2, fun D hD_lt ↦ ?_⟩
    by_contra hD_ne
    have hD_lt_N : D < componentSubmodule p F n f.1 := lt_trans hD_lt hsub.1
    have hex_r : ∃ r ∈ D, r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hD_ne (eq_bot_iff.mpr hall)
    obtain ⟨r, hrD, hr0⟩ := hex_r
    have hrC : r ∈ canonicalIrredSubcode p F ω n f.1 idx := hD_lt.le hrD
    have h1 := (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop f.2 hD_lt_N hrD hr0).1
    have h2 := (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop f.2 hsub.1 hrC hr0).1
    exact hD_lt.ne (h1.trans h2.symm)

/-- **Proposition 3.6 (Enumeration)**: The total number of irreducible additive cyclic codes of
length `n` over `𝔽_{p^2}` (`Nat.Coprime n p`) is `∑ f ∈ irredFactors p n, (p ^ f.natDegree + 1)`.
(Note: the paper writes `2^{deg f_i} + 1`, which holds for `p = 2`; for general `p` it is
`p^{deg f_i} + 1`.) -/
theorem card_irreducibleAdditiveCyclicCodes {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    (F : Type*) [Field F] [Algebra (ZMod p) F] (ω : F) [QuadraticBasis p F ω]
    [Fintype {C : Submodule (ZMod p)[X] (PolyQuot F n) // IsIrreducibleAdditiveCyclicCode C}] :
    Fintype.card {C : Submodule (ZMod p)[X] (PolyQuot F n) // IsIrreducibleAdditiveCyclicCode C} =
      ∑ f ∈ (irredFactors p n).attach, (p ^ f.1.natDegree + 1) := by
  let Φ : (Σ f : irredFactors p n, IrredSubcodeIndex p f.1) →
      {C : Submodule (ZMod p)[X] (PolyQuot F n) // IsIrreducibleAdditiveCyclicCode C} :=
    fun ⟨f, idx⟩ ↦ ⟨canonicalIrredSubcode p F ω n f.1 idx,
      (isIrreducibleAdditiveCyclicCode_iff (ω := ω) hcop _).mpr ⟨f, idx, rfl⟩⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f₁, idx₁⟩ ⟨f₂, idx₂⟩ h
      have heq : canonicalIrredSubcode p F ω n f₁.1 idx₁ =
          canonicalIrredSubcode p F ω n f₂.1 idx₂ := congrArg Subtype.val h
      have hf12 : f₁ = f₂ := by
        by_contra hne
        have hdisj := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
          (isInternal_componentSubmodule hcop F)).1.pairwiseDisjoint hne
        have hle1 : canonicalIrredSubcode p F ω n f₁.1 idx₁ ≤ componentSubmodule p F n f₁.1 := by
          intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
          exact (componentSubmodule p F n f₁.1).smul_mem Q
            (canonicalIrredGenElem_mem (ω := ω) (n := n) F f₁.1 idx₁)
        have hle2 : canonicalIrredSubcode p F ω n f₁.1 idx₁ ≤ componentSubmodule p F n f₂.1 := by
          rw [heq]
          intro y hy; rcases mem_fpSpan_iff'.mp hy with ⟨Q, rfl⟩
          exact (componentSubmodule p F n f₂.1).smul_mem Q
            (canonicalIrredGenElem_mem (ω := ω) (n := n) F f₂.1 idx₂)
        have hbot : canonicalIrredSubcode p F ω n f₁.1 idx₁ = ⊥ :=
          eq_bot_iff.mpr fun y hy ↦ (disjoint_iff.mp hdisj) ▸ ⟨hle1 hy, hle2 hy⟩
        exact (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop f₁.2 idx₁).2 hbot
      subst hf12
      exact congrArg (Sigma.mk f₁) (canonicalIrredSubcode_injective (ω := ω) hcop f₁.2 heq)
    · rintro ⟨C, hC⟩
      obtain ⟨f, idx, rfl⟩ := (isIrreducibleAdditiveCyclicCode_iff (ω := ω) hcop C).mp hC
      exact ⟨⟨f, idx⟩, rfl⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact card_irredSubcodeIndex p f.1 (natDegree_pos_of_mem_irredFactors f.2)

end IrreducibleCodes

section MinimumDistanceBounds

/-- The length-`n` linear cyclic code over `ZMod p` generated by `g : (ZMod p)[X]`, i.e., the
image of `fpSpan (mkPolyQuot n g)` under `(TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm`. -/
noncomputable def zmodCyclicCode {p : ℕ} [Fact p.Prime] (n : ℕ) [NeZero n] (g : (ZMod p)[X]) :
    Submodule (ZMod p) (Fin n → ZMod p) :=
  (submoduleToZModSubmodule (fpSpan (p := p) (mkPolyQuot n g))).map
    (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm.toLinearMap

private theorem mem_zmodCyclicCode_iff {p : ℕ} [Fact p.Prime] {n : ℕ} [NeZero n]
    {g : (ZMod p)[X]} {v : Fin n → ZMod p} :
    v ∈ zmodCyclicCode n g ↔
      ∃ Q : (ZMod p)[X], mkPolyQuot n (Q * g) = TauCeti.cyclicQuotLinearEquiv (ZMod p) n v := by
  simp only [zmodCyclicCode, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq, mem_submoduleToZModSubmodule]
  constructor
  · rintro ⟨_, hy, h⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨Q, rfl⟩
    refine ⟨Q, ?_⟩
    simpa [zmodPoly_smul_def, mkPolyQuot_apply] using h
  · rintro ⟨Q, hQ⟩
    refine ⟨mkPolyQuot n (Q * g), Submodule.mem_span_singleton.mpr ⟨Q, ?_⟩, hQ⟩
    simp [zmodPoly_smul_def, mkPolyQuot_apply]

private theorem polyQuot_eq_zero_iff_dvd {R : Type*} [CommRing R] (n : ℕ) (P : R[X]) :
    mkPolyQuot n P = 0 ↔ (X ^ n - 1 : R[X]) ∣ P := by
  change Ideal.Quotient.mk _ P = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem polyQuot_eq_iff_dvd_sub {R : Type*} [CommRing R] (n : ℕ) (P Q : R[X]) :
    mkPolyQuot n P = mkPolyQuot n Q ↔ (X ^ n - 1 : R[X]) ∣ P - Q := by
  rw [← sub_eq_zero, ← map_sub, polyQuot_eq_zero_iff_dvd]

private theorem codewordToPoly_coeff {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin n → R) (m : ℕ) :
    (TauCeti.codewordToPoly v).coeff m = if hm : m < n then v ⟨m, hm⟩ else 0 := by
  by_cases hm : m < n
  · simp [hm, TauCeti.coeff_codewordToPoly v ⟨m, hm⟩]
  · simp [hm, TauCeti.coeff_codewordToPoly_of_ge v (Nat.not_lt.mp hm)]

/-- **Theorem 3.7**: Let
`C = ⟨g(X) + ω k(X), ω h(X)⟩_{(ZMod p)[X]}` be an additive cyclic code of length `n` over `𝔽_{p^2}`.
Define the four linear cyclic codes over `ZMod p`:
- `D₁ = zmodCyclicCode n g`,
- `D₂ = zmodCyclicCode n (EuclideanDomain.gcd k h)`,
- `D₃ = zmodCyclicCode n (EuclideanDomain.gcd (G * k) h)` where
  `G = (X ^ n - 1) / EuclideanDomain.gcd (X ^ n - 1) g`,
- `D₄ = zmodCyclicCode n ((g * S) / EuclideanDomain.gcd (X ^ n - 1) k)` where
  `S = EuclideanDomain.lcm (EuclideanDomain.gcd (X ^ n - 1) k) (EuclideanDomain.gcd (X ^ n - 1) h)`.
Then `min {d(D₃), d(D₄), max {d(D₁), d(D₂)}} ≤ d(C)` in `WithTop ℕ`. -/
theorem distance_bound_of_genTriple {p n : ℕ} [Fact p.Prime] [NeZero n]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (t : ComponentGenTriple p) :
    let G := (X ^ n - 1 : (ZMod p)[X]) / EuclideanDomain.gcd (X ^ n - 1) t.g
    let S := EuclideanDomain.lcm
      (EuclideanDomain.gcd (X ^ n - 1) t.k) (EuclideanDomain.gcd (X ^ n - 1) t.h)
    let D₁ := zmodCyclicCode n t.g
    let D₂ := zmodCyclicCode n (EuclideanDomain.gcd t.k t.h)
    let D₃ := zmodCyclicCode n (EuclideanDomain.gcd (G * t.k) t.h)
    let D₄ := zmodCyclicCode n ((t.g * S) / EuclideanDomain.gcd (X ^ n - 1) t.k)
    let C := (submoduleToZModSubmodule (polyTripleCode F ω n t)).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap
    extendedMinDist (D₃ : Set (Fin n → ZMod p)) ⊓
      extendedMinDist (D₄ : Set (Fin n → ZMod p)) ⊓
      (extendedMinDist (D₁ : Set (Fin n → ZMod p)) ⊔
        extendedMinDist (D₂ : Set (Fin n → ZMod p))) ≤
      extendedMinDist (C : Set (Fin n → F)) := by
  intro G S D₁ D₂ D₃ D₄ C
  have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n)).ne_zero
  refine le_iInf₂ fun c hc ↦ le_iInf fun hc0 ↦ ?_
  rcases hc with ⟨q, hqC, hqc⟩
  have hq0 : q ≠ 0 := fun h ↦ hc0 (by rw [← hqc, h, map_zero])
  rcases Submodule.mem_sup.mp hqC with ⟨_, hq1, _, hq2, hq_eq⟩
  rcases mem_fpSpan_iff'.mp hq1 with ⟨a₁, rfl⟩
  rcases mem_fpSpan_iff'.mp hq2 with ⟨b₁, rfl⟩
  let a : Fin n → ZMod p := fun i ↦ coordZero p F ω (c i)
  let b : Fin n → ZMod p := fun i ↦ coordOne p F ω (c i)
  have hcop_div_gcd : ∀ A B : (ZMod p)[X], A ≠ 0 →
      IsCoprime (A / EuclideanDomain.gcd A B) (B / EuclideanDomain.gcd A B) := by
    intro A B hA0
    let d := EuclideanDomain.gcd A B
    have hd0 : d ≠ 0 := fun h ↦ hA0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left A B))
    have hdA : d ∣ A := EuclideanDomain.gcd_dvd_left A B
    have hdB : d ∣ B := EuclideanDomain.gcd_dvd_right A B
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    apply mul_left_cancel₀ hd0
    rw [mul_one, mul_add]
    calc
      d * (EuclideanDomain.gcdA A B * (A / d)) + d * (EuclideanDomain.gcdB A B * (B / d))
          = (d * (A / d)) * EuclideanDomain.gcdA A B +
              (d * (B / d)) * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by
            rw [EuclideanDomain.mul_div_cancel' hd0 hdA, EuclideanDomain.mul_div_cancel' hd0 hdB]
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab A B).symm
  have hcode_split :
      mkPolyQuot n (a₁ * t.g) = TauCeti.cyclicQuotLinearEquiv (ZMod p) n a ∧
      mkPolyQuot n (a₁ * t.k + b₁ * t.h) = TauCeti.cyclicQuotLinearEquiv (ZMod p) n b := by
    have hq_repr : q = mkPolyQuot n ((a₁ * t.g).map (algebraMap (ZMod p) F) +
        Polynomial.C ω * (a₁ * t.k + b₁ * t.h).map (algebraMap (ZMod p) F)) := by
      rw [← hq_eq]
      simp only [zmodPoly_smul_def, mkPolyQuot_apply, ← map_mul, ← map_add]
      apply congrArg (Ideal.Quotient.mk _)
      simp only [Polynomial.map_add, Polynomial.map_mul]
      ring
    have hq_cw : q = mkPolyQuot n (TauCeti.codewordToPoly c) := by
      have hqc' : (TauCeti.cyclicQuotLinearEquiv F n).symm q = c := by
        simpa [LinearEquiv.restrictScalars_apply] using hqc
      have hc_eq : TauCeti.cyclicQuotLinearEquiv F n c = q :=
        ((LinearEquiv.symm_apply_eq (TauCeti.cyclicQuotLinearEquiv F n)).mp hqc').symm
      simpa [TauCeti.cyclicQuotLinearEquiv_apply, mkPolyQuot_apply] using hc_eq.symm
    have hcw_split : TauCeti.codewordToPoly c =
        (TauCeti.codewordToPoly a).map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (TauCeti.codewordToPoly b).map (algebraMap (ZMod p) F) := by
      ext m
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
        codewordToPoly_coeff c m, codewordToPoly_coeff a m, codewordToPoly_coeff b m]
      by_cases hm : m < n
      · simp only [hm, ↓reduceDIte, a, b]
        conv_lhs => rw [eq_coordZero_add_coordOne_mul (p := p) (ω := ω) (c ⟨m, hm⟩)]
        ring
      · simp [hm]
    have hdvd_F : (X ^ n - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F) ∣
        ((TauCeti.codewordToPoly a - a₁ * t.g).map (algebraMap (ZMod p) F) +
          Polynomial.C ω *
            (TauCeti.codewordToPoly b - (a₁ * t.k + b₁ * t.h)).map (algebraMap (ZMod p) F)) := by
      have hd0 : (X ^ n - 1 : F[X]) ∣
          (TauCeti.codewordToPoly c - ((a₁ * t.g).map (algebraMap (ZMod p) F) +
            Polynomial.C ω * (a₁ * t.k + b₁ * t.h).map (algebraMap (ZMod p) F))) :=
        (polyQuot_eq_iff_dvd_sub n _ _).mp (hq_cw.symm.trans hq_repr)
      convert hd0 using 1
      · simp
      · rw [hcw_split]
        simp only [Polynomial.map_sub]
        ring
    have hdvd_pair := (map_dvd_map_add_C_mul_map_iff (p := p) (ω := ω)
      (X ^ n - 1) (TauCeti.codewordToPoly a - a₁ * t.g)
      (TauCeti.codewordToPoly b - (a₁ * t.k + b₁ * t.h))).mp hdvd_F
    refine ⟨?_, ?_⟩
    · rw [TauCeti.cyclicQuotLinearEquiv_apply]
      exact ((polyQuot_eq_iff_dvd_sub n _ _).mpr hdvd_pair.1).symm
    · rw [TauCeti.cyclicQuotLinearEquiv_apply]
      exact ((polyQuot_eq_iff_dvd_sub n _ _).mpr hdvd_pair.2).symm
  classical
  have hwt_a_le : hammingNorm a ≤ hammingNorm c := by
    simp only [hammingNorm]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a] at hi ⊢
    intro hci; apply hi; rw [hci, map_zero]
  have hwt_b_le : hammingNorm b ≤ hammingNorm c := by
    simp only [hammingNorm]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, b] at hi ⊢
    intro hci; apply hi; rw [hci, map_zero]
  have hdec : (fun (_ : Fin n) (x y : ZMod p) ↦ Classical.propDecidable (x = y)) =
      fun _ : Fin n ↦ ZMod.decidableEq p :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc0
    ext i
    exact coord_ext p F ω (by simpa [a] using congrFun hall.1 i)
      (by simpa [b] using congrFun hall.2 i)
  by_cases ha0 : a = 0
  · -- Case `T₂`: `a = 0`, `b ≠ 0`, so `b ∈ D₃`
    have hb0 : b ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
    have hdvd_ag : (X ^ n - 1 : (ZMod p)[X]) ∣ a₁ * t.g := by
      have h0 : mkPolyQuot n (a₁ * t.g) = 0 := by
        rw [hcode_split.1, ha0, map_zero]
      exact (polyQuot_eq_zero_iff_dvd n _).mp h0
    let dg := EuclideanDomain.gcd (X ^ n - 1) t.g
    have hdg0 : dg ≠ 0 := fun h ↦ hxn_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hdg_xn : dg ∣ X ^ n - 1 := EuclideanDomain.gcd_dvd_left _ _
    have hdg_g : dg ∣ t.g := EuclideanDomain.gcd_dvd_right _ _
    have hdvd_a1 : G ∣ a₁ := by
      have hcop_Gg := hcop_div_gcd (X ^ n - 1) t.g hxn_ne
      have hdvd_mul : G ∣ a₁ * (t.g / dg) := by
        refine (mul_dvd_mul_iff_left hdg0).mp ?_
        have h1 : dg * G = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hdg0 hdg_xn
        have h2 : dg * (a₁ * (t.g / dg)) = a₁ * t.g := by
          rw [← mul_assoc, mul_comm dg a₁, mul_assoc, EuclideanDomain.mul_div_cancel' hdg0 hdg_g]
        rw [h1, h2]
        exact hdvd_ag
      exact hcop_Gg.dvd_of_dvd_mul_right hdvd_mul
    rcases hdvd_a1 with ⟨U, hU⟩
    have hbD₃ : b ∈ D₃ := by
      rw [mem_zmodCyclicCode_iff]
      have hdvd_D₃ : EuclideanDomain.gcd (G * t.k) t.h ∣ U * G * t.k + b₁ * t.h := by
        have h1 : EuclideanDomain.gcd (G * t.k) t.h ∣ U * (G * t.k) :=
          dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) U
        have h2 : EuclideanDomain.gcd (G * t.k) t.h ∣ b₁ * t.h :=
          dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) b₁
        have heq : U * G * t.k + b₁ * t.h = U * (G * t.k) + b₁ * t.h := by ring
        rw [heq]; exact dvd_add h1 h2
      rcases hdvd_D₃ with ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      have hcomm : Q * EuclideanDomain.gcd (G * t.k) t.h = a₁ * t.k + b₁ * t.h := by
        rw [mul_comm Q, ← hQ, hU]
        ring
      rw [hcomm]
      exact hcode_split.2
    refine inf_le_of_left_le (inf_le_of_left_le
      ((le_extendedMinDist_iff.mp le_rfl b hbD₃ hb0).trans ?_))
    rw [hdec]; exact Nat.cast_le.mpr hwt_b_le
  · by_cases hb0 : b = 0
    · -- Case `T₁`: `a ≠ 0`, `b = 0`, so `a ∈ D₄`
      have hdvd_bh : (X ^ n - 1 : (ZMod p)[X]) ∣ a₁ * t.k + b₁ * t.h := by
        have h0 : mkPolyQuot n (a₁ * t.k + b₁ * t.h) = 0 := by
          rw [hcode_split.2, hb0, map_zero]
        exact (polyQuot_eq_zero_iff_dvd n _).mp h0
      have hdvd_S : S ∣ a₁ * t.k := by
        refine EuclideanDomain.lcm_dvd
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) a₁) ?_
        have h1 : EuclideanDomain.gcd (X ^ n - 1) t.h ∣ a₁ * t.k + b₁ * t.h :=
          dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hdvd_bh
        have h2 : EuclideanDomain.gcd (X ^ n - 1) t.h ∣ b₁ * t.h :=
          dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) b₁
        simpa using dvd_sub h1 h2
      let dk := EuclideanDomain.gcd (X ^ n - 1) t.k
      have hdk0 : dk ≠ 0 :=
        fun h ↦ hxn_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hdk_xn : dk ∣ X ^ n - 1 := EuclideanDomain.gcd_dvd_left _ _
      have hdk_k : dk ∣ t.k := EuclideanDomain.gcd_dvd_right _ _
      have hdk_S : dk ∣ S := EuclideanDomain.dvd_lcm_left _ _
      have hS_xn : S ∣ X ^ n - 1 :=
        EuclideanDomain.lcm_dvd
          (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
      have hdvd_Sdk_a1 : (S / dk) ∣ a₁ := by
        have hcop_xnk := hcop_div_gcd (X ^ n - 1) t.k hxn_ne
        have hSdk_dvd_xn : (S / dk) ∣ ((X ^ n - 1) / dk) := by
          refine (mul_dvd_mul_iff_left hdk0).mp ?_
          rw [EuclideanDomain.mul_div_cancel' hdk0 hdk_S,
            EuclideanDomain.mul_div_cancel' hdk0 hdk_xn]
          exact hS_xn
        have hcop_Sdk : IsCoprime (S / dk) (t.k / dk) :=
          IsCoprime.of_isCoprime_of_dvd_left hcop_xnk hSdk_dvd_xn
        have hdvd_mul : (S / dk) ∣ a₁ * (t.k / dk) := by
          refine (mul_dvd_mul_iff_left hdk0).mp ?_
          have h1 : dk * (S / dk) = S := EuclideanDomain.mul_div_cancel' hdk0 hdk_S
          have h2 : dk * (a₁ * (t.k / dk)) = a₁ * t.k := by
            rw [← mul_assoc, mul_comm dk a₁, mul_assoc, EuclideanDomain.mul_div_cancel' hdk0 hdk_k]
          rw [h1, h2]
          exact hdvd_S
        exact hcop_Sdk.dvd_of_dvd_mul_right hdvd_mul
      rcases hdvd_Sdk_a1 with ⟨U, hU⟩
      have haD₄ : a ∈ D₄ := by
        rw [mem_zmodCyclicCode_iff]
        refine ⟨U, ?_⟩
        have hgen_eq : U * ((t.g * S) / dk) = a₁ * t.g := by
          have h1 : (t.g * S) / dk = t.g * (S / dk) :=
            EuclideanDomain.mul_div_assoc t.g hdk_S
          rw [h1, hU]
          ring
        rw [hgen_eq]
        exact hcode_split.1
      refine inf_le_of_left_le (inf_le_of_right_le
        ((le_extendedMinDist_iff.mp le_rfl a haD₄ ha0).trans ?_))
      rw [hdec]; exact Nat.cast_le.mpr hwt_a_le
    · -- Case `T₃`: `a ≠ 0` and `b ≠ 0`, so `a ∈ D₁` and `b ∈ D₂`
      have haD₁ : a ∈ D₁ := mem_zmodCyclicCode_iff.mpr ⟨a₁, hcode_split.1⟩
      have hbD₂ : b ∈ D₂ := by
        rw [mem_zmodCyclicCode_iff]
        have hdvd_D₂ : EuclideanDomain.gcd t.k t.h ∣ a₁ * t.k + b₁ * t.h :=
          dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) a₁)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) b₁)
        rcases hdvd_D₂ with ⟨Q, hQ⟩
        refine ⟨Q, ?_⟩
        rw [mul_comm Q, ← hQ]
        exact hcode_split.2
      have h1 : extendedMinDist (D₁ : Set (Fin n → ZMod p)) ≤ (hammingNorm c : WithTop ℕ) := by
        refine (le_extendedMinDist_iff.mp le_rfl a haD₁ ha0).trans ?_
        rw [hdec]; exact Nat.cast_le.mpr hwt_a_le
      have h2 : extendedMinDist (D₂ : Set (Fin n → ZMod p)) ≤ (hammingNorm c : WithTop ℕ) := by
        refine (le_extendedMinDist_iff.mp le_rfl b hbD₂ hb0).trans ?_
        rw [hdec]; exact Nat.cast_le.mpr hwt_b_le
      exact inf_le_of_right_le (sup_le h1 h2)

/-- **Corollary 3.8**: Specialization of Theorem 3.7 to single-generator additive cyclic codes
`C = ⟨g(X) + ω k(X)⟩_{(ZMod p)[X]}` (`h(X) = 0`). -/
theorem distance_bound_of_single_gen {p n : ℕ} [Fact p.Prime] [NeZero n]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (g k : (ZMod p)[X]) :
    let G := (X ^ n - 1 : (ZMod p)[X]) / EuclideanDomain.gcd (X ^ n - 1) g
    let K := (X ^ n - 1 : (ZMod p)[X]) / EuclideanDomain.gcd (X ^ n - 1) k
    let C₁ := zmodCyclicCode n g
    let C₂ := zmodCyclicCode n k
    let C₃ := zmodCyclicCode n (G * k)
    let C₄ := zmodCyclicCode n (K * g)
    let C := (submoduleToZModSubmodule (polyTripleCode F ω n ⟨g, k, 0⟩)).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap
    extendedMinDist (C₃ : Set (Fin n → ZMod p)) ⊓
      extendedMinDist (C₄ : Set (Fin n → ZMod p)) ⊓
      (extendedMinDist (C₁ : Set (Fin n → ZMod p)) ⊔
        extendedMinDist (C₂ : Set (Fin n → ZMod p))) ≤
      extendedMinDist (C : Set (Fin n → F)) := by
  intro G K C₁ C₂ C₃ C₄ C
  have hthm := distance_bound_of_genTriple (F := F) (ω := ω) (n := n) ⟨g, k, 0⟩
  dsimp only at hthm
  have hcode_eq : ∀ P Q : (ZMod p)[X], Associated P Q →
      zmodCyclicCode n P = zmodCyclicCode n Q := by
    rintro P Q ⟨u, hu⟩
    ext v
    simp only [mem_zmodCyclicCode_iff]
    constructor
    · rintro ⟨R, hR⟩
      refine ⟨R * (↑(u⁻¹) : (ZMod p)[X]), ?_⟩
      rw [← hu, ← hR]
      congr 1
      calc
        R * (↑(u⁻¹) : (ZMod p)[X]) * (P * (u : (ZMod p)[X])) =
            R * P * ((↑(u⁻¹) : (ZMod p)[X]) * u) := by ring
        _ = R * P := by simp
    · rintro ⟨R, hR⟩
      refine ⟨R * (u : (ZMod p)[X]), ?_⟩
      rw [← hR, ← hu]
      congr 1
      ring
  have hD₂ : zmodCyclicCode n (EuclideanDomain.gcd k 0) = C₂ :=
    hcode_eq _ _ (Associated.of_eq (EuclideanDomain.gcd_zero_right k))
  have hD₃ : zmodCyclicCode n (EuclideanDomain.gcd (G * k) 0) = C₃ :=
    hcode_eq _ _ (Associated.of_eq (EuclideanDomain.gcd_zero_right (G * k)))
  have hD₄ : zmodCyclicCode n ((g * EuclideanDomain.lcm
      (EuclideanDomain.gcd (X ^ n - 1) k) (EuclideanDomain.gcd (X ^ n - 1) 0)) /
      EuclideanDomain.gcd (X ^ n - 1) k) = C₄ := by
    have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n)).ne_zero
    let dk := EuclideanDomain.gcd (X ^ n - 1) k
    have hdk0 : dk ≠ 0 :=
      fun h ↦ hxn_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hdk_xn : dk ∣ X ^ n - 1 := EuclideanDomain.gcd_dvd_left _ _
    let L := EuclideanDomain.lcm dk (EuclideanDomain.gcd (X ^ n - 1) 0)
    have hS_ass : Associated L (X ^ n - 1) := by
      refine associated_of_dvd_dvd ?_ ?_
      · refine EuclideanDomain.lcm_dvd hdk_xn ?_
        exact EuclideanDomain.gcd_dvd_left _ _
      · exact dvd_trans (Associated.of_eq (EuclideanDomain.gcd_zero_right (X ^ n - 1))).symm.dvd
          (EuclideanDomain.dvd_lcm_right _ _)
    rcases hS_ass with ⟨u, hu⟩
    have hdiv_eq : (g * L) / dk = (K * g) * (↑(u⁻¹) : (ZMod p)[X]) := by
      have h1 : g * L = dk * ((K * g) * (↑(u⁻¹) : (ZMod p)[X])) := by
        have hlcm : L = (X ^ n - 1) * (↑(u⁻¹) : (ZMod p)[X]) := by
          calc
            L = L * ((u : (ZMod p)[X]) * ↑(u⁻¹)) := by simp
            _ = (L * ↑u) * ↑(u⁻¹) := by ring
            _ = (X ^ n - 1) * ↑(u⁻¹) := by rw [hu]
        have hdkK : dk * K = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hdk0 hdk_xn
        rw [hlcm, ← hdkK]
        ring
      rw [h1, mul_div_cancel_left₀ _ hdk0]
    change zmodCyclicCode n ((g * L) / dk) = C₄
    rw [hdiv_eq]
    exact hcode_eq _ _ ⟨u, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
  rw [hD₂, hD₃, hD₄] at hthm
  exact hthm

/-- **Corollary 3.9**: Specialization of Theorem 3.7 to additive cyclic codes of the form
`C = ⟨g(X), ω h(X)⟩_{(ZMod p)[X]}` (`k(X) = 0`), yielding `min {d(E₁), d(E₂)} ≤ d(C)`. -/
theorem distance_bound_of_k_eq_zero {p n : ℕ} [Fact p.Prime] [NeZero n]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (g h : (ZMod p)[X]) :
    let E₁ := zmodCyclicCode n g
    let E₂ := zmodCyclicCode n h
    let C := (submoduleToZModSubmodule (polyTripleCode F ω n ⟨g, 0, h⟩)).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap
    extendedMinDist (E₁ : Set (Fin n → ZMod p)) ⊓ extendedMinDist (E₂ : Set (Fin n → ZMod p)) ≤
      extendedMinDist (C : Set (Fin n → F)) := by
  intro E₁ E₂ C
  have hthm := distance_bound_of_genTriple (F := F) (ω := ω) (n := n) ⟨g, 0, h⟩
  dsimp only at hthm
  have hcode_eq : ∀ P Q : (ZMod p)[X], Associated P Q →
      zmodCyclicCode n P = zmodCyclicCode n Q := by
    rintro P Q ⟨u, hu⟩
    ext v
    simp only [mem_zmodCyclicCode_iff]
    constructor
    · rintro ⟨R, hR⟩
      refine ⟨R * (↑(u⁻¹) : (ZMod p)[X]), ?_⟩
      rw [← hu, ← hR]
      congr 1
      calc
        R * (↑(u⁻¹) : (ZMod p)[X]) * (P * (u : (ZMod p)[X])) =
            R * P * ((↑(u⁻¹) : (ZMod p)[X]) * u) := by ring
        _ = R * P := by simp
    · rintro ⟨R, hR⟩
      refine ⟨R * (u : (ZMod p)[X]), ?_⟩
      rw [← hR, ← hu]
      congr 1
      ring
  have hD₂ : zmodCyclicCode n (EuclideanDomain.gcd 0 h) = E₂ :=
    hcode_eq _ _ (Associated.of_eq (EuclideanDomain.gcd_zero_left h))
  have hD₃ : zmodCyclicCode n (EuclideanDomain.gcd
      (((X ^ n - 1) / EuclideanDomain.gcd (X ^ n - 1) g) * 0) h) = E₂ := by
    simpa using hD₂
  have hD₄ : zmodCyclicCode n ((g * EuclideanDomain.lcm
      (EuclideanDomain.gcd (X ^ n - 1) 0) (EuclideanDomain.gcd (X ^ n - 1) h)) /
      EuclideanDomain.gcd (X ^ n - 1) 0) = E₁ := by
    have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ZMod p) (NeZero.ne n)).ne_zero
    let d0 := EuclideanDomain.gcd (X ^ n - 1) (0 : (ZMod p)[X])
    have hd0_ne : d0 ≠ 0 :=
      fun h ↦ hxn_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
    let L := EuclideanDomain.lcm d0 (EuclideanDomain.gcd (X ^ n - 1) h)
    have hS_ass : Associated L d0 := by
      refine associated_of_dvd_dvd ?_ (EuclideanDomain.dvd_lcm_left _ _)
      refine EuclideanDomain.lcm_dvd (dvd_refl _) ?_
      exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
        (Associated.of_eq (EuclideanDomain.gcd_zero_right (X ^ n - 1))).symm.dvd
    rcases hS_ass with ⟨u, hu⟩
    have hdiv_eq : (g * L) / d0 = g * (↑(u⁻¹) : (ZMod p)[X]) := by
      have h1 : g * L = d0 * (g * (↑(u⁻¹) : (ZMod p)[X])) := by
        have hlcm : L = d0 * (↑(u⁻¹) : (ZMod p)[X]) := by
          calc
            L = L * ((u : (ZMod p)[X]) * ↑(u⁻¹)) := by simp
            _ = (L * ↑u) * ↑(u⁻¹) := by ring
            _ = d0 * ↑(u⁻¹) := by rw [hu]
        rw [hlcm]; ring
      rw [h1, mul_div_cancel_left₀ _ hd0_ne]
    change zmodCyclicCode n ((g * L) / d0) = E₁
    rw [hdiv_eq]
    exact hcode_eq _ _ ⟨u, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
  rw [hD₂, hD₃, hD₄] at hthm
  refine le_trans ?_ hthm
  exact le_inf (le_inf inf_le_right inf_le_left) (inf_le_of_right_le le_sup_right)

end MinimumDistanceBounds

end Papers.arxiv_2301_00753

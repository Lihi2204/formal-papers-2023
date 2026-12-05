module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.WreathTensor
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import TauCeti.Data.ZMod.FinEquiv
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Irreducible Character Classification for $G \wr C_p$ and $G \wr C_2$

This module formalizes in Lean under standard Lean axioms the second half of Section 2.1 of
Eugenio Giannelli and Giada Volpato, *Sylow branching coefficients and hook partitions*
(`arXiv:2301.07580v1`):

1. **Induced base characters on $G \wr C_p$**: `wreathPrimeIndChar`, irreducibility for
   non-constant tuples, the complete irreducible character dichotomy
   `mem_irreducibleCharacters_cyclicWreath_prime_iff`, and singleton lying-over
   `irrLyingOver_cyclicWreath_prime_eq_singleton`.
2. **Irreducible characters of $G \wr C_2$**: `wreathIndChar`, vanishing outside `baseSubgroup`
   (`wreathIndChar_of_right_ne_one`), degree formulas (`wreathIndChar_one`, `wreathIndChar_one_eq`,
   `wreathExtendChar_one_zmodTwo`), base-element evaluation (`wreathIndChar_of_right_eq_one`),
   symmetry (`wreathIndChar_symm`), restriction constituents
   (`irreducibleConstituents_wreathIndChar_res_base`), unordered-pair uniqueness
   (`wreathIndChar_eq_iff`), disjointness from extended characters
   (`wreathExtendChar_ne_wreathIndChar`), and the complete classification
   `mem_irreducibleCharacters_cyclicWreath_two_iff`.

## Main declarations

* `Papers.arxiv_2301_07580.wreathPrimeIndChar`,
  `Papers.arxiv_2301_07580.mem_irreducibleCharacters_cyclicWreath_prime_iff`,
  `Papers.arxiv_2301_07580.irrLyingOver_cyclicWreath_prime_eq_singleton`.
* `Papers.arxiv_2301_07580.wreathIndChar`,
  `Papers.arxiv_2301_07580.wreathIndChar_mem_irreducibleCharacters`,
  `Papers.arxiv_2301_07580.wreathIndChar_eq_iff`,
  `Papers.arxiv_2301_07580.wreathExtendChar_ne_wreathIndChar`,
  `Papers.arxiv_2301_07580.wreathExtendChar_one_zmodTwo`,
  `Papers.arxiv_2301_07580.mem_irreducibleCharacters_cyclicWreath_two_iff`.

## Source correspondence

* Section 2.1 (`arXiv:2301.07580v1`, lines 150–170): `wreathPrimeIndChar`,
  `mem_irreducibleCharacters_cyclicWreath_prime_iff`, `wreathIndChar`,
  `wreathExtendChar_one_zmodTwo`, and `mem_irreducibleCharacters_cyclicWreath_two_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2301_07580

/-! ### Section 2.1 (Part II): Irreducible Characters of $G \wr C_p$ and $G \wr C_2$ -/

section WreathCyclic

private theorem isIrreducible_comp_iff_of_surjective {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ G V) {φ : H →* G}
    (hφ : Function.Surjective φ) :
    Representation.IsIrreducible (σ.comp φ) ↔ Representation.IsIrreducible σ :=
  φ.isIrreducible_comp_surjective_iff hφ σ

/-- Character on $G \wr C_p$ induced from
$b \mapsto \prod_{x \in \mathbb{Z}/p\mathbb{Z}} \varphi_x(b_x)$ on `baseSubgroup`. -/
noncomputable def wreathPrimeIndChar (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (φ : ZMod p → G → ℂ) :
    TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p) → ℂ :=
  let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)).FiniteIndex :=
    finiteIndex_baseSubgroup
  Subgroup.indClassFun
    (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p))
    (fun b ↦ ∏ x : ZMod p, φ x (b.1.left x))

/-- Unfolding identity for `wreathPrimeIndChar`. -/
theorem wreathPrimeIndChar_def (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (φ : ZMod p → G → ℂ) :
    wreathPrimeIndChar p φ =
      let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
          (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)).FiniteIndex :=
        finiteIndex_baseSubgroup
      Subgroup.indClassFun
        (TauCeti.PermutationWreathProduct.baseSubgroup
          (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p))
        (fun b ↦ ∏ x : ZMod p, φ x (b.1.left x)) := rfl

private noncomputable def cyclicBaseFDRep (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (U : ∀ _ : ZMod p, FDRep ℂ G) :
    FDRep ℂ (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)) :=
  (Action.res (FGModuleCat ℂ) TauCeti.PermutationWreathProduct.baseMulEquiv.toMonoidHom).obj
    (piExternalFDRep U)

private theorem simple_cyclicBaseFDRep (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (U : ∀ _ : ZMod p, FDRep ℂ G) (hU : ∀ x, Simple (U x)) : Simple (cyclicBaseFDRep p U) := by
  have _ : Simple (piExternalFDRep U) := simple_piExternalFDRep U hU
  rw [FDRep.simple_iff_isIrreducible]
  exact (isIrreducible_comp_iff_of_surjective _
    TauCeti.PermutationWreathProduct.baseMulEquiv.surjective).mpr
    (FDRep.isIrreducible_of_simple (piExternalFDRep U))

private theorem character_cyclicBaseFDRep (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (U : ∀ _ : ZMod p, FDRep ℂ G)
    (b : TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)) :
    (cyclicBaseFDRep p U).character b = ∏ x : ZMod p, (U x).character (b.1.left x) := by
  change (piExternalFDRep U).character (TauCeti.PermutationWreathProduct.baseMulEquiv b) = _
  rw [character_piExternalFDRep]; rfl

private theorem character_indFDRep_cyclicBaseFDRep (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (U : ∀ _ : ZMod p, FDRep ℂ G) :
    let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
        (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)).FiniteIndex :=
      finiteIndex_baseSubgroup
    (TauCeti.indFDRep (cyclicBaseFDRep p U)).character =
      wreathPrimeIndChar p (fun x ↦ (U x).character) := by
  dsimp only
  let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)).FiniteIndex :=
    finiteIndex_baseSubgroup
  rw [wreathPrimeIndChar_def]
  exact (Subgroup.indClassFun_ofFDRep_character
    (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p))
    (cyclicBaseFDRep p U)).symm.trans (by congr 1; funext b; exact character_cyclicBaseFDRep p U b)

private theorem character_indFDRep_cyclicBaseFDRep_inl (p : ℕ) [NeZero p] {G : Type*} [Group G]
    (U : ∀ _ : ZMod p, FDRep ℂ G) (f : ZMod p → G) :
    let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
        (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)).FiniteIndex :=
      finiteIndex_baseSubgroup
    (TauCeti.indFDRep (cyclicBaseFDRep p U)).character (SemidirectProduct.inl f) =
      ∑ c : ZMod p, ∏ x : ZMod p, (U (x - c)).character (f x) := by
  classical
  dsimp only
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  let _ : Fintype (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p) ⧸ B) :=
    Fintype.ofFinite _
  rw [show (TauCeti.indFDRep (cyclicBaseFDRep p U)).character (SemidirectProduct.inl f) =
      ∑ t : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p) ⧸ B,
        Function.indTerm (cyclicBaseFDRep p U).character (SemidirectProduct.inl f) t.out from by
    rw [TauCeti.character_indFDRep_sum_quotient]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Function.indTerm_apply]]
  let e : ZMod p ≃
      (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p) ⧸ B) :=
    Multiplicative.ofAdd.trans quotBaseEquivTop.toEquiv.symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let r : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p) :=
    SemidirectProduct.inr (Multiplicative.ofAdd c)
  have hmk : QuotientGroup.mk (s := B) r = e c :=
    quotBaseEquivTop.injective (by
      change r.right = quotBaseEquivTop (quotBaseEquivTop.symm (Multiplicative.ofAdd c))
      rw [quotBaseEquivTop.apply_symm_apply]; rfl)
  have hterm : Function.indTerm (cyclicBaseFDRep p U).character (SemidirectProduct.inl f)
      (e c).out = Function.indTerm (cyclicBaseFDRep p U).character (SemidirectProduct.inl f) r :=
    Function.indTerm_eq_of_mk_eq _
      (TauCeti.ClassFunction.mem_iff.mpr fun s t ↦ (cyclicBaseFDRep p U).char_conj s t)
      _ _ _ ((Quotient.out_eq' (e c)).trans hmk.symm)
  have hmem_out : (e c).out⁻¹ * SemidirectProduct.inl f * (e c).out ∈ B := by
    rw [TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff]; simp
  have hmem_r : r⁻¹ * SemidirectProduct.inl f * r ∈ B := by
    rw [TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff]; simp [r]
  rw [Function.indTerm_apply, Function.indTerm_apply, dite_eq_left hmem_out,
    dite_eq_left hmem_r] at hterm
  rw [Function.indTerm_apply, dite_eq_left hmem_out, hterm, character_cyclicBaseFDRep]
  have hconj : ∀ y : ZMod p, (r⁻¹ * SemidirectProduct.inl f * r).left y = f (c + y) := fun y ↦ by
    have hinl : r⁻¹ * SemidirectProduct.inl f * r =
        SemidirectProduct.inl ((mulAutArrow (Multiplicative.ofAdd c)⁻¹) f) := by
      have hr_inv : r⁻¹ = SemidirectProduct.inr (Multiplicative.ofAdd c)⁻¹ :=
        (map_inv SemidirectProduct.inr _).symm
      rw [hr_inv]
      change SemidirectProduct.inr (Multiplicative.ofAdd c)⁻¹ * SemidirectProduct.inl f *
          SemidirectProduct.inr (Multiplicative.ofAdd c) = _
      rw [← SemidirectProduct.inl_aut_inv, map_inv]
    rw [hinl, SemidirectProduct.left_inl,
      TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul, inv_inv]; rfl
  simp_rw [hconj]
  refine (Finset.prod_congr rfl fun y _ ↦ ?_).trans
    (Equiv.prod_comp (Equiv.addLeft c) (fun y ↦ (U (y - c)).character (f y)))
  change (U y).character (f (c + y)) = (U (c + y - c)).character (f (c + y))
  rw [add_sub_cancel_left]

private theorem simple_indFDRep_cyclicBaseFDRep_of_ne (p : ℕ) [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (U : ∀ _ : ZMod p, FDRep ℂ G)
    (hU : ∀ x, Simple (U x)) (hne : ∃ i j : ZMod p, (U i).character ≠ (U j).character) :
    let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
        (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)).FiniteIndex :=
      finiteIndex_baseSubgroup
    Simple (TauCeti.indFDRep (cyclicBaseFDRep p U)) := by
  classical
  dsimp only
  let _ : Fintype G := Fintype.ofFinite G
  let W_grp := TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  let _ : Finite W_grp := finite_permWreath
  let _ : Fintype W_grp := Fintype.ofFinite W_grp
  let _ : Finite B := Subtype.finite
  let _ : Invertible (Nat.card W_grp : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card B : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let A := cyclicBaseFDRep p U
  have _ : Simple A := simple_cyclicBaseFDRep p U hU
  have hG : IsUnit (Nat.card W_grp : ℂ) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hres : (B.resFDRep (TauCeti.indFDRep A)).character =
      ∑ c : ZMod p, (cyclicBaseFDRep p fun x ↦ U (x - c)).character := funext fun b ↦ by
    have hb : SemidirectProduct.inl (TauCeti.PermutationWreathProduct.baseMulEquiv b) = b.1 := by
      simpa using congrArg Subtype.val
        (TauCeti.PermutationWreathProduct.baseMulEquiv.symm_apply_apply b)
    change (TauCeti.indFDRep A).character b.1 = _
    rw [← hb, character_indFDRep_cyclicBaseFDRep_inl]
    simp only [Finset.sum_apply, character_cyclicBaseFDRep]; rfl
  have hpair_self : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep A))
      (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep A)) = 1 := by
    rw [TauCeti.characterPairing_indFDRep hG A (TauCeti.indFDRep A)]
    have hcf : TauCeti.ClassFunction.ofFDRep (B.resFDRep (TauCeti.indFDRep A)) =
        ∑ c : ZMod p, TauCeti.ClassFunction.ofFDRep (cyclicBaseFDRep p fun x ↦ U (x - c)) :=
      Subtype.ext (funext fun b ↦ by
        rw [TauCeti.ClassFunction.ofFDRep_apply, hres, Finset.sum_apply,
          Submodule.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun c _ ↦ (TauCeti.ClassFunction.ofFDRep_apply _ b).symm)
    rw [hcf, map_sum, Finset.sum_eq_single (0 : ZMod p)]
    · have h0 : (cyclicBaseFDRep p fun x : ZMod p ↦ U (x - 0)) = A := by simp [A]
      rw [h0]
      convert TauCeti.ClassFunction.characterPairing_ofFDRep_self A
    · intro c _ hc0
      have : Simple (cyclicBaseFDRep p fun x ↦ U (x - c)) :=
        simple_cyclicBaseFDRep p _ fun x ↦ hU (x - c)
      convert TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero A
        (cyclicBaseFDRep p fun x ↦ U (x - c)) ⟨fun e ↦ ?_⟩
      have hprod : ∀ f : ZMod p → G, (∏ x : ZMod p, (U x).character (f x)) =
          ∏ x : ZMod p, (U (x - c)).character (f x) := fun f ↦ by
        have hb := congrFun (FDRep.char_iso e)
          (TauCeti.PermutationWreathProduct.baseMulEquiv.symm f)
        have hl : A.character (TauCeti.PermutationWreathProduct.baseMulEquiv.symm f) =
            ∏ x : ZMod p, (U x).character (f x) := by rw [character_cyclicBaseFDRep]; rfl
        have hr : (cyclicBaseFDRep p fun x ↦ U (x - c)).character
            (TauCeti.PermutationWreathProduct.baseMulEquiv.symm f) =
            ∏ x : ZMod p, (U (x - c)).character (f x) := by rw [character_cyclicBaseFDRep]; rfl
        rwa [hl, hr] at hb
      have hshift : ∀ x : ZMod p, (U (x - c)).character = (U x).character := fun x ↦
        (eq_of_prod_irreducibleCharacters_eq
          (fun y ↦ have := hU y; FDRep.character_mem_irreducibleCharacters (U y))
          (fun y ↦ have := hU (y - c); FDRep.character_mem_irreducibleCharacters (U (y - c)))
          hprod x).symm
      have hiter : ∀ (n : ℕ) (x : ZMod p),
          (U (x - (n : ZMod p) * c)).character = (U x).character := fun n ↦
        Nat.recOn n (fun x ↦ by simp) fun n ih x ↦ by
          have hstep : x - ((n + 1 : ℕ) : ZMod p) * c = (x - (n : ZMod p) * c) - c := by
            push_cast; ring
          rw [hstep, hshift]; exact ih x
      obtain ⟨i, j, hij⟩ := hne
      let k : ℕ := ((j - i) * c⁻¹).val
      have hc_unit : IsUnit c := by
        have hcop : Nat.Coprime c.val p :=
          ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ hc0 <| by
            rw [← ZMod.natCast_zmod_val c, ZMod.natCast_eq_zero_iff]
            exact hdvd).symm
        rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
        exact hcop
      have hji : j - (k : ZMod p) * c = i := by
        rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit c hc_unit]; ring
      exact hij (by simpa [hji] using hiter k j)
    · intro h0; exact absurd (Finset.mem_univ (0 : ZMod p)) h0
  have hof : (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep A) : _ → ℂ) =
      (TauCeti.indFDRep A).character := funext (TauCeti.ClassFunction.ofFDRep_apply _)
  obtain ⟨M, hM, hMchar⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters
    (TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one
      (f := TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep A))
      (by rw [hof]; exact TauCeti.character_mem_virtualCharacters (TauCeti.indFDRep A))
      hpair_self (n := Module.finrank ℂ (TauCeti.indFDRep A))
      (by rw [TauCeti.ClassFunction.ofFDRep_apply, FDRep.char_one]))
  let _ := hM
  obtain ⟨eM⟩ := FDRep.nonempty_iso_of_character_eq (TauCeti.indFDRep A) M
    (hof.symm.trans hMchar.symm)
  exact Simple.of_iso eM

/-- **Irreducible character dichotomy for $G \wr C_p$** ($p$ prime). -/
theorem mem_irreducibleCharacters_cyclicWreath_prime_iff (p : ℕ) [Fact p.Prime]
    {G : Type*} [Group G] [Finite G]
    {θ : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p) → ℂ} :
    θ ∈ TauCeti.irreducibleCharacters ℂ
        (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) ↔
      (∃ φ ∈ TauCeti.irreducibleCharacters ℂ G,
        ∃ α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod p)),
          θ = wreathExtendChar φ α) ∨
      (∃ φ : ZMod p → G → ℂ, (∀ x, φ x ∈ TauCeti.irreducibleCharacters ℂ G) ∧
        (∃ i j : ZMod p, φ i ≠ φ j) ∧ θ = wreathPrimeIndChar p φ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Finite (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) :=
    finite_permWreath
  let _ : Fintype (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) :=
    Fintype.ofFinite _
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  let _ : Finite B := Subtype.finite
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Invertible (Nat.card B : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  constructor
  · intro hθ
    obtain ⟨M, hM, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hθ
    let _ := hM
    have hpos : 0 < Module.finrank ℂ (B.resFDRep M) :=
      Representation.IsIrreducible.finrank_pos (FDRep.isIrreducible_of_simple M)
    have hres_ne : (B.resFDRep M).character ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1
      rw [FDRep.char_one, Pi.zero_apply, Nat.cast_eq_zero] at h1
      omega
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ ∈ TauCeti.irreducibleConstituents ℂ (B.resFDRep M).character := by
      by_contra hcon
      push Not at hcon
      have hexp := TauCeti.character_eq_sum_nsmul_irreducibleCharacter (B.resFDRep M)
      have hzero : (B.resFDRep M).character = 0 := by
        rw [hexp]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot := hcon (TauCeti.irreducibleCharacter ℂ i)
        rw [TauCeti.mem_irreducibleConstituents_character_iff _
          (TauCeti.irreducibleCharacter_mem ℂ i)] at hnot
        push Not at hnot
        have hcf : (⟨TauCeti.irreducibleCharacter ℂ i,
            TauCeti.mem_classFunction_of_mem_irreducibleCharacters
              (TauCeti.irreducibleCharacter_mem ℂ i)⟩ : TauCeti.ClassFunction ℂ B) =
            TauCeti.ClassFunction.ofFDRep (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)) := by
          ext b; simp
        rw [hcf, TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank] at hnot
        have hrk : Module.finrank ℂ
            (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) ⟶ B.resFDRep M) = 0 := by
          exact_mod_cast hnot
        have hrk' : Module.finrank ℂ (Representation.IntertwiningMap (B.resFDRep M).ρ
            (TauCeti.irreducibleRepresentation ℂ i)) = 0 := by
          let W := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
          have hfin : Module.finrank ℂ (Representation.IntertwiningMap (B.resFDRep M).ρ
              (TauCeti.irreducibleRepresentation ℂ i)) =
              Module.finrank ℂ (B.resFDRep M ⟶ W) :=
            ((FDRep.forget₂HomLinearEquiv (B.resFDRep M) W).symm.trans
              (Rep.homLinearEquiv _ _)).symm.finrank_eq
          rw [hfin]
          have : Invertible (Nat.card B : ℂ) := inferInstance
          have hsymm := TauCeti.ClassFunction.characterPairing_symm
            (TauCeti.ClassFunction.ofFDRep (B.resFDRep M)) (TauCeti.ClassFunction.ofFDRep W)
          rw [TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
            TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank] at hsymm
          have hceq : (Module.finrank ℂ (B.resFDRep M ⟶ W) : ℂ) = ((0 : ℕ) : ℂ) := by
            rw [← hsymm, hrk, Nat.cast_zero]
          exact Nat.cast_injective hceq
        rw [hrk', zero_smul]
      exact hres_ne hzero
    obtain ⟨A₀, hA₀, hA₀char⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hψ)
    let _ := hA₀
    have hA₀res : Simple ((Action.res (FGModuleCat ℂ)
        TauCeti.PermutationWreathProduct.baseMulEquiv.symm.toMonoidHom).obj A₀) := by
      rw [FDRep.simple_iff_isIrreducible]
      exact (isIrreducible_comp_iff_of_surjective A₀.ρ
        TauCeti.PermutationWreathProduct.baseMulEquiv.symm.surjective).mpr
        (FDRep.isIrreducible_of_simple A₀)
    obtain ⟨U, hU, ⟨eU⟩⟩ := exists_iso_piExternalFDRep
      ((Action.res (FGModuleCat ℂ)
        TauCeti.PermutationWreathProduct.baseMulEquiv.symm.toMonoidHom).obj A₀)
    have hAchar : (cyclicBaseFDRep p U).character = ψ := by
      rw [← hA₀char]; funext b
      have he := congrFun (FDRep.char_iso eU) (TauCeti.PermutationWreathProduct.baseMulEquiv b)
      change (cyclicBaseFDRep p U).character b =
        A₀.character (TauCeti.PermutationWreathProduct.baseMulEquiv.symm
          (TauCeti.PermutationWreathProduct.baseMulEquiv b)) at he
      rwa [TauCeti.PermutationWreathProduct.baseMulEquiv.symm_apply_apply] at he
    by_cases hall : ∀ i j : ZMod p, (U i).character = (U j).character
    · have hpsi_eq : ψ = fun b : B ↦
          ∏ x : ZMod p, (U 0).character (TauCeti.PermutationWreathProduct.baseMulEquiv b x) := by
        rw [← hAchar]; funext b; rw [character_cyclicBaseFDRep]
        exact Finset.prod_congr rfl fun x _ ↦ by rw [hall x 0]; rfl
      have hM_over : M.character ∈ irrLyingOver B ψ :=
        mem_irrLyingOver_iff.mpr ⟨FDRep.character_mem_irreducibleCharacters M, hψ⟩
      rw [hpsi_eq, gallagher_wreathExtendChar
        (by have := hU 0; exact FDRep.character_mem_irreducibleCharacters (U 0))] at hM_over
      obtain ⟨α, hα, heq⟩ := hM_over
      exact Or.inl ⟨(U 0).character,
        by have := hU 0; exact FDRep.character_mem_irreducibleCharacters (U 0), α, hα, heq.symm⟩
    · push Not at hall
      have _ : Simple (TauCeti.indFDRep (cyclicBaseFDRep p U)) :=
        simple_indFDRep_cyclicBaseFDRep_of_ne p U hU hall
      have _ : Simple (cyclicBaseFDRep p U) := simple_cyclicBaseFDRep p U hU
      obtain ⟨f, hf⟩ := FDRep.liesOver_iff.mp
        ((character_mem_irrLyingOver_iff_liesOver B M (cyclicBaseFDRep p U)).mp
          (mem_irrLyingOver_iff.mpr ⟨FDRep.character_mem_irreducibleCharacters M, hAchar ▸ hψ⟩))
      let g : TauCeti.indFDRep (cyclicBaseFDRep p U) ⟶ M :=
        (FDRep.indResFDRepHomEquiv (cyclicBaseFDRep p U) M).symm f
      have hg : g ≠ 0 := fun h0 ↦ hf <| by
        have h1 := congrArg (FDRep.indResFDRepHomEquiv (cyclicBaseFDRep p U) M) h0
        change (FDRep.indResFDRepHomEquiv (cyclicBaseFDRep p U) M)
            ((FDRep.indResFDRepHomEquiv (cyclicBaseFDRep p U) M).symm f) =
            (FDRep.indResFDRepHomEquiv (cyclicBaseFDRep p U) M) 0 at h1
        rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
      have := CategoryTheory.isIso_of_hom_simple hg
      refine Or.inr ⟨fun x ↦ (U x).character,
        fun x ↦ by have := hU x; exact FDRep.character_mem_irreducibleCharacters (U x), hall, ?_⟩
      rw [← FDRep.char_iso (asIso g), character_indFDRep_cyclicBaseFDRep]
  · rintro (⟨φ, hφ, α, hα, rfl⟩ | ⟨φ, hφ, hne, rfl⟩)
    · exact wreathExtendChar_mem_irreducibleCharacters hφ hα
    · choose U hUsimple hUchar using fun x ↦ exists_simple_fdRep_of_mem_irreducibleCharacters (hφ x)
      have hfun : φ = fun x ↦ (U x).character := funext fun x ↦ (hUchar x).symm
      rw [hfun, ← character_indFDRep_cyclicBaseFDRep]
      obtain ⟨i, j, hij⟩ := hne
      have _ : Simple (TauCeti.indFDRep (cyclicBaseFDRep p U)) :=
        simple_indFDRep_cyclicBaseFDRep_of_ne p U hUsimple ⟨i, j, by rwa [hUchar i, hUchar j]⟩
      exact FDRep.character_mem_irreducibleCharacters _

/-- When $\varphi_0, \dots, \varphi_{p-1} \in \mathrm{Irr}(G)$ are not all equal,
`irrLyingOver baseSubgroup` of their external product is `{wreathPrimeIndChar p φ}`. -/
theorem irrLyingOver_cyclicWreath_prime_eq_singleton (p : ℕ) [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {φ : ZMod p → G → ℂ}
    (hφ : ∀ x, φ x ∈ TauCeti.irreducibleCharacters ℂ G)
    (hne : ∃ i j : ZMod p, φ i ≠ φ j) :
    let _ : Finite (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) :=
      finite_permWreath
    let _ : Fintype (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) :=
      Fintype.ofFinite _
    irrLyingOver
        (TauCeti.PermutationWreathProduct.baseSubgroup
          (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p))
        (fun b ↦ ∏ x : ZMod p, φ x (b.1.left x)) = {wreathPrimeIndChar p φ} := by
  let _ : Finite (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) :=
    finite_permWreath
  let _ : Fintype (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod p)) (ZMod p)) :=
    Fintype.ofFinite _
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod p)) (X := ZMod p)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  let _ : Finite B := Subtype.finite
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Invertible (Nat.card (TauCeti.PermutationWreathProduct G
      (Multiplicative (ZMod p)) (ZMod p)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  choose U hUsimple hUchar using fun x ↦ exists_simple_fdRep_of_mem_irreducibleCharacters (hφ x)
  have hfun : φ = fun x ↦ (U x).character := funext fun x ↦ (hUchar x).symm
  have hbase : (fun b : B ↦ ∏ x : ZMod p, φ x (b.1.left x)) = (cyclicBaseFDRep p U).character := by
    funext b; rw [hfun, character_cyclicBaseFDRep]
  obtain ⟨i, j, hij⟩ := hne
  have _ : Simple (cyclicBaseFDRep p U) := simple_cyclicBaseFDRep p U hUsimple
  have _ : Simple (TauCeti.indFDRep (cyclicBaseFDRep p U)) :=
    simple_indFDRep_cyclicBaseFDRep_of_ne p U hUsimple ⟨i, j, by rwa [hUchar i, hUchar j]⟩
  rw [hbase]
  change irrLyingOver B (cyclicBaseFDRep p U).character = _
  rw [irrLyingOver_eq_irreducibleConstituents_indFDRep,
    TauCeti.irreducibleConstituents_eq_singleton_of_mem
      (FDRep.character_mem_irreducibleCharacters _),
    character_indFDRep_cyclicBaseFDRep, hfun]

/-- Character $(\varphi_1 \times \varphi_2)\uparrow^{G \wr C_2}$ on $G \wr C_2$ induced from
$\varphi_1 \boxtimes \varphi_2$ on `baseSubgroup` $\simeq G \times G$. -/
noncomputable def wreathIndChar {G : Type*} [Group G] (φ₁ φ₂ : G → ℂ) :
    TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2) → ℂ :=
  let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)).FiniteIndex :=
    finiteIndex_baseSubgroup
  Subgroup.indClassFun
    (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2))
    (fun b ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1))

/-- Unfolding identity for `wreathIndChar`. -/
theorem wreathIndChar_def {G : Type*} [Group G] (φ₁ φ₂ : G → ℂ) :
    wreathIndChar φ₁ φ₂ =
      let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
          (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)).FiniteIndex :=
        finiteIndex_baseSubgroup
      Subgroup.indClassFun
        (TauCeti.PermutationWreathProduct.baseSubgroup
          (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2))
        (fun b ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) := rfl

/-- Bridge identifying `wreathIndChar φ₁ φ₂` with `wreathPrimeIndChar 2`. -/
theorem wreathIndChar_eq_wreathPrimeIndChar {G : Type*} [Group G] (φ₁ φ₂ : G → ℂ) :
    wreathIndChar φ₁ φ₂ = wreathPrimeIndChar 2 (fun x ↦ if x = 0 then φ₁ else φ₂) := by
  let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)).FiniteIndex :=
    finiteIndex_baseSubgroup
  rw [wreathIndChar_def, wreathPrimeIndChar_def]
  have hfn : (fun b : TauCeti.PermutationWreathProduct.baseSubgroup
        (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) ↦
      φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) =
      fun b ↦ ∏ x : ZMod 2, (if x = 0 then φ₁ else φ₂) (b.1.left x) := by
    funext b
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.prod_pair (by decide)]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]
  rw [hfn]

/-- `wreathIndChar φ₁ φ₂` vanishes on every element outside `baseSubgroup` (`w.right ≠ 1`). -/
@[simp, grind =]
theorem wreathIndChar_of_right_ne_one {G : Type*} [Group G] (φ₁ φ₂ : G → ℂ)
    {w : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2)}
    (hw : w.right ≠ 1) : wreathIndChar φ₁ φ₂ w = 0 := by
  classical
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  have hnot : w ∉ B := by rwa [TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff]
  rw [wreathIndChar_def, Subgroup.indClassFun_apply]
  refine Finset.sum_eq_zero fun t _ ↦ dite_eq_right fun hmem ↦ hnot ?_
  simpa [mul_assoc] using (inferInstance : B.Normal).conj_mem _ hmem t.out

/-- Degree of `wreathIndChar φ₁ φ₂` at `1`: $2 \cdot \varphi_1(1) \cdot \varphi_2(1)$. -/
@[simp, grind =]
theorem wreathIndChar_one {G : Type*} [Group G] (φ₁ φ₂ : G → ℂ) :
    wreathIndChar φ₁ φ₂ 1 = 2 * φ₁ 1 * φ₂ 1 := by
  classical
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : B.FiniteIndex := finiteIndex_baseSubgroup
  let _ : Fintype (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2) ⧸ B) :=
    Fintype.ofFinite _
  rw [wreathIndChar_def, Subgroup.indClassFun_eq_sum_of_smul_eq_self_mem B _ 1 Finset.univ
    (fun _ _ ↦ Finset.mem_univ _)]
  have hterm : ∀ t : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2) ⧸ B,
      Function.indTerm (fun b : B ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) 1 t.out =
        φ₁ 1 * φ₂ 1 := fun t ↦ by
    have h1 : t.out⁻¹ * (1 : TauCeti.PermutationWreathProduct G _ _) * t.out = 1 := by group
    have hmem1 : t.out⁻¹ * (1 : TauCeti.PermutationWreathProduct G _ _) * t.out ∈ B := by
      rw [h1]; exact B.one_mem
    rw [Function.indTerm_apply, dite_eq_left hmem1]
    simp only [h1, SemidirectProduct.one_left, Pi.one_apply]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card
      (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2) ⧸ B) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr quotBaseEquivTop.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcard]; push_cast; ring

/-- Degree of `wreathIndChar φ₁ φ₂` at `1`, grouped as
$2 \cdot (\varphi_1(1) \cdot \varphi_2(1))$. -/
theorem wreathIndChar_one_eq {G : Type*} [Group G] (φ₁ φ₂ : G → ℂ) :
    wreathIndChar φ₁ φ₂ 1 = 2 * (φ₁ 1 * φ₂ 1) := by
  rw [wreathIndChar_one, mul_assoc]

/-- Every complex irreducible character of $C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
evaluates to $1$ at the identity. -/
theorem apply_one_of_mem_irreducibleCharacters_zmodTwo {α : Multiplicative (ZMod 2) → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2))) : α 1 = 1 := by
  let _ : Invertible (Nat.card (Multiplicative (ZMod 2)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hα
  have hsq := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := Multiplicative (ZMod 2))
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcard] at hsq
  have hpos := TauCeti.characterDegree_pos ℂ i
  have hle := Finset.single_le_sum (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hdeg : TauCeti.characterDegree ℂ i = 1 := by nlinarith
  rw [TauCeti.irreducibleCharacter_one, hdeg, Nat.cast_one]

/-- For $\varphi : G \to \mathbb{C}$ and $\alpha \in \mathrm{Irr}(C_2)$, the value of
$\mathcal{X}(\varphi; \alpha)$ at `1` is $\varphi(1)^2$. -/
theorem wreathExtendChar_one_zmodTwo {G : Type*} [Group G]
    (φ : G → ℂ) {α : Multiplicative (ZMod 2) → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2))) :
    wreathExtendChar (H := Multiplicative (ZMod 2)) (X := ZMod 2) φ α 1 = φ 1 ^ 2 := by
  rw [wreathExtendChar_one, ZMod.card, apply_one_of_mem_irreducibleCharacters_zmodTwo hα, mul_one]

/-- Evaluation of `wreathIndChar φ₁ φ₂` on a base element (`w.right = 1`) for
$\varphi_1, \varphi_2 \in \mathrm{Irr}(G)$. -/
theorem wreathIndChar_of_right_eq_one {G : Type*} [Group G]
    {φ₁ φ₂ : G → ℂ} (h₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (h₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G)
    {w : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2)}
    (hw : w.right = 1) :
    wreathIndChar φ₁ φ₂ w = φ₁ (w.left 0) * φ₂ (w.left 1) + φ₁ (w.left 1) * φ₂ (w.left 0) := by
  let _ : (TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)).FiniteIndex :=
    finiteIndex_baseSubgroup
  obtain ⟨U₁, _, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters h₁
  obtain ⟨U₂, _, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters h₂
  let U : ZMod 2 → FDRep ℂ G := fun x ↦ if x = 0 then U₁ else U₂
  have hU : (fun x ↦ if x = (0 : ZMod 2) then U₁.character else U₂.character) =
      fun x ↦ (U x).character := funext fun x ↦ by by_cases hx : x = 0 <;> simp [U, hx]
  have hw_inl : w = SemidirectProduct.inl w.left := SemidirectProduct.ext rfl hw
  rw [wreathIndChar_eq_wreathPrimeIndChar, hU, ← character_indFDRep_cyclicBaseFDRep,
    hw_inl, character_indFDRep_cyclicBaseFDRep_inl]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  have h10 : ((0 : ZMod 2) - 1) = 1 := by decide
  have h11 : ((1 : ZMod 2) - 1) = 0 := by decide
  rw [sub_zero, sub_zero, h10, h11]; simp [U, mul_comm]

/-- Symmetry of `wreathIndChar` on irreducible characters of $G$. -/
theorem wreathIndChar_symm {G : Type*} [Group G]
    {φ₁ φ₂ : G → ℂ} (h₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (h₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G) :
    wreathIndChar φ₁ φ₂ = wreathIndChar φ₂ φ₁ := by
  funext w; by_cases hw : w.right = 1
  · rw [wreathIndChar_of_right_eq_one h₁ h₂ hw, wreathIndChar_of_right_eq_one h₂ h₁ hw]; ring
  · rw [wreathIndChar_of_right_ne_one _ _ hw, wreathIndChar_of_right_ne_one _ _ hw]

private theorem prod_zmodTwo_eq {α : Type*} [CommMonoid α] (f : ZMod 2 → α) :
    ∏ x : ZMod 2, f x = f 0 * f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.prod_pair (by decide)]

private noncomputable abbrev fintypeBaseSubgroup {G H : Type*} [Group G] [Finite G] [Group H]
    [Finite H] {X : Type} [Finite X] [MulAction H X] :
    Fintype (TauCeti.PermutationWreathProduct.baseSubgroup (D := G) (Q := H) (X := X)) :=
  @Fintype.ofFinite _ (@Subtype.finite _ finite_permWreath _)

/-- Irreducible constituents of `wreathIndChar φ₁ φ₂` restricted to `baseSubgroup`. -/
theorem irreducibleConstituents_wreathIndChar_res_base {G : Type*} [Group G] [Finite G]
    {φ₁ φ₂ : G → ℂ} (h₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (h₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G) :
    let B := TauCeti.PermutationWreathProduct.baseSubgroup
      (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
    let _ : Finite B := @Subtype.finite _ finite_permWreath _
    let _ : Fintype B := Fintype.ofFinite B
    TauCeti.irreducibleConstituents ℂ (wreathIndChar φ₁ φ₂ ∘ B.subtype) =
      {(fun b : B ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)),
       (fun b : B ↦ φ₂ (b.1.left 0) * φ₁ (b.1.left 1))} := by
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : Fintype B := fintypeBaseSubgroup
  let _ : Invertible (Nat.card B : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨U₁, hU₁, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters h₁
  obtain ⟨U₂, hU₂, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters h₂
  let _ := hU₁; let _ := hU₂
  let A₁₂ := cyclicBaseFDRep 2 (fun x ↦ if x = 0 then U₁ else U₂)
  let A₂₁ := cyclicBaseFDRep 2 (fun x ↦ if x = 0 then U₂ else U₁)
  have _ : Simple A₁₂ := simple_cyclicBaseFDRep 2 _ fun x ↦ by
    by_cases hx : x = 0 <;> simp [hx, hU₁, hU₂]
  have _ : Simple A₂₁ := simple_cyclicBaseFDRep 2 _ fun x ↦ by
    by_cases hx : x = 0 <;> simp [hx, hU₁, hU₂]
  have hchar₁₂ :
      A₁₂.character = fun b : B ↦ U₁.character (b.1.left 0) * U₂.character (b.1.left 1) := by
    funext b; rw [character_cyclicBaseFDRep, prod_zmodTwo_eq]; simp
  have hchar₂₁ :
      A₂₁.character = fun b : B ↦ U₂.character (b.1.left 0) * U₁.character (b.1.left 1) := by
    funext b; rw [character_cyclicBaseFDRep, prod_zmodTwo_eq]; simp
  have hres : wreathIndChar U₁.character U₂.character ∘ B.subtype = (A₁₂ ⊞ A₂₁).character := by
    funext b
    change wreathIndChar U₁.character U₂.character b.1 = _
    rw [wreathIndChar_of_right_eq_one h₁ h₂
      ((TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff b.1).mp b.2),
      FDRep.char_biprod, Pi.add_apply, hchar₁₂, hchar₂₁, mul_comm (U₁.character (b.1.left 1))]
  change TauCeti.irreducibleConstituents ℂ
      (wreathIndChar U₁.character U₂.character ∘ B.subtype) = _
  rw [hres, FDRep.char_biprod]
  change TauCeti.irreducibleConstituents ℂ (A₁₂.character + A₂₁.character) = _
  rw [TauCeti.irreducibleConstituents_add_character,
    TauCeti.irreducibleConstituents_eq_singleton_of_mem
      (FDRep.character_mem_irreducibleCharacters _),
    TauCeti.irreducibleConstituents_eq_singleton_of_mem
      (FDRep.character_mem_irreducibleCharacters _),
    hchar₁₂, hchar₂₁]
  ext f; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto

private theorem basePairChar_eq_iff {G : Type*} [Group G] [Finite G]
    {φ₁ φ₂ ψ₁ ψ₂ : G → ℂ}
    (hφ₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hφ₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hψ₁ : ψ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hψ₂ : ψ₂ ∈ TauCeti.irreducibleCharacters ℂ G) :
    ((fun b : TauCeti.PermutationWreathProduct.baseSubgroup
          (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2) ↦
        φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) =
      fun b ↦ ψ₁ (b.1.left 0) * ψ₂ (b.1.left 1)) ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hprod : ∀ f : ZMod 2 → G,
      (∏ x : ZMod 2, (if x = 0 then φ₁ else φ₂) (f x)) =
        ∏ x : ZMod 2, (if x = 0 then ψ₁ else ψ₂) (f x) := fun f ↦ by
    rw [prod_zmodTwo_eq, prod_zmodTwo_eq]
    simpa using congrFun heq (TauCeti.PermutationWreathProduct.baseMulEquiv.symm f)
  have h0 := eq_of_prod_irreducibleCharacters_eq
    (fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hφ₁, hφ₂])
    (fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hψ₁, hψ₂]) hprod 0
  have h1 := eq_of_prod_irreducibleCharacters_eq
    (fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hφ₁, hφ₂])
    (fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hψ₁, hψ₂]) hprod 1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- For distinct $\varphi_1 \ne \varphi_2 \in \mathrm{Irr}(G)$, `wreathIndChar φ₁ φ₂` is an
irreducible character of $G \wr C_2$. -/
theorem wreathIndChar_mem_irreducibleCharacters {G : Type*} [Group G] [Finite G]
    {φ₁ φ₂ : G → ℂ} (h₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (h₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G) (hne : φ₁ ≠ φ₂) :
    wreathIndChar φ₁ φ₂ ∈ TauCeti.irreducibleCharacters ℂ
      (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [wreathIndChar_eq_wreathPrimeIndChar, mem_irreducibleCharacters_cyclicWreath_prime_iff]
  exact Or.inr ⟨fun x ↦ if x = 0 then φ₁ else φ₂,
    fun x ↦ by by_cases hx : x = 0 <;> simp [hx, h₁, h₂], ⟨0, 1, by simpa using hne⟩, rfl⟩

/-- Unordered-pair equality characterization for `wreathIndChar` on $\mathrm{Irr}(G)$. -/
theorem wreathIndChar_eq_iff {G : Type*} [Group G] [Finite G]
    {φ₁ φ₂ ψ₁ ψ₂ : G → ℂ}
    (hφ₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hφ₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hψ₁ : ψ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hψ₂ : ψ₂ ∈ TauCeti.irreducibleCharacters ℂ G) :
    wreathIndChar φ₁ φ₂ = wreathIndChar ψ₁ ψ₂ ↔
      (φ₁ = ψ₁ ∧ φ₂ = ψ₂) ∨ (φ₁ = ψ₂ ∧ φ₂ = ψ₁) := by
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : Fintype B := fintypeBaseSubgroup
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl)
    (fun ⟨rfl, rfl⟩ ↦ wreathIndChar_symm hψ₂ hψ₁)⟩
  have hset := congrArg (fun f ↦ TauCeti.irreducibleConstituents ℂ (f ∘ B.subtype)) heq
  rw [irreducibleConstituents_wreathIndChar_res_base hφ₁ hφ₂,
    irreducibleConstituents_wreathIndChar_res_base hψ₁ hψ₂] at hset
  have hmem : (fun b : B ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) ∈
      ({(fun b : B ↦ ψ₁ (b.1.left 0) * ψ₂ (b.1.left 1)),
       (fun b : B ↦ ψ₂ (b.1.left 0) * ψ₁ (b.1.left 1))} : Set (B → ℂ)) := by
    rw [← hset]; exact Set.mem_insert _ _
  rcases hmem with h | h
  · exact Or.inl ((basePairChar_eq_iff hφ₁ hφ₂ hψ₁ hψ₂).mp h)
  · exact Or.inr ((basePairChar_eq_iff hφ₁ hφ₂ hψ₂ hψ₁).mp (Set.mem_singleton_iff.mp h))

/-- Disjointness of extended and induced irreducible characters on $G \wr C_2$. -/
theorem wreathExtendChar_ne_wreathIndChar {G : Type*} [Group G] [Finite G]
    {φ φ₁ φ₂ : G → ℂ} {α : Multiplicative (ZMod 2) → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)))
    (hφ₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ G)
    (hφ₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ G) (hne : φ₁ ≠ φ₂) :
    wreathExtendChar (H := Multiplicative (ZMod 2)) (X := ZMod 2) φ α ≠ wreathIndChar φ₁ φ₂ := by
  intro heq
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ
  let _ := hV
  let B := TauCeti.PermutationWreathProduct.baseSubgroup
    (D := G) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : Fintype B := fintypeBaseSubgroup
  let _ : Invertible (Nat.card B : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hα1 : α 1 = 1 := apply_one_of_mem_irreducibleCharacters_zmodTwo hα
  let A := cyclicBaseFDRep 2 (fun _ ↦ V)
  have _ : Simple A := simple_cyclicBaseFDRep 2 _ fun _ ↦ hV
  have hresA : wreathExtendChar (H := Multiplicative (ZMod 2)) (X := ZMod 2) V.character α ∘
      B.subtype = A.character := funext fun b ↦ by
    have hb : b.1.right = 1 :=
      (TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff b.1).mp b.2
    have hbinl : SemidirectProduct.inl b.1.left = b.1 := SemidirectProduct.ext rfl hb.symm
    change wreathTensorExtChar V.character b.1 * α b.1.right = A.character b
    rw [hb, hα1, mul_one, ← hbinl, wreathTensorExtChar_inl, character_cyclicBaseFDRep]
  have hAchar : A.character = fun b : B ↦ V.character (b.1.left 0) * V.character (b.1.left 1) := by
    funext b; rw [character_cyclicBaseFDRep, prod_zmodTwo_eq]
  have hset := congrArg (fun f ↦ TauCeti.irreducibleConstituents ℂ (f ∘ B.subtype)) heq
  rw [hresA,
    TauCeti.irreducibleConstituents_eq_singleton_of_mem
      (FDRep.character_mem_irreducibleCharacters _),
    hAchar, irreducibleConstituents_wreathIndChar_res_base hφ₁ hφ₂] at hset
  have hmem : (fun b : B ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) ∈
      ({fun b : B ↦ V.character (b.1.left 0) * V.character (b.1.left 1)} : Set (B → ℂ)) := by
    rw [hset]; exact Set.mem_insert _ _
  obtain ⟨rfl, rfl⟩ := (basePairChar_eq_iff hφ₁ hφ₂ hφ hφ).mp (Set.mem_singleton_iff.mp hmem)
  exact hne rfl

/-- **Complete classification of complex irreducible characters of $G \wr C_2$**. -/
theorem mem_irreducibleCharacters_cyclicWreath_two_iff {G : Type*} [Group G] [Finite G]
    {θ : TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2) → ℂ} :
    θ ∈ TauCeti.irreducibleCharacters ℂ
        (TauCeti.PermutationWreathProduct G (Multiplicative (ZMod 2)) (ZMod 2)) ↔
      (∃ φ ∈ TauCeti.irreducibleCharacters ℂ G,
        ∃ α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)),
          θ = wreathExtendChar φ α) ∨
      (∃ φ₁ ∈ TauCeti.irreducibleCharacters ℂ G,
        ∃ φ₂ ∈ TauCeti.irreducibleCharacters ℂ G,
          φ₁ ≠ φ₂ ∧ θ = wreathIndChar φ₁ φ₂) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_irreducibleCharacters_cyclicWreath_prime_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, ⟨i, j, hij⟩, rfl⟩
    have h01 : φ 0 ≠ φ 1 := fun heq ↦ hij <| by
      fin_cases i <;> fin_cases j <;> first | exact rfl | exact heq | exact heq.symm
    refine ⟨φ 0, hφ 0, φ 1, hφ 1, h01, ?_⟩
    rw [wreathIndChar_eq_wreathPrimeIndChar]; congr 1; funext x; fin_cases x <;> rfl
  · rintro ⟨φ₁, hφ₁, φ₂, hφ₂, hne, rfl⟩
    exact ⟨fun x ↦ if x = 0 then φ₁ else φ₂,
      fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hφ₁, hφ₂],
      ⟨0, 1, by simpa using hne⟩, wreathIndChar_eq_wreathPrimeIndChar φ₁ φ₂⟩

end WreathCyclic

end Papers.arxiv_2301_07580

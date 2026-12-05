module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Bhuniya, Puja Sarkar, "On the
   Jacobson radical and semisimplicity of a semiring", arXiv:2306.16417,
   https://arxiv.org/abs/2306.16417. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16417.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.NonUnitalSubsemiring.Basic
import Papers.arxiv_2306_16417.PrimitiveSemirings

/-!
# Subdirect Product Structure and Endomorphism Semirings

This module formalizes the second half of Section 4 of A. K. Bhuniya and Puja Sarkar, *"On the
Jacobson radical and semisimplicity of a semiring"* (`arXiv:2306.16417`, `main.tex` lines 497–556),
establishing subdirect product decompositions for `m`-semisimple, `s`-semisimple, and commutative
`s`-semisimple semirings, the `s`-semisimplicity of `ℕ`, Schur's lemma for simple semimodules, the
faithful 1-fold transitive representation of `s`-primitive semirings, the max-plus endomorphism
counterexample to its converse, and the sufficiency of 1-fold transitivity for `m`-primitivity under
standard Lean axioms.

## Main declarations

- `isMSemisimple_iff_subdirectProduct`, `isSSemisimple_iff_subdirectProduct`: characterization of
  `m`-semisimple and `s`-semisimple semirings as subdirect products of primitive semirings
  (`main.tex` Theorem 4.7).
- `comm_isSSemisimple_iff_subdirectProduct`: commutative `s`-semisimple semirings as subdirect
  products of copies of `BooleanSemifield` and fields (`main.tex` Corollary 4.8).
- `natPrimeIdeal`, `natPrimeBourneCon`, `natPrimeBourneCon_isSRegular`, `nat_isSSemisimple`,
  `nat_subdirectProduct_zmod`: `s`-semisimplicity of `ℕ` via prime Bourne congruences
  (`main.tex` Example 4.9).
- `simpleSemimodule_end_isDivisionSemiring`: Schur's lemma for simple right semimodules
  (`main.tex` line 527).
- `nonUnital_isSPrimitive_op_iso_oneFoldTransitive`, `isSPrimitive_op_iso_oneFoldTransitive`:
  representation of `Sᵐᵒᵖ` as a 1-fold transitive endomorphism subsemiring
  (`main.tex` Theorem 4.10).
- `maxPlusSemifield_end_not_isSPrimitive`: failure of the converse for `MaxPlusSemifield`
  (`main.tex` line 545).
- `oneFoldTransitive_op_isMPrimitive`: `m`-primitivity of the opposite of a 1-fold transitive
  endomorphism subsemiring over a division semiring (`main.tex` Theorem 4.11).
-/

namespace Papers.arxiv_2306_16417

universe u v

public section

@[instance_reducible]
private def comapRightSemimodule {S T M : Type*} [NonUnitalSemiring S] [NonUnitalSemiring T]
    [AddCommMonoid M] [RightSemimodule T M] (f : S →ₙ+* T) : RightSemimodule S M where
  rsmul m s := rsmul m (f s)
  add_rsmul m₁ m₂ s := add_rsmul m₁ m₂ (f s)
  rsmul_add m s₁ s₂ := by rw [map_add, rsmul_add]
  rsmul_mul m s₁ s₂ := by rw [map_mul, rsmul_mul]
  rsmul_zero m := by rw [map_zero, rsmul_zero]
  zero_rsmul s := zero_rsmul (f s)

private def quotientFamilyHom {S : Type*} [NonUnitalSemiring S] (P : RingCon S → Prop) :
    S →ₙ+* ∀ i : {σ : RingCon S // P σ}, i.1.Quotient where
  toFun s i := (s : i.1.Quotient)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def projFamilyHom {ι : Type*} (F : ι → Type*) [∀ i, NonUnitalSemiring (F i)] (i : ι) :
    (∀ j, F j) →ₙ+* F i where
  toFun f := f i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-! ### Theorem 4.7 & Corollary 4.8: Subdirect product decompositions (`main.tex` lines 497–512) -/

/-- A non-unital semiring `S` is `m`-semisimple if and only if it is a subdirect product of
`m`-primitive semirings. -/
theorem isMSemisimple_iff_subdirectProduct {S : Type u} [NonUnitalSemiring S] :
    IsMSemisimple S ↔
      ∃ (ι : Type u) (F : ι → Type u) (_ : ∀ i, NonUnitalSemiring (F i)),
        (∀ i, IsMPrimitive (F i)) ∧ IsSubdirectProduct S F := by
  refine ⟨fun hss ↦ ?_, fun ⟨ι, F, _, hprim, hsub⟩ ↦ ?_⟩
  · let ι : Type u := {σ : RingCon S // IsMPrimitive σ.Quotient}
    refine ⟨ι, fun i ↦ i.1.Quotient, fun _ ↦ inferInstance, fun i ↦ i.2, ?_⟩
    rw [isSubdirectProduct_def]
    refine ⟨quotientFamilyHom (fun σ ↦ IsMPrimitive σ.Quotient), fun a b hab ↦ ?_, fun i q ↦ ?_⟩
    · rw [isMSemisimple_iff, RingCon.ext_iff] at hss
      have hrad : radM S a b := by
        rw [radM_apply]
        intro M _ _ hM
        have hprim_ann : IsMPrimitive (ann S M).Quotient :=
          (isMPrimitive_quotient_iff_exists_ann (ann S M)).mpr
            ⟨M, inferInstance, inferInstance, hM, rfl⟩
        exact Quotient.exact (congrFun hab ⟨ann S M, hprim_ann⟩)
      simpa using (hss a b).mp hrad
    · obtain ⟨s, rfl⟩ := Quotient.exists_rep q
      exact ⟨s, rfl⟩
  · rw [isSubdirectProduct_def] at hsub
    rcases hsub with ⟨φ, hinj, hsurj⟩
    rw [isMSemisimple_iff, RingCon.ext_iff]
    intro a b
    simp only [radM_apply, RingCon.coe_bot]
    refine ⟨fun hrad ↦ hinj (funext fun i ↦ ?_), fun heq M _ _ _ ↦ heq ▸ (ann S M).refl b⟩
    have hi := hprim i
    rw [isMPrimitive_def] at hi
    rcases hi with ⟨M, hadd, _, hmin, hfaith⟩
    let ψi : S →ₙ+* F i := (projFamilyHom F i).comp φ
    let _ : RightSemimodule S M := comapRightSemimodule ψi
    have hminS : IsMinimalSemimodule S M := by
      rw [isMinimalSemimodule_def] at hmin ⊢
      refine ⟨?_, fun N ↦ ?_⟩
      · rcases hmin.1 with ⟨m, fi, hmfi⟩
        obtain ⟨s, hs⟩ := hsurj i fi
        dsimp only at hs
        refine ⟨m, s, ?_⟩
        change rsmul m (φ s i) ≠ 0
        rw [hs]
        exact hmfi
      · let Ni : RightSubsemimodule (F i) M :=
          { carrier := N
            zero_mem' := N.zero_mem
            add_mem' := fun ha hb ↦ N.add_mem ha hb
            rsmul_mem' := fun fi hm ↦ by
              obtain ⟨s, rfl⟩ := hsurj i fi
              exact N.rsmul_mem s hm }
        rcases hmin.2 Ni with hbot | htop
        · left; ext m; exact SetLike.ext_iff.mp hbot m
        · right; ext m; exact SetLike.ext_iff.mp htop m
    have hannS : ann S M a b := hrad M hminS
    rw [ann_apply] at hannS
    rw [isFaithfulSemimodule_iff] at hfaith
    exact hfaith (φ a i) (φ b i) hannS

/-- A non-unital semiring `S` is `s`-semisimple if and only if it is a subdirect product of
`s`-primitive semirings. -/
theorem isSSemisimple_iff_subdirectProduct {S : Type u} [NonUnitalSemiring S] :
    IsSSemisimple S ↔
      ∃ (ι : Type u) (F : ι → Type u) (_ : ∀ i, NonUnitalSemiring (F i)),
        (∀ i, IsSPrimitive (F i)) ∧ IsSubdirectProduct S F := by
  refine ⟨fun hss ↦ ?_, fun ⟨ι, F, _, hprim, hsub⟩ ↦ ?_⟩
  · let ι : Type u := {σ : RingCon S // IsSPrimitive σ.Quotient}
    refine ⟨ι, fun i ↦ i.1.Quotient, fun _ ↦ inferInstance, fun i ↦ i.2, ?_⟩
    rw [isSubdirectProduct_def]
    refine ⟨quotientFamilyHom (fun σ ↦ IsSPrimitive σ.Quotient), fun a b hab ↦ ?_, fun i q ↦ ?_⟩
    · rw [isSSemisimple_iff, RingCon.ext_iff] at hss
      have hrad : radS S a b := by
        rw [radS_apply]
        intro M _ _ hM
        have hprim_ann : IsSPrimitive (ann S M).Quotient :=
          (isSPrimitive_quotient_iff_exists_ann (ann S M)).mpr
            ⟨M, inferInstance, inferInstance, hM, rfl⟩
        exact Quotient.exact (congrFun hab ⟨ann S M, hprim_ann⟩)
      simpa using (hss a b).mp hrad
    · obtain ⟨s, rfl⟩ := Quotient.exists_rep q
      exact ⟨s, rfl⟩
  · rw [isSubdirectProduct_def] at hsub
    rcases hsub with ⟨φ, hinj, hsurj⟩
    rw [isSSemisimple_iff, RingCon.ext_iff]
    intro a b
    simp only [radS_apply, RingCon.coe_bot]
    refine ⟨fun hrad ↦ hinj (funext fun i ↦ ?_), fun heq M _ _ _ ↦ heq ▸ (ann S M).refl b⟩
    have hi := hprim i
    rw [isSPrimitive_def] at hi
    rcases hi with ⟨M, hadd, _, hsimp, hfaith⟩
    let ψi : S →ₙ+* F i := (projFamilyHom F i).comp φ
    let _ : RightSemimodule S M := comapRightSemimodule ψi
    have hsimpS : IsSimpleSemimodule S M := by
      rw [isSimpleSemimodule_def, isMinimalSemimodule_def] at hsimp ⊢
      refine ⟨⟨?_, fun N ↦ ?_⟩, fun θ ↦ ?_⟩
      · rcases hsimp.1.1 with ⟨m, fi, hmfi⟩
        obtain ⟨s, hs⟩ := hsurj i fi
        dsimp only at hs
        refine ⟨m, s, ?_⟩
        change rsmul m (φ s i) ≠ 0
        rw [hs]
        exact hmfi
      · let Ni : RightSubsemimodule (F i) M :=
          { carrier := N
            zero_mem' := N.zero_mem
            add_mem' := fun ha hb ↦ N.add_mem ha hb
            rsmul_mem' := fun fi hm ↦ by
              obtain ⟨s, rfl⟩ := hsurj i fi
              exact N.rsmul_mem s hm }
        rcases hsimp.1.2 Ni with hbot | htop
        · left; ext m; exact SetLike.ext_iff.mp hbot m
        · right; ext m; exact SetLike.ext_iff.mp htop m
      · let θi : RightSemimoduleCon (F i) M :=
          { r := θ
            iseqv := θ.iseqv
            add' := fun h₁ h₂ ↦ θ.add h₁ h₂
            rsmul' := fun fi h ↦ by
              obtain ⟨s, rfl⟩ := hsurj i fi
              exact θ.rsmul_compat s h }
        rcases hsimp.2 θi with hbot | htop
        · left; ext m₁ m₂
          exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon (F i) M ↦ φ m₁ m₂) hbot)
        · right; ext m₁ m₂
          exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon (F i) M ↦ φ m₁ m₂) htop)
    have hannS : ann S M a b := hrad M hsimpS
    rw [ann_apply] at hannS
    rw [isFaithfulSemimodule_iff] at hfaith
    exact hfaith (φ a i) (φ b i) hannS

/-- A commutative non-unital semiring `S` is `s`-semisimple if and only if it is a subdirect
product of a family of semirings each of which is either isomorphic to `BooleanSemifield` or is
a field. -/
theorem comm_isSSemisimple_iff_subdirectProduct {S : Type u} [inst : NonUnitalCommSemiring S] :
    IsSSemisimple S ↔
      ∃ (ι : Type u) (F : ι → Type u) (instF : ∀ i, NonUnitalSemiring (F i)),
        (∀ i, Nonempty (F i ≃+* BooleanSemifield) ∨
          ∃ fld : Field (F i), (@Field.toSemifield (F i) fld).toNonUnitalSemiring = instF i) ∧
        @IsSubdirectProduct ι S _ F instF := by
  refine ⟨fun hss ↦ ?_, fun ⟨ι, F, instF, hchar, hsub⟩ ↦ ?_⟩
  · let ι : Type u := {σ : RingCon S // IsSPrimitive σ.Quotient}
    refine ⟨ι, fun i ↦ i.1.Quotient, fun _ ↦ inferInstance, fun i ↦ ?_, ?_⟩
    · exact comm_isSPrimitive_iff_boolean_or_field.mp i.2
    · rw [isSubdirectProduct_def]
      refine ⟨quotientFamilyHom (fun σ ↦ IsSPrimitive σ.Quotient), fun a b hab ↦ ?_, fun i q ↦ ?_⟩
      · rw [isSSemisimple_iff, RingCon.ext_iff] at hss
        have hrad : radS S a b := by
          rw [radS_apply]
          intro M _ _ hM
          have hprim_ann : IsSPrimitive (ann S M).Quotient :=
            (isSPrimitive_quotient_iff_exists_ann (ann S M)).mpr
              ⟨M, inferInstance, inferInstance, hM, rfl⟩
          exact Quotient.exact (congrFun hab ⟨ann S M, hprim_ann⟩)
        simpa using (hss a b).mp hrad
      · obtain ⟨s, rfl⟩ := Quotient.exists_rep q
        exact ⟨s, rfl⟩
  · rw [isSSemisimple_iff_subdirectProduct]
    refine ⟨ι, F, instF, fun i ↦ ?_, hsub⟩
    rcases hchar i with he | ⟨fld, hfld⟩
    · obtain ⟨e⟩ := he
      let _ : NonUnitalCommSemiring (F i) :=
        { instF i with mul_comm := fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm]) }
      exact comm_isSPrimitive_iff_boolean_or_field.mpr (Or.inl ⟨e⟩)
    · exact (congrArg (@IsSPrimitive (F i)) hfld).mp (@field_isSPrimitive (F i) fld)

/-! ### Example 4.9: `ℕ` is `s`-semisimple (`main.tex` lines 515–519) -/

/-- The principal two-sided ideal `pℕ` of `ℕ`. -/
def natPrimeIdeal (p : ℕ) : TwoSidedIdeal ℕ where
  carrier := {n : ℕ | p ∣ n}
  zero_mem' := dvd_zero p
  add_mem' := fun ha hb ↦ Nat.dvd_add ha hb
  mul_mem_right' := fun s ha ↦ dvd_mul_of_dvd_left ha s
  mul_mem_left' := fun {s _} ha ↦ dvd_mul_of_dvd_right ha s

/-- The Bourne congruence `σ_{pℕ}` on `ℕ` induced by `pℕ`. -/
def natPrimeBourneCon (p : ℕ) : RingCon ℕ :=
  (natPrimeIdeal p).bourneRingCon

/-- Characterization of `natPrimeBourneCon p a b` as `∃ u v : ℕ, a + p * u = b + p * v`. -/
theorem natPrimeBourneCon_apply (p a b : ℕ) :
    natPrimeBourneCon p a b ↔ ∃ u v : ℕ, a + p * u = b + p * v := by
  unfold natPrimeBourneCon
  rw [TwoSidedIdeal.bourneRingCon_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨i₁, ⟨u, rfl⟩, i₂, ⟨v, rfl⟩, h⟩
    exact ⟨u, v, h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨p * u, ⟨u, rfl⟩, p * v, ⟨v, rfl⟩, h⟩

/-- `natPrimeBourneCon p a b` holds if and only if `a ≡ b [MOD p]`. -/
theorem natPrimeBourneCon_iff_modEq (p a b : ℕ) :
    natPrimeBourneCon p a b ↔ a ≡ b [MOD p] := by
  rw [natPrimeBourneCon_apply, Nat.ModEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, h⟩
    have hmod := congrArg (· % p) h
    simpa [Nat.add_mul_mod_self_left] using hmod
  · intro hmod
    refine ⟨b / p, a / p, ?_⟩
    have ha : p * (a / p) + a % p = a := Nat.div_add_mod a p
    have hb : p * (b / p) + b % p = b := Nat.div_add_mod b p
    omega

/-- For every prime `p`, the Bourne congruence `σ_{pℕ}` is an `s`-regular congruence on `ℕ`. -/
theorem natPrimeBourneCon_isSRegular {p : ℕ} (hp : Nat.Prime p) :
    (ringConToRightCon (natPrimeBourneCon p)).IsSRegular := by
  let ρ := ringConToRightCon (natPrimeBourneCon p)
  rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def, RightIdeal.isMaximalSaturated_def]
  have hreg : ρ.IsRegular := by
    rw [RightCon.isRegular_def]
    exact ⟨1, fun s ↦ by rw [one_mul]; exact ρ.refl s⟩
  have hzero_iff : ∀ n : ℕ, n ∈ RightIdeal.zeroIdeal ρ ↔ p ∣ n := by
    intro n
    rw [RightIdeal.mem_zeroIdeal_iff, ringConToRightCon_apply, natPrimeBourneCon_iff_modEq,
      Nat.modEq_zero_iff_dvd]
  have hzero_ne : RightIdeal.zeroIdeal ρ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ) ∈ (⊤ : RightIdeal ℕ) := RightIdeal.mem_top 1
    rw [← htop, hzero_iff] at h1
    exact hp.not_dvd_one h1
  refine ⟨⟨hreg, ?_, fun φ _ hle ↦ ?_⟩, RightIdeal.zeroIdeal_isSaturated ρ, hzero_ne, ?_⟩
  · intro htop
    have h1 : ringConToRightCon (natPrimeBourneCon p) 1 0 := by
      rw [htop]
      trivial
    rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq, Nat.modEq_zero_iff_dvd] at h1
    exact hp.not_dvd_one h1
  · by_cases hφ : φ = ρ
    · exact Or.inl hφ
    · right
      have hex : ∃ x y : ℕ, φ x y ∧ ¬ ρ x y := by
        by_contra hall
        push Not at hall
        apply hφ
        ext x y
        exact ⟨fun h ↦ hall x y h, fun h ↦ hle h⟩
      rcases hex with ⟨x, y, hφxy, hnρxy⟩
      have hρx : ρ (x % p) x := by
        change ringConToRightCon (natPrimeBourneCon p) (x % p) x
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq]
        exact Nat.mod_modEq x p
      have hρy : ρ (y % p) y := by
        change ringConToRightCon (natPrimeBourneCon p) (y % p) y
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq]
        exact Nat.mod_modEq y p
      have hφrem : φ (x % p) (y % p) := φ.trans (hle hρx) (φ.trans hφxy (φ.symm (hle hρy)))
      have hne_rem : x % p ≠ y % p := by
        intro heq
        apply hnρxy
        exact ρ.trans (ρ.symm hρx) (ρ.trans (heq ▸ ρ.refl (x % p)) hρy)
      have hlt_ordered : ∃ r₁ r₂ : ℕ, r₁ < r₂ ∧ r₂ < p ∧ φ r₁ r₂ := by
        rcases lt_or_gt_of_ne hne_rem with hlt | hgt
        · exact ⟨x % p, y % p, hlt, Nat.mod_lt y hp.pos, hφrem⟩
        · exact ⟨y % p, x % p, hgt, Nat.mod_lt x hp.pos, φ.symm hφrem⟩
      rcases hlt_ordered with ⟨r₁, r₂, hr₁₂, hr₂p, hφr⟩
      let d := r₂ - r₁
      have hd_pos : 0 < d := by omega
      have hd_lt : d < p := by omega
      have hr₂_eq : r₂ = r₁ + d := by omega
      have hφ_mult : ∀ k : ℕ, φ r₁ (r₁ + k * d) := by
        intro k
        induction k with
        | zero => simp [φ.refl r₁]
        | succ k ih =>
          have hstep : φ (r₁ + k * d) (r₁ + k * d + d) := by
            have h1 := φ.add_right (k * d) (hr₂_eq ▸ hφr)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
          have hgoal : r₁ + (k + 1) * d = r₁ + k * d + d := by ring
          rw [hgoal]
          exact φ.trans ih hstep
      have hcop : Nat.Coprime d p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
      have hflt : d ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
      have hp_pos : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.one_lt
      let k := d ^ (p - 2)
      have hkd : k * d ≡ 1 [MOD p] := by
        have hpow : k * d = d ^ (p - 1) := by
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this, pow_succ]
        rwa [hpow]
      have hρ_step : ρ (r₁ + k * d) (r₁ + 1) := by
        change ringConToRightCon (natPrimeBourneCon p) (r₁ + k * d) (r₁ + 1)
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq]
        exact hkd.add_left r₁
      have hφ_one : φ r₁ (r₁ + 1) := φ.trans (hφ_mult k) (hle hρ_step)
      have hφ_shift : ∀ m : ℕ, φ r₁ (r₁ + m) := by
        intro m
        induction m with
        | zero => simp [φ.refl r₁]
        | succ m ih =>
          have hstep := φ.add_right m hφ_one
          have h1 : r₁ + (m + 1) = r₁ + 1 + m := by omega
          rw [h1]
          exact φ.trans ih (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep)
      have hφ_r₁_p : φ r₁ p := by
        have h := hφ_shift (p - r₁)
        have hp_eq : r₁ + (p - r₁) = p := by omega
        rwa [hp_eq] at h
      have hρ_p_0 : ρ p 0 := by
        change ringConToRightCon (natPrimeBourneCon p) p 0
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
      have hφ_r₁_0 : φ r₁ 0 := φ.trans hφ_r₁_p (hle hρ_p_0)
      have hφ_0_p1 : φ 0 (p + 1) := by
        have h := hφ_shift (p + 1 - r₁)
        have hp1_eq : r₁ + (p + 1 - r₁) = p + 1 := by omega
        rw [hp1_eq] at h
        exact φ.trans (φ.symm hφ_r₁_0) h
      have hρ_p1_1 : ρ (p + 1) 1 := by
        change ringConToRightCon (natPrimeBourneCon p) (p + 1) 1
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq, Nat.ModEq]
        simp
      have hφ_0_1 : φ 0 1 := φ.trans hφ_0_p1 (hle hρ_p1_1)
      ext a b
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hφ0a : φ 0 a := by simpa using φ.mul_right a hφ_0_1
      have hφ0b : φ 0 b := by simpa using φ.mul_right b hφ_0_1
      exact φ.trans (φ.symm hφ0a) hφ0b
  · intro J hsat hle
    rw [RightIdeal.isSaturated_def] at hsat
    by_cases hJ : J = RightIdeal.zeroIdeal ρ
    · exact Or.inl hJ
    · right
      have hex : ∃ n ∈ J, ¬ p ∣ n := by
        by_contra hall
        push Not at hall
        apply hJ
        ext n
        rw [hzero_iff]
        exact ⟨fun hn ↦ hall n hn, fun hn ↦ hle ((hzero_iff n).mpr hn)⟩
      rcases hex with ⟨n, hnJ, hndvd⟩
      let a := n % p
      have hρan : ρ a n := by
        change ringConToRightCon (natPrimeBourneCon p) a n
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq]
        exact Nat.mod_modEq n p
      have haJ : a ∈ J := hsat hρan hnJ
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ hndvd (Nat.dvd_of_mod_eq_zero ha0)
      have ha_lt : a < p := Nat.mod_lt n hp.pos
      have hcop : Nat.Coprime a p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha_pos ha_lt)).symm
      have hflt : a ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
      have hpow_mem : a ^ (p - 1) ∈ J := by
        have hsub : p - 1 = (p - 2) + 1 := by
          have := hp.two_le
          omega
        rw [hsub, pow_succ']
        exact J.mul_mem_right (a ^ (p - 2)) haJ
      have hρ1 : ρ 1 (a ^ (p - 1)) := by
        change ringConToRightCon (natPrimeBourneCon p) 1 (a ^ (p - 1))
        rw [ringConToRightCon_apply, natPrimeBourneCon_iff_modEq]
        exact hflt.symm
      have h1J : (1 : ℕ) ∈ J := hsat hρ1 hpow_mem
      ext s
      refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
      simpa using J.mul_mem_right s h1J

private theorem nat_eq_of_forall_prime_modEq {a b : ℕ}
    (h : ∀ p : Nat.Primes, a ≡ b [MOD p.1]) : a = b := by
  by_contra hne
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max a b + 1)
  have hmod : a ≡ b [MOD p] := h ⟨p, hp⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact hne hmod

/-- The semiring `ℕ` of natural numbers is `s`-semisimple. -/
theorem nat_isSSemisimple : IsSSemisimple ℕ := by
  rw [isSSemisimple_iff, RingCon.ext_iff]
  intro a b
  simp only [radS_apply, RingCon.coe_bot]
  refine ⟨fun hrad ↦ nat_eq_of_forall_prime_modEq fun p ↦ ?_,
    fun heq M _ _ _ ↦ heq ▸ (ann ℕ M).refl b⟩
  have hreg : (ringConToRightCon (natPrimeBourneCon p.1)).IsSRegular :=
    natPrimeBourneCon_isSRegular p.2
  rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def] at hreg
  have hres : (ringConToRightCon (natPrimeBourneCon p.1)).residual = natPrimeBourneCon p.1 := by
    have h1 := comm_regular_residual_eq_self hreg.1.1
    ext x y
    have h2 := RightCon.ext_iff.mp h1 x y
    simpa [ringConToRightCon_apply] using h2
  have hprim : IsSPrimitive (natPrimeBourneCon p.1).Quotient :=
    (isSPrimitive_quotient_iff_exists_residual (natPrimeBourneCon p.1)).mpr
      ⟨ringConToRightCon (natPrimeBourneCon p.1), natPrimeBourneCon_isSRegular p.2, hres.symm⟩
  obtain ⟨M, _, _, hsimp, hann⟩ :=
    (isSPrimitive_quotient_iff_exists_ann (natPrimeBourneCon p.1)).mp hprim
  have hM := hrad M hsimp
  rw [← hann] at hM
  exact (natPrimeBourneCon_iff_modEq p.1 a b).mp hM

/-- The semiring `ℕ` is a subdirect product of the finite fields `ZMod p` as `p` ranges over all
primes. -/
theorem nat_subdirectProduct_zmod :
    IsSubdirectProduct ℕ (fun p : Nat.Primes ↦ ZMod p.1) := by
  rw [isSubdirectProduct_def]
  refine ⟨
    { toFun := fun n p ↦ (n : ZMod p.1)
      map_zero' := funext fun _ ↦ Nat.cast_zero
      map_add' := fun a b ↦ funext fun _ ↦ Nat.cast_add a b
      map_mul' := fun a b ↦ funext fun _ ↦ Nat.cast_mul a b },
    fun a b hab ↦ nat_eq_of_forall_prime_modEq fun p ↦
      (ZMod.natCast_eq_natCast_iff a b p.1).mp (congrFun hab p),
    fun p x ↦ ?_⟩
  have : NeZero p.1 := ⟨p.2.ne_zero⟩
  exact ⟨x.val, ZMod.natCast_zmod_val x⟩

/-! ### Schur's lemma and Theorem 4.10 (`main.tex` lines 527–543) -/

/-- Schur's lemma for semimodules: if `M` is a simple right `S`-semimodule, then the endomorphism
semiring `RightSemimoduleEnd S M` is a division semiring. -/
@[instance_reducible]
noncomputable def simpleSemimodule_end_isDivisionSemiring {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsSimpleSemimodule S M) :
    DivisionSemiring (RightSemimoduleEnd S M) := by
  classical
  have hM' := hM
  rw [isSimpleSemimodule_def] at hM'
  have hmin := hM'.1
  have hmin' := hmin
  rw [isMinimalSemimodule_def] at hmin'
  have hbij : ∀ f : RightSemimoduleEnd S M, f ≠ 0 → Function.Bijective f := by
    intro f hf
    have hex : ∃ m₀ : M, f m₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (RightSemimoduleHom.ext hall)
    rcases hex with ⟨m₀, hm₀⟩
    refine ⟨?_, ?_⟩
    · let kerF : RightSemimoduleCon S M :=
        { r := fun m₁ m₂ ↦ f m₁ = f m₂
          iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
          add' := fun h₁ h₂ ↦ by simp [f.map_add, h₁, h₂]
          rsmul' := fun s h ↦ by simp [f.map_rsmul, h] }
      rcases hM'.2 kerF with hbot | htop
      · intro m₁ m₂ heq
        have h : kerF m₁ m₂ := heq
        rw [hbot, RightSemimoduleCon.bot_apply] at h
        exact h
      · exfalso
        have h : kerF m₀ 0 := by rw [htop]; trivial
        change f m₀ = f 0 at h
        rw [f.map_zero] at h
        exact hm₀ h
    · let imF : RightSubsemimodule S M :=
        { carrier := Set.range f
          zero_mem' := ⟨0, f.map_zero⟩
          add_mem' := by
            rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
            exact ⟨m₁ + m₂, f.map_add m₁ m₂⟩
          rsmul_mem' := by
            rintro _ s ⟨m, rfl⟩
            exact ⟨rsmul m s, f.map_rsmul m s⟩ }
      rcases hmin'.2 imF with hbot | htop
      · exfalso
        have hmem : f m₀ ∈ imF := ⟨m₀, rfl⟩
        rw [hbot, RightSubsemimodule.mem_bot] at hmem
        exact hm₀ hmem
      · intro n
        have hmem : n ∈ (⊤ : RightSubsemimodule S M) := RightSubsemimodule.mem_top n
        rw [← htop] at hmem
        exact hmem
  let invEnd : ∀ f : RightSemimoduleEnd S M, f ≠ 0 → RightSemimoduleEnd S M := fun f hf ↦
    let e := Equiv.ofBijective f (hbij f hf)
    { toFun := e.symm
      map_zero' := (hbij f hf).1 (by
        have h0 : f (e.symm 0) = 0 := e.apply_symm_apply 0
        rw [h0, f.map_zero])
      map_add' := fun n₁ n₂ ↦ (hbij f hf).1 (by
        have h1 : f (e.symm (n₁ + n₂)) = n₁ + n₂ := e.apply_symm_apply (n₁ + n₂)
        have h2 : f (e.symm n₁) = n₁ := e.apply_symm_apply n₁
        have h3 : f (e.symm n₂) = n₂ := e.apply_symm_apply n₂
        rw [f.map_add, h1, h2, h3])
      map_rsmul' := fun n s ↦ (hbij f hf).1 (by
        have h1 : f (e.symm (rsmul n s)) = rsmul n s := e.apply_symm_apply (rsmul n s)
        have h2 : f (e.symm n) = n := e.apply_symm_apply n
        rw [f.map_rsmul, h1, h2]) }
  have h10 : (1 : RightSemimoduleEnd S M) ≠ 0 := by
    rcases hmin'.1 with ⟨m, s, hms⟩
    have hm : m ≠ 0 := fun h ↦ hms (by rw [h, zero_rsmul])
    intro h
    have hm1 := DFunLike.congr_fun h m
    simp only [RightSemimoduleEnd.one_apply, RightSemimoduleEnd.zero_apply] at hm1
    exact hm hm1
  exact
    { toSemiring := RightSemimoduleEnd.instSemiring
      exists_pair_ne := ⟨1, 0, h10⟩
      inv := fun f ↦ if hf : f = 0 then 0 else invEnd f hf
      mul_inv_cancel := fun f hf ↦ by
        split_ifs with h0
        · exact absurd h0 hf
        · ext n
          rw [RightSemimoduleEnd.mul_apply, RightSemimoduleEnd.one_apply]
          exact (Equiv.ofBijective f (hbij f hf)).apply_symm_apply n
      inv_zero := by simp
      nnqsmul := _ }

@[instance_reducible]
private def rightSemimoduleEndOp {S M : Type*} [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] :
    RightSemimodule (RightSemimoduleEnd S M)ᵐᵒᵖ M where
  rsmul m α := (MulOpposite.unop α) m
  add_rsmul m₁ m₂ α := (MulOpposite.unop α).map_add m₁ m₂
  rsmul_add m α β := RightSemimoduleEnd.add_apply (MulOpposite.unop α) (MulOpposite.unop β) m
  rsmul_mul m α β := RightSemimoduleEnd.mul_apply (MulOpposite.unop β) (MulOpposite.unop α) m
  rsmul_zero _ := rfl
  zero_rsmul α := (MulOpposite.unop α).map_zero

private def rightMulEndOverEndOp {S M : Type*} [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] (a : S) :
    @RightSemimoduleEnd (RightSemimoduleEnd S M)ᵐᵒᵖ M _ _ rightSemimoduleEndOp :=
  @RightSemimoduleHom.mk (RightSemimoduleEnd S M)ᵐᵒᵖ M M _ _ _
    rightSemimoduleEndOp rightSemimoduleEndOp
    { toFun := fun m ↦ rsmul m a
      map_zero' := zero_rsmul a
      map_add' := fun m₁ m₂ ↦ add_rsmul m₁ m₂ a }
    (fun m α ↦ ((MulOpposite.unop α).map_rsmul m a).symm)

private def opToEndOverEndOp {S M : Type*} [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] :
    Sᵐᵒᵖ →ₙ+* @RightSemimoduleEnd (RightSemimoduleEnd S M)ᵐᵒᵖ M _ _ rightSemimoduleEndOp where
  toFun a := rightMulEndOverEndOp (MulOpposite.unop a)
  map_zero' := @RightSemimoduleHom.ext _ M M _ _ _
    rightSemimoduleEndOp rightSemimoduleEndOp _ _ fun m ↦ rsmul_zero m
  map_add' a b := @RightSemimoduleHom.ext _ M M _ _ _
    rightSemimoduleEndOp rightSemimoduleEndOp _ _ fun m ↦
      rsmul_add m (MulOpposite.unop a) (MulOpposite.unop b)
  map_mul' a b := @RightSemimoduleHom.ext _ M M _ _ _
    rightSemimoduleEndOp rightSemimoduleEndOp _ _ fun m ↦ by
      rw [@RightSemimoduleEnd.mul_apply _ M _ _ rightSemimoduleEndOp]
      exact rsmul_mul m (MulOpposite.unop b) (MulOpposite.unop a)

/-- If a non-unital semiring `S` is `s`-primitive, then `Sᵐᵒᵖ` is isomorphic as a non-unital
semiring to a 1-fold transitive non-unital subsemiring of `RightSemimoduleEnd D M` over a division
semiring `D`. -/
theorem nonUnital_isSPrimitive_op_iso_oneFoldTransitive {S : Type u} [NonUnitalSemiring S]
    (hS : IsSPrimitive S) :
    ∃ (D : Type u) (_ : DivisionSemiring D) (M : Type u) (_ : AddCommMonoid M)
      (_ : RightSemimodule D M) (T : NonUnitalSubsemiring (RightSemimoduleEnd D M)),
      (∀ ⦃m : M⦄, m ≠ 0 → ∀ n : M, ∃ α ∈ T, α m = n) ∧ Nonempty (Sᵐᵒᵖ ≃+* T) := by
  rw [isSPrimitive_def] at hS
  rcases hS with ⟨M, hadd, _, hsimp, hfaith⟩
  let _ : DivisionSemiring (RightSemimoduleEnd S M) :=
    simpleSemimodule_end_isDivisionSemiring hsimp
  let _ : RightSemimodule (RightSemimoduleEnd S M)ᵐᵒᵖ M := rightSemimoduleEndOp
  let ψ : Sᵐᵒᵖ →ₙ+* RightSemimoduleEnd (RightSemimoduleEnd S M)ᵐᵒᵖ M := opToEndOverEndOp
  let T : NonUnitalSubsemiring (RightSemimoduleEnd (RightSemimoduleEnd S M)ᵐᵒᵖ M) := ψ.srange
  have hinj : Function.Injective ψ := by
    intro a b hab
    rw [isFaithfulSemimodule_iff] at hfaith
    apply MulOpposite.unop_injective
    refine hfaith (MulOpposite.unop a) (MulOpposite.unop b) fun m ↦ ?_
    exact DFunLike.congr_fun hab m
  let ψHom : Sᵐᵒᵖ →ₙ+* T :=
    { toFun := fun a ↦ ⟨ψ a, ⟨a, rfl⟩⟩
      map_zero' := Subtype.ext ψ.map_zero
      map_add' := fun a b ↦ Subtype.ext (ψ.map_add a b)
      map_mul' := fun a b ↦ Subtype.ext (ψ.map_mul a b) }
  let e : Sᵐᵒᵖ ≃+* T :=
    RingEquiv.ofBijective ψHom
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab),
       fun y ↦ by obtain ⟨a, ha⟩ := y.2; exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨(RightSemimoduleEnd S M)ᵐᵒᵖ, inferInstance, M, hadd, inferInstance, T, ?_, ⟨e⟩⟩
  · intro m hm n
    have hcyc : RightSubsemimodule.cyclic (S := S) m = ⊤ :=
      isMinimalSemimodule_cyclic_eq_top hsimp.isMinimal hm
    have hmem : n ∈ RightSubsemimodule.cyclic (S := S) m := by
      rw [hcyc]; exact RightSubsemimodule.mem_top n
    rw [RightSubsemimodule.mem_cyclic_iff] at hmem
    rcases hmem with ⟨a, ha⟩
    exact ⟨ψ (MulOpposite.op a), ⟨MulOpposite.op a, rfl⟩, ha⟩

/-- If a semiring `S` is `s`-primitive, then `Sᵐᵒᵖ` is isomorphic to a 1-fold transitive
subsemiring of `RightSemimoduleEnd D M` for a right semimodule `M` over a division semiring `D`. -/
theorem isSPrimitive_op_iso_oneFoldTransitive {S : Type u} [Semiring S] (hS : IsSPrimitive S) :
    ∃ (D : Type u) (_ : DivisionSemiring D) (M : Type u) (_ : AddCommMonoid M)
      (_ : RightSemimodule D M) (T : Subsemiring (RightSemimoduleEnd D M)),
      IsOneFoldTransitive D M T ∧ Nonempty (Sᵐᵒᵖ ≃+* T) := by
  rw [isSPrimitive_def] at hS
  rcases hS with ⟨M, hadd, _, hsimp, hfaith⟩
  let _ : DivisionSemiring (RightSemimoduleEnd S M) :=
    simpleSemimodule_end_isDivisionSemiring hsimp
  let _ : RightSemimodule (RightSemimoduleEnd S M)ᵐᵒᵖ M := rightSemimoduleEndOp
  let ψ₀ : Sᵐᵒᵖ →ₙ+* RightSemimoduleEnd (RightSemimoduleEnd S M)ᵐᵒᵖ M := opToEndOverEndOp
  have h1_eq : ψ₀ (MulOpposite.op (1 : S)) = 1 := by
    let N₁ : RightSubsemimodule S M :=
      { carrier := {m : M | rsmul m (1 : S) = m}
        zero_mem' := zero_rsmul (1 : S)
        add_mem' := fun hm₁ hm₂ ↦ by
          change rsmul (_ + _) (1 : S) = _ + _
          rw [add_rsmul, hm₁, hm₂]
        rsmul_mem' := fun s _ ↦ by
          change rsmul (rsmul _ s) (1 : S) = rsmul _ s
          rw [← rsmul_mul, mul_one] }
    have hN₁_ne : N₁ ≠ ⊥ := by
      have hmin' := hsimp.isMinimal
      rw [isMinimalSemimodule_def] at hmin'
      rcases hmin'.1 with ⟨m₀, s₀, hms₀⟩
      intro hbot
      have hmem : rsmul m₀ s₀ ∈ N₁ := by
        change rsmul (rsmul m₀ s₀) (1 : S) = rsmul m₀ s₀
        rw [← rsmul_mul, mul_one]
      rw [hbot, RightSubsemimodule.mem_bot] at hmem
      exact hms₀ hmem
    have hN₁_top : N₁ = ⊤ := by
      have hmin' := hsimp.isMinimal
      rw [isMinimalSemimodule_def] at hmin'
      rcases hmin'.2 N₁ with hbot | htop
      · exact absurd hbot hN₁_ne
      · exact htop
    ext m
    rw [RightSemimoduleEnd.one_apply]
    have hm : m ∈ N₁ := by rw [hN₁_top]; exact RightSubsemimodule.mem_top m
    exact hm
  let T : Subsemiring (RightSemimoduleEnd (RightSemimoduleEnd S M)ᵐᵒᵖ M) :=
    { carrier := Set.range ψ₀
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, ψ₀.map_mul a b⟩
      one_mem' := ⟨MulOpposite.op (1 : S), h1_eq⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, ψ₀.map_add a b⟩
      zero_mem' := ⟨0, ψ₀.map_zero⟩ }
  have hinj : Function.Injective ψ₀ := by
    intro a b hab
    rw [isFaithfulSemimodule_iff] at hfaith
    apply MulOpposite.unop_injective
    refine hfaith (MulOpposite.unop a) (MulOpposite.unop b) fun m ↦ ?_
    exact DFunLike.congr_fun hab m
  let ψHom : Sᵐᵒᵖ →+* T :=
    { toFun := fun a ↦ ⟨ψ₀ a, ⟨a, rfl⟩⟩
      map_one' := Subtype.ext h1_eq
      map_mul' := fun a b ↦ Subtype.ext (ψ₀.map_mul a b)
      map_zero' := Subtype.ext ψ₀.map_zero
      map_add' := fun a b ↦ Subtype.ext (ψ₀.map_add a b) }
  let e : Sᵐᵒᵖ ≃+* T :=
    RingEquiv.ofBijective ψHom
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab),
       fun y ↦ by obtain ⟨a, ha⟩ := y.2; exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨(RightSemimoduleEnd S M)ᵐᵒᵖ, inferInstance, M, hadd, inferInstance, T, ?_, ⟨e⟩⟩
  rw [isOneFoldTransitive_def]
  intro m hm n
  have hcyc : RightSubsemimodule.cyclic (S := S) m = ⊤ :=
    isMinimalSemimodule_cyclic_eq_top hsimp.isMinimal hm
  have hmem : n ∈ RightSubsemimodule.cyclic (S := S) m := by
    rw [hcyc]; exact RightSubsemimodule.mem_top n
  rw [RightSubsemimodule.mem_cyclic_iff] at hmem
  rcases hmem with ⟨a, ha⟩
  exact ⟨ψ₀ (MulOpposite.op a), ⟨MulOpposite.op a, rfl⟩, ha⟩

/-! ### Counterexample remark and Theorem 4.11 (`main.tex` lines 545–556) -/

private def mulRightEndComm {F : Type*} [CommSemiring F] (a : F) :
    RightSemimoduleEnd F F where
  toFun x := x * a
  map_zero' := zero_mul a
  map_add' x y := add_mul x y a
  map_rsmul' x s := by
    change (x * s) * a = (x * a) * s
    rw [mul_assoc, mul_comm s a, ← mul_assoc]

private def commSemiringEquivEndOp {F : Type*} [CommSemiring F] :
    F ≃+* (RightSemimoduleEnd F F)ᵐᵒᵖ where
  toFun a := MulOpposite.op (mulRightEndComm a)
  invFun α := (MulOpposite.unop α) 1
  left_inv a := one_mul a
  right_inv α := by
    apply MulOpposite.unop_injective
    ext x
    change x * (MulOpposite.unop α) 1 = (MulOpposite.unop α) x
    have h := (MulOpposite.unop α).map_rsmul 1 x
    simpa [mul_comm] using h.symm
  map_mul' a b := by
    apply MulOpposite.unop_injective
    ext x
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, RightSemimoduleEnd.mul_apply]
    change x * (a * b) = (x * a) * b
    ring
  map_add' a b := by
    apply MulOpposite.unop_injective
    ext x
    simp only [MulOpposite.unop_add, MulOpposite.unop_op, RightSemimoduleEnd.add_apply]
    change x * (a + b) = x * a + x * b
    ring

private theorem maxPlusSemifield_not_isField :
    ¬ ∃ fld : Field MaxPlusSemifield,
      (@Field.toSemifield MaxPlusSemifield fld).toNonUnitalSemiring =
        MaxTropical.instCommSemiringWithBot.toNonUnitalCommSemiring.toNonUnitalSemiring := by
  rintro ⟨fld, hfld⟩
  have h11 : (1 : MaxPlusSemifield) + 1 = 1 := MaxTropical.add_self 1
  let addF := @Add.add MaxPlusSemifield fld.toAdd
  let mulF := @Mul.mul MaxPlusSemifield fld.toMul
  let zeroF := @Zero.zero MaxPlusSemifield fld.toZero
  let oneF := @One.one MaxPlusSemifield fld.toOne
  let negOne := fld.neg oneF
  have hadd : ∀ x y : MaxPlusSemifield, addF x y = x + y :=
    fun x y ↦
      congrFun (congrFun (congrArg (fun r ↦ @Add.add MaxPlusSemifield r.toAdd) hfld) x) y
  have hmul : ∀ x y : MaxPlusSemifield, mulF x y = x * y :=
    fun x y ↦
      congrFun (congrFun (congrArg (fun r ↦ @Mul.mul MaxPlusSemifield r.toMul) hfld) x) y
  have hone : oneF = 1 := by
    calc
      oneF = oneF * 1 := (mul_one oneF).symm
      _ = mulF oneF 1 := (hmul oneF 1).symm
      _ = 1 := fld.one_mul 1
  have h11' : addF oneF oneF = oneF := by
    rw [hadd, hone]
    exact h11
  have hneg : addF negOne oneF = zeroF := fld.neg_add_cancel oneF
  have h10 : oneF = zeroF := by
    calc
      oneF = addF zeroF oneF := (fld.zero_add oneF).symm
      _ = addF (addF negOne oneF) oneF := by rw [hneg]
      _ = addF negOne (addF oneF oneF) := fld.add_assoc negOne oneF oneF
      _ = addF negOne oneF := by rw [h11']
      _ = zeroF := hneg
  obtain ⟨x, y, hxy⟩ := fld.exists_pair_ne
  apply hxy
  calc
    x = mulF oneF x := (fld.one_mul x).symm
    _ = mulF zeroF x := by rw [h10]
    _ = zeroF := fld.zero_mul x
    _ = mulF zeroF y := (fld.zero_mul y).symm
    _ = mulF oneF y := by rw [← h10]
    _ = y := fld.one_mul y

/-- The endomorphism semiring of `MaxPlusSemifield` over itself is a 1-fold transitive
subsemiring of itself, yet its opposite is not `s`-primitive, showing that the converse
fails. -/
theorem maxPlusSemifield_end_not_isSPrimitive :
    IsOneFoldTransitive MaxPlusSemifield MaxPlusSemifield ⊤ ∧
      ¬ IsSPrimitive (RightSemimoduleEnd MaxPlusSemifield MaxPlusSemifield)ᵐᵒᵖ := by
  refine ⟨?_, ?_⟩
  · rw [isOneFoldTransitive_def]
    intro m hm n
    refine ⟨mulRightEndComm (m⁻¹ * n), Subsemiring.mem_top _, ?_⟩
    change m * (m⁻¹ * n) = n
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  · intro hprim
    have hprimF : IsSPrimitive MaxPlusSemifield :=
      isSPrimitive_of_ringEquiv commSemiringEquivEndOp hprim
    rw [comm_isSPrimitive_iff_boolean_or_field] at hprimF
    rcases hprimF with he | hfld
    · obtain ⟨e⟩ := he
      let x₀ : MaxPlusSemifield := MaxTropical.trop (⊥ : WithBot ℝ)
      let x₁ : MaxPlusSemifield := MaxTropical.trop ((0 : ℝ) : WithBot ℝ)
      let x₂ : MaxPlusSemifield := MaxTropical.trop ((1 : ℝ) : WithBot ℝ)
      have h01 : x₀ ≠ x₁ := fun h ↦ by
        have := congrArg MaxTropical.untrop h
        simp [x₀, x₁] at this
      have h12 : x₁ ≠ x₂ := fun h ↦ by
        have := congrArg MaxTropical.untrop h
        simp [x₁, x₂] at this
      have h02 : x₀ ≠ x₂ := fun h ↦ by
        have := congrArg MaxTropical.untrop h
        simp [x₀, x₂] at this
      rcases booleanSemifield_two_elems (e x₀) with h0 | h0 <;>
        rcases booleanSemifield_two_elems (e x₁) with h1 | h1 <;>
        rcases booleanSemifield_two_elems (e x₂) with h2 | h2
      · exact h01 (e.injective (h0.trans h1.symm))
      · exact h01 (e.injective (h0.trans h1.symm))
      · exact h02 (e.injective (h0.trans h2.symm))
      · exact h12 (e.injective (h1.trans h2.symm))
      · exact h12 (e.injective (h1.trans h2.symm))
      · exact h02 (e.injective (h0.trans h2.symm))
      · exact h01 (e.injective (h0.trans h1.symm))
      · exact h01 (e.injective (h0.trans h1.symm))
    · exact maxPlusSemifield_not_isField hfld

/-- If `T` is a 1-fold transitive subsemiring of `RightSemimoduleEnd D M` for a nontrivial right
semimodule `M` over a division semiring `D`, then `Tᵐᵒᵖ` is `m`-primitive. -/
theorem oneFoldTransitive_op_isMPrimitive {D M : Type u} [DivisionSemiring D] [AddCommMonoid M]
    [RightSemimodule D M] [Nontrivial M] {T : Subsemiring (RightSemimoduleEnd D M)}
    (hT : IsOneFoldTransitive D M T) :
    IsMPrimitive Tᵐᵒᵖ := by
  rw [isOneFoldTransitive_def] at hT
  let _ : RightSemimodule Tᵐᵒᵖ M :=
    { rsmul := fun m α ↦ (MulOpposite.unop α).1 m
      add_rsmul := fun m₁ m₂ α ↦ (MulOpposite.unop α).1.map_add m₁ m₂
      rsmul_add := fun m α β ↦
        RightSemimoduleEnd.add_apply (MulOpposite.unop α).1 (MulOpposite.unop β).1 m
      rsmul_mul := fun m α β ↦
        RightSemimoduleEnd.mul_apply (MulOpposite.unop β).1 (MulOpposite.unop α).1 m
      rsmul_zero := fun _ ↦ rfl
      zero_rsmul := fun α ↦ (MulOpposite.unop α).1.map_zero }
  rw [isMPrimitive_def]
  refine ⟨M, inferInstance, inferInstance, ?_, ?_⟩
  · rw [isMinimalSemimodule_def]
    refine ⟨?_, fun N ↦ ?_⟩
    · obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
      obtain ⟨α, hαT, hαm⟩ := hT hm₀ m₀
      refine ⟨m₀, MulOpposite.op ⟨α, hαT⟩, ?_⟩
      change α m₀ ≠ 0
      rwa [hαm]
    · by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        have hex : ∃ m ∈ N, m ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hN
          ext m
          rw [RightSubsemimodule.mem_bot]
          exact ⟨fun hm ↦ hall m hm, fun h0 ↦ h0 ▸ N.zero_mem⟩
        rcases hex with ⟨m, hmN, hm0⟩
        ext n
        refine ⟨fun _ ↦ RightSubsemimodule.mem_top n, fun _ ↦ ?_⟩
        obtain ⟨α, hαT, hαn⟩ := hT hm0 n
        rw [← hαn]
        exact N.rsmul_mem (MulOpposite.op ⟨α, hαT⟩) hmN
  · rw [isFaithfulSemimodule_iff]
    intro α β hαβ
    apply MulOpposite.unop_injective
    apply Subtype.ext
    ext m
    exact hαβ m

end

end Papers.arxiv_2306_16417

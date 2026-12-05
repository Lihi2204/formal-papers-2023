module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, Anton A. Klyachko, "The
   centre of a finitely generated strongly verbally closed group is almost always pure",
   arXiv:2308.06837 (v1), https://arxiv.org/abs/2308.06837v1, DOI:
   https://doi.org/10.1093/qmath/haae038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2308_06837.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Semidirect Product Construction, Verbal-Closedness, and Algebraic-Non-Closedness Lemmas

Formalizes the semidirect product construction `G = (S → H) ⋊ F` and the proofs of the
Verbal-closedness lemma and the Algebraic-non-closedness lemma from Denissov–Klyachko
(`arXiv:2308.06837v1`), under standard Lean axioms:

1. **Semidirect product `G = (S → H) ⋊ F` and diagonal embedding**:
   - `zmodConjHom`: conjugation action of `Multiplicative (ZMod N)` on `H` by powers of `b` when
     `b ^ N ∈ Z(H)`.
   - `powConjAction`, `semidirectPowGroup`: pointwise conjugation action of
     `ULift.{u} (Multiplicative F)` on `S → H` and the resulting semidirect product in universe `u`.
   - `diagEmbed`, `diagEmbed_injective`: diagonal embedding `H →* (S → H) ⋊ F`.
2. **Free-group exponent-sum reduction**:
   - `freeGroupExpSum` and `exists_freeGroup_aut_expSum_zero_of_ne_zero`: Nielsen transvections
     reduce any word in `FreeGroup (Fin r)` (`0 < r`) to one with zero exponent sum in every
     variable except the first.
3. **Verbal-closedness lemma**:
   - `verbal_closedness_lemma`: if every function `f ∈ F` vanishes at some point `s ∈ S`, then
     the diagonal subgroup is verbally closed in `(S → H) ⋊ F`.
4. **Algebraic-non-closedness lemma**:
   - `CentralizesSet` and `algebraic_non_closedness_lemma`: if `H / Z(H)` is finitely generated,
     `b ^ (p ^ k) ∈ Z(H) \ Z(H) ^ (p ^ k)`, at most `n` pairwise commuting subgroups whose product
     is `H` can fail to centralize `{h ∈ H | h ^ (p ^ k) = 1, [h, b] = 1}`, and every subset
     `T ⊆ S` of size at most `max n 1` is covered by some `f ∈ F` equal to `1` on `T`, then the
     diagonal subgroup is not algebraically closed in `(S → H) ⋊ F`.

## Main declarations

* `Papers.arxiv_2308_06837.zmodConjHom`
* `Papers.arxiv_2308_06837.powConjAction`
* `Papers.arxiv_2308_06837.semidirectPowGroup`
* `Papers.arxiv_2308_06837.diagEmbed`
* `Papers.arxiv_2308_06837.diagEmbed_injective`
* `Papers.arxiv_2308_06837.freeGroupExpSum`
* `Papers.arxiv_2308_06837.exists_freeGroup_aut_expSum_zero_of_ne_zero`
* `Papers.arxiv_2308_06837.verbal_closedness_lemma`
* `Papers.arxiv_2308_06837.CentralizesSet`
* `Papers.arxiv_2308_06837.algebraic_non_closedness_lemma`

## Source correspondence

* `SVC-CE-E.TEX` (`arXiv:2308.06837v1`, Sections 2 and 3):
  - Section 2: statements of the Verbal-closedness lemma and the Algebraic-non-closedness lemma.
  - Section 3: proofs of the Verbal-closedness lemma and the Algebraic-non-closedness lemma.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06837

open TauCeti.GroupAlgGeom

universe u

/-! ### 1. Semidirect Product `(S → H) ⋊ F` and Diagonal Embedding -/

private theorem mulAut_conj_pow_eq_one_of_mem_center {H : Type u} [Group H] {b : H} {N : ℕ}
    (hbZ : b ^ N ∈ Subgroup.center H) : MulAut.conj (b ^ N) = 1 := by
  ext x
  simp only [MulAut.conj_apply, MulAut.one_apply]
  have hc : x * b ^ N = b ^ N * x := Subgroup.mem_center_iff.mp hbZ x
  rw [← hc, mul_inv_cancel_right]

/-- Conjugation action of `Multiplicative (ZMod N)` on `H` by powers of `b`, well-defined whenever
`0 < N` and `b ^ N ∈ Z(H)`. -/
def zmodConjHom {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) : Multiplicative (ZMod N) →* MulAut H where
  toFun u := MulAut.conj (b ^ (Multiplicative.toAdd u).val)
  map_one' := by
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    simp
  map_mul' u v := by
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    change MulAut.conj (b ^ (Multiplicative.toAdd u + Multiplicative.toAdd v).val) =
      MulAut.conj (b ^ (Multiplicative.toAdd u).val) *
        MulAut.conj (b ^ (Multiplicative.toAdd v).val)
    rw [← map_mul, ← pow_add, ZMod.val_add]
    have hdiv := Nat.mod_add_div ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) N
    conv_rhs => rw [← hdiv]
    rw [pow_add, map_mul, pow_mul, map_pow (MulAut.conj : H →* MulAut H) (b ^ N),
      mulAut_conj_pow_eq_one_of_mem_center hbZ, one_pow, mul_one]

@[simp]
theorem zmodConjHom_apply {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) (u : Multiplicative (ZMod N)) (x : H) :
    zmodConjHom b hN hbZ u x =
      b ^ (Multiplicative.toAdd u).val * x * (b ^ (Multiplicative.toAdd u).val)⁻¹ := by
  exact MulAut.conj_apply _ _

theorem zmodConjHom_inv_apply {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) (u : Multiplicative (ZMod N)) (x : H) :
    (zmodConjHom b hN hbZ u)⁻¹ x =
      (b ^ (Multiplicative.toAdd u).val)⁻¹ * x * b ^ (Multiplicative.toAdd u).val :=
  MulAut.conj_inv_apply _ _

/-- Pointwise conjugation action of `ULift.{u} (Multiplicative F)` on `S → H`, where `f ∈ F`
acts at coordinate `s : S` by conjugation by `b ^ (f s).val`. -/
def powConjAction {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N)) :
    ULift.{u} (Multiplicative F) →* MulAut (S → H) where
  toFun u :=
    { toFun := fun d s ↦ zmodConjHom b hN hbZ (Multiplicative.ofAdd (u.down.toAdd.1 s)) (d s)
      invFun := fun d s ↦ (zmodConjHom b hN hbZ (Multiplicative.ofAdd (u.down.toAdd.1 s)))⁻¹ (d s)
      left_inv := fun d ↦ funext fun s ↦ MulEquiv.symm_apply_apply _ _
      right_inv := fun d ↦ funext fun s ↦ MulEquiv.apply_symm_apply _ _
      map_mul' := fun d₁ d₂ ↦ funext fun s ↦ map_mul _ _ _ }
  map_one' := by
    ext d s
    change zmodConjHom b hN hbZ (Multiplicative.ofAdd ((0 : F).1 s)) (d s) = d s
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    simp
  map_mul' u v := by
    ext d s
    change zmodConjHom b hN hbZ (Multiplicative.ofAdd ((u.down.toAdd + v.down.toAdd).1 s)) (d s) =
      zmodConjHom b hN hbZ (Multiplicative.ofAdd (u.down.toAdd.1 s))
        (zmodConjHom b hN hbZ (Multiplicative.ofAdd (v.down.toAdd.1 s)) (d s))
    have hadd : Multiplicative.ofAdd ((u.down.toAdd + v.down.toAdd).1 s) =
        Multiplicative.ofAdd (u.down.toAdd.1 s) * Multiplicative.ofAdd (v.down.toAdd.1 s) := rfl
    rw [hadd, map_mul, MulAut.mul_apply]

@[simp]
theorem powConjAction_apply {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N))
    (u : ULift.{u} (Multiplicative F)) (d : S → H) (s : S) :
    powConjAction b hN hbZ F u d s =
      b ^ (u.down.toAdd.1 s).val * d s * (b ^ (u.down.toAdd.1 s).val)⁻¹ := by
  exact zmodConjHom_apply b hN hbZ (Multiplicative.ofAdd (u.down.toAdd.1 s)) (d s)

theorem powConjAction_inv_apply {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N))
    (u : ULift.{u} (Multiplicative F)) (d : S → H) (s : S) :
    (powConjAction b hN hbZ F u)⁻¹ d s =
      (b ^ (u.down.toAdd.1 s).val)⁻¹ * d s * b ^ (u.down.toAdd.1 s).val :=
  MulAut.conj_inv_apply _ _

/-- The semidirect product `(S → H) ⋊ F` with coordinatewise conjugation by powers of `b`, living
in the same universe `u` as `H`. -/
abbrev semidirectPowGroup {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N)) : Type u :=
  SemidirectProduct (S → H) (ULift.{u} (Multiplicative F)) (powConjAction b hN hbZ F)

/-- The diagonal embedding `H →* (S → H) ⋊ F` sending `h` to `(fun _ ↦ h, 1)`. -/
def diagEmbed {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N)) :
    H →* semidirectPowGroup b hN hbZ F :=
  SemidirectProduct.inl.comp (Pi.constMonoidHom S H)

@[simp]
theorem diagEmbed_apply {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N)) (h : H) :
    diagEmbed b hN hbZ F h = SemidirectProduct.inl (fun _ ↦ h) := by
  exact congrArg SemidirectProduct.inl (funext fun _ ↦ rfl)

/-- When `S` is nonempty, the diagonal embedding `H →* (S → H) ⋊ F` is injective. -/
theorem diagEmbed_injective {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} [Nonempty S] (F : AddSubgroup (S → ZMod N)) :
    Function.Injective (diagEmbed b hN hbZ F) := by
  intro h₁ h₂ h
  have hfun : (fun _ : S ↦ h₁) = (fun _ : S ↦ h₂) := SemidirectProduct.inl_injective h
  exact congrFun hfun (Classical.arbitrary S)

private theorem commute_inr_diagEmbed_base {H : Type u} [Group H] (b : H) {N : ℕ} (hN : 0 < N)
    (hbZ : b ^ N ∈ Subgroup.center H) {S : Type} (F : AddSubgroup (S → ZMod N))
    (u : ULift.{u} (Multiplicative F)) :
    Commute (SemidirectProduct.inr u : semidirectPowGroup b hN hbZ F)
      (diagEmbed b hN hbZ F b) := by
  have hact : powConjAction b hN hbZ F u (fun _ ↦ b) = fun _ ↦ b := by
    funext s
    rw [powConjAction_apply]
    have hc : b ^ (u.down.toAdd.1 s).val * b = b * b ^ (u.down.toAdd.1 s).val :=
      pow_mul_comm' b (u.down.toAdd.1 s).val
    rw [hc, mul_inv_cancel_right]
  have haut : (SemidirectProduct.inl (fun _ : S ↦ b) : semidirectPowGroup b hN hbZ F) =
      SemidirectProduct.inr u * SemidirectProduct.inl (fun _ ↦ b) *
        (SemidirectProduct.inr u)⁻¹ := by
    simpa only [hact, map_inv] using
      SemidirectProduct.inl_aut (φ := powConjAction b hN hbZ F) u (fun _ ↦ b)
  change SemidirectProduct.inr u * SemidirectProduct.inl (fun _ ↦ b) =
    SemidirectProduct.inl (fun _ ↦ b) * SemidirectProduct.inr u
  exact (eq_mul_inv_iff_mul_eq.mp haut).symm

/-! ### 2. Free-Group Exponent-Sum Reduction via Nielsen Transvections -/

private def freeGroupExpSumHom {r : ℕ} (j : Fin r) : FreeGroup (Fin r) →* Multiplicative ℤ :=
  FreeGroup.lift fun i ↦ if i = j then Multiplicative.ofAdd (1 : ℤ) else 1

/-- The exponent sum of generator `j : Fin r` in a word `w : FreeGroup (Fin r)`. -/
def freeGroupExpSum {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) : ℤ :=
  (freeGroupExpSumHom j w).toAdd

@[simp]
theorem freeGroupExpSum_one {r : ℕ} (j : Fin r) : freeGroupExpSum j 1 = 0 := by
  simp [freeGroupExpSum]

@[simp]
theorem freeGroupExpSum_of {r : ℕ} (j i : Fin r) :
    freeGroupExpSum j (FreeGroup.of i) = if i = j then 1 else 0 := by
  simp only [freeGroupExpSum, freeGroupExpSumHom, FreeGroup.lift_apply_of]
  split_ifs <;> rfl

@[simp]
theorem freeGroupExpSum_mul {r : ℕ} (j : Fin r) (w₁ w₂ : FreeGroup (Fin r)) :
    freeGroupExpSum j (w₁ * w₂) = freeGroupExpSum j w₁ + freeGroupExpSum j w₂ := by
  simp [freeGroupExpSum]

@[simp]
theorem freeGroupExpSum_inv {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) :
    freeGroupExpSum j w⁻¹ = -freeGroupExpSum j w := by
  simp [freeGroupExpSum]

@[simp]
theorem freeGroupExpSum_zpow {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) (n : ℤ) :
    freeGroupExpSum j (w ^ n) = n * freeGroupExpSum j w := by
  simp [freeGroupExpSum]

private def nielsenTransvection {r : ℕ} (i j : Fin r) (hij : i ≠ j) (ε : ℤ) :
    FreeGroup (Fin r) ≃* FreeGroup (Fin r) :=
  let fwd : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun k ↦ if k = i then FreeGroup.of i * (FreeGroup.of j) ^ ε else FreeGroup.of k
  let bwd : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun k ↦
      if k = i then FreeGroup.of i * (FreeGroup.of j) ^ (-ε) else FreeGroup.of k
  { toFun := fwd
    invFun := bwd
    left_inv := DFunLike.congr_fun <| FreeGroup.ext_hom (bwd.comp fwd) (MonoidHom.id _) fun k ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, FreeGroup.lift_apply_of]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, map_mul, map_zpow, FreeGroup.lift_apply_of, hij.symm]
        rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      · simp [hki]
    right_inv := DFunLike.congr_fun <| FreeGroup.ext_hom (fwd.comp bwd) (MonoidHom.id _) fun k ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, bwd, FreeGroup.lift_apply_of]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, map_mul, map_zpow, FreeGroup.lift_apply_of, hij.symm]
        rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      · simp [hki]
    map_mul' := fwd.map_mul }

private theorem freeGroupExpSum_nielsenTransvection {r : ℕ} (i j : Fin r) (hij : i ≠ j) (ε : ℤ)
    (k : Fin r) (w : FreeGroup (Fin r)) :
    freeGroupExpSum k (nielsenTransvection i j hij ε w) =
      if k = j then freeGroupExpSum j w + ε * freeGroupExpSum i w else freeGroupExpSum k w := by
  let lhs : FreeGroup (Fin r) →* Multiplicative ℤ :=
    (freeGroupExpSumHom k).comp (nielsenTransvection i j hij ε : FreeGroup (Fin r) →* _)
  let rhs : FreeGroup (Fin r) →* Multiplicative ℤ :=
    if k = j then
      { toFun := fun u ↦ Multiplicative.ofAdd (freeGroupExpSum j u + ε * freeGroupExpSum i u)
        map_one' := by simp
        map_mul' := fun u v ↦ by
          rw [← ofAdd_add]
          congr 1
          simp only [freeGroupExpSum_mul]
          ring }
    else freeGroupExpSumHom k
  have hhom : lhs = rhs := FreeGroup.ext_hom _ _ fun a ↦ by
    apply Multiplicative.toAdd.injective
    simp only [lhs, rhs, MonoidHom.comp_apply]
    change freeGroupExpSum k (nielsenTransvection i j hij ε (FreeGroup.of a)) = _
    have htv : nielsenTransvection i j hij ε (FreeGroup.of a) =
        if a = i then FreeGroup.of i * (FreeGroup.of j) ^ ε else FreeGroup.of a := by
      simp [nielsenTransvection]
    rw [htv]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      by_cases hai : a = i
      · subst hai
        simp [hij]
      · simp [hai]
    · simp only [hkj, ↓reduceIte]
      change _ = freeGroupExpSum k (FreeGroup.of a)
      by_cases hai : a = i
      · subst hai
        simp [Ne.symm hkj]
      · simp [hai]
  have hval := congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)
  by_cases hkj : k = j
  · simpa [lhs, rhs, freeGroupExpSum, hkj] using hval
  · simpa [lhs, rhs, freeGroupExpSum, hkj] using hval

private theorem freeGroupExpSum_freeGroupCongr {r : ℕ} (e : Fin r ≃ Fin r) (k : Fin r)
    (w : FreeGroup (Fin r)) :
    freeGroupExpSum k (FreeGroup.freeGroupCongr e w) = freeGroupExpSum (e.symm k) w := by
  have hhom : (freeGroupExpSumHom k).comp (FreeGroup.freeGroupCongr e : FreeGroup (Fin r) →* _) =
      freeGroupExpSumHom (e.symm k) := FreeGroup.ext_hom _ _ fun a ↦ by
    change freeGroupExpSumHom k (FreeGroup.map e (FreeGroup.of a)) =
      freeGroupExpSumHom (e.symm k) (FreeGroup.of a)
    rw [FreeGroup.map.of]
    simp only [freeGroupExpSumHom, FreeGroup.lift_apply_of]
    by_cases h : e a = k
    · have h' : a = e.symm k := (Equiv.eq_symm_apply e).mpr h
      simp [h']
    · have h' : a ≠ e.symm k := fun heq ↦ h ((Equiv.eq_symm_apply e).mp heq)
      simp [h, h']
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom w)

private theorem freeGroup_lift_multiplicative_int {r : ℕ} (g : Fin r → Multiplicative ℤ)
    (w : FreeGroup (Fin r)) :
    FreeGroup.lift g w = ∏ j : Fin r, (g j) ^ (freeGroupExpSum j w) := by
  let rhs : FreeGroup (Fin r) →* Multiplicative ℤ :=
    { toFun := fun u ↦ ∏ j : Fin r, (g j) ^ (freeGroupExpSum j u)
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [freeGroupExpSum_mul, zpow_add, Finset.prod_mul_distrib] }
  have hhom : FreeGroup.lift g = rhs := FreeGroup.ext_hom _ _ fun i ↦ by
    simp only [FreeGroup.lift_apply_of, rhs, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  exact DFunLike.congr_fun hhom w

/-- Every word `w : FreeGroup (Fin r)` (`0 < r`) can be carried by a free-group automorphism to a
word whose exponent sum vanishes in every variable other than `0`. -/
theorem exists_freeGroup_aut_expSum_zero_of_ne_zero {r : ℕ} (hr : 0 < r)
    (w : FreeGroup (Fin r)) :
    ∃ α : FreeGroup (Fin r) ≃* FreeGroup (Fin r),
      ∀ j : Fin r, j ≠ ⟨0, hr⟩ → freeGroupExpSum j (α w) = 0 := by
  suffices ∀ (M : ℕ) (w : FreeGroup (Fin r)),
      (∑ k : Fin r, (freeGroupExpSum k w).natAbs) = M →
      ∃ α : FreeGroup (Fin r) ≃* FreeGroup (Fin r),
        ∀ j : Fin r, j ≠ ⟨0, hr⟩ → freeGroupExpSum j (α w) = 0 from
    this _ w rfl
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro w hM
    by_cases htwo : ∃ i j : Fin r, i ≠ j ∧ freeGroupExpSum i w ≠ 0 ∧ freeGroupExpSum j w ≠ 0
    · obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := htwo
      have hpair : ∃ i j : Fin r, i ≠ j ∧ freeGroupExpSum i w ≠ 0 ∧ freeGroupExpSum j w ≠ 0 ∧
          (freeGroupExpSum i w).natAbs ≤ (freeGroupExpSum j w).natAbs := by
        rcases le_total (freeGroupExpSum i₀ w).natAbs (freeGroupExpSum j₀ w).natAbs with hle | hle
        · exact ⟨i₀, j₀, hij₀, hi₀, hj₀, hle⟩
        · exact ⟨j₀, i₀, hij₀.symm, hj₀, hi₀, hle⟩
      obtain ⟨i, j, hij, hi, hj, hle⟩ := hpair
      let ε : ℤ := if (0 < freeGroupExpSum i w ↔ 0 < freeGroupExpSum j w) then -1 else 1
      let τ := nielsenTransvection i j hij ε
      have hlt_j : (freeGroupExpSum j (τ w)).natAbs < (freeGroupExpSum j w).natAbs := by
        rw [freeGroupExpSum_nielsenTransvection]
        simp only [↓reduceIte, ε]
        split_ifs <;> omega
      have hsum_lt : (∑ k : Fin r, (freeGroupExpSum k (τ w)).natAbs) < M := by
        rw [← hM]
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨j, Finset.mem_univ j, hlt_j⟩
        by_cases hkj : k = j
        · subst hkj
          exact le_of_lt hlt_j
        · rw [freeGroupExpSum_nielsenTransvection, ite_eq_right_iff.mpr fun h ↦ (hkj h).elim]
      obtain ⟨α₁, hα₁⟩ := ih _ hsum_lt (τ w) rfl
      exact ⟨τ.trans α₁, fun k hk ↦ by simpa [MulEquiv.trans_apply] using hα₁ k hk⟩
    · by_cases hone : ∃ i : Fin r, freeGroupExpSum i w ≠ 0
      · obtain ⟨i, hi⟩ := hone
        refine ⟨FreeGroup.freeGroupCongr (Equiv.swap ⟨0, hr⟩ i), fun j hj ↦ ?_⟩
        rw [freeGroupExpSum_freeGroupCongr]
        have hne : (Equiv.swap ⟨0, hr⟩ i).symm j ≠ i := by
          intro heq
          apply hj
          have := congrArg (Equiv.swap ⟨0, hr⟩ i) heq
          simpa using this
        by_contra hnz
        exact htwo ⟨i, (Equiv.swap ⟨0, hr⟩ i).symm j, hne.symm, hi, hnz⟩
      · push Not at hone
        exact ⟨MulEquiv.refl _, fun j _ ↦ hone j⟩

/-! ### 3. Verbal-Closedness Lemma -/

private def intConjHom {H : Type u} [Group H] (b : H) : Multiplicative ℤ →* MulAut H where
  toFun u := MulAut.conj (b ^ Multiplicative.toAdd u)
  map_one' := by simp
  map_mul' u v := by
    change MulAut.conj (b ^ (Multiplicative.toAdd u + Multiplicative.toAdd v)) =
      MulAut.conj (b ^ Multiplicative.toAdd u) * MulAut.conj (b ^ Multiplicative.toAdd v)
    rw [zpow_add, map_mul]

private def intToZModHom (N : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod N) where
  toFun u := Multiplicative.ofAdd ((Multiplicative.toAdd u : ℤ) : ZMod N)
  map_one' := by simp
  map_mul' u v := by
    change Multiplicative.ofAdd (((Multiplicative.toAdd u + Multiplicative.toAdd v : ℤ) : ZMod N)) =
      Multiplicative.ofAdd ((Multiplicative.toAdd u : ℤ) : ZMod N) *
        Multiplicative.ofAdd ((Multiplicative.toAdd v : ℤ) : ZMod N)
    rw [Int.cast_add, ofAdd_add]

private theorem zmodConjHom_comp_intToZModHom {H : Type u} [Group H] (b : H) {N : ℕ}
    (hN : 0 < N) (hbZ : b ^ N ∈ Subgroup.center H) :
    (zmodConjHom b hN hbZ).comp (intToZModHom N) = intConjHom b := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have h1 : zmodConjHom b hN hbZ (intToZModHom N (Multiplicative.ofAdd (1 : ℤ))) =
      intConjHom b (Multiplicative.ofAdd (1 : ℤ)) := by
    change MulAut.conj (b ^ ((1 : ℤ) : ZMod N).val) = MulAut.conj (b ^ (1 : ℤ))
    rw [Int.cast_one, zpow_one, ZMod.val_one_eq_one_mod]
    have hdiv := Nat.mod_add_div 1 N
    conv_rhs => rw [← pow_one b, ← hdiv]
    rw [pow_add, map_mul, pow_mul, map_pow (MulAut.conj : H →* MulAut H) (b ^ N),
      mulAut_conj_pow_eq_one_of_mem_center hbZ, one_pow, mul_one]
  apply MonoidHom.ext
  intro u
  have hu : u = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd u) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [hu]
  simp only [MonoidHom.comp_apply, map_zpow]
  rw [h1]

/-- **Verbal-closedness lemma**: in the semidirect product `G = (S → H) ⋊ F`, the diagonal
subgroup is verbally closed whenever every function `f ∈ F` vanishes at some point `s ∈ S`. -/
theorem verbal_closedness_lemma {H : Type u} [Group H] {b : H} {N : ℕ}
    (hN : 0 < N) (hbZ : b ^ N ∈ Subgroup.center H)
    {S : Type} (F : AddSubgroup (S → ZMod N))
    (hvan : ∀ f ∈ F, ∃ s : S, f s = 0) :
    IsVerballyClosed (diagEmbed b hN hbZ F).range := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [isVerballyClosed_iff_fin]
  intro r w h' ⟨ψ, hψ⟩
  obtain ⟨h, hh⟩ := h'.2
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hw : w = 1 := Subsingleton.elim w 1
    subst hw
    simp only [map_one] at hψ
    exact ⟨1, Subtype.ext hψ⟩
  · obtain ⟨α, hα⟩ := exists_freeGroup_aut_expSum_zero_of_ne_zero hr w
    let i0 : Fin r := ⟨0, hr⟩
    let w' : FreeGroup (Fin r) := α w
    let ψ' : FreeGroup (Fin r) →* semidirectPowGroup b hN hbZ F :=
      ψ.comp (α.symm : FreeGroup (Fin r) →* FreeGroup (Fin r))
    have hψ' : ψ' w' = diagEmbed b hN hbZ F h := by
      simpa [ψ', w', hh] using hψ
    let f0 : F := (ψ' (FreeGroup.of i0)).right.down.toAdd
    obtain ⟨s, hs⟩ := hvan f0.1 f0.2
    let evalF : ULift.{u} (Multiplicative F) →* Multiplicative (ZMod N) :=
      { toFun := fun u ↦ Multiplicative.ofAdd (u.down.toAdd.1 s)
        map_one' := by
          change Multiplicative.ofAdd ((0 : F).1 s) = 1
          simp
        map_mul' := fun u v ↦ by
          change Multiplicative.ofAdd ((u.down.toAdd + v.down.toAdd).1 s) =
            Multiplicative.ofAdd (u.down.toAdd.1 s) * Multiplicative.ofAdd (v.down.toAdd.1 s)
          rfl }
    let ϕ : semidirectPowGroup b hN hbZ F →*
        SemidirectProduct H (Multiplicative (ZMod N)) (zmodConjHom b hN hbZ) :=
      SemidirectProduct.map (Pi.evalMonoidHom (fun _ : S ↦ H) s) evalF
        (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)
    let π : SemidirectProduct H (Multiplicative ℤ) (intConjHom b) →*
        SemidirectProduct H (Multiplicative (ZMod N)) (zmodConjHom b hN hbZ) :=
      SemidirectProduct.map (MonoidHom.id H) (intToZModHom N) fun g ↦
        MonoidHom.ext fun x ↦ by
          have hcomp := zmodConjHom_comp_intToZModHom b hN hbZ
          exact (DFunLike.congr_fun (DFunLike.congr_fun hcomp g) x).symm
    let bPowHom : Multiplicative ℤ →* H :=
      { toFun := fun u ↦ b ^ Multiplicative.toAdd u
        map_one' := by simp
        map_mul' := fun u v ↦ by
          change b ^ (Multiplicative.toAdd u + Multiplicative.toAdd v) = _
          exact zpow_add b _ _ }
    let τ : SemidirectProduct H (Multiplicative ℤ) (intConjHom b) →* H :=
      SemidirectProduct.lift (MonoidHom.id H) bPowHom fun _ ↦ by
        ext x
        rfl
    let u : Fin r → SemidirectProduct H (Multiplicative (ZMod N)) (zmodConjHom b hN hbZ) :=
      fun j ↦ ϕ (ψ' (FreeGroup.of j))
    let uHat : Fin r → SemidirectProduct H (Multiplicative ℤ) (intConjHom b) := fun j ↦
      if j = i0 then SemidirectProduct.inl (u j).left
      else ⟨(u j).left, Multiplicative.ofAdd ((Multiplicative.toAdd (u j).right).val : ℤ)⟩
    have hu0_right : (u i0).right = 1 := by
      change evalF (ψ' (FreeGroup.of i0)).right = 1
      change Multiplicative.ofAdd (f0.1 s) = 1
      rw [hs]
      rfl
    have hπ_uHat : ∀ j : Fin r, π (uHat j) = u j := by
      intro j
      by_cases hj : j = i0
      · subst hj
        ext
        · simp [uHat, π]
        · simp [uHat, π, hu0_right]
      · ext
        · simp [uHat, hj, π]
        · simp only [uHat, hj, ↓reduceIte, π, SemidirectProduct.map_right]
          change Multiplicative.ofAdd ((((Multiplicative.toAdd (u j).right).val : ℤ) : ZMod N)) =
            (u j).right
          rw [Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hπ_lift : π (FreeGroup.lift uHat w') = SemidirectProduct.inl h := by
      have hcomp : π.comp (FreeGroup.lift uHat) = ϕ.comp ψ' :=
        FreeGroup.ext_hom _ _ fun j ↦ by
          simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
          exact hπ_uHat j
      calc
        π (FreeGroup.lift uHat w') = ϕ (ψ' w') := DFunLike.congr_fun hcomp w'
        _ = ϕ (diagEmbed b hN hbZ F h) := by rw [hψ']
        _ = SemidirectProduct.inl h := by simp [ϕ]
    have hright_lift : (FreeGroup.lift uHat w').right = 1 := by
      have hcomp : SemidirectProduct.rightHom.comp (FreeGroup.lift uHat) =
          FreeGroup.lift (fun j ↦ (uHat j).right) :=
        FreeGroup.ext_hom _ _ fun j ↦ by simp
      calc
        (FreeGroup.lift uHat w').right =
            SemidirectProduct.rightHom (FreeGroup.lift uHat w') := rfl
        _ = FreeGroup.lift (fun j ↦ (uHat j).right) w' := DFunLike.congr_fun hcomp w'
        _ = ∏ j : Fin r, ((uHat j).right) ^ (freeGroupExpSum j w') :=
          freeGroup_lift_multiplicative_int _ w'
        _ = 1 := by
          refine Finset.prod_eq_one fun j _ ↦ ?_
          by_cases hj : j = i0
          · subst hj
            simp [uHat]
          · rw [hα j hj, zpow_zero]
    have hlift_eq : FreeGroup.lift uHat w' = SemidirectProduct.inl h := by
      ext
      · have hleft := congrArg SemidirectProduct.left hπ_lift
        simpa [π] using hleft
      · simpa using hright_lift
    let φ₀ : FreeGroup (Fin r) →* H :=
      (τ.comp (FreeGroup.lift uHat)).comp (α : FreeGroup (Fin r) →* FreeGroup (Fin r))
    refine ⟨(diagEmbed b hN hbZ F).rangeRestrict.comp φ₀, Subtype.ext ?_⟩
    simp only [MonoidHom.comp_apply, MonoidHom.coe_rangeRestrict, φ₀]
    change diagEmbed b hN hbZ F (τ (FreeGroup.lift uHat w')) = h'.1
    rw [hlift_eq, SemidirectProduct.lift_inl, MonoidHom.id_apply, hh]

/-! ### 4. Algebraic-Non-Closedness Lemma -/

/-- A subgroup `K ≤ H` centralizes a subset `E ⊆ H` if every element of `K` commutes with every
element of `E`. -/
def CentralizesSet {H : Type*} [Group H] (K : Subgroup H) (E : Set H) : Prop :=
  ∀ x ∈ K, ∀ e ∈ E, Commute x e

theorem centralizesSet_iff {H : Type*} [Group H] {K : Subgroup H} {E : Set H} :
    CentralizesSet K E ↔ ∀ x ∈ K, ∀ e ∈ E, Commute x e :=
  Iff.rfl

private theorem list_map_mulSingle_prod {S H : Type*} [DecidableEq S] [Group H]
    (l : List S) (hl : l.Nodup) (h : H) (s : S) :
    (l.map fun q ↦ Pi.mulSingle (M := fun _ : S ↦ H) q h).prod s = if s ∈ l then h else 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih hl.2, List.mem_cons]
    by_cases hsa : s = a
    · subst hsa
      simp [hl.1]
    · simp [hsa, Pi.mulSingle_eq_of_ne]

private theorem exists_fin_generators_mod_center {H : Type u} [Group H]
    [Group.FG (H ⧸ Subgroup.center H)] :
    ∃ (m : ℕ) (gen : Fin m → H), Subgroup.closure (Set.range gen) ⊔ Subgroup.center H = ⊤ := by
  classical
  obtain ⟨Sfin, hSfin⟩ := Group.exists_of_isMulFG (G := H ⧸ Subgroup.center H)
  let m : ℕ := Sfin.card
  let eS : Fin m ≃ Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
  let gen : Fin m → H := fun i ↦ Classical.choose (QuotientGroup.mk_surjective (eS i).1)
  have hgen_mk : ∀ i : Fin m, QuotientGroup.mk (s := Subgroup.center H) (gen i) = (eS i).1 :=
    fun i ↦ Classical.choose_spec (QuotientGroup.mk_surjective (eS i).1)
  refine ⟨m, gen, eq_top_iff.mpr fun x _ ↦ ?_⟩
  let qHom : H →* H ⧸ Subgroup.center H := QuotientGroup.mk' (Subgroup.center H)
  have hSsub : (Sfin : Set (H ⧸ Subgroup.center H)) ⊆
      ((Subgroup.closure (Set.range gen)).map qHom : Set (H ⧸ Subgroup.center H)) := by
    intro q hq
    let i : Fin m := eS.symm ⟨q, hq⟩
    refine ⟨gen i, Subgroup.subset_closure ⟨i, rfl⟩, ?_⟩
    change QuotientGroup.mk (gen i) = q
    rw [hgen_mk i]
    simp [i]
  have hmapTop : (Subgroup.closure (Set.range gen)).map qHom = ⊤ := by
    rw [eq_top_iff, ← hSfin, Subgroup.closure_le]
    exact hSsub
  have hqx : qHom x ∈ (Subgroup.closure (Set.range gen)).map qHom := by
    rw [hmapTop]
    trivial
  obtain ⟨g, hg, hgx⟩ := Subgroup.mem_map.mp hqx
  have hdiff : g⁻¹ * x ∈ Subgroup.center H := by
    rw [← QuotientGroup.eq]
    exact hgx
  have hx : x = g * (g⁻¹ * x) := by group
  rw [hx]
  exact Subgroup.mul_mem_sup hg hdiff

private theorem commute_mulSingle_of_ne {S H : Type*} [DecidableEq S] [Group H]
    {s s' : S} (hne : s ≠ s') (a c : H) :
    Commute (Pi.mulSingle (M := fun _ : S ↦ H) s a) (Pi.mulSingle (M := fun _ : S ↦ H) s' c) := by
  change Pi.mulSingle (M := fun _ : S ↦ H) s a * Pi.mulSingle (M := fun _ : S ↦ H) s' c =
    Pi.mulSingle (M := fun _ : S ↦ H) s' c * Pi.mulSingle (M := fun _ : S ↦ H) s a
  funext q
  simp only [Pi.mul_apply, Pi.mulSingle_apply]
  by_cases h1 : q = s
  · subst h1
    simp [hne]
  · by_cases h2 : q = s'
    · subst h2
      simp [h1]
    · simp [h1, h2]

private theorem commute_of_mem_centralizer {H : Type*} [Group H] {A B : Subgroup H}
    (h : B ≤ Subgroup.centralizer (A : Set H)) {a c : H} (ha : a ∈ A) (hc : c ∈ B) :
    Commute a c :=
  h hc a ha

/-- **Algebraic-non-closedness lemma**: if `H / Z(H)` is finitely generated,
`b ^ (p ^ k) ∈ Z(H) \ Z(H) ^ (p ^ k)`, at most `n` pairwise commuting subgroups whose product is
`H` fail to centralize `{h ∈ H | h ^ (p ^ k) = 1, [h, b] = 1}`, and every subset `T ⊆ S` of size
at most `max n 1` admits `f ∈ F` equal to `1` on `T`, then the diagonal subgroup is not
algebraically closed in `(S → H) ⋊ F`. -/
theorem algebraic_non_closedness_lemma {H : Type u} [Group H]
    [Group.FG (H ⧸ Subgroup.center H)] {b : H} {p k n : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hbZ : b ^ (p ^ k) ∈ Subgroup.center H)
    (hbNotPow : ¬ ∃ z : Subgroup.center H, z ^ (p ^ k) = ⟨b ^ (p ^ k), hbZ⟩)
    (hmax : ∀ (t : ℕ) (K : Fin t → Subgroup H),
      IsCommutingSubgroupProduct t K →
      (∀ i, ¬ CentralizesSet (K i) (centralPowEscapeSet H p k b)) → t ≤ n)
    {S : Type} [Finite S] [Nonempty S] (F : AddSubgroup (S → ZMod (p ^ k)))
    (hcover : ∀ T : Finset S, T.card ≤ max n 1 → ∃ f ∈ F, ∀ s ∈ T, f s = 1) :
    ¬ IsAlgebraicallyClosedIn (diagEmbed b (pow_pos hp.pos k) hbZ F).range := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hN : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt hN⟩
  have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have : Fact (1 < p ^ k) := ⟨hpk_gt⟩
  have hval1 : (1 : ZMod (p ^ k)).val = 1 := ZMod.val_one (p ^ k)
  obtain ⟨m, gen, hgen⟩ := exists_fin_generators_mod_center (H := H)
  let G := semidirectPowGroup b hN hbZ F
  let D : Subgroup G := (diagEmbed b hN hbZ F).range
  let eD : H ≃* D := MulEquiv.ofBijective (diagEmbed b hN hbZ F).rangeRestrict
    ⟨fun a₁ a₂ h ↦ diagEmbed_injective b hN hbZ F (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩
  let S_list : List S := (List.finRange (Fintype.card S)).map (Fintype.equivFin S).symm
  have hS_nodup : S_list.Nodup :=
    (List.nodup_finRange _).map (Fintype.equivFin S).symm.injective
  have hS_mem : ∀ s : S, s ∈ S_list := fun s ↦ by
    refine List.mem_map.mpr ⟨Fintype.equivFin S s, List.mem_finRange _, ?_⟩
    simp
  let X : Type u := ULift.{u} (F ⊕ (Fin m × S))
  let vx : F → GX D X := fun f ↦ Monoid.Coprod.inr (FreeGroup.of (ULift.up (.inl f)))
  let vy : Fin m → S → GX D X := fun i s ↦ Monoid.Coprod.inr (FreeGroup.of (ULift.up (.inr (i, s))))
  let cb : GX D X := Monoid.Coprod.inl (eD b)
  let ch : Fin m → GX D X := fun i ↦ Monoid.Coprod.inl (eD (gen i))
  let E1 : Set (GX D X) := Set.range fun f : F ↦ vx f ^ (p ^ k)
  let E2 : Set (GX D X) := Set.range fun q : F × Fin m × S ↦
    (vx q.1)⁻¹ * vy q.2.1 q.2.2 * vx q.1 *
      ((cb ^ (q.1.1 q.2.2).val)⁻¹ * vy q.2.1 q.2.2 * cb ^ (q.1.1 q.2.2).val)⁻¹
  let E3 : Set (GX D X) := Set.range fun i : Fin m ↦ (S_list.map (vy i)).prod * (ch i)⁻¹
  let E4 : Set (GX D X) := Set.range fun q : Fin m × Fin m × {r : S × S // r.1 ≠ r.2} ↦
    (vy q.1 q.2.2.1.1)⁻¹ * (vy q.2.1 q.2.2.1.2)⁻¹ * vy q.1 q.2.2.1.1 * vy q.2.1 q.2.2.1.2
  let E5 : Set (GX D X) := Set.range fun f : F ↦ (vx f)⁻¹ * cb⁻¹ * vx f * cb
  let Eqs : Set (GX D X) := E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5
  have hEqs_fin : Eqs.Finite :=
    ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)
  let vG : X → G := fun x ↦ match x.down with
    | .inl f => SemidirectProduct.inr (ULift.up (Multiplicative.ofAdd f))
    | .inr (i, s) => SemidirectProduct.inl (Pi.mulSingle s (gen i))
  have hvG : vG ∈ V D.subtype Eqs := by
    rw [mem_V]
    intro eq heq
    have hev_vx : ∀ f : F, eval D.subtype vG (vx f) =
        SemidirectProduct.inr (ULift.up (Multiplicative.ofAdd f)) := fun f ↦ by
      simp [vx, vG]
    have hev_vy : ∀ i s, eval D.subtype vG (vy i s) =
        SemidirectProduct.inl (Pi.mulSingle s (gen i)) := fun i s ↦ by
      simp [vy, vG]
    have hev_cb : eval D.subtype vG cb = diagEmbed b hN hbZ F b := by
      simp only [cb, eval_inl, Subgroup.coe_subtype]
      rfl
    have hev_ch : ∀ i, eval D.subtype vG (ch i) = diagEmbed b hN hbZ F (gen i) := fun i ↦ by
      simp only [ch, eval_inl, Subgroup.coe_subtype]
      rfl
    rcases heq with ((((heq | heq) | heq) | heq) | heq)
    · rcases heq with ⟨f, rfl⟩
      rw [map_pow, hev_vx, ← map_pow]
      have hpow : (ULift.up (Multiplicative.ofAdd f) : ULift.{u} (Multiplicative F)) ^ (p ^ k) =
          1 := by
        apply MulEquiv.ulift.injective
        rw [map_pow, map_one]
        change (Multiplicative.ofAdd f) ^ (p ^ k) = 1
        apply Multiplicative.toAdd.injective
        ext s
        simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, AddSubgroup.coe_nsmul, Pi.smul_apply,
          nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      rw [hpow, map_one]
    · rcases heq with ⟨⟨f, i, s⟩, rfl⟩
      simp only [map_mul, map_inv, map_pow, hev_vx, hev_vy, hev_cb]
      let u : ULift.{u} (Multiplicative F) := ULift.up (Multiplicative.ofAdd f)
      have hlhs : (SemidirectProduct.inr u : G)⁻¹ *
          SemidirectProduct.inl (Pi.mulSingle s (gen i)) * SemidirectProduct.inr u =
          SemidirectProduct.inl ((powConjAction b hN hbZ F u)⁻¹ (Pi.mulSingle s (gen i))) := by
        rw [← map_inv, ← SemidirectProduct.inl_aut_inv]
      have hrhs : (diagEmbed b hN hbZ F b ^ (f.1 s).val)⁻¹ *
          SemidirectProduct.inl (Pi.mulSingle s (gen i)) *
          diagEmbed b hN hbZ F b ^ (f.1 s).val =
          SemidirectProduct.inl ((powConjAction b hN hbZ F u)⁻¹ (Pi.mulSingle s (gen i))) := by
        rw [← map_pow, ← map_inv, diagEmbed_apply, diagEmbed_apply, ← map_mul, ← map_mul]
        congr 1
        funext q
        rw [powConjAction_inv_apply]
        simp only [Pi.mul_apply, Pi.mulSingle_apply, u, toAdd_ofAdd]
        by_cases hqs : q = s
        · subst hqs
          simp
        · simp [hqs]
      rw [hlhs, hrhs, mul_inv_cancel]
    · rcases heq with ⟨i, rfl⟩
      simp only [map_mul, map_inv, map_list_prod, List.map_map, hev_ch]
      have hprod_eq : (List.map (eval D.subtype vG ∘ vy i) S_list).prod =
          diagEmbed b hN hbZ F (gen i) := by
        have hmap : List.map (eval D.subtype vG ∘ vy i) S_list =
            List.map (SemidirectProduct.inl ∘ fun q ↦ Pi.mulSingle q (gen i)) S_list := by
          refine List.map_congr_left fun q _ ↦ ?_
          exact hev_vy i q
        rw [hmap, ← List.map_map, ← map_list_prod, diagEmbed_apply]
        congr 1
        funext s
        simp [list_map_mulSingle_prod S_list hS_nodup (gen i) s, hS_mem s]
      rw [hprod_eq, mul_inv_cancel]
    · rcases heq with ⟨⟨i, j, ⟨⟨s, s'⟩, hne⟩⟩, rfl⟩
      simp only [map_mul, map_inv, hev_vy]
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      have hc := commute_mulSingle_of_ne hne (gen i) (gen j)
      have h1 : (Pi.mulSingle (M := fun _ : S ↦ H) s (gen i))⁻¹ *
          (Pi.mulSingle (M := fun _ : S ↦ H) s' (gen j))⁻¹ *
          Pi.mulSingle (M := fun _ : S ↦ H) s (gen i) *
          Pi.mulSingle (M := fun _ : S ↦ H) s' (gen j) = 1 := by
        rw [mul_assoc _ (Pi.mulSingle (M := fun _ : S ↦ H) s (gen i)), hc.eq, ← mul_assoc,
          inv_mul_cancel_right, inv_mul_cancel]
      rw [h1, map_one]
    · rcases heq with ⟨f, rfl⟩
      simp only [map_mul, map_inv, hev_vx, hev_cb]
      have hc := commute_inr_diagEmbed_base b hN hbZ F (ULift.up (Multiplicative.ofAdd f))
      rw [mul_assoc _ (SemidirectProduct.inr _), hc.eq, ← mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel]
  intro hAC
  obtain ⟨uD, huD⟩ := (isAlgebraicallyClosedIn_iff.mp hAC) X Eqs hEqs_fin ⟨vG, hvG⟩
  let x_f : F → H := fun f ↦ eD.symm (uD (ULift.up (.inl f)))
  let y : Fin m → S → H := fun i s ↦ eD.symm (uD (ULift.up (.inr (i, s))))
  have hev_uD : ∀ w ∈ Eqs, eD.symm (eval (MonoidHom.id D) uD w) = 1 := fun w hw ↦ by
    rw [mem_V.mp huD w hw, map_one]
  have hx_pow : ∀ f : F, x_f f ^ (p ^ k) = 1 := fun f ↦ by
    have h := hev_uD (vx f ^ (p ^ k)) (Or.inl (Or.inl (Or.inl (Or.inl ⟨f, rfl⟩))))
    simpa [vx, x_f] using h
  have hconj : ∀ (f : F) (i : Fin m) (s : S),
      (x_f f)⁻¹ * y i s * x_f f = (b ^ (f.1 s).val)⁻¹ * y i s * b ^ (f.1 s).val := fun f i s ↦ by
    have h := hev_uD _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨f, i, s⟩, rfl⟩))))
    simp only [vx, vy, cb, map_mul, map_inv, map_pow, eval_inr, eval_inl, FreeGroup.lift_apply_of,
      MonoidHom.id_apply, MulEquiv.symm_apply_apply] at h
    exact mul_inv_eq_one.mp h
  have hprod : ∀ i : Fin m, (S_list.map (y i)).prod = gen i := fun i ↦ by
    have h := hev_uD _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    simp only [ch, map_mul, map_inv, map_list_prod, List.map_map, eval_inl, MonoidHom.id_apply,
      MulEquiv.symm_apply_apply] at h
    have hmap : List.map (⇑eD.symm ∘ ⇑(eval (MonoidHom.id D) uD) ∘ vy i) S_list =
        List.map (y i) S_list := by
      refine List.map_congr_left fun s _ ↦ ?_
      simp [vy, y]
    rw [hmap] at h
    exact mul_inv_eq_one.mp h
  have hcomm_y : ∀ (i j : Fin m) (s s' : S), s ≠ s' → Commute (y i s) (y j s') :=
    fun i j s s' hne ↦ by
      have h := hev_uD _ (Or.inl (Or.inr ⟨⟨i, j, ⟨⟨s, s'⟩, hne⟩⟩, rfl⟩))
      simp only [vy, map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of] at h
      change y i s * y j s' = y j s' * y i s
      have h' : (y i s)⁻¹ * (y j s')⁻¹ * y i s * y j s' = 1 := h
      calc
        y i s * y j s' = y j s' * y i s * ((y i s)⁻¹ * (y j s')⁻¹ * y i s * y j s') := by group
        _ = y j s' * y i s := by rw [h', mul_one]
  have hcomm_xb : ∀ f : F, Commute (x_f f) b := fun f ↦ by
    have h := hev_uD _ (Or.inr ⟨f, rfl⟩)
    simp only [vx, cb, map_mul, map_inv, eval_inr, eval_inl, FreeGroup.lift_apply_of,
      MonoidHom.id_apply, MulEquiv.symm_apply_apply] at h
    change x_f f * b = b * x_f f
    have h' : (x_f f)⁻¹ * b⁻¹ * x_f f * b = 1 := h
    calc
      x_f f * b = b * x_f f * ((x_f f)⁻¹ * b⁻¹ * x_f f * b) := by group
      _ = b * x_f f := by rw [h', mul_one]
  let K : S → Subgroup H := fun s ↦ Subgroup.closure (Set.range fun i : Fin m ↦ y i s) ⊔
    Subgroup.center H
  have hK_comm : ∀ s s' : S, s ≠ s' → K s ≤ Subgroup.centralizer (K s' : Set H) := by
    intro s s' hne
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (fun z hz a _ ↦ Subgroup.mem_center_iff.mp hz a)
    rintro _ ⟨i, rfl⟩
    change y i s ∈ Subgroup.centralizer (K s' : Set H)
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    have hle : K s' ≤ Subgroup.centralizer {y i s} := by
      refine sup_le ((Subgroup.closure_le _).mpr ?_) (fun z hz a ha ↦ ?_)
      · rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        rintro _ rfl
        exact (hcomm_y i j s s' hne).eq
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact Subgroup.mem_center_iff.mp hz (y i s)
    exact (hle hc (y i s) rfl).symm
  have hK_top : (⨆ s : S, K s) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      rw [← hprod i]
      refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
      exact le_iSup K s (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))
    · exact le_sup_right.trans (le_iSup K (Classical.arbitrary S))
  let T : Finset S := Finset.univ.filter fun s ↦
    ¬ CentralizesSet (K s) (centralPowEscapeSet H p k b)
  have hT_card : T.card ≤ n := by
    by_cases hT : T.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hT
      let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
      let i₀ : Fin T.card := eT.symm ⟨t₀, ht₀⟩
      have hi₀ : (eT i₀).1 = t₀ := congrArg Subtype.val (eT.apply_symm_apply ⟨t₀, ht₀⟩)
      let R : Subgroup H := ⨆ (s : S) (_ : s ∉ T), K s
      let K' : Fin T.card → Subgroup H := fun i ↦ if i = i₀ then K t₀ ⊔ R else K (eT i).1
      have hK_le_K' : ∀ i : Fin T.card, K (eT i).1 ≤ K' i := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp only [K', ↓reduceIte, hi₀]
          exact le_sup_left
        · simp [K', hi]
      have hK'_comm : ∀ i j : Fin T.card, i ≠ j → ∀ a ∈ K' i, ∀ c ∈ K' j, Commute a c := by
        intro i j hij a ha c hc
        have hne_ij : (eT i).1 ≠ (eT j).1 := fun heq ↦ hij (eT.injective (Subtype.ext heq))
        have hR_comm : ∀ s ∈ T, R ≤ Subgroup.centralizer (K s : Set H) := fun s hs ↦
          iSup₂_le fun q hq ↦ hK_comm q s (fun heq ↦ hq (heq ▸ hs))
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i₀ := hij.symm
          have hle : K t₀ ⊔ R ≤ Subgroup.centralizer (K (eT j).1 : Set H) :=
            sup_le (hK_comm t₀ (eT j).1 (hi₀ ▸ hne_ij)) (hR_comm (eT j).1 (eT j).2)
          simp only [K', ↓reduceIte, hj] at ha hc
          exact (commute_of_mem_centralizer hle hc ha).symm
        · by_cases hj : j = i₀
          · subst hj
            have hle : K t₀ ⊔ R ≤ Subgroup.centralizer (K (eT i).1 : Set H) :=
              sup_le (hK_comm t₀ (eT i).1 (hi₀ ▸ hne_ij.symm)) (hR_comm (eT i).1 (eT i).2)
            simp only [K', hi, ↓reduceIte] at ha hc
            exact commute_of_mem_centralizer hle ha hc
          · simp only [K', hi, hj, ↓reduceIte] at ha hc
            exact (commute_of_mem_centralizer (hK_comm (eT i).1 (eT j).1 hne_ij) hc ha).symm
      have hK'_top : (⨆ i : Fin T.card, K' i) = ⊤ := by
        rw [eq_top_iff, ← hK_top]
        refine iSup_le fun s ↦ ?_
        by_cases hs : s ∈ T
        · let i : Fin T.card := eT.symm ⟨s, hs⟩
          have his : (eT i).1 = s := congrArg Subtype.val (eT.apply_symm_apply ⟨s, hs⟩)
          exact his ▸ (hK_le_K' i).trans (le_iSup K' i)
        · have hleR : K s ≤ R := le_iSup₂ (f := fun (q : S) (_ : q ∉ T) ↦ K q) s hs
          have hR_le : R ≤ K' i₀ := by
            simp only [K', ↓reduceIte]
            exact le_sup_right
          exact (hleR.trans hR_le).trans (le_iSup K' i₀)
      have hK'_nc : ∀ i : Fin T.card, ¬ CentralizesSet (K' i) (centralPowEscapeSet H p k b) := by
        intro i hcent
        have hmemT : (eT i).1 ∈ T := (eT i).2
        have hnc : ¬ CentralizesSet (K (eT i).1) (centralPowEscapeSet H p k b) :=
          (Finset.mem_filter.mp hmemT).2
        exact hnc fun a ha e he ↦ hcent a (hK_le_K' i ha) e he
      exact hmax T.card K' (isCommutingSubgroupProduct_iff.mpr ⟨hK'_comm, hK'_top⟩) hK'_nc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
      exact Nat.zero_le n
  obtain ⟨fT_val, hfT_mem, hfT_one⟩ := hcover T (le_trans hT_card (le_max_left n 1))
  let fT : F := ⟨fT_val, hfT_mem⟩
  have hx_mem_esc : ∀ f : F, x_f f ∈ centralPowEscapeSet H p k b :=
    fun f ↦ mem_centralPowEscapeSet.mpr ⟨hx_pow f, hcomm_xb f⟩
  have hcomm_y_all : ∀ (i : Fin m) (s : S), Commute (x_f fT * b⁻¹) (y i s) := by
    intro i s
    by_cases hs : s ∈ T
    · have hfTs : fT.1 s = 1 := hfT_one s hs
      have hEq := hconj fT i s
      rw [hfTs, hval1, pow_one] at hEq
      change (x_f fT * b⁻¹) * y i s = y i s * (x_f fT * b⁻¹)
      calc
        (x_f fT * b⁻¹) * y i s = x_f fT * (b⁻¹ * y i s * b) * b⁻¹ := by group
        _ = x_f fT * ((x_f fT)⁻¹ * y i s * x_f fT) * b⁻¹ := by rw [← hEq]
        _ = y i s * (x_f fT * b⁻¹) := by group
    · have hcent_s : CentralizesSet (K s) (centralPowEscapeSet H p k b) := by
        by_contra hnc
        exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnc⟩)
      have hy_mem : y i s ∈ K s := Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
      have hcomm_all_f : ∀ f : F, Commute (x_f f) (y i s) :=
        fun f ↦ (hcent_s (y i s) hy_mem (x_f f) (hx_mem_esc f)).symm
      obtain ⟨fs_val, hfs_mem, hfs_one⟩ := hcover {s} (by simp)
      let fs : F := ⟨fs_val, hfs_mem⟩
      have hfs_s : fs.1 s = 1 := hfs_one s (Finset.mem_singleton_self s)
      have hEq := hconj fs i s
      rw [hfs_s, hval1, pow_one] at hEq
      have hcomm_fs : (x_f fs)⁻¹ * y i s * x_f fs = y i s := by
        rw [mul_assoc, ← (hcomm_all_f fs).eq, inv_mul_cancel_left]
      have hcomm_b : Commute b (y i s) := by
        change b * y i s = y i s * b
        calc
          b * y i s = b * (b⁻¹ * y i s * b) := by rw [← hEq, hcomm_fs]
          _ = y i s * b := by group
      exact (hcomm_all_f fT).mul_left hcomm_b.inv_left
  have hcent_elt : x_f fT * b⁻¹ ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro g
    have htop : Subgroup.centralizer {x_f fT * b⁻¹} = ⊤ := by
      rw [eq_top_iff, ← hgen]
      refine sup_le ((Subgroup.closure_le _).mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        rintro _ rfl
        rw [← hprod i]
        exact (Commute.list_prod_right _ _ fun a ha ↦ by
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
          exact hcomm_y_all i s).eq
      · intro z hz
        rw [Subgroup.mem_centralizer_iff]
        rintro _ rfl
        exact Subgroup.mem_center_iff.mp hz _
    have hg : g ∈ Subgroup.centralizer {x_f fT * b⁻¹} := by
      rw [htop]
      trivial
    exact (hg (x_f fT * b⁻¹) rfl).symm
  refine hbNotPow ⟨⟨(x_f fT * b⁻¹)⁻¹, inv_mem hcent_elt⟩, Subtype.ext ?_⟩
  change ((x_f fT * b⁻¹)⁻¹) ^ (p ^ k) = b ^ (p ^ k)
  rw [inv_pow, (hcomm_xb fT).inv_right.mul_pow, hx_pow fT, one_mul, inv_pow, inv_inv]

end Papers.arxiv_2308_06837

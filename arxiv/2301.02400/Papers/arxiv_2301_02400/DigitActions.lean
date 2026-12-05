module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.Defs
import Mathlib.Tactic.Linarith

/-!
# Cyclic Digit-Shift Orbit Actions (`arXiv:2301.02400v1`)

This module defines fixed-point-free cyclic digit-shift actions on mixed-radix base-$p_i$/$q_j$
coordinates (`setRowDigit`, `setColDigit`) and constituent indices (`shiftThetaRow`,
`shiftThetaCol`), together with injectivity, difference-invariance, and finite orbit-averaging
(`sum_eq_zero_of_fin_orbit`).

## Main declarations

* `finAddMod`: modular addition on `Fin p` with cast lemma `finAddMod_zmod`.
* `sum_eq_zero_of_fin_orbit`: finite orbit-averaging cancellation lemma.
* `setRowDigit`, `setColDigit`: single-coordinate radix shifts preserving differences when the
  shifted digit agrees across two indices.
* `shiftThetaRow`, `shiftThetaCol`: least-significant radix digit shifts on
  `Fin (alphaVal p k q r)`.

## Source correspondence

* `sn-article.tex`:
  - Proof infrastructure for Section 2, Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`).

## Formalization Notes

None (auxiliary orbit-cancellation infrastructure for off-zero-lag vanishing).
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section FinDigitActions

/-- Modular addition `(u + v) mod p` on `Fin p` for `0 < p`. -/
def finAddMod {p : ℕ} (hp : 0 < p) (u v : Fin p) : Fin p :=
  ⟨(u.val + v.val) % p, Nat.mod_lt _ hp⟩

/-- Definitional formula for `finAddMod`. -/
theorem finAddMod_def {p : ℕ} (hp : 0 < p) (u v : Fin p) :
    finAddMod hp u v = ⟨(u.val + v.val) % p, Nat.mod_lt _ hp⟩ := by rfl

/-- Underlying natural number value of `finAddMod`. -/
@[simp]
theorem finAddMod_val {p : ℕ} (hp : 0 < p) (u v : Fin p) :
    (finAddMod hp u v).val = (u.val + v.val) % p := by rfl

/-- Left translation `u ↦ finAddMod hp u v` is injective on `Fin p`. -/
theorem finAddMod_injective {p : ℕ} (hp : 0 < p) (v : Fin p) :
    Function.Injective (fun u : Fin p ↦ finAddMod hp u v) := by
  intro u₁ u₂ heq
  have hmod : (u₁.val + v.val) % p = (u₂.val + v.val) % p := congrArg Fin.val heq
  have h1 := u₁.isLt; have h2 := u₂.isLt; have hv := v.isLt
  have hsub : ((u₁.val : ℤ) + v.val) % p = ((u₂.val : ℤ) + v.val) % p := by
    exact_mod_cast hmod
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hsub
  have hd : (p : ℤ) ∣ ((u₁.val : ℤ) - u₂.val) := by
    have : ((u₁.val : ℤ) + v.val) - ((u₂.val : ℤ) + v.val) = (u₁.val : ℤ) - u₂.val := by ring
    rw [← this]
    exact Int.dvd_of_emod_eq_zero hsub
  rcases hd with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  subst hk0
  exact Fin.ext (by omega)

/-- Cast of `finAddMod hp u v` to `ZMod p` equals `(u.val : ZMod p) + (v.val : ZMod p)`. -/
theorem finAddMod_zmod {p : ℕ} (hp : 0 < p) (u v : Fin p) :
    ((finAddMod hp u v).val : ZMod p) = (u.val : ZMod p) + (v.val : ZMod p) := by
  have : ((finAddMod hp u v).val : ℕ) = (u.val + v.val) % p := by rfl
  rw [this, ZMod.natCast_mod, Nat.cast_add]

/-- Orbit-averaging cancellation on a finite set. -/
theorem sum_eq_zero_of_fin_orbit {α : Type*} {p : ℕ}
    (hp : 0 < p) (s : Finset α) (f : α → ℂ) (act : Fin p → α → α)
    (hmem : ∀ m a, a ∈ s → act m a ∈ s)
    (hinj : ∀ m, Set.InjOn (act m) s)
    (horbit : ∀ a ∈ s, ∑ m : Fin p, f (act m a) = 0) :
    ∑ a ∈ s, f a = 0 := by
  classical
  have himg : ∀ m : Fin p, s.image (act m) = s := fun m ↦
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr (fun a ha ↦ hmem m a ha))
      (Finset.card_image_of_injOn (hinj m)).ge
  have hstep : ∀ m : Fin p, ∑ a ∈ s, f (act m a) = ∑ a ∈ s, f a := fun m ↦ by
    conv_rhs => rw [← himg m]
    exact (Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq ↦ hinj m ha₁ ha₂ heq)).symm
  have hsum : (p : ℂ) * ∑ a ∈ s, f a = 0 := by
    calc (p : ℂ) * ∑ a ∈ s, f a
        = ∑ _m : Fin p, ∑ a ∈ s, f a := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ m : Fin p, ∑ a ∈ s, f (act m a) :=
          Finset.sum_congr rfl fun m _ ↦ (hstep m).symm
      _ = ∑ a ∈ s, ∑ m : Fin p, f (act m a) := Finset.sum_comm
      _ = ∑ _a ∈ s, (0 : ℂ) := Finset.sum_congr rfl horbit
      _ = 0 := Finset.sum_const_zero
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp))

/-- Shift a single row coordinate `(i₀, e₀)` of `γ : Fin (innerRowLen p m)` by `v` mod `p i₀`. -/
def setRowDigit {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i₀ : Fin a) (e₀ : Fin (m i₀)) (v : Fin (p i₀)) :
    Fin (innerRowLen p m) :=
  let coords := innerRowEquiv p m hp γ
  let updated := Function.update coords i₀ (Function.update (coords i₀) e₀
    (finAddMod (hp i₀) (coords i₀ e₀) v))
  (innerRowEquiv p m hp).symm updated

/-- Coordinate evaluation of `setRowDigit`. -/
@[simp]
theorem innerRowCoord_setRowDigit {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i₀ : Fin a) (e₀ : Fin (m i₀)) (v : Fin (p i₀))
    (i : Fin a) (e : Fin (m i)) :
    innerRowCoord p m hp (setRowDigit p m hp γ i₀ e₀ v) i e =
      if h : i = i₀ then
        h ▸ Function.update (innerRowCoord p m hp γ i₀) e₀
          (finAddMod (hp i₀) (innerRowCoord p m hp γ i₀ e₀) v) (h ▸ e)
      else innerRowCoord p m hp γ i e := by
  dsimp only [setRowDigit]
  have h1 : innerRowCoord p m hp ((innerRowEquiv p m hp).symm
      (Function.update (innerRowEquiv p m hp γ) i₀
        (Function.update (innerRowEquiv p m hp γ i₀) e₀
          (finAddMod (hp i₀) (innerRowEquiv p m hp γ i₀ e₀) v)))) i e =
      Function.update (innerRowEquiv p m hp γ) i₀
        (Function.update (innerRowEquiv p m hp γ i₀) e₀
          (finAddMod (hp i₀) (innerRowEquiv p m hp γ i₀ e₀) v)) i e := by
    rw [← innerRowEquiv_apply, Equiv.apply_symm_apply]
  rw [h1]
  have hfn : innerRowEquiv p m hp γ = innerRowCoord p m hp γ :=
    funext fun i' ↦ funext fun e' ↦ innerRowEquiv_apply p m hp γ i' e'
  rw [hfn]
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceDIte, Function.update_self]
  · simp only [hi, ↓reduceDIte, Function.update_of_ne hi]

/-- Evaluation of `setRowDigit` at the shifted coordinate `(i₀, e₀)`. -/
theorem innerRowCoord_setRowDigit_self {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i₀ : Fin a) (e₀ : Fin (m i₀)) (v : Fin (p i₀)) :
    innerRowCoord p m hp (setRowDigit p m hp γ i₀ e₀ v) i₀ e₀ =
      finAddMod (hp i₀) (innerRowCoord p m hp γ i₀ e₀) v := by
  simp

/-- Evaluation of `setRowDigit` at a distinct position `e ≠ e₀` in block `i₀`. -/
theorem innerRowCoord_setRowDigit_ne_pos {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i₀ : Fin a) {e₀ e : Fin (m i₀)} (he : e ≠ e₀) (v : Fin (p i₀)) :
    innerRowCoord p m hp (setRowDigit p m hp γ i₀ e₀ v) i₀ e = innerRowCoord p m hp γ i₀ e := by
  simp [Function.update_of_ne he]

/-- Evaluation of `setRowDigit` in a distinct block `i ≠ i₀`. -/
theorem innerRowCoord_setRowDigit_ne_block {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) {i₀ i : Fin a} (hi : i ≠ i₀) (e₀ : Fin (m i₀))
    (e : Fin (m i)) (v : Fin (p i₀)) :
    innerRowCoord p m hp (setRowDigit p m hp γ i₀ e₀ v) i e = innerRowCoord p m hp γ i e := by
  simp [hi]

/-- `setRowDigit` is injective in `γ` for every shift `v`. -/
theorem setRowDigit_injective {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (i₀ : Fin a) (e₀ : Fin (m i₀)) (v : Fin (p i₀)) :
    Function.Injective (fun γ ↦ setRowDigit p m hp γ i₀ e₀ v) := by
  intro γ₁ γ₂ heq
  refine (innerRowEquiv p m hp).injective (funext fun i ↦ funext fun e ↦ ?_)
  rw [innerRowEquiv_apply, innerRowEquiv_apply]
  have hcoord := congrArg (fun γ ↦ innerRowCoord p m hp γ i e) heq
  by_cases hi : i = i₀
  · subst hi
    by_cases he : e = e₀
    · subst he
      simp only [innerRowCoord_setRowDigit_self] at hcoord
      exact finAddMod_injective (hp i) v hcoord
    · rwa [innerRowCoord_setRowDigit_ne_pos p m hp γ₁ i he v,
        innerRowCoord_setRowDigit_ne_pos p m hp γ₂ i he v] at hcoord
  · rwa [innerRowCoord_setRowDigit_ne_block p m hp γ₁ hi e₀ e v,
      innerRowCoord_setRowDigit_ne_block p m hp γ₂ hi e₀ e v] at hcoord

private lemma setRowDigit_val_int_sub {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i₀ : Fin a) (e₀ : Fin (m i₀)) (v : Fin (p i₀)) :
    ((setRowDigit p m hp γ i₀ e₀ v).val : ℤ) - (γ.val : ℤ) =
      (((finAddMod (hp i₀) (innerRowCoord p m hp γ i₀ e₀) v).val : ℤ) -
        (innerRowCoord p m hp γ i₀ e₀).val) *
        ((p i₀ ^ e₀.val * InformationTheory.mixedRadixStride (fun i ↦ p i ^ m i) i₀ : ℕ) : ℤ) := by
  have hγ : γ = (innerRowEquiv p m hp).symm (innerRowEquiv p m hp γ) :=
    ((innerRowEquiv p m hp).symm_apply_apply γ).symm
  conv_lhs => rhs; rw [hγ]
  dsimp only [setRowDigit]
  rw [innerRowEquiv_symm_val, innerRowEquiv_symm_val]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
  · simp only [Function.update_self, ← sub_mul]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e₀]
    · simp only [Function.update_self, innerRowEquiv_apply]
      ring
    · intro e _ he
      simp [Function.update_of_ne he]
    · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Simultaneous `setRowDigit` shift on two indices sharing the digit at `(i₀, e₀)` preserves
their integer difference `γ₂ - γ₁`. -/
theorem setRowDigit_diff_invariant {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    {γ₁ γ₂ : Fin (innerRowLen p m)} (i₀ : Fin a) (e₀ : Fin (m i₀))
    (heq : innerRowCoord p m hp γ₁ i₀ e₀ = innerRowCoord p m hp γ₂ i₀ e₀) (v : Fin (p i₀)) :
    ((setRowDigit p m hp γ₂ i₀ e₀ v).val : ℤ) - ((setRowDigit p m hp γ₁ i₀ e₀ v).val : ℤ) =
      (γ₂.val : ℤ) - (γ₁.val : ℤ) := by
  have h1 := setRowDigit_val_int_sub p m hp γ₁ i₀ e₀ v
  have h2 := setRowDigit_val_int_sub p m hp γ₂ i₀ e₀ v
  rw [heq] at h1
  linarith

/-- Shift a single column coordinate `(j₀, o₀)` of `μ : Fin (innerColLen q n)` by `v` mod `q j₀`.
-/
def setColDigit {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j₀ : Fin b) (o₀ : Fin (n j₀)) (v : Fin (q j₀)) :
    Fin (innerColLen q n) :=
  let coords := innerColEquiv q n hq μ
  let updated := Function.update coords j₀ (Function.update (coords j₀) o₀
    (finAddMod (hq j₀) (coords j₀ o₀) v))
  (innerColEquiv q n hq).symm updated

/-- Coordinate evaluation of `setColDigit`. -/
@[simp]
theorem innerColCoord_setColDigit {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j₀ : Fin b) (o₀ : Fin (n j₀)) (v : Fin (q j₀))
    (j : Fin b) (o : Fin (n j)) :
    innerColCoord q n hq (setColDigit q n hq μ j₀ o₀ v) j o =
      if h : j = j₀ then
        h ▸ Function.update (innerColCoord q n hq μ j₀) o₀
          (finAddMod (hq j₀) (innerColCoord q n hq μ j₀ o₀) v) (h ▸ o)
      else innerColCoord q n hq μ j o := by
  dsimp only [setColDigit]
  have h1 : innerColCoord q n hq ((innerColEquiv q n hq).symm
      (Function.update (innerColEquiv q n hq μ) j₀
        (Function.update (innerColEquiv q n hq μ j₀) o₀
          (finAddMod (hq j₀) (innerColEquiv q n hq μ j₀ o₀) v)))) j o =
      Function.update (innerColEquiv q n hq μ) j₀
        (Function.update (innerColEquiv q n hq μ j₀) o₀
          (finAddMod (hq j₀) (innerColEquiv q n hq μ j₀ o₀) v)) j o := by
    rw [← innerColEquiv_apply, Equiv.apply_symm_apply]
  rw [h1]
  have hfn : innerColEquiv q n hq μ = innerColCoord q n hq μ :=
    funext fun j' ↦ funext fun o' ↦ innerColEquiv_apply q n hq μ j' o'
  rw [hfn]
  by_cases hj : j = j₀
  · subst hj
    simp only [↓reduceDIte, Function.update_self]
  · simp only [hj, ↓reduceDIte, Function.update_of_ne hj]

/-- Evaluation of `setColDigit` at the shifted coordinate `(j₀, o₀)`. -/
theorem innerColCoord_setColDigit_self {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j₀ : Fin b) (o₀ : Fin (n j₀)) (v : Fin (q j₀)) :
    innerColCoord q n hq (setColDigit q n hq μ j₀ o₀ v) j₀ o₀ =
      finAddMod (hq j₀) (innerColCoord q n hq μ j₀ o₀) v := by
  simp

/-- Evaluation of `setColDigit` at a distinct position `o ≠ o₀` in block `j₀`. -/
theorem innerColCoord_setColDigit_ne_pos {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j₀ : Fin b) {o₀ o : Fin (n j₀)} (ho : o ≠ o₀) (v : Fin (q j₀)) :
    innerColCoord q n hq (setColDigit q n hq μ j₀ o₀ v) j₀ o = innerColCoord q n hq μ j₀ o := by
  simp [Function.update_of_ne ho]

/-- Evaluation of `setColDigit` in a distinct block `j ≠ j₀`. -/
theorem innerColCoord_setColDigit_ne_block {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) {j₀ j : Fin b} (hj : j ≠ j₀) (o₀ : Fin (n j₀))
    (o : Fin (n j)) (v : Fin (q j₀)) :
    innerColCoord q n hq (setColDigit q n hq μ j₀ o₀ v) j o = innerColCoord q n hq μ j o := by
  simp [hj]

/-- `setColDigit` is injective in `μ` for every shift `v`. -/
theorem setColDigit_injective {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (j₀ : Fin b) (o₀ : Fin (n j₀)) (v : Fin (q j₀)) :
    Function.Injective (fun μ ↦ setColDigit q n hq μ j₀ o₀ v) := by
  intro μ₁ μ₂ heq
  refine (innerColEquiv q n hq).injective (funext fun j ↦ funext fun o ↦ ?_)
  rw [innerColEquiv_apply, innerColEquiv_apply]
  have hcoord := congrArg (fun μ ↦ innerColCoord q n hq μ j o) heq
  by_cases hj : j = j₀
  · subst hj
    by_cases ho : o = o₀
    · subst ho
      simp only [innerColCoord_setColDigit_self] at hcoord
      exact finAddMod_injective (hq j) v hcoord
    · rwa [innerColCoord_setColDigit_ne_pos q n hq μ₁ j ho v,
        innerColCoord_setColDigit_ne_pos q n hq μ₂ j ho v] at hcoord
  · rwa [innerColCoord_setColDigit_ne_block q n hq μ₁ hj o₀ o v,
      innerColCoord_setColDigit_ne_block q n hq μ₂ hj o₀ o v] at hcoord

private lemma setColDigit_val_int_sub {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j₀ : Fin b) (o₀ : Fin (n j₀)) (v : Fin (q j₀)) :
    ((setColDigit q n hq μ j₀ o₀ v).val : ℤ) - (μ.val : ℤ) =
      (((finAddMod (hq j₀) (innerColCoord q n hq μ j₀ o₀) v).val : ℤ) -
        (innerColCoord q n hq μ j₀ o₀).val) *
        ((q j₀ ^ o₀.val * InformationTheory.mixedRadixStride (fun j ↦ q j ^ n j) j₀ : ℕ) : ℤ) := by
  have hμ : μ = (innerColEquiv q n hq).symm (innerColEquiv q n hq μ) :=
    ((innerColEquiv q n hq).symm_apply_apply μ).symm
  conv_lhs => rhs; rw [hμ]
  dsimp only [setColDigit]
  rw [innerColEquiv_symm_val, innerColEquiv_symm_val]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
  · simp only [Function.update_self, ← sub_mul]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single o₀]
    · simp only [Function.update_self, innerColEquiv_apply]
      ring
    · intro o _ ho
      simp [Function.update_of_ne ho]
    · intro hmem; exact absurd (Finset.mem_univ o₀) hmem
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

/-- Simultaneous `setColDigit` shift on two indices sharing the digit at `(j₀, o₀)` preserves
their integer difference `μ₂ - μ₁`. -/
theorem setColDigit_diff_invariant {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    {μ₁ μ₂ : Fin (innerColLen q n)} (j₀ : Fin b) (o₀ : Fin (n j₀))
    (heq : innerColCoord q n hq μ₁ j₀ o₀ = innerColCoord q n hq μ₂ j₀ o₀) (v : Fin (q j₀)) :
    ((setColDigit q n hq μ₂ j₀ o₀ v).val : ℤ) - ((setColDigit q n hq μ₁ j₀ o₀ v).val : ℤ) =
      (μ₂.val : ℤ) - (μ₁.val : ℤ) := by
  have h1 := setColDigit_val_int_sub q n hq μ₁ j₀ o₀ v
  have h2 := setColDigit_val_int_sub q n hq μ₂ j₀ o₀ v
  rw [heq] at h1
  linarith

end FinDigitActions

section ThetaActions

/-- Shift component `i₀` of `θ : Fin (alphaVal p k q r)` by `v : Fin (p i₀)` on its least
significant base-`p i₀` digit (when `1 ≤ k i₀`). -/
def shiftThetaRow {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (i₀ : Fin a) (hk : 1 ≤ k i₀) (θ : Fin (alphaVal p k q r)) (v : Fin (p i₀)) :
    Fin (alphaVal p k q r) :=
  let pair := thetaEquiv p k q r hp hq θ
  let x := pair.1 i₀
  let x' : Fin (p i₀ ^ k i₀) :=
    (InformationTheory.littleEndianDigitEquiv (p i₀) (k i₀) (hp i₀)).symm
      (Function.update (InformationTheory.littleEndianDigit (p i₀) (k i₀) (hp i₀) x)
        ⟨0, hk⟩ (finAddMod (hp i₀)
          (InformationTheory.littleEndianDigit (p i₀) (k i₀) (hp i₀) x ⟨0, hk⟩) v))
  (thetaEquiv p k q r hp hq).symm (Function.update pair.1 i₀ x', pair.2)

/-- `shiftThetaRow` is injective in `θ` for every shift `v`. -/
theorem shiftThetaRow_injective {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (i₀ : Fin a) (hk : 1 ≤ k i₀) (v : Fin (p i₀)) :
    Function.Injective (fun θ ↦ shiftThetaRow p k q r hp hq i₀ hk θ v) := by
  intro θ₁ θ₂ heq
  apply (thetaEquiv p k q r hp hq).injective
  have hpair := congrArg (thetaEquiv p k q r hp hq) heq
  simp only [shiftThetaRow, Equiv.apply_symm_apply] at hpair
  have h1 := (Prod.mk.inj hpair).1
  have h2 := (Prod.mk.inj hpair).2
  refine Prod.ext (funext fun i ↦ ?_) h2
  by_cases hi : i = i₀
  · subst hi
    have hx := congrFun h1 i
    simp only [Function.update_self] at hx
    have hdig := (InformationTheory.littleEndianDigitEquiv (p i) (k i) (hp i)).symm.injective hx
    apply InformationTheory.eq_of_littleEndianDigit_eq (hp i)
    intro e
    have hde := congrFun hdig e
    by_cases he0 : e = ⟨0, hk⟩
    · subst he0
      simp only [Function.update_self] at hde
      exact finAddMod_injective (hp i) v hde
    · simpa [Function.update_of_ne he0] using hde
  · have hx := congrFun h1 i
    simpa [Function.update_of_ne hi] using hx

/-- Modulo `p i₀`, `shiftThetaRow` shifts `(thetaEquiv ... θ).1 i₀` by `v` and fixes all other
row and column coordinates. -/
theorem thetaEquiv_shiftThetaRow {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (i₀ : Fin a) (hk : 1 ≤ k i₀) (θ : Fin (alphaVal p k q r)) (v : Fin (p i₀)) :
    (((((thetaEquiv p k q r hp hq (shiftThetaRow p k q r hp hq i₀ hk θ v)).1 i₀).val : ℕ) :
        ZMod (p i₀)) =
      (((thetaEquiv p k q r hp hq θ).1 i₀).val : ZMod (p i₀)) + (v.val : ZMod (p i₀))) ∧
    (∀ i ≠ i₀, (thetaEquiv p k q r hp hq (shiftThetaRow p k q r hp hq i₀ hk θ v)).1 i =
      (thetaEquiv p k q r hp hq θ).1 i) ∧
    ((thetaEquiv p k q r hp hq (shiftThetaRow p k q r hp hq i₀ hk θ v)).2 =
      (thetaEquiv p k q r hp hq θ).2) := by
  dsimp only [shiftThetaRow]
  rw [Equiv.apply_symm_apply]
  refine ⟨?_, fun i hi ↦ ?_, rfl⟩
  · simp only [Function.update_self, InformationTheory.littleEndianDigitEquiv_symm_val]
    have hpow : p i₀ ^ (⟨0, hk⟩ : Fin (k i₀)).val = 1 := pow_zero _
    have hsplit : ∀ f : Fin (k i₀) → Fin (p i₀),
        (∑ e : Fin (k i₀), (f e).val * p i₀ ^ e.val) =
          (f ⟨0, hk⟩).val + ∑ e ∈ Finset.univ.erase ⟨0, hk⟩, (f e).val * p i₀ ^ e.val := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ (fun e ↦ (f e).val * p i₀ ^ e.val)
        (Finset.mem_univ _), hpow, mul_one]
    have hmod_erase : ∀ (f : Fin (k i₀) → Fin (p i₀)) (e : Fin (k i₀)),
        e ∈ Finset.univ.erase ⟨0, hk⟩ →
        (((f e).val * p i₀ ^ e.val : ℕ) : ZMod (p i₀)) = 0 := by
      intro f e he
      have hne : e ≠ ⟨0, hk⟩ := Finset.ne_of_mem_erase he
      have hpos : 0 < e.val := by
        by_contra h0
        apply hne
        ext
        dsimp only
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hd, pow_succ, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, mul_zero]
    rw [hsplit]
    have hx_orig := InformationTheory.sum_littleEndianDigit_mul_pow (p i₀) (k i₀) (hp i₀)
      ((thetaEquiv p k q r hp hq θ).1 i₀)
    rw [← hx_orig]
    conv_rhs => lhs; rw [hsplit]
    push_cast
    have h0 : ∀ f : Fin (k i₀) → Fin (p i₀),
        (∑ e ∈ Finset.univ.erase ⟨0, hk⟩,
          ((f e).val : ZMod (p i₀)) * (p i₀ : ZMod (p i₀)) ^ e.val) = 0 := fun f ↦
      Finset.sum_eq_zero fun e he ↦ by
        simpa [Nat.cast_mul, Nat.cast_pow] using hmod_erase f e he
    rw [h0, h0, add_zero, add_zero, Function.update_self, finAddMod_zmod]
  · simp [Function.update_of_ne hi]

/-- Shift component `j₀` of `θ : Fin (alphaVal p k q r)` by `v : Fin (q j₀)` on its least
significant base-`q j₀` digit (when `1 ≤ r j₀`). -/
def shiftThetaCol {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (j₀ : Fin b) (hr : 1 ≤ r j₀) (θ : Fin (alphaVal p k q r)) (v : Fin (q j₀)) :
    Fin (alphaVal p k q r) :=
  let pair := thetaEquiv p k q r hp hq θ
  let y := pair.2 j₀
  let y' : Fin (q j₀ ^ r j₀) :=
    (InformationTheory.littleEndianDigitEquiv (q j₀) (r j₀) (hq j₀)).symm
      (Function.update (InformationTheory.littleEndianDigit (q j₀) (r j₀) (hq j₀) y)
        ⟨0, hr⟩ (finAddMod (hq j₀)
          (InformationTheory.littleEndianDigit (q j₀) (r j₀) (hq j₀) y ⟨0, hr⟩) v))
  (thetaEquiv p k q r hp hq).symm (pair.1, Function.update pair.2 j₀ y')

/-- `shiftThetaCol` is injective in `θ` for every shift `v`. -/
theorem shiftThetaCol_injective {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (j₀ : Fin b) (hr : 1 ≤ r j₀) (v : Fin (q j₀)) :
    Function.Injective (fun θ ↦ shiftThetaCol p k q r hp hq j₀ hr θ v) := by
  intro θ₁ θ₂ heq
  apply (thetaEquiv p k q r hp hq).injective
  have hpair := congrArg (thetaEquiv p k q r hp hq) heq
  simp only [shiftThetaCol, Equiv.apply_symm_apply] at hpair
  have h1 := (Prod.mk.inj hpair).1
  have h2 := (Prod.mk.inj hpair).2
  refine Prod.ext h1 (funext fun j ↦ ?_)
  by_cases hj : j = j₀
  · subst hj
    have hy := congrFun h2 j
    simp only [Function.update_self] at hy
    have hdig := (InformationTheory.littleEndianDigitEquiv (q j) (r j) (hq j)).symm.injective hy
    apply InformationTheory.eq_of_littleEndianDigit_eq (hq j)
    intro o
    have hdo := congrFun hdig o
    by_cases ho0 : o = ⟨0, hr⟩
    · subst ho0
      simp only [Function.update_self] at hdo
      exact finAddMod_injective (hq j) v hdo
    · simpa [Function.update_of_ne ho0] using hdo
  · have hy := congrFun h2 j
    simpa [Function.update_of_ne hj] using hy

/-- Modulo `q j₀`, `shiftThetaCol` shifts `(thetaEquiv ... θ).2 j₀` by `v` and fixes all other
row and column coordinates. -/
theorem thetaEquiv_shiftThetaCol {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (j₀ : Fin b) (hr : 1 ≤ r j₀) (θ : Fin (alphaVal p k q r)) (v : Fin (q j₀)) :
    (((((thetaEquiv p k q r hp hq (shiftThetaCol p k q r hp hq j₀ hr θ v)).2 j₀).val : ℕ) :
        ZMod (q j₀)) =
      (((thetaEquiv p k q r hp hq θ).2 j₀).val : ZMod (q j₀)) + (v.val : ZMod (q j₀))) ∧
    (∀ j ≠ j₀, (thetaEquiv p k q r hp hq (shiftThetaCol p k q r hp hq j₀ hr θ v)).2 j =
      (thetaEquiv p k q r hp hq θ).2 j) ∧
    ((thetaEquiv p k q r hp hq (shiftThetaCol p k q r hp hq j₀ hr θ v)).1 =
      (thetaEquiv p k q r hp hq θ).1) := by
  dsimp only [shiftThetaCol]
  rw [Equiv.apply_symm_apply]
  refine ⟨?_, fun j hj ↦ ?_, rfl⟩
  · simp only [Function.update_self, InformationTheory.littleEndianDigitEquiv_symm_val]
    have hpow : q j₀ ^ (⟨0, hr⟩ : Fin (r j₀)).val = 1 := pow_zero _
    have hsplit : ∀ f : Fin (r j₀) → Fin (q j₀),
        (∑ o : Fin (r j₀), (f o).val * q j₀ ^ o.val) =
          (f ⟨0, hr⟩).val + ∑ o ∈ Finset.univ.erase ⟨0, hr⟩, (f o).val * q j₀ ^ o.val := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ (fun o ↦ (f o).val * q j₀ ^ o.val)
        (Finset.mem_univ _), hpow, mul_one]
    have hmod_erase : ∀ (f : Fin (r j₀) → Fin (q j₀)) (o : Fin (r j₀)),
        o ∈ Finset.univ.erase ⟨0, hr⟩ →
        (((f o).val * q j₀ ^ o.val : ℕ) : ZMod (q j₀)) = 0 := by
      intro f o ho
      have hne : o ≠ ⟨0, hr⟩ := Finset.ne_of_mem_erase ho
      have hpos : 0 < o.val := by
        by_contra h0
        apply hne
        ext
        dsimp only
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hd, pow_succ, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, mul_zero]
    rw [hsplit]
    have hy_orig := InformationTheory.sum_littleEndianDigit_mul_pow (q j₀) (r j₀) (hq j₀)
      ((thetaEquiv p k q r hp hq θ).2 j₀)
    rw [← hy_orig]
    conv_rhs => lhs; rw [hsplit]
    push_cast
    have h0 : ∀ f : Fin (r j₀) → Fin (q j₀),
        (∑ o ∈ Finset.univ.erase ⟨0, hr⟩,
          ((f o).val : ZMod (q j₀)) * (q j₀ : ZMod (q j₀)) ^ o.val) = 0 := fun f ↦
      Finset.sum_eq_zero fun o ho ↦ by
        simpa [Nat.cast_mul, Nat.cast_pow] using hmod_erase f o ho
    rw [h0, h0, add_zero, add_zero, Function.update_self, finAddMod_zmod]
  · simp [Function.update_of_ne hj]

end ThetaActions

end Papers.arxiv_2301_02400

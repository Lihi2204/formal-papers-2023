module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dolan, "A fixed point theorem for
   COFEs", arXiv:2306.01662, https://arxiv.org/abs/2306.01662. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01662.Defs
public import Papers.arxiv_2306_01662.FixedPoint

import Mathlib.Tactic.Common

/-!
# Example: The Krstić–Matthews Operator on `ℕ → ℕ`

Formalizes Section 4 (, `main.tex:374-410`) and the non-converse claim in
Section 3 (`main.tex:341-342`) of Stephen Dolan, *A fixed point theorem for COFEs*
(`arXiv:2306.01662`), together with concrete non-degenerate witnesses for both fixed-point
theorems.

## Main definitions

* `Papers.arxiv_2306_01662.instCOFENatFun`: prefix-agreement COFE structure on `ℕ → α`
  (`f ≡ₙ g ↔ ∀ k < n, f k = g k`), instantiating `ℕ → ℕ` (`main.tex:390-394`).
* `Papers.arxiv_2306_01662.krsticMatthewsOp`: the operator
  `T f x = if x = 0 then 0 else f (f (x - 1))` (`main.tex:376-388`).

## Main results

* `Papers.arxiv_2306_01662.not_isContractive_krsticMatthewsOp`: `T` is not contractive
  (`main.tex:396-397`).
* `Papers.arxiv_2306_01662.krsticMatthewsOp_partialFixedPt_eq_zero`: Lemma (`main.tex:401-404`):
  if `T f ≡ₙ f`, then `∀ k < n, f k = 0`.
* `Papers.arxiv_2306_01662.isContractiveOnFixedPoints_krsticMatthewsOp`: `T` is contractive on
  fixed points (`main.tex:406-408`).
* `Papers.arxiv_2306_01662.exists_isContractiveOnFixedPoints_not_isContractive`: contractivity
  on fixed points is strictly weaker than contractivity (`main.tex:341-342`).
* `Papers.arxiv_2306_01662.krsticMatthewsOp_unique_fixedPt`: the unique fixed point of `T` is
  `fun _ ↦ 0`, and iterates `T^[n] f` from any `f` converge to `fun _ ↦ 0` (`main.tex:408-409`).
* `Papers.arxiv_2306_01662.witness_contractive_fixedPt`: non-degenerate witness for
  `exists_unique_fixedPt_of_isContractive` on `ℕ → ℕ` with non-constant fixed point `id`.
-/

public section

namespace Papers.arxiv_2306_01662

universe u

section PrefixCOFE

/-- Prefix-agreement OFE structure on `ℕ → α`: `f ≡ₙ g` iff `∀ k < n, f k = g k`
(`main.tex:390-394`). -/
@[expose, instance_reducible]
def ofeNatFun {α : Type u} : OFE (ℕ → α) where
  equiv n f g := ∀ k < n, f k = g k
  equiv_refl _ _ _ _ := rfl
  equiv_symm h k hk := (h k hk).symm
  equiv_trans h1 h2 k hk := (h1 k hk).trans (h2 k hk)
  equiv_zero _ _ _ hk := absurd hk (Nat.not_lt_zero _)
  equiv_antitone hmn h k hk := h k (Nat.lt_of_lt_of_le hk hmn)
  equiv_ext h := funext fun k ↦ h (k + 1) k (Nat.lt_succ_self k)

/-- Prefix-agreement COFE structure on `ℕ → α`: `f ≡ₙ g` iff `∀ k < n, f k = g k`
(`main.tex:390-394`). -/
instance instCOFENatFun {α : Type u} : COFE (ℕ → α) where
  toOFE := ofeNatFun
  complete F hF := by
    let _ : OFE (ℕ → α) := ofeNatFun
    refine ⟨fun k ↦ F (k + 1) k, OFE.isLimit_iff.mpr fun n k hk ↦ ?_⟩
    have hle : k + 1 ≤ n := hk
    have heq : @OFE.equiv (ℕ → α) ofeNatFun (k + 1) (F (k + 1)) (F n) := hF.equiv_of_le hle
    exact (heq k (Nat.lt_succ_self k)).symm

/-- Characterization of approximate equality in the prefix COFE `ℕ → α` (`main.tex:393`). -/
theorem natFun_equiv_iff {α : Type u} {n : ℕ} {f g : ℕ → α} :
    OFE.equiv n f g ↔ ∀ k < n, f k = g k :=
  Iff.rfl

end PrefixCOFE

section KrsticMatthews

/-- The Krstić–Matthews operator `T : (ℕ → ℕ) → (ℕ → ℕ)` defined by
`T f x = if x = 0 then 0 else f (f (x - 1))` (`main.tex:376-388`). -/
def krsticMatthewsOp (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = 0 then 0 else f (f (x - 1))

/-- Evaluation of `krsticMatthewsOp` at `0`. -/
@[simp]
theorem krsticMatthewsOp_zero (f : ℕ → ℕ) : krsticMatthewsOp f 0 = 0 := by
  unfold krsticMatthewsOp
  rfl

/-- Evaluation of `krsticMatthewsOp` at `x + 1`. -/
@[simp]
theorem krsticMatthewsOp_succ (f : ℕ → ℕ) (x : ℕ) :
    krsticMatthewsOp f (x + 1) = f (f x) := by
  unfold krsticMatthewsOp
  rfl

/-- The operator `T` is not contractive in the prefix COFE on `ℕ → ℕ` (`main.tex:396-397`). -/
theorem not_isContractive_krsticMatthewsOp : ¬ IsContractive krsticMatthewsOp := by
  intro hc
  let f : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 0
  let g : ℕ → ℕ := fun _ ↦ 1
  have hfg : OFE.equiv 1 f g := by
    rw [natFun_equiv_iff]
    intro k hk
    cases k with
    | zero => rfl
    | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)))
  have hT : OFE.equiv 2 (krsticMatthewsOp f) (krsticMatthewsOp g) :=
    (isContractive_iff.mp hc) 1 f g hfg
  have h1 : krsticMatthewsOp f 1 = krsticMatthewsOp g 1 :=
    (natFun_equiv_iff.mp hT) 1 (Nat.lt_succ_self 1)
  simp only [krsticMatthewsOp_succ, f, g] at h1
  exact Nat.zero_ne_one h1

/-- **Lemma** (`main.tex:401-404`): if `T f ≡ₙ f`, then `∀ k < n, f k = 0`. -/
theorem krsticMatthewsOp_partialFixedPt_eq_zero {f : ℕ → ℕ} {n : ℕ}
    (h : OFE.equiv n (krsticMatthewsOp f) f) : ∀ k < n, f k = 0 := by
  induction n with
  | zero =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    have ihm : ∀ k < m, f k = 0 := ih (OFE.equiv_of_succ h)
    intro k hk
    have hkf : krsticMatthewsOp f k = f k := (natFun_equiv_iff.mp h) k hk
    cases k with
    | zero =>
      rw [← hkf, krsticMatthewsOp_zero]
    | succ j =>
      have hjm : j < m := Nat.lt_of_succ_lt_succ hk
      have h0m : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j) hjm
      rw [← hkf, krsticMatthewsOp_succ, ihm j hjm, ihm 0 h0m]

/-- The operator `T` is contractive on fixed points (`main.tex:406-408`). -/
theorem isContractiveOnFixedPoints_krsticMatthewsOp :
    IsContractiveOnFixedPoints krsticMatthewsOp := by
  rw [isContractiveOnFixedPoints_iff_partialFixedPoints]
  intro n f g _ hf hg
  have hf0 : ∀ k < n, f k = 0 := krsticMatthewsOp_partialFixedPt_eq_zero (OFE.equiv_symm hf)
  have hg0 : ∀ k < n, g k = 0 := krsticMatthewsOp_partialFixedPt_eq_zero (OFE.equiv_symm hg)
  rw [natFun_equiv_iff]
  intro k hk
  cases k with
  | zero =>
    rw [krsticMatthewsOp_zero, krsticMatthewsOp_zero]
  | succ j =>
    have hjn : j < n := Nat.lt_of_succ_lt_succ hk
    have h0n : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hjn
    rw [krsticMatthewsOp_succ, krsticMatthewsOp_succ, hf0 j hjn, hf0 0 h0n, hg0 j hjn, hg0 0 h0n]

/-- Contractivity on fixed points does not imply contractivity (`main.tex:341-342`). -/
theorem exists_isContractiveOnFixedPoints_not_isContractive :
    ∃ (A : Type) (_ : COFE A) (_ : Nonempty A) (f : A → A),
      IsContractiveOnFixedPoints f ∧ ¬ IsContractive f :=
  ⟨ℕ → ℕ, instCOFENatFun, ⟨fun _ ↦ 0⟩, krsticMatthewsOp,
    isContractiveOnFixedPoints_krsticMatthewsOp, not_isContractive_krsticMatthewsOp⟩

/-- The unique fixed point of `krsticMatthewsOp` is `fun _ ↦ 0`, and for every `f : ℕ → ℕ`,
the iterates `krsticMatthewsOp^[n] f` have OFE limit `fun _ ↦ 0` (`main.tex:408-409`). -/
theorem krsticMatthewsOp_unique_fixedPt :
    Function.IsFixedPt krsticMatthewsOp (fun _ ↦ 0) ∧
      (∀ f : ℕ → ℕ, Function.IsFixedPt krsticMatthewsOp f → f = fun _ ↦ 0) ∧
      ∀ f : ℕ → ℕ, OFE.IsLimit (fun n ↦ krsticMatthewsOp^[n] f) (fun _ ↦ 0) := by
  obtain ⟨a, ha_fix, ha_uniq, ha_lim⟩ :=
    exists_unique_fixedPt_of_isContractiveOnFixedPoints isContractiveOnFixedPoints_krsticMatthewsOp
  have ha_zero : a = fun _ ↦ 0 := by
    funext k
    have hpar : OFE.equiv (k + 1) (krsticMatthewsOp a) a := OFE.equiv_of_eq ha_fix.eq
    exact krsticMatthewsOp_partialFixedPt_eq_zero hpar k (Nat.lt_succ_self k)
  subst ha_zero
  exact ⟨ha_fix, ha_uniq, ha_lim⟩

end KrsticMatthews

section Witnesses

/-- A non-constant contractive operator on `ℕ → ℕ`: `S f 0 = 0`, `S f (k + 1) = f k + 1`,
whose unique fixed point is `id : ℕ → ℕ`. -/
def shiftSuccOp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f k + 1

/-- Non-degenerate intended-domain witness for `exists_unique_fixedPt_of_isContractive`:
`shiftSuccOp` is contractive on the non-subsingleton COFE `ℕ → ℕ` with non-constant unique
fixed point `id`. -/
theorem witness_contractive_fixedPt :
    IsContractive shiftSuccOp ∧
      Function.IsFixedPt shiftSuccOp id ∧
      (∀ g : ℕ → ℕ, Function.IsFixedPt shiftSuccOp g → g = id) ∧
      ∀ f : ℕ → ℕ, OFE.IsLimit (fun n ↦ shiftSuccOp^[n] f) id := by
  have hc : IsContractive shiftSuccOp := by
    rw [isContractive_iff]
    intro n f g hfg
    rw [natFun_equiv_iff]
    intro k hk
    cases k with
    | zero => rfl
    | succ j =>
      have hjn : j < n := Nat.lt_of_succ_lt_succ hk
      exact congrArg (· + 1) ((natFun_equiv_iff.mp hfg) j hjn)
  obtain ⟨a, ha_fix, ha_uniq, ha_lim⟩ := exists_unique_fixedPt_of_isContractive hc
  have hid : Function.IsFixedPt shiftSuccOp id := by
    funext k
    cases k <;> rfl
  have ha_id : a = id := (ha_uniq id hid).symm
  subst ha_id
  exact ⟨hc, ha_fix, ha_uniq, ha_lim⟩

end Witnesses

end Papers.arxiv_2306_01662

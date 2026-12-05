module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dolan, "A fixed point theorem for
   COFEs", arXiv:2306.01662, https://arxiv.org/abs/2306.01662. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ExistsUnique

import Mathlib.Tactic.Common

/-!
# Ordered Families of Equivalences (OFEs) and Complete OFEs (COFEs)

Core definitions and basic API for ordered families of equivalences (OFEs), coherent sequences,
OFE limits, OFE Cauchy sequences, complete OFEs (COFEs), contractive functions, and functions
contractive on fixed points, following Section 2 (`main.tex:266-332`) and Section 3
(`main.tex:334-345`) of Stephen Dolan, *A fixed point theorem for COFEs* (`arXiv:2306.01662`).

## Main definitions

* `Papers.arxiv_2306_01662.OFE`: an ordered family of equivalences `(≡ₙ)` (`n : ℕ`) on a type
  `A`, where `≡₀` is total, `equiv` is antitone in `n`, and `∀ n, a ≡ₙ b` implies `a = b`.
* `Papers.arxiv_2306_01662.OFE.IsCoherent`: a sequence `x : ℕ → A` with `x n ≡ₙ x (n + 1)`
  for all `n`.
* `Papers.arxiv_2306_01662.OFE.IsLimit`: an element `a : A` with `x n ≡ₙ a` for all `n`.
* `Papers.arxiv_2306_01662.OFE.IsCauchy`: an OFE Cauchy sequence.
* `Papers.arxiv_2306_01662.OFE.ConvergesTo`: OFE convergence of a sequence to a limit.
* `Papers.arxiv_2306_01662.COFE`: an OFE in which every coherent sequence has a limit.
* `Papers.arxiv_2306_01662.IsContractive`: a map `f : A → A` satisfying
  `a ≡ₙ b → f a ≡ₙ₊₁ f b`.
* `Papers.arxiv_2306_01662.IsContractiveOnFixedPoints`: a map `f : A → A` satisfying
  `a ≡ₙ b ≡ₙ f a ≡ₙ f b → f a ≡ₙ₊₁ f b`.

## Main results

* `Papers.arxiv_2306_01662.OFE.IsLimit.unique`: OFE limits are unique when they exist.
* `Papers.arxiv_2306_01662.COFE.existsUnique_isLimit`: every coherent sequence in a COFE has
  a unique limit.
* `Papers.arxiv_2306_01662.isContractiveOnFixedPoints_iff_partialFixedPoints`: equivalence
  between the chained-equivalence definition and the partial-fixed-point formulation.
* `Papers.arxiv_2306_01662.IsContractive.isContractiveOnFixedPoints`: every contractive map is
  contractive on fixed points.
-/

public section

namespace Papers.arxiv_2306_01662

universe u

/-- An ordered family of equivalences (OFE) on a type `A` consists of a sequence of equivalence
relations `equiv n` (`n : ℕ`) on `A` such that `equiv 0` is total, `equiv` becomes finer as `n`
increases (`(≡₀) ⊇ (≡₁) ⊇ ⋯`), and the intersection of all `equiv n` is equality
(`main.tex:268-276`). -/
class OFE (A : Type u) where
  /-- Approximate equality at step index `n`. -/
  equiv : ℕ → A → A → Prop
  /-- Each relation `equiv n` is reflexive. -/
  equiv_refl (n : ℕ) (a : A) : equiv n a a
  /-- Each relation `equiv n` is symmetric. -/
  equiv_symm {n : ℕ} {a b : A} : equiv n a b → equiv n b a
  /-- Each relation `equiv n` is transitive. -/
  equiv_trans {n : ℕ} {a b c : A} : equiv n a b → equiv n b c → equiv n a c
  /-- `equiv 0` is total: every pair of elements agrees at step `0`. -/
  equiv_zero (a b : A) : equiv 0 a b
  /-- The relations `equiv n` are antitone (finer for larger `n`):
  if `m ≤ n` and `a ≡ₙ b`, then `a ≡ₘ b`. -/
  equiv_antitone {m n : ℕ} {a b : A} : m ≤ n → equiv n a b → equiv m a b
  /-- Elements approximately equal at every step index are equal. -/
  equiv_ext {a b : A} : (∀ n : ℕ, equiv n a b) → a = b

namespace OFE

section Basic

variable {A : Type u} [OFE A]

/-- Each step relation `OFE.equiv n` is an equivalence relation. -/
theorem equivalence (n : ℕ) : Equivalence (OFE.equiv (A := A) n) where
  refl := OFE.equiv_refl n
  symm := OFE.equiv_symm
  trans := OFE.equiv_trans

/-- Reflexivity of `OFE.equiv n` as a `simp` lemma. -/
@[simp]
theorem equiv_self (n : ℕ) (a : A) : OFE.equiv n a a :=
  OFE.equiv_refl n a

/-- Totality of `OFE.equiv 0` as a `simp` lemma. -/
@[simp]
theorem equiv_zero_iff (a b : A) : OFE.equiv 0 a b ↔ True :=
  iff_true_intro (OFE.equiv_zero a b)

/-- Equal elements are equivalent at every step index `n`. -/
theorem equiv_of_eq {n : ℕ} {a b : A} (h : a = b) : OFE.equiv n a b :=
  h ▸ OFE.equiv_refl n a

/-- Step-down monotonicity: `a ≡ₙ₊₁ b` implies `a ≡ₙ b`. -/
theorem equiv_of_succ {n : ℕ} {a b : A} (h : OFE.equiv (n + 1) a b) : OFE.equiv n a b :=
  OFE.equiv_antitone (Nat.le_succ n) h

/-- Two elements are equal if and only if they are equivalent at every step index. -/
theorem eq_iff_forall_equiv {a b : A} : a = b ↔ ∀ n : ℕ, OFE.equiv n a b :=
  ⟨fun h _ ↦ equiv_of_eq h, OFE.equiv_ext⟩

/-- A sequence `x : ℕ → A` is *coherent* if `x n ≡ₙ x (n + 1)` for all `n : ℕ`
(`main.tex:278-279`). -/
def IsCoherent (x : ℕ → A) : Prop :=
  ∀ n : ℕ, OFE.equiv n (x n) (x (n + 1))

/-- Characterization of `OFE.IsCoherent`. -/
theorem isCoherent_iff {x : ℕ → A} :
    IsCoherent x ↔ ∀ n : ℕ, OFE.equiv n (x n) (x (n + 1)) :=
  Iff.rfl

/-- A coherent sequence satisfies `x m ≡ₘ x n` whenever `m ≤ n`. -/
theorem IsCoherent.equiv_of_le {x : ℕ → A} (hx : IsCoherent x) {m n : ℕ} (hmn : m ≤ n) :
    OFE.equiv m (x m) (x n) := by
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero hmn
    exact OFE.equiv_refl 0 (x 0)
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact OFE.equiv_refl (k + 1) (x (k + 1))
    · have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      exact OFE.equiv_trans (ih hmk) (OFE.equiv_antitone hmk (hx k))

/-- An element `a : A` is an OFE *limit* of a sequence `x : ℕ → A` if `x n ≡ₙ a` for all `n : ℕ`
(`main.tex:279-280`). -/
def IsLimit (x : ℕ → A) (a : A) : Prop :=
  ∀ n : ℕ, OFE.equiv n (x n) a

/-- Characterization of `OFE.IsLimit`. -/
theorem isLimit_iff {x : ℕ → A} {a : A} :
    IsLimit x a ↔ ∀ n : ℕ, OFE.equiv n (x n) a :=
  Iff.rfl

/-- Limits of a sequence in an OFE are unique when they exist (`main.tex:280`). -/
theorem IsLimit.unique {x : ℕ → A} {a b : A} (ha : IsLimit x a) (hb : IsLimit x b) : a = b :=
  OFE.equiv_ext fun n ↦ OFE.equiv_trans (OFE.equiv_symm (ha n)) (hb n)

/-- Any sequence having a limit `a` is coherent. -/
theorem IsLimit.isCoherent {x : ℕ → A} {a : A} (ha : IsLimit x a) : IsCoherent x := fun n ↦
  OFE.equiv_trans (ha n) (OFE.equiv_symm (OFE.equiv_of_succ (ha (n + 1))))

/-- A sequence `x : ℕ → A` in an OFE is *Cauchy* if for every `n`, there exists `k` such that
`x i ≡ₙ x j` for all `i, j ≥ k` (`main.tex:300-304`). -/
def IsCauchy (x : ℕ → A) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ i, k ≤ i → ∀ j, k ≤ j → OFE.equiv n (x i) (x j)

/-- Characterization of `OFE.IsCauchy`. -/
theorem isCauchy_iff {x : ℕ → A} :
    IsCauchy x ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ i, k ≤ i → ∀ j, k ≤ j → OFE.equiv n (x i) (x j) :=
  Iff.rfl

/-- A sequence `x : ℕ → A` in an OFE *converges to* `a : A` if for every `n`, there exists `k`
such that `x i ≡ₙ a` for all `i ≥ k` (`main.tex:305-308`). -/
def ConvergesTo (x : ℕ → A) (a : A) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ i, k ≤ i → OFE.equiv n (x i) a

/-- Characterization of `OFE.ConvergesTo`. -/
theorem convergesTo_iff {x : ℕ → A} {a : A} :
    ConvergesTo x a ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ i, k ≤ i → OFE.equiv n (x i) a :=
  Iff.rfl

/-- Limits of OFE-convergent sequences are unique. -/
theorem ConvergesTo.unique {x : ℕ → A} {a b : A} (ha : ConvergesTo x a) (hb : ConvergesTo x b) :
    a = b := by
  apply OFE.equiv_ext
  intro n
  obtain ⟨ka, hka⟩ := ha n
  obtain ⟨kb, hkb⟩ := hb n
  let m := max ka kb
  exact OFE.equiv_trans (OFE.equiv_symm (hka m (Nat.le_max_left ka kb)))
    (hkb m (Nat.le_max_right ka kb))

/-- Every OFE-convergent sequence is OFE Cauchy. -/
theorem ConvergesTo.isCauchy {x : ℕ → A} {a : A} (ha : ConvergesTo x a) : IsCauchy x := by
  intro n
  obtain ⟨k, hk⟩ := ha n
  exact ⟨k, fun i hi j hj ↦ OFE.equiv_trans (hk i hi) (OFE.equiv_symm (hk j hj))⟩

end Basic

end OFE

/-- A *complete ordered family of equivalences* (COFE) is an OFE in which every coherent sequence
has a (necessarily unique) limit (`main.tex:280-282`). -/
class COFE (A : Type u) extends OFE A where
  /-- Every coherent sequence has an OFE limit. -/
  complete (x : ℕ → A) : OFE.IsCoherent x → ∃ a : A, OFE.IsLimit x a

namespace COFE

/-- Every coherent sequence in a COFE has a unique limit (`main.tex:280-282`). -/
theorem existsUnique_isLimit {A : Type u} [COFE A] {x : ℕ → A} (hx : OFE.IsCoherent x) :
    ∃! a : A, OFE.IsLimit x a := by
  obtain ⟨a, ha⟩ := COFE.complete x hx
  exact ⟨a, ha, fun b hb ↦ hb.unique ha⟩

end COFE

section Contractive

variable {A : Type u} [OFE A]

/-- A function `f : A → A` on an OFE is *contractive* if `a ≡ₙ b` implies `f a ≡ₙ₊₁ f b`
for all `n, a, b` (`main.tex:244-247`, `main.tex:318-322`). -/
def IsContractive (f : A → A) : Prop :=
  ∀ (n : ℕ) (a b : A), OFE.equiv n a b → OFE.equiv (n + 1) (f a) (f b)

/-- Characterization of `IsContractive`. -/
theorem isContractive_iff {f : A → A} :
    IsContractive f ↔ ∀ (n : ℕ) (a b : A), OFE.equiv n a b → OFE.equiv (n + 1) (f a) (f b) :=
  Iff.rfl

/-- A function `f : A → A` on an OFE is *contractive on fixed points* if
`a ≡ₙ b ≡ₙ f a ≡ₙ f b` implies `f a ≡ₙ₊₁ f b` for all `n, a, b`
(`main.tex:252-255`, `main.tex:336-339`). -/
def IsContractiveOnFixedPoints (f : A → A) : Prop :=
  ∀ (n : ℕ) (a b : A),
    OFE.equiv n a b → OFE.equiv n b (f a) → OFE.equiv n (f a) (f b) →
      OFE.equiv (n + 1) (f a) (f b)

/-- Characterization of `IsContractiveOnFixedPoints` in terms of the chained equivalence
`a ≡ₙ b ≡ₙ f a ≡ₙ f b`. -/
theorem isContractiveOnFixedPoints_iff {f : A → A} :
    IsContractiveOnFixedPoints f ↔
      ∀ (n : ℕ) (a b : A),
        OFE.equiv n a b → OFE.equiv n b (f a) → OFE.equiv n (f a) (f b) →
          OFE.equiv (n + 1) (f a) (f b) :=
  Iff.rfl

/-- Equivalent partial-fixed-point characterization of `IsContractiveOnFixedPoints`:
assuming `a ≡ₙ b`, `a ≡ₙ f a`, and `b ≡ₙ f b` yields `f a ≡ₙ₊₁ f b` (`main.tex:256-261`). -/
theorem isContractiveOnFixedPoints_iff_partialFixedPoints {f : A → A} :
    IsContractiveOnFixedPoints f ↔
      ∀ (n : ℕ) (a b : A),
        OFE.equiv n a b → OFE.equiv n a (f a) → OFE.equiv n b (f b) →
          OFE.equiv (n + 1) (f a) (f b) := by
  constructor
  · intro hf n a b hab ha hb
    have hbfa : OFE.equiv n b (f a) := OFE.equiv_trans (OFE.equiv_symm hab) ha
    have hfafb : OFE.equiv n (f a) (f b) := OFE.equiv_trans (OFE.equiv_symm hbfa) hb
    exact hf n a b hab hbfa hfafb
  · intro hf n a b hab hbfa hfafb
    have ha : OFE.equiv n a (f a) := OFE.equiv_trans hab hbfa
    have hb : OFE.equiv n b (f b) := OFE.equiv_trans hbfa hfafb
    exact hf n a b hab ha hb

/-- Every contractive function is contractive on fixed points (`main.tex:341`). -/
theorem IsContractive.isContractiveOnFixedPoints {f : A → A} (hf : IsContractive f) :
    IsContractiveOnFixedPoints f :=
  fun n a b hab _ _ ↦ hf n a b hab

end Contractive

end Papers.arxiv_2306_01662

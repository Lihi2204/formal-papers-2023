module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dolan, "A fixed point theorem for
   COFEs", arXiv:2306.01662, https://arxiv.org/abs/2306.01662. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Function.Defs
public import Mathlib.Logic.Function.Iterate
public import Papers.arxiv_2306_01662.Defs
public import Papers.arxiv_2306_01662.Metric

/-!
# Fixed Point Theorems for COFEs

Formalizes both main fixed-point theorems of Stephen Dolan, *A fixed point theorem for COFEs*
(`arXiv:2306.01662`):

* Theorem (Di Gianantonio and Miculan, Banach) (`main.tex:331-332`): every contractive self-map
  on an inhabited COFE has a unique fixed point, obtained as the limit of iterates `f^[n] x`
  from any starting point `x`.
* Theorem (cf. Fisher) (`main.tex:346-371`, ): every self-map on an inhabited
  COFE that is *contractive on fixed points* has a unique fixed point, obtained as the limit of
  iterates `f^[n] x` from any starting point `x`.

## Main results

* `Papers.arxiv_2306_01662.IsContractiveOnFixedPoints.partialFixedPt_succ`:
  induction step `x ≡ₙ f x → f x ≡ₙ₊₁ f (f x)` (`main.tex:349-356`).
* `Papers.arxiv_2306_01662.IsContractiveOnFixedPoints.isCoherent_iterate`:
  for any starting point `x`, the iterate sequence `n ↦ f^[n] x` is coherent (`main.tex:358-359`).
* `Papers.arxiv_2306_01662.IsContractiveOnFixedPoints.isFixedPt_of_isLimit_iterate`:
  any limit of `n ↦ f^[n] x` is a fixed point of `f` (`main.tex:359-365`).
* `Papers.arxiv_2306_01662.IsContractiveOnFixedPoints.fixedPt_unique`:
  a map contractive on fixed points has at most one fixed point (`main.tex:367-370`).
* `Papers.arxiv_2306_01662.exists_unique_fixedPt_of_isContractiveOnFixedPoints`:
  Theorem  (`main.tex:346-371`).
* `Papers.arxiv_2306_01662.exists_unique_fixedPt_of_isContractive`:
  Theorem (Di Gianantonio and Miculan, Banach) (`main.tex:331-332`).
* `Papers.arxiv_2306_01662.fixedPt_eq_banach_fixedPoint`:
  agreement of the COFE fixed point of a contractive map with Mathlib's Banach fixed point
  `ContractingWith.fixedPoint` on `AsMetric A` (`main.tex:327-329`).
-/

public section

namespace Papers.arxiv_2306_01662

universe u

section Steps

variable {A : Type u} [OFE A]

/-- Step 1 of  (`main.tex:349-356`): if `f` is contractive on fixed points,
then for every `n : ℕ` and `x : A`, `x ≡ₙ f x` implies `f x ≡ₙ₊₁ f (f x)`. -/
theorem IsContractiveOnFixedPoints.partialFixedPt_succ {f : A → A}
    (hf : IsContractiveOnFixedPoints f) (n : ℕ) (x : A) (hx : OFE.equiv n x (f x)) :
    OFE.equiv (n + 1) (f x) (f (f x)) := by
  induction n with
  | zero =>
    exact (isContractiveOnFixedPoints_iff.mp hf) 0 x (f x) hx (OFE.equiv_refl 0 (f x))
      (OFE.equiv_zero (f x) (f (f x)))
  | succ m ih =>
    have hfx : OFE.equiv (m + 1) (f x) (f (f x)) := ih (OFE.equiv_of_succ hx)
    exact (isContractiveOnFixedPoints_iff.mp hf) (m + 1) x (f x) hx
      (OFE.equiv_refl (m + 1) (f x)) hfx

/-- Step 2a of  (`main.tex:358-359`): for any function `f` contractive on fixed
points and any starting point `x : A`, the iterate sequence `n ↦ f^[n] x` is coherent. -/
theorem IsContractiveOnFixedPoints.isCoherent_iterate {f : A → A}
    (hf : IsContractiveOnFixedPoints f) (x : A) :
    OFE.IsCoherent (fun n ↦ f^[n] x) := by
  rw [OFE.isCoherent_iff]
  intro n
  induction n with
  | zero => exact OFE.equiv_zero (f^[0] x) (f^[1] x)
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at ih
    simpa only [Function.iterate_succ_apply'] using hf.partialFixedPt_succ m (f^[m] x) ih

/-- Step 2b of  (`main.tex:359-365`): if `f` is contractive on fixed points and
`a` is the limit of the iterates `f^[n] x`, then `a` is a fixed point of `f`. -/
theorem IsContractiveOnFixedPoints.isFixedPt_of_isLimit_iterate {f : A → A}
    (hf : IsContractiveOnFixedPoints f) {x a : A}
    (ha : OFE.IsLimit (fun n ↦ f^[n] x) a) :
    Function.IsFixedPt f a := by
  apply OFE.equiv_ext
  intro n
  induction n with
  | zero => exact OFE.equiv_zero (f a) a
  | succ m ih =>
    have hlim_m : OFE.equiv m (f^[m] x) a := OFE.isLimit_iff.mp ha m
    have hlim_succ : OFE.equiv (m + 1) (f (f^[m] x)) a := by
      simpa only [Function.iterate_succ_apply'] using OFE.isLimit_iff.mp ha (m + 1)
    have h1 : OFE.equiv m a (f^[m] x) := OFE.equiv_symm hlim_m
    have h2 : OFE.equiv m (f^[m] x) (f a) := OFE.equiv_trans hlim_m (OFE.equiv_symm ih)
    have h3 : OFE.equiv m (f a) (f (f^[m] x)) :=
      OFE.equiv_trans ih (OFE.equiv_symm (OFE.equiv_of_succ hlim_succ))
    have hstep : OFE.equiv (m + 1) (f a) (f (f^[m] x)) :=
      (isContractiveOnFixedPoints_iff.mp hf) m a (f^[m] x) h1 h2 h3
    exact OFE.equiv_trans hstep hlim_succ

/-- Step 3 of  (`main.tex:367-370`): a function contractive on fixed points has
at most one fixed point. -/
theorem IsContractiveOnFixedPoints.fixedPt_unique {f : A → A}
    (hf : IsContractiveOnFixedPoints f) {p q : A}
    (hp : Function.IsFixedPt f p) (hq : Function.IsFixedPt f q) : p = q := by
  apply OFE.equiv_ext
  intro n
  induction n with
  | zero => exact OFE.equiv_zero p q
  | succ m ih =>
    have h1 : OFE.equiv m p q := ih
    have h2 : OFE.equiv m q (f p) := by
      rw [hp.eq]
      exact OFE.equiv_symm ih
    have h3 : OFE.equiv m (f p) (f q) := by
      rw [hp.eq, hq.eq]
      exact ih
    have hnext : OFE.equiv (m + 1) (f p) (f q) :=
      (isContractiveOnFixedPoints_iff.mp hf) m p q h1 h2 h3
    rwa [hp.eq, hq.eq] at hnext

end Steps

section MainTheorems

variable {A : Type u} [COFE A] [Nonempty A]

/-- **Theorem (cf. Fisher)** (, `main.tex:346-371`):
If `f : A → A` is contractive on fixed points on an inhabited COFE `A`, then `f` has a unique
fixed point `a`, and `a` is the OFE limit of the iterates `f^[n] x` starting from any point
`x : A`. -/
theorem exists_unique_fixedPt_of_isContractiveOnFixedPoints {f : A → A}
    (hf : IsContractiveOnFixedPoints f) :
    ∃ a : A, Function.IsFixedPt f a ∧
      (∀ b : A, Function.IsFixedPt f b → b = a) ∧
      ∀ x : A, OFE.IsLimit (fun n ↦ f^[n] x) a := by
  obtain ⟨x₀⟩ := ‹Nonempty A›
  obtain ⟨a, ha_lim⟩ := COFE.complete (fun n ↦ f^[n] x₀) (hf.isCoherent_iterate x₀)
  have ha_fix : Function.IsFixedPt f a := hf.isFixedPt_of_isLimit_iterate ha_lim
  have ha_uniq : ∀ b : A, Function.IsFixedPt f b → b = a :=
    fun b hb ↦ hf.fixedPt_unique hb ha_fix
  refine ⟨a, ha_fix, ha_uniq, fun x ↦ ?_⟩
  obtain ⟨a', ha'_lim⟩ := COFE.complete (fun n ↦ f^[n] x) (hf.isCoherent_iterate x)
  have ha'_eq : a' = a := ha_uniq a' (hf.isFixedPt_of_isLimit_iterate ha'_lim)
  rwa [← ha'_eq]

/-- **Theorem (Di Gianantonio and Miculan, Banach)** (`main.tex:331-332`):
If `f : A → A` is contractive on an inhabited COFE `A`, then `f` has a unique fixed point `a`,
and `a` is the OFE limit of the iterates `f^[n] x` starting from any point `x : A`. -/
theorem exists_unique_fixedPt_of_isContractive {f : A → A} (hf : IsContractive f) :
    ∃ a : A, Function.IsFixedPt f a ∧
      (∀ b : A, Function.IsFixedPt f b → b = a) ∧
      ∀ x : A, OFE.IsLimit (fun n ↦ f^[n] x) a :=
  exists_unique_fixedPt_of_isContractiveOnFixedPoints hf.isContractiveOnFixedPoints

/-- On an inhabited COFE viewed as a complete metric space `AsMetric A`, the unique fixed point
of a contractive map `f` agrees with Mathlib's Banach fixed point `ContractingWith.fixedPoint`
(`main.tex:327-332`). -/
theorem fixedPt_eq_banach_fixedPoint {f : A → A} (hf : IsContractive f) {a : A}
    (ha : Function.IsFixedPt f a) :
    AsMetric.mk a = (isContractive_iff_contractingWith.mp hf).fixedPoint (AsMetric.map f) := by
  have hfix : Function.IsFixedPt (AsMetric.map f) (AsMetric.mk a) := by
    change AsMetric.mk (f a) = AsMetric.mk a
    rw [ha.eq]
  exact (isContractive_iff_contractingWith.mp hf).fixedPoint_unique hfix

end MainTheorems

end Papers.arxiv_2306_01662

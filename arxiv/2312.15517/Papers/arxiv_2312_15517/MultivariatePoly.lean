module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "On the mixed monotonicity of
   polynomial functions", arXiv:2312.15517v2, https://arxiv.org/abs/2312.15517. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2312_15517.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_15517.MixedMonotonicity
import Papers.arxiv_2312_15517.PolynomialDecomp

/-!
# Mixed Monotonicity of Multivariate Polynomial Functions

This module formalizes Section II.B (Definition 2.2) and Section V of Adam M. Tahir,
"On the mixed monotonicity of polynomial functions" (`arXiv:2312.15517v2`, `autosam.tex`):

- **Multivariate polynomials and total degree** (`mvPolynomial_eval_eq_sum`,
  `mvPolynomial_totalDegree_monomial`, `eval_toMvPolynomial_finOne`): Definition 2.2 in
  `[Parrilo:2003aa]` on Mathlib's `MvPolynomial (Fin n) ℝ`.
- **Lemma 4** (`productDecompPrinted`, `not_isMixedMonotoneDecomp_productDecompPrinted`,
  `productDecomp`, `isMixedMonotoneDecomp_productDecomp`, `isMixedMonotoneOn_mul`):
  Refutation of the literal printed `1/2` scaling in `\label{e:mmproduct}` / `\label{e:expanded}`
  together with the sharp `1/4` repair establishing that products of mixed monotone functions are
  mixed monotone.
- **Remark 2** (`isMixedMonotoneOn_finset_prod`): Finite products of mixed monotone functions
  are mixed monotone by induction.
- **Theorem 2** (`mvPolynomial_isMixedMonotone`, `mvPolynomial_isMixedMonotone_fin`,
  `isMixedMonotoneOn_mvPolynomial`): Every multivariate real polynomial is globally mixed
  monotone on `ℝⁿ` and admits a multivariate polynomial decomposition function.
-/

namespace Papers.arxiv_2312_15517

open Polynomial Set BigOperators

public section

/-! ### Section II.B: Multivariate Polynomials and Total Degree (Definition 2.2) -/

/-- Definition 2.2 (in `[Parrilo:2003aa]`): Evaluation of a multivariate polynomial
`p : MvPolynomial (Fin n) ℝ` at `x : Fin n → ℝ` as a finite linear combination of monomials
`∑ α ∈ p.support, p.coeff α * ∏ i, x i ^ (α i)`. -/
theorem mvPolynomial_eval_eq_sum {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x p =
      ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ (α i) :=
  MvPolynomial.eval_eq' x p

/-- The total degree of a nonzero monomial `c * x^α` in `n` variables is `∑ i : Fin n, α i`. -/
theorem mvPolynomial_totalDegree_monomial {n : ℕ} (α : Fin n →₀ ℕ) {c : ℝ} (hc : c ≠ 0) :
    (MvPolynomial.monomial α c).totalDegree = ∑ i : Fin n, α i := by
  rw [MvPolynomial.totalDegree_monomial α hc, Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]

/-- Evaluation of a univariate polynomial embedded into `MvPolynomial (Fin 1) ℝ` coincides with
univariate polynomial evaluation at `x 0`. -/
theorem eval_toMvPolynomial_finOne (p : ℝ[X]) (x : Fin 1 → ℝ) :
    MvPolynomial.eval x (Polynomial.toMvPolynomial (0 : Fin 1) p) = p.eval (x 0) :=
  MvPolynomial.eval_toMvPolynomial x 0 p

/-! ### Section V: Products of Mixed Monotone Functions (Lemma 4 and Remark 2) -/

/-- The literal formula printed in `\label{e:mmproduct}` (`autosam.tex:426-427`) with factor
`1 / 2`: `g_{1×2}(x, y) = (1/2) g_{sq}(g₁(x,y) + g₂(x,y), g₁(y,x) + g₂(y,x))`
`- (1/2) g_{sq}(-g₁(x,y) + g₂(y,x), -g₁(y,x) + g₂(x,y))`.
This printed formula omits an additional `1 / 2` factor from normalizing the eigenvectors of the
off-diagonal matrix `[[0, 1/2], [1/2, 0]]`; see `not_isMixedMonotoneDecomp_productDecompPrinted`
and the corrected `productDecomp` with factor `1 / 4`. -/
noncomputable def productDecompPrinted {α : Type*} (g_sq : ℝ → ℝ → ℝ) (g₁ g₂ : α → α → ℝ)
    (x y : α) : ℝ :=
  (1 / 2 : ℝ) * g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x) -
    (1 / 2 : ℝ) * g_sq (-g₁ x y + g₂ y x) (-g₁ y x + g₂ x y)

theorem productDecompPrinted_def {α : Type*} (g_sq : ℝ → ℝ → ℝ) (g₁ g₂ : α → α → ℝ)
    (x y : α) :
    productDecompPrinted g_sq g₁ g₂ x y =
      (1 / 2 : ℝ) * g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x) -
        (1 / 2 : ℝ) * g_sq (-g₁ x y + g₂ y x) (-g₁ y x + g₂ x y) := by
  rfl

/-- Counterexample refuting the literal `1 / 2` factor printed in Lemma 4 (`\label{l:product}`,
Equations `\eqref{e:mmproduct}` and `\eqref{e:expanded}`): for the constant functions
`f₁ = f₂ = 1` with decompositions `g₁ = g₂ = 1` and any `g_sq` satisfying `g_sq z z = z ^ 2`,
the printed formula evaluates on the diagonal at `x = 0` to `2 ≠ 1 * 1`. -/
theorem not_isMixedMonotoneDecomp_productDecompPrinted (g_sq : ℝ → ℝ → ℝ)
    (hg_sq : ∀ z : ℝ, g_sq z z = z ^ 2) :
    ¬ IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun _ : ℝ => (1 : ℝ) * 1)
      (productDecompPrinted g_sq (fun _ _ => 1) (fun _ _ => 1)) := by
  intro h
  have hdiag := ((isMixedMonotoneDecomp_iff _ _ _).mp h).1 0 (Set.mem_univ 0)
  rw [productDecompPrinted_def] at hdiag
  norm_num only at hdiag
  rw [hg_sq 2, hg_sq 0] at hdiag
  norm_num at hdiag

/-- The sharp corrected product decomposition formula for Lemma 4:
`g_{1×2}(x, y) = (1/4) g_{sq}(g₁(x,y) + g₂(x,y), g₁(y,x) + g₂(y,x))`
`- (1/4) g_{sq}(-g₁(x,y) + g₂(y,x), -g₁(y,x) + g₂(x,y))`. -/
noncomputable def productDecomp {α : Type*} (g_sq : ℝ → ℝ → ℝ) (g₁ g₂ : α → α → ℝ)
    (x y : α) : ℝ :=
  (1 / 4 : ℝ) * g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x) -
    (1 / 4 : ℝ) * g_sq (-g₁ x y + g₂ y x) (-g₁ y x + g₂ x y)

theorem productDecomp_def {α : Type*} (g_sq : ℝ → ℝ → ℝ) (g₁ g₂ : α → α → ℝ) (x y : α) :
    productDecomp g_sq g₁ g₂ x y =
      (1 / 4 : ℝ) * g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x) -
        (1 / 4 : ℝ) * g_sq (-g₁ x y + g₂ y x) (-g₁ y x + g₂ x y) := by
  rfl

/-- Corrected Lemma 4: if `g₁` and `g₂` decompose `f₁` and `f₂` on `X`, and
`g_sq` decomposes `z ↦ z ^ 2` on `ℝ`, then `productDecomp g_sq g₁ g₂` is a mixed monotone
decomposition function for `x ↦ f₁ x * f₂ x` on `X`.
Proved via `IsMixedMonotoneDecomp.linearCombo_real` and `IsMixedMonotoneDecomp.comp_univ` using
the polarization identity `f₁(x) f₂(x) = (1/4) ((f₁(x) + f₂(x))² - (-f₁(x) + f₂(x))²)`. -/
theorem isMixedMonotoneDecomp_productDecomp {α : Type*} [Preorder α] {X : Set α}
    {f₁ f₂ : α → ℝ} {g₁ g₂ : α → α → ℝ} {g_sq : ℝ → ℝ → ℝ}
    (hg₁ : IsMixedMonotoneDecomp X f₁ g₁)
    (hg₂ : IsMixedMonotoneDecomp X f₂ g₂)
    (hg_sq : IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ 2) g_sq) :
    IsMixedMonotoneDecomp X (fun x => f₁ x * f₂ x) (productDecomp g_sq g₁ g₂) := by
  have hsum : IsMixedMonotoneDecomp X (fun x => f₁ x + f₂ x)
      (fun x y => g₁ x y + g₂ x y) := by
    have hlc := IsMixedMonotoneDecomp.linearCombo_real (s := (Finset.univ : Finset (Fin 2)))
      ![1, 1] (f := ![f₁, f₂]) (g := ![g₁, g₂]) fun i _ => by
        fin_cases i
        · exact hg₁
        · exact hg₂
    have hf_eq : (fun x => ∑ i : Fin 2, (![(1 : ℝ), 1] i) * (![f₁, f₂] i) x) =
        fun x => f₁ x + f₂ x := by
      ext x
      simp [Fin.sum_univ_two]
    have hg_eq : (fun x y => ∑ i : Fin 2,
        (max (![(1 : ℝ), 1] i) 0 * (![g₁, g₂] i) x y +
          min (![(1 : ℝ), 1] i) 0 * (![g₁, g₂] i) y x)) =
        fun x y => g₁ x y + g₂ x y := by
      ext x y
      simp [Fin.sum_univ_two]
    simpa only [hf_eq, hg_eq] using hlc
  have hdiff : IsMixedMonotoneDecomp X (fun x => -f₁ x + f₂ x)
      (fun x y => -g₁ y x + g₂ x y) := by
    have hlc := IsMixedMonotoneDecomp.linearCombo_real (s := (Finset.univ : Finset (Fin 2)))
      ![-1, 1] (f := ![f₁, f₂]) (g := ![g₁, g₂]) fun i _ => by
        fin_cases i
        · exact hg₁
        · exact hg₂
    have hf_eq : (fun x => ∑ i : Fin 2, (![(-1 : ℝ), 1] i) * (![f₁, f₂] i) x) =
        fun x => -f₁ x + f₂ x := by
      ext x
      simp [Fin.sum_univ_two]
    have hg_eq : (fun x y => ∑ i : Fin 2,
        (max (![(-1 : ℝ), 1] i) 0 * (![g₁, g₂] i) x y +
          min (![(-1 : ℝ), 1] i) 0 * (![g₁, g₂] i) y x)) =
        fun x y => -g₁ y x + g₂ x y := by
      ext x y
      simp [Fin.sum_univ_two]
    simpa only [hf_eq, hg_eq] using hlc
  have hsq1 : IsMixedMonotoneDecomp X (fun x => (f₁ x + f₂ x) ^ 2)
      (fun x y => g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x)) :=
    hg_sq.comp_univ hsum
  have hsq2 : IsMixedMonotoneDecomp X (fun x => (-f₁ x + f₂ x) ^ 2)
      (fun x y => g_sq (-g₁ y x + g₂ x y) (-g₁ x y + g₂ y x)) :=
    hg_sq.comp_univ hdiff
  have hcomb := IsMixedMonotoneDecomp.linearCombo_real (s := (Finset.univ : Finset (Fin 2)))
    ![(1 / 4 : ℝ), -(1 / 4 : ℝ)]
    (f := ![fun x => (f₁ x + f₂ x) ^ 2, fun x => (-f₁ x + f₂ x) ^ 2])
    (g := ![fun x y => g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x),
      fun x y => g_sq (-g₁ y x + g₂ x y) (-g₁ x y + g₂ y x)])
    fun i _ => by
      fin_cases i
      · exact hsq1
      · exact hsq2
  have hf_eq : (fun x => ∑ i : Fin 2,
      (![(1 / 4 : ℝ), -(1 / 4 : ℝ)] i) *
        (![fun x => (f₁ x + f₂ x) ^ 2, fun x => (-f₁ x + f₂ x) ^ 2] i) x) =
      fun x => f₁ x * f₂ x := by
    ext x
    simp [Fin.sum_univ_two]
    ring
  have hg_eq : (fun x y => ∑ i : Fin 2,
      (max (![(1 / 4 : ℝ), -(1 / 4 : ℝ)] i) 0 *
          (![fun x y => g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x),
            fun x y => g_sq (-g₁ y x + g₂ x y) (-g₁ x y + g₂ y x)] i) x y +
        min (![(1 / 4 : ℝ), -(1 / 4 : ℝ)] i) 0 *
          (![fun x y => g_sq (g₁ x y + g₂ x y) (g₁ y x + g₂ y x),
            fun x y => g_sq (-g₁ y x + g₂ x y) (-g₁ x y + g₂ y x)] i) y x)) =
      productDecomp g_sq g₁ g₂ := by
    ext x y
    rw [productDecomp_def, Fin.sum_univ_two]
    have hmax1 : max (1 / 4 : ℝ) 0 = 1 / 4 := by norm_num
    have hmin1 : min (1 / 4 : ℝ) 0 = 0 := by norm_num
    have hmax2 : max (-(1 / 4 : ℝ)) 0 = 0 := by norm_num
    have hmin2 : min (-(1 / 4 : ℝ)) 0 = -(1 / 4) := by norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hmax1, hmin1, hmax2, hmin2]
    ring
  simpa only [hf_eq, hg_eq] using hcomb

/-- Existential form of Lemma 4: the product of two mixed monotone functions
on `X` is mixed monotone on `X`. -/
theorem isMixedMonotoneOn_mul {α : Type*} [Preorder α] {X : Set α}
    {f₁ f₂ : α → ℝ} (hf₁ : IsMixedMonotoneOn X f₁) (hf₂ : IsMixedMonotoneOn X f₂) :
    IsMixedMonotoneOn X (fun x => f₁ x * f₂ x) := by
  rw [isMixedMonotoneOn_iff] at hf₁ hf₂ ⊢
  obtain ⟨g₁, hg₁⟩ := hf₁
  obtain ⟨g₂, hg₂⟩ := hf₂
  obtain ⟨q, r, hsq⟩ := every_polynomial_isMixedMonotone (Polynomial.X ^ 2 : ℝ[X])
  have hsq' : IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ 2)
      (fun u v => q.eval u - r.eval v) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hsq
  exact ⟨productDecomp (fun u v => q.eval u - r.eval v) g₁ g₂,
    isMixedMonotoneDecomp_productDecomp hg₁ hg₂ hsq'⟩

/-- Remark 2: Every finite product of mixed monotone functions on `X`
is mixed monotone on `X`. -/
theorem isMixedMonotoneOn_finset_prod {α ι : Type*} [Preorder α] {X : Set α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, IsMixedMonotoneOn X (f i)) :
    IsMixedMonotoneOn X (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using IsMixedMonotoneOn.const X (1 : ℝ)
  | insert a s ha ih =>
    have hfa : IsMixedMonotoneOn X (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsMixedMonotoneOn X (fun x => ∏ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using isMixedMonotoneOn_mul hfa hfs

/-! ### Section V: Mixed Monotonicity of Multivariate Polynomials (Theorem 2) -/

private noncomputable def mvPolyProd {n : ℕ} (q r : ℝ[X])
    (G₁ G₂ : MvPolynomial (Fin n ⊕ Fin n) ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  MvPolynomial.C (1 / 4 : ℝ) *
      (Polynomial.aeval (G₁ + G₂) q -
        Polynomial.aeval
          (MvPolynomial.rename Sum.swap G₁ + MvPolynomial.rename Sum.swap G₂) r) -
    MvPolynomial.C (1 / 4 : ℝ) *
      (Polynomial.aeval (-G₁ + MvPolynomial.rename Sum.swap G₂) q -
        Polynomial.aeval (-MvPolynomial.rename Sum.swap G₁ + G₂) r)

private lemma eval_sumElim_swap {n : ℕ} (x y : Fin n → ℝ)
    (G : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    MvPolynomial.eval (Sum.elim x y) (MvPolynomial.rename Sum.swap G) =
      MvPolynomial.eval (Sum.elim y x) G := by
  have hfun : Sum.elim x y ∘ Sum.swap = Sum.elim y x := by
    ext s
    cases s <;> rfl
  rw [MvPolynomial.eval_rename, hfun]

private lemma eval_polynomial_aeval {σ : Type*} (v : σ → ℝ)
    (H : MvPolynomial σ ℝ) (q : ℝ[X]) :
    MvPolynomial.eval v (Polynomial.aeval H q) = q.eval (MvPolynomial.eval v H) := by
  rw [Polynomial.aeval_def]
  change (MvPolynomial.eval₂Hom (RingHom.id ℝ) v)
      (q.eval₂ (algebraMap ℝ (MvPolynomial σ ℝ)) H) = _
  rw [Polynomial.hom_eval₂]
  have hring : (MvPolynomial.eval₂Hom (RingHom.id ℝ) v).comp
      (algebraMap ℝ (MvPolynomial σ ℝ)) = RingHom.id ℝ := by
    ext r
    simp [MvPolynomial.algebraMap_eq]
  rw [hring]
  rfl

private lemma eval_mvPolyProd {n : ℕ} (q r : ℝ[X])
    (G₁ G₂ : MvPolynomial (Fin n ⊕ Fin n) ℝ) (x y : Fin n → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (mvPolyProd q r G₁ G₂) =
      productDecomp (fun u v => q.eval u - r.eval v)
        (fun a b => MvPolynomial.eval (Sum.elim a b) G₁)
        (fun a b => MvPolynomial.eval (Sum.elim a b) G₂) x y := by
  rw [mvPolyProd, productDecomp_def]
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_polynomial_aeval, MvPolynomial.eval_add, MvPolynomial.eval_neg, eval_sumElim_swap]

private lemma mvPolynomial_coordPow_decomp (n : ℕ) (i : Fin n) (d : ℕ) :
    ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (fun x => (x i) ^ d)
        (fun x y => MvPolynomial.eval (Sum.elim x y) G) := by
  obtain ⟨q, r, hqr⟩ := every_polynomial_isMixedMonotone (Polynomial.X ^ d : ℝ[X])
  have hpow : IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ d)
      (fun u v => q.eval u - r.eval v) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hqr
  have hproj : IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
      (fun x : Fin n → ℝ => x i) (fun x _ => x i) := by
    rw [isMixedMonotoneDecomp_iff]
    refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ _ _ _ => le_rfl⟩
    intro x₁ _ x₂ _ _ _ hx
    exact hx i
  refine ⟨Polynomial.toMvPolynomial (Sum.inl i) q -
      Polynomial.toMvPolynomial (Sum.inr i) r, ?_⟩
  have hcomp := hpow.comp_univ hproj
  have heval : (fun x y : Fin n → ℝ =>
      MvPolynomial.eval (Sum.elim x y)
        (Polynomial.toMvPolynomial (Sum.inl i) q -
          Polynomial.toMvPolynomial (Sum.inr i) r)) =
      fun x y => q.eval (x i) - r.eval (y i) := by
    ext x y
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_toMvPolynomial, Sum.elim_inl,
      Sum.elim_inr]
  simpa only [Function.comp_def, heval] using hcomp

private lemma mvPolynomial_finsetProd_decomp {ι : Type*} (n : ℕ) (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (f i) (fun x y => MvPolynomial.eval (Sum.elim x y) G)) :
    ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (fun x => ∏ i ∈ s, f i x)
        (fun x y => MvPolynomial.eval (Sum.elim x y) G) := by
  classical
  obtain ⟨q_sq, r_sq, hsq⟩ := every_polynomial_isMixedMonotone (Polynomial.X ^ 2 : ℝ[X])
  have hsq' : IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ 2)
      (fun u v => q_sq.eval u - r_sq.eval v) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hsq
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPolynomial.C 1, ?_⟩
    simpa only [Finset.prod_empty, MvPolynomial.eval_C] using
      IsMixedMonotoneDecomp.const (Set.univ : Set (Fin n → ℝ)) (1 : ℝ)
  | insert a s ha ih =>
    obtain ⟨Ga, hGa⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨Gs, hGs⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨mvPolyProd q_sq r_sq Ga Gs, ?_⟩
    have hprod := isMixedMonotoneDecomp_productDecomp hGa hGs hsq'
    have hf_eq : (fun x => f a x * ∏ i ∈ s, f i x) =
        fun x => ∏ i ∈ insert a s, f i x := by
      ext x
      rw [Finset.prod_insert ha]
    have hg_eq : productDecomp (fun u v => q_sq.eval u - r_sq.eval v)
        (fun x y => MvPolynomial.eval (Sum.elim x y) Ga)
        (fun x y => MvPolynomial.eval (Sum.elim x y) Gs) =
        fun x y => MvPolynomial.eval (Sum.elim x y) (mvPolyProd q_sq r_sq Ga Gs) := by
      ext x y
      exact (eval_mvPolyProd q_sq r_sq Ga Gs x y).symm
    simpa only [hf_eq, hg_eq] using hprod

private lemma mvPolynomial_linearCombo_decomp {ι : Type*} (n : ℕ) (s : Finset ι)
    (a : ι → ℝ) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (f i) (fun x y => MvPolynomial.eval (Sum.elim x y) G)) :
    ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (fun x => ∑ i ∈ s, a i * f i x)
        (fun x y => MvPolynomial.eval (Sum.elim x y) G) := by
  classical
  let Gfam : ι → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun i =>
    if hi : i ∈ s then (hf i hi).choose else 0
  have hGfam : ∀ i ∈ s, IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
      (f i) (fun x y => MvPolynomial.eval (Sum.elim x y) (Gfam i)) := by
    intro i hi
    simpa only [Gfam, hi, ↓reduceDIte] using (hf i hi).choose_spec
  let G : MvPolynomial (Fin n ⊕ Fin n) ℝ := ∑ i ∈ s,
    (MvPolynomial.C (max (a i) 0) * Gfam i +
      MvPolynomial.C (min (a i) 0) * MvPolynomial.rename Sum.swap (Gfam i))
  refine ⟨G, ?_⟩
  have hcomb := IsMixedMonotoneDecomp.linearCombo_real a hGfam
  have hg_eq : (fun x y : Fin n → ℝ => ∑ i ∈ s,
      (max (a i) 0 * MvPolynomial.eval (Sum.elim x y) (Gfam i) +
        min (a i) 0 * MvPolynomial.eval (Sum.elim y x) (Gfam i))) =
      fun x y => MvPolynomial.eval (Sum.elim x y) G := by
    ext x y
    simp only [G, map_sum, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      eval_sumElim_swap]
  simpa only [hg_eq] using hcomb

/-- Theorem 2: Every multivariate real polynomial
`p : MvPolynomial (Fin n) ℝ` has a multivariate polynomial mixed monotone decomposition function
`G : MvPolynomial (Fin n ⊕ Fin n) ℝ` evaluated via `(x, y) ↦ MvPolynomial.eval (Sum.elim x y) G`
on `ℝⁿ`. -/
theorem mvPolynomial_isMixedMonotone (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (fun x => MvPolynomial.eval x p)
        (fun x y => MvPolynomial.eval (Sum.elim x y) G) := by
  have hmono : ∀ α ∈ p.support, ∃ G : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (fun x => ∏ i : Fin n, x i ^ (α i))
        (fun x y => MvPolynomial.eval (Sum.elim x y) G) := by
    intro α _
    exact mvPolynomial_finsetProd_decomp n Finset.univ fun i _ =>
      mvPolynomial_coordPow_decomp n i (α i)
  obtain ⟨G, hG⟩ := mvPolynomial_linearCombo_decomp n p.support
    (fun α => p.coeff α) hmono
  refine ⟨G, ?_⟩
  have hp_eq : (fun x : Fin n → ℝ =>
      ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ (α i)) =
      fun x => MvPolynomial.eval x p := by
    ext x
    exact (mvPolynomial_eval_eq_sum p x).symm
  simpa only [hp_eq] using hG

/-- Theorem 2, `Fin (n + n)` formulation: Every multivariate real
polynomial `p : MvPolynomial (Fin n) ℝ` has a polynomial decomposition function
`G : MvPolynomial (Fin (n + n)) ℝ` evaluated via `Fin.append x y`. -/
theorem mvPolynomial_isMixedMonotone_fin (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ∃ G : MvPolynomial (Fin (n + n)) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin n → ℝ))
        (fun x => MvPolynomial.eval x p)
        (fun x y => MvPolynomial.eval (Fin.append x y) G) := by
  obtain ⟨G, hG⟩ := mvPolynomial_isMixedMonotone n p
  refine ⟨MvPolynomial.rename finSumFinEquiv G, ?_⟩
  have heval : (fun x y : Fin n → ℝ => MvPolynomial.eval (Sum.elim x y) G) =
      fun x y => MvPolynomial.eval (Fin.append x y) (MvPolynomial.rename finSumFinEquiv G) := by
    ext x y
    have hfun : Fin.append x y ∘ finSumFinEquiv = Sum.elim x y := by
      ext s
      cases s with
      | inl i =>
        rw [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left]
        rfl
      | inr i =>
        rw [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right]
        rfl
    rw [MvPolynomial.eval_rename, hfun]
  simpa only [heval] using hG

/-- Existential consequence of Theorem 2: Every multivariate real
polynomial `p : MvPolynomial (Fin n) ℝ` is mixed monotone on `ℝⁿ`. -/
theorem isMixedMonotoneOn_mvPolynomial (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    IsMixedMonotoneOn (Set.univ : Set (Fin n → ℝ)) (fun x => MvPolynomial.eval x p) := by
  rw [isMixedMonotoneOn_iff]
  obtain ⟨G, hG⟩ := mvPolynomial_isMixedMonotone n p
  exact ⟨fun x y => MvPolynomial.eval (Sum.elim x y) G, hG⟩

/-- Concrete non-constant multivariate witness for Theorem 2 on `Fin 2 → ℝ`:
`p(x₀, x₁) = x₀ * x₁ - 3 * x₀²` takes distinct values at `![1, 1]` and `![0, 0]` and admits an
explicit multivariate polynomial decomposition function in `MvPolynomial (Fin 2 ⊕ Fin 2) ℝ`. -/
theorem ex_nonconstant_mvPolynomial_isMixedMonotone :
    let p : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 3 * MvPolynomial.X 0 ^ 2
    MvPolynomial.eval ![1, 1] p ≠ MvPolynomial.eval ![0, 0] p ∧
    ∃ G : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ,
      IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
        (fun x => MvPolynomial.eval x p)
        (fun x y => MvPolynomial.eval (Sum.elim x y) G) := by
  intro p
  refine ⟨?_, ?_⟩
  · simp [p]
    norm_num
  · let q_sq : ℝ[X] := Polynomial.C (1 / 6 : ℝ) * (Polynomial.X + 1) ^ 3 - Polynomial.C (1 / 6 : ℝ)
    let r_sq : ℝ[X] := Polynomial.C (1 / 6 : ℝ) * (Polynomial.X - 1) ^ 3 + Polynomial.C (1 / 6 : ℝ)
    have hsq : IsMixedMonotoneDecomp (Set.univ : Set ℝ) (fun z : ℝ => z ^ 2)
        (fun u v => q_sq.eval u - r_sq.eval v) := by
      rw [isMixedMonotoneDecomp_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro z _
        simp [q_sq, r_sq]
        ring
      · intro u₁ _ u₂ _ v _ hu
        simp only [q_sq, r_sq, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hpow : (u₂ + 1) ^ 3 ≤ (u₁ + 1) ^ 3 :=
          (Odd.pow_le_pow (by decide : Odd 3)).mpr (by linarith)
        linarith
      · intro u _ v₁ _ v₂ _ hv
        simp only [q_sq, r_sq, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hpow : (v₂ - 1) ^ 3 ≤ (v₁ - 1) ^ 3 :=
          (Odd.pow_le_pow (by decide : Odd 3)).mpr (by linarith)
        linarith
    have hproj : ∀ i : Fin 2, IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
        (fun x : Fin 2 → ℝ => x i) (fun x _ => x i) := by
      intro i
      rw [isMixedMonotoneDecomp_iff]
      exact ⟨fun _ _ => rfl, fun x₁ _ x₂ _ _ _ hx => hx i, fun _ _ _ _ _ _ _ => le_rfl⟩
    let Gmul : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
      mvPolyProd q_sq r_sq (MvPolynomial.X (Sum.inl 0)) (MvPolynomial.X (Sum.inl 1))
    have hmul : IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
        (fun x : Fin 2 → ℝ => x 0 * x 1)
        (fun x y => MvPolynomial.eval (Sum.elim x y) Gmul) := by
      have hm := isMixedMonotoneDecomp_productDecomp (hproj 0) (hproj 1) hsq
      have hev : productDecomp (fun u v => q_sq.eval u - r_sq.eval v)
          (fun x _ : Fin 2 → ℝ => x 0) (fun x _ : Fin 2 → ℝ => x 1) =
          fun x y => MvPolynomial.eval (Sum.elim x y) Gmul := by
        ext x y
        simpa only [Gmul, MvPolynomial.eval_X, Sum.elim_inl] using
          (eval_mvPolyProd q_sq r_sq (MvPolynomial.X (Sum.inl 0))
            (MvPolynomial.X (Sum.inl 1)) x y).symm
      simpa only [hev] using hm
    let Gsq0 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
      Polynomial.toMvPolynomial (Sum.inl 0) q_sq - Polynomial.toMvPolynomial (Sum.inr 0) r_sq
    have hsq0 : IsMixedMonotoneDecomp (Set.univ : Set (Fin 2 → ℝ))
        (fun x : Fin 2 → ℝ => x 0 ^ 2)
        (fun x y => MvPolynomial.eval (Sum.elim x y) Gsq0) := by
      have hc := hsq.comp_univ (hproj 0)
      have hev : (fun x y : Fin 2 → ℝ => q_sq.eval (x 0) - r_sq.eval (y 0)) =
          fun x y => MvPolynomial.eval (Sum.elim x y) Gsq0 := by
        ext x y
        simp [Gsq0]
      simpa only [Function.comp_def, hev] using hc
    let G : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
      Gmul - MvPolynomial.C 3 * MvPolynomial.rename Sum.swap Gsq0
    refine ⟨G, ?_⟩
    have hsub := hmul.sub (by
      have hs := hsq0.smul (3 : ℝ)
      have hmax : max (3 : ℝ) 0 = 3 := by norm_num
      have hmin : min (3 : ℝ) 0 = 0 := by norm_num
      simpa only [smul_eq_mul, hmax, hmin, zero_mul, add_zero] using hs)
    have hf_eq : (fun x : Fin 2 → ℝ => x 0 * x 1 - 3 * x 0 ^ 2) =
        fun x => MvPolynomial.eval x p := by
      ext x
      simp [p]
    have hg_eq : (fun x y : Fin 2 → ℝ =>
        MvPolynomial.eval (Sum.elim x y) Gmul -
          3 * MvPolynomial.eval (Sum.elim y x) Gsq0) =
        fun x y => MvPolynomial.eval (Sum.elim x y) G := by
      ext x y
      simp [G, eval_sumElim_swap]
    simpa only [hf_eq, hg_eq] using hsub

end

end Papers.arxiv_2312_15517

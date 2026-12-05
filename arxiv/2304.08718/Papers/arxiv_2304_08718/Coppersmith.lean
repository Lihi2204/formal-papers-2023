module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansong Feng, Abderrahmane Nitaj, Yanbin
   Pan, "Generalized Implicit Factorization Problem", arXiv:2304.08718,
   https://arxiv.org/abs/2304.08718, DOI: https://doi.org/10.1007/978-3-031-53368-6_18. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Howgrave-Graham's Theorem and Coppersmith's Heuristic Assumption (`arXiv:2304.08718`, Section 2.2)

Formalizes Section 2.2 of Feng, Nitaj, and Pan, *Generalized Implicit Factorization Problem*
(`arXiv:2304.08718`, `main.tex:226-265`):

- **Euclidean norm and variable scaling of multivariate integer polynomials** (`main.tex:231-234`):
  `mvPolyNorm` and `scaleMvPoly`.
- **Theorem (Howgrave-Graham)** (`main.tex:235-243`): `howgrave_graham`.
- **Assumption** (`main.tex:254-259`): `CoppersmithAssumption`,
  recording both algebraic independence (`AlgebraicIndependent ℤ`) and finiteness of the common
  integer root locus, paired with:
  - `algIndep_not_implies_finiteRoots`: a concrete 2-variable counterexample showing that algebraic
    independence alone does not imply finiteness of the common integer zero set;
  - `coppersmithAssumption_nonvacuity`: a concrete nonlinear 4-variable polynomial system
    satisfying `CoppersmithAssumption`.
-/

public section

namespace Papers.arxiv_2304_08718

/-! ### Polynomial Norm and Variable Scaling (`main.tex:231-234`) -/

/-- The Euclidean norm `‖h‖ = √(∑ aₑ²)` of the coefficient vector of a multivariate integer
polynomial `h ∈ ℤ[x₁, ..., xₖ]` (`main.tex:233`). -/
noncomputable def mvPolyNorm {k : ℕ} (h : MvPolynomial (Fin k) ℤ) : ℝ :=
  Real.sqrt (∑ e ∈ h.support, ((h.coeff e : ℝ) ^ 2))

/-- The Euclidean norm of a polynomial is nonnegative. -/
theorem mvPolyNorm_nonneg {k : ℕ} (h : MvPolynomial (Fin k) ℤ) : 0 ≤ mvPolyNorm h :=
  Real.sqrt_nonneg _

/-- The squared Euclidean norm equals the sum of squared coefficients over `h.support`. -/
theorem mvPolyNorm_sq {k : ℕ} (h : MvPolynomial (Fin k) ℤ) :
    mvPolyNorm h ^ 2 = ∑ e ∈ h.support, ((h.coeff e : ℝ) ^ 2) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The Euclidean norm can be computed over any finite superset `S ⊇ h.support`. -/
theorem mvPolyNorm_eq_sqrt_sum_of_support_subset {k : ℕ} (h : MvPolynomial (Fin k) ℤ)
    {S : Finset (Fin k →₀ ℕ)} (hS : h.support ⊆ S) :
    mvPolyNorm h = Real.sqrt (∑ e ∈ S, ((h.coeff e : ℝ) ^ 2)) := by
  rw [mvPolyNorm]
  congr 1
  refine Finset.sum_subset hS fun e _ he => ?_
  have h0 : h.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
  simp [h0]

/-- Scaling the variables of `h(x₁, ..., xₖ)` to obtain `h(X₁ x₁, ..., Xₖ xₖ)`
(`main.tex:231, 240`). -/
noncomputable def scaleMvPoly {k : ℕ} (X : Fin k → ℕ) (h : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (X i : ℤ) * MvPolynomial.X i) h

/-- The coefficient of monomial `e` in `h(X₁ x₁, ..., Xₖ xₖ)` is `h.coeff e * ∏ i, Xᵢ^{eᵢ}`. -/
theorem coeff_scaleMvPoly {k : ℕ} (X : Fin k → ℕ) (h : MvPolynomial (Fin k) ℤ)
    (e : Fin k →₀ ℕ) :
    (scaleMvPoly X h).coeff e = h.coeff e * ∏ i : Fin k, (X i : ℤ) ^ (e i) := by
  rw [scaleMvPoly]
  induction h using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : MvPolynomial.aeval (fun i => MvPolynomial.C (X i : ℤ) * MvPolynomial.X i)
        (MvPolynomial.monomial d c) =
        MvPolynomial.monomial d (c * ∏ i : Fin k, (X i : ℤ) ^ (d i)) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support)
        (fun i k => (MvPolynomial.C (X i : ℤ) * MvPolynomial.X i) ^ k) (fun _ _ => pow_zero _)]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [← mul_assoc, ← map_mul, MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _
        (Finset.subset_univ d.support) (fun i k => (MvPolynomial.X i) ^ k) (fun _ _ => pow_zero _)]
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hde
    · subst hde; rfl
    · simp
  | add p q ihp ihq =>
    have hadd1 : (MvPolynomial.aeval (fun i => MvPolynomial.C (X i : ℤ) * MvPolynomial.X i)
        (p + q)).coeff e =
        (MvPolynomial.aeval (fun i => MvPolynomial.C (X i : ℤ) * MvPolynomial.X i) p).coeff e +
        (MvPolynomial.aeval (fun i => MvPolynomial.C (X i : ℤ) * MvPolynomial.X i) q).coeff e := by
      rw [map_add]
      exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) e
    have hadd2 : (p + q).coeff e = p.coeff e + q.coeff e :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) e
    rw [hadd1, hadd2, ihp, ihq, add_mul]

/-- For positive bounds `Xᵢ > 0`, `scaleMvPoly X h` has the same monomial support as `h`. -/
theorem support_scaleMvPoly {k : ℕ} {X : Fin k → ℕ} (hX : ∀ i, 0 < X i)
    (h : MvPolynomial (Fin k) ℤ) :
    (scaleMvPoly X h).support = h.support := by
  ext e
  simp only [MvPolynomial.mem_support_iff, coeff_scaleMvPoly]
  have hprod_ne : (∏ i : Fin k, (X i : ℤ) ^ (e i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Int.natCast_ne_zero.mpr (hX i).ne')
  exact ⟨fun hne h0 => hne (by simp [h0]), fun h0 => mul_ne_zero h0 hprod_ne⟩

/-! ### Howgrave-Graham's Theorem (`\label{HG}`, `main.tex:235-243`) -/

/-- Theorem (Howgrave-Graham, `main.tex:235-243`):
Let `h(x₁, ..., xₖ) ∈ ℤ[x₁, ..., xₖ]` have at most `ω` monomials and let `M > 0`.
If `y = (y₁, ..., yₖ) ∈ ℤᵏ` satisfies `h(y) ≡ 0 (mod M)`, `|yᵢ| ≤ Xᵢ` for positive integers
`X₁, ..., Xₖ`, and `‖h(X₁ x₁, ..., Xₖ xₖ)‖ < M / √ω`, then `h(y) = 0` over `ℤ`. -/
theorem howgrave_graham {k : ℕ} (h : MvPolynomial (Fin k) ℤ) {ω M : ℕ}
    (hM : 0 < M) (hcard : h.support.card ≤ ω)
    (y : Fin k → ℤ) (X : Fin k → ℕ) (hX : ∀ i, 0 < X i)
    (hy : ∀ i, |y i| ≤ (X i : ℤ))
    (hmod : (M : ℤ) ∣ MvPolynomial.eval y h)
    (hnorm : mvPolyNorm (scaleMvPoly X h) < (M : ℝ) / Real.sqrt (ω : ℝ)) :
    MvPolynomial.eval y h = 0 := by
  by_cases hω : ω = 0
  · have hsupp : h.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hω ▸ hcard))
    have hh0 : h = 0 := by
      ext e
      have h0 : (0 : MvPolynomial (Fin k) ℤ).coeff e = 0 :=
        DFunLike.congr_fun AddMonoidAlgebra.coeff_zero e
      rw [h0]
      exact MvPolynomial.notMem_support_iff.mp (hsupp ▸ Finset.notMem_empty e)
    simp [hh0]
  · have hωpos : (0 : ℝ) < Real.sqrt (ω : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hω))
    have heval : MvPolynomial.eval y h =
        ∑ e ∈ h.support, h.coeff e * ∏ i : Fin k, y i ^ (e i) := by
      rw [MvPolynomial.eval_eq']
    have habs_le : |(MvPolynomial.eval y h : ℝ)| ≤
        ∑ e ∈ h.support, |((scaleMvPoly X h).coeff e : ℝ)| := by
      rw [heval]
      push_cast
      calc
        |∑ e ∈ h.support, (h.coeff e : ℝ) * ∏ i : Fin k, (y i : ℝ) ^ e i|
            ≤ ∑ e ∈ h.support, |(h.coeff e : ℝ) * ∏ i : Fin k, (y i : ℝ) ^ e i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ e ∈ h.support, |(h.coeff e : ℝ)| * ∏ i : Fin k, |(y i : ℝ)| ^ e i := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [abs_mul, Finset.abs_prod]
              congr 1
              exact Finset.prod_congr rfl fun i _ => abs_pow _ _
        _ ≤ ∑ e ∈ h.support, |(h.coeff e : ℝ)| * ∏ i : Fin k, (X i : ℝ) ^ e i := by
              refine Finset.sum_le_sum fun e _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _) fun i _ => ?_
              exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hy i) _
        _ = ∑ e ∈ h.support, |((scaleMvPoly X h).coeff e : ℝ)| := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [coeff_scaleMvPoly]
              push_cast
              have hprod : (0 : ℝ) ≤ ∏ i : Fin k, (X i : ℝ) ^ e i :=
                Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
              rw [abs_mul, abs_of_nonneg hprod]
    have hcs_sq : (∑ e ∈ h.support, |((scaleMvPoly X h).coeff e : ℝ)|) ^ 2 ≤
        (mvPolyNorm (scaleMvPoly X h)) ^ 2 * (ω : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq h.support
        (fun e => |((scaleMvPoly X h).coeff e : ℝ)|) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, sq_abs] at hcs
      rw [mvPolyNorm_sq, support_scaleMvPoly hX]
      calc
        (∑ e ∈ h.support, |((scaleMvPoly X h).coeff e : ℝ)|) ^ 2
            ≤ (∑ e ∈ h.support, ((scaleMvPoly X h).coeff e : ℝ) ^ 2) * (h.support.card : ℝ) := hcs
        _ ≤ (∑ e ∈ h.support, ((scaleMvPoly X h).coeff e : ℝ) ^ 2) * (ω : ℝ) := by
              exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcs : ∑ e ∈ h.support, |((scaleMvPoly X h).coeff e : ℝ)| ≤
        mvPolyNorm (scaleMvPoly X h) * Real.sqrt (ω : ℝ) := by
      have hsq : (mvPolyNorm (scaleMvPoly X h) * Real.sqrt (ω : ℝ)) ^ 2 =
          (mvPolyNorm (scaleMvPoly X h)) ^ 2 * (ω : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← hsq] at hcs_sq
      exact (pow_le_pow_iff_left₀
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (mvPolyNorm_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).mp hcs_sq
    have hlt_R : |(MvPolynomial.eval y h : ℝ)| < (M : ℝ) := by
      calc
        |(MvPolynomial.eval y h : ℝ)|
            ≤ ∑ e ∈ h.support, |((scaleMvPoly X h).coeff e : ℝ)| := habs_le
        _ ≤ mvPolyNorm (scaleMvPoly X h) * Real.sqrt (ω : ℝ) := hcs
        _ < ((M : ℝ) / Real.sqrt (ω : ℝ)) * Real.sqrt (ω : ℝ) :=
              mul_lt_mul_of_pos_right hnorm hωpos
        _ = (M : ℝ) := div_mul_cancel₀ _ hωpos.ne'
    have hlt_Z : |MvPolynomial.eval y h| < (M : ℤ) := by exact_mod_cast hlt_R
    obtain ⟨q, hq⟩ := hmod
    rw [hq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hM)] at hlt_Z
    have hq0 : q = 0 := by
      have hM_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
      have hq_abs : |q| < 1 := by nlinarith
      rw [abs_lt] at hq_abs
      omega
    rw [hq, hq0, mul_zero]

/-! ### Assumption `\ref{assu::solution}` (`main.tex:254-259`) -/

/-- Assumption (`\label{assu::solution}`, `main.tex:254-259`): the `k` integer polynomials
`h : Fin k → MvPolynomial (Fin k) ℤ` derived from the LLL-reduced basis are algebraically
independent over `ℤ` and have finitely many common integer roots (capturing resultant / Gröbner
basis root extraction). -/
structure CoppersmithAssumption {k : ℕ} (h : Fin k → MvPolynomial (Fin k) ℤ) : Prop where
  /-- Algebraic independence of `h₁, ..., hₖ` over `ℤ`. -/
  algIndep : AlgebraicIndependent ℤ h
  /-- Finiteness of the common integer zero locus `{r ∈ ℤᵏ | ∀ i, hᵢ(r) = 0}`. -/
  finiteRoots : { r : Fin k → ℤ | ∀ i : Fin k, MvPolynomial.eval r (h i) = 0 }.Finite

private theorem poly_eq_zero_of_eval_eq_zero_ne {p : Polynomial ℤ} (c : ℤ)
    (hp : ∀ a : ℤ, a ≠ c → p.eval a = 0) : p = 0 := by
  by_contra hp0
  have hsub : {a : ℤ | a ≠ c} ⊆ (p.roots.toFinset : Set ℤ) := by
    intro a ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact hp a ha
  have hinf : ({a : ℤ | a ≠ c} : Set ℤ).Infinite :=
    (Set.infinite_univ.sdiff (Set.finite_singleton c)).mono fun a ha => by
      simpa using ha
  exact hinf (p.roots.toFinset.finite_toSet.subset hsub)

private theorem aeval_cast_eq_cast_eval {k : ℕ} (r : Fin k → ℤ) (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.aeval (fun i => (r i : ℚ)) P = ((MvPolynomial.eval r P : ℤ) : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- Formalization Note counterexample for the informal "Equivalently" wording in Assumption
`\ref{assu::solution}` (`main.tex:256`): algebraic independence of `k` polynomials in
`ℤ[x₁, ..., xₖ]` does not alone guarantee finiteness of their common integer zero set.
The pair `h₀ = x₀ x₁`, `h₁ = x₀ (x₁ + 1)` in `ℤ[x₀, x₁]` is algebraically independent over `ℤ`,
yet vanishes at `(0, t)` for every `t ∈ ℤ`. -/
theorem algIndep_not_implies_finiteRoots :
    ∃ h : Fin 2 → MvPolynomial (Fin 2) ℤ,
      AlgebraicIndependent ℤ h ∧
      ¬ { r : Fin 2 → ℤ | ∀ i : Fin 2, MvPolynomial.eval r (h i) = 0 }.Finite := by
  let h : Fin 2 → MvPolynomial (Fin 2) ℤ := fun i =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 1
    | ⟨1, _⟩ => MvPolynomial.X 0 * (MvPolynomial.X 1 + 1)
  refine ⟨h, ?_, ?_⟩
  · rw [algebraicIndependent_iff]
    intro P hP
    have hvanish : ∀ a b : ℤ, a ≠ b → MvPolynomial.eval ![b, a] P = 0 := by
      intro a b hab
      let u : ℚ := (a - b : ℚ)
      let v : ℚ := (b : ℚ) / u
      have hu : u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      have h0 : MvPolynomial.aeval ![u, v] (h 0) = (b : ℚ) := by
        simp only [h, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, v]
        exact mul_div_cancel₀ _ hu
      have h1 : MvPolynomial.aeval ![u, v] (h 1) = (a : ℚ) := by
        simp only [h, map_mul, map_add, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, v]
        have : u * ((b : ℚ) / u + 1) = (b : ℚ) + u := by
          rw [mul_add, mul_div_cancel₀ _ hu, mul_one]
        rw [this]
        dsimp [u]
        ring
      have hcomp : MvPolynomial.aeval ![u, v] (MvPolynomial.aeval h P) =
          MvPolynomial.aeval (fun i => MvPolynomial.aeval ![u, v] (h i)) P := by
        rw [← AlgHom.comp_apply]
        congr 1
        ext i
        simp
      have hfun : (fun i => MvPolynomial.aeval ![u, v] (h i)) = fun i => (![b, a] i : ℚ) := by
        ext i
        fin_cases i
        · simpa using h0
        · simpa using h1
      have hq : MvPolynomial.aeval (fun i => (![b, a] i : ℚ)) P = 0 := by
        rw [← hfun, ← hcomp, hP, map_zero]
      have hcast : ((MvPolynomial.eval ![b, a] P : ℤ) : ℚ) = 0 := by
        rw [← aeval_cast_eq_cast_eval]
        exact hq
      exact_mod_cast hcast
    let e := MvPolynomial.finSuccEquiv ℤ 1
    suffices he0 : e P = 0 from e.injective (by simpa using he0)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    rw [Polynomial.coeff_zero]
    let e0 := MvPolynomial.finSuccEquiv ℤ 0
    suffices h10 : e0 ((e P).coeff d) = 0 from e0.injective (by simpa using h10)
    have hcoeff_vanish : ∀ b : ℤ,
        MvPolynomial.eval (fun _ : Fin 1 => b) ((e P).coeff d) = 0 := by
      intro b
      let q : Polynomial ℤ :=
        Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => b)) (e P)
      have hq_zero : q = 0 := by
        refine poly_eq_zero_of_eval_eq_zero_ne b fun a hab => ?_
        have hqeval : q.eval a = MvPolynomial.eval (Fin.cons a (fun _ : Fin 1 => b)) P := by
          simp only [q, e, MvPolynomial.eval_eq_eval_mv_eval']
        have hswap : Fin.cons a (fun _ : Fin 1 => b) = ![a, b] := by
          ext i; fin_cases i <;> rfl
        rw [hqeval, hswap]
        exact hvanish b a hab.symm
      have := congrArg (fun f : Polynomial ℤ => f.coeff d) hq_zero
      simpa [q] using this
    let q1 : Polynomial ℤ :=
      Polynomial.map (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℤ)) (e0 ((e P).coeff d))
    have hq1_zero : q1 = 0 := by
      refine poly_eq_zero_of_eval_eq_zero_ne 0 fun b _ => ?_
      have hq1eval : q1.eval b =
          MvPolynomial.eval (Fin.cons b (Fin.elim0 : Fin 0 → ℤ)) ((e P).coeff d) := by
        simp only [q1, e0, MvPolynomial.eval_eq_eval_mv_eval']
      have hcons : Fin.cons b (Fin.elim0 : Fin 0 → ℤ) = fun _ : Fin 1 => b := by
        ext i; fin_cases i; rfl
      rw [hq1eval, hcons]
      exact hcoeff_vanish b
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    rw [Polynomial.coeff_zero]
    have hm := congrArg (fun f : Polynomial ℤ => f.coeff m) hq1_zero
    simp only [q1, Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hiso : Function.Injective (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℤ)) := by
      intro p₁ p₂ hp
      ext d
      have hd : d = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hd
      have heval : ∀ p : MvPolynomial (Fin 0) ℤ, MvPolynomial.eval Fin.elim0 p = p.coeff 0 := by
        intro p
        rw [MvPolynomial.eval_eq']
        by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ p.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; exact absurd (Finsupp.ext fun i => Fin.elim0 i) hb
          · intro hn; exact absurd h0 hn
        · have hsupp : p.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
            h0 (by rwa [show b = 0 from Finsupp.ext fun i => Fin.elim0 i] at hb)
          rw [hsupp, Finset.sum_empty, MvPolynomial.notMem_support_iff.mp h0]
      rw [← heval p₁, ← heval p₂, hp]
    exact hiso (by simpa using hm)
  · intro hfin
    have hinf : ({ r : Fin 2 → ℤ | ∀ i : Fin 2, MvPolynomial.eval r (h i) = 0 }).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun t : ℤ => ![0, t]) ?_ ?_
      · intro t₁ t₂ ht
        have := congrFun ht 1
        simpa using this
      · intro t i
        fin_cases i <;> simp [h]
    exact hinf hfin

/-- Unconditional non-vacuity witness for `CoppersmithAssumption` in `4` variables:
the nonlinear triangular system
`h₀ = x₀ - 1`, `h₁ = x₁ + x₀ - 3`, `h₂ = x₂ - 7`, `h₃ = x₃ + x₂² - 422`
is algebraically independent over `ℤ` and has the unique common integer root `(1, 2, 7, 373)`. -/
theorem coppersmithAssumption_nonvacuity :
    ∃ h : Fin 4 → MvPolynomial (Fin 4) ℤ, CoppersmithAssumption h := by
  let h : Fin 4 → MvPolynomial (Fin 4) ℤ := fun i =>
    match i with
    | ⟨0, _⟩ => MvPolynomial.X 0 - MvPolynomial.C 1
    | ⟨1, _⟩ => MvPolynomial.X 1 + MvPolynomial.X 0 - MvPolynomial.C 3
    | ⟨2, _⟩ => MvPolynomial.X 2 - MvPolynomial.C 7
    | ⟨3, _⟩ => MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2 - MvPolynomial.C 422
  refine ⟨h, ?_, ?_⟩
  · let ψ : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
      MvPolynomial.aeval fun i =>
        match i with
        | ⟨0, _⟩ => MvPolynomial.X 0 + MvPolynomial.C 1
        | ⟨1, _⟩ => MvPolynomial.X 1 - MvPolynomial.X 0 + MvPolynomial.C 2
        | ⟨2, _⟩ => MvPolynomial.X 2 + MvPolynomial.C 7
        | ⟨3, _⟩ => MvPolynomial.X 3 - (MvPolynomial.X 2 + MvPolynomial.C 7) ^ 2 +
            MvPolynomial.C 422
    have hcomp : ψ.comp (MvPolynomial.aeval h) = AlgHom.id ℤ (MvPolynomial (Fin 4) ℤ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, h, map_sub,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ψ]
        change (MvPolynomial.X 0 + MvPolynomial.C 1) - MvPolynomial.C 1 = MvPolynomial.X 0
        ring
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, h, map_sub, map_add,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ψ]
        change (MvPolynomial.X 1 - MvPolynomial.X 0 + MvPolynomial.C 2) +
            (MvPolynomial.X 0 + MvPolynomial.C 1) - MvPolynomial.C 3 = MvPolynomial.X 1
        have h3 : (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin 4) ℤ) + MvPolynomial.C 1 =
            MvPolynomial.C 3 := by rw [← map_add]; norm_num
        linear_combination h3
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, h, map_sub,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ψ]
        change (MvPolynomial.X 2 + MvPolynomial.C 7) - MvPolynomial.C 7 = MvPolynomial.X 2
        ring
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, h, map_sub, map_add,
          map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ψ]
        change (MvPolynomial.X 3 - (MvPolynomial.X 2 + MvPolynomial.C 7) ^ 2 +
            MvPolynomial.C 422) + (MvPolynomial.X 2 + MvPolynomial.C 7) ^ 2 -
            MvPolynomial.C 422 = MvPolynomial.X 3
        ring
    rw [algebraicIndependent_iff_injective_aeval]
    exact Function.LeftInverse.injective fun p => by
      have := AlgHom.congr_fun hcomp p
      simpa using this
  · refine (Set.finite_singleton (![1, 2, 7, 373] : Fin 4 → ℤ)).subset ?_
    intro r hr
    rw [Set.mem_singleton_iff]
    have h0 : r 0 - 1 = 0 := by simpa [h] using hr 0
    have h1 : r 1 + r 0 - 3 = 0 := by simpa [h] using hr 1
    have h2 : r 2 - 7 = 0 := by simpa [h] using hr 2
    have h3 : r 3 + r 2 ^ 2 - 422 = 0 := by simpa [h] using hr 3
    have hr0 : r 0 = 1 := by omega
    have hr1 : r 1 = 2 := by omega
    have hr2 : r 2 = 7 := by omega
    have hr3 : r 3 = 373 := by rw [hr2] at h3; omega
    ext i
    fin_cases i <;> simp [hr0, hr1, hr2, hr3]

end Papers.arxiv_2304_08718

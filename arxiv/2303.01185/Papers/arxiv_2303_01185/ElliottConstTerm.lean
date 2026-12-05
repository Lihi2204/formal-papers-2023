module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoce Xin, Xinyu Xu, "A polynomial time
   algorithm for calculating Fourier-Dedekind sums", arXiv:2303.01185,
   https://arxiv.org/abs/2303.01185v1, DOI: https://doi.org/10.1080/10586458.2024.2364264.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Hahn–Laurent Constant Terms for Elliott Rational Functions

This module formalizes Proposition 1 (`\label{p-partialfraction}`, lines 200–216) of Guoce Xin and
Xinyu Xu, *A polynomial time algorithm for calculating Fourier-Dedekind sums*
(`arXiv:2303.01185v1`, `FDsums4.tex`):

- Given an ordered additive value group $\Gamma$ and base field $K$, parameter expressions free of
  $\lambda$ live in the Hahn series field $K\llbracket \Gamma \rrbracket$, and adjoining $\lambda$
  via the lexicographic value group $\Gamma \times_{\mathrm{lex}} \mathbb{Z}$ induces a canonical
  field embedding `elliottLaurentHom : RatFunc (HahnSeries Γ K) →+* HahnSeries (Γ ×ₗ ℤ) K`.
- Extracting the $\lambda^0$ slice defines a genuine $K\llbracket \Gamma \rrbracket$-linear
  constant-term operator `elliottConstTerm : RatFunc (HahnSeries Γ K) →ₗ[HahnSeries Γ K]
  HahnSeries Γ K`.
- A denominator factor $1 - u_i \lambda^{a_i}$ ($a_i \ge 1$) satisfies $u_i \lambda^{a_i} < 1$
  (`IsSmallElliottFactor Γ K (u i) (a i)`) when `elliottLaurentHom (u_i λ^{a_i})` has strictly
  positive valuation in $\Gamma \times_{\mathrm{lex}} \mathbb{Z}$ (equivalently
  $0 \le \mathrm{orderTop}(u_i)$), and satisfies $u_i \lambda^{a_i} > 1$ otherwise.
- For any $E \in \mathrm{RatFunc}(K\llbracket \Gamma \rrbracket)$ decomposed as
  $$E(\lambda) = P(\lambda) + \frac{p(\lambda)}{\lambda^k} +
    \sum_{i \in S} \frac{A_i(\lambda)}{1 - u_i \lambda^{a_i}}$$
  with $\deg p < k$, $a_i \ge 1$, and $\deg A_i < a_i$, we have
  $$\mathrm{CT}_\lambda E = P(0) + \sum_{i \in \mathrm{smallElliottFactors}} A_i(0).$$

## Main declarations

- `Papers.arxiv_2303_01185.coeffHahnHom`: coefficient embedding
  `HahnSeries Γ K →+* HahnSeries (Γ ×ₗ ℤ) K` at $\lambda$-degree $0$.
- `Papers.arxiv_2303_01185.elliottLaurentHom`: canonical field embedding
  `RatFunc (HahnSeries Γ K) →+* HahnSeries (Γ ×ₗ ℤ) K`.
- `Papers.arxiv_2303_01185.elliottConstTerm`: the $[\lambda^0]$ constant-term operator
  `RatFunc (HahnSeries Γ K) →ₗ[HahnSeries Γ K] HahnSeries Γ K`.
- `Papers.arxiv_2303_01185.IsSmallElliottFactor`,
  `Papers.arxiv_2303_01185.isSmallElliottFactor_iff`,
  `Papers.arxiv_2303_01185.smallElliottFactors`: the valuation predicate $u_i \lambda^{a_i} < 1$
  and filtered index finset.
- `Papers.arxiv_2303_01185.elliottConstTerm_eq_eval_zero_add_sum_of_pfd`: Proposition 1, proving
  $\mathrm{CT}_\lambda E = P(0) + \sum_{u_i \lambda^{a_i} < 1} A_i(0)$.
- `Papers.arxiv_2303_01185.elliottConstTerm_mixed_rat_example`: concrete mixed small/large factor
  evaluation over $\mathbb{Q}\llbracket \mathbb{Z} \rrbracket$.

## Source correspondence

- `FDsums4.tex`:
  - Eq. `\label{e-E-xform}` and Proposition `\label{p-partialfraction}` (lines 200–216):
    `Papers.arxiv_2303_01185.elliottLaurentHom`,
    `Papers.arxiv_2303_01185.elliottConstTerm`,
    `Papers.arxiv_2303_01185.IsSmallElliottFactor`,
    `Papers.arxiv_2303_01185.elliottConstTerm_eq_eval_zero_add_sum_of_pfd`.

## Formalization Notes

None for the results in this module.
-/

public section

open scoped Polynomial nonZeroDivisors
open Finset

namespace Papers.arxiv_2303_01185

section ElliottIteratedConstTerm

private def lexFstAddHom (Γ : Type*) [AddCommGroup Γ] : Γ →+ Γ ×ₗ ℤ where
  toFun g := toLex (g, (0 : ℤ))
  map_zero' := rfl
  map_add' _ _ := ofLex.injective (Prod.ext rfl (add_zero 0).symm)

private lemma lexFstAddHom_injective (Γ : Type*) [AddCommGroup Γ] :
    Function.Injective (lexFstAddHom Γ) :=
  fun _ _ h ↦ (Prod.mk.inj (ofLex.injective h)).1

private lemma lexFstAddHom_le_iff (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] (g₁ g₂ : Γ) :
    lexFstAddHom Γ g₁ ≤ lexFstAddHom Γ g₂ ↔ g₁ ≤ g₂ := by
  change toLex (g₁, (0 : ℤ)) ≤ toLex (g₂, (0 : ℤ)) ↔ g₁ ≤ g₂
  rw [Prod.Lex.toLex_le_toLex']
  simp

private lemma toLex_add_toLex {Γ : Type*} [AddCommGroup Γ] (g₁ g₂ : Γ) (m₁ m₂ : ℤ) :
    toLex (g₁, m₁) + toLex (g₂, m₂) = toLex (g₁ + g₂, m₁ + m₂) :=
  rfl

private lemma toLex_sub_toLex {Γ : Type*} [AddCommGroup Γ] (g₁ g₂ : Γ) (m₁ m₂ : ℤ) :
    toLex (g₁, m₁) - toLex (g₂, m₂) = toLex (g₁ - g₂, m₁ - m₂) :=
  rfl

variable (Γ K : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- Coefficient embedding `K⟦Γ⟧ →+* K⟦Γ ×ₗ ℤ⟧` placing parameter series in `λ`-degree `0`. -/
noncomputable def coeffHahnHom : HahnSeries Γ K →+* HahnSeries (Γ ×ₗ ℤ) K :=
  HahnSeries.embDomainRingHom (lexFstAddHom Γ) (lexFstAddHom_injective Γ) (lexFstAddHom_le_iff Γ)

variable {Γ K}

/-- At second coordinate `0`, `coeffHahnHom Γ K u` has the same coefficients as `u`. -/
@[simp, grind =]
theorem coeffHahnHom_coeff_zero (u : HahnSeries Γ K) (g : Γ) :
    (coeffHahnHom Γ K u).coeff (toLex (g, (0 : ℤ))) = u.coeff g := by
  change (HahnSeries.embDomain
      ⟨⟨lexFstAddHom Γ, lexFstAddHom_injective Γ⟩, lexFstAddHom_le_iff Γ _ _⟩ u).coeff
      (lexFstAddHom Γ g) = u.coeff g
  exact HahnSeries.embDomain_coeff

/-- At any nonzero second coordinate `m ≠ 0`, `coeffHahnHom Γ K u` has coefficient `0`. -/
theorem coeffHahnHom_coeff_ne_zero (u : HahnSeries Γ K) (g : Γ) {m : ℤ} (hm : m ≠ 0) :
    (coeffHahnHom Γ K u).coeff (toLex (g, m)) = 0 := by
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨g', hg'⟩
  exact hm (Prod.mk.inj (ofLex.injective hg')).2.symm

private lemma single_lex_pow (m : ℕ) :
    (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) ^ m =
      HahnSeries.single (toLex ((0 : Γ), (m : ℤ))) (1 : K) := by
  induction m with
  | zero =>
    change 1 = HahnSeries.single 0 1
    rw [← HahnSeries.C_one]; rfl
  | succ m ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, toLex_add_toLex, add_zero,
      Nat.cast_succ]

private lemma eval₂_coeffHahnHom_coeff_nat (q : (HahnSeries Γ K)[X]) (g : Γ) (m : ℕ) :
    (Polynomial.eval₂ (coeffHahnHom Γ K)
        (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) q).coeff (toLex (g, (m : ℤ))) =
      (q.coeff m).coeff g := by
  rw [Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum]
  have hterm : ∀ i ∈ Finset.range (q.natDegree + 1),
      (coeffHahnHom Γ K (q.coeff i) *
          (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) ^ i).coeff (toLex (g, (m : ℤ))) =
        if i = m then (q.coeff m).coeff g else 0 := by
    intro i _
    rw [single_lex_pow, HahnSeries.coeff_mul_single, mul_one, toLex_sub_toLex, sub_zero]
    split_ifs with h
    · subst h; rw [sub_self, coeffHahnHom_coeff_zero]
    · exact coeffHahnHom_coeff_ne_zero _ _ (by omega)
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m < q.natDegree + 1
  · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (q.coeff m).coeff g)]
    simp [Finset.mem_range.mpr hm]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hi; omega]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), HahnSeries.coeff_zero]

private lemma eval₂_coeffHahnHom_coeff_neg (q : (HahnSeries Γ K)[X]) (g : Γ) {m : ℤ} (hm : m < 0) :
    (Polynomial.eval₂ (coeffHahnHom Γ K)
        (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) q).coeff (toLex (g, m)) = 0 := by
  rw [Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [single_lex_pow, HahnSeries.coeff_mul_single, mul_one, toLex_sub_toLex, sub_zero]
  exact coeffHahnHom_coeff_ne_zero _ _ (by omega)

variable (Γ K)

/-- The canonical iterated Hahn–Laurent field embedding
`RatFunc (HahnSeries Γ K) →+* HahnSeries (Γ ×ₗ ℤ) K`, sending parameter series `u ∈ K⟦Γ⟧` to
degree `(·, 0)` and the rational indeterminate `λ = X` to `single (0, 1) 1`. -/
noncomputable def elliottLaurentHom : RatFunc (HahnSeries Γ K) →+* HahnSeries (Γ ×ₗ ℤ) K :=
  IsLocalization.lift (M := (HahnSeries Γ K)[X]⁰)
    (g := Polynomial.eval₂RingHom (coeffHahnHom Γ K)
      (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)))
    fun ⟨q, hq⟩ ↦ isUnit_iff_ne_zero.mpr <| by
      have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
      obtain ⟨m, hm⟩ : ∃ m : ℕ, q.coeff m ≠ 0 := by
        by_contra! hall
        exact hq0 (by ext m g; simp [hall m])
      obtain ⟨g, hg⟩ : ∃ g : Γ, (q.coeff m).coeff g ≠ 0 := by
        by_contra! hall
        exact hm (HahnSeries.ext (funext hall))
      intro hzero
      have hc := congrArg (fun S : HahnSeries (Γ ×ₗ ℤ) K ↦ S.coeff (toLex (g, (m : ℤ)))) hzero
      simp only [Polynomial.coe_eval₂RingHom, eval₂_coeffHahnHom_coeff_nat,
        HahnSeries.coeff_zero] at hc
      exact hg hc

variable {Γ K}

@[simp, grind =]
theorem elliottLaurentHom_algebraMap (q : (HahnSeries Γ K)[X]) :
    elliottLaurentHom Γ K (algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) q) =
      Polynomial.eval₂ (coeffHahnHom Γ K)
        (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) q := by
  rw [elliottLaurentHom, IsLocalization.lift_eq]; rfl

@[simp, grind =]
theorem elliottLaurentHom_C (u : HahnSeries Γ K) :
    elliottLaurentHom Γ K (RatFunc.C u) = coeffHahnHom Γ K u := by
  rw [← RatFunc.algebraMap_C, elliottLaurentHom_algebraMap, Polynomial.eval₂_C]

@[simp, grind =]
theorem elliottLaurentHom_X :
    elliottLaurentHom Γ K (RatFunc.X : RatFunc (HahnSeries Γ K)) =
      HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K) := by
  rw [← RatFunc.algebraMap_X, elliottLaurentHom_algebraMap, Polynomial.eval₂_X]

omit [IsOrderedAddMonoid Γ] in
private lemma isPWO_zeroSlice (S : HahnSeries (Γ ×ₗ ℤ) K) :
    (Function.support fun g : Γ ↦ S.coeff (toLex (g, (0 : ℤ)))).IsPWO := by
  rw [Set.isPWO_iff_exists_monotone_subseq]
  intro f hf
  have hf' : ∀ n : ℕ, toLex (f n, (0 : ℤ)) ∈ S.support := fun n ↦ by
    simpa [HahnSeries.mem_support, Function.mem_support] using hf n
  obtain ⟨φ, hφ⟩ := Set.isPWO_iff_exists_monotone_subseq.mp S.isPWO_support
    (fun n ↦ toLex (f n, (0 : ℤ))) hf'
  refine ⟨φ, fun a b hab ↦ ?_⟩
  exact (lexFstAddHom_le_iff Γ (f (φ a)) (f (φ b))).mp (hφ hab)

variable (Γ K)

/-- The Elliott constant-term operator `CT_λ : RatFunc (K⟦Γ⟧) →ₗ[K⟦Γ⟧] K⟦Γ⟧`, extracting the `λ^0`
slice `g ↦ (elliottLaurentHom Γ K E).coeff (g, 0)` of the iterated Hahn–Laurent expansion of `E`. -/
noncomputable def elliottConstTerm :
    RatFunc (HahnSeries Γ K) →ₗ[HahnSeries Γ K] HahnSeries Γ K where
  toFun E := HahnSeries.mk (fun g ↦ (elliottLaurentHom Γ K E).coeff (toLex (g, (0 : ℤ))))
    (isPWO_zeroSlice (elliottLaurentHom Γ K E))
  map_add' E₁ E₂ := by ext g; simp
  map_smul' c E := by
    ext g
    rw [Algebra.smul_def, map_mul]
    have halg : algebraMap (HahnSeries Γ K) (RatFunc (HahnSeries Γ K)) c = RatFunc.C c := rfl
    rw [halg, elliottLaurentHom_C]
    let sliceE : HahnSeries Γ K :=
      HahnSeries.mk (fun g' ↦ (elliottLaurentHom Γ K E).coeff (toLex (g', (0 : ℤ))))
        (isPWO_zeroSlice (elliottLaurentHom Γ K E))
    change (coeffHahnHom Γ K c * elliottLaurentHom Γ K E).coeff (toLex (g, (0 : ℤ))) =
      (c * sliceE).coeff g
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    symm
    refine Finset.sum_nbij (fun ij : Γ × Γ ↦ (toLex (ij.1, (0 : ℤ)), toLex (ij.2, (0 : ℤ))))
      ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij ⊢
      refine ⟨?_, hij.2.1, ?_⟩
      · rw [coeffHahnHom_coeff_zero]; exact hij.1
      · rw [toLex_add_toLex, hij.2.2, add_zero]
    · intro ij₁ _ ij₂ _ h
      have h1 := (Prod.mk.inj (ofLex.injective (Prod.mk.inj h).1)).1
      have h2 := (Prod.mk.inj (ofLex.injective (Prod.mk.inj h).2)).1
      exact Prod.ext h1 h2
    · intro pq hpq
      simp only [Finset.mem_coe, Finset.mem_antidiagonal, HahnSeries.mem_support] at hpq
      obtain ⟨hp, hq, hpq_sum⟩ := hpq
      have hp2 : (ofLex pq.1).2 = 0 := by
        by_contra hne
        have heq1 : pq.1 = toLex ((ofLex pq.1).1, (ofLex pq.1).2) := rfl
        rw [heq1] at hp
        exact hp (coeffHahnHom_coeff_ne_zero c (ofLex pq.1).1 hne)
      have hq2 : (ofLex pq.2).2 = 0 := by
        have hsum2 : (ofLex pq.1).2 + (ofLex pq.2).2 = 0 :=
          congrArg (fun x ↦ (ofLex x).2) hpq_sum
        omega
      have hp_eq : pq.1 = toLex ((ofLex pq.1).1, (0 : ℤ)) := by
        calc pq.1 = toLex (ofLex pq.1) := rfl
          _ = toLex ((ofLex pq.1).1, (0 : ℤ)) := by rw [← hp2]
      have hq_eq : pq.2 = toLex ((ofLex pq.2).1, (0 : ℤ)) := by
        calc pq.2 = toLex (ofLex pq.2) := rfl
          _ = toLex ((ofLex pq.2).1, (0 : ℤ)) := by rw [← hq2]
      refine ⟨((ofLex pq.1).1, (ofLex pq.2).1), ?_, Prod.ext hp_eq.symm hq_eq.symm⟩
      simp only [Finset.mem_coe, Finset.mem_antidiagonal, HahnSeries.mem_support]
      refine ⟨?_, ?_, ?_⟩
      · rw [hp_eq, coeffHahnHom_coeff_zero] at hp; exact hp
      · rw [hq_eq] at hq; exact hq
      · exact congrArg (fun x ↦ (ofLex x).1) hpq_sum
    · intro ij _
      rw [coeffHahnHom_coeff_zero]

/-- Coefficient formula for `elliottConstTerm`. -/
theorem elliottConstTerm_coeff (E : RatFunc (HahnSeries Γ K)) (g : Γ) :
    (elliottConstTerm Γ K E).coeff g = (elliottLaurentHom Γ K E).coeff (toLex (g, (0 : ℤ))) := by
  rfl

/-- Predicate encoding Xin's condition "$u \lambda^a < 1$" in the ordered Hahn–Laurent field
`K⟦Γ ×ₗ ℤ⟧`: the monomial `u λ^a` has strictly positive valuation (`0 < orderTop`). -/
def IsSmallElliottFactor (u : HahnSeries Γ K) (a : ℕ) : Prop :=
  0 < (elliottLaurentHom Γ K (RatFunc.C u * (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ a)).orderTop

/-- Definitional unfolding of `IsSmallElliottFactor`. -/
theorem isSmallElliottFactor_def (u : HahnSeries Γ K) (a : ℕ) :
    IsSmallElliottFactor Γ K u a =
      (0 < (elliottLaurentHom Γ K
        (RatFunc.C u * (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ a)).orderTop) := by
  rfl

/-- The finset of indices `i ∈ S` whose denominator factor `1 - u_i λ^{a_i}` satisfies
`IsSmallElliottFactor Γ K (u i) (a i)` ($u_i \lambda^{a_i} < 1$). -/
noncomputable def smallElliottFactors {ι : Type*} (S : Finset ι)
    (u : ι → HahnSeries Γ K) (a : ι → ℕ) : Finset ι := by
  classical
  exact {i ∈ S | IsSmallElliottFactor Γ K (u i) (a i)}

variable {Γ K}

@[simp, grind =]
theorem mem_smallElliottFactors_iff {ι : Type*} {S : Finset ι} {u : ι → HahnSeries Γ K}
    {a : ι → ℕ} {i : ι} :
    i ∈ smallElliottFactors Γ K S u a ↔ i ∈ S ∧ IsSmallElliottFactor Γ K (u i) (a i) := by
  classical
  simp [smallElliottFactors]

/-- For `a ≥ 1`, `IsSmallElliottFactor Γ K u a` holds iff `0 ≤ u.orderTop` (since `a > 0` breaks
ties in the second coordinate of `Γ ×ₗ ℤ`, partitioning all factors cleanly into small vs large). -/
@[simp, grind =]
theorem isSmallElliottFactor_iff {u : HahnSeries Γ K} {a : ℕ} (ha : 1 ≤ a) :
    IsSmallElliottFactor Γ K u a ↔ 0 ≤ u.orderTop := by
  rw [isSmallElliottFactor_def, map_mul, map_pow, elliottLaurentHom_C, elliottLaurentHom_X,
    single_lex_pow]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [HahnSeries.orderTop_mul, coeffHahnHom]
    have hemb : (HahnSeries.embDomainRingHom (lexFstAddHom Γ) (lexFstAddHom_injective Γ)
          (lexFstAddHom_le_iff Γ) u).orderTop =
        WithTop.map (lexFstAddHom Γ) u.orderTop :=
      HahnSeries.orderTop_embDomain
    rw [hemb, HahnSeries.orderTop_single one_ne_zero]
    have hu_top : u.orderTop ≠ ⊤ := HahnSeries.orderTop_eq_top.not.mpr hu
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hu_top
    rw [← hg, WithTop.map_coe, ← WithTop.coe_add,
      show (0 : WithTop (Γ ×ₗ ℤ)) = ((0 : Γ ×ₗ ℤ) : WithTop (Γ ×ₗ ℤ)) from rfl,
      WithTop.coe_lt_coe,
      show (0 : WithTop Γ) = ((0 : Γ) : WithTop Γ) from rfl, WithTop.coe_le_coe]
    have hadd : lexFstAddHom Γ g + toLex ((0 : Γ), (a : ℤ)) = toLex (g, (a : ℤ)) :=
      ofLex.injective (Prod.ext (add_zero g) (zero_add _))
    rw [hadd, show (0 : Γ ×ₗ ℤ) = toLex ((0 : Γ), (0 : ℤ)) from rfl, Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (hlt | ⟨heq, _⟩)
      · exact hlt.le
      · dsimp only at heq
        exact heq.le
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, by omega⟩

@[simp, grind =]
theorem elliottConstTerm_algebraMap (P : (HahnSeries Γ K)[X]) :
    elliottConstTerm Γ K (algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) P) =
      P.eval 0 := by
  ext g
  rw [elliottConstTerm_coeff, elliottLaurentHom_algebraMap,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, eval₂_coeffHahnHom_coeff_nat,
    Polynomial.coeff_zero_eq_eval_zero]

/-- On a strictly proper negative-power Laurent term `p(λ) / λ^k` (`deg p < k`),
`elliottConstTerm` vanishes. -/
theorem elliottConstTerm_div_X_pow_eq_zero {p : (HahnSeries Γ K)[X]} {k : ℕ}
    (hp : p.degree < (k : WithBot ℕ)) :
    elliottConstTerm Γ K
        (algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) p /
          (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ k) = 0 := by
  ext g
  rw [elliottConstTerm_coeff, map_div₀, map_pow, elliottLaurentHom_algebraMap,
    elliottLaurentHom_X, single_lex_pow]
  have hinv : (HahnSeries.single (toLex ((0 : Γ), (k : ℤ))) (1 : K))⁻¹ =
      HahnSeries.single (toLex ((0 : Γ), -(k : ℤ))) (1 : K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single, one_mul, toLex_add_toLex, add_zero, add_neg_cancel,
      ← HahnSeries.C_one]
    rfl
  rw [div_eq_mul_inv, hinv, HahnSeries.coeff_mul_single, mul_one, toLex_sub_toLex, sub_zero,
    sub_neg_eq_add, zero_add, eval₂_coeffHahnHom_coeff_nat,
    Polynomial.coeff_eq_zero_of_degree_lt hp, HahnSeries.coeff_zero]

private lemma coeff_powers_small_neg_or_zero {u : HahnSeries Γ K} {a : ℕ} (ha : 1 ≤ a)
    (hsmall : IsSmallElliottFactor Γ K u a) (g : Γ) {m : ℤ} (hm : m ≤ 0) :
    ((HahnSeries.SummableFamily.powers
        (coeffHahnHom Γ K u * HahnSeries.single (toLex ((0 : Γ), (a : ℤ))) (1 : K))).hsum).coeff
        (toLex (g, m)) =
      if m = 0 ∧ g = 0 then 1 else 0 := by
  set w : HahnSeries (Γ ×ₗ ℤ) K :=
    coeffHahnHom Γ K u * HahnSeries.single (toLex ((0 : Γ), (a : ℤ))) (1 : K)
  have hw_pos : 0 < w.orderTop := by
    have hs := hsmall
    rw [isSmallElliottFactor_def, map_mul, map_pow, elliottLaurentHom_C,
      elliottLaurentHom_X, single_lex_pow] at hs
    exact hs
  rw [HahnSeries.SummableFamily.coeff_hsum]
  have hpow_n : ∀ n : ℕ, w ^ n =
      coeffHahnHom Γ K (u ^ n) *
        HahnSeries.single (toLex ((0 : Γ), (n : ℤ) * (a : ℤ))) (1 : K) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, map_one, one_mul, Nat.cast_zero, zero_mul, ← HahnSeries.C_one]
      rfl
    | succ n ih =>
      calc w ^ (n + 1)
          = w ^ n * w := pow_succ w n
        _ = (coeffHahnHom Γ K (u ^ n) * coeffHahnHom Γ K u) *
              (HahnSeries.single (toLex ((0 : Γ), (n : ℤ) * (a : ℤ))) (1 : K) *
                HahnSeries.single (toLex ((0 : Γ), (a : ℤ))) (1 : K)) := by
              rw [ih]; dsimp only [w]; ring
        _ = _ := by
          rw [← map_mul, ← pow_succ, HahnSeries.single_mul_single, one_mul, toLex_add_toLex,
            add_zero, Nat.cast_succ, add_one_mul]
  have hvanish : ∀ n : ℕ, n ≠ 0 →
      (HahnSeries.SummableFamily.powers w n).coeff (toLex (g, m)) = 0 := by
    intro n hn
    rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hw_pos, hpow_n,
      HahnSeries.coeff_mul_single, mul_one, toLex_sub_toLex, sub_zero]
    refine coeffHahnHom_coeff_ne_zero _ _ ?_
    have hna : 1 ≤ (n : ℤ) * (a : ℤ) := by
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
      nlinarith
    omega
  rw [finsum_eq_single _ 0 (fun n hn ↦ hvanish n hn),
    HahnSeries.SummableFamily.powers_of_orderTop_pos hw_pos, pow_zero,
    HahnSeries.coeff_one]
  by_cases h0 : toLex (g, m) = 0
  · have hgm := Prod.mk.inj (ofLex.injective h0)
    simp [hgm.1, hgm.2]
  · have hnot : ¬ (m = 0 ∧ g = 0) := by
      rintro ⟨rfl, rfl⟩; exact h0 rfl
    simp [h0, hnot]

/-- When `IsSmallElliottFactor Γ K u a` holds (`u λ^a < 1`, `a ≥ 1`), `elliottConstTerm` extracts
`A(0)` from `A(λ) / (1 - u λ^a)`. -/
theorem elliottConstTerm_div_one_sub_of_small (A : (HahnSeries Γ K)[X]) {u : HahnSeries Γ K}
    {a : ℕ} (ha : 1 ≤ a) (hsmall : IsSmallElliottFactor Γ K u a) :
    elliottConstTerm Γ K
        (algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) A /
          (1 - RatFunc.C u * (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ a)) =
      A.eval 0 := by
  set w : HahnSeries (Γ ×ₗ ℤ) K :=
    coeffHahnHom Γ K u * HahnSeries.single (toLex ((0 : Γ), (a : ℤ))) (1 : K)
  have hw_pos : 0 < w.orderTop := by
    have hs := hsmall
    rw [isSmallElliottFactor_def, map_mul, map_pow, elliottLaurentHom_C,
      elliottLaurentHom_X, single_lex_pow] at hs
    exact hs
  have hinv : (1 - w)⁻¹ = (HahnSeries.SummableFamily.powers w).hsum :=
    inv_eq_of_mul_eq_one_right (HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hw_pos)
  ext g
  rw [elliottConstTerm_coeff, map_div₀, elliottLaurentHom_algebraMap, map_sub,
    (elliottLaurentHom Γ K).map_one, map_mul, map_pow, elliottLaurentHom_C, elliottLaurentHom_X,
    single_lex_pow]
  change (Polynomial.eval₂ (coeffHahnHom Γ K)
      (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) A / (1 - w)).coeff
      (toLex (g, (0 : ℤ))) = (A.eval 0).coeff g
  rw [div_eq_mul_inv, hinv, HahnSeries.coeff_mul]
  let pA := Polynomial.eval₂ (coeffHahnHom Γ K)
    (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) A
  let pS := (HahnSeries.SummableFamily.powers w).hsum
  change ∑ ij ∈ Finset.antidiagonal pA.isPWO_support pS.isPWO_support (toLex (g, (0 : ℤ))),
      pA.coeff ij.1 * pS.coeff ij.2 = (A.eval 0).coeff g
  have hkill : ∀ ij ∈ Finset.antidiagonal pA.isPWO_support pS.isPWO_support (toLex (g, (0 : ℤ))),
      ij ≠ (toLex (g, (0 : ℤ)), 0) → pA.coeff ij.1 * pS.coeff ij.2 = 0 := by
    intro ij hij hne
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    obtain ⟨h1, h2, hsum⟩ := hij
    have hm1_nn : 0 ≤ (ofLex ij.1).2 := by
      by_contra hneg
      push Not at hneg
      have heq1 : ij.1 = toLex ((ofLex ij.1).1, (ofLex ij.1).2) := rfl
      rw [heq1] at h1
      exact h1 (eval₂_coeffHahnHom_coeff_neg A (ofLex ij.1).1 hneg)
    have hsum2 : (ofLex ij.1).2 + (ofLex ij.2).2 = 0 := congrArg (fun x ↦ (ofLex x).2) hsum
    have hm2_le : (ofLex ij.2).2 ≤ 0 := by omega
    have heq2 : ij.2 = toLex ((ofLex ij.2).1, (ofLex ij.2).2) := rfl
    have hc2 := coeff_powers_small_neg_or_zero ha hsmall (ofLex ij.2).1 hm2_le
    rw [← heq2] at hc2
    change pS.coeff ij.2 = _ at hc2
    by_cases hcond : (ofLex ij.2).2 = 0 ∧ (ofLex ij.2).1 = 0
    · have hij2_zero : ij.2 = 0 := by
        rw [heq2, hcond.1, hcond.2]; rfl
      have hij1_eq : ij.1 = toLex (g, (0 : ℤ)) := by
        rw [hij2_zero, add_zero] at hsum; exact hsum
      exact absurd (Prod.ext hij1_eq hij2_zero) hne
    · simp only [hcond, ↓reduceIte] at hc2
      exact absurd hc2 h2
  by_cases hmem : (toLex (g, (0 : ℤ)), (0 : Γ ×ₗ ℤ)) ∈
      Finset.antidiagonal pA.isPWO_support pS.isPWO_support (toLex (g, (0 : ℤ)))
  · rw [Finset.sum_eq_single (toLex (g, (0 : ℤ)), 0) (fun ij hij hne ↦ hkill ij hij hne)
      (fun h ↦ absurd hmem h)]
    have hcS := coeff_powers_small_neg_or_zero ha hsmall 0 (le_refl 0)
    change pS.coeff 0 = _ at hcS
    simp only [and_self, ↓reduceIte] at hcS
    rw [hcS, mul_one]
    change (Polynomial.eval₂ (coeffHahnHom Γ K)
      (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) A).coeff (toLex (g, ((0 : ℕ) : ℤ))) = _
    rw [eval₂_coeffHahnHom_coeff_nat, Polynomial.coeff_zero_eq_eval_zero]
  · rw [Finset.sum_eq_zero fun ij hij ↦ hkill ij hij (fun h ↦ hmem (h ▸ hij))]
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, add_zero, and_true] at hmem
    have hcS := coeff_powers_small_neg_or_zero ha hsmall 0 (le_refl 0)
    change pS.coeff 0 = _ at hcS
    simp only [and_self, ↓reduceIte] at hcS
    have hpA0 : pA.coeff (toLex (g, (0 : ℤ))) = 0 := by
      by_contra hne
      exact hmem ⟨hne, by rw [hcS]; exact one_ne_zero⟩
    change (Polynomial.eval₂ (coeffHahnHom Γ K)
      (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) A).coeff
        (toLex (g, ((0 : ℕ) : ℤ))) = 0 at hpA0
    rw [eval₂_coeffHahnHom_coeff_nat, Polynomial.coeff_zero_eq_eval_zero] at hpA0
    exact hpA0.symm

/-- When `¬ IsSmallElliottFactor Γ K u a` holds (`u λ^a > 1`, `a ≥ 1`, `deg A < a`),
`elliottConstTerm` vanishes on `A(λ) / (1 - u λ^a)`. -/
theorem elliottConstTerm_div_one_sub_of_not_small {A : (HahnSeries Γ K)[X]} {u : HahnSeries Γ K}
    {a : ℕ} (ha : 1 ≤ a) (hdeg : A.degree < (a : WithBot ℕ))
    (hlarge : ¬ IsSmallElliottFactor Γ K u a) :
    elliottConstTerm Γ K
        (algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) A /
          (1 - RatFunc.C u * (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ a)) =
      0 := by
  have hu_lt : u.orderTop < 0 := lt_of_not_ge (mt (isSmallElliottFactor_iff ha).mpr hlarge)
  have hu_ne : u ≠ 0 := by
    intro h0; subst h0; simp at hu_lt
  have hu_inv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu_ne
  have hu_inv_pos : 0 < u⁻¹.orderTop := by
    have hmul := HahnSeries.orderTop_mul u u⁻¹
    rw [mul_inv_cancel₀ hu_ne, HahnSeries.orderTop_one] at hmul
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_eq_top.not.mpr hu_ne)
    obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_eq_top.not.mpr hu_inv_ne)
    rw [← hg, ← hh, ← WithTop.coe_add,
      show (0 : WithTop Γ) = ((0 : Γ) : WithTop Γ) from rfl, WithTop.coe_eq_coe] at hmul
    rw [← hg, show (0 : WithTop Γ) = ((0 : Γ) : WithTop Γ) from rfl, WithTop.coe_lt_coe] at hu_lt
    rw [← hh, show (0 : WithTop Γ) = ((0 : Γ) : WithTop Γ) from rfl, WithTop.coe_lt_coe]
    have hg_eq : g = -h := add_eq_zero_iff_eq_neg.mp hmul.symm
    rw [hg_eq, neg_lt_zero] at hu_lt
    exact hu_lt
  set w : HahnSeries (Γ ×ₗ ℤ) K :=
    coeffHahnHom Γ K u * HahnSeries.single (toLex ((0 : Γ), (a : ℤ))) (1 : K)
  set v : HahnSeries (Γ ×ₗ ℤ) K :=
    coeffHahnHom Γ K u⁻¹ * HahnSeries.single (toLex ((0 : Γ), -(a : ℤ))) (1 : K)
  have hwv : w * v = 1 := by
    calc w * v
        = (coeffHahnHom Γ K u * coeffHahnHom Γ K u⁻¹) *
            (HahnSeries.single (toLex ((0 : Γ), (a : ℤ))) (1 : K) *
              HahnSeries.single (toLex ((0 : Γ), -(a : ℤ))) (1 : K)) := by ring
      _ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one, one_mul, HahnSeries.single_mul_single,
          one_mul, toLex_add_toLex, add_zero, add_neg_cancel, ← HahnSeries.C_one]
        rfl
  have hv_pos : 0 < v.orderTop := by
    rw [HahnSeries.orderTop_mul, coeffHahnHom]
    have hemb : (HahnSeries.embDomainRingHom (lexFstAddHom Γ) (lexFstAddHom_injective Γ)
          (lexFstAddHom_le_iff Γ) u⁻¹).orderTop =
        WithTop.map (lexFstAddHom Γ) u⁻¹.orderTop :=
      HahnSeries.orderTop_embDomain
    rw [hemb, HahnSeries.orderTop_single one_ne_zero]
    obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_eq_top.not.mpr hu_inv_ne)
    rw [← hh] at hu_inv_pos ⊢
    rw [show (0 : WithTop Γ) = ((0 : Γ) : WithTop Γ) from rfl, WithTop.coe_lt_coe] at hu_inv_pos
    rw [WithTop.map_coe, ← WithTop.coe_add,
      show (0 : WithTop (Γ ×ₗ ℤ)) = ((0 : Γ ×ₗ ℤ) : WithTop (Γ ×ₗ ℤ)) from rfl,
      WithTop.coe_lt_coe]
    have hadd : lexFstAddHom Γ h + toLex ((0 : Γ), -(a : ℤ)) = toLex (h, -(a : ℤ)) :=
      ofLex.injective (Prod.ext (add_zero h) (zero_add _))
    rw [hadd, show (0 : Γ ×ₗ ℤ) = toLex ((0 : Γ), (0 : ℤ)) from rfl, Prod.Lex.toLex_lt_toLex]
    exact Or.inl hu_inv_pos
  have h1w_inv : (1 - w)⁻¹ = -v * (HahnSeries.SummableFamily.powers v).hsum := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1v := HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hv_pos
    have h1w_mul_negv : (1 - w) * (-v) = 1 - v := by
      calc (1 - w) * (-v) = w * v - v := by ring
        _ = 1 - v := by rw [hwv]
    rw [← mul_assoc, h1w_mul_negv, h1v]
  have hv_pow : ∀ n : ℕ, v ^ n =
      coeffHahnHom Γ K ((u⁻¹) ^ n) *
        HahnSeries.single (toLex ((0 : Γ), -((n : ℤ) * (a : ℤ)))) (1 : K) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, map_one, one_mul, Nat.cast_zero, zero_mul, neg_zero,
        ← HahnSeries.C_one]
      rfl
    | succ n ih =>
      calc v ^ (n + 1)
          = v ^ n * v := pow_succ v n
        _ = (coeffHahnHom Γ K ((u⁻¹) ^ n) * coeffHahnHom Γ K u⁻¹) *
              (HahnSeries.single (toLex ((0 : Γ), -((n : ℤ) * (a : ℤ)))) (1 : K) *
                HahnSeries.single (toLex ((0 : Γ), -(a : ℤ))) (1 : K)) := by
              rw [ih]; dsimp only [v]; ring
        _ = _ := by
          rw [← map_mul, ← pow_succ, HahnSeries.single_mul_single, one_mul, toLex_add_toLex,
            add_zero, Nat.cast_succ]
          rw [show -((n : ℤ) * (a : ℤ)) + -(a : ℤ) = -(((n : ℤ) + 1) * (a : ℤ)) by ring]
  have hneg_supp : ∀ (g' : Γ) {m : ℤ}, -(a : ℤ) < m →
      ((-v * (HahnSeries.SummableFamily.powers v).hsum)).coeff (toLex (g', m)) = 0 := by
    intro g' m hm
    have hpow_vanish : ∀ (g'' : Γ) {m' : ℤ}, 0 < m' →
        ((HahnSeries.SummableFamily.powers v).hsum).coeff (toLex (g'', m')) = 0 := by
      intro g'' m' hm'
      rw [HahnSeries.SummableFamily.coeff_hsum]
      refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
      rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hv_pos, hv_pow,
        HahnSeries.coeff_mul_single, mul_one, toLex_sub_toLex, sub_zero, sub_neg_eq_add]
      refine coeffHahnHom_coeff_ne_zero _ _ ?_
      have hna : 0 ≤ (n : ℤ) * (a : ℤ) := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg a)
      omega
    have hrew : -v * (HahnSeries.SummableFamily.powers v).hsum =
        ((HahnSeries.SummableFamily.powers v).hsum * coeffHahnHom Γ K (-u⁻¹)) *
          HahnSeries.single (toLex ((0 : Γ), -(a : ℤ))) (1 : K) := by
      have hnegv : -v = coeffHahnHom Γ K (-u⁻¹) *
          HahnSeries.single (toLex ((0 : Γ), -(a : ℤ))) (1 : K) := by
        simp [v, map_neg]
      rw [hnegv]; ring
    rw [hrew, HahnSeries.coeff_mul_single, mul_one, toLex_sub_toLex, sub_zero, sub_neg_eq_add,
      HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hpq
    obtain ⟨hp1, hp2, hsum⟩ := hpq
    have hq2 : (ofLex pq.2).2 = 0 := by
      by_contra hne
      have heq2 : pq.2 = toLex ((ofLex pq.2).1, (ofLex pq.2).2) := rfl
      rw [heq2] at hp2
      exact hp2 (coeffHahnHom_coeff_ne_zero (-u⁻¹) (ofLex pq.2).1 hne)
    have hp1_pos : 0 < (ofLex pq.1).2 := by
      have hsum2 : (ofLex pq.1).2 + (ofLex pq.2).2 = m + (a : ℤ) :=
        congrArg (fun x ↦ (ofLex x).2) hsum
      omega
    have heq1 : pq.1 = toLex ((ofLex pq.1).1, (ofLex pq.1).2) := rfl
    exact absurd (by rw [heq1]; exact hpow_vanish (ofLex pq.1).1 hp1_pos) hp1
  ext g
  rw [elliottConstTerm_coeff, map_div₀, elliottLaurentHom_algebraMap, map_sub,
    (elliottLaurentHom Γ K).map_one, map_mul, map_pow, elliottLaurentHom_C, elliottLaurentHom_X,
    single_lex_pow]
  change (Polynomial.eval₂ (coeffHahnHom Γ K)
      (HahnSeries.single (toLex ((0 : Γ), (1 : ℤ))) (1 : K)) A / (1 - w)).coeff
      (toLex (g, (0 : ℤ))) = (0 : HahnSeries Γ K).coeff g
  rw [div_eq_mul_inv, h1w_inv, HahnSeries.coeff_mul, HahnSeries.coeff_zero]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hpq
  obtain ⟨hp1, hp2, hsum⟩ := hpq
  have hm1_nn : 0 ≤ (ofLex pq.1).2 := by
    by_contra hneg
    push Not at hneg
    have heq1' : pq.1 = toLex ((ofLex pq.1).1, (ofLex pq.1).2) := rfl
    rw [heq1'] at hp1
    exact hp1 (eval₂_coeffHahnHom_coeff_neg A (ofLex pq.1).1 hneg)
  have hm1_lt : (ofLex pq.1).2 < (a : ℤ) := by
    by_contra hge
    push Not at hge
    have hm_nat : ((ofLex pq.1).2.toNat : ℤ) = (ofLex pq.1).2 := Int.toNat_of_nonneg hm1_nn
    have heq1 : pq.1 = toLex ((ofLex pq.1).1, ((ofLex pq.1).2.toNat : ℤ)) := by
      rw [hm_nat]; rfl
    rw [heq1, eval₂_coeffHahnHom_coeff_nat] at hp1
    have ha_le : a ≤ (ofLex pq.1).2.toNat := by
      have : (a : ℤ) ≤ ((ofLex pq.1).2.toNat : ℤ) := by rw [hm_nat]; exact hge
      exact_mod_cast this
    have hdeg_le : (a : WithBot ℕ) ≤ ((ofLex pq.1).2.toNat : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr ha_le
    exact hp1 (by
      rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg hdeg_le),
        HahnSeries.coeff_zero])
  have hm2_gt : -(a : ℤ) < (ofLex pq.2).2 := by
    have hsum2 : (ofLex pq.1).2 + (ofLex pq.2).2 = 0 := congrArg (fun x ↦ (ofLex x).2) hsum
    omega
  have heq2 : pq.2 = toLex ((ofLex pq.2).1, (ofLex pq.2).2) := rfl
  exact absurd (by rw [heq2]; exact hneg_supp (ofLex pq.2).1 hm2_gt) hp2

/-- **Proposition 1: Elliott constant-term extraction from a partial
fraction decomposition.** Suppose $E \in \mathrm{RatFunc}(K\llbracket \Gamma \rrbracket)$ has
partial fraction decomposition
$$E(\lambda) = P(\lambda) + \frac{p(\lambda)}{\lambda^k} +
  \sum_{i \in S} \frac{A_i(\lambda)}{1 - u_i \lambda^{a_i}}$$
where $P, p, A_i \in K\llbracket \Gamma \rrbracket[\lambda]$, $\deg p < k$, $a_i \ge 1$, and
$\deg A_i < a_i$ for all $i \in S$. Then the iterated Hahn–Laurent constant term of $E$ equals
$$\mathrm{CT}_\lambda E = P(0) + \sum_{\substack{i \in S \\ u_i \lambda^{a_i} < 1}} A_i(0).$$ -/
theorem elliottConstTerm_eq_eval_zero_add_sum_of_pfd {ι : Type*} (S : Finset ι)
    (P p : (HahnSeries Γ K)[X]) (k : ℕ) (hp : p.degree < (k : WithBot ℕ))
    (u : ι → HahnSeries Γ K) (a : ι → ℕ) (ha : ∀ i ∈ S, 1 ≤ a i)
    (A : ι → (HahnSeries Γ K)[X]) (hA : ∀ i ∈ S, (A i).degree < (a i : WithBot ℕ))
    {E : RatFunc (HahnSeries Γ K)}
    (hE : E = algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) P +
      algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) p /
        (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ k +
      ∑ i ∈ S,
        algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) (A i) /
          (1 - RatFunc.C (u i) * (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ a i)) :
    elliottConstTerm Γ K E =
      P.eval 0 + ∑ i ∈ smallElliottFactors Γ K S u a, (A i).eval 0 := by
  classical
  rw [hE, map_add, map_add, elliottConstTerm_algebraMap, elliottConstTerm_div_X_pow_eq_zero hp,
    add_zero, map_sum]
  congr 1
  have hterm : ∀ i ∈ S,
      elliottConstTerm Γ K
        (algebraMap (HahnSeries Γ K)[X] (RatFunc (HahnSeries Γ K)) (A i) /
          (1 - RatFunc.C (u i) * (RatFunc.X : RatFunc (HahnSeries Γ K)) ^ a i)) =
      if IsSmallElliottFactor Γ K (u i) (a i) then (A i).eval 0 else 0 := by
    intro i hi
    split_ifs with hsmall
    · exact elliottConstTerm_div_one_sub_of_small (A i) (ha i hi) hsmall
    · exact elliottConstTerm_div_one_sub_of_not_small (ha i hi) (hA i hi) hsmall
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp [mem_smallElliottFactors_iff]

/-- Concrete mixed-factor sanity check over $\mathbb{Q}\llbracket \mathbb{Z} \rrbracket$: for
$u_0 = t^1$ ($u_0 \lambda < 1$, small) and $u_1 = t^{-1}$ ($u_1 \lambda > 1$, large), the Elliott
constant term of $\frac{3}{1 - t \lambda} + \frac{5}{1 - t^{-1} \lambda}$ keeps the small-factor
residue $3$ and drops the large-factor residue $5$. -/
theorem elliottConstTerm_mixed_rat_example :
    let u : Fin 2 → HahnSeries ℤ ℚ := ![HahnSeries.single 1 1, HahnSeries.single (-1) 1]
    let A : Fin 2 → (HahnSeries ℤ ℚ)[X] := ![Polynomial.C 3, Polynomial.C 5]
    IsSmallElliottFactor ℤ ℚ (u 0) 1 ∧
      ¬ IsSmallElliottFactor ℤ ℚ (u 1) 1 ∧
      elliottConstTerm ℤ ℚ
        (∑ i : Fin 2,
          algebraMap (HahnSeries ℤ ℚ)[X] (RatFunc (HahnSeries ℤ ℚ)) (A i) /
            (1 - RatFunc.C (u i) * (RatFunc.X : RatFunc (HahnSeries ℤ ℚ)) ^ 1)) = 3 := by
  intro u A
  have hsmall0 : IsSmallElliottFactor ℤ ℚ (u 0) 1 := by
    rw [isSmallElliottFactor_iff (le_refl 1)]
    have hord : (u 0).orderTop = ((1 : ℤ) : WithTop ℤ) := HahnSeries.orderTop_single one_ne_zero
    rw [hord, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
    omega
  have hlarge1 : ¬ IsSmallElliottFactor ℤ ℚ (u 1) 1 := by
    rw [isSmallElliottFactor_iff (le_refl 1)]
    have hord : (u 1).orderTop = ((-1 : ℤ) : WithTop ℤ) := HahnSeries.orderTop_single one_ne_zero
    rw [hord, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
    omega
  refine ⟨hsmall0, hlarge1, ?_⟩
  have hpfd := elliottConstTerm_eq_eval_zero_add_sum_of_pfd (Γ := ℤ) (K := ℚ)
    Finset.univ 0 0 1 (by simp) u (fun _ ↦ 1) (fun _ _ ↦ le_refl 1) A
    (fun i _ ↦ by
      fin_cases i <;>
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one))
    (E := ∑ i : Fin 2,
      algebraMap (HahnSeries ℤ ℚ)[X] (RatFunc (HahnSeries ℤ ℚ)) (A i) /
        (1 - RatFunc.C (u i) * (RatFunc.X : RatFunc (HahnSeries ℤ ℚ)) ^ 1))
    (by simp)
  rw [hpfd, Polynomial.eval_zero, zero_add]
  have hfilt : smallElliottFactors ℤ ℚ (Finset.univ : Finset (Fin 2)) u (fun _ ↦ 1) = {0} := by
    ext i
    rw [mem_smallElliottFactors_iff]
    fin_cases i
    · exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ ⟨Finset.mem_univ 0, hsmall0⟩⟩
    · exact ⟨fun h ↦ absurd h.2 hlarge1, fun h ↦ absurd (Finset.mem_singleton.mp h) (by decide)⟩
  rw [hfilt, Finset.sum_singleton]
  simp [A]

end ElliottIteratedConstTerm

end Papers.arxiv_2303_01185

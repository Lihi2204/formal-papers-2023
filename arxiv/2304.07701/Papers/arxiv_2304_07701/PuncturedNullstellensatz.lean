module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2304_07701.MezeiNullstellensatz

import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Punctured Combinatorial Nullstellensatz (`arXiv:2304.07701`, Section 5.3)

This module formalizes the punctured power-product ideal machinery (`Proposition 5.2`, equations
`(5.10)–(5.13)`), the commutative-ring multiset punctured Nullstellensatz (`Theorem 5.3`, equation
`(5.14)`), and the ideal intersection identity (`Corollary 5.1`) from Section 5.3 of Yang Xu,
Haibin Kan, and Guangyue Han, *A Gröbner Basis Approach to Combinatorial Nullstellensatz*, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07701.puncturedFamily`: the `m`-th punctured polynomial tuple replacing
  `g m` with `monicQuot (g m) (h m)`.
* `Papers.arxiv_2304_07701.partialSubst`: partial specialization leaving variable `X m`
  indeterminate and evaluating `X k` at `u k` for `k ≠ m`.
* `Papers.arxiv_2304_07701.mem_iInf_punctured_of_sub_mem`,
  `Papers.arxiv_2304_07701.prod_monicQuot_dvd_of_mem_iInf_punctured`,
  `Papers.arxiv_2304_07701.monicQuot_pow_dvd_partialSubst`,
  `Papers.arxiv_2304_07701.degree_bound_of_mem_iInf_punctured`,
  `Papers.arxiv_2304_07701.orderDeg_bound_of_mem_iInf_punctured`: `Proposition 5.2 (1)–(3)`.
* `Papers.arxiv_2304_07701.monicQuot_multisetProd`,
  `Papers.arxiv_2304_07701.totalDegree_sdiff_multisetProd`,
  `Papers.arxiv_2304_07701.powerProductIdeal_puncturedFamily_multiset_eq`: multiset quotient
  identities for equation `(5.14)`.
* `Papers.arxiv_2304_07701.mem_iInf_punctured_multiset_iff`,
  `Papers.arxiv_2304_07701.mem_iInf_update_sdiff_multiset_iff`: `Theorem 5.3 (1)`.
* `Papers.arxiv_2304_07701.existsUnique_remainder_punctured_multiset`,
  `Papers.arxiv_2304_07701.degree_bound_punctured_multiset`,
  `Papers.arxiv_2304_07701.orderDeg_bound_punctured_multiset`: `Theorem 5.3 (2)`.
* `Papers.arxiv_2304_07701.iInf_punctured_inf_powerProductIdeal_eq`: `Corollary 5.1`.

## Source correspondence

Corresponds to Section 5.3 (Proposition 5.2, Theorem 5.3, Corollary 5.1, Remark 5.3, lines
706–793) of `main.tex` (`arXiv:2304.07701`).

## Formalization Notes

None. Remainder exponent inequalities `β_s ≤ deg(g_s) α_s - 1` and Taylor-order bounds
`∑ ⌊β_i / ψ_i(a_i)⌋ ≤ t - 1` are stated over `ℤ` so `t = 0` and `α_s = 0` behave without
truncated natural-number subtraction.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise nonZeroDivisors

/-! ### Punctured polynomial tuples and partial specialization -/

section PuncturedHelpers

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The `m`-th punctured polynomial tuple `(g 0, ..., monicQuot (g m) (h m), ..., g (n - 1))`
obtained by replacing the `m`-th coordinate of `g` with `monicQuot (g m) (h m)`. -/
noncomputable def puncturedFamily (g h : Fin n → MvPolynomial (Fin n) R) (m : Fin n) :
    Fin n → MvPolynomial (Fin n) R :=
  Function.update g m (monicQuot (g m) (h m))

/-- Definitional unfolding of `puncturedFamily`. -/
theorem puncturedFamily_def (g h : Fin n → MvPolynomial (Fin n) R) (m : Fin n) :
    puncturedFamily g h m = Function.update g m (monicQuot (g m) (h m)) := by
  rw [puncturedFamily]

/-- Coordinate evaluation of `puncturedFamily`. -/
theorem puncturedFamily_apply (g h : Fin n → MvPolynomial (Fin n) R) (m k : Fin n) :
    puncturedFamily g h m k = if k = m then monicQuot (g m) (h m) else g k := by
  rw [puncturedFamily_def, Function.update_apply]

@[simp, grind =]
theorem puncturedFamily_self (g h : Fin n → MvPolynomial (Fin n) R) (m : Fin n) :
    puncturedFamily g h m m = monicQuot (g m) (h m) := by
  rw [puncturedFamily_def, Function.update_self]

/-- Off-diagonal coordinates of `puncturedFamily g h m` coincide with `g`. -/
theorem puncturedFamily_of_ne (g h : Fin n → MvPolynomial (Fin n) R) {m k : Fin n}
    (hkm : k ≠ m) : puncturedFamily g h m k = g k := by
  rw [puncturedFamily_def, Function.update_of_ne hkm]

/-- Every entry of `puncturedFamily g h m` is dominant-monic when `g k` and `h k` are
dominant-monic with `h k ∣ g k`. -/
theorem isDomMonic_puncturedFamily {g h : Fin n → MvPolynomial (Fin n) R}
    (hg : ∀ k, IsDomMonic (g k)) (hh : ∀ k, IsDomMonic (h k)) (hdvd : ∀ k, h k ∣ g k)
    (m k : Fin n) : IsDomMonic (puncturedFamily g h m k) := by
  by_cases hkm : k = m
  · subst hkm
    rw [puncturedFamily_self]
    exact isDomMonic_monicQuot (hg k) (hh k) (hdvd k)
  · rw [puncturedFamily_of_ne g h hkm]
    exact hg k

/-- Every entry `puncturedFamily g h m k` only involves variable `k` when `g` and `h` are
coordinatewise univariate with `IsDomMonic (h k)` and `h k ∣ g k`. -/
theorem vars_puncturedFamily_subset {g h : Fin n → MvPolynomial (Fin n) R}
    (hh : ∀ k, IsDomMonic (h k)) (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k})
    (hhv : ∀ k, ((h k).vars : Set (Fin n)) ⊆ {k}) (hdvd : ∀ k, h k ∣ g k) (m k : Fin n) :
    ((puncturedFamily g h m k).vars : Set (Fin n)) ⊆ {k} := by
  by_cases hkm : k = m
  · subst hkm
    rw [puncturedFamily_self]
    exact vars_monicQuot_subset (hh k) (hdvd k) (hgv k) (hhv k)
  · rw [puncturedFamily_of_ne g h hkm]
    exact hgv k

/-- Coordinatewise divisibility `puncturedFamily g h m k ∣ g k` when `h k ∣ g k`. -/
theorem puncturedFamily_dvd {g h : Fin n → MvPolynomial (Fin n) R}
    (hdvd : ∀ k, h k ∣ g k) (m k : Fin n) :
    puncturedFamily g h m k ∣ g k := by
  by_cases hkm : k = m
  · subst hkm
    rw [puncturedFamily_self]
    exact ⟨h k, (monicQuot_mul (hdvd k)).symm⟩
  · rw [puncturedFamily_of_ne g h hkm]

/-- Partial specialization `φ(u 0, ..., X m, ..., u (n - 1))`, keeping `X m` indeterminate and
specializing `X k` to `C (u k)` for all `k ≠ m`. -/
noncomputable def partialSubst (u : Fin n → R) (m : Fin n) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun k ↦ if k = m then X m else C (u k)

/-- Definitional unfolding of `partialSubst`. -/
theorem partialSubst_def (u : Fin n → R) (m : Fin n) :
    partialSubst u m = aeval fun k ↦ if k = m then X m else C (u k) := by
  rw [partialSubst]

/-- Application formula for `partialSubst`. -/
theorem partialSubst_apply (u : Fin n → R) (m : Fin n) (p : MvPolynomial (Fin n) R) :
    partialSubst u m p = aeval (fun k ↦ if k = m then X m else C (u k)) p := by
  rw [partialSubst_def]

@[simp, grind =]
theorem partialSubst_X_self (u : Fin n → R) (m : Fin n) :
    partialSubst u m (X m) = X m := by
  rw [partialSubst_apply, aeval_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluating `partialSubst u m` on `X k` with `k ≠ m` yields the constant `C (u k)`. -/
theorem partialSubst_X_of_ne (u : Fin n → R) {m k : Fin n} (hkm : k ≠ m) :
    partialSubst u m (X k) = C (u k) := by
  rw [partialSubst_apply, aeval_X, ite_eq_right_iff.mpr fun h ↦ absurd h hkm]

/-- Full evaluation at `u` after `partialSubst u m` coincides with `eval u`. -/
@[simp, grind =]
theorem eval_partialSubst (u : Fin n → R) (m : Fin n) (p : MvPolynomial (Fin n) R) :
    eval u (partialSubst u m p) = eval u p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    by_cases hkm : k = m
    · subst hkm
      simp [map_mul, hp]
    · simp [map_mul, partialSubst_X_of_ne u hkm, hp]

private lemma aeval_congr_of_vars {A : Type*} [CommSemiring A] [Algebra R A]
    {f₁ f₂ : Fin n → A} {p : MvPolynomial (Fin n) R}
    (h : ∀ j ∈ p.vars, f₁ j = f₂ j) :
    aeval f₁ p = aeval f₂ p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hmon : monomial d (p.coeff d) = C (p.coeff d) * ∏ j : Fin n, X j ^ d j := by
    rw [← monomial_one_eq_prod_X_pow, C_mul_monomial, mul_one]
  rw [hmon]
  simp only [map_mul, aeval_C, map_prod, map_pow, aeval_X]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hdj : d j = 0
  · simp [hdj]
  · rw [h j ((mem_vars_iff_mem_support j).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdj⟩)]

/-- If `p` only involves a variable `k ≠ m`, then `partialSubst u m p = C (eval u p)`. -/
theorem partialSubst_eq_C_eval_of_vars_subset_ne (u : Fin n → R) {m k : Fin n}
    (hkm : k ≠ m) {p : MvPolynomial (Fin n) R} (hpv : (p.vars : Set (Fin n)) ⊆ {k}) :
    partialSubst u m p = C (eval u p) := by
  have haeval_C : ∀ q : MvPolynomial (Fin n) R,
      aeval (fun j : Fin n ↦ (C (u j) : MvPolynomial (Fin n) R)) q = C (eval u q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ j h₁ => simp [map_mul, h₁]
  rw [partialSubst_apply]
  have hcongr : aeval (fun j ↦ if j = m then X m else C (u j)) p =
      aeval (fun j : Fin n ↦ (C (u j) : MvPolynomial (Fin n) R)) p := by
    refine aeval_congr_of_vars fun j hj ↦ ?_
    have hjk : j = k := Set.mem_singleton_iff.mp (hpv hj)
    subst hjk
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hkm
  rw [hcongr, haeval_C]

/-- If `p` only involves variable `m`, then `partialSubst u m p = p`. -/
theorem partialSubst_eq_self_of_vars_subset_eq (u : Fin n → R) (m : Fin n)
    {p : MvPolynomial (Fin n) R} (hpv : (p.vars : Set (Fin n)) ⊆ {m}) :
    partialSubst u m p = p := by
  rw [partialSubst_apply]
  have hcongr : aeval (fun j ↦ if j = m then X m else C (u j)) p =
      aeval (X : Fin n → MvPolynomial (Fin n) R) p := by
    refine aeval_congr_of_vars fun j hj ↦ ?_
    have hjm : j = m := Set.mem_singleton_iff.mp (hpv hj)
    subst hjm
    simp
  rw [hcongr, aeval_X_left_apply]

/-- `partialSubst u m` does not increase `orderDeg`. -/
theorem orderDeg_partialSubst_le (u : Fin n → R) (m : Fin n) (p : MvPolynomial (Fin n) R) :
    orderDeg (partialSubst u m p) ≤ orderDeg p := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · simp [Subsingleton.elim (partialSubst u m p) 0]
  conv_lhs => rw [p.as_sum, map_sum]
  refine (orderDeg_sum_le p.support _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hmon : monomial d (p.coeff d) = C (p.coeff d) * ∏ k : Fin n, X k ^ d k := by
    rw [← monomial_one_eq_prod_X_pow, C_mul_monomial, mul_one]
  rw [hmon, map_mul, map_prod]
  have hC : orderDeg (partialSubst u m (C (p.coeff d))) ≤ ((0 : ℕ) : WithBot ℕ) := by
    rw [orderDeg_le_coe_iff, partialSubst_apply, aeval_C, algebraMap_eq, totalDegree_C]
  have hprod : orderDeg (∏ k : Fin n, partialSubst u m (X k ^ d k)) ≤
      ((∑ k : Fin n, d k : ℕ) : WithBot ℕ) := by
    rw [Nat.cast_sum]
    refine (orderDeg_prod_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [map_pow, orderDeg_le_coe_iff]
    by_cases hkm : k = m
    · subst hkm
      rw [partialSubst_X_self]
      exact (totalDegree_pow (X k) (d k)).trans_eq (by rw [totalDegree_X, mul_one])
    · rw [partialSubst_X_of_ne u hkm, ← map_pow C, totalDegree_C]
      exact Nat.zero_le _
  have hd_sum : (∑ k : Fin n, d k) = d.sum fun _ e ↦ e :=
    (Finsupp.sum_of_support_subset d (Finset.subset_univ _) (fun _ e ↦ e) fun _ _ ↦ rfl).symm
  have hterm : orderDeg (partialSubst u m (C (p.coeff d)) *
      ∏ k : Fin n, partialSubst u m (X k ^ d k)) ≤
      ((d.sum fun _ e ↦ e : ℕ) : WithBot ℕ) := by
    refine (orderDeg_mul_le _ _).trans ?_
    exact (add_le_add hC hprod).trans_eq (by rw [Nat.cast_zero, zero_add, hd_sum])
  exact hterm.trans (le_orderDeg_of_mem_support hd)

/-- `partialSubst u m` does not increase `totalDegree`. -/
theorem totalDegree_partialSubst_le (u : Fin n → R) (m : Fin n) (p : MvPolynomial (Fin n) R) :
    (partialSubst u m p).totalDegree ≤ p.totalDegree := by
  rw [← orderDeg_le_coe_iff]
  refine (orderDeg_partialSubst_le u m p).trans ?_
  rw [orderDeg_le_coe_iff]

end PuncturedHelpers

/-! ### Proposition 5.2: Divisibility and degree bounds for punctured ideals -/

section Proposition52

variable {n : ℕ} {R : Type*} [CommRing R]

/-- If `h k ∣ g k` for all `k`, `f` belongs to the intersection of punctured power-product
ideals `⨅ m, powerProductIdeal (puncturedFamily g h m) t`, and `f - ψ ∈ powerProductIdeal g t`,
then `ψ` also belongs to `⨅ m, powerProductIdeal (puncturedFamily g h m) t`. -/
theorem mem_iInf_punctured_of_sub_mem {g h : Fin n → MvPolynomial (Fin n) R}
    (hdvd : ∀ k, h k ∣ g k) {t : ℕ} {f ψ : MvPolynomial (Fin n) R}
    (hf : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t)
    (hdiff : f - ψ ∈ powerProductIdeal g t) :
    ψ ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t := by
  rw [Ideal.mem_iInf] at hf ⊢
  intro m
  have hsub_mem : f - ψ ∈ powerProductIdeal (puncturedFamily g h m) t :=
    powerProductIdeal_mono_of_dvd (puncturedFamily_dvd hdvd m) t hdiff
  have heq : ψ = f - (f - ψ) := by ring
  rw [heq]
  exact (powerProductIdeal (puncturedFamily g h m) t).sub_mem (hf m) hsub_mem

private lemma totalDegree_pow_of_isDomMonic [Nontrivial R] {q : MvPolynomial (Fin n) R}
    (hq : IsDomMonic q) (k : ℕ) :
    (q ^ k).totalDegree = k * q.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : IsDomMonic (q ^ k) := isDomMonic_pow hq k
    have hord := hq.orderDeg_mul (f := q ^ k)
    rw [orderDeg_eq_coe (hq.mul_ne_zero hpow.ne_zero), orderDeg_eq_coe hpow.ne_zero,
      orderDeg_eq_coe hq.ne_zero, ← Nat.cast_add, Nat.cast_inj] at hord
    rw [pow_succ, hord, ih, Nat.succ_mul]

private lemma totalDegree_prod_of_isDomMonic [Nontrivial R] {ι : Type*} (s : Finset ι)
    (q : ι → MvPolynomial (Fin n) R) (hq : ∀ i ∈ s, IsDomMonic (q i)) :
    (∏ i ∈ s, q i).totalDegree = ∑ i ∈ s, (q i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : IsDomMonic (q a) := hq a (Finset.mem_insert_self a s)
    have hs : IsDomMonic (∏ i ∈ s, q i) :=
      isDomMonic_prod s q fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hord := hs.orderDeg_mul (f := q a)
    rw [orderDeg_eq_coe (hs.mul_ne_zero ha.ne_zero), orderDeg_eq_coe ha.ne_zero,
      orderDeg_eq_coe hs.ne_zero, ← Nat.cast_add, Nat.cast_inj] at hord
    rw [Finset.prod_insert has, Finset.sum_insert has, hord,
      ih fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)]

private lemma eval_eq_zero_of_mem_powerProductIdeal {g : Fin n → MvPolynomial (Fin n) R}
    {t : ℕ} (ht : 0 < t) {u : Fin n → R} (hu : ∀ k, (g k).eval u = 0)
    {q : MvPolynomial (Fin n) R} (hq : q ∈ powerProductIdeal g t) :
    q.eval u = 0 := by
  have hle : powerProductIdeal g t ≤ RingHom.ker (eval u) := by
    rw [powerProductIdeal_def, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, eval_prod]
    have hex : ∃ s : Fin n, 1 ≤ α s := by
      by_contra! h0
      have hzero : ∀ i : Fin n, α i = 0 := fun i ↦ Nat.lt_one_iff.mp (h0 i)
      simp [hzero] at hα
      omega
    obtain ⟨s, hs⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [eval_pow, hu s, zero_pow (by omega)]
  exact RingHom.mem_ker.mp (hle hq)

private lemma ne_zero_of_sub_mem_powerProductIdeal {g : Fin n → MvPolynomial (Fin n) R}
    {t : ℕ} (ht : 0 < t) {u : Fin n → R} (hu : ∀ k, (g k).eval u = 0)
    {f ψ : MvPolynomial (Fin n) R} (hdiff : f - ψ ∈ powerProductIdeal g t)
    (hfu : f.eval u ≠ 0) :
    ψ.eval u ≠ 0 ∧ ψ ≠ 0 ∧ f ≠ 0 := by
  have hsub_eval : (f - ψ).eval u = 0 := eval_eq_zero_of_mem_powerProductIdeal ht hu hdiff
  rw [map_sub, sub_eq_zero] at hsub_eval
  have hψu : ψ.eval u ≠ 0 := hsub_eval ▸ hfu
  exact ⟨hψu, fun h0 ↦ hψu (by simp [h0]), fun h0 ↦ hfu (by simp [h0])⟩

variable [NeZero n]

private lemma exists_powerProductIdeal_decomp
    {ζ : Fin n → MvPolynomial (Fin n) R} (hζ : ∀ k, IsDomMonic (ζ k))
    (hζv : ∀ k, ((ζ k).vars : Set (Fin n)) ⊆ {k}) {t : ℕ}
    [Fintype {α : Fin n →₀ ℕ // (∑ i, α i) = t}]
    {ψ : MvPolynomial (Fin n) R} (hψ : ψ ∈ powerProductIdeal ζ t) :
    ∃ p : {α : Fin n →₀ ℕ // (∑ i, α i) = t} → MvPolynomial (Fin n) R,
      ψ = ∑ α, p α * ∏ k, ζ k ^ (α.1 k) ∧
      ∀ α, ((p α).support : Set (Fin n →₀ ℕ)) +
        ((∏ k, ζ k ^ (α.1 k)).support : Set (Fin n →₀ ℕ)) ⊆
        (lowerClosure (ψ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
  have hgb := isDomGrobnerBasis_powerProductIdeal hζ hζv t
  exact (isDomGrobnerBasis_iff_forall_mem_ideal_support_subset
    (isDomGrobnerBasis_iff.mp hgb).1 (isDomGrobnerBasis_iff.mp hgb).2.1).mp hgb ψ hψ

/-- If `f` lies in the intersection of punctured power-product ideals and `ψ` is the normal-form
remainder of `f` modulo `powerProductIdeal g t`, then `(∏ k, monicQuot (g k) (h k)) ∣ ψ`. -/
theorem prod_monicQuot_dvd_of_mem_iInf_punctured {g h : Fin n → MvPolynomial (Fin n) R}
    (hg : ∀ k, IsDomMonic (g k)) (hh : ∀ k, IsDomMonic (h k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k})
    (hhv : ∀ k, ((h k).vars : Set (Fin n)) ⊆ {k})
    (hdvd : ∀ k, h k ∣ g k) {t : ℕ} {f ψ : MvPolynomial (Fin n) R}
    (hf : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t)
    (hdiff : f - ψ ∈ powerProductIdeal g t)
    (hrem : ∀ β ∈ ψ.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1) :
    (∏ k : Fin n, monicQuot (g k) (h k)) ∣ ψ := by
  classical
  let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
  have : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
  let _ := Fintype.ofFinite Λ
  have hψ_mem := mem_iInf_punctured_of_sub_mem hdvd hf hdiff
  refine prod_dvd_of_forall_dvd (fun k ↦ isDomMonic_monicQuot (hg k) (hh k) (hdvd k))
    (fun k ↦ vars_monicQuot_subset (hh k) (hdvd k) (hgv k) (hhv k)) fun m ↦ ?_
  let ζ := puncturedFamily g h m
  have hζ : ∀ k, IsDomMonic (ζ k) := isDomMonic_puncturedFamily hg hh hdvd m
  have hζv : ∀ k, ((ζ k).vars : Set (Fin n)) ⊆ {k} :=
    vars_puncturedFamily_subset hh hgv hhv hdvd m
  obtain ⟨p, hψ_eq, hpsupp⟩ :=
    exists_powerProductIdeal_decomp hζ hζv (Ideal.mem_iInf.mp hψ_mem m)
  rw [hψ_eq]
  refine Finset.dvd_sum fun α _ ↦ ?_
  by_cases hp0 : p α = 0
  · simp [hp0]
  obtain ⟨γ, hγ⟩ := support_nonempty.mpr hp0
  have hGdom : IsDomMonic (∏ k, ζ k ^ (α.1 k)) := isDomMonic_prod_pow_of_neZero hζ α.1
  have hlc := hpsupp α (Set.add_mem_add hγ (domLeadingExp_mem_support hGdom))
  rw [SetLike.mem_coe, mem_lowerClosure] at hlc
  obtain ⟨β, hβ, hleβ⟩ := hlc
  obtain ⟨s, hs⟩ := hrem β hβ α.1 α.2
  have hdom_le : (ζ s).totalDegree * α.1 s ≤ β s := by
    have hles := hleβ s
    change γ s + domLeadingExp (∏ k, ζ k ^ (α.1 k)) s ≤ β s at hles
    rw [domLeadingExp_prod_pow_apply_of_neZero hζ hζv] at hles
    omega
  have hsm : s = m := by
    by_contra hne
    have hζg : ζ s = g s := puncturedFamily_of_ne g h hne
    rw [hζg] at hdom_le
    omega
  subst hsm
  have hαm : 1 ≤ α.1 s := by
    by_contra h0
    have hα0 : α.1 s = 0 := by omega
    simp [hα0] at hs
    omega
  have hdvd_pow : monicQuot (g s) (h s) ∣ ζ s ^ (α.1 s) := by
    have hζs : ζ s = monicQuot (g s) (h s) := puncturedFamily_self g h s
    rw [hζs]
    exact dvd_pow_self _ (by omega)
  exact dvd_mul_of_dvd_right
    (dvd_trans hdvd_pow (Finset.dvd_prod_of_mem (fun k ↦ ζ k ^ (α.1 k)) (Finset.mem_univ s)))
    (p α)

/-- Divisibility under partial specialization: if `0 < t`, `ψ = φ * ∏ k, monicQuot (g k) (h k)`,
and `(g k).eval u = 0` for all `k`, then `monicQuot (g m) (h m) ^ (t - 1)` divides
`C (∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u) * partialSubst u m φ`. -/
theorem monicQuot_pow_dvd_partialSubst {g h : Fin n → MvPolynomial (Fin n) R}
    (hg : ∀ k, IsDomMonic (g k)) (hh : ∀ k, IsDomMonic (h k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k})
    (hhv : ∀ k, ((h k).vars : Set (Fin n)) ⊆ {k})
    (hdvd : ∀ k, h k ∣ g k) {t : ℕ} (ht : 0 < t) {f ψ φ : MvPolynomial (Fin n) R}
    (hf : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t)
    (hdiff : f - ψ ∈ powerProductIdeal g t)
    (hψφ : ψ = φ * ∏ k : Fin n, monicQuot (g k) (h k))
    {u : Fin n → R} (hu : ∀ k, (g k).eval u = 0) (m : Fin n) :
    monicQuot (g m) (h m) ^ (t - 1) ∣
      C (∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u) * partialSubst u m φ := by
  classical
  let Λ := {α : Fin n →₀ ℕ // (∑ i, α i) = t}
  have : Finite Λ := (finite_setOf_sum_eq n t).to_subtype
  let _ := Fintype.ofFinite Λ
  let ζ := puncturedFamily g h m
  have hζ : ∀ k, IsDomMonic (ζ k) := isDomMonic_puncturedFamily hg hh hdvd m
  have hζv : ∀ k, ((ζ k).vars : Set (Fin n)) ⊆ {k} :=
    vars_puncturedFamily_subset hh hgv hhv hdvd m
  have hqv : ∀ k, ((monicQuot (g k) (h k)).vars : Set (Fin n)) ⊆ {k} :=
    fun k ↦ vars_monicQuot_subset (hh k) (hdvd k) (hgv k) (hhv k)
  have hψ_mem := Ideal.mem_iInf.mp (mem_iInf_punctured_of_sub_mem hdvd hf hdiff) m
  obtain ⟨p, hψ_eq, -⟩ := exists_powerProductIdeal_decomp hζ hζv hψ_mem
  let β₀ : Λ := ⟨Finsupp.single m t, by
    rw [Finset.sum_eq_single m (fun i _ him ↦ Finsupp.single_eq_of_ne him)
      (fun hm ↦ absurd (Finset.mem_univ m) hm), Finsupp.single_eq_same]⟩
  have hLHS : partialSubst u m ψ =
      partialSubst u m (p β₀) * monicQuot (g m) (h m) ^ t := by
    rw [hψ_eq, map_sum]
    rw [Finset.sum_eq_single β₀]
    · rw [map_mul, map_prod]
      congr 1
      rw [Finset.prod_eq_single m]
      · simp only [β₀, Finsupp.single_eq_same, map_pow, ζ, puncturedFamily_self,
          partialSubst_eq_self_of_vars_subset_eq u m (hqv m)]
      · intro k _ hkm
        simp [β₀, Finsupp.single_eq_of_ne hkm]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    · intro α _ hαβ
      have hex : ∃ s : Fin n, s ≠ m ∧ 1 ≤ α.1 s := by
        by_contra! hall
        apply hαβ
        ext i
        by_cases him : i = m
        · subst him
          have hsum := α.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum
          have herase : ∑ j ∈ Finset.univ.erase i, α.1 j = 0 :=
            Finset.sum_eq_zero fun j hj ↦
              Nat.lt_one_iff.mp (hall j (Finset.mem_erase.mp hj).1)
          rw [herase, add_zero] at hsum
          simp [β₀, hsum]
        · simp [β₀, Finsupp.single_eq_of_ne him, Nat.lt_one_iff.mp (hall i him)]
      obtain ⟨s, hsm, hs1⟩ := hex
      rw [map_mul, map_prod]
      have hprod0 : (∏ x : Fin n, partialSubst u m (ζ x ^ α.1 x)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        rw [map_pow, show ζ s = g s from puncturedFamily_of_ne g h hsm,
          partialSubst_eq_C_eval_of_vars_subset_ne u hsm (hgv s), hu s, map_zero,
          zero_pow (by omega)]
      rw [hprod0, mul_zero]
    · intro hβ
      exact absurd (Finset.mem_univ β₀) hβ
  have hRHS : partialSubst u m ψ =
      C (∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u) *
        partialSubst u m φ * monicQuot (g m) (h m) := by
    rw [hψφ, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      partialSubst_eq_self_of_vars_subset_eq u m (hqv m)]
    have herase : (∏ k ∈ Finset.univ.erase m, partialSubst u m (monicQuot (g k) (h k))) =
        C (∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      exact partialSubst_eq_C_eval_of_vars_subset_ne u (Finset.mem_erase.mp hk).1 (hqv k)
    rw [herase]
    ring
  have hqm : IsDomMonic (monicQuot (g m) (h m)) := isDomMonic_monicQuot (hg m) (hh m) (hdvd m)
  have ht_eq : monicQuot (g m) (h m) ^ t =
      monicQuot (g m) (h m) ^ (t - 1) * monicQuot (g m) (h m) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  have hmul_eq :
      (C (∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u) * partialSubst u m φ) *
        monicQuot (g m) (h m) =
      (monicQuot (g m) (h m) ^ (t - 1) * partialSubst u m (p β₀)) *
        monicQuot (g m) (h m) := by
    calc
      (C (∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u) * partialSubst u m φ) *
          monicQuot (g m) (h m)
          = partialSubst u m ψ := hRHS.symm
      _ = partialSubst u m (p β₀) * monicQuot (g m) (h m) ^ t := hLHS
      _ = (monicQuot (g m) (h m) ^ (t - 1) * partialSubst u m (p β₀)) *
            monicQuot (g m) (h m) := by rw [ht_eq]; ring
  exact ⟨partialSubst u m (p β₀), hqm.mul_right_cancel hmul_eq⟩

/-- Lower and upper `totalDegree` bounds for the normal-form remainder `ψ` when `0 < t`,
`(g k).eval u = 0`, `f.eval u ≠ 0`, and each `(monicQuot (g k) (h k)).eval u` is a
non-zero-divisor. -/
theorem degree_bound_of_mem_iInf_punctured {g h : Fin n → MvPolynomial (Fin n) R}
    (hg : ∀ k, IsDomMonic (g k)) (hh : ∀ k, IsDomMonic (h k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k})
    (hhv : ∀ k, ((h k).vars : Set (Fin n)) ⊆ {k})
    (hdvd : ∀ k, h k ∣ g k) {t : ℕ} (ht : 0 < t) {f ψ : MvPolynomial (Fin n) R}
    (hf : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t)
    (hdiff : f - ψ ∈ powerProductIdeal g t)
    (hrem : ∀ β ∈ ψ.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1)
    {u : Fin n → R} (hu : ∀ k, (g k).eval u = 0) (hfu : f.eval u ≠ 0)
    (hnzd : ∀ k, (monicQuot (g k) (h k)).eval u ∈ R⁰) (m : Fin n) :
    (t - 1) * (monicQuot (g m) (h m)).totalDegree +
      (∑ k : Fin n, (monicQuot (g k) (h k)).totalDegree) ≤ ψ.totalDegree ∧
      ψ.totalDegree ≤ f.totalDegree := by
  have : Nontrivial R := ⟨⟨f.eval u, 0, hfu⟩⟩
  obtain ⟨hψu, hψ0, hf0⟩ := ne_zero_of_sub_mem_powerProductIdeal ht hu hdiff hfu
  obtain ⟨φ, hψφ'⟩ := prod_monicQuot_dvd_of_mem_iInf_punctured hg hh hgv hhv hdvd hf hdiff hrem
  have hψφ : ψ = φ * ∏ k : Fin n, monicQuot (g k) (h k) := by rw [hψφ', mul_comm]
  have hφu : φ.eval u ≠ 0 := fun h0 ↦ hψu (by rw [hψφ, eval_mul, h0, zero_mul])
  have hφ0 : φ ≠ 0 := fun h0 ↦ hφu (by simp [h0])
  let a : R := ∏ k ∈ Finset.univ.erase m, (monicQuot (g k) (h k)).eval u
  have ha_nzd : a ∈ R⁰ := Submonoid.prod_mem R⁰ fun k _ ↦ hnzd k
  let P : MvPolynomial (Fin n) R := C a * partialSubst u m φ
  have hP0 : P ≠ 0 := fun h0 ↦ hφu <| by
    have hev : P.eval u = 0 := by simp [h0]
    rwa [show P = C a * partialSubst u m φ from rfl, eval_mul, eval_C, eval_partialSubst,
      mul_left_mem_nonZeroDivisors_eq_zero_iff ha_nzd] at hev
  obtain ⟨q, hPq'⟩ := monicQuot_pow_dvd_partialSubst hg hh hgv hhv hdvd ht hf hdiff hψφ hu m
  have hPq : P = q * monicQuot (g m) (h m) ^ (t - 1) := by dsimp only [P, a]; rw [hPq', mul_comm]
  have hq0 : q ≠ 0 := fun h0 ↦ hP0 (by rw [hPq, h0, zero_mul])
  have hqm : IsDomMonic (monicQuot (g m) (h m)) := isDomMonic_monicQuot (hg m) (hh m) (hdvd m)
  have hqmpow : IsDomMonic (monicQuot (g m) (h m) ^ (t - 1)) := isDomMonic_pow hqm (t - 1)
  have hPdeg_eq :
      P.totalDegree = q.totalDegree + (t - 1) * (monicQuot (g m) (h m)).totalDegree := by
    have hord := hqmpow.orderDeg_mul (f := q)
    rwa [← hPq, orderDeg_eq_coe hP0, orderDeg_eq_coe hq0, orderDeg_eq_coe hqmpow.ne_zero,
      ← Nat.cast_add, Nat.cast_inj, totalDegree_pow_of_isDomMonic hqm] at hord
  have hPdeg_le : P.totalDegree ≤ φ.totalDegree :=
    (totalDegree_mul (C a) (partialSubst u m φ)).trans
      (by rw [totalDegree_C, zero_add]; exact totalDegree_partialSubst_le u m φ)
  have hQdom : ∀ k : Fin n, IsDomMonic (monicQuot (g k) (h k)) :=
    fun k ↦ isDomMonic_monicQuot (hg k) (hh k) (hdvd k)
  have hQprod : IsDomMonic (∏ k : Fin n, monicQuot (g k) (h k)) :=
    isDomMonic_prod Finset.univ _ fun k _ ↦ hQdom k
  have hψdeg_eq : ψ.totalDegree =
      φ.totalDegree + ∑ k : Fin n, (monicQuot (g k) (h k)).totalDegree := by
    have hord := hQprod.orderDeg_mul (f := φ)
    rwa [← hψφ, orderDeg_eq_coe hψ0, orderDeg_eq_coe hφ0, orderDeg_eq_coe hQprod.ne_zero,
      ← Nat.cast_add, Nat.cast_inj,
      totalDegree_prod_of_isDomMonic Finset.univ _ (fun k _ ↦ hQdom k)] at hord
  have hord_ψf := (supp_and_orderDeg_of_remainder_powerProductIdeal hg hgv t hdiff hrem).2
  rw [orderDeg_eq_coe hψ0, orderDeg_eq_coe hf0, Nat.cast_le] at hord_ψf
  exact ⟨by omega, hord_ψf⟩

/-- `orderDeg` form of the punctured normal-form degree bounds. -/
theorem orderDeg_bound_of_mem_iInf_punctured {g h : Fin n → MvPolynomial (Fin n) R}
    (hg : ∀ k, IsDomMonic (g k)) (hh : ∀ k, IsDomMonic (h k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k})
    (hhv : ∀ k, ((h k).vars : Set (Fin n)) ⊆ {k})
    (hdvd : ∀ k, h k ∣ g k) {t : ℕ} (ht : 0 < t) {f ψ : MvPolynomial (Fin n) R}
    (hf : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t)
    (hdiff : f - ψ ∈ powerProductIdeal g t)
    (hrem : ∀ β ∈ ψ.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1)
    {u : Fin n → R} (hu : ∀ k, (g k).eval u = 0) (hfu : f.eval u ≠ 0)
    (hnzd : ∀ k, (monicQuot (g k) (h k)).eval u ∈ R⁰) (m : Fin n) :
    (((t - 1) * (monicQuot (g m) (h m)).totalDegree +
      ∑ k : Fin n, (monicQuot (g k) (h k)).totalDegree : ℕ) : WithBot ℕ) ≤ orderDeg ψ ∧
      orderDeg ψ ≤ orderDeg f := by
  obtain ⟨-, hψ0, hf0⟩ := ne_zero_of_sub_mem_powerProductIdeal ht hu hdiff hfu
  rw [orderDeg_eq_coe hψ0, orderDeg_eq_coe hf0, Nat.cast_le, Nat.cast_le]
  exact degree_bound_of_mem_iInf_punctured hg hh hgv hhv hdvd ht hf hdiff hrem hu hfu hnzd m

end Proposition52

/-! ### Theorem 5.3 and Corollary 5.1: Multiset punctured Nullstellensatz -/

section Theorem53AndCorollary51

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma multisetProd_dvd_of_subset {S E : Fin n → Finset R}
    (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (k : Fin n) :
    (∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) ∣
      ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u := by
  classical
  exact ⟨∏ u ∈ S k \ E k, (X k - C u) ^ ψ k u,
    by rw [mul_comm]; exact (Finset.prod_sdiff (hES k)).symm⟩

/-- Over a nontrivial commutative ring, dividing `∏ u ∈ S, (X k - C u) ^ ψ u` by
`∏ u ∈ E, (X k - C u) ^ ψ u` for `E ⊆ S` yields `∏ u ∈ S \ E, (X k - C u) ^ ψ u`. -/
theorem monicQuot_multisetProd [Nontrivial R] [DecidableEq R] {S E : Finset R} (hES : E ⊆ S)
    (ψ : R → ℕ) (k : Fin n) :
    monicQuot (∏ u ∈ S, (X k - C u : MvPolynomial (Fin n) R) ^ ψ u)
      (∏ u ∈ E, (X k - C u : MvPolynomial (Fin n) R) ^ ψ u) =
      ∏ u ∈ S \ E, (X k - C u : MvPolynomial (Fin n) R) ^ ψ u := by
  symm
  refine eq_monicQuot_of_mul_eq
    (isDomMonic_prod E _ fun u _ ↦ isDomMonic_pow (isDomMonic_X_sub_C k u) (ψ u)) ?_
  exact Finset.prod_sdiff hES

/-- Over a nontrivial commutative ring, the total degree of `∏ u ∈ S \ E, (X k - C u) ^ ψ u`
equals `∑ u ∈ S \ E, ψ u`. -/
theorem totalDegree_sdiff_multisetProd [Nontrivial R] [DecidableEq R] (S E : Finset R)
    (ψ : R → ℕ) (k : Fin n) :
    (∏ u ∈ S \ E, (X k - C u : MvPolynomial (Fin n) R) ^ ψ u).totalDegree =
      ∑ u ∈ S \ E, ψ u :=
  totalDegree_multisetProd (fun _ ↦ S \ E) (fun _ ↦ ψ) k

/-- Unconditional equality between the `m`-th punctured power-product ideal and the explicit
set-difference power-product ideal when `E k ⊆ S k` for all `k`. -/
theorem powerProductIdeal_puncturedFamily_multiset_eq [DecidableEq R]
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ) (m : Fin n) (t : ℕ) :
    powerProductIdeal
      (puncturedFamily (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
        (fun k ↦ ∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) m) t =
    powerProductIdeal
      (fun k : Fin n ↦
        ∏ u ∈ Function.update S m (S m \ E m) k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
      t := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · congr 1
    ext k
    by_cases hkm : k = m
    · subst hkm
      rw [puncturedFamily_self, Function.update_self, monicQuot_multisetProd (hES k)]
    · rw [puncturedFamily_of_ne _ _ hkm, Function.update_of_ne hkm]

private lemma eval_multiset_mem_E_and_zero
    {S E : Fin n → Finset R} {ψ : Fin n → R → ℕ}
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k)) {t : ℕ} (ht : 0 < t)
    {f : MvPolynomial (Fin n) R}
    (hf : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0)
    {w : Fin n → R} (hwS : ∀ i, w i ∈ S i) (hfw : f.eval w ≠ 0) :
    (∀ i, w i ∈ E i) ∧
      ∀ k : Fin n, (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u).eval w = 0 := by
  refine ⟨?_, fun k ↦ ?_⟩
  · by_contra hnotE
    have hle0 : (∑ i : Fin n, (0 : Fin n →₀ ℕ) i / ψ i (w i) : ℤ) ≤ (t : ℤ) - 1 := by
      have hsum0 : (∑ i : Fin n, (0 : Fin n →₀ ℕ) i / ψ i (w i) : ℤ) = 0 := by simp
      omega
    have h0 := hf w hwS hnotE 0 hle0
    rw [← constantCoeff_eq, constantCoeff_taylor] at h0
    exact hfw h0
  · rw [eval_prod]
    refine Finset.prod_eq_zero (hwS k) ?_
    have hpos : 0 < ψ k (w k) := (isPosMultiset_iff.mp (hψ k)) (w k) (hwS k)
    rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hpos.ne']

variable [NeZero n]

/-- Explicit set-difference form of the multiset punctured Nullstellensatz: membership in
`⨅ m, powerProductIdeal (fun k ↦ ∏ u ∈ Function.update S m (S m \ E m) k, (X k - C u) ^ ψ k u) t`
is equivalent to Taylor-coefficient vanishing up to weighted order `t - 1` at every point of
`(∏ i, S i) \ (∏ i, E i)`. -/
theorem mem_iInf_update_sdiff_multiset_iff [DecidableEq R]
    (S E : Fin n → Finset R) (ψ : Fin n → R → ℕ) (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ) (f : MvPolynomial (Fin n) R) :
    f ∈ (⨅ m : Fin n, powerProductIdeal
      (fun k ↦ ∏ u ∈ Function.update S m (S m \ E m) k,
        (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t) ↔
      ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
        (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0 := by
  rw [Ideal.mem_iInf]
  have hPm_sub :
      ∀ (m k : Fin n), (Function.update S m (S m \ E m) k : Set R) ⊆ (S k : Set R) := by
    intro m k
    by_cases hkm : k = m
    · subst hkm
      rw [Function.update_self]
      exact Finset.coe_subset.mpr Finset.sdiff_subset
    · rw [Function.update_of_ne hkm]
  have hPm_iff : ∀ m : Fin n,
      f ∈ powerProductIdeal
        (fun k ↦ ∏ u ∈ Function.update S m (S m \ E m) k,
          (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t ↔
        ∀ a : Fin n → R, (∀ i, a i ∈ Function.update S m (S m \ E m) i) → ∀ β : Fin n →₀ ℕ,
          (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0 := fun m ↦
    mem_powerProductIdeal_multiset_iff (Function.update S m (S m \ E m)) ψ
      (fun k ↦ isPosMultiset_iff.mpr fun u hu ↦
        isPosMultiset_iff.mp (hψ k) u (hPm_sub m k hu))
      (fun k ↦ (hSD k).subset (hPm_sub m k)) t f
  simp_rw [hPm_iff]
  constructor
  · intro hall a haS hnotE β hle
    push Not at hnotE
    obtain ⟨m, hmE⟩ := hnotE
    refine hall m a (fun i ↦ ?_) β hle
    by_cases him : i = m
    · subst him
      rw [Function.update_self, Finset.mem_sdiff]
      exact ⟨haS i, hmE⟩
    · rw [Function.update_of_ne him]
      exact haS i
  · intro hvan m a haP β hle
    have haS : ∀ i, a i ∈ S i := fun i ↦ hPm_sub m i (haP i)
    have hnotE : ¬ (∀ i, a i ∈ E i) := fun haE ↦ by
      have hm := haP m
      rw [Function.update_self, Finset.mem_sdiff] at hm
      exact hm.2 (haE m)
    exact hvan a haS hnotE β hle

/-- Membership in `⨅ m, powerProductIdeal (puncturedFamily g h m) t` for multiset products
`g k = ∏ u ∈ S k, (X k - C u) ^ ψ k u` and `h k = ∏ u ∈ E k, (X k - C u) ^ ψ k u` (`E k ⊆ S k`)
is equivalent to Taylor-coefficient vanishing up to weighted order `t - 1` on
`(∏ i, S i) \ (∏ i, E i)`. -/
theorem mem_iInf_punctured_multiset_iff
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ) (f : MvPolynomial (Fin n) R) :
    f ∈ (⨅ m : Fin n, powerProductIdeal
      (puncturedFamily (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
        (fun k ↦ ∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) m) t) ↔
      ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
        (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0 := by
  classical
  simp_rw [powerProductIdeal_puncturedFamily_multiset_eq S E hES ψ _ t]
  exact mem_iInf_update_sdiff_multiset_iff S E ψ hψ hSD t f

/-- Unique remainder `η` modulo `powerProductIdeal g t` under punctured Taylor vanishing on
`(∏ i, S i) \ (∏ i, E i)`, together with support lower-closure containment and divisibility by
`∏ k, ∏ u ∈ S k \ E k, (X k - C u) ^ ψ k u`. -/
theorem existsUnique_remainder_punctured_multiset [DecidableEq R]
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ) {f : MvPolynomial (Fin n) R}
    (hf : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0) :
    let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
    let h : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ E k, (X k - C u) ^ ψ k u
    (∃! η : MvPolynomial (Fin n) R,
      f - η ∈ powerProductIdeal g t ∧
      ∀ β ∈ η.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
        ∃ k : Fin n, (β k : ℤ) ≤ ((∑ u ∈ S k, ψ k u) * α k : ℤ) - 1) ∧
    (∀ η : MvPolynomial (Fin n) R,
      f - η ∈ powerProductIdeal g t →
      (∀ β ∈ η.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
        ∃ k : Fin n, (β k : ℤ) ≤ ((∑ u ∈ S k, ψ k u) * α k : ℤ) - 1) →
      ((η.support : Set (Fin n →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
      (∏ k : Fin n, monicQuot (g k) (h k)) ∣ η ∧
      (∏ k : Fin n, ∏ u ∈ S k \ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) ∣ η) := by
  intro g h
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · refine ⟨⟨0, ⟨by simp [Subsingleton.elim f 0], fun β hβ ↦ by simp at hβ⟩,
      fun η _ ↦ Subsingleton.elim η 0⟩, fun η _ _ ↦ ?_⟩
    simp [Subsingleton.elim η 0]
  · have hg : ∀ k, IsDomMonic (g k) := isDomMonic_multisetProd S ψ
    have hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k} := vars_multisetProd_subset S ψ
    have hf_mem : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t :=
      (mem_iInf_punctured_multiset_iff S E hES ψ hψ hSD t f).mpr hf
    refine ⟨?_, fun η hdiff hrem ↦ ?_⟩
    · have hex := existsUnique_remainder_powerProductIdeal hg hgv t f
      dsimp only [g] at hex
      simp_rw [totalDegree_multisetProd S ψ] at hex
      exact hex
    · have hrem' : ∀ β ∈ η.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
          ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1 := fun β hβ α hα ↦ by
        obtain ⟨k, hk⟩ := hrem β hβ α hα
        exact ⟨k, by rwa [totalDegree_multisetProd S ψ k]⟩
      have hsupp := (supp_and_orderDeg_of_remainder_powerProductIdeal hg hgv t hdiff hrem').1
      have hdvd_quot := prod_monicQuot_dvd_of_mem_iInf_punctured hg
        (isDomMonic_multisetProd E ψ) hgv (vars_multisetProd_subset E ψ)
        (multisetProd_dvd_of_subset hES ψ) hf_mem hdiff hrem'
      have hquot_eq : (∏ k : Fin n, monicQuot (g k) (h k)) =
          ∏ k : Fin n, ∏ u ∈ S k \ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u :=
        Finset.prod_congr rfl fun k _ ↦ monicQuot_multisetProd (hES k) (ψ k) k
      exact ⟨hsupp, hdvd_quot, hquot_eq ▸ hdvd_quot⟩

/-- `totalDegree` lower and upper bounds for the punctured multiset normal-form remainder `η`
when `0 < t` and `f` does not vanish identically on `∏ i, S i`. -/
theorem degree_bound_punctured_multiset [DecidableEq R]
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    {f η : MvPolynomial (Fin n) R}
    (hf : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0)
    (hdiff : f - η ∈ powerProductIdeal
      (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t)
    (hrem : ∀ β ∈ η.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ k : Fin n, (β k : ℤ) ≤ ((∑ u ∈ S k, ψ k u) * α k : ℤ) - 1)
    (hw : ∃ w : Fin n → R, (∀ i, w i ∈ S i) ∧ f.eval w ≠ 0) (m : Fin n) :
    (t - 1) * (∑ u ∈ S m \ E m, ψ m u) + (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) ≤
      η.totalDegree ∧ η.totalDegree ≤ f.totalDegree := by
  obtain ⟨w, hwS, hfw⟩ := hw
  have : Nontrivial R := ⟨⟨f.eval w, 0, hfw⟩⟩
  let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u) ^ ψ k u
  let h : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ E k, (X k - C u) ^ ψ k u
  obtain ⟨hwE, hgw⟩ := eval_multiset_mem_E_and_zero hψ ht hf hwS hfw
  have hnzd : ∀ k, (monicQuot (g k) (h k)).eval w ∈ R⁰ := fun k ↦ by
    rw [monicQuot_multisetProd (hES k) (ψ k) k, eval_prod]
    refine Submonoid.prod_mem R⁰ fun u hu ↦ ?_
    obtain ⟨huS, huE⟩ := Finset.mem_sdiff.mp hu
    have hsub_nzd : w k - u ∈ R⁰ :=
      satisfiesConditionD_iff.mp (hSD k) huS (hwS k) (fun heq ↦ huE (heq ▸ hwE k))
    simpa using Submonoid.pow_mem R⁰ hsub_nzd (ψ k u)
  have hf_mem : f ∈ ⨅ m : Fin n, powerProductIdeal (puncturedFamily g h m) t :=
    (mem_iInf_punctured_multiset_iff S E hES ψ hψ hSD t f).mpr hf
  have hrem' : ∀ β ∈ η.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ s : Fin n, (β s : ℤ) ≤ ((g s).totalDegree * α s : ℤ) - 1 := fun β hβ α hα ↦ by
    obtain ⟨k, hk⟩ := hrem β hβ α hα
    exact ⟨k, by rwa [totalDegree_multisetProd S ψ k]⟩
  have hbound := degree_bound_of_mem_iInf_punctured
    (isDomMonic_multisetProd S ψ) (isDomMonic_multisetProd E ψ)
    (vars_multisetProd_subset S ψ) (vars_multisetProd_subset E ψ)
    (multisetProd_dvd_of_subset hES ψ) ht hf_mem hdiff hrem' hgw hfw hnzd m
  have hqdeg : ∀ k : Fin n,
      (monicQuot (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
        (∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)).totalDegree =
        ∑ u ∈ S k \ E k, ψ k u := fun k ↦ by
    rw [monicQuot_multisetProd (hES k) (ψ k) k,
      totalDegree_sdiff_multisetProd (S k) (E k) (ψ k) k]
  simpa only [hqdeg] using hbound

/-- `orderDeg` lower and upper bounds for the punctured multiset normal-form remainder `η` when
`0 < t` and `f` does not vanish identically on `∏ i, S i`. -/
theorem orderDeg_bound_punctured_multiset [DecidableEq R]
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) {t : ℕ} (ht : 0 < t)
    {f η : MvPolynomial (Fin n) R}
    (hf : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → ¬ (∀ i, a i ∈ E i) → ∀ β : Fin n →₀ ℕ,
      (∑ i, β i / ψ i (a i) : ℤ) ≤ (t : ℤ) - 1 → (taylor a f).coeff β = 0)
    (hdiff : f - η ∈ powerProductIdeal
      (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t)
    (hrem : ∀ β ∈ η.support, ∀ α : Fin n →₀ ℕ, (∑ i, α i) = t →
      ∃ k : Fin n, (β k : ℤ) ≤ ((∑ u ∈ S k, ψ k u) * α k : ℤ) - 1)
    (hw : ∃ w : Fin n → R, (∀ i, w i ∈ S i) ∧ f.eval w ≠ 0) (m : Fin n) :
    (((t - 1) * (∑ u ∈ S m \ E m, ψ m u) +
      (∑ k : Fin n, ∑ u ∈ S k \ E k, ψ k u) : ℕ) : WithBot ℕ) ≤ orderDeg η ∧
      orderDeg η ≤ orderDeg f := by
  have hdeg := degree_bound_punctured_multiset S E hES ψ hψ hSD ht hf hdiff hrem hw m
  obtain ⟨w, hwS, hfw⟩ := hw
  obtain ⟨-, hgw⟩ := eval_multiset_mem_E_and_zero hψ ht hf hwS hfw
  obtain ⟨-, hη0, hf0⟩ := ne_zero_of_sub_mem_powerProductIdeal ht hgw hdiff hfw
  rw [orderDeg_eq_coe hη0, orderDeg_eq_coe hf0, Nat.cast_le, Nat.cast_le]
  exact hdeg

/-- Ideal intersection identity for multiset power-product ideals: intersecting the punctured
power-product ideals with `powerProductIdeal h t` recovers `powerProductIdeal g t`. -/
theorem iInf_punctured_inf_powerProductIdeal_eq
    (S E : Fin n → Finset R) (hES : ∀ k, E k ⊆ S k) (ψ : Fin n → R → ℕ)
    (hψ : ∀ k, IsPosMultiset (S k : Set R) (ψ k))
    (hSD : ∀ k, SatisfiesConditionD (S k : Set R)) (t : ℕ) :
    (⨅ m : Fin n, powerProductIdeal
      (puncturedFamily (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u)
        (fun k ↦ ∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) m) t) ⊓
      powerProductIdeal (fun k ↦ ∏ u ∈ E k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t =
    powerProductIdeal (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R) ^ ψ k u) t := by
  have hψE : ∀ k, IsPosMultiset (E k : Set R) (ψ k) :=
    fun k ↦ isPosMultiset_iff.mpr fun u hu ↦
      isPosMultiset_iff.mp (hψ k) u (Finset.coe_subset.mpr (hES k) hu)
  have hEDE : ∀ k, SatisfiesConditionD (E k : Set R) :=
    fun k ↦ (hSD k).subset (Finset.coe_subset.mpr (hES k))
  ext f
  rw [Ideal.mem_inf, mem_iInf_punctured_multiset_iff S E hES ψ hψ hSD t f,
    mem_powerProductIdeal_multiset_iff E ψ hψE hEDE t f,
    mem_powerProductIdeal_multiset_iff S ψ hψ hSD t f]
  constructor
  · rintro ⟨hpunc, hE⟩ a haS β hle
    by_cases haE : ∀ i, a i ∈ E i
    · exact hE a haE β hle
    · exact hpunc a haS haE β hle
  · intro hS
    exact ⟨fun a haS _ β hle ↦ hS a haS β hle,
      fun a haE β hle ↦ hS a (fun i ↦ hES i (haE i)) β hle⟩

end Theorem53AndCorollary51

end Papers.arxiv_2304_07701

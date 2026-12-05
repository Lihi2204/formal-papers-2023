module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2301_09958.LaurentSeriesCF
public import Papers.arxiv_2301_09958.MvLaurentSeries

import Mathlib.Tactic.LinearCombination

/-!
# Algebraic-Degree Bridges and Periodic Continued Fractions over $\mathbb{F}_2(A)$

This module builds on `Papers.«arxiv-2301.09958».MvLaurentSeries` and
`Papers.«arxiv-2301.09958».LaurentSeriesCF` to prove the algebraic-degree bridges over
$\mathbb{F}_2(A)$ needed for periodic, eventually periodic, and Frobenius-equation continued
fractions in `arXiv:2301.09958v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».isAlgebraic_and_natDegree_minpoly_le_of_aeval_eq_zero`: if $H$
  satisfies a nonzero polynomial equation of degree $\le d$ over $K$, then any quotient
  $P(H) / Q(H)$ is algebraic over $K$ of degree $\le d$.
- `Papers.«arxiv-2301.09958».isAlgebraic_and_natDegree_minpoly_div_le_of_frobenius`: degree bound
  $\le 2^m$ over $\mathbb{F}_2(A)$ for quotients $P(H) / Q(H)$ when $\alpha H^{2^m} + \beta H +
  \gamma = 0$.
- `Papers.«arxiv-2301.09958».isAlgebraic_and_natDegree_minpoly_inv`: taking reciprocals in a field
  extension preserves algebraicity and minimal-polynomial degree (relevant to the reciprocal
  convergent ratio in `ringInverse_cfConv_eq_cfMat_div`).
- `Papers.«arxiv-2301.09958».isAlgebraic_cf_of_periodic` and
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_of_eventuallyPeriodic`: quadratic algebraicity
  ($\deg \le 2$) over $\mathbb{F}_2(A)$ of periodic and eventually periodic continued fractions.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 1.1 (`\label{ss:1}`) and Subsection 1.2 (`\label{ssec:thm}`): quadratic algebraicity
  of eventually periodic continued fractions (`isAlgebraic_cf_of_periodic`,
  `isAlgebraic_cf_of_eventuallyPeriodic`).
- Section 2 (`\label{sec:pd2}`, lines 484–487) and Section 3 (`\label{sec:pd2sum}`, lines
  1001–1021): algebraic-degree bounds $\le 2^m$ over $\mathbb{F}_2(A)$ for quotients in
  $\mathbb{F}_2(A)[H]$ where $H$ satisfies $\alpha H^{2^m} + \beta H + \gamma = 0$
  (`isAlgebraic_and_natDegree_minpoly_div_le_of_frobenius`).
-/

public section

open scoped HahnSeries Matrix Polynomial

namespace Papers.arxiv_2301_09958

/-- In any field extension $L / K$, if $H \in L$ satisfies a nontrivial polynomial equation of
degree $\le d$ over $K$ (meaning $p \ne 0$, $\deg p \le d$, and $p(H) = 0$), then $H$ is algebraic
over $K$ of minimal-polynomial degree $\le d$, and for every pair of polynomials $P, Q \in K[X]$,
the quotient $P(H) / Q(H) \in L$ is algebraic over $K$ with
$\deg(\mathrm{minpoly}_K(P(H)/Q(H))) \le d$. -/
theorem isAlgebraic_and_natDegree_minpoly_le_of_aeval_eq_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L] {H : L} {p : Polynomial K} {d : ℕ}
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree ≤ d) (hp_eval : Polynomial.aeval H p = 0)
    (P Q : Polynomial K) :
    IsAlgebraic K H ∧ (minpoly K H).natDegree ≤ d ∧
      IsAlgebraic K (Polynomial.aeval H P / Polynomial.aeval H Q) ∧
      (minpoly K (Polynomial.aeval H P / Polynomial.aeval H Q)).natDegree ≤ d := by
  have halgH : IsAlgebraic K H := ⟨p, hp_ne, hp_eval⟩
  have hintH : IsIntegral K H := halgH.isIntegral
  have hdegH : (minpoly K H).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero K H hp_ne hp_eval)) hp_deg
  set ξ : L := Polynomial.aeval H P / Polynomial.aeval H Q
  have hmem_subalg : ∀ r : Polynomial K,
      Polynomial.aeval H r ∈ IntermediateField.adjoin K {H} := by
    intro r
    have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halgH
    change Polynomial.aeval H r ∈ (IntermediateField.adjoin K {H}).toSubalgebra
    rw [hsub]; exact Polynomial.aeval_mem_adjoin_singleton K H
  have hξ_mem : ξ ∈ IntermediateField.adjoin K {H} := div_mem (hmem_subalg P) (hmem_subalg Q)
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {H}) :=
    IntermediateField.adjoin.finiteDimensional hintH
  have hsub_le : IntermediateField.adjoin K {ξ} ≤ IntermediateField.adjoin K {H} :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hξ_mem)
  have hint_sub : IsIntegral K (⟨ξ, hξ_mem⟩ : IntermediateField.adjoin K {H}) :=
    Algebra.IsIntegral.isIntegral _
  have hintξ : IsIntegral K ξ := by simpa using hint_sub.map (IntermediateField.val _)
  have halgξ : IsAlgebraic K ξ := hintξ.isAlgebraic
  have hdegξ : (minpoly K ξ).natDegree ≤ d := by
    rw [← IntermediateField.adjoin.finrank hintξ]
    exact le_trans (IntermediateField.finrank_le_of_le_right hsub_le)
      (IntermediateField.adjoin.finrank hintH ▸ hdegH)
  exact ⟨halgH, hdegH, halgξ, hdegξ⟩

/-- Frobenius-equation degree bridge over $\mathbb{F}_2(A)$: if
$H \in \mathrm{Frac}(\mathbb{F}_2((A)))$ satisfies $\alpha H^{2^m} + \beta H + \gamma = 0$ with
$\alpha, \beta, \gamma \in \mathbb{F}_2(A)$ and $\alpha \ne 0$, then for any
$P, Q \in \mathbb{F}_2(A)[X]$, the element $P(H) / Q(H)$ is algebraic over $\mathbb{F}_2(A)$ of
minimal-polynomial degree $\le 2^m$. -/
theorem isAlgebraic_and_natDegree_minpoly_div_le_of_frobenius
    {A : Type*} [Finite A]
    {α β γ : FractionRing (MvPolynomial A (ZMod 2))} (hα : α ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {H : FractionRing ((ZMod 2)⟦A →₀ ℤ⟧)}
    (heq : algebraMap _ _ α * H ^ (2 ^ m) + algebraMap _ _ β * H + algebraMap _ _ γ = 0)
    (P Q : Polynomial (FractionRing (MvPolynomial A (ZMod 2)))) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (Polynomial.aeval H P / Polynomial.aeval H Q) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (Polynomial.aeval H P / Polynomial.aeval H Q)).natDegree ≤ 2 ^ m := by
  let K := FractionRing (MvPolynomial A (ZMod 2))
  let p : Polynomial K :=
    Polynomial.C α * Polynomial.X ^ (2 ^ m) + Polynomial.C β * Polynomial.X + Polynomial.C γ
  have h2m : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; simpa using this
  have hp_coeff : p.coeff (2 ^ m) = α := by
    have hne1 : (1 : ℕ) ≠ 2 ^ m := by omega
    have hne0 : 2 ^ m ≠ 0 := by positivity
    dsimp only [p]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      ite_eq_right hne1, mul_zero, Polynomial.coeff_C_of_ne_zero hne0, add_zero, add_zero]
  have hp_ne : p ≠ 0 := fun h0 ↦ hα (by simpa [h0] using hp_coeff.symm)
  have hp_deg : p.natDegree ≤ 2 ^ m := by
    dsimp only [p]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (by rw [Polynomial.natDegree_X]; omega)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
  have hp_eval : Polynomial.aeval H p = 0 := by
    dsimp only [p]
    rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X]
    exact heq
  rcases isAlgebraic_and_natDegree_minpoly_le_of_aeval_eq_zero hp_ne hp_deg hp_eval P Q with
    ⟨_, _, halg, hdeg⟩
  exact ⟨halg, hdeg⟩

/-- Taking the multiplicative inverse in a field extension preserves algebraicity and minimal
polynomial degree. -/
theorem isAlgebraic_and_natDegree_minpoly_inv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : IsAlgebraic K x) :
    IsAlgebraic K x⁻¹ ∧ (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  by_cases hx0 : x = 0
  · subst hx0; simp [isAlgebraic_zero]
  have hint : IsIntegral K x := hx.isIntegral
  have hmem : x⁻¹ ∈ IntermediateField.adjoin K {x} :=
    inv_mem (IntermediateField.mem_adjoin_simple_self K x)
  have heq_field : IntermediateField.adjoin K {x⁻¹} = IntermediateField.adjoin K {x} := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
      have hinv2 : (x⁻¹)⁻¹ ∈ IntermediateField.adjoin K {x⁻¹} :=
        inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹)
      rwa [inv_inv] at hinv2
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hint_sub : IsIntegral K (⟨x⁻¹, hmem⟩ : IntermediateField.adjoin K {x}) :=
    Algebra.IsIntegral.isIntegral _
  have hint_inv : IsIntegral K x⁻¹ := by simpa using hint_sub.map (IntermediateField.val _)
  refine ⟨hint_inv.isAlgebraic, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint_inv, ← IntermediateField.adjoin.finrank hint,
    heq_field]

private theorem wordInvMat_mem_range_ratToSeriesFrac {A : Type*} [Finite A]
    (w : List A) (i j : Fin 2) :
    ∃ r : FractionRing (MvPolynomial A (ZMod 2)),
      ratToSeriesFrac r = toSeriesFrac (wordInvMat w i j) := by
  induction w generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j <;>
      [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
  | cons a rest ih =>
    rcases ih i 0 with ⟨r0, hr0⟩; rcases ih i 1 with ⟨r1, hr1⟩
    let xa : FractionRing (MvPolynomial A (ZMod 2)) :=
      algebraMap (MvPolynomial A (ZMod 2)) _ (MvPolynomial.X a)
    have hxa_inv : ratToSeriesFrac xa⁻¹ = toSeriesFrac (invVar a) := by
      rw [map_inv₀, ratToSeriesFrac_algebraMap, ofMvPolynomial_X]
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, formalVar_mul_invVar, map_one]
    fin_cases j
    · refine ⟨r0 + r1 * xa⁻¹, ?_⟩
      change ratToSeriesFrac (r0 + r1 * xa⁻¹) = toSeriesFrac (wordInvMat (a :: rest) i 0)
      have he : wordInvMat (a :: rest) i 0 =
          wordInvMat rest i 0 + wordInvMat rest i 1 * invVar a := by
        simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he, RingHom.map_add, RingHom.map_mul, RingHom.map_add, RingHom.map_mul, hr0, hr1,
        hxa_inv]
    · refine ⟨r0 * xa⁻¹, ?_⟩
      change ratToSeriesFrac (r0 * xa⁻¹) = toSeriesFrac (wordInvMat (a :: rest) i 1)
      have he : wordInvMat (a :: rest) i 1 = wordInvMat rest i 0 * invVar a := by
        simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he, RingHom.map_mul, RingHom.map_mul, hr0, hxa_inv]

private theorem cf_prepend_mobius {A : Type*} [Finite A] (w : List A) (v : ℕ → A) :
    (wordInvMat w 0 1 * cf v + wordInvMat w 1 1) *
        cf (fun n ↦ if h : n < w.length then w[n] else v (n - w.length)) =
      wordInvMat w 0 0 * cf v + wordInvMat w 1 0 := by
  induction w generalizing v with
  | nil =>
    have heq : (fun n ↦ if h : n < ([] : List A).length then ([] : List A)[n]
        else v (n - ([] : List A).length)) = v := by ext n; simp
    rw [heq]; simp
  | cons a rest ih =>
    let v' : ℕ → A := fun n ↦ if h : n < rest.length then rest[n] else v (n - rest.length)
    have hshift : (fun k ↦ if h : k + 1 < (a :: rest).length then (a :: rest)[k + 1]
        else v (k + 1 - (a :: rest).length)) = v' := by ext k; simp [v']
    have hcf_cons : cf (fun n ↦ if h : n < (a :: rest).length then (a :: rest)[n]
        else v (n - (a :: rest).length)) = formalVar a + Ring.inverse (cf v') := by
      rw [cf_eq_formalVar_add_inv_shift]
      exact congrArg (fun f ↦ formalVar a + Ring.inverse (cf f)) hshift
    have hm00 : wordInvMat (a :: rest) 0 0 =
        wordInvMat rest 0 0 + wordInvMat rest 0 1 * invVar a := by
      simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have hm01 : wordInvMat (a :: rest) 0 1 = wordInvMat rest 0 0 * invVar a := by
      simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have hm10 : wordInvMat (a :: rest) 1 0 =
        wordInvMat rest 1 0 + wordInvMat rest 1 1 * invVar a := by
      simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have hm11 : wordInvMat (a :: rest) 1 1 = wordInvMat rest 1 0 * invVar a := by
      simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcf_cons, hm00, hm01, hm10, hm11]
    have hinv_v' : Ring.inverse (cf v') * cf v' = 1 := Ring.inverse_mul_cancel _ (isUnit_cf v')
    have h1 : (wordInvMat rest 0 0 * invVar a * cf v + wordInvMat rest 1 0 * invVar a) *
        formalVar a = wordInvMat rest 0 0 * cf v + wordInvMat rest 1 0 := by
      calc
        (wordInvMat rest 0 0 * invVar a * cf v + wordInvMat rest 1 0 * invVar a) * formalVar a
            = (wordInvMat rest 0 0 * cf v + wordInvMat rest 1 0) * (invVar a * formalVar a) := by
              ring
        _ = wordInvMat rest 0 0 * cf v + wordInvMat rest 1 0 := by
              rw [invVar_mul_formalVar, mul_one]
    have h2 : (wordInvMat rest 0 0 * invVar a * cf v + wordInvMat rest 1 0 * invVar a) *
        Ring.inverse (cf v') =
        (wordInvMat rest 0 1 * cf v + wordInvMat rest 1 1) * invVar a := by
      refine mul_right_cancel₀ (isUnit_cf v').ne_zero ?_
      calc
        ((wordInvMat rest 0 0 * invVar a * cf v + wordInvMat rest 1 0 * invVar a) *
            Ring.inverse (cf v')) * cf v'
            = (wordInvMat rest 0 0 * cf v + wordInvMat rest 1 0) * invVar a *
                (Ring.inverse (cf v') * cf v') := by ring
        _ = (wordInvMat rest 0 0 * cf v + wordInvMat rest 1 0) * invVar a := by
              rw [hinv_v', mul_one]
        _ = ((wordInvMat rest 0 1 * cf v + wordInvMat rest 1 1) * cf v') * invVar a := by
              rw [ih v]
        _ = ((wordInvMat rest 0 1 * cf v + wordInvMat rest 1 1) * invVar a) * cf v' := by ring
    rw [mul_add, h1, h2]; ring

/-- Every purely periodic sequence $u : \mathbb{N} \to A$ of period $p \ge 1$ has an algebraic
continued fraction `toSeriesFrac (cf u)` over $\mathbb{F}_2(A)$ of minimal-polynomial degree at
most $2$. -/
theorem isAlgebraic_cf_of_periodic {A : Type*} [Finite A] {u : ℕ → A} {p : ℕ}
    (hp : 1 ≤ p) (hper : ∀ n, u (n + p) = u n) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u)) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u))).natDegree ≤ 2 := by
  let w : List A := (List.range p).map u
  have hw_ne : w ≠ [] := by simp [w]; omega
  have hprep : (fun n ↦ if h : n < w.length then w[n] else u (n - w.length)) = u := by
    ext n; split_ifs with hn
    · simp [w]
    · simp only [w, List.length_map, List.length_range] at hn ⊢
      have hsub := hper (n - p); rw [Nat.sub_add_cancel (by omega)] at hsub; exact hsub.symm
  have hquad := cf_prepend_mobius w u
  rw [hprep] at hquad
  have hrel : wordInvMat w 0 1 * (cf u) ^ 2 +
      (wordInvMat w 1 1 - wordInvMat w 0 0) * cf u - wordInvMat w 1 0 = 0 := by
    linear_combination hquad
  rcases wordInvMat_mem_range_ratToSeriesFrac w 0 0 with ⟨r00, hr00⟩
  rcases wordInvMat_mem_range_ratToSeriesFrac w 0 1 with ⟨r01, hr01⟩
  rcases wordInvMat_mem_range_ratToSeriesFrac w 1 0 with ⟨r10, hr10⟩
  rcases wordInvMat_mem_range_ratToSeriesFrac w 1 1 with ⟨r11, hr11⟩
  let K := FractionRing (MvPolynomial A (ZMod 2))
  let q : Polynomial K :=
    Polynomial.C r01 * Polynomial.X ^ 2 + Polynomial.C (r11 - r00) * Polynomial.X -
      Polynomial.C r10
  have hr01_ne : r01 ≠ 0 := fun h0 ↦ (isUnit_wordInvMat_01 hw_ne).ne_zero <|
    toSeriesFrac_injective (by rw [← hr01, h0, map_zero, map_zero])
  have hq_coeff2 : q.coeff 2 = r01 := by simp [q]
  have hq_ne : q ≠ 0 := fun h0 ↦ hr01_ne (by simpa [h0] using hq_coeff2.symm)
  have hq_deg : q.natDegree ≤ 2 := by
    dsimp only [q]; rw [sub_eq_add_neg]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (by rw [Polynomial.natDegree_X]; omega)
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]; omega
  have hq_eval : Polynomial.aeval (toSeriesFrac (cf u)) q = 0 := by
    dsimp only [q]
    rw [map_sub, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_ratSeriesFrac_eq,
      algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq, RingHom.map_sub, hr01, hr11, hr00,
      hr10]
    have hmap := congrArg (toSeriesFrac (A := A)) hrel
    rw [RingHom.map_sub, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_sub,
      RingHom.map_pow, RingHom.map_zero] at hmap
    exact hmap
  rcases isAlgebraic_and_natDegree_minpoly_le_of_aeval_eq_zero hq_ne hq_deg hq_eval
    Polynomial.X 1 with ⟨halg, hdeg, _, _⟩
  exact ⟨halg, hdeg⟩

/-- Every eventually periodic sequence $u : \mathbb{N} \to A$ (satisfying $u(n + p) = u(n)$ for all
$n \ge n_0$, with $p \ge 1$) has an algebraic continued fraction `toSeriesFrac (cf u)` over
$\mathbb{F}_2(A)$ of minimal-polynomial degree at most $2$. -/
theorem isAlgebraic_cf_of_eventuallyPeriodic {A : Type*} [Finite A] {u : ℕ → A} {n₀ p : ℕ}
    (hp : 1 ≤ p) (hper : ∀ n ≥ n₀, u (n + p) = u n) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u)) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u))).natDegree ≤ 2 := by
  let v : ℕ → A := fun k ↦ u (n₀ + k)
  have hv_per : ∀ k, v (k + p) = v k := fun k ↦ by
    dsimp only [v]; rw [← Nat.add_assoc]; exact hper (n₀ + k) (Nat.le_add_right n₀ k)
  rcases isAlgebraic_cf_of_periodic hp hv_per with ⟨halg_v, hdeg_v⟩
  let w : List A := (List.range n₀).map u
  have hprep : (fun n ↦ if h : n < w.length then w[n] else v (n - w.length)) = u := by
    ext n; split_ifs with hn
    · simp [w]
    · simp only [w, List.length_map, List.length_range, v] at hn ⊢
      rw [Nat.add_sub_of_le (by omega)]
  have hmob := cf_prepend_mobius w v
  rw [hprep] at hmob
  have hden_ne : wordInvMat w 0 1 * cf v + wordInvMat w 1 1 ≠ 0 := by
    by_cases hw : w = []
    · rw [hw]; simp
    · intro h0
      have hdet_zero : (wordInvMat w).det = 0 := by
        have hnum0 : wordInvMat w 0 0 * cf v + wordInvMat w 1 0 = 0 := by
          rw [← hmob, h0, zero_mul]
        have heq1 : wordInvMat w 1 1 = -(wordInvMat w 0 1 * cf v) := eq_neg_of_add_eq_zero_right h0
        have heq2 : wordInvMat w 1 0 = -(wordInvMat w 0 0 * cf v) :=
          eq_neg_of_add_eq_zero_right hnum0
        rw [Matrix.det_fin_two, heq1, heq2]; ring
      have hv_det := seriesVal_det_wordInvMat w
      rw [hdet_zero, seriesVal_zero] at hv_det
      exact WithTop.coe_ne_top hv_det.symm
  rcases wordInvMat_mem_range_ratToSeriesFrac w 0 0 with ⟨r00, hr00⟩
  rcases wordInvMat_mem_range_ratToSeriesFrac w 0 1 with ⟨r01, hr01⟩
  rcases wordInvMat_mem_range_ratToSeriesFrac w 1 0 with ⟨r10, hr10⟩
  rcases wordInvMat_mem_range_ratToSeriesFrac w 1 1 with ⟨r11, hr11⟩
  let K := FractionRing (MvPolynomial A (ZMod 2))
  let P : Polynomial K := Polynomial.C r00 * Polynomial.X + Polynomial.C r10
  let Q : Polynomial K := Polynomial.C r01 * Polynomial.X + Polynomial.C r11
  have hP_eval : Polynomial.aeval (toSeriesFrac (cf v)) P =
      toSeriesFrac (wordInvMat w 0 0 * cf v + wordInvMat w 1 0) := by
    dsimp only [P]
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq, hr00, hr10, RingHom.map_add,
      RingHom.map_mul]
  have hQ_eval : Polynomial.aeval (toSeriesFrac (cf v)) Q =
      toSeriesFrac (wordInvMat w 0 1 * cf v + wordInvMat w 1 1) := by
    dsimp only [Q]
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq, hr01, hr11, RingHom.map_add,
      RingHom.map_mul]
  have hratio : toSeriesFrac (cf u) =
      Polynomial.aeval (toSeriesFrac (cf v)) P / Polynomial.aeval (toSeriesFrac (cf v)) Q := by
    rw [hP_eval, hQ_eval, eq_div_iff (mt toSeriesFrac_eq_zero_iff.mp hden_ne), mul_comm,
      ← RingHom.map_mul, hmob]
  have hint_v : IsIntegral K (toSeriesFrac (cf v)) := halg_v.isIntegral
  have hp_min_ne : minpoly K (toSeriesFrac (cf v)) ≠ 0 := minpoly.ne_zero hint_v
  have hp_min_eval : Polynomial.aeval (toSeriesFrac (cf v))
      (minpoly K (toSeriesFrac (cf v))) = 0 := minpoly.aeval K _
  rcases isAlgebraic_and_natDegree_minpoly_le_of_aeval_eq_zero hp_min_ne hdeg_v hp_min_eval P Q
    with ⟨_, _, halg_u, hdeg_u⟩
  rw [← hratio] at halg_u hdeg_u
  exact ⟨halg_u, hdeg_u⟩

end Papers.arxiv_2301_09958

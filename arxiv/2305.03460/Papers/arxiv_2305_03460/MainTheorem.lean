module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On a polynomial
   bound for the orbital diameter of primitive affine groups", arXiv:2305.03460 (v1),
   https://arxiv.org/abs/2305.03460v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Papers.arxiv_2305_03460.OrbitalDigraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2305_03460.DiagonalForms
import Papers.arxiv_2305_03460.SubspaceSumset

/-!
# Polynomial Bound on the Orbital Diameter of Primitive Affine Permutation Groups

This module completes under standard Lean axioms the formalization of Saveliy V. Skresanov,
*On a polynomial bound for the orbital diameter of primitive affine groups*
(`arXiv:2305.03460v1`, `main.tex`, Section 1 lines 63–81 and
Section 2 lines 110–116, 139–187), with all public declarations placed strictly inside
`namespace Papers.arxiv_2305_03460`:

1. **Truncated binomial expansion and minimal polynomial of unipotent elements**:
   - `Papers.arxiv_2305_03460.pow_eq_sum_range_choose_mul_sub_one_pow`: for any element $A$ of a
     ring $R$ satisfying $(A - 1)^k = 0$, $A^n = \sum_{i = 0}^{k - 1} \binom{n}{i} (A - 1)^i$.
   - `Papers.arxiv_2305_03460.minpoly_eq_X_sub_one_pow_nilpotencyClass`,
     `Papers.arxiv_2305_03460.natDegree_minpoly_eq_nilpotencyClass`: for any element $A$ of a
     nontrivial $F$-algebra over a field $F$ with $A - 1$ nilpotent of nilpotency class $k$, the
     minimal polynomial of $A$ is $(X - 1)^k$ of degree $k$.
2. **Linear operators of prime order $p$ over $\mathbb{Z}/p\mathbb{Z}$**:
   - `Papers.arxiv_2305_03460.linearIndependent_pow_apply_of_pow_eq_zero`,
     `Papers.arxiv_2305_03460.nilpotencyClass_le_finrank`,
     `Papers.arxiv_2305_03460.sub_one_pow_prime_eq_zero`,
     `Papers.arxiv_2305_03460.two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one`,
     `Papers.arxiv_2305_03460.nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one`,
     `Papers.arxiv_2305_03460.minpoly_eq_X_sub_one_pow_of_pow_prime_eq_one`,
     `Papers.arxiv_2305_03460.natDegree_minpoly_eq_nilpotencyClass_of_pow_prime_eq_one`,
     `Papers.arxiv_2305_03460.existsUnique_sub_one_pow_eq_zero_of_pow_prime_eq_one`: for a
     non-identity linear operator $A \in \mathrm{End}_{\mathbb{F}_p}(V)$ satisfying $A^p = 1$ on a
     finite-dimensional $\mathbb{F}_p$-vector space $V$, $(A - 1)^p = 0$ and the unique minimal
     $k \ge 1$ with $(A - 1)^k = 0$ satisfies $2 \le k \le \mathrm{finrank}_{\mathbb{F}_p}(V)$ and
     equals the degree of $\mathrm{minpoly}_{\mathbb{F}_p}(A) = (X - 1)^k$.
3. **Orbital diameter bounds for primitive affine permutation groups**:
   - `Papers.arxiv_2305_03460.affineOrbitalDiam_le_finrank_mul_pred`:
     $\overrightarrow{\mathrm{diam}}(V, G) \le d(p - 1)$ for every irreducible linear subgroup
     $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ of finite dimension $d$.
   - `Papers.arxiv_2305_03460.two_le_finrank_of_prime_dvd_card`: if $p \mid |G|$ for
     $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$, then $2 \le \mathrm{finrank}_{\mathbb{F}_p}(V)$.
   - `Papers.arxiv_2305_03460.affineOrbitalDiam_le_four_mul_finrank_cube_of_sq_le` and
     `Papers.arxiv_2305_03460.affineOrbitalDiam_le_four_mul_finrank_sq_mul_log_of_sq_le`: when
     $G$ acts irreducibly on $V$, $p \mid |G|$, and $9 d^2 \le p$, both
     $\overrightarrow{\mathrm{diam}}(V, G) \le 4 d^3$ and
     $\overrightarrow{\mathrm{diam}}(V, G) \le 4 d^2 \log d$ hold.
   - `Papers.arxiv_2305_03460.affineOrbitalDiam_le_nine_mul_finrank_cube`:
     $\overrightarrow{\mathrm{diam}}(V, G) \le 9 d^3$ whenever $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$
     is irreducible and $p \mid |G|$.
   - `Papers.arxiv_2305_03460.affineOrbitalDiam_fin_le_nine_mul_cube`: coordinate-space
     specialization on $V = \mathrm{Fin}(d) \to \mathrm{ZMod}(p)$.
   - `Papers.arxiv_2305_03460.orbitalDiam_le_nine_mul_finrank_cube_of_isPermActionEquiv`:
     permutation-equivalence form for an arbitrary group action $(H, \Omega)$ permutationally
     equivalent to $(V \rtimes G, V)$.

## Main declarations

- `Papers.arxiv_2305_03460.pow_eq_sum_range_choose_mul_sub_one_pow`,
  `Papers.arxiv_2305_03460.minpoly_eq_X_sub_one_pow_nilpotencyClass`,
  `Papers.arxiv_2305_03460.natDegree_minpoly_eq_nilpotencyClass`
- `Papers.arxiv_2305_03460.linearIndependent_pow_apply_of_pow_eq_zero`,
  `Papers.arxiv_2305_03460.nilpotencyClass_le_finrank`,
  `Papers.arxiv_2305_03460.sub_one_pow_prime_eq_zero`,
  `Papers.arxiv_2305_03460.two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one`,
  `Papers.arxiv_2305_03460.nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one`,
  `Papers.arxiv_2305_03460.minpoly_eq_X_sub_one_pow_of_pow_prime_eq_one`,
  `Papers.arxiv_2305_03460.natDegree_minpoly_eq_nilpotencyClass_of_pow_prime_eq_one`,
  `Papers.arxiv_2305_03460.existsUnique_sub_one_pow_eq_zero_of_pow_prime_eq_one`
- `Papers.arxiv_2305_03460.affineOrbitalDiam_le_finrank_mul_pred`,
  `Papers.arxiv_2305_03460.two_le_finrank_of_prime_dvd_card`,
  `Papers.arxiv_2305_03460.affineOrbitalDiam_le_four_mul_finrank_cube_of_sq_le`,
  `Papers.arxiv_2305_03460.affineOrbitalDiam_le_four_mul_finrank_sq_mul_log_of_sq_le`,
  `Papers.arxiv_2305_03460.affineOrbitalDiam_le_nine_mul_finrank_cube`,
  `Papers.arxiv_2305_03460.affineOrbitalDiam_fin_le_nine_mul_cube`,
  `Papers.arxiv_2305_03460.orbitalDiam_le_nine_mul_finrank_cube_of_isPermActionEquiv`

## Source correspondence

- `main.tex` (`arXiv:2305.03460v1`):
  - Theorem 1 (`\label{main}`, Section 1 lines 63–67 and Section 2 lines 139–186):
    `Papers.arxiv_2305_03460.affineOrbitalDiam_le_nine_mul_finrank_cube`,
    `Papers.arxiv_2305_03460.affineOrbitalDiam_fin_le_nine_mul_cube`,
    `Papers.arxiv_2305_03460.orbitalDiam_le_nine_mul_finrank_cube_of_isPermActionEquiv`.
  - Section 1 large-characteristic $4 d^2 \log d$ remark (line 80):
    `Papers.arxiv_2305_03460.affineOrbitalDiam_le_four_mul_finrank_sq_mul_log_of_sq_le`.
  - Corollary 1 (`\label{trivial}`, Section 2 lines 110–116):
    `Papers.arxiv_2305_03460.affineOrbitalDiam_le_finrank_mul_pred`.
  - Section 2 unipotent element of order $p$ and minimal polynomial degree $2 \le k \le d$
    (lines 142–145): `Papers.arxiv_2305_03460.sub_one_pow_prime_eq_zero`,
    `Papers.arxiv_2305_03460.two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one`,
    `Papers.arxiv_2305_03460.nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one`,
    `Papers.arxiv_2305_03460.minpoly_eq_X_sub_one_pow_of_pow_prime_eq_one`,
    `Papers.arxiv_2305_03460.natDegree_minpoly_eq_nilpotencyClass_of_pow_prime_eq_one`,
    `Papers.arxiv_2305_03460.existsUnique_sub_one_pow_eq_zero_of_pow_prime_eq_one`.
  - Section 2 truncated binomial expansion of $A^x$ (lines 149–151):
    `Papers.arxiv_2305_03460.pow_eq_sum_range_choose_mul_sub_one_pow`.
  - Section 2 large-characteristic $4 d^3$ bound (lines 147–186):
    `Papers.arxiv_2305_03460.affineOrbitalDiam_le_four_mul_finrank_cube_of_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03460

open AffineGeneralLinearGroup PaperLib
open scoped BigOperators Pointwise Polynomial

/-! ### 1. Truncated binomial expansion and minimal polynomial of unipotent elements -/

section UnipotentPolynomials

/-- **Truncated binomial expansion**: in any ring $R$, if $(A - 1)^k = 0$, then for every
$n \in \mathbb{N}$ one has $A^n = \sum_{i = 0}^{k - 1} \binom{n}{i} (A - 1)^i$. -/
theorem pow_eq_sum_range_choose_mul_sub_one_pow {R : Type*} [Ring R] {A : R} {k : ℕ}
    (hAk : (A - 1) ^ k = 0) (n : ℕ) :
    A ^ n = ∑ i ∈ Finset.range k, (n.choose i : R) * (A - 1) ^ i := by
  have hexp : A ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * (A - 1) ^ i := by
    conv_lhs => rw [← sub_add_cancel A 1]
    rw [(Commute.one_right (A - 1)).add_pow n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, Nat.cast_comm]
  have hleft :
      (∑ i ∈ Finset.range (n + 1), (n.choose i : R) * (A - 1) ^ i) =
        ∑ i ∈ Finset.range (max (n + 1) k), (n.choose i : R) * (A - 1) ^ i := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left (n + 1) k)) fun i _ hi ↦ ?_
    have hni : n < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [Nat.choose_eq_zero_of_lt hni, Nat.cast_zero, zero_mul]
  have hright :
      (∑ i ∈ Finset.range k, (n.choose i : R) * (A - 1) ^ i) =
        ∑ i ∈ Finset.range (max (n + 1) k), (n.choose i : R) * (A - 1) ^ i := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right (n + 1) k)) fun i _ hi ↦ ?_
    have hki : k ≤ i := by
      simp only [Finset.mem_range, not_lt] at hi
      exact hi
    rw [pow_eq_zero_of_le hki hAk, mul_zero]
  exact hexp.trans (hleft.trans hright.symm)

/-- Over a field $F$, if $A$ lies in a nontrivial $F$-algebra $R$ and $A - 1$ is nilpotent, then
$\mathrm{minpoly}_F(A) = (X - 1)^{\mathrm{nilpotencyClass}(A - 1)}$. -/
theorem minpoly_eq_X_sub_one_pow_nilpotencyClass {F R : Type*} [Field F] [Ring R] [Algebra F R]
    [Nontrivial R] {A : R} (hA : IsNilpotent (A - 1)) :
    minpoly F A = (Polynomial.X - 1) ^ nilpotencyClass (A - 1) := by
  set k : ℕ := nilpotencyClass (A - 1)
  have hk_pos : 0 < k := pos_nilpotencyClass_iff.mpr hA
  have hpow0 : (A - 1) ^ k = 0 := pow_nilpotencyClass hA
  have hpred : (A - 1) ^ (k - 1) ≠ 0 := pow_pred_nilpotencyClass hA
  have hX1_eq : (Polynomial.X - 1 : F[X]) = Polynomial.X - Polynomial.C 1 := by simp
  have hmonic : ∀ m : ℕ, ((Polynomial.X - 1 : F[X]) ^ m).Monic := fun m ↦ by
    rw [hX1_eq]
    exact (Polynomial.monic_X_sub_C (1 : F)).pow m
  have haeval : Polynomial.aeval A ((Polynomial.X - 1 : F[X]) ^ k) = 0 := by
    simpa only [map_pow, map_sub, Polynomial.aeval_X, map_one] using hpow0
  have hInt : IsIntegral F A := ⟨(Polynomial.X - 1) ^ k, hmonic k, haeval⟩
  have hprime : Prime (Polynomial.X - 1 : F[X]) := by
    rw [hX1_eq]
    exact (Polynomial.irreducible_X_sub_C (1 : F)).prime
  obtain ⟨m, hmk, hassoc⟩ := (dvd_prime_pow hprime k).mp (minpoly.dvd F A haeval)
  have hmin_eq : minpoly F A = (Polynomial.X - 1) ^ m :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hInt) (hmonic m) hassoc
  have hmk_eq : m = k := by
    refine le_antisymm hmk ?_
    by_contra hlt
    have hm_le : m ≤ k - 1 := by omega
    have hm0 : (A - 1) ^ m = 0 := by
      have h0 := minpoly.aeval F A
      rw [hmin_eq] at h0
      simpa only [map_pow, map_sub, Polynomial.aeval_X, map_one] using h0
    exact hpred (pow_eq_zero_of_le hm_le hm0)
  rw [hmin_eq, hmk_eq]

/-- Over a field $F$, if $A$ lies in a nontrivial $F$-algebra $R$ and $A - 1$ is nilpotent, then
the degree of $\mathrm{minpoly}_F(A)$ equals $\mathrm{nilpotencyClass}(A - 1)$. -/
theorem natDegree_minpoly_eq_nilpotencyClass {F R : Type*} [Field F] [Ring R] [Algebra F R]
    [Nontrivial R] {A : R} (hA : IsNilpotent (A - 1)) :
    (minpoly F A).natDegree = nilpotencyClass (A - 1) := by
  rw [minpoly_eq_X_sub_one_pow_nilpotencyClass hA,
    show (Polynomial.X - 1 : F[X]) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

end UnipotentPolynomials

/-! ### 2. Linear operators of prime order $p$ over $\mathbb{Z}/p\mathbb{Z}$ -/

section NilpotentKrylov

/-- If $N \in \mathrm{End}_F(V)$ over a division ring $F$ satisfies $N^k = 0$ and
$N^{k - 1}(u) \ne 0$, then the Krylov vectors $u, N(u), \dots, N^{k - 1}(u)$ are $F$-linearly
independent. -/
theorem linearIndependent_pow_apply_of_pow_eq_zero {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {N : Module.End F V} {k : ℕ} (hNk : N ^ k = 0)
    {u : V} (hu : (N ^ (k - 1)) u ≠ 0) :
    LinearIndependent F (fun i : Fin k ↦ (N ^ i.val) u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hall : ∀ n : ℕ, ∀ i : Fin k, i.val = n → c i = 0 from fun i ↦ hall i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i₀ hi₀
    have happ := congrArg (fun v : V ↦ (N ^ (k - 1 - i₀.val)) v) hc
    rw [map_zero, map_sum] at happ
    have hsum_single :
        (∑ j : Fin k, (N ^ (k - 1 - i₀.val)) (c j • (N ^ j.val) u)) =
          c i₀ • (N ^ (k - 1)) u := by
      rw [Finset.sum_eq_single i₀]
      · rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
          show k - 1 - i₀.val + i₀.val = k - 1 by omega]
      · intro j _ hj
        rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hj) with hlt | hgt
        · rw [ih j.val (hi₀ ▸ hlt) j rfl, zero_smul, map_zero]
        · rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
            pow_eq_zero_of_le (by omega : k ≤ k - 1 - i₀.val + j.val) hNk,
            LinearMap.zero_apply, smul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ i₀)).elim
    rw [hsum_single, smul_eq_zero] at happ
    exact happ.resolve_right hu

/-- For any nilpotent endomorphism $N \in \mathrm{End}_F(V)$ of a finite-dimensional vector space
over a division ring $F$, $\mathrm{nilpotencyClass}(N) \le \mathrm{finrank}_F(V)$. -/
theorem nilpotencyClass_le_finrank {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : Module.End F V} (hN : IsNilpotent N) :
    nilpotencyClass N ≤ Module.finrank F V := by
  by_cases hsub : Subsingleton V
  · have : Subsingleton (Module.End F V) := inferInstance
    rw [nilpotencyClass_eq_zero_of_subsingleton]
    exact Nat.zero_le _
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hpred : N ^ (nilpotencyClass N - 1) ≠ 0 := pow_pred_nilpotencyClass hN
    obtain ⟨u, hu⟩ : ∃ u : V, (N ^ (nilpotencyClass N - 1)) u ≠ 0 := by
      by_contra! hall
      exact hpred (LinearMap.ext hall)
    have hli := linearIndependent_pow_apply_of_pow_eq_zero (pow_nilpotencyClass hN) hu
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

end NilpotentKrylov

section PrimeOrderEndomorphism

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- For any $\mathbb{F}_p$-linear endomorphism $A \in \mathrm{End}_{\mathbb{F}_p}(V)$ satisfying
$A^p = 1$, one has $(A - 1)^p = 0$. -/
theorem sub_one_pow_prime_eq_zero {A : Module.End (ZMod p) V} (hAp : A ^ p = 1) :
    (A - 1) ^ p = 0 := by
  have hpoly : (Polynomial.X - 1 : (ZMod p)[X]) ^ p = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have heval := congrArg (Polynomial.aeval A) hpoly
  simpa only [map_pow, map_sub, Polynomial.aeval_X, map_one, hAp, sub_self] using heval

/-- If $A \in \mathrm{End}_{\mathbb{F}_p}(V)$ satisfies $A^p = 1$ and $A \ne 1$, then
$2 \le \mathrm{nilpotencyClass}(A - 1)$. -/
theorem two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one {A : Module.End (ZMod p) V}
    (hAp : A ^ p = 1) (hA1 : A ≠ 1) :
    2 ≤ nilpotencyClass (A - 1) := by
  have : Nontrivial (Module.End (ZMod p) V) := ⟨A, 1, hA1⟩
  have hnil : IsNilpotent (A - 1) := ⟨p, sub_one_pow_prime_eq_zero hAp⟩
  have hpos : 0 < nilpotencyClass (A - 1) := pos_nilpotencyClass_iff.mpr hnil
  have hne1 : nilpotencyClass (A - 1) ≠ 1 := by
    rw [Ne, nilpotencyClass_eq_one, sub_eq_zero]
    exact hA1
  omega

/-- On a finite-dimensional $\mathbb{F}_p$-vector space $V$, if
$A \in \mathrm{End}_{\mathbb{F}_p}(V)$ satisfies $A^p = 1$, then
$\mathrm{nilpotencyClass}(A - 1) \le \mathrm{finrank}_{\mathbb{F}_p}(V)$. -/
theorem nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one [FiniteDimensional (ZMod p) V]
    {A : Module.End (ZMod p) V} (hAp : A ^ p = 1) :
    nilpotencyClass (A - 1) ≤ Module.finrank (ZMod p) V :=
  nilpotencyClass_le_finrank ⟨p, sub_one_pow_prime_eq_zero hAp⟩

/-- If $A \in \mathrm{End}_{\mathbb{F}_p}(V)$ satisfies $A^p = 1$ and $A \ne 1$, then the minimal
polynomial of $A$ over $\mathbb{F}_p$ equals $(X - 1)^{\mathrm{nilpotencyClass}(A - 1)}$. -/
theorem minpoly_eq_X_sub_one_pow_of_pow_prime_eq_one {A : Module.End (ZMod p) V}
    (hAp : A ^ p = 1) (hA1 : A ≠ 1) :
    minpoly (ZMod p) A = (Polynomial.X - 1) ^ nilpotencyClass (A - 1) := by
  have : Nontrivial (Module.End (ZMod p) V) := ⟨A, 1, hA1⟩
  exact minpoly_eq_X_sub_one_pow_nilpotencyClass ⟨p, sub_one_pow_prime_eq_zero hAp⟩

/-- If $A \in \mathrm{End}_{\mathbb{F}_p}(V)$ satisfies $A^p = 1$ and $A \ne 1$, then the degree of
the minimal polynomial of $A$ over $\mathbb{F}_p$ equals $\mathrm{nilpotencyClass}(A - 1)$. -/
theorem natDegree_minpoly_eq_nilpotencyClass_of_pow_prime_eq_one {A : Module.End (ZMod p) V}
    (hAp : A ^ p = 1) (hA1 : A ≠ 1) :
    (minpoly (ZMod p) A).natDegree = nilpotencyClass (A - 1) := by
  have : Nontrivial (Module.End (ZMod p) V) := ⟨A, 1, hA1⟩
  exact natDegree_minpoly_eq_nilpotencyClass ⟨p, sub_one_pow_prime_eq_zero hAp⟩

/-- On a finite-dimensional $\mathbb{F}_p$-vector space $V$, for any non-identity endomorphism
$A \in \mathrm{End}_{\mathbb{F}_p}(V)$ with $A^p = 1$, there exists a unique $k \in \mathbb{N}$ such
that $1 \le k$, $(A - 1)^k = 0$, and $(A - 1)^{k - 1} \ne 0$; moreover $2 \le k \le
\mathrm{finrank}_{\mathbb{F}_p}(V)$, $\mathrm{minpoly}_{\mathbb{F}_p}(A) = (X - 1)^k$, and
$\deg(\mathrm{minpoly}_{\mathbb{F}_p}(A)) = k$. -/
theorem existsUnique_sub_one_pow_eq_zero_of_pow_prime_eq_one [FiniteDimensional (ZMod p) V]
    {A : Module.End (ZMod p) V} (hAp : A ^ p = 1) (hA1 : A ≠ 1) :
    ∃! k : ℕ, (1 ≤ k ∧ (A - 1) ^ k = 0 ∧ (A - 1) ^ (k - 1) ≠ 0) ∧
      2 ≤ k ∧ k ≤ Module.finrank (ZMod p) V ∧
      minpoly (ZMod p) A = (Polynomial.X - 1) ^ k ∧
      (minpoly (ZMod p) A).natDegree = k := by
  have : Nontrivial (Module.End (ZMod p) V) := ⟨A, 1, hA1⟩
  have hnil : IsNilpotent (A - 1) := ⟨p, sub_one_pow_prime_eq_zero hAp⟩
  set k : ℕ := nilpotencyClass (A - 1)
  have hk2 : 2 ≤ k := two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one hAp hA1
  refine ⟨k, ⟨⟨by omega, pow_nilpotencyClass hnil, pow_pred_nilpotencyClass hnil⟩,
    hk2, nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one hAp,
    minpoly_eq_X_sub_one_pow_of_pow_prime_eq_one hAp hA1,
    natDegree_minpoly_eq_nilpotencyClass_of_pow_prime_eq_one hAp hA1⟩, ?_⟩
  rintro m ⟨⟨hm1, hm0, hmpred⟩, -⟩
  have hsucc : nilpotencyClass (A - 1) = (m - 1) + 1 :=
    nilpotencyClass_eq_succ_iff.mpr ⟨by rwa [Nat.sub_add_cancel hm1], hmpred⟩
  omega

end PrimeOrderEndomorphism

/-! ### 3. Orbital diameter bounds for primitive affine permutation groups -/

section OrbitalDiameterBounds

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

/-- For an irreducible linear subgroup $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ on a
finite-dimensional $\mathbb{F}_p$-vector space $V$, the directed orbital diameter satisfies
$\overrightarrow{\mathrm{diam}}(V, G) \le \mathrm{finrank}_{\mathbb{F}_p}(V) \cdot (p - 1)$. -/
theorem affineOrbitalDiam_le_finrank_mul_pred
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G) :
    affineOrbitalDiam G ≤ Module.finrank (ZMod p) V * (p - 1) :=
  (affineOrbitalDiam_le_iff_forall_orbit_sumset hG _).mpr fun _ hv ↦
    finrank_mul_pred_nsmul_orbit_union_zero hG hv

private lemma exists_endomorphism_pow_prime_eq_one_of_dvd_card
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)} (hpG : p ∣ Nat.card G) :
    ∃ g : G, ((g : LinearMap.GeneralLinearGroup (ZMod p) V) : Module.End (ZMod p) V) ^ p = 1 ∧
      ((g : LinearMap.GeneralLinearGroup (ZMod p) V) : Module.End (ZMod p) V) ≠ 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : Finite G :=
    Finite.of_injective (fun g : G ↦ (g.1 : V → V)) fun g₁ g₂ h ↦
      Subtype.ext (Units.ext (LinearMap.ext (congrFun h)))
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hpG
  refine ⟨g, ?_, ?_⟩
  · have hgp : g ^ p = 1 := by
      have h := pow_orderOf_eq_one g
      rwa [hg] at h
    rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hgp, Subgroup.coe_one, Units.val_one]
  · intro hA1
    have hg1 : g = 1 := Subtype.ext (Units.ext hA1)
    rw [hg1, orderOf_one] at hg
    exact (Fact.out : p.Prime).ne_one hg.symm

/-- If the prime $p$ divides $|G|$ for a subgroup $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ on a
finite-dimensional $\mathbb{F}_p$-vector space $V$, then $2 \le \mathrm{finrank}_{\mathbb{F}_p}(V)$.
-/
theorem two_le_finrank_of_prime_dvd_card
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)} (hpG : p ∣ Nat.card G) :
    2 ≤ Module.finrank (ZMod p) V := by
  obtain ⟨g, hAp, hA1⟩ := exists_endomorphism_pow_prime_eq_one_of_dvd_card hpG
  exact (two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one hAp hA1).trans
    (nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one hAp)

private lemma karatsuba_step_le_four_mul_sq {k d : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    ⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 ≤ 4 * d ^ 2 := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by
    have hsub : ((k - 1 : ℕ) : ℝ) - 1 = ((k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
      push_cast
      ring
    exact (Real.log_le_sub_one_of_pos hk1_pos).trans_eq hsub
  have hprod_le :
      4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ) ≤ ((4 * (k - 1) * (k - 2) : ℕ) : ℝ) := by
    calc
      4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)
          ≤ 4 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = ((4 * (k - 1) * (k - 2) : ℕ) : ℝ) := by push_cast; ring
  have hfloor :
      ⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ ≤ 4 * (k - 1) * (k - 2) :=
    (Nat.floor_mono hprod_le).trans_eq (Nat.floor_natCast _)
  set r : ℕ := k - 2
  have hk_eq : k = r + 2 := by omega
  have hk1_eq : k - 1 = r + 1 := by omega
  have hrd : r + 2 ≤ d := by omega
  nlinarith

private lemma karatsuba_step_le_four_mul_log {k d : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    ((⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤
      4 * (d : ℝ) * Real.log d := by
  rcases eq_or_lt_of_le (hk2.trans hkd) with hd2 | hd3
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    rw [← hd2]
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    norm_num [Real.log_one] at hlog2 ⊢
    linarith
  · have hd_ge3 : 3 ≤ d := hd3
    have hk1_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    have hlog_k1_nonneg : 0 ≤ Real.log ((k - 1 : ℕ) : ℝ) := Real.log_nonneg hk1_ge1
    have hnonneg : 0 ≤ 4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ) := by positivity
    have hfloor :
        ((⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤
          4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le hnonneg]
    have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log d :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k - 1 ≤ d))
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have hle : k - 1 ≤ d - 1 := by omega
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact (Nat.cast_le.mpr hle).trans_eq hcast
    have hexp1 : Real.exp 1 < (d : ℝ) := by
      have hexp3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact lt_of_lt_of_le hexp3 (by exact_mod_cast hd_ge3)
    have hlogd_gt1 : 1 < Real.log d := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp1
    have hstep1 :
        4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ) ≤ 4 * ((k - 1 : ℕ) : ℝ) * Real.log d :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hstep2 :
        4 * ((k - 1 : ℕ) : ℝ) * Real.log d ≤ 4 * ((d : ℝ) - 1) * Real.log d :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

private lemma exists_karatsuba_orbitalDiam_bound
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G) (hpG : p ∣ Nat.card G)
    (hp : 9 * Module.finrank (ZMod p) V ^ 2 ≤ p) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ Module.finrank (ZMod p) V ∧
      affineOrbitalDiam G ≤
        Module.finrank (ZMod p) V *
          (⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1) := by
  obtain ⟨g, hAp, hA1⟩ := exists_endomorphism_pow_prime_eq_one_of_dvd_card hpG
  set A : Module.End (ZMod p) V :=
    ((g : LinearMap.GeneralLinearGroup (ZMod p) V) : Module.End (ZMod p) V)
  have hnil : IsNilpotent (A - 1) := ⟨p, sub_one_pow_prime_eq_zero hAp⟩
  have : Nontrivial (Module.End (ZMod p) V) := ⟨A, 1, hA1⟩
  set k : ℕ := nilpotencyClass (A - 1)
  have hk2 : 2 ≤ k := two_le_nilpotencyClass_sub_one_of_pow_prime_eq_one hAp hA1
  have hkd : k ≤ Module.finrank (ZMod p) V :=
    nilpotencyClass_sub_one_le_finrank_of_pow_prime_eq_one hAp
  have hAk : (A - 1) ^ k = 0 := pow_nilpotencyClass hnil
  have hAk_pred : (A - 1) ^ (k - 1) ≠ 0 := pow_pred_nilpotencyClass hnil
  set m : ℕ := ⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1
  have hm_gt : 4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ) < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ))
  have hpk : 9 * (k - 1) ^ 2 ≤ p := by
    have hsq : (k - 1) ^ 2 ≤ Module.finrank (ZMod p) V ^ 2 :=
      Nat.pow_le_pow_left (by omega : k - 1 ≤ Module.finrank (ZMod p) V) 2
    exact (Nat.mul_le_mul_left 9 hsq).trans hp
  refine ⟨k, hk2, hkd, (affineOrbitalDiam_le_iff_forall_orbit_sumset hG _).mpr fun v hv ↦ ?_⟩
  have hker_ne_top : LinearMap.ker ((A - 1) ^ (k - 1)) ≠ ⊤ := fun htop ↦
    hAk_pred (LinearMap.ext fun z ↦ LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  obtain ⟨w, hw_orb, hw_nker⟩ := exists_mem_orbit_notMem hG hv hker_ne_top
  have hu_ne : ((A - 1) ^ (k - 1)) w ≠ 0 := LinearMap.mem_ker.not.mp hw_nker
  have hInv : ∀ g' ∈ G, ∀ z ∈ MulAction.orbit G v, g' • z ∈ MulAction.orbit G v := by
    intro g' hg' z hz
    obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hz
    exact MulAction.mem_orbit_iff.mpr ⟨⟨g', hg'⟩ * h, mul_smul (⟨g', hg'⟩ : G) h v⟩
  have hsat : (Module.finrank (ZMod p) V * m) • MulAction.orbit G v = Set.univ := by
    refine nsmul_eq_univ_of_line_subset hG hInv hu_ne (b := (m : ZMod p) • w) fun α ↦ ?_
    obtain ⟨x, hx0, hxmid, hxtop⟩ := exists_sum_val_choose_eq hk2 hpk hm_gt α
    have hop :
        ∑ j : Fin m, A ^ (x j).val =
          (m : ZMod p) • (1 : Module.End (ZMod p) V) + α • (A - 1) ^ (k - 1) := by
      have hexp :
          ∀ j : Fin m, A ^ (x j).val =
            ∑ i ∈ Finset.range k, (((x j).val.choose i : ZMod p)) • (A - 1) ^ i := fun j ↦ by
        rw [pow_eq_sum_range_choose_mul_sub_one_pow hAk ((x j).val)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_natCast (algebraMap (ZMod p) (Module.End (ZMod p) V)), Algebra.smul_def]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hpull :
          (∑ i ∈ Finset.range k, ∑ j : Fin m, (((x j).val.choose i : ZMod p)) • (A - 1) ^ i) =
            ∑ i ∈ Finset.range k,
              (∑ j : Fin m, ((x j).val.choose i : ZMod p)) • (A - 1) ^ i :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul).symm
      rw [hpull, show k = (k - 1) + 1 by omega, Finset.sum_range_succ, hxtop]
      congr 1
      rw [Finset.sum_eq_single 0]
      · rw [hx0, pow_zero]
      · intro i hi hi0
        rw [hxmid i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi), zero_smul]
      · intro h0
        exact (h0 (Finset.mem_range.mpr (by omega))).elim
    have heval := congrArg (fun T : Module.End (ZMod p) V ↦ T w) hop
    simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self] at heval
    rw [← heval]
    refine fin_sum_mem_nsmul (fun j ↦ (A ^ (x j).val) w) fun j ↦ ?_
    have hgw : (A ^ (x j).val) w =
        ((g ^ (x j).val : G) : LinearMap.GeneralLinearGroup (ZMod p) V) • w := by
      change ((((g : LinearMap.GeneralLinearGroup (ZMod p) V) :
        Module.End (ZMod p) V) ^ (x j).val) w) = _
      rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow]
      rfl
    rw [hgw]
    exact hInv _ (g ^ (x j).val).2 w hw_orb
  exact nsmul_union_zero_eq_univ_of_le le_rfl hsat

/-- **Large-characteristic cubic bound**: if $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ acts irreducibly
on a finite-dimensional $\mathbb{F}_p$-vector space $V$, $p \mid |G|$, and
$9 \cdot \mathrm{finrank}_{\mathbb{F}_p}(V)^2 \le p$, then
$\overrightarrow{\mathrm{diam}}(V, G) \le 4 \cdot \mathrm{finrank}_{\mathbb{F}_p}(V)^3$. -/
theorem affineOrbitalDiam_le_four_mul_finrank_cube_of_sq_le
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G) (hpG : p ∣ Nat.card G)
    (hp : 9 * Module.finrank (ZMod p) V ^ 2 ≤ p) :
    affineOrbitalDiam G ≤ 4 * Module.finrank (ZMod p) V ^ 3 := by
  obtain ⟨k, hk2, hkd, hdiam⟩ := exists_karatsuba_orbitalDiam_bound hG hpG hp
  set d : ℕ := Module.finrank (ZMod p) V
  have hm_le : ⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 ≤ 4 * d ^ 2 :=
    karatsuba_step_le_four_mul_sq hk2 hkd
  calc
    affineOrbitalDiam G
        ≤ d * (⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1) := hdiam
    _ ≤ d * (4 * d ^ 2) := Nat.mul_le_mul_left d hm_le
    _ = 4 * d ^ 3 := by ring

/-- **Large-characteristic quasi-quadratic bound**: if $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ acts
irreducibly on a finite-dimensional $\mathbb{F}_p$-vector space $V$, $p \mid |G|$, and
$9 \cdot \mathrm{finrank}_{\mathbb{F}_p}(V)^2 \le p$, then
$\overrightarrow{\mathrm{diam}}(V, G) \le 4 d^2 \log d$ in $\mathbb{R}$, where
$d = \mathrm{finrank}_{\mathbb{F}_p}(V) \ge 2$. -/
theorem affineOrbitalDiam_le_four_mul_finrank_sq_mul_log_of_sq_le
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G) (hpG : p ∣ Nat.card G)
    (hp : 9 * Module.finrank (ZMod p) V ^ 2 ≤ p) :
    (affineOrbitalDiam G : ℝ) ≤
      4 * (Module.finrank (ZMod p) V : ℝ) ^ 2 * Real.log (Module.finrank (ZMod p) V) := by
  obtain ⟨k, hk2, hkd, hdiam⟩ := exists_karatsuba_orbitalDiam_bound hG hpG hp
  set d : ℕ := Module.finrank (ZMod p) V
  have hdiamR :
      (affineOrbitalDiam G : ℝ) ≤
        (d : ℝ) * ((⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdiam
  have hm_log :
      ((⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤
        4 * (d : ℝ) * Real.log d :=
    karatsuba_step_le_four_mul_log hk2 hkd
  calc
    (affineOrbitalDiam G : ℝ)
        ≤ (d : ℝ) * ((⌊4 * ((k - 1 : ℕ) : ℝ) * Real.log (k - 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ) := hdiamR
    _ ≤ (d : ℝ) * (4 * (d : ℝ) * Real.log d) :=
      mul_le_mul_of_nonneg_left hm_log (Nat.cast_nonneg d)
    _ = 4 * (d : ℝ) ^ 2 * Real.log d := by ring

/-- **Polynomial orbital diameter bound for primitive affine permutation groups**: for every prime
$p$, finite-dimensional $\mathbb{F}_p$-vector space $V$, and irreducible linear subgroup
$G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ whose order is divisible by $p$, the directed orbital
diameter satisfies $\overrightarrow{\mathrm{diam}}(V, G) \le 9 \cdot
\mathrm{finrank}_{\mathbb{F}_p}(V)^3$. -/
theorem affineOrbitalDiam_le_nine_mul_finrank_cube
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G) (hpG : p ∣ Nat.card G) :
    affineOrbitalDiam G ≤ 9 * Module.finrank (ZMod p) V ^ 3 := by
  set d : ℕ := Module.finrank (ZMod p) V
  by_cases hp : 9 * d ^ 2 ≤ p
  · exact (affineOrbitalDiam_le_four_mul_finrank_cube_of_sq_le hG hpG hp).trans
      (Nat.mul_le_mul_right (d ^ 3) (by decide : 4 ≤ 9))
  · calc
      affineOrbitalDiam G ≤ d * (p - 1) := affineOrbitalDiam_le_finrank_mul_pred hG
      _ ≤ d * (9 * d ^ 2) := Nat.mul_le_mul_left d (by omega : p - 1 ≤ 9 * d ^ 2)
      _ = 9 * d ^ 3 := by ring

end OrbitalDiameterBounds

section CoordinateSpaceSpecialization

/-- Coordinate-space specialization of `affineOrbitalDiam_le_nine_mul_finrank_cube`: for any prime
$p$, dimension $d \in \mathbb{N}$, and irreducible linear subgroup
$G \le \mathrm{GL}_d(\mathbb{F}_p)$ on $\mathrm{Fin}(d) \to \mathrm{ZMod}(p)$ with $p \mid |G|$,
the directed orbital diameter satisfies $\overrightarrow{\mathrm{diam}}(\mathbb{F}_p^d, G) \le
9 d^3$. -/
theorem affineOrbitalDiam_fin_le_nine_mul_cube
    {p d : ℕ} [Fact p.Prime]
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin d → ZMod p))}
    (hG : IsIrreducibleLinearSubgroup G) (hpG : p ∣ Nat.card G) :
    affineOrbitalDiam G ≤ 9 * d ^ 3 := by
  simpa only [Module.finrank_fin_fun] using affineOrbitalDiam_le_nine_mul_finrank_cube hG hpG

end CoordinateSpaceSpecialization

section PermutationEquivalenceForm

/-- Permutation-equivalence formulation of the affine orbital diameter bound: if an action of a
group $H$ on $\Omega$ is permutationally equivalent to the affine semidirect product
$V \rtimes G$ acting on a finite-dimensional $\mathbb{F}_p$-vector space $V$, where
$G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ acts irreducibly and $p \mid |G|$, then
$\mathrm{orbitalDiam}(H, \Omega) \le 9 \cdot \mathrm{finrank}_{\mathbb{F}_p}(V)^3$. -/
theorem orbitalDiam_le_nine_mul_finrank_cube_of_isPermActionEquiv
    {H Ω : Type*} [Group H] [MulAction H Ω]
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (heq : MulAction.IsPermActionEquiv H Ω (semidirectSubgroup G) V)
    (hG : IsIrreducibleLinearSubgroup G)
    (hpG : p ∣ Nat.card G) :
    MulAction.orbitalDiam H Ω ≤ 9 * Module.finrank (ZMod p) V ^ 3 := by
  rw [MulAction.IsPermActionEquiv.orbitalDiam_eq heq, ← affineOrbitalDiam_def]
  exact affineOrbitalDiam_le_nine_mul_finrank_cube hG hpG

end PermutationEquivalenceForm

end Papers.arxiv_2305_03460

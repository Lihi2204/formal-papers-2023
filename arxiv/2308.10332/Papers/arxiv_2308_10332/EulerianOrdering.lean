module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.GeneralizedEulerian
public import Papers.arxiv_2308_10332.Algebra
public import Papers.arxiv_2308_10332.EulerianClosedForms

/-!
# Generalized Eulerian Boson Operator Ordering Identities

Generalized Eulerian boson operator ordering identities from Robert S. Maier, *Boson Operator
Ordering Identities from Generalized Stirling and Eulerian Numbers* (`arXiv:2308.10332`), proved
under standard Lean axioms:

* Four parametric Eulerian expansion identities in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$,
  expanding scaled powers of single-annihilator words $(x^L D x^R)^n$ in balanced twistings of
  $(x^{L'} D x^{R'})^n$, with membership in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$, reflection and
  homogeneity equivalences, formal adjoint duality under `adjointTilde`, and derivation via the
  symmetric Toscano–Maier identity.
* Four parametric Eulerian expansion identities in $W_{\mathbb{C}}$ for $L, R, L', R' \in
  \mathbb{N}$, obtained by clearing negative powers of $x$ via integer excess shifts and pulling
  back along $W_{\mathbb{C}} \hookrightarrow \tilde W_{\mathbb{C}}$, with direct index-reversal
  equivalences.
* Classical and closed-form boson ordering specializations in $W_{\mathbb{C}}$: expansions of
  $(a^\dagger a)^n$, $(a a^\dagger)^n$, and $(a^\dagger{}^L a a^\dagger{}^R)^n$ ($(L, R) \neq
  (0, 0)$) in twistings of $a^n$; signed-binomial expansions of $(a^\dagger a a^\dagger)^n
  a^\dagger{}^n$ and $a^\dagger{}^n a^n a^\dagger{}^{2n}$ in twistings of $(a^\dagger{}^2 a)^n$;
  and odd-binomial expansions of $2^n a^\dagger{}^n (a^\dagger{}^2 a)^n (a^\dagger{}^2)^n$ in
  twistings of $(a^\dagger{}^3 a)^n$ (both full and truncated over $0 \le k \le \lfloor n / 2
  \rfloor$) with concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2308_10332

open Combinatorics Finset Polynomial

/-! ### 1. Parametric Eulerian expansion identities in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ -/

section ExtendedEulerianIdentities

/-- Single-annihilator word excess $e = L + R - 1 \in \mathbb{C}$ in $\tilde W_{\mathbb{C}}$. -/
def wordExcessComplex (L R : ℂ) : ℂ := L + R - 1

theorem wordExcessComplex_def : wordExcessComplex = fun L R : ℂ ↦ L + R - 1 := by rfl

@[simp, grind =] theorem wordExcessComplex_apply (L R : ℂ) :
    wordExcessComplex L R = L + R - 1 := by rfl

private lemma aeval_eulerOp_add_comp_shift (u : ExtendedWeylComplex) (P : Polynomial ℂ) (r s : ℂ) :
    Polynomial.aeval u (P.comp (X - C r + C s)) = Polynomial.aeval (u - r • 1 + s • 1) P := by
  rw [Polynomial.aeval_comp]; simp [Algebra.algebraMap_eq_smul_one]

/-- Shifted generalized Boole conjugation identity for Eulerian twisting terms in
$\tilde W_{\mathbb{C}}$: evaluating $(x D + \beta(n - k) + r_2)^{\underline{n}, \beta}$ equals
$(x^\beta)^k (x^{1 - \beta - r_2} D x^{r_2})^n (x^\beta)^{n - k}$. -/
theorem aeval_eulerOpTilde_eulerian_twisting (β r₂ : ℂ) (n k : ℕ) (hk : k ≤ n) :
    Polynomial.aeval (xPow 1 * Dx + (β * ((n - k : ℕ) : ℂ) + r₂) • 1)
        (degenerateDescPochhammer ℂ β n) =
      xPow β ^ k * (xPow (1 - β - r₂) * Dx * xPow r₂) ^ n * xPow β ^ (n - k) := by
  have hmid := (majorrole2a_conj β r₂ n).symm.trans (majorrole2a β r₂ n)
  have hsplit1 : xPow (-(β * ((n - k : ℕ) : ℂ) + r₂)) =
      xPow (-β * ((n - k : ℕ) : ℂ)) * xPow (-r₂) := by rw [xPow_mul_xPow]; congr 1; ring
  have hsplit2 : xPow (β * ((n - k : ℕ) : ℂ) + r₂) =
      xPow r₂ * xPow (β * ((n - k : ℕ) : ℂ)) := by rw [xPow_mul_xPow]; congr 1; ring
  rw [majorrole2a_conj, hsplit1, hsplit2]
  have hassoc : (xPow (-β * ((n - k : ℕ) : ℂ)) * xPow (-r₂)) *
        (xPow β ^ n * (xPow (1 - β) * Dx) ^ n) * (xPow r₂ * xPow (β * ((n - k : ℕ) : ℂ))) =
      xPow (-β * ((n - k : ℕ) : ℂ)) *
        (xPow (-r₂) * (xPow β ^ n * (xPow (1 - β) * Dx) ^ n) * xPow r₂) *
        xPow (β * ((n - k : ℕ) : ℂ)) := by simp only [mul_assoc]
  rw [hassoc, hmid, ← mul_assoc (xPow (-β * ((n - k : ℕ) : ℂ))), xPow_pow, xPow_mul_xPow,
    show -β * ((n - k : ℕ) : ℂ) + (n : ℂ) * β = (k : ℂ) * β by rw [Nat.cast_sub hk]; ring,
    ← xPow_pow, show xPow (β * ((n - k : ℕ) : ℂ)) = xPow β ^ (n - k) by rw [xPow_pow, mul_comm]]

/-- Operator polynomial Worpitzky expansion in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ obtained by
substituting $x D + r_1$ into the polynomial Worpitzky identity with $r = r_1 - r_2$. -/
theorem eulerian_aeval_eulerOpTilde_add (α β r₁ r₂ : ℂ) (n : ℕ) :
    ((n.factorial : ℂ) * β ^ n) •
        Polynomial.aeval (xPow 1 * Dx + r₁ • 1) (degenerateDescPochhammer ℂ α n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian α β (r₁ - r₂) n k •
        Polynomial.aeval (xPow 1 * Dx + (β * ((n - k : ℕ) : ℂ) + r₂) • 1)
          (degenerateDescPochhammer ℂ β n) := by
  have hpoly := congrArg (Polynomial.aeval (xPow 1 * Dx + r₁ • 1))
    (Combinatorics.C_mul_degenerateDescPochhammer_eq_sum_generalizedEulerian α β (r₁ - r₂) n)
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    mul_comm (β ^ n), map_sum] at hpoly
  rw [hpoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    aeval_eulerOp_add_comp_shift]
  congr 2; rw [sub_smul, add_smul]; abel_nf

/-- Left-balanced single-annihilator word power $(x^{-(L+R-1)})^n (x^L D x^R)^n$ belongs to
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem left_balanced_word_pow_mem_balancedSubalgebraTilde (L R : ℂ) (n : ℕ) :
    xPow (-(L + R - 1)) ^ n * (xPow L * Dx * xPow R) ^ n ∈ balancedSubalgebraTilde := by
  simpa [show -(L + R - 1) = 1 - L - R by ring] using
    powerfulLemma_mem_balancedSubalgebraTilde L R n

/-- Right-balanced single-annihilator word power $(x^L D x^R)^n (x^{-(L+R-1)})^n$ belongs to
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem right_balanced_word_pow_mem_balancedSubalgebraTilde (L R : ℂ) (n : ℕ) :
    (xPow L * Dx * xPow R) ^ n * xPow (-(L + R - 1)) ^ n ∈ balancedSubalgebraTilde := by
  have h := powerfulLemma_mem_balancedSubalgebraTilde (1 - R) (1 - L) n
  rw [powerfulLemma (1 - R) (1 - L) n] at h
  simpa [show 1 - (1 - L) = L by ring, show 1 - (1 - R) = R by ring,
    show 1 - R + (1 - L) - 1 = -(L + R - 1) by ring] using h

/-- Individual Eulerian twisting summand $(x^{-(L'+R'-1)})^k (x^{L'} D x^{R'})^n
(x^{-(L'+R'-1)})^{n-k}$ ($k \le n$) belongs to $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem eulerian_twisting_mem_balancedSubalgebraTilde (L' R' : ℂ) {n k : ℕ} (hk : k ≤ n) :
    xPow (-(L' + R' - 1)) ^ k * (xPow L' * Dx * xPow R') ^ n *
      xPow (-(L' + R' - 1)) ^ (n - k) ∈ balancedSubalgebraTilde := by
  have hrew := aeval_eulerOpTilde_eulerian_twisting (-(L' + R' - 1)) R' n k hk
  rw [show 1 - -(L' + R' - 1) - R' = L' by ring] at hrew
  rw [← hrew]; exact aeval_eulerOpTilde_add_mem_balancedSubalgebraTilde _ _

/-- Reflected Eulerian twisting summand $(x^{-(L'+R'-1)})^{n-k} (x^{L'} D x^{R'})^n
(x^{-(L'+R'-1)})^k$ ($k \le n$) belongs to $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem eulerian_twisting_reflect_mem_balancedSubalgebraTilde (L' R' : ℂ) {n k : ℕ}
    (hk : k ≤ n) :
    xPow (-(L' + R' - 1)) ^ (n - k) * (xPow L' * Dx * xPow R') ^ n *
      xPow (-(L' + R' - 1)) ^ k ∈ balancedSubalgebraTilde := by
  simpa [Nat.sub_sub_self hk] using
    eulerian_twisting_mem_balancedSubalgebraTilde L' R' (Nat.sub_le n k)

private lemma eulerian_reflect_sum_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α e' r : ℂ) (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), generalizedEulerian α (-e') r n k • f k =
      (-1 : ℂ) ^ n •
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian α e' (e' + r) n k • f (n - k) := by
  rw [← Finset.sum_range_reflect, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, smul_smul]; congr 1
  have href := Combinatorics.generalizedEulerian_sub hkn α (-e') r
  have hhom := Combinatorics.generalizedEulerian_homogeneity (-1 : ℂ) α e' (e' + r) n k
  rw [show (-1 : ℂ) * α = -α by ring, show (-1 : ℂ) * e' = -e' by ring,
    show (-1 : ℂ) * (e' + r) = -e' - r by ring] at hhom
  exact href.trans hhom

private lemma neg_pow_smul_iff {M : Type*} [AddCommGroup M] [Module ℂ M]
    (e' : ℂ) (n : ℕ) (w u v : M) (huv : u = (-1 : ℂ) ^ n • v) :
    (((n.factorial : ℂ) * (-e') ^ n) • w = u) ↔ (((n.factorial : ℂ) * e' ^ n) • w = v) := by
  have hlhs : ((n.factorial : ℂ) * (-e') ^ n) • w =
      (-1 : ℂ) ^ n • (((n.factorial : ℂ) * e' ^ n) • w) := by
    rw [smul_smul]; congr 1; rw [show -e' = (-1 : ℂ) * e' by ring, mul_pow]; ring
  rw [hlhs, huv]
  have hunit : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact ⟨fun h ↦ by
      have h' := congrArg (fun z ↦ ((-1 : ℂ) ^ n)⁻¹ • z) h
      rwa [smul_smul ((-1 : ℂ) ^ n)⁻¹, smul_smul ((-1 : ℂ) ^ n)⁻¹, inv_mul_cancel₀ hunit,
        one_smul, one_smul] at h',
    fun h ↦ by rw [h]⟩

/-- **First generalized Eulerian expansion identity in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$**:
for $L, R, L', R' \in \mathbb{C}$ and $n \in \mathbb{N}$, with $e = L + R - 1$ and
$e' = L' + R' - 1$,
$$n! (-e')^n (x^{-e})^n (x^L D x^R)^n =
  \sum_{k=0}^n E_{n,k}(-e, -e'; R - R') (x^{-e'})^k (x^{L'} D x^{R'})^n (x^{-e'})^{n-k}.$$ -/
theorem secondMain_2a (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    ((n.factorial : ℂ) * (-e') ^ n) • (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) (-e') (R - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k)) := by
  dsimp only; set e := L + R - 1; set e' := L' + R' - 1
  have h := eulerian_aeval_eulerOpTilde_add (-e) (-e') R R' n
  rw [majorrole2a (-e) R n, show 1 - -e - R = L by dsimp only [e]; ring] at h
  rw [h]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [aeval_eulerOpTilde_eulerian_twisting (-e') R' n k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    show 1 - -e' - R' = L' by dsimp only [e']; ring]

/-- Equivalence by homogeneity and reflection symmetry (via index reversal $k \mapsto n - k$)
between the first and second generalized Eulerian expansion identities in
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ for fixed parameters $L, R, L', R'$ and degree $n$. -/
theorem secondMain_2a_iff_2b (L R L' R' : ℂ) (n : ℕ) :
    (let e := L + R - 1; let e' := L' + R' - 1
      ((n.factorial : ℂ) * (-e') ^ n) • (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) (-e') (R - R') n k •
          (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))) ↔
    (let e := L + R - 1; let e' := L' + R' - 1
      ((n.factorial : ℂ) * e' ^ n) • (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) e' (R + L' - 1) n k •
          (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k)) := by
  dsimp only; let e := L + R - 1; let e' := L' + R' - 1
  refine neg_pow_smul_iff e' n _ _ _ ?_
  rw [eulerian_reflect_sum_smul (-e) e' (R - R') n
    (fun k ↦ xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    show e' + (R - R') = R + L' - 1 by dsimp only [e']; ring]

/-- **Second generalized Eulerian expansion identity in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$**:
for $L, R, L', R' \in \mathbb{C}$ and $n \in \mathbb{N}$, with $e = L + R - 1$ and
$e' = L' + R' - 1$,
$$n! (e')^n (x^{-e})^n (x^L D x^R)^n =
  \sum_{k=0}^n E_{n,k}(-e, e'; R + L' - 1) (x^{-e'})^{n-k} (x^{L'} D x^{R'})^n (x^{-e'})^k.$$ -/
theorem secondMain_2b (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    ((n.factorial : ℂ) * e' ^ n) • (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) e' (R + L' - 1) n k •
        (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k) :=
  (secondMain_2a_iff_2b L R L' R' n).mp (secondMain_2a L R L' R' n)

/-- Equivalence by homogeneity and reflection symmetry (via index reversal $k \mapsto n - k$)
between the third and fourth generalized Eulerian expansion identities in
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ for fixed parameters $L, R, L', R'$ and degree $n$. -/
theorem secondMain_2c_iff_2d (L R L' R' : ℂ) (n : ℕ) :
    (let e := L + R - 1; let e' := L' + R' - 1
      ((n.factorial : ℂ) * (-e') ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian e (-e') (1 - L - R') n k •
          (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))) ↔
    (let e := L + R - 1; let e' := L' + R' - 1
      ((n.factorial : ℂ) * e' ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian e e' (L' - L) n k •
          (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k)) := by
  dsimp only; let e := L + R - 1; let e' := L' + R' - 1
  refine neg_pow_smul_iff e' n _ _ _ ?_
  rw [eulerian_reflect_sum_smul e e' (1 - L - R') n
    (fun k ↦ xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    show e' + (1 - L - R') = L' - L by dsimp only [e']; ring]

/-- **Third generalized Eulerian expansion identity in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$**:
for $L, R, L', R' \in \mathbb{C}$ and $n \in \mathbb{N}$, with $e = L + R - 1$ and
$e' = L' + R' - 1$,
$$n! (-e')^n (x^L D x^R)^n (x^{-e})^n =
  \sum_{k=0}^n E_{n,k}(e, -e'; 1 - L - R') (x^{-e'})^k (x^{L'} D x^{R'})^n (x^{-e'})^{n-k}.$$ -/
theorem secondMain_2c (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    ((n.factorial : ℂ) * (-e') ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian e (-e') (1 - L - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k)) := by
  dsimp only; have h2a := secondMain_2a (1 - R) (1 - L) L' R' n; dsimp only at h2a
  have hpow := powerfulLemma (1 - R) (1 - L) n
  rw [show 1 - (1 - R) - (1 - L) = L + R - 1 by ring, show 1 - (1 - L) = L by ring,
    show 1 - (1 - R) = R by ring, show 1 - R + (1 - L) - 1 = -(L + R - 1) by ring] at hpow
  rwa [show -(1 - R + (1 - L) - 1) = L + R - 1 by ring, hpow] at h2a

/-- **Fourth generalized Eulerian expansion identity in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$**:
for $L, R, L', R' \in \mathbb{C}$ and $n \in \mathbb{N}$, with $e = L + R - 1$ and
$e' = L' + R' - 1$,
$$n! (e')^n (x^L D x^R)^n (x^{-e})^n =
  \sum_{k=0}^n E_{n,k}(e, e'; L' - L) (x^{-e'})^{n-k} (x^{L'} D x^{R'})^n (x^{-e'})^k.$$ -/
theorem secondMain_2d (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    ((n.factorial : ℂ) * e' ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian e e' (L' - L) n k •
        (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k) :=
  (secondMain_2c_iff_2d L R L' R' n).mp (secondMain_2c L R L' R' n)

/-- Formal adjoint action on an Eulerian twisting summand: `adjointTilde` reverses the left and
right powers of $x^{-e'}$ and swaps $(L', R') \leftrightarrow (R', L')$ with sign $(-1)^n$. -/
theorem adjointTilde_eulerian_twisting (e' L' R' : ℂ) (n k : ℕ) :
    adjointTilde (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k)) =
      (-1 : ℂ) ^ n • (xPow (-e') ^ (n - k) * (xPow R' * Dx * xPow L') ^ n * xPow (-e') ^ k) := by
  rw [adjointTilde_mul, adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow,
    adjointTilde_pow, adjointTilde_pow, adjointTilde_xPow, smul_mul_assoc, mul_smul_comm]
  simp only [mul_assoc]

/-- Adjoint duality between the first and fourth generalized Eulerian expansion identities in
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$: applying `adjointTilde` to both sides of the first
identity at $(R, L, R', L')$ is equivalent to the fourth identity at $(L, R, L', R')$. -/
theorem adjointTilde_secondMain_2a_iff_2d (L R L' R' : ℂ) (n : ℕ) :
    (let e := R + L - 1; let e' := R' + L' - 1
      adjointTilde (((n.factorial : ℂ) * (-e') ^ n) •
          (xPow (-e) ^ n * (xPow R * Dx * xPow L) ^ n)) =
        adjointTilde (∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) (-e') (L - L') n k •
          (xPow (-e') ^ k * (xPow R' * Dx * xPow L') ^ n * xPow (-e') ^ (n - k)))) ↔
    (let e := L + R - 1; let e' := L' + R' - 1
      ((n.factorial : ℂ) * e' ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian e e' (L' - L) n k •
          (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k)) := by
  dsimp only; rw [show R + L - 1 = L + R - 1 by ring, show R' + L' - 1 = L' + R' - 1 by ring]
  set e := L + R - 1; set e' := L' + R' - 1
  have hlhs : adjointTilde (((n.factorial : ℂ) * (-e') ^ n) •
        (xPow (-e) ^ n * (xPow R * Dx * xPow L) ^ n)) =
      ((n.factorial : ℂ) * e' ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) := by
    rw [map_smul, adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
      adjointTilde_xPow, smul_mul_assoc, smul_smul]; congr 1
    rw [show -e' = (-1 : ℂ) * e' by ring, mul_pow]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (n.factorial : ℂ) * e' ^ n * hsq
  have hrhs : adjointTilde (∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (-e) (-e') (L - L') n k •
          (xPow (-e') ^ k * (xPow R' * Dx * xPow L') ^ n * xPow (-e') ^ (n - k))) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian e e' (L' - L) n k •
        (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, adjointTilde_eulerian_twisting, smul_smul, mul_comm _ ((-1 : ℂ) ^ n)]; congr 1
    have hhom := Combinatorics.generalizedEulerian_homogeneity (-1 : ℂ) (-e) (-e') (L - L') n k
    rw [show (-1 : ℂ) * -e = e by ring, show (-1 : ℂ) * -e' = e' by ring,
      show (-1 : ℂ) * (L - L') = L' - L by ring] at hhom
    exact hhom.symm
  rw [hlhs, hrhs]

/-- Adjoint duality between the second and third generalized Eulerian expansion identities in
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$: applying `adjointTilde` to both sides of the second
identity at $(R, L, R', L')$ is equivalent to the third identity at $(L, R, L', R')$. -/
theorem adjointTilde_secondMain_2b_iff_2c (L R L' R' : ℂ) (n : ℕ) :
    (let e := R + L - 1; let e' := R' + L' - 1
      adjointTilde (((n.factorial : ℂ) * e' ^ n) •
          (xPow (-e) ^ n * (xPow R * Dx * xPow L) ^ n)) =
        adjointTilde (∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) e' (L + R' - 1) n k •
          (xPow (-e') ^ (n - k) * (xPow R' * Dx * xPow L') ^ n * xPow (-e') ^ k))) ↔
    (let e := L + R - 1; let e' := L' + R' - 1
      ((n.factorial : ℂ) * (-e') ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
        ∑ k ∈ Finset.range (n + 1), generalizedEulerian e (-e') (1 - L - R') n k •
          (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))) := by
  dsimp only; rw [show R + L - 1 = L + R - 1 by ring, show R' + L' - 1 = L' + R' - 1 by ring]
  set e := L + R - 1; set e' := L' + R' - 1
  have hlhs : adjointTilde (((n.factorial : ℂ) * e' ^ n) •
        (xPow (-e) ^ n * (xPow R * Dx * xPow L) ^ n)) =
      ((n.factorial : ℂ) * (-e') ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) := by
    rw [map_smul, adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
      adjointTilde_xPow, smul_mul_assoc, smul_smul]; congr 1
    rw [show -e' = (-1 : ℂ) * e' by ring, mul_pow]; ring
  have hrhs : adjointTilde (∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (-e) e' (L + R' - 1) n k •
          (xPow (-e') ^ (n - k) * (xPow R' * Dx * xPow L') ^ n * xPow (-e') ^ k)) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian e (-e') (1 - L - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hadj := adjointTilde_eulerian_twisting e' R' L' n (n - k)
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] at hadj
    rw [map_smul, hadj, smul_smul, mul_comm _ ((-1 : ℂ) ^ n)]; congr 1
    have hhom := Combinatorics.generalizedEulerian_homogeneity (-1 : ℂ) (-e) e' (L + R' - 1) n k
    rw [show (-1 : ℂ) * -e = e by ring, show (-1 : ℂ) * e' = -e' by ring,
      show (-1 : ℂ) * (L + R' - 1) = 1 - L - R' by ring] at hhom
    exact hhom.symm
  rw [hlhs, hrhs]

/-- Bundled four-identity generalized Eulerian expansion theorem in
$\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ together with membership of both left- and right-balanced
word powers in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem secondMain_all (L R L' R' : ℂ) (n : ℕ) :
    let e := L + R - 1; let e' := L' + R' - 1
    xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n ∈ balancedSubalgebraTilde ∧
    (xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n ∈ balancedSubalgebraTilde ∧
    (((n.factorial : ℂ) * (-e') ^ n) • (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) (-e') (R - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))) ∧
    (((n.factorial : ℂ) * e' ^ n) • (xPow (-e) ^ n * (xPow L * Dx * xPow R) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian (-e) e' (R + L' - 1) n k •
        (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k)) ∧
    (((n.factorial : ℂ) * (-e') ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian e (-e') (1 - L - R') n k •
        (xPow (-e') ^ k * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ (n - k))) ∧
    (((n.factorial : ℂ) * e' ^ n) • ((xPow L * Dx * xPow R) ^ n * xPow (-e) ^ n) =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian e e' (L' - L) n k •
        (xPow (-e') ^ (n - k) * (xPow L' * Dx * xPow R') ^ n * xPow (-e') ^ k)) :=
  ⟨left_balanced_word_pow_mem_balancedSubalgebraTilde L R n,
    right_balanced_word_pow_mem_balancedSubalgebraTilde L R n,
    secondMain_2a L R L' R' n, secondMain_2b L R L' R' n,
    secondMain_2c L R L' R' n, secondMain_2d L R L' R' n⟩

end ExtendedEulerianIdentities

/-! ### 2. Parametric Eulerian expansion identities in $W_{\mathbb{C}}$ -/

section WeylEulerianIdentities

/-- Integer excess $e = L + R - 1 \in \mathbb{Z}$ of $(a^\dagger)^L a (a^\dagger)^R$. -/
def wordExcessNat (L R : ℕ) : ℤ := (L : ℤ) + (R : ℤ) - 1

theorem wordExcessNat_def : wordExcessNat = fun L R : ℕ ↦ (L : ℤ) + (R : ℤ) - 1 := by rfl

@[simp, grind =] theorem wordExcessNat_apply (L R : ℕ) :
    wordExcessNat L R = (L : ℤ) + (R : ℤ) - 1 := by rfl

/-- Complex cast of `wordExcessNat`: `(wordExcessNat L R : ℂ) = L + R - 1`. -/
theorem wordExcessNat_cast_complex (L R : ℕ) :
    (wordExcessNat L R : ℂ) = (L : ℂ) + (R : ℂ) - 1 := by simp

/-- Three-way excess shift $E = \max(e, e', 0) \in \mathbb{N}$ clearing negative powers of $x$. -/
def eulerianShiftMax3 (e e' : ℤ) : ℕ := (max e (max e' 0)).toNat

theorem eulerianShiftMax3_def :
    eulerianShiftMax3 = fun e e' : ℤ ↦ (max e (max e' 0)).toNat := by rfl

@[simp, grind =] theorem eulerianShiftMax3_apply (e e' : ℤ) :
    eulerianShiftMax3 e e' = (max e (max e' 0)).toNat := by rfl

/-- Two-way excess shift $E = \max(e', 0) \in \mathbb{N}$ clearing negative powers of $x$. -/
def eulerianShiftMax2 (e' : ℤ) : ℕ := (max e' 0).toNat

theorem eulerianShiftMax2_def : eulerianShiftMax2 = fun e' : ℤ ↦ (max e' 0).toNat := by rfl

@[simp, grind =] theorem eulerianShiftMax2_apply (e' : ℤ) :
    eulerianShiftMax2 e' = (max e' 0).toNat := by rfl

/-- Integer cast of `eulerianShiftMax3`: equals $\max(e, \max(e', 0))$ with no truncation. -/
theorem eulerianShiftMax3_cast_int (e e' : ℤ) :
    (eulerianShiftMax3 e e' : ℤ) = max e (max e' 0) := by
  rw [eulerianShiftMax3_apply, Int.toNat_of_nonneg]; omega

/-- Integer cast of `eulerianShiftMax2`: equals $\max(e', 0)$ with no truncation. -/
theorem eulerianShiftMax2_cast_int (e' : ℤ) : (eulerianShiftMax2 e' : ℤ) = max e' 0 := by
  rw [eulerianShiftMax2_apply, Int.toNat_of_nonneg]; omega

/-- First upper-bound property $e \le \max(e, e', 0)$ for `eulerianShiftMax3`. -/
theorem le_eulerianShiftMax3_fst (e e' : ℤ) : e ≤ (eulerianShiftMax3 e e' : ℤ) := by
  rw [eulerianShiftMax3_cast_int]; omega

/-- Second upper-bound property $e' \le \max(e, e', 0)$ for `eulerianShiftMax3`. -/
theorem le_eulerianShiftMax3_snd (e e' : ℤ) : e' ≤ (eulerianShiftMax3 e e' : ℤ) := by
  rw [eulerianShiftMax3_cast_int]; omega

/-- Upper-bound property $e' \le \max(e', 0)$ for `eulerianShiftMax2`. -/
theorem le_eulerianShiftMax2 (e' : ℤ) : e' ≤ (eulerianShiftMax2 e' : ℤ) := by
  rw [eulerianShiftMax2_cast_int]; omega

/-- Exact complex cast of non-negative shifted differences $((E - d).\mathrm{toNat} : \mathbb{C})
= E - d$ whenever $d \le E$. -/
theorem sub_toNat_cast_complex {E : ℕ} {d : ℤ} (hd : d ≤ (E : ℤ)) :
    (((E : ℤ) - d).toNat : ℂ) = (E : ℂ) - (d : ℂ) := by
  exact_mod_cast (Int.toNat_of_nonneg (by omega) : (((E : ℤ) - d).toNat : ℤ) = (E : ℤ) - d)

private lemma toExtendedWeylComplex_adag_pow (m : ℕ) :
    toExtendedWeylComplex (adag ^ m) = xPow (m : ℂ) := by
  rw [map_pow, toExtendedWeylComplex_adag, xPow_pow, mul_one]

private lemma toExtendedWeylComplex_word_pow (L R n : ℕ) :
    toExtendedWeylComplex ((adag ^ L * a * adag ^ R) ^ n) =
      (xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n := by
  rw [map_pow, map_mul, map_mul, toExtendedWeylComplex_adag_pow, toExtendedWeylComplex_a,
    toExtendedWeylComplex_adag_pow]

private lemma xPow_shift_left_mul_xPow_neg_pow {E n k : ℕ} (hk : k ≤ n) {d : ℤ} (hd : d ≤ E) :
    xPow (E : ℂ) ^ n * xPow (-(d : ℂ)) ^ k =
      xPow (E : ℂ) ^ (n - k) * xPow ((((E : ℤ) - d).toNat : ℂ)) ^ k := by
  rw [xPow_pow, xPow_pow, xPow_mul_xPow, xPow_pow, xPow_pow, xPow_mul_xPow,
    sub_toNat_cast_complex hd, Nat.cast_sub hk]; congr 1; ring

private lemma xPow_neg_pow_mul_xPow_shift_right {E n k : ℕ} (hk : k ≤ n) {d : ℤ} (hd : d ≤ E) :
    xPow (-(d : ℂ)) ^ (n - k) * xPow (E : ℂ) ^ n =
      xPow ((((E : ℤ) - d).toNat : ℂ)) ^ (n - k) * xPow (E : ℂ) ^ k := by
  rw [xPow_pow, xPow_pow, xPow_mul_xPow, xPow_pow, xPow_pow, xPow_mul_xPow,
    sub_toNat_cast_complex hd, Nat.cast_sub hk]; congr 1; ring

private lemma xPow_shift_mul_xPow_neg_pow {E n : ℕ} {d : ℤ} (hd : d ≤ E) :
    xPow (E : ℂ) ^ n * xPow (-(d : ℂ)) ^ n = xPow ((((E : ℤ) - d).toNat : ℂ)) ^ n := by
  simpa using xPow_shift_left_mul_xPow_neg_pow (le_refl n) hd

private lemma xPow_neg_pow_mul_xPow_shift {E n : ℕ} {d : ℤ} (hd : d ≤ E) :
    xPow (-(d : ℂ)) ^ n * xPow (E : ℂ) ^ n = xPow ((((E : ℤ) - d).toNat : ℂ)) ^ n := by
  simpa using xPow_neg_pow_mul_xPow_shift_right (Nat.zero_le n) hd

private lemma toExtendedWeylComplex_twisting (EL L' R' ER : ℕ) (e' : ℤ) {n k : ℕ} (hk : k ≤ n)
    (hEL : e' ≤ (EL : ℤ)) (hER : e' ≤ (ER : ℤ)) :
    xPow (EL : ℂ) ^ n * (xPow (-(e' : ℂ)) ^ k * (xPow (L' : ℂ) * Dx * xPow (R' : ℂ)) ^ n *
        xPow (-(e' : ℂ)) ^ (n - k)) * xPow (ER : ℂ) ^ n =
      toExtendedWeylComplex ((adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
        (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
          (adag ^ ER) ^ k) := by
  have hmap : toExtendedWeylComplex ((adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
        (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
          (adag ^ ER) ^ k) =
      (xPow (EL : ℂ) ^ (n - k) * xPow ((((EL : ℤ) - e').toNat : ℂ)) ^ k) *
        (xPow (L' : ℂ) * Dx * xPow (R' : ℂ)) ^ n *
        (xPow ((((ER : ℤ) - e').toNat : ℂ)) ^ (n - k) * xPow (ER : ℂ) ^ k) := by
    rw [map_mul, map_mul, map_mul, map_mul, toExtendedWeylComplex_word_pow,
      map_pow, toExtendedWeylComplex_adag_pow, map_pow, toExtendedWeylComplex_adag_pow,
      map_pow, toExtendedWeylComplex_adag_pow, map_pow, toExtendedWeylComplex_adag_pow]
    simp only [mul_assoc]
  rw [hmap, ← xPow_shift_left_mul_xPow_neg_pow hk hEL, ← xPow_neg_pow_mul_xPow_shift_right hk hER]
  simp only [mul_assoc]

private lemma pullback_left_weyl {L R EL ER n : ℕ} {e : ℤ} {c : ℂ} {f : ℕ → ℂ}
    {g : ℕ → WeylComplex} {h : ℕ → ExtendedWeylComplex} (hEL : e ≤ (EL : ℤ))
    (hmain : (c * (n.factorial : ℂ)) •
        (xPow (-(e : ℂ)) ^ n * (xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n) =
      ∑ k ∈ Finset.range (n + 1), f k • h k)
    (htw : ∀ k ≤ n, xPow (EL : ℂ) ^ n * h k * xPow (ER : ℂ) ^ n = toExtendedWeylComplex (g k)) :
    ((n.factorial : ℂ) * c) • ((adag ^ ((EL : ℤ) - e).toNat) ^ n *
        (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER) ^ n) =
      ∑ k ∈ Finset.range (n + 1), f k • g k := by
  apply toExtendedWeylComplex_injective
  have hmul := congrArg (fun w ↦ xPow (EL : ℂ) ^ n * w * xPow (ER : ℂ) ^ n) hmain
  have hlhs : toExtendedWeylComplex (((n.factorial : ℂ) * c) •
        ((adag ^ ((EL : ℤ) - e).toNat) ^ n * (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER) ^ n)) =
      xPow (EL : ℂ) ^ n * ((c * (n.factorial : ℂ)) •
        (xPow (-(e : ℂ)) ^ n * (xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n)) * xPow (ER : ℂ) ^ n := by
    rw [mul_comm (n.factorial : ℂ) c, map_smul, map_mul, map_mul, toExtendedWeylComplex_word_pow,
      map_pow, toExtendedWeylComplex_adag_pow, map_pow, toExtendedWeylComplex_adag_pow,
      ← xPow_shift_mul_xPow_neg_pow (E := EL) (d := e) hEL, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  rw [hlhs, hmul, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc,
    htw k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma pullback_right_weyl {L R EL ER n : ℕ} {e : ℤ} {c : ℂ} {f : ℕ → ℂ}
    {g : ℕ → WeylComplex} {h : ℕ → ExtendedWeylComplex} (hER : e ≤ (ER : ℤ))
    (hmain : (c * (n.factorial : ℂ)) •
        ((xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n * xPow (-(e : ℂ)) ^ n) =
      ∑ k ∈ Finset.range (n + 1), f k • h k)
    (htw : ∀ k ≤ n, xPow (EL : ℂ) ^ n * h k * xPow (ER : ℂ) ^ n = toExtendedWeylComplex (g k)) :
    ((n.factorial : ℂ) * c) • ((adag ^ EL) ^ n * (adag ^ L * a * adag ^ R) ^ n *
        (adag ^ ((ER : ℤ) - e).toNat) ^ n) =
      ∑ k ∈ Finset.range (n + 1), f k • g k := by
  apply toExtendedWeylComplex_injective
  have hmul := congrArg (fun w ↦ xPow (EL : ℂ) ^ n * w * xPow (ER : ℂ) ^ n) hmain
  have hlhs : toExtendedWeylComplex (((n.factorial : ℂ) * c) • ((adag ^ EL) ^ n *
        (adag ^ L * a * adag ^ R) ^ n * (adag ^ ((ER : ℤ) - e).toNat) ^ n)) =
      xPow (EL : ℂ) ^ n * ((c * (n.factorial : ℂ)) •
        ((xPow (L : ℂ) * Dx * xPow (R : ℂ)) ^ n * xPow (-(e : ℂ)) ^ n)) * xPow (ER : ℂ) ^ n := by
    rw [mul_comm (n.factorial : ℂ) c, map_smul, map_mul, map_mul, toExtendedWeylComplex_word_pow,
      map_pow, toExtendedWeylComplex_adag_pow, map_pow, toExtendedWeylComplex_adag_pow,
      ← xPow_neg_pow_mul_xPow_shift (E := ER) (d := e) hER, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  rw [hlhs, hmul, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc,
    htw k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- **First generalized Eulerian expansion identity in $W_{\mathbb{C}}$**: for
$L, R, L', R', n \in \mathbb{N}$, with $e = L + R - 1$, $e' = L' + R' - 1$,
$E_L = \max(e, e', 0)$, and $E_R = \max(e', 0)$,
$$n! (-e')^n (a^\dagger{}^{E_L - e})^n (a^\dagger{}^L a a^\dagger{}^R)^n (a^\dagger{}^{E_R})^n =
  \sum_{k=0}^n E_{n,k}(-e, -e'; R - R') (a^\dagger{}^{E_L})^{n-k}
    (a^\dagger{}^{E_L - e'})^k (a^\dagger{}^{L'} a a^\dagger{}^{R'})^n
    (a^\dagger{}^{E_R - e'})^{n-k} (a^\dagger{}^{E_R})^k.$$ -/
theorem powerfulEulerian_1a (L R L' R' n : ℕ) :
    let e := wordExcessNat L R; let e' := wordExcessNat L' R'
    let EL := eulerianShiftMax3 e e'; let ER := eulerianShiftMax2 e'
    ((n.factorial : ℂ) * (-(e' : ℂ)) ^ n) • ((adag ^ ((EL : ℤ) - e).toNat) ^ n *
        (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (-(e : ℂ)) (-(e' : ℂ)) ((R : ℂ) - (R' : ℂ)) n k •
          ((adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
            (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
              (adag ^ ER) ^ k) := by
  dsimp only; let e := wordExcessNat L R; let e' := wordExcessNat L' R'
  have h2a := secondMain_2a (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n; dsimp only at h2a
  rw [← wordExcessNat_cast_complex L R, ← wordExcessNat_cast_complex L' R',
    mul_comm (n.factorial : ℂ)] at h2a
  exact pullback_left_weyl (le_eulerianShiftMax3_fst e e') h2a fun k hk ↦
    toExtendedWeylComplex_twisting _ L' R' _ e' hk
      (le_eulerianShiftMax3_snd e e') (le_eulerianShiftMax2 e')

/-- Direct equivalence by homogeneity and reflection symmetry (via index reversal $k \mapsto
n - k$) between the first and second generalized Eulerian expansion identities in
$W_{\mathbb{C}}$. -/
theorem powerfulEulerian_1a_iff_1b (L R L' R' n : ℕ) :
    (let e := wordExcessNat L R; let e' := wordExcessNat L' R'
      let EL := eulerianShiftMax3 e e'; let ER := eulerianShiftMax2 e'
      ((n.factorial : ℂ) * (-(e' : ℂ)) ^ n) • ((adag ^ ((EL : ℤ) - e).toNat) ^ n *
          (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER) ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          generalizedEulerian (-(e : ℂ)) (-(e' : ℂ)) ((R : ℂ) - (R' : ℂ)) n k •
            ((adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
              (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
                (adag ^ ER) ^ k)) ↔
    (let e := wordExcessNat L R; let e' := wordExcessNat L' R'
      let EL := eulerianShiftMax3 e e'; let ER := eulerianShiftMax2 e'
      ((n.factorial : ℂ) * (e' : ℂ) ^ n) • ((adag ^ ((EL : ℤ) - e).toNat) ^ n *
          (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER) ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          generalizedEulerian (-(e : ℂ)) (e' : ℂ) ((R : ℂ) + (L' : ℂ) - 1) n k •
            ((adag ^ EL) ^ k * (adag ^ ((EL : ℤ) - e').toNat) ^ (n - k) *
              (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ k *
                (adag ^ ER) ^ (n - k))) := by
  dsimp only; let e := wordExcessNat L R; let e' := wordExcessNat L' R'
  let EL := eulerianShiftMax3 e e'; let ER := eulerianShiftMax2 e'
  refine neg_pow_smul_iff (e' : ℂ) n _ _ _ ?_
  rw [eulerian_reflect_sum_smul (-(e : ℂ)) (e' : ℂ) ((R : ℂ) - (R' : ℂ)) n
    (fun k ↦ (adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
      (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
        (adag ^ ER) ^ k)]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    show (e' : ℂ) + ((R : ℂ) - (R' : ℂ)) = (R : ℂ) + (L' : ℂ) - 1 by
      dsimp only [e']; rw [wordExcessNat_cast_complex]; ring]

/-- **Second generalized Eulerian expansion identity in $W_{\mathbb{C}}$**: for
$L, R, L', R', n \in \mathbb{N}$, with $e = L + R - 1$, $e' = L' + R' - 1$,
$E_L = \max(e, e', 0)$, and $E_R = \max(e', 0)$,
$$n! (e')^n (a^\dagger{}^{E_L - e})^n (a^\dagger{}^L a a^\dagger{}^R)^n (a^\dagger{}^{E_R})^n =
  \sum_{k=0}^n E_{n,k}(-e, e'; R + L' - 1) (a^\dagger{}^{E_L})^k
    (a^\dagger{}^{E_L - e'})^{n-k} (a^\dagger{}^{L'} a a^\dagger{}^{R'})^n
    (a^\dagger{}^{E_R - e'})^k (a^\dagger{}^{E_R})^{n-k}.$$ -/
theorem powerfulEulerian_1b (L R L' R' n : ℕ) :
    let e := wordExcessNat L R; let e' := wordExcessNat L' R'
    let EL := eulerianShiftMax3 e e'; let ER := eulerianShiftMax2 e'
    ((n.factorial : ℂ) * (e' : ℂ) ^ n) • ((adag ^ ((EL : ℤ) - e).toNat) ^ n *
        (adag ^ L * a * adag ^ R) ^ n * (adag ^ ER) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (-(e : ℂ)) (e' : ℂ) ((R : ℂ) + (L' : ℂ) - 1) n k •
          ((adag ^ EL) ^ k * (adag ^ ((EL : ℤ) - e').toNat) ^ (n - k) *
            (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ k *
              (adag ^ ER) ^ (n - k)) := by
  dsimp only; let e := wordExcessNat L R; let e' := wordExcessNat L' R'
  have h2b := secondMain_2b (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n; dsimp only at h2b
  rw [← wordExcessNat_cast_complex L R, ← wordExcessNat_cast_complex L' R',
    mul_comm (n.factorial : ℂ)] at h2b
  exact pullback_left_weyl (le_eulerianShiftMax3_fst e e') h2b fun k hk ↦ by
    have htw := toExtendedWeylComplex_twisting (eulerianShiftMax3 e e') L' R'
      (eulerianShiftMax2 e') e' (Nat.sub_le n k)
      (le_eulerianShiftMax3_snd e e') (le_eulerianShiftMax2 e')
    rwa [Nat.sub_sub_self hk] at htw

/-- **Third generalized Eulerian expansion identity in $W_{\mathbb{C}}$**: for
$L, R, L', R', n \in \mathbb{N}$, with $e = L + R - 1$, $e' = L' + R' - 1$,
$E_L = \max(e', 0)$, and $E_R = \max(e, e', 0)$,
$$n! (-e')^n (a^\dagger{}^{E_L})^n (a^\dagger{}^L a a^\dagger{}^R)^n (a^\dagger{}^{E_R - e})^n =
  \sum_{k=0}^n E_{n,k}(e, -e'; 1 - L - R') (a^\dagger{}^{E_L})^{n-k}
    (a^\dagger{}^{E_L - e'})^k (a^\dagger{}^{L'} a a^\dagger{}^{R'})^n
    (a^\dagger{}^{E_R - e'})^{n-k} (a^\dagger{}^{E_R})^k.$$ -/
theorem powerfulEulerian_2a (L R L' R' n : ℕ) :
    let e := wordExcessNat L R; let e' := wordExcessNat L' R'
    let EL := eulerianShiftMax2 e'; let ER := eulerianShiftMax3 e e'
    ((n.factorial : ℂ) * (-(e' : ℂ)) ^ n) • ((adag ^ EL) ^ n * (adag ^ L * a * adag ^ R) ^ n *
        (adag ^ ((ER : ℤ) - e).toNat) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (e : ℂ) (-(e' : ℂ)) (1 - (L : ℂ) - (R' : ℂ)) n k •
          ((adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
            (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
              (adag ^ ER) ^ k) := by
  dsimp only; let e := wordExcessNat L R; let e' := wordExcessNat L' R'
  have h2c := secondMain_2c (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n; dsimp only at h2c
  rw [← wordExcessNat_cast_complex L R, ← wordExcessNat_cast_complex L' R',
    mul_comm (n.factorial : ℂ)] at h2c
  exact pullback_right_weyl (le_eulerianShiftMax3_fst e e') h2c fun k hk ↦
    toExtendedWeylComplex_twisting _ L' R' _ e' hk
      (le_eulerianShiftMax2 e') (le_eulerianShiftMax3_snd e e')

/-- Direct equivalence by homogeneity and reflection symmetry (via index reversal $k \mapsto
n - k$) between the third and fourth generalized Eulerian expansion identities in
$W_{\mathbb{C}}$. -/
theorem powerfulEulerian_2a_iff_2b (L R L' R' n : ℕ) :
    (let e := wordExcessNat L R; let e' := wordExcessNat L' R'
      let EL := eulerianShiftMax2 e'; let ER := eulerianShiftMax3 e e'
      ((n.factorial : ℂ) * (-(e' : ℂ)) ^ n) • ((adag ^ EL) ^ n * (adag ^ L * a * adag ^ R) ^ n *
          (adag ^ ((ER : ℤ) - e).toNat) ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          generalizedEulerian (e : ℂ) (-(e' : ℂ)) (1 - (L : ℂ) - (R' : ℂ)) n k •
            ((adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
              (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
                (adag ^ ER) ^ k)) ↔
    (let e := wordExcessNat L R; let e' := wordExcessNat L' R'
      let EL := eulerianShiftMax2 e'; let ER := eulerianShiftMax3 e e'
      ((n.factorial : ℂ) * (e' : ℂ) ^ n) • ((adag ^ EL) ^ n * (adag ^ L * a * adag ^ R) ^ n *
          (adag ^ ((ER : ℤ) - e).toNat) ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          generalizedEulerian (e : ℂ) (e' : ℂ) ((L' : ℂ) - (L : ℂ)) n k •
            ((adag ^ EL) ^ k * (adag ^ ((EL : ℤ) - e').toNat) ^ (n - k) *
              (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ k *
                (adag ^ ER) ^ (n - k))) := by
  dsimp only; let e := wordExcessNat L R; let e' := wordExcessNat L' R'
  let EL := eulerianShiftMax2 e'; let ER := eulerianShiftMax3 e e'
  refine neg_pow_smul_iff (e' : ℂ) n _ _ _ ?_
  rw [eulerian_reflect_sum_smul (e : ℂ) (e' : ℂ) (1 - (L : ℂ) - (R' : ℂ)) n
    (fun k ↦ (adag ^ EL) ^ (n - k) * (adag ^ ((EL : ℤ) - e').toNat) ^ k *
      (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ (n - k) *
        (adag ^ ER) ^ k)]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    show (e' : ℂ) + (1 - (L : ℂ) - (R' : ℂ)) = (L' : ℂ) - (L : ℂ) by
      dsimp only [e']; rw [wordExcessNat_cast_complex]; ring]

/-- **Fourth generalized Eulerian expansion identity in $W_{\mathbb{C}}$**: for
$L, R, L', R', n \in \mathbb{N}$, with $e = L + R - 1$, $e' = L' + R' - 1$,
$E_L = \max(e', 0)$, and $E_R = \max(e, e', 0)$,
$$n! (e')^n (a^\dagger{}^{E_L})^n (a^\dagger{}^L a a^\dagger{}^R)^n (a^\dagger{}^{E_R - e})^n =
  \sum_{k=0}^n E_{n,k}(e, e'; L' - L) (a^\dagger{}^{E_L})^k
    (a^\dagger{}^{E_L - e'})^{n-k} (a^\dagger{}^{L'} a a^\dagger{}^{R'})^n
    (a^\dagger{}^{E_R - e'})^k (a^\dagger{}^{E_R})^{n-k}.$$ -/
theorem powerfulEulerian_2b (L R L' R' n : ℕ) :
    let e := wordExcessNat L R; let e' := wordExcessNat L' R'
    let EL := eulerianShiftMax2 e'; let ER := eulerianShiftMax3 e e'
    ((n.factorial : ℂ) * (e' : ℂ) ^ n) • ((adag ^ EL) ^ n * (adag ^ L * a * adag ^ R) ^ n *
        (adag ^ ((ER : ℤ) - e).toNat) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (e : ℂ) (e' : ℂ) ((L' : ℂ) - (L : ℂ)) n k •
          ((adag ^ EL) ^ k * (adag ^ ((EL : ℤ) - e').toNat) ^ (n - k) *
            (adag ^ L' * a * adag ^ R') ^ n * (adag ^ ((ER : ℤ) - e').toNat) ^ k *
              (adag ^ ER) ^ (n - k)) := by
  dsimp only; let e := wordExcessNat L R; let e' := wordExcessNat L' R'
  have h2d := secondMain_2d (L : ℂ) (R : ℂ) (L' : ℂ) (R' : ℂ) n; dsimp only at h2d
  rw [← wordExcessNat_cast_complex L R, ← wordExcessNat_cast_complex L' R',
    mul_comm (n.factorial : ℂ)] at h2d
  exact pullback_right_weyl (le_eulerianShiftMax3_fst e e') h2d fun k hk ↦ by
    have htw := toExtendedWeylComplex_twisting (eulerianShiftMax2 e') L' R'
      (eulerianShiftMax3 e e') e' (Nat.sub_le n k)
      (le_eulerianShiftMax2 e') (le_eulerianShiftMax3_snd e e')
    rwa [Nat.sub_sub_self hk] at htw

end WeylEulerianIdentities

/-! ### 3. Classical and closed-form boson ordering specializations -/

section ExplicitOrderingApplications

/-- General single-annihilator word expansion in twistings of $a^n$: for $(L, R) \neq (0, 0)$ and
all $n \in \mathbb{N}$,
$$n! (a^\dagger{}^L a a^\dagger{}^R)^n =
  (a^\dagger{}^{L + R - 1})^n \sum_{k=0}^n E_{n,k}(1 - L - R, 1; R)
    a^\dagger{}^k a^n a^\dagger{}^{n-k}.$$ -/
theorem eulerian_word_pow_eq_twistings_of_a_pow {L R : ℕ} (hLR : (L, R) ≠ (0, 0)) (n : ℕ) :
    (n.factorial : ℂ) • (adag ^ L * a * adag ^ R) ^ n =
      (adag ^ (L + R - 1)) ^ n * ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (1 - (L : ℂ) - (R : ℂ)) 1 (R : ℂ) n k •
          (adag ^ k * a ^ n * adag ^ (n - k)) := by
  have h1le : 1 ≤ L + R := by by_contra hlt; exact hLR (Prod.ext (by omega) (by omega))
  have h := powerfulEulerian_1a L R 0 0 n; dsimp only at h
  have he : wordExcessNat L R = ((L + R - 1 : ℕ) : ℤ) := by rw [wordExcessNat_apply]; omega
  have he' : wordExcessNat 0 0 = -1 := by decide
  have hEL : eulerianShiftMax3 (wordExcessNat L R) (wordExcessNat 0 0) = L + R - 1 := by
    rw [he, he', eulerianShiftMax3_apply]; omega
  have hER : eulerianShiftMax2 (wordExcessNat 0 0) = 0 := by decide
  rw [hEL, hER, he, he', show (((L + R - 1 : ℕ) : ℤ) - ((L + R - 1 : ℕ) : ℤ)).toNat = 0 by simp,
    show (((L + R - 1 : ℕ) : ℤ) - (-1 : ℤ)).toNat = L + R by omega,
    show (((0 : ℕ) : ℤ) - (-1 : ℤ)).toNat = 1 by decide] at h
  simp only [Int.cast_neg, Int.cast_one, neg_neg, one_pow, mul_one, pow_zero, one_mul,
    Nat.cast_zero, sub_zero, pow_one] at h
  rw [show -(((L + R - 1 : ℕ) : ℤ) : ℂ) = 1 - (L : ℂ) - (R : ℂ) by
    rw [Int.cast_natCast, Nat.cast_sub h1le]; push_cast; ring] at h
  rw [h, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_smul_comm]; congr 1
  have hpow_left : (adag ^ (L + R - 1)) ^ (n - k) * (adag ^ (L + R)) ^ k =
      (adag ^ (L + R - 1)) ^ n * adag ^ k := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 1
    have hsplit : L + R = (L + R - 1) + 1 := by omega
    calc (L + R - 1) * (n - k) + (L + R) * k
        = (L + R - 1) * (n - k) + ((L + R - 1) + 1) * k := by rw [← hsplit]
      _ = (L + R - 1) * ((n - k) + k) + k := by ring
      _ = (L + R - 1) * n + k := by rw [Nat.sub_add_cancel hkn]
  rw [hpow_left]; simp only [mul_assoc]

/-- Equivalent positive-sum form ($1 \le L + R$) of the general single-annihilator word expansion
in twistings of $a^n$. -/
theorem eulerian_word_pow_eq_twistings_of_a_pow_of_one_le {L R : ℕ} (hLR : 1 ≤ L + R) (n : ℕ) :
    (n.factorial : ℂ) • (adag ^ L * a * adag ^ R) ^ n =
      (adag ^ (L + R - 1)) ^ n * ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian (1 - (L : ℂ) - (R : ℂ)) 1 (R : ℂ) n k •
          (adag ^ k * a ^ n * adag ^ (n - k)) :=
  eulerian_word_pow_eq_twistings_of_a_pow (by rintro ⟨rfl, rfl⟩; omega) n

/-- **Classical Eulerian boson identity for $(a^\dagger a)^n$** in terms of $E_{n,k}(0, 1; 0)$:
$$n! (a^\dagger a)^n = \sum_{k=0}^n E_{n,k}(0, 1; 0) a^\dagger{}^k a^n a^\dagger{}^{n-k}.$$ -/
theorem eulerian_adag_mul_a_pow (n : ℕ) :
    (n.factorial : ℂ) • (adag * a) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedEulerian (0 : ℂ) 1 0 n k • (adag ^ k * a ^ n * adag ^ (n - k)) := by
  simpa using eulerian_word_pow_eq_twistings_of_a_pow (L := 1) (R := 0) (by decide) n

/-- **Classical Eulerian boson identity for $(a a^\dagger)^n$** in terms of $E_{n,k}(0, 1; 1)$:
$$n! (a a^\dagger)^n = \sum_{k=0}^n E_{n,k}(0, 1; 1) a^\dagger{}^k a^n a^\dagger{}^{n-k}.$$ -/
theorem eulerian_a_mul_adag_pow (n : ℕ) :
    (n.factorial : ℂ) • (a * adag) ^ n = ∑ k ∈ Finset.range (n + 1),
      generalizedEulerian (0 : ℂ) 1 1 n k • (adag ^ k * a ^ n * adag ^ (n - k)) := by
  simpa using eulerian_word_pow_eq_twistings_of_a_pow (L := 0) (R := 1) (by decide) n

/-- **Classical Eulerian boson identity for $(a a^\dagger)^n$** in terms of classical Eulerian
numbers $\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle$:
$$n! (a a^\dagger)^n = \sum_{k=0}^n \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle
  a^\dagger{}^k a^n a^\dagger{}^{n-k}.$$ -/
theorem eulerian_a_mul_adag_pow_eq_eulerianNumber (n : ℕ) :
    (n.factorial : ℂ) • (a * adag) ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.eulerianNumber k : ℂ) • (adag ^ k * a ^ n * adag ^ (n - k)) := by
  rw [eulerian_a_mul_adag_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Combinatorics.generalizedEulerian_zero_one_one]

/-- **Signed-binomial Eulerian expansion of $(a^\dagger a a^\dagger)^n a^\dagger{}^n$** in
twistings of $(a^\dagger{}^2 a)^n$:
$$(a^\dagger a a^\dagger)^n a^\dagger{}^n =
  \sum_{k=0}^n (-1)^{n-k} \binom{n+1}{k} a^\dagger{}^{n-k} (a^\dagger{}^2 a)^n a^\dagger{}^k.$$ -/
theorem eulerian_adag_a_adag_pow_mul_adag_pow (n : ℕ) :
    (adag * a * adag) ^ n * adag ^ n = ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (n - k) * ((n + 1).choose k : ℂ)) •
        (adag ^ (n - k) * (adag ^ 2 * a) ^ n * adag ^ k) := by
  have h := powerfulEulerian_1a 1 1 2 0 n; dsimp only at h
  rw [show wordExcessNat 1 1 = 1 by decide, show wordExcessNat 2 0 = 1 by decide,
    show eulerianShiftMax3 1 1 = 1 by decide, show eulerianShiftMax2 1 = 1 by decide] at h
  simp only [Int.cast_one, sub_self, Int.toNat_zero, pow_zero, one_pow, one_mul, mul_one, pow_one,
    Nat.cast_one, Nat.cast_zero, sub_zero] at h
  have hc0 : (n.factorial : ℂ) * (-1 : ℂ) ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero n (by norm_num))
  have hdiv := congrArg (fun w ↦ ((n.factorial : ℂ) * (-1 : ℂ) ^ n)⁻¹ • w) h
  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, Finset.smul_sum] at hdiv
  rw [hdiv]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_smul]; congr 1
  have hval := generalizedEulerian_neg_one_neg_one_one_div (K := ℂ)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rwa [div_eq_inv_mul, mul_comm ((-1 : ℂ) ^ n)] at hval

/-- **Tait–Toscano–Viskov normal-ordered corollary**: rewriting $(a^\dagger a a^\dagger)^n =
a^\dagger{}^n a^n a^\dagger{}^n$ yields
$$a^\dagger{}^n a^n a^\dagger{}^{2n} =
  \sum_{k=0}^n (-1)^{n-k} \binom{n+1}{k} a^\dagger{}^{n-k} (a^\dagger{}^2 a)^n a^\dagger{}^k.$$ -/
theorem eulerian_adag_pow_a_pow_adag_two_mul_pow (n : ℕ) :
    adag ^ n * a ^ n * adag ^ (2 * n) = ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (n - k) * ((n + 1).choose k : ℂ)) •
        (adag ^ (n - k) * (adag ^ 2 * a) ^ n * adag ^ k) := by
  rw [show adag ^ n * a ^ n * adag ^ (2 * n) = (adag * a * adag) ^ n * adag ^ n by
    rw [taitToscanoViskov_weyl, mul_assoc (adag ^ n * a ^ n), ← pow_add, two_mul],
    eulerian_adag_a_adag_pow_mul_adag_pow]

/-- **Odd-binomial Eulerian expansion** of
$2^n a^\dagger{}^n (a^\dagger{}^2 a)^n (a^\dagger{}^2)^n$ in twistings of $(a^\dagger{}^3 a)^n$:
$$2^n a^\dagger{}^n (a^\dagger{}^2 a)^n (a^\dagger{}^2)^n =
  \sum_{k=0}^n \binom{n+1}{2k+1} (a^\dagger{}^2)^k (a^\dagger{}^3 a)^n (a^\dagger{}^2)^{n-k}.$$ -/
theorem eulerian_adag_two_a_pow_in_adag_three_a_pow (n : ℕ) :
    ((2 : ℂ) ^ n) • (adag ^ n * (adag ^ 2 * a) ^ n * (adag ^ 2) ^ n) =
      ∑ k ∈ Finset.range (n + 1), (((n + 1).choose (2 * k + 1) : ℂ)) •
        ((adag ^ 2) ^ k * (adag ^ 3 * a) ^ n * (adag ^ 2) ^ (n - k)) := by
  have h := powerfulEulerian_1a 2 0 3 0 n; dsimp only at h
  rw [show wordExcessNat 2 0 = 1 by decide, show wordExcessNat 3 0 = 2 by decide,
    show eulerianShiftMax3 1 2 = 2 by decide, show eulerianShiftMax2 2 = 2 by decide,
    show (((2 : ℕ) : ℤ) - 1).toNat = 1 by decide,
    show (((2 : ℕ) : ℤ) - 2).toNat = 0 by decide] at h
  simp only [Int.cast_one, Int.cast_ofNat, pow_zero, one_pow, pow_one, mul_one, Nat.cast_zero,
    sub_self] at h; rw [← Finset.sum_range_reflect] at h
  have hc0 : (n.factorial : ℂ) * (-1 : ℂ) ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero n (by norm_num))
  have hlhs_scale : ((n.factorial : ℂ) * (-1 : ℂ) ^ n)⁻¹ * ((n.factorial : ℂ) * (-2 : ℂ) ^ n) =
      (2 : ℂ) ^ n := by
    rw [show (n.factorial : ℂ) * (-2 : ℂ) ^ n =
        ((n.factorial : ℂ) * (-1 : ℂ) ^ n) * (2 : ℂ) ^ n by
      rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by norm_num, mul_pow]; ring,
      ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hdiv := congrArg (fun w ↦ ((n.factorial : ℂ) * (-1 : ℂ) ^ n)⁻¹ • w) h
  rw [smul_smul, hlhs_scale, Finset.smul_sum] at hdiv; rw [hdiv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, smul_smul]; congr 1
  rw [generalizedEulerian_neg_one_neg_two_zero_sub hkn,
    mul_comm ((-1 : ℂ) ^ n) (n.factorial : ℂ), ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

/-- Truncated summation form over $0 \le k \le \lfloor n / 2 \rfloor$ of the odd-binomial Eulerian
expansion of $2^n a^\dagger{}^n (a^\dagger{}^2 a)^n (a^\dagger{}^2)^n$. -/
theorem eulerian_adag_two_a_pow_in_adag_three_a_pow_half (n : ℕ) :
    ((2 : ℂ) ^ n) • (adag ^ n * (adag ^ 2 * a) ^ n * (adag ^ 2) ^ n) =
      ∑ k ∈ Finset.range (n / 2 + 1), (((n + 1).choose (2 * k + 1) : ℂ)) •
        ((adag ^ 2) ^ k * (adag ^ 3 * a) ^ n * (adag ^ 2) ^ (n - k)) := by
  rw [eulerian_adag_two_a_pow_in_adag_three_a_pow]; symm
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
      have hlt := Finset.mem_range.mp hk; omega)) fun k hk hnot ↦ ?_
  simp only [Finset.mem_range] at hk hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < 2 * k + 1)]; simp

/-! ### 4. Concrete non-vacuity and small-$n$ witnesses -/

/-- Concrete small-$n$ non-vacuity witnesses in $W_{\mathbb{C}}$: for $n = 2$,
$2! (a a^\dagger)^2 = a^2 (a^\dagger)^2 + a^\dagger a^2 a^\dagger$,
$2^2 (a^\dagger)^2 (a^\dagger{}^2 a)^2 (a^\dagger)^4 =
3 (a^\dagger{}^3 a)^2 (a^\dagger)^4 + (a^\dagger)^2 (a^\dagger{}^3 a)^2 (a^\dagger)^2$, and
$a^\dagger{}^2 a^2 a^\dagger{}^4 \neq 0$. -/
theorem exists_eulerian_ordering_witness :
    (2 : ℂ) • (a * adag) ^ 2 = a ^ 2 * adag ^ 2 + adag * a ^ 2 * adag ∧
    ((4 : ℂ) • (adag ^ 2 * (adag ^ 2 * a) ^ 2 * (adag ^ 2) ^ 2) =
      (3 : ℂ) • ((adag ^ 3 * a) ^ 2 * (adag ^ 2) ^ 2) +
        (adag ^ 2 * (adag ^ 3 * a) ^ 2 * adag ^ 2)) ∧
    adag ^ 2 * a ^ 2 * adag ^ 4 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := eulerian_a_mul_adag_pow_eq_eulerianNumber 2
    rw [show (2 : ℕ).factorial = 2 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, show (2 : ℕ).eulerianNumber 0 = 1 by decide,
      show (2 : ℕ).eulerianNumber 1 = 1 by decide,
      show (2 : ℕ).eulerianNumber 2 = 0 by decide] at h; simpa using h
  · have h := eulerian_adag_two_a_pow_in_adag_three_a_pow_half 2
    rw [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [Nat.choose] at h; simpa using h
  · intro h0; have hpbw := congrArg (fun w ↦ WeylAlgebra.pbwCoeff w 6 2) h0
    have hnorm : adag ^ 2 * a ^ 2 * adag ^ 4 =
        adag ^ 6 * a ^ 2 + (8 : ℂ) • (adag ^ 5 * a) + (12 : ℂ) • adag ^ 4 := by
      rw [mul_assoc (adag ^ 2), a_pow_mul_adag_pow 2 4, show min 2 4 + 1 = 3 by decide,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.choose, Nat.factorial, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
        ← pow_add]
    rw [hnorm, WeylAlgebra.pbwCoeff_add, WeylAlgebra.pbwCoeff_add, WeylAlgebra.pbwCoeff_smul,
      WeylAlgebra.pbwCoeff_smul, WeylAlgebra.pbwCoeff_zero] at hpbw
    have hp1 : WeylAlgebra.pbwCoeff (adag ^ 6 * a ^ 2) 6 2 = 1 := by
      rw [adag_def, a_def, WeylAlgebra.pbwCoeff_X_pow_mul_D_pow]; simp
    have hp2 : WeylAlgebra.pbwCoeff (adag ^ 5 * a) 6 2 = 0 := by
      rw [adag_def, a_def, show WeylAlgebra.D ℂ () = WeylAlgebra.D ℂ () ^ 1 by simp,
        WeylAlgebra.pbwCoeff_X_pow_mul_D_pow]; simp
    have hp3 : WeylAlgebra.pbwCoeff (adag ^ 4) 6 2 = 0 := by
      rw [adag_def, show WeylAlgebra.X ℂ () ^ 4 =
        WeylAlgebra.X ℂ () ^ 4 * WeylAlgebra.D ℂ () ^ 0 by simp,
        WeylAlgebra.pbwCoeff_X_pow_mul_D_pow]; simp
    rw [hp1, hp2, hp3] at hpbw; norm_num at hpbw
end ExplicitOrderingApplications

end Papers.arxiv_2308_10332

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.OutsideMM
public import Papers.arxiv_2310_10162.MonomialBent

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Splits

/-!
# Algebraic $(P_1)$ Property of Inversion and Errata Counterexamples

This module establishes the algebraic $(P_1)$ properties of finite-field inversion
$y \mapsto y^{2^m - 2}$, exposes finite-field trace and primitive-element helpers used by
`Papers.arxiv_2310_10162.FieldExamples`, and proves the two errata counterexamples from
Sections 3 and 4 of Polujan, Pasalic, Kudin, and Zhang (`arXiv:2310.10162v1`), inside
`namespace Papers.arxiv_2310_10162` under standard Lean axioms:

1. **Inversion-power $(P_1)$ properties** (`Papers.arxiv_2310_10162.hasPropertyP1_inv_pow`,
   `Papers.arxiv_2310_10162.hasStrongPropertyP1_inv_pow`):
   Over any finite field $F \cong \mathbb{F}_{2^m}$ ($m \ge 3$), $y \mapsto y^{2^m - 2} = y^{-1}$
   satisfies `HasPropertyP1`, and when $m$ is odd it satisfies pointwise `HasStrongPropertyP1`.
2. **Counterexample to unamended Theorem 3.1**
   (`Papers.arxiv_2310_10162.theorem33_counterexample_gf32`):
   Over $F = \mathbb{F}_{2^5}$ ($m = 5 > 3$), $\pi_1(y) = \pi_3(y) = y^{30}$,
   $\pi_2(y) = a y^{30}$ ($a \in \mathbb{F}_{2^5} \setminus \{0, 1\}$), $h_1 = h_2 = 0$,
   $h_3 = 1$, $s = 1$ ($h_4 = 0$, $\pi_4 = \pi_2$) satisfy $(\mathcal{A}_5)$, pointwise strong
   $(P_1)$ for $\pi_1, \pi_2, \pi_3, \pi_1 + \pi_2$, `HasNoComponentLinearStructureField` for
   $\pi_1 + \pi_2$, and the dual bent condition, yet $f \in \mathcal{M}^{\#}$ via the explicit
   6-dimensional $\mathcal{M}$-subspace
   $(\mathbb{F}_2^5 \times \{0\} \times \{(0, 0)\}) \oplus \langle (0, 0, 1, 0) \rangle$.
3. **Counterexample to Theorem 4.2's first sentence**
   (`Papers.arxiv_2310_10162.theorem43_counterexample_gf16`):
   Over $F = \mathbb{F}_{2^4}$ ($a^4 + a + 1 = 0$), with $s = 3 = 2^0(2^1 + 1)$
   ($i = 1 \notin \{0, 2\}$) and $\delta = a$ (a non-cube in $\mathbb{F}_{2^4}$),
   $x \mapsto \mathrm{Tr}(a x^3)$ is nonzero yet admits no nonzero linear structure.

## Main declarations

- `Papers.arxiv_2310_10162.inv_pow_eq_inv`,
  `Papers.arxiv_2310_10162.hasStrongPropertyP1_scale`,
  `Papers.arxiv_2310_10162.exists_root_of_dvd_X_pow_sub_X`,
  `Papers.arxiv_2310_10162.trace_eq_sum_frob`,
  `Papers.arxiv_2310_10162.exists_prim_gf16`: finite-field inversion, root, trace, and
  $\mathbb{F}_{2^4}$ primitive-element helpers.
- `Papers.arxiv_2310_10162.hasPropertyP1_inv_pow`,
  `Papers.arxiv_2310_10162.hasStrongPropertyP1_inv_pow`,
  `Papers.arxiv_2310_10162.hasPropertyP1_and_not_hasStrongPropertyP1_mul_inv_pow_gf16`: $(P_1)$,
  strong $(P_1)$, and failure of pointwise strong $(P_1)$ on $\mathbb{F}_{2^4}$ for inversion
  $y \mapsto y^{2^m - 2}$.
- `Papers.arxiv_2310_10162.theorem33_counterexample_gf32`: counterexample to unamended
  Theorem 3.1 on $\mathbb{F}_{2^5}$.
- `Papers.arxiv_2310_10162.theorem43_counterexample_gf16`: counterexample to Theorem 4.2's
  first sentence on $\mathbb{F}_{2^4}$.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):

- Section 3, Definition 2 and Example 2 inversion $(P_1)$ property:
  `hasPropertyP1_inv_pow`, `hasStrongPropertyP1_inv_pow`,
  `hasPropertyP1_and_not_hasStrongPropertyP1_mul_inv_pow_gf16` (counterexample showing Definition
  2's literal pointwise phrasing fails on Example 2's $\mathbb{F}_{2^4}$ inversion map at $y = 0$,
  whereas the functional condition `HasPropertyP1` holds; see `README.md`
  `## Formalization Notes`).
- Section 3, Theorem 3.1:
  `theorem33_counterexample_gf32` (counterexample showing necessity of
  $\pi_1 \ne \pi_3 \land \pi_2 \ne \pi_3$; see `README.md` `## Formalization Notes`).
- Section 4.2, Theorem 4.2:
  `theorem43_counterexample_gf16` (counterexample showing necessity of the $(2^i + 1)$-th
  power condition in the first sentence; see `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Algebraic $(P_1)$ Property of Finite-Field Inversion $y \mapsto y^{2^m - 2}$ -/

section InversionP1

/-- Over any finite field $F$ of cardinality $2^m$ with $m \ge 2$, the power map
$y \mapsto y^{2^m - 2}$ coincides with field inversion $y \mapsto y^{-1}$ (including at $0$). -/
lemma inv_pow_eq_inv {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ m) (hm : 2 ≤ m) (y : F) :
    y ^ (2 ^ m - 2) = y⁻¹ := by
  by_cases hy : y = 0
  · subst hy
    have hpos : 2 ^ m - 2 ≠ 0 := by
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      omega
    rw [zero_pow hpos, inv_zero]
  · have hpow : y ^ (2 ^ m - 1) = 1 := by
      rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y hy
    have hexp : 2 ^ m - 2 + 1 = 2 ^ m - 1 := by
      have : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      omega
    have hmul : y ^ (2 ^ m - 2) * y = 1 := by
      rw [← pow_succ, hexp, hpow]
    exact eq_inv_of_mul_eq_one_left hmul

private lemma secondDeriv_inv_of_disjoint {F : Type*} [Field F] [CharP F 2]
    {v w y : F} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hy0 : y ≠ 0) (hyv : y ≠ v) (hyw : y ≠ w) (hyvw : y ≠ v + w) :
    secondDeriv v w (fun z : F ↦ z⁻¹) y ≠ 0 := by
  have hne_add : ∀ {p q : F}, p ≠ q → p + q ≠ 0 := fun {p q} hpq h0 ↦ by
    apply hpq
    have h1 := congrArg (· + q) h0
    rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
    exact h1
  have h1 : y + v ≠ 0 := hne_add hyv
  have h2 : y + w ≠ 0 := hne_add hyw
  have h3 : y + w + v ≠ 0 := by
    rw [add_assoc, add_comm w v]; exact hne_add hyvw
  have hvw0 : v + w ≠ 0 := hne_add hvw
  rw [secondDeriv_apply]
  have heq : (y + w + v)⁻¹ + (y + v)⁻¹ + (y + w)⁻¹ + y⁻¹ =
      v * w * (v + w) / (y * (y + v) * (y + w) * (y + w + v)) := by
    have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
    field_simp [hy0, h1, h2, h3]
    linear_combination
      (2 * y ^ 3 + 3 * y ^ 2 * v + 3 * y ^ 2 * w + 3 * y * v * w +
        y * v ^ 2 + y * w ^ 2) * hchar
  rw [heq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hv hw) hvw0)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 h1) h2) h3)

/-- Over any finite field $F \cong \mathbb{F}_{2^m}$ with $m \ge 3$, the inversion power map
$y \mapsto y^{2^m - 2}$ satisfies `Papers.arxiv_2310_10162.HasPropertyP1`. -/
theorem hasPropertyP1_inv_pow {m : ℕ} (hm : 3 ≤ m) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) :
    HasPropertyP1 (fun y : F ↦ y ^ (2 ^ m - 2)) := by
  classical
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfn : (fun y : F ↦ y ^ (2 ^ m - 2)) = (fun y : F ↦ y⁻¹) :=
    funext fun y ↦ inv_pow_eq_inv hcard (by omega) y
  rw [hasPropertyP1_iff, hfn]
  intro v w hv hw hvw
  let S : Finset F := {0, v, w, v + w}
  have hScard : S.card < (Finset.univ : Finset F).card := by
    calc S.card ≤ 4 := by
          calc S.card ≤ ({v, w, v + w} : Finset F).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({w, v + w} : Finset F).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
            _ = 4 := by norm_num
      _ < 2 ^ m := by
          have : 8 ≤ 2 ^ m := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
          omega
      _ = (Finset.univ : Finset F).card := by rw [Finset.card_univ, hcard]
  obtain ⟨y, _, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hScard
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
  exact ⟨y, secondDeriv_inv_of_disjoint hv hw hvw hyS.1 hyS.2.1 hyS.2.2.1 hyS.2.2.2⟩

private lemma two_pow_odd_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ n ih =>
    have : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    rw [this, Nat.mul_mod, ih]

/-- Over any finite field $F \cong \mathbb{F}_{2^m}$ with $m \ge 3$ odd, the inversion power map
$y \mapsto y^{2^m - 2}$ satisfies pointwise `Papers.arxiv_2310_10162.HasStrongPropertyP1`. -/
theorem hasStrongPropertyP1_inv_pow {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) :
    HasStrongPropertyP1 (fun y : F ↦ y ^ (2 ^ m - 2)) := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfn : (fun y : F ↦ y ^ (2 ^ m - 2)) = (fun y : F ↦ y⁻¹) :=
    funext fun y ↦ inv_pow_eq_inv hcard (by omega) y
  rw [hasStrongPropertyP1_iff, hfn]
  have hno_cube : ∀ t : F, t ^ 2 + t + 1 ≠ 0 := by
    intro t ht
    have ht1 : t ≠ 1 := by
      rintro rfl
      have : (1 : F) + 1 + 1 = 1 := by
        rw [CharTwo.add_self_eq_zero, zero_add]
      rw [one_pow, this] at ht
      exact one_ne_zero ht
    have ht0 : t ≠ 0 := by
      rintro rfl; simp at ht
    have ht3 : t ^ 3 = 1 := by
      have hsub : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
      rw [ht, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
    have hpow : t ^ (2 ^ m - 1) = 1 := by
      rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one t ht0
    rcases hodd with ⟨k, rfl⟩
    have hmod3 : (2 ^ (2 * k + 1) - 1) % 3 = 1 := by
      have h2pow := two_pow_odd_mod_three k
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
      omega
    have hdiv := Nat.div_add_mod (2 ^ (2 * k + 1) - 1) 3
    rw [hmod3] at hdiv
    have ht_eq1 : t = 1 := by
      calc t = (t ^ 3) ^ ((2 ^ (2 * k + 1) - 1) / 3) * t ^ 1 := by
              rw [ht3, one_pow, one_mul, pow_one]
        _ = t ^ (3 * ((2 ^ (2 * k + 1) - 1) / 3) + 1) := by rw [← pow_mul, ← pow_add]
        _ = t ^ (2 ^ (2 * k + 1) - 1) := by rw [hdiv]
        _ = 1 := hpow
    exact ht1 ht_eq1
  have hsing : ∀ {v w : F}, v ≠ 0 → w ≠ 0 → v ≠ w → (v + w)⁻¹ + v⁻¹ + w⁻¹ ≠ 0 := by
    intro v w hv hw hvw
    have hvw0 : v + w ≠ 0 := by
      intro h0; apply hvw
      have h1 := congrArg (· + w) h0
      rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
      exact h1
    have heq : (v + w)⁻¹ + v⁻¹ + w⁻¹ = (v ^ 2 + v * w + w ^ 2) / (v * w * (v + w)) := by
      have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
      field_simp [hv, hw, hvw0]
      linear_combination (v * w) * hchar
    rw [heq]
    refine div_ne_zero ?_ (mul_ne_zero (mul_ne_zero hv hw) hvw0)
    intro h0
    apply hno_cube (v / w)
    have h1 : (v / w) ^ 2 + v / w + 1 = (v ^ 2 + v * w + w ^ 2) / w ^ 2 := by
      field_simp [hw]
    rw [h1, h0, zero_div]
  intro v w hv hw hvw y
  by_cases hy0 : y = 0
  · subst hy0
    rw [secondDeriv_apply]
    simp only [zero_add, inv_zero, add_zero]
    rw [add_comm w v]
    exact hsing hv hw hvw
  · by_cases hyv : y = v
    · subst hyv
      rw [secondDeriv_apply]
      have h1 : y + w + y = w := by
        have : y + w + y = w + (y + y) := by ring
        rw [this, CharTwo.add_self_eq_zero, add_zero]
      rw [h1, CharTwo.add_self_eq_zero, inv_zero, add_zero]
      have hre : w⁻¹ + (y + w)⁻¹ + y⁻¹ = (y + w)⁻¹ + y⁻¹ + w⁻¹ := by ring
      rw [hre]; exact hsing hv hw hvw
    · by_cases hyw : y = w
      · subst hyw
        rw [secondDeriv_apply]
        simp only [CharTwo.add_self_eq_zero, zero_add, inv_zero, add_zero]
        have hre : v⁻¹ + (y + v)⁻¹ + y⁻¹ = (v + y)⁻¹ + v⁻¹ + y⁻¹ := by ring
        rw [hre]; exact hsing hv hw hvw
      · by_cases hyvw : y = v + w
        · subst hyvw
          rw [secondDeriv_apply]
          have h1 : v + w + w + v = 0 := by
            have : v + w + w + v = (v + v) + (w + w) := by ring
            rw [this, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
          have h2 : v + w + v = w := by
            have : v + w + v = w + (v + v) := by ring
            rw [this, CharTwo.add_self_eq_zero, add_zero]
          have h3 : v + w + w = v := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          rw [h1, h2, h3, inv_zero, zero_add]
          have hre : w⁻¹ + v⁻¹ + (v + w)⁻¹ = (v + w)⁻¹ + v⁻¹ + w⁻¹ := by ring
          rw [hre]; exact hsing hv hw hvw
        · exact secondDeriv_inv_of_disjoint hv hw hvw hy0 hyv hyw hyvw

/-- Scaling a mapping satisfying pointwise `HasStrongPropertyP1` by a nonzero scalar preserves
`HasStrongPropertyP1`. -/
lemma hasStrongPropertyP1_scale {F : Type*} [Field F]
    {g : F → F} (hg : HasStrongPropertyP1 g) {c : F} (hc : c ≠ 0) :
    HasStrongPropertyP1 (fun y ↦ c * g y) := by
  rw [hasStrongPropertyP1_iff] at hg ⊢
  intro v w hv hw hvw y
  have hfac : secondDeriv v w (fun z : F ↦ c * g z) y = c * secondDeriv v w g y := by
    simp only [secondDeriv_apply]; ring
  rw [hfac]
  exact mul_ne_zero hc (hg v w hv hw hvw y)

/-- Any non-constant polynomial $p \in \mathbb{F}_2[X]$ dividing $X^{2^m} - X$ ($m \ne 0$) has a
root in `GaloisField 2 m`. -/
lemma exists_root_of_dvd_X_pow_sub_X {m : ℕ} (hm : m ≠ 0)
    (p q : Polynomial (ZMod 2)) (hpdeg : p.degree ≠ 0)
    (hdvd : p * q = Polynomial.X ^ (2 ^ m) - Polynomial.X) :
    ∃ a : GaloisField 2 m, Polynomial.aeval a p = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m hm
  have hsplits_big : Polynomial.Splits
      (Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m))
        (Polynomial.X ^ (2 ^ m) - Polynomial.X)) := by
    have hs := FiniteField.splits_X_pow_nat_card_sub_X (K := GaloisField 2 m) (p := 2)
    rw [hcard] at hs
    exact hs
  have hbig_ne :
      Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m))
        (Polynomial.X ^ (2 ^ m) - Polynomial.X) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun Q : Polynomial (GaloisField 2 m) ↦ Q.coeff (2 ^ m)) h0
    have hgt1 : 1 < 2 ^ m := by
      have : 1 ≤ m := Nat.pos_of_ne_zero hm
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) this
      omega
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_zero, ↓reduceIte] at hcoeff
    have hne : (1 : ℕ) ≠ 2 ^ m := by omega
    simp only [hne, ↓reduceIte, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hdvd_map :
      Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m)) p ∣
        Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m))
          (Polynomial.X ^ (2 ^ m) - Polynomial.X) := by
    refine ⟨Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m)) q, ?_⟩
    rw [← Polynomial.map_mul, hdvd]
  have hsplits_p :
      Polynomial.Splits (Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m)) p) :=
    hsplits_big.of_dvd hbig_ne hdvd_map
  have hpdeg_map : (Polynomial.map (algebraMap (ZMod 2) (GaloisField 2 m)) p).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective
      (algebraMap (ZMod 2) (GaloisField 2 m)).injective]
    exact hpdeg
  obtain ⟨a, ha⟩ := hsplits_p.exists_eval_eq_zero hpdeg_map
  exact ⟨a, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩

/-- Over a finite field $F$ of cardinality $2^m$, the field trace embeds into $F$ as the
Frobenius polynomial $\sum_{k=0}^{m-1} x^{2^k}$. -/
lemma trace_eq_sum_frob {m : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) (x : F) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) = ∑ k : Fin m, x ^ (2 ^ k.1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrank : Module.finrank (ZMod 2) F = m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, hcard] at h1
    exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x, hfinrank, Nat.card_zmod]
  exact (Fin.sum_univ_eq_sum_range (fun k ↦ x ^ (2 ^ k)) m).symm

private lemma charTwo_add_eq_zero_iff {R : Type*} [CommRing R] [CharP R 2] {x y : R} :
    x + y = 0 → x = y := fun h ↦ by
  have h1 := congrArg (· + y) h
  rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
  exact h1

end InversionP1

/-! ### 2. Counterexample to Unamended Theorem 3.1 on $\mathbb{F}_{2^5}$ -/

section Theorem33Counterexample

private lemma gf32_concat4_mem_mmCompletedClass {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (B : Module.Basis (Fin 5) (ZMod 2) F)
    (π₁ π₂ : Equiv.Perm F) :
    let h₁ : F → ZMod 2 := fun _ ↦ 0
    let h₂ : F → ZMod 2 := fun _ ↦ 0
    let h₃ : F → ZMod 2 := fun _ ↦ 1
    let s : F → ZMod 2 := fun _ ↦ 1
    let f₁ := maioranaMcFarlandField B π₁ h₁
    let f₂ := maioranaMcFarlandField B π₂ h₂
    let f₃ := maioranaMcFarlandField B π₁ h₃
    let f₄ := fun z ↦ f₁ z + f₂ z + f₃ z + s (B.equivFun.symm ((equalBlockEquiv 5).symm z).2)
    IsBentZMod2 (n := 2 * 6) (concat4 f₁ f₂ f₃ f₄) →
      concat4 f₁ f₂ f₃ f₄ ∈ mmCompletedClass 6 := by
  dsimp only
  intro hbent
  have : Finite F := B.equivFun.toEquiv.finite_iff.mpr inferInstance
  let _ : Fintype F := Fintype.ofFinite F
  set h₁ : F → ZMod 2 := fun _ ↦ 0
  set h₂ : F → ZMod 2 := fun _ ↦ 0
  set h₃ : F → ZMod 2 := fun _ ↦ 1
  set s : F → ZMod 2 := fun _ ↦ 1
  set f₁ := maioranaMcFarlandField B π₁ h₁
  set f₂ := maioranaMcFarlandField B π₂ h₂
  set f₃ := maioranaMcFarlandField B π₁ h₃
  set f₄ := fun z ↦ f₁ z + f₂ z + f₃ z + s (B.equivFun.symm ((equalBlockEquiv 5).symm z).2)
  have hf13 : ∀ z, f₁ z + f₃ z = 1 := fun z ↦ by
    simp only [f₁, f₃, h₁, h₃, maioranaMcFarlandField_def, add_zero]
    have h' : ∀ p : ZMod 2, p + (p + 1) = (p + p) + 1 := fun _ ↦ by ring
    rw [h', CharTwo.add_self_eq_zero, zero_add]
  have hf1234 : ∀ z, f₁ z + f₂ z + f₃ z + f₄ z = 1 := fun z ↦ by
    simp only [f₄, s]
    have h' : ∀ p q r : ZMod 2, p + q + r + (p + q + r + 1) =
        (p + p) + (q + q) + (r + r) + 1 := fun _ _ _ ↦ by ring
    simp only [h', CharTwo.add_self_eq_zero, zero_add]
  rw [dillon_criterion_mmCompletedClass hbent]
  let W : Submodule (ZMod 2) (Fin (2 * 6) → ZMod 2) :=
    { carrier :=
        {w | ((equalBlockEquiv 5).symm (splitLastTwo 10 w).1).2 = 0 ∧
          (splitLastTwo 10 w).2.2 = 0}
      zero_mem' := by
        change ((equalBlockEquiv 5).symm (splitLastTwo 10 0).1).2 = 0 ∧
          (splitLastTwo 10 0).2.2 = 0
        rw [map_zero, Prod.fst_zero, map_zero, Prod.snd_zero, Prod.snd_zero]
        exact ⟨rfl, rfl⟩
      add_mem' := fun {u v} hu hv ↦ by
        change ((equalBlockEquiv 5).symm (splitLastTwo 10 (u + v)).1).2 = 0 ∧
          (splitLastTwo 10 (u + v)).2.2 = 0
        rw [map_add, Prod.fst_add, map_add, Prod.snd_add, Prod.snd_add, Prod.snd_add,
          hu.1, hv.1, hu.2, hv.2, add_zero]
        exact ⟨rfl, rfl⟩
      smul_mem' := fun c {u} hu ↦ by
        change ((equalBlockEquiv 5).symm (splitLastTwo 10 (c • u)).1).2 = 0 ∧
          (splitLastTwo 10 (c • u)).2.2 = 0
        rw [map_smul, Prod.smul_fst, map_smul, Prod.smul_snd, Prod.smul_snd, Prod.smul_snd,
          hu.1, hu.2, smul_zero]
        exact ⟨rfl, rfl⟩ }
  refine ⟨W, ?_, ?_⟩
  · let eW : ((Fin 5 → ZMod 2) × ZMod 2) ≃ₗ[ZMod 2] W :=
      { toFun := fun p ↦
          ⟨(splitLastTwo 10).symm (equalBlockEquiv 5 (p.1, 0), p.2, 0), by
            change ((equalBlockEquiv 5).symm (splitLastTwo 10
                ((splitLastTwo 10).symm (equalBlockEquiv 5 (p.1, 0), p.2, 0))).1).2 = 0 ∧
              (splitLastTwo 10
                ((splitLastTwo 10).symm (equalBlockEquiv 5 (p.1, 0), p.2, 0))).2.2 = 0
            rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
            exact ⟨rfl, rfl⟩⟩
        map_add' := fun p q ↦ by
          apply Subtype.ext
          change (splitLastTwo 10).symm (equalBlockEquiv 5 (p.1 + q.1, 0), p.2 + q.2, 0) =
            (splitLastTwo 10).symm (equalBlockEquiv 5 (p.1, 0), p.2, 0) +
            (splitLastTwo 10).symm (equalBlockEquiv 5 (q.1, 0), q.2, 0)
          rw [← (splitLastTwo 10).symm.map_add]
          congr 1
          simp only [Prod.mk_add_mk, ← (equalBlockEquiv 5).map_add, add_zero]
        map_smul' := fun c p ↦ by
          apply Subtype.ext
          change (splitLastTwo 10).symm (equalBlockEquiv 5 (c • p.1, 0), c • p.2, 0) =
            c • (splitLastTwo 10).symm (equalBlockEquiv 5 (p.1, 0), p.2, 0)
          rw [← (splitLastTwo 10).symm.map_smul]
          congr 1
          simp only [Prod.smul_mk, ← (equalBlockEquiv 5).map_smul, smul_zero]
        invFun := fun w ↦
          (((equalBlockEquiv 5).symm (splitLastTwo 10 w.1).1).1, (splitLastTwo 10 w.1).2.1)
        left_inv := fun ⟨x, b⟩ ↦ by
          simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
        right_inv := fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext; dsimp only
          have hpair :
              (((equalBlockEquiv 5).symm (splitLastTwo 10 w).1).1, (0 : Fin 5 → ZMod 2)) =
              (equalBlockEquiv 5).symm (splitLastTwo 10 w).1 := Prod.ext rfl hw.1.symm
          rw [hpair, LinearEquiv.apply_symm_apply]
          have hpair2 : ((splitLastTwo 10 w).1, (splitLastTwo 10 w).2.1, (0 : ZMod 2)) =
              splitLastTwo 10 w := Prod.ext rfl (Prod.ext rfl hw.2.symm)
          rw [hpair2, LinearEquiv.symm_apply_apply] }
    rw [← eW.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
    norm_num
  · rw [isMSubspace_iff_apply]
    intro a ha b hb z
    have hsimp_eval : ∀ w : Fin 12 → ZMod 2,
        concat4 f₁ f₂ f₃ f₄ w =
          f₁ (splitLastTwo 10 w).1 + (splitLastTwo 10 w).2.1 +
          (splitLastTwo 10 w).2.2 * (f₁ (splitLastTwo 10 w).1 + f₂ (splitLastTwo 10 w).1) +
          (splitLastTwo 10 w).2.1 * (splitLastTwo 10 w).2.2 := fun w ↦ by
      rw [concat4_def]; dsimp only; rw [hf13, hf1234]; ring
    rw [secondDeriv_apply, hsimp_eval, hsimp_eval, hsimp_eval, hsimp_eval]
    have hMM_sd : ∀ (π : Equiv.Perm F) (h : F → ZMod 2),
        secondDeriv (splitLastTwo 10 a).1 (splitLastTwo 10 b).1
          (maioranaMcFarlandField B π h) (splitLastTwo 10 z).1 = 0 :=
      fun π h ↦ by
        rw [maioranaMcFarlandField_eq_equalMMForm B π h]
        have hcan := isMSubspace_canonicalEqualMSubspace_equalMMForm
          (fun y ↦ traceDualLinearEquiv B (π (B.equivFun.symm y)))
          (fun y ↦ h (B.equivFun.symm y))
        have ha_mem : (splitLastTwo 10 a).1 ∈ canonicalEqualMSubspace 5 := by
          rw [← (equalBlockEquiv 5).apply_symm_apply (splitLastTwo 10 a).1,
            equalBlockEquiv_mem_canonicalEqualMSubspace_iff]
          exact ha.1
        have hb_mem : (splitLastTwo 10 b).1 ∈ canonicalEqualMSubspace 5 := by
          rw [← (equalBlockEquiv 5).apply_symm_apply (splitLastTwo 10 b).1,
            equalBlockEquiv_mem_canonicalEqualMSubspace_iff]
          exact hb.1
        exact isMSubspace_iff_apply.mp hcan _ ha_mem _ hb_mem _
    have hsd1 := hMM_sd π₁ h₁
    have hsd2 := hMM_sd π₂ h₂
    simp only [secondDeriv_apply] at hsd1 hsd2
    simp only [map_add, Prod.fst_add, Prod.snd_add, ha.2, hb.2, add_zero]
    set z0 := (splitLastTwo 10 z).1
    set a0 := (splitLastTwo 10 a).1
    set b0 := (splitLastTwo 10 b).1
    set z1 := (splitLastTwo 10 z).2.1
    set z2 := (splitLastTwo 10 z).2.2
    set a1 := (splitLastTwo 10 a).2.1
    set b1 := (splitLastTwo 10 b).2.1
    have hrew :
        (f₁ (z0 + b0 + a0) + (z1 + b1 + a1) +
            z2 * (f₁ (z0 + b0 + a0) + f₂ (z0 + b0 + a0)) + (z1 + b1 + a1) * z2) +
          (f₁ (z0 + a0) + (z1 + a1) + z2 * (f₁ (z0 + a0) + f₂ (z0 + a0)) + (z1 + a1) * z2) +
          (f₁ (z0 + b0) + (z1 + b1) + z2 * (f₁ (z0 + b0) + f₂ (z0 + b0)) + (z1 + b1) * z2) +
          (f₁ z0 + z1 + z2 * (f₁ z0 + f₂ z0) + z1 * z2) =
        (1 + z2) * (f₁ (z0 + b0 + a0) + f₁ (z0 + a0) + f₁ (z0 + b0) + f₁ z0) +
          z2 * (f₂ (z0 + b0 + a0) + f₂ (z0 + a0) + f₂ (z0 + b0) + f₂ z0) +
          ((z1 + z1) + (z1 + z1) + (a1 + a1) + (b1 + b1)) * (1 + z2) := by ring
    rw [hrew, hsd1, hsd2]
    simp [CharTwo.add_self_eq_zero]

/-- Counterexample showing that the sufficient condition for bent 4-concatenations outside
$\mathcal{M}^{\#}$ requires the additional hypothesis $\pi_1 \ne \pi_3$ and $\pi_2 \ne \pi_3$:
on $m = 5 > 3$ over $F = \mathbb{F}_{2^5}$, choosing $\pi_1(y) = \pi_3(y) = y^{30}$,
$\pi_2(y) = a y^{30}$ ($a \in \mathbb{F}_{2^5} \setminus \{0, 1\}$), $h_1 = h_2 = 0$, $h_3 = 1$,
and $s = 1$ satisfies $(\mathcal{A}_5)$, pointwise strong $(P_1)$ on $\pi_1, \pi_2, \pi_3,
\pi_1 + \pi_2$, `HasNoComponentLinearStructureField` on $\pi_1 + \pi_2$, and the dual bent
condition, yet $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{M}^{\#}$.
-/
theorem theorem33_counterexample_gf32 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
      (B : Module.Basis (Fin 5) (ZMod 2) F)
      (π₁ π₂ π₃ : Equiv.Perm F) (hAm : HasAmProperty π₁ π₂ π₃)
      (h₁ h₂ h₃ s : F → ZMod 2),
      Fintype.card F = 2 ^ 5 ∧
      HasStrongPropertyP1 π₁ ∧ HasStrongPropertyP1 π₂ ∧ HasStrongPropertyP1 π₃ ∧
      HasStrongPropertyP1 (fun y ↦ π₁ y + π₂ y) ∧
      HasNoComponentLinearStructureField (fun y ↦ π₁ y + π₂ y) ∧
      (∀ y, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) +
        (h₁ + h₂ + h₃ + s) (hAm.pi4.symm y) = 1) ∧
      let f₁ := maioranaMcFarlandField B π₁ h₁
      let f₂ := maioranaMcFarlandField B π₂ h₂
      let f₃ := maioranaMcFarlandField B π₃ h₃
      let f₄ := fun z ↦ f₁ z + f₂ z + f₃ z + s (B.equivFun.symm ((equalBlockEquiv 5).symm z).2)
      IsBentZMod2 (n := 2 * 6) (concat4 f₁ f₂ f₃ f₄) ∧
        concat4 f₁ f₂ f₃ f₄ ∈ mmCompletedClass 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Fintype (GaloisField 2 5) := Fintype.ofFinite (GaloisField 2 5)
  have hcard : Fintype.card (GaloisField 2 5) = 2 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 5 (by decide)
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    GaloisField.finrank 2 (by decide)
  let B : Module.Basis (Fin 5) (ZMod 2) (GaloisField 2 5) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 5) hfinrank
  have hchar2 : CharP (GaloisField 2 5) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 5)).injective 2
  have hex_a : ∃ a : GaloisField 2 5, a ≠ 0 ∧ a ≠ 1 := by
    classical
    have hlt : ({(0 : GaloisField 2 5), 1} : Finset (GaloisField 2 5)).card <
        (Finset.univ : Finset (GaloisField 2 5)).card := by
      calc ({(0 : GaloisField 2 5), 1} : Finset (GaloisField 2 5)).card ≤ 2 :=
              Finset.card_le_two
        _ < 2 ^ 5 := by norm_num
        _ = (Finset.univ : Finset (GaloisField 2 5)).card := by rw [Finset.card_univ, hcard]
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  rcases hex_a with ⟨a, ha0, ha1⟩
  have ha1_ne : 1 + a ≠ 0 := fun h0 ↦ ha1 (charTwo_add_eq_zero_iff h0).symm
  have hdsq : (30 : ℕ) ^ 2 % (2 ^ 5 - 1) = 1 := by decide
  have hpow31 : ∀ c : GaloisField 2 5, c ≠ 0 → c ^ (30 + 1) = 1 := fun c hc ↦ by
    have := FiniteField.pow_card_sub_one_eq_one c hc
    rwa [hcard] at this
  let π₁ : Equiv.Perm (GaloisField 2 5) :=
    monomialInvolution hcard hdsq one_ne_zero (hpow31 1 one_ne_zero)
  let π₂ : Equiv.Perm (GaloisField 2 5) :=
    monomialInvolution hcard hdsq ha0 (hpow31 a ha0)
  have hAm : HasAmProperty π₁ π₂ π₁ := by
    refine ⟨π₂, fun y ↦ ?_, fun x ↦ ?_⟩
    · have : π₁ y + π₂ y + π₁ y = π₂ y + (π₁ y + π₁ y) := by ring
      rw [this, CharTwo.add_self_eq_zero, add_zero]
    · have : π₁.symm x + π₂.symm x + π₁.symm x = π₂.symm x + (π₁.symm x + π₁.symm x) := by
        ring
      rw [this, CharTwo.add_self_eq_zero, add_zero]
  have hSP1_inv : HasStrongPropertyP1 (fun y : GaloisField 2 5 ↦ y ^ 30) :=
    hasStrongPropertyP1_inv_pow (by decide) ⟨2, rfl⟩ hcard
  have hSP1_1 : HasStrongPropertyP1 π₁ := by
    have : (π₁ : GaloisField 2 5 → GaloisField 2 5) = fun y ↦ 1 * y ^ 30 := by
      ext y; simp only [π₁, monomialInvolution_apply]
    rw [this]; exact hasStrongPropertyP1_scale hSP1_inv one_ne_zero
  have hSP1_2 : HasStrongPropertyP1 π₂ := by
    have : (π₂ : GaloisField 2 5 → GaloisField 2 5) = fun y ↦ a * y ^ 30 := by
      ext y; simp only [π₂, monomialInvolution_apply]
    rw [this]; exact hasStrongPropertyP1_scale hSP1_inv ha0
  have h12_eq : (fun y : GaloisField 2 5 ↦ π₁ y + π₂ y) = fun y ↦ (1 + a) * y ^ 30 := by
    ext y; simp only [π₁, π₂, monomialInvolution_apply]; ring
  have hSP1_12 : HasStrongPropertyP1 (fun y ↦ π₁ y + π₂ y) := by
    rw [h12_eq]; exact hasStrongPropertyP1_scale hSP1_inv ha1_ne
  have hNoLS_12 : HasNoComponentLinearStructureField (fun y ↦ π₁ y + π₂ y) := by
    rw [h12_eq, hasNoComponentLinearStructureField_iff]
    intro c hc
    rw [hasNoNonzeroLinearStructures_iff]
    intro α hα0 hLS
    have hc12 : c * (1 + a) ≠ 0 := mul_ne_zero hc ha1_ne
    have hnz : ∃ x : GaloisField 2 5, Algebra.trace (ZMod 2) (GaloisField 2 5)
        (c * (1 + a) * x ^ 30) ≠ 0 := by
      obtain ⟨y, hy⟩ := trace_zmod2_nondegenerate hc12
      refine ⟨y ^ 30, ?_⟩
      have h30 : (y ^ 30) ^ 30 = y := by
        have hinv := inv_pow_eq_inv hcard (by decide)
        rw [show (30 : ℕ) = 2 ^ 5 - 2 by decide, hinv, hinv, inv_inv]
      rwa [h30]
    have hwt30 : 3 ≤ (30 : ℕ).popcount := by
      rw [show (30 : ℕ) = 2 * (2 ^ 4 - 1) by decide,
        Nat.popcount_two_mul, Nat.popcount_two_pow_sub_one]
      decide
    apply BooleanFunction.trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three
      hcard (by decide) (by decide) hwt30 hnz hα0
    rw [isConstDerivDir_iff] at hLS
    rcases hLS with ⟨e, he⟩
    exact ⟨e, fun x ↦ by simpa only [firstDeriv_apply, mul_assoc] using he x⟩
  let h₁ : GaloisField 2 5 → ZMod 2 := fun _ ↦ 0
  let h₂ : GaloisField 2 5 → ZMod 2 := fun _ ↦ 0
  let h₃ : GaloisField 2 5 → ZMod 2 := fun _ ↦ 1
  let s : GaloisField 2 5 → ZMod 2 := fun _ ↦ 1
  have hdual : ∀ y, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₁.symm y) +
      (h₁ + h₂ + h₃ + s) (hAm.pi4.symm y) = 1 := fun _ ↦ by
    simp only [h₁, h₂, h₃, s, Pi.add_apply]
    rfl
  have hbent :=
    (isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one B hAm h₁ h₂ h₃ s hdual).2.2
  refine ⟨GaloisField 2 5, inferInstance, hfin, inferInstance, B, π₁, π₂, π₁, hAm, h₁, h₂, h₃, s,
    hcard, hSP1_1, hSP1_2, hSP1_1, hSP1_12, hNoLS_12, hdual, hbent,
    gf32_concat4_mem_mmCompletedClass B π₁ π₂ hbent⟩

end Theorem33Counterexample

/-! ### 3. Counterexample to Theorem 4.2's First Sentence on $\mathbb{F}_{2^4}$ -/

section Theorem43Counterexample

private lemma poly_gf16_dvd :
    ((Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (Polynomial.X ^ 12 + Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 6 +
        Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X)) =
      Polynomial.X ^ 16 - Polynomial.X := by
  have hchar : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  linear_combination
    (Polynomial.X ^ 13 + Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 9 +
      Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 5 +
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) * hchar

/-- There exists a primitive element $a \in \mathbb{F}_{2^4}$ satisfying $a^4 + a + 1 = 0$,
$a \ne 0$, $a^3 \ne 1$, $a^5 \ne 1$, and $a^{15} = 1$. -/
lemma exists_prim_gf16 :
    ∃ a : GaloisField 2 4, a ^ 4 + a + 1 = 0 ∧ a ≠ 0 ∧
      a ^ 3 ≠ 1 ∧ a ^ 5 ≠ 1 ∧ a ^ 15 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  have hchar2 : CharP (GaloisField 2 4) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 4)).injective 2
  have hpdeg : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)).degree ≠ 0 := by
    intro h0
    have hc4 := congrArg (fun Q : Polynomial (ZMod 2) ↦ Q.coeff 4)
      (Polynomial.eq_C_of_degree_eq_zero h0)
    simp [Polynomial.coeff_X] at hc4
  obtain ⟨a, ha⟩ := exists_root_of_dvd_X_pow_sub_X (m := 4) (by decide) _ _ hpdeg poly_gf16_dvd
  have ha_eq : a ^ 4 + a + 1 = 0 := by simpa using ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha_eq
  have ha15 : a ^ 15 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a ha0
    rwa [hcard] at this
  have ha4 : a ^ 4 = a + 1 := charTwo_add_eq_zero_iff (by rwa [← add_assoc])
  have ha3 : a ^ 3 ≠ 1 := by
    intro h3
    have h4' : a ^ 4 = a := by rw [pow_succ, h3, one_mul]
    rw [h4', CharTwo.add_self_eq_zero, zero_add] at ha_eq
    exact one_ne_zero ha_eq
  have ha5 : a ^ 5 ≠ 1 := by
    intro h5
    have ha2 : a ^ 2 + a + 1 = 0 := by
      have h1 : a ^ 5 = a ^ 2 + a := by rw [pow_succ, ha4]; ring
      rw [h5] at h1
      have h2 := congrArg (· + 1) h1
      rw [CharTwo.add_self_eq_zero] at h2
      exact h2.symm
    have h4eq : a ^ 4 + a ^ 2 + 1 = 0 := by
      have hsq := congrArg (· ^ 2) ha2
      rw [zero_pow (by decide), add_pow_char _ _ 2, add_pow_char _ _ 2,
        one_pow, ← pow_mul] at hsq
      exact hsq
    have hsum : (a ^ 4 + a + 1) + (a ^ 4 + a ^ 2 + 1) = a ^ 2 + a := by
      have h' : (a ^ 4 + a + 1) + (a ^ 4 + a ^ 2 + 1) =
          (a ^ 2 + a) + (a ^ 4 + a ^ 4) + (1 + 1) := by ring
      rw [h', CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    rw [ha_eq, h4eq, add_zero] at hsum
    rw [hsum.symm, zero_add] at ha2
    exact one_ne_zero ha2
  exact ⟨a, ha_eq, ha0, ha3, ha5, ha15⟩

/-- Counterexample showing that the quadratic linear-structure characterization requires the
$(2^i + 1)$-th power condition on $\delta$: over $F = \mathbb{F}_{2^4}$ ($a^4 + a + 1 = 0$),
with $s = 3 = 2^0 (2^1 + 1)$ ($j = 0$, $i = 1$, $i \notin \{0, 2\}$) and $\delta = a$, the
function $f(x) = \mathrm{Tr}(a x^3)$ is nonzero yet admits no nonzero linear structure because
$a$ is not a cube in $\mathbb{F}_{2^4}$. -/
theorem theorem43_counterexample_gf16 :
    ∃ (δ : GaloisField 2 4),
      (∃ x : GaloisField 2 4, Algebra.trace (ZMod 2) (GaloisField 2 4) (δ * x ^ 3) ≠ 0) ∧
      ∀ α : GaloisField 2 4,
        IsConstDerivDir (fun x : GaloisField 2 4 ↦
          Algebra.trace (ZMod 2) (GaloisField 2 4) (δ * x ^ 3)) α → α = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  obtain ⟨a, ha_eq, ha0, _, ha5, ha15⟩ := exists_prim_gf16
  refine ⟨a, ?_, ?_⟩
  · have hchar2 : CharP (GaloisField 2 4) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 4)).injective 2
    have ha4 : a ^ 4 = a + 1 := charTwo_add_eq_zero_iff (by rwa [← add_assoc])
    have ha7 : a ^ 7 = a ^ 3 + a + 1 := by
      calc a ^ 7 = a ^ 3 * a ^ 4 := by ring
        _ = a ^ 3 * (a + 1) := by rw [ha4]
        _ = a ^ 4 + a ^ 3 := by ring
        _ = a ^ 3 + a + 1 := by rw [ha4]; ring
    have ha14 : a ^ 14 = a ^ 3 + 1 := by
      calc a ^ 14 = (a ^ 7) ^ 2 := by ring
        _ = a ^ 6 + a ^ 2 + 1 := by
            rw [ha7, add_pow_char _ _ 2, add_pow_char _ _ 2, ← pow_mul, one_pow]
        _ = a ^ 2 * a ^ 4 + a ^ 2 + 1 := by ring
        _ = a ^ 2 * (a + 1) + a ^ 2 + 1 := by rw [ha4]
        _ = a ^ 3 + 1 + (a ^ 2 + a ^ 2) := by ring
        _ = a ^ 3 + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
    have ha13 : a ^ 13 = a ^ 3 + a ^ 2 + 1 := by
      have h28 : a ^ 28 = a ^ 13 := by
        rw [show (28 : ℕ) = 15 + 13 by rfl, pow_add, ha15, one_mul]
      calc a ^ 13 = (a ^ 14) ^ 2 := by rw [← pow_mul, h28]
        _ = a ^ 6 + 1 := by rw [ha14, add_pow_char _ _ 2, ← pow_mul, one_pow]
        _ = a ^ 2 * (a + 1) + 1 := by rw [show a ^ 6 = a ^ 2 * a ^ 4 by ring, ha4]
        _ = a ^ 3 + a ^ 2 + 1 := by ring
    have ha11 : a ^ 11 = a ^ 3 + a ^ 2 + a := by
      have h26 : a ^ 26 = a ^ 11 := by
        rw [show (26 : ℕ) = 15 + 11 by rfl, pow_add, ha15, one_mul]
      calc a ^ 11 = (a ^ 13) ^ 2 := by rw [← pow_mul, h26]
        _ = a ^ 6 + a ^ 4 + 1 := by
            rw [ha13, add_pow_char _ _ 2, add_pow_char _ _ 2, ← pow_mul, ← pow_mul, one_pow]
        _ = a ^ 2 * (a + 1) + (a + 1) + 1 := by
            rw [show a ^ 6 = a ^ 2 * a ^ 4 by ring, ha4]
        _ = a ^ 3 + a ^ 2 + a + (1 + 1) := by ring
        _ = a ^ 3 + a ^ 2 + a := by rw [CharTwo.add_self_eq_zero, add_zero]
    refine ⟨a ^ 2, ?_⟩
    rw [show a * (a ^ 2) ^ 3 = a ^ 7 by ring]
    have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 4) (a ^ 7) = 1 := by
      apply (algebraMap (ZMod 2) (GaloisField 2 4)).injective
      rw [trace_eq_sum_frob hcard, map_one, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, ← pow_mul]
      have h28 : a ^ 28 = a ^ 13 := by
        rw [show (28 : ℕ) = 15 + 13 by rfl, pow_add, ha15, one_mul]
      have h56 : a ^ 56 = a ^ 11 := by
        rw [show (56 : ℕ) = 15 * 3 + 11 by rfl, pow_add, pow_mul, ha15, one_pow, one_mul]
      rw [show (7 * 2 ^ 2 : ℕ) = 28 by rfl,
        show (7 * 2 ^ ((3 : Fin 4) : ℕ) : ℕ) = 56 by decide,
        h28, h56, ha7, ha14, ha13, ha11]
      have hsum :
          (a ^ 3 + a + 1) + (a ^ 3 + 1) + (a ^ 3 + a ^ 2 + 1) + (a ^ 3 + a ^ 2 + a) =
            1 + ((a ^ 3 + a ^ 3) + (a ^ 3 + a ^ 3)) + (a ^ 2 + a ^ 2) + (a + a) + (1 + 1) := by
        ring
      rw [hsum]
      simp [CharTwo.add_self_eq_zero]
    rw [htr1]; decide
  · intro α hLS
    have hnotcube : ¬ ∃ β : GaloisField 2 4, a = β ^ (2 ^ 1 + 1) := by
      rintro ⟨β, hβ⟩
      have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (by decide)] at hβ; exact ha0 hβ
      have hβ15 : β ^ 15 = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one β hβ0
        rwa [hcard] at this
      apply ha5
      calc a ^ 5 = (β ^ (2 ^ 1 + 1)) ^ 5 := by rw [hβ]
        _ = β ^ 15 := by ring
        _ = 1 := hβ15
    have hnoLS :=
      Papers.arxiv_2310_10162.trace_monomial_quad_linearSpace_eq_zero_of_not_pow
        hcard (i := 1) (j := 0) (by decide) (by decide) ha0 hnotcube
    by_contra hα0
    exact hasNoNonzeroLinearStructures_iff.mp hnoLS α hα0 hLS

end Theorem43Counterexample

/-! ### 4. Failure of Pointwise $(P_1)$ on $\mathbb{F}_{2^4}$ (Definition 2 vs. Example 2) -/

section Definition2PointwiseFailure

/-- Over $\mathbb{F}_{2^4}$ ($m = 4$, as in Example 2), for every nonzero $c \in \mathbb{F}_{2^4}$,
the scaled inversion permutation $y \mapsto c y^{14}$ satisfies the functional condition
`HasPropertyP1`, yet fails the literal pointwise condition `HasStrongPropertyP1` (Definition 2) at
$y = 0$ for $v = a^5$, $w = 1$ ($a^4 + a + 1 = 0$). -/
theorem hasPropertyP1_and_not_hasStrongPropertyP1_mul_inv_pow_gf16
    {c : GaloisField 2 4} (hc : c ≠ 0) :
    HasPropertyP1 (fun y : GaloisField 2 4 ↦ c * y ^ 14) ∧
      ¬ HasStrongPropertyP1 (fun y : GaloisField 2 4 ↦ c * y ^ 14) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  have hchar2 : CharP (GaloisField 2 4) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 4)).injective 2
  refine ⟨?_, ?_⟩
  · have hP1_inv := hasPropertyP1_inv_pow (m := 4) (by decide) hcard
    rw [hasPropertyP1_iff] at hP1_inv ⊢
    intro v w hv hw hvw
    obtain ⟨y, hy⟩ := hP1_inv v w hv hw hvw
    refine ⟨y, ?_⟩
    rw [show secondDeriv v w (fun z : GaloisField 2 4 ↦ c * z ^ 14) y =
      c * secondDeriv v w (fun z : GaloisField 2 4 ↦ z ^ 14) y by
      simp only [secondDeriv_apply]; ring]
    exact mul_ne_zero hc hy
  · obtain ⟨a, _, ha0, _, ha5, ha15⟩ := exists_prim_gf16
    let v : GaloisField 2 4 := a ^ 5
    have hv0 : v ≠ 0 := pow_ne_zero 5 ha0
    have hv1 : v ≠ 1 := ha5
    have hv3 : v ^ 3 = 1 := by
      dsimp [v]
      rw [← pow_mul]
      exact ha15
    have hv_quad : v ^ 2 + v + 1 = 0 := by
      have hfac : (v - 1) * (v ^ 2 + v + 1) = 0 := by
        calc (v - 1) * (v ^ 2 + v + 1) = v ^ 3 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hv3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hv1)
    have hv_add1 : v + 1 = v ^ 2 := by
      have hself : v ^ 2 + v ^ 2 = 0 := CharTwo.add_self_eq_zero (v ^ 2)
      linear_combination hv_quad - hself
    intro hstrong
    rw [hasStrongPropertyP1_iff] at hstrong
    have hne := hstrong v 1 hv0 one_ne_zero hv1 0
    have hinv : ∀ y : GaloisField 2 4, y ^ 14 = y⁻¹ := fun y ↦
      inv_pow_eq_inv hcard (by decide) y
    have hzero : secondDeriv v 1 (fun y : GaloisField 2 4 ↦ c * y ^ 14) 0 = 0 := by
      rw [secondDeriv_apply]
      simp only [zero_add, hinv, inv_zero, mul_zero, add_zero, inv_one]
      rw [add_comm 1 v,
        show c * (v + 1)⁻¹ + c * v⁻¹ + c * 1 = c * (v⁻¹ + 1 + (v + 1)⁻¹) by ring]
      have hsum : v⁻¹ + 1 + (v + 1)⁻¹ = 0 := by
        rw [hv_add1]
        field_simp [hv0]
        linear_combination hv_quad
      rw [hsum, mul_zero]
    exact hne hzero

end Definition2PointwiseFailure

end Papers.arxiv_2310_10162

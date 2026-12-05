module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17585.IndexFactorization
public import Papers.arxiv_2305_17585.MultisectionCore
public import Papers.arxiv_2305_17585.MultisectionConvergence
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Truncated, Finite-Layer, and Double-Indexed Base-2 Multisections

This module formalizes Sections 4 and 5 of C. Vignat and M. Milgram,
*Curious multisection identities by index factorization* (`arXiv:2305.17585`):

1. **Section 4 (Truncated and finite-layer identities)**: the truncated-weight specialization
   $\varphi_J$, the shifted $j \ge J$ multiplicative and additive multisection identities,
   their $\varphi = 1$ corollaries, the complementary $0 \le j < J$ finite-layer bijection and
   identities over positive integers not divisible by $2^J$, and a counterexample refuting the
   literal sum-version range mismatch in the source.
2. **Section 5 (Double-indexed sequences and Lambert series)**: the 2D base-$2$ multiplicative
   and additive multisection identities (`\eqref{double product version}`,
   `\eqref{double sum version}`), complex and real Lambert series API, the four inner double-sum
   evaluations, the $\mu = 1$ Lambert series relation, the repaired general-$\mu$ relation with
   prefactor $2^{(\mu+1)j+k}$, and a counterexample refuting the literal $2^{2j+k}$ prefactor at
   $\mu = 2$, $q = 1/16$.

## Main declarations

- `truncatedWeight`, `prop4_1_truncatedWeight_prod_int`, `prop4_1_truncatedWeight_prod_real`,
  `prop4_1_truncatedWeight_sum`: truncated-weight $\varphi_J$ factorization identities.
- `prop4_1_prod_int`, `prop4_1_prod_real`, `prop4_1_sum`: $j \ge J$ multisection identities.
- `baseTwoLtEquiv`, `cor4_1_1_prod_ge`, `cor4_1_1_sum_ge`, `cor4_1_1_prod_lt`,
  `cor4_1_1_sum_lt`, `cor4_1_1_sum_literal_counterexample`: $\varphi = 1$ and finite-layer
  corollaries plus counterexample.
- `prop5_1_prod`, `prop5_1_prod_complex`, `prop5_1_prod_posReal`, `prop5_1_sum`,
  `prop5_1_sum_iterated`: 2D base-$2$ multiplicative and additive multisections.
- `lambertMinus`, `lambertPlus`, `lambertMinusReal`, `lambertPlusReal`,
  `hasSum_lambertMinus_double`, `hasSum_lambertPlus_odd_sub_even`: Lambert series API.
- `lambert_inner_odd_odd`, `lambert_inner_odd_even`, `lambert_inner_even_even`,
  `lambert_inner_even_odd`, `cor5_1_1`, `cor5_1_1_tsum`, `cor5_1_1_real`,
  `cor5_1_2`, `cor5_1_2_tsum`, `cor5_1_2_real`, `cor5_1_2_literal_counterexample`:
  Lambert series multisection identities and counterexample.

## Source correspondence (`main.tex`, `arXiv:2305.17585`)

- Section 4, Proposition 4.1 (`main.tex:700-738`): `truncatedWeight`,
  `prop4_1_truncatedWeight_prod_int`, `prop4_1_truncatedWeight_prod_real`,
  `prop4_1_truncatedWeight_sum`, `prop4_1_prod_int`, `prop4_1_prod_real`, `prop4_1_sum`.
- Section 4, Corollary 4.1.1 (`main.tex:739-755`): `baseTwoLtEquiv`, `cor4_1_1_prod_ge`,
  `cor4_1_1_sum_ge`, `cor4_1_1_prod_lt`, `cor4_1_1_sum_lt`,
  `cor4_1_1_sum_literal_counterexample`.
- Section 5, Proposition 5.1 (`\label{double product version}`,
  `main.tex:758-796`): `prop5_1_prod`, `prop5_1_prod_complex`, `prop5_1_prod_posReal`,
  `prop5_1_sum`, `prop5_1_sum_iterated`.
- Section 5, Corollary 5.1.1 (`main.tex:797-846`): `lambertMinus`, `lambertPlus`,
  `lambert_inner_odd_odd`, `lambert_inner_odd_even`, `lambert_inner_even_even`,
  `lambert_inner_even_odd`, `cor5_1_1`, `cor5_1_1_tsum`, `cor5_1_1_real`.
- Section 5, Corollary 5.1.2 (`main.tex:848-857`): `cor5_1_2`, `cor5_1_2_tsum`,
  `cor5_1_2_real`, `cor5_1_2_literal_counterexample`.

## Formalization Notes

- In Corollary 4.1.1 (`main.tex:753`), the sum version writes $j \ge J$ on the left with
  $p \not\equiv 0 \pmod{2^J}$ on the right; the range matching $p \not\equiv 0 \pmod{2^J}$ is
  $0 \le j < J$ (`cor4_1_1_sum_lt`), while the literal statement is refuted at $J = 1$ in
  `cor4_1_1_sum_literal_counterexample`.
- In Corollary 5.1.2 (`main.tex:855`), the prefactor is written as $2^{2j+k}$ instead of
  $2^{(\mu+1)j+k}$; the repaired identity is proved for all $\mu \in \mathbb{N}$ in `cor5_1_2`,
  and the literal formula is refuted at $\mu = 2$, $q = 1/16$ in
  `cor5_1_2_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter
open scoped Topology

/-! ### Section 4: Truncated and finite-layer base-2 multisections -/

section TruncatedMultisection

@[to_additive]
private lemma hasProd_iff_of_eq {ι M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f g : ι → M} {P : M} (h : ∀ i, f i = g i) : HasProd f P ↔ HasProd g P := by
  rw [funext h]

private def natSuccEquiv : {m : ℕ // 1 ≤ m} ≃ ℕ where
  toFun m := m.1 - 1
  invFun m := ⟨m + 1, Nat.succ_pos m⟩
  left_inv m := Subtype.ext (Nat.sub_add_cancel m.2)
  right_inv m := Nat.add_sub_cancel m 1

private def baseTwoTripleEquiv : ℕ × ℕ ≃ ℕ × {r : ℕ // 1 ≤ r ∧ r < 2} × ℕ where
  toFun p := (p.1, ⟨1, by omega, by omega⟩, p.2)
  invFun q := (q.1, q.2.2)
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨j, ⟨r, hr1, hr2⟩, n⟩
    have hr : r = 1 := by omega
    subst hr; rfl

private def baseTwoTruncTripleEquiv (J : ℕ) :
    {j : ℕ // J ≤ j} × ℕ ≃ {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < 2} × ℕ where
  toFun p := (p.1, ⟨1, by omega, by omega⟩, p.2)
  invFun q := (q.1, q.2.2)
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨j, ⟨r, hr1, hr2⟩, n⟩
    have hr : r = 1 := by omega
    subst hr; rfl

private noncomputable def baseTwoFactorEquiv : ℕ × ℕ ≃ ℕ :=
  (baseTwoTripleEquiv.trans (baseFactorEquiv 2 (by omega))).trans natSuccEquiv

private lemma baseTwoFactorEquiv_apply_succ (p : ℕ × ℕ) :
    baseTwoFactorEquiv p + 1 = (2 * p.2 + 1) * 2 ^ p.1 := by
  simp only [baseTwoFactorEquiv, natSuccEquiv, baseTwoTripleEquiv, Equiv.trans_apply,
    Equiv.coe_fn_mk]
  rw [Nat.sub_add_cancel (baseFactorEquiv 2 (by omega) _).2, baseFactorEquiv_apply]
  rfl

private lemma multiplicity_baseTwoFactorEquiv (p : ℕ × ℕ) :
    multiplicity 2 (baseTwoFactorEquiv p + 1) = p.1 := by
  rw [baseTwoFactorEquiv_apply_succ]
  exact multiplicity_eq_of_eq_mul_pow
    (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))) rfl (by omega)

private lemma mul_pow_sub_one_injective (J : ℕ) :
    Function.Injective fun p : ℕ ↦ (p + 1) * 2 ^ J - 1 := fun p₁ p₂ h ↦ by
  dsimp only at h
  have h1 : 1 ≤ (p₁ + 1) * 2 ^ J := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have h2 : 1 ≤ (p₂ + 1) * 2 ^ J := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have heq : (p₁ + 1) * 2 ^ J = (p₂ + 1) * 2 ^ J := by omega
  have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := 2) (n := J) (by omega)) heq
  omega

private lemma multiplicity_lt_of_not_mem_range_mul_pow (J m : ℕ)
    (hm : m ∉ Set.range fun p : ℕ ↦ (p + 1) * 2 ^ J - 1) :
    multiplicity 2 (m + 1) < J := by
  by_contra hge
  push Not at hge
  rcases (Nat.pow_dvd_iff_le_multiplicity (by omega) (Nat.succ_ne_zero m)).mpr hge with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    rw [hqz, mul_zero] at hq; omega
  refine hm ⟨q - 1, ?_⟩
  dsimp only
  have heq : (q - 1 + 1) * 2 ^ J = m + 1 := by
    rw [Nat.sub_add_cancel hq_pos, mul_comm, ← hq]
  omega

/-- Truncated weight function returning `φ j` for `J ≤ j` and `0` for `j < J`. -/
@[expose] def truncatedWeight {α : Type*} [Zero α] (J : ℕ) (φ : ℕ → α) (j : ℕ) : α :=
  if J ≤ j then φ j else 0

/-- Explicit unfolding lemma for `truncatedWeight`. -/
theorem truncatedWeight_def {α : Type*} [Zero α] (J : ℕ) (φ : ℕ → α) (j : ℕ) :
    truncatedWeight J φ j = if J ≤ j then φ j else 0 :=
  rfl

@[simp]
theorem truncatedWeight_of_le {α : Type*} [Zero α] {J j : ℕ} (h : J ≤ j) (φ : ℕ → α) :
    truncatedWeight J φ j = φ j := by
  simp [truncatedWeight, h]

@[simp]
theorem truncatedWeight_of_lt {α : Type*} [Zero α] {J j : ℕ} (h : j < J) (φ : ℕ → α) :
    truncatedWeight J φ j = 0 := by
  simp [truncatedWeight, Nat.not_le_of_lt h]

@[to_additive]
private lemma hasProd_truncatedWeight_iff {M α : Type*} [CommMonoid M] [TopologicalSpace M]
    [Zero α] (J : ℕ) (φ : ℕ → α) (f : ℕ → α → M) (hf0 : ∀ m, f m 0 = 1) {P : M} :
    (HasProd (fun p : ℕ × ℕ ↦ f ((2 * p.2 + 1) * 2 ^ p.1) (truncatedWeight J φ p.1)) P ↔
      HasProd (fun m : ℕ ↦ f (m + 1) (truncatedWeight J φ (multiplicity 2 (m + 1)))) P) ∧
    (HasProd (fun m : ℕ ↦ f (m + 1) (truncatedWeight J φ (multiplicity 2 (m + 1)))) P ↔
      HasProd (fun p : ℕ ↦ f ((p + 1) * 2 ^ J) (φ (J + multiplicity 2 (p + 1)))) P) := by
  constructor
  · rw [← baseTwoFactorEquiv.hasProd_iff]
    exact hasProd_iff_of_eq fun p ↦ by
      dsimp only [Function.comp_def]
      rw [multiplicity_baseTwoFactorEquiv, baseTwoFactorEquiv_apply_succ]
  · rw [← (mul_pow_sub_one_injective J).hasProd_iff]
    · exact hasProd_iff_of_eq fun p ↦ by
        dsimp only [Function.comp_def]
        have hpos : 1 ≤ (p + 1) * 2 ^ J := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
        rw [Nat.sub_add_cancel hpos, multiplicity_mul_pow (by omega) (Nat.succ_pos p) J,
          add_comm (multiplicity 2 (p + 1)) J, truncatedWeight_of_le (Nat.le_add_right J _)]
    · intro m hm
      rw [truncatedWeight_of_lt (multiplicity_lt_of_not_mem_range_mul_pow J m hm), hf0]

/-- Truncated-weight base-2 multiplicative multisection with integer exponents in a topological
commutative group, showing both the reindexing via $\varphi_J$ and the restriction to multiples
of $2^J$. -/
theorem prop4_1_truncatedWeight_prod_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    (J : ℕ) (φ : ℕ → ℤ) (a : ℕ → G) {P : G} :
    (HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ truncatedWeight J φ p.1) P ↔
      HasProd (fun m : ℕ ↦ a (m + 1) ^ truncatedWeight J φ (multiplicity 2 (m + 1))) P) ∧
    (HasProd (fun m : ℕ ↦ a (m + 1) ^ truncatedWeight J φ (multiplicity 2 (m + 1))) P ↔
      HasProd (fun p : ℕ ↦ a ((p + 1) * 2 ^ J) ^ φ (J + multiplicity 2 (p + 1))) P) :=
  hasProd_truncatedWeight_iff J φ (fun m k ↦ a m ^ k) (fun _ ↦ zpow_zero _)

/-- Truncated-weight base-2 multiplicative multisection with real exponents on `ℝ`, showing both
the reindexing via $\varphi_J$ and the restriction to multiples of $2^J$. -/
theorem prop4_1_truncatedWeight_prod_real (J : ℕ) (φ : ℕ → ℝ) (a : ℕ → ℝ) {P : ℝ} :
    (HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ truncatedWeight J φ p.1) P ↔
      HasProd (fun m : ℕ ↦ a (m + 1) ^ truncatedWeight J φ (multiplicity 2 (m + 1))) P) ∧
    (HasProd (fun m : ℕ ↦ a (m + 1) ^ truncatedWeight J φ (multiplicity 2 (m + 1))) P ↔
      HasProd (fun p : ℕ ↦ a ((p + 1) * 2 ^ J) ^ φ (J + multiplicity 2 (p + 1))) P) :=
  hasProd_truncatedWeight_iff J φ (fun m r ↦ a m ^ r) (fun _ ↦ Real.rpow_zero _)

/-- Truncated-weight base-2 additive multisection in a topological module, showing both the
reindexing via $\varphi_J$ and the restriction to multiples of $2^J$. -/
theorem prop4_1_truncatedWeight_sum {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] (J : ℕ) (φ : ℕ → R) (b : ℕ → E) {S : E} :
    (HasSum (fun p : ℕ × ℕ ↦ truncatedWeight J φ p.1 • b ((2 * p.2 + 1) * 2 ^ p.1)) S ↔
      HasSum (fun m : ℕ ↦ truncatedWeight J φ (multiplicity 2 (m + 1)) • b (m + 1)) S) ∧
    (HasSum (fun m : ℕ ↦ truncatedWeight J φ (multiplicity 2 (m + 1)) • b (m + 1)) S ↔
      HasSum (fun p : ℕ ↦ φ (J + multiplicity 2 (p + 1)) • b ((p + 1) * 2 ^ J)) S) :=
  hasSum_truncatedWeight_iff J φ (fun m r ↦ r • b m) (fun _ ↦ zero_smul _ _)

/-- Shifted $j \ge J$ base-2 multiplicative multisection with integer weights in a topological
commutative group. -/
theorem prop4_1_prod_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    (J : ℕ) (φ : ℕ → ℤ) (a : ℕ → G) {P : G} :
    HasProd (fun p : {j : ℕ // J ≤ j} × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1.1) ^ φ p.1.1) P ↔
      HasProd (fun p : ℕ ↦ a ((p + 1) * 2 ^ J) ^ φ (J + multiplicity 2 (p + 1))) P := by
  rw [← hasProd_multisection_ge_int (b := 2) (by omega) J φ a,
    ← (baseTwoTruncTripleEquiv J).hasProd_iff]
  exact hasProd_iff_of_eq fun _ ↦ rfl

/-- Shifted $j \ge J$ base-2 multiplicative multisection with real weights on `ℝ`. -/
theorem prop4_1_prod_real (J : ℕ) (φ : ℕ → ℝ) (a : ℕ → ℝ) {P : ℝ} :
    HasProd (fun p : {j : ℕ // J ≤ j} × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1.1) ^ φ p.1.1) P ↔
      HasProd (fun p : ℕ ↦ a ((p + 1) * 2 ^ J) ^ φ (J + multiplicity 2 (p + 1))) P := by
  rw [← hasProd_multisection_ge_posReal (b := 2) (by omega) J φ a,
    ← (baseTwoTruncTripleEquiv J).hasProd_iff]
  exact hasProd_iff_of_eq fun _ ↦ rfl

/-- Shifted $j \ge J$ base-2 additive multisection in a topological module. -/
theorem prop4_1_sum {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    (J : ℕ) (φ : ℕ → R) (b : ℕ → E) {S : E} :
    HasSum (fun p : {j : ℕ // J ≤ j} × ℕ ↦ φ p.1.1 • b ((2 * p.2 + 1) * 2 ^ p.1.1)) S ↔
      HasSum (fun p : ℕ ↦ φ (J + multiplicity 2 (p + 1)) • b ((p + 1) * 2 ^ J)) S := by
  rw [← hasSum_multisection_ge (b := 2) (by omega) J φ b,
    ← (baseTwoTruncTripleEquiv J).hasSum_iff]
  exact hasSum_iff_of_eq fun _ ↦ rfl

/-- Unweighted ($\varphi = 1$) shifted $j \ge J$ base-2 infinite product identity in any
topological commutative monoid. -/
theorem cor4_1_1_prod_ge {M : Type*} [CommMonoid M] [TopologicalSpace M]
    (J : ℕ) (a : ℕ → M) {P : M} :
    HasProd (fun p : {j : ℕ // J ≤ j} × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1.1)) P ↔
      HasProd (fun p : ℕ ↦ a ((p + 1) * 2 ^ J)) P := by
  let e : {j : ℕ // J ≤ j} × ℕ ≃ ℕ :=
    ((baseTwoTruncTripleEquiv J).trans (baseTruncFactorEquiv 2 (by omega) J)).trans natSuccEquiv
  rw [← e.hasProd_iff]
  exact hasProd_iff_of_eq fun p ↦ by
    simp only [Function.comp_def, e, natSuccEquiv, baseTwoTruncTripleEquiv, Equiv.trans_apply,
      Equiv.coe_fn_mk]
    rw [Nat.sub_add_cancel (baseTruncFactorEquiv 2 (by omega) J _).2,
      baseTruncFactorEquiv_mul_pow 2 (by omega) J]
    rfl

/-- Unweighted ($\varphi = 1$) shifted $j \ge J$ base-2 infinite sum identity in any topological
additive commutative monoid. -/
theorem cor4_1_1_sum_ge {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (J : ℕ) (b : ℕ → E) {S : E} :
    HasSum (fun p : {j : ℕ // J ≤ j} × ℕ ↦ b ((2 * p.2 + 1) * 2 ^ p.1.1)) S ↔
      HasSum (fun p : ℕ ↦ b ((p + 1) * 2 ^ J)) S := by
  simpa using prop4_1_sum (R := ℕ) J (fun _ ↦ 1) b (S := S)

/-- Canonical bijection between `Fin J × ℕ` and `{p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p}`, sending
`(j, n)` to `(2 * n + 1) * 2 ^ j`. -/
@[expose] noncomputable def baseTwoLtEquiv (J : ℕ) :
    Fin J × ℕ ≃ {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p} where
  toFun x :=
    ⟨(2 * x.2 + 1) * 2 ^ x.1.1,
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)),
      fun hdvd ↦ by
        have hpos : 1 ≤ (2 * x.2 + 1) * 2 ^ x.1.1 :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
        have hle := (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mp hdvd
        have hval := multiplicity_eq_of_eq_mul_pow (b := 2) hpos rfl (by omega)
        have hlt := x.1.2
        omega⟩
  invFun p :=
    (⟨multiplicity 2 p.1, by
      by_contra hge
      push Not at hge
      exact p.2.2 ((Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mpr hge)⟩,
      p.1.divMaxPow 2 / 2)
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, n⟩
    have hpos : 1 ≤ (2 * n + 1) * 2 ^ j := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
    have hval := multiplicity_eq_of_eq_mul_pow (b := 2) hpos rfl (by omega)
    have hq := divMaxPow_eq_of_eq_mul_pow (b := 2) hpos rfl (by omega)
    exact Prod.ext (Fin.ext hval) (by dsimp only; rw [hq]; omega)
  right_inv p := by
    apply Subtype.ext
    dsimp only
    have hndvd := not_dvd_divMaxPow (b := 2) (by omega) p.2.1
    have hodd : 2 * (p.1.divMaxPow 2 / 2) + 1 = p.1.divMaxPow 2 := by omega
    rw [hodd]
    exact (eq_divMaxPow_mul_pow 2 p.1).symm

@[simp]
theorem baseTwoLtEquiv_apply (J : ℕ) (x : Fin J × ℕ) :
    (baseTwoLtEquiv J x).1 = (2 * x.2 + 1) * 2 ^ x.1.1 :=
  rfl

@[simp]
theorem baseTwoLtEquiv_symm_apply_fst (J : ℕ) (p : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p}) :
    ((baseTwoLtEquiv J).symm p).1.1 = multiplicity 2 p.1 :=
  rfl

/-- Complementary finite-layer ($0 \le j < J$) multiplicative multisection over positive integers
not divisible by $2^J$, in any topological commutative monoid. -/
theorem cor4_1_1_prod_lt {M : Type*} [CommMonoid M] [TopologicalSpace M]
    (J : ℕ) (a : ℕ → M) {P : M} :
    HasProd (fun p : Fin J × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1.1)) P ↔
      HasProd (fun p : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p} ↦ a p.1) P := by
  rw [← (baseTwoLtEquiv J).hasProd_iff]
  rfl

/-- Complementary finite-layer ($0 \le j < J$) additive multisection over positive integers not
divisible by $2^J$, in any topological additive commutative monoid. -/
theorem cor4_1_1_sum_lt {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (J : ℕ) (b : ℕ → E) {S : E} :
    HasSum (fun p : Fin J × ℕ ↦ b ((2 * p.2 + 1) * 2 ^ p.1.1)) S ↔
      HasSum (fun p : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p} ↦ b p.1) S := by
  rw [← (baseTwoLtEquiv J).hasSum_iff]
  rfl

/-- Counterexample refuting the mismatched identity pairing $j \ge J$ on the left with
$2^J \nmid p$ on the right: at $J = 1$ and $b_m = \mathbf{1}_{m=1}$, the left-hand sum vanishes
while the right-hand sum equals $1$. -/
theorem cor4_1_1_sum_literal_counterexample :
    ∃ (J : ℕ) (b : ℕ → ℝ), 1 ≤ J ∧
      HasSum (fun p : {j : ℕ // J ≤ j} × ℕ ↦ b ((2 * p.2 + 1) * 2 ^ p.1.1)) 0 ∧
      HasSum (fun p : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p} ↦ b p.1) 1 ∧
      (∑' p : {j : ℕ // J ≤ j} × ℕ, b ((2 * p.2 + 1) * 2 ^ p.1.1)) ≠
        ∑' p : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ J ∣ p}, b p.1 := by
  let b : ℕ → ℝ := fun m ↦ if m = 1 then 1 else 0
  have hL : HasSum (fun p : {j : ℕ // 1 ≤ j} × ℕ ↦ b ((2 * p.2 + 1) * 2 ^ p.1.1)) 0 := by
    refine hasSum_zero.congr_fun fun p ↦ ?_
    have hpow : 2 ≤ 2 ^ p.1.1 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) p.1.2
    have hge : 2 ≤ (2 * p.2 + 1) * 2 ^ p.1.1 :=
      le_trans hpow (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    simp only [b, ite_eq_right_iff]
    intro h; omega
  let p₁ : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ 1 ∣ p} := ⟨1, le_rfl, by omega⟩
  have hR : HasSum (fun p : {p : ℕ // 1 ≤ p ∧ ¬ 2 ^ 1 ∣ p} ↦ b p.1) 1 := by
    refine (hasSum_ite_eq p₁ (1 : ℝ)).congr_fun fun p ↦ ?_
    by_cases hp : p.1 = 1
    · have hpeq : p = p₁ := Subtype.ext hp
      simp [b, hpeq, p₁]
    · have hpne : p ≠ p₁ := fun h ↦ hp (congrArg Subtype.val h)
      simp [b, hp, hpne]
  exact ⟨1, b, le_rfl, hL, hR, by rw [hL.tsum_eq, hR.tsum_eq]; norm_num⟩

end TruncatedMultisection

/-! ### Section 5: Double-indexed sequences and Lambert series -/

section DoubleIndexed

private def swapPairsEquiv : (ℕ × ℕ) × (ℕ × ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Double-indexed 2D base-2 multiplicative multisection in a complete Hausdorff commutative
topological group. -/
theorem prop5_1_prod {G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    [CompleteSpace G] [T2Space G] (a : ℕ → ℕ → G) {P Q : G}
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (hQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) *
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) *
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))) ^
          (2 ^ (x.1.1 + x.2.1))) Q) :
    Q = P := by
  refine hasProd_doubleMultisection_baseTwo 2 2 a ha (hQ.congr_fun fun x ↦ ?_)
  have hexp : ((2 : ℤ) ^ x.1.1 * (2 : ℤ) ^ x.2.1) = ((2 ^ (x.1.1 + x.2.1) : ℕ) : ℤ) := by
    push_cast; rw [pow_add]
  rw [hexp, zpow_natCast]
  congr 1
  simp only [show (2 : ℤ) - 1 = 1 by decide, zpow_one, div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [mul_assoc, mul_left_comm _ (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)),
    ← mul_assoc]

/-- Double-indexed 2D base-2 multiplicative multisection in `ℂ` for nonzero terms and nonzero
product values. -/
theorem prop5_1_prod_complex (a : ℕ → ℕ → ℂ) (ha0 : ∀ p r, 1 ≤ p → 1 ≤ r → a p r ≠ 0)
    {P Q : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (haQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) *
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) *
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))) ^
          (2 ^ (x.1.1 + x.2.1))) Q) :
    Q = P := by
  refine hasProd_doubleMultisection_baseTwo₀ 2 2 a ha0 hP hQ ha (haQ.congr_fun fun x ↦ ?_)
  have hexp : ((2 : ℤ) ^ x.1.1 * (2 : ℤ) ^ x.2.1) = ((2 ^ (x.1.1 + x.2.1) : ℕ) : ℤ) := by
    push_cast; rw [pow_add]
  rw [hexp, zpow_natCast]
  congr 1
  simp only [show (2 : ℤ) - 1 = 1 by decide, zpow_one]
  have hpos : ∀ c d : ℕ, 1 ≤ (c + 1) * 2 ^ d := fun c d ↦
    Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (by omega))
  have h12 := ha0 _ _ (hpos (2 * x.1.2) x.1.1) (hpos (2 * x.2.2 + 1) x.2.1)
  have h21 := ha0 _ _ (hpos (2 * x.1.2 + 1) x.1.1) (hpos (2 * x.2.2) x.2.1)
  have h22 := ha0 _ _ (hpos (2 * x.1.2 + 1) x.1.1) (hpos (2 * x.2.2 + 1) x.2.1)
  field_simp

/-- Double-indexed 2D base-2 multiplicative multisection on positive real numbers. -/
theorem prop5_1_prod_posReal (a : ℕ → ℕ → ℝ) (ha0 : ∀ p r, 1 ≤ p → 1 ≤ r → 0 < a p r)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (haQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) *
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) *
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))) ^
          (2 ^ (x.1.1 + x.2.1))) Q) :
    Q = P := by
  refine hasProd_doubleMultisection_baseTwo_posReal 2 2 a ha0 hP hQ ha (haQ.congr_fun fun x ↦ ?_)
  have hexp : ((2 : ℝ) ^ x.1.1 * (2 : ℝ) ^ x.2.1) = ((2 ^ (x.1.1 + x.2.1) : ℕ) : ℝ) := by
    push_cast; rw [pow_add]
  rw [hexp, Real.rpow_natCast]
  congr 1
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hpos : ∀ c d : ℕ, 1 ≤ (c + 1) * 2 ^ d := fun c d ↦
    Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (by omega))
  have h12 := (ha0 _ _ (hpos (2 * x.1.2) x.1.1) (hpos (2 * x.2.2 + 1) x.2.1)).ne'
  have h21 := (ha0 _ _ (hpos (2 * x.1.2 + 1) x.1.1) (hpos (2 * x.2.2) x.2.1)).ne'
  have h22 := (ha0 _ _ (hpos (2 * x.1.2 + 1) x.1.1) (hpos (2 * x.2.2 + 1) x.2.1)).ne'
  field_simp

/-- Double-indexed 2D base-2 additive multisection in a complete normed vector space. -/
theorem prop5_1_sum {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (b : ℕ → ℕ → E) {S T : E}
    (hb : HasSum (fun p : ℕ × ℕ ↦ b (p.1 + 1) (p.2 + 1)) S)
    (hT : HasSum (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (2 : 𝕜) ^ (x.1.1 + x.2.1) •
        (b ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) +
         b ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) -
         b ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) -
         b ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))) T) :
    T = S := by
  refine hasSum_doubleMultisection_baseTwo (2 : 𝕜) (2 : 𝕜) b hb (hT.congr_fun fun x ↦ ?_)
  rw [pow_add, mul_smul]
  congr 1; congr 1
  simp only [show (2 : 𝕜) - 1 = 1 by ring, one_smul]
  abel

/-- Iterated $\sum_{j,k \ge 0} \sum_{n,m \ge 1}$ form of the 2D base-2 additive multisection in a
complete normed vector space. -/
theorem prop5_1_sum_iterated {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (b : ℕ → ℕ → E) {S : E}
    (hb : HasSum (fun p : ℕ × ℕ ↦ b (p.1 + 1) (p.2 + 1)) S)
    (hsum : Summable (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (2 : 𝕜) ^ (x.1.1 + x.2.1) •
        (b ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) +
         b ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) -
         b ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) -
         b ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)))) :
    HasSum (fun jk : ℕ × ℕ ↦ ∑' nm : ℕ × ℕ,
      (2 : 𝕜) ^ (jk.1 + jk.2) •
        (b ((2 * nm.1 + 1) * 2 ^ jk.1) ((2 * nm.2 + 1) * 2 ^ jk.2) +
         b ((2 * nm.1 + 2) * 2 ^ jk.1) ((2 * nm.2 + 2) * 2 ^ jk.2) -
         b ((2 * nm.1 + 2) * 2 ^ jk.1) ((2 * nm.2 + 1) * 2 ^ jk.2) -
         b ((2 * nm.1 + 1) * 2 ^ jk.1) ((2 * nm.2 + 2) * 2 ^ jk.2))) S := by
  have hT := hsum.hasSum
  rw [prop5_1_sum b hb hT] at hT
  have hswap := swapPairsEquiv.symm.hasSum_iff.mpr hT
  exact hswap.prod_fiberwise fun jk ↦ (hswap.summable.prod_factor jk).hasSum

end DoubleIndexed

section LambertSeries

/-- Complex Lambert series $\sum_{n \ge 1} n^\mu \frac{q^n}{1 - q^n}$. -/
@[expose] noncomputable def lambertMinus (μ : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 - q ^ (n + 1)))

/-- Explicit unfolding lemma for `lambertMinus`. -/
theorem lambertMinus_def (μ : ℕ) (q : ℂ) :
    lambertMinus μ q = ∑' n : ℕ, ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 - q ^ (n + 1))) :=
  rfl

/-- Complex alternating-denominator Lambert series $\sum_{n \ge 1} n^\mu \frac{q^n}{1 + q^n}$. -/
@[expose] noncomputable def lambertPlus (μ : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1)))

/-- Explicit unfolding lemma for `lambertPlus`. -/
theorem lambertPlus_def (μ : ℕ) (q : ℂ) :
    lambertPlus μ q = ∑' n : ℕ, ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1))) :=
  rfl

/-- Real Lambert series $\sum_{n \ge 1} n^\mu \frac{q^n}{1 - q^n}$. -/
@[expose] noncomputable def lambertMinusReal (μ : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ μ) * (q ^ (n + 1) / (1 - q ^ (n + 1)))

/-- Explicit unfolding lemma for `lambertMinusReal`. -/
theorem lambertMinusReal_def (μ : ℕ) (q : ℝ) :
    lambertMinusReal μ q = ∑' n : ℕ, ((n + 1 : ℝ) ^ μ) * (q ^ (n + 1) / (1 - q ^ (n + 1))) :=
  rfl

/-- Real alternating-denominator Lambert series $\sum_{n \ge 1} n^\mu \frac{q^n}{1 + q^n}$. -/
@[expose] noncomputable def lambertPlusReal (μ : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1)))

/-- Explicit unfolding lemma for `lambertPlusReal`. -/
theorem lambertPlusReal_def (μ : ℕ) (q : ℝ) :
    lambertPlusReal μ q = ∑' n : ℕ, ((n + 1 : ℝ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1))) :=
  rfl

/-- Casting `lambertMinusReal` to `ℂ` yields `lambertMinus`. -/
theorem ofReal_lambertMinusReal (μ : ℕ) (q : ℝ) :
    (lambertMinusReal μ q : ℂ) = lambertMinus μ q := by
  rw [lambertMinusReal_def, lambertMinus_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

/-- Casting `lambertPlusReal` to `ℂ` yields `lambertPlus`. -/
theorem ofReal_lambertPlusReal (μ : ℕ) (q : ℝ) :
    (lambertPlusReal μ q : ℂ) = lambertPlus μ q := by
  rw [lambertPlusReal_def, lambertPlus_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

private lemma summable_succ_pow_mul_geom (μ : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ μ) * r ^ (n + 1) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  exact ((summable_pow_mul_geometric_of_norm_lt_one μ hnorm).comp_injective
    Nat.succ_injective).congr fun n ↦ by dsimp only [Function.comp_def]; push_cast; rfl

private lemma norm_pow_le_of_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖q ^ k‖ ≤ ‖q‖ := by
  rw [norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le hk).trans_eq (pow_one _)

private lemma norm_nat_succ_pow_complex (n μ : ℕ) :
    ‖((n + 1 : ℂ) ^ μ)‖ = (n + 1 : ℝ) ^ μ := by
  rw [norm_pow, show ((n + 1 : ℂ)) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  push_cast; rfl

private lemma summable_lambert_term (s : ℂ) (hs : ‖s‖ = 1) (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 + s * q ^ (n + 1))) := by
  have hmaj := (summable_succ_pow_mul_geom μ (norm_nonneg q) hq).mul_left (1 - ‖q‖)⁻¹
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  have hden : 1 - ‖q‖ ≤ ‖1 + s * q ^ (n + 1)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(s * q ^ (n + 1)))
    rw [norm_one, sub_neg_eq_add, norm_neg, norm_mul, hs, one_mul] at htri
    linarith [norm_pow_le_of_lt_one hq (Nat.succ_pos n)]
  rw [norm_mul, norm_div, norm_nat_succ_pow_complex, norm_pow]
  have hdiv := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) (n + 1)) (by linarith) hden
  calc
    (n + 1 : ℝ) ^ μ * (‖q‖ ^ (n + 1) / ‖1 + s * q ^ (n + 1)‖)
        ≤ (n + 1 : ℝ) ^ μ * (‖q‖ ^ (n + 1) / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (1 - ‖q‖)⁻¹ * ((n + 1 : ℝ) ^ μ * ‖q‖ ^ (n + 1)) := by ring

/-- Summability of the terms of `lambertMinus μ q` for `‖q‖ < 1`. -/
theorem summable_lambertMinus_term (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 - q ^ (n + 1))) :=
  (summable_lambert_term (-1) (by rw [norm_neg, norm_one]) μ hq).congr fun _ ↦ by ring

/-- `HasSum` characterization of `lambertMinus μ q` for `‖q‖ < 1`. -/
theorem hasSum_lambertMinus (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 - q ^ (n + 1))))
      (lambertMinus μ q) :=
  (summable_lambertMinus_term μ hq).hasSum

/-- Summability of the terms of `lambertPlus μ q` for `‖q‖ < 1`. -/
theorem summable_lambertPlus_term (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1))) :=
  (summable_lambert_term 1 norm_one μ hq).congr fun _ ↦ by ring

/-- `HasSum` characterization of `lambertPlus μ q` for `‖q‖ < 1`. -/
theorem hasSum_lambertPlus (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1))))
      (lambertPlus μ q) :=
  (summable_lambertPlus_term μ hq).hasSum

private lemma hasSum_double_geom {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ → ℂ) (A B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ B n)
    (hsum : Summable fun nm : ℕ × ℕ ↦ c nm.1 * q ^ (A nm.1 + B nm.1 * nm.2)) :
    HasSum (fun n : ℕ ↦ c n * (q ^ A n / (1 - q ^ B n)))
      (∑' nm : ℕ × ℕ, c nm.1 * q ^ (A nm.1 + B nm.1 * nm.2)) ∧
    HasSum (fun nm : ℕ × ℕ ↦ c nm.1 * q ^ (A nm.1 + B nm.1 * nm.2))
      (∑' n : ℕ, c n * (q ^ A n / (1 - q ^ B n))) := by
  have hfiber : ∀ n : ℕ, HasSum (fun m : ℕ ↦ c n * q ^ (A n + B n * m))
      (c n * (q ^ A n / (1 - q ^ B n))) := fun n ↦ by
    have hlt : ‖q ^ B n‖ < 1 := (norm_pow_le_of_lt_one hq (hB n)).trans_lt hq
    have hgeom := ((hasSum_geometric_of_norm_lt_one hlt).mul_left (q ^ A n)).mul_left (c n)
    rw [← div_eq_mul_inv] at hgeom
    exact hgeom.congr_fun fun m ↦ by rw [← pow_mul, ← pow_add]
  have houter := hsum.hasSum.prod_fiberwise hfiber
  exact ⟨houter, by rw [houter.tsum_eq]; exact hsum.hasSum⟩

/-- Double-sum expansion of `lambertMinus μ q` for `‖q‖ < 1`. -/
theorem hasSum_lambertMinus_double (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ ((p.1 + 1 : ℂ) ^ μ) * q ^ ((p.1 + 1) * (p.2 + 1)))
      (lambertMinus μ q) := by
  have hmaj : Summable fun p : ℕ × ℕ ↦
      (((p.1 + 1 : ℝ) ^ μ) * ‖q‖ ^ (p.1 + 1)) * (‖q‖ ^ p.2) :=
    (summable_succ_pow_mul_geom μ (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun _ ↦ by positivity) (fun _ ↦ pow_nonneg (norm_nonneg q) _)
  have hsum : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℂ) ^ μ) * q ^ ((p.1 + 1) + (p.1 + 1) * p.2) := by
    refine Summable.of_norm_bounded hmaj fun p ↦ ?_
    rw [norm_mul, norm_nat_succ_pow_complex, norm_pow, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by positivity)
  have hdg := (hasSum_double_geom hq (fun n ↦ (n + 1 : ℂ) ^ μ) (fun n ↦ n + 1)
    (fun n ↦ n + 1) (fun n ↦ Nat.succ_pos n) hsum).2
  rw [← lambertMinus_def] at hdg
  exact hdg.congr_fun fun p ↦ by congr 2; ring

/-- `tsum` form of the double-sum expansion of `lambertMinus μ q` for `‖q‖ < 1`. -/
theorem lambertMinus_eq_tsum_double (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    lambertMinus μ q = ∑' p : ℕ × ℕ, ((p.1 + 1 : ℂ) ^ μ) * q ^ ((p.1 + 1) * (p.2 + 1)) :=
  (hasSum_lambertMinus_double μ hq).tsum_eq.symm

/-- Odd-minus-even decomposition of `lambertPlus μ q` for `‖q‖ < 1`. -/
theorem hasSum_lambertPlus_odd_sub_even (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
      ((2 * n + 1 : ℂ) ^ μ) * (q ^ (2 * n + 1) / (1 + q ^ (2 * n + 1))) -
      ((2 * n + 2 : ℂ) ^ μ) * (q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2))))
      (lambertPlus μ q - (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ 2)) := by
  let h : ℕ → ℂ := fun n ↦ ((n + 1 : ℂ) ^ μ) * (q ^ (n + 1) / (1 + q ^ (n + 1)))
  have hh : Summable h := summable_lambertPlus_term μ hq
  have he : Summable fun n : ℕ ↦ h (2 * n) :=
    hh.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have ho : Summable fun n : ℕ ↦ h (2 * n + 1) :=
    hh.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  have hsum_eo : (∑' n : ℕ, h (2 * n)) + (∑' n : ℕ, h (2 * n + 1)) = lambertPlus μ q :=
    (he.hasSum.even_add_odd ho.hasSum).unique (hasSum_lambertPlus μ hq)
  have hq2 : ‖q ^ 2‖ < 1 := (norm_pow_le_of_lt_one hq (by omega)).trans_lt hq
  have hodd_eval : HasSum (fun n : ℕ ↦ h (2 * n + 1)) ((2 : ℂ) ^ μ * lambertPlus μ (q ^ 2)) := by
    refine ((hasSum_lambertPlus μ hq2).mul_left ((2 : ℂ) ^ μ)).congr_fun fun n ↦ ?_
    dsimp only [h]
    have hbase : ((2 * n + 1 : ℕ) : ℂ) + 1 = 2 * ((n : ℂ) + 1) := by push_cast; ring
    have hpow : (q ^ 2) ^ (n + 1) = q ^ (2 * n + 1 + 1) := by
      rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    rw [hbase, mul_pow, hpow, mul_assoc]
  have hval : (∑' n : ℕ, h (2 * n)) - (∑' n : ℕ, h (2 * n + 1)) =
      lambertPlus μ q - (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ 2) := by
    rw [pow_succ']
    linear_combination hsum_eo - 2 * hodd_eval.tsum_eq
  have hdiff := he.hasSum.sub ho.hasSum
  rw [hval] at hdiff
  exact hdiff.congr_fun fun n ↦ by dsimp only [h]; push_cast; ring_nf

/-- `tsum` form of the odd-minus-even identity for `lambertPlus μ q` (`‖q‖ < 1`). -/
theorem lambertPlus_odd_sub_even (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (((2 * n + 1 : ℂ) ^ μ) * (q ^ (2 * n + 1) / (1 + q ^ (2 * n + 1))) -
      ((2 * n + 2 : ℂ) ^ μ) * (q ^ (2 * n + 2) / (1 + q ^ (2 * n + 2)))) =
      lambertPlus μ q - (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ 2) :=
  (hasSum_lambertPlus_odd_sub_even μ hq).tsum_eq

private lemma two_pow_two_mul_ge (M : ℕ) (hM : 1 ≤ M) : 2 * M * M + 1 ≤ 2 ^ (2 * M) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hih := ih hm1
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      nlinarith

private lemma mul_le_two_pow_sub_one (M : ℕ) (hM : 1 ≤ M) {j : ℕ} (hj : 2 * M ≤ j) :
    M * j ≤ 2 ^ j - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero =>
    simp only [add_zero]
    have h := two_pow_two_mul_ge M hM
    have : M * (2 * M) = 2 * M * M := by ring
    omega
  | succ d ih =>
    have hpow : 2 ^ (2 * M) ≤ 2 ^ (2 * M + d) := Nat.pow_le_pow_right (by omega) (by omega)
    have hMle : M ≤ 2 ^ (2 * M) := by have := two_pow_two_mul_ge M hM; nlinarith
    have hsucc : 2 ^ (2 * M + (d + 1)) = 2 ^ (2 * M + d) + 2 ^ (2 * M + d) := by
      rw [show 2 * M + (d + 1) = (2 * M + d) + 1 by omega, pow_succ, mul_two]
    have hpos : 1 ≤ 2 ^ (2 * M + d) := Nat.pow_pos (by omega)
    have hmul : M * (2 * M + (d + 1)) = M * (2 * M + d) + M := by ring
    omega

private lemma summable_const_pow_mul_pow_two_pow {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable fun j : ℕ ↦ C ^ j * r ^ (2 ^ j - 1) := by
  by_cases hC0 : C = 0
  · subst hC0
    refine (summable_nat_add_iff 1).mp ?_
    simp [zero_pow (Nat.succ_ne_zero _)]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)) (1 / (2 * C)) (by positivity)
    let M : ℕ := max M₀ 1
    have hrM : r ^ M ≤ 1 / (2 * C) := by
      have hdist := hM₀ M (le_max_left M₀ 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 M)] at hdist
      exact hdist.le
    refine (summable_nat_add_iff (2 * M)).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun d ↦ ?_) (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)))
    have hle1 : r ^ (2 ^ (d + 2 * M) - 1) ≤ (r ^ M) ^ (d + 2 * M) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr0 hr1.le
        (mul_le_two_pow_sub_one M (le_max_right M₀ 1) (by omega))
    have hCrm : C * r ^ M ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hrM hC).trans_eq (by field_simp [hCpos.ne'])
    calc
      C ^ (d + 2 * M) * r ^ (2 ^ (d + 2 * M) - 1)
          ≤ C ^ (d + 2 * M) * (r ^ M) ^ (d + 2 * M) :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (C * r ^ M) ^ (d + 2 * M) := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ (d + 2 * M) := pow_le_pow_left₀ (by positivity) hCrm _
      _ ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)

private lemma mul_ge_pred_add {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u - 1 + (v - 1) + 1 ≤ u * v := by
  have : u = (u - 1) + 1 := (Nat.sub_add_cancel hu).symm
  have : v = (v - 1) + 1 := (Nat.sub_add_cancel hv).symm
  nlinarith

private lemma summable_lambert_quad (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ → ℕ)
    (ha : ∀ n, n + 1 ≤ a n ∧ a n ≤ 2 * (n + 1)) (hb : ∀ m, m + 1 ≤ b m) :
    Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (2 : ℂ) ^ (x.1.1 + x.2.1) *
        (((a x.1.2 * 2 ^ x.1.1 : ℕ) : ℂ) ^ μ *
          q ^ (a x.1.2 * 2 ^ x.1.1 * (b x.2.2 * 2 ^ x.2.1))) := by
  have hf12 := (summable_const_pow_mul_pow_two_pow (C := (2 : ℝ) ^ (μ + 1)) (by positivity)
    (norm_nonneg q) hq).mul_of_nonneg
    ((summable_succ_pow_mul_geom μ (norm_nonneg q) hq).mul_left ((2 : ℝ) ^ μ))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hf34 := (summable_const_pow_mul_pow_two_pow (C := 2) (by positivity)
    (norm_nonneg q) hq).mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg q) hq)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded
    (hf12.mul_of_nonneg hf34 (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun x ↦ ?_
  rcases x with ⟨⟨j, n⟩, ⟨k, m⟩⟩
  have hA : 1 ≤ a n := le_trans (Nat.succ_pos n) (ha n).1
  have hB : 1 ≤ b m := le_trans (Nat.succ_pos m) (hb m)
  have hC : 1 ≤ 2 ^ j := Nat.pow_pos (by omega)
  have hD : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
  have hexp : (n + 1) + m + (2 ^ j - 1) + (2 ^ k - 1) ≤ a n * 2 ^ j * (b m * 2 ^ k) := by
    have h1 := mul_ge_pred_add hA hC
    have h2 := mul_ge_pred_add hB hD
    have h3 := mul_ge_pred_add (Nat.mul_pos hA hC) (Nat.mul_pos hB hD)
    have han := (ha n).1; have hbm := hb m; omega
  have ha_real : (a n : ℝ) ^ μ ≤ (2 : ℝ) ^ μ * (n + 1 : ℝ) ^ μ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (ha n).2) μ
  have hnorm_a : ‖((a n * 2 ^ j : ℕ) : ℂ) ^ μ‖ = (a n : ℝ) ^ μ * ((2 : ℝ) ^ μ) ^ j := by
    rw [norm_pow, Complex.norm_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
      ← pow_mul, mul_comm j μ, pow_mul]
  have hqpow : ‖q‖ ^ (a n * 2 ^ j * (b m * 2 ^ k)) ≤
      ‖q‖ ^ (2 ^ j - 1) * ‖q‖ ^ (n + 1) * (‖q‖ ^ (2 ^ k - 1) * ‖q‖ ^ m) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, pow_add, hnorm_a, norm_pow]
  calc
    (2 : ℝ) ^ j * (2 : ℝ) ^ k * ((a n : ℝ) ^ μ * ((2 : ℝ) ^ μ) ^ j *
        ‖q‖ ^ (a n * 2 ^ j * (b m * 2 ^ k)))
        ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ k * (((2 : ℝ) ^ μ * (n + 1 : ℝ) ^ μ) * ((2 : ℝ) ^ μ) ^ j *
            (‖q‖ ^ (2 ^ j - 1) * ‖q‖ ^ (n + 1) * (‖q‖ ^ (2 ^ k - 1) * ‖q‖ ^ m))) := by gcongr
    _ = (((2 : ℝ) ^ (μ + 1)) ^ j * ‖q‖ ^ (2 ^ j - 1) *
          ((2 : ℝ) ^ μ * ((n + 1 : ℝ) ^ μ * ‖q‖ ^ (n + 1)))) *
        ((2 : ℝ) ^ k * ‖q‖ ^ (2 ^ k - 1) * ‖q‖ ^ m) := by
          rw [show ((2 : ℝ) ^ (μ + 1)) ^ j = ((2 : ℝ) ^ μ) ^ j * (2 : ℝ) ^ j by
            rw [pow_succ, mul_pow]]
          ring

private lemma summable_lambert_inner (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ → ℕ)
    (ha : ∀ n, n + 1 ≤ a n ∧ a n ≤ 2 * (n + 1)) (hb : ∀ m, m + 1 ≤ b m) :
    Summable fun nm : ℕ × ℕ ↦
      ((a nm.1 : ℂ) ^ μ) * q ^ (a nm.1 * 2 ^ j * (b nm.2 * 2 ^ k)) := by
  have hinj : Function.Injective fun nm : ℕ × ℕ ↦ ((j, nm.1), (k, nm.2)) := fun _ _ h ↦
    Prod.ext (congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.1.2) h)
      (congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.2.2) h)
  have hslice := (summable_lambert_quad μ hq a b ha hb).comp_injective hinj
  refine (summable_mul_left_iff (pow_ne_zero ((μ + 1) * j + k) two_ne_zero)).mp
    (hslice.congr fun nm ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul,
    show (2 : ℂ) ^ ((μ + 1) * j + k) = (2 : ℂ) ^ (j + k) * (2 : ℂ) ^ (j * μ) by
      rw [← pow_add]; congr 1; ring]
  ring

private lemma lambert_inner_geom (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (a b A B : ℕ → ℕ)
    (ha : ∀ n, n + 1 ≤ a n ∧ a n ≤ 2 * (n + 1)) (hb : ∀ m, m + 1 ≤ b m)
    (hB : ∀ n, 1 ≤ B n) (hexp : ∀ n m, a n * 2 ^ j * (b m * 2 ^ k) = A n + B n * m) :
    Summable (fun n : ℕ ↦ ((a n : ℂ) ^ μ) * (q ^ A n / (1 - q ^ B n))) ∧
    HasSum (fun nm : ℕ × ℕ ↦ ((a nm.1 : ℂ) ^ μ) * q ^ (a nm.1 * 2 ^ j * (b nm.2 * 2 ^ k)))
      (∑' n : ℕ, ((a n : ℂ) ^ μ) * (q ^ A n / (1 - q ^ B n))) := by
  have hsum : Summable fun nm : ℕ × ℕ ↦ ((a nm.1 : ℂ) ^ μ) * q ^ (A nm.1 + B nm.1 * nm.2) :=
    (summable_lambert_inner μ j k hq a b ha hb).congr fun nm ↦ by rw [hexp]
  have hdg := hasSum_double_geom hq (fun n ↦ (a n : ℂ) ^ μ) A B hB hsum
  exact ⟨hdg.1.summable, hdg.2.congr_fun fun nm ↦ by rw [hexp]⟩

/-- First inner double-sum evaluation (odd $p$, odd $r$) for `‖q‖ < 1`. -/
theorem lambert_inner_odd_odd (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun nm : ℕ × ℕ ↦
      ((2 * nm.1 + 1 : ℂ) ^ μ) * q ^ ((2 * nm.1 + 1) * 2 ^ j * ((2 * nm.2 + 1) * 2 ^ k)))
      (∑' n : ℕ, ((2 * n + 1 : ℂ) ^ μ) *
        (q ^ ((2 * n + 1) * 2 ^ (j + k)) / (1 - q ^ ((2 * n + 1) * 2 ^ (j + k + 1))))) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 1) (fun m ↦ 2 * m + 1)
      (fun n ↦ (2 * n + 1) * 2 ^ (j + k)) (fun n ↦ (2 * n + 1) * 2 ^ (j + k + 1))
      (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
      (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
      (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)).2

/-- Second inner double-sum evaluation (odd $p$, even $r$) for `‖q‖ < 1`. -/
theorem lambert_inner_odd_even (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun nm : ℕ × ℕ ↦
      ((2 * nm.1 + 1 : ℂ) ^ μ) * q ^ ((2 * nm.1 + 1) * 2 ^ j * ((2 * nm.2 + 2) * 2 ^ k)))
      (∑' n : ℕ, ((2 * n + 1 : ℂ) ^ μ) *
        (q ^ ((2 * n + 1) * 2 ^ (j + k + 1)) / (1 - q ^ ((2 * n + 1) * 2 ^ (j + k + 1))))) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 1) (fun m ↦ 2 * m + 2)
      (fun n ↦ (2 * n + 1) * 2 ^ (j + k + 1)) (fun n ↦ (2 * n + 1) * 2 ^ (j + k + 1))
      (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
      (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
      (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)).2

/-- Third inner double-sum evaluation (even $p$, even $r$) for `‖q‖ < 1`. -/
theorem lambert_inner_even_even (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun nm : ℕ × ℕ ↦
      ((2 * nm.1 + 2 : ℂ) ^ μ) * q ^ ((2 * nm.1 + 2) * 2 ^ j * ((2 * nm.2 + 2) * 2 ^ k)))
      (∑' n : ℕ, ((2 * n + 2 : ℂ) ^ μ) *
        (q ^ ((n + 1) * 2 ^ (j + k + 2)) / (1 - q ^ ((n + 1) * 2 ^ (j + k + 2))))) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    (lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 2) (fun m ↦ 2 * m + 2)
      (fun n ↦ (n + 1) * 2 ^ (j + k + 2)) (fun n ↦ (n + 1) * 2 ^ (j + k + 2))
      (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
      (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
      (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)).2

/-- Fourth inner double-sum evaluation (even $p$, odd $r$) for `‖q‖ < 1`. -/
theorem lambert_inner_even_odd (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun nm : ℕ × ℕ ↦
      ((2 * nm.1 + 2 : ℂ) ^ μ) * q ^ ((2 * nm.1 + 2) * 2 ^ j * ((2 * nm.2 + 1) * 2 ^ k)))
      (∑' n : ℕ, ((2 * n + 2 : ℂ) ^ μ) *
        (q ^ ((n + 1) * 2 ^ (j + k + 1)) / (1 - q ^ ((n + 1) * 2 ^ (j + k + 2))))) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    (lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 2) (fun m ↦ 2 * m + 1)
      (fun n ↦ (n + 1) * 2 ^ (j + k + 1)) (fun n ↦ (n + 1) * 2 ^ (j + k + 2))
      (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
      (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
      (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)).2

private lemma div_one_sub_sq_sub {z : ℂ} (hz : ‖z‖ < 1) :
    z / (1 - z ^ 2) - z ^ 2 / (1 - z ^ 2) = z / (1 + z) := by
  have h1 : 1 - z ≠ 0 := fun h ↦ by
    have := sub_eq_zero.mp h; rw [← this, norm_one] at hz; exact lt_irrefl 1 hz
  have h2 : 1 + z ≠ 0 := fun h ↦ by
    have : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one] at hz; exact lt_irrefl 1 hz
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
  field_simp [h1, h2]

private lemma lambert_inner_combined (μ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' nm : ℕ × ℕ,
      (2 : ℂ) ^ (j + k) *
        ((((2 * nm.1 + 1) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 1) * 2 ^ j * ((2 * nm.2 + 1) * 2 ^ k)) +
         (((2 * nm.1 + 2) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 2) * 2 ^ j * ((2 * nm.2 + 2) * 2 ^ k)) -
         (((2 * nm.1 + 2) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 2) * 2 ^ j * ((2 * nm.2 + 1) * 2 ^ k)) -
         (((2 * nm.1 + 1) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 1) * 2 ^ j * ((2 * nm.2 + 2) * 2 ^ k))) =
      (2 : ℂ) ^ ((μ + 1) * j + k) *
        (lambertPlus μ (q ^ (2 ^ (j + k))) -
          (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ (2 ^ (j + k + 1)))) := by
  have hg1 := lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 1) (fun m ↦ 2 * m + 1)
    (fun n ↦ (2 * n + 1) * 2 ^ (j + k)) (fun n ↦ (2 * n + 1) * 2 ^ (j + k + 1))
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
    (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
    (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)
  have hg2 := lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 1) (fun m ↦ 2 * m + 2)
    (fun n ↦ (2 * n + 1) * 2 ^ (j + k + 1)) (fun n ↦ (2 * n + 1) * 2 ^ (j + k + 1))
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
    (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
    (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)
  have hg3 := lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 2) (fun m ↦ 2 * m + 2)
    (fun n ↦ (n + 1) * 2 ^ (j + k + 2)) (fun n ↦ (n + 1) * 2 ^ (j + k + 2))
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
    (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
    (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)
  have hg4 := lambert_inner_geom μ j k hq (fun n ↦ 2 * n + 2) (fun m ↦ 2 * m + 1)
    (fun n ↦ (n + 1) * 2 ^ (j + k + 1)) (fun n ↦ (n + 1) * 2 ^ (j + k + 2))
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
    (fun _ ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
    (fun _ _ ↦ by simp only [pow_add, pow_succ]; ring)
  have hcomb := (((hg1.2.add hg3.2).sub hg4.2).sub hg2.2).mul_left ((2 : ℂ) ^ ((μ + 1) * j + k))
  have hfactor := hcomb.congr_fun (g := fun nm : ℕ × ℕ ↦
      (2 : ℂ) ^ (j + k) *
        ((((2 * nm.1 + 1) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 1) * 2 ^ j * ((2 * nm.2 + 1) * 2 ^ k)) +
         (((2 * nm.1 + 2) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 2) * 2 ^ j * ((2 * nm.2 + 2) * 2 ^ k)) -
         (((2 * nm.1 + 2) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 2) * 2 ^ j * ((2 * nm.2 + 1) * 2 ^ k)) -
         (((2 * nm.1 + 1) * 2 ^ j : ℕ) : ℂ) ^ μ *
            q ^ ((2 * nm.1 + 1) * 2 ^ j * ((2 * nm.2 + 2) * 2 ^ k)))) fun nm ↦ by
    rw [show (2 : ℂ) ^ ((μ + 1) * j + k) = (2 : ℂ) ^ (j + k) * ((2 : ℂ) ^ j) ^ μ by
      rw [← pow_mul, ← pow_add]; congr 1; ring]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    ring
  rw [hfactor.tsum_eq]
  congr 1
  let w : ℂ := q ^ (2 ^ (j + k))
  have hw : ‖w‖ < 1 := (norm_pow_le_of_lt_one hq (Nat.pow_pos (by omega))).trans_lt hq
  have hw2 : w ^ 2 = q ^ (2 ^ (j + k + 1)) := by dsimp only [w]; rw [← pow_mul, pow_succ]
  rw [← (((hg1.1.hasSum.add hg3.1.hasSum).sub hg4.1.hasSum).sub hg2.1.hasSum).tsum_eq,
    ← hw2, ← lambertPlus_odd_sub_even μ hw]
  refine tsum_congr fun n ↦ ?_
  have hz1 : ‖w ^ (2 * n + 1)‖ < 1 := (norm_pow_le_of_lt_one hw (Nat.succ_pos _)).trans_lt hw
  have hz2 : ‖w ^ (2 * n + 2)‖ < 1 := (norm_pow_le_of_lt_one hw (Nat.succ_pos _)).trans_lt hw
  have he1 : q ^ ((2 * n + 1) * 2 ^ (j + k)) = w ^ (2 * n + 1) := by
    dsimp only [w]; rw [← pow_mul, mul_comm]
  have he2 : q ^ ((2 * n + 1) * 2 ^ (j + k + 1)) = (w ^ (2 * n + 1)) ^ 2 := by
    dsimp only [w]; rw [← pow_mul, ← pow_mul, pow_succ]; congr 1; ring
  have he3 : q ^ ((n + 1) * 2 ^ (j + k + 1)) = w ^ (2 * n + 2) := by
    dsimp only [w]; rw [← pow_mul, pow_succ]; congr 1; ring
  have he4 : q ^ ((n + 1) * 2 ^ (j + k + 2)) = (w ^ (2 * n + 2)) ^ 2 := by
    dsimp only [w]; rw [← pow_mul, ← pow_mul, pow_add]; congr 1; ring
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, he1, he2, he3, he4]
  linear_combination
    ((2 * n + 1 : ℂ) ^ μ) * div_one_sub_sq_sub hz1 - ((2 * n + 2 : ℂ) ^ μ) * div_one_sub_sq_sub hz2

/-- Repaired general-$\mu$ complex Lambert series multisection identity for every `μ : ℕ` and
`‖q‖ < 1`, with the exact prefactor $2^{(\mu+1)j + k}$. -/
theorem cor5_1_2 (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦
      (2 : ℂ) ^ ((μ + 1) * p.1 + p.2) *
        (lambertPlus μ (q ^ (2 ^ (p.1 + p.2))) -
          (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ (2 ^ (p.1 + p.2 + 1)))))
      (lambertMinus μ q) := by
  let b : ℕ → ℕ → ℂ := fun p r ↦ ((p : ℂ) ^ μ) * q ^ (p * r)
  have hb : HasSum (fun p : ℕ × ℕ ↦ b (p.1 + 1) (p.2 + 1)) (lambertMinus μ q) := by
    simpa [b] using hasSum_lambertMinus_double μ hq
  have h1 := summable_lambert_quad μ hq (fun n ↦ 2 * n + 1) (fun m ↦ 2 * m + 1)
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
  have h2 := summable_lambert_quad μ hq (fun n ↦ 2 * n + 2) (fun m ↦ 2 * m + 2)
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
  have h3 := summable_lambert_quad μ hq (fun n ↦ 2 * n + 2) (fun m ↦ 2 * m + 1)
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
  have h4 := summable_lambert_quad μ hq (fun n ↦ 2 * n + 1) (fun m ↦ 2 * m + 2)
    (fun _ ↦ ⟨by omega, by omega⟩) (fun _ ↦ by omega)
  have hsum : Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (2 : ℂ) ^ (x.1.1 + x.2.1) •
        (b ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) +
         b ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) -
         b ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) -
         b ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)) :=
    (((h1.add h2).sub h3).sub h4).congr fun _ ↦ by dsimp only [b, smul_eq_mul]; ring
  refine (prop5_1_sum_iterated (𝕜 := ℂ) b hb hsum).congr_fun fun jk ↦ ?_
  simpa [b, smul_eq_mul] using (lambert_inner_combined μ jk.1 jk.2 hq).symm

/-- `tsum` form of the repaired general-$\mu$ complex Lambert series multisection identity. -/
theorem cor5_1_2_tsum (μ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    lambertMinus μ q = ∑' p : ℕ × ℕ,
      (2 : ℂ) ^ ((μ + 1) * p.1 + p.2) *
        (lambertPlus μ (q ^ (2 ^ (p.1 + p.2))) -
          (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ (2 ^ (p.1 + p.2 + 1)))) :=
  (cor5_1_2 μ hq).tsum_eq.symm

/-- Real version of the repaired general-$\mu$ Lambert series multisection identity for
`|q| < 1`. -/
theorem cor5_1_2_real (μ : ℕ) {q : ℝ} (hq : |q| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
      (2 : ℝ) ^ ((μ + 1) * p.1 + p.2) *
        (lambertPlusReal μ (q ^ (2 ^ (p.1 + p.2))) -
          (2 : ℝ) ^ (μ + 1) * lambertPlusReal μ (q ^ (2 ^ (p.1 + p.2 + 1)))))
      (lambertMinusReal μ q) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hre := Complex.hasSum_re (cor5_1_2 μ hqc)
  rw [← ofReal_lambertMinusReal μ q, Complex.ofReal_re] at hre
  refine hre.congr_fun fun p ↦ ?_
  have hterm : ((2 : ℂ) ^ ((μ + 1) * p.1 + p.2) *
      (lambertPlus μ ((q : ℂ) ^ (2 ^ (p.1 + p.2))) -
        (2 : ℂ) ^ (μ + 1) * lambertPlus μ ((q : ℂ) ^ (2 ^ (p.1 + p.2 + 1))))) =
      (((2 : ℝ) ^ ((μ + 1) * p.1 + p.2) *
        (lambertPlusReal μ (q ^ (2 ^ (p.1 + p.2))) -
          (2 : ℝ) ^ (μ + 1) * lambertPlusReal μ (q ^ (2 ^ (p.1 + p.2 + 1)))) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
      ofReal_lambertPlusReal]
  rw [hterm, Complex.ofReal_re]

/-- Complex $\mu = 1$ Lambert series multisection identity for `‖q‖ < 1`. -/
theorem cor5_1_1 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦
      (2 : ℂ) ^ (2 * p.1 + p.2) *
        (lambertPlus 1 (q ^ (2 ^ (p.1 + p.2))) -
          4 * lambertPlus 1 (q ^ (2 ^ (p.1 + p.2 + 1)))))
      (lambertMinus 1 q) :=
  (cor5_1_2 1 hq).congr_fun fun _ ↦ by norm_num

/-- `tsum` form of the complex $\mu = 1$ Lambert series multisection identity for `‖q‖ < 1`. -/
theorem cor5_1_1_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    lambertMinus 1 q = ∑' p : ℕ × ℕ,
      (2 : ℂ) ^ (2 * p.1 + p.2) *
        (lambertPlus 1 (q ^ (2 ^ (p.1 + p.2))) -
          4 * lambertPlus 1 (q ^ (2 ^ (p.1 + p.2 + 1)))) :=
  (cor5_1_1 hq).tsum_eq.symm

/-- Real $\mu = 1$ Lambert series multisection identity for `|q| < 1`. -/
theorem cor5_1_1_real {q : ℝ} (hq : |q| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
      (2 : ℝ) ^ (2 * p.1 + p.2) *
        (lambertPlusReal 1 (q ^ (2 ^ (p.1 + p.2))) -
          4 * lambertPlusReal 1 (q ^ (2 ^ (p.1 + p.2 + 1)))))
      (lambertMinusReal 1 q) :=
  (cor5_1_2_real 1 hq).congr_fun fun _ ↦ by norm_num

private lemma lambertPlusReal_two_diff_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 16) :
    0 < lambertPlusReal 2 u - (2 : ℝ) ^ 3 * lambertPlusReal 2 (u ^ 2) := by
  have huc : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]; linarith
  have hre := Complex.hasSum_re (hasSum_lambertPlus_odd_sub_even 2 huc)
  have hval : (lambertPlus 2 (u : ℂ) - (2 : ℂ) ^ 3 * lambertPlus 2 ((u : ℂ) ^ 2)).re =
      lambertPlusReal 2 u - (2 : ℝ) ^ 3 * lambertPlusReal 2 (u ^ 2) := by
    rw [show lambertPlus 2 (u : ℂ) - (2 : ℂ) ^ 3 * lambertPlus 2 ((u : ℂ) ^ 2) =
        ((lambertPlusReal 2 u - (2 : ℝ) ^ 3 * lambertPlusReal 2 (u ^ 2) : ℝ) : ℂ) by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        ofReal_lambertPlusReal], Complex.ofReal_re]
  rw [hval] at hre
  have hreal : HasSum (fun n : ℕ ↦
      ((2 * n + 1 : ℝ) ^ 2) * (u ^ (2 * n + 1) / (1 + u ^ (2 * n + 1))) -
      ((2 * n + 2 : ℝ) ^ 2) * (u ^ (2 * n + 2) / (1 + u ^ (2 * n + 2))))
      (lambertPlusReal 2 u - (2 : ℝ) ^ 3 * lambertPlusReal 2 (u ^ 2)) :=
    hre.congr_fun fun n ↦ by
      rw [show ((2 * n + 1 : ℂ) ^ 2) * ((u : ℂ) ^ (2 * n + 1) / (1 + (u : ℂ) ^ (2 * n + 1))) -
          ((2 * n + 2 : ℂ) ^ 2) * ((u : ℂ) ^ (2 * n + 2) / (1 + (u : ℂ) ^ (2 * n + 2))) =
          ((((2 * n + 1 : ℝ) ^ 2) * (u ^ (2 * n + 1) / (1 + u ^ (2 * n + 1))) -
            ((2 * n + 2 : ℝ) ^ 2) * (u ^ (2 * n + 2) / (1 + u ^ (2 * n + 2))) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
  have hterm_pos : ∀ n : ℕ, 0 < ((2 * n + 1 : ℝ) ^ 2) * (u ^ (2 * n + 1) / (1 + u ^ (2 * n + 1))) -
      ((2 * n + 2 : ℝ) ^ 2) * (u ^ (2 * n + 2) / (1 + u ^ (2 * n + 2))) := fun n ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow1 : 0 < u ^ (2 * n + 1) := pow_pos hu0 _
    have hpow1_le : u ^ (2 * n + 1) ≤ 1 := pow_le_one₀ hu0.le (by linarith)
    have hpow2 : 0 ≤ u ^ (2 * n + 2) := pow_nonneg hu0.le _
    have h1 : (1 / 2 : ℝ) * u ^ (2 * n + 1) ≤ u ^ (2 * n + 1) / (1 + u ^ (2 * n + 1)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h2 : u ^ (2 * n + 2) / (1 + u ^ (2 * n + 2)) ≤ u ^ (2 * n + 2) :=
      div_le_self hpow2 (by linarith)
    have h3 : u ^ (2 * n + 2) ≤ (1 / 16 : ℝ) * u ^ (2 * n + 1) := by rw [pow_succ]; nlinarith
    have h4 : (2 * n + 2 : ℝ) ^ 2 ≤ 4 * (2 * n + 1 : ℝ) ^ 2 := by nlinarith
    have h5 : (1 : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2 := by nlinarith
    nlinarith
  rw [← hreal.tsum_eq]
  exact hreal.summable.tsum_pos (fun n ↦ (hterm_pos n).le) 0 (hterm_pos 0)

/-- Counterexample refuting the literal prefactor $2^{2j+k}$ for $\mu \ge 1$: at $\mu = 2$ and
$q = 1/16$, the literal double series converges to a value strictly smaller in real part than
`lambertMinus 2 (1 / 16)`. -/
theorem cor5_1_2_literal_counterexample :
    ∃ (μ : ℕ) (q : ℂ), 1 ≤ μ ∧ ‖q‖ < 1 ∧
      Summable (fun p : ℕ × ℕ ↦
        (2 : ℂ) ^ (2 * p.1 + p.2) *
          (lambertPlus μ (q ^ (2 ^ (p.1 + p.2))) -
            (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ (2 ^ (p.1 + p.2 + 1))))) ∧
      (∑' p : ℕ × ℕ,
        (2 : ℂ) ^ (2 * p.1 + p.2) *
          (lambertPlus μ (q ^ (2 ^ (p.1 + p.2))) -
            (2 : ℂ) ^ (μ + 1) * lambertPlus μ (q ^ (2 ^ (p.1 + p.2 + 1))))) ≠
        lambertMinus μ q := by
  let r : ℝ := 1 / 16
  let q : ℂ := (r : ℂ)
  have hr0 : 0 < r := by positivity
  have hr1 : |r| < 1 := by rw [abs_of_pos hr0]; norm_num [r]
  have hqc : ‖q‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let d : ℕ × ℕ → ℝ := fun p ↦
    lambertPlusReal 2 (r ^ (2 ^ (p.1 + p.2))) -
      (2 : ℝ) ^ 3 * lambertPlusReal 2 (r ^ (2 ^ (p.1 + p.2 + 1)))
  have hd_pos : ∀ p : ℕ × ℕ, 0 < d p := fun p ↦ by
    have hu1 : r ^ (2 ^ (p.1 + p.2)) ≤ 1 / 16 :=
      (pow_le_pow_of_le_one hr0.le (by norm_num [r]) (Nat.pow_pos (by omega))).trans_eq
        (by simp [r])
    simpa only [d, show (r ^ (2 ^ (p.1 + p.2))) ^ 2 = r ^ (2 ^ (p.1 + p.2 + 1)) by
      rw [← pow_mul, pow_succ]] using lambertPlusReal_two_diff_pos (pow_pos hr0 _) hu1
  have htrue : HasSum (fun p : ℕ × ℕ ↦ (2 : ℝ) ^ (3 * p.1 + p.2) * d p) (lambertMinusReal 2 r) :=
    cor5_1_2_real 2 hr1
  have hle : ∀ p : ℕ × ℕ, (2 : ℝ) ^ (2 * p.1 + p.2) * d p ≤ (2 : ℝ) ^ (3 * p.1 + p.2) * d p :=
    fun p ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (hd_pos p).le
  have hsum_lit_real : Summable fun p : ℕ × ℕ ↦ (2 : ℝ) ^ (2 * p.1 + p.2) * d p :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (by positivity) (hd_pos p).le) hle htrue.summable
  have hlt : (∑' p : ℕ × ℕ, (2 : ℝ) ^ (2 * p.1 + p.2) * d p) < lambertMinusReal 2 r := by
    rw [← htrue.tsum_eq]
    refine hsum_lit_real.tsum_lt_tsum (i := (1, 0)) hle ?_ htrue.summable
    have hdp := hd_pos (1, 0); norm_num; linarith
  have hcast_term : ∀ p : ℕ × ℕ,
      (2 : ℂ) ^ (2 * p.1 + p.2) *
        (lambertPlus 2 (q ^ (2 ^ (p.1 + p.2))) -
          (2 : ℂ) ^ 3 * lambertPlus 2 (q ^ (2 ^ (p.1 + p.2 + 1)))) =
      (((2 : ℝ) ^ (2 * p.1 + p.2) * d p : ℝ) : ℂ) := fun p ↦ by
    simp only [d, q, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, ofReal_lambertPlusReal]
  have hsum_lit : Summable fun p : ℕ × ℕ ↦
      (2 : ℂ) ^ (2 * p.1 + p.2) *
        (lambertPlus 2 (q ^ (2 ^ (p.1 + p.2))) -
          (2 : ℂ) ^ 3 * lambertPlus 2 (q ^ (2 ^ (p.1 + p.2 + 1)))) :=
    (Complex.ofRealCLM.summable hsum_lit_real).congr fun p ↦ (hcast_term p).symm
  refine ⟨2, q, by omega, hqc, hsum_lit, fun heq ↦ ?_⟩
  have hre := congrArg Complex.re heq
  rw [Complex.re_tsum hsum_lit, ← ofReal_lambertMinusReal 2 r, Complex.ofReal_re,
    tsum_congr fun p ↦ by rw [hcast_term p, Complex.ofReal_re]] at hre
  linarith

end LambertSeries

end Papers.arxiv_2305_17585

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2301_12771.Exceptional
public import Papers.arxiv_2301_12771.SigmaVariety

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Polynomial Reducibility on Finite Sets: Degree Bounds, Upper Sets, and Predecessor Closedness

This module formalizes the degree-bound core and Zariski-closedness of predecessor loci in Section
2.5 ("Polynomial reducibility on finite sets", lines 1188–1346) together with the canonical subset
definitions $\mathcal{E}_n, \mathcal{E}_n^*$ (lines 1074–1079) of Riccardo Camerlo and Carla
Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Degree bounds**: `ValidDegreeTriple`, `validDegreeTriple_iff_rat`,
  `validDegreeTriple_of_preimage_finSubsetSet`, `rat_natDegree_bounds_of_preimage_finSubsetSet`,
  `exists_validDegreeTriple_iff`, `exists_validDegreeTriple_of_sq_lt`,
  `least_card_validDegreeTriple`, `mem_finSubsetSet_two_mul_sub_one_or_two_mul_of_natDegree_eq_two`.
- **Finiteness of reducing polynomials & privileged reductions**:
  `finite_polynomials_reducing_finSubsetSet`, `exists_privileged_reduction`.
- **Upper sets of finite polynomial classes**: `finite_upperSet_of_sigmaFin_pos`,
  `finite_sigma_upperSet_of_sigmaFin_pos`, `erratum_upperSet_sigmaFin_zero_infinite`.
- **Predecessor subvarieties**: `PredClassesDeg`, `PredClasses`,
  `predClasses_eq_biUnion_predClassesDeg`, `isClosed_predClassesDeg`, `isClosed_predClasses`,
  `erratum_varietypol_not_sufficient`.
- **Exceptional class loci $\mathcal{E}_n$ and $\mathcal{E}_n^*$**:
  `card_charPermGroup_eq_of_polyBireducible`, `IsEvenExceptionalSet`, `IsEvenExceptionalClass`,
  `ExceptionalClasses`, `EvenExceptionalClasses`.

## Source correspondence

- `\eqref{conditiong}`–`\eqref{unionintervals}` (lines 1189–1228): `ValidDegreeTriple`,
  `validDegreeTriple_iff_rat`, `validDegreeTriple_of_preimage_finSubsetSet`,
  `rat_natDegree_bounds_of_preimage_finSubsetSet`, `exists_validDegreeTriple_iff`,
  `exists_validDegreeTriple_of_sq_lt`, `least_card_validDegreeTriple`,
  `mem_finSubsetSet_two_mul_sub_one_or_two_mul_of_natDegree_eq_two`.
- `\label{040920221508}` (lines 1231–1242): `finite_polynomials_reducing_finSubsetSet`.
- `\label{lemmaprivileged}` (lines 1244–1266): `exists_privileged_reduction`.
- `\label{180920220929}` (lines 1272–1284): `finite_upperSet_of_sigmaFin_pos`,
  `finite_sigma_upperSet_of_sigmaFin_pos`, `erratum_upperSet_sigmaFin_zero_infinite`.
- `\label{03112022}`, `\eqref{varietypol}` (lines 1286–1345):
  `PredClassesDeg`, `PredClasses`, `predClasses_eq_biUnion_predClassesDeg`,
  `isClosed_predClassesDeg`, `isClosed_predClasses`, `erratum_varietypol_not_sufficient`.
- Definition of $\mathcal{E}_n, \mathcal{E}_n^*$ (lines 1074–1079): `IsEvenExceptionalSet`,
  `IsEvenExceptionalClass`, `ExceptionalClasses`, `EvenExceptionalClasses`.

## Formalization Notes

- `main.tex` lines 1272–1277 (`\label{180920220929}`,
  `arXiv:2301.12771v1`): $\bigcup_{m \in \mathbb{N}} \Sigma_m$ includes $m = 0$ ($\Sigma_0 =
  \{[\emptyset]\}$), for which $\{\Xi \mid [\emptyset] \le_p \Xi\}$ is infinite since $\emptyset$
  reduces via constant polynomials to every proper subset of $k$
  (`erratum_upperSet_sigmaFin_zero_infinite`). Finiteness holds for all $m \ge 1$
  (`finite_upperSet_of_sigmaFin_pos`).
- `main.tex` lines 1333–1340 (`\eqref{varietypol}` in the proof of
  `\label{bidimvar}`, `arXiv:2301.12771v1`): the point-evaluation equations `\eqref{varietypol}`
  ensure $\{a_1, \dots, a_m\} \subseteq P^{-1}(B)$ without ruling out extra preimages outside
  $\{a_1, \dots, a_m\}$ (`erratum_varietypol_not_sufficient`). Enforcing full fiber factorizations
  on every block yields the closedness conclusion (`isClosed_predClassesDeg`,
  `isClosed_predClasses`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Polynomial Set TopologicalSpace

/-! ### 1. Degree bounds (`\eqref{conditiong}`–`\eqref{unionintervals}`) -/

section DegreeBounds

/-- Arithmetic condition `2 ≤ n ∧ n < m ∧ γ * (n - 1) + 1 ≤ m ∧ m ≤ γ * n` governing the degree
`γ` of any polynomial reducing an `m`-element set to an `n`-element set. -/
def ValidDegreeTriple (n m γ : ℕ) : Prop :=
  2 ≤ n ∧ n < m ∧ γ * (n - 1) + 1 ≤ m ∧ m ≤ γ * n

lemma validDegreeTriple_def (n m γ : ℕ) :
    ValidDegreeTriple n m γ = (2 ≤ n ∧ n < m ∧ γ * (n - 1) + 1 ≤ m ∧ m ≤ γ * n) := rfl

@[simp, grind =]
lemma validDegreeTriple_iff {n m γ : ℕ} :
    ValidDegreeTriple n m γ ↔ 2 ≤ n ∧ n < m ∧ γ * (n - 1) + 1 ≤ m ∧ m ≤ γ * n := Iff.rfl

/-- Any degree `γ` satisfying `ValidDegreeTriple n m γ` satisfies `2 ≤ γ`. -/
lemma ValidDegreeTriple.two_le_deg {n m γ : ℕ} (h : ValidDegreeTriple n m γ) : 2 ≤ γ := by
  rcases h with ⟨_, hnm, _, hm⟩
  by_contra hlt
  have h1 : γ ≤ 1 := by omega
  nlinarith

/-- Any degree `γ` satisfying `ValidDegreeTriple n m γ` satisfies `γ < m`. -/
lemma ValidDegreeTriple.lt_card {n m γ : ℕ} (h : ValidDegreeTriple n m γ) : γ < m := by
  have hγ : 2 ≤ γ := h.two_le_deg
  rcases h with ⟨hn, _, hlo, _⟩
  have hge : γ ≤ γ * (n - 1) := Nat.le_mul_of_pos_right γ (by omega)
  omega

/-- Membership characterization of `ValidDegreeTriple n m γ` as `Finset.Icc` bounds. -/
lemma validDegreeTriple_iff_mem_Icc {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    ValidDegreeTriple n m γ ↔ γ ∈ Finset.Icc ((m + n - 1) / n) ((m - 1) / (n - 1)) := by
  rw [validDegreeTriple_iff, Finset.mem_Icc]
  have hpos_n : 0 < n := by omega
  have hpos_n1 : 0 < n - 1 := by omega
  have hdiv_lo : (m + n - 1) / n ≤ γ ↔ m ≤ γ * n := by
    rw [Nat.div_le_iff_le_mul_add_pred hpos_n, mul_comm n γ]
    omega
  have hdiv_hi : γ ≤ (m - 1) / (n - 1) ↔ γ * (n - 1) + 1 ≤ m := by
    rw [Nat.le_div_iff_mul_le hpos_n1]
    omega
  rw [hdiv_lo, hdiv_hi]
  exact ⟨fun h ↦ ⟨h.2.2.2, h.2.2.1⟩, fun h ↦ ⟨hn, hnm, h.2, h.1⟩⟩

/-- Equivalence between `ValidDegreeTriple n m γ` and the rational degree bounds
`(m : ℚ) / n ≤ γ ∧ (γ : ℚ) ≤ (m - 1 : ℚ) / (n - 1)`. -/
theorem validDegreeTriple_iff_rat {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    ValidDegreeTriple n m γ ↔
      (m : ℚ) / (n : ℚ) ≤ (γ : ℚ) ∧ (γ : ℚ) ≤ ((m : ℚ) - 1) / ((n : ℚ) - 1) := by
  rw [validDegreeTriple_iff]
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℚ) < (n : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hn_pos, le_div_iff₀ hn1_pos]
  have hlo_iff : γ * (n - 1) + 1 ≤ m ↔ (γ : ℚ) * ((n : ℚ) - 1) ≤ (m : ℚ) - 1 := by
    have hcast : ((γ * (n - 1) + 1 : ℕ) : ℚ) = (γ : ℚ) * ((n : ℚ) - 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hq : ((γ * (n - 1) + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
      linarith
    · exact_mod_cast (by linarith : ((γ * (n - 1) + 1 : ℕ) : ℚ) ≤ (m : ℚ))
  have hhi_iff : m ≤ γ * n ↔ (m : ℚ) ≤ (γ : ℚ) * (n : ℚ) := by
    rw [← Nat.cast_mul]; exact Nat.cast_le.symm
  rw [hlo_iff, hhi_iff]
  exact ⟨fun h ↦ ⟨h.2.2.2, h.2.2.1⟩, fun h ↦ ⟨hn, hnm, h.2, h.1⟩⟩

private lemma natDegree_ne_zero_of_finSubsetSet_preimage {k : Type*} [Field k] [Infinite k]
    {m : ℕ} (hm : 1 ≤ m) {A B : Set k} (hA : A ∈ FinSubsetSet k m) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) : P.natDegree ≠ 0 := by
  intro h0
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
  have hAne : A.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [(mem_finSubsetSet_iff.mp hA).2]; omega)
  by_cases hc : c ∈ B
  · have huniv : A = Set.univ := by rw [hP]; ext x; simp [hc]
    exact Set.infinite_univ (huniv ▸ (mem_finSubsetSet_iff.mp hA).1)
  · obtain ⟨a, ha⟩ := hAne
    rw [hP] at ha
    simp [hc] at ha

private lemma sum_multiset_count_le_card {α : Type*} [DecidableEq α] (s : Multiset α)
    (T : Finset α) : (∑ x ∈ T, s.count x) ≤ s.card := by
  calc
    ∑ x ∈ T, s.count x = ∑ x ∈ T ∩ s.toFinset, s.count x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hxT hxnot ↦ ?_
      rw [Finset.mem_inter, Multiset.mem_toFinset] at hxnot
      exact Multiset.count_eq_zero.mpr (fun hxs ↦ hxnot ⟨hxT, hxs⟩)
    _ ≤ ∑ x ∈ s.toFinset, s.count x :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = s.card := Multiset.toFinset_sum_count_eq s

private lemma sum_multiset_count_eq_card {α : Type*} [DecidableEq α] (s : Multiset α)
    (T : Finset α) (hsub : ∀ x ∈ s, x ∈ T) : (∑ x ∈ T, s.count x) = s.card := by
  rw [← Multiset.toFinset_sum_count_eq s]
  symm
  refine Finset.sum_subset (fun x hx ↦ hsub x (Multiset.mem_toFinset.mp hx)) fun x _ hxnot ↦ ?_
  exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hxnot)

/-- Over an algebraically closed field of characteristic zero, if `P` reduces an `m`-element set
`A` to an `n`-element set `B` with `2 ≤ n < m`, then `ValidDegreeTriple n m P.natDegree` and
`2 ≤ P.natDegree`. -/
theorem validDegreeTriple_of_preimage_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) {A B : Set k}
    (hA : A ∈ FinSubsetSet k m) (hB : B ∈ FinSubsetSet k n) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) : ValidDegreeTriple n m P.natDegree ∧ 2 ≤ P.natDegree := by
  classical
  have hA' := mem_finSubsetSet_iff.mp hA
  have hB' := mem_finSubsetSet_iff.mp hB
  have hdeg_ne : P.natDegree ≠ 0 :=
    natDegree_ne_zero_of_finSubsetSet_preimage (by omega) hA hP
  set γ := P.natDegree
  let AF : Finset k := hA'.1.toFinset
  let BF : Finset k := hB'.1.toFinset
  have hAF_card : AF.card = m := by rw [← Set.ncard_eq_toFinset_card _ hA'.1, hA'.2]
  have hBF_card : BF.card = n := by rw [← Set.ncard_eq_toFinset_card _ hB'.1, hB'.2]
  have hmaps : ∀ a ∈ AF, P.eval a ∈ BF := fun a ha ↦ by
    have haA : a ∈ A := hA'.1.mem_toFinset.mp ha
    rw [hP] at haA
    exact hB'.1.mem_toFinset.mpr haA
  have hfiber_sum : ∀ b ∈ BF,
      (∑ a ∈ AF with P.eval a = b, (P - Polynomial.C b).rootMultiplicity a) = γ := by
    intro b hb
    have hsub : ∀ x ∈ (P - Polynomial.C b).roots, x ∈ AF.filter (fun a ↦ P.eval a = b) := by
      intro x hx
      have hroot : P.eval x = b :=
        sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots hx)
      have hxA : x ∈ A := by
        rw [hP]; simpa [hroot] using hB'.1.mem_toFinset.mp hb
      exact Finset.mem_filter.mpr ⟨hA'.1.mem_toFinset.mpr hxA, hroot⟩
    have hcnt : (∑ a ∈ AF with P.eval a = b, (P - Polynomial.C b).rootMultiplicity a) =
        (P - Polynomial.C b).roots.card := by
      simp_rw [← Polynomial.count_roots]
      exact sum_multiset_count_eq_card _ _ hsub
    rw [hcnt, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_sub_C]
  have hpos_mult : ∀ b ∈ BF, ∀ a ∈ AF.filter (fun a ↦ P.eval a = b),
      1 ≤ (P - Polynomial.C b).rootMultiplicity a := by
    intro b _ a ha
    have hev : P.eval a = b := (Finset.mem_filter.mp ha).2
    have hne : P - Polynomial.C b ≠ 0 := fun h0 ↦
      hdeg_ne (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
    exact (Polynomial.rootMultiplicity_pos hne).mpr (by simp [Polynomial.IsRoot.def, hev])
  have hcard_part : (∑ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card) = m := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps] at hAF_card
    exact hAF_card
  have hm_le : m ≤ γ * n := by
    have hle : ∀ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card ≤ γ := fun b hb ↦ by
      rw [← hfiber_sum b hb, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (hpos_mult b hb)
    calc
      m = ∑ b ∈ BF, (AF.filter (fun a ↦ P.eval a = b)).card := hcard_part.symm
      _ ≤ ∑ _b ∈ BF, γ := Finset.sum_le_sum hle
      _ = n * γ := by rw [Finset.sum_const, hBF_card, smul_eq_mul]
      _ = γ * n := mul_comm n γ
  have hram_eq : (∑ a ∈ AF, ((P - Polynomial.C (P.eval a)).rootMultiplicity a - 1)) + m =
      γ * n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hcard_part, ← Finset.sum_add_distrib]
    have hper_b : ∀ b ∈ BF,
        (∑ a ∈ AF with P.eval a = b, ((P - Polynomial.C (P.eval a)).rootMultiplicity a - 1)) +
          (AF.filter (fun a ↦ P.eval a = b)).card = γ := by
      intro b hb
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← hfiber_sum b hb]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hev : P.eval a = b := (Finset.mem_filter.mp ha).2
      have h1 := hpos_mult b hb a ha
      rw [hev]
      omega
    rw [Finset.sum_congr rfl hper_b, Finset.sum_const, hBF_card, smul_eq_mul, mul_comm]
  have hram_le : (∑ a ∈ AF, ((P - Polynomial.C (P.eval a)).rootMultiplicity a - 1)) ≤ γ - 1 := by
    have hle_deriv : ∀ a ∈ AF,
        (P - Polynomial.C (P.eval a)).rootMultiplicity a - 1 ≤ P.derivative.roots.count a := by
      intro a _
      rw [Polynomial.count_roots]
      have hd := Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity
        (P - Polynomial.C (P.eval a)) a
      simpa [Polynomial.derivative_sub, Polynomial.derivative_C] using hd
    calc
      ∑ a ∈ AF, ((P - Polynomial.C (P.eval a)).rootMultiplicity a - 1)
          ≤ ∑ a ∈ AF, P.derivative.roots.count a := Finset.sum_le_sum hle_deriv
      _ ≤ P.derivative.roots.card := sum_multiset_count_le_card P.derivative.roots AF
      _ ≤ P.derivative.natDegree := Polynomial.card_roots' P.derivative
      _ = γ - 1 := Polynomial.natDegree_derivative P
  have hlo : γ * (n - 1) + 1 ≤ m := by
    have hmul : γ * (n - 1) = γ * n - γ := Nat.mul_sub_one γ n
    omega
  have hvt : ValidDegreeTriple n m γ := ⟨hn, hnm, hlo, hm_le⟩
  exact ⟨hvt, hvt.two_le_deg⟩

/-- Rational degree bounds `(m : ℚ) / n ≤ P.natDegree ∧ (P.natDegree : ℚ) ≤ (m - 1) / (n - 1)`
for any polynomial `P` reducing `A ∈ FinSubsetSet k m` to `B ∈ FinSubsetSet k n` (`2 ≤ n < m`). -/
theorem rat_natDegree_bounds_of_preimage_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) {A B : Set k}
    (hA : A ∈ FinSubsetSet k m) (hB : B ∈ FinSubsetSet k n) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) :
    (m : ℚ) / (n : ℚ) ≤ (P.natDegree : ℚ) ∧
      (P.natDegree : ℚ) ≤ ((m : ℚ) - 1) / ((n : ℚ) - 1) :=
  (validDegreeTriple_iff_rat hn hnm).mp
    (validDegreeTriple_of_preimage_finSubsetSet hn hnm hA hB hP).1

/-- Quotient-remainder characterization of the existence of `γ` with `ValidDegreeTriple n m γ`:
for `2 ≤ n < m`, such a `γ` exists iff `m = (m / n) * n` or `(m / n + 1) * n - m / n ≤ m`. -/
theorem exists_validDegreeTriple_iff {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    (∃ γ : ℕ, ValidDegreeTriple n m γ) ↔
      m = (m / n) * n ∨ (m / n + 1) * n - m / n ≤ m := by
  have hdiv : (m / n) * n + m % n = m := by rw [mul_comm]; exact Nat.div_add_mod m n
  have hmod_lt : m % n < n := Nat.mod_lt m (by omega)
  have he_pos : 1 ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  constructor
  · rintro ⟨γ, _, _, hlo, hhi⟩
    by_cases hrem : m % n = 0
    · left; omega
    · right
      have hmod_pos : 0 < m % n := Nat.pos_of_ne_zero hrem
      have he_lt : m / n < γ := by nlinarith
      have he1 : m / n + 1 ≤ γ := by omega
      have hmul_le : (m / n + 1) * (n - 1) + 1 ≤ γ * (n - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) he1) 1
      have hexp : (m / n + 1) * n - m / n = (m / n + 1) * (n - 1) + 1 := by
        have h1 : (m / n + 1) * (n - 1) = (m / n + 1) * n - (m / n + 1) :=
          Nat.mul_sub_one (m / n + 1) n
        have h2 : m / n + 1 ≤ (m / n + 1) * n := Nat.le_mul_of_pos_right (m / n + 1) (by omega)
        omega
      omega
  · intro h
    by_cases hrem : m % n = 0
    · refine ⟨m / n, hn, hnm, ?_, by omega⟩
      have h1 : (m / n) * (n - 1) = (m / n) * n - m / n := Nat.mul_sub_one (m / n) n
      have h2 : m / n ≤ (m / n) * n := Nat.le_mul_of_pos_right (m / n) (by omega)
      omega
    · rcases h with hmul_eq | hineq
      · omega
      · refine ⟨m / n + 1, hn, hnm, ?_, by nlinarith⟩
        have h1 : (m / n + 1) * (n - 1) = (m / n + 1) * n - (m / n + 1) :=
          Nat.mul_sub_one (m / n + 1) n
        have h2 : m / n + 1 ≤ (m / n + 1) * n := Nat.le_mul_of_pos_right (m / n + 1) (by omega)
        omega

/-- Every `m ≥ (n - 1) ^ 2 + 1` (`2 ≤ n < m`) admits `γ ≥ 2` satisfying
`ValidDegreeTriple n m γ`. -/
theorem exists_validDegreeTriple_of_sq_lt {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hsq : (n - 1) ^ 2 + 1 ≤ m) : ∃ γ : ℕ, 2 ≤ γ ∧ ValidDegreeTriple n m γ := by
  suffices hex : ∃ γ : ℕ, ValidDegreeTriple n m γ by
    obtain ⟨γ, hγ⟩ := hex
    exact ⟨γ, hγ.two_le_deg, hγ⟩
  rw [exists_validDegreeTriple_iff hn hnm]
  have hdiv : (m / n) * n + m % n = m := by rw [mul_comm]; exact Nat.div_add_mod m n
  have hmod_lt : m % n < n := Nat.mod_lt m (by omega)
  by_cases hrem : m % n = 0
  · left; omega
  · right
    have hmod_pos : 0 < m % n := Nat.pos_of_ne_zero hrem
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
    have hsq' : (d + 1) * (d + 1) + 1 ≤ m := by
      have hsub : d + 2 - 1 = d + 1 := by omega
      rw [hsub, sq] at hsq
      exact hsq
    rw [Nat.sub_le_iff_le_add]
    by_cases he_ge : d + 1 ≤ m / (d + 2)
    · nlinarith
    · have he_eq : m / (d + 2) = d := by nlinarith
      rw [he_eq]
      nlinarith

/-- `ValidDegreeTriple n (2 * n - 1) 2` holds for every `2 ≤ n`. -/
lemma validDegreeTriple_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ValidDegreeTriple n (2 * n - 1) 2 := by
  refine ⟨hn, by omega, ?_, by omega⟩
  have h : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  omega

/-- Any `ValidDegreeTriple n m γ` forces `2 * n - 1 ≤ m`. -/
lemma two_mul_sub_one_le_of_validDegreeTriple {n m γ : ℕ} (h : ValidDegreeTriple n m γ) :
    2 * n - 1 ≤ m := by
  have hγ : 2 ≤ γ := h.two_le_deg
  rcases h with ⟨hn, _, hlo, _⟩
  have hmul : 2 * (n - 1) + 1 ≤ γ * (n - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) hγ) 1
  omega

/-- Any `ValidDegreeTriple n (2 * n - 1) γ` forces `γ = 2`. -/
lemma deg_eq_two_of_validDegreeTriple_two_mul_sub_one {n γ : ℕ}
    (h : ValidDegreeTriple n (2 * n - 1) γ) : γ = 2 := by
  have hγ : 2 ≤ γ := h.two_le_deg
  rcases h with ⟨hn, _, hlo, _⟩
  by_contra hne
  have h3 : 3 ≤ γ := by omega
  have hmul : 3 * (n - 1) + 1 ≤ γ * (n - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) h3) 1
  omega

/-- For `2 ≤ n`, the least `m > n` admitting some `γ` with `ValidDegreeTriple n m γ` is
`2 * n - 1`. -/
theorem least_card_validDegreeTriple {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {m : ℕ | n < m ∧ ∃ γ : ℕ, ValidDegreeTriple n m γ} (2 * n - 1) :=
  ⟨⟨by omega, 2, validDegreeTriple_two_mul_sub_one hn⟩,
    fun _ ⟨_, γ, hγ⟩ ↦ two_mul_sub_one_le_of_validDegreeTriple hγ⟩

/-- Over an algebraically closed field of characteristic zero, if `2 ≤ n` and `P` has degree `2`
with `A = P.eval ⁻¹' B` for `B ∈ FinSubsetSet k n`, then
`A ∈ FinSubsetSet k (2 * n - 1) ∨ A ∈ FinSubsetSet k (2 * n)`. -/
theorem mem_finSubsetSet_two_mul_sub_one_or_two_mul_of_natDegree_eq_two {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k}
    (hB : B ∈ FinSubsetSet k n) {P : Polynomial k} (hdeg : P.natDegree = 2)
    (hP : A = P.eval ⁻¹' B) :
    A ∈ FinSubsetSet k (2 * n - 1) ∨ A ∈ FinSubsetSet k (2 * n) := by
  have hB' := mem_finSubsetSet_iff.mp hB
  have hP0 : P.natDegree ≠ 0 := by omega
  have hAfin : A.Finite := by
    rw [hP]
    exact hB'.1.preimage' fun b _ ↦ finite_preimage_singleton_eval hP0 b
  set m := A.ncard
  have hAm : A ∈ FinSubsetSet k m := mem_finSubsetSet_iff.mpr ⟨hAfin, rfl⟩
  have himg : P.eval '' A = B := image_eval_eq_of_preimage_eq hP0 hP
  have hnm_le : n ≤ m := by
    rw [← hB'.2, ← himg]
    exact Set.ncard_image_le hAfin
  have hnm_ne : n ≠ m := fun heq ↦ by
    have hAn : A ∈ FinSubsetSet k n := heq ▸ hAm
    have h1 := natDegree_eq_one_of_finSubsetSet_preimage hn hAn hB hP
    omega
  have hvt := (validDegreeTriple_of_preimage_finSubsetSet hn (by omega) hAm hB hP).1
  rw [validDegreeTriple_iff, hdeg] at hvt
  have hor : m = 2 * n - 1 ∨ m = 2 * n := by omega
  rcases hor with hm | hm <;> [exact Or.inl (hm ▸ hAm); exact Or.inr (hm ▸ hAm)]

end DegreeBounds

/-! ### 2. Finiteness of reducing polynomials and privileged reductions -/

section PrivilegedAndFiniteness

/-- Over an algebraically closed field of characteristic zero, for `2 ≤ n < m`,
`A ∈ FinSubsetSet k m`, and `B ∈ FinSubsetSet k n`, there are only finitely many polynomials `P`
satisfying `P.eval ⁻¹' B = A`. -/
theorem finite_polynomials_reducing_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) {A B : Set k}
    (hA : A ∈ FinSubsetSet k m) (hB : B ∈ FinSubsetSet k n) :
    {P : Polynomial k | P.eval ⁻¹' B = A}.Finite := by
  classical
  have hA' := mem_finSubsetSet_iff.mp hA
  have hB' := mem_finSubsetSet_iff.mp hB
  have _ : Finite A := hA'.1.to_subtype
  have _ : Finite B := hB'.1.to_subtype
  let S : Set (Polynomial k) := {P : Polynomial k | P.eval ⁻¹' B = A}
  let φ : S → (A → B) := fun P a ↦
    ⟨P.1.eval a.1, by
      have hmem : a.1 ∈ P.1.eval ⁻¹' B := P.2.symm ▸ a.2
      exact hmem⟩
  have hφ_inj : Function.Injective φ := by
    intro P Q hPQ
    apply Subtype.ext
    by_contra hne
    have hsub_ne : P.1 - Q.1 ≠ 0 := sub_ne_zero.mpr hne
    have hdegP : P.1.natDegree < m :=
      (validDegreeTriple_of_preimage_finSubsetSet hn hnm hA hB P.2.symm).1.lt_card
    have hdegQ : Q.1.natDegree < m :=
      (validDegreeTriple_of_preimage_finSubsetSet hn hnm hA hB Q.2.symm).1.lt_card
    have hdeg_diff : (P.1 - Q.1).natDegree < m :=
      (Polynomial.natDegree_sub_le P.1 Q.1).trans_lt (max_lt hdegP hdegQ)
    have hsub_roots : A ⊆ ((P.1 - Q.1).roots.toFinset : Set k) := by
      intro a ha
      have hev : P.1.eval a = Q.1.eval a :=
        congrArg Subtype.val (congrFun hPQ ⟨a, ha⟩)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      exact hev
    have hcard_le : m ≤ (P.1 - Q.1).roots.toFinset.card := by
      rw [← hA'.2, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub_roots
    have hroots_le : (P.1 - Q.1).roots.toFinset.card ≤ (P.1 - Q.1).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    omega
  have _ : Finite S := Finite.of_injective φ hφ_inj
  exact Set.toFinite S

private lemma natDegree_comp_linearPoly {k : Type*} [Field k] (P : Polynomial k)
    (L : LinearPoly k) : (P.comp L.toPoly).natDegree = P.natDegree := by
  by_cases h0 : P.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
    simp
  · rw [Polynomial.natDegree_comp, L.natDegree_toPoly, mul_one]

private lemma natDegree_linearPoly_comp {k : Type*} [Field k] (L : LinearPoly k)
    (P : Polynomial k) : (L.toPoly.comp P).natDegree = P.natDegree := by
  by_cases h0 : P.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
    rw [L.toPoly_def, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← Polynomial.C_mul, ← Polynomial.C_add,
      Polynomial.natDegree_C]
    exact h0.symm
  · rw [Polynomial.natDegree_comp, L.natDegree_toPoly, one_mul]

private lemma rootMultiplicity_C_mul {k : Type*} [Field k] {c : k} (hc : c ≠ 0)
    (f : Polynomial k) (x : k) :
    (Polynomial.C c * f).rootMultiplicity x = f.rootMultiplicity x := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hcf : Polynomial.C c * f ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hf
    have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr hc.isUnit
    apply le_antisymm
    · rw [← not_lt, ← Nat.succ_le_iff, Polynomial.le_rootMultiplicity_iff hcf,
        hu.dvd_mul_left, ← Polynomial.le_rootMultiplicity_iff hf]
      omega
    · rw [Polynomial.le_rootMultiplicity_iff hcf, hu.dvd_mul_left]
      exact Polynomial.pow_rootMultiplicity_dvd f x

private noncomputable def compLinearRingEquiv {k : Type*} [Field k] (R : LinearPoly k) :
    Polynomial k ≃+* Polynomial k where
  toFun f := f.comp R.toPoly
  invFun g := g.comp R⁻¹.toPoly
  left_inv f := by
    dsimp only
    rw [Polynomial.comp_assoc, ← LinearPoly.toPoly_mul, mul_inv_cancel, LinearPoly.toPoly_one,
      Polynomial.comp_X]
  right_inv g := by
    dsimp only
    rw [Polynomial.comp_assoc, ← LinearPoly.toPoly_mul, inv_mul_cancel, LinearPoly.toPoly_one,
      Polynomial.comp_X]
  map_mul' f₁ f₂ := Polynomial.mul_comp f₁ f₂ R.toPoly
  map_add' _ _ := Polynomial.add_comp

private lemma rootMultiplicity_comp_linearPoly {k : Type*} [Field k] (f : Polynomial k)
    (R : LinearPoly k) (x : k) :
    (f.comp R.toPoly).rootMultiplicity x = f.rootMultiplicity (R.eval x) := by
  let e := compLinearRingEquiv R
  change (e f).rootMultiplicity x = f.rootMultiplicity (R.eval x)
  by_cases hf : f = 0
  · subst hf; simp
  · have hef : e f ≠ 0 := fun h ↦ hf (e.injective (h.trans (map_zero e).symm))
    have hlin : e (Polynomial.X - Polynomial.C (R.eval x)) =
        Polynomial.C R.coeff * (Polynomial.X - Polynomial.C x) := by
      change (Polynomial.X - Polynomial.C (R.eval x)).comp R.toPoly = _
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, R.toPoly_def, R.eval_def]
      simp only [map_add, map_mul]
      ring
    have hdvd_iff : ∀ d : ℕ,
        (Polynomial.X - Polynomial.C x) ^ d ∣ e f ↔
          (Polynomial.X - Polynomial.C (R.eval x)) ^ d ∣ f := by
      intro d
      have hmap_dvd :
          (Polynomial.X - Polynomial.C (R.eval x)) ^ d ∣ f ↔
            e ((Polynomial.X - Polynomial.C (R.eval x)) ^ d) ∣ e f :=
        ⟨fun ⟨q, hq⟩ ↦ ⟨e q, by rw [hq, map_mul]⟩,
          fun ⟨q, hq⟩ ↦ ⟨e.symm q, e.injective (by rw [map_mul, e.apply_symm_apply, hq])⟩⟩
      rw [hmap_dvd, map_pow, hlin, mul_pow, ← map_pow]
      have hu : IsUnit (Polynomial.C (R.coeff ^ d)) :=
        Polynomial.isUnit_C.mpr (pow_ne_zero d R.coeff_ne_zero).isUnit
      exact hu.mul_left_dvd.symm
    apply le_antisymm
    · rw [← not_lt, ← Nat.succ_le_iff, Polynomial.le_rootMultiplicity_iff hef,
        hdvd_iff, ← Polynomial.le_rootMultiplicity_iff hf]
      omega
    · rw [Polynomial.le_rootMultiplicity_iff hef, hdvd_iff]
      exact Polynomial.pow_rootMultiplicity_dvd f (R.eval x)

/-- Over any field `k`, given a polynomial `P` reducing `A` to `B` and mapping distinct `a, a' ∈ A`
to distinct `b, b'`, for any distinct `x, x'` and distinct `y, y'` in `k` there exist sets `A'`
bireducible to `A` (with `x, x' ∈ A'`), `B'` bireducible to `B` (with `y, y' ∈ B'`), and a
polynomial `Q` of the same degree as `P` reducing `A'` to `B'` with `Q(x) = y` and `Q(x') = y'`,
preserving the root multiplicities at `x` and `x'`. -/
theorem exists_privileged_reduction {k : Type*} [Field k] {A B : Set k} {P : Polynomial k}
    (hAB : A = P.eval ⁻¹' B) {a a' b b' x x' y y' : k}
    (ha : a ∈ A) (ha' : a' ∈ A) (haa' : a ≠ a')
    (hb : P.eval a = b) (hb' : P.eval a' = b') (hbb' : b ≠ b')
    (hxx' : x ≠ x') (hyy' : y ≠ y') :
    ∃ (A' B' : Set k) (Q : Polynomial k),
      x ∈ A' ∧ x' ∈ A' ∧ PolyBireducible A' A ∧
      y ∈ B' ∧ y' ∈ B' ∧ PolyBireducible B' B ∧
      Q.natDegree = P.natDegree ∧ A' = Q.eval ⁻¹' B' ∧
      Q.eval x = y ∧ Q.eval x' = y' ∧
      (Q - Polynomial.C y).rootMultiplicity x = (P - Polynomial.C b).rootMultiplicity a ∧
      (Q - Polynomial.C y').rootMultiplicity x' = (P - Polynomial.C b').rootMultiplicity a' := by
  let R : LinearPoly k :=
    ⟨(a - a') / (x - x'), a - ((a - a') / (x - x')) * x,
      div_ne_zero (sub_ne_zero.mpr haa') (sub_ne_zero.mpr hxx')⟩
  let S : LinearPoly k :=
    ⟨(y - y') / (b - b'), y - ((y - y') / (b - b')) * b,
      div_ne_zero (sub_ne_zero.mpr hyy') (sub_ne_zero.mpr hbb')⟩
  have hRx : R.eval x = a := by simp only [LinearPoly.eval_def, R]; ring
  have hRx' : R.eval x' = a' := by
    simp only [LinearPoly.eval_def, R]
    field_simp [sub_ne_zero.mpr hxx']; ring
  have hSb : S.eval b = y := by simp only [LinearPoly.eval_def, S]; ring
  have hSb' : S.eval b' = y' := by
    simp only [LinearPoly.eval_def, S]
    field_simp [sub_ne_zero.mpr hbb']; ring
  let A' : Set k := R.eval ⁻¹' A
  let B' : Set k := S • B
  let Q : Polynomial k := S.toPoly.comp (P.comp R.toPoly)
  have hbB : b ∈ B := hb ▸ (hAB ▸ ha : a ∈ P.eval ⁻¹' B)
  have hb'B : b' ∈ B := hb' ▸ (hAB ▸ ha' : a' ∈ P.eval ⁻¹' B)
  have hQ_eval : ∀ z : k, Q.eval z = S.eval (P.eval (R.eval z)) := fun z ↦ by
    simp [Q, Polynomial.eval_comp]
  have hQ_sub : ∀ (z w : k), S.eval z = w →
      Q - Polynomial.C w = Polynomial.C S.coeff * ((P - Polynomial.C z).comp R.toPoly) := by
    intro z w hSw
    rw [← hSw, S.eval_def]
    change S.toPoly.comp (P.comp R.toPoly) - Polynomial.C (S.coeff * z + S.const) = _
    rw [S.toPoly_def, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.C_comp]
    simp only [map_add, map_mul]
    ring
  refine ⟨A', B', Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change R.eval x ∈ A; rwa [hRx]
  · change R.eval x' ∈ A; rwa [hRx']
  · exact LinearPoly.polyBireducible_of_smul R ((R.preimage_eq_iff_image_eq A' A).mp rfl)
  · change y ∈ S • B; rw [LinearPoly.smul_set_def]; exact ⟨b, hbB, hSb⟩
  · change y' ∈ S • B; rw [LinearPoly.smul_set_def]; exact ⟨b', hb'B, hSb'⟩
  · exact (LinearPoly.polyBireducible_of_smul S rfl).symm
  · rw [natDegree_linearPoly_comp, natDegree_comp_linearPoly]
  · ext z
    simp only [Set.mem_preimage, hQ_eval, A', B', LinearPoly.smul_set_def, Set.mem_image]
    refine ⟨fun hz ↦ ⟨P.eval (R.eval z), by rwa [hAB] at hz, rfl⟩, ?_⟩
    rintro ⟨u, hu, hSu⟩
    have hPR : P.eval (R.eval z) = u := S.eval_injective hSu.symm
    rw [hAB]
    simpa [hPR] using hu
  · rw [hQ_eval, hRx, hb, hSb]
  · rw [hQ_eval, hRx', hb', hSb']
  · rw [hQ_sub b y hSb, rootMultiplicity_C_mul S.coeff_ne_zero,
      rootMultiplicity_comp_linearPoly, hRx]
  · rw [hQ_sub b' y' hSb', rootMultiplicity_C_mul S.coeff_ne_zero,
      rootMultiplicity_comp_linearPoly, hRx']

end PrivilegedAndFiniteness

/-! ### 3. Upper sets of finite polynomial classes -/

section UpperSets

private lemma eq_C_leadingCoeff_mul_prod_of_roots_subset {k : Type*} [Field k] [IsAlgClosed k]
    {P : Polynomial k} {AF : Finset k} (hsub : ∀ x ∈ P.roots, x ∈ AF) :
    P = Polynomial.C P.leadingCoeff *
      ∏ a ∈ AF, (Polynomial.X - Polynomial.C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  congr 1
  rw [Polynomial.prod_multiset_root_eq_finset_root]
  refine Finset.prod_subset (fun x hx ↦ hsub x (Multiset.mem_toFinset.mp hx)) ?_
  intro x _ hxnot
  have hcnt : P.roots.count x = 0 :=
    Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hxnot)
  rw [Polynomial.count_roots] at hcnt
  simp [hcnt]

private lemma finite_sigmaFin_ge_of_two_le {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) (Θ : SigmaFin k m) :
    {Ξ : SigmaFin k n | Θ.1 ≤ Ξ.1}.Finite := by
  classical
  obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
  have hA' := mem_finSubsetSet_iff.mp hA
  let AF : Finset k := hA'.1.toFinset
  let buildPoly : ({x // x ∈ AF} × ({x // x ∈ AF} → Fin (m + 1))) → Polynomial k := fun p ↦
    let prodVal : k := ∏ a ∈ AF.attach, (p.1.1 - a.1) ^ (p.2 a).1
    Polynomial.C prodVal⁻¹ *
      ∏ a ∈ AF.attach, (Polynomial.X - Polynomial.C a.1) ^ (p.2 a).1
  let T : Set (PolyClass k) := Set.range fun p ↦ PolyClass.mk ((buildPoly p).eval '' A)
  have hT_fin : T.Finite := Set.finite_range _
  have hsub : Subtype.val '' {Ξ : SigmaFin k n | Θ.1 ≤ Ξ.1} ⊆ T := by
    rintro _ ⟨Ξ, hΞ_le, rfl⟩
    obtain ⟨B₀, hB₀, hB₀Ξ⟩ := SigmaFin.exists_rep Ξ
    have hB₀' := mem_finSubsetSet_iff.mp hB₀
    have hAB₀ : PolyReducible A B₀ := by
      rw [← PolyClass.le_iff]
      have h1 : PolyClass.mk A = Θ.1 := congrArg Subtype.val hAΘ
      have h2 : PolyClass.mk B₀ = Ξ.1 := congrArg Subtype.val hB₀Ξ
      rwa [h1, h2]
    obtain ⟨P₀, hP₀⟩ := hAB₀
    have hvt := (validDegreeTriple_of_preimage_finSubsetSet hn hnm hA hB₀ hP₀).1
    have hdeg_lt : P₀.natDegree < m := hvt.lt_card
    have hP₀_ne0 : P₀.natDegree ≠ 0 := by have := hvt.two_le_deg; omega
    have himg₀ : P₀.eval '' A = B₀ := image_eval_eq_of_preimage_eq hP₀_ne0 hP₀
    have h1ltB₀ : 1 < B₀.encard := by
      rw [← hB₀'.1.cast_ncard_eq, hB₀'.2]; exact_mod_cast (by omega : 1 < n)
    obtain ⟨b₀, b₁, hb₀, hb₁, hb_ne⟩ := Set.one_lt_encard_iff.mp h1ltB₀
    obtain ⟨a₁, ha₁A, ha₁_eq⟩ := himg₀ ▸ hb₁
    change P₀.eval a₁ = b₁ at ha₁_eq
    let S : LinearPoly k :=
      ⟨(b₁ - b₀)⁻¹, -(b₁ - b₀)⁻¹ * b₀, inv_ne_zero (sub_ne_zero.mpr hb_ne.symm)⟩
    have hSb₀ : S.eval b₀ = 0 := by simp only [LinearPoly.eval_def, S]; ring
    have hSb₁ : S.eval b₁ = 1 := by
      simp only [LinearPoly.eval_def, S]
      field_simp [sub_ne_zero.mpr hb_ne.symm]; ring
    let B : Set k := S • B₀
    let P : Polynomial k := S.toPoly.comp P₀
    have hP_eval : ∀ x : k, P.eval x = S.eval (P₀.eval x) := fun x ↦ by
      simp [P, Polynomial.eval_comp]
    have hP_deg : P.natDegree = P₀.natDegree := natDegree_linearPoly_comp S P₀
    have hA_pre : A = P.eval ⁻¹' B := by
      ext x
      simp only [Set.mem_preimage, hP_eval, B, LinearPoly.smul_set_def, Set.mem_image]
      refine ⟨fun hx ↦ ⟨P₀.eval x, by rwa [hP₀] at hx, rfl⟩, ?_⟩
      rintro ⟨u, hu, hSu⟩
      have hP₀x : P₀.eval x = u := S.eval_injective hSu.symm
      rw [hP₀]; simpa [hP₀x] using hu
    have hroots_sub : ∀ x ∈ P.roots, x ∈ AF := by
      intro x hx
      have hroot : P.eval x = 0 := Polynomial.isRoot_of_mem_roots hx
      have h0B : (0 : k) ∈ B := by
        change (0 : k) ∈ S • B₀
        rw [LinearPoly.smul_set_def]; exact ⟨b₀, hb₀, hSb₀⟩
      have hxA : x ∈ A := by rw [hA_pre]; simpa [hroot] using h0B
      exact hA'.1.mem_toFinset.mpr hxA
    have hfac := eq_C_leadingCoeff_mul_prod_of_roots_subset hroots_sub
    let rFun : {x // x ∈ AF} → Fin (m + 1) := fun a ↦
      ⟨P.rootMultiplicity a.1, by
        have hle : P.rootMultiplicity a.1 ≤ P.natDegree := by
          rw [← Polynomial.count_roots]
          exact (Multiset.count_le_card a.1 P.roots).trans (Polynomial.card_roots' P)
        omega⟩
    let p : {x // x ∈ AF} × ({x // x ∈ AF} → Fin (m + 1)) :=
      ⟨⟨a₁, hA'.1.mem_toFinset.mpr ha₁A⟩, rFun⟩
    have hprod_attach :
        (∏ a ∈ AF, (Polynomial.X - Polynomial.C a) ^ P.rootMultiplicity a) =
          ∏ a ∈ AF.attach, (Polynomial.X - Polynomial.C a.1) ^ (p.2 a).1 :=
      (Finset.prod_attach AF
        (fun x ↦ (Polynomial.X - Polynomial.C x) ^ P.rootMultiplicity x)).symm
    have hPa₁ : P.eval a₁ = 1 := by rw [hP_eval, ha₁_eq, hSb₁]
    have hev_fac := congrArg (fun q : Polynomial k ↦ q.eval a₁) hfac
    rw [hPa₁, hprod_attach, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod] at hev_fac
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev_fac
    have hlead : P.leadingCoeff = (∏ a ∈ AF.attach, (a₁ - a.1) ^ (p.2 a).1)⁻¹ :=
      eq_inv_of_mul_eq_one_left hev_fac.symm
    have hP_eq : P = buildPoly p := by
      rw [hfac, hprod_attach, hlead]
    have himgB : P.eval '' A = B :=
      image_eval_eq_of_preimage_eq (by rw [hP_deg]; exact hP₀_ne0) hA_pre
    have hBB₀ : PolyClass.mk B = Ξ.1 := by
      have h1 : PolyClass.mk B = PolyClass.mk B₀ :=
        PolyClass.eq_iff.mpr (LinearPoly.polyBireducible_of_smul S rfl).symm
      exact h1.trans (congrArg Subtype.val hB₀Ξ)
    refine ⟨p, ?_⟩
    dsimp only
    rw [← hP_eq, himgB, hBB₀]
  exact (hT_fin.subset hsub).of_finite_image Subtype.val_injective.injOn

/-- For every `1 ≤ m` and `Θ : SigmaFin k m` over an algebraically closed field of characteristic
zero, the upper set `{Ξ : PolyClass k | Θ.1 ≤ Ξ}` is finite. -/
theorem finite_upperSet_of_sigmaFin_pos {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {m : ℕ} (hm : 1 ≤ m) (Θ : SigmaFin k m) :
    {Ξ : PolyClass k | Θ.1 ≤ Ξ}.Finite := by
  classical
  obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
  have hA' := mem_finSubsetSet_iff.mp hA
  have hAne : A ≠ ∅ := fun he ↦ by
    have h0 : m = 0 := hA'.2.symm.trans (he ▸ Set.ncard_empty k); omega
  have hAuniv : A ≠ Set.univ := fun hu ↦ Set.infinite_univ (hu ▸ hA'.1)
  let U : ℕ → Set (PolyClass k) := fun n ↦
    Subtype.val '' {Ξ : SigmaFin k n | Θ.1 ≤ Ξ.1}
  have hU_fin : ∀ n ∈ Finset.Icc 1 m, (U n).Finite := by
    intro n hn_mem
    rw [Finset.mem_Icc] at hn_mem
    by_cases hn1 : n = 1
    · subst hn1
      exact (Set.toFinite {Ξ : SigmaFin k 1 | Θ.1 ≤ Ξ.1}).image Subtype.val
    · by_cases hnm : n = m
      · subst hnm
        have hsub_eq : {Ξ : SigmaFin k n | Θ.1 ≤ Ξ.1} ⊆ {Θ} := fun Ξ hΞ ↦
          Set.mem_singleton_iff.mpr (SigmaFin.eq_of_le hΞ).symm
        exact ((Set.finite_singleton Θ).subset hsub_eq).image Subtype.val
      · exact (finite_sigmaFin_ge_of_two_le (by omega) (by omega) Θ).image Subtype.val
  have hcover : {Ξ : PolyClass k | Θ.1 ≤ Ξ} ⊆ ⋃ n ∈ Finset.Icc 1 m, U n := by
    intro Ξ hΞ
    induction Ξ using PolyClass.induction with | h B =>
    have hAB : PolyReducible A B := by
      rw [← PolyClass.le_iff]
      have h1 : PolyClass.mk A = Θ.1 := congrArg Subtype.val hAΘ
      rwa [h1]
    have hBe : B ≠ ∅ := fun h0 ↦ hAne (eq_empty_of_polyReducible_empty (h0 ▸ hAB))
    rcases polyReducible_cardinality hAne hAuniv hAB with ⟨_, hBfin, hBA⟩ | ⟨hAinf, _, _⟩
    · have hBpos : 1 ≤ B.ncard := by
        have hne_zero : B.ncard ≠ 0 := fun h0 ↦ hBe ((Set.ncard_eq_zero hBfin).mp h0)
        omega
      rw [hA'.2] at hBA
      have hBm : B ∈ FinSubsetSet k B.ncard := mem_finSubsetSet_iff.mpr ⟨hBfin, rfl⟩
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hBpos, hBA⟩) ?_
      exact ⟨SigmaFin.mk B hBm, hΞ, rfl⟩
    · exact (hAinf hA'.1).elim
  exact (Finset.finite_toSet (Finset.Icc 1 m)).biUnion hU_fin |>.subset hcover

private lemma sigma_sigmaFin_val_injective {k : Type*} [Field k] [IsAlgClosed k] :
    Function.Injective (fun p : Σ n : ℕ, SigmaFin k n ↦ p.2.1) := by
  rintro ⟨n₁, Θ₁⟩ ⟨n₂, Θ₂⟩ heq
  obtain ⟨A₁, hA₁, h₁⟩ := Θ₁.exists_rep
  obtain ⟨A₂, hA₂, h₂⟩ := Θ₂.exists_rep
  have hbi : PolyBireducible A₁ A₂ := by
    rw [← PolyClass.eq_iff]
    exact (congrArg Subtype.val h₁).trans (heq.trans (congrArg Subtype.val h₂).symm)
  have hn_eq : n₁ = n₂ :=
    (mem_finSubsetSet_iff.mp hA₁).2.symm.trans
      (hbi.ncard_eq.trans (mem_finSubsetSet_iff.mp hA₂).2)
  subst hn_eq
  exact Sigma.ext rfl (heq_of_eq (SigmaFin.ext heq))

/-- Sigma-indexed form of `finite_upperSet_of_sigmaFin_pos`: for `1 ≤ m` and `Θ : SigmaFin k m`,
`{p : Σ n : ℕ, SigmaFin k n | Θ.1 ≤ p.2.1}` is finite. -/
theorem finite_sigma_upperSet_of_sigmaFin_pos {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {m : ℕ} (hm : 1 ≤ m) (Θ : SigmaFin k m) :
    {p : Σ n : ℕ, SigmaFin k n | Θ.1 ≤ p.2.1}.Finite :=
  (finite_upperSet_of_sigmaFin_pos hm Θ).preimage sigma_sigmaFin_val_injective.injOn

/-- At `m = 0`, the unique class `Θ₀ : SigmaFin k 0` (`[∅]`) has infinitely many finite-set
classes above it under polynomial reducibility, since `∅` reduces via constant polynomials to
every proper subset of `k`. -/
theorem erratum_upperSet_sigmaFin_zero_infinite {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] (Θ₀ : SigmaFin k 0) :
    {Ξ : PolyClass k | Θ₀.1 ≤ Ξ}.Infinite ∧
      {p : Σ n : ℕ, SigmaFin k n | Θ₀.1 ≤ p.2.1}.Infinite := by
  classical
  obtain ⟨A₀, hA₀, hA₀Θ⟩ := Θ₀.exists_rep
  have hA₀_eq : A₀ = ∅ :=
    (Set.ncard_eq_zero (mem_finSubsetSet_iff.mp hA₀).1).mp (mem_finSubsetSet_iff.mp hA₀).2
  have hΘ₀_val : Θ₀.1 = PolyClass.mk ∅ := by
    rw [← congrArg Subtype.val hA₀Θ, SigmaFin.val_mk, hA₀_eq]
  let BFin : ℕ → Finset k := fun n ↦ (Finset.range n).image (Nat.cast : ℕ → k)
  have hB_mem : ∀ n : ℕ, (BFin n : Set k) ∈ FinSubsetSet k n := fun n ↦ by
    refine mem_finSubsetSet_iff.mpr ⟨Finset.finite_toSet (BFin n), ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range]
  have hle : ∀ n : ℕ, Θ₀.1 ≤ (SigmaFin.mk (BFin n : Set k) (hB_mem n)).1 := fun n ↦ by
    rw [hΘ₀_val, SigmaFin.val_mk, PolyClass.le_iff]
    exact polyReducible_empty_left fun huniv ↦
      Set.infinite_univ (huniv ▸ (mem_finSubsetSet_iff.mp (hB_mem n)).1)
  let g : ℕ → {p : Σ n : ℕ, SigmaFin k n | Θ₀.1 ≤ p.2.1} :=
    fun n ↦ ⟨⟨n, SigmaFin.mk (BFin n : Set k) (hB_mem n)⟩, hle n⟩
  have hg_inj : Function.Injective g := fun n₁ n₂ h ↦
    congrArg (fun x : {p : Σ n : ℕ, SigmaFin k n | Θ₀.1 ≤ p.2.1} ↦ x.1.1) h
  have _ : Infinite {p : Σ n : ℕ, SigmaFin k n | Θ₀.1 ≤ p.2.1} := Infinite.of_injective g hg_inj
  have hsigma_inf : {p : Σ n : ℕ, SigmaFin k n | Θ₀.1 ≤ p.2.1}.Infinite :=
    Set.infinite_coe_iff.mp inferInstance
  refine ⟨?_, hsigma_inf⟩
  have hsub : (fun p : Σ n : ℕ, SigmaFin k n ↦ p.2.1) ''
      {p : Σ n : ℕ, SigmaFin k n | Θ₀.1 ≤ p.2.1} ⊆ {Ξ : PolyClass k | Θ₀.1 ≤ Ξ} := by
    rintro _ ⟨p, hp, rfl⟩; exact hp
  exact (hsigma_inf.image sigma_sigmaFin_val_injective.injOn).mono hsub

end UpperSets

/-! ### 4. Predecessor subvarieties $\mathcal{A}_m^\gamma(\Theta)$ and $\mathcal{A}_m(\Theta)$
(`\label{03112022}`, `\eqref{varietypol}`) -/

section PredecessorSubvarieties

/-- The family $\mathcal{A}_m^\gamma(\Theta)$ of polynomial classes `Ξ : SigmaFin k m` admitting
representatives `A ∈ Ξ` and `B ∈ Θ` and a polynomial `P` of degree `γ` with `A = P.eval ⁻¹' B`. -/
def PredClassesDeg (k : Type*) [Field k] (n m γ : ℕ) (Θ : SigmaFin k n) : Set (SigmaFin k m) :=
  {Ξ | ∃ B : Set k, PolyClass.mk B = Θ.1 ∧
    ∃ A : Set k, PolyClass.mk A = Ξ.1 ∧
      ∃ P : Polynomial k, P.natDegree = γ ∧ A = P.eval ⁻¹' B}

lemma predClassesDeg_def (k : Type*) [Field k] (n m γ : ℕ) (Θ : SigmaFin k n) :
    PredClassesDeg k n m γ Θ =
      {Ξ | ∃ B : Set k, PolyClass.mk B = Θ.1 ∧
        ∃ A : Set k, PolyClass.mk A = Ξ.1 ∧
          ∃ P : Polynomial k, P.natDegree = γ ∧ A = P.eval ⁻¹' B} := rfl

@[simp, grind =]
lemma mem_predClassesDeg_iff {k : Type*} [Field k] {n m γ : ℕ} {Θ : SigmaFin k n}
    {Ξ : SigmaFin k m} :
    Ξ ∈ PredClassesDeg k n m γ Θ ↔
      ∃ B : Set k, PolyClass.mk B = Θ.1 ∧
        ∃ A : Set k, PolyClass.mk A = Ξ.1 ∧
          ∃ P : Polynomial k, P.natDegree = γ ∧ A = P.eval ⁻¹' B := Iff.rfl

/-- The family $\mathcal{A}_m(\Theta) = \{\Xi \in \Sigma_m \mid \Xi \le_p \Theta\}$ of predecessor
classes of `Θ` in `SigmaFin k m`. -/
def PredClasses (k : Type*) [Field k] (n m : ℕ) (Θ : SigmaFin k n) : Set (SigmaFin k m) :=
  {Ξ | Ξ.1 ≤ Θ.1}

lemma predClasses_def (k : Type*) [Field k] (n m : ℕ) (Θ : SigmaFin k n) :
    PredClasses k n m Θ = {Ξ | Ξ.1 ≤ Θ.1} := rfl

@[simp, grind =]
lemma mem_predClasses_iff {k : Type*} [Field k] {n m : ℕ} {Θ : SigmaFin k n}
    {Ξ : SigmaFin k m} :
    Ξ ∈ PredClasses k n m Θ ↔ Ξ.1 ≤ Θ.1 := Iff.rfl

/-- Representative-independence of `PredClassesDeg`: over an algebraically closed field of
characteristic zero, membership in `PredClassesDeg k n m γ Θ` may be tested on any fixed
representatives `A` of `Ξ` and `B` of `Θ`. -/
lemma mem_predClassesDeg_iff_of_rep {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} {Θ : SigmaFin k n} {Ξ : SigmaFin k m} {B A : Set k}
    (hB : PolyClass.mk B = Θ.1) (hA : PolyClass.mk A = Ξ.1) :
    Ξ ∈ PredClassesDeg k n m γ Θ ↔ ∃ P : Polynomial k, P.natDegree = γ ∧ A = P.eval ⁻¹' B := by
  refine ⟨?_, fun ⟨P, hdeg, hpre⟩ ↦ ⟨B, hB, A, hA, P, hdeg, hpre⟩⟩
  rintro ⟨B₁, hB₁, A₁, hA₁, P₁, hdeg₁, hpre₁⟩
  have hBm : B ∈ FinSubsetSet k n := Θ.mem_finSubsetSet_of_eq hB
  have hB₁m : B₁ ∈ FinSubsetSet k n := Θ.mem_finSubsetSet_of_eq hB₁
  have hAm : A ∈ FinSubsetSet k m := Ξ.mem_finSubsetSet_of_eq hA
  have hA₁m : A₁ ∈ FinSubsetSet k m := Ξ.mem_finSubsetSet_of_eq hA₁
  obtain ⟨LB, hLB⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly hB₁m hBm).mp
    (PolyClass.eq_iff.mp (hB₁.trans hB.symm))
  obtain ⟨LA, hLA⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly hAm hA₁m).mp
    (PolyClass.eq_iff.mp (hA.trans hA₁.symm))
  refine ⟨LB.toPoly.comp (P₁.comp LA.toPoly), ?_, ?_⟩
  · rw [natDegree_linearPoly_comp, natDegree_comp_linearPoly, hdeg₁]
  · ext x
    simp only [Set.mem_preimage, Polynomial.eval_comp, LinearPoly.eval_toPoly, ← hLB,
      LinearPoly.smul_set_def, Set.mem_image]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hLAx : LA.eval x ∈ A₁ := by rw [← hLA, LinearPoly.smul_set_def]; exact ⟨x, hx, rfl⟩
      rw [hpre₁] at hLAx
      exact ⟨P₁.eval (LA.eval x), hLAx, rfl⟩
    · rintro ⟨u, hu, hLBu⟩
      have hP₁ : P₁.eval (LA.eval x) = u := LB.eval_injective hLBu.symm
      have hLAx : LA.eval x ∈ A₁ := by rw [hpre₁]; simpa [hP₁] using hu
      rw [← hLA, LinearPoly.smul_set_def] at hLAx
      obtain ⟨y, hy, hLAy⟩ := hLAx
      exact LA.eval_injective hLAy ▸ hy

/-- Finite-union decomposition of `PredClasses k n m Θ` over admissible degrees `γ` when
`2 ≤ n < m`. -/
theorem predClasses_eq_biUnion_predClassesDeg {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) (Θ : SigmaFin k n) :
    PredClasses k n m Θ =
      ⋃ γ ∈ Finset.Icc ((m + n - 1) / n) ((m - 1) / (n - 1)), PredClassesDeg k n m γ Θ := by
  ext Ξ
  simp only [mem_predClasses_iff, Set.mem_iUnion]
  constructor
  · intro hle
    obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
    obtain ⟨A, hA, hAΞ⟩ := Ξ.exists_rep
    have hB_mk : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
    have hA_mk : PolyClass.mk A = Ξ.1 := congrArg Subtype.val hAΞ
    have hAB : PolyReducible A B := by rw [← PolyClass.le_iff, hA_mk, hB_mk]; exact hle
    obtain ⟨P, hP⟩ := hAB
    have hvt := (validDegreeTriple_of_preimage_finSubsetSet hn hnm hA hB hP).1
    exact ⟨P.natDegree, (validDegreeTriple_iff_mem_Icc hn hnm).mp hvt,
      B, hB_mk, A, hA_mk, P, rfl, hP⟩
  · rintro ⟨γ, _, B, hB, A, hA, P, _, hP⟩
    rw [← hA, ← hB, PolyClass.le_iff]
    exact ⟨P, hP⟩

private abbrev FiberParam (n m γ : ℕ) (hn : 2 ≤ n) : Type :=
  {p : (Fin m → Fin n) × (Fin m → Fin (γ + 1)) × Fin m //
    (∀ i : Fin m, 1 ≤ (p.2.1 i).1) ∧
    (∀ t : Fin n, (∑ j : Fin m with p.1 j = t, (p.2.1 j).1) = γ) ∧
    p.1 p.2.2 = ⟨1, by omega⟩}

private noncomputable def mvFiberDiffPoly {k : Type*} [Field k] {n m γ : ℕ} (hn : 2 ≤ n)
    (b : Fin n → k) (p : FiberParam n m γ hn) (t : Fin n) :
    Polynomial (MvPolynomial (Fin m) k) :=
  let I0 : Finset (Fin m) := Finset.univ.filter (fun h ↦ p.1.1 h = ⟨0, by omega⟩)
  let It : Finset (Fin m) := Finset.univ.filter (fun j ↦ p.1.1 j = t)
  let denom : MvPolynomial (Fin m) k :=
    ∏ h ∈ I0, (MvPolynomial.X p.1.2.2 - MvPolynomial.X h) ^ (p.1.2.1 h).1
  (∏ h ∈ I0, (Polynomial.X - Polynomial.C (MvPolynomial.X h)) ^ (p.1.2.1 h).1) -
    Polynomial.C (MvPolynomial.C (b t) * denom) -
    (∏ j ∈ It, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) ^ (p.1.2.1 j).1)

private lemma map_mvFiberDiffPoly {k : Type*} [Field k] {n m γ : ℕ} (hn : 2 ≤ n)
    (b : Fin n → k) (p : FiberParam n m γ hn) (t : Fin n) (a : Fin m → k) :
    (mvFiberDiffPoly hn b p t).map (MvPolynomial.eval a) =
      (∏ h : Fin m with p.1.1 h = ⟨0, by omega⟩,
          (Polynomial.X - Polynomial.C (a h)) ^ (p.1.2.1 h).1) -
        Polynomial.C (b t * ∏ h : Fin m with p.1.1 h = ⟨0, by omega⟩,
          (a p.1.2.2 - a h) ^ (p.1.2.1 h).1) -
        (∏ j : Fin m with p.1.1 j = t,
          (Polynomial.X - Polynomial.C (a j)) ^ (p.1.2.1 j).1) := by
  simp only [mvFiberDiffPoly, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_mul, map_mul, MvPolynomial.eval_C,
    map_prod, map_pow, map_sub, MvPolynomial.eval_X]

private lemma isClosed_predClassesDeg_of_valid {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hvt : ValidDegreeTriple n m γ) (Θ : SigmaFin k n) :
    IsClosed (PredClassesDeg k n m γ Θ) := by
  classical
  have hγ2 : 2 ≤ γ := hvt.two_le_deg
  obtain ⟨B₀, hB₀, hB₀Θ⟩ := Θ.exists_rep
  obtain ⟨b₀, hb₀_inj, hb₀_rng⟩ := exists_enum_of_mem_finSubsetSet hB₀
  let b : Fin n → k := lambdaCoord hn b₀
  have h01 : b₀ ⟨0, by omega⟩ ≠ b₀ ⟨1, by omega⟩ := fun h ↦ by
    have := hb₀_inj h; simp [Fin.ext_iff] at this
  have hb_zero : b ⟨0, by omega⟩ = 0 := lambdaCoord_zero hn b₀
  have hb_one : b ⟨1, by omega⟩ = 1 := lambdaCoord_one hn h01
  have hb_plane : b ∈ charPlane b₀ 1 := by
    rw [mem_charPlane_one_iff_lambdaCoord hn hb₀_inj]
    intro j; dsimp only [b]; rw [lambdaCoord_zero, lambdaCoord_one hn h01]; ring
  have hb_not_diag : b ∉ diagLine k n := fun hd ↦ by
    have heq := (mem_diagLine_iff_forall (by omega)).mp hd ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [hb_zero, hb_one] at heq; exact zero_ne_one heq
  have hb_inj : Function.Injective b :=
    injective_of_mem_charPlane_sdiff_diagLine hb₀_inj hb_plane hb_not_diag
  have hb_bi : PolyBireducible (Set.range b) B₀ :=
    hb₀_rng ▸ (mem_finSubsetSet_and_polyBireducible_of_mem_charPlane_sdiff_diagLine
      hb₀_inj hb_plane hb_not_diag).2
  have hB_mk : PolyClass.mk (Set.range b) = Θ.1 :=
    (PolyClass.eq_iff.mpr hb_bi).trans (congrArg Subtype.val hB₀Θ)
  rw [← (isQuotientMap_thetaCompMap k m).isClosed_preimage]
  let S_p : FiberParam n m γ hn → Set (MvPolynomial (Fin m) k) := fun p ↦
    {q | ∃ (t : Fin n) (d : ℕ), q = (mvFiberDiffPoly hn b p t).coeff d}
  let W : Set (Fin m → k) :=
    ⋃ p : FiberParam n m γ hn, MvPolynomial.zeroLocus k (Ideal.span (S_p p))
  have hW_closed : @IsClosed (Fin m → k) (affineZariskiTopology k (Fin m)) W :=
    @isClosed_iUnion_of_finite (Fin m → k) (FiberParam n m γ hn)
      (affineZariskiTopology k (Fin m)) _ _ fun p ↦ isClosed_affineZariski_zeroLocus _
  let proj : DistinctTuple k m → (Fin m → k) := Subtype.val
  have haeval_eq : ∀ (x : Fin m → k) (q : MvPolynomial (Fin m) k),
      MvPolynomial.aeval x q = MvPolynomial.eval x q := fun x q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hf]
  have hpre_eq : thetaCompMap k m ⁻¹' PredClassesDeg k n m γ Θ = proj ⁻¹' W :=
    Set.ext fun a ↦ by
    have ha_mk : PolyClass.mk (Set.range a.1) = (thetaCompMap k m a).1 := rfl
    rw [Set.mem_preimage, mem_predClassesDeg_iff_of_rep hB_mk ha_mk]
    have hW_mem : a ∈ proj ⁻¹' W ↔
        ∃ p : FiberParam n m γ hn,
          ∀ t : Fin n, (mvFiberDiffPoly hn b p t).map (MvPolynomial.eval a.1) = 0 := by
      change a.1 ∈ W ↔ _
      rw [Set.mem_iUnion]
      refine exists_congr fun p ↦ ?_
      rw [MvPolynomial.zeroLocus_span]
      simp only [Set.mem_ofPred_eq, S_p]
      refine ⟨fun h t ↦ ?_, fun h _ ⟨t, d, hq⟩ ↦ ?_⟩
      · ext d
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        exact haeval_eq a.1 _ ▸ h _ ⟨t, d, rfl⟩
      · subst hq
        rw [haeval_eq]
        simpa [Polynomial.coeff_map] using congrArg (fun r ↦ r.coeff d) (h t)
    rw [hW_mem]
    constructor
    · rintro ⟨P, hP_deg, hP_pre⟩
      have hP_ne0 : P.natDegree ≠ 0 := by omega
      have himg : P.eval '' Set.range a.1 = Set.range b :=
        image_eval_eq_of_preimage_eq hP_ne0 hP_pre
      choose f hf using fun i : Fin m ↦
        (hP_pre ▸ Set.mem_range_self i : a.1 i ∈ P.eval ⁻¹' Set.range b)
      obtain ⟨_, ⟨j₀, rfl⟩, hj₀_ev⟩ := himg ▸ Set.mem_range_self (⟨1, by omega⟩ : Fin n)
      change P.eval (a.1 j₀) = b ⟨1, by omega⟩ at hj₀_ev
      have hfj₀ : f j₀ = ⟨1, by omega⟩ := hb_inj ((hf j₀).trans hj₀_ev)
      let mult : Fin m → Fin (γ + 1) := fun i ↦
        ⟨(P - Polynomial.C (b (f i))).rootMultiplicity (a.1 i), by
          have hle : (P - Polynomial.C (b (f i))).rootMultiplicity (a.1 i) ≤
              (P - Polynomial.C (b (f i))).natDegree := by
            rw [← Polynomial.count_roots]
            exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
          rw [Polynomial.natDegree_sub_C, hP_deg] at hle; omega⟩
      have hmult_pos : ∀ i : Fin m, 1 ≤ (mult i).1 := fun i ↦ by
        have hne_sub : P - Polynomial.C (b (f i)) ≠ 0 := fun h0 ↦
          hP_ne0 (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
        exact (Polynomial.rootMultiplicity_pos hne_sub).mpr (by simp [Polynomial.IsRoot.def, hf i])
      have hfac_t : ∀ t : Fin n,
          P - Polynomial.C (b t) =
            Polynomial.C P.leadingCoeff *
              ∏ j : Fin m with f j = t,
                (Polynomial.X - Polynomial.C (a.1 j)) ^ (mult j).1 ∧
          (∑ j : Fin m with f j = t, (mult j).1) = γ := by
        intro t
        set Qt := P - Polynomial.C (b t)
        have hQt_deg : Qt.natDegree = γ := by rw [Polynomial.natDegree_sub_C, hP_deg]
        have hQt_lead : Qt.leadingCoeff = P.leadingCoeff := by
          refine Polynomial.leadingCoeff_sub_of_degree_lt ?_
          calc
            (Polynomial.C (b t)).degree ≤ 0 := Polynomial.degree_C_le
            _ < (γ : WithBot ℕ) := by exact_mod_cast (by omega : 0 < γ)
            _ = P.degree := by
              rw [Polynomial.degree_eq_natDegree
                (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)), hP_deg]
        let It : Finset (Fin m) := Finset.univ.filter (fun j ↦ f j = t)
        have hroots_sub : ∀ x ∈ Qt.roots, x ∈ It.image a.1 := fun x hx ↦ by
          have hroot : P.eval x = b t :=
            sub_eq_zero.mp (by simpa [Qt, Polynomial.IsRoot.def] using
              Polynomial.isRoot_of_mem_roots hx)
          obtain ⟨j, rfl⟩ : x ∈ Set.range a.1 := by rw [hP_pre]; exact ⟨t, hroot.symm⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hb_inj ((hf j).trans hroot)⟩, rfl⟩
        have hfac := eq_C_leadingCoeff_mul_prod_of_roots_subset hroots_sub
        rw [hQt_lead, Finset.prod_image (fun i _ j _ h ↦ a.injective h)] at hfac
        have hprod_eq :
            (∏ j ∈ It, (Polynomial.X - Polynomial.C (a.1 j)) ^ Qt.rootMultiplicity (a.1 j)) =
              ∏ j ∈ It, (Polynomial.X - Polynomial.C (a.1 j)) ^ (mult j).1 :=
          Finset.prod_congr rfl fun j hj ↦ by
            dsimp only [mult, Qt]; rw [(Finset.mem_filter.mp hj).2]
        rw [hprod_eq] at hfac
        have hdeg_prod :
            (∏ j ∈ It, (Polynomial.X - Polynomial.C (a.1 j)) ^ (mult j).1).natDegree =
              ∑ j ∈ It, (mult j).1 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦
            (Polynomial.monic_X_sub_C _).pow _]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hP_lead_ne : P.leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr
            (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
        have hdeg_eq : Qt.natDegree = ∑ j ∈ It, (mult j).1 := by
          rw [hfac, Polynomial.natDegree_C_mul hP_lead_ne, hdeg_prod]
        exact ⟨hfac, hdeg_eq.symm.trans hQt_deg⟩
      let p : FiberParam n m γ hn := ⟨(f, mult, j₀), hmult_pos, fun t ↦ (hfac_t t).2, hfj₀⟩
      refine ⟨p, fun t ↦ ?_⟩
      have hfac0 := (hfac_t ⟨0, by omega⟩).1
      rw [hb_zero, Polynomial.C_0, sub_zero] at hfac0
      have hev_j₀ := congrArg (fun q : Polynomial k ↦ q.eval (a.1 j₀)) hfac0
      rw [hj₀_ev, hb_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev_j₀
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hev_j₀
      let Dval : k := ∏ x ∈ Finset.univ with f x = ⟨0, by omega⟩, (a.1 j₀ - a.1 x) ^ (mult x).1
      change 1 = P.leadingCoeff * Dval at hev_j₀
      have hCD_P :
          Polynomial.C Dval * P =
            ∏ h : Fin m with f h = ⟨0, by omega⟩,
              (Polynomial.X - Polynomial.C (a.1 h)) ^ (mult h).1 := by
        conv_lhs => rw [hfac0]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_comm Dval P.leadingCoeff, ← hev_j₀,
          Polynomial.C_1, one_mul]
      have hCD_Qt :
          Polynomial.C Dval * (P - Polynomial.C (b t)) =
            ∏ j : Fin m with f j = t,
              (Polynomial.X - Polynomial.C (a.1 j)) ^ (mult j).1 := by
        conv_lhs => rw [(hfac_t t).1]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_comm Dval P.leadingCoeff, ← hev_j₀,
          Polynomial.C_1, one_mul]
      rw [map_mvFiberDiffPoly]
      dsimp only [p]
      rw [← hCD_P, ← hCD_Qt, mul_sub, ← Polynomial.C_mul, mul_comm Dval (b t), sub_self]
    · rintro ⟨p, hp⟩
      rcases p with ⟨⟨f, mult, j₀⟩, hmult_pos, hsum_γ, hfj₀⟩
      dsimp only at hmult_pos hsum_γ hfj₀
      let I0 : Finset (Fin m) := Finset.univ.filter (fun h ↦ f h = ⟨0, by omega⟩)
      let Dval : k := ∏ h ∈ I0, (a.1 j₀ - a.1 h) ^ (mult h).1
      have hD_ne : Dval ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun h hh ↦ pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ ?_)
        have hjh : j₀ = h := a.injective heq
        have h01' : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
          hfj₀.symm.trans (hjh ▸ (Finset.mem_filter.mp hh).2)
        simp [Fin.ext_iff] at h01'
      let P0 : Polynomial k := ∏ h ∈ I0, (Polynomial.X - Polynomial.C (a.1 h)) ^ (mult h).1
      let P : Polynomial k := Polynomial.C Dval⁻¹ * P0
      have hP_deg : P.natDegree = γ := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hD_ne),
          Polynomial.natDegree_prod_of_monic _ _ fun h _ ↦ (Polynomial.monic_X_sub_C _).pow _]
        refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans (hsum_γ ⟨0, by omega⟩)
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      refine ⟨P, hP_deg, ?_⟩
      have hid_eval : ∀ (t : Fin n) (x : k),
          P0.eval x - b t * Dval = ∏ j : Fin m with f j = t, (x - a.1 j) ^ (mult j).1 := by
        intro t x
        have hmap := hp t
        rw [map_mvFiberDiffPoly] at hmap
        dsimp only at hmap
        have hev := congrArg (fun q : Polynomial k ↦ q.eval x) (sub_eq_zero.mp hmap)
        simpa only [P0, I0, Dval, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_pow, Polynomial.eval_X] using hev
      ext x
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨f i, ?_⟩
        have hev := hid_eval (f i) (a.1 i)
        have hrhs : (∏ j : Fin m with f j = f i, (a.1 i - a.1 j) ^ (mult j).1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
            (by rw [sub_self, zero_pow (by have := hmult_pos i; omega)])
        rw [hrhs, sub_eq_zero] at hev
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C, hev]
        field_simp [hD_ne]
      · rintro ⟨t, hPx⟩
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C] at hPx
        have hP0x : P0.eval x = b t * Dval := by rw [hPx]; field_simp [hD_ne]
        have hprod0 : (∏ j : Fin m with f j = t, (x - a.1 j) ^ (mult j).1) = 0 := by
          rw [← hid_eval t x, hP0x, sub_self]
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
        exact ⟨j, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hj0)).symm⟩
  rw [hpre_eq]
  exact @IsClosed.preimage (DistinctTuple k m) (Fin m → k) (distinctTupleTopology k m)
    (affineZariskiTopology k (Fin m)) proj
    (@continuous_induced_dom _ _ proj (affineZariskiTopology k (Fin m))) _ hW_closed

/-- For `n < m` and any `γ : ℕ`, `PredClassesDeg k n m γ Θ` is Zariski closed in
`SigmaFin k m`. -/
theorem isClosed_predClassesDeg {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} (hnm : n < m) (γ : ℕ) (Θ : SigmaFin k n) :
    IsClosed (PredClassesDeg k n m γ Θ) := by
  classical
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · convert isClosed_empty
      ext Ξ
      simp only [mem_predClassesDeg_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro B hB A hA P _ hpre
      have hB0 := mem_finSubsetSet_iff.mp (Θ.mem_finSubsetSet_of_eq hB)
      have hAm := mem_finSubsetSet_iff.mp (Ξ.mem_finSubsetSet_of_eq hA)
      rw [(Set.ncard_eq_zero hB0.1).mp hB0.2, Set.preimage_empty] at hpre
      have hm0 : m = 0 := by rw [← hAm.2, hpre, Set.ncard_empty]
      omega
    · by_cases hγ : γ < m
      · convert isClosed_empty
        ext Ξ
        simp only [mem_predClassesDeg_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro B hB A hA P hdeg hpre
        have hB1 := mem_finSubsetSet_iff.mp (Θ.mem_finSubsetSet_of_eq hB)
        have hAm := Ξ.mem_finSubsetSet_of_eq hA
        obtain ⟨b, rfl⟩ := Set.encard_eq_one.mp
          (by rw [← hB1.1.cast_ncard_eq, hB1.2, Nat.cast_one])
        have hP0 := natDegree_ne_zero_of_finSubsetSet_preimage (by omega) hAm hpre
        have hle : m ≤ γ := by
          rw [← (mem_finSubsetSet_iff.mp hAm).2, hpre, ← hdeg]
          exact ncard_preimage_singleton_eval_le hP0 b
        omega
      · convert isClosed_univ
        ext Ξ
        simp only [Set.mem_univ, iff_true]
        obtain ⟨B, hB1, hBΘ⟩ := Θ.exists_rep
        obtain ⟨A, hAm, hAΞ⟩ := Ξ.exists_rep
        have hAm' := mem_finSubsetSet_iff.mp hAm
        have hB1' := mem_finSubsetSet_iff.mp hB1
        obtain ⟨b, rfl⟩ := Set.encard_eq_one.mp
          (by rw [← hB1'.1.cast_ncard_eq, hB1'.2, Nat.cast_one])
        obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hAm'.2]; omega)
        let Q0 : Polynomial k :=
          (Polynomial.X - Polynomial.C a₀) ^ (γ - m) *
            ∏ a ∈ hAm'.1.toFinset, (Polynomial.X - Polynomial.C a)
        have hQ0_monic : Q0.Monic :=
          ((Polynomial.monic_X_sub_C a₀).pow _).mul
            (Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a)
        have hQ0_deg : Q0.natDegree = γ := by
          rw [Polynomial.natDegree_mul (((Polynomial.monic_X_sub_C a₀).pow _).ne_zero)
              ((Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a).ne_zero),
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
            Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
            ← Set.ncard_eq_toFinset_card _ hAm'.1, hAm'.2]
          omega
        let P : Polynomial k := Q0 + Polynomial.C b
        have hlt : (Polynomial.C b).degree < Q0.degree :=
          Polynomial.degree_C_le.trans_lt (by
            rw [Polynomial.degree_eq_natDegree hQ0_monic.ne_zero, hQ0_deg]
            exact_mod_cast (by omega : 0 < γ))
        refine ⟨{b}, congrArg Subtype.val hBΘ, A, congrArg Subtype.val hAΞ, P,
          by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hQ0_deg], ?_⟩
        ext x
        simp only [P, Q0, Set.mem_preimage, Set.mem_singleton_iff, Polynomial.eval_add,
          Polynomial.eval_C, add_eq_right, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, mul_eq_zero,
          Finset.prod_eq_zero_iff, Set.Finite.mem_toFinset, sub_eq_zero]
        refine ⟨fun hx ↦ Or.inr ⟨x, hx, rfl⟩, ?_⟩
        rintro (hpow | ⟨a, ha, rfl⟩)
        · by_cases hgm : γ - m = 0
          · rw [hgm, pow_zero] at hpow; exact (one_ne_zero hpow).elim
          · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)]; exact ha₀
        · exact ha
  · by_cases hvt : ValidDegreeTriple n m γ
    · exact isClosed_predClassesDeg_of_valid hn2 hvt Θ
    · convert isClosed_empty
      ext Ξ
      simp only [mem_predClassesDeg_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro B hB A hA P hdeg hpre
      exact hvt (hdeg ▸ (validDegreeTriple_of_preimage_finSubsetSet hn2 hnm
        (Ξ.mem_finSubsetSet_of_eq hA) (Θ.mem_finSubsetSet_of_eq hB) hpre).1)

/-- For every `n < m` and `Θ : SigmaFin k n` over an algebraically closed field of characteristic
zero, the predecessor locus `PredClasses k n m Θ` is Zariski closed in `SigmaFin k m`. -/
theorem isClosed_predClasses {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} (hnm : n < m) (Θ : SigmaFin k n) :
    IsClosed (PredClasses k n m Θ) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · convert isClosed_empty
      ext Ξ
      simp only [mem_predClasses_iff, Set.mem_empty_iff_false, iff_false]
      intro hle
      obtain ⟨B, hB0, hBΘ⟩ := Θ.exists_rep
      obtain ⟨A, hAm, hAΞ⟩ := Ξ.exists_rep
      have hBe : B = ∅ :=
        (Set.ncard_eq_zero (mem_finSubsetSet_iff.mp hB0).1).mp (mem_finSubsetSet_iff.mp hB0).2
      have hA_eq : PolyClass.mk A = Ξ.1 := congrArg Subtype.val hAΞ
      have hB_eq : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
      have hAe : A = ∅ := eq_empty_of_polyReducible_empty
        (by rw [← hBe, ← PolyClass.le_iff, hA_eq, hB_eq]; exact hle)
      have hm0 : m = 0 := by rw [← (mem_finSubsetSet_iff.mp hAm).2, hAe, Set.ncard_empty]
      omega
    · convert isClosed_univ
      ext Ξ
      simp only [mem_predClasses_iff, Set.mem_univ, iff_true]
      obtain ⟨B, hB1, hBΘ⟩ := Θ.exists_rep
      obtain ⟨A, hAm, hAΞ⟩ := Ξ.exists_rep
      have hA_eq : PolyClass.mk A = Ξ.1 := congrArg Subtype.val hAΞ
      have hB_eq : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
      rw [← hA_eq, ← hB_eq, PolyClass.le_iff]
      exact polyReducible_finSubsetSet_one hAm hB1
  · rw [predClasses_eq_biUnion_predClassesDeg hn2 hnm Θ]
    exact (Finset.finite_toSet _).isClosed_biUnion fun γ _ ↦ isClosed_predClassesDeg hnm γ Θ

/-- Witness showing that the point-evaluation equations on `{0, 2, 3}` for `B = {0, 1}` (`n = 2`,
`m = 3`, `γ = 2`) hold for `P(X) = 3⁻¹ X (X - 2)` while `-1` is an extra preimage in
`P.eval ⁻¹' {0, 1} \ {0, 2, 3}` and `{0, 2, 3}` is not polynomially reducible to `{0, 1}`. -/
theorem erratum_varietypol_not_sufficient (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    let a : Fin 3 → k := ![0, 2, 3]
    let P : Polynomial k := Polynomial.C (3 : k)⁻¹ * Polynomial.X * (Polynomial.X - Polynomial.C 2)
    a ∈ DistinctTupleSet k 3 ∧
      P.natDegree = 2 ∧
      P.eval (a 0) = 0 ∧ P.eval (a 1) = 0 ∧ P.eval (a 2) = 1 ∧
      (-1 : k) ∈ P.eval ⁻¹' ({0, 1} : Set k) \ Set.range a ∧
      ¬ PolyReducible (Set.range a) ({0, 1} : Set k) := by
  intro a P
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hP_deg : P.natDegree = 2 := by
    dsimp only [P]
    rw [mul_assoc, Polynomial.natDegree_C_mul (inv_ne_zero (by norm_num)),
      Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 2),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  refine ⟨DistinctTupleSet.mem_iff_injective.mpr ha_inj, hP_deg, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, a]
  · simp [P, a]
  · simp only [P, a, Matrix.cons_val_two, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub]
    norm_num
  · refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, P,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub]
      right; norm_num
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [a] at hi <;> norm_num at hi
  · rintro ⟨Q, hQ⟩
    have hA3 : Set.range a ∈ FinSubsetSet k 3 :=
      mem_finSubsetSet_iff.mpr ⟨Set.finite_range a, by
        rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]⟩
    have hB2 : ({0, 1} : Set k) ∈ FinSubsetSet k 2 :=
      mem_finSubsetSet_iff.mpr ⟨(Set.finite_singleton 1).insert 0, Set.ncard_pair zero_ne_one⟩
    have hQ_deg : Q.natDegree = 2 := deg_eq_two_of_validDegreeTriple_two_mul_sub_one
      (validDegreeTriple_of_preimage_finSubsetSet (by decide) (by decide) hA3 hB2 hQ).1
    have hQ_form : Q = Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
      ext (_ | _ | _ | d)
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hc2 : Q.coeff 2 ≠ 0 := by
      rw [← hQ_deg, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    let L : LinearPoly k := ⟨-1, -Q.coeff 1 / Q.coeff 2, neg_ne_zero.mpr one_ne_zero⟩
    have hQL : ∀ x : k, Q.eval (L.eval x) = Q.eval x := fun x ↦ by
      conv_lhs => rw [hQ_form]
      conv_rhs => rw [hQ_form]
      simp only [LinearPoly.eval_def, L, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hc2]; ring
    have hL_mem : ∀ i : Fin 3, L.eval (a i) ∈ Set.range a := fun i ↦ by
      have hi : a i ∈ Q.eval ⁻¹' ({0, 1} : Set k) := hQ ▸ Set.mem_range_self i
      rw [hQ, Set.mem_preimage, hQL]
      exact hi
    obtain ⟨i0, hi0⟩ := hL_mem 0
    obtain ⟨i1, hi1⟩ := hL_mem 1
    obtain ⟨i2, hi2⟩ := hL_mem 2
    have hd0 : -Q.coeff 1 / Q.coeff 2 = a i0 := by simpa [LinearPoly.eval_def, L, a] using hi0.symm
    have hd1 : -2 + (-Q.coeff 1 / Q.coeff 2) = a i1 := by
      simpa [LinearPoly.eval_def, L, a] using hi1.symm
    have hd2 : -3 + (-Q.coeff 1 / Q.coeff 2) = a i2 := by
      simpa [LinearPoly.eval_def, L, a] using hi2.symm
    rw [hd0] at hd1 hd2
    fin_cases i0 <;> fin_cases i1 <;> norm_num [a] at hd1
    fin_cases i2 <;> norm_num [a] at hd2

end PredecessorSubvarieties

/-! ### 5. Exceptional class loci $\mathcal{E}_n$ and $\mathcal{E}_n^*$ (lines 1074–1079) -/

section ExceptionalLociDefs

/-- Bireducible finite sets `B₁, B₂ ∈ FinSubsetSet k n` (`2 ≤ n`) over an algebraically closed
field of characteristic zero have characteristic permutation groups of equal cardinality. -/
theorem card_charPermGroup_eq_of_polyBireducible {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {B₁ B₂ : Set k} (hB₁ : B₁ ∈ FinSubsetSet k n)
    (hB₂ : B₂ ∈ FinSubsetSet k n) (hbi : PolyBireducible B₁ B₂) :
    Nat.card (charPermGroup B₁) = Nat.card (charPermGroup B₂) := by
  have hm₁ := charNumber_mul_card_charPermGroup_eq_factorial hn hB₁
  have hm₂ := charNumber_mul_card_charPermGroup_eq_factorial hn hB₂
  have hχ := charNumber_eq_of_polyBireducible hB₁ hB₂ hbi
  rw [hχ] at hm₁
  have hχ_pos : 0 < charNumber (k := k) n B₂ := by
    by_contra hle
    have h0 : charNumber (k := k) n B₂ = 0 := Nat.eq_zero_of_not_pos hle
    rw [h0, zero_mul] at hm₂
    exact (Nat.factorial_pos n).ne hm₂
  exact Nat.eq_of_mul_eq_mul_left hχ_pos (hm₁.trans hm₂.symm)

/-- `B ∈ FinSubsetSet k n` is an even-order exceptional set if it is exceptional and its
characteristic permutation group `charPermGroup B` has even order. -/
def IsEvenExceptionalSet {k : Type*} [Field k] (n : ℕ) (B : Set k) : Prop :=
  IsExceptionalSet (k := k) n B ∧ Even (Nat.card (charPermGroup B))

theorem isEvenExceptionalSet_def {k : Type*} [Field k] (n : ℕ) (B : Set k) :
    IsEvenExceptionalSet (k := k) n B =
      (IsExceptionalSet (k := k) n B ∧ Even (Nat.card (charPermGroup B))) := rfl

@[simp, grind =]
theorem isEvenExceptionalSet_iff {k : Type*} [Field k] {n : ℕ} {B : Set k} :
    IsEvenExceptionalSet (k := k) n B ↔
      IsExceptionalSet (k := k) n B ∧ Even (Nat.card (charPermGroup B)) := Iff.rfl

/-- `Θ : SigmaFin k n` is an even-order exceptional class if its representatives are even-order
exceptional sets. -/
def IsEvenExceptionalClass {k : Type*} [Field k] {n : ℕ} (Θ : SigmaFin k n) : Prop :=
  ∃ B : Set k, PolyClass.mk B = Θ.1 ∧ IsEvenExceptionalSet (k := k) n B

theorem isEvenExceptionalClass_def {k : Type*} [Field k] {n : ℕ} (Θ : SigmaFin k n) :
    IsEvenExceptionalClass Θ =
      ∃ B : Set k, PolyClass.mk B = Θ.1 ∧ IsEvenExceptionalSet (k := k) n B := rfl

@[simp, grind =]
theorem isEvenExceptionalClass_mk {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsEvenExceptionalClass (SigmaFin.mk B hB) ↔ IsEvenExceptionalSet (k := k) n B := by
  refine ⟨fun ⟨A, hA, hex, heven⟩ ↦ ?_, fun h ↦ ⟨B, rfl, h⟩⟩
  have hbi : PolyBireducible A B := PolyClass.eq_iff.mp (by simpa using hA)
  have hexB : IsExceptionalSet (k := k) n B :=
    (isExceptionalClass_mk hB).mp ⟨A, hA, hex⟩
  rw [isEvenExceptionalSet_iff,
    ← card_charPermGroup_eq_of_polyBireducible (by have := hex.1; omega) hex.2.1 hB hbi]
  exact ⟨hexB, heven⟩

/-- The set $\mathcal{E}_n \subseteq \Sigma_n$ of exceptional classes (line 1076). -/
def ExceptionalClasses (k : Type*) [Field k] (n : ℕ) : Set (SigmaFin k n) :=
  {Θ | IsExceptionalClass Θ}

theorem exceptionalClasses_def (k : Type*) [Field k] (n : ℕ) :
    ExceptionalClasses k n = {Θ | IsExceptionalClass Θ} := rfl

@[simp, grind =]
theorem mem_exceptionalClasses_iff {k : Type*} [Field k] {n : ℕ} {Θ : SigmaFin k n} :
    Θ ∈ ExceptionalClasses k n ↔ IsExceptionalClass Θ := Iff.rfl

/-- The set $\mathcal{E}_n^* \subseteq \Sigma_n$ of exceptional classes whose elements have
characteristic permutation group of even order (line 1077). -/
def EvenExceptionalClasses (k : Type*) [Field k] (n : ℕ) : Set (SigmaFin k n) :=
  {Θ | IsEvenExceptionalClass Θ}

theorem evenExceptionalClasses_def (k : Type*) [Field k] (n : ℕ) :
    EvenExceptionalClasses k n = {Θ | IsEvenExceptionalClass Θ} := rfl

@[simp, grind =]
theorem mem_evenExceptionalClasses_iff {k : Type*} [Field k] {n : ℕ} {Θ : SigmaFin k n} :
    Θ ∈ EvenExceptionalClasses k n ↔ IsEvenExceptionalClass Θ := Iff.rfl

/-- Inclusion $\mathcal{E}_n^* \subseteq \mathcal{E}_n$ of even-order exceptional classes into all
exceptional classes. -/
theorem evenExceptionalClasses_subset_exceptionalClasses (k : Type*) [Field k] (n : ℕ) :
    EvenExceptionalClasses k n ⊆ ExceptionalClasses k n :=
  fun _ ⟨B, hB, hex, _⟩ ↦ ⟨B, hB, hex⟩

end ExceptionalLociDefs

end Papers.arxiv_2301_12771

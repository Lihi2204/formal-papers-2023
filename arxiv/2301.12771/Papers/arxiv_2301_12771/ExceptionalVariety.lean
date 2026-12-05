module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.FiniteReductions
public import Papers.arxiv_2301_12771.SigmaDimension

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Exceptional Class Subvarieties $\mathcal{E}_n, \mathcal{E}_n^*$ and Their Krull Dimensions

This module formalizes the second half of Section 2.4 of Riccardo Camerlo and Carla Massaza,
*Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 1081–1187), proving that $\mathcal{E}_n$ and
$\mathcal{E}_n^*$ are closed subvarieties of $\Sigma_n$, computing their topological Krull
dimensions via concentric regular $r$-gon parameterizations $\psi_\varepsilon : k^{s+1} \to k^n$,
and classifying $\mathcal{E}_3^*$ and $\mathcal{E}_3$ on $\Sigma_3$, under standard Lean axioms.

## Main declarations and source correspondence

- **Proposition `\label{170920221714}`** (lines 1081–1091): `crucialRelCoordPoly`, `crucialRelPoly`,
  `isClosed_exceptionalClasses`, `isClosed_evenExceptionalClasses`.
- **Concentric $r$-gon strata $E_r$ & Lemma `\label{keylemdim}`** (lines 1098–1152): `gonDivisors`,
  `evenGonDivisors`, `GonTupleSet`, `mem_gonTupleSet_iff_dvd_card_charPermGroup`,
  `preimage_thetaCompMap_exceptionalClasses`, `preimage_thetaCompMap_evenExceptionalClasses`,
  `gonParamLinearMap`, `GonParamOpenSet`, `isClosed_gonTupleSet`, `topologicalKrullDim_gonTupleSet`.
- **Equation `\eqref{maxattnd}` & Corollary `\label{170920221716}`** (lines 1154–1169):
  `topologicalKrullDim_preimage_exceptionalClasses`,
  `topologicalKrullDim_preimage_evenExceptionalClasses`, `topologicalKrullDim_exceptionalClasses`,
  `topologicalKrullDim_evenExceptionalClasses`, `topologicalKrullDim_exceptionalClasses_of_even`,
  `topologicalKrullDim_evenExceptionalClasses_of_even`,
  `topologicalKrullDim_exceptionalClasses_of_odd`,
  `topologicalKrullDim_evenExceptionalClasses_of_odd`.
- **Example on $\Sigma_3$** (lines 1171–1186): `polyBireducible_zero_one_sub`,
  `polyBireducible_zero_one_inv_two_two`, `polyBireducible_zero_one_two_neg_one`,
  `polyBireducible_zero_one_inv_two_neg_one`, `evenExceptionalClasses_three_eq`,
  `ncard_evenExceptionalClasses_three`, `exceptionalClasses_three_eq`,
  `ncard_exceptionalClasses_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Order Polynomial Set TopologicalSpace Topology

/-! ### 1. Proposition `\label{170920221714}`: $\mathcal{E}_n$ and $\mathcal{E}_n^*$ are closed -/

section ClosednessOfExceptionalLoci

/-- Normalized coordinate polynomial $\Lambda_j \in k[\Lambda_3, \dots, \Lambda_n]$ (`0` for
$j = 0$, `1` for $j = 1$, and `X ⟨j - 2, _⟩` for $j \ge 2$). -/
noncomputable def crucialRelCoordPoly (k : Type*) [CommRing k] (n : ℕ) (j : Fin n) :
    MvPolynomial (Fin (n - 2)) k :=
  if hj0 : j.1 = 0 then 0 else if hj1 : j.1 = 1 then 1 else MvPolynomial.X ⟨j.1 - 2, by omega⟩

private lemma aeval_crucialRelCoordPoly {k : Type*} [Field k] {n : ℕ}
    (v : LambdaTuple k n) (j : Fin n) :
    MvPolynomial.aeval v.1 (crucialRelCoordPoly k n j) = (xiMap v).1 j := by
  rw [xiMap_def]; dsimp only [crucialRelCoordPoly]; split_ifs <;> simp

/-- Polynomial $\Lambda_{\sigma(j)} - \Lambda_{\sigma(1)} - \Lambda_j(\Lambda_{\sigma(2)} -
\Lambda_{\sigma(1)})$ of the normalized system `\eqref{crucialrel}` (line 769) on `Fin (n - 2)`. -/
noncomputable def crucialRelPoly (k : Type*) [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) : MvPolynomial (Fin (n - 2)) k :=
  crucialRelCoordPoly k n (σ j) - crucialRelCoordPoly k n (σ ⟨0, by omega⟩) -
    crucialRelCoordPoly k n j *
      (crucialRelCoordPoly k n (σ ⟨1, by omega⟩) - crucialRelCoordPoly k n (σ ⟨0, by omega⟩))

theorem crucialRelPoly_def (k : Type*) [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    crucialRelPoly k hn σ j =
      crucialRelCoordPoly k n (σ j) - crucialRelCoordPoly k n (σ ⟨0, by omega⟩) -
        crucialRelCoordPoly k n j *
          (crucialRelCoordPoly k n (σ ⟨1, by omega⟩) -
            crucialRelCoordPoly k n (σ ⟨0, by omega⟩)) := rfl

private lemma forall_aeval_crucialRelPoly_eq_zero_iff {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (v : LambdaTuple k n) (σ : Equiv.Perm (Fin n)) :
    (∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn σ j) = 0) ↔
      (enumPermIso (xiMap v).injective rfl).symm σ ∈
        charPermGroup (Set.range (xiMap v).1) := by
  let x := (xiMap v).1; let B := Set.range x
  let e := enumPermIso (xiMap v).injective (rfl : Set.range x = B)
  let τ : Equiv.Perm B := e.symm σ
  have hτ_apply : ∀ j : Fin n, (τ ⟨x j, Set.mem_range_self j⟩ : k) = x (σ j) := fun j ↦ by
    simpa [τ, e] using (apply_enumPermIso (xiMap v).injective (rfl : Set.range x = B) τ j).symm
  have haev : ∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn σ j) =
      x (σ j) - x (σ ⟨0, by omega⟩) - x j * (x (σ ⟨1, by omega⟩) - x (σ ⟨0, by omega⟩)) :=
    fun j ↦ by
      rw [crucialRelPoly_def]; simp only [map_sub, map_mul, aeval_crucialRelCoordPoly]; rfl
  change (∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn σ j) = 0) ↔ τ ∈ charPermGroup B
  refine ⟨fun hall ↦ ⟨x (σ ⟨1, by omega⟩) - x (σ ⟨0, by omega⟩), fun b₁ b₂ hne ↦ ?_⟩, fun hτ j ↦ ?_⟩
  · obtain ⟨j₁, hj₁⟩ := b₁.2; obtain ⟨j₂, hj₂⟩ := b₂.2
    have hb₁ : b₁ = ⟨x j₁, Set.mem_range_self j₁⟩ := Subtype.ext hj₁.symm
    have hb₂ : b₂ = ⟨x j₂, Set.mem_range_self j₂⟩ := Subtype.ext hj₂.symm
    have hsub : x j₁ - x j₂ ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hne (hb₁.trans ((Subtype.ext heq).trans hb₂.symm))
    rw [hb₁, hb₂, diffQuotient_def, hτ_apply j₁, hτ_apply j₂, div_eq_iff hsub]
    linear_combination (haev j₁).symm.trans (hall j₁) - ((haev j₂).symm.trans (hall j₂))
  · rw [haev j]
    obtain ⟨ε, hε⟩ := mem_charPermGroup_iff.mp hτ
    let b₀ : B := ⟨x ⟨0, by omega⟩, Set.mem_range_self _⟩
    let b₁ : B := ⟨x ⟨1, by omega⟩, Set.mem_range_self _⟩
    have hx0 : x ⟨0, by omega⟩ = 0 := xiMap_zero v
    have hx1 : x ⟨1, by omega⟩ = 1 := xiMap_one v
    have hb10 : b₁ ≠ b₀ := fun h ↦ one_ne_zero (by
      have hv := congrArg Subtype.val h; dsimp only [b₀, b₁] at hv; rwa [hx0, hx1] at hv)
    have hq₁ := hε b₁ b₀ hb10
    rw [diffQuotient_def, hτ_apply ⟨1, by omega⟩, hτ_apply ⟨0, by omega⟩] at hq₁
    simp only [b₀, b₁, hx0, hx1, sub_zero, div_one] at hq₁
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hx0]; ring
    · let bj : B := ⟨x j, Set.mem_range_self j⟩
      have hxj0 : x j ≠ 0 := by
        rw [← hx0]; exact (xiMap v).injective.ne fun h ↦ hj0 (congrArg Fin.val h)
      have hbj0 : bj ≠ b₀ := fun h ↦ hxj0 (by
        have hv := congrArg Subtype.val h; dsimp only [bj, b₀] at hv; rwa [hx0] at hv)
      have hqj := hε bj b₀ hbj0
      rw [diffQuotient_def, hτ_apply j, hτ_apply ⟨0, by omega⟩] at hqj
      simp only [bj, b₀, hx0, sub_zero] at hqj
      rw [div_eq_iff hxj0, ← hq₁] at hqj; linear_combination hqj

private lemma isExceptionalSet_iff_exists_ne_one_charPerm {k : Type*} [Field k] {n : ℕ}
    (hn : 3 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsExceptionalSet (k := k) n B ↔ ∃ τ : Equiv.Perm B, τ ≠ 1 ∧ τ ∈ charPermGroup B := by
  have : Finite B := hB.1.to_subtype
  have hmul := charNumber_mul_card_charPermGroup_eq_factorial (by omega) hB
  have hpos := one_le_charNumber hB
  refine ⟨fun hex ↦ ?_, fun ⟨τ, hne, hτ⟩ ↦ ?_⟩
  · have _ : Nontrivial (charPermGroup B) :=
      Finite.one_lt_card_iff_nontrivial.mp (by have := hex.2.2; nlinarith)
    obtain ⟨τ, hτ⟩ := exists_ne (1 : charPermGroup B)
    exact ⟨τ.1, fun h1 ↦ hτ (Subtype.ext h1), τ.2⟩
  · have _ : Nontrivial (charPermGroup B) := ⟨⟨⟨τ, hτ⟩, 1, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    have hgt : 1 < Nat.card (charPermGroup B) := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    exact ⟨hn, hB, by nlinarith⟩

private lemma isEvenExceptionalSet_iff_exists_even_orderOf_charPerm {k : Type*} [Field k] {n : ℕ}
    (hn : 3 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsEvenExceptionalSet (k := k) n B ↔
      ∃ τ : Equiv.Perm B, Even (orderOf τ) ∧ τ ∈ charPermGroup B := by
  have : Finite B := hB.1.to_subtype
  refine ⟨fun ⟨_, heven⟩ ↦ ?_, fun ⟨τ, heven, hτ⟩ ↦ ?_⟩
  · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨τ, hτ2⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp heven)
    exact ⟨τ.1, by rw [Subgroup.orderOf_coe, hτ2]; exact even_two, τ.2⟩
  · have hne1 : τ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at heven; exact Nat.not_even_one heven
    refine ⟨(isExceptionalSet_iff_exists_ne_one_charPerm hn hB).mpr ⟨τ, hne1, hτ⟩, ?_⟩
    let τ' : charPermGroup B := ⟨τ, hτ⟩
    have hord : orderOf τ' = orderOf τ := (Subgroup.orderOf_coe τ').symm
    exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp (hord ▸ heven)).trans (orderOf_dvd_natCard τ'))

private lemma isClosed_crucialRelLocus {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    IsClosed {v : LambdaTuple k n | ∀ j : Fin n,
      MvPolynomial.aeval v.1 (crucialRelPoly k hn σ j) = 0} := by
  let _ : TopologicalSpace (Fin (n - 2) → k) := affineZariskiTopology k (Fin (n - 2))
  have heq : {v : LambdaTuple k n | ∀ j : Fin n,
        MvPolynomial.aeval v.1 (crucialRelPoly k hn σ j) = 0} =
      Subtype.val ⁻¹' MvPolynomial.zeroLocus k
        (Ideal.span (Set.range (crucialRelPoly k hn σ))) := by
    ext v; simp only [MvPolynomial.zeroLocus_span, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]; rfl
  rw [heq]
  exact (isClosed_affineZariski_zeroLocus _).preimage
    (continuous_subtype_val : Continuous (fun v : LambdaTuple k n ↦ v.1))

private lemma exceptionalClasses_eq_empty_of_lt {k : Type*} [Field k] {n : ℕ} (hn : ¬ 3 ≤ n) :
    ExceptionalClasses k n = ∅ := by
  ext Θ; simp only [mem_exceptionalClasses_iff, isExceptionalClass_def, isExceptionalSet_def,
    Set.mem_empty_iff_false, iff_false, not_exists]
  rintro B ⟨_, h3, _⟩; exact hn h3

/-- **Proposition `\label{170920221714}`(1)** (line 1082): the set $\mathcal{E}_n$ of exceptional
classes is closed in $\Sigma_n$. -/
theorem isClosed_exceptionalClasses {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    IsClosed (ExceptionalClasses k n) := by
  by_cases hn : 3 ≤ n
  · have hn2 : 2 ≤ n := by omega
    rw [isClosed_sigmaFin_iff_preimage_etaPrimeMap hn2]
    have hpre : etaPrimeMap ⁻¹' ExceptionalClasses k n =
        ⋃ σ ∈ {σ : Equiv.Perm (Fin n) | σ ≠ 1},
          {v : LambdaTuple k n | ∀ j : Fin n,
            MvPolynomial.aeval v.1 (crucialRelPoly k hn2 σ j) = 0} := by
      ext v
      let B := Set.range (xiMap v).1
      have hB : B ∈ FinSubsetSet k n := (thetaMap k n (xiMap v)).2
      let e := enumPermIso (xiMap v).injective (rfl : Set.range (xiMap v).1 = B)
      have hmk : etaPrimeMap v ∈ ExceptionalClasses k n ↔ IsExceptionalSet n B :=
        isExceptionalClass_mk hB
      rw [Set.mem_preimage, hmk, isExceptionalSet_iff_exists_ne_one_charPerm hn hB]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨τ, hne, hτ⟩ ↦ ⟨e τ, fun h1 ↦ hne (e.injective (h1.trans (map_one e).symm)), ?_⟩,
        fun ⟨σ, hne, hσ⟩ ↦ ⟨e.symm σ,
          fun h1 ↦ hne (e.symm.injective (h1.trans (map_one e.symm).symm)), ?_⟩⟩
      · change ∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn2 (e τ) j) = 0
        rw [forall_aeval_crucialRelPoly_eq_zero_iff hn2 v (e τ)]
        change e.symm (e τ) ∈ charPermGroup B; rwa [MulEquiv.symm_apply_apply]
      · change ∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn2 σ j) = 0 at hσ
        rwa [forall_aeval_crucialRelPoly_eq_zero_iff hn2 v σ] at hσ
    rw [hpre]
    exact (Set.toFinite _).isClosed_biUnion fun σ _ ↦ isClosed_crucialRelLocus hn2 σ
  · rw [exceptionalClasses_eq_empty_of_lt hn]; exact isClosed_empty

/-- **Proposition `\label{170920221714}`(2)** (line 1082): the set $\mathcal{E}_n^*$ of even-order
exceptional classes is closed in $\Sigma_n$. -/
theorem isClosed_evenExceptionalClasses {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) : IsClosed (EvenExceptionalClasses k n) := by
  by_cases hn : 3 ≤ n
  · have hn2 : 2 ≤ n := by omega
    rw [isClosed_sigmaFin_iff_preimage_etaPrimeMap hn2]
    have hpre : etaPrimeMap ⁻¹' EvenExceptionalClasses k n =
        ⋃ σ ∈ {σ : Equiv.Perm (Fin n) | Even (orderOf σ)},
          {v : LambdaTuple k n | ∀ j : Fin n,
            MvPolynomial.aeval v.1 (crucialRelPoly k hn2 σ j) = 0} := by
      ext v
      let B := Set.range (xiMap v).1
      have hB : B ∈ FinSubsetSet k n := (thetaMap k n (xiMap v)).2
      let e := enumPermIso (xiMap v).injective (rfl : Set.range (xiMap v).1 = B)
      have hmk : etaPrimeMap v ∈ EvenExceptionalClasses k n ↔ IsEvenExceptionalSet n B :=
        isEvenExceptionalClass_mk hB
      rw [Set.mem_preimage, hmk, isEvenExceptionalSet_iff_exists_even_orderOf_charPerm hn hB]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨τ, heven, hτ⟩ ↦ ⟨e τ, ?_, ?_⟩, fun ⟨σ, heven, hσ⟩ ↦ ⟨e.symm σ, ?_, ?_⟩⟩
      · change Even (orderOf (e τ)); rwa [MulEquiv.orderOf_eq e τ]
      · change ∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn2 (e τ) j) = 0
        rw [forall_aeval_crucialRelPoly_eq_zero_iff hn2 v (e τ)]
        change e.symm (e τ) ∈ charPermGroup B; rwa [MulEquiv.symm_apply_apply]
      · change Even (orderOf σ) at heven; rwa [MulEquiv.orderOf_eq e.symm σ]
      · change ∀ j : Fin n, MvPolynomial.aeval v.1 (crucialRelPoly k hn2 σ j) = 0 at hσ
        rwa [forall_aeval_crucialRelPoly_eq_zero_iff hn2 v σ] at hσ
    rw [hpre]
    exact (Set.toFinite _).isClosed_biUnion fun σ _ ↦ isClosed_crucialRelLocus hn2 σ
  · rw [Set.eq_empty_of_subset (evenExceptionalClasses_subset_exceptionalClasses k n)
      (exceptionalClasses_eq_empty_of_lt hn)]
    exact isClosed_empty

end ClosednessOfExceptionalLoci

/-! ### 2. Concentric $r$-gon strata $E_r$ and Lemma `\label{keylemdim}` -/

section GonTupleStrata

/-- Index set $I = \{r \in \mathbb{N} \mid 2 \le r \wedge (r \mid n \vee r \mid n - 1)\}$
(line 1098). -/
def gonDivisors (n : ℕ) : Set ℕ := {r | 2 ≤ r ∧ (r ∣ n ∨ r ∣ n - 1)}

theorem gonDivisors_def (n : ℕ) : gonDivisors n = {r | 2 ≤ r ∧ (r ∣ n ∨ r ∣ n - 1)} := rfl

@[simp, grind =]
theorem mem_gonDivisors_iff {n r : ℕ} : r ∈ gonDivisors n ↔ 2 ≤ r ∧ (r ∣ n ∨ r ∣ n - 1) := Iff.rfl

/-- Index set $I^* = \{r \in I \mid 2 \mid r\}$ of even divisors in $I$ (line 1098). -/
def evenGonDivisors (n : ℕ) : Set ℕ := {r ∈ gonDivisors n | Even r}

theorem evenGonDivisors_def (n : ℕ) : evenGonDivisors n = {r ∈ gonDivisors n | Even r} := rfl

@[simp, grind =]
theorem mem_evenGonDivisors_iff {n r : ℕ} :
    r ∈ evenGonDivisors n ↔ r ∈ gonDivisors n ∧ Even r := Iff.rfl

theorem evenGonDivisors_subset_gonDivisors (n : ℕ) :
    evenGonDivisors n ⊆ gonDivisors n := fun _ h ↦ h.1

theorem le_of_mem_gonDivisors {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ gonDivisors n) : r ≤ n :=
  hr.2.elim (Nat.le_of_dvd (by omega)) fun hd ↦ (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le n 1)

theorem finite_gonDivisors {n : ℕ} (hn : 2 ≤ n) : (gonDivisors n).Finite :=
  (Set.finite_Iic n).subset fun _ hr ↦ le_of_mem_gonDivisors hn hr

theorem finite_evenGonDivisors {n : ℕ} (hn : 2 ≤ n) : (evenGonDivisors n).Finite :=
  (finite_gonDivisors hn).subset (evenGonDivisors_subset_gonDivisors n)

theorem mem_evenGonDivisors_two (n : ℕ) : 2 ∈ evenGonDivisors n := ⟨⟨le_rfl, by omega⟩, even_two⟩

theorem mem_gonDivisors_two (n : ℕ) : 2 ∈ gonDivisors n := (mem_evenGonDivisors_two n).1

theorem gonDivisor_eq_div_mul {n r : ℕ} (hn : 1 ≤ n) (hr : r ∈ gonDivisors n) :
    n = (n / r) * r ∨ n = (n / r) * r + 1 := by
  have hr2 := hr.1
  rcases hr.2 with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl (by rw [hq, mul_comm r q, Nat.mul_div_cancel _ (by omega)])
  · right; rw [mul_comm] at hq
    have hn_eq : n = q * r + 1 := by omega
    rw [hn_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega : 1 < r), zero_add, Nat.add_comm]

/-- Stratum $E_r \subseteq D(f_n)$ of distinct `n`-tuples whose coordinate set satisfies condition
(a) or (b) of Theorem `\label{chrexcsets}` for `r` (line 1099). -/
def GonTupleSet (k : Type*) [Field k] (n r : ℕ) : Set (DistinctTuple k n) :=
  {b | 2 ≤ r ∧ ∃ (s : ℕ) (c : k) (C : Fin s → Set k),
    (∀ h : Fin s, IsRegularGon r (C h) ∧ setBarycenter (C h) = c) ∧
    Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) ∧
    ((s * r = n ∧ Set.range b.1 = ⋃ h : Fin s, C h) ∨
     (s * r + 1 = n ∧ Set.range b.1 = (⋃ h : Fin s, C h) ∪ {c} ∧ ∀ h : Fin s, c ∉ C h))}

theorem gonTupleSet_def (k : Type*) [Field k] (n r : ℕ) :
    GonTupleSet k n r = {b | 2 ≤ r ∧ ∃ (s : ℕ) (c : k) (C : Fin s → Set k),
      (∀ h : Fin s, IsRegularGon r (C h) ∧ setBarycenter (C h) = c) ∧
      Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) ∧
      ((s * r = n ∧ Set.range b.1 = ⋃ h : Fin s, C h) ∨
       (s * r + 1 = n ∧ Set.range b.1 = (⋃ h : Fin s, C h) ∪ {c} ∧ ∀ h : Fin s, c ∉ C h))} := rfl

@[simp, grind =]
theorem mem_gonTupleSet_iff {k : Type*} [Field k] {n r : ℕ} {b : DistinctTuple k n} :
    b ∈ GonTupleSet k n r ↔ 2 ≤ r ∧ ∃ (s : ℕ) (c : k) (C : Fin s → Set k),
      (∀ h : Fin s, IsRegularGon r (C h) ∧ setBarycenter (C h) = c) ∧
      Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) ∧
      ((s * r = n ∧ Set.range b.1 = ⋃ h : Fin s, C h) ∨
       (s * r + 1 = n ∧ Set.range b.1 = (⋃ h : Fin s, C h) ∪ {c} ∧
        ∀ h : Fin s, c ∉ C h)) := Iff.rfl

private lemma linearPoly_pow_eval_sub_fixedPoint {k : Type*} [Field k] {L : LinearPoly k}
    {c₀ : k} (hc₀ : L.eval c₀ = c₀) (m : ℕ) (x : k) :
    (L ^ m).eval x - c₀ = L.coeff ^ m * (x - c₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', LinearPoly.eval_mul, pow_succ', mul_assoc, ← ih]
    simp only [LinearPoly.eval_def] at hc₀ ⊢; linear_combination hc₀

private lemma linearPoly_pow_eq_one_of_fixedPoint {k : Type*} [Field k] {r : ℕ}
    {L : LinearPoly k} (hr1 : L.coeff ^ r = 1) {c₀ : k} (hc₀ : L.eval c₀ = c₀) : L ^ r = 1 := by
  have hev : ∀ x : k, (L ^ r).eval x = x := fun x ↦ by
    have h := linearPoly_pow_eval_sub_fixedPoint hc₀ r x; rw [hr1, one_mul] at h
    linear_combination h
  exact LinearPoly.ext_of_eval_eq (zero_ne_one' k)
    ((hev 0).trans (LinearPoly.eval_one 0).symm) ((hev 1).trans (LinearPoly.eval_one 1).symm)

private lemma exists_common_linearPoly_of_mem_gonTupleSet {k : Type*} [Field k] [CharZero k]
    {n r : ℕ} (hn : 3 ≤ n) {b : DistinctTuple k n} (hb : b ∈ GonTupleSet k n r) :
    ∃ (s : ℕ) (c : k) (C : Fin s → Set k) (L : LinearPoly k),
      2 ≤ r ∧ 0 < s ∧ IsPrimitiveRoot L.coeff r ∧ L.const / (1 - L.coeff) = c ∧
      L.eval c = c ∧ L ^ r = 1 ∧ L ∈ MulAction.stabilizer (LinearPoly k) (Set.range b.1) ∧
      (∀ h : Fin s, L • C h = C h ∧ IsRegularGon r (C h) ∧ setBarycenter (C h) = c) ∧
      Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) ∧
      ((s * r = n ∧ Set.range b.1 = ⋃ h : Fin s, C h) ∨
       (s * r + 1 = n ∧ Set.range b.1 = (⋃ h : Fin s, C h) ∪ {c} ∧ ∀ h : Fin s, c ∉ C h)) := by
  obtain ⟨hr2, s, c, C, hC, hdisj, hcases⟩ := hb
  have _ : NeZero r := ⟨by omega⟩
  have hs0 : 0 < s := by
    by_contra hle; obtain rfl : s = 0 := Nat.eq_zero_of_not_pos hle
    rcases hcases with ⟨hsr, _⟩ | ⟨hsr, _⟩ <;> omega
  obtain ⟨z₀, hz₀_star, hz₀_rng⟩ := (hC ⟨0, hs0⟩).1; obtain ⟨L₀, hL₀⟩ := hz₀_star.2.2
  have hprim₀ := isPrimitiveRoot_of_isRegularStarGon hz₀_star hL₀
  have hne_c₀ : L₀.coeff ≠ 1 := hprim₀.ne_one (by omega)
  have hfix₀ : L₀.const / (1 - L₀.coeff) = c := by
    rw [fixedPoint_eq_tupleBarycenter_of_isRegularStarGon hz₀_star hL₀,
      tupleBarycenter_eq_setBarycenter hz₀_star.2.1, hz₀_rng]; exact (hC ⟨0, hs0⟩).2
  have hL₀_c : L₀.eval c = c := by
    simp only [LinearPoly.eval_def, ← hfix₀]; field_simp [sub_ne_zero.mpr hne_c₀.symm]; ring
  have hL₀_r : L₀ ^ r = 1 := linearPoly_pow_eq_one_of_fixedPoint hprim₀.pow_eq_one hL₀_c
  have hL₀_eval_C : ∀ h : Fin s, L₀ • C h = C h := fun h ↦ by
    obtain ⟨z, hz_star, hz_rng⟩ := (hC h).1; obtain ⟨L, hL⟩ := hz_star.2.2
    have hprim := isPrimitiveRoot_of_isRegularStarGon hz_star hL
    have hfix : L.const / (1 - L.coeff) = c := by
      rw [fixedPoint_eq_tupleBarycenter_of_isRegularStarGon hz_star hL,
        tupleBarycenter_eq_setBarycenter hz_star.2.1, hz_rng]; exact (hC h).2
    obtain ⟨l, _, hε⟩ := hprim.eq_pow_of_pow_eq_one hprim₀.pow_eq_one
    have hL₀_pow : L₀ = L ^ l := by
      have hne_c : L.coeff ≠ 1 := hprim.ne_one (by omega)
      refine LinearPoly.ext (by simp [LinearPoly.coeff_pow, hε]) ?_
      rw [LinearPoly.const_pow_of_ne_one L hne_c l,
        show L₀.const = c * (1 - L.coeff ^ l) by
          rw [hε, ← hfix₀, div_mul_cancel₀ _ (sub_ne_zero.mpr hne_c₀.symm)],
        show L.const = c * (1 - L.coeff) by
          rw [← hfix, div_mul_cancel₀ _ (sub_ne_zero.mpr hne_c.symm)]]
      field_simp [sub_ne_zero.mpr hne_c]; ring
    have hL_set : L • C h = C h := by
      rw [LinearPoly.smul_set_def]
      refine Set.eq_of_subset_of_ncard_le ?_
        (by rw [Set.ncard_image_of_injective _ L.eval_injective]) (hz_rng ▸ Set.finite_range z)
      rintro _ ⟨_, hx, rfl⟩; obtain ⟨j, rfl⟩ := hz_rng ▸ hx; exact hz_rng ▸ ⟨_, (hL j).symm⟩
    have hpow_set : ∀ m : ℕ, (L ^ m) • C h = C h := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [pow_succ, mul_smul, hL_set, ih]
    rw [hL₀_pow]; exact hpow_set l
  have hL₀_stab : L₀ ∈ MulAction.stabilizer (LinearPoly k) (Set.range b.1) := by
    rw [MulAction.mem_stabilizer_iff, LinearPoly.smul_set_def]
    have hunion : L₀.eval '' (⋃ h : Fin s, C h) = ⋃ h : Fin s, C h := by
      rw [Set.image_iUnion]
      exact Set.iUnion_congr fun h ↦ by simpa [LinearPoly.smul_set_def] using hL₀_eval_C h
    rcases hcases with ⟨_, hBu⟩ | ⟨_, hBu, _⟩
    · rw [hBu, hunion]
    · rw [hBu, Set.image_union, Set.image_singleton, hunion, hL₀_c]
  exact ⟨s, c, C, L₀, hr2, hs0, hprim₀, hfix₀, hL₀_c, hL₀_r, hL₀_stab,
    fun h ↦ ⟨hL₀_eval_C h, hC h⟩, hdisj, hcases⟩

private lemma isRegularStarGon_and_barycenter_of_fixedPoint {k : Type*} [Field k] [CharZero k]
    {r : ℕ} (hr : 2 ≤ r) {L : LinearPoly k} (hprim : IsPrimitiveRoot L.coeff r) {c₀ : k}
    (hc₀ : L.eval c₀ = c₀) {a : k} (ha : a ≠ c₀) :
    IsRegularStarGon r (fun j : Fin r ↦ (L ^ j.1).eval a) ∧
      setBarycenter (Set.range (fun j : Fin r ↦ (L ^ j.1).eval a)) = c₀ := by
  have hLr : L ^ r = 1 := linearPoly_pow_eq_one_of_fixedPoint hprim.pow_eq_one hc₀
  have hstep : ∀ j : Fin r, L.eval ((L ^ j.1).eval a) =
      (L ^ ((j.1 + 1) % r)).eval a := fun j ↦ by
    rw [← LinearPoly.eval_mul, ← pow_succ']
    by_cases hlt : j.1 + 1 < r
    · simp only [Nat.mod_eq_of_lt hlt]
    · simp only [show j.1 + 1 = r by omega, Nat.mod_self, hLr, pow_zero, LinearPoly.eval_one]
  have hstar : IsRegularStarGon r (fun j : Fin r ↦ (L ^ j.1).eval a) := by
    refine ⟨hr, fun i j hij ↦ Fin.ext ?_, L, hstep⟩
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this j i hij.symm (le_of_not_ge hle)).symm
    by_cases heq : i.1 = j.1
    · exact heq
    · have hid : (L ^ (j.1 - i.1)).eval a = a := (L ^ i.1).eval_injective (by
        rw [← LinearPoly.eval_mul, ← pow_add, Nat.add_sub_cancel' hle]; exact hij.symm)
      have hsub := linearPoly_pow_eval_sub_fixedPoint hc₀ (j.1 - i.1) a
      rw [hid] at hsub
      have hpow1 : L.coeff ^ (j.1 - i.1) = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination -hsub :
          (L.coeff ^ (j.1 - i.1) - 1) * (a - c₀) = 0)).resolve_right (sub_ne_zero.mpr ha))
      have hge := Nat.le_of_dvd (by omega)
        (((IsPrimitiveRoot.iff_def L.coeff r).mp hprim).2 _ hpow1)
      omega
  have hbar := fixedPoint_eq_tupleBarycenter_of_isRegularStarGon hstar hstep
  have hfix : L.const / (1 - L.coeff) = c₀ := by
    rw [div_eq_iff (sub_ne_zero.mpr (hprim.ne_one (by omega)).symm)]
    simp only [LinearPoly.eval_def] at hc₀; linear_combination hc₀
  rw [tupleBarycenter_eq_setBarycenter hstar.2.1, hfix] at hbar
  exact ⟨hstar, hbar.symm⟩

/-- Over characteristic zero, for `3 ≤ n` and `r ∈ gonDivisors n`, `b ∈ GonTupleSet k n r` holds
iff `r` divides `Nat.card (charPermGroup (Set.range b.1))`. -/
theorem mem_gonTupleSet_iff_dvd_card_charPermGroup {k : Type*} [Field k] [CharZero k] {n r : ℕ}
    (hn : 3 ≤ n) (hr : r ∈ gonDivisors n) (b : DistinctTuple k n) :
    b ∈ GonTupleSet k n r ↔ r ∣ Nat.card (charPermGroup (Set.range b.1)) := by
  let B := Set.range b.1
  have hB : B ∈ FinSubsetSet k n := (thetaMap k n b).2
  have h1lt : 1 < B.ncard := by rw [hB.2]; omega
  have _ : Finite B := hB.1.to_subtype
  constructor
  · intro hb
    obtain ⟨_, _, _, L₀, _, _, hprim₀, _, _, _, hL₀_stab, _⟩ :=
      exists_common_linearPoly_of_mem_gonTupleSet hn hb
    let uPoly : charPolyGroup h1lt hB.1 := ⟨L₀, by rwa [charPolyGroup_eq_stabilizer h1lt hB.1]⟩
    let τ : charPermGroup B := (charPermEquivPoly h1lt hB.1).symm uPoly
    have hτ_poly : charLinearPoly h1lt hB.1 (mem_charPermGroup_iff.mp τ.2) = L₀ :=
      congrArg Subtype.val ((charPermEquivPoly h1lt hB.1).apply_symm_apply uPoly)
    have hslope : ((charSlopeHom B τ : kˣ) : k) = L₀.coeff := by
      rw [coe_charSlopeHom, ← charLinearPoly_coeff h1lt hB.1 (mem_charPermGroup_iff.mp τ.2),
        hτ_poly]
    have hpow1 : L₀.coeff ^ orderOf τ = 1 := by
      rw [← hslope, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one,
        Units.val_one]
    exact (((IsPrimitiveRoot.iff_def L₀.coeff r).mp hprim₀).2 (orderOf τ) hpow1).trans
      (orderOf_dvd_natCard τ)
  · intro hdvd
    have hr2 := hr.1
    obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := charPermGroup B)
    have hord_g : orderOf g = Nat.card (charPermGroup B) :=
      orderOf_eq_card_of_zpowers_eq_top (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hgen x⟩)
    have hpos_g : 0 < orderOf g := by rw [hord_g]; exact Nat.card_pos
    let τ : charPermGroup B := g ^ (orderOf g / r)
    have hord_τ : orderOf τ = r := orderOf_pow_orderOf_div hpos_g.ne' (hord_g.symm ▸ hdvd)
    let L := charLinearPoly h1lt hB.1 (mem_charPermGroup_iff.mp τ.2)
    have hL_pow : ∀ (m : ℕ) (x : B), ((τ.1 ^ m) x : k) = (L ^ m).eval (x : k) := fun m x ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', LinearPoly.eval_mul,
          ← charLinearPoly_eval h1lt hB.1 τ.2 ((τ.1 ^ m) x), ih]
    have hLr : L ^ r = 1 := by
      have h01 : b.1 ⟨0, by omega⟩ ≠ b.1 ⟨1, by omega⟩ := b.injective.ne (by simp [Fin.ext_iff])
      have hτr : τ.1 ^ r = 1 := by rw [← hord_τ, ← Subgroup.orderOf_coe τ, pow_orderOf_eq_one]
      exact LinearPoly.ext_of_eval_eq h01
        (by rw [← hL_pow r ⟨b.1 ⟨0, by omega⟩, Set.mem_range_self _⟩, hτr]; simp)
        (by rw [← hL_pow r ⟨b.1 ⟨1, by omega⟩, Set.mem_range_self _⟩, hτr]; simp)
    have hprim : IsPrimitiveRoot L.coeff r := by
      refine IsPrimitiveRoot.mk_of_lt L.coeff (by omega)
        (by simpa [LinearPoly.coeff_pow] using congrArg LinearPoly.coeff hLr)
        fun m hm0 hmlt hm1 ↦ ?_
      have hunit : charSlopeHom B (τ ^ m) = 1 := Units.ext (by
        rw [map_pow, Units.val_pow_eq_pow_val, coe_charSlopeHom,
          ← charLinearPoly_coeff h1lt hB.1 τ.2]; exact hm1)
      have hτm : τ ^ m = 1 := (injective_iff_map_eq_one _).mp (charSlopeHom_injective hB.1) _ hunit
      exact absurd (orderOf_le_of_pow_eq_one hm0 hτm) (not_le_of_gt (hord_τ ▸ hmlt))
    let c₀ := L.const / (1 - L.coeff)
    have hc₀ : L.eval c₀ = c₀ := by
      simp only [LinearPoly.eval_def, c₀]
      field_simp [sub_ne_zero.mpr (hprim.ne_one (by omega)).symm]; ring
    let orb : k → Set k := fun a ↦ Set.range (fun j : Fin r ↦ (L ^ j.1).eval a)
    have horb_mem_B : ∀ {a : k}, a ∈ B \ {c₀} → orb a ⊆ B \ {c₀} := by
      rintro a ⟨haB, hac⟩ y ⟨j, hj⟩; dsimp only at hj; subst hj
      refine ⟨by have hmem := ((τ.1 ^ j.1) ⟨a, haB⟩).2; rwa [hL_pow j.1 ⟨a, haB⟩] at hmem,
        fun heq ↦ ?_⟩
      have hsub := linearPoly_pow_eval_sub_fixedPoint hc₀ j.1 a
      rw [show (L ^ j.1).eval a = c₀ from heq, sub_self] at hsub
      exact (mul_ne_zero (pow_ne_zero j.1 L.coeff_ne_zero)
        (sub_ne_zero.mpr fun h ↦ hac h)) hsub.symm
    have horb_eq_or_disj : ∀ a₁ a₂ : k, orb a₁ = orb a₂ ∨ Disjoint (orb a₁) (orb a₂) :=
      fun a₁ a₂ ↦ by
        by_cases hnd : Disjoint (orb a₁) (orb a₂)
        · exact Or.inr hnd
        · left
          obtain ⟨_, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩ := Set.not_disjoint_iff.mp hnd; dsimp only at hi hj
          have hij : (L ^ j.1).eval a₂ = (L ^ i.1).eval a₁ := hj.trans hi.symm
          have hpow_mod : ∀ (m : ℕ) (x : k), (L ^ m).eval x = (L ^ (m % r)).eval x := fun m x ↦ by
            conv_lhs => rw [← Nat.div_add_mod m r, pow_add, pow_mul, hLr, one_pow, one_mul]
          have ha₁ : a₁ = (L ^ ((r - i.1 + j.1) % r)).eval a₂ := by
            rw [← hpow_mod (r - i.1 + j.1) a₂, pow_add, LinearPoly.eval_mul, hij,
              ← LinearPoly.eval_mul, ← pow_add, Nat.sub_add_cancel (by omega : i.1 ≤ r), hLr,
              LinearPoly.eval_one]
          have ha₂ : a₂ = (L ^ ((r - j.1 + i.1) % r)).eval a₁ := by
            rw [← hpow_mod (r - j.1 + i.1) a₁, pow_add, LinearPoly.eval_mul, ← hij,
              ← LinearPoly.eval_mul, ← pow_add, Nat.sub_add_cancel (by omega : j.1 ≤ r), hLr,
              LinearPoly.eval_one]
          ext z; simp only [orb, Set.mem_range]
          refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨(m.1 + ((r - i.1 + j.1) % r)) % r, Nat.mod_lt _ (by omega)⟩, ?_⟩,
            fun ⟨m, hm⟩ ↦ ⟨⟨(m.1 + ((r - j.1 + i.1) % r)) % r, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
          · dsimp only at hm ⊢; rw [← hpow_mod, pow_add, LinearPoly.eval_mul, ← ha₁, hm]
          · dsimp only at hm ⊢; rw [← hpow_mod, pow_add, LinearPoly.eval_mul, ← ha₂, hm]
    classical
    have hBdiff : (B \ {c₀}).Finite := hB.1.sdiff
    let S : Finset (Set k) := hBdiff.toFinset.image orb
    let s := S.card
    let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let C : Fin s → Set k := fun h ↦ (eS h).1
    have hC_prop : ∀ h : Fin s, IsRegularGon r (C h) ∧ setBarycenter (C h) = c₀ ∧
        C h ⊆ B \ {c₀} ∧ (C h).ncard = r := fun h ↦ by
      obtain ⟨a, ha_fin, ha_eq⟩ := Finset.mem_image.mp (eS h).2
      have ha : a ∈ B \ {c₀} := hBdiff.mem_toFinset.mp ha_fin
      obtain ⟨hstar, hbar⟩ := isRegularStarGon_and_barycenter_of_fixedPoint hr2 hprim hc₀ ha.2
      change IsRegularGon r (C h) ∧ setBarycenter (C h) = c₀ ∧ C h ⊆ B \ {c₀} ∧ (C h).ncard = r
      rw [show C h = orb a from ha_eq.symm]
      exact ⟨⟨_, hstar, rfl⟩, hbar, horb_mem_B ha,
        by simpa [orb] using Set.ncard_range_of_injective hstar.2.1⟩
    have hdisj : Pairwise (fun h₁ h₂ ↦ Disjoint (C h₁) (C h₂)) := fun h₁ h₂ hne ↦ by
      obtain ⟨a₁, _, ha₁_eq⟩ := Finset.mem_image.mp (eS h₁).2
      obtain ⟨a₂, _, ha₂_eq⟩ := Finset.mem_image.mp (eS h₂).2
      rcases horb_eq_or_disj a₁ a₂ with heq | hd
      · exact False.elim (hne (eS.injective (Subtype.ext (ha₁_eq.symm.trans (heq.trans ha₂_eq)))))
      · simpa [C, ← ha₁_eq, ← ha₂_eq] using hd
    have hunion : (⋃ h : Fin s, C h) = B \ {c₀} := by
      refine Subset.antisymm (Set.iUnion_subset fun h ↦ (hC_prop h).2.2.1) fun x hx ↦ ?_
      have hxS : orb x ∈ S := Finset.mem_image_of_mem orb (hBdiff.mem_toFinset.mpr hx)
      refine Set.mem_iUnion.mpr ⟨eS.symm ⟨orb x, hxS⟩, ?_⟩
      change x ∈ (eS (eS.symm ⟨orb x, hxS⟩)).1
      rw [Equiv.apply_symm_apply]; exact ⟨⟨0, by omega⟩, by simp⟩
    have hcard_diff : (B \ {c₀}).ncard = s * r := by
      let fc : Fin s → Finset k := fun h ↦ (hBdiff.subset (hC_prop h).2.2.1).toFinset
      have hbiu : Finset.univ.biUnion fc = hBdiff.toFinset := by ext x; simp [fc, ← hunion]
      have hfc_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint fc :=
        fun h₁ _ h₂ _ hne ↦ by
          change Disjoint (fc h₁) (fc h₂); rw [Finset.disjoint_left]
          exact fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp (hdisj hne)
            (((hBdiff.subset (hC_prop h₁).2.2.1).mem_toFinset).mp hx₁)
            (((hBdiff.subset (hC_prop h₂).2.2.1).mem_toFinset).mp hx₂)
      have hfc_card : ∀ h : Fin s, (fc h).card = r := fun h ↦ by
        rw [← Set.ncard_eq_toFinset_card (C h) (hBdiff.subset (hC_prop h).2.2.1)]
        exact (hC_prop h).2.2.2
      rw [Set.ncard_eq_toFinset_card _ hBdiff, ← hbiu, Finset.card_biUnion hfc_disj]
      simp [hfc_card]
    refine ⟨hr2, s, c₀, C, fun h ↦ ⟨(hC_prop h).1, (hC_prop h).2.1⟩, hdisj, ?_⟩
    by_cases hcB : c₀ ∈ B
    · right
      have hBu : B = (B \ {c₀}) ∪ {c₀} := (Set.sdiff_union_of_subset
        (Set.singleton_subset_iff.mpr hcB)).symm
      have hnc : n = s * r + 1 := by
        have h := Set.ncard_sdiff_singleton_of_mem hcB; rw [hcard_diff, hB.2] at h; omega
      exact ⟨hnc.symm, by rwa [hunion], fun h hcC ↦ ((hC_prop h).2.2.1 hcC).2 rfl⟩
    · left
      have hdiff_eq : B \ {c₀} = B := Set.sdiff_singleton_eq_self hcB
      rw [hdiff_eq, hB.2] at hcard_diff
      exact ⟨hcard_diff.symm, by rw [hunion, hdiff_eq]⟩

/-- Preimage decomposition $(\theta' \circ \theta)^{-1}(\mathcal{E}_n) = \bigcup_{r \in I} E_r$
(line 1102). -/
theorem preimage_thetaCompMap_exceptionalClasses {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    thetaCompMap k n ⁻¹' ExceptionalClasses k n = ⋃ r ∈ gonDivisors n, GonTupleSet k n r := by
  ext b
  have hB : Set.range b.1 ∈ FinSubsetSet k n := (thetaMap k n b).2
  have hmk : thetaCompMap k n b ∈ ExceptionalClasses k n ↔ IsExceptionalSet n (Set.range b.1) :=
    isExceptionalClass_mk hB
  rw [Set.mem_preimage, hmk, isExceptionalSet_iff_union_regularGon hn hB]
  simp only [Set.mem_iUnion, mem_gonTupleSet_iff]
  refine ⟨fun ⟨r, s, c, C, hr2, hC, hdisj, hcases⟩ ↦ ?_,
    fun ⟨r, _, hr2, s, c, C, hC, hdisj, hcases⟩ ↦ ⟨r, s, c, C, hr2, hC, hdisj, hcases⟩⟩
  have hdvd : r ∣ n ∨ r ∣ n - 1 := hcases.elim
    (fun ⟨hsr, _⟩ ↦ Or.inl ⟨s, by rw [← hsr, mul_comm]⟩)
    (fun ⟨hsr, _⟩ ↦ Or.inr ⟨s, by rw [mul_comm] at hsr; omega⟩)
  exact ⟨r, ⟨hr2, hdvd⟩, hr2, s, c, C, hC, hdisj, hcases⟩

/-- Preimage decomposition $(\theta' \circ \theta)^{-1}(\mathcal{E}_n^*) = \bigcup_{r \in I^*} E_r$
(line 1103). -/
theorem preimage_thetaCompMap_evenExceptionalClasses {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    thetaCompMap k n ⁻¹' EvenExceptionalClasses k n =
      ⋃ r ∈ evenGonDivisors n, GonTupleSet k n r := by
  ext b
  have hB : Set.range b.1 ∈ FinSubsetSet k n := (thetaMap k n b).2
  have hmk : thetaCompMap k n b ∈ EvenExceptionalClasses k n ↔
      IsEvenExceptionalSet n (Set.range b.1) := isEvenExceptionalClass_mk hB
  rw [Set.mem_preimage, hmk, isEvenExceptionalSet_iff]
  simp only [Set.mem_iUnion, mem_evenGonDivisors_iff]
  refine ⟨fun ⟨_, heven⟩ ↦ ⟨2, ⟨mem_gonDivisors_two n, even_two⟩,
      (mem_gonTupleSet_iff_dvd_card_charPermGroup hn (mem_gonDivisors_two n) b).mpr
        (even_iff_two_dvd.mp heven)⟩,
    fun ⟨r, ⟨hrI, heven⟩, hb⟩ ↦ ?_⟩
  have hdvd := (mem_gonTupleSet_iff_dvd_card_charPermGroup hn hrI b).mp hb
  have hex : b ∈ thetaCompMap k n ⁻¹' ExceptionalClasses k n := by
    rw [preimage_thetaCompMap_exceptionalClasses hn]; exact Set.mem_biUnion hrI hb
  have hmk_ex : thetaCompMap k n b ∈ ExceptionalClasses k n ↔ IsExceptionalSet n (Set.range b.1) :=
    isExceptionalClass_mk hB
  rw [Set.mem_preimage, hmk_ex] at hex
  exact ⟨hex, even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven).trans hdvd)⟩

/-- Linear parameterization $\psi_\varepsilon : k^{s+1} \to k^n$ of concentric regular star
$r$-gons (`\eqref{291020221132}` and line 1148), taking starting vertices $p_0, \dots, p_{s-1}$
plus second vertex $p_s$ of the $0$-th star $r$-gon. -/
def gonParamLinearMap {k : Type*} [Field k] (n s r : ℕ) (ε : k) :
    (Fin (s + 1) → k) →ₗ[k] (Fin n → k) where
  toFun p h :=
    if hh : h.1 < s * r then
      ε ^ (h.1 % r) * p ⟨h.1 / r, Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul
        (Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hh)).mpr hh)⟩ +
        (∑ l ∈ Finset.range (h.1 % r), ε ^ l) *
          (p ⟨s, Nat.lt_succ_self s⟩ - ε * p ⟨0, Nat.succ_pos s⟩)
    else
      (p ⟨s, Nat.lt_succ_self s⟩ - ε * p ⟨0, Nat.succ_pos s⟩) / (1 - ε)
  map_add' p₁ p₂ := funext fun h ↦ by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c p := funext fun h ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Open parameter locus $D(g_\varepsilon) = \psi_\varepsilon^{-1}(D(f_n)) \subseteq k^{s+1}$
(lines 1129–1135). -/
def GonParamOpenSet {k : Type*} [Field k] (n s r : ℕ) (ε : k) :
    Set (Fin (s + 1) → k) :=
  gonParamLinearMap n s r ε ⁻¹' DistinctTupleSet k n

theorem gonParamOpenSet_def {k : Type*} [Field k] (n s r : ℕ) (ε : k) :
    GonParamOpenSet n s r ε = gonParamLinearMap n s r ε ⁻¹' DistinctTupleSet k n := rfl

private def gonParamLeftInv {k : Type*} [Field k] {n s r : ℕ} (hr : 2 ≤ r)
    (hs0 : 0 < s) (hsr : s * r ≤ n) : (Fin n → k) →ₗ[k] (Fin (s + 1) → k) where
  toFun x i :=
    if hi : i.1 < s then
      x ⟨i.1 * r, (Nat.mul_lt_mul_of_pos_right hi (by omega)).trans_le hsr⟩
    else
      x ⟨1, by have : 1 * 2 ≤ s * r := Nat.mul_le_mul hs0 hr; omega⟩
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl

private lemma gonParamLeftInv_comp_gonParamLinearMap {k : Type*} [Field k] {n s r : ℕ}
    (hr : 2 ≤ r) (hs0 : 0 < s) (hsr : s * r ≤ n) (ε : k) (p : Fin (s + 1) → k) :
    gonParamLeftInv hr hs0 hsr (gonParamLinearMap n s r ε p) = p := by
  ext i
  change (if hi : i.1 < s then
    gonParamLinearMap n s r ε p ⟨i.1 * r, _⟩ else gonParamLinearMap n s r ε p ⟨1, _⟩) = p i
  split_ifs with hi
  · have hlt : i.1 * r < s * r := Nat.mul_lt_mul_of_pos_right hi (by omega)
    have hdiv : i.1 * r / r = i.1 := Nat.mul_div_cancel i.1 (by omega)
    have hmod : i.1 * r % r = 0 := Nat.mul_mod_left i.1 r
    simp only [gonParamLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte, hmod,
      pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
    exact congrArg p (Fin.ext hdiv)
  · have his : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by have := i.2; dsimp only; omega)
    have hlt1 : 1 < s * r := by have : 1 * 2 ≤ s * r := Nat.mul_le_mul hs0 hr; omega
    have hdiv1 : 1 / r = 0 := Nat.div_eq_of_lt hr
    have hmod1 : 1 % r = 1 := Nat.mod_eq_of_lt hr
    simp only [gonParamLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hlt1, ↓reduceDIte, hmod1,
      pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
    rw [show (⟨1 / r, _⟩ : Fin (s + 1)) = ⟨0, Nat.succ_pos s⟩ from Fin.ext hdiv1, his]; ring

private lemma linearPoly_pow_eval_formula {k : Type*} [Field k] {ε d : k} (hε0 : ε ≠ 0)
    (j : ℕ) (a : k) :
    ((⟨ε, d, hε0⟩ : LinearPoly k) ^ j).eval a =
      ε ^ j * a + (∑ l ∈ Finset.range j, ε ^ l) * d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', LinearPoly.eval_mul, ih]; simp only [LinearPoly.eval_def]
    have hsum : ∑ l ∈ Finset.range (j + 1), ε ^ l = ε * (∑ l ∈ Finset.range j, ε ^ l) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun l _ ↦ pow_succ' ε l)
    rw [hsum]; ring

private def gonIdx {n s r : ℕ} (hsr : s * r ≤ n) (u : Fin s) (j : Fin r) : Fin n :=
  ⟨u.1 * r + j.1, by
    have : u.1 * r + r ≤ s * r := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt u.2)
    omega⟩

private lemma gonIdx_div_mod {n s r : ℕ} (hsr : s * r ≤ n) {h : Fin n} (hlt : h.1 < s * r)
    (hr : 0 < r) :
    gonIdx hsr ⟨h.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr hlt⟩ ⟨h.1 % r, Nat.mod_lt _ hr⟩ = h :=
  Fin.ext (by dsimp only [gonIdx]; rw [mul_comm, Nat.div_add_mod])

private lemma gonIdx_val_div {n s r : ℕ} (hsr : s * r ≤ n) (u : Fin s) (j : Fin r) :
    (gonIdx hsr u j).1 / r = u.1 := by
  dsimp only [gonIdx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ j.pos, Nat.div_eq_of_lt j.2, zero_add]

private lemma gonIdx_inj {n s r : ℕ} (hsr : s * r ≤ n) {u₁ u₂ : Fin s} {j₁ j₂ : Fin r}
    (heq : gonIdx hsr u₁ j₁ = gonIdx hsr u₂ j₂) : u₁ = u₂ ∧ j₁ = j₂ := by
  obtain rfl : u₁ = u₂ := Fin.ext (by
    rw [← gonIdx_val_div hsr u₁ j₁, heq, gonIdx_val_div hsr u₂ j₂])
  have hv := congrArg Fin.val heq; dsimp only [gonIdx] at hv
  exact ⟨rfl, Fin.ext (by omega)⟩

private lemma gonParamLinearMap_gonIdx {k : Type*} [Field k] {n s r : ℕ}
    (hsr : s * r ≤ n) {ε : k} (hε0 : ε ≠ 0) (p : Fin (s + 1) → k) (u : Fin s) (j : Fin r) :
    gonParamLinearMap n s r ε p (gonIdx hsr u j) =
      ((⟨ε, p ⟨s, Nat.lt_succ_self s⟩ - ε * p ⟨0, Nat.succ_pos s⟩, hε0⟩ : LinearPoly k) ^ j.1).eval
        (p ⟨u.1, Nat.lt_succ_of_lt u.2⟩) := by
  have hlt : (gonIdx hsr u j).1 < s * r := by
    dsimp only [gonIdx]
    have : u.1 * r + r ≤ s * r := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt u.2)
    omega
  have hmod : (gonIdx hsr u j).1 % r = j.1 := by
    dsimp only [gonIdx]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  rw [linearPoly_pow_eval_formula hε0]
  simp only [gonParamLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte, hmod]
  rw [show (⟨(gonIdx hsr u j).1 / r, _⟩ : Fin (s + 1)) = ⟨u.1, Nat.lt_succ_of_lt u.2⟩ from
    Fin.ext (gonIdx_val_div hsr u j)]

private lemma mem_gonTupleSet_of_mem_gonParamOpenSet {k : Type*} [Field k] [CharZero k]
    {n s r : ℕ} (hr : 2 ≤ r) {ε : k} (hε : IsPrimitiveRoot ε r)
    (hs : n = s * r ∨ n = s * r + 1) (hsr : s * r ≤ n) {p : Fin (s + 1) → k}
    (hp : gonParamLinearMap n s r ε p ∈ DistinctTupleSet k n) :
    DistinctTuple.mk (gonParamLinearMap n s r ε p) hp ∈ GonTupleSet k n r := by
  let x := gonParamLinearMap n s r ε p
  have hx_inj : Function.Injective x := DistinctTupleSet.mem_iff_injective.mp hp
  have hε0 : ε ≠ 0 := hε.ne_zero (by omega)
  let d := p ⟨s, Nat.lt_succ_self s⟩ - ε * p ⟨0, Nat.succ_pos s⟩
  let L : LinearPoly k := ⟨ε, d, hε0⟩
  let c := d / (1 - ε)
  have hc_fix : L.eval c = c := by
    simp only [LinearPoly.eval_def, L, c]
    field_simp [sub_ne_zero.mpr (hε.ne_one (by omega)).symm]; ring
  let C : Fin s → Set k := fun u ↦ Set.range (fun j : Fin r ↦ x (gonIdx hsr u j))
  have hC : ∀ u : Fin s, IsRegularGon r (C u) ∧ setBarycenter (C u) = c := fun u ↦ by
    have hpu_ne : p ⟨u.1, Nat.lt_succ_of_lt u.2⟩ ≠ c := fun heq ↦ by
      have h0 : x (gonIdx hsr u ⟨0, by omega⟩) = c := by
        dsimp only [x]; rw [gonParamLinearMap_gonIdx hsr hε0 p u ⟨0, by omega⟩, heq, pow_zero,
          LinearPoly.eval_one]
      have h1 : x (gonIdx hsr u ⟨1, hr⟩) = c := by
        dsimp only [x]; rw [gonParamLinearMap_gonIdx hsr hε0 p u ⟨1, hr⟩, heq, pow_one, hc_fix]
      exact Nat.zero_ne_one (congrArg Fin.val (gonIdx_inj hsr (hx_inj (h0.trans h1.symm))).2)
    obtain ⟨hstar, hbar⟩ := isRegularStarGon_and_barycenter_of_fixedPoint hr hε hc_fix hpu_ne
    have hfn_eq : (fun j : Fin r ↦ x (gonIdx hsr u j)) =
        fun j : Fin r ↦ (L ^ j.1).eval (p ⟨u.1, Nat.lt_succ_of_lt u.2⟩) :=
      funext fun j ↦ gonParamLinearMap_gonIdx hsr hε0 p u j
    exact ⟨⟨_, hfn_eq.symm ▸ hstar, rfl⟩, by simpa [C, hfn_eq] using hbar⟩
  have hdisj : Pairwise (fun u₁ u₂ ↦ Disjoint (C u₁) (C u₂)) := fun u₁ u₂ hne ↦ by
    change Disjoint (C u₁) (C u₂); rw [Set.disjoint_left]
    rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩; exact hne (gonIdx_inj hsr (hx_inj hj.symm)).1
  refine ⟨hr, s, c, C, hC, hdisj, ?_⟩
  rcases hs with hsr_eq | hsr_eq
  · left; refine ⟨hsr_eq.symm, ?_⟩
    rw [DistinctTuple.val_mk]; ext y; simp only [Set.mem_range, Set.mem_iUnion, C]
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨u, j, hj⟩ ↦ ⟨gonIdx hsr u j, hj⟩⟩
    have hlt : h.1 < s * r := by have := h.2; omega
    exact ⟨_, _, gonIdx_div_mod hsr hlt (by omega) ▸ hh⟩
  · right
    have hx_last : x ⟨s * r, by omega⟩ = c := by simp [x, gonParamLinearMap, c, d]
    refine ⟨hsr_eq.symm, ?_, fun u ⟨j, hj⟩ ↦ ?_⟩
    · rw [DistinctTuple.val_mk]; ext y
      simp only [Set.mem_range, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, C]
      refine ⟨fun ⟨h, hh⟩ ↦ ?_, ?_⟩
      · by_cases hlt : h.1 < s * r
        · exact Or.inl ⟨_, _, gonIdx_div_mod hsr hlt (by omega) ▸ hh⟩
        · have hh_eq : h = ⟨s * r, by omega⟩ := Fin.ext (by have := h.2; dsimp only; omega)
          change x h = y at hh; exact Or.inr (by rw [← hh, hh_eq, hx_last])
      · rintro (⟨u, j, rfl⟩ | rfl)
        · exact ⟨gonIdx hsr u j, rfl⟩
        · exact ⟨⟨s * r, by omega⟩, hx_last⟩
    · have hv := congrArg Fin.val (hx_inj (hj.trans hx_last.symm)); dsimp only [gonIdx] at hv
      have : u.1 * r + r ≤ s * r := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt u.2)
      omega

private lemma exists_gonParamLinearMap_of_mem_gonTupleSet {k : Type*} [Field k] [CharZero k]
    {n s r : ℕ} (hn : 3 ≤ n) (hs : n = s * r ∨ n = s * r + 1) (hsr : s * r ≤ n)
    {b : DistinctTuple k n} (hb : b ∈ GonTupleSet k n r) :
    ∃ (ε : k) (σ : Equiv.Perm (Fin n)) (p : Fin (s + 1) → k),
      IsPrimitiveRoot ε r ∧ (σ⁻¹ • b).1 = gonParamLinearMap n s r ε p := by
  obtain ⟨s', c, C, L₀, hr2, hs'0, hprim₀, hfix₀, hL₀_c, _, _, hC, _, hcases⟩ :=
    exists_common_linearPoly_of_mem_gonTupleSet hn hb
  have hdiv_eq : ∀ t, n = t * r ∨ n = t * r + 1 → n / r = t := fun t ht ↦ ht.elim
    (fun h ↦ by rw [h, Nat.mul_div_cancel _ (by omega)])
    (fun h ↦ by
      rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr2, zero_add])
  obtain rfl : s' = s := (hdiv_eq s' (hcases.imp (·.1.symm) (·.1.symm))).symm.trans (hdiv_eq s hs)
  have ha_ex : ∀ u : Fin s', ∃ a ∈ C u, a ≠ c := fun u ↦ by
    obtain ⟨z, hz, hrng⟩ := (hC u).2.1
    by_cases h0 : z ⟨0, by omega⟩ = c
    · exact ⟨z ⟨1, hr2⟩, hrng ▸ Set.mem_range_self _,
        fun h1 ↦ Nat.one_ne_zero (congrArg Fin.val (hz.2.1 (h1.trans h0.symm)))⟩
    · exact ⟨z ⟨0, by omega⟩, hrng ▸ Set.mem_range_self _, h0⟩
  choose a ha_mem ha_ne using ha_ex
  have hC_orb : ∀ u : Fin s', Set.range (fun j : Fin r ↦ (L₀ ^ j.1).eval (a u)) = C u := fun u ↦ by
    obtain ⟨z, hz, hrng⟩ := (hC u).2.1
    obtain ⟨hstar, _⟩ := isRegularStarGon_and_barycenter_of_fixedPoint hr2 hprim₀ hL₀_c (ha_ne u)
    have hsub : Set.range (fun j : Fin r ↦ (L₀ ^ j.1).eval (a u)) ⊆ C u := by
      rintro _ ⟨j, rfl⟩
      have hpow_C : ∀ m : ℕ, (L₀ ^ m).eval (a u) ∈ C u := fun m ↦ by
        induction m with
        | zero => simpa using ha_mem u
        | succ m ih =>
          rw [pow_succ', LinearPoly.eval_mul, ← (hC u).1, LinearPoly.smul_set_def]
          exact ⟨_, ih, rfl⟩
      exact hpow_C j.1
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (hrng ▸ Set.finite_range z)
    rw [Set.ncard_range_of_injective hstar.2.1, ← hrng, Set.ncard_range_of_injective hz.2.1]
  let p : Fin (s' + 1) → k :=
    fun i ↦ if hi : i.1 < s' then a ⟨i.1, hi⟩ else L₀.eval (a ⟨0, hs'0⟩)
  have hd_eq : p ⟨s', Nat.lt_succ_self s'⟩ - L₀.coeff * p ⟨0, Nat.succ_pos s'⟩ = L₀.const := by
    simp [p, hs'0, LinearPoly.eval_def]
  have hL_eq : (⟨L₀.coeff, p ⟨s', Nat.lt_succ_self s'⟩ - L₀.coeff * p ⟨0, Nat.succ_pos s'⟩,
      L₀.coeff_ne_zero⟩ : LinearPoly k) = L₀ := LinearPoly.ext rfl hd_eq
  let x := gonParamLinearMap n s' r L₀.coeff p
  have hx_idx : ∀ (u : Fin s') (j : Fin r), x (gonIdx hsr u j) = (L₀ ^ j.1).eval (a u) :=
    fun u j ↦ by
      dsimp only [x]; rw [gonParamLinearMap_gonIdx hsr L₀.coeff_ne_zero p u j, hL_eq]; simp [p, u.2]
  have hrng_x : Set.range x = Set.range b.1 := by
    rcases hcases with ⟨hsr_eq, hBu⟩ | ⟨hsr_eq, hBu, _⟩
    · rw [hBu]; ext y; simp only [Set.mem_range, Set.mem_iUnion, ← hC_orb]
      refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨u, j, hj⟩ ↦ ⟨gonIdx hsr u j, (hx_idx u j).trans hj⟩⟩
      have hlt : h.1 < s' * r := by have := h.2; omega
      exact ⟨_, _, (hx_idx _ _).symm.trans (gonIdx_div_mod hsr hlt (by omega) ▸ hh)⟩
    · rw [hBu]; ext y
      have hx_last : x ⟨s' * r, by omega⟩ = c := by
        simp only [x, gonParamLinearMap, LinearMap.coe_mk, AddHom.coe_mk, lt_irrefl, ↓reduceDIte,
          hd_eq, hfix₀]
      simp only [Set.mem_range, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, ← hC_orb]
      refine ⟨fun ⟨h, hh⟩ ↦ ?_, ?_⟩
      · by_cases hlt : h.1 < s' * r
        · exact Or.inl ⟨_, _, (hx_idx _ _).symm.trans (gonIdx_div_mod hsr hlt (by omega) ▸ hh)⟩
        · have hh_eq : h = ⟨s' * r, by omega⟩ := Fin.ext (by have := h.2; dsimp only; omega)
          exact Or.inr (by rw [← hh, hh_eq, hx_last])
      · rintro (⟨u, j, hj⟩ | rfl)
        · exact ⟨gonIdx hsr u j, (hx_idx u j).trans hj⟩
        · exact ⟨⟨s' * r, by omega⟩, hx_last⟩
  have hx_inj : Function.Injective x :=
    injective_of_range_eq_finSubsetSet (thetaMap k n b).2 hrng_x
  let b' : DistinctTuple k n := DistinctTuple.mk x (DistinctTupleSet.mem_iff_injective.mpr hx_inj)
  obtain ⟨σ, hσ⟩ := (thetaMap_eq_iff_exists_smul (a := b') (b := b)).mp (Subtype.ext hrng_x)
  exact ⟨L₀.coeff, σ, p, hprim₀, congrArg Subtype.val (by rw [hσ, inv_smul_smul] : σ⁻¹ • b = b')⟩

private lemma gonParamOpenSet_nonempty {k : Type*} [Field k] [CharZero k] {n s r : ℕ}
    (hr : 2 ≤ r) (hs0 : 0 < s) {ε : k} (hε : IsPrimitiveRoot ε r)
    (hs : n = s * r ∨ n = s * r + 1) :
    (Set.range (gonParamLinearMap n s r ε) ∩ DistinctTupleSet k n).Nonempty := by
  let p₀ : Fin (s + 1) → k := fun i ↦ if i.1 < s then ((i.1 + 1 : ℕ) : k) else ε
  refine ⟨gonParamLinearMap n s r ε p₀, ⟨p₀, rfl⟩, DistinctTupleSet.mem_iff_injective.mpr ?_⟩
  have hε0 : ε ≠ 0 := hε.ne_zero (by omega)
  have hd0 : p₀ ⟨s, Nat.lt_succ_self s⟩ - ε * p₀ ⟨0, Nat.succ_pos s⟩ = 0 := by simp [p₀, hs0]
  have hx_lt : ∀ (h : Fin n) (hh : h.1 < s * r),
      gonParamLinearMap n s r ε p₀ h = ((h.1 / r + 1 : ℕ) : k) * ε ^ (h.1 % r) := fun h hh ↦ by
    have hu : h.1 / r < s := (Nat.div_lt_iff_lt_mul (by omega)).mpr hh
    simp only [gonParamLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hh, ↓reduceDIte, hd0, mul_zero,
      add_zero, p₀, hu, ↓reduceIte]; ring
  have hx_ge : ∀ (h : Fin n), ¬(h.1 < s * r) → gonParamLinearMap n s r ε p₀ h = 0 := fun h hh ↦ by
    simp only [gonParamLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hh, ↓reduceDIte, hd0, zero_div]
  have hx_lt_ne_zero : ∀ (h : Fin n) (hh : h.1 < s * r),
      gonParamLinearMap n s r ε p₀ h ≠ 0 := fun h hh ↦ by
    rw [hx_lt h hh]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (pow_ne_zero _ hε0)
  have hpow_inj : ∀ {a b : ℕ}, b < r → a ≤ b → ε ^ a = ε ^ b → a = b := fun {a b} hb hle hp ↦ by
    by_cases hab : a = b
    · exact hab
    · have hd : ε ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a hε0)
        (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hp])
      have hge := Nat.le_of_dvd (by omega) (((IsPrimitiveRoot.iff_def ε r).mp hε).2 _ hd)
      omega
  intro h₁ h₂ heq
  by_cases hh₁ : h₁.1 < s * r <;> by_cases hh₂ : h₂.1 < s * r
  · rw [hx_lt h₁ hh₁, hx_lt h₂ hh₂] at heq
    have hpow := congrArg (· ^ r) heq
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (h₁.1 % r) r, mul_comm (h₂.1 % r) r,
      pow_mul, pow_mul, hε.pow_eq_one, one_pow, one_pow, mul_one, mul_one,
      ← Nat.cast_pow, ← Nat.cast_pow] at hpow
    have hdiv_eq : h₁.1 / r = h₂.1 / r := by
      have hp := Nat.pow_left_injective (by omega : r ≠ 0) (Nat.cast_injective hpow); omega
    have hpow_ε : ε ^ (h₁.1 % r) = ε ^ (h₂.1 % r) := by
      rw [hdiv_eq] at heq
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) heq
    have hmod_eq : h₁.1 % r = h₂.1 % r :=
      (le_total (h₁.1 % r) (h₂.1 % r)).elim
        (fun hle ↦ hpow_inj (Nat.mod_lt _ (by omega)) hle hpow_ε)
        (fun hle ↦ (hpow_inj (Nat.mod_lt _ (by omega)) hle hpow_ε.symm).symm)
    exact Fin.ext (by rw [← Nat.div_add_mod h₁.1 r, ← Nat.div_add_mod h₂.1 r, hdiv_eq, hmod_eq])
  · rw [hx_ge h₂ hh₂] at heq; exact absurd heq (hx_lt_ne_zero h₁ hh₁)
  · rw [hx_ge h₁ hh₁] at heq; exact absurd heq.symm (hx_lt_ne_zero h₂ hh₂)
  · have := h₁.2; have := h₂.2; rcases hs with hsr_eq | hsr_eq <;> exact Fin.ext (by omega)

private lemma finite_isPrimitiveRoot (k : Type*) [Field k] {r : ℕ} (hr : 2 ≤ r) :
    {ε : k | IsPrimitiveRoot ε r}.Finite := by
  have hP0 : (Polynomial.X ^ r - 1 : Polynomial k) ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < r) (1 : k)
  exact (Polynomial.finite_setOfPred_isRoot hP0).subset fun ε hε ↦ by
    simp [Polynomial.IsRoot.def, hε.pow_eq_one]

private lemma continuous_linearMap_zariski {k : Type*} [Field k] {m n : ℕ}
    (f : (Fin m → k) →ₗ[k] (Fin n → k)) :
    @Continuous (Fin m → k) (Fin n → k)
      (affineZariskiTopology k (Fin m)) (affineZariskiTopology k (Fin n)) f := by
  let p : Fin n → MvPolynomial (Fin m) k :=
    fun j ↦ ∑ i : Fin m, MvPolynomial.C (f (Pi.single i 1) j) * MvPolynomial.X i
  have heq : (f : (Fin m → k) → (Fin n → k)) = fun u j ↦ MvPolynomial.aeval u (p j) := by
    ext u j
    have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : k) := by ext r; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    simp [p, map_sum, Finset.sum_apply, mul_comm]
  rw [heq]; exact continuous_polynomialMap_affineZariski p

private lemma topologicalKrullDim_range_inter_open_eq {k : Type*} [Field k] [IsAlgClosed k]
    {m n : ℕ} (f : (Fin m → k) →ₗ[k] (Fin n → k)) (g : (Fin n → k) →ₗ[k] (Fin m → k))
    (hgf : ∀ u, g (f u) = u) {U : Set (Fin n → k)}
    (hU : @IsOpen (Fin n → k) (affineZariskiTopology k (Fin n)) U)
    (hne : (Set.range f ∩ U).Nonempty) :
    @topologicalKrullDim {x : Fin n → k // x ∈ Set.range f ∩ U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin n))) =
      ((m : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hf_cont : Continuous f := continuous_linearMap_zariski f
  obtain ⟨_, ⟨⟨u₀, rfl⟩, hu₀⟩⟩ := hne
  have hto : ∀ u : {u : Fin m → k // u ∈ f ⁻¹' U}, f u.1 ∈ Set.range f ∩ U :=
    fun u ↦ ⟨⟨u.1, rfl⟩, u.2⟩
  have hinv : ∀ x : {x : Fin n → k // x ∈ Set.range f ∩ U}, g x.1 ∈ f ⁻¹' U := fun x ↦ by
    obtain ⟨u, hu⟩ := x.2.1; change f (g x.1) ∈ U; rw [← hu, hgf u]; exact hu ▸ x.2.2
  let e : {u : Fin m → k // u ∈ f ⁻¹' U} ≃ₜ {x : Fin n → k // x ∈ Set.range f ∩ U} :=
    ⟨⟨fun u ↦ ⟨f u.1, hto u⟩, fun x ↦ ⟨g x.1, hinv x⟩, fun u ↦ Subtype.ext (hgf u.1),
      fun x ↦ Subtype.ext (by obtain ⟨u, hu⟩ := x.2.1; change f (g x.1) = x.1; rw [← hu, hgf u])⟩,
      Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) hto,
      Continuous.subtype_mk ((continuous_linearMap_zariski g).comp continuous_subtype_val) hinv⟩
  rw [← e.isHomeomorph.topologicalKrullDim_eq,
    AlgebraicGeometry.topologicalKrullDim_of_isOpen_nonempty (hU.preimage hf_cont) ⟨u₀, hu₀⟩,
    Nat.card_fin]

private def homeomorphSmulDistinctTuple {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : DistinctTuple k n ≃ₜ DistinctTuple k n := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hcont : ∀ τ : Equiv.Perm (Fin n), Continuous (fun b : DistinctTuple k n ↦ τ • b) :=
    fun τ ↦ Continuous.subtype_mk
      ((continuous_precomp_affineZariski τ.symm).comp
        (continuous_subtype_val : Continuous (fun b : DistinctTuple k n ↦ b.1)))
      (fun b : DistinctTuple k n ↦
        DistinctTupleSet.mem_iff_injective.mpr (b.injective.comp τ.symm.injective))
  exact ⟨⟨fun b ↦ σ • b, fun b ↦ σ⁻¹ • b, inv_smul_smul σ, smul_inv_smul σ⟩, hcont σ, hcont σ⁻¹⟩

private def gonParamPiece {k : Type*} [Field k] (n s r : ℕ)
    (q : {ε : k // IsPrimitiveRoot ε r} × Equiv.Perm (Fin n)) : Set (DistinctTuple k n) :=
  (homeomorphSmulDistinctTuple q.2⁻¹) ⁻¹'
    (Subtype.val ⁻¹' Set.range (gonParamLinearMap n s r q.1.1))

private lemma isClosed_gonParamPiece {k : Type*} [Field k] (n s r : ℕ)
    (q : {ε : k // IsPrimitiveRoot ε r} × Equiv.Perm (Fin n)) :
    IsClosed (gonParamPiece n s r q) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  exact ((isClosed_affineZariski_submodule
    (LinearMap.range (gonParamLinearMap n s r q.1.1))).preimage
    (continuous_subtype_val : Continuous (fun b : DistinctTuple k n ↦ b.1))).preimage
    (homeomorphSmulDistinctTuple q.2⁻¹).continuous

private lemma gonTupleSet_eq_iUnion {k : Type*} [Field k] [CharZero k] {n s r : ℕ}
    (hn : 3 ≤ n) (hr : 2 ≤ r) (hs : n = s * r ∨ n = s * r + 1) (hsr : s * r ≤ n) :
    GonTupleSet k n r =
      ⋃ q : {ε : k // IsPrimitiveRoot ε r} × Equiv.Perm (Fin n), gonParamPiece n s r q := by
  ext b; simp only [gonParamPiece, Set.mem_iUnion, Set.mem_preimage]
  change b ∈ GonTupleSet k n r ↔
    ∃ q : {ε : k // IsPrimitiveRoot ε r} × Equiv.Perm (Fin n),
      (q.2⁻¹ • b).1 ∈ Set.range (gonParamLinearMap n s r q.1.1)
  refine ⟨fun hb ↦ ?_, fun ⟨⟨⟨ε, hε⟩, σ⟩, p, hp_eq⟩ ↦ ?_⟩
  · obtain ⟨ε, σ, p, hε, heq⟩ := exists_gonParamLinearMap_of_mem_gonTupleSet hn hs hsr hb
    exact ⟨(⟨ε, hε⟩, σ), p, heq.symm⟩
  · have hp : gonParamLinearMap n s r ε p ∈ DistinctTupleSet k n := by
      rw [hp_eq]; exact (σ⁻¹ • b).2
    have hmem := mem_gonTupleSet_of_mem_gonParamOpenSet hr hε hs hsr hp
    have hb_eq : b = σ • DistinctTuple.mk (gonParamLinearMap n s r ε p) hp := by
      rw [← smul_inv_smul σ b]; exact congrArg (σ • ·) (DistinctTuple.ext hp_eq.symm)
    have hrng : Set.range b.1 =
        Set.range (DistinctTuple.mk (gonParamLinearMap n s r ε p) hp).1 := by
      rw [hb_eq, DistinctTuple.val_mk]
      change Set.range ((gonParamLinearMap n s r ε p) ∘ σ.symm) = _
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    simpa only [mem_gonTupleSet_iff, ← hrng] using hmem

/-- **Lemma `\label{keylemdim}`(1)** (line 1110): for `3 ≤ n` and `r ∈ gonDivisors n`, the stratum
$E_r$ (`GonTupleSet k n r`) is closed in $D(f_n)$ (`DistinctTuple k n`). -/
theorem isClosed_gonTupleSet {k : Type*} [Field k] [CharZero k] {n r : ℕ}
    (hn : 3 ≤ n) (hr : r ∈ gonDivisors n) :
    IsClosed (GonTupleSet k n r) := by
  have hs := gonDivisor_eq_div_mul (by omega) hr
  have hsr : (n / r) * r ≤ n := by rcases hs with h | h <;> omega
  have _ : Finite {ε : k // IsPrimitiveRoot ε r} := (finite_isPrimitiveRoot k hr.1).to_subtype
  rw [gonTupleSet_eq_iUnion hn hr.1 hs hsr]
  exact isClosed_iUnion_of_finite (isClosed_gonParamPiece n (n / r) r)

/-- **Lemma `\label{keylemdim}`(2)** (line 1110): for `3 ≤ n`, `r ∈ gonDivisors n`, and
`n = s * r ∨ n = s * r + 1`, $\dim(E_r) = s + 1$. -/
theorem topologicalKrullDim_gonTupleSet {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n r s : ℕ} (hn : 3 ≤ n) (hr : r ∈ gonDivisors n) (hs : n = s * r ∨ n = s * r + 1) :
    topologicalKrullDim (GonTupleSet k n r) = ((s + 1 : ℕ) : WithBot ℕ∞) := by
  have hr2 := hr.1
  have hsr : s * r ≤ n := by rcases hs with rfl | rfl <;> omega
  have hs0 : 0 < s := by
    by_contra hle; obtain rfl : s = 0 := Nat.eq_zero_of_not_pos hle
    rcases hs with h | h <;> omega
  have _ : NeZero (r : k) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨ε₀, hε₀⟩ := (IsSepClosed.hasEnoughRootsOfUnity k r).prim
  let ι := {ε : k // IsPrimitiveRoot ε r} × Equiv.Perm (Fin n)
  have _ : Finite {ε : k // IsPrimitiveRoot ε r} := (finite_isPrimitiveRoot k hr2).to_subtype
  have _ : Nonempty ι := ⟨(⟨ε₀, hε₀⟩, 1)⟩
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hZ_dim : ∀ q : ι, topologicalKrullDim (gonParamPiece n s r q) =
      ((s + 1 : ℕ) : WithBot ℕ∞) := fun q ↦ by
    let W : Set (DistinctTuple k n) := Subtype.val ⁻¹' Set.range (gonParamLinearMap n s r q.1.1)
    have hdim_W : topologicalKrullDim (gonParamPiece n s r q) = topologicalKrullDim W := by
      change topologicalKrullDim ((homeomorphSmulDistinctTuple q.2⁻¹) ⁻¹' W) = _
      rw [(homeomorphSmulDistinctTuple q.2⁻¹).isEmbedding.topologicalKrullDim_preimage W,
        Set.range_eq_univ.mpr (homeomorphSmulDistinctTuple q.2⁻¹).surjective, Set.inter_univ]
    have hdim_inter : topologicalKrullDim W =
        @topologicalKrullDim {x : Fin n → k // x ∈
          Set.range (gonParamLinearMap n s r q.1.1) ∩ DistinctTupleSet k n} _ := by
      have h := IsEmbedding.subtypeVal (p := (· ∈ DistinctTupleSet k n))
        |>.topologicalKrullDim_preimage (Set.range (gonParamLinearMap n s r q.1.1))
      rwa [Subtype.range_val] at h
    rw [hdim_W, hdim_inter]
    exact topologicalKrullDim_range_inter_open_eq (gonParamLinearMap n s r q.1.1)
      (gonParamLeftInv hr2 hs0 hsr)
      (gonParamLeftInv_comp_gonParamLinearMap hr2 hs0 hsr q.1.1)
      (isOpen_affineZariski_distinctTupleSet k n)
      (gonParamOpenSet_nonempty hr2 hs0 q.1.2 hs)
  rw [(Homeomorph.setCongr (gonTupleSet_eq_iUnion hn hr2 hs hsr))
    |>.isHomeomorph.topologicalKrullDim_eq,
    AlgebraicGeometry.topologicalKrullDim_iUnion_of_isClosed (isClosed_gonParamPiece n s r)]
  simp [hZ_dim]

end GonTupleStrata

/-! ### 3. Equation `\eqref{maxattnd}` and Corollary `\label{170920221716}` -/

section ExceptionalDimension

private lemma topologicalKrullDim_biUnion_gonTupleSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) {S : Set ℕ} (hS_sub : S ⊆ gonDivisors n) (h2 : 2 ∈ S) :
    topologicalKrullDim (⋃ r ∈ S, GonTupleSet k n r) = ((n / 2 + 1 : ℕ) : WithBot ℕ∞) := by
  have _ : Finite S := ((finite_gonDivisors (by omega)).subset hS_sub).to_subtype
  have hiun : (⋃ r ∈ S, GonTupleSet k n r) = ⋃ r : S, GonTupleSet k n r.1 := by
    rw [Set.biUnion_eq_iUnion]
  rw [(Homeomorph.setCongr hiun).isHomeomorph.topologicalKrullDim_eq,
    AlgebraicGeometry.topologicalKrullDim_iUnion_of_isClosed fun r ↦
      isClosed_gonTupleSet hn (hS_sub r.2)]
  refine le_antisymm (iSup_le fun r ↦ ?_) ?_
  · rw [topologicalKrullDim_gonTupleSet hn (hS_sub r.2)
      (gonDivisor_eq_div_mul (by omega) (hS_sub r.2))]
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_left (hS_sub r.2).1 (by decide)) 1
  · let r₂ : S := ⟨2, h2⟩
    calc ((n / 2 + 1 : ℕ) : WithBot ℕ∞)
      _ = topologicalKrullDim (GonTupleSet k n r₂.1) :=
        (topologicalKrullDim_gonTupleSet hn (hS_sub r₂.2)
          (gonDivisor_eq_div_mul (by omega) (hS_sub r₂.2))).symm
      _ ≤ ⨆ r : S, topologicalKrullDim (GonTupleSet k n r.1) :=
        le_iSup (fun r : S ↦ topologicalKrullDim (GonTupleSet k n r.1)) r₂

/-- **Equation `\eqref{maxattnd}`(1)** (line 1156):
$\dim((\theta' \circ \theta)^{-1}(\mathcal{E}_n)) = \lfloor n / 2 \rfloor + 1$ for `3 ≤ n`. -/
theorem topologicalKrullDim_preimage_exceptionalClasses {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    topologicalKrullDim (thetaCompMap k n ⁻¹' ExceptionalClasses k n) =
      ((n / 2 + 1 : ℕ) : WithBot ℕ∞) := by
  rw [(Homeomorph.setCongr (preimage_thetaCompMap_exceptionalClasses (k := k) hn))
    |>.isHomeomorph.topologicalKrullDim_eq]
  exact topologicalKrullDim_biUnion_gonTupleSet hn Subset.rfl (mem_gonDivisors_two n)

/-- **Equation `\eqref{maxattnd}`(2)** (line 1157):
$\dim((\theta' \circ \theta)^{-1}(\mathcal{E}_n^*)) = \lfloor n / 2 \rfloor + 1$ for `3 ≤ n`. -/
theorem topologicalKrullDim_preimage_evenExceptionalClasses {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    topologicalKrullDim (thetaCompMap k n ⁻¹' EvenExceptionalClasses k n) =
      ((n / 2 + 1 : ℕ) : WithBot ℕ∞) := by
  rw [(Homeomorph.setCongr (preimage_thetaCompMap_evenExceptionalClasses (k := k) hn))
    |>.isHomeomorph.topologicalKrullDim_eq]
  exact topologicalKrullDim_biUnion_gonTupleSet hn (evenGonDivisors_subset_gonDivisors n)
    (mem_evenGonDivisors_two n)

/-- **Corollary `\label{170920221716}`** (even $n$, $\mathcal{E}_n$, line 1164). -/
theorem topologicalKrullDim_exceptionalClasses_of_even {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    topologicalKrullDim (ExceptionalClasses k n) = (((n - 2) / 2 : ℕ) : WithBot ℕ∞) := by
  refine topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap (by omega)
    (isClosed_exceptionalClasses n) ?_
  rw [topologicalKrullDim_preimage_exceptionalClasses hn]
  obtain ⟨m, rfl⟩ := heven; exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)

/-- **Corollary `\label{170920221716}`** (even $n$, $\mathcal{E}_n^*$, line 1164). -/
theorem topologicalKrullDim_evenExceptionalClasses_of_even {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    topologicalKrullDim (EvenExceptionalClasses k n) = (((n - 2) / 2 : ℕ) : WithBot ℕ∞) := by
  refine topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap (by omega)
    (isClosed_evenExceptionalClasses n) ?_
  rw [topologicalKrullDim_preimage_evenExceptionalClasses hn]
  obtain ⟨m, rfl⟩ := heven; exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)

/-- **Corollary `\label{170920221716}`** (odd $n$, $\mathcal{E}_n$, line 1164). -/
theorem topologicalKrullDim_exceptionalClasses_of_odd {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    topologicalKrullDim (ExceptionalClasses k n) = (((n - 3) / 2 : ℕ) : WithBot ℕ∞) := by
  refine topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap (by omega)
    (isClosed_exceptionalClasses n) ?_
  rw [topologicalKrullDim_preimage_exceptionalClasses hn]
  obtain ⟨m, rfl⟩ := hodd; exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)

/-- **Corollary `\label{170920221716}`** (odd $n$, $\mathcal{E}_n^*$, line 1164). -/
theorem topologicalKrullDim_evenExceptionalClasses_of_odd {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    topologicalKrullDim (EvenExceptionalClasses k n) = (((n - 3) / 2 : ℕ) : WithBot ℕ∞) := by
  refine topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap (by omega)
    (isClosed_evenExceptionalClasses n) ?_
  rw [topologicalKrullDim_preimage_evenExceptionalClasses hn]
  obtain ⟨m, rfl⟩ := hodd; exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)

/-- **Corollary `\label{170920221716}`** ($\mathcal{E}_n = \lfloor (n-2)/2 \rfloor$, line 1164). -/
theorem topologicalKrullDim_exceptionalClasses {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 3 ≤ n) :
    topologicalKrullDim (ExceptionalClasses k n) = (((n - 2) / 2 : ℕ) : WithBot ℕ∞) := by
  rcases Nat.even_or_odd n with heven | hodd
  exacts [topologicalKrullDim_exceptionalClasses_of_even hn heven, by
    rw [topologicalKrullDim_exceptionalClasses_of_odd hn hodd]
    obtain ⟨m, rfl⟩ := hodd; exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)]

/-- **Corollary `\label{170920221716}`** ($\mathcal{E}_n^* = \lfloor (n-2)/2 \rfloor$). -/
theorem topologicalKrullDim_evenExceptionalClasses {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    topologicalKrullDim (EvenExceptionalClasses k n) = (((n - 2) / 2 : ℕ) : WithBot ℕ∞) := by
  rcases Nat.even_or_odd n with heven | hodd
  exacts [topologicalKrullDim_evenExceptionalClasses_of_even hn heven, by
    rw [topologicalKrullDim_evenExceptionalClasses_of_odd hn hodd]
    obtain ⟨m, rfl⟩ := hodd; exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)]

end ExceptionalDimension

/-! ### 4. Example on the affine line $\Sigma_3$ (lines 1171–1186) -/

section ThreeElementExample

/-- In any field `k`, `{0, 1, c} ≡_p {0, 1, 1 - c}` via $X \mapsto 1 - X$ (lines 1175, 1180). -/
theorem polyBireducible_zero_one_sub {k : Type*} [Field k] (c : k) :
    PolyBireducible ({0, 1, c} : Set k) {0, 1, 1 - c} := by
  let L : LinearPoly k := ⟨-1, 1, neg_ne_zero.mpr one_ne_zero⟩
  refine LinearPoly.polyBireducible_of_smul L ?_
  rw [LinearPoly.smul_set_def]; ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LinearPoly.eval_def, L]
  exact ⟨by rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;>
      [exact Or.inr (Or.inl (by ring)); exact Or.inl (by ring); exact Or.inr (Or.inr (by ring))],
    by rintro (rfl | rfl | rfl) <;> [exact ⟨1, Or.inr (Or.inl rfl), by ring⟩;
      exact ⟨0, Or.inl rfl, by ring⟩; exact ⟨c, Or.inr (Or.inr rfl), by ring⟩]⟩

/-- Over characteristic zero, `{0, 1, 2⁻¹} ≡_p {0, 1, 2}` via $X \mapsto 2 X$ (line 1175). -/
theorem polyBireducible_zero_one_inv_two_two (k : Type*) [Field k] [CharZero k] :
    PolyBireducible ({0, 1, (2 : k)⁻¹} : Set k) {0, 1, 2} := by
  let L : LinearPoly k := ⟨2, 0, two_ne_zero⟩
  refine LinearPoly.polyBireducible_of_smul L ?_
  rw [LinearPoly.smul_set_def]; ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LinearPoly.eval_def, L,
    add_zero]
  exact ⟨by rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> [exact Or.inl (by ring);
      exact Or.inr (Or.inr (mul_one (2 : k))); exact Or.inr (Or.inl (mul_inv_cancel₀ two_ne_zero))],
    by rintro (rfl | rfl | rfl) <;> [exact ⟨0, Or.inl rfl, by ring⟩;
      exact ⟨(2 : k)⁻¹, Or.inr (Or.inr rfl), mul_inv_cancel₀ two_ne_zero⟩;
      exact ⟨1, Or.inr (Or.inl rfl), by ring⟩]⟩

/-- Over any field, `{0, 1, 2} ≡_p {0, 1, -1}` (line 1175). -/
theorem polyBireducible_zero_one_two_neg_one (k : Type*) [Field k] :
    PolyBireducible ({0, 1, (2 : k)} : Set k) {0, 1, -1} := by
  simpa [show (1 - 2 : k) = -1 by ring] using polyBireducible_zero_one_sub (2 : k)

/-- Over characteristic zero, `{0, 1, 2⁻¹} ≡_p {0, 1, -1}` (line 1175). -/
theorem polyBireducible_zero_one_inv_two_neg_one (k : Type*) [Field k] [CharZero k] :
    PolyBireducible ({0, 1, (2 : k)⁻¹} : Set k) {0, 1, -1} :=
  (polyBireducible_zero_one_inv_two_two k).trans (polyBireducible_zero_one_two_neg_one k)

/-- `{0, 1, t} ∈ FinSubsetSet k 3` whenever `t ≠ 0` and `t ≠ 1`. -/
theorem mem_finSubsetSet_three_zero_one {k : Type*} [Field k] {t : k} (ht0 : t ≠ 0)
    (ht1 : t ≠ 1) : ({0, 1, t} : Set k) ∈ FinSubsetSet k 3 := by
  refine ⟨((Set.finite_singleton t).insert 1).insert 0, ?_⟩
  have h0 : (0 : k) ∉ ({1, t} : Set k) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨zero_ne_one, ht0.symm⟩
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_pair ht1.symm]

theorem mem_finSubsetSet_three_zero_one_inv_two (k : Type*) [Field k] [CharZero k] :
    ({0, 1, (2 : k)⁻¹} : Set k) ∈ FinSubsetSet k 3 :=
  mem_finSubsetSet_three_zero_one (inv_ne_zero two_ne_zero) (fun h ↦ by norm_num at h)

private lemma ne_zero_and_ne_one_of_sq_sub_add_one {k : Type*} [Field k] {ω : k}
    (hω : ω ^ 2 - ω + 1 = 0) : ω ≠ 0 ∧ ω ≠ 1 :=
  ⟨fun h0 ↦ one_ne_zero (by rw [h0] at hω; linear_combination hω),
   fun h1 ↦ one_ne_zero (by rw [h1] at hω; linear_combination hω)⟩

theorem mem_finSubsetSet_three_zero_one_of_sq_sub_add_one {k : Type*} [Field k] {ω : k}
    (hω : ω ^ 2 - ω + 1 = 0) : ({0, 1, ω} : Set k) ∈ FinSubsetSet k 3 :=
  mem_finSubsetSet_three_zero_one (ne_zero_and_ne_one_of_sq_sub_add_one hω).1
    (ne_zero_and_ne_one_of_sq_sub_add_one hω).2

private lemma isExceptionalSet_of_polyBireducible {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n)
    (hbi : PolyBireducible A B) (h : IsExceptionalSet n B) : IsExceptionalSet n A := by
  rwa [← isExceptionalClass_mk hA, (SigmaFin.mk_eq_mk hA hB).mpr hbi, isExceptionalClass_mk hB]

private lemma isEvenExceptionalSet_of_polyBireducible {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n)
    (hbi : PolyBireducible A B) (h : IsEvenExceptionalSet n B) : IsEvenExceptionalSet n A := by
  rwa [← isEvenExceptionalClass_mk hA, (SigmaFin.mk_eq_mk hA hB).mpr hbi,
    isEvenExceptionalClass_mk hB]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, _⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega]

private def mkLambda3 {k : Type*} [Field k] {t : k} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    LambdaTuple k 3 :=
  LambdaTuple.mk (fun _ ↦ t)
    (mem_lambdaOpenSet_iff.mpr ⟨fun _ ↦ ⟨ht0, ht1⟩, fun i j _ ↦ Fin.ext (by omega)⟩)

private lemma range_xiMap_three {k : Type*} [Field k] (v : LambdaTuple k 3) :
    Set.range (xiMap v).1 = ({0, 1, v.1 ⟨0, by decide⟩} : Set k) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, ?_⟩
  · rcases fin3_cases j with rfl | rfl | rfl
    exacts [Or.inl hj.symm, Or.inr (Or.inl hj.symm), Or.inr (Or.inr hj.symm)]
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma exists_lambda3_rep {k : Type*} [Field k] (Θ : SigmaFin k 3) :
    ∃ (t : k) (ht0 : t ≠ 0) (ht1 : t ≠ 1),
      Θ = SigmaFin.mk ({0, 1, t} : Set k) (mem_finSubsetSet_three_zero_one ht0 ht1) := by
  obtain ⟨v, rfl⟩ := etaPrimeMap_surjective (by decide : 2 ≤ 3) Θ
  have hv := (mem_lambdaOpenSet_iff.mp v.2).1 ⟨0, by decide⟩
  refine ⟨v.1 ⟨0, by decide⟩, hv.1, hv.2, SigmaFin.ext ?_⟩
  change PolyClass.mk (Set.range (xiMap v).1) = PolyClass.mk _
  rw [range_xiMap_three v]

private lemma crucialRel_three_iff {k : Type*} [Field k] [CharZero k] {t : k}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (σ : Equiv.Perm (Fin 3)) :
    (∀ j : Fin 3, MvPolynomial.aeval (mkLambda3 ht0 ht1).1
      (crucialRelPoly k (by decide : 2 ≤ 3) σ j) = 0) ↔
      (σ = 1 ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ t = (2 : k)⁻¹) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ t = -1) ∨
       (σ 0 = 2 ∧ σ 1 = 1 ∧ t = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ t ^ 2 - t + 1 = 0) ∨
       (σ 0 = 2 ∧ σ 1 = 0 ∧ t ^ 2 - t + 1 = 0)) := by
  let v := mkLambda3 ht0 ht1; let x : Fin 3 → k := (xiMap v).1
  have hx0 : x 0 = 0 := rfl; have hx1 : x 1 = 1 := rfl; have hx2 : x 2 = t := rfl
  have haev : ∀ j : Fin 3, MvPolynomial.aeval v.1 (crucialRelPoly k (by decide : 2 ≤ 3) σ j) =
      x (σ j) - x (σ 0) - x j * (x (σ 1) - x (σ 0)) := fun j ↦ by
    rw [crucialRelPoly_def]
    simp only [map_sub, map_mul, aeval_crucialRelCoordPoly]; rfl
  have hall_iff : (∀ j : Fin 3,
      MvPolynomial.aeval v.1 (crucialRelPoly k (by decide : 2 ≤ 3) σ j) = 0) ↔
      x (σ 2) - x (σ 0) - t * (x (σ 1) - x (σ 0)) = 0 := by
    refine ⟨fun h ↦ by have h2 := h 2; rwa [haev 2, hx2] at h2, fun h2 j ↦ ?_⟩
    rw [haev j]; rcases fin3_cases j with rfl | rfl | rfl
    exacts [by rw [hx0]; ring, by rw [hx1]; ring, by rwa [hx2]]
  change (∀ j : Fin 3, MvPolynomial.aeval v.1 (crucialRelPoly k (by decide : 2 ≤ 3) σ j) = 0) ↔ _
  rw [hall_iff]
  obtain ⟨i₀, hi0⟩ : ∃ i₀, σ 0 = i₀ := ⟨σ 0, rfl⟩
  obtain ⟨i₁, hi1⟩ : ∃ i₁, σ 1 = i₁ := ⟨σ 1, rfl⟩
  obtain ⟨i₂, hi2⟩ : ∃ i₂, σ 2 = i₂ := ⟨σ 2, rfl⟩
  have hne01 : i₀ ≠ i₁ := by rw [← hi0, ← hi1]; exact σ.injective.ne (by decide)
  have hne02 : i₀ ≠ i₂ := by rw [← hi0, ← hi2]; exact σ.injective.ne (by decide)
  have hne12 : i₁ ≠ i₂ := by rw [← hi1, ← hi2]; exact σ.injective.ne (by decide)
  rw [hi0, hi1, hi2]
  rcases fin3_cases i₀ with rfl | rfl | rfl <;>
    rcases fin3_cases i₁ with rfl | rfl | rfl <;>
    rcases fin3_cases i₂ with rfl | rfl | rfl
  all_goals try exact False.elim (hne01 rfl)
  all_goals try exact False.elim (hne02 rfl)
  all_goals try exact False.elim (hne12 rfl)
  · have hσ1 : σ = 1 := by
      ext j; rcases fin3_cases j with rfl | rfl | rfl
      exacts [congrArg Fin.val hi0, congrArg Fin.val hi1, congrArg Fin.val hi2]
    rw [hx0, hx1, hx2]; simp only [hσ1, true_or, iff_true]; ring
  · have hσ_ne : σ ≠ 1 := fun h ↦ absurd (h ▸ hi1 : (1 : Equiv.Perm (Fin 3)) 1 = 2) (by decide)
    rw [hx0, hx1, hx2]; conv_rhs => simp [hσ_ne]
    exact ⟨fun h ↦ eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (by linear_combination -h : (t - 1) * (t + 1) = 0)).resolve_left (sub_ne_zero.mpr ht1)),
      fun h ↦ by rw [h]; ring⟩
  · have hσ_ne : σ ≠ 1 := fun h ↦ absurd (h ▸ hi0 : (1 : Equiv.Perm (Fin 3)) 0 = 1) (by decide)
    rw [hx0, hx1, hx2]; conv_rhs => simp [hσ_ne]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left (by linear_combination h : t * 2 = 1),
      fun h ↦ by rw [h]; field_simp; ring⟩
  · have hσ_ne : σ ≠ 1 := fun h ↦ absurd (h ▸ hi0 : (1 : Equiv.Perm (Fin 3)) 0 = 1) (by decide)
    rw [hx0, hx1, hx2]; conv_rhs => simp [hσ_ne]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  · have hσ_ne : σ ≠ 1 := fun h ↦ absurd (h ▸ hi0 : (1 : Equiv.Perm (Fin 3)) 0 = 2) (by decide)
    rw [hx0, hx1, hx2]; conv_rhs => simp [hσ_ne]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · have hσ_ne : σ ≠ 1 := fun h ↦ absurd (h ▸ hi0 : (1 : Equiv.Perm (Fin 3)) 0 = 2) (by decide)
    rw [hx0, hx1, hx2]; conv_rhs => simp [hσ_ne]
    exact ⟨fun h ↦ sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination h : t * (t - 2) = 0)).resolve_left ht0),
      fun h ↦ by rw [h]; ring⟩

private lemma isEvenExceptionalSet_three_zero_one_iff {k : Type*} [Field k] [CharZero k] {t : k}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    IsEvenExceptionalSet (k := k) 3 ({0, 1, t} : Set k) ↔
      t = (2 : k)⁻¹ ∨ t = 2 ∨ t = -1 := by
  let v := mkLambda3 ht0 ht1
  have hrng : Set.range (xiMap v).1 = ({0, 1, t} : Set k) := range_xiMap_three v
  let B := Set.range (xiMap v).1
  have hB : B ∈ FinSubsetSet k 3 := (thetaMap k 3 (xiMap v)).2
  let e := enumPermIso (xiMap v).injective (rfl : _ = B)
  rw [← hrng, isEvenExceptionalSet_iff_exists_even_orderOf_charPerm le_rfl hB]
  constructor
  · rintro ⟨τ, heven, hτ⟩
    have _ : Finite B := hB.1.to_subtype
    let ρ : Equiv.Perm B := τ ^ (orderOf τ / 2)
    have hρ_ord : orderOf ρ = 2 :=
      orderOf_pow_orderOf_div (orderOf_pos τ).ne' (even_iff_two_dvd.mp heven)
    let σ := e ρ
    have hσ_ord : orderOf σ = 2 := by rw [MulEquiv.orderOf_eq e ρ, hρ_ord]
    have hσ_ne : σ ≠ 1 := fun h1 ↦ absurd (by rw [h1, orderOf_one] at hσ_ord; exact hσ_ord)
      (by decide)
    have hσ_sq : σ * σ = 1 := by rw [← sq, ← hσ_ord, pow_orderOf_eq_one]
    have hcruc : ∀ j : Fin 3,
        MvPolynomial.aeval v.1 (crucialRelPoly k (by decide : 2 ≤ 3) σ j) = 0 := by
      rw [forall_aeval_crucialRelPoly_eq_zero_iff (by decide : 2 ≤ 3) v σ]
      change e.symm (e ρ) ∈ charPermGroup B
      rw [MulEquiv.symm_apply_apply]; exact (charPermGroup B).pow_mem hτ _
    rcases (crucialRel_three_iff ht0 ht1 σ).mp hcruc with
        h1 | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩
    · exact absurd h1 hσ_ne
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · have h00 : (σ * σ) 0 = 0 := by rw [hσ_sq]; rfl
      rw [Equiv.Perm.mul_apply, h0, h1] at h00; exact absurd h00 (by decide)
    · have h2 : σ 2 = 1 := by
        rcases fin3_cases (σ 2) with h2 | h2 | h2
        exacts [absurd (σ.injective (h2.trans h1.symm)) (by decide), h2,
          absurd (σ.injective (h2.trans h0.symm)) (by decide)]
      have h00 : (σ * σ) 0 = 0 := by rw [hσ_sq]; rfl
      rw [Equiv.Perm.mul_apply, h0, h2] at h00; exact absurd h00 (by decide)
  · have hmk_swap : ∀ (i j : Fin 3), i ≠ j →
        (∀ l : Fin 3, MvPolynomial.aeval v.1 (crucialRelPoly k (by decide : 2 ≤ 3)
          (Equiv.swap i j) l) = 0) →
        ∃ τ, Even (orderOf τ) ∧ τ ∈ charPermGroup B := fun i j hij hc ↦ by
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine ⟨e.symm (Equiv.swap i j), ?_,
        (forall_aeval_crucialRelPoly_eq_zero_iff (by decide : 2 ≤ 3) v _).mp hc⟩
      rw [MulEquiv.orderOf_eq, orderOf_eq_prime (by rw [sq]; exact Equiv.swap_mul_self i j)
        fun h1 ↦ hij (by simpa using (congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ i) h1).symm)]
      exact even_two
    rintro (rfl | rfl | rfl)
    · exact hmk_swap 0 1 (by decide)
        ((crucialRel_three_iff ht0 ht1 _).mpr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)))
    · exact hmk_swap 0 2 (by decide) ((crucialRel_three_iff ht0 ht1 _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩)))))
    · exact hmk_swap 1 2 (by decide) ((crucialRel_three_iff ht0 ht1 _).mpr
        (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, rfl⟩))))

private lemma isExceptionalSet_three_zero_one_iff {k : Type*} [Field k] [CharZero k] {t : k}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    IsExceptionalSet (k := k) 3 ({0, 1, t} : Set k) ↔
      t = (2 : k)⁻¹ ∨ t = 2 ∨ t = -1 ∨ t ^ 2 - t + 1 = 0 := by
  let v := mkLambda3 ht0 ht1
  have hrng : Set.range (xiMap v).1 = ({0, 1, t} : Set k) := range_xiMap_three v
  let B := Set.range (xiMap v).1
  have hB : B ∈ FinSubsetSet k 3 := (thetaMap k 3 (xiMap v)).2
  let e := enumPermIso (xiMap v).injective (rfl : _ = B)
  constructor
  · intro hex
    rw [← hrng, isExceptionalSet_iff_exists_ne_one_charPerm le_rfl hB] at hex
    obtain ⟨τ, hne, hτ⟩ := hex
    let σ := e τ
    have hσ_ne : σ ≠ 1 := fun h1 ↦ hne (e.injective (h1.trans (map_one e).symm))
    have hcruc : ∀ j : Fin 3,
        MvPolynomial.aeval v.1 (crucialRelPoly k (by decide : 2 ≤ 3) σ j) = 0 := by
      rw [forall_aeval_crucialRelPoly_eq_zero_iff (by decide : 2 ≤ 3) v σ]
      change e.symm (e τ) ∈ charPermGroup B; rwa [MulEquiv.symm_apply_apply]
    rcases (crucialRel_three_iff ht0 ht1 σ).mp hcruc with
        h1 | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hω⟩ | ⟨_, _, hω⟩
    exacts [absurd h1 hσ_ne, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inr hω)), Or.inr (Or.inr (Or.inr hω))]
  · rintro (rfl | rfl | rfl | hω)
    · exact ((isEvenExceptionalSet_three_zero_one_iff ht0 ht1).mpr (Or.inl rfl)).1
    · exact ((isEvenExceptionalSet_three_zero_one_iff ht0 ht1).mpr (Or.inr (Or.inl rfl))).1
    · exact ((isEvenExceptionalSet_three_zero_one_iff ht0 ht1).mpr (Or.inr (Or.inr rfl))).1
    · rw [← hrng, isExceptionalSet_iff_exists_ne_one_charPerm le_rfl hB]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
      have hσ_ne : σ ≠ 1 := fun h ↦
        absurd (congrArg (fun ρ : Equiv.Perm (Fin 3) ↦ ρ 0) h) (by decide)
      refine ⟨e.symm σ, fun h1 ↦ hσ_ne (e.symm.injective (h1.trans (map_one e.symm).symm)), ?_⟩
      rw [← forall_aeval_crucialRelPoly_eq_zero_iff (by decide : 2 ≤ 3) v σ,
        crucialRel_three_iff ht0 ht1 σ]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, hω⟩))))

/-- **Example ($n = 3$, $\mathcal{E}_3^*$, line 1175)**: $\mathcal{E}_3^* = \{[\{0, 1, 1/2\}]\}$. -/
theorem evenExceptionalClasses_three_eq (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    EvenExceptionalClasses k 3 =
      {SigmaFin.mk ({0, 1, (2 : k)⁻¹} : Set k) (mem_finSubsetSet_three_zero_one_inv_two k)} := by
  ext Θ; obtain ⟨t, ht0, ht1, rfl⟩ := exists_lambda3_rep Θ
  rw [mem_evenExceptionalClasses_iff,
    isEvenExceptionalClass_mk (mem_finSubsetSet_three_zero_one ht0 ht1),
    isEvenExceptionalSet_three_zero_one_iff ht0 ht1, Set.mem_singleton_iff, SigmaFin.mk_eq_mk]
  refine ⟨?_, fun hbi ↦ (isEvenExceptionalSet_three_zero_one_iff ht0 ht1).mp
    (isEvenExceptionalSet_of_polyBireducible (mem_finSubsetSet_three_zero_one ht0 ht1)
      (mem_finSubsetSet_three_zero_one_inv_two k) hbi
      ((isEvenExceptionalSet_three_zero_one_iff (inv_ne_zero two_ne_zero)
        (fun h ↦ by norm_num at h)).mpr (Or.inl rfl)))⟩
  rintro (rfl | rfl | rfl)
  exacts [PolyBireducible.refl _, (polyBireducible_zero_one_inv_two_two k).symm,
    (polyBireducible_zero_one_inv_two_neg_one k).symm]

/-- **Example ($n = 3$, $|\mathcal{E}_3^*| = 1$, line 1175)**. -/
theorem ncard_evenExceptionalClasses_three (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    (EvenExceptionalClasses k 3).ncard = 1 := by
  rw [evenExceptionalClasses_three_eq k, Set.ncard_singleton]

/-- **Example ($n = 3$, $\mathcal{E}_3$, lines 1182–1186)**: for any root $\omega \in k$ of
$\omega^2 - \omega + 1 = 0$, $\mathcal{E}_3 = \{[\{0, 1, 1/2\}], [\{0, 1, \omega\}]\}$. -/
theorem exceptionalClasses_three_eq {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {ω : k}
    (hω : ω ^ 2 - ω + 1 = 0) :
    ExceptionalClasses k 3 =
      {SigmaFin.mk ({0, 1, (2 : k)⁻¹} : Set k) (mem_finSubsetSet_three_zero_one_inv_two k),
       SigmaFin.mk ({0, 1, ω} : Set k) (mem_finSubsetSet_three_zero_one_of_sq_sub_add_one hω)} := by
  obtain ⟨hω0, hω1⟩ := ne_zero_and_ne_one_of_sq_sub_add_one hω
  ext Θ; obtain ⟨t, ht0, ht1, rfl⟩ := exists_lambda3_rep Θ
  rw [mem_exceptionalClasses_iff,
    isExceptionalClass_mk (mem_finSubsetSet_three_zero_one ht0 ht1),
    isExceptionalSet_three_zero_one_iff ht0 ht1, Set.mem_insert_iff, Set.mem_singleton_iff,
    SigmaFin.mk_eq_mk, SigmaFin.mk_eq_mk]
  constructor
  · rintro (rfl | rfl | rfl | ht_sq)
    · exact Or.inl (PolyBireducible.refl _)
    · exact Or.inl (polyBireducible_zero_one_inv_two_two k).symm
    · exact Or.inl (polyBireducible_zero_one_inv_two_neg_one k).symm
    · right
      rcases mul_eq_zero.mp (by linear_combination ht_sq - hω : (t - ω) * (t - (1 - ω)) = 0) with
        h1 | h2
      exacts [by rw [sub_eq_zero.mp h1]; exact PolyBireducible.refl _,
        by rw [sub_eq_zero.mp h2]; exact (polyBireducible_zero_one_sub ω).symm]
  · rintro (hbi | hbi)
    · exact (isExceptionalSet_three_zero_one_iff ht0 ht1).mp
        (isExceptionalSet_of_polyBireducible (mem_finSubsetSet_three_zero_one ht0 ht1)
          (mem_finSubsetSet_three_zero_one_inv_two k) hbi
          ((isExceptionalSet_three_zero_one_iff (inv_ne_zero two_ne_zero)
            (fun h ↦ by norm_num at h)).mpr (Or.inl rfl)))
    · exact (isExceptionalSet_three_zero_one_iff ht0 ht1).mp
        (isExceptionalSet_of_polyBireducible (mem_finSubsetSet_three_zero_one ht0 ht1)
          (mem_finSubsetSet_three_zero_one_of_sq_sub_add_one hω) hbi
          ((isExceptionalSet_three_zero_one_iff hω0 hω1).mpr (Or.inr (Or.inr (Or.inr hω)))))

/-- **Example ($n = 3$, $|\mathcal{E}_3| = 2$, lines 1182–1186)**. -/
theorem ncard_exceptionalClasses_three (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    (ExceptionalClasses k 3).ncard = 2 := by
  have _ : NeZero ((6 : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
  obtain ⟨ω, hω6⟩ := (IsSepClosed.hasEnoughRootsOfUnity k 6).prim
  have hω : ω ^ 2 - ω + 1 = 0 := by
    have h6 : ω ^ 6 - 1 = 0 := sub_eq_zero.mpr hω6.pow_eq_one
    have hfac : (ω ^ 3 - 1) * (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by linear_combination h6
    have h3 : ω ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      absurd (((IsPrimitiveRoot.iff_def ω 6).mp hω6).2 3 h) (by decide)
    have h2 : ω + 1 ≠ 0 := fun h ↦
      absurd (((IsPrimitiveRoot.iff_def ω 6).mp hω6).2 2 (by linear_combination (ω - 1) * h))
        (by decide)
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h3 h2)
  obtain ⟨hω0, hω1⟩ := ne_zero_and_ne_one_of_sq_sub_add_one hω
  rw [exceptionalClasses_three_eq hω]
  refine Set.ncard_pair fun heq ↦ ?_
  have hbi := (SigmaFin.mk_eq_mk (mem_finSubsetSet_three_zero_one_inv_two k)
    (mem_finSubsetSet_three_zero_one_of_sq_sub_add_one hω)).mp heq
  have hmem := (isEvenExceptionalSet_three_zero_one_iff hω0 hω1).mp
    (isEvenExceptionalSet_of_polyBireducible (mem_finSubsetSet_three_zero_one_of_sq_sub_add_one hω)
      (mem_finSubsetSet_three_zero_one_inv_two k) hbi.symm
      ((isEvenExceptionalSet_three_zero_one_iff (inv_ne_zero two_ne_zero)
        (fun h ↦ by norm_num at h)).mpr (Or.inl rfl)))
  rcases hmem with rfl | rfl | rfl <;> norm_num at hω

end ThreeElementExample

end Papers.arxiv_2301_12771

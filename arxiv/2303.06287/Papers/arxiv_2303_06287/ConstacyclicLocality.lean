module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Fang, Fang-Wei Fu, Bin Chen, Shu-Tao
   Xia, "Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes",
   arXiv:2303.06287 (v1), https://arxiv.org/abs/2303.06287. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.06287/README.md.
-/

public import Papers.arxiv_2303_06287.ReciprocalDual
public import Papers.arxiv_2303_06287.HartmannTzeng
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Dual-Codeword Symbol Locality and Constacyclic Repair Groups (`arXiv:2303.06287v1`, Section 2)

This module formalizes the dual-codeword characterization of symbol locality and the root criterion
for locality of constacyclic codes from Section 2 of Weijun Fang, Fang-Wei Fu, Bin Chen, and
Shu-Tao Xia, *Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes*
(`arXiv:2303.06287v1`), under standard Lean axioms:

1. The per-coordinate dual-codeword characterization of symbol locality `r` together with its
   global linear-code equivalence.
2. The root condition ensuring that a constacyclic code has locality `r` for arbitrary integer
   coset offset `j : ℤ`, together with disjoint local repair groups when the coset power lies in
   the base field.

## Main declarations

* `Papers.arxiv_2303_06287.HasSymbolLocality`,
  `Papers.arxiv_2303_06287.symbolLocality_iff_exists_dual_codeword`,
  `Papers.arxiv_2303_06287.forall_hasSymbolLocality_iff_hasLocality`,
  `Papers.arxiv_2303_06287.coordLocality_iff_exists_dual_codeword`
* `Papers.arxiv_2303_06287.hasBoundedLocality_constacyclic_of_zpow_roots`,
  `Papers.arxiv_2303_06287.hasLocality_constacyclic_of_zpow_roots`,
  `Papers.arxiv_2303_06287.hasDisjointRepairGroups_constacyclic_of_dvd`,
  `Papers.arxiv_2303_06287.hasDisjointRepairGroups_constacyclic_of_roots`,
  `Papers.arxiv_2303_06287.hasBoundedLocality_constacyclic_of_roots`

## Source correspondence

* Section 2, Proposition 1 (`\label{parity}`, lines 202–205): `HasSymbolLocality`,
  `symbolLocality_iff_exists_dual_codeword`, and `coordLocality_iff_exists_dual_codeword`.
* Section 2, Proposition 2 (`\label{locality}`, lines 210–219):
  `hasBoundedLocality_constacyclic_of_zpow_roots`, `hasLocality_constacyclic_of_zpow_roots`,
  `hasDisjointRepairGroups_constacyclic_of_dvd`, and
  `hasDisjointRepairGroups_constacyclic_of_roots`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

section LocalityPropositions

/-- Coordinate `i : Fin n` of a linear code `C : LinearCode F (Fin n)` has locality `r` if there
exists a repair group `R : Finset (Fin n)` with `i ∈ R`, `R.card ≤ r + 1`, and linear recovery
weights `w : Fin n → F` such that `c i = ∑ j ∈ R.erase i, w j * c j` for every `c ∈ C`. -/
def HasSymbolLocality {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n))
    (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), i ∈ R ∧ R.card ≤ r + 1 ∧
    ∃ w : Fin n → F, ∀ c ∈ C, c i = ∑ j ∈ R.erase i, w j * c j

/-- Definitional expansion of `HasSymbolLocality`. -/
theorem hasSymbolLocality_def {F : Type*} [Field F] {n : ℕ} (C : LinearCode F (Fin n))
    (i : Fin n) (r : ℕ) :
    HasSymbolLocality C i r =
      (∃ R : Finset (Fin n), i ∈ R ∧ R.card ≤ r + 1 ∧
        ∃ w : Fin n → F, ∀ c ∈ C, c i = ∑ j ∈ R.erase i, w j * c j) := by
  rfl

/-- Logical characterization of `HasSymbolLocality`. -/
@[simp, grind =]
theorem hasSymbolLocality_iff {F : Type*} [Field F] {n : ℕ} {C : LinearCode F (Fin n)}
    {i : Fin n} {r : ℕ} :
    HasSymbolLocality C i r ↔
      ∃ R : Finset (Fin n), i ∈ R ∧ R.card ≤ r + 1 ∧
        ∃ w : Fin n → F, ∀ c ∈ C, c i = ∑ j ∈ R.erase i, w j * c j := by
  rfl

/-- Per-coordinate dual-codeword characterization of locality: the `i`-th symbol of a linear code
`C : LinearCode F (Fin n)` has locality `r` (`HasSymbolLocality C i r`) if and only if there exists
a dual codeword `h ∈ Submodule.euclideanDual C` such that `i ∈ wordSupport h` and
`hammingNorm h ≤ r + 1`. -/
theorem symbolLocality_iff_exists_dual_codeword {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (i : Fin n) (r : ℕ) :
    HasSymbolLocality C i r ↔
      ∃ h ∈ Submodule.euclideanDual C, i ∈ wordSupport h ∧ hammingNorm h ≤ r + 1 := by
  rw [hasSymbolLocality_iff]
  constructor
  · rintro ⟨R, hiR, hcardR, w, hw⟩
    let I : Finset (Fin n) := R.erase i
    have hiI : i ∉ I := Finset.notMem_erase i R
    have hcardI : I.card ≤ r := by
      have hc : I.card + 1 = R.card := Finset.card_erase_add_one hiR
      omega
    let h : Fin n → F := fun k ↦ if k = i then 1 else if k ∈ I then -w k else 0
    have hh_dual : h ∈ Submodule.euclideanDual C := by
      rw [Submodule.mem_euclideanDual]
      intro c hc
      change ∑ k : Fin n, c k * h k = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hci : c i * h i = c i := by simp [h]
      have hrest : ∑ k ∈ Finset.univ.erase i, c k * h k = -∑ j ∈ I, w j * c j := by
        have hsub : I ⊆ Finset.univ.erase i := fun j hj ↦
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩
        rw [← Finset.sum_subset hsub (fun k hk hkI ↦ by
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [h, hki, hkI]), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [h, hji, ↓reduceIte, hj]
        ring
      rw [hci, hrest, hw c hc, add_neg_cancel]
    have hi_supp : i ∈ wordSupport h := by
      rw [mem_wordSupport]
      simp [h]
    have hh_sub : wordSupport h ⊆ insert i I := by
      intro k hk
      have hhk : h k ≠ 0 := mem_wordSupport.mp hk
      by_cases hki : k = i
      · exact Finset.mem_insert.mpr (.inl hki)
      · refine Finset.mem_insert.mpr (.inr ?_)
        by_contra hkI
        exact hhk (by simp [h, hki, hkI])
    have hwt : hammingNorm h ≤ r + 1 := by
      rw [← card_wordSupport]
      calc
        (wordSupport h).card ≤ (insert i I).card := Finset.card_le_card hh_sub
        _ = I.card + 1 := Finset.card_insert_of_notMem hiI
        _ ≤ r + 1 := Nat.add_le_add_right hcardI 1
    exact ⟨h, hh_dual, hi_supp, hwt⟩
  · rintro ⟨h, hh, hi_supp, hwt⟩
    have hhi : h i ≠ 0 := mem_wordSupport.mp hi_supp
    refine ⟨wordSupport h, hi_supp, ?_, fun j ↦ -(h i)⁻¹ * h j, fun c hc ↦ ?_⟩
    · rwa [card_wordSupport]
    · have hdot : c ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hh) c hc
      change ∑ k : Fin n, c k * h k = 0 at hdot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdot
      have hrest : ∑ k ∈ Finset.univ.erase i, c k * h k =
          ∑ j ∈ (wordSupport h).erase i, c j * h j := by
        refine (Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) ?_).symm
        intro k hk hk_not
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hk0 : h k = 0 := by
          by_contra hne
          exact hk_not (Finset.mem_erase.mpr ⟨hki, mem_wordSupport.mpr hne⟩)
        rw [hk0, mul_zero]
      rw [hrest] at hdot
      have hci_mul : c i * h i = -∑ j ∈ (wordSupport h).erase i, c j * h j :=
        eq_neg_of_add_eq_zero_left hdot
      calc
        c i = (c i * h i) * (h i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hhi, mul_one]
        _ = (-∑ j ∈ (wordSupport h).erase i, c j * h j) * (h i)⁻¹ := by rw [hci_mul]
        _ = ∑ j ∈ (wordSupport h).erase i, -(h i)⁻¹ * h j * c j := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- Every coordinate of `C : LinearCode F (Fin n)` satisfies `HasSymbolLocality C i r` if and only
if `C` satisfies `TauCeti.HasLocality (C : Set (Fin n → F)) r`. -/
theorem forall_hasSymbolLocality_iff_hasLocality {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) (r : ℕ) :
    (∀ i : Fin n, HasSymbolLocality C i r) ↔ HasLocality (C : Set (Fin n → F)) r := by
  classical
  rw [← LinearCode.hasBoundedLocality_iff_hasLocality, hasBoundedLocality_iff]
  refine forall_congr' fun i ↦ ?_
  rw [symbolLocality_iff_exists_dual_codeword]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  rw [mem_wordSupport, and_comm]

/-- Global linear-code form of the dual-codeword locality characterization: `C` has locality `r` if
and only if every coordinate lies in the support of a dual codeword of Hamming weight at most
`r + 1`. -/
theorem coordLocality_iff_exists_dual_codeword {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (r : ℕ) :
    HasLocality (C : Set (Fin n → F)) r ↔
      ∀ i : Fin n, ∃ h ∈ Submodule.euclideanDual C, i ∈ wordSupport h ∧ hammingNorm h ≤ r + 1 := by
  rw [← forall_hasSymbolLocality_iff_hasLocality]
  exact forall_congr' fun i ↦ symbolLocality_iff_exists_dual_codeword C i r

private lemma eq_of_pow_eq_of_isPrimitiveRoot {K : Type*} [Field K] {ℓ : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ) (hpow : ζ ^ i = ζ ^ j) :
    i = j := by
  wlog hlt : i ≤ j generalizing i j
  · exact (this hj hi hpow.symm (Nat.le_of_not_le hlt)).symm
  have h1 : ζ ^ (j - i) = 1 := by
    have hmul : ζ ^ j = ζ ^ (j - i) * ζ ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hlt]
    have hζ0 : ζ ^ i ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
    exact mul_right_cancel₀ hζ0 (hmul.symm.trans (hpow.symm.trans (one_mul _).symm))
  have hdvd : ℓ ∣ j - i := hζ.dvd_of_pow_eq_one _ h1
  have hsub_lt : j - i < ℓ := by omega
  have hsub_zero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
  omega

/-- If `ζ : K` is a primitive `ℓ`-th root of unity (`0 < ℓ`) and `ξ : K`, then
`∏ i ∈ Finset.range ℓ, (X - C (ξ * ζ ^ i)) = X ^ ℓ - C (ξ ^ ℓ)`. -/
theorem prod_X_sub_C_mul_primitiveRoot {K : Type*} [Field K] {ℓ : ℕ} (hℓ : 0 < ℓ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) (ξ : K) :
    ∏ i ∈ Finset.range ℓ, (X - C (ξ * ζ ^ i)) = X ^ ℓ - C (ξ ^ ℓ) := by
  classical
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp [zero_pow hℓ.ne']
  · let P : K[X] := ∏ i ∈ Finset.range ℓ, (X - C (ξ * ζ ^ i))
    let Q : K[X] := X ^ ℓ - C (ξ ^ ℓ)
    have hP_monic : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
    have hQ_monic : Q.Monic := monic_X_pow_sub_C (ξ ^ ℓ) hℓ.ne'
    have hP_deg : P.natDegree = ℓ := by
      dsimp only [P]
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hQ_deg : Q.natDegree = ℓ := natDegree_X_pow_sub_C (a := ξ ^ ℓ) (n := ℓ)
    have hP_dvd_Q : P ∣ Q := by
      refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) (fun i _ ↦ ?_)
      · apply pairwise_coprime_X_sub_C Function.injective_id
        intro hEq
        have hpow_eq : ζ ^ i = ζ ^ j := mul_left_cancel₀ hξ hEq
        exact hij (eq_of_pow_eq_of_isPrimitiveRoot hζ
          (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hpow_eq)
      · rw [dvd_iff_isRoot, IsRoot.def]
        dsimp only [Q]
        rw [eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← pow_mul, mul_comm i ℓ, pow_mul,
          hζ.pow_eq_one, one_pow, mul_one, sub_self]
    obtain ⟨R, hR⟩ := hP_dvd_Q
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ_monic.ne_zero)
    have hR_deg : R.natDegree = 0 := by
      have hmul_deg := natDegree_mul hP_monic.ne_zero hR0
      rw [← hR, hP_deg, hQ_deg] at hmul_deg
      omega
    rw [eq_C_of_natDegree_eq_zero hR_deg] at hR
    have hlead := congrArg leadingCoeff hR
    rw [hQ_monic.leadingCoeff, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul,
      leadingCoeff_C] at hlead
    change P = Q
    rw [hR, ← hlead, map_one, mul_one]

/-- If `α : K` is a primitive `n`-th root of unity with `n = ℓ * (r + 1)` (`0 < ℓ`), then
`∏ i ∈ Finset.range ℓ, (X - C (ξ * α ^ (i * (r + 1)))) = X ^ ℓ - C (ξ ^ ℓ)`. -/
theorem prod_X_sub_C_mul_pow_primitiveRoot {K : Type*} [Field K] {n ℓ r : ℕ} (hℓ : 0 < ℓ)
    (hn : n = ℓ * (r + 1)) {α : K} (hα : IsPrimitiveRoot α n) (ξ : K) :
    ∏ i ∈ Finset.range ℓ, (X - C (ξ * α ^ (i * (r + 1)))) = X ^ ℓ - C (ξ ^ ℓ) := by
  have hn_pos : 0 < n := by
    rw [hn]
    exact Nat.mul_pos hℓ (Nat.succ_pos r)
  have hζ : IsPrimitiveRoot (α ^ (r + 1)) ℓ := by
    refine hα.pow hn_pos ?_
    rw [hn, mul_comm]
  have hpow : ∀ i : ℕ, α ^ (i * (r + 1)) = (α ^ (r + 1)) ^ i := fun i ↦ by
    rw [← pow_mul, mul_comm]
  simp_rw [hpow]
  exact prod_X_sub_C_mul_primitiveRoot hℓ hζ ξ

/-- If `α : K` is a primitive `n`-th root of unity with `n = ℓ * (r + 1)` (`0 < ℓ`), `ξ ≠ 0`
satisfies `ξ ^ ℓ = algebraMap F K μ`, and `g(ξ α^(i(r + 1))) = 0` for all `i < ℓ`, then
`X ^ ℓ - C μ ∣ g` in `F[X]`. -/
theorem X_pow_sub_C_dvd_of_constacyclic_roots {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n ℓ r : ℕ} (hℓ : 0 < ℓ) (hn : n = ℓ * (r + 1)) {α ξ : K} (hα : IsPrimitiveRoot α n)
    (hξ0 : ξ ≠ 0) {μ : F} (hξ : ξ ^ ℓ = algebraMap F K μ) {g : F[X]}
    (hroots : ∀ i < ℓ, aeval (ξ * α ^ (i * (r + 1))) g = 0) :
    X ^ ℓ - C μ ∣ g := by
  have hn_pos : 0 < n := by
    rw [hn]
    exact Nat.mul_pos hℓ (Nat.succ_pos r)
  have hζ : IsPrimitiveRoot (α ^ (r + 1)) ℓ := by
    refine hα.pow hn_pos ?_
    rw [hn, mul_comm]
  rw [← map_dvd_map' (algebraMap F K), Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, ← hξ, ← prod_X_sub_C_mul_pow_primitiveRoot hℓ hn hα ξ]
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) (fun i hi ↦ ?_)
  · apply pairwise_coprime_X_sub_C Function.injective_id
    intro hEq
    have hpow_eq : (α ^ (r + 1)) ^ i = (α ^ (r + 1)) ^ j := by
      have h1 : ξ * (α ^ (r + 1)) ^ i = ξ * (α ^ (r + 1)) ^ j := by
        simpa only [← pow_mul, mul_comm (r + 1)] using hEq
      exact mul_left_cancel₀ hξ0 h1
    exact hij (eq_of_pow_eq_of_isPrimitiveRoot hζ
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hpow_eq)
  · rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
    exact hroots i (Finset.mem_range.mp hi)

/-- Geometric quotient polynomial $f(x) = \sum_{s=0}^r \mu^{r - s} x^{s \ell}$ satisfying
$(x^\ell - \mu) f(x) = x^{(r + 1)\ell} - \mu^{r + 1}$. -/
noncomputable def localityCheckPoly {F : Type*} [Field F] (μ : F) (ℓ r : ℕ) : F[X] :=
  ∑ s ∈ Finset.range (r + 1), monomial (s * ℓ) (μ ^ (r - s))

/-- Definitional equation for `localityCheckPoly`. -/
theorem localityCheckPoly_def {F : Type*} [Field F] (μ : F) (ℓ r : ℕ) :
    localityCheckPoly μ ℓ r =
      ∑ s ∈ Finset.range (r + 1), monomial (s * ℓ) (μ ^ (r - s)) := by
  rfl

private lemma mul_localityCheckPoly {F : Type*} [Field F] (μ : F) (ℓ r : ℕ) :
    (X ^ ℓ - C μ) * localityCheckPoly μ ℓ r =
      X ^ ((r + 1) * ℓ) - C (μ ^ (r + 1)) := by
  rw [localityCheckPoly_def]
  induction r with
  | zero =>
    rw [Finset.sum_range_one, zero_mul, Nat.sub_zero, pow_zero, ← X_pow_eq_monomial, pow_zero,
      mul_one, zero_add, one_mul, pow_one]
  | succ r ih =>
    have hsplit :
        ∑ s ∈ Finset.range (r + 1 + 1), monomial (s * ℓ) (μ ^ (r + 1 - s)) =
          C μ * (∑ s ∈ Finset.range (r + 1), monomial (s * ℓ) (μ ^ (r - s))) +
            monomial ((r + 1) * ℓ) 1 := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s < r + 1 := Finset.mem_range.mp hs
      have hsub : r + 1 - s = (r - s) + 1 := by omega
      rw [hsub, pow_succ', C_mul_monomial]
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (X ^ ℓ - C μ) (C μ), mul_assoc, ih]
    have hmon1 : (X ^ ℓ : F[X]) * monomial ((r + 1) * ℓ) 1 = X ^ ((r + 1 + 1) * ℓ) := by
      rw [← X_pow_eq_monomial, ← pow_add]
      congr 1
      ring
    have hmon2 : C μ * monomial ((r + 1) * ℓ) 1 = C μ * X ^ ((r + 1) * ℓ) := by
      rw [← X_pow_eq_monomial]
    rw [sub_mul, hmon1, hmon2, mul_sub, ← C.map_mul, ← pow_succ']
    ring

private lemma coeff_localityCheckPoly {F : Type*} [Field F] (μ : F) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (r m : ℕ) :
    (localityCheckPoly μ ℓ r).coeff m =
      if ℓ ∣ m ∧ m / ℓ ≤ r then μ ^ (r - m / ℓ) else 0 := by
  rw [localityCheckPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rcases h with ⟨⟨s, rfl⟩, hdiv⟩
    rw [Nat.mul_div_cancel_left s hℓ] at hdiv ⊢
    rw [Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro j _ hjs
      have hne : j * ℓ ≠ ℓ * s := by
        rw [mul_comm ℓ s]
        exact fun hEq ↦ hjs (Nat.eq_of_mul_eq_mul_right hℓ hEq)
      simp [hne]
    · intro hs_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)) hs_not
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    split_ifs with hEq
    · exfalso
      apply h
      subst hEq
      refine ⟨⟨s, mul_comm s ℓ⟩, ?_⟩
      rw [Nat.mul_div_cancel _ hℓ]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    · rfl

private lemma natDegree_localityCheckPoly {F : Type*} [Field F] {μ : F} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (r : ℕ) :
    (localityCheckPoly μ ℓ r).natDegree = r * ℓ := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_localityCheckPoly μ hℓ]
    split_ifs with h
    · rcases h with ⟨hdvd, hle⟩
      have := Nat.mul_le_mul_right ℓ hle
      rw [Nat.div_mul_cancel hdvd] at this
      omega
    · rfl
  · rw [coeff_localityCheckPoly μ hℓ]
    split_ifs with h
    · rw [Nat.mul_div_cancel _ hℓ, Nat.sub_self, pow_zero]
      exact one_ne_zero
    · exfalso
      exact h ⟨⟨r, mul_comm r ℓ⟩, by rw [Nat.mul_div_cancel _ hℓ]⟩

private lemma coeff_zero_localityCheckPoly {F : Type*} [Field F] {μ : F} (hμ0 : μ ≠ 0)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℕ) :
    (localityCheckPoly μ ℓ r).coeff 0 ≠ 0 := by
  rw [coeff_localityCheckPoly μ hℓ]
  split_ifs with h
  · rw [Nat.zero_div, Nat.sub_zero]
    exact pow_ne_zero r hμ0
  · exfalso
    exact h ⟨dvd_zero ℓ, by simp⟩

private lemma coeff_monicReciprocal_localityCheckPoly_ne_zero_iff {F : Type*} [Field F]
    {μ : F} (hμ0 : μ ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ) (r m : ℕ) :
    (monicReciprocal (localityCheckPoly μ ℓ r)).coeff m ≠ 0 ↔ ℓ ∣ m ∧ m / ℓ ≤ r := by
  have hf0 : (localityCheckPoly μ ℓ r).coeff 0 ≠ 0 := coeff_zero_localityCheckPoly hμ0 hℓ r
  rw [monicReciprocal_def, coeff_C_mul, mul_ne_zero_iff_left (inv_ne_zero hf0), coeff_reverse,
    natDegree_localityCheckPoly hℓ]
  by_cases hm : m ≤ r * ℓ
  · rw [revAt_le hm, coeff_localityCheckPoly μ hℓ, ne_eq, ite_eq_right_iff]
    have hdvd_iff : ℓ ∣ r * ℓ - m ↔ ℓ ∣ m := by
      have h1 : ℓ ∣ r * ℓ := ⟨r, mul_comm r ℓ⟩
      exact ⟨fun h ↦ by
        simpa [Nat.sub_sub_self hm] using Nat.dvd_sub h1 h,
        fun h ↦ Nat.dvd_sub h1 h⟩
    have hdiv_le_sub : (r * ℓ - m) / ℓ ≤ r :=
      Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.sub_le _ _)
    have hdiv_le_m : m / ℓ ≤ r :=
      Nat.div_le_of_le_mul (by rwa [mul_comm])
    constructor
    · intro h
      have hdvd : ℓ ∣ r * ℓ - m := by
        by_contra hnd
        exact h (fun h' ↦ absurd h'.1 hnd)
      exact ⟨hdvd_iff.mp hdvd, hdiv_le_m⟩
    · rintro ⟨hdvd, _⟩ hImp
      exact pow_ne_zero _ hμ0 (hImp ⟨hdvd_iff.mpr hdvd, hdiv_le_sub⟩)
  · push Not at hm
    rw [revAt_eq_self_of_lt hm, coeff_localityCheckPoly μ hℓ]
    have hnot : ¬ (ℓ ∣ m ∧ m / ℓ ≤ r) := by
      rintro ⟨hdvd, hle⟩
      have := Nat.mul_le_mul_right ℓ hle
      rw [Nat.div_mul_cancel hdvd] at this
      omega
    simp [hnot]

/-- Coefficientwise projection of a polynomial `P : K[X]` along an `F`-linear map `φ : K →ₗ[F] F`.
-/
private noncomputable def mapLinearCoeff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (φ : K →ₗ[F] F) (P : K[X]) : F[X] :=
  ∑ m ∈ P.support, monomial m (φ (P.coeff m))

private lemma coeff_mapLinearCoeff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (φ : K →ₗ[F] F) (P : K[X]) (m : ℕ) :
    (mapLinearCoeff φ P).coeff m = φ (P.coeff m) := by
  dsimp only [mapLinearCoeff]
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [hjm]
    · intro hm_not; exact absurd hm hm_not
  · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
    · have h0 : P.coeff m = 0 := notMem_support_iff.mp hm
      rw [h0, map_zero]
    · have hjm : j ≠ m := fun hEq ↦ hm (hEq ▸ hj)
      simp [hjm]

private lemma mul_mapLinearCoeff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (φ : K →ₗ[F] F) (A : F[X]) (B : K[X]) :
    A * mapLinearCoeff φ B = mapLinearCoeff φ (A.map (algebraMap F K) * B) := by
  ext m
  rw [coeff_mapLinearCoeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_mapLinearCoeff, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma hammingNorm_constacyclicShiftEquiv_pow {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] (μ : Fˣ) (k : ℕ) (v : Fin n → F) :
    hammingNorm (((constacyclicShiftEquiv F n μ) ^ k) v) = hammingNorm v := by
  rw [← card_wordSupport, ← card_wordSupport]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ ((cyclicShiftPerm n) ^ k).symm i)
    (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ ((cyclicShiftPerm n) ^ k).symm.injective h)
    (fun j hj ↦ ⟨((cyclicShiftPerm n) ^ k) j, ?_, Equiv.symm_apply_apply _ j⟩)
  · rw [mem_wordSupport] at hi ⊢
    rw [constacyclicShiftEquiv_pow_apply] at hi
    exact left_ne_zero_of_mul hi
  · rw [mem_wordSupport] at hj ⊢
    rw [constacyclicShiftEquiv_pow_apply_shift]
    exact mul_ne_zero hj (Units.ne_zero _)

/-- General constacyclic locality criterion for arbitrary integer coset offset `j : ℤ`:
if `r + 1 ∣ n`, `n ≠ 0`, `θ ^ n = algebraMap F K (c : F)` for `c : Fˣ`, `α : K` is a primitive
`n`-th root of unity, `g ∣ X ^ n - C (c : F)`, and `g(θ α^j α^(i(r + 1))) = 0` for all
`i < n / (r + 1)`, then `cyclicCodeOfGenPoly n g` has bounded dual-check locality `r`. -/
theorem hasBoundedLocality_constacyclic_of_zpow_roots {F K : Type*} [Field F] [Field K]
    [Algebra F K] [DecidableEq F] {n r : ℕ} [NeZero n] (hdvd_n : r + 1 ∣ n)
    {c : Fˣ} {θ α : K} (hθ : θ ^ n = algebraMap F K (c : F)) (hα : IsPrimitiveRoot α n)
    {g : F[X]} (hg_dvd : g ∣ X ^ n - C (c : F)) (j : ℤ)
    (hroots : ∀ i < n / (r + 1), aeval (θ * α ^ j * α ^ (i * (r + 1))) g = 0) :
    HasBoundedLocality (cyclicCodeOfGenPoly n g) r := by
  classical
  have hn_pos : 0 < n := NeZero.pos n
  let ℓ : ℕ := n / (r + 1)
  have hn_eq : n = ℓ * (r + 1) := (Nat.div_mul_cancel hdvd_n).symm
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hn_eq; omega
  let ξ : K := θ * α ^ j
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hξ_pow : ξ ^ n = algebraMap F K (c : F) := by
    dsimp only [ξ]
    rw [mul_pow, hθ, ← zpow_natCast (α ^ j), ← zpow_mul, mul_comm j (n : ℤ), zpow_mul,
      zpow_natCast, hα.pow_eq_one, one_zpow, mul_one]
  have hξ0 : ξ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (NeZero.ne n)] at hξ_pow
    exact c.ne_zero ((algebraMap F K).injective (hξ_pow.symm.trans (map_zero _).symm))
  have hζ : IsPrimitiveRoot (α ^ (r + 1)) ℓ := by
    refine hα.pow hn_pos ?_
    rw [hn_eq, mul_comm]
  have hdvd_gK : X ^ ℓ - C (ξ ^ ℓ) ∣ g.map (algebraMap F K) := by
    rw [← prod_X_sub_C_mul_pow_primitiveRoot hℓ hn_eq hα ξ]
    refine Finset.prod_dvd_of_coprime (fun i₁ hi₁ i₂ hi₂ hij ↦ ?_) (fun i hi ↦ ?_)
    · apply pairwise_coprime_X_sub_C Function.injective_id
      intro hEq
      have hpow_eq : (α ^ (r + 1)) ^ i₁ = (α ^ (r + 1)) ^ i₂ :=
        mul_left_cancel₀ hξ0 (by simpa only [← pow_mul, mul_comm (r + 1)] using hEq)
      exact hij (eq_of_pow_eq_of_isPrimitiveRoot hζ
        (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hpow_eq)
    · rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact hroots i (Finset.mem_range.mp hi)
  have ⟨h, hh⟩ := hg_dvd
  have hhg : h * g = X ^ n - C (c : F) := by rw [mul_comm, ← hh]
  obtain ⟨Q₀, hQ₀⟩ := hdvd_gK
  let fK : K[X] := localityCheckPoly (ξ ^ ℓ) ℓ r
  have hfK_mul : (X ^ ℓ - C (ξ ^ ℓ)) * fK = X ^ n - C (algebraMap F K (c : F)) := by
    dsimp only [fK]
    rw [mul_localityCheckPoly, ← pow_mul, mul_comm (r + 1) ℓ, ← hn_eq, hξ_pow]
  have hh_dvd_fK : h.map (algebraMap F K) * Q₀ = fK := by
    apply mul_left_cancel₀ (monic_X_pow_sub_C (ξ ^ ℓ) hℓ.ne').ne_zero
    calc
      (X ^ ℓ - C (ξ ^ ℓ)) * (h.map (algebraMap F K) * Q₀)
          = h.map (algebraMap F K) * ((X ^ ℓ - C (ξ ^ ℓ)) * Q₀) := by ring
      _ = (h * g).map (algebraMap F K) := by rw [← hQ₀, Polynomial.map_mul]
      _ = X ^ n - C (algebraMap F K (c : F)) := by
          rw [hhg, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      _ = (X ^ ℓ - C (ξ ^ ℓ)) * fK := hfK_mul.symm
  have hker : LinearMap.ker (Algebra.linearMap F K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap F K).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K) hker
  have hφ_one : φ 1 = 1 := by
    have h1 := LinearMap.congr_fun hφ (1 : F)
    simpa using h1
  let f₀ : F[X] := mapLinearCoeff φ fK
  have hhf₀ : h * mapLinearCoeff φ Q₀ = f₀ := by
    rw [mul_mapLinearCoeff, hh_dvd_fK]
  have hf₀_coeff_rℓ : f₀.coeff (r * ℓ) = 1 := by
    dsimp only [f₀, fK]
    rw [coeff_mapLinearCoeff, coeff_localityCheckPoly _ hℓ]
    have hcond : ℓ ∣ r * ℓ ∧ (r * ℓ) / ℓ ≤ r :=
      ⟨⟨r, mul_comm r ℓ⟩, by rw [Nat.mul_div_cancel _ hℓ]⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Nat.mul_div_cancel _ hℓ, Nat.sub_self,
      pow_zero, hφ_one]
  have hf₀_deg : f₀.natDegree = r * ℓ := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
      (le_natDegree_of_ne_zero (hf₀_coeff_rℓ ▸ one_ne_zero))
    dsimp only [f₀, fK]
    rw [coeff_mapLinearCoeff, coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_localityCheckPoly hℓ]), map_zero]
  have hf₀_supp_sub : f₀.support ⊆ (Finset.range (r + 1)).image (· * ℓ) := by
    intro m hm
    have hne : f₀.coeff m ≠ 0 := mem_support_iff.mp hm
    dsimp only [f₀, fK] at hne
    rw [coeff_mapLinearCoeff, coeff_localityCheckPoly _ hℓ] at hne
    have hcond : ℓ ∣ m ∧ m / ℓ ≤ r := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, map_zero] at hne
      exact hne rfl
    exact Finset.mem_image.mpr ⟨m / ℓ, Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2),
      Nat.div_mul_cancel hcond.1⟩
  have hf₀_card : f₀.support.card ≤ r + 1 :=
    (Finset.card_le_card hf₀_supp_sub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hh0 : h.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_C ⟨g, hhg.symm⟩
  have hdual : Submodule.euclideanDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (monicReciprocal h) :=
    euclideanDual_cyclicCodeOfGenPoly_constacyclic_of_mul_eq hhg
  have hrev_dvd : monicReciprocal h ∣ f₀.reverse := by
    rw [monicReciprocal_def]
    refine ⟨C (h.coeff 0) * (mapLinearCoeff φ Q₀).reverse, ?_⟩
    have hrev := congrArg Polynomial.reverse hhf₀
    rw [reverse_mul_of_domain] at hrev
    calc
      f₀.reverse =
          (C (h.coeff 0)⁻¹ * C (h.coeff 0)) * (h.reverse * (mapLinearCoeff φ Q₀).reverse) := by
        rw [← C.map_mul, inv_mul_cancel₀ hh0, map_one, one_mul, hrev]
      _ = C (h.coeff 0)⁻¹ * h.reverse * (C (h.coeff 0) * (mapLinearCoeff φ Q₀).reverse) := by
        ring
  have hf₀_rev_deg : f₀.reverse.natDegree < n := by
    calc
      f₀.reverse.natDegree ≤ f₀.natDegree := reverse_natDegree_le f₀
      _ = r * ℓ := hf₀_deg
      _ < ℓ * (r + 1) := by nlinarith
      _ = n := hn_eq.symm
  let u₀ : Fin n → F := polyToCodeword n f₀.reverse
  have hu₀_dual : u₀ ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := by
    rw [hdual]
    have hdeg_lt : f₀.reverse.degree < (n : WithBot ℕ) := by
      by_cases h0 : f₀.reverse = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
      · rw [degree_eq_natDegree h0]; exact_mod_cast hf₀_rev_deg
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_lt hrev_dvd
  have hu₀_zero : u₀ 0 = 1 := by
    change f₀.reverse.coeff 0 = 1
    rw [coeff_zero_reverse, Polynomial.leadingCoeff, hf₀_deg, hf₀_coeff_rℓ]
  have hu₀_wt : hammingNorm u₀ ≤ r + 1 := by
    rw [hammingNorm_polyToCodeword_eq_card_support hf₀_rev_deg, card_support_reverse]
    exact hf₀_card
  have hconst_dual : IsConstacyclicCode c⁻¹ (Submodule.euclideanDual (cyclicCodeOfGenPoly n g)) :=
    isConstacyclicCode_inv_euclideanDual hg_dvd
  rw [hasBoundedLocality_iff]
  intro i
  let u_i : Fin n → F := ((constacyclicShiftEquiv F n c⁻¹) ^ (i : ℕ)) u₀
  have hu_i_dual : u_i ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly n g) :=
    hconst_dual.isQuasiTwistedCode (i : ℕ) u₀ hu₀_dual
  have hu_i_wt : hammingNorm u_i ≤ r + 1 := by
    dsimp only [u_i]
    rw [hammingNorm_constacyclicShiftEquiv_pow]
    exact hu₀_wt
  have hperm_i : ((cyclicShiftPerm n) ^ (i : ℕ)) 0 = i := by
    have hval : ∀ (k : ℕ) (x : Fin n),
        (((cyclicShiftPerm n) ^ k) x : ℕ) = ((x : ℕ) + k) % n := by
      intro k x
      induction k with
      | zero => simp [Nat.mod_eq_of_lt x.2]
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
          Nat.add_assoc]
    exact Fin.ext (by rw [hval, Fin.val_zero, zero_add, Nat.mod_eq_of_lt i.2])
  have hu_i_ne' : u_i (((cyclicShiftPerm n) ^ (i : ℕ)) 0) ≠ 0 := by
    dsimp only [u_i]
    rw [constacyclicShiftEquiv_pow_apply_shift, hu₀_zero, one_mul]
    exact Units.ne_zero _
  have hu_i_ne : u_i i ≠ 0 := by rwa [hperm_i] at hu_i_ne'
  exact ⟨u_i, hu_i_dual, hu_i_wt, hu_i_ne⟩

/-- Coordinate-locality form of `hasBoundedLocality_constacyclic_of_zpow_roots` for arbitrary
integer coset offset `j : ℤ`. -/
theorem hasLocality_constacyclic_of_zpow_roots {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n r : ℕ} [NeZero n] (hdvd_n : r + 1 ∣ n)
    {c : Fˣ} {θ α : K} (hθ : θ ^ n = algebraMap F K (c : F)) (hα : IsPrimitiveRoot α n)
    {g : F[X]} (hg_dvd : g ∣ X ^ n - C (c : F)) (j : ℤ)
    (hroots : ∀ i < n / (r + 1), aeval (θ * α ^ j * α ^ (i * (r + 1))) g = 0) :
    HasLocality (cyclicCodeOfGenPoly n g : Set (Fin n → F)) r := by
  classical
  exact (LinearCode.hasBoundedLocality_iff_hasLocality _ _).mp
    (hasBoundedLocality_constacyclic_of_zpow_roots hdvd_n hθ hα hg_dvd j hroots)

/-- If `n = ℓ * (r + 1)` (`0 < ℓ`), `μ, c : Fˣ` satisfy `(μ : F) ^ (r + 1) = (c : F)`, and
`X ^ ℓ - C μ ∣ g` with `g ∣ X ^ n - C c`, then `cyclicCodeOfGenPoly n g` has disjoint local repair
groups of locality `r`. -/
theorem hasDisjointRepairGroups_constacyclic_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {n ℓ r : ℕ} (hℓ : 0 < ℓ) (hn : n = ℓ * (r + 1)) {μ c : Fˣ}
    (hμc : (μ : F) ^ (r + 1) = (c : F)) {g : F[X]}
    (hdvd_g : X ^ ℓ - C (μ : F) ∣ g) (hg_dvd : g ∣ X ^ n - C (c : F)) :
    HasDisjointRepairGroups (cyclicCodeOfGenPoly n g) r := by
  classical
  have hn_pos : 0 < n := by
    rw [hn]
    exact Nat.mul_pos hℓ (Nat.succ_pos r)
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨q, hq⟩ := hdvd_g
  obtain ⟨h, hh⟩ := hg_dvd
  have hhg : h * g = X ^ n - C (c : F) := by
    rw [mul_comm, ← hh]
  let f : F[X] := localityCheckPoly (μ : F) ℓ r
  have hf_mul : (X ^ ℓ - C (μ : F)) * f = X ^ n - C (c : F) := by
    dsimp only [f]
    rw [mul_localityCheckPoly, hμc, hn, mul_comm ℓ (r + 1)]
  have hhf : h ∣ f := by
    refine ⟨q, ?_⟩
    have h1 : (X ^ ℓ - C (μ : F)) * f = (X ^ ℓ - C (μ : F)) * (h * q) := by
      rw [hf_mul, hh, hq]
      ring
    exact mul_left_cancel₀ (monic_X_pow_sub_C (μ : F) hℓ.ne').ne_zero h1
  have hh0 : h.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_C ⟨g, hhg.symm⟩
  have hf0 : f.coeff 0 ≠ 0 := coeff_zero_localityCheckPoly μ.ne_zero hℓ r
  have hrev_dvd : monicReciprocal h ∣ monicReciprocal f :=
    (dvd_iff_monicReciprocal_dvd hh0 hf0).mp hhf
  have hdual : Submodule.euclideanDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (monicReciprocal h) :=
    euclideanDual_cyclicCodeOfGenPoly_constacyclic_of_mul_eq hhg
  let w : Fin ℓ → (Fin n → F) :=
    fun k ↦ polyToCodeword n (X ^ (k : ℕ) * monicReciprocal f)
  have hw_dual : ∀ k : Fin ℓ, w k ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := fun k ↦ by
    rw [hdual]
    have hdeg_lt : (X ^ (k : ℕ) * monicReciprocal f).degree < (n : WithBot ℕ) := by
      have hmon : (X ^ (k : ℕ) * monicReciprocal f).Monic :=
        (monic_X_pow (k : ℕ)).mul (monic_monicReciprocal hf0)
      rw [degree_eq_natDegree hmon.ne_zero, Monic.natDegree_mul (monic_X_pow _)
        (monic_monicReciprocal hf0), natDegree_X_pow, natDegree_monicReciprocal_eq hf0,
        natDegree_localityCheckPoly hℓ]
      have hlt : (k : ℕ) + r * ℓ < n := by
        have hk : (k : ℕ) < ℓ := k.2
        have hmul : ℓ * (r + 1) = r * ℓ + ℓ := by ring
        omega
      exact_mod_cast hlt
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_lt
      (dvd_mul_of_dvd_right hrev_dvd _)
  have hw_supp : ∀ (k : Fin ℓ) (i : Fin n),
      i ∈ wordSupport (w k) ↔ (i : ℕ) % ℓ = (k : ℕ) := fun k i ↦ by
    rw [mem_wordSupport]
    change (X ^ (k : ℕ) * monicReciprocal f).coeff (i : ℕ) ≠ 0 ↔ (i : ℕ) % ℓ = (k : ℕ)
    rw [coeff_X_pow_mul']
    split_ifs with hki
    · rw [coeff_monicReciprocal_localityCheckPoly_ne_zero_iff μ.ne_zero hℓ]
      have hdiv_le : ((i : ℕ) - (k : ℕ)) / ℓ ≤ r := by
        refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hℓ).mpr ?_)
        have hi : (i : ℕ) < ℓ * (r + 1) := hn ▸ i.2
        rw [mul_comm (r + 1) ℓ]
        exact lt_of_le_of_lt (Nat.sub_le _ _) hi
      rw [and_iff_left hdiv_le]
      constructor
      · rintro ⟨s, hs⟩
        rw [mul_comm] at hs
        have hi_eq : (i : ℕ) = (k : ℕ) + s * ℓ := by omega
        rw [hi_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
      · intro hmod
        refine ⟨(i : ℕ) / ℓ, ?_⟩
        have hdm := Nat.div_add_mod (i : ℕ) ℓ
        omega
    · simp only [ne_eq, not_true_eq_false, false_iff]
      have hi_lt_ℓ : (i : ℕ) < ℓ := lt_of_lt_of_le (Nat.lt_of_not_ge hki) k.2.le
      rw [Nat.mod_eq_of_lt hi_lt_ℓ]
      omega
  have hw_wt : ∀ k : Fin ℓ, hammingNorm (w k) = r + 1 := fun k ↦ by
    rw [← card_wordSupport]
    let φ : ℕ → Fin n := fun s ↦
      if h : (k : ℕ) + s * ℓ < n then ⟨(k : ℕ) + s * ℓ, h⟩ else ⟨0, hn_pos⟩
    have hφ_lt : ∀ s ∈ Finset.range (r + 1), (k : ℕ) + s * ℓ < n := fun s hs ↦ by
      have hs_lt : s < r + 1 := Finset.mem_range.mp hs
      have hk_lt : (k : ℕ) < ℓ := k.2
      calc
        (k : ℕ) + s * ℓ < ℓ + s * ℓ := Nat.add_lt_add_right hk_lt _
        _ = ℓ * (s + 1) := by ring
        _ ≤ ℓ * (r + 1) := Nat.mul_le_mul_left ℓ hs_lt
        _ = n := hn.symm
    have hbij : Finset.image φ (Finset.range (r + 1)) = wordSupport (w k) := by
      ext i
      rw [Finset.mem_image, hw_supp]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hlt := hφ_lt s hs
        have hval : (φ s : ℕ) = (k : ℕ) + s * ℓ := by simp [φ, hlt]
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
      · intro hmod
        let s : ℕ := (i : ℕ) / ℓ
        have hs_range : s ∈ Finset.range (r + 1) := by
          rw [Finset.mem_range]
          exact (Nat.div_lt_iff_lt_mul hℓ).mpr (by rw [mul_comm, ← hn]; exact i.2)
        refine ⟨s, hs_range, Fin.ext ?_⟩
        have hlt := hφ_lt s hs_range
        have hval : (φ s : ℕ) = (k : ℕ) + s * ℓ := by simp [φ, hlt]
        rw [hval, ← hmod, mul_comm, Nat.mod_add_div]
    rw [← hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro s₁ hs₁ s₂ hs₂ hEq
    have h1 : (φ s₁ : ℕ) = (k : ℕ) + s₁ * ℓ := by simp [φ, hφ_lt s₁ hs₁]
    have h2 : (φ s₂ : ℕ) = (k : ℕ) + s₂ * ℓ := by simp [φ, hφ_lt s₂ hs₂]
    have hval := congrArg Fin.val hEq
    rw [h1, h2] at hval
    exact Nat.eq_of_mul_eq_mul_right hℓ (Nat.add_left_cancel hval)
  let S : Finset (Fin n → F) := Finset.univ.image w
  refine ⟨S, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact ⟨hw_dual k, hw_wt k⟩
  · intro u₁ hu₁ u₂ hu₂ hne
    rcases Finset.mem_image.mp hu₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨k₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    have hm₁ := (hw_supp k₁ i).mp hi₁
    have hm₂ := (hw_supp k₂ i).mp hi₂
    exact hne (congrArg w (Fin.ext (hm₁.symm.trans hm₂)))
  · intro i
    let k : Fin ℓ := ⟨(i : ℕ) % ℓ, Nat.mod_lt _ hℓ⟩
    refine ⟨w k, Finset.mem_image_of_mem w (Finset.mem_univ k), ?_⟩
    exact mem_wordSupport.mp ((hw_supp k i).mpr rfl)

/-- Under the hypotheses of `hasDisjointRepairGroups_constacyclic_of_dvd`,
`cyclicCodeOfGenPoly n g` has bounded dual-check locality `r`. -/
theorem hasBoundedLocality_constacyclic_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {n ℓ r : ℕ} (hℓ : 0 < ℓ) (hn : n = ℓ * (r + 1)) {μ c : Fˣ}
    (hμc : (μ : F) ^ (r + 1) = (c : F)) {g : F[X]}
    (hdvd_g : X ^ ℓ - C (μ : F) ∣ g) (hg_dvd : g ∣ X ^ n - C (c : F)) :
    HasBoundedLocality (cyclicCodeOfGenPoly n g) r :=
  (hasDisjointRepairGroups_constacyclic_of_dvd hℓ hn hμc hdvd_g
    hg_dvd).isLocallyRepairable.hasBoundedLocality

/-- If `n = ℓ * (r + 1)` (`0 < ℓ`), `α : K` is a primitive `n`-th root of unity,
`ξ ^ ℓ = algebraMap F K μ` with `(μ : F) ^ (r + 1) = (c : F)`, `g ∣ X ^ n - C c`, and
`g(ξ α^(i(r + 1))) = 0` for all `i < ℓ`, then `cyclicCodeOfGenPoly n g` has disjoint local repair
groups of locality `r`. -/
theorem hasDisjointRepairGroups_constacyclic_of_roots {F K : Type*} [Field F] [Field K]
    [Algebra F K] [DecidableEq F] {n ℓ r : ℕ} (hℓ : 0 < ℓ) (hn : n = ℓ * (r + 1))
    {α ξ : K} (hα : IsPrimitiveRoot α n) {μ c : Fˣ} (hξ : ξ ^ ℓ = algebraMap F K (μ : F))
    (hμc : (μ : F) ^ (r + 1) = (c : F)) {g : F[X]} (hg_dvd : g ∣ X ^ n - C (c : F))
    (hroots : ∀ i < ℓ, aeval (ξ * α ^ (i * (r + 1))) g = 0) :
    HasDisjointRepairGroups (cyclicCodeOfGenPoly n g) r := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne'] at hξ
    exact μ.ne_zero ((algebraMap F K).injective
      (hξ.symm.trans (map_zero (algebraMap F K)).symm))
  exact hasDisjointRepairGroups_constacyclic_of_dvd hℓ hn hμc
    (X_pow_sub_C_dvd_of_constacyclic_roots hℓ hn hα hξ0 hξ hroots) hg_dvd

/-- Under the hypotheses of `hasDisjointRepairGroups_constacyclic_of_roots`,
`cyclicCodeOfGenPoly n g` has bounded dual-check locality `r`. -/
theorem hasBoundedLocality_constacyclic_of_roots {F K : Type*} [Field F] [Field K]
    [Algebra F K] [DecidableEq F] {n ℓ r : ℕ} (hℓ : 0 < ℓ) (hn : n = ℓ * (r + 1))
    {α ξ : K} (hα : IsPrimitiveRoot α n) {μ c : Fˣ} (hξ : ξ ^ ℓ = algebraMap F K (μ : F))
    (hμc : (μ : F) ^ (r + 1) = (c : F)) {g : F[X]} (hg_dvd : g ∣ X ^ n - C (c : F))
    (hroots : ∀ i < ℓ, aeval (ξ * α ^ (i * (r + 1))) g = 0) :
    HasBoundedLocality (cyclicCodeOfGenPoly n g) r :=
  (hasDisjointRepairGroups_constacyclic_of_roots hℓ hn hα hξ hμc hg_dvd
    hroots).isLocallyRepairable.hasBoundedLocality

end LocalityPropositions

end Papers.arxiv_2303_06287

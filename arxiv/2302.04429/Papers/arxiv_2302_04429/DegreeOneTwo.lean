module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.ExplicitFormulas

/-!
# Explicit Siegel Series Formulas for Degrees 1 and 2

This module evaluates the explicit combinatorial Siegel series formulas `explicitSiegelZeroChi` and
`explicitSiegelSeriesChi` (and the Proposition 5.1 identity `prop51CombinatorialSum = 1`) for
degrees $n = 1$ (Theorem 6.1) and $n = 2$ (Theorem 6.2) of Masahiro Watanabe,
*On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under standard Lean
axioms. It also establishes a $\mathbb{Q}_3$ counterexample for the compiled exponent typo in the
odd-$e_1 + e_2$ formula for $S_1(B, s)^\chi$ in Theorem 6.2 and proves the sharp repaired formula.

## Main declarations

- `Papers.arxiv_2302_04429.prop51CombinatorialSum_one`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_one_self`: Proposition 5.1 at $n = 1$.
- `Papers.arxiv_2302_04429.explicitSiegelZeroChi_one`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_one_zero`: Theorem 6.1 ($n = 1$).
- `Papers.arxiv_2302_04429.prop51CombinatorialSum_two`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_self`: Proposition 5.1 at $n = 2$.
- `Papers.arxiv_2302_04429.explicitSiegelZeroChi_two_even`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_even_zero`: Theorem 6.2, $e_1 + e_2$
  even, $t = 0$.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_even_one_mul`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_even_one`: Theorem 6.2, $e_1 + e_2$
  even, $t = 1$.
- `Papers.arxiv_2302_04429.explicitSiegelZeroChi_two_odd`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_odd_zero`: Theorem 6.2, $e_1 + e_2$ odd,
  $t = 0$.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_odd_one_mul`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_odd_one`: repaired Theorem 6.2,
  $e_1 + e_2$ odd, $t = 1$.
- `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_two_odd_one_paper_ne_padicThree`:
  $\mathbb{Q}_3$ counterexample for the compiled exponent typo in Theorem 6.2 ($t = 1$,
  $e_1 + e_2$ odd).

## Source correspondence

- `main.tex` lines 1424–1442 (Section 6.1, Theorem 6.1) and lines
  1444–1479 (Section 6.2, Theorem 6.2).

## Formalization notes

- **Theorem 6.2 (`main.tex` lines 1464–1467, $S_1(B, s)^\chi$ for $e_1 + e_2$ odd)**: the final
  term inside the braces is printed as $-q^{(3/2 - s)(e_2 - e_1)}$, whereas the exact formula
  carries $-q^{(3/2 - s)(e_2 - e_1 + 1)}$ (`explicitSiegelSeriesChi_two_odd_one`, with
  $\mathbb{Q}_3$ witness `explicitSiegelSeriesChi_two_odd_one_paper_ne_padicThree` at $\pi = 3$,
  $\alpha_1 = \alpha_2 = 1$, $e = (0, 1)$, $s = 2$).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section AlgebraicHelpers

private lemma natCast_ne_zero_of_one_lt {q : ℕ} (hq : 1 < q) : (q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

/-- Nonvanishing `(q : ℂ) - 1 ≠ 0` when `1 < q`. -/
lemma natCast_sub_one_ne_zero_of_one_lt {q : ℕ} (hq : 1 < q) : (q : ℂ) - 1 ≠ 0 := by
  have h : (q : ℂ) - 1 = ((q - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma natCast_pow_sub_one_ne_zero_of_one_lt {q : ℕ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) :
    (q : ℂ) ^ m - 1 ≠ 0 := by
  have h1 : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
  have h : (q : ℂ) ^ m - 1 = ((q ^ m - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub h1.le, Nat.cast_pow, Nat.cast_one]
  rw [h]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma inv_eq_self_of_sq_eq_one {x : ℂ} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by linear_combination hx)

private lemma zpow_neg_eq_self_of_sq_eq_one {x : ℂ} (hx : x ^ 2 = 1) (k : ℤ) :
    x ^ (-k) = x ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_eq_self_of_sq_eq_one hx]

private lemma zpow_eq_one_of_sq_eq_one_of_even {x : ℂ} (hx : x ^ 2 = 1) {k : ℤ} (hk : Even k) :
    x ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, zpow_mul, show x ^ (2 : ℤ) = x ^ 2 by norm_cast, hx, one_zpow]

private lemma zpow_eq_self_of_sq_eq_one_of_odd {x : ℂ} (hx : x ^ 2 = 1) {k : ℤ} (hk : Odd k) :
    x ^ k = x := by
  rcases hk with ⟨m, rfl⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  rw [zpow_add_one₀ hx0, zpow_mul, show x ^ (2 : ℤ) = x ^ 2 by norm_cast, hx, one_zpow, one_mul]

/-- Equality `x ^ a = x ^ b` when `x ^ 2 = 1` and `Even (a - b)`. -/
lemma zpow_eq_of_sq_eq_one_of_even_sub {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ}
    (h : Even (a - b)) : x ^ a = x ^ b := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  rw [show a = b + (a - b) by omega, zpow_add₀ hx0, zpow_eq_one_of_sq_eq_one_of_even hx h,
    mul_one]

/-- Parity relation `x ^ a = x * x ^ b` when `x ^ 2 = 1` and `Odd (a - b)`. -/
lemma zpow_eq_mul_of_sq_eq_one_of_odd_sub {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ}
    (h : Odd (a - b)) : x ^ a = x * x ^ b := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  rw [show a = b + (a - b) by omega, zpow_add₀ hx0, zpow_eq_self_of_sq_eq_one_of_odd hx h,
    mul_comm]

private lemma one_lt_natCard_residueField {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : 1 < Nat.card 𝓀[F] :=
  Finite.one_lt_card

/-- Square of the uniformizer Weil constant equals `chiNegOne` when $c(\psi) = 0$. -/
lemma weilConstant_sq_uniformizer_chi {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) :
    weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 2 = chiNegOne h2u ϖ := by
  rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]
  rfl

end AlgebraicHelpers

/-! ### Degree 1 Explicit Formulas (Theorem 6.1 and Proposition 5.1) -/

section DegreeOne

private lemma involutionSet_one : involutionSet 1 = {1} := by
  ext σ
  simp only [mem_involutionSet_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by simp [h]⟩

private lemma twoCycleCount_one_perm :
    twoCycleCount (1 : Equiv.Perm (Fin 1)) = 0 := by
  simp [twoCycleCount_def]

private lemma singleton_fin_one_eq_univ (S : Finset (Fin 1)) (hS : S.Nonempty) :
    S = ({0} : Finset (Fin 1)) := by
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  rcases hS with ⟨y, hy⟩
  have hy0 : y = 0 := Subsingleton.elim y 0
  subst hy0
  simp [hy]

private lemma sigmaPartitions_one :
    sigmaPartitions 1 (1 : Equiv.Perm (Fin 1)) = {[({0} : Finset (Fin 1))]} := by
  ext L
  rw [mem_sigmaPartitions_iff, isSigmaPartition_def, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hdisj, -, huniv⟩
    cases L with
    | nil =>
      exfalso
      have h0 : (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) := Finset.mem_univ 0
      rw [← huniv] at h0
      simp at h0
    | cons S t =>
      have hS := singleton_fin_one_eq_univ S (hne S List.mem_cons_self)
      cases t with
      | nil => simp [hS]
      | cons T u =>
        exfalso
        have hT := singleton_fin_one_eq_univ T (hne T (List.mem_cons_of_mem _ List.mem_cons_self))
        have hd := (List.pairwise_cons.mp hdisj).1 T List.mem_cons_self
        rw [hS, hT, Finset.disjoint_singleton] at hd
        exact hd rfl
  · rintro rfl
    refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro S hS
      rw [List.mem_singleton.mp hS]
      exact ⟨0, Finset.mem_singleton_self 0⟩
    · intro S hS i hi
      rw [List.mem_singleton.mp hS] at hi ⊢
      simpa using hi
    · ext x
      simp [Subsingleton.elim x 0]

private lemma invariants_one :
    partitionInversion [({0} : Finset (Fin 1))] = 0 ∧
      sigmaCrossing (1 : Equiv.Perm (Fin 1)) [({0} : Finset (Fin 1))] = 0 ∧
      tailCount [({0} : Finset (Fin 1))] 0 = 1 ∧
      tailTriangular [({0} : Finset (Fin 1))] 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [partitionInversion_def]
  · simp [sigmaCrossing_def]
  · simp [tailCount_def]
  · simp [tailTriangular_def, tailCount_def]

/-- Specialization of Proposition 5.1 at degree $n = 1$: `prop51CombinatorialSum q 1 = 1` for
all $q > 1$. -/
theorem prop51CombinatorialSum_one {q : ℕ} (hq : 1 < q) :
    prop51CombinatorialSum q 1 = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hqm : (q : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero_of_one_lt hq
  rcases invariants_one with ⟨hinv, hcross, _, htt⟩
  rw [prop51CombinatorialSum_def, involutionSet_one, Finset.sum_singleton,
    sigmaPartitions_one, Finset.sum_singleton, twoCycleCount_one_perm, hinv, hcross]
  simp only [Nat.sub_zero, pow_one, add_zero, Nat.cast_zero, neg_zero, zpow_zero,
    mul_one, one_mul, List.length_singleton, Finset.range_one,
    Finset.prod_singleton, htt, show 1 * (1 + 1) / 2 = 1 by decide]
  field_simp [hq0, hqm]

/-- Specialization of `explicitSiegelSeriesChi` at $n = 1$ and $t = 1$ equals $1$ (Proposition 5.1
for $n = 1$). -/
theorem explicitSiegelSeriesChi_one_self {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 1 → 𝒪[F]ˣ)
    (e : Fin 1 → ℤ) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e s = 1 := by
  rw [explicitSiegelSeriesChi_self, prop51CombinatorialSum_one one_lt_natCard_residueField]

private lemma sum_nuIndexSet_one_eq (σ : Equiv.Perm (Fin 1)) (L : List (Finset (Fin 1)))
    (e : Fin 1 → ℤ) (g : (Fin 1 → ℤ) → ℂ) :
    (∑ ν ∈ nuIndexSet σ L 1 e, g ν) =
      ∑ v ∈ Finset.Icc (-blockLowerBound σ (L.getD 0 ∅) e) (-1), g (fun _ ↦ v) := by
  refine Finset.sum_bij (fun ν _ ↦ ν 0) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [mem_nuIndexSet_iff] at hν
    have h0 := hν.2 0
    have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
      ext m; simp [Subsingleton.elim m 0]
    simpa [hfilt] using h0
  · intro ν₁ _ ν₂ _ h
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro v hv
    refine ⟨fun _ ↦ v, mem_nuIndexSet_iff.mpr ⟨?_, ?_⟩, rfl⟩
    · intro l hl; omega
    · intro l
      rw [Subsingleton.elim l 0]
      have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
        ext m; simp [Subsingleton.elim m 0]
      simpa [hfilt] using Finset.mem_Icc.mp hv
  · intro ν _
    congr 1
    ext i
    rw [Subsingleton.elim i 0]

/-- **Theorem 6.1 (`main.tex:1428-1432`):** explicit evaluation of $S_0(B, s)^\chi$ for degree
$n = 1$ ($B = (\alpha_1 \pi^{e_1})$ with $\alpha_1 \in \mathfrak{o}_F^\times$ and $e_1 \ge 0$). -/
theorem explicitSiegelZeroChi_one {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 1 → 𝒪[F]ˣ) (e : Fin 1 → ℤ)
    (he : 0 ≤ e 0) (s : ℂ) :
    explicitSiegelZeroChi h2u hψ ϖ α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0) * chiUnit h2u ϖ (α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 - s) * ((e 0 : ℂ) + 1) - (1 / 2 : ℂ)) := by
  have hbl : blockLowerBound (1 : Equiv.Perm (Fin 1)) ({0} : Finset (Fin 1)) e = e 0 + 1 := by
    rw [blockLowerBound_of_nonempty _ ⟨0, Finset.mem_singleton_self 0⟩, Finset.inf'_singleton]
    simp
  have hodd_empty (v : ℤ) : oddNegIndexSet e (0 : Fin 1) v = ∅ := by
    ext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp [mem_oddNegIndexSet_iff]
  have hxi (v : ℤ) (hv : -e 0 - 1 ≤ v) :
      xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0 v =
        if v = -e 0 - 1 then chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ else 0 := by
    rw [xiFactorChi_def]
    dsimp only
    rw [hodd_empty]
    simp only [Finset.prod_empty, Finset.card_empty, show Even 0 from ⟨0, rfl⟩, ↓reduceIte,
      one_mul, Nat.zero_div, zero_add, pow_one]
    by_cases hv_eq : v = -e 0 - 1
    · rw [ite_eq_left hv_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right hv_eq, ite_eq_left (by omega)]
  rcases invariants_one with ⟨hinv, hcross, htc, _⟩
  rw [explicitSiegelZeroChi_def]
  dsimp only
  rw [involutionSet_one, Finset.sum_singleton, sigmaPartitions_one, Finset.sum_singleton,
    twoCycleCount_one_perm, hinv, hcross, pow_zero, pow_one, one_mul, add_zero,
    Nat.cast_zero, neg_zero, zpow_zero, one_mul, List.length_singleton,
    sum_nuIndexSet_one_eq (1 : Equiv.Perm (Fin 1)) [({0} : Finset (Fin 1))] e]
  simp only [List.getD_cons_zero, hbl]
  have hsum :
      (∑ v ∈ Finset.Icc (-(e 0 + 1)) (-1),
        ∏ l : Fin 1,
          chiNegOne h2u ϖ ^ (v * (tailCount [({0} : Finset (Fin 1))] l.val : ℤ)) *
          (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (v : ℂ) *
              (tailCount [({0} : Finset (Fin 1))] l.val : ℂ) *
              (2 * s - 1 - (tailCount [({0} : Finset (Fin 1))] l.val : ℂ)) +
            (rhoTildeTwo (1 : Equiv.Perm (Fin 1)) ([({0} : Finset (Fin 1))].getD l.val ∅) e
              (∑ _m ∈ Finset.univ.filter (· ≤ l), v) : ℂ) / 2) *
          ∏ i ∈ ([({0} : Finset (Fin 1))].getD l.val ∅).filter
              (fun i ↦ (1 : Equiv.Perm (Fin 1)) i = i),
            xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i
              (∑ _m ∈ Finset.univ.filter (· ≤ l), v)) =
        chiNegOne h2u ϖ ^ (e 0) * chiUnit h2u ϖ (α 0) *
          (Nat.card 𝓀[F] : ℂ) ^ ((1 - s) * ((e 0 : ℂ) + 1) - (1 / 2 : ℂ)) := by
    have hmem : -(e 0 + 1) ∈ Finset.Icc (-(e 0 + 1)) (-1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single (-(e 0 + 1))]
    · have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 1)) ({0} : Finset (Fin 1)) e (-(e 0 + 1)) =
          -1 := by
        rw [rhoTildeTwo_def, Finset.sum_singleton, Fin.sum_univ_one,
          sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 1))) rfl 0]
        simp
      have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
        ext m; simp [Subsingleton.elim m 0]
      simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero,
        htc, Nat.cast_one, mul_one, Equiv.Perm.coe_one, id_eq, Finset.filter_true,
        Finset.prod_singleton, hfilt, Finset.sum_singleton, hrho, Int.cast_neg, Int.cast_one,
        hxi (-(e 0 + 1)) (by omega), ite_eq_left (by omega : -(e 0 + 1) = -e 0 - 1)]
      have hchi : chiNegOne h2u ϖ ^ (-(e 0 + 1)) * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) =
          chiNegOne h2u ϖ ^ (e 0) * chiUnit h2u ϖ (α 0) := by
        rw [show -(e 0 + 1) = -e 0 - 1 by omega,
          zpow_sub_one₀ (chiNegOne_ne_zero h2u ϖ),
          zpow_neg_eq_self_of_sq_eq_one (chiNegOne_sq h2u ϖ),
          inv_eq_self_of_sq_eq_one (chiNegOne_sq h2u ϖ)]
        have hc2 := chiNegOne_sq h2u ϖ
        linear_combination (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0)) * hc2
      have hexp : (1 / 2 : ℂ) * -((e 0 + 1 : ℤ) : ℂ) * (2 * s - 1 - 1) + -1 / 2 =
          (1 - s) * ((e 0 : ℂ) + 1) - 1 / 2 := by
        push_cast; ring
      rw [hexp]
      linear_combination (Nat.card 𝓀[F] : ℂ) ^ ((1 - s) * ((e 0 : ℂ) + 1) - 1 / 2) * hchi
    · intro v hv hne
      have hv1 : -e 0 - 1 ≤ v := by
        have := (Finset.mem_Icc.mp hv).1
        omega
      have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
        ext m; simp [Subsingleton.elim m 0]
      simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero,
        Equiv.Perm.coe_one, id_eq, Finset.filter_true, Finset.prod_singleton, hfilt,
        Finset.sum_singleton, hxi v hv1, ite_eq_right (by omega : v ≠ -e 0 - 1), mul_zero]
    · intro habs; exact (habs hmem).elim
  rw [hsum, mul_assoc, mul_assoc, mul_assoc]

/-- Specialization of `explicitSiegelSeriesChi` at $n = 1$ and $t = 0$ (Theorem 6.1). -/
theorem explicitSiegelSeriesChi_one_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 1 → 𝒪[F]ˣ)
    (e : Fin 1 → ℤ) (he : 0 ≤ e 0) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ 0 α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0) * chiUnit h2u ϖ (α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 - s) * ((e 0 : ℂ) + 1) - (1 / 2 : ℂ)) := by
  rw [explicitSiegelSeriesChi_zero, explicitSiegelZeroChi_one h2u hψ ϖ α e he s]

end DegreeOne

/-! ### Degree 2 Partition Enumeration and Invariants -/

section DegreeTwoSetup

/-- Enumeration of involutions in $\mathfrak{S}_2$. -/
lemma involutionSet_two :
    involutionSet 2 = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext σ
  simp only [mem_involutionSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 (σ 0) with h0 | h0
    · left
      refine Equiv.Perm.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at h1
        rcases hfin2 (σ 1) with h1' | h1' <;> [exact (h1 h1').elim; exact h1']
    · right
      refine Equiv.Perm.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at h1
        rcases hfin2 (σ 1) with h1' | h1' <;> [exact h1'; exact (h1 h1').elim]
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> rfl

/-- Distinctness of the identity and transposition in $\mathfrak{S}_2$. -/
lemma one_ne_swap_two : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
  intro h
  have h0 := Equiv.Perm.ext_iff.mp h 0
  simp at h0

private lemma finset_two_cases (S : Finset (Fin 2)) (hS : S.Nonempty) :
    S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · exfalso
    rcases hS with ⟨x, hx⟩
    fin_cases x <;> contradiction

private lemma finset_two_eq_univ_of_swap_stable {S : Finset (Fin 2)} (hS : S.Nonempty)
    (hstab : ∀ i ∈ S, Equiv.swap (0 : Fin 2) 1 i ∈ S) :
    S = ({0, 1} : Finset (Fin 2)) := by
  rcases finset_two_cases S hS with rfl | rfl | rfl
  · exfalso; exact absurd (hstab 0 (Finset.mem_singleton_self 0)) (by decide)
  · exfalso; exact absurd (hstab 1 (Finset.mem_singleton_self 1)) (by decide)
  · rfl

/-- Ordered $\sigma$-stable partitions for the transposition in $\mathfrak{S}_2$. -/
lemma sigmaPartitions_two_swap :
    sigmaPartitions 2 (Equiv.swap (0 : Fin 2) 1) = {[({0, 1} : Finset (Fin 2))]} := by
  ext L
  rw [mem_sigmaPartitions_iff, isSigmaPartition_def, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hdisj, hstab, huniv⟩
    cases L with
    | nil =>
      exfalso
      have h0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
      rw [← huniv] at h0
      simp at h0
    | cons S t =>
      have hS := finset_two_eq_univ_of_swap_stable (hne S List.mem_cons_self)
        (hstab S List.mem_cons_self)
      cases t with
      | nil => simp [hS]
      | cons T u =>
        exfalso
        have hT := finset_two_eq_univ_of_swap_stable
          (hne T (List.mem_cons_of_mem _ List.mem_cons_self))
          (hstab T (List.mem_cons_of_mem _ List.mem_cons_self))
        have hd := (List.pairwise_cons.mp hdisj).1 T List.mem_cons_self
        rw [hS, hT] at hd
        exact absurd hd (by decide)
  · rintro rfl
    refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro S hS
      rw [List.mem_singleton.mp hS]
      exact ⟨0, by simp⟩
    · intro S hS i hi
      rw [List.mem_singleton.mp hS] at hi ⊢
      fin_cases i <;> simp
    · ext x; fin_cases x <;> simp

/-- Ordered $\sigma$-stable partitions for the identity in $\mathfrak{S}_2$. -/
lemma sigmaPartitions_two_one :
    sigmaPartitions 2 (1 : Equiv.Perm (Fin 2)) =
      {[({0} : Finset (Fin 2)), {1}], [({0, 1} : Finset (Fin 2))],
        [({1} : Finset (Fin 2)), {0}]} := by
  ext L
  rw [mem_sigmaPartitions_iff, isSigmaPartition_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hdisj, -, huniv⟩
    cases L with
    | nil =>
      exfalso
      have h0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
      rw [← huniv] at h0
      simp at h0
    | cons S t =>
      cases t with
      | nil =>
        right; left
        have hun : S = Finset.univ := by simpa using huniv
        rw [hun]
        congr 1
      | cons T u =>
        cases u with
        | nil =>
          have hd : Disjoint S T := (List.pairwise_cons.mp hdisj).1 T List.mem_cons_self
          have hSn := hne S List.mem_cons_self
          have hTn := hne T (List.mem_cons_of_mem _ List.mem_cons_self)
          rcases finset_two_cases S hSn with rfl | rfl | rfl <;>
            rcases finset_two_cases T hTn with rfl | rfl | rfl
          · exact absurd hd (by decide)
          · left; rfl
          · exact absurd hd (by decide)
          · right; right; rfl
          · exact absurd hd (by decide)
          · exact absurd hd (by decide)
          · exact absurd hd (by decide)
          · exact absurd hd (by decide)
          · exact absurd hd (by decide)
        | cons U v =>
          exfalso
          have hpw1 := List.pairwise_cons.mp hdisj
          have hpw2 := List.pairwise_cons.mp hpw1.2
          have hdST : Disjoint S T := hpw1.1 T List.mem_cons_self
          have hdSU : Disjoint S U := hpw1.1 U (List.mem_cons_of_mem _ List.mem_cons_self)
          have hdTU : Disjoint T U := hpw2.1 U List.mem_cons_self
          have hSn := hne S List.mem_cons_self
          have hTn := hne T (List.mem_cons_of_mem _ List.mem_cons_self)
          have hUn := hne U (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          rcases finset_two_cases S hSn with rfl | rfl | rfl <;>
            rcases finset_two_cases T hTn with rfl | rfl | rfl <;>
            rcases finset_two_cases U hUn with rfl | rfl | rfl <;>
            first
            | exact absurd hdST (by decide)
            | exact absurd hdSU (by decide)
            | exact absurd hdTU (by decide)
  · rintro (rfl | rfl | rfl)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS
        · exact ⟨0, by simp⟩
        · rw [List.mem_singleton.mp hS]; exact ⟨1, by simp⟩
      · rw [List.pairwise_cons]
        exact ⟨fun T hT ↦ by rw [List.mem_singleton.mp hT]; decide, List.pairwise_singleton _ _⟩
      · intro S _ i hi; simpa using hi
      · ext x; fin_cases x <;> simp
    · refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro S hS; rw [List.mem_singleton.mp hS]; exact ⟨0, by simp⟩
      · intro S _ i hi; simpa using hi
      · ext x; fin_cases x <;> simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS
        · exact ⟨1, by simp⟩
        · rw [List.mem_singleton.mp hS]; exact ⟨0, by simp⟩
      · rw [List.pairwise_cons]
        exact ⟨fun T hT ↦ by rw [List.mem_singleton.mp hT]; decide, List.pairwise_singleton _ _⟩
      · intro S _ i hi; simpa using hi
      · ext x; fin_cases x <;> simp

/-- Pairwise distinctness of the three ordered partitions of `Fin 2`. -/
lemma two_partitions_distinct :
    ([({0} : Finset (Fin 2)), {1}] ≠ [({0, 1} : Finset (Fin 2))]) ∧
      ([({0} : Finset (Fin 2)), {1}] ≠ [({1} : Finset (Fin 2)), {0}]) ∧
      ([({0, 1} : Finset (Fin 2))] ≠ [({1} : Finset (Fin 2)), {0}]) := by
  refine ⟨by decide, by decide, by decide⟩

/-- `twoCycleCount` of the identity permutation on `Fin 2`. -/
lemma twoCycleCount_two_one : twoCycleCount (1 : Equiv.Perm (Fin 2)) = 0 := by
  simp [twoCycleCount_def]

private lemma twoCycleCount_two_swap :
    twoCycleCount (Equiv.swap (0 : Fin 2) 1) = 1 := by
  rw [twoCycleCount_def]
  have hf : (Finset.univ.filter fun i : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 i ≠ i) =
      ({0, 1} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp
  rw [hf]; decide

/-- `partitionInversion` and `sigmaCrossing` values for the four `(σ, L)` pairs in degree 2. -/
lemma invariants_two_parts :
    partitionInversion [({0} : Finset (Fin 2)), {1}] = 1 ∧
      partitionInversion [({0, 1} : Finset (Fin 2))] = 0 ∧
      partitionInversion [({1} : Finset (Fin 2)), {0}] = 0 ∧
      sigmaCrossing (1 : Equiv.Perm (Fin 2)) [({0} : Finset (Fin 2)), {1}] = 0 ∧
      sigmaCrossing (1 : Equiv.Perm (Fin 2)) [({0, 1} : Finset (Fin 2))] = 0 ∧
      sigmaCrossing (1 : Equiv.Perm (Fin 2)) [({1} : Finset (Fin 2)), {0}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 2) 1) [({0, 1} : Finset (Fin 2))] = 0 := by
  simp only [partitionInversion_def, sigmaCrossing_def, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hf : (({0, 1} : Finset (Fin 2)) ×ˢ ({0, 1} : Finset (Fin 2))).filter
      (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2 ∧ p.2 < Equiv.swap 0 1 p.1 ∧
        Equiv.swap 0 1 p.2 < Equiv.swap 0 1 p.1) = ∅ := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  simp [hf]

/-- `tailCount` evaluations for the ordered partitions of `Fin 2`. -/
lemma tailCounts_two :
    tailCount [({0} : Finset (Fin 2)), {1}] 0 = 2 ∧
      tailCount [({0} : Finset (Fin 2)), {1}] 1 = 1 ∧
      tailCount [({0} : Finset (Fin 2)), {1}] 2 = 0 ∧
      tailCount [({1} : Finset (Fin 2)), {0}] 0 = 2 ∧
      tailCount [({1} : Finset (Fin 2)), {0}] 1 = 1 ∧
      tailCount [({1} : Finset (Fin 2)), {0}] 2 = 0 ∧
      tailCount [({0, 1} : Finset (Fin 2))] 0 = 2 ∧
      tailCount [({0, 1} : Finset (Fin 2))] 1 = 0 := by
  simp [tailCount_def]

/-- `tailTriangular` evaluations for the ordered partitions of `Fin 2`. -/
lemma tailTriangulars_two :
    tailTriangular [({0} : Finset (Fin 2)), {1}] 0 = 3 ∧
      tailTriangular [({0} : Finset (Fin 2)), {1}] 1 = 1 ∧
      tailTriangular [({1} : Finset (Fin 2)), {0}] 0 = 3 ∧
      tailTriangular [({1} : Finset (Fin 2)), {0}] 1 = 1 ∧
      tailTriangular [({0, 1} : Finset (Fin 2))] 0 = 3 := by
  simp [tailTriangular_def, tailCount_def]

end DegreeTwoSetup

/-! ### Proposition 5.1 at Degree 2 -/

section DegreeTwoProp51

/-- Specialization of Proposition 5.1 at degree $n = 2$: `prop51CombinatorialSum q 2 = 1` for
all $q > 1$. -/
theorem prop51CombinatorialSum_two {q : ℕ} (hq : 1 < q) :
    prop51CombinatorialSum q 2 = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hq1 : (q : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero_of_one_lt hq
  have hq3 : (q : ℂ) ^ 3 - 1 ≠ 0 := natCast_pow_sub_one_ne_zero_of_one_lt hq (by decide)
  rcases two_partitions_distinct with ⟨h12, h13, h23⟩
  rcases invariants_two_parts with ⟨hinv1, hinv2, hinv3, hcr1, hcr2, hcr3, hcrs⟩
  rcases tailTriangulars_two with ⟨htt10, htt11, htt30, htt31, htt20⟩
  rw [prop51CombinatorialSum_def, involutionSet_two, Finset.sum_pair one_ne_swap_two,
    sigmaPartitions_two_one, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23, sigmaPartitions_two_swap, Finset.sum_singleton,
    twoCycleCount_two_one, twoCycleCount_two_swap, hinv1, hinv2, hinv3, hcr1, hcr2, hcr3, hcrs]
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_zero, neg_zero, zpow_zero,
    one_mul, mul_one, add_zero, zero_add, Nat.cast_one, zpow_neg_one, List.length_cons,
    List.length_nil, show 1 + 1 = 2 by rfl, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, htt10, htt11, htt20, htt30, htt31, show 2 * (2 + 1) / 2 = 3 by decide]
  field_simp [hq0, hq1, hq3]
  ring

/-- Specialization of `explicitSiegelSeriesChi` at $n = 2$ and $t = 2$ equals $1$ (Proposition 5.1
for $n = 2$). -/
theorem explicitSiegelSeriesChi_two_self {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (s : ℂ) :
    explicitSiegelSeriesChi h2u hψ ϖ 2 α e s = 1 := by
  rw [explicitSiegelSeriesChi_self, prop51CombinatorialSum_two one_lt_natCard_residueField]

end DegreeTwoProp51

/-! ### Degree 2 Invariants and Term Evaluations for Theorem 6.2 -/

section DegreeTwoTerms

/-- Collapse sum over `nuIndexSet` of length 1 in degree 2. -/
lemma sum_nuIndexSet_two_len1 (σ : Equiv.Perm (Fin 2)) (L : List (Finset (Fin 2)))
    (e : Fin 2 → ℤ) (g : (Fin 1 → ℤ) → ℂ) :
    (∑ ν ∈ nuIndexSet σ L 1 e, g ν) =
      ∑ v ∈ Finset.Icc (-blockLowerBound σ (L.getD 0 ∅) e) (-1), g (fun _ ↦ v) := by
  refine Finset.sum_bij (fun ν _ ↦ ν 0) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [mem_nuIndexSet_iff] at hν
    have h0 := hν.2 0
    have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
      ext m; simp [Subsingleton.elim m 0]
    simpa [hfilt] using h0
  · intro ν₁ _ ν₂ _ h
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro v hv
    refine ⟨fun _ ↦ v, mem_nuIndexSet_iff.mpr ⟨?_, ?_⟩, rfl⟩
    · intro l hl; omega
    · intro l
      rw [Subsingleton.elim l 0]
      have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
        ext m; simp [Subsingleton.elim m 0]
      simpa [hfilt] using Finset.mem_Icc.mp hv
  · intro ν _
    congr 1
    ext i
    rw [Subsingleton.elim i 0]

private lemma oddNegIndexSet_two_zero (e : Fin 2 → ℤ) {lam : ℤ} (hlam : -e 1 - 2 ≤ lam) :
    oddNegIndexSet e (0 : Fin 2) lam = ∅ := by
  ext k
  fin_cases k
  · simp [mem_oddNegIndexSet_iff]
  · simp only [mem_oddNegIndexSet_iff, Finset.notMem_empty, iff_false]
    change ¬ (((1 : Fin 2) < 0 ∧ e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)) ∨
      ((0 : Fin 2) < 1 ∧ e 1 + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)))
    rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
    · exact absurd h1 (by decide)
    · omega

/-- Vanishing of `oddNegIndexSet e 1 lam` when `0 ≤ e 0 + lam`. -/
lemma oddNegIndexSet_two_one_empty_of_nonneg (e : Fin 2 → ℤ) {lam : ℤ}
    (hlam : 0 ≤ e 0 + lam) : oddNegIndexSet e (1 : Fin 2) lam = ∅ := by
  ext k
  fin_cases k
  · simp only [mem_oddNegIndexSet_iff, Finset.notMem_empty, iff_false]
    change ¬ (((0 : Fin 2) < 1 ∧ e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) ∨
      ((1 : Fin 2) < 0 ∧ e 0 + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)))
    rintro (⟨_, h1, _⟩ | ⟨h2, _⟩)
    · omega
    · exact absurd h2 (by decide)
  · simp [mem_oddNegIndexSet_iff]

/-- Evaluation of `oddNegIndexSet e 1 lam` when `e 0 + lam < 0`. -/
lemma oddNegIndexSet_two_one_of_neg (e : Fin 2 → ℤ) {lam : ℤ}
    (hlam : e 0 + lam < 0) :
    oddNegIndexSet e (1 : Fin 2) lam = if Odd (e 0 - lam) then {0} else ∅ := by
  split_ifs with hodd
  · ext k
    fin_cases k
    · simp only [mem_oddNegIndexSet_iff, Finset.mem_singleton]
      change (((0 : Fin 2) < 1 ∧ e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) ∨
        ((1 : Fin 2) < 0 ∧ e 0 + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam))) ↔ (0 : Fin 2) = 0
      refine iff_of_true (Or.inl ⟨by decide, hlam, ?_⟩) rfl
      rwa [← even_iff_two_dvd, Int.not_even_iff_odd]
    · simp [mem_oddNegIndexSet_iff]
  · ext k
    fin_cases k
    · simp only [mem_oddNegIndexSet_iff, Finset.notMem_empty, iff_false]
      change ¬ (((0 : Fin 2) < 1 ∧ e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) ∨
        ((1 : Fin 2) < 0 ∧ e 0 + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)))
      rintro (⟨_, _, hndvd⟩ | ⟨h1, _⟩)
      · exact hodd (Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hndvd))
      · exact absurd h1 (by decide)
    · simp [mem_oddNegIndexSet_iff]

/-- Evaluation of `xiFactorChi` at index `0` in degree 2 for `lam ≥ -e 0 - 1` and
`lam ≥ -e 1 - 2`. -/
lemma xiFactorChi_two_zero_of_ge {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) {lam : ℤ} (hlam0 : -e 0 - 1 ≤ lam)
    (hlam1 : -e 1 - 2 ≤ lam) :
    xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0 lam =
      if lam = -e 0 - 1 then chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ else 0 := by
  rw [xiFactorChi_def]
  dsimp only
  rw [oddNegIndexSet_two_zero e hlam1]
  simp only [Finset.prod_empty, Finset.card_empty, show Even 0 from ⟨0, rfl⟩, ↓reduceIte,
    one_mul, Nat.zero_div, zero_add, pow_one]
  by_cases hlam_eq : lam = -e 0 - 1
  · rw [ite_eq_left hlam_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right hlam_eq, ite_eq_left (by omega)]

private lemma blockLowerBound_two_swap (e : Fin 2 → ℤ) (he01 : e 0 ≤ e 1) :
    blockLowerBound (Equiv.swap (0 : Fin 2) 1) ({0, 1} : Finset (Fin 2)) e = e 0 := by
  have hne : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
  rw [blockLowerBound_of_nonempty _ hne]
  have h0 : (0 : Fin 2) < Equiv.swap (0 : Fin 2) 1 0 := by decide
  refine le_antisymm ?_ ?_
  · have hmem : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
    exact (Finset.inf'_le (f := fun i : Fin 2 ↦
      if i < Equiv.swap (0 : Fin 2) 1 i then e i else e i + 1) hmem).trans (by simp)
  · refine Finset.le_inf' hne _ fun i hi ↦ ?_
    fin_cases i
    · simp
    · simp; omega

private lemma blockLowerBound_two_univ (e : Fin 2 → ℤ) (he01 : e 0 ≤ e 1) :
    blockLowerBound (1 : Equiv.Perm (Fin 2)) ({0, 1} : Finset (Fin 2)) e = e 0 + 1 := by
  have hne : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
  rw [blockLowerBound_of_nonempty _ hne]
  have h0 : ¬ ((0 : Fin 2) < (1 : Equiv.Perm (Fin 2)) 0) := by decide
  refine le_antisymm ?_ ?_
  · have hmem : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
    exact (Finset.inf'_le (f := fun i : Fin 2 ↦
      if i < (1 : Equiv.Perm (Fin 2)) i then e i else e i + 1) hmem).trans (by simp)
  · refine Finset.le_inf' hne _ fun i hi ↦ ?_
    fin_cases i
    · simp
    · simp; omega

/-- Auxiliary degree-two lemma `blockLowerBound_two_single`. -/
lemma blockLowerBound_two_single (i : Fin 2) (e : Fin 2 → ℤ) :
    blockLowerBound (1 : Equiv.Perm (Fin 2)) ({i} : Finset (Fin 2)) e = e i + 1 := by
  rw [blockLowerBound_of_nonempty _ ⟨i, Finset.mem_singleton_self i⟩, Finset.inf'_singleton]
  simp

private lemma sigmaShift_swap_vals :
    sigmaShift (Equiv.swap (0 : Fin 2) 1) 0 0 = 0 ∧
      sigmaShift (Equiv.swap (0 : Fin 2) 1) 0 1 = 1 ∧
      sigmaShift (Equiv.swap (0 : Fin 2) 1) 1 0 = 0 ∧
      sigmaShift (Equiv.swap (0 : Fin 2) 1) 1 1 = 1 := by
  rw [sigmaShift_def, sigmaShift_def, sigmaShift_def, sigmaShift_def]
  decide

private lemma rhoTildeTwo_two_swap (e : Fin 2 → ℤ) (he01 : e 0 ≤ e 1) {lam : ℤ}
    (hlam : -e 0 ≤ lam) :
    rhoTildeTwo (Equiv.swap (0 : Fin 2) 1) ({0, 1} : Finset (Fin 2)) e lam = 0 := by
  rw [rhoTildeTwo_def, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  rcases sigmaShift_swap_vals with ⟨hs00, hs01, hs10, hs11⟩
  simp only [Fin.sum_univ_two, hs00, hs01, hs10, hs11]
  omega

/-- Auxiliary degree-two lemma `rhoTildeTwo_two_one_zero`. -/
lemma rhoTildeTwo_two_one_zero (e : Fin 2 → ℤ) (he01 : e 0 ≤ e 1) :
    rhoTildeTwo (1 : Equiv.Perm (Fin 2)) ({0} : Finset (Fin 2)) e (-e 0 - 1) = -1 := by
  rw [rhoTildeTwo_def, Finset.sum_singleton, Fin.sum_univ_two,
    sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 2))) rfl 0,
    sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 2))) rfl 1]
  simp only [le_rfl, ↓reduceIte, show ¬ ((1 : Fin 2) ≤ 0) by decide]
  omega

private lemma rhoTildeTwo_two_one_univ_eq (e : Fin 2 → ℤ) (he01 : e 0 = e 1) :
    rhoTildeTwo (1 : Equiv.Perm (Fin 2)) ({0, 1} : Finset (Fin 2)) e (-e 0 - 1) = -3 := by
  rw [rhoTildeTwo_def, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Fin.sum_univ_two, sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 2))) rfl]
  simp only [le_rfl, ↓reduceIte, show ¬ ((1 : Fin 2) ≤ 0) by decide,
    show (0 : Fin 2) ≤ 1 by decide]
  omega

private lemma rhoTildeTwo_two_one_univ_lt (e : Fin 2 → ℤ) (he01 : e 0 < e 1) :
    rhoTildeTwo (1 : Equiv.Perm (Fin 2)) ({0, 1} : Finset (Fin 2)) e (-e 0 - 1) = -2 := by
  rw [rhoTildeTwo_def, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Fin.sum_univ_two, sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 2))) rfl]
  simp only [le_rfl, ↓reduceIte, show ¬ ((1 : Fin 2) ≤ 0) by decide,
    show (0 : Fin 2) ≤ 1 by decide]
  omega

/-- Auxiliary degree-two lemma `rhoTildeTwo_two_one_one`. -/
lemma rhoTildeTwo_two_one_one (e : Fin 2 → ℤ) {lam : ℤ} (hlam : lam ≤ -e 0) :
    rhoTildeTwo (1 : Equiv.Perm (Fin 2)) ({1} : Finset (Fin 2)) e lam =
      (e 0 + lam) + min (e 1 + lam) 0 := by
  rw [rhoTildeTwo_def, Finset.sum_singleton, Fin.sum_univ_two,
    sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 2))) rfl 0,
    sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 2))) rfl 1]
  simp only [show (0 : Fin 2) ≤ 1 by decide, ↓reduceIte, le_rfl, add_zero]
  omega

private lemma cpow_pair4_term {q : ℕ} (hq : 1 < q) (s : ℂ) (i : ℕ) :
    (1 - (q : ℂ)⁻¹) * (q : ℂ) ^ (-1 : ℤ) *
        (q : ℂ) ^ ((1 / 2 : ℂ) * ((-i : ℤ) : ℂ) * (2 : ℂ) * (2 * s - 1 - 2) + 0 / 2) =
      ((q : ℂ) - 1) * (q : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2) := by
  have hq0 : (q : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hpow : (q : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2) =
      (q : ℂ) ^ (-2 : ℂ) * (q : ℂ) ^ ((3 - 2 * s) * (i : ℂ)) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1; ring
  have hq2 : (q : ℂ) ^ (-2 : ℂ) = (q : ℂ)⁻¹ * (q : ℂ)⁻¹ := by
    rw [show (-2 : ℂ) = -1 + -1 by ring, Complex.cpow_add _ _ hq0, Complex.cpow_neg_one]
  have h1 : (1 - (q : ℂ)⁻¹) * (q : ℂ) ^ (-1 : ℤ) = ((q : ℂ) - 1) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) := by
    rw [zpow_neg_one]
    field_simp [hq0]
  rw [hpow, hq2, ← mul_assoc, ← h1]
  congr 1
  rw [Int.cast_neg, Int.cast_natCast]
  congr 1
  ring

/-- Auxiliary degree-two lemma `pair4_zero_sum`. -/
lemma pair4_zero_sum {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (s : ℂ) :
    ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ twoCycleCount (Equiv.swap (0 : Fin 2) 1) *
        ∑ L ∈ sigmaPartitions 2 (Equiv.swap (0 : Fin 2) 1),
          (Nat.card 𝓀[F] : ℂ) ^ (-((twoCycleCount (Equiv.swap (0 : Fin 2) 1) +
              partitionInversion L + sigmaCrossing (Equiv.swap (0 : Fin 2) 1) L : ℕ) : ℤ)) *
          ∑ ν ∈ nuIndexSet (Equiv.swap (0 : Fin 2) 1) L L.length e,
            ∏ l : Fin L.length,
              let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
              chiNegOne h2u ϖ ^ (ν l * (tailCount L l.val : ℤ)) *
              (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                  (2 * s - 1 - (tailCount L l.val : ℂ)) +
                (rhoTildeTwo (Equiv.swap (0 : Fin 2) 1) (L.getD l.val ∅) e lam : ℂ) / 2) *
              ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ Equiv.swap (0 : Fin 2) 1 i = i),
                xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) =
      ((Nat.card 𝓀[F] : ℂ) - 1) *
        ∑ i ∈ Finset.Icc 1 (e 0).toNat, (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  rcases invariants_two_parts with ⟨_, _, _, _, _, _, hcrs⟩
  rcases tailCounts_two with ⟨_, _, _, _, _, _, htc2, _⟩
  have hpi : partitionInversion [({0, 1} : Finset (Fin 2))] = 0 := by
    simp [partitionInversion_def]
  rw [sigmaPartitions_two_swap, Finset.sum_singleton, twoCycleCount_two_swap, hpi, hcrs]
  simp only [pow_one, add_zero, Nat.cast_one, List.length_singleton,
    sum_nuIndexSet_two_len1 (Equiv.swap (0 : Fin 2) 1) [({0, 1} : Finset (Fin 2))] e]
  rw [List.getD_cons_zero, blockLowerBound_two_swap e he01, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine (Finset.sum_bij (s := Finset.Icc 1 (e 0).toNat) (t := Finset.Icc (-e 0) (-1))
    (fun (i : ℕ) _ ↦ -(i : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h; omega
  · intro v hv
    have hv' := Finset.mem_Icc.mp hv
    refine ⟨(-v).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
      ext m; simp [Subsingleton.elim m 0]
    have hfix : (({0, 1} : Finset (Fin 2)).filter
        fun k ↦ Equiv.swap (0 : Fin 2) 1 k = k) = ∅ := by
      decide
    have hchi : chiNegOne h2u ϖ ^ (-(i : ℤ) * 2) = 1 := by
      rw [neg_mul, zpow_neg_eq_self_of_sq_eq_one (chiNegOne_sq h2u ϖ), mul_comm, zpow_mul,
        show (chiNegOne h2u ϖ ^ (2 : ℤ)) = chiNegOne h2u ϖ ^ 2 by norm_cast,
        chiNegOne_sq h2u ϖ, one_zpow]
    simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero, htc2,
      Nat.cast_ofNat, hfilt, Finset.sum_singleton, hfix, Finset.prod_empty, mul_one,
      rhoTildeTwo_two_swap e he01 (by omega : -e 0 ≤ -(i : ℤ)), Int.cast_zero, hchi, one_mul]
    rw [← mul_assoc]
    exact (cpow_pair4_term hq s i).symm

/-- Auxiliary degree-two lemma `pair2_zero_sum`. -/
lemma pair2_zero_sum {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (s : ℂ) :
    ((Nat.card 𝓀[F] : ℂ) ^ (-((twoCycleCount (1 : Equiv.Perm (Fin 2)) +
          partitionInversion [({0, 1} : Finset (Fin 2))] +
          sigmaCrossing (1 : Equiv.Perm (Fin 2)) [({0, 1} : Finset (Fin 2))] : ℕ) : ℤ)) *
        ∑ ν ∈ nuIndexSet (1 : Equiv.Perm (Fin 2)) [({0, 1} : Finset (Fin 2))]
            ([({0, 1} : Finset (Fin 2))].length) e,
          ∏ l : Fin ([({0, 1} : Finset (Fin 2))].length),
            let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
            chiNegOne h2u ϖ ^ (ν l * (tailCount [({0, 1} : Finset (Fin 2))] l.val : ℤ)) *
            (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) *
                (tailCount [({0, 1} : Finset (Fin 2))] l.val : ℂ) *
                (2 * s - 1 - (tailCount [({0, 1} : Finset (Fin 2))] l.val : ℂ)) +
              (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) ([({0, 1} : Finset (Fin 2))].getD l.val ∅)
                e lam : ℂ) / 2) *
            ∏ i ∈ ([({0, 1} : Finset (Fin 2))].getD l.val ∅).filter
                (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) =
      if e 0 = e 1 then
        -(Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * ((e 0 : ℂ) + 1) - 2)
      else
        ((Nat.card 𝓀[F] : ℂ) - 1) *
          (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * ((e 0 : ℂ) + 1) - 2) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  rcases invariants_two_parts with ⟨_, hinv2, _, _, hcr2, _, _⟩
  rcases tailCounts_two with ⟨_, _, _, _, _, _, htc2, _⟩
  rw [twoCycleCount_two_one, hinv2, hcr2]
  simp only [add_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul, List.length_singleton]
  rw [sum_nuIndexSet_two_len1 (1 : Equiv.Perm (Fin 2)) [({0, 1} : Finset (Fin 2))] e,
    List.getD_cons_zero, blockLowerBound_two_univ e he01,
    show -(e 0 + 1) = -e 0 - 1 by omega]
  have hmem : -e 0 - 1 ∈ Finset.Icc (-e 0 - 1) (-1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single (-e 0 - 1)]
  · have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
      ext m; simp [Subsingleton.elim m 0]
    have hfix : (({0, 1} : Finset (Fin 2)).filter
        fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {0, 1} := by
      decide
    have hchi : chiNegOne h2u ϖ ^ ((-e 0 - 1) * 2) = 1 := by
      rw [mul_comm, zpow_mul,
        show (chiNegOne h2u ϖ ^ (2 : ℤ)) = chiNegOne h2u ϖ ^ 2 by norm_cast,
        chiNegOne_sq h2u ϖ, one_zpow]
    have hxi0 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0
        (-e 0 - 1) = chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ := by
      rw [xiFactorChi_two_zero_of_ge h2u ϖ α e le_rfl (by omega), ite_eq_left rfl]
    have hB1 : oddNegIndexSet e (1 : Fin 2) (-e 0 - 1) = {0} := by
      rw [oddNegIndexSet_two_one_of_neg e (by omega)]
      exact ite_eq_left ⟨e 0, by omega⟩
    simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero, htc2, Nat.cast_ofNat,
      hfilt, Finset.sum_singleton, hchi, one_mul, hfix,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hxi0]
    by_cases heq : e 0 = e 1
    · rw [ite_eq_left heq, rhoTildeTwo_two_one_univ_eq e heq]
      have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1
          (-e 0 - 1) =
          -(chiUnit h2u ϖ (α 0) * (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) * chiNegOne h2u ϖ) := by
        rw [xiFactorChi_def]
        dsimp only
        rw [hB1, show e 1 + (-e 0 - 1) = -1 by omega]
        norm_num [Finset.prod_singleton, Finset.card_singleton]
        ring
      rw [hxi1]
      have hc0 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
      have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
      have hprod : (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) *
          -(chiUnit h2u ϖ (α 0) * (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) * chiNegOne h2u ϖ) =
          -(Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) := by
        linear_combination -(Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) *
          (chiNegOne h2u ϖ ^ 2 * hc0 + hcn)
      rw [hprod, mul_neg, ← Complex.cpow_add _ _ hq0]
      congr 2
      push_cast
      ring
    · have hlt : e 0 < e 1 := lt_of_le_of_ne he01 heq
      rw [ite_eq_right heq, rhoTildeTwo_two_one_univ_lt e hlt]
      have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1
          (-e 0 - 1) =
          chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ := by
        rw [xiFactorChi_def]
        dsimp only
        rw [hB1]
        simp only [Finset.prod_singleton, Finset.card_singleton, Nat.not_even_one, ↓reduceIte,
          show 0 ≤ e 1 + (-e 0 - 1) by omega]
        norm_num; ring
      rw [hxi1]
      have hc0 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
      have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
      have hprod : (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) *
          (chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ) =
          1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
        linear_combination (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (chiNegOne h2u ϖ ^ 2 * hc0 + hcn)
      rw [hprod]
      have h1 : (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * ((e 0 : ℂ) + 1) - 2) =
          (Nat.card 𝓀[F] : ℂ) ^ (-1 : ℂ) *
            (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * ((-e 0 - 1 : ℤ) : ℂ) * (2 : ℂ) *
              (2 * s - 1 - 2) + (-2 : ℤ) / 2) := by
        rw [← Complex.cpow_add _ _ hq0]
        congr 1; push_cast; ring
      rw [h1, Complex.cpow_neg_one]
      field_simp [hq0]
  · intro v hv hne
    have hv' := Finset.mem_Icc.mp hv
    have hfilt : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
      ext m; simp [Subsingleton.elim m 0]
    have hfix : (({0, 1} : Finset (Fin 2)).filter
        fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {0, 1} := by
      decide
    have hxi0 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0 v = 0 := by
      rw [xiFactorChi_two_zero_of_ge h2u ϖ α e (lam := v) hv'.1 (by omega),
        ite_eq_right hne]
    simp [hxi0]
  · intro habs; exact (habs hmem).elim

/-- Auxiliary degree-two lemma `pair1_zero_sum`. -/
lemma pair1_zero_sum {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he01 : e 0 ≤ e 1) (s : ℂ) :
    ((Nat.card 𝓀[F] : ℂ) ^ (-((twoCycleCount (1 : Equiv.Perm (Fin 2)) +
          partitionInversion [({0} : Finset (Fin 2)), {1}] +
          sigmaCrossing (1 : Equiv.Perm (Fin 2)) [({0} : Finset (Fin 2)), {1}] : ℕ) : ℤ)) *
        ∑ ν ∈ nuIndexSet (1 : Equiv.Perm (Fin 2)) [({0} : Finset (Fin 2)), {1}]
            ([({0} : Finset (Fin 2)), {1}].length) e,
          ∏ l : Fin ([({0} : Finset (Fin 2)), {1}].length),
            let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
            chiNegOne h2u ϖ ^ (ν l * (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℤ)) *
            (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) *
                (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℂ) *
                (2 * s - 1 - (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℂ)) +
              (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
                ([({0} : Finset (Fin 2)), {1}].getD l.val ∅) e lam : ℂ) / 2) *
            ∏ i ∈ ([({0} : Finset (Fin 2)), {1}].getD l.val ∅).filter
                (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) = 0 := by
  have hzero : ∀ ν ∈ nuIndexSet (1 : Equiv.Perm (Fin 2)) [({0} : Finset (Fin 2)), {1}] 2 e,
      (∏ l : Fin 2,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℤ)) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) *
            (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℂ) *
            (2 * s - 1 - (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℂ)) +
          (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
            ([({0} : Finset (Fin 2)), {1}].getD l.val ∅) e lam : ℂ) / 2) *
        ∏ i ∈ ([({0} : Finset (Fin 2)), {1}].getD l.val ∅).filter
            (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) = 0 := by
    intro ν hν
    rw [mem_nuIndexSet_iff] at hν
    have hpos := hν.1 1 le_rfl
    have h0 := hν.2 0
    have h1 := hν.2 1
    have hfilt0 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {(0 : Fin 2)} := by
      ext m; fin_cases m <;> simp
    have hfilt1 : (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} := by
      ext m; fin_cases m <;> simp
    simp only [Fin.val_zero, List.getD_cons_zero, blockLowerBound_two_single, hfilt0,
      Finset.sum_singleton] at h0
    simp only [Fin.val_one, List.getD_cons_succ, List.getD_cons_zero, blockLowerBound_two_single,
      hfilt1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h1
    by_cases hlam0 : ν 0 = -e 0 - 1
    · have hlam1 : 0 ≤ e 0 + (ν 0 + ν 1) := by omega
      have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1
          (ν 0 + ν 1) = 0 := by
        rw [xiFactorChi_def]
        dsimp only
        rw [oddNegIndexSet_two_one_empty_of_nonneg e hlam1]
        simp [show 0 ≤ e 1 + (ν 0 + ν 1) by omega]
      rw [Fin.prod_univ_two]
      have hfix1 : (([({0} : Finset (Fin 2)), {1}].getD 1 ∅).filter
          fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {1} := by decide
      simp only [Fin.val_one, hfilt1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hfix1,
        Finset.prod_singleton, hxi1, mul_zero]
    · have hxi0 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0 (ν 0) =
          0 := by
        rw [xiFactorChi_two_zero_of_ge h2u ϖ α e (lam := ν 0) (by omega) (by omega),
          ite_eq_right hlam0]
      rw [Fin.prod_univ_two]
      have hfix0 : (([({0} : Finset (Fin 2)), {1}].getD 0 ∅).filter
          fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {0} := by decide
      simp only [Fin.val_zero, hfilt0, Finset.sum_singleton, hfix0, Finset.prod_singleton, hxi0,
        mul_zero, zero_mul]
  rw [show ([({0} : Finset (Fin 2)), {1}].length) = 2 from rfl]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero hzero)

/-- Auxiliary degree-two lemma `pair3_zero_sum_eq_filter`. -/
lemma pair3_zero_sum_eq_filter {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (s : ℂ) :
    ((Nat.card 𝓀[F] : ℂ) ^ (-((twoCycleCount (1 : Equiv.Perm (Fin 2)) +
          partitionInversion [({1} : Finset (Fin 2)), {0}] +
          sigmaCrossing (1 : Equiv.Perm (Fin 2)) [({1} : Finset (Fin 2)), {0}] : ℕ) : ℤ)) *
        ∑ ν ∈ nuIndexSet (1 : Equiv.Perm (Fin 2)) [({1} : Finset (Fin 2)), {0}]
            ([({1} : Finset (Fin 2)), {0}].length) e,
          ∏ l : Fin ([({1} : Finset (Fin 2)), {0}].length),
            let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
            chiNegOne h2u ϖ ^ (ν l * (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℤ)) *
            (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) *
                (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℂ) *
                (2 * s - 1 - (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℂ)) +
              (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
                ([({1} : Finset (Fin 2)), {0}].getD l.val ∅) e lam : ℂ) / 2) *
            ∏ i ∈ ([({1} : Finset (Fin 2)), {0}].getD l.val ∅).filter
                (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) =
      ∑ lam ∈ Finset.Icc (-e 1 - 1) (-e 0 - 2),
        chiNegOne h2u ϖ ^ (-e 0 - 1 - lam) *
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (2 * s - 3) + ((-e 0 - 1 - lam : ℤ) : ℂ) * (s - 1) +
          ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) - 1) / 2) *
        (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam *
          (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  rcases invariants_two_parts with ⟨_, _, hinv3, _, _, hcr3, _⟩
  rcases tailCounts_two with ⟨_, _, _, htc30, htc31, _, _, _⟩
  rw [twoCycleCount_two_one, hinv3, hcr3]
  simp only [add_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul]
  rw [show ([({1} : Finset (Fin 2)), {0}].length) = 2 from rfl]
  have hfilt0 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {(0 : Fin 2)} := by
    ext m; fin_cases m <;> simp
  have hfilt1 : (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} := by
    ext m; fin_cases m <;> simp
  have hzero_ne : ∀ ν ∈ nuIndexSet (1 : Equiv.Perm (Fin 2)) [({1} : Finset (Fin 2)), {0}] 2 e,
      ν 0 + ν 1 ≠ -e 0 - 1 →
      (∏ l : Fin 2,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℤ)) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) *
            (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℂ) *
            (2 * s - 1 - (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℂ)) +
          (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
            ([({1} : Finset (Fin 2)), {0}].getD l.val ∅) e lam : ℂ) / 2) *
        ∏ i ∈ ([({1} : Finset (Fin 2)), {0}].getD l.val ∅).filter
            (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam) = 0 := by
    intro ν hν hne
    rw [mem_nuIndexSet_iff] at hν
    have h1 := hν.2 1
    simp only [Fin.val_one, List.getD_cons_succ, List.getD_cons_zero, blockLowerBound_two_single,
      hfilt1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h1
    have hxi0 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0
        (ν 0 + ν 1) = 0 := by
      rw [xiFactorChi_two_zero_of_ge h2u ϖ α e (lam := ν 0 + ν 1) (by omega) (by omega),
        ite_eq_right hne]
    rw [Fin.prod_univ_two]
    have hfix1 : (([({1} : Finset (Fin 2)), {0}].getD 1 ∅).filter
        fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {0} := by decide
    simp only [Fin.val_one, hfilt1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hfix1,
      Finset.prod_singleton, hxi0, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun ν ↦ ν 0 + ν 1 = -e 0 - 1)
    fun ν hν hne ↦ by_contra fun hn ↦ hne (hzero_ne ν hν hn)]
  refine Finset.sum_bij (fun ν _ ↦ ν 0) ?_ ?_ ?_ ?_
  · intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨hν_mem, hsum⟩
    rw [mem_nuIndexSet_iff] at hν_mem
    have hpos := hν_mem.1 1 le_rfl
    have h0 := hν_mem.2 0
    simp only [Fin.val_zero, List.getD_cons_zero, blockLowerBound_two_single, hfilt0,
      Finset.sum_singleton] at h0
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ν₁ hν₁ ν₂ hν₂ h0eq
    have hs1 := (Finset.mem_filter.mp hν₁).2
    have hs2 := (Finset.mem_filter.mp hν₂).2
    ext i; fin_cases i <;> dsimp
    · exact h0eq
    · omega
  · intro lam hlam
    have hlam' := Finset.mem_Icc.mp hlam
    refine ⟨![lam, -e 0 - 1 - lam], Finset.mem_filter.mpr ⟨mem_nuIndexSet_iff.mpr ⟨?_, ?_⟩, ?_⟩,
      rfl⟩
    · intro l hl
      fin_cases l <;> simp at hl ⊢
      omega
    · intro l; fin_cases l <;> dsimp
      · simp only [List.getD_cons_zero, blockLowerBound_two_single, hfilt0,
          Finset.sum_singleton, Matrix.cons_val_zero]
        omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero,
          blockLowerBound_two_single, hfilt1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
          Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
    · simp
  · intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨_, hsum⟩
    have hnu1 : ν 1 = -e 0 - 1 - ν 0 := by omega
    have hfix0 : (({1} : Finset (Fin 2)).filter
        fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {1} := by decide
    have hfix1 : (({0} : Finset (Fin 2)).filter
        fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {0} := by decide
    have hxi0 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0
        (-e 0 - 1) = chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ := by
      rw [xiFactorChi_two_zero_of_ge h2u ϖ α e le_rfl (by omega), ite_eq_left rfl]
    have hrho0 : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {0} e (-e 0 - 1) = -1 :=
      rhoTildeTwo_two_one_zero e he01
    rw [Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ, hfix0, hfix1,
      Finset.prod_singleton, hfilt0, hfilt1, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), htc30, htc31, hsum, hrho0, hxi0,
      Nat.cast_ofNat, Nat.cast_one, mul_one]
    have hchi0' : chiNegOne h2u ϖ ^ (ν 0 * (2 : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul,
        show (chiNegOne h2u ϖ ^ (2 : ℤ)) = chiNegOne h2u ϖ ^ 2 by norm_cast,
        chiNegOne_sq h2u ϖ, one_zpow]
    rw [hchi0', one_mul, hnu1]
    have hmul_pow :
        (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν 0 : ℂ) * 2 * (2 * s - 1 - 2) +
          (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (ν 0) : ℂ) / 2) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * ((-e 0 - 1 - ν 0 : ℤ) : ℂ) *
          (2 * s - 1 - 1) + (-1 : ℤ) / 2) =
        (Nat.card 𝓀[F] : ℂ) ^ ((ν 0 : ℂ) * (2 * s - 3) + ((-e 0 - 1 - ν 0 : ℤ) : ℂ) * (s - 1) +
          ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (ν 0) : ℂ) - 1) / 2) := by
      rw [← Complex.cpow_add _ _ hq0]
      congr 1; push_cast; ring
    linear_combination (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1
      (ν 0) * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) * chiNegOne h2u ϖ ^ (-e 0 - 1 - ν 0) *
      hmul_pow

/-- Auxiliary degree-two lemma `pair3_zero_interior_sum`. -/
lemma pair3_zero_interior_sum {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (s : ℂ)
    (m : ℕ) (hm : 2 * (m : ℤ) = if Even (e 0 + e 1) then e 0 + e 1 else e 0 + e 1 + 1) :
    (∑ lam ∈ Finset.Icc (-e 1) (-e 0 - 2),
        chiNegOne h2u ϖ ^ (-e 0 - 1 - lam) *
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (2 * s - 3) + ((-e 0 - 1 - lam : ℤ) : ℂ) * (s - 1) +
          ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) - 1) / 2) *
        (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam *
          (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ))) =
      ((Nat.card 𝓀[F] : ℂ) - 1) *
        ∑ i ∈ Finset.Icc ((e 0).toNat + 2) m,
          (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have heven_zero : ∀ lam ∈ Finset.Icc (-e 1) (-e 0 - 2), ¬ Odd (e 0 - lam) →
      chiNegOne h2u ϖ ^ (-e 0 - 1 - lam) *
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (2 * s - 3) + ((-e 0 - 1 - lam : ℤ) : ℂ) * (s - 1) +
          ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) - 1) / 2) *
        (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam *
          (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) = 0 := by
    intro lam hlam hnodd
    have hlam' := Finset.mem_Icc.mp hlam
    have hB1 : oddNegIndexSet e (1 : Fin 2) lam = ∅ := by
      rw [oddNegIndexSet_two_one_of_neg e (by omega), ite_eq_right hnodd]
    have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam = 0 := by
      rw [xiFactorChi_def]
      dsimp only
      rw [hB1]
      simp [show 0 ≤ e 1 + lam by omega]
    simp [hxi1]
  rw [← Finset.sum_filter_of_ne (p := fun lam ↦ Odd (e 0 - lam))
    (fun lam hlam hne ↦ by_contra fun hn ↦ hne (heven_zero lam hlam hn)), Finset.mul_sum]
  refine (Finset.sum_bij (fun (i : ℕ) _ ↦ e 0 - 2 * (i : ℤ) + 1) ?_ ?_ ?_ ?_).symm
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hle : e 0 - 2 * (i : ℤ) + 1 ≥ -e 1 := by
      split_ifs at hm <;> omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, by omega⟩, ⟨(i : ℤ) - 1, by omega⟩⟩
  · intro i₁ _ i₂ _ h; omega
  · intro lam hlam
    rcases Finset.mem_filter.mp hlam with ⟨hlam_mem, hodd⟩
    have hlam' := Finset.mem_Icc.mp hlam_mem
    rcases hodd with ⟨k, hk⟩
    have hk_le : k + 1 ≤ (m : ℤ) := by
      split_ifs at hm with hev
      · have : 2 * (k + 1) - 1 ≤ e 0 + e 1 := by omega
        have hne : 2 * (k + 1) - 1 ≠ e 0 + e 1 := by
          intro hEq
          rcases hev with ⟨r, hr⟩
          omega
        omega
      · omega
    refine ⟨(k + 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hle_e1 : -e 1 ≤ e 0 - 2 * (i : ℤ) + 1 := by
      split_ifs at hm <;> omega
    have hlam_le : e 0 - 2 * (i : ℤ) + 1 ≤ -e 0 - 2 := by omega
    have hodd : Odd (e 0 - (e 0 - 2 * (i : ℤ) + 1)) := ⟨(i : ℤ) - 1, by omega⟩
    have hB1 : oddNegIndexSet e (1 : Fin 2) (e 0 - 2 * (i : ℤ) + 1) = {0} := by
      rw [oddNegIndexSet_two_one_of_neg e (by omega), ite_eq_left hodd]
    have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1
        (e 0 - 2 * (i : ℤ) + 1) =
        chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ := by
      rw [xiFactorChi_def]
      dsimp only
      rw [hB1]
      simp only [Finset.prod_singleton, Finset.card_singleton, Nat.not_even_one, ↓reduceIte,
        show 0 ≤ e 1 + (e 0 - 2 * (i : ℤ) + 1) by omega]
      norm_num; ring
    have hchi_pow : chiNegOne h2u ϖ ^ (-e 0 - 1 - (e 0 - 2 * (i : ℤ) + 1)) = 1 :=
      zpow_eq_one_of_sq_eq_one_of_even (chiNegOne_sq h2u ϖ) ⟨(i : ℤ) - e 0 - 1, by omega⟩
    have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (e 0 - 2 * (i : ℤ) + 1) =
        e 0 + (e 0 - 2 * (i : ℤ) + 1) := by
      rw [rhoTildeTwo_two_one_one e (by omega), min_eq_right (by omega), add_zero]
    have hc0 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
    have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
    have hprod : (chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ) *
        (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) = 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
      linear_combination (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * (chiNegOne h2u ϖ ^ 2 * hc0 + hcn)
    rw [hchi_pow, one_mul, hxi1, hrho, hprod]
    have h1 : (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2) =
        (Nat.card 𝓀[F] : ℂ) ^ (-1 : ℂ) *
          (Nat.card 𝓀[F] : ℂ) ^ (((e 0 - 2 * (i : ℤ) + 1 : ℤ) : ℂ) * (2 * s - 3) +
            ((-e 0 - 1 - (e 0 - 2 * (i : ℤ) + 1) : ℤ) : ℂ) * (s - 1) +
            (((e 0 + (e 0 - 2 * (i : ℤ) + 1) : ℤ) : ℂ) - 1) / 2) := by
      rw [← Complex.cpow_add _ _ hq0]
      congr 1; push_cast; ring
    rw [h1, Complex.cpow_neg_one]
    field_simp [hq0]

/-- Auxiliary degree-two lemma `pair3_zero_boundary_even`. -/
lemma pair3_zero_boundary_even {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he01 : e 0 < e 1) (hev : Even (e 0 + e 1)) (s : ℂ)
    (m : ℕ) (hm : 2 * (m : ℤ) = e 0 + e 1) :
    chiNegOne h2u ϖ ^ (-e 0 - 1 - (-e 1 - 1)) *
        (Nat.card 𝓀[F] : ℂ) ^ ((-e 1 - 1 : ℂ) * (2 * s - 3) +
          ((-e 0 - 1 - (-e 1 - 1) : ℤ) : ℂ) * (s - 1) +
          ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) : ℂ) - 1) / 2) *
        (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) *
          (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) =
      -(Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * ((m : ℂ) + 1) - 2) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  rcases hev with ⟨r, hr⟩
  have hodd : Odd (e 0 - (-e 1 - 1)) := ⟨r, by omega⟩
  have hB1 : oddNegIndexSet e (1 : Fin 2) (-e 1 - 1) = {0} := by
    rw [oddNegIndexSet_two_one_of_neg e (by omega), ite_eq_left hodd]
  have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) =
      -(chiUnit h2u ϖ (α 0) * (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) * chiNegOne h2u ϖ) := by
    rw [xiFactorChi_def]
    dsimp only
    rw [hB1]
    rw [show e 1 + (-e 1 - 1) = -1 by omega]
    norm_num [Finset.prod_singleton, Finset.card_singleton]
    ring
  have hchi : chiNegOne h2u ϖ ^ (-e 0 - 1 - (-e 1 - 1)) = 1 :=
    zpow_eq_one_of_sq_eq_one_of_even (chiNegOne_sq h2u ϖ) ⟨r - e 0, by omega⟩
  have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) = e 0 - e 1 - 2 := by
    rw [rhoTildeTwo_two_one_one e (by omega), min_eq_left (by omega)]
    omega
  have hc0 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hprod : -(chiUnit h2u ϖ (α 0) * (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) * chiNegOne h2u ϖ) *
      (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) = -(Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) := by
    linear_combination -(Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) *
      (chiNegOne h2u ϖ ^ 2 * hc0 + hcn)
  rw [hchi, one_mul, hxi1, hrho, hprod, mul_neg, ← Complex.cpow_add _ _ hq0]
  congr 2
  have hm_c : (m : ℂ) = ((e 0 : ℂ) + (e 1 : ℂ)) / 2 := by
    have hmc : 2 * (m : ℂ) = (e 0 : ℂ) + (e 1 : ℂ) := by exact_mod_cast hm
    linear_combination hmc / 2
  rw [hm_c]
  push_cast
  ring

/-- Auxiliary degree-two lemma `pair3_zero_boundary_odd`. -/
lemma pair3_zero_boundary_odd {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he01 : e 0 < e 1) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    chiNegOne h2u ϖ ^ (-e 0 - 1 - (-e 1 - 1)) *
        (Nat.card 𝓀[F] : ℂ) ^ ((-e 1 - 1 : ℂ) * (2 * s - 3) +
          ((-e 0 - 1 - (-e 1 - 1) : ℤ) : ℂ) * (s - 1) +
          ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) : ℂ) - 1) / 2) *
        (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) *
          (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) =
      (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) *
        (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) - (3 / 2 : ℂ)) := by
  rcases hodd with ⟨r, hr⟩
  have hev_diff : Even (e 0 - (-e 1 - 1)) := ⟨r + 1, by omega⟩
  have hB1 : oddNegIndexSet e (1 : Fin 2) (-e 1 - 1) = ∅ := by
    rw [oddNegIndexSet_two_one_of_neg e (by omega),
      ite_eq_right (Int.not_odd_iff_even.mpr hev_diff)]
  have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) =
      chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ := by
    rw [xiFactorChi_def]
    dsimp only
    rw [hB1]
    rw [show e 1 + (-e 1 - 1) = -1 by omega]
    norm_num [Finset.prod_empty, Finset.card_empty]
  have hchi : chiNegOne h2u ϖ ^ (-e 0 - 1 - (-e 1 - 1)) = chiNegOne h2u ϖ :=
    zpow_eq_self_of_sq_eq_one_of_odd (chiNegOne_sq h2u ϖ) ⟨r - e 0, by omega⟩
  have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) = e 0 - e 1 - 2 := by
    rw [rhoTildeTwo_two_one_one e (by omega), min_eq_left (by omega)]
    omega
  have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hcoeff : chiNegOne h2u ϖ * ((chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ) *
      (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) =
      chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) := by
    linear_combination (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) * hcn
  have hexp : (-e 1 - 1 : ℂ) * (2 * s - 3) +
      ((-e 0 - 1 - (-e 1 - 1) : ℤ) : ℂ) * (s - 1) +
      (((e 0 - e 1 - 2 : ℤ) : ℂ) - 1) / 2 =
      (3 - 2 * s) * (((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) - (3 / 2 : ℂ) := by
    push_cast; ring
  rw [hchi, hxi1, hrho, hexp]
  linear_combination (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) *
    (((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) - (3 / 2 : ℂ)) * hcoeff

end DegreeTwoTerms

/-! ### Theorem 6.2 ($n = 2$, $t = 0$) — Even and Odd Cases -/

end Papers.arxiv_2302_04429

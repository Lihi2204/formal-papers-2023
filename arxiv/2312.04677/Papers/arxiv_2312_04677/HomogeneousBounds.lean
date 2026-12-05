module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wágner Badilla-Céspedes, Abel Castorena,
   Daniel Duarte, "Higher Jacobian matrix of weighted homogeneous polynomials and derivation
   algebras", arXiv:2312.04677, https://arxiv.org/abs/2312.04677. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2312_04677.HigherJacobian

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Degree bounds for maximal minors of higher-order Jacobian matrices

This module formalizes lower bounds on the degrees of maximal minors of the higher-order Jacobian
matrix `Jac_n(f)` in the homogeneous case (`s ≥ 2`, `n ≥ 2`), together with the two-variable
combinatorial identity, worked example (`n = 3`), and general subset-reduction lemmas for the
weighted homogeneous case (`s = 2`).

## Main declarations

- `homogeneous_degree_bound`: combinatorial bound `s * M ≥ c + s` for any `M`-element column
  subset `𝔄 ⊆ A_1` when `n ≥ 2` and `s ≥ 2`.
- `homogeneous_maximalMinor_degree_ge`: for homogeneous `f ∈ ℂ[x_1, ..., x_s]` of degree `d ≥ s`
  and `n ≥ 2`, every maximal minor of `Jac_n(f)` has homogeneous degree at least `d`.
- `two_mul_card_multiIdxB_two`, `card_multiIdxB_two`, `card_multiIdxC_two`,
  `multiIdxC_two_eq_image`, `sum_weight_multiIdxC_two`: two-variable multi-index counts and the
  weighted sum identity `∑_{α ∈ C_n} α · w = (w 0 + w 1) * M`.
- `example_n3_weight_bounds`: explicit verification of the `n = 3` weight-bounding example.
- `general_sets_bound_case1`, `general_sets_bound_case2`, `general_sets_bound_case3`: the three
  subset-reduction criteria yielding `(w 0 + w 1) * M ≥ c + (w 0 + w 1)` for `s = 2`.

## Source correspondence

Corresponds to `arXiv:2312.04677`, Section 1.1 (`lemma:degree-homogeneous`, `coro homog`) and
Section 1.2 (`lemma:combinatorics`, worked example for `n = 3`, `lemma:general-sets`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04677

open MvPolynomial

/-! ### Section 1.1: Homogeneous case -/

private theorem weight_ones_eq_degree {s : ℕ} (γ : Fin s →₀ ℕ) :
    Finsupp.weight (fun _ : Fin s ↦ 1) γ = Finsupp.degree γ := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

private theorem isHomogeneous_iff_isWeightedHomogeneous_ones {s d : ℕ}
    {f : MvPolynomial (Fin s) ℂ} :
    f.IsHomogeneous d ↔ f.IsWeightedHomogeneous (fun _ : Fin s ↦ 1) d :=
  Iff.rfl

private theorem sum_degree_multiIdxB_eq_multiIdxB1 {n s : ℕ} (hn : 1 ≤ n) :
    ∑ β ∈ multiIdxB n s, Finsupp.degree β = ∑ β ∈ multiIdxB1 n s, Finsupp.degree β := by
  rw [multiIdxB_eq_insert_zero hn, Finset.sum_insert]
  · simp
  · simp [mem_multiIdxB1]

private theorem card_multiIdxC_mul_eq {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (multiIdxC n s).card * n = s * (multiIdxB n s).card := by
  rw [card_multiIdxC n s hs, card_multiIdxB n s hn]
  have h1 : s + n - 1 = n + s - 1 := by omega
  rw [h1]
  have h2 := Nat.choose_succ_right_eq (n + s - 1) (s - 1)
  have hs1 : s - 1 + 1 = s := by omega
  have hsub : n + s - 1 - (s - 1) = n := by omega
  rw [hs1, hsub] at h2
  linarith

private theorem s_add_one_le_card_multiIdxB {n s : ℕ} (hn : 2 ≤ n) :
    s + 1 ≤ (multiIdxB n s).card := by
  rw [card_multiIdxB n s (by omega)]
  calc s + 1 = (s + 1).choose s := by rw [Nat.choose_succ_self_right]
    _ ≤ (s + n - 1).choose s := Nat.choose_le_choose s (by omega)

private theorem s_add_one_le_card_multiIdxC {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) :
    s + 1 ≤ (multiIdxC n s).card := by
  rw [card_multiIdxC n s (by omega)]
  have hsymm : (s + 1).choose (s - 1) = (s + 1).choose 2 := by
    rw [← Nat.choose_symm (by omega : s - 1 ≤ s + 1)]
    congr 1
    omega
  have hchoose2 : s + 1 ≤ (s + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (Nat.mul_le_mul_left (s + 1) hs)
  calc s + 1 ≤ (s + 1).choose 2 := hchoose2
    _ = (s + 1).choose (s - 1) := hsymm.symm
    _ ≤ (n + s - 1).choose (s - 1) := Nat.choose_le_choose (s - 1) (by omega)

/-- For `n ≥ 2` and `s ≥ 2`, any `M`-element subset `𝔄 ⊆ A_1` (where `M = |B|`) satisfies the
degree-defect bound `s * M ≥ c + s` with respect to the uniform weight `w = (1, ..., 1)`. -/
theorem homogeneous_degree_bound {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    {𝔄 : Finset (Fin s →₀ ℕ)} (h𝔄_sub : 𝔄 ⊆ multiIdxA1 n s)
    (h𝔄_card : 𝔄.card = (multiIdxB n s).card) :
    (s : ℤ) * (multiIdxB n s).card ≥ minorWeightDefect (fun _ ↦ 1) n 𝔄 + s := by
  set M : ℕ := (multiIdxB n s).card
  set l : ℕ := (multiIdxC n s).card
  have hln : l * n = s * M := card_multiIdxC_mul_eq (by omega) (by omega)
  have hM_ge : s + 1 ≤ M := s_add_one_le_card_multiIdxB hn
  have hl_ge : s + 1 ≤ l := s_add_one_le_card_multiIdxC hn hs
  have hB1_card : (multiIdxB1 n s).card = M - 1 := card_multiIdxB1 n s (by omega)
  have hdef : minorWeightDefect (fun _ ↦ 1) n 𝔄 =
      ((∑ α ∈ 𝔄, Finsupp.degree α : ℕ) : ℤ) -
        ((∑ β ∈ multiIdxB n s, Finsupp.degree β : ℕ) : ℤ) := by
    rw [minorWeightDefect_def, Nat.cast_sum, Nat.cast_sum]
    simp_rw [weight_ones_eq_degree]
  rw [hdef]
  have hsum_deg_le : ∀ S : Finset (Fin s →₀ ℕ), S ⊆ multiIdxA1 n s →
      ∑ α ∈ S, Finsupp.degree α ≤ S.card * n := by
    intro S hS
    calc ∑ α ∈ S, Finsupp.degree α
        ≤ ∑ _α ∈ S, n := Finset.sum_le_sum fun α hα ↦ (mem_multiIdxA1.mp (hS hα)).2
      _ = S.card * n := by simp
  have hsum_B1_ge : ∀ S : Finset (Fin s →₀ ℕ), S ⊆ multiIdxB1 n s →
      S.card ≤ ∑ β ∈ S, Finsupp.degree β := by
    intro S hS
    calc S.card = ∑ _β ∈ S, 1 := by simp
      _ ≤ ∑ β ∈ S, Finsupp.degree β :=
          Finset.sum_le_sum fun β hβ ↦ (mem_multiIdxB1.mp (hS hβ)).1
  by_cases hMl : M ≤ l
  · have hupper : ∑ α ∈ 𝔄, Finsupp.degree α ≤ s * M := by
      calc ∑ α ∈ 𝔄, Finsupp.degree α
          ≤ 𝔄.card * n := hsum_deg_le 𝔄 h𝔄_sub
        _ = M * n := by rw [h𝔄_card]
        _ ≤ l * n := Nat.mul_le_mul_right n hMl
        _ = s * M := hln
    have hlower : s ≤ ∑ β ∈ multiIdxB n s, Finsupp.degree β := by
      rw [sum_degree_multiIdxB_eq_multiIdxB1 (by omega)]
      have h1 : (multiIdxB1 n s).card ≤ ∑ β ∈ multiIdxB1 n s, Finsupp.degree β :=
        hsum_B1_ge (multiIdxB1 n s) Finset.Subset.rfl
      omega
    omega
  · push Not at hMl
    set C : Finset (Fin s →₀ ℕ) := 𝔄 ∩ multiIdxB1 n s
    have h𝔄_eq : 𝔄 = C ∪ (𝔄 ∩ multiIdxC n s) := by
      ext α
      simp only [C, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hα
        have hmem := h𝔄_sub hα
        rw [multiIdxA1_eq_union (by omega), Finset.mem_union] at hmem
        rcases hmem with hB1 | hC
        · exact Or.inl ⟨hα, hB1⟩
        · exact Or.inr ⟨hα, hC⟩
      · rintro (⟨hα, _⟩ | ⟨hα, _⟩) <;> exact hα
    have hC_ge : M - l ≤ C.card := by
      have hcard_le : M ≤ C.card + (𝔄 ∩ multiIdxC n s).card := by
        calc M = 𝔄.card := h𝔄_card.symm
          _ = (C ∪ (𝔄 ∩ multiIdxC n s)).card := congrArg Finset.card h𝔄_eq
          _ ≤ C.card + (𝔄 ∩ multiIdxC n s).card := Finset.card_union_le _ _
      have hinter_le : (𝔄 ∩ multiIdxC n s).card ≤ l :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    rcases Finset.exists_subset_card_eq hC_ge with ⟨𝒜, h𝒜_sub_C, h𝒜_card⟩
    have h𝒜_sub_𝔄 : 𝒜 ⊆ 𝔄 := h𝒜_sub_C.trans Finset.inter_subset_left
    have h𝒜_sub_B1 : 𝒜 ⊆ multiIdxB1 n s := h𝒜_sub_C.trans Finset.inter_subset_right
    have hsdiff_card : (𝔄 \ 𝒜).card = l := by
      rw [Finset.card_sdiff_of_subset h𝒜_sub_𝔄, h𝔄_card, h𝒜_card]
      omega
    have hupper : ∑ α ∈ 𝔄, Finsupp.degree α ≤ ∑ α ∈ 𝒜, Finsupp.degree α + s * M := by
      rw [← Finset.sum_sdiff h𝒜_sub_𝔄, add_comm]
      have h1 : ∑ α ∈ 𝔄 \ 𝒜, Finsupp.degree α ≤ (𝔄 \ 𝒜).card * n :=
        hsum_deg_le (𝔄 \ 𝒜) (Finset.sdiff_subset.trans h𝔄_sub)
      rw [hsdiff_card, hln] at h1
      omega
    have hB1_sdiff_card : (multiIdxB1 n s \ 𝒜).card = l - 1 := by
      rw [Finset.card_sdiff_of_subset h𝒜_sub_B1, hB1_card, h𝒜_card]
      omega
    have hlower : ∑ α ∈ 𝒜, Finsupp.degree α + s ≤ ∑ β ∈ multiIdxB n s, Finsupp.degree β := by
      rw [sum_degree_multiIdxB_eq_multiIdxB1 (by omega), ← Finset.sum_sdiff h𝒜_sub_B1]
      have h1 : (multiIdxB1 n s \ 𝒜).card ≤ ∑ β ∈ multiIdxB1 n s \ 𝒜, Finsupp.degree β :=
        hsum_B1_ge (multiIdxB1 n s \ 𝒜) Finset.sdiff_subset
      omega
    omega

/-- For a homogeneous polynomial `f ∈ ℂ[x_1, ..., x_s]` of degree `d ≥ s` with `n ≥ 2` and
`s ≥ 2`, every maximal minor of `Jac_n(f)` is homogeneous of degree at least `d`, its total degree
(when nonzero) is at least `d`, and its degree formula `d * M - c` is at least `d`. -/
theorem homogeneous_maximalMinor_degree_ge {s n d : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hd : s ≤ d)
    {f : MvPolynomial (Fin s) ℂ} (hf : f.IsHomogeneous d)
    (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    (∃ m ≥ d, (higherJacMinor n f cols).IsHomogeneous m) ∧
    (higherJacMinor n f cols ≠ 0 → d ≤ (higherJacMinor n f cols).totalDegree) ∧
    (d : ℤ) * (multiIdxB n s).card - minorWeightDefect (fun _ ↦ 1) n (colImage cols) ≥ d := by
  set M : ℕ := (multiIdxB n s).card
  set c : ℤ := minorWeightDefect (fun _ ↦ 1) n (colImage cols)
  have hbound : (s : ℤ) * M ≥ c + s :=
    homogeneous_degree_bound hn hs (colImage_subset cols) (card_colImage cols)
  have hM_ge : 1 ≤ M := by
    have := s_add_one_le_card_multiIdxB (s := s) hn
    omega
  have hdeg_ge : (d : ℤ) * M - c ≥ d := by
    have hmul : ((s : ℤ)) * ((M : ℤ) - 1) ≤ (d : ℤ) * ((M : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith
  have hf_wh : f.IsWeightedHomogeneous (fun _ ↦ 1) d :=
    isHomogeneous_iff_isWeightedHomogeneous_ones.mp hf
  have hminor := higherJacMinor_isWeightedHomogeneous hf_wh n cols
  refine ⟨?_, ?_, hdeg_ge⟩
  · by_cases hzero : higherJacMinor n f cols = 0
    · exact ⟨d, le_rfl, hzero ▸ MvPolynomial.isHomogeneous_zero (Fin s) ℂ d⟩
    · rcases hminor.2 hzero with ⟨_, _, hwh⟩
      set m : ℕ := ((d : ℤ) * M - c).toNat
      have hm_ge : d ≤ m := by omega
      exact ⟨m, hm_ge, isHomogeneous_iff_isWeightedHomogeneous_ones.mpr hwh⟩
  · intro hne
    rcases hminor.2 hne with ⟨_, _, hwh⟩
    set m : ℕ := ((d : ℤ) * M - c).toNat
    have hhom : (higherJacMinor n f cols).IsHomogeneous m :=
      isHomogeneous_iff_isWeightedHomogeneous_ones.mpr hwh
    rw [hhom.totalDegree hne]
    omega

/-! ### Section 1.2: Two-variable combinatorics, worked example, and subset-reduction lemmas -/

/-- Twice the cardinality of `B` in two variables equals `n * (n + 1)`. -/
theorem two_mul_card_multiIdxB_two (n : ℕ) :
    2 * (multiIdxB n 2).card = n * (n + 1) := by
  cases n with
  | zero => simp [multiIdxB_zero]
  | succ k =>
    rw [card_multiIdxB (k + 1) 2 (by omega)]
    have hsub : 2 + (k + 1) - 1 = k + 2 := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    rw [hsub, Nat.choose_two_right, hsub2]
    have hdvd : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
    rw [Nat.mul_div_cancel' hdvd]
    ring

/-- The cardinality of `B` in two variables is `n * (n + 1) / 2`. -/
theorem card_multiIdxB_two (n : ℕ) :
    (multiIdxB n 2).card = n * (n + 1) / 2 := by
  have h := two_mul_card_multiIdxB_two n
  omega

/-- The cardinality of `C_n` in two variables is `n + 1`. -/
theorem card_multiIdxC_two (n : ℕ) :
    (multiIdxC n 2).card = n + 1 := by
  rw [card_multiIdxC n 2 (by omega)]
  have h1 : n + 2 - 1 = n + 1 := by omega
  have h2 : 2 - 1 = 1 := rfl
  rw [h1, h2, Nat.choose_one_right]

/-- In two variables, `C_n = {(n - i, i) | 0 ≤ i ≤ n}`. -/
theorem multiIdxC_two_eq_image (n : ℕ) :
    multiIdxC n 2 = (Finset.range (n + 1)).image fun i ↦ pairIdx (n - i) i := by
  ext γ
  simp only [mem_multiIdxC, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hdeg
    refine ⟨γ 1, ?_, ?_⟩
    · have hsum : γ 0 + γ 1 = n := by
        have h := congrArg Finsupp.degree (pairIdx_ext (γ := γ))
        rw [degree_pairIdx] at h
        omega
      omega
    · have hsum : γ 0 + γ 1 = n := by
        have h := congrArg Finsupp.degree (pairIdx_ext (γ := γ))
        rw [degree_pairIdx] at h
        omega
      have hsub : n - γ 1 = γ 0 := by omega
      rw [hsub]
      exact (pairIdx_ext (γ := γ)).symm
  · rintro ⟨i, hi, rfl⟩
    rw [degree_pairIdx]
    omega

/-- In two variables, the sum of `α · w` over `α ∈ C_n` equals `(w 0 + w 1) * |B|`. -/
theorem sum_weight_multiIdxC_two (n : ℕ) (w : Fin 2 → ℕ) :
    ∑ α ∈ multiIdxC n 2, Finsupp.weight w α = (w 0 + w 1) * (multiIdxB n 2).card := by
  rw [multiIdxC_two_eq_image, Finset.sum_image]
  · simp_rw [weight_pairIdx, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum_id : ∑ i ∈ Finset.range (n + 1), i = (multiIdxB n 2).card := by
      rw [Finset.sum_range_id, Nat.add_sub_cancel, card_multiIdxB_two, mul_comm]
    have hsum_refl : ∑ i ∈ Finset.range (n + 1), (n - i) = (multiIdxB n 2).card := by
      have hr := Finset.sum_range_reflect (fun i : ℕ ↦ i) (n + 1)
      have hcongr : ∑ i ∈ Finset.range (n + 1), (n - i) =
          ∑ i ∈ Finset.range (n + 1), (n + 1 - 1 - i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        omega
      rw [hcongr, hr, hsum_id]
    rw [hsum_refl, hsum_id]
    ring
  · intro i _ j _ hij
    have h := congrArg (fun γ : Fin 2 →₀ ℕ ↦ γ 1) hij
    simpa using h

private theorem pairIdx_eq_iff {a b c d : ℕ} :
    pairIdx a b = pairIdx c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun γ ↦ γ 0) h, by simpa using congrArg (fun γ ↦ γ 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem sum_weight_multiIdxB_eq_multiIdxB1 {n : ℕ} (hn : 1 ≤ n) (w : Fin 2 → ℕ) :
    ∑ β ∈ multiIdxB n 2, Finsupp.weight w β = ∑ β ∈ multiIdxB1 n 2, Finsupp.weight w β := by
  rw [multiIdxB_eq_insert_zero hn, Finset.sum_insert]
  · simp
  · simp [mem_multiIdxB1]

/-- Worked example for `n = 3` in two variables with column set
`𝔄 = {(1,0), (0,1), (2,0), (1,1), (3,0), (1,2)}`, `C = 𝔄 \ C_3`, `θ = (1,0)`, and `τ = (2,1)`,
verifying the upper bound on `∑_{α ∈ 𝔄} α · w` and the lower bound on `∑_{β ∈ B} β · w`. -/
theorem example_n3_weight_bounds (w : Fin 2 → ℕ) (hw1 : 0 < w 1) :
    let 𝔄 : Finset (Fin 2 →₀ ℕ) :=
      {pairIdx 1 0, pairIdx 0 1, pairIdx 2 0, pairIdx 1 1, pairIdx 3 0, pairIdx 1 2}
    let C : Finset (Fin 2 →₀ ℕ) := 𝔄 \ multiIdxC 3 2
    let θ : Fin 2 →₀ ℕ := pairIdx 1 0
    let τ : Fin 2 →₀ ℕ := pairIdx 2 1
    𝔄 ⊆ multiIdxA1 3 2 ∧ 𝔄.card = (multiIdxB 3 2).card ∧
      θ ∈ C ∧ τ ∈ multiIdxC 3 2 \ 𝔄 ∧ Finsupp.weight w θ < Finsupp.weight w τ ∧
      ∑ α ∈ 𝔄, Finsupp.weight w α <
        ∑ α ∈ C.erase θ, Finsupp.weight w α + (w 0 + w 1) * 6 ∧
      ∑ α ∈ C.erase θ, Finsupp.weight w α + w 0 + w 1 <
        ∑ β ∈ multiIdxB 3 2, Finsupp.weight w β := by
  intro 𝔄 C θ τ
  have hB_card : (multiIdxB 3 2).card = 6 := by
    rw [card_multiIdxB_two]
  have h𝔄_sub : 𝔄 ⊆ multiIdxA1 3 2 := by
    intro α hα
    simp only [𝔄, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_multiIdxA1]
  have h𝔄_card : 𝔄.card = 6 := by
    simp only [𝔄]
    repeat rw [Finset.card_insert_of_notMem (by simp [pairIdx_eq_iff])]
    simp
  have hC_eq : C = {pairIdx 1 0, pairIdx 0 1, pairIdx 2 0, pairIdx 1 1} := by
    ext α
    simp only [C, 𝔄, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_multiIdxC]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hC_erase : C.erase θ = {pairIdx 0 1, pairIdx 2 0, pairIdx 1 1} := by
    rw [hC_eq]
    ext α
    simp only [θ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> simp [pairIdx_eq_iff]
  have hB1_eq :
      multiIdxB1 3 2 = {pairIdx 1 0, pairIdx 0 1, pairIdx 2 0, pairIdx 1 1, pairIdx 0 2} := by
    ext γ
    rw [pairIdx_ext (γ := γ)]
    simp only [mem_multiIdxB1, degree_pairIdx, Finset.mem_insert, Finset.mem_singleton,
      pairIdx_eq_iff]
    omega
  have hsum_𝔄 : ∑ α ∈ 𝔄, Finsupp.weight w α = 8 * w 0 + 4 * w 1 := by
    simp only [𝔄]
    repeat rw [Finset.sum_insert (by simp [pairIdx_eq_iff])]
    simp [weight_pairIdx]
    ring
  have hsum_erase : ∑ α ∈ C.erase θ, Finsupp.weight w α = 3 * w 0 + 2 * w 1 := by
    rw [hC_erase]
    repeat rw [Finset.sum_insert (by simp [pairIdx_eq_iff])]
    simp [weight_pairIdx]
    ring
  have hsum_B : ∑ β ∈ multiIdxB 3 2, Finsupp.weight w β = 4 * w 0 + 4 * w 1 := by
    rw [sum_weight_multiIdxB_eq_multiIdxB1 (by omega), hB1_eq]
    repeat rw [Finset.sum_insert (by simp [pairIdx_eq_iff])]
    simp [weight_pairIdx]
    ring
  refine ⟨h𝔄_sub, by rw [h𝔄_card, hB_card], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC_eq]; simp [θ]
  · simp [τ, 𝔄, mem_multiIdxC, pairIdx_eq_iff]
  · simp [θ, τ, weight_pairIdx]; omega
  · rw [hsum_𝔄, hsum_erase]; omega
  · rw [hsum_erase, hsum_B]; omega

private theorem general_sets_bound_core {n : ℕ} (hn : 1 ≤ n) {w : Fin 2 → ℕ}
    (hw : w 1 ≤ w 0) {𝔄 𝒜 : Finset (Fin 2 →₀ ℕ)}
    (h𝔄_sub : 𝔄 ⊆ multiIdxA1 n 2)
    (h𝒜_sub : 𝒜 ⊆ 𝔄 \ multiIdxC n 2)
    (hsum_le : ∑ α ∈ (𝔄 \ multiIdxC n 2) \ 𝒜, Finsupp.weight w α ≤
      ∑ τ ∈ multiIdxC n 2 \ 𝔄, Finsupp.weight w τ)
    (hcard : 2 ≤ (multiIdxB1 n 2 \ 𝒜).card)
    (hθ : ∃ θ ∈ multiIdxB1 n 2 \ 𝒜, 1 ≤ θ 0) :
    ((w 0 + w 1 : ℕ) : ℤ) * (multiIdxB n 2).card ≥ minorWeightDefect w n 𝔄 + (w 0 + w 1) := by
  set C : Finset (Fin 2 →₀ ℕ) := 𝔄 \ multiIdxC n 2
  have hC_sub_B1 : C ⊆ multiIdxB1 n 2 := by
    intro α hα
    rcases Finset.mem_sdiff.mp hα with ⟨h𝔄, hnotC⟩
    have hmem := h𝔄_sub h𝔄
    rw [multiIdxA1_eq_union hn, Finset.mem_union] at hmem
    exact hmem.resolve_right hnotC
  have h𝒜_sub_B1 : 𝒜 ⊆ multiIdxB1 n 2 := h𝒜_sub.trans hC_sub_B1
  have h𝔄_split : ∑ α ∈ 𝔄, Finsupp.weight w α =
      ∑ α ∈ C, Finsupp.weight w α + ∑ α ∈ 𝔄 ∩ multiIdxC n 2, Finsupp.weight w α := by
    have hdisj : Disjoint C (𝔄 ∩ multiIdxC n 2) :=
      Finset.disjoint_left.mpr fun α h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hunion : C ∪ (𝔄 ∩ multiIdxC n 2) = 𝔄 := by
      ext α
      simp only [C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hCn_split : ∑ α ∈ multiIdxC n 2, Finsupp.weight w α =
      ∑ α ∈ multiIdxC n 2 \ 𝔄, Finsupp.weight w α +
        ∑ α ∈ 𝔄 ∩ multiIdxC n 2, Finsupp.weight w α := by
    have hdisj : Disjoint (multiIdxC n 2 \ 𝔄) (𝔄 ∩ multiIdxC n 2) :=
      Finset.disjoint_left.mpr fun α h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hunion : (multiIdxC n 2 \ 𝔄) ∪ (𝔄 ∩ multiIdxC n 2) = multiIdxC n 2 := by
      ext α
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hupper : ∑ α ∈ 𝔄, Finsupp.weight w α ≤
      ∑ α ∈ 𝒜, Finsupp.weight w α + (w 0 + w 1) * (multiIdxB n 2).card := by
    rw [h𝔄_split, ← Finset.sum_sdiff h𝒜_sub, ← sum_weight_multiIdxC_two n w, hCn_split]
    omega
  rcases hθ with ⟨θ, hθ_mem, hθ0⟩
  have herase_nonempty : ((multiIdxB1 n 2 \ 𝒜).erase θ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hθ_mem]
    omega
  rcases herase_nonempty with ⟨θ', hθ'_erase⟩
  rcases Finset.mem_erase.mp hθ'_erase with ⟨hθ'_ne, hθ'_mem⟩
  have hpair_sub : ({θ, θ'} : Finset (Fin 2 →₀ ℕ)) ⊆ multiIdxB1 n 2 \ 𝒜 := by
    intro γ hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl <;> assumption
  have hwθ : w 0 ≤ Finsupp.weight w θ := by
    rw [pairIdx_ext (γ := θ), weight_pairIdx]
    have : 1 * w 0 ≤ θ 0 * w 0 := Nat.mul_le_mul_right (w 0) hθ0
    omega
  have hwθ' : w 1 ≤ Finsupp.weight w θ' := by
    have hdeg : 1 ≤ Finsupp.degree θ' :=
      (mem_multiIdxB1.mp (Finset.mem_sdiff.mp hθ'_mem).1).1
    rw [pairIdx_ext (γ := θ'), degree_pairIdx] at hdeg
    rw [pairIdx_ext (γ := θ'), weight_pairIdx]
    by_cases h0 : 1 ≤ θ' 0
    · have : 1 * w 0 ≤ θ' 0 * w 0 := Nat.mul_le_mul_right (w 0) h0
      omega
    · have h1 : 1 ≤ θ' 1 := by omega
      have : 1 * w 1 ≤ θ' 1 * w 1 := Nat.mul_le_mul_right (w 1) h1
      omega
  have hlower : ∑ α ∈ 𝒜, Finsupp.weight w α + (w 0 + w 1) ≤
      ∑ β ∈ multiIdxB n 2, Finsupp.weight w β := by
    rw [sum_weight_multiIdxB_eq_multiIdxB1 hn w, ← Finset.sum_sdiff h𝒜_sub_B1]
    have hpair_le : ∑ α ∈ ({θ, θ'} : Finset (Fin 2 →₀ ℕ)), Finsupp.weight w α ≤
        ∑ α ∈ multiIdxB1 n 2 \ 𝒜, Finsupp.weight w α :=
      Finset.sum_le_sum_of_subset hpair_sub
    rw [Finset.sum_pair hθ'_ne.symm] at hpair_le
    omega
  rw [minorWeightDefect_def]
  have hcast_𝔄 : ∑ α ∈ 𝔄, (Finsupp.weight w α : ℤ) =
      ((∑ α ∈ 𝔄, Finsupp.weight w α : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
  have hcast_B : ∑ β ∈ multiIdxB n 2, (Finsupp.weight w β : ℤ) =
      ((∑ β ∈ multiIdxB n 2, Finsupp.weight w β : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
  rw [hcast_𝔄, hcast_B]
  omega

/-- First subset-reduction criterion for `s = 2`: taking `𝒜 = C := 𝔄 \ C_n`, if `|B_1 \ C| ≥ 2`
and some `θ ∈ B_1 \ C` has `θ 0 ≥ 1`, then `(w 0 + w 1) * |B| ≥ c + (w 0 + w 1)`. -/
theorem general_sets_bound_case1 {n : ℕ} (hn : 1 ≤ n) {w : Fin 2 → ℕ}
    (hw : w 1 ≤ w 0) {𝔄 : Finset (Fin 2 →₀ ℕ)}
    (h𝔄_sub : 𝔄 ⊆ multiIdxA1 n 2)
    (hcard : 2 ≤ (multiIdxB1 n 2 \ (𝔄 \ multiIdxC n 2)).card)
    (hθ : ∃ θ ∈ multiIdxB1 n 2 \ (𝔄 \ multiIdxC n 2), 1 ≤ θ 0) :
    ((w 0 + w 1 : ℕ) : ℤ) * (multiIdxB n 2).card ≥ minorWeightDefect w n 𝔄 + (w 0 + w 1) := by
  refine general_sets_bound_core hn hw h𝔄_sub Finset.Subset.rfl ?_ hcard hθ
  simp

/-- Second subset-reduction criterion for `s = 2`: taking `𝒜 = C \ {θ}` for `θ ∈ C := 𝔄 \ C_n`
with `θ 0 ≥ 1`, if `|B_1 \ 𝒜| ≥ 2` and some `τ ∈ C_n \ 𝔄` satisfies `θ · w ≤ τ · w`, then
`(w 0 + w 1) * |B| ≥ c + (w 0 + w 1)`. -/
theorem general_sets_bound_case2 {n : ℕ} (hn : 1 ≤ n) {w : Fin 2 → ℕ}
    (hw : w 1 ≤ w 0) {𝔄 : Finset (Fin 2 →₀ ℕ)}
    (h𝔄_sub : 𝔄 ⊆ multiIdxA1 n 2)
    {θ : Fin 2 →₀ ℕ} (hθC : θ ∈ 𝔄 \ multiIdxC n 2) (hθ0 : 1 ≤ θ 0)
    (hcard : 2 ≤ (multiIdxB1 n 2 \ ((𝔄 \ multiIdxC n 2).erase θ)).card)
    (hτ : ∃ τ ∈ multiIdxC n 2 \ 𝔄, Finsupp.weight w θ ≤ Finsupp.weight w τ) :
    ((w 0 + w 1 : ℕ) : ℤ) * (multiIdxB n 2).card ≥ minorWeightDefect w n 𝔄 + (w 0 + w 1) := by
  set C : Finset (Fin 2 →₀ ℕ) := 𝔄 \ multiIdxC n 2
  have hsdiff : C \ C.erase θ = {θ} := by
    ext α
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hαC, hnot⟩
      by_contra hne
      exact hnot ⟨hne, hαC⟩
    · rintro rfl
      exact ⟨hθC, fun h ↦ h.1 rfl⟩
  have hθ_B1 : θ ∈ multiIdxB1 n 2 := by
    rcases Finset.mem_sdiff.mp hθC with ⟨h𝔄, hnotC⟩
    have hmem := h𝔄_sub h𝔄
    rw [multiIdxA1_eq_union hn, Finset.mem_union] at hmem
    exact hmem.resolve_right hnotC
  refine general_sets_bound_core hn hw h𝔄_sub (Finset.erase_subset θ C) ?_ hcard ?_
  · rw [hsdiff, Finset.sum_singleton]
    rcases hτ with ⟨τ, hτ_mem, hτ_le⟩
    exact hτ_le.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hτ_mem)
  · exact ⟨θ, Finset.mem_sdiff.mpr ⟨hθ_B1, Finset.notMem_erase θ C⟩, hθ0⟩

/-- Third subset-reduction criterion for `s = 2`: taking `𝒜 = C \ {θ, θ'}` for distinct
`θ, θ' ∈ C := 𝔄 \ C_n` with `θ 0 ≥ 1`, if there exist distinct `τ, τ' ∈ C_n \ 𝔄` with
`θ · w ≤ τ · w` and `θ' · w ≤ τ' · w`, then `(w 0 + w 1) * |B| ≥ c + (w 0 + w 1)`. -/
theorem general_sets_bound_case3 {n : ℕ} (hn : 1 ≤ n) {w : Fin 2 → ℕ}
    (hw : w 1 ≤ w 0) {𝔄 : Finset (Fin 2 →₀ ℕ)}
    (h𝔄_sub : 𝔄 ⊆ multiIdxA1 n 2)
    {θ θ' : Fin 2 →₀ ℕ} (hθC : θ ∈ 𝔄 \ multiIdxC n 2) (hθ'C : θ' ∈ 𝔄 \ multiIdxC n 2)
    (hθ_ne : θ ≠ θ') (hθ0 : 1 ≤ θ 0)
    (hτ : ∃ τ ∈ multiIdxC n 2 \ 𝔄, ∃ τ' ∈ multiIdxC n 2 \ 𝔄,
      τ ≠ τ' ∧ Finsupp.weight w θ ≤ Finsupp.weight w τ ∧
        Finsupp.weight w θ' ≤ Finsupp.weight w τ') :
    ((w 0 + w 1 : ℕ) : ℤ) * (multiIdxB n 2).card ≥ minorWeightDefect w n 𝔄 + (w 0 + w 1) := by
  set C : Finset (Fin 2 →₀ ℕ) := 𝔄 \ multiIdxC n 2
  set 𝒜 : Finset (Fin 2 →₀ ℕ) := (C.erase θ).erase θ'
  have h𝒜_sub : 𝒜 ⊆ C := (Finset.erase_subset θ' _).trans (Finset.erase_subset θ C)
  have hsdiff : C \ 𝒜 = {θ, θ'} := by
    ext α
    simp only [𝒜, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hαC, hnot⟩
      by_cases h1 : α = θ
      · exact Or.inl h1
      · by_cases h2 : α = θ'
        · exact Or.inr h2
        · exact absurd ⟨h2, h1, hαC⟩ hnot
    · rintro (rfl | rfl)
      · exact ⟨hθC, fun h ↦ h.2.1 rfl⟩
      · exact ⟨hθ'C, fun h ↦ h.1 rfl⟩
  have hC_sub_B1 : C ⊆ multiIdxB1 n 2 := by
    intro α hα
    rcases Finset.mem_sdiff.mp hα with ⟨h𝔄, hnotC⟩
    have hmem := h𝔄_sub h𝔄
    rw [multiIdxA1_eq_union hn, Finset.mem_union] at hmem
    exact hmem.resolve_right hnotC
  have hθ_mem : θ ∈ multiIdxB1 n 2 \ 𝒜 :=
    Finset.mem_sdiff.mpr ⟨hC_sub_B1 hθC, fun h ↦ (Finset.mem_erase.mp h).2 |> fun h' ↦
      Finset.notMem_erase θ C h'⟩
  have hθ'_mem : θ' ∈ multiIdxB1 n 2 \ 𝒜 :=
    Finset.mem_sdiff.mpr ⟨hC_sub_B1 hθ'C, Finset.notMem_erase θ' _⟩
  have hcard : 2 ≤ (multiIdxB1 n 2 \ 𝒜).card := by
    have hsub : ({θ, θ'} : Finset (Fin 2 →₀ ℕ)) ⊆ multiIdxB1 n 2 \ 𝒜 := by
      intro γ hγ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl <;> assumption
    calc 2 = ({θ, θ'} : Finset (Fin 2 →₀ ℕ)).card := (Finset.card_pair hθ_ne).symm
      _ ≤ (multiIdxB1 n 2 \ 𝒜).card := Finset.card_le_card hsub
  refine general_sets_bound_core hn hw h𝔄_sub h𝒜_sub ?_ hcard ⟨θ, hθ_mem, hθ0⟩
  rw [hsdiff, Finset.sum_pair hθ_ne]
  rcases hτ with ⟨τ, hτ_mem, τ', hτ'_mem, hτ_ne, hle1, hle2⟩
  have hpair_sub : ({τ, τ'} : Finset (Fin 2 →₀ ℕ)) ⊆ multiIdxC n 2 \ 𝔄 := by
    intro γ hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl <;> assumption
  have hsum_pair := Finset.sum_le_sum_of_subset (f := Finsupp.weight w) hpair_sub
  rw [Finset.sum_pair hτ_ne] at hsum_pair
  omega

end Papers.arxiv_2312_04677

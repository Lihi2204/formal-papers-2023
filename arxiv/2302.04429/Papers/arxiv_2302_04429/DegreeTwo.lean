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

public import Papers.arxiv_2302_04429.DegreeOneTwo
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-!
# Explicit Ramified Siegel Series Formulas in Degree Two (Theorem 6.2)

This module completes the explicit evaluation of $S_0(B, s)^\chi$ and $S_1(B, s)^\chi$ for
degree $n = 2$ (Theorem 6.2 of Masahiro Watanabe, *On the calculation of the ramified Siegel
series*, `arXiv:2302.04429`), including the $\mathbb{Q}_3$ counterexample to the misprinted
final exponent in `main.tex:1464-1467` and the sharp repaired identity, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

private lemma one_lt_natCard_residueField {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : 1 < Nat.card 𝓀[F] :=
  Finite.one_lt_card

private lemma natCast_ne_zero_of_one_lt {q : ℕ} (hq : 1 < q) : (q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

private lemma zpow_neg_eq_self_of_sq_eq_one {x : ℂ} (hx : x ^ 2 = 1) (k : ℤ) :
    x ^ (-k) = x ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_eq_of_mul_eq_one_right (by linear_combination hx)]

section DegreeTwoZero

private lemma explicitSiegelZeroChi_two_split {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (s : ℂ) :
    explicitSiegelZeroChi h2u hψ ϖ α e s =
      chiNegOne h2u ϖ *
        ((((Nat.card 𝓀[F] : ℂ) - 1) *
            ∑ i ∈ Finset.Icc 1 (e 0).toNat,
              (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2)) +
          ((if e 0 = e 1 then -(Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * ((e 0 : ℂ) + 1) - 2)
            else ((Nat.card 𝓀[F] : ℂ) - 1) *
              (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * ((e 0 : ℂ) + 1) - 2)) +
          ∑ lam ∈ Finset.Icc (-e 1 - 1) (-e 0 - 2),
            chiNegOne h2u ϖ ^ (-e 0 - 1 - lam) *
            (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (2 * s - 3) +
              ((-e 0 - 1 - lam : ℤ) : ℂ) * (s - 1) +
              ((rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) - 1) / 2) *
            (xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam *
              (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)))) := by
  rcases two_partitions_distinct with ⟨h12, h13, h23⟩
  rw [explicitSiegelZeroChi_def]
  dsimp only
  rw [weilConstant_sq_uniformizer_chi h2u hψ hc hϖ, involutionSet_two,
    Finset.sum_pair one_ne_swap_two,
    sigmaPartitions_two_one, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
    pair1_zero_sum h2u ϖ α e he01 s, zero_add,
    pair2_zero_sum h2u ϖ α e he0 he01 s,
    pair3_zero_sum_eq_filter h2u ϖ α e he0 he01 s,
    pair4_zero_sum h2u ϖ α e he0 he01 s,
    twoCycleCount_two_one, pow_zero, one_mul]
  ring

private lemma sum_Icc_split_two {q e0 m : ℕ} (hle : e0 + 1 ≤ m) (f : ℕ → ℂ) :
    ((q : ℂ) - 1) * (∑ i ∈ Finset.Icc 1 e0, f i) + ((q : ℂ) - 1) * f (e0 + 1) +
        ((q : ℂ) - 1) * (∑ i ∈ Finset.Icc (e0 + 2) m, f i) =
      ((q : ℂ) - 1) * ∑ i ∈ Finset.Icc 1 m, f i := by
  have h1 : Finset.Icc 1 (e0 + 1) = insert (e0 + 1) (Finset.Icc 1 e0) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : e0 + 1 ∉ Finset.Icc 1 e0 := by simp [Finset.mem_Icc]
  have h2 : Finset.Icc 1 m = Finset.Icc 1 (e0 + 1) ∪ Finset.Icc (e0 + 2) m := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (e0 + 1)) (Finset.Icc (e0 + 2) m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have := Finset.mem_Icc.mp hi1
    have := Finset.mem_Icc.mp hi2
    omega
  rw [h2, Finset.sum_union hdisj, h1, Finset.sum_insert hnot1]
  ring

/-- **Theorem 6.2 (`\label{degree2}`, `main.tex:1455-1456`):** explicit evaluation of
$S_0(B, s)^\chi$ for $n = 2$ when $e_1 + e_2$ is even. -/
theorem explicitSiegelZeroChi_two_even {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0) (ϖ : Fˣ)
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hev : Even (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let m : ℕ := ((e 0 + e 1) / 2).toNat
    explicitSiegelZeroChi h2u hψ ϖ α e s =
      chiNegOne h2u ϖ *
        ((q - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ ((3 - 2 * s) * (i : ℂ) - 2)) -
          q ^ ((3 - 2 * s) * ((m : ℂ) + 1) - 2)) := by
  dsimp only
  set m : ℕ := ((e 0 + e 1) / 2).toNat
  have hm : 2 * (m : ℤ) = e 0 + e 1 := by
    rcases hev with ⟨r, hr⟩
    have hr0 : 0 ≤ r := by omega
    have : (e 0 + e 1) / 2 = r := by omega
    dsimp [m]
    rw [this]
    omega
  rw [explicitSiegelZeroChi_two_split h2u hψ hc ϖ hϖ α e he0 he01 s]
  congr 1
  by_cases heq : e 0 = e 1
  · have hm_eq : (m : ℤ) = e 0 := by omega
    have hm_nat : m = (e 0).toNat := by omega
    have hm_c : (m : ℂ) = (e 0 : ℂ) := by exact_mod_cast hm_eq
    have hemp : Finset.Icc (-e 1 - 1) (-e 0 - 2) = ∅ := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [ite_eq_left heq, hemp, Finset.sum_empty, ← hm_c, hm_nat]
    ring
  · have hlt : e 0 < e 1 := lt_of_le_of_ne he01 heq
    have hsplit : Finset.Icc (-e 1 - 1) (-e 0 - 2) =
        insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (-e 1 - 1) ∉ Finset.Icc (-e 1) (-e 0 - 2) := by simp [Finset.mem_Icc]
    have hbd := pair3_zero_boundary_even h2u ϖ α e hlt hev s m hm
    rw [show (-e 1 - 1 : ℂ) = ((-e 1 - 1 : ℤ) : ℂ) by push_cast; ring] at hbd
    rw [ite_eq_right heq, hsplit, Finset.sum_insert hnot, hbd,
      pair3_zero_interior_sum h2u ϖ α e he0 s m (by rw [ite_eq_left hev, hm])]
    have hle : (e 0).toNat + 1 ≤ m := by
      rcases hev with ⟨r, hr⟩
      omega
    have hcomb := sum_Icc_split_two (q := (Nat.card 𝓀[F] : ℕ)) hle
      (fun i ↦ (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2))
    rw [show (((e 0).toNat + 1 : ℕ) : ℂ) = (e 0 : ℂ) + 1 by
      rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg he0]] at hcomb
    linear_combination hcomb

/-- Specialization of `explicitSiegelSeriesChi` at $n = 2$, $t = 0$, $e_1 + e_2$ even. -/
theorem explicitSiegelSeriesChi_two_even_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hev : Even (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let m : ℕ := ((e 0 + e 1) / 2).toNat
    explicitSiegelSeriesChi h2u hψ ϖ 0 α e s =
      chiNegOne h2u ϖ *
        ((q - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ ((3 - 2 * s) * (i : ℂ) - 2)) -
          q ^ ((3 - 2 * s) * ((m : ℂ) + 1) - 2)) := by
  rw [explicitSiegelSeriesChi_zero]
  exact explicitSiegelZeroChi_two_even h2u hψ hc ϖ hϖ α e he0 he01 hev s

/-- **Theorem 6.2 (`\label{degree2}`, `main.tex:1462-1463`):** explicit evaluation of
$S_0(B, s)^\chi$ for $n = 2$ when $e_1 + e_2$ is odd. -/
theorem explicitSiegelZeroChi_two_odd {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0) (ϖ : Fˣ)
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let m : ℕ := ((e 0 + e 1 + 1) / 2).toNat
    explicitSiegelZeroChi h2u hψ ϖ α e s =
      chiNegOne h2u ϖ *
        ((q - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ ((3 - 2 * s) * (i : ℂ) - 2)) +
          (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) *
            q ^ ((3 - 2 * s) * (((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) - (3 / 2 : ℂ))) := by
  dsimp only
  set m : ℕ := ((e 0 + e 1 + 1) / 2).toNat
  have hne : e 0 ≠ e 1 := by
    intro hEq
    rcases hodd with ⟨r, hr⟩
    omega
  have hlt : e 0 < e 1 := lt_of_le_of_ne he01 hne
  have hm : 2 * (m : ℤ) = e 0 + e 1 + 1 := by
    rcases hodd with ⟨r, hr⟩
    have hr0 : 0 ≤ r := by omega
    have : (e 0 + e 1 + 1) / 2 = r + 1 := by omega
    dsimp [m]
    rw [this]
    omega
  have hsplit : Finset.Icc (-e 1 - 1) (-e 0 - 2) =
      insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (-e 1 - 1) ∉ Finset.Icc (-e 1) (-e 0 - 2) := by simp [Finset.mem_Icc]
  have hbd := pair3_zero_boundary_odd h2u ϖ α e hlt hodd s
  rw [show (-e 1 - 1 : ℂ) = ((-e 1 - 1 : ℤ) : ℂ) by push_cast; ring] at hbd
  rw [explicitSiegelZeroChi_two_split h2u hψ hc ϖ hϖ α e he0 he01 s,
    ite_eq_right hne, hsplit, Finset.sum_insert hnot, hbd,
    pair3_zero_interior_sum h2u ϖ α e he0 s m
      (by rw [ite_eq_right (Int.not_even_iff_odd.mpr hodd), hm])]
  have hle : (e 0).toNat + 1 ≤ m := by omega
  have hcomb := sum_Icc_split_two (q := (Nat.card 𝓀[F] : ℕ)) hle
    (fun i ↦ (Nat.card 𝓀[F] : ℂ) ^ ((3 - 2 * s) * (i : ℂ) - 2))
  rw [show (((e 0).toNat + 1 : ℕ) : ℂ) = (e 0 : ℂ) + 1 by
    rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg he0]] at hcomb
  congr 1
  linear_combination hcomb

/-- Specialization of `explicitSiegelSeriesChi` at $n = 2$, $t = 0$, $e_1 + e_2$ odd. -/
theorem explicitSiegelSeriesChi_two_odd_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let m : ℕ := ((e 0 + e 1 + 1) / 2).toNat
    explicitSiegelSeriesChi h2u hψ ϖ 0 α e s =
      chiNegOne h2u ϖ *
        ((q - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ ((3 - 2 * s) * (i : ℂ) - 2)) +
          (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) *
            q ^ ((3 - 2 * s) * (((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) - (3 / 2 : ℂ))) := by
  rw [explicitSiegelSeriesChi_zero]
  exact explicitSiegelZeroChi_two_odd h2u hψ hc ϖ hϖ α e he0 he01 hodd s

end DegreeTwoZero

/-! ### Theorem 6.2 ($n = 2$, $t = 1$) — Even Case, Repaired Odd Case, and $\mathbb{Q}_3$ Witness -/

section DegreeTwoOne

private lemma two_one_pref_ne_zero {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (s : ℂ) :
    chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
      (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) ≠ 0 := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (chiNegOne_ne_zero h2u ϖ)) ?_) ?_
  · rw [chiUnit_neg]
    exact mul_ne_zero (chiNegOne_ne_zero h2u ϖ)
      (fun h0 ↦ by have := chiUnit_sq h2u ϖ (α 0); simp [h0] at this)
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)

private lemma explicitSiegelSeriesChi_two_one_reduce {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let E0 : ℂ := ((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) * q ^ E0 *
        (q⁻¹ +
          (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) * q ^ E0)⁻¹ *
            ∑ lam ∈ Finset.Icc (-e 1 - 1) (-e 0 - 1),
              chiNegOne h2u ϖ ^ lam *
              q ^ ((lam : ℂ) * (s - 2) +
                (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) / 2) *
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hq1 : (Nat.card 𝓀[F] : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero_of_one_lt hq
  rcases two_partitions_distinct with ⟨h12, h13, h23⟩
  rcases invariants_two_parts with ⟨hinv1, _, hinv3, hcr1, _, hcr3, _⟩
  rcases tailCounts_two with ⟨htc10, htc11, _, htc30, htc31, _, _, _⟩
  rcases tailTriangulars_two with ⟨htt10, htt11, htt30, htt31, _⟩
  have hfilt_swap : (Finset.range ([({0, 1} : Finset (Fin 2))].length + 1)).filter
      (fun k ↦ tailCount [({0, 1} : Finset (Fin 2))] k = 1) = ∅ := by
    simp only [tailCount_def]
    decide
  have hfilt_1 : (Finset.range ([({0} : Finset (Fin 2)), {1}].length + 1)).filter
      (fun k ↦ tailCount [({0} : Finset (Fin 2)), {1}] k = 1) = {1} := by
    simp only [tailCount_def]
    decide
  have hfilt_3 : (Finset.range ([({1} : Finset (Fin 2)), {0}].length + 1)).filter
      (fun k ↦ tailCount [({1} : Finset (Fin 2)), {0}] k = 1) = {1} := by
    simp only [tailCount_def]
    decide
  have htail1 : (((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico 1 2,
        blockFixedCount (1 : Equiv.Perm (Fin 2)) ([({0} : Finset (Fin 2)), {1}].getD l ∅)) *
      (Nat.card 𝓀[F] : ℂ) ^ tailTriangular [({0} : Finset (Fin 2)), {1}] 1) /
      ∏ l ∈ Finset.Ico 1 2, ((Nat.card 𝓀[F] : ℂ) ^
        tailTriangular [({0} : Finset (Fin 2)), {1}] l - 1)) = 1 := by
    have hbf : (∑ l ∈ Finset.Ico 1 2,
        blockFixedCount (1 : Equiv.Perm (Fin 2)) ([({0} : Finset (Fin 2)), {1}].getD l ∅)) = 1 := by
      simp only [blockFixedCount_def]
      decide
    rw [hbf, htt11, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton, htt11, pow_one,
      pow_one]
    field_simp [hq0, hq1]
  have htail3 : (((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico 1 2,
        blockFixedCount (1 : Equiv.Perm (Fin 2)) ([({1} : Finset (Fin 2)), {0}].getD l ∅)) *
      (Nat.card 𝓀[F] : ℂ) ^ tailTriangular [({1} : Finset (Fin 2)), {0}] 1) /
      ∏ l ∈ Finset.Ico 1 2, ((Nat.card 𝓀[F] : ℂ) ^
        tailTriangular [({1} : Finset (Fin 2)), {0}] l - 1)) = 1 := by
    have hbf : (∑ l ∈ Finset.Ico 1 2,
        blockFixedCount (1 : Equiv.Perm (Fin 2)) ([({1} : Finset (Fin 2)), {0}].getD l ∅)) = 1 := by
      simp only [blockFixedCount_def]
      decide
    rw [hbf, htt31, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton, htt31, pow_one,
      pow_one]
    field_simp [hq0, hq1]
  have hfilt0 : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
    ext m; simp [Subsingleton.elim m 0]
  have hfix1 : ({0} : Finset (Fin 2)).filter
      (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {0} := by decide
  have hfix3 : ({1} : Finset (Fin 2)).filter
      (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i) = {1} := by decide
  rw [explicitSiegelSeriesChi_def]
  dsimp only
  rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, involutionSet_two, Finset.sum_pair one_ne_swap_two,
    sigmaPartitions_two_swap, Finset.sum_singleton, hfilt_swap, Finset.sum_empty, mul_zero,
    add_zero, twoCycleCount_two_one, pow_zero, Nat.cast_zero, neg_zero, zpow_zero,
    mul_one, one_mul, sigmaPartitions_two_one, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23, hfilt_swap, Finset.sum_empty, zero_add,
    hfilt_1, Finset.sum_singleton, hfilt_3, Finset.sum_singleton]
  simp only [List.length_cons, List.length_nil, show 1 + 1 = 2 by rfl, hinv1, hinv3, hcr1,
    hcr3, add_zero]
  rw [htail1, htail3]
  simp only [mul_one, htc11, htc31, htt11, htt31, Nat.cast_one]
  rw [sum_nuIndexSet_two_len1 (1 : Equiv.Perm (Fin 2)) [({0} : Finset (Fin 2)), {1}] e,
    sum_nuIndexSet_two_len1 (1 : Equiv.Perm (Fin 2)) [({1} : Finset (Fin 2)), {0}] e,
    List.getD_cons_zero, List.getD_cons_zero, blockLowerBound_two_single,
    blockLowerBound_two_single]
  have hterm1 :
      (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℤ)) *
        ∑ lam ∈ Finset.Icc (-(e 0 + 1)) (-1),
          ∏ l : Fin 1,
            chiNegOne h2u ϖ ^ ((fun _ ↦ lam) l *
              ((tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℤ) - 1)) *
            (Nat.card 𝓀[F] : ℂ) ^ (((fun _ ↦ lam) l : ℂ) *
                ((s * (tailCount [({0} : Finset (Fin 2)), {1}] l.val : ℂ) -
                    (tailTriangular [({0} : Finset (Fin 2)), {1}] l.val : ℂ)) -
                  (s - 1)) +
              (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
                ([({0} : Finset (Fin 2)), {1}].getD l.val ∅) e
                  (∑ m ∈ Finset.univ.filter (· ≤ l), (fun _ ↦ lam) m) : ℂ) / 2) *
            ∏ i ∈ ([({0} : Finset (Fin 2)), {1}].getD l.val ∅).filter
                (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i
                (∑ m ∈ Finset.univ.filter (· ≤ l), (fun _ ↦ lam) m) =
      chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        (Nat.card 𝓀[F] : ℂ)⁻¹ := by
    have hmem : -(e 0 + 1) ∈ Finset.Icc (-(e 0 + 1)) (-1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single (-(e 0 + 1))]
    · simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero, htc10, Nat.cast_ofNat,
        show (2 : ℤ) - 1 = 1 by rfl, mul_one, htt10, hfix1, Finset.prod_singleton, hfilt0,
        Finset.sum_singleton, show -(e 0 + 1) = -e 0 - 1 by omega,
        rhoTildeTwo_two_one_zero e he01,
        xiFactorChi_two_zero_of_ge h2u ϖ α e (lam := -e 0 - 1) le_rfl (by omega),
        ↓reduceIte, zpow_neg_one]
      have hchi : chiNegOne h2u ϖ ^ (-e 0 - 1) * (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) =
          chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) := by
        rw [show -e 0 - 1 = -(e 0 + 1) by omega,
          zpow_neg_eq_self_of_sq_eq_one (chiNegOne_sq h2u ϖ), chiUnit_neg]
        ring
      have hpow : (Nat.card 𝓀[F] : ℂ)⁻¹ * (Nat.card 𝓀[F] : ℂ) ^
            (((-e 0 - 1 : ℤ) : ℂ) * ((s * 2 - 3) - (s - 1)) + (-1 : ℤ) / 2) =
          (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
            (Nat.card 𝓀[F] : ℂ)⁻¹ := by
        rw [mul_comm (Nat.card 𝓀[F] : ℂ)⁻¹]
        congr 2; push_cast; ring
      linear_combination (Nat.card 𝓀[F] : ℂ)⁻¹ *
        (Nat.card 𝓀[F] : ℂ) ^ (((-e 0 - 1 : ℤ) : ℂ) * ((s * 2 - 3) - (s - 1)) + (-1 : ℤ) / 2) *
          hchi + (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0)) * hpow
    · intro lam hlam hne
      have hlam' := Finset.mem_Icc.mp hlam
      have hxi0 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 0 lam = 0 := by
        rw [xiFactorChi_two_zero_of_ge h2u ϖ α e (lam := lam) (by omega) (by omega),
          ite_eq_right (by omega)]
      simp [hxi0]
    · intro habs; exact (habs hmem).elim
  have hterm3_simp :
      ((Nat.card 𝓀[F] : ℂ) ^ (-((0 : ℕ) : ℤ)) *
        ∑ lam ∈ Finset.Icc (-(e 1 + 1)) (-1),
          ∏ l : Fin 1,
            chiNegOne h2u ϖ ^ ((fun _ ↦ lam) l *
              ((tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℤ) - 1)) *
            (Nat.card 𝓀[F] : ℂ) ^ (((fun _ ↦ lam) l : ℂ) *
                ((s * (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℂ) -
                    (tailTriangular [({1} : Finset (Fin 2)), {0}] l.val : ℂ)) -
                  (s - 1)) +
              (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
                ([({1} : Finset (Fin 2)), {0}].getD l.val ∅) e
                  (∑ m ∈ Finset.univ.filter (· ≤ l), (fun _ ↦ lam) m) : ℂ) / 2) *
            ∏ i ∈ ([({1} : Finset (Fin 2)), {0}].getD l.val ∅).filter
                (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
              xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i
                (∑ m ∈ Finset.univ.filter (· ≤ l), (fun _ ↦ lam) m)) =
      ∑ lam ∈ Finset.Icc (-e 1 - 1) (-e 0 - 1),
        chiNegOne h2u ϖ ^ lam *
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (s - 2) +
          (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam := by
    rw [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
    have hvanish : ∀ lam ∈ Finset.Icc (-(e 1 + 1)) (-1), lam ∉ Finset.Icc (-e 1 - 1) (-e 0 - 1) →
        (∏ l : Fin 1,
          chiNegOne h2u ϖ ^ ((fun _ ↦ lam) l *
            ((tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℤ) - 1)) *
          (Nat.card 𝓀[F] : ℂ) ^ (((fun _ ↦ lam) l : ℂ) *
              ((s * (tailCount [({1} : Finset (Fin 2)), {0}] l.val : ℂ) -
                  (tailTriangular [({1} : Finset (Fin 2)), {0}] l.val : ℂ)) -
                (s - 1)) +
            (rhoTildeTwo (1 : Equiv.Perm (Fin 2))
              ([({1} : Finset (Fin 2)), {0}].getD l.val ∅) e
                (∑ m ∈ Finset.univ.filter (· ≤ l), (fun _ ↦ lam) m) : ℂ) / 2) *
          ∏ i ∈ ([({1} : Finset (Fin 2)), {0}].getD l.val ∅).filter
              (fun i ↦ (1 : Equiv.Perm (Fin 2)) i = i),
            xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i
              (∑ m ∈ Finset.univ.filter (· ≤ l), (fun _ ↦ lam) m)) = 0 := by
      intro lam hlam hnot
      have hlam' := Finset.mem_Icc.mp hlam
      have hge0 : 0 ≤ e 0 + lam := by
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        omega
      have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam = 0 := by
        rw [xiFactorChi_def]
        dsimp only
        rw [oddNegIndexSet_two_one_empty_of_nonneg e hge0]
        simp [show 0 ≤ e 1 + lam by omega]
      simp [hxi1]
    have hsub : Finset.Icc (-e 1 - 1) (-e 0 - 1) ⊆ Finset.Icc (-(e 1 + 1)) (-1) := by
      intro x hx
      have := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub hvanish]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero, htc30, Nat.cast_ofNat,
      show (2 : ℤ) - 1 = 1 by rfl, mul_one, htt30, hfix3,
      Finset.prod_singleton, hfilt0, Finset.sum_singleton]
    congr 2
    congr 2
    ring
  rw [hterm1, hterm3_simp]
  have hne_pref := two_one_pref_ne_zero h2u ϖ α e s
  have hassoc : weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
      chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
      (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
          (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2)) := by
    ring
  rw [hassoc, mul_assoc (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ),
    mul_add (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) * _),
    mul_inv_cancel_left₀ hne_pref]

private lemma two_one_interior_sum {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (s : ℂ) (k : ℕ)
    (hk : if Even (e 0 + e 1) then 2 * (k : ℤ) = e 1 - e 0
      else 2 * (k : ℤ) + 1 = e 1 - e 0) :
    (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2))⁻¹ *
      (∑ lam ∈ Finset.Icc (-e 1) (-e 0 - 1),
        chiNegOne h2u ϖ ^ lam *
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (s - 2) +
          (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam) =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) *
        ∑ u ∈ Finset.range (if Even (e 0 + e 1) then k else k + 1),
          ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ u := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hne_pref := two_one_pref_ne_zero h2u ϖ α e s
  have heven_zero : ∀ lam ∈ Finset.Icc (-e 1) (-e 0 - 1), ¬ Odd (e 0 - lam) →
      chiNegOne h2u ϖ ^ lam *
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (s - 2) +
          (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e lam : ℂ) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 lam = 0 := by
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
      (fun x hx hne ↦ by by_contra hn; exact hne (heven_zero x hx hn)), Finset.mul_sum,
    Finset.mul_sum]
  refine (Finset.sum_bij (fun (u : ℕ) _ ↦ -e 0 - 1 - 2 * (u : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro u hu
    rw [Finset.mem_range] at hu
    have hle : -e 1 ≤ -e 0 - 1 - 2 * (u : ℤ) := by
      by_cases hev : Even (e 0 + e 1)
      · rw [ite_eq_left hev] at hu hk; omega
      · rw [ite_eq_right hev] at hu hk; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, by omega⟩, ⟨e 0 + (u : ℤ), by omega⟩⟩
  · intro u₁ _ u₂ _ h; omega
  · intro lam hlam
    rcases Finset.mem_filter.mp hlam with ⟨hlam_mem, hodd⟩
    have hlam' := Finset.mem_Icc.mp hlam_mem
    rcases hodd with ⟨r, hr⟩
    refine ⟨(r - e 0).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · by_cases hev : Even (e 0 + e 1)
      · rw [ite_eq_left hev] at hk ⊢; omega
      · rw [ite_eq_right hev] at hk ⊢; omega
    · omega
  · intro u hu
    rw [Finset.mem_range] at hu
    have hle : -e 1 ≤ -e 0 - 1 - 2 * (u : ℤ) := by
      by_cases hev : Even (e 0 + e 1)
      · rw [ite_eq_left hev] at hu hk; omega
      · rw [ite_eq_right hev] at hu hk; omega
    have hodd : Odd (e 0 - (-e 0 - 1 - 2 * (u : ℤ))) := ⟨e 0 + (u : ℤ), by omega⟩
    have hB1 : oddNegIndexSet e (1 : Fin 2) (-e 0 - 1 - 2 * (u : ℤ)) = {0} := by
      rw [oddNegIndexSet_two_one_of_neg e (by omega), ite_eq_left hodd]
    have hxi1 : xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1
        (-e 0 - 1 - 2 * (u : ℤ)) =
        chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ := by
      rw [xiFactorChi_def]
      dsimp only
      rw [hB1]
      simp only [Finset.prod_singleton, Finset.card_singleton, Nat.not_even_one, ↓reduceIte,
        show 0 ≤ e 1 + (-e 0 - 1 - 2 * (u : ℤ)) by omega]
      ring
    have hchi : chiNegOne h2u ϖ ^ (-e 0 - 1 - 2 * (u : ℤ)) = chiNegOne h2u ϖ ^ (e 0 + 1) :=
      zpow_eq_of_sq_eq_one_of_even_sub (chiNegOne_sq h2u ϖ) ⟨-(e 0 + 1 + (u : ℤ)), by omega⟩
    have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 0 - 1 - 2 * (u : ℤ)) =
        -1 - 2 * (u : ℤ) := by
      rw [rhoTildeTwo_two_one_one e (by omega), min_eq_right (by omega)]
      omega
    have hc0 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
    have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
    have hchi_tot : chiNegOne h2u ϖ ^ (e 0 + 1) *
        (chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ) =
        (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0)) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) := by
      rw [chiUnit_neg]
      ring
    have hpow : (Nat.card 𝓀[F] : ℂ) ^ (((-e 0 - 1 - 2 * (u : ℤ) : ℤ) : ℂ) * (s - 2) +
          ((-1 - 2 * (u : ℤ) : ℤ) : ℂ) / 2) =
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
          ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ u := by
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq0]
      congr 1; push_cast; ring
    rw [hchi, hxi1, hrho, hpow]
    have hrew : chiNegOne h2u ϖ ^ (e 0 + 1) *
        ((Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
          ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ u) *
        (chiUnit h2u ϖ (α 0) * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * chiNegOne h2u ϖ) =
        (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
          (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2)) *
        ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) * ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ u) := by
      linear_combination ((Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) +
        (e 0 : ℂ) / 2) * ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ u) * hchi_tot
    rw [hrew, inv_mul_cancel_left₀ hne_pref]

/-- Cleared-denominator form of **Theorem 6.2 (`\label{degree2}`, `main.tex:1457-1458`)**:
$(1 - q^{3-2s}) S_1(B, s)^\chi$ for $n = 2$ when $e_1 + e_2$ is even. -/
theorem explicitSiegelSeriesChi_two_even_one_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hev : Even (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (3 - 2 * s)) * explicitSiegelSeriesChi h2u hψ ϖ 1 α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        ((1 - q ^ (2 - 2 * s)) *
          (1 - q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ))))) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hne_pref := two_one_pref_ne_zero h2u ϖ α e s
  set k : ℕ := ((e 1 - e 0) / 2).toNat
  have hk : 2 * (k : ℤ) = e 1 - e 0 := by
    rcases hev with ⟨r, hr⟩
    have : e 1 - e 0 = 2 * (r - e 0) := by omega
    have hdiv : (e 1 - e 0) / 2 = r - e 0 := by omega
    dsimp [k]
    rw [hdiv]
    omega
  have hsplit : Finset.Icc (-e 1 - 1) (-e 0 - 1) =
      insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (-e 1 - 1) ∉ Finset.Icc (-e 1) (-e 0 - 1) := by simp [Finset.mem_Icc]
  have hbd : chiNegOne h2u ϖ ^ (-e 1 - 1) *
      (Nat.card 𝓀[F] : ℂ) ^ (((-e 1 - 1 : ℤ) : ℂ) * (s - 2) +
        (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) : ℂ) / 2) *
      xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) =
      (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2)) *
      (-(Nat.card 𝓀[F] : ℂ)⁻¹ * ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ k) := by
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
    have hchi : chiNegOne h2u ϖ ^ (-e 1 - 1) = chiNegOne h2u ϖ ^ (e 0 + 1) :=
      zpow_eq_of_sq_eq_one_of_even_sub (chiNegOne_sq h2u ϖ) ⟨-(r + 1), by omega⟩
    have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) = e 0 - e 1 - 2 := by
      rw [rhoTildeTwo_two_one_one e (by omega), min_eq_left (by omega)]
      omega
    have hpow : (Nat.card 𝓀[F] : ℂ) ^ ((-e 1 - 1 : ℂ) * (s - 2) +
          ((e 0 : ℂ) - (e 1 : ℂ) - 2) / 2) * (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) =
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
          ((Nat.card 𝓀[F] : ℂ)⁻¹ * ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ k) := by
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq0,
        ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      have hk_c : (e 1 : ℂ) - (e 0 : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk.symm
      congr 1; linear_combination -s * hk_c + 3 / 2 * hk_c
    rw [hchi, hxi1, hrho, chiUnit_neg]
    push_cast at hpow ⊢
    linear_combination (chiNegOne h2u ϖ ^ (e 0 + 1) *
      -(chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)) * hpow
  rw [explicitSiegelSeriesChi_two_one_reduce h2u hψ ϖ α e he0 he01 s]
  dsimp only
  rw [hsplit, Finset.sum_insert hnot,
    mul_add (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
      (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2))⁻¹,
    hbd, inv_mul_cancel_left₀ hne_pref,
    two_one_interior_sum h2u ϖ α e s k (by rw [ite_eq_left hev, hk]),
    ite_eq_left hev]
  set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  set X : ℂ := q ^ (3 - 2 * s)
  set Y2 : ℂ := q ^ (2 - 2 * s)
  have hX_inv : q⁻¹ * X = Y2 := by
    dsimp [X, Y2]
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq0]
    congr 1; ring
  have hXk : q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ))) = X ^ k := by
    have hk_c : (e 1 : ℂ) - (e 0 : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk.symm
    rw [hk_c, show ((3 / 2 : ℂ) - s) * (2 * (k : ℂ)) = (k : ℂ) * (3 - 2 * s) by ring,
      Complex.cpow_nat_mul]
  have hgeom := geom_sum_mul_neg X k
  rw [hXk]
  linear_combination (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
    chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
    q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2)) *
    ((1 - q⁻¹) * hgeom - (1 - X ^ k) * hX_inv)

/-- **Theorem 6.2 (`\label{degree2}`, `main.tex:1457-1458`):** explicit evaluation of
$S_1(B, s)^\chi$ for $n = 2$ when $e_1 + e_2$ is even. -/
theorem explicitSiegelSeriesChi_two_even_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hev : Even (e 0 + e 1)) (s : ℂ)
    (hq3 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        ((1 - q ^ (2 - 2 * s)) *
          (1 - q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)))) / (1 - q ^ (3 - 2 * s))) := by
  dsimp only
  have hmul := explicitSiegelSeriesChi_two_even_one_mul h2u hψ ϖ α e he0 he01 hev s
  dsimp only at hmul
  rw [mul_div_assoc', eq_div_iff hq3]
  linear_combination hmul

/-- Cleared-denominator form of the repaired **Theorem 6.2 (`\label{degree2}`,
`main.tex:1464-1467`)**: $(1 - q^{3-2s}) S_1(B, s)^\chi$ for $n = 2$ when $e_1 + e_2$ is odd. -/
theorem explicitSiegelSeriesChi_two_odd_one_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (3 - 2 * s)) * explicitSiegelSeriesChi h2u hψ ϖ 1 α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        (1 + chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s)) *
        (1 - chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s) +
          chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) -
          q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ) + 1))) := by
  have hq : 1 < Nat.card 𝓀[F] := one_lt_natCard_residueField
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCast_ne_zero_of_one_lt hq
  have hne_pref := two_one_pref_ne_zero h2u ϖ α e s
  have hlt : e 0 < e 1 := lt_of_le_of_ne he01 (fun hEq ↦ by rcases hodd with ⟨r, hr⟩; omega)
  set k : ℕ := ((e 1 - e 0 - 1) / 2).toNat
  have hk : 2 * (k : ℤ) + 1 = e 1 - e 0 := by
    rcases hodd with ⟨r, hr⟩
    have : e 1 - e 0 - 1 = 2 * (r - e 0) := by omega
    have hdiv : (e 1 - e 0 - 1) / 2 = r - e 0 := by omega
    dsimp [k]
    rw [hdiv]
    omega
  have hsplit : Finset.Icc (-e 1 - 1) (-e 0 - 1) =
      insert (-e 1 - 1) (Finset.Icc (-e 1) (-e 0 - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (-e 1 - 1) ∉ Finset.Icc (-e 1) (-e 0 - 1) := by simp [Finset.mem_Icc]
  have hbd : chiNegOne h2u ϖ ^ (-e 1 - 1) *
      (Nat.card 𝓀[F] : ℂ) ^ (((-e 1 - 1 : ℤ) : ℂ) * (s - 2) +
        (rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) : ℂ) / 2) *
      xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e 1 (-e 1 - 1) =
      (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2)) *
      (chiUnit h2u ϖ (-(α 0 * α 1)) *
        ((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ k * (Nat.card 𝓀[F] : ℂ) ^ (1 - s)) := by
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
    have hchi : chiNegOne h2u ϖ ^ (-e 1 - 1) = chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) :=
      zpow_eq_mul_of_sq_eq_one_of_odd_sub (chiNegOne_sq h2u ϖ) ⟨-(r + 2), by omega⟩
    have hc0 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
    have hcn : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
    have hchi_tot : (chiNegOne h2u ϖ * chiNegOne h2u ϖ ^ (e 0 + 1)) *
        (chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ) =
        chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) := by
      rw [chiUnit_neg, chiUnit_neg, chiUnit_mul]
      linear_combination -(chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 1) *
        chiNegOne h2u ϖ ^ 2) * hc0
    have hrho : rhoTildeTwo (1 : Equiv.Perm (Fin 2)) {1} e (-e 1 - 1) = e 0 - e 1 - 2 := by
      rw [rhoTildeTwo_two_one_one e (by omega), min_eq_left (by omega)]
      omega
    have hpow : (Nat.card 𝓀[F] : ℂ) ^ ((-e 1 - 1 : ℂ) * (s - 2) +
          ((e 0 : ℂ) - (e 1 : ℂ) - 2) / 2) =
        (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
          (((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ k * (Nat.card 𝓀[F] : ℂ) ^ (1 - s)) := by
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      have hk_c : (e 1 : ℂ) - (e 0 : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast hk.symm
      congr 1; linear_combination -s * hk_c + 3 / 2 * hk_c
    rw [hchi, hxi1, hrho]
    push_cast
    rw [hpow]
    linear_combination ((Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) +
      (e 0 : ℂ) / 2) * (((Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s)) ^ k *
      (Nat.card 𝓀[F] : ℂ) ^ (1 - s))) * hchi_tot
  rw [explicitSiegelSeriesChi_two_one_reduce h2u hψ ϖ α e he0 he01 s]
  dsimp only
  rw [hsplit, Finset.sum_insert hnot,
    mul_add (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
      (Nat.card 𝓀[F] : ℂ) ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2))⁻¹,
    hbd, inv_mul_cancel_left₀ hne_pref,
    two_one_interior_sum h2u ϖ α e s k
      (by rw [ite_eq_right (Int.not_even_iff_odd.mpr hodd), hk]),
    ite_eq_right (Int.not_even_iff_odd.mpr hodd)]
  set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  set X : ℂ := q ^ (3 - 2 * s)
  set Y : ℂ := q ^ (1 - s)
  set η : ℂ := chiUnit h2u ϖ (-(α 0 * α 1))
  have hη : η ^ 2 = 1 := chiUnit_sq h2u ϖ (-(α 0 * α 1))
  have hXY : q⁻¹ * X = Y ^ 2 := by
    dsimp [X, Y]
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq0,
      ← Complex.cpow_nat_mul (n := 2)]
    congr 1; push_cast; ring
  have hXk_bd : q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) = X ^ k * Y := by
    have hk_c : (e 1 : ℂ) - (e 0 : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast hk.symm
    rw [hk_c, show ((3 / 2 : ℂ) - s) * (2 * (k : ℂ) + 1) - 1 / 2 =
      (k : ℂ) * (3 - 2 * s) + (1 - s) by ring, Complex.cpow_add _ _ hq0, Complex.cpow_nat_mul]
  have hXk_next : q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ) + 1)) = X ^ (k + 1) := by
    have hk_c : (e 1 : ℂ) - (e 0 : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast hk.symm
    rw [hk_c, show ((3 / 2 : ℂ) - s) * (2 * (k : ℂ) + 1 + 1) = ((k + 1 : ℕ) : ℂ) * (3 - 2 * s) by
      push_cast; ring, Complex.cpow_nat_mul]
  have hgeom := geom_sum_mul_neg X (k + 1)
  rw [hXk_bd, hXk_next]
  linear_combination (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
    chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
    q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2)) *
    ((1 - q⁻¹) * hgeom - (1 - X ^ k) * hXY + Y ^ 2 * (1 - X ^ k) * hη)

/-- **Repaired Theorem 6.2 (`\label{degree2}`, `main.tex:1464-1467`):** explicit evaluation of
$S_1(B, s)^\chi$ for $n = 2$ when $e_1 + e_2$ is odd (with corrected exponent
$(3/2 - s)(e_2 - e_1 + 1)$ in the final term). -/
theorem explicitSiegelSeriesChi_two_odd_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 2 → 𝒪[F]ˣ)
    (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hq3 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s) ≠ 0) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
        q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        ((1 + chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s)) / (1 - q ^ (3 - 2 * s))) *
        (1 - chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s) +
          chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) -
          q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ) + 1))) := by
  dsimp only
  have hmul := explicitSiegelSeriesChi_two_odd_one_mul h2u hψ ϖ α e he0 he01 hodd s
  dsimp only at hmul
  rw [mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hq3]
  linear_combination hmul

/-- **Counterexample for Theorem 6.2 (`main.tex:1464-1467`, $S_1(B, s)^\chi$ for $e_1 + e_2$
odd):** over $\mathbb{Q}_3$ with uniformizer $\pi = 3$, order-zero additive character
`padicNegStdAddChar 3`, $\alpha_1 = \alpha_2 = 1$, $e = (0, 1)$, and $s = 2$, all standing
hypotheses hold and $1 - q^{3-2s} \ne 0$, yet `explicitSiegelSeriesChi` differs from the literal
printed expression carrying exponent $(3/2 - s)(e_2 - e_1)$ in the final term. -/
theorem explicitSiegelSeriesChi_two_odd_one_paper_ne_padicThree :
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let α : Fin 2 → 𝒪[ℚ_[3]]ˣ := fun _ ↦ 1
    let e : Fin 2 → ℤ := ![0, 1]
    let q : ℂ := (Nat.card 𝓀[ℚ_[3]] : ℂ)
    let s : ℂ := 2
    addCharConductor hψ = 0 ∧ TauCeti.normalizedValuation ℚ_[3] ϖ = .ofAdd 1 ∧
      0 ≤ e 0 ∧ e 0 ≤ e 1 ∧ Odd (e 0 + e 1) ∧ 1 - q ^ (3 - 2 * s) ≠ 0 ∧
      explicitSiegelSeriesChi h2u hψ ϖ 1 α e s ≠
        weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
          chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
          q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
          ((1 + chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s)) / (1 - q ^ (3 - 2 * s))) *
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s) +
            chiUnit h2u ϖ (-(α 0 * α 1)) *
              q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) -
            q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)))) := by
  dsimp only
  set hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
  set h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  set ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  set α : Fin 2 → 𝒪[ℚ_[3]]ˣ := fun _ ↦ 1
  set e : Fin 2 → ℤ := ![0, 1]
  have hc : addCharConductor hψ = 0 := addCharConductor_padicNegStdAddChar 3
  have hϖ : TauCeti.normalizedValuation ℚ_[3] ϖ = .ofAdd 1 :=
    (isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self 3)
  have he0 : 0 ≤ e 0 := by simp [e]
  have he01 : e 0 ≤ e 1 := by simp [e]
  have hodd : Odd (e 0 + e 1) := by simp [e]
  have hq_val : (Nat.card 𝓀[ℚ_[3]] : ℂ) = 3 := by
    rw [Padic.natCard_residueField]; norm_num
  have hq3 : 1 - (Nat.card 𝓀[ℚ_[3]] : ℂ) ^ (3 - 2 * (2 : ℂ)) ≠ 0 := by
    rw [hq_val, show (3 - 2 * (2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one]
    norm_num
  refine ⟨hc, hϖ, he0, he01, hodd, hq3, ?_⟩
  rw [explicitSiegelSeriesChi_two_odd_one h2u hψ ϖ α e he0 he01 hodd 2 hq3]
  have hchi_neg : chiNegOne h2u ϖ = -1 := by
    rw [chiNegOne_def, ramifiedQuadChar_apply]
    change ((TauCeti.hilbertSymbol ϖ (-1) : ℤ) : ℂ) = -1
    have hϖ_eq : ϖ = Units.mk0 ((3 : ℕ) : ℚ_[3])
        (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime 3).ne_zero) := by
      ext; simp [ϖ]
    rw [hϖ_eq, TauCeti.hilbertSymbol_comm,
      Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three (p := 3) rfl]
    norm_num
  have hchi1 : chiUnit h2u ϖ (-α 0) = -1 := by
    simp [α, chiUnit_neg, hchi_neg]
  have hchi12 : chiUnit h2u ϖ (-(α 0 * α 1)) = -1 := by
    simp [α, chiUnit_neg, hchi_neg]
  have hwc_ne : weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ≠ 0 :=
    weilConstant_ne_zero hψ (two_ne_zero_of_isUnit_int h2u) ϖ
  have he0_val : e 0 = 0 := by simp [e]
  have he1_val : e 1 = 1 := by simp [e]
  intro hEq
  rw [hq_val, hchi_neg, hchi1, hchi12, he0_val, he1_val] at hEq
  simp only [Int.cast_zero, Int.cast_one, zero_add, sub_zero, zero_div, add_zero, mul_one,
    zpow_one, neg_one_mul] at hEq
  have hpref_ne : weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * (-1) * (-1) *
      (3 : ℂ) ^ ((3 / 2 : ℂ) - 2) * ((1 + -((3 : ℂ) ^ (1 - (2 : ℂ)))) /
        (1 - (3 : ℂ) ^ (3 - 2 * (2 : ℂ)))) ≠ 0 := by
    have hnum : 1 + -((3 : ℂ) ^ (1 - (2 : ℂ))) ≠ 0 := by
      rw [show (1 - (2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one]
      norm_num
    have hden : 1 - (3 : ℂ) ^ (3 - 2 * (2 : ℂ)) ≠ 0 := by
      rw [show (3 - 2 * (2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one]
      norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hwc_ne (by norm_num)) (by norm_num))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))) (div_ne_zero hnum hden)
  have hdiff := mul_left_cancel₀ hpref_ne hEq
  have hpow_eq : (3 : ℂ) ^ (((3 / 2 : ℂ) - 2) * (1 + 1)) = (3 : ℂ) ^ ((3 / 2 : ℂ) - 2) := by
    linear_combination -hdiff
  have h3_1 : (3 : ℂ) ^ (((3 / 2 : ℂ) - 2) * (1 + 1)) = (3 : ℂ)⁻¹ := by
    rw [show ((3 / 2 : ℂ) - 2) * (1 + 1) = -1 by norm_num, Complex.cpow_neg_one]
  have h3_half : ((3 : ℂ) ^ ((3 / 2 : ℂ) - 2)) ^ (2 : ℕ) = (3 : ℂ) ^ (-1 : ℂ) := by
    rw [← Complex.cpow_nat_mul]
    congr 1; norm_num
  have hsq : ((3 : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
    calc ((3 : ℂ)⁻¹) ^ 2 = ((3 : ℂ) ^ ((3 / 2 : ℂ) - 2)) ^ 2 := by rw [← hpow_eq, h3_1]
      _ = (3 : ℂ) ^ (-1 : ℂ) := h3_half
      _ = (3 : ℂ)⁻¹ := Complex.cpow_neg_one 3
  norm_num at hsq

end DegreeTwoOne

end Papers.arxiv_2302_04429

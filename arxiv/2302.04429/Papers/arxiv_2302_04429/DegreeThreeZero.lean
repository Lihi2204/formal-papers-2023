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

public import Papers.arxiv_2302_04429.DegreeThreeEven

/-!
# Explicit Degree-Three Siegel Series: $d = 0$ Decomposition and $\xi$-Evaluations

This module decomposes `explicitSiegelZeroChi` at $n = 3$ into the 11 surviving partition terms
`partTerm` (`explicitSiegelZeroChi_three_split`) and establishes the closed evaluations of the
degree-3 $\xi$-factors and combinatorial invariants needed for Theorem 6.3 ($d = 0$) in Masahiro
Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.xiChi`, `Papers.arxiv_2302_04429.xiChi_def`: degree-3 $\xi$-factor
  specialization of `xiFactorChi`.
- `Papers.arxiv_2302_04429.partTerm`, `Papers.arxiv_2302_04429.partTerm_def`: single
  $(\sigma, L)$-partition summand of `explicitSiegelZeroChi` at $n = 3$.
- `Papers.arxiv_2302_04429.explicitSiegelZeroChi_three_split`: reduction of
  `explicitSiegelZeroChi` at $s + 2$ to the 11 nonvanishing `partTerm` contributions.
- `Papers.arxiv_2302_04429.xiFactorChi_three_0`, `xiFactorChi_three_1`,
  `xiFactorChi_three_2_eval`, `xiFactorChi_three_1_2_of_ge`, `xiFactorChi_three_1_bd`,
  `xiFactorChi_three_2_of_ge`, `xiFactorChi_three_2_eq_neg_one`: closed evaluations of `xiChi`.

## Source correspondence

- `main.tex` lines 1480–1509 (Section 6.3, Theorem 6.3, $d = 0$).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section VanishingAndCollapse

private noncomputable abbrev qC (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (Nat.card 𝓀[F] : ℂ)

private noncomputable abbrev Hq (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (qC F) ^ (1 / 2 : ℂ)

private noncomputable abbrev Xq (F : Type*) [Field F] [ValuativeRel F] (s : ℂ) : ℂ :=
  (qC F) ^ (-s)

private lemma mem_block_of_mem_foldr {α : Type*} [DecidableEq α] (L : List (Finset α)) {x : α}
    (hx : x ∈ L.foldr (· ∪ ·) ∅) : ∃ l : Fin L.length, x ∈ L.getD l.val ∅ := by
  induction L with
  | nil => simp at hx
  | cons S t ih =>
    rcases Finset.mem_union.mp (by simpa using hx) with hS | ht
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simpa using hS⟩
    · obtain ⟨⟨j, hj⟩, hjx⟩ := ih ht; exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, by simpa using hjx⟩

/-- Collapse a `nuIndexSet` sum of length `1` in degree `3` to a `Finset.Icc` sum. -/
theorem sum_nuIndexSet_three_len1 (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3)))
    (e : Fin 3 → ℤ) (g : (Fin 1 → ℤ) → ℂ) :
    (∑ ν ∈ nuIndexSet σ L 1 e, g ν) =
      ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ (L.getD 0 ∅) e) (-1), g (fun _ ↦ l₀) :=
  Finset.sum_bij (fun ν _ ↦ ν 0)
    (fun ν hν ↦ Finset.mem_Icc.mpr (by
      have h0 := (mem_nuIndexSet_iff.mp hν).2 0
      rw [show (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} by decide, Finset.sum_singleton,
        Fin.val_zero] at h0
      exact h0))
    (fun _ _ _ _ h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
    (fun l₀ hl₀ ↦ ⟨fun _ ↦ l₀, mem_nuIndexSet_iff.mpr ⟨fun l hl ↦ by omega, fun l ↦ by
      rw [Subsingleton.elim l 0, show (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} by decide,
        Finset.sum_singleton, Fin.val_zero]
      exact Finset.mem_Icc.mp hl₀⟩, rfl⟩)
    (fun _ _ ↦ by congr 1; ext i; rw [Subsingleton.elim i 0])

/-- Collapse a `nuIndexSet` sum of length `2` in degree `3` to a nested `Finset.Icc` sum. -/
theorem sum_nuIndexSet_three_len2 (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3)))
    (e : Fin 3 → ℤ) (g : (Fin 2 → ℤ) → ℂ) :
    (∑ ν ∈ nuIndexSet σ L 2 e, g ν) =
      ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ (L.getD 0 ∅) e) (-2),
        ∑ l₁ ∈ Finset.Icc (max (-blockLowerBound σ (L.getD 1 ∅) e) (l₀ + 1)) (-1),
          g ![l₀, l₁ - l₀] := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun ν _ ↦ ⟨ν 0, ν 0 + ν 1⟩)
    (fun ν hν ↦ by
      rw [mem_nuIndexSet_iff] at hν
      have h0 := hν.2 0; have h1 := hν.2 1; have hp1 := hν.1 1 (by decide)
      rw [show (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} by decide, Finset.sum_singleton] at h0
      rw [show (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h1
      simp only [Finset.mem_sigma, Finset.mem_Icc, max_le_iff]
      exact ⟨⟨h0.1, by omega⟩, ⟨⟨h1.1, by omega⟩, h1.2⟩⟩)
    (fun _ _ _ _ h ↦ by
      have h0 := congrArg Sigma.fst h; have h1 := congrArg Sigma.snd h
      dsimp only at h0 h1; ext i; match i with | 0 => exact h0 | 1 => omega)
    (fun ⟨l₀, l₁⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, max_le_iff] at hp
      refine ⟨![l₀, l₁ - l₀], mem_nuIndexSet_iff.mpr ⟨fun l hl ↦ ?_, fun l ↦ ?_⟩, by simp⟩
      · match l with | 0 => simp at hl | 1 => change 0 < l₁ - l₀; omega
      · match l with
        | 0 =>
          rw [show (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} by decide, Finset.sum_singleton]
          simp only [Fin.val_zero]; change -_ ≤ l₀ ∧ l₀ ≤ -1; omega
        | 1 =>
          rw [show (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} by decide,
            Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
          simp only [Fin.val_one]; change -_ ≤ l₀ + (l₁ - l₀) ∧ l₀ + (l₁ - l₀) ≤ -1; omega)
    (fun _ _ ↦ by congr 1; ext i; match i with | 0 => simp | 1 => simp)

/-- Collapse a `nuIndexSet` sum of length `3` in degree `3` to a triple `Finset.Icc` sum. -/
theorem sum_nuIndexSet_three_len3 (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3)))
    (e : Fin 3 → ℤ) (g : (Fin 3 → ℤ) → ℂ) :
    (∑ ν ∈ nuIndexSet σ L 3 e, g ν) =
      ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ (L.getD 0 ∅) e) (-3),
        ∑ l₁ ∈ Finset.Icc (max (-blockLowerBound σ (L.getD 1 ∅) e) (l₀ + 1)) (-2),
          ∑ l₂ ∈ Finset.Icc (max (-blockLowerBound σ (L.getD 2 ∅) e) (l₁ + 1)) (-1),
            g ![l₀, l₁ - l₀, l₂ - l₁] := by
  conv_rhs => enter [2, l₀]; rw [Finset.sum_sigma']
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun ν _ ↦ ⟨ν 0, ⟨ν 0 + ν 1, ν 0 + ν 1 + ν 2⟩⟩)
    (fun ν hν ↦ by
      rw [mem_nuIndexSet_iff] at hν
      have h0 := hν.2 0; have h1 := hν.2 1; have h2 := hν.2 2
      have hp1 := hν.1 1 (by decide); have hp2 := hν.1 2 (by decide)
      rw [show (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} by decide, Finset.sum_singleton] at h0
      rw [show (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h1
      rw [show (Finset.univ.filter (· ≤ (2 : Fin 3))) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at h2
      simp only [Finset.mem_sigma, Finset.mem_Icc, max_le_iff]
      exact ⟨⟨h0.1, by omega⟩, ⟨⟨h1.1, by omega⟩, by omega⟩,
        ⟨⟨by simpa [add_assoc] using h2.1, by omega⟩, by simpa [add_assoc] using h2.2⟩⟩)
    (fun _ _ _ _ h ↦ by
      have h0 := congrArg Sigma.fst h; have h1 := congrArg (fun q ↦ q.2.1) h
      have h2 := congrArg (fun q ↦ q.2.2) h; dsimp only at h0 h1 h2
      ext i; match i with | 0 => exact h0 | 1 => omega | 2 => omega)
    (fun ⟨l₀, ⟨l₁, l₂⟩⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, max_le_iff] at hq
      refine ⟨![l₀, l₁ - l₀, l₂ - l₁], mem_nuIndexSet_iff.mpr ⟨fun l hl ↦ ?_, fun l ↦ ?_⟩, by simp⟩
      · match l with
        | 0 => simp at hl
        | 1 => change 0 < l₁ - l₀; omega
        | 2 => change 0 < l₂ - l₁; omega
      · match l with
        | 0 =>
          rw [show (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} by decide, Finset.sum_singleton]
          simp only [Fin.val_zero]; change -_ ≤ l₀ ∧ l₀ ≤ -1; omega
        | 1 =>
          rw [show (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} by decide,
            Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
          simp only [Fin.val_one]; change -_ ≤ l₀ + (l₁ - l₀) ∧ l₀ + (l₁ - l₀) ≤ -1; omega
        | 2 =>
          rw [show (Finset.univ.filter (· ≤ (2 : Fin 3))) = {0, 1, 2} by decide,
            Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
            Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
          simp only [Fin.val_two]
          change -_ ≤ l₀ + ((l₁ - l₀) + (l₂ - l₁)) ∧ l₀ + ((l₁ - l₀) + (l₂ - l₁)) ≤ -1; omega)
    (fun _ _ ↦ by congr 1; ext i; match i with | 0 => simp | 1 => simp | 2 => simp)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Degree-3 specialization of `xiFactorChi`. -/
noncomputable def xiChi (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (i : Fin 3) (lam : ℤ) : ℂ :=
  xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam

/-- Defining formula for `xiChi`. -/
theorem xiChi_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (i : Fin 3) (lam : ℤ) :
    xiChi h2u ϖ α e i lam =
      xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam := by rfl

private lemma natCard_ne_zero : qC F ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'

/-- Vanishing of `xiChi` when `-e 0 ≤ lam` and `e 0 ≤ e 1 ≤ e 2`. -/
theorem xiChi_eq_zero_of_le (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) {lam : ℤ} (hlam : -e 0 ≤ lam)
    (i : Fin 3) : xiChi h2u ϖ α e i lam = 0 := by
  have he_le (k : Fin 3) : e 0 ≤ e k := by
    match k with | 0 => exact le_rfl | 1 => exact he01 | 2 => exact he01.trans he12
  have hB : oddNegIndexSet e i lam = ∅ := by
    ext k; simp only [mem_oddNegIndexSet_iff, Finset.notMem_empty, iff_false]
    have := he_le k; rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
  rw [xiChi_def, xiFactorChi_def]; dsimp only; rw [hB]
  simp [show 0 ≤ e i + lam by have := he_le i; omega]

end VanishingAndCollapse

section ExplicitZeroSplit

private lemma cpow_part_factor {q : ℂ} (hq : q ≠ 0) (nu : ℤ) (tc : ℕ) (rho : ℤ) (s : ℂ) :
    q ^ ((1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) +
        (rho : ℂ) / 2) =
      (q ^ (-s)) ^ (-(nu * (tc : ℤ))) *
        (q ^ (1 / 2 : ℂ)) ^ (nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho) := by
  have hexp : (1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) +
      (rho : ℂ) / 2 =
      ((nu * (tc : ℤ) : ℤ) : ℂ) * s + ((nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho : ℤ) : ℂ) / 2 := by
    push_cast; ring
  rw [hexp, cpow_linear_eq_neg_mul_half hq]

private lemma q_inv_eq_H_neg_two (q : ℂ) : q⁻¹ = (q ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_neg_one, ← zpow_mul]; norm_num

private lemma q_neg_zpow (q : ℂ) (k : ℤ) : q ^ (-k) = (q ^ (1 / 2 : ℂ)) ^ (-2 * k) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_mul]; congr 1; ring

private lemma q_cpow_neg_half (q : ℂ) : q ^ (-(1 : ℂ) / 2) = (q ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) := by
  rw [show -(1 : ℂ) / 2 = ((-1 : ℤ) : ℂ) * (1 / 2 : ℂ) by norm_num, Complex.cpow_int_mul]

/-- Values of `twoCycleCount` on all four involutions of `Equiv.Perm (Fin 3)`. -/
theorem twoCycleCount_three_eq :
    twoCycleCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
      twoCycleCount (Equiv.swap (0 : Fin 3) 1) = 1 ∧
      twoCycleCount (Equiv.swap (0 : Fin 3) 2) = 1 ∧
      twoCycleCount (Equiv.swap (1 : Fin 3) 2) = 1 := by
  simp only [twoCycleCount_def]; refine ⟨by decide, by decide, by decide, by decide⟩

/-- Values of `partitionInversion` on the seven surviving partitions for $n = 3, d = 0$. -/
theorem partitionInversion_three_zero_vals :
    partitionInversion [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      partitionInversion [({0} : Finset (Fin 3)), {1, 2}] = 2 ∧
      partitionInversion [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      partitionInversion [({1} : Finset (Fin 3)), {0, 2}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {0, 1}] = 0 ∧
      partitionInversion [({1} : Finset (Fin 3)), {2}, {0}] = 1 ∧
      partitionInversion [({2} : Finset (Fin 3)), {1}, {0}] = 0 := by
  simp only [partitionInversion_def, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Vanishing of `sigmaCrossing` on the identity and surviving $d = 0$ transposition pairs. -/
theorem sigmaCrossing_three_zero_vals :
    (∀ L, sigmaCrossing (1 : Equiv.Perm (Fin 3)) L = 0) ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({0, 1, 2} : Finset (Fin 3))] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({0} : Finset (Fin 3)), {1, 2}] = 0 ∧
      sigmaCrossing (Equiv.swap (1 : Fin 3) 2) [({1, 2} : Finset (Fin 3)), {0}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 2) [({1} : Finset (Fin 3)), {0, 2}] = 0 ∧
      sigmaCrossing (Equiv.swap (0 : Fin 3) 1) [({2} : Finset (Fin 3)), {0, 1}] = 0 := by
  refine ⟨fun L ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sigmaCrossing_def]; exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ _ ⟨h1, h2, _⟩; exact lt_asymm h1 (by simpa using h2)
  all_goals
    simp only [sigmaCrossing_def, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    decide

private lemma blockLowerBound_eq_of_le {σ : Equiv.Perm (Fin 3)} {S : Finset (Fin 3)}
    {e : Fin 3 → ℤ} {a : Fin 3} {z : ℤ} (ha : a ∈ S)
    (h1 : (if a < σ a then e a else e a + 1) ≤ z)
    (h2 : ∀ i ∈ S, z ≤ if i < σ i then e i else e i + 1) : blockLowerBound σ S e = z := by
  rw [blockLowerBound_of_nonempty _ ⟨a, ha⟩]
  exact le_antisymm ((Finset.inf'_le _ ha).trans h1) (Finset.le_inf' _ _ h2)

/-- Values of `blockLowerBound` on degree-3 blocks for ordered exponents `e 0 ≤ e 1 ≤ e 2`. -/
theorem blockLowerBound_three_vals {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) :
    blockLowerBound 1 {0, 1, 2} e = e 0 + 1 ∧
      blockLowerBound (Equiv.swap 1 2) {0, 1, 2} e = (if e 0 = e 1 then e 0 else e 0 + 1) ∧
      blockLowerBound 1 {1, 2} e = e 1 + 1 ∧
      blockLowerBound (Equiv.swap 1 2) {1, 2} e = e 1 ∧
      blockLowerBound (Equiv.swap 0 2) {0, 2} e = e 0 ∧
      blockLowerBound (Equiv.swap 0 1) {0, 1} e = e 0 := by
  refine ⟨blockLowerBound_eq_of_le (a := 0) (by decide) (by simp) fun i _ ↦ ?_,
    ?_, blockLowerBound_eq_of_le (a := 1) (by decide) (by simp) fun i hi ↦ ?_,
    blockLowerBound_eq_of_le (a := 1) (by decide) (by simp) fun i hi ↦ ?_,
    blockLowerBound_eq_of_le (a := 0) (by decide) (by simp) fun i hi ↦ ?_,
    blockLowerBound_eq_of_le (a := 0) (by decide) (by simp) fun i hi ↦ ?_⟩
  · fin_cases i <;> simp <;> omega
  · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    by_cases h01 : e 0 = e 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h01 h]
      refine blockLowerBound_eq_of_le (a := 1) (by decide) (by simp [h01]) fun i _ ↦ ?_
      fin_cases i <;> simp <;> omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01]
      refine blockLowerBound_eq_of_le (a := 0) (by decide) (by simp [h0]) fun i _ ↦ ?_
      fin_cases i <;> simp <;> omega
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · rw [Finset.mem_singleton.mp hi]
      simp only [Fin.isValue, Equiv.Perm.coe_one, id_eq, lt_self_iff_false, ↓reduceIte,
        add_le_add_iff_right]
      exact he12
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · rw [Finset.mem_singleton.mp hi]; simp; omega
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · rw [Finset.mem_singleton.mp hi]; simp; omega
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · rw [Finset.mem_singleton.mp hi]; simp; omega

private lemma sigmaShift_eval (σ : Equiv.Perm (Fin 3)) (i k : Fin 3) :
    sigmaShift σ i k =
      if k.val ≤ i.val ∧ k.val ≤ (σ i).val then 0
      else if ((σ i).val < k.val ∧ k.val ≤ i.val) ∨ (i.val < k.val ∧ k.val ≤ (σ i).val) then 1
      else 2 := by
  simp only [sigmaShift_def, Fin.le_def, Fin.lt_def]

/-- Closed evaluations of `rhoTildeTwo` on degree-3 blocks for ordered exponents
`e 0 ≤ e 1 ≤ e 2`. -/
theorem rhoTildeTwo_three_vals {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) :
    rhoTildeTwo 1 {0} e (-e 0 - 1) = -1 ∧
      (∀ lam, -e 1 - 1 ≤ lam → lam ≤ -e 0 - 1 →
        rhoTildeTwo 1 {1} e lam = (e 0 + lam) + min (e 1 + lam) 0) ∧
      (∀ lam, -e 2 - 1 ≤ lam → lam ≤ -e 0 - 1 →
        rhoTildeTwo 1 {2} e lam = (e 0 + lam) + min (e 1 + lam) 0 + min (e 2 + lam) 0) ∧
      rhoTildeTwo (Equiv.swap 1 2) {0} e (-e 0 - 1) = -1 ∧
      (∀ lam, -e 0 ≤ lam → rhoTildeTwo (Equiv.swap 1 2) {1, 2} e lam = 0) ∧
      (∀ lam, -e 1 ≤ lam → lam ≤ -e 0 - 2 →
        rhoTildeTwo (Equiv.swap 1 2) {1, 2} e lam = 2 * (e 0 + lam)) ∧
      (∀ lam, -e 1 - 1 ≤ lam → lam ≤ -e 0 - 1 →
        rhoTildeTwo (Equiv.swap 0 2) {1} e lam = (e 0 + lam) + min (e 1 + lam) 0) ∧
      (∀ lam, -e 0 ≤ lam → rhoTildeTwo (Equiv.swap 0 2) {0, 2} e lam = 0) ∧
      (∀ lam, -e 2 - 1 ≤ lam → lam ≤ -e 0 - 1 →
        rhoTildeTwo (Equiv.swap 0 1) {2} e lam =
          (e 0 + lam) + min (e 1 + lam) 0 + min (e 2 + lam) 0) ∧
      (∀ lam, -e 0 ≤ lam → rhoTildeTwo (Equiv.swap 0 1) {0, 1} e lam = 0) ∧
      (∀ lam, -e 1 - 1 ≤ lam → lam ≤ -e 0 - 1 →
        rhoTildeTwo 1 {1, 2} e lam =
          2 * (e 0 + lam) + 2 * min (e 1 + lam) 0 + min (e 2 + lam) 0) ∧
      (e 0 < e 1 → rhoTildeTwo 1 {0, 2} e (-e 0 - 1) = -2) ∧
      rhoTildeTwo 1 {0, 1} e (-e 0 - 1) = (if e 0 = e 1 then -3 else -2) ∧
      rhoTildeTwo 1 {0, 1, 2} e (-e 0 - 1) =
        (if e 0 = e 1 then if e 1 = e 2 then -6 else -5 else -3) ∧
      (e 0 < e 1 → rhoTildeTwo (Equiv.swap 1 2) {0, 1, 2} e (-e 0 - 1) = -3) := by
  simp only [rhoTildeTwo_def, Fin.sum_univ_three, Finset.sum_singleton,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    sigmaShift_eval, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
    show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
    show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
  norm_num
  refine ⟨by omega, fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega, by omega,
    fun _ _ ↦ by omega, fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega,
    fun _ _ ↦ by omega, fun _ _ _ ↦ by omega, fun _ _ ↦ by omega,
    fun _ _ _ ↦ by omega, fun _ ↦ by omega, by split_ifs <;> omega,
    by split_ifs <;> omega, fun _ ↦ by omega⟩

private lemma finset_pair_filter_card {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) ∧
      ∀ (f : α → ℂ), (∏ k ∈ ({a, b} : Finset α).filter P, f k) =
        (if P a then f a else 1) * (if P b then f b else 1) := by
  by_cases ha : P a <;> by_cases hb : P b <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hab, ha, hb, Finset.prod_pair hab]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Single `(σ, L)`-partition summand of `explicitSiegelZeroChi` at $n = 3$ and $s + 2$. -/
noncomputable def partTerm (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3))) : ℂ :=
  (1 - (qC F)⁻¹) ^ twoCycleCount σ *
    (qC F) ^ (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
    ∑ ν ∈ nuIndexSet σ L L.length e,
      ∏ l : Fin L.length,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * (tailCount L l.val : ℤ)) *
        (qC F) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
            (2 * (s + 2) - 1 - (tailCount L l.val : ℂ)) +
          (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
        ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i), xiChi h2u ϖ α e i lam

/-- Defining formula for `partTerm`. -/
theorem partTerm_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3))) :
    partTerm h2u ϖ α e s σ L =
      (1 - ((Nat.card 𝓀[F] : ℂ))⁻¹) ^ twoCycleCount σ *
        (Nat.card 𝓀[F] : ℂ) ^
          (-((twoCycleCount σ + partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
        ∑ ν ∈ nuIndexSet σ L L.length e,
          ∏ l : Fin L.length,
            let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
            chiNegOne h2u ϖ ^ (ν l * (tailCount L l.val : ℤ)) *
            (Nat.card 𝓀[F] : ℂ) ^ ((1 / 2 : ℂ) * (ν l : ℂ) * (tailCount L l.val : ℂ) *
                (2 * (s + 2) - 1 - (tailCount L l.val : ℂ)) +
              (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
            ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i), xiChi h2u ϖ α e i lam := by rfl

private lemma partTerm_eq_zero_of_fixed_last (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 3 → 𝒪[F]ˣ) {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    {σ : Equiv.Perm (Fin 3)} {L : List (Finset (Fin 3))} (hL : IsSigmaPartition σ L)
    (hpos : 0 < L.length) (hfix : ∃ i ∈ L.getD (L.length - 1) ∅, σ i = i)
    (h0 : (0 : Fin 3) ∉ L.getD (L.length - 1) ∅ ∨ (0 : Fin 3) < σ 0) (s : ℂ) :
    partTerm h2u ϖ α e s σ L = 0 := by
  rw [partTerm_def]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ν hν ↦ ?_)
  rw [mem_nuIndexSet_iff] at hν
  let lLast : Fin L.length := ⟨L.length - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hge : -e 0 ≤ ∑ m ∈ Finset.univ.filter (· ≤ lLast), ν m := by
    by_cases hmem0 : (0 : Fin 3) ∈ L.getD lLast.val ∅
    · rcases h0 with hnot | hlt
      · exact (hnot hmem0).elim
      · have hbl := blockLowerBound_le_of_mem σ hmem0 e
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hbl
        have := (hν.2 lLast).1; omega
    · obtain ⟨l₀, hl₀⟩ := mem_block_of_mem_foldr L
        (by rw [((isSigmaPartition_def σ L).mp hL).2.2.2]; exact Finset.mem_univ 0)
      have hl₀_lt : l₀ < lLast := Fin.lt_def.mpr (lt_of_le_of_ne
        (Nat.le_sub_one_of_lt l₀.isLt) (Fin.val_ne_of_ne fun heq ↦ hmem0 (heq ▸ hl₀)))
      have hbl₀ := blockLowerBound_le_of_mem σ hl₀ e; have hlam₀ := (hν.2 l₀).1
      have hsub : Finset.univ.filter (· ≤ l₀) ⊆ Finset.univ.filter (· ≤ lLast) :=
        fun m hm ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.trans hl₀_lt.le⟩
      have hsplit : ∑ m ∈ Finset.univ.filter (· ≤ lLast), ν m =
          (∑ m ∈ Finset.univ.filter (· ≤ l₀), ν m) +
            ∑ m ∈ (Finset.univ.filter (· ≤ lLast)) \ (Finset.univ.filter (· ≤ l₀)), ν m := by
        rw [← Finset.sum_sdiff hsub, add_comm]
      have h1 : 0 < ν lLast := hν.1 lLast (by have : l₀.val < lLast.val := hl₀_lt; omega)
      have hle_sum : ν lLast ≤ ∑ m ∈ (Finset.univ.filter (· ≤ lLast)) \
          (Finset.univ.filter (· ≤ l₀)), ν m :=
        Finset.single_le_sum (fun m hm ↦ (hν.1 m (by
          have : ¬ m ≤ l₀ := fun hle ↦
            (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have : l₀.val < m.val := not_le.mp this; omega)).le)
          (by simp [Finset.mem_sdiff, Finset.mem_filter, not_le.mpr hl₀_lt])
      split_ifs at hbl₀ <;> omega
  rcases hfix with ⟨i₀, hi₀, hσi₀⟩
  refine Finset.prod_eq_zero (Finset.mem_univ lLast) ?_; dsimp only
  rw [Finset.prod_eq_zero (s := (L.getD lLast.val ∅).filter (fun i ↦ σ i = i))
    (Finset.mem_filter.mpr ⟨hi₀, hσi₀⟩) (xiChi_eq_zero_of_le h2u ϖ α he01 he12 hge i₀), mul_zero]

/-- Decomposition of `explicitSiegelZeroChi` at $n = 3$ and $s + 2$ into the 11 surviving
`partTerm` contributions. -/
theorem explicitSiegelZeroChi_three_split (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    explicitSiegelZeroChi h2u hψ ϖ α e (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
        (partTerm h2u ϖ α e s 1 [({0, 1, 2} : Finset (Fin 3))] +
          partTerm h2u ϖ α e s (Equiv.swap 1 2) [({0, 1, 2} : Finset (Fin 3))] +
          partTerm h2u ϖ α e s (Equiv.swap 1 2) [({0} : Finset (Fin 3)), {1, 2}] +
          partTerm h2u ϖ α e s 1 [({1, 2} : Finset (Fin 3)), {0}] +
          partTerm h2u ϖ α e s (Equiv.swap 1 2) [({1, 2} : Finset (Fin 3)), {0}] +
          partTerm h2u ϖ α e s 1 [({1} : Finset (Fin 3)), {0, 2}] +
          partTerm h2u ϖ α e s (Equiv.swap 0 2) [({1} : Finset (Fin 3)), {0, 2}] +
          partTerm h2u ϖ α e s 1 [({2} : Finset (Fin 3)), {0, 1}] +
          partTerm h2u ϖ α e s (Equiv.swap 0 1) [({2} : Finset (Fin 3)), {0, 1}] +
          partTerm h2u ϖ α e s 1 [({1} : Finset (Fin 3)), {2}, {0}] +
          partTerm h2u ϖ α e s 1 [({2} : Finset (Fin 3)), {1}, {0}]) := by
  rw [explicitSiegelZeroChi_def]; dsimp only; congr 1
  trans ∑ σ ∈ involutionSet 3, ∑ L ∈ sigmaPartitions 3 σ, partTerm h2u ϖ α e s σ L
  · exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ ↦ by
        simp_rw [partTerm_def, xiChi_def, mul_assoc]
  rw [involutionSet_three, List.sum_toFinset _ (by decide :
    ([1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] : List (Equiv.Perm (Fin 3))).Nodup)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sigmaPartitions_three_id, sigmaPartitions_three_swap01,
    sigmaPartitions_three_swap02, sigmaPartitions_three_swap12,
    List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide),
    List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hz (σ : Equiv.Perm (Fin 3)) (L : List (Finset (Fin 3)))
      (hL : L ∈ sigmaPartitions 3 σ) (hp : 0 < L.length)
      (hf : ∃ i ∈ L.getD (L.length - 1) ∅, σ i = i)
      (h0 : (0 : Fin 3) ∉ L.getD (L.length - 1) ∅ ∨ (0 : Fin 3) < σ 0) :
      partTerm h2u ϖ α e s σ L = 0 :=
    partTerm_eq_zero_of_fixed_last h2u ϖ α he01 he12 (mem_sigmaPartitions_iff.mp hL) hp hf h0 s
  have h1 (L : List (Finset (Fin 3))) (hL : L ∈ sigmaPartitions 3 (1 : Equiv.Perm (Fin 3)))
      (hp : 0 < L.length) (hf : ∃ i ∈ L.getD (L.length - 1) ∅, (1 : Equiv.Perm (Fin 3)) i = i)
      (h0 : (0 : Fin 3) ∉ L.getD (L.length - 1) ∅) :
      partTerm h2u ϖ α e s 1 L = 0 := hz 1 L hL hp hf (Or.inl h0)
  rw [h1 [({0} : Finset (Fin 3)), {1, 2}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨1, by decide, rfl⟩ (by decide),
    h1 [({0, 1} : Finset (Fin 3)), {2}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨2, by decide, rfl⟩ (by decide),
    h1 [({0, 2} : Finset (Fin 3)), {1}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨1, by decide, rfl⟩ (by decide),
    h1 [({0} : Finset (Fin 3)), {1}, {2}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨2, by decide, rfl⟩ (by decide),
    h1 [({0} : Finset (Fin 3)), {2}, {1}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨1, by decide, rfl⟩ (by decide),
    h1 [({1} : Finset (Fin 3)), {0}, {2}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨2, by decide, rfl⟩ (by decide),
    h1 [({2} : Finset (Fin 3)), {0}, {1}] (by rw [sigmaPartitions_three_id]; decide)
      (by decide) ⟨1, by decide, rfl⟩ (by decide),
    hz (Equiv.swap 0 1) [({0, 1, 2} : Finset (Fin 3))]
      (by rw [sigmaPartitions_three_swap01]; decide) (by decide) ⟨2, by decide, by decide⟩
      (Or.inr (by decide)),
    hz (Equiv.swap 0 1) [({0, 1} : Finset (Fin 3)), {2}]
      (by rw [sigmaPartitions_three_swap01]; decide) (by decide) ⟨2, by decide, by decide⟩
      (Or.inl (by decide)),
    hz (Equiv.swap 0 2) [({0, 1, 2} : Finset (Fin 3))]
      (by rw [sigmaPartitions_three_swap02]; decide) (by decide) ⟨1, by decide, by decide⟩
      (Or.inr (by decide)),
    hz (Equiv.swap 0 2) [({0, 2} : Finset (Fin 3)), {1}]
      (by rw [sigmaPartitions_three_swap02]; decide) (by decide) ⟨1, by decide, by decide⟩
      (Or.inl (by decide))]
  ring

/-- Evaluation of `xiChi` at index `0` and `lam = -e 0 - 1`. -/
theorem xiFactorChi_three_0 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he01 : e 0 ≤ e 1) (_he12 : e 1 ≤ e 2) :
    xiChi h2u ϖ α e 0 (-e 0 - 1) = chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ := by
  have hB : oddNegIndexSet e 0 (-e 0 - 1) = ∅ := by
    ext k; simp only [mem_oddNegIndexSet_iff, Finset.notMem_empty, iff_false]
    rintro (⟨hlt, _⟩ | ⟨hgt, hle, _⟩)
    · exact absurd hlt (Fin.not_lt_zero k)
    · match k with | 0 => exact absurd hgt (lt_irrefl _) | 1 => omega | 2 => omega
  rw [xiChi_def, xiFactorChi_def]; dsimp only; rw [hB]
  simp [show e 0 + (-e 0 - 1) = -1 by omega]

private lemma oddNegIndexSet_three_1 {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) {lam : ℤ}
    (hlo : -e 1 - 1 ≤ lam) :
    oddNegIndexSet e 1 lam = if e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam) then {0} else ∅ := by
  ext k; simp only [mem_oddNegIndexSet_iff]
  split_ifs with hp
  · rw [Finset.mem_singleton]
    match k with
    | 0 => simp [hp, show (0 : Fin 3) < 1 by decide]
    | 1 => simp
    | 2 => simp [show (1 : Fin 3) < 2 by decide]; omega
  · simp only [Finset.notMem_empty, iff_false]
    match k with
    | 0 => simp [show ¬ (1 : Fin 3) < 0 by decide]; tauto
    | 1 => simp
    | 2 => simp; omega

/-- Evaluation of `xiChi` at index `1` on `-e 1 - 1 ≤ lam ≤ -e 0 - 1`. -/
theorem xiFactorChi_three_1 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) {lam : ℤ} (hlo : -e 1 - 1 ≤ lam) (hhi : lam ≤ -e 0 - 1) :
    xiChi h2u ϖ α e 1 lam =
      if -e 1 ≤ lam then
        if ¬ (2 : ℤ) ∣ (e 0 - lam) then
          chiUnit h2u ϖ (α 0) * (1 - ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ)) *
            chiNegOne h2u ϖ
        else 0
      else if ¬ (2 : ℤ) ∣ (e 0 - lam) then
        -(chiUnit h2u ϖ (α 0) * ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) *
          chiNegOne h2u ϖ)
      else chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ := by
  have hB := oddNegIndexSet_three_1 he12 hlo
  rw [ite_congr (propext (and_iff_right (by omega : e 0 + lam < 0)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)] at hB
  rw [xiChi_def, xiFactorChi_def]; dsimp only; rw [hB]
  by_cases h1 : -e 1 ≤ lam <;> by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - lam)
  · simp only [eq_true h1, eq_true hp, ↓reduceIte, eq_true (by omega : 0 ≤ e 1 + lam),
      Finset.prod_singleton, Finset.card_singleton, Nat.reduceDiv, zero_add, pow_one,
      eq_false (by decide : ¬ Even (1 : ℕ)), q_inv_eq_H_neg_two (qC F)]
    ring
  · simp only [eq_true h1, eq_false hp, ↓reduceIte, eq_true (by omega : 0 ≤ e 1 + lam),
      eq_true (by decide : Even (∅ : Finset (Fin 3)).card), Finset.prod_empty, mul_zero]
  · simp only [eq_false h1, eq_true hp, ↓reduceIte, eq_false (by omega : ¬ 0 ≤ e 1 + lam),
      eq_true (by omega : e 1 + lam = -1), Finset.prod_singleton, Finset.card_singleton,
      Nat.reduceDiv, zero_add, pow_one, eq_false (by decide : ¬ Even (1 : ℕ)),
      q_cpow_neg_half (qC F)]
    ring
  · simp only [eq_false h1, eq_false hp, ↓reduceIte, eq_false (by omega : ¬ 0 ≤ e 1 + lam),
      eq_true (by omega : e 1 + lam = -1), Finset.prod_empty, Finset.card_empty,
      eq_true (by decide : Even (0 : ℕ)), Nat.zero_div, zero_add, pow_one, one_mul]

/-- General closed formula for `xiChi` at index `2` and arbitrary `lam`. -/
theorem xiFactorChi_three_2_eval (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (lam : ℤ) :
    let P : Fin 3 → Prop := fun k ↦ e k + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)
    let bc : ℕ := (if P 0 then 1 else 0) + (if P 1 then 1 else 0)
    xiChi h2u ϖ α e 2 lam =
      ((if P 0 then chiUnit h2u ϖ (α 0) else 1) * (if P 1 then chiUnit h2u ϖ (α 1) else 1)) *
        if 0 ≤ e 2 + lam then
          if Even bc then 0
          else (1 - ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ)) *
            chiNegOne h2u ϖ ^ (bc / 2 + 1)
        else if e 2 + lam = -1 then
          if Even bc then chiUnit h2u ϖ (α 2) * chiNegOne h2u ϖ ^ (bc / 2 + 1)
          else -(((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ)) *
            chiNegOne h2u ϖ ^ (bc / 2 + 1)
        else 0 := by
  let P : Fin 3 → Prop := fun k ↦ e k + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)
  have hB : oddNegIndexSet e 2 lam = ({0, 1} : Finset (Fin 3)).filter P := by
    ext k; simp only [mem_oddNegIndexSet_iff, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, P]
    match k with
    | 0 => simp [show (0 : Fin 3) < 2 by decide, show ¬ (2 : Fin 3) < 0 by decide]
    | 1 => simp [show (1 : Fin 3) < 2 by decide, show ¬ (2 : Fin 3) < 1 by decide]
    | 2 => simp
  obtain ⟨hc, hp⟩ := finset_pair_filter_card (by decide : (0 : Fin 3) ≠ 1) P
  rw [xiChi_def, xiFactorChi_def]; dsimp only
  rw [hB, hc, hp, q_inv_eq_H_neg_two (qC F), q_cpow_neg_half (qC F)]

/-- Evaluation of `xiChi` at indices `1` and `2` on `-e 1 ≤ lam ≤ -e 0 - 1`. -/
theorem xiFactorChi_three_1_2_of_ge (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 3 → 𝒪[F]ˣ) {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) {lam : ℤ}
    (hlo : -e 1 ≤ lam) (hhi : lam ≤ -e 0 - 1) :
    xiChi h2u ϖ α e 1 lam =
        (if ¬ (2 : ℤ) ∣ (e 0 - lam) then
          chiUnit h2u ϖ (α 0) * (1 - ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ)) *
            chiNegOne h2u ϖ else 0) ∧
      xiChi h2u ϖ α e 2 lam =
        (if ¬ (2 : ℤ) ∣ (e 0 - lam) then
          chiUnit h2u ϖ (α 0) * (1 - ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ)) *
            chiNegOne h2u ϖ else 0) := by
  refine ⟨?_, ?_⟩
  · rw [xiFactorChi_three_1 h2u ϖ α he12 (by omega) hhi,
      ite_eq_left_iff.mpr fun h ↦ absurd hlo h]
  · rw [xiFactorChi_three_2_eval]; dsimp only
    have hP0 : (e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) ↔ ¬ (2 : ℤ) ∣ (e 0 - lam) :=
      and_iff_right (by omega)
    have hP1 : ¬ (e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)) := fun h ↦ by omega
    by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - lam)
    · simp only [eq_true (hP0.mpr hp), eq_false hP1]
      simp only [eq_true hp, ↓reduceIte, mul_one, add_zero, eq_true (by omega : 0 ≤ e 2 + lam),
        eq_false (by decide : ¬ Even (1 : ℕ)), Nat.reduceDiv, zero_add, pow_one]
      ring
    · simp only [eq_false (fun h ↦ hp (hP0.mp h)), eq_false hP1]
      simp only [eq_false hp, ↓reduceIte, add_zero, eq_true (by omega : 0 ≤ e 2 + lam),
        eq_true (by decide : Even (0 : ℕ)), mul_zero]

/-- Boundary values of `xiChi` at index `1` and `lam = -e 1 - 1` by parity of `e 0 + e 1`. -/
theorem xiFactorChi_three_1_bd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) :
    (Even (e 0 + e 1) →
      xiChi h2u ϖ α e 1 (-e 1 - 1) =
        -(chiUnit h2u ϖ (α 0) * ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) *
          chiNegOne h2u ϖ)) ∧
      (Odd (e 0 + e 1) →
        xiChi h2u ϖ α e 1 (-e 1 - 1) = chiUnit h2u ϖ (α 1) * chiNegOne h2u ϖ) := by
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · rw [xiFactorChi_three_1 h2u ϖ α he12 le_rfl (by omega),
      ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd (by rcases hev with ⟨m, hm⟩; omega) h]
  · rw [xiFactorChi_three_1 h2u ϖ α he12 le_rfl (by omega),
      ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by rcases hodd with ⟨m, hm⟩; omega]

/-- Values of `xiChi` at index `2` on `-e 2 ≤ lam ≤ -e 1 - 1` by parity of `e 0 + e 1`. -/
theorem xiFactorChi_three_2_of_ge (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he01 : e 0 ≤ e 1) {lam : ℤ} (hlo : -e 2 ≤ lam) (hhi : lam ≤ -e 1 - 1) :
    (Even (e 0 + e 1) → xiChi h2u ϖ α e 2 lam = 0) ∧
      (Odd (e 0 + e 1) → xiChi h2u ϖ α e 2 lam =
        (if ¬ (2 : ℤ) ∣ (e 0 - lam) then chiUnit h2u ϖ (α 0) else chiUnit h2u ϖ (α 1)) *
          (1 - ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ)) * chiNegOne h2u ϖ) := by
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩ <;> rw [xiFactorChi_three_2_eval] <;> dsimp only
  · have hP01 : (e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) ↔
        (e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)) := by
      rcases hev with ⟨m, hm⟩; constructor <;> rintro ⟨_, h⟩ <;> exact ⟨by omega, by omega⟩
    by_cases hP : e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)
    · simp only [eq_true hP, eq_true (hP01.mp hP), ↓reduceIte, eq_true (by omega : 0 ≤ e 2 + lam),
        eq_true (by decide : Even ((1 : ℕ) + 1)), mul_zero]
    · have hP1 : ¬ (e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)) := fun h ↦ hP (hP01.mpr h)
      simp only [eq_false hP, eq_false hP1, ↓reduceIte, eq_true (by omega : 0 ≤ e 2 + lam),
        add_zero, eq_true (by decide : Even (0 : ℕ)), mul_zero]
  · have hP01 : (e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)) ↔
        ¬ (e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) := by
      rcases hodd with ⟨m, hm⟩
      refine ⟨fun h0 h1 ↦ by omega, fun h0 ↦ ⟨by omega, fun hd ↦ h0 ⟨by omega, by omega⟩⟩⟩
    by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - lam)
    · have h0 : e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam) := ⟨by omega, hp⟩
      have h1 : ¬ (e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam)) := fun hn ↦ hP01.mp hn h0
      simp only [eq_true h0, eq_false h1]
      simp only [eq_true hp, ↓reduceIte, mul_one, add_zero, eq_true (by omega : 0 ≤ e 2 + lam),
        eq_false (by decide : ¬ Even (1 : ℕ)), Nat.reduceDiv, zero_add, pow_one]
      ring
    · have h0 : ¬ (e 0 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - lam)) := fun h ↦ hp h.2
      have h1 : e 1 + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - lam) := hP01.mpr h0
      simp only [eq_false h0, eq_true h1]
      simp only [eq_false hp, ↓reduceIte, one_mul, zero_add, eq_true (by omega : 0 ≤ e 2 + lam),
        eq_false (by decide : ¬ Even (1 : ℕ)), Nat.reduceDiv, pow_one]
      ring

/-- Boundary value of `xiChi` at index `2` and `lam = -e 0 - 1` when `e 0 = e 1 ≤ e 2`. -/
theorem xiFactorChi_three_2_eq_neg_one (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ)
    (α : Fin 3 → 𝒪[F]ˣ) {e : Fin 3 → ℤ} (h01 : e 0 = e 1) (h12 : e 1 ≤ e 2) :
    xiChi h2u ϖ α e 2 (-e 0 - 1) =
      if e 1 = e 2 then chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2)
      else 0 := by
  rw [xiFactorChi_three_2_eval]; dsimp only
  have hP0 : e 0 + (-e 0 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 0 - 1)) := ⟨by omega, by omega⟩
  have hP1 : e 1 + (-e 0 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 0 - 1)) := ⟨by omega, by omega⟩
  simp only [eq_true hP0, eq_true hP1, ↓reduceIte, show (1 : ℕ) + 1 = 2 by rfl,
    eq_true (by decide : Even (2 : ℕ)), Nat.reduceDiv, chiNegOne_sq, mul_one]
  by_cases heq : e 1 = e 2
  · simp only [eq_true heq, ↓reduceIte, eq_false (by omega : ¬ 0 ≤ e 2 + (-e 0 - 1)),
      eq_true (by omega : e 2 + (-e 0 - 1) = -1)]
  · simp only [eq_false heq, ↓reduceIte, eq_true (by omega : 0 ≤ e 2 + (-e 0 - 1)), mul_zero]

end ExplicitZeroSplit

end Papers.arxiv_2302_04429

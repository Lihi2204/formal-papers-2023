module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03045.GroundStates

/-!
# Ising Model with Competing Interactions and $G_k^{(2)}$-Periodic External Field

Proofs of the unit-ball spectrum under a $G_k^{(2)}$-periodic alternating external field
(Lemma 2), exact parameter region characterizations $A_{\pm, m}^{(j)}$ for general $k$ and all
$16$ regions for $k = 2$, $G_2^{(2)}$-periodic ground states (Theorem 4 a), b)), and nonexistence
of translation-invariant ground states when $\alpha_0 \ne \alpha_1$ (Theorem 5).

## Main declarations

* `Papers.arxiv_2303_03045.altFieldBallEnergy_of_even`,
  `Papers.arxiv_2303_03045.altFieldBallEnergy_of_odd`,
  `Papers.arxiv_2303_03045.altFieldBallEnergy_eq_altFieldEnergyLevel` (Lemma 2),
  `Papers.arxiv_2303_03045.exists_config_altFieldBallEnergy_eq_altFieldEnergyLevel`.
* `Papers.arxiv_2303_03045.mem_altParamRegion_iff_paramRegion`,
  `Papers.arxiv_2303_03045.mem_altParamRegion_zero_iff`,
  `Papers.arxiv_2303_03045.mem_altParamRegion_middle_iff`,
  `Papers.arxiv_2303_03045.mem_altParamRegion_succ_iff`,
  `Papers.arxiv_2303_03045.iUnion_altParamRegion_eq_univ`.
* `Papers.arxiv_2303_03045.altParamRegion_two_zero_zero_iff`, …,
  `Papers.arxiv_2303_03045.altParamRegion_two_three_one_iff`,
  `Papers.arxiv_2303_03045.altParamRegion_two_true_three_inter_false_three`,
  `Papers.arxiv_2303_03045.altParamRegion_two_false_three_inter_true_three`.
* `Papers.arxiv_2303_03045.altEvenSpinConfig`,
  `Papers.arxiv_2303_03045.isGroupPeriodic_altEvenSpinConfig`,
  `Papers.arxiv_2303_03045.theorem4a_altField_groundState`,
  `Papers.arxiv_2303_03045.theorem4b_altField_groundState`,
  `Papers.arxiv_2303_03045.exists_altFieldGroundState_four_witnesses`,
  `Papers.arxiv_2303_03045.theorem5_no_transInvariant_altField_groundState`.

## Source correspondence

Corresponds to Section 3 of Rahmatullaev, Rasulova, and Asqarov (`arXiv:2303.03045v1`):
* Equations (11)–(13) and Lemma 2: `altFieldBallEnergy_eq_altFieldEnergyLevel` and
  `exists_config_altFieldBallEnergy_eq_altFieldEnergyLevel`.
* Equation (14) and $k = 2$ regions $A_{\pm, m}^{(j)}$: `mem_altParamRegion_iff_paramRegion`,
  `iUnion_altParamRegion_eq_univ`, and `altParamRegion_two_*`.
* Theorem 4 a) and b): `theorem4a_altField_groundState`, `theorem4b_altField_groundState`, and
  `altParamRegion_two_*_inter_*`.
* Theorem 5: `theorem5_no_transInvariant_altField_groundState`.

## Formalization Notes

None (a typographical repetition inside the proof prose of Theorem 4 b) does not affect any
theorem statement).
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open ProbabilityTheory

section AlternatingFieldSpectrum

/-- At an even word-length center $c \in G_k^{(2)}$, the alternating-field unit-ball energy equals
$U_{\sigma(c), \nu}^{(0)}$. -/
theorem altFieldBallEnergy_of_even {k : ℕ} (J₁ J₂ α₀ α₁ : ℝ) (σ : CayleyGroup k → Bool)
    {c : CayleyGroup k} (hc : c ∈ evenCayleySubgroup k) :
    altFieldBallEnergy k J₁ J₂ α₀ α₁ σ c =
      altFieldEnergyLevel k J₁ J₂ α₀ α₁ (σ c) true (flippedNeighborCount k σ c) := by
  rw [altFieldBallEnergy_def, ballEnergy_eq_energyLevel, alternatingField_of_even hc,
    altFieldEnergyLevel_def]
  simp only [↓reduceIte]

/-- At an odd word-length center $c \notin G_k^{(2)}$, the alternating-field unit-ball energy equals
$U_{\sigma(c), \nu}^{(1)}$. -/
theorem altFieldBallEnergy_of_odd {k : ℕ} (J₁ J₂ α₀ α₁ : ℝ) (σ : CayleyGroup k → Bool)
    {c : CayleyGroup k} (hc : c ∉ evenCayleySubgroup k) :
    altFieldBallEnergy k J₁ J₂ α₀ α₁ σ c =
      altFieldEnergyLevel k J₁ J₂ α₀ α₁ (σ c) false (flippedNeighborCount k σ c) := by
  rw [altFieldBallEnergy_def, ballEnergy_eq_energyLevel, alternatingField_of_odd hc,
    altFieldEnergyLevel_def]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- **Lemma 2** (`arXiv:2303.03045`, Sec. 3): under the $G_k^{(2)}$-periodic external field, every
unit-ball energy $U(\sigma_b)$ belongs to $\{U_{\pm, i}^{(j)} : i \le k + 1, j \in \{0, 1\}\}$. -/
theorem altFieldBallEnergy_eq_altFieldEnergyLevel (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    ∃ (s j : Bool) (i : ℕ), i ≤ k + 1 ∧
      altFieldBallEnergy k J₁ J₂ α₀ α₁ σ c = altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j i := by
  classical
  by_cases hc : c ∈ evenCayleySubgroup k
  · exact ⟨σ c, true, flippedNeighborCount k σ c, flippedNeighborCount_le k σ c,
      altFieldBallEnergy_of_even J₁ J₂ α₀ α₁ σ hc⟩
  · exact ⟨σ c, false, flippedNeighborCount k σ c, flippedNeighborCount_le k σ c,
      altFieldBallEnergy_of_odd J₁ J₂ α₀ α₁ σ hc⟩

private lemma cayleyGen_zero_not_mem_evenCayleySubgroup (k : ℕ) :
    cayleyGen k 0 ∉ evenCayleySubgroup k := by
  have hadj : (cayleyTree k).Adj 1 (cayleyGen k 0) := cayleyTree_adj.mpr ⟨0, by simp⟩
  intro h
  exact (adj_evenCayleySubgroup_iff hadj).mp h (evenCayleySubgroup k).one_mem

/-- Realizability in Lemma 2: every spectral level $U_{\pm, i}^{(j)}$ ($i \le k + 1$) is realized on
some unit ball of $\Gamma^k$. -/
theorem exists_config_altFieldBallEnergy_eq_altFieldEnergyLevel (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ)
    (s j : Bool) {i : ℕ} (hi : i ≤ k + 1) :
    ∃ (c : CayleyGroup k) (σ : CayleyGroup k → Bool),
      altFieldBallEnergy k J₁ J₂ α₀ α₁ σ c = altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j i := by
  cases j
  · obtain ⟨σ, hσc, hcnt, _⟩ := exists_config_constFieldBallEnergy_eq_energyLevel k J₁ J₂ α₁
      (cayleyGen k 0) s hi
    refine ⟨cayleyGen k 0, σ, ?_⟩
    rw [altFieldBallEnergy_of_odd J₁ J₂ α₀ α₁ σ (cayleyGen_zero_not_mem_evenCayleySubgroup k),
      hσc, hcnt]
  · obtain ⟨σ, hσc, hcnt, _⟩ := exists_config_constFieldBallEnergy_eq_energyLevel k J₁ J₂ α₀
      1 s hi
    refine ⟨1, σ, ?_⟩
    rw [altFieldBallEnergy_of_even J₁ J₂ α₀ α₁ σ (evenCayleySubgroup k).one_mem, hσc, hcnt]

end AlternatingFieldSpectrum

section AlternatingParameterRegions

private lemma altFieldEnergyLevel_eq_base_add (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ)
    (s j : Bool) (i : ℕ) :
    altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j i =
      energyLevel k J₁ J₂ 0 true i + isingSpin s * (if j then α₀ else α₁) := by
  simp only [altFieldEnergyLevel_def, energyLevel_def, mul_zero, add_zero]

private lemma energyLevel_zero_spin_independent (k : ℕ) (J₁ J₂ : ℝ) (s : Bool) (i : ℕ) :
    energyLevel k J₁ J₂ 0 s i = energyLevel k J₁ J₂ 0 true i := by
  simp only [energyLevel_def, mul_zero]

/-- Characterization of $A_{\pm, m}^{(j)}$ in terms of the zero-field $(J_1, J_2)$ condition
and external-field inequalities on $(\alpha_0, \alpha_1)$. -/
theorem mem_altParamRegion_iff_paramRegion {k m : ℕ} (hm : m ≤ k + 1) {s j : Bool}
    {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion k s j m ↔
      (J.1, J.2.1, 0) ∈ paramRegion k true m ∧
        0 ≤ -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) ∧
        |(if j then J.2.2.2 else J.2.2.1)| ≤ -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) := by
  rcases J with ⟨J₁, J₂, α₀, α₁⟩
  rw [mem_altParamRegion_iff, altFieldEnergyLevel_eq_min_iff hm,
    mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff hm]
  simp only [altFieldEnergyLevel_eq_base_add]
  let αj : ℝ := if j then α₀ else α₁
  let αoth : ℝ := if j then α₁ else α₀
  constructor
  · intro hmin
    have hbase : ∀ (s' : Bool) (i : ℕ), i ≤ k + 1 →
        energyLevel k J₁ J₂ 0 true m ≤ energyLevel k J₁ J₂ 0 s' i := by
      intro s' i hi
      have h := hmin s j i hi
      rw [energyLevel_zero_spin_independent k J₁ J₂ s' i]
      linarith
    have hflip : 0 ≤ -(isingSpin s * αj) := by
      have h := hmin (!s) j m hm
      simp only [isingSpin_not, neg_mul] at h
      change energyLevel k J₁ J₂ 0 true m + isingSpin s * αj ≤
        energyLevel k J₁ J₂ 0 true m + -(isingSpin s * αj) at h
      linarith
    have hoth : |αoth| ≤ -(isingSpin s * αj) := by
      have hpos := hmin true (!j) m hm
      have hneg := hmin false (!j) m hm
      have hif : (if !j then α₀ else α₁) = αoth := by cases j <;> rfl
      simp only [hif, isingSpin_true, isingSpin_false, one_mul, neg_one_mul] at hpos hneg
      have h1 : isingSpin s * αj ≤ αoth := by linarith
      have h2 : isingSpin s * αj ≤ -αoth := by linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hbase, hflip, hoth⟩
  · rintro ⟨hbase, hflip, hoth⟩ s' j' i hi
    have hb_le : energyLevel k J₁ J₂ 0 true m ≤ energyLevel k J₁ J₂ 0 true i := hbase true i hi
    have hα_le : isingSpin s * αj ≤ isingSpin s' * (if j' then α₀ else α₁) := by
      by_cases hj : j' = j
      · subst hj
        cases hsp : s == s'
        · have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
          subst hs'
          simp only [isingSpin_not, neg_mul]
          linarith
        · have hs' : s' = s := by cases s <;> cases s' <;> simp_all
          subst hs'
          exact le_rfl
      · have hj' : j' = !j := by cases j <;> cases j' <;> simp_all
        subst hj'
        have hif : (if !j then α₀ else α₁) = αoth := by cases j <;> rfl
        rw [hif]
        have habs := abs_le.mp hoth
        cases s' <;> simp only [isingSpin_true, isingSpin_false, one_mul, neg_one_mul] <;> linarith
    exact add_le_add hb_le hα_le

/-- Explicit characterization of $A_{\pm, 0}^{(j)}$ for general $k$. -/
theorem mem_altParamRegion_zero_iff {k : ℕ} {s j : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion k s j 0 ↔
      J.1 ≤ 0 ∧ J.1 + 2 * (k : ℝ) * J.2.1 ≤ 0 ∧
        0 ≤ -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) ∧
        |(if j then J.2.2.2 else J.2.2.1)| ≤
          -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) := by
  rw [mem_altParamRegion_iff_paramRegion (Nat.zero_le _), mem_paramRegion_zero_iff]
  simp only [↓reduceIte, le_refl, and_true, and_assoc]

/-- Explicit characterization of $A_{\pm, m}^{(j)}$ for $1 \le m \le k$. -/
theorem mem_altParamRegion_middle_iff {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) {s j : Bool}
    {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion k s j m ↔
      0 ≤ J.2.1 ∧ 2 * (2 * (m : ℝ) - k - 2) * J.2.1 ≤ J.1 ∧
        J.1 ≤ 2 * (2 * (m : ℝ) - k) * J.2.1 ∧
        0 ≤ -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) ∧
        |(if j then J.2.2.2 else J.2.2.1)| ≤
          -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) := by
  rw [mem_altParamRegion_iff_paramRegion (by omega), mem_paramRegion_middle_iff hm1 hmk]
  simp only [↓reduceIte, le_refl, and_true, and_assoc]

/-- Explicit characterization of $A_{\pm, k + 1}^{(j)}$ for general $k$. -/
theorem mem_altParamRegion_succ_iff {k : ℕ} {s j : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion k s j (k + 1) ↔
      0 ≤ J.1 ∧ 0 ≤ J.1 - 2 * (k : ℝ) * J.2.1 ∧
        0 ≤ -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) ∧
        |(if j then J.2.2.2 else J.2.2.1)| ≤
          -(isingSpin s * (if j then J.2.2.1 else J.2.2.2)) := by
  rw [mem_altParamRegion_iff_paramRegion le_rfl, mem_paramRegion_succ_iff]
  simp only [↓reduceIte, le_refl, and_true, and_assoc]

/-- Complete covering of $\mathbb{R}^4$ by the alternating-field parameter regions
$A_{\pm, m}^{(0)}$ and $A_{\pm, m}^{(1)}$ (`main.tex` line 424). -/
theorem iUnion_altParamRegion_eq_univ (k : ℕ) :
    (⋃ m ≤ k + 1,
      altParamRegion k true true m ∪ altParamRegion k false true m ∪
        altParamRegion k true false m ∪ altParamRegion k false false m) = Set.univ := by
  ext J
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_univ, iff_true, exists_prop]
  let S := (Finset.univ : Finset (Bool × Bool × Fin (k + 2))).image
    fun p ↦ altFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2 p.1 p.2.1 p.2.2.1
  have hne : S.Nonempty := (Finset.univ_nonempty).image _
  obtain ⟨p, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
  have hle : ∀ (s' j' : Bool) (i : ℕ), i ≤ k + 1 →
      altFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2 p.1 p.2.1 p.2.2.1 ≤
        altFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2 s' j' i := by
    intro s' j' i hi
    rw [hmin]
    exact Finset.min'_le S _
      (Finset.mem_image.mpr ⟨(s', j', ⟨i, by omega⟩), Finset.mem_univ _, rfl⟩)
  refine ⟨p.2.2.1, by omega, ?_⟩
  cases hs : p.1 <;> cases hj : p.2.1 <;> rw [hs, hj] at hle
  · right
    rw [mem_altParamRegion_iff, altFieldEnergyLevel_eq_min_iff (by omega)]
    exact hle
  · left; left; right
    rw [mem_altParamRegion_iff, altFieldEnergyLevel_eq_min_iff (by omega)]
    exact hle
  · left; right
    rw [mem_altParamRegion_iff, altFieldEnergyLevel_eq_min_iff (by omega)]
    exact hle
  · left; left; left
    rw [mem_altParamRegion_iff, altFieldEnergyLevel_eq_min_iff (by omega)]
    exact hle

/-- Explicit $k = 2$ characterization of $A_{\pm, 0}^{(0)}$ (`main.tex` line 394). -/
theorem altParamRegion_two_zero_zero_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s true 0 ↔
      J.1 ≤ 0 ∧ J.1 + 4 * J.2.1 ≤ 0 ∧
        0 ≤ -(isingSpin s * J.2.2.1) ∧ |J.2.2.2| ≤ -(isingSpin s * J.2.2.1) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 0) (by omega)
    (s := s) (j := true) (J := J)
  rw [paramRegion_two_true_zero] at h
  simpa only [↓reduceIte, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 0}^{(1)}$ (`main.tex` line 398). -/
theorem altParamRegion_two_zero_one_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s false 0 ↔
      J.1 ≤ 0 ∧ J.1 + 4 * J.2.1 ≤ 0 ∧
        0 ≤ -(isingSpin s * J.2.2.2) ∧ |J.2.2.1| ≤ -(isingSpin s * J.2.2.2) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 0) (by omega)
    (s := s) (j := false) (J := J)
  rw [paramRegion_two_true_zero] at h
  simpa only [↓reduceIte, Bool.false_eq_true, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 1}^{(0)}$ (`main.tex` line 402). -/
theorem altParamRegion_two_one_zero_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s true 1 ↔
      J.1 ≤ 0 ∧ 0 ≤ J.1 + 4 * J.2.1 ∧
        0 ≤ -(isingSpin s * J.2.2.1) ∧ |J.2.2.2| ≤ -(isingSpin s * J.2.2.1) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 1) (by omega)
    (s := s) (j := true) (J := J)
  rw [paramRegion_two_true_one] at h
  simpa only [↓reduceIte, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 1}^{(1)}$ (`main.tex` line 406). -/
theorem altParamRegion_two_one_one_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s false 1 ↔
      J.1 ≤ 0 ∧ 0 ≤ J.1 + 4 * J.2.1 ∧
        0 ≤ -(isingSpin s * J.2.2.2) ∧ |J.2.2.1| ≤ -(isingSpin s * J.2.2.2) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 1) (by omega)
    (s := s) (j := false) (J := J)
  rw [paramRegion_two_true_one] at h
  simpa only [↓reduceIte, Bool.false_eq_true, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 2}^{(0)}$ (`main.tex` line 410). -/
theorem altParamRegion_two_two_zero_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s true 2 ↔
      0 ≤ J.1 ∧ J.1 - 4 * J.2.1 ≤ 0 ∧
        0 ≤ -(isingSpin s * J.2.2.1) ∧ |J.2.2.2| ≤ -(isingSpin s * J.2.2.1) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 2) (by omega)
    (s := s) (j := true) (J := J)
  rw [paramRegion_two_true_two] at h
  simpa only [↓reduceIte, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 2}^{(1)}$ (`main.tex` line 414). -/
theorem altParamRegion_two_two_one_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s false 2 ↔
      0 ≤ J.1 ∧ J.1 - 4 * J.2.1 ≤ 0 ∧
        0 ≤ -(isingSpin s * J.2.2.2) ∧ |J.2.2.1| ≤ -(isingSpin s * J.2.2.2) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 2) (by omega)
    (s := s) (j := false) (J := J)
  rw [paramRegion_two_true_two] at h
  simpa only [↓reduceIte, Bool.false_eq_true, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 3}^{(0)}$ (`main.tex` line 418). -/
theorem altParamRegion_two_three_zero_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s true 3 ↔
      0 ≤ J.1 ∧ 0 ≤ J.1 - 4 * J.2.1 ∧
        0 ≤ -(isingSpin s * J.2.2.1) ∧ |J.2.2.2| ≤ -(isingSpin s * J.2.2.1) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 3) le_rfl
    (s := s) (j := true) (J := J)
  rw [paramRegion_two_true_three] at h
  simpa only [↓reduceIte, le_refl, and_true, and_assoc] using h

/-- Explicit $k = 2$ characterization of $A_{\pm, 3}^{(1)}$ (`main.tex` line 422). -/
theorem altParamRegion_two_three_one_iff {s : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 s false 3 ↔
      0 ≤ J.1 ∧ 0 ≤ J.1 - 4 * J.2.1 ∧
        0 ≤ -(isingSpin s * J.2.2.2) ∧ |J.2.2.1| ≤ -(isingSpin s * J.2.2.2) := by
  have h := mem_altParamRegion_iff_paramRegion (k := 2) (m := 3) le_rfl
    (s := s) (j := false) (J := J)
  rw [paramRegion_two_true_three] at h
  simpa only [↓reduceIte, Bool.false_eq_true, le_refl, and_true, and_assoc] using h

/-- Exact formula for $A_{+, 3}^{(0)} \cap A_{-, 3}^{(1)}$ (`main.tex` line 456–458). -/
theorem altParamRegion_two_true_three_inter_false_three {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 true true 3 ∩ altParamRegion 2 false false 3 ↔
      0 ≤ J.1 ∧ 0 ≤ J.1 - 4 * J.2.1 ∧ J.2.2.1 ≤ 0 ∧ J.2.2.2 = -J.2.2.1 := by
  rw [Set.mem_inter_iff, altParamRegion_two_three_zero_iff, altParamRegion_two_three_one_iff]
  simp only [isingSpin_true, isingSpin_false, one_mul, neg_one_mul, neg_neg]
  constructor
  · rintro ⟨⟨h1, h2, hα0, ha1⟩, ⟨_, _, hα1, ha0⟩⟩
    have hle1 : J.2.2.2 ≤ -J.2.2.1 := (abs_le.mp ha1).2
    have hle2 : -J.2.2.1 ≤ J.2.2.2 := (abs_le.mp ha0).1 |> fun h ↦ by linarith
    exact ⟨h1, h2, by linarith, le_antisymm hle1 hle2⟩
  · rintro ⟨h1, h2, hα0, hα1⟩
    have ha1 : |J.2.2.2| ≤ -J.2.2.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha0 : |J.2.2.1| ≤ J.2.2.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨⟨h1, h2, by linarith, ha1⟩, ⟨h1, h2, by linarith, ha0⟩⟩

/-- Exact formula for $A_{-, 3}^{(0)} \cap A_{+, 3}^{(1)}$ (`main.tex` line 466–468). -/
theorem altParamRegion_two_false_three_inter_true_three {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion 2 false true 3 ∩ altParamRegion 2 true false 3 ↔
      0 ≤ J.1 ∧ 0 ≤ J.1 - 4 * J.2.1 ∧ 0 ≤ J.2.2.1 ∧ J.2.2.2 = -J.2.2.1 := by
  rw [Set.mem_inter_iff, altParamRegion_two_three_zero_iff, altParamRegion_two_three_one_iff]
  simp only [isingSpin_true, isingSpin_false, one_mul, neg_one_mul, neg_neg]
  constructor
  · rintro ⟨⟨h1, h2, hα0, ha1⟩, ⟨_, _, hα1, ha0⟩⟩
    have hle1 : -J.2.2.2 ≤ J.2.2.1 := by linarith [(abs_le.mp ha1).1]
    have hle2 : J.2.2.1 ≤ -J.2.2.2 := by linarith [(abs_le.mp ha0).2]
    exact ⟨h1, h2, hα0, by linarith⟩
  · rintro ⟨h1, h2, hα0, hα1⟩
    have ha1 : |J.2.2.2| ≤ J.2.2.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha0 : |J.2.2.1| ≤ -J.2.2.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨⟨h1, h2, hα0, ha1⟩, ⟨h1, h2, by linarith, ha0⟩⟩

end AlternatingParameterRegions

section PeriodicGroundStates

/-- Alternating $G_k^{(2)}$-periodic configuration (Eqs. 15–16) taking value $s$ on
$G_k^{(2)}$ and $!s$ on $G_k \setminus G_k^{(2)}$. -/
noncomputable def altEvenSpinConfig (k : ℕ) (s : Bool) (x : CayleyGroup k) : Bool :=
  @ite Bool (x ∈ evenCayleySubgroup k) (Classical.propDecidable _) s (!s)

/-- Definitional unfolding of `altEvenSpinConfig`. -/
theorem altEvenSpinConfig_def (k : ℕ) (s : Bool) (x : CayleyGroup k) :
    altEvenSpinConfig k s x =
      @ite Bool (x ∈ evenCayleySubgroup k) (Classical.propDecidable _) s (!s) := rfl

@[simp, grind =] theorem altEvenSpinConfig_of_even {k : ℕ} (s : Bool) {x : CayleyGroup k}
    (hx : x ∈ evenCayleySubgroup k) : altEvenSpinConfig k s x = s := by
  simp [altEvenSpinConfig_def, hx]

@[simp, grind =] theorem altEvenSpinConfig_of_odd {k : ℕ} (s : Bool) {x : CayleyGroup k}
    (hx : x ∉ evenCayleySubgroup k) : altEvenSpinConfig k s x = !s := by
  simp [altEvenSpinConfig_def, hx]

/-- Every alternating configuration `altEvenSpinConfig k s` is $G_k^{(2)}$-periodic. -/
theorem isGroupPeriodic_altEvenSpinConfig (k : ℕ) (s : Bool) :
    IsGroupPeriodic (evenCayleySubgroup k) (altEvenSpinConfig k s) := by
  classical
  intro y hy x
  have heq : y * x ∈ evenCayleySubgroup k ↔ x ∈ evenCayleySubgroup k :=
    (evenCayleySubgroup k).mul_mem_cancel_left hy
  by_cases hx : x ∈ evenCayleySubgroup k
  · rw [altEvenSpinConfig_of_even s (heq.mpr hx), altEvenSpinConfig_of_even s hx]
  · rw [altEvenSpinConfig_of_odd s (mt heq.mp hx), altEvenSpinConfig_of_odd s hx]

private lemma flippedNeighborCount_altEvenSpinConfig (k : ℕ) (s : Bool) (c : CayleyGroup k) :
    flippedNeighborCount k (altEvenSpinConfig k s) c = k + 1 := by
  classical
  have hall : ∀ x ∈ directNeighbors k c,
      altEvenSpinConfig k s x ≠ altEvenSpinConfig k s c := by
    intro x hx
    have hdiff := adj_evenCayleySubgroup_iff (mem_directNeighbors_iff.mp hx)
    by_cases hc : c ∈ evenCayleySubgroup k
    · rw [altEvenSpinConfig_of_odd s (fun h ↦ hdiff.mp h hc),
        altEvenSpinConfig_of_even s hc]
      cases s <;> decide
    · rw [altEvenSpinConfig_of_even s (hdiff.mpr hc),
        altEvenSpinConfig_of_odd s hc]
      cases s <;> decide
  rw [flippedNeighborCount_def, Finset.filter_true_of_mem hall, card_directNeighbors]

private lemma altEvenSpinConfig_isAltFieldGroundState (k : ℕ) {J₁ J₂ α₀ α₁ : ℝ} {s : Bool}
    (h_even : (J₁, J₂, α₀, α₁) ∈ altParamRegion k s true (k + 1))
    (h_odd : (J₁, J₂, α₀, α₁) ∈ altParamRegion k (!s) false (k + 1)) :
    IsAltFieldGroundState k J₁ J₂ α₀ α₁ (altEvenSpinConfig k s) := by
  classical
  intro c
  by_cases hc : c ∈ evenCayleySubgroup k
  · rw [altFieldBallEnergy_of_even J₁ J₂ α₀ α₁ _ hc, altEvenSpinConfig_of_even s hc,
      flippedNeighborCount_altEvenSpinConfig]
    exact mem_altParamRegion_iff.mp h_even
  · rw [altFieldBallEnergy_of_odd J₁ J₂ α₀ α₁ _ hc, altEvenSpinConfig_of_odd s hc,
      flippedNeighborCount_altEvenSpinConfig]
    exact mem_altParamRegion_iff.mp h_odd

/-- **Theorem 4 a)** (`arXiv:2303.03045`, Sec. 3): if
$(J_1, J_2, \alpha_0, \alpha_1) \in A_{+, 3}^{(0)} \cap A_{-, 3}^{(1)}$, then Eq. (15)
(`altEvenSpinConfig 2 true`) is a $G_2^{(2)}$-periodic ground state of the alternating-field
model. -/
theorem theorem4a_altField_groundState {J₁ J₂ α₀ α₁ : ℝ}
    (hJ : (J₁, J₂, α₀, α₁) ∈ altParamRegion 2 true true 3 ∩ altParamRegion 2 false false 3) :
    IsGroupPeriodic (evenCayleySubgroup 2) (altEvenSpinConfig 2 true) ∧
      IsAltFieldGroundState 2 J₁ J₂ α₀ α₁ (altEvenSpinConfig 2 true) :=
  ⟨isGroupPeriodic_altEvenSpinConfig 2 true,
    altEvenSpinConfig_isAltFieldGroundState 2 hJ.1 hJ.2⟩

/-- **Theorem 4 b)** (`arXiv:2303.03045`, Sec. 3): if
$(J_1, J_2, \alpha_0, \alpha_1) \in A_{-, 3}^{(0)} \cap A_{+, 3}^{(1)}$, then Eq. (16)
(`altEvenSpinConfig 2 false`) is a $G_2^{(2)}$-periodic ground state of the alternating-field
model. -/
theorem theorem4b_altField_groundState {J₁ J₂ α₀ α₁ : ℝ}
    (hJ : (J₁, J₂, α₀, α₁) ∈ altParamRegion 2 false true 3 ∩ altParamRegion 2 true false 3) :
    IsGroupPeriodic (evenCayleySubgroup 2) (altEvenSpinConfig 2 false) ∧
      IsAltFieldGroundState 2 J₁ J₂ α₀ α₁ (altEvenSpinConfig 2 false) :=
  ⟨isGroupPeriodic_altEvenSpinConfig 2 false,
    altEvenSpinConfig_isAltFieldGroundState 2 hJ.1 hJ.2⟩

/-- Non-vacuity witness on $\Gamma^2$ with $\alpha_0 \ne \alpha_1$: both $A_{+, 3}^{(0)} \cap
A_{-, 3}^{(1)}$ and $A_{-, 3}^{(0)} \cap A_{+, 3}^{(1)}$ are inhabited on the intended domain
with non-constant $G_2^{(2)}$-periodic ground states. -/
theorem exists_altFieldGroundState_four_witnesses :
    ((4 : ℝ), 0, -1, 1) ∈ altParamRegion 2 true true 3 ∩ altParamRegion 2 false false 3 ∧
      (-1 : ℝ) ≠ 1 ∧
      IsAltFieldGroundState 2 4 0 (-1) 1 (altEvenSpinConfig 2 true) ∧
      ((4 : ℝ), 0, 1, -1) ∈ altParamRegion 2 false true 3 ∩ altParamRegion 2 true false 3 ∧
      IsAltFieldGroundState 2 4 0 1 (-1) (altEvenSpinConfig 2 false) := by
  have ha : ((4 : ℝ), 0, -1, 1) ∈
      altParamRegion 2 true true 3 ∩ altParamRegion 2 false false 3 := by
    rw [altParamRegion_two_true_three_inter_false_three]
    norm_num
  have hb : ((4 : ℝ), 0, 1, -1) ∈
      altParamRegion 2 false true 3 ∩ altParamRegion 2 true false 3 := by
    rw [altParamRegion_two_false_three_inter_true_three]
    norm_num
  exact ⟨ha, by norm_num, (theorem4a_altField_groundState ha).2, hb,
    (theorem4b_altField_groundState hb).2⟩

/-- **Theorem 5** (`arXiv:2303.03045`, Sec. 3): under the non-constant alternating external field
($\alpha_0 \ne \alpha_1$), the model (9) admits no translation-invariant ground state. -/
theorem theorem5_no_transInvariant_altField_groundState {k : ℕ} {J₁ J₂ α₀ α₁ : ℝ}
    (hne : α₀ ≠ α₁) {σ : CayleyGroup k → Bool} (htrans : IsTransInvariant σ) :
    ¬ IsAltFieldGroundState k J₁ J₂ α₀ α₁ σ := by
  intro hgs
  obtain ⟨b, rfl⟩ := isTransInvariant_iff_const.mp htrans
  have hcnt : ∀ c : CayleyGroup k, flippedNeighborCount k (fun _ ↦ b) c = 0 := by
    intro c
    simp [flippedNeighborCount_def]
  have hc0 : altFieldEnergyLevel k J₁ J₂ α₀ α₁ b true 0 =
      minAltFieldEnergyLevel k J₁ J₂ α₀ α₁ := by
    have h := hgs 1
    rwa [altFieldBallEnergy_of_even J₁ J₂ α₀ α₁ _ (evenCayleySubgroup k).one_mem, hcnt 1] at h
  have hc1 : altFieldEnergyLevel k J₁ J₂ α₀ α₁ b false 0 =
      minAltFieldEnergyLevel k J₁ J₂ α₀ α₁ := by
    have h := hgs (cayleyGen k 0)
    rwa [altFieldBallEnergy_of_odd J₁ J₂ α₀ α₁ _ (cayleyGen_zero_not_mem_evenCayleySubgroup k),
      hcnt (cayleyGen k 0)] at h
  have heq : altFieldEnergyLevel k J₁ J₂ α₀ α₁ b true 0 =
      altFieldEnergyLevel k J₁ J₂ α₀ α₁ b false 0 := hc0.trans hc1.symm
  simp only [altFieldEnergyLevel_def, ↓reduceIte, Bool.false_eq_true, energyLevel_def,
    add_right_inj] at heq
  cases b <;> simp only [isingSpin_true, isingSpin_false, one_mul, neg_one_mul] at heq
  · exact hne (neg_inj.mp heq)
  · exact hne heq

end PeriodicGroundStates

end Papers.arxiv_2303_03045

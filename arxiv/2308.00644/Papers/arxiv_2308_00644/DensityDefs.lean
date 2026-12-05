module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Permutation Patterns
   of the Iterated Syracuse Function", arXiv:2308.00644, https://arxiv.org/abs/2308.00644v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Papers.arxiv_2308_00644.PatternDefs

/-!
# Counting Functions and Relative / Permutation Densities

Formalizes counting functions (`countingFn`, `gamma`, `droppingCount`), relative density
`HasRelativeDensity`, permutation density `HasPermDensity`, equivalence with
`ProbabilityTheory.HasAsymptoticDensity`, odd residue-class density, and zero relative density of
`r0Set` for Melvyn B. Nathanson, *Permutation Patterns of the Iterated Syracuse Function*
(`arXiv:2308.00644`, Integers 24A (2024), #A14, pp. 1–24).

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `countingFn`, `countingFn_eq_natInitialCount_succ`, `countingFn_mono`,
  `countingFn_biUnion_disjoint`, `countingFn_union_disjoint`, `countingFn_sdiff_add`,
  `countingFn_omegaSet`.
- `gamma`, `HasRelativeDensity`, `HasPermDensity`,
  `hasRelativeDensity_omega_iff_tendsto_half`, `hasPermDensity_iff_hasRelativeDensity`,
  `hasRelativeDensity_omega_iff_hasAsymptoticDensity`,
  `hasPermDensity_iff_hasAsymptoticDensity`.
- `hasRelativeDensity_mod_omega`, `HasRelativeDensity.congr_symmDiff_omega`,
  `hasRelativeDensity_biUnion_omega`, `HasRelativeDensity.union_disjoint_omega`,
  `hasRelativeDensity_r0Set_zero`, `HasRelativeDensity.diff_r0Set_omega`,
  `hasRelativeDensity_sdiff_omega`, `droppingCount`.

## Source correspondence

- `main.tex` Section 1 (lines 324–332), Section 4 density
  notation (lines 754–770), Section 4 `r0Set` density zero (lines 877–881), and Section 6
  counting function `N_k` (line 1440).

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology symmDiff

namespace Papers.arxiv_2308_00644

/-! ### 1. Counting Functions on Positive Integers -/

/-- The counting function $A(M) = \#\{a \in A : 1 \le a \le M\}$ for subsets of positive
integers. -/
noncomputable def countingFn (A : Set ℕ) (M : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 M).filter (· ∈ A)).card

/-- Definitional unfolding of `countingFn`. -/
lemma countingFn_def (A : Set ℕ) (M : ℕ) :
    countingFn A M = by classical exact ((Finset.Icc 1 M).filter (· ∈ A)).card := by rfl

/-- `countingFn A M` equals `ProbabilityTheory.natInitialCount A (M + 1)` whenever `0 ∉ A`. -/
theorem countingFn_eq_natInitialCount_succ {A : Set ℕ} (h0 : 0 ∉ A) (M : ℕ) :
    countingFn A M = ProbabilityTheory.natInitialCount A (M + 1) := by
  classical
  rw [countingFn_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hkM⟩, hkA⟩
    exact ⟨by omega, hkA⟩
  · rintro ⟨hklt, hkA⟩
    have hk0 : k ≠ 0 := fun h ↦ h0 (h ▸ hkA)
    exact ⟨⟨by omega, by omega⟩, hkA⟩

/-- Monotonicity of `countingFn` under set inclusion. -/
theorem countingFn_mono {A B : Set ℕ} (h : A ⊆ B) (M : ℕ) : countingFn A M ≤ countingFn B M := by
  classical
  rw [countingFn_def, countingFn_def]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, h hk.2⟩

/-- Finite pairwise-disjoint additivity for `countingFn`. -/
theorem countingFn_biUnion_disjoint {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hd : (s : Set ι).PairwiseDisjoint A) (M : ℕ) :
    countingFn (⋃ i ∈ s, A i) M = ∑ i ∈ s, countingFn (A i) M := by
  classical
  simp only [countingFn_def]
  have hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ (Finset.Icc 1 M).filter (· ∈ A i) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hki hkj
    simp only [Finset.mem_filter] at hki hkj
    exact (Set.disjoint_left.mp (hd hi hj hij)) hki.2 hkj.2
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_iUnion, exists_prop, Finset.mem_biUnion]
  tauto

/-- Disjoint union additivity for `countingFn`. -/
theorem countingFn_union_disjoint {A B : Set ℕ} (h : Disjoint A B) (M : ℕ) :
    countingFn (A ∪ B) M = countingFn A M + countingFn B M := by
  classical
  rw [countingFn_def, countingFn_def, countingFn_def]
  have hd : Disjoint ((Finset.Icc 1 M).filter (· ∈ A)) ((Finset.Icc 1 M).filter (· ∈ B)) := by
    rw [Finset.disjoint_left]
    intro k hka hkb
    simp only [Finset.mem_filter] at hka hkb
    exact Set.disjoint_left.mp h hka.2 hkb.2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_union, Finset.mem_union]
  tauto

/-- Difference identity for `countingFn` when `B ⊆ A`. -/
theorem countingFn_sdiff_add {A B : Set ℕ} (h : B ⊆ A) (M : ℕ) :
    countingFn (A \ B) M + countingFn B M = countingFn A M := by
  rw [← countingFn_union_disjoint disjoint_sdiff_self_left M, Set.sdiff_union_of_subset h]

/-- Exact count of odd integers in `[1, M]`: `countingFn omegaSet M = (M + 1) / 2`. -/
theorem countingFn_omegaSet (M : ℕ) : countingFn omegaSet M = (M + 1) / 2 := by
  classical
  induction M with
  | zero =>
    simp [countingFn_def]
  | succ M ih =>
    rw [countingFn_def]
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hsplit, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.mp h).1)]
      rw [← countingFn_def, ih]
      rcases mem_omegaSet.mp hodd with ⟨t, ht⟩
      omega
    · rw [← countingFn_def, ih]
      have hev : Even (M + 1) := Nat.not_odd_iff_even.mp (fun h ↦ hodd (mem_omegaSet.mpr h))
      rcases hev with ⟨t, ht⟩
      omega

/-- The Syracuse pattern counting function $\Gamma_\sigma(M)$. -/
noncomputable def gamma (σ : PatternPerm) (M : ℕ) : ℕ :=
  countingFn (syracusePatternSet σ) M

/-- Definitional unfolding of `gamma`. -/
lemma gamma_def (σ : PatternPerm) (M : ℕ) : gamma σ M = countingFn (syracusePatternSet σ) M := by
  rfl

/-! ### 2. Relative Density and Permutation Density -/

/-- Relative density $d_X(A) = \lim_{M \to \infty} A(M)/X(M)$ for sets of positive integers. -/
def HasRelativeDensity (A X : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun M : ℕ ↦ (countingFn A M : ℝ) / (countingFn X M : ℝ))
    Filter.atTop (nhds d)

/-- Definitional unfolding of `HasRelativeDensity`. -/
lemma hasRelativeDensity_def (A X : Set ℕ) (d : ℝ) :
    HasRelativeDensity A X d =
      Filter.Tendsto (fun M : ℕ ↦ (countingFn A M : ℝ) / (countingFn X M : ℝ))
        Filter.atTop (nhds d) := by rfl

/-- Uniqueness of relative density. -/
theorem HasRelativeDensity.unique {A X : Set ℕ} {d₁ d₂ : ℝ} (h₁ : HasRelativeDensity A X d₁)
    (h₂ : HasRelativeDensity A X d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Permutation density $d_n(\sigma) = \lim_{M \to \infty} \Gamma_\sigma(M) / (M / 2)$. -/
def HasPermDensity (σ : PatternPerm) (d : ℝ) : Prop :=
  Filter.Tendsto (fun M : ℕ ↦ (gamma σ M : ℝ) / ((M : ℝ) / 2)) Filter.atTop (nhds d)

/-- Definitional unfolding of `HasPermDensity`. -/
lemma hasPermDensity_def (σ : PatternPerm) (d : ℝ) :
    HasPermDensity σ d =
      Filter.Tendsto (fun M : ℕ ↦ (gamma σ M : ℝ) / ((M : ℝ) / 2)) Filter.atTop (nhds d) := by
  rfl

/-- Uniqueness of permutation density. -/
theorem HasPermDensity.unique {σ : PatternPerm} {d₁ d₂ : ℝ} (h₁ : HasPermDensity σ d₁)
    (h₂ : HasPermDensity σ d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

private lemma tendsto_omegaSet_div_half :
    Filter.Tendsto (fun M : ℕ ↦ (countingFn omegaSet M : ℝ) / ((M : ℝ) / 2))
      Filter.atTop (nhds 1) := by
  have h1 :
      Filter.Tendsto (fun M : ℕ ↦ 1 - 1 / ((M : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
    have hinv' : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using hinv
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hinv'
  have h2 :
      Filter.Tendsto (fun M : ℕ ↦ 1 + 1 / (M : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩
    rw [countingFn_omegaSet]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hle : M ≤ 2 * ((M + 1) / 2) := by omega
    have hleR : (M : ℝ) ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    have hdiv : (((M + 1) / 2 : ℕ) : ℝ) / ((M : ℝ) / 2) =
        (2 * (((M + 1) / 2 : ℕ) : ℝ)) / (M : ℝ) := by ring
    rw [hdiv]
    have : 1 - 1 / ((M : ℝ) + 1) ≤ 1 := by
      rw [sub_le_self_iff]
      positivity
    exact this.trans ((one_le_div hMpos).mpr hleR)
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩
    rw [countingFn_omegaSet]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hle : 2 * ((M + 1) / 2) ≤ M + 1 := by omega
    have hleR : 2 * (((M + 1) / 2 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hle
    have hdiv : (((M + 1) / 2 : ℕ) : ℝ) / ((M : ℝ) / 2) =
        (2 * (((M + 1) / 2 : ℕ) : ℝ)) / (M : ℝ) := by ring
    rw [hdiv, div_le_iff₀ hMpos]
    have hr : (1 + 1 / (M : ℝ)) * (M : ℝ) = (M : ℝ) + 1 := by field_simp
    rw [hr]
    exact hleR

private lemma tendsto_half_div_omegaSet :
    Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) / 2) / (countingFn omegaSet M : ℝ))
      Filter.atTop (nhds 1) := by
  have hev : (fun M : ℕ ↦ ((M : ℝ) / 2) / (countingFn omegaSet M : ℝ)) =ᶠ[Filter.atTop]
      fun M : ℕ ↦ ((countingFn omegaSet M : ℝ) / ((M : ℝ) / 2))⁻¹ := by
    filter_upwards with M
    rw [inv_div]
  refine Filter.Tendsto.congr' hev.symm ?_
  simpa using tendsto_omegaSet_div_half.inv₀ one_ne_zero

/-- For subsets of `omegaSet`, relative density in `omegaSet` coincides with the `M / 2` limit. -/
theorem hasRelativeDensity_omega_iff_tendsto_half {A : Set ℕ} {d : ℝ} :
    HasRelativeDensity A omegaSet d ↔
      Filter.Tendsto (fun M : ℕ ↦ (countingFn A M : ℝ) / ((M : ℝ) / 2))
        Filter.atTop (nhds d) := by
  constructor
  · intro h
    have hprod := h.mul tendsto_omegaSet_div_half
    rw [mul_one] at hprod
    refine Filter.Tendsto.congr' ?_ hprod
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hX : (countingFn omegaSet M : ℝ) ≠ 0 := by
      rw [countingFn_omegaSet]
      have : 1 ≤ (M + 1) / 2 := by omega
      exact_mod_cast (by omega : (M + 1) / 2 ≠ 0)
    rw [div_mul_div_cancel₀ hX]
  · intro h
    have hprod := h.mul tendsto_half_div_omegaSet
    rw [mul_one] at hprod
    refine Filter.Tendsto.congr' ?_ hprod
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM2 : ((M : ℝ) / 2) ≠ 0 := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      linarith
    rw [div_mul_div_cancel₀ hM2]

/-- `HasPermDensity σ d` is equivalent to `HasRelativeDensity (syracusePatternSet σ) omegaSet d`.
-/
theorem hasPermDensity_iff_hasRelativeDensity (σ : PatternPerm) (d : ℝ) :
    HasPermDensity σ d ↔ HasRelativeDensity (syracusePatternSet σ) omegaSet d := by
  rw [hasPermDensity_def, hasRelativeDensity_omega_iff_tendsto_half]
  simp only [gamma_def]

/-- For `A` with `0 ∉ A`, `HasRelativeDensity A omegaSet d` is equivalent to
`ProbabilityTheory.HasAsymptoticDensity A (d / 2)`. -/
theorem hasRelativeDensity_omega_iff_hasAsymptoticDensity {A : Set ℕ} (h0 : 0 ∉ A) {d : ℝ} :
    HasRelativeDensity A omegaSet d ↔ ProbabilityTheory.HasAsymptoticDensity A (d / 2) := by
  rw [hasRelativeDensity_omega_iff_tendsto_half, ProbabilityTheory.hasAsymptoticDensity_iff]
  have hshift :
      Filter.Tendsto (ProbabilityTheory.natInitialDensity A) Filter.atTop (nhds (d / 2)) ↔
        Filter.Tendsto (fun M : ℕ ↦ ProbabilityTheory.natInitialDensity A (M + 1))
          Filter.atTop (nhds (d / 2)) :=
    (tendsto_add_atTop_iff_nat 1).symm
  rw [hshift]
  have hscale : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) / 2) / ((M : ℝ) + 1))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have heq : (fun M : ℕ ↦ ((M : ℝ) / 2) / ((M : ℝ) + 1)) =ᶠ[Filter.atTop]
        fun M : ℕ ↦ (1 / 2 : ℝ) * (1 - 1 / ((M : ℝ) + 1)) := by
      filter_upwards with M
      have hpos : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    refine Filter.Tendsto.congr' heq.symm ?_
    have hinv : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
    have hinv' : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using hinv
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds (x := (1 : ℝ)).sub hinv')
  have hinv_scale : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / ((M : ℝ) / 2))
      Filter.atTop (nhds 2) := by
    have heq : (fun M : ℕ ↦ ((M : ℝ) + 1) / ((M : ℝ) / 2)) =ᶠ[Filter.atTop]
        fun M : ℕ ↦ 2 + 2 / (M : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      field_simp
    refine Filter.Tendsto.congr' heq.symm ?_
    simpa using tendsto_const_nhds (x := (2 : ℝ)).add (tendsto_const_div_atTop_nhds_zero_nat 2)
  constructor
  · intro h
    have hprod := h.mul hscale
    rw [show d * (1 / 2 : ℝ) = d / 2 by ring] at hprod
    refine Filter.Tendsto.congr' ?_ hprod
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM2 : ((M : ℝ) / 2) ≠ 0 := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      linarith
    rw [ProbabilityTheory.natInitialDensity_def, countingFn_eq_natInitialCount_succ h0 M]
    push_cast
    rw [div_mul_div_cancel₀ hM2]
  · intro h
    have hprod := h.mul hinv_scale
    rw [show d / 2 * 2 = d by ring] at hprod
    refine Filter.Tendsto.congr' ?_ hprod
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
    rw [ProbabilityTheory.natInitialDensity_def, countingFn_eq_natInitialCount_succ h0 M]
    push_cast
    rw [div_mul_div_cancel₀ hM1]

/-- Permutation density `HasPermDensity σ d` coincides with `ProbabilityTheory.HasAsymptoticDensity`
at `d / 2`. -/
theorem hasPermDensity_iff_hasAsymptoticDensity (σ : PatternPerm) (d : ℝ) :
    HasPermDensity σ d ↔ ProbabilityTheory.HasAsymptoticDensity (syracusePatternSet σ) (d / 2) := by
  rw [hasPermDensity_iff_hasRelativeDensity]
  exact hasRelativeDensity_omega_iff_hasAsymptoticDensity (zero_not_mem_syracusePatternSet σ)

/-! ### 3. Residue Classes, Perturbations, `r0Set`, and `droppingCount` -/

/-- Relative density of an odd residue class `{m : ℕ | Odd m ∧ m % q = r % q}` modulo an even
modulus `q ≠ 0` equals `2 / q`. -/
theorem hasRelativeDensity_mod_omega {q : ℕ} (hq : q ≠ 0) (hq2 : 2 ∣ q) {r : ℕ} (hr : Odd r) :
    HasRelativeDensity {m : ℕ | Odd m ∧ m % q = r % q} omegaSet (2 / (q : ℝ)) := by
  have h0 : 0 ∉ {m : ℕ | Odd m ∧ m % q = r % q} := by
    intro hmem
    simp at hmem
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity h0]
  have heq : {m : ℕ | Odd m ∧ m % q = r % q} = {m : ℕ | m % q = r % q} := by
    ext m
    constructor
    · exact fun h ↦ h.2
    · intro hm
      refine ⟨?_, hm⟩
      rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd m hq2, hm, Nat.mod_mod_of_dvd r hq2, ← Nat.odd_iff]
      exact hr
  rw [heq]
  have hmod := ProbabilityTheory.hasAsymptoticDensity_mod hq r
  have hq_eq : (2 : ℝ) / (q : ℝ) / 2 = 1 / (q : ℝ) := by ring
  rwa [hq_eq]

/-- Any finite modification preserves relative density in `omegaSet`. -/
theorem HasRelativeDensity.congr_symmDiff_omega {A B : Set ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B)
    (hfin : (A ∆ B).Finite) {d : ℝ} (h : HasRelativeDensity A omegaSet d) :
    HasRelativeDensity B omegaSet d := by
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hB0]
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hA0] at h
  exact h.congr_symmDiff hfin

/-- Finite pairwise-disjoint additivity of relative density in `omegaSet`. -/
theorem hasRelativeDensity_biUnion_omega {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (h0 : ∀ i ∈ s, 0 ∉ A i) (hd : (s : Set ι).PairwiseDisjoint A)
    {d : ι → ℝ} (h : ∀ i ∈ s, HasRelativeDensity (A i) omegaSet (d i)) :
    HasRelativeDensity (⋃ i ∈ s, A i) omegaSet (∑ i ∈ s, d i) := by
  have hU0 : 0 ∉ ⋃ i ∈ s, A i := by
    intro hm
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨i, hi, hmi⟩
    exact h0 i hi hmi
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hU0]
  have hsum : (∑ i ∈ s, d i) / 2 = ∑ i ∈ s, d i / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum]
  refine ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint s hd fun i hi ↦ ?_
  exact (hasRelativeDensity_omega_iff_hasAsymptoticDensity (h0 i hi)).mp (h i hi)

/-- Disjoint union additivity of relative density in `omegaSet`. -/
theorem HasRelativeDensity.union_disjoint_omega {A B : Set ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B)
    (hd : Disjoint A B) {d₁ d₂ : ℝ} (h₁ : HasRelativeDensity A omegaSet d₁)
    (h₂ : HasRelativeDensity B omegaSet d₂) :
    HasRelativeDensity (A ∪ B) omegaSet (d₁ + d₂) := by
  have hAB0 : 0 ∉ A ∪ B := fun h ↦ h.elim hA0 hB0
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hAB0]
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hA0] at h₁
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hB0] at h₂
  simpa [add_div] using h₁.union_disjoint hd h₂

/-- Complement within `omegaSet` of a subset `A ⊆ omegaSet` with density `d` has density `1 - d`. -/
theorem hasRelativeDensity_sdiff_omega {A : Set ℕ} (hsub : A ⊆ omegaSet) {d : ℝ}
    (hA : HasRelativeDensity A omegaSet d) :
    HasRelativeDensity (omegaSet \ A) omegaSet (1 - d) := by
  rw [hasRelativeDensity_def] at hA ⊢
  have hsub' := tendsto_const_nhds (x := (1 : ℝ)).sub hA
  refine Filter.Tendsto.congr' ?_ hsub'
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hX : (countingFn omegaSet M : ℝ) ≠ 0 := by
    rw [countingFn_omegaSet]
    exact_mod_cast (by omega : (M + 1) / 2 ≠ 0)
  have hcnt : (countingFn (omegaSet \ A) M : ℝ) + (countingFn A M : ℝ) =
      (countingFn omegaSet M : ℝ) := by
    exact_mod_cast countingFn_sdiff_add hsub M
  field_simp
  linarith

private lemma sq_le_four_pow (k : ℕ) : k ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : (k + 2) ^ 2 ≤ 4 * (k + 1) ^ 2 := by
        rw [sq, sq]
        nlinarith
      calc
        (k + 1 + 1) ^ 2 = (k + 2) ^ 2 := by ring
        _ ≤ 4 * (k + 1) ^ 2 := hk1
        _ ≤ 4 * 4 ^ (k + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k + 1 + 1) := by ring

/-- The exceptional set $\mathcal{R}_0 = \{5, 21, 85, \dots\}$ has density $0$ relative to
$\Omega$. -/
theorem hasRelativeDensity_r0Set_zero : HasRelativeDensity r0Set omegaSet 0 := by
  rw [hasRelativeDensity_omega_iff_tendsto_half]
  have hcount : ∀ M : ℕ, countingFn r0Set M ≤ Nat.sqrt M := by
    intro M
    classical
    rw [countingFn_def]
    have hsub : (Finset.Icc 1 M).filter (· ∈ r0Set) ⊆
        (Finset.Icc 1 (Nat.sqrt M)).image rSeq := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_r0Set] at hm
      rcases hm with ⟨⟨_, hmM⟩, ⟨k, hk1, rfl⟩⟩
      simp only [Finset.mem_image, Finset.mem_Icc]
      refine ⟨k, ⟨hk1, ?_⟩, rfl⟩
      exact Nat.le_sqrt.mpr
        (by simpa [sq] using (sq_le_four_pow k).trans ((pow_four_le_rSeq k).trans hmM))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have h0 : ∀ M : ℕ, 0 ≤ (countingFn r0Set M : ℝ) / ((M : ℝ) / 2) := fun M ↦ by positivity
  have hhi : Filter.Tendsto (fun M : ℕ ↦ (2 : ℝ) / (Nat.sqrt M : ℝ)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
    exact (tendsto_const_div_atTop_nhds_zero_nat 2).comp hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.Eventually.of_forall h0) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsq_pos : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa using hM)
  have hsq_posR : (0 : ℝ) < Nat.sqrt M := by exact_mod_cast hsq_pos
  have hle_count : (countingFn r0Set M : ℝ) ≤ (Nat.sqrt M : ℝ) := by exact_mod_cast hcount M
  have hsq_sq : (Nat.sqrt M : ℝ) * (Nat.sqrt M : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.sqrt_le M
  rw [div_div_eq_mul_div, div_le_div_iff₀ hMpos hsq_posR]
  nlinarith

/-- Symmetric difference with `r0Set` preserves relative density in `omegaSet`. -/
theorem HasRelativeDensity.diff_r0Set_omega {A : Set ℕ} (hA0 : 0 ∉ A) {d : ℝ}
    (hA : HasRelativeDensity A omegaSet d) :
    HasRelativeDensity (A \ r0Set) omegaSet d := by
  have h0_diff : 0 ∉ A \ r0Set := fun h ↦ hA0 h.1
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity h0_diff]
  rw [hasRelativeDensity_omega_iff_hasAsymptoticDensity hA0] at hA
  have hr0_asymp : ProbabilityTheory.HasAsymptoticDensity r0Set 0 := by
    have h0r : 0 ∉ r0Set := fun hm ↦
      absurd (mem_omegaSet.mp (r0Set_subset_omegaSet hm)) (by decide)
    simpa using (hasRelativeDensity_omega_iff_hasAsymptoticDensity h0r).mp
      hasRelativeDensity_r0Set_zero
  have hinter : ProbabilityTheory.HasAsymptoticDensity (A ∩ r0Set) 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    refine squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg _)
      (fun n ↦ ProbabilityTheory.natInitialDensity_mono_set Set.inter_subset_right n)
      (ProbabilityTheory.hasAsymptoticDensity_iff.mp hr0_asymp)
  have heq : (A \ r0Set) ∪ (A ∩ r0Set) = A := Set.sdiff_union_inter A r0Set
  have hdisj : Disjoint (A \ r0Set) (A ∩ r0Set) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hA hinter ⊢
  have hsub := hA.sub hinter
  rw [sub_zero] at hsub
  refine Filter.Tendsto.congr' ?_ hsub
  filter_upwards with n
  have hu := ProbabilityTheory.natInitialDensity_union_disjoint hdisj n
  rw [heq] at hu
  linarith

/-- Counting function $N_k(x)$ of odd integers $m > 1$ with $m \le x$ and $D(m) \le k$. -/
noncomputable def droppingCount (k M : ℕ) : ℕ :=
  countingFn {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (k : ℕ∞)} M

/-- Definitional unfolding of `droppingCount`. -/
lemma droppingCount_def (k M : ℕ) :
    droppingCount k M =
      countingFn {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (k : ℕ∞)} M := by rfl

end Papers.arxiv_2308_00644

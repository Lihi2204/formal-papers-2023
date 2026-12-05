module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.StochasticWeightBounds

open scoped NonUnitalAlgEquiv

/-!
# Normalized Gonosomal Operators, Extinction Loci, and Fixed-Point Correspondence

Formalization of Section 4, lines 794–941 (Propositions 11–14) of U. A. Rozikov,
S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical
systems* (`arXiv:2304.01540v1`).

On any gonosomal stochastic algebra `A` of type `(n, ν)` equipped with basis `B`, we define the
one-sex extinction locus `𝒪^{n,ν}`, the open-sex simplex `S^{n,ν} = S^{n+ν-1} \ 𝒪^{n,ν}`, and the
normalized gonosomal evolution operator `V(z) = (ϖ(W(z)))⁻¹ • W(z)`. We characterize invariance of
`S^{n,ν}` under `V` by positivity of the sex-sum marginals, prove coordinatewise min/max bounds on
`V^[t](z)`, prove conjugation equivariance `V₂ = φ ∘ V₁ ∘ φ⁻¹` under weight-preserving algebra
isomorphisms, prove all five extinction and normalization properties linking `W^[t]` and `V^[t]`,
and construct the bijection `z* ↦ (ϖ(z*))⁻¹ • z*` between normalizable non-negative fixed points of
`W` and interior fixed points of `V`.

## Main declarations

- `Papers.arxiv_2304_01540.GonosomalBasis.extinctionSet`,
  `Papers.arxiv_2304_01540.GonosomalBasis.interiorSimplex`,
  `Papers.arxiv_2304_01540.GonosomalBasis.normalizedOp`: sex-extinction locus `𝒪^{n,ν}`,
  interior simplex `S^{n,ν}`, and normalized evolution operator `V`.
- `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.mapsTo_interiorSimplex_normalizedOp_iff`:
  `V(S^{n,ν}) ⊆ S^{n,ν}` holds iff all female and male marginals `γ_{ij}`, `γ̃_{ij}` are positive.
- `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.coord_iterate_normalizedOp_bounds`:
  coordinatewise min/max bounds on `V^[t](z)` (Proposition 11).
- `Papers.arxiv_2304_01540.algEquiv_conj_normalizedOp`: `V₂ = φ ∘ V₁ ∘ φ⁻¹` for weight-preserving
  algebra isomorphisms (Proposition 12).
- `Papers.arxiv_2304_01540.GonosomalBasis.iterate_gonosomalOp_eq_zero_of_le`,
  `Papers.arxiv_2304_01540.GonosomalBasis.iterate_succ_gonosomalOp_eq_zero_of_mem_extinctionSet`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.iterate_mem_extinctionSet_iff_weight_succ`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.exists_lt_ne_zero_mem_extinctionSet`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.iterate_normalizedOp_eq`: Proposition 13.
- `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.normalizableFixedPointsEquiv`: bijection
  between non-negative normalizable fixed points of `W` and fixed points of `V` in `S^{n,ν}`
  (Proposition 14).

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Lines 794–823: `GonosomalBasis.extinctionSet`,
    `GonosomalBasis.interiorSimplex`, `GonosomalBasis.normalizedOp`
  - Proposition 11 (lines 826–843):
    `GonosomalBasis.IsStochastic.coord_iterate_normalizedOp_bounds`
  - Proposition 12 (lines 846–861): `algEquiv_conj_normalizedOp`
  - Proposition 13 (, lines 862–918):
    `GonosomalBasis.iterate_gonosomalOp_eq_zero_of_le`,
    `GonosomalBasis.iterate_succ_gonosomalOp_eq_zero_of_mem_extinctionSet`,
    `GonosomalBasis.IsStochastic.iterate_mem_extinctionSet_iff_weight_succ`,
    `GonosomalBasis.IsStochastic.exists_lt_ne_zero_mem_extinctionSet`,
    `GonosomalBasis.IsStochastic.iterate_normalizedOp_eq`
  - Proposition 14 (lines 936–941):
    `GonosomalBasis.IsStochastic.normalizableFixedPointsEquiv`

## Formalization Notes

At line 810 and Proposition 11 (lines 826–833), a stochastic gonosomal operator sends `S^{n,ν}`
into `S^{n+ν-1}`, and lands in `S^{n,ν}` globally iff every marginal sum `γ_{ij}` and `γ̃_{ij}` is
strictly positive (`mapsTo_interiorSimplex_normalizedOp_iff`); Proposition 11 holds for any `t ≥ 1`
with `ϖ(W^[t](z)) ≠ 0` (matching the explicit guard of Proposition 13(e) at line 878), and
unconditionally for all `t ≥ 1` when all marginals are positive. Counterexamples are proved in
`Counterexamples.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

namespace GonosomalBasis

section ExtinctionDefs

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A] {n ν : ℕ}
  (B : GonosomalBasis ℝ A n ν)

/-- The sex-extinction locus `𝒪^{n,ν} = {z | (∀ i, x_i = 0) ∨ (∀ p, y_p = 0)}`. -/
def extinctionSet : Set A :=
  {z | (∀ i : Fin n, B.femaleCoord z i = 0) ∨ (∀ p : Fin ν, B.maleCoord z p = 0)}

/-- The interior frequency simplex `S^{n,ν} = S^{n+ν-1} \ 𝒪^{n,ν}` where both sexes have positive
total frequency. -/
def interiorSimplex : Set A :=
  B.simplex \ B.extinctionSet

/-- The *normalized gonosomal operator* `V(z) = (ϖ(W(z)))⁻¹ • W(z)` associated with `B`. -/
noncomputable def normalizedOp (z : A) : A :=
  (B.weight (gonosomalOp (K := ℝ) z))⁻¹ • gonosomalOp (K := ℝ) z

theorem normalizedOp_def (z : A) :
    B.normalizedOp z = (B.weight (gonosomalOp (K := ℝ) z))⁻¹ • gonosomalOp (K := ℝ) z := rfl

@[simp]
theorem mem_extinctionSet_iff {z : A} :
    z ∈ B.extinctionSet ↔
      (∀ i : Fin n, B.femaleCoord z i = 0) ∨ (∀ p : Fin ν, B.maleCoord z p = 0) := Iff.rfl

@[simp]
theorem mem_interiorSimplex_iff {z : A} :
    z ∈ B.interiorSimplex ↔ z ∈ B.simplex ∧ z ∉ B.extinctionSet := Iff.rfl

/-- For `z ∈ ℝ₊^{n+ν}`, `z ∈ 𝒪^{n,ν}` iff `ϖ₁(z) = 0 ∨ ϖ₂(z) = 0`. -/
theorem mem_extinctionSet_iff_weight_zero_of_mem_nonnegCone {z : A} (hz : z ∈ B.nonnegCone) :
    z ∈ B.extinctionSet ↔ B.femaleWeight z = 0 ∨ B.maleWeight z = 0 := by
  simp only [mem_extinctionSet_iff, femaleWeight_apply, maleWeight_apply]
  refine or_congr ?_ ?_
  · exact ⟨fun h ↦ Finset.sum_eq_zero fun i _ ↦ h i,
      fun h i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hz.1 j).mp h i (Finset.mem_univ i)⟩
  · exact ⟨fun h ↦ Finset.sum_eq_zero fun p _ ↦ h p,
      fun h p ↦ (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hz.2 q).mp h p (Finset.mem_univ p)⟩

/-- Minimum female structure constant `min_{i, j} γ_{ijk}` for offspring type `k`. -/
noncomputable def minFemaleConst (k : Fin n) : ℝ :=
  Finset.univ.inf' B.prodUnivNonempty fun ij ↦ B.femaleConst ij.1 ij.2 k

theorem minFemaleConst_def (k : Fin n) :
    B.minFemaleConst k = Finset.univ.inf' B.prodUnivNonempty fun ij ↦ B.femaleConst ij.1 ij.2 k :=
  rfl

/-- Maximum female structure constant `max_{i, j} γ_{ijk}` for offspring type `k`. -/
noncomputable def maxFemaleConst (k : Fin n) : ℝ :=
  Finset.univ.sup' B.prodUnivNonempty fun ij ↦ B.femaleConst ij.1 ij.2 k

theorem maxFemaleConst_def (k : Fin n) :
    B.maxFemaleConst k = Finset.univ.sup' B.prodUnivNonempty fun ij ↦ B.femaleConst ij.1 ij.2 k :=
  rfl

/-- Minimum male structure constant `min_{i, j} γ̃_{ijr}` for offspring type `r`. -/
noncomputable def minMaleConst (r : Fin ν) : ℝ :=
  Finset.univ.inf' B.prodUnivNonempty fun ij ↦ B.maleConst ij.1 ij.2 r

theorem minMaleConst_def (r : Fin ν) :
    B.minMaleConst r = Finset.univ.inf' B.prodUnivNonempty fun ij ↦ B.maleConst ij.1 ij.2 r := rfl

/-- Maximum male structure constant `max_{i, j} γ̃_{ijr}` for offspring type `r`. -/
noncomputable def maxMaleConst (r : Fin ν) : ℝ :=
  Finset.univ.sup' B.prodUnivNonempty fun ij ↦ B.maleConst ij.1 ij.2 r

theorem maxMaleConst_def (r : Fin ν) :
    B.maxMaleConst r = Finset.univ.sup' B.prodUnivNonempty fun ij ↦ B.maleConst ij.1 ij.2 r := rfl

/-- Set of non-negative and normalizable (`0 < ϖ(z*)`) fixed points of `gonosomalOp`. -/
def normalizableFixedPoints : Set A :=
  {z | z ∈ B.nonnegCone ∧ 0 < B.weight z ∧ Function.IsFixedPt (gonosomalOp (K := ℝ)) z}

@[simp]
theorem mem_normalizableFixedPoints_iff {z : A} :
    z ∈ B.normalizableFixedPoints ↔
      z ∈ B.nonnegCone ∧ 0 < B.weight z ∧ Function.IsFixedPt (gonosomalOp (K := ℝ)) z := Iff.rfl

/-- Set of fixed points of `normalizedOp` in the interior simplex `S^{n,ν}`. -/
def interiorNormalizedFixedPoints : Set A :=
  {u | u ∈ B.interiorSimplex ∧ Function.IsFixedPt B.normalizedOp u}

@[simp]
theorem mem_interiorNormalizedFixedPoints_iff {u : A} :
    u ∈ B.interiorNormalizedFixedPoints ↔
      u ∈ B.interiorSimplex ∧ Function.IsFixedPt B.normalizedOp u := Iff.rfl

/-- Proposition 13(a): if `W^[t₀](z) = 0`, then `W^[t](z) = 0` for all `t ≥ t₀`. -/
theorem iterate_gonosomalOp_eq_zero_of_le {z : A} {t₀ t : ℕ}
    (h0 : (gonosomalOp (K := ℝ))^[t₀] z = 0) (hle : t₀ ≤ t) :
    (gonosomalOp (K := ℝ))^[t] z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [add_comm t₀ k, Function.iterate_add_apply, h0]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, gonosomalOp_zero]

end ExtinctionDefs

section NormalizedDynamics

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {n ν : ℕ} (B : GonosomalBasis ℝ A n ν)

/-- For `z ∈ ℝ₊^{n+ν}`, `ϖ(W(z)) = 0` iff `z ∈ 𝒪^{n,ν}` (line 800 of `main.tex`). -/
theorem weight_gonosomalOp_eq_zero_iff_mem_extinctionSet {z : A} (hz : z ∈ B.nonnegCone) :
    B.weight (gonosomalOp (K := ℝ) z) = 0 ↔ z ∈ B.extinctionSet := by
  rw [B.weight_gonosomalOp, mul_eq_zero, B.mem_extinctionSet_iff_weight_zero_of_mem_nonnegCone hz]

/-- Every `z ∈ S^{n,ν}` has strictly positive female weight, male weight, and `ϖ(W(z)) > 0`. -/
theorem weights_pos_of_mem_interiorSimplex {z : A} (hz : z ∈ B.interiorSimplex) :
    0 < B.femaleWeight z ∧ 0 < B.maleWeight z ∧ 0 < B.weight (gonosomalOp (K := ℝ) z) := by
  have hnot := mt (B.mem_extinctionSet_iff_weight_zero_of_mem_nonnegCone hz.1.1).mpr hz.2
  push Not at hnot
  have hf : 0 < B.femaleWeight z := lt_of_le_of_ne (B.femaleWeight_nonneg hz.1.1) hnot.1.symm
  have hm : 0 < B.maleWeight z := lt_of_le_of_ne (B.maleWeight_nonneg hz.1.1) hnot.2.symm
  exact ⟨hf, hm, by rw [B.weight_gonosomalOp]; exact mul_pos hf hm⟩

/-- Female coordinate formula `(V(z))_k = (∑_{i, p} γ_{ipk} x_i y_p) / ((∑_i x_i)(∑_p y_p))`
matching equation (4.10) of `main.tex`. -/
theorem femaleCoord_normalizedOp (z : A) (k : Fin n) :
    B.femaleCoord (B.normalizedOp z) k =
      (∑ i : Fin n, ∑ p : Fin ν, B.femaleConst i p k * (B.femaleCoord z i * B.maleCoord z p)) /
        (B.femaleWeight z * B.maleWeight z) := by
  rw [normalizedOp_def, B.femaleCoord_smul, B.femaleCoord_gonosomalOp, B.weight_gonosomalOp,
    div_eq_inv_mul]

/-- Male coordinate formula `(V(z))_r = (∑_{i, p} γ̃_{ipr} x_i y_p) / ((∑_i x_i)(∑_p y_p))`
matching equation (4.10) of `main.tex`. -/
theorem maleCoord_normalizedOp (z : A) (r : Fin ν) :
    B.maleCoord (B.normalizedOp z) r =
      (∑ i : Fin n, ∑ p : Fin ν, B.maleConst i p r * (B.femaleCoord z i * B.maleCoord z p)) /
        (B.femaleWeight z * B.maleWeight z) := by
  rw [normalizedOp_def, B.maleCoord_smul, B.maleCoord_gonosomalOp, B.weight_gonosomalOp,
    div_eq_inv_mul]

/-- Zero-degree homogeneity `V(c • z) = V(z)` for any nonzero scalar `c ≠ 0`. -/
theorem normalizedOp_smul {c : ℝ} (hc : c ≠ 0) (z : A) :
    B.normalizedOp (c • z) = B.normalizedOp z := by
  rw [normalizedOp_def, normalizedOp_def, gonosomalOp_smul, map_smul, smul_eq_mul, mul_inv,
    smul_smul]
  congr 1
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]

/-- On any stochastic gonosomal basis, `V` maps `S^{n,ν}` into `S^{n+ν-1}`. -/
theorem IsStochastic.mapsTo_simplex_normalizedOp {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) : Set.MapsTo B.normalizedOp B.interiorSimplex B.simplex := by
  intro z hz
  have hw_pos := (B.weights_pos_of_mem_interiorSimplex hz).2.2
  refine ⟨B.smul_mem_nonnegCone (inv_nonneg.mpr hw_pos.le)
    (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hz.1.1), ?_⟩
  rw [normalizedOp_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hw_pos.ne']

/-- Exact characterization: `V(S^{n,ν}) ⊆ S^{n,ν}` holds iff all female and male marginals `γ_{ij}`
and `γ̃_{ij}` are strictly positive. -/
theorem IsStochastic.mapsTo_interiorSimplex_normalizedOp_iff {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) :
    Set.MapsTo B.normalizedOp B.interiorSimplex B.interiorSimplex ↔
      (∀ (i : Fin n) (p : Fin ν), 0 < B.femaleMarginal i p ∧ 0 < B.maleMarginal i p) := by
  refine ⟨fun hmap i p ↦ ?_, fun hpos z hz ↦ ⟨hB.mapsTo_simplex_normalizedOp hz, ?_⟩⟩
  · let z : A := (2 : ℝ)⁻¹ • (B.female i + B.male p)
    have hz_nn : z ∈ B.nonnegCone := by
      refine B.smul_mem_nonnegCone (by norm_num) ⟨fun j ↦ ?_, fun q ↦ ?_⟩ <;>
        simp <;> split_ifs <;> norm_num
    have hz_sim : z ∈ B.simplex := ⟨hz_nn, by simp [z, B.weight_eq_add]; norm_num⟩
    have hz_int : z ∈ B.interiorSimplex := by
      refine ⟨hz_sim, ?_⟩
      rw [B.mem_extinctionSet_iff_weight_zero_of_mem_nonnegCone hz_nn]
      simp [z]
    have hv := hmap hz_int
    have hv_not := mt (B.mem_extinctionSet_iff_weight_zero_of_mem_nonnegCone hv.1.1).mpr hv.2
    push Not at hv_not
    have hV : B.normalizedOp z = B.female i * B.male p := by
      have hW : gonosomalOp (K := ℝ) z = (4 : ℝ)⁻¹ • (B.female i * B.male p) := by
        rw [gonosomalOp_smul, B.gonosomalOp_female_add_male]
        norm_num
      rw [normalizedOp_def, hW, map_smul, B.weight_mul_female_male, smul_eq_mul, mul_one,
        smul_smul]
      norm_num
    rw [hV] at hv_not
    have hf_nn : 0 ≤ B.femaleMarginal i p := by
      rw [femaleMarginal_def]; exact Finset.sum_nonneg fun k _ ↦ hB.1 i p k
    have hm_nn : 0 ≤ B.maleMarginal i p := by
      rw [maleMarginal_def]; exact Finset.sum_nonneg fun r _ ↦ hB.2 i p r
    exact ⟨lt_of_le_of_ne hf_nn (by simpa [femaleMarginal_def, femaleWeight_apply, femaleConst_def]
        using hv_not.1.symm),
      lt_of_le_of_ne hm_nn (by simpa [maleMarginal_def, maleWeight_apply, maleConst_def]
        using hv_not.2.symm)⟩
  · rw [B.mem_extinctionSet_iff_weight_zero_of_mem_nonnegCone
      (hB.mapsTo_simplex_normalizedOp hz).1]
    push Not
    have hw_pos := (B.weights_pos_of_mem_interiorSimplex hz).2.2
    obtain ⟨hfz, hmz, _⟩ := B.weights_pos_of_mem_interiorSimplex hz
    have hfz_sum : ∑ i : Fin n, B.femaleCoord z i ≠ 0 := by
      rw [← B.femaleWeight_apply]; exact hfz.ne'
    have hmz_sum : ∑ p : Fin ν, B.maleCoord z p ≠ 0 := by
      rw [← B.maleWeight_apply]; exact hmz.ne'
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfz_sum
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmz_sum
    have hi₀_pos : 0 < B.femaleCoord z i₀ := lt_of_le_of_ne (hz.1.1.1 i₀) hi₀.symm
    have hp₀_pos : 0 < B.maleCoord z p₀ := lt_of_le_of_ne (hz.1.1.2 p₀) hp₀.symm
    have hfm_nn : ∀ i p, 0 ≤ B.femaleMarginal i p := fun i p ↦ by
      rw [femaleMarginal_def]; exact Finset.sum_nonneg fun k _ ↦ hB.1 i p k
    have hmm_nn : ∀ i p, 0 ≤ B.maleMarginal i p := fun i p ↦ by
      rw [maleMarginal_def]; exact Finset.sum_nonneg fun r _ ↦ hB.2 i p r
    rw [normalizedOp_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine ⟨mul_ne_zero (inv_ne_zero hw_pos.ne') ?_, mul_ne_zero (inv_ne_zero hw_pos.ne') ?_⟩
    · rw [B.femaleWeight_gonosomalOp]
      refine ne_of_gt (lt_of_lt_of_le
        (mul_pos (hpos i₀ p₀).1 (mul_pos hi₀_pos hp₀_pos)) ?_)
      exact le_trans
        (Finset.single_le_sum (fun p _ ↦ mul_nonneg (hfm_nn i₀ p)
          (mul_nonneg (hz.1.1.1 i₀) (hz.1.1.2 p))) (Finset.mem_univ p₀))
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hfm_nn i p)
          (mul_nonneg (hz.1.1.1 i) (hz.1.1.2 p))) (Finset.mem_univ i₀))
    · rw [B.maleWeight_gonosomalOp]
      refine ne_of_gt (lt_of_lt_of_le
        (mul_pos (hpos i₀ p₀).2 (mul_pos hi₀_pos hp₀_pos)) ?_)
      exact le_trans
        (Finset.single_le_sum (fun p _ ↦ mul_nonneg (hmm_nn i₀ p)
          (mul_nonneg (hz.1.1.1 i₀) (hz.1.1.2 p))) (Finset.mem_univ p₀))
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hmm_nn i p)
          (mul_nonneg (hz.1.1.1 i) (hz.1.1.2 p))) (Finset.mem_univ i₀))

/-- Proposition 13(b): if `W^[t](z) ∈ 𝒪^{n,ν}`, then `W^[t + 1](z) = 0`. -/
theorem iterate_succ_gonosomalOp_eq_zero_of_mem_extinctionSet {z : A} {t : ℕ}
    (hext : (gonosomalOp (K := ℝ))^[t] z ∈ B.extinctionSet) :
    (gonosomalOp (K := ℝ))^[t + 1] z = 0 := by
  rw [Function.iterate_succ_apply']
  rcases hext with hf | hm
  · exact B.ext_coord (fun k ↦ by simp [B.femaleCoord_gonosomalOp, hf])
      (fun r ↦ by simp [B.maleCoord_gonosomalOp, hf])
  · exact B.ext_coord (fun k ↦ by simp [B.femaleCoord_gonosomalOp, hm])
      (fun r ↦ by simp [B.maleCoord_gonosomalOp, hm])

/-- Proposition 13(c): for `z ∈ ℝ₊^{n+ν}` and `t : ℕ`, `W^[t](z) ∈ 𝒪^{n,ν}` iff
`ϖ(W^[t + 1](z)) = 0`. -/
theorem IsStochastic.iterate_mem_extinctionSet_iff_weight_succ {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {z : A} (hz : z ∈ B.nonnegCone) (t : ℕ) :
    (gonosomalOp (K := ℝ))^[t] z ∈ B.extinctionSet ↔
      B.weight ((gonosomalOp (K := ℝ))^[t + 1] z) = 0 := by
  rw [Function.iterate_succ_apply',
    B.weight_gonosomalOp_eq_zero_iff_mem_extinctionSet (hB.iterate_mem_nonnegCone hz t)]

/-- Proposition 13(d): for `z ∈ ℝ₊^{n+ν}` with `z ≠ 0`, if `W^[t](z) = 0` then there exists
`t₀ < t` with `W^[t₀](z) ≠ 0` and `W^[t₀](z) ∈ 𝒪^{n,ν}`. -/
theorem IsStochastic.exists_lt_ne_zero_mem_extinctionSet {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {z : A} (hz : z ∈ B.nonnegCone) (hne : z ≠ 0) {t : ℕ}
    (ht : (gonosomalOp (K := ℝ))^[t] z = 0) :
    ∃ t₀ < t, (gonosomalOp (K := ℝ))^[t₀] z ≠ 0 ∧
      (gonosomalOp (K := ℝ))^[t₀] z ∈ B.extinctionSet := by
  classical
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact (hne ht).elim
    · exact hpos
  let P : ℕ → Prop := fun s ↦ (gonosomalOp (K := ℝ))^[s + 1] z = 0
  have hPt : P (t - 1) := by dsimp only [P]; rwa [Nat.sub_add_cancel ht_pos]
  have hex : ∃ s, P s := ⟨t - 1, hPt⟩
  let t₀ := Nat.find hex
  have ht₀_spec : (gonosomalOp (K := ℝ))^[t₀ + 1] z = 0 := Nat.find_spec hex
  have ht₀_le : t₀ ≤ t - 1 := Nat.find_min' hex hPt
  refine ⟨t₀, by omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
    · simpa [h0] using hne
    · intro hzero
      have hPprev : P (t₀ - 1) := by dsimp only [P]; rwa [Nat.sub_add_cancel hpos]
      exact Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos) hPprev
  · rw [hB.iterate_mem_extinctionSet_iff_weight_succ hz t₀, ht₀_spec, map_zero]

/-- Proposition 13(e) at general positive-weight scale: for any `z ∈ ℝ₊^{n+ν}` with `t ≥ 1` and
`ϖ(W^[t](z)) ≠ 0`, `V^[t](z) = (ϖ(W^[t](z)))⁻¹ • W^[t](z)`. -/
theorem IsStochastic.iterate_normalizedOp_eq_of_pos {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {z : A} (hz : z ∈ B.nonnegCone) {t : ℕ} (ht : 1 ≤ t)
    (hwt : B.weight ((gonosomalOp (K := ℝ))^[t] z) ≠ 0) :
    B.normalizedOp^[t] z =
      (B.weight ((gonosomalOp (K := ℝ))^[t] z))⁻¹ • (gonosomalOp (K := ℝ))^[t] z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k with
  | zero => simp [normalizedOp_def]
  | succ k ih =>
    have hprev_ne : B.weight ((gonosomalOp (K := ℝ))^[k + 1] z) ≠ 0 := by
      intro h0
      have hzero := B.eq_zero_of_mem_nonnegCone_of_weight_eq_zero
        (hB.iterate_mem_nonnegCone hz (k + 1)) h0
      have hnext := iterate_gonosomalOp_eq_zero_of_le hzero (Nat.le_succ (k + 1))
      exact hwt (by simp [hnext])
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, Function.iterate_succ_apply', ih hprev_ne,
      normalizedOp_smul B (inv_ne_zero hprev_ne), normalizedOp_def,
      ← Function.iterate_succ_apply' (gonosomalOp (K := ℝ)) (k + 1) z]

/-- Proposition 13(e): for every `z ∈ S^{n,ν}` and `t : ℕ` such that `ϖ(W^[t](z)) ≠ 0`,
`V^[t](z) = (ϖ(W^[t](z)))⁻¹ • W^[t](z)`. -/
theorem IsStochastic.iterate_normalizedOp_eq {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {z : A} (hz : z ∈ B.interiorSimplex) {t : ℕ}
    (hwt : B.weight ((gonosomalOp (K := ℝ))^[t] z) ≠ 0) :
    B.normalizedOp^[t] z =
      (B.weight ((gonosomalOp (K := ℝ))^[t] z))⁻¹ • (gonosomalOp (K := ℝ))^[t] z := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp [hz.1.2]
  · exact hB.iterate_normalizedOp_eq_of_pos hz.1.1 hpos hwt

/-- Proposition 11: for `z ∈ S^{n,ν}` and `t ≥ 1` with `ϖ(W^[t](z)) ≠ 0`, the coordinates of
`V^[t](z)` lie between the minimum and maximum inheritance constants. -/
theorem IsStochastic.coord_iterate_normalizedOp_bounds {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) {z : A} (hz : z ∈ B.interiorSimplex) {t : ℕ} (ht : 1 ≤ t)
    (hwt : B.weight ((gonosomalOp (K := ℝ))^[t] z) ≠ 0) :
    (∀ k : Fin n,
        B.minFemaleConst k ≤ B.femaleCoord (B.normalizedOp^[t] z) k ∧
          B.femaleCoord (B.normalizedOp^[t] z) k ≤ B.maxFemaleConst k) ∧
      (∀ r : Fin ν,
        B.minMaleConst r ≤ B.maleCoord (B.normalizedOp^[t] z) r ∧
          B.maleCoord (B.normalizedOp^[t] z) r ≤ B.maxMaleConst r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  let u := (gonosomalOp (K := ℝ))^[s] z
  have hu_nn : u ∈ B.nonnegCone := hB.iterate_mem_nonnegCone hz.1.1 s
  have hwu_pos : 0 < B.weight (gonosomalOp (K := ℝ) u) := by
    have hnn := B.weight_nonneg (hB.iterate_mem_nonnegCone hz.1.1 (s + 1))
    rw [Function.iterate_succ_apply'] at hwt hnn
    exact lt_of_le_of_ne hnn hwt.symm
  have hprod_sum : (∑ i : Fin n, ∑ p : Fin ν, B.femaleCoord u i * B.maleCoord u p) =
      B.femaleWeight u * B.maleWeight u := by
    rw [femaleWeight_apply, maleWeight_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hfp_pos : 0 < B.femaleWeight u * B.maleWeight u := by
    rwa [← B.weight_gonosomalOp]
  have hVt : B.normalizedOp^[s + 1] z = B.normalizedOp u := by
    rw [hB.iterate_normalizedOp_eq hz hwt, Function.iterate_succ_apply', normalizedOp_def]
  rw [hVt]
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun r ↦ ⟨?_, ?_⟩⟩
  · rw [B.femaleCoord_normalizedOp, le_div_iff₀ hfp_pos, ← hprod_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hu_nn.1 i) (hu_nn.2 p))
    rw [minFemaleConst]
    exact Finset.inf'_le (f := fun ij : Fin n × Fin ν ↦ B.femaleConst ij.1 ij.2 k)
      (Finset.mem_univ (i, p))
  · rw [B.femaleCoord_normalizedOp, div_le_iff₀ hfp_pos, ← hprod_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hu_nn.1 i) (hu_nn.2 p))
    rw [maxFemaleConst]
    exact Finset.le_sup' (f := fun ij : Fin n × Fin ν ↦ B.femaleConst ij.1 ij.2 k)
      (Finset.mem_univ (i, p))
  · rw [B.maleCoord_normalizedOp, le_div_iff₀ hfp_pos, ← hprod_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hu_nn.1 i) (hu_nn.2 p))
    rw [minMaleConst]
    exact Finset.inf'_le (f := fun ij : Fin n × Fin ν ↦ B.maleConst ij.1 ij.2 r)
      (Finset.mem_univ (i, p))
  · rw [B.maleCoord_normalizedOp, div_le_iff₀ hfp_pos, ← hprod_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hu_nn.1 i) (hu_nn.2 p))
    rw [maxMaleConst]
    exact Finset.le_sup' (f := fun ij : Fin n × Fin ν ↦ B.maleConst ij.1 ij.2 r)
      (Finset.mem_univ (i, p))

/-- Unconditional form of Proposition 11 when all sex-sum marginals `γ_{ij}` and `γ̃_{ij}` are
strictly positive. -/
theorem IsStochastic.coord_iterate_normalizedOp_bounds_of_pos_marginals
    {B : GonosomalBasis ℝ A n ν} (hB : B.IsStochastic)
    (hpos : ∀ (i : Fin n) (p : Fin ν), 0 < B.femaleMarginal i p ∧ 0 < B.maleMarginal i p)
    {z : A} (hz : z ∈ B.interiorSimplex) {t : ℕ} (ht : 1 ≤ t) :
    (∀ k : Fin n,
        B.minFemaleConst k ≤ B.femaleCoord (B.normalizedOp^[t] z) k ∧
          B.femaleCoord (B.normalizedOp^[t] z) k ≤ B.maxFemaleConst k) ∧
      (∀ r : Fin ν,
        B.minMaleConst r ≤ B.maleCoord (B.normalizedOp^[t] z) r ∧
          B.maleCoord (B.normalizedOp^[t] z) r ≤ B.maxMaleConst r) := by
  refine hB.coord_iterate_normalizedOp_bounds hz ht ?_
  have hmap := (hB.mapsTo_interiorSimplex_normalizedOp_iff).mpr hpos
  induction t with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact (B.weights_pos_of_mem_interiorSimplex hz).2.2.ne'
    · have hs_wt := ih hs_pos
      have hVs_mem : B.normalizedOp^[s] z ∈ B.interiorSimplex := (hmap.iterate s) hz
      have hW_Vs := (B.weights_pos_of_mem_interiorSimplex hVs_mem).2.2.ne'
      rw [hB.iterate_normalizedOp_eq hz hs_wt, gonosomalOp_smul, map_smul, smul_eq_mul] at hW_Vs
      rw [Function.iterate_succ_apply']
      exact right_ne_zero_of_mul hW_Vs

/-- Proposition 14: explicit bijection `z* ↦ (ϖ(z*))⁻¹ • z*` between non-negative normalizable
fixed points of `W` and fixed points of `V` in `S^{n,ν}`. -/
noncomputable def IsStochastic.normalizableFixedPointsEquiv {B : GonosomalBasis ℝ A n ν}
    (_hB : B.IsStochastic) :
    B.normalizableFixedPoints ≃ B.interiorNormalizedFixedPoints where
  toFun z := ⟨(B.weight z.1)⁻¹ • z.1, by
    obtain ⟨hz_nn, hw_pos, hfix⟩ := z.2
    have hsim : (B.weight z.1)⁻¹ • z.1 ∈ B.simplex :=
      ⟨B.smul_mem_nonnegCone (inv_nonneg.mpr hw_pos.le) hz_nn,
        by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw_pos.ne']⟩
    have hnot_ext : (B.weight z.1)⁻¹ • z.1 ∉ B.extinctionSet := by
      intro hext
      have hz_ext : z.1 ∈ B.extinctionSet := by
        have h1 : B.weight z.1 • ((B.weight z.1)⁻¹ • z.1) = z.1 := by
          rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        rw [← h1]
        rcases hext with hf | hm
        · exact Or.inl fun i ↦ by simp [hf i]
        · exact Or.inr fun p ↦ by simp [hm p]
      have hz0 : z.1 = 0 := by
        have := B.iterate_succ_gonosomalOp_eq_zero_of_mem_extinctionSet (t := 0) hz_ext
        simpa [hfix.eq] using this
      exact hw_pos.ne' (by simp [hz0])
    refine ⟨⟨hsim, hnot_ext⟩, ?_⟩
    change B.normalizedOp ((B.weight z.1)⁻¹ • z.1) = (B.weight z.1)⁻¹ • z.1
    rw [B.normalizedOp_smul (inv_ne_zero hw_pos.ne'), normalizedOp_def, hfix.eq]⟩
  invFun u := ⟨(B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ • u.1, by
    obtain ⟨hu_int, hufix⟩ := u.2
    have hw_pos := (B.weights_pos_of_mem_interiorSimplex hu_int).2.2
    refine ⟨B.smul_mem_nonnegCone (inv_nonneg.mpr hw_pos.le) hu_int.1.1, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, hu_int.1.2, mul_one]
      exact inv_pos.mpr hw_pos
    · change gonosomalOp (K := ℝ) ((B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ • u.1) =
        (B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ • u.1
      have hVu : (B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ • gonosomalOp (K := ℝ) u.1 = u.1 :=
        hufix.eq
      rw [gonosomalOp_smul, inv_pow]
      calc ((B.weight (gonosomalOp (K := ℝ) u.1)) ^ 2)⁻¹ • gonosomalOp (K := ℝ) u.1
          = (B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ •
              ((B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ • gonosomalOp (K := ℝ) u.1) := by
            rw [smul_smul, sq, mul_inv]
        _ = (B.weight (gonosomalOp (K := ℝ) u.1))⁻¹ • u.1 := by rw [hVu]⟩
  left_inv z := by
    ext
    obtain ⟨_, hw_pos, hfix⟩ := z.2
    have hW : gonosomalOp (K := ℝ) ((B.weight z.1)⁻¹ • z.1) =
        ((B.weight z.1) ^ 2)⁻¹ • z.1 := by
      rw [gonosomalOp_smul, inv_pow, hfix.eq]
    simp only [hW, map_smul, smul_eq_mul, smul_smul]
    have hw_ne : B.weight z.1 ≠ 0 := hw_pos.ne'
    have h1 : (((B.weight z.1) ^ 2)⁻¹ * B.weight z.1)⁻¹ * (B.weight z.1)⁻¹ = 1 := by
      field_simp [hw_ne]
    rw [h1, one_smul]
  right_inv u := by
    ext
    obtain ⟨hu_int, _⟩ := u.2
    have hw_pos := (B.weights_pos_of_mem_interiorSimplex hu_int).2.2
    simp only [map_smul, hu_int.1.2, smul_eq_mul, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hw_pos.ne', one_smul]

@[simp]
theorem IsStochastic.normalizableFixedPointsEquiv_apply {B : GonosomalBasis ℝ A n ν}
    (hB : B.IsStochastic) (z : B.normalizableFixedPoints) :
    (hB.normalizableFixedPointsEquiv z : A) = (B.weight z.1)⁻¹ • z.1 := rfl

end NormalizedDynamics

end GonosomalBasis

/-- Proposition 12: if `φ : A₁ ≃ₙₐ[ℝ] A₂` satisfies `ϖ₂ ∘ φ = ϖ₁`, then `ϖ₁(W₁(z)) = 0` iff
`ϖ₂(W₂(φ(z))) = 0`, and `V₂ = φ ∘ V₁ ∘ φ⁻¹` (with `ϖ₂(W₂(φ(z))) > 0` for every `z ∈ S₁^{n,ν}`). -/
theorem algEquiv_conj_normalizedOp {A₁ A₂ : Type*}
    [NonUnitalNonAssocRing A₁] [Module ℝ A₁] [IsScalarTower ℝ A₁ A₁] [SMulCommClass ℝ A₁ A₁]
    [NonUnitalNonAssocRing A₂] [Module ℝ A₂]
    {n₁ ν₁ n₂ ν₂ : ℕ}
    (B₁ : GonosomalBasis ℝ A₁ n₁ ν₁) (B₂ : GonosomalBasis ℝ A₂ n₂ ν₂)
    (φ : A₁ ≃ₙₐ[ℝ] A₂) (hw : ∀ x : A₁, B₂.weight (φ x) = B₁.weight x) :
    (∀ z : A₁, B₁.weight (gonosomalOp (K := ℝ) z) = 0 ↔
        B₂.weight (gonosomalOp (K := ℝ) (φ z)) = 0) ∧
      (∀ z ∈ B₁.interiorSimplex, 0 < B₂.weight (gonosomalOp (K := ℝ) (φ z))) ∧
      B₂.normalizedOp = (φ : A₁ → A₂) ∘ B₁.normalizedOp ∘ (φ.symm : A₂ → A₁) := by
  have hwt_eq : ∀ z : A₁,
      B₂.weight (gonosomalOp (K := ℝ) (φ z)) = B₁.weight (gonosomalOp (K := ℝ) z) := fun z ↦ by
    rw [← algEquiv_gonosomalOp, hw]
  refine ⟨fun z ↦ by rw [hwt_eq], fun z hz ↦ ?_, funext fun y ↦ ?_⟩
  · rw [hwt_eq]
    exact (B₁.weights_pos_of_mem_interiorSimplex hz).2.2
  · simp only [Function.comp_apply, GonosomalBasis.normalizedOp_def, map_smul, algEquiv_gonosomalOp,
      φ.apply_symm_apply, ← hwt_eq (φ.symm y)]

end Papers.arxiv_2304_01540

end

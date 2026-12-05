module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.ClassicalReduction
public import Papers.arxiv_2308_07663.FrobeniusKL

/-!
# Section 7 Example 21 and Remark 22: Piecewise Expanding Tripling Map

This module formalizes Example 21, Table 2 (unperturbed $\varepsilon = 0$ exact values), and
Remark 22 from Section 7 of `arXiv:2308.07663v1` (*Coherent set identification via direct low rank
maximum likelihood estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter
Koltai) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Explicit $90 \times 90$ sparse count matrix `triplingCountMatrix` from Figure 2
  (`P_d_0_tripling.eps`) with $S = 8\,100$ and uniform column/row sums $90$.
- Perfect coherence of the three $30$-state cyclic blocks $(E_1, E_2, E_3) \mapsto (E_2, E_3, E_1)$
  and of every one of the $30$ decoupled $3$-element sets (including
  $\{60, 79, 80\} \mapsto \{0, 1, 2\}$, i.e., $\{61, 80, 81\} \mapsto \{1, 2, 3\}$ in $1$-based
  indexing) as well as every arbitrary union of these $30$ triples.
- Remark 22 comparison showing that both the equal-size $30/30/30$ default DBMR partition and an
  unbalanced $84/3/3$ union of the $30$ triples achieve maximal coherence $\mathcal{C}_3 = 3$.
- Table 2 ($\varepsilon = 0$) exact values: $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2 = 27$,
  $\kappa^{\mathrm{post}} = \kappa_q^{(1)} = 1/30$, DBMR-bound right-hand side $30 \log 10$,
  reference value $\hat{\ell}(\widehat{P}, \mathrm{Id}_{90}) = 8100 \log(1/3)$, and
  $\hat{\ell}(\text{default-}\Gamma) = 8100 \log(1/30)$.

## Source correspondence

- Example 21 `\label{example:piecewise_expanding_interval_map}`, Table 2 `\label{Tab:sv_tripling}`,
  and Remark 22 `\label{remark:coherent_set_sizes}` (`bibliography.tex`, lines 1540–1608).
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix ProbabilityTheory Real BigOperators
open scoped Matrix.Norms.Frobenius

section Example21TriplingMap

/-- Block index `0, 1, 2` for the three $30$-state blocks of Example 21 (`{0..29}`, `{30..59}`,
`{60..89}`). -/
def triplingBlockOf (x : Fin 90) : Fin 3 :=
  ⟨x.val / 30, by omega⟩

theorem triplingBlockOf_def (x : Fin 90) : triplingBlockOf x = ⟨x.val / 30, by omega⟩ := by
  unfold triplingBlockOf; rfl

/-- Within-block coordinate `x mod 30 ∈ Fin 30` for Example 21. -/
def triplingLocalOf (x : Fin 90) : Fin 30 :=
  ⟨x.val % 30, Nat.mod_lt x.val (by decide)⟩

theorem triplingLocalOf_def (x : Fin 90) :
    triplingLocalOf x = ⟨x.val % 30, Nat.mod_lt x.val (by decide)⟩ := by
  unfold triplingLocalOf; rfl

/-- Decoupled triple index `0..9` within each $30$-state block: for `u ∈ Fin 30`,
`0..9 ↦ u`, `10..19 ↦ 19 - u`, `20..29 ↦ u - 20`. -/
def triplingLocalTriple (u : Fin 30) : Fin 10 :=
  if h1 : u.val < 10 then ⟨u.val, h1⟩
  else if h2 : u.val < 20 then ⟨19 - u.val, by omega⟩
  else ⟨u.val - 20, by omega⟩

theorem triplingLocalTriple_def (u : Fin 30) :
    triplingLocalTriple u =
      if h1 : u.val < 10 then ⟨u.val, h1⟩
      else if h2 : u.val < 20 then ⟨19 - u.val, by omega⟩
      else ⟨u.val - 20, by omega⟩ := by
  unfold triplingLocalTriple; rfl

/-- Output triple index `0..9` for output local coordinate `v ∈ Fin 30`: `v ↦ v / 3`. -/
def triplingOutputTriple (v : Fin 30) : Fin 10 :=
  ⟨v.val / 3, by omega⟩

theorem triplingOutputTriple_def (v : Fin 30) :
    triplingOutputTriple v = ⟨v.val / 3, by omega⟩ := by
  unfold triplingOutputTriple; rfl

/-- Global input triple index `0..29` in `Fin 30` for `j ∈ Fin 90`: block `(j / 30)` and local
triple `triplingLocalTriple (j mod 30)`. -/
def triplingInputTripleId (j : Fin 90) : Fin 30 :=
  ⟨(triplingBlockOf j).val * 10 + (triplingLocalTriple (triplingLocalOf j)).val, by omega⟩

theorem triplingInputTripleId_def (j : Fin 90) :
    triplingInputTripleId j =
      ⟨(triplingBlockOf j).val * 10 + (triplingLocalTriple (triplingLocalOf j)).val, by omega⟩ := by
  unfold triplingInputTripleId; rfl

/-- Global matched output triple index `0..29` in `Fin 30` for `i ∈ Fin 90`: shifts the block
cyclically (`E₁ → E₂`, `E₂ → E₃`, `E₃ → E₁`) so output block `b` matches input block
`(b + 2) mod 3`. -/
def triplingOutputTripleId (i : Fin 90) : Fin 30 :=
  ⟨(((triplingBlockOf i).val + 2) % 3) * 10 + (triplingOutputTriple (triplingLocalOf i)).val,
    by omega⟩

theorem triplingOutputTripleId_def (i : Fin 90) :
    triplingOutputTripleId i =
      ⟨(((triplingBlockOf i).val + 2) % 3) * 10 + (triplingOutputTriple (triplingLocalOf i)).val,
        by omega⟩ := by
  unfold triplingOutputTripleId; rfl

/-- Unperturbed $90 \times 90$ count matrix `N` from Example 21 and Figure 2 (`P_d_0_tripling.eps`):
`N_{ij} = 30` whenever `triplingOutputTripleId i = triplingInputTripleId j`, and `0` otherwise. -/
def triplingCountMatrix : Matrix (Fin 90) (Fin 90) ℝ :=
  Matrix.of fun i j ↦ if triplingOutputTripleId i = triplingInputTripleId j then 30 else 0

theorem triplingCountMatrix_def :
    triplingCountMatrix = Matrix.of fun i j ↦
      if triplingOutputTripleId i = triplingInputTripleId j then 30 else 0 := by
  unfold triplingCountMatrix; rfl

theorem triplingCountMatrix_apply (i j : Fin 90) :
    triplingCountMatrix i j =
      if triplingOutputTripleId i = triplingInputTripleId j then 30 else 0 := by
  rw [triplingCountMatrix_def, Matrix.of_apply]

/-- Each of the `30` input triples has exact cardinality `3`. -/
theorem card_filter_triplingInputTripleId (t : Fin 30) :
    (Finset.univ.filter fun j : Fin 90 ↦ triplingInputTripleId j = t).card = 3 := by
  fin_cases t <;> decide

/-- Each of the `30` matched output triples has exact cardinality `3`. -/
theorem card_filter_triplingOutputTripleId (t : Fin 30) :
    (Finset.univ.filter fun i : Fin 90 ↦ triplingOutputTripleId i = t).card = 3 := by
  fin_cases t <;> decide

/-- Every column sum of `triplingCountMatrix` equals `90`. -/
theorem colCount_triplingCountMatrix (j : Fin 90) :
    colCount triplingCountMatrix j = 90 := by
  rw [colCount_def]
  simp only [triplingCountMatrix_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_triplingOutputTripleId]
  norm_num

/-- Every row sum of `triplingCountMatrix` equals `90`. -/
theorem rowCount_triplingCountMatrix (i : Fin 90) :
    rowCount triplingCountMatrix i = 90 := by
  rw [rowCount_def]
  simp only [triplingCountMatrix_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have heq : (Finset.univ.filter fun j : Fin 90 ↦
      triplingOutputTripleId i = triplingInputTripleId j) =
      Finset.univ.filter fun j : Fin 90 ↦
        triplingInputTripleId j = triplingOutputTripleId i :=
    Finset.filter_congr fun _ _ ↦ eq_comm
  rw [heq, card_filter_triplingInputTripleId]
  norm_num

/-- Total sample size of `triplingCountMatrix` is `S = 8100`. -/
theorem sampleSize_triplingCountMatrix : sampleSize triplingCountMatrix = 8100 := by
  rw [sampleSize_def, Finset.sum_comm (f := fun i j ↦ triplingCountMatrix i j)]
  simp only [← colCount_def, colCount_triplingCountMatrix, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  norm_num

/-- `triplingCountMatrix` has strictly positive marginals (`IsPosCountMatrix`). -/
theorem isPosCountMatrix_triplingCountMatrix : IsPosCountMatrix triplingCountMatrix := by
  rw [isPosCountMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [triplingCountMatrix_apply]; split_ifs <;> norm_num
  · rw [rowCount_triplingCountMatrix]; norm_num
  · rw [colCount_triplingCountMatrix]; norm_num

/-- Uniform empirical input distribution `p̂_j = 1 / 90` for Example 21. -/
theorem empInputDist_triplingCountMatrix (j : Fin 90) :
    empInputDist triplingCountMatrix j = 1 / 90 := by
  rw [empInputDist_apply, colCount_triplingCountMatrix, sampleSize_triplingCountMatrix]
  norm_num

/-- Uniform empirical output distribution `q̂_i = 1 / 90` for Example 21. -/
theorem empOutputDist_triplingCountMatrix (i : Fin 90) :
    empOutputDist triplingCountMatrix i = 1 / 90 := by
  rw [empOutputDist_apply, rowCount_triplingCountMatrix, sampleSize_triplingCountMatrix]
  norm_num

/-- Entrywise formula for `P̂_{ij}` in Example 21 (`1 / 3` on matched triples, `0` elsewhere). -/
theorem empTransitionMatrix_triplingCountMatrix_apply (i j : Fin 90) :
    empTransitionMatrix triplingCountMatrix i j =
      if triplingOutputTripleId i = triplingInputTripleId j then 1 / 3 else 0 := by
  rw [empTransitionMatrix_apply, triplingCountMatrix_apply, colCount_triplingCountMatrix]
  split_ifs <;> norm_num

/-- Rescaled transition matrix `P̃` coincides with `P̂` for Example 21 since `p̂ = q̂ = 1 / 90`. -/
theorem rescaledTransitionMatrix_triplingCountMatrix (M : Matrix (Fin 90) (Fin 90) ℝ) :
    rescaledTransitionMatrix (empInputDist triplingCountMatrix)
      (empOutputDist triplingCountMatrix) M = M := by
  have hsqrt : √(1 / 90 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  rw [rescaledTransitionMatrix_apply, empInputDist_triplingCountMatrix j,
    empOutputDist_triplingCountMatrix i, mul_right_comm ((√(1 / 90 : ℝ))⁻¹),
    mul_comm (√(1 / 90 : ℝ))⁻¹, mul_inv_cancel₀ hsqrt, one_mul]

/-- The specific $3$-element input set `{60, 79, 80}` (i.e., `{61, 80, 81}` in $1$-based indexing)
and its partner `{0, 1, 2}` (i.e., `{1, 2, 3}`) from Example 21 form a matched triple (`t = 20`)
with conditional transition probability `1` and equal mass `1 / 30`. -/
theorem tripling_specific_triple_partner :
    let E₀ : Finset (Fin 90) := {⟨60, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩}
    let F₀ : Finset (Fin 90) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
    let N := triplingCountMatrix
    E₀ = Finset.univ.filter (fun j : Fin 90 ↦ triplingInputTripleId j = ⟨20, by decide⟩) ∧
      F₀ = Finset.univ.filter (fun i : Fin 90 ↦ triplingOutputTripleId i = ⟨20, by decide⟩) ∧
      coherentPairCondProb (empInputDist N) (empTransitionMatrix N) E₀ F₀ = 1 ∧
      subsetProb (empInputDist N) E₀ = subsetProb (empOutputDist N) F₀ := by
  dsimp only
  set E₀ : Finset (Fin 90) := {⟨60, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩}
  set F₀ : Finset (Fin 90) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
  set N := triplingCountMatrix
  have hE₀ : E₀ =
      Finset.univ.filter (fun j : Fin 90 ↦ triplingInputTripleId j = ⟨20, by decide⟩) := by
    decide
  have hF₀ : F₀ =
      Finset.univ.filter (fun i : Fin 90 ↦ triplingOutputTripleId i = ⟨20, by decide⟩) := by
    decide
  have hmassE : ∑ j ∈ E₀, empInputDist N j = 1 / 30 := by
    simp only [N, empInputDist_triplingCountMatrix, Finset.sum_const, nsmul_eq_mul]
    rw [hE₀, card_filter_triplingInputTripleId]
    norm_num
  have hmassF : ∑ i ∈ F₀, empOutputDist N i = 1 / 30 := by
    simp only [N, empOutputDist_triplingCountMatrix, Finset.sum_const, nsmul_eq_mul]
    rw [hF₀, card_filter_triplingOutputTripleId]
    norm_num
  have hcond : coherentPairCondProb (empInputDist N) (empTransitionMatrix N) E₀ F₀ = 1 := by
    rw [coherentPairCondProb_def, hmassE]
    have hnum : ∑ i ∈ F₀, ∑ j ∈ E₀, empTransitionMatrix N i j * empInputDist N j = 1 / 30 := by
      have hterm : ∀ i ∈ F₀, ∀ j ∈ E₀,
          empTransitionMatrix N i j * empInputDist N j = 1 / 270 := by
        intro i hi j hj
        rw [hF₀, Finset.mem_filter] at hi
        rw [hE₀, Finset.mem_filter] at hj
        rw [empTransitionMatrix_triplingCountMatrix_apply, empInputDist_triplingCountMatrix,
          ite_eq_left_iff.mpr fun hne ↦ absurd (hi.2.trans hj.2.symm) hne]
        norm_num
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
      simp only [Finset.sum_const, nsmul_eq_mul, hE₀, hF₀, card_filter_triplingInputTripleId,
        card_filter_triplingOutputTripleId]
      norm_num
    rw [hnum]
    norm_num
  exact ⟨hE₀, hF₀, hcond, by rw [subsetProb_def, subsetProb_def, hmassE, hmassF]⟩

/-- For any nonempty subset `S ⊆ Fin 30` of the $30$ triples in Example 21, the union of input
triples `E(S)` and matched output triples `F(S)` forms a perfectly coherent pair with
`ℙ[Y ∈ F(S) | X ∈ E(S)] = 1` and `ℙ[X ∈ E(S)] = ℙ[Y ∈ F(S)] = |S| / 30`. -/
theorem tripling_union_of_triples_coherent {S : Finset (Fin 30)} (hS : S.Nonempty) :
    let E : Finset (Fin 90) := Finset.univ.filter fun j ↦ triplingInputTripleId j ∈ S
    let F : Finset (Fin 90) := Finset.univ.filter fun i ↦ triplingOutputTripleId i ∈ S
    let N := triplingCountMatrix
    coherentPairCondProb (empInputDist N) (empTransitionMatrix N) E F = 1 ∧
      subsetProb (empInputDist N) E = (S.card : ℝ) / 30 ∧
      subsetProb (empOutputDist N) F = (S.card : ℝ) / 30 := by
  dsimp only
  set E : Finset (Fin 90) := Finset.univ.filter fun j ↦ triplingInputTripleId j ∈ S
  set F : Finset (Fin 90) := Finset.univ.filter fun i ↦ triplingOutputTripleId i ∈ S
  set N := triplingCountMatrix
  have hcardE : E.card = 3 * S.card := by
    have hbi : E = S.biUnion fun t ↦ Finset.univ.filter fun j : Fin 90 ↦
        triplingInputTripleId j = t := by
      ext j; simp [E, eq_comm]
    rw [hbi, Finset.card_biUnion]
    · simp [card_filter_triplingInputTripleId, Finset.sum_const, mul_comm]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hcardF : F.card = 3 * S.card := by
    have hbi : F = S.biUnion fun t ↦ Finset.univ.filter fun i : Fin 90 ↦
        triplingOutputTripleId i = t := by
      ext i; simp [F, eq_comm]
    rw [hbi, Finset.card_biUnion]
    · simp [card_filter_triplingOutputTripleId, Finset.sum_const, mul_comm]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmassE : subsetProb (empInputDist N) E = (S.card : ℝ) / 30 := by
    rw [subsetProb_def]
    simp only [N, empInputDist_triplingCountMatrix, Finset.sum_const, hcardE, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hmassF : subsetProb (empOutputDist N) F = (S.card : ℝ) / 30 := by
    rw [subsetProb_def]
    simp only [N, empOutputDist_triplingCountMatrix, Finset.sum_const, hcardF, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hcond : coherentPairCondProb (empInputDist N) (empTransitionMatrix N) E F = 1 := by
    rw [coherentPairCondProb_def]
    have hnum : ∑ i ∈ F, ∑ j ∈ E, empTransitionMatrix N i j * empInputDist N j =
        (S.card : ℝ) / 30 := by
      rw [Finset.sum_comm]
      have hcol : ∀ j ∈ E, ∑ i ∈ F, empTransitionMatrix N i j * empInputDist N j = 1 / 90 := by
        intro j hj
        have htS : triplingInputTripleId j ∈ S := (Finset.mem_filter.mp hj).2
        have hflt : F.filter (fun i ↦ triplingOutputTripleId i = triplingInputTripleId j) =
            Finset.univ.filter (fun i ↦ triplingOutputTripleId i = triplingInputTripleId j) := by
          ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ htS, h⟩⟩
        simp only [N, empTransitionMatrix_triplingCountMatrix_apply,
          empInputDist_triplingCountMatrix, ite_mul, zero_mul, ← Finset.sum_filter, hflt,
          Finset.sum_const, nsmul_eq_mul, card_filter_triplingOutputTripleId]
        norm_num
      rw [Finset.sum_congr rfl hcol, Finset.sum_const, hcardE, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    rw [hnum, ← subsetProb_def, hmassE]
    have hpos : (0 : ℝ) < (S.card : ℝ) / 30 :=
      div_pos (Nat.cast_pos.mpr hS.card_pos) (by norm_num)
    exact div_self hpos.ne'
  exact ⟨hcond, hmassE, hmassF⟩

/-- Any $3$-partition `(T₀, T₁, T₂)` of the $30$ triples yields a nontrivial partition `(E_k, F_k)`
of the $90$ states with maximal degree of coherence `C₃(p̂, P̂) = 3` (Remark 22). -/
theorem degreeOfCoherence_triplingCountMatrix_eq_three_of_triplePartition
    (T : Fin 3 → Finset (Fin 30)) (hT : IsNontrivialPartition T) :
    let N := triplingCountMatrix
    let E : Fin 3 → Finset (Fin 90) := fun k ↦
      Finset.univ.filter fun j ↦ triplingInputTripleId j ∈ T k
    let F : Fin 3 → Finset (Fin 90) := fun k ↦
      Finset.univ.filter fun i ↦ triplingOutputTripleId i ∈ T k
    IsNontrivialPartition E ∧ IsNontrivialPartition F ∧
      coherentPartitionObjective (empInputDist N) (empTransitionMatrix N) E F = 3 ∧
      degreeOfCoherence 3 (empInputDist N) (empTransitionMatrix N) = 3 := by
  dsimp only
  set N := triplingCountMatrix
  set E : Fin 3 → Finset (Fin 90) := fun k ↦
    Finset.univ.filter fun j ↦ triplingInputTripleId j ∈ T k
  set F : Fin 3 → Finset (Fin 90) := fun k ↦
    Finset.univ.filter fun i ↦ triplingOutputTripleId i ∈ T k
  rcases isNontrivialPartition_iff.mp hT with ⟨hT_ne, hT_disj, hT_cov⟩
  have hE : IsNontrivialPartition E := by
    rw [isNontrivialPartition_iff]
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hT_ne k
      have hnon : (Finset.univ.filter fun j : Fin 90 ↦ triplingInputTripleId j = t).Nonempty :=
        Finset.card_pos.mp (by rw [card_filter_triplingInputTripleId]; decide)
      obtain ⟨j, hj⟩ := hnon
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2 ▸ ht⟩⟩
    · exact Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
        Finset.disjoint_left.mp (hT_disj hne) h1 h2
    · ext j
      simp only [E, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      have hjT : triplingInputTripleId j ∈ Finset.univ.biUnion T := hT_cov ▸ Finset.mem_univ _
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hjT
      exact iff_true_intro ⟨k, hk⟩
  have hF : IsNontrivialPartition F := by
    rw [isNontrivialPartition_iff]
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hT_ne k
      have hnon : (Finset.univ.filter fun i : Fin 90 ↦ triplingOutputTripleId i = t).Nonempty :=
        Finset.card_pos.mp (by rw [card_filter_triplingOutputTripleId]; decide)
      obtain ⟨i, hi⟩ := hnon
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2 ▸ ht⟩⟩
    · exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
        Finset.disjoint_left.mp (hT_disj hne) h1 h2
    · ext i
      simp only [F, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      have hiT : triplingOutputTripleId i ∈ Finset.univ.biUnion T := hT_cov ▸ Finset.mem_univ _
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hiT
      exact iff_true_intro ⟨k, hk⟩
  have hobj : coherentPartitionObjective (empInputDist N) (empTransitionMatrix N) E F = 3 := by
    rw [coherentPartitionObjective_def]
    have h1 : ∀ k : Fin 3,
        coherentPairCondProb (empInputDist N) (empTransitionMatrix N) (E k) (F k) = 1 :=
      fun k ↦ (tripling_union_of_triples_coherent (hT_ne k)).1
    simp [h1]
  have hC3 : degreeOfCoherence 3 (empInputDist N) (empTransitionMatrix N) = 3 := by
    have hN := isPosCountMatrix_triplingCountMatrix
    change degreeOfCoherence 3 (empInputDist triplingCountMatrix)
        (empTransitionMatrix triplingCountMatrix) = ((3 : ℕ) : ℝ)
    rw [degreeOfCoherence_eq_iff_exists_block_partitions (by decide)
      hN.isPosProbDist_empInputDist hN.isLeftStochastic_empTransitionMatrix
      (fun i ↦ by
        rw [hN.empTransitionMatrix_mulVec_empInputDist]
        exact hN.isPosProbDist_empOutputDist.pos i)]
    refine ⟨E, F, hE, hF, fun i j hij ↦ ?_, hobj⟩
    rw [empTransitionMatrix_triplingCountMatrix_apply] at hij
    split_ifs at hij with heq
    · have hjT : triplingInputTripleId j ∈ Finset.univ.biUnion T := hT_cov ▸ Finset.mem_univ _
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hjT
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ hk⟩⟩
    · norm_num at hij
  exact ⟨hE, hF, hobj, hC3⟩

/-- Remark 22 comparison: both the equal-size `30 / 30 / 30` DBMR partition (`T₀ = {0..9}`,
`T₁ = {10..19}`, `T₂ = {20..29}`, corresponding to `E₁ = {0..29}`, `E₂ = {30..59}`,
`E₃ = {60..89}` and output partners `(E₂, E₃, E₁)`) and the unbalanced `84 / 3 / 3` partition
(`28` triples vs `1` triple vs `1` triple) form valid coherent partitions achieving maximal
coherence `3`. -/
theorem remark22_balanced_vs_unbalanced_partitions :
    let N := triplingCountMatrix
    let E_bal : Fin 3 → Finset (Fin 90) := fun k ↦
      Finset.univ.filter fun j ↦ triplingBlockOf j = k
    let F_bal : Fin 3 → Finset (Fin 90) := fun k ↦
      Finset.univ.filter fun i ↦ triplingBlockOf i = ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    let T_unbal : Fin 3 → Finset (Fin 30) := fun k ↦
      if k = 0 then Finset.univ.filter fun t : Fin 30 ↦ t.val < 28
      else if k = 1 then {⟨28, by decide⟩} else {⟨29, by decide⟩}
    let E_unbal : Fin 3 → Finset (Fin 90) := fun k ↦
      Finset.univ.filter fun j ↦ triplingInputTripleId j ∈ T_unbal k
    (∀ k : Fin 3, (E_bal k).card = 30 ∧ (F_bal k).card = 30) ∧
      coherentPartitionObjective (empInputDist N) (empTransitionMatrix N) E_bal F_bal = 3 ∧
      (E_unbal 0).card = 84 ∧ (E_unbal 1).card = 3 ∧ (E_unbal 2).card = 3 ∧
      IsNontrivialPartition E_unbal := by
  dsimp only
  set N := triplingCountMatrix
  set T_bal : Fin 3 → Finset (Fin 30) := fun k ↦
    Finset.univ.filter fun t : Fin 30 ↦ t.val / 10 = k.val
  have hT_bal : IsNontrivialPartition T_bal :=
    isNontrivialPartition_iff.mpr ⟨fun k ↦ by fin_cases k <;> decide,
      fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide,
      by decide⟩
  have hE_bal_eq : (fun k : Fin 3 ↦ Finset.univ.filter fun j : Fin 90 ↦ triplingBlockOf j = k) =
      fun k ↦ Finset.univ.filter fun j ↦ triplingInputTripleId j ∈ T_bal k := by
    ext k j
    simp only [T_bal, Finset.mem_filter, Finset.mem_univ, true_and, triplingInputTripleId_def,
      triplingBlockOf_def, Fin.ext_iff]
    omega
  have hF_bal_eq : (fun k : Fin 3 ↦ Finset.univ.filter fun i : Fin 90 ↦
        triplingBlockOf i = ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) =
      fun k ↦ Finset.univ.filter fun i ↦ triplingOutputTripleId i ∈ T_bal k := by
    ext k i
    simp only [T_bal, Finset.mem_filter, Finset.mem_univ, true_and, triplingOutputTripleId_def,
      triplingBlockOf_def, Fin.ext_iff]
    omega
  have hbal_res := degreeOfCoherence_triplingCountMatrix_eq_three_of_triplePartition T_bal hT_bal
  have hbal_cards : ∀ k : Fin 3,
      (Finset.univ.filter fun j : Fin 90 ↦ triplingBlockOf j = k).card = 30 ∧
      (Finset.univ.filter fun i : Fin 90 ↦
        triplingBlockOf i = ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩).card = 30 := by
    intro k; fin_cases k <;> decide
  set T_unbal : Fin 3 → Finset (Fin 30) := fun k ↦
    if k = 0 then Finset.univ.filter fun t : Fin 30 ↦ t.val < 28
    else if k = 1 then {⟨28, by decide⟩} else {⟨29, by decide⟩}
  have hT_unbal : IsNontrivialPartition T_unbal :=
    isNontrivialPartition_iff.mpr ⟨fun k ↦ by fin_cases k <;> decide,
      fun k₁ k₂ hne ↦ by fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide,
      by decide⟩
  have hunbal_res :=
    degreeOfCoherence_triplingCountMatrix_eq_three_of_triplePartition T_unbal hT_unbal
  have hunbal_cards :
      (Finset.univ.filter fun j : Fin 90 ↦ triplingInputTripleId j ∈ T_unbal 0).card = 84 ∧
      (Finset.univ.filter fun j : Fin 90 ↦ triplingInputTripleId j ∈ T_unbal 1).card = 3 ∧
      (Finset.univ.filter fun j : Fin 90 ↦ triplingInputTripleId j ∈ T_unbal 2).card = 3 := by
    decide
  refine ⟨hbal_cards, ?_, hunbal_cards.1, hunbal_cards.2.1, hunbal_cards.2.2, hunbal_res.1⟩
  rw [hE_bal_eq, hF_bal_eq]
  exact hbal_res.2.2.1

/-- Default hard affiliation matrix `default-Γ ∈ {0, 1}^{3 × 90}` for Example 21. -/
def triplingDefaultGamma : Matrix (Fin 3) (Fin 90) ℝ :=
  affiliationOfAssignment triplingBlockOf

theorem triplingDefaultGamma_def :
    triplingDefaultGamma = affiliationOfAssignment triplingBlockOf := by
  unfold triplingDefaultGamma; rfl

theorem isHardAffiliation_triplingDefaultGamma :
    IsHardAffiliation triplingDefaultGamma := by
  rw [triplingDefaultGamma_def]
  exact isHardAffiliation_affiliationOfAssignment triplingBlockOf

private theorem card_triplingBlockOf (k : Fin 3) :
    (Finset.univ.filter fun j : Fin 90 ↦ k = triplingBlockOf j).card = 30 := by
  fin_cases k <;> decide

private theorem card_triplingOutputBlock (k : Fin 3) :
    (Finset.univ.filter fun i : Fin 90 ↦
      (((triplingBlockOf i).val + 2) % 3) = k.val).card = 30 := by
  fin_cases k <;> decide

/-- Exact DBMR factor `λ = dbmrLambda N default-Γ` for Example 21: `1 / 30` on the cyclic partner
block `((triplingBlockOf i + 2) % 3) = k`, and `0` elsewhere. -/
theorem dbmrLambda_triplingDefaultGamma_apply (i : Fin 90) (k : Fin 3) :
    dbmrLambda triplingCountMatrix triplingDefaultGamma i k =
      if ((triplingBlockOf i).val + 2) % 3 = k.val then 1 / 30 else 0 := by
  rw [dbmrLambda_apply]
  have hden : ∑ i' : Fin 90, ∑ j' : Fin 90,
      triplingDefaultGamma k j' * triplingCountMatrix i' j' = 2700 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp only [triplingDefaultGamma_def, affiliationOfAssignment_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    have hcon : ∀ x : Fin 90, ∑ i' : Fin 90, triplingCountMatrix i' x = 90 := fun x ↦ by
      simpa only [← colCount_def] using colCount_triplingCountMatrix x
    rw [Finset.sum_congr rfl fun x _ ↦ hcon x, Finset.sum_const, card_triplingBlockOf,
      nsmul_eq_mul]
    norm_num
  have hnum : ∑ j' : Fin 90, triplingDefaultGamma k j' * triplingCountMatrix i j' =
      if ((triplingBlockOf i).val + 2) % 3 = k.val then 90 else 0 := by
    simp only [triplingDefaultGamma_def, affiliationOfAssignment_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter, triplingCountMatrix_apply, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ.filter fun j' : Fin 90 ↦ k = triplingBlockOf j').filter
        (fun j' ↦ triplingOutputTripleId i = triplingInputTripleId j') =
        if ((triplingBlockOf i).val + 2) % 3 = k.val then
          Finset.univ.filter (fun j' ↦ triplingInputTripleId j' = triplingOutputTripleId i)
        else ∅ := by
      split_ifs with hbk
      · ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, heq⟩; exact heq.symm
        · intro heq
          refine ⟨?_, heq.symm⟩
          have hdiv := congrArg (fun t : Fin 30 ↦ t.val / 10) heq
          simp only [triplingInputTripleId_def, triplingOutputTripleId_def] at hdiv
          have hb1 : ((triplingBlockOf j').val * 10 +
              (triplingLocalTriple (triplingLocalOf j')).val) / 10 =
              (triplingBlockOf j').val := by omega
          have hb2 : ((((triplingBlockOf i).val + 2) % 3) * 10 +
              (triplingOutputTriple (triplingLocalOf i)).val) / 10 =
              ((triplingBlockOf i).val + 2) % 3 := by omega
          rw [hb1, hb2] at hdiv
          ext; exact (hbk.symm.trans hdiv.symm)
      · rw [Finset.filter_eq_empty_iff]
        intro j' hj' heq
        have hdiv := congrArg (fun t : Fin 30 ↦ t.val / 10) heq
        simp only [triplingInputTripleId_def, triplingOutputTripleId_def] at hdiv
        have hb1 : ((triplingBlockOf j').val * 10 +
            (triplingLocalTriple (triplingLocalOf j')).val) / 10 =
            (triplingBlockOf j').val := by omega
        have hb2 : ((((triplingBlockOf i).val + 2) % 3) * 10 +
            (triplingOutputTriple (triplingLocalOf i)).val) / 10 =
            ((triplingBlockOf i).val + 2) % 3 := by omega
        rw [hb1, hb2] at hdiv
        have hkeq := congrArg Fin.val (Finset.mem_filter.mp hj').2
        exact hbk (hdiv.trans hkeq.symm)
    rw [hflt]
    split_ifs
    · rw [card_filter_triplingInputTripleId]; norm_num
    · simp
  rw [hnum, hden]
  split_ifs <;> norm_num

/-- Entrywise formula for `Λ_{ij} = (dbmrLambda N default-Γ * default-Γ)_{ij}` in Example 21. -/
theorem dbmrLambda_mul_triplingDefaultGamma_apply (i j : Fin 90) :
    (dbmrLambda triplingCountMatrix triplingDefaultGamma * triplingDefaultGamma) i j =
      if ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val then 1 / 30 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (triplingBlockOf j)]
  · rw [dbmrLambda_triplingDefaultGamma_apply, triplingDefaultGamma_def,
      affiliationOfAssignment_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  · intro k _ hkj
    rw [triplingDefaultGamma_def, affiliationOfAssignment_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero]
  · simp

/-- Table 2 ($\varepsilon = 0$) unperturbed exact values for Example 21:
- `‖P̃ - Λ̃‖_F^2 = 27`,
- `κ_q^(1) = 1 / 30` and `κ^post = 1 / 30`,
- reference log-likelihood `ℓ̂(P̂, Id_90) = 8100 * log(1 / 3)`,
- default-partition log-likelihood `ℓ̂(default-Γ) = 8100 * log(1 / 30)`,
- right-hand side of Theorem 17 `(κ^post * S)⁻¹ * (ℓ̂(P̂, Id_90) - ℓ̂(default-Γ)) = 30 * log 10`
  (with `27 ≤ 30 * log 10`, matching Table 2's numerical values `27.000`, `0.0333^(1)`,
  `-0.0890 · 10^5`, `-0.2755 · 10^5`, `69.0776`). -/
theorem table2_unperturbed_triplingCountMatrix :
    let N := triplingCountMatrix
    let p := empInputDist N
    let q := empOutputDist N
    let P := empTransitionMatrix N
    let Γ := triplingDefaultGamma
    let lam := dbmrLambda N Γ
    let Λ := lam * Γ
    ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2 = 27 ∧
      kappaPostOne q P Λ = 1 / 30 ∧
      kappaPost q P Λ = 1 / 30 ∧
      dbmrObjectiveReal N P 1 = 8100 * Real.log (1 / 3) ∧
      dbmrObjectiveReal N lam Γ = 8100 * Real.log (1 / 30) ∧
      (kappaPost q P Λ * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N P 1 - dbmrObjectiveReal N lam Γ) = 30 * Real.log 10 := by
  dsimp only
  set N := triplingCountMatrix
  set p := empInputDist N
  set q := empOutputDist N
  set P := empTransitionMatrix N
  set Γ := triplingDefaultGamma
  set lam := dbmrLambda N Γ
  set Λ := lam * Γ
  have hN : IsPosCountMatrix N := isPosCountMatrix_triplingCountMatrix
  have hΓ : IsHardAffiliation Γ := isHardAffiliation_triplingDefaultGamma
  have himp : ∀ i j : Fin 90,
      triplingOutputTripleId i = triplingInputTripleId j →
      ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val := by
    intro i j heq
    have hdiv := congrArg (fun t : Fin 30 ↦ t.val / 10) heq
    simp only [triplingOutputTripleId_def, triplingInputTripleId_def] at hdiv
    have h1 : ((((triplingBlockOf i).val + 2) % 3) * 10 +
        (triplingOutputTriple (triplingLocalOf i)).val) / 10 =
        ((triplingBlockOf i).val + 2) % 3 := by omega
    have h2 : ((triplingBlockOf j).val * 10 +
        (triplingLocalTriple (triplingLocalOf j)).val) / 10 =
        (triplingBlockOf j).val := by omega
    omega
  have hcard3 : ∀ i : Fin 90,
      (Finset.univ.filter fun j : Fin 90 ↦
        triplingOutputTripleId i = triplingInputTripleId j).card = 3 := by
    intro i
    have heq : (Finset.univ.filter fun j : Fin 90 ↦
        triplingOutputTripleId i = triplingInputTripleId j) =
        Finset.univ.filter fun j : Fin 90 ↦
          triplingInputTripleId j = triplingOutputTripleId i :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    rw [heq]; exact card_filter_triplingInputTripleId (triplingOutputTripleId i)
  have hfrob : ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2 = 27 := by
    have hsub_mat : rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ =
        rescaledTransitionMatrix p q (P - Λ) := by
      ext i j
      simp only [Matrix.sub_apply, rescaledTransitionMatrix_apply]
      ring
    rw [hsub_mat, rescaledTransitionMatrix_triplingCountMatrix, frobenius_norm_sq_eq_sum]
    have hentry : ∀ i j : Fin 90, (P - Λ) i j ^ 2 =
        if triplingOutputTripleId i = triplingInputTripleId j then (9 / 100 : ℝ)
        else if ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val then 1 / 900
        else 0 := by
      intro i j
      rw [Matrix.sub_apply]
      dsimp only [P, Λ, lam, Γ, N]
      rw [empTransitionMatrix_triplingCountMatrix_apply, dbmrLambda_mul_triplingDefaultGamma_apply]
      split_ifs with h1 h2
      · norm_num
      · exact absurd (himp i j h1) h2
      · norm_num
      · norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j]
    simp only [Finset.sum_ite]
    have hS1 : ∑ i : Fin 90, ∑ _j ∈ Finset.univ.filter
        (fun j : Fin 90 ↦ triplingOutputTripleId i = triplingInputTripleId j), (9 / 100 : ℝ) =
        243 / 10 := by
      simp only [Finset.sum_const, hcard3, nsmul_eq_mul, Finset.card_fin]
      norm_num
    have hS2 : ∑ i : Fin 90, ∑ _j ∈ (Finset.univ.filter
        (fun j : Fin 90 ↦ ¬ triplingOutputTripleId i = triplingInputTripleId j)).filter
        (fun j : Fin 90 ↦ ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val),
        (1 / 900 : ℝ) = 27 / 10 := by
      have hcard : ∀ i : Fin 90, ((Finset.univ.filter
          (fun j : Fin 90 ↦ ¬ triplingOutputTripleId i = triplingInputTripleId j)).filter
          (fun j : Fin 90 ↦
            ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val)).card = 27 := by
        intro i
        have hsub : (Finset.univ.filter fun j : Fin 90 ↦
            triplingOutputTripleId i = triplingInputTripleId j) ⊆
            (Finset.univ.filter fun j : Fin 90 ↦
              ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val) :=
          fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, himp i j (Finset.mem_filter.mp hj).2⟩
        have hflt : ((Finset.univ.filter
            (fun j : Fin 90 ↦ ¬ triplingOutputTripleId i = triplingInputTripleId j)).filter
            (fun j : Fin 90 ↦
              ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val)) =
            (Finset.univ.filter fun j : Fin 90 ↦
              ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val) \
            (Finset.univ.filter fun j : Fin 90 ↦
              triplingOutputTripleId i = triplingInputTripleId j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
        rw [hflt, Finset.card_sdiff_of_subset hsub]
        have hc1 : (Finset.univ.filter fun j : Fin 90 ↦
            ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val).card = 30 := by
          have h1 : (Finset.univ.filter fun j : Fin 90 ↦
                ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val) =
              Finset.univ.filter fun j : Fin 90 ↦
                (⟨((triplingBlockOf i).val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
                  triplingBlockOf j := by
            ext j; simp [Fin.ext_iff]
          rw [h1, card_triplingBlockOf]
        have hc2 := hcard3 i
        omega
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Finset.card_fin]
      norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_const_zero, add_zero]
    rw [hS1, hS2]
    norm_num
  have hcol_qbal : ∀ j : Fin 90, qBalancedness q (P.col j - Λ.col j) = 1 / 15 := by
    intro j
    have hdiff_apply : ∀ i : Fin 90, (P.col j - Λ.col j) i =
        if triplingOutputTripleId i = triplingInputTripleId j then (3 / 10 : ℝ)
        else if ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val then -(1 / 30)
        else 0 := by
      intro i
      dsimp only [P, Λ, lam, Γ, N]
      rw [Pi.sub_apply, Matrix.col_apply, Matrix.col_apply,
        empTransitionMatrix_triplingCountMatrix_apply, dbmrLambda_mul_triplingDefaultGamma_apply]
      split_ifs with h1 h2
      · norm_num
      · exact absurd (himp i j h1) h2
      · norm_num
      · norm_num
    have hne : P.col j - Λ.col j ≠ 0 := fun h0 ↦ by
      have hnon : (Finset.univ.filter fun i : Fin 90 ↦
          triplingOutputTripleId i = triplingInputTripleId j).Nonempty :=
        Finset.card_pos.mp (by rw [card_filter_triplingOutputTripleId]; decide)
      obtain ⟨i₀, hi₀⟩ := hnon
      have hi0 := congr_fun h0 i₀
      rw [hdiff_apply, ite_eq_left_iff.mpr fun hne ↦ absurd (Finset.mem_filter.mp hi₀).2 hne] at hi0
      norm_num at hi0
    rw [qBalancedness_of_ne_zero q hne]
    have hl1 : l1Norm (P.col j - Λ.col j) = 9 / 5 := by
      rw [l1Norm_def]
      have habs : ∀ i : Fin 90, |(P.col j - Λ.col j) i| =
          if triplingOutputTripleId i = triplingInputTripleId j then (3 / 10 : ℝ)
          else if ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val then 1 / 30
          else 0 := by
        intro i; rw [hdiff_apply]
        split_ifs <;> norm_num
      simp_rw [habs, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hsub : (Finset.univ.filter fun i : Fin 90 ↦
          triplingOutputTripleId i = triplingInputTripleId j) ⊆
          (Finset.univ.filter fun i : Fin 90 ↦
            ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, himp i j (Finset.mem_filter.mp hi).2⟩
      have hflt : ((Finset.univ.filter
          (fun i : Fin 90 ↦ ¬ triplingOutputTripleId i = triplingInputTripleId j)).filter
          (fun i : Fin 90 ↦
            ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val)) =
          (Finset.univ.filter fun i : Fin 90 ↦
            ((triplingBlockOf i).val + 2) % 3 = (triplingBlockOf j).val) \
          (Finset.univ.filter fun i : Fin 90 ↦
            triplingOutputTripleId i = triplingInputTripleId j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
      rw [hflt, Finset.sum_const, Finset.sum_const, card_filter_triplingOutputTripleId,
        Finset.card_sdiff_of_subset hsub, card_filter_triplingOutputTripleId,
        card_triplingOutputBlock (triplingBlockOf j)]
      norm_num
    have hqlinf : qLinfNorm q (P.col j - Λ.col j) = 27 := by
      rw [qLinfNorm_def]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · rw [hdiff_apply]
        dsimp only [q, N]
        rw [empOutputDist_triplingCountMatrix]
        split_ifs <;> norm_num
      · have hnon : (Finset.univ.filter fun i : Fin 90 ↦
            triplingOutputTripleId i = triplingInputTripleId j).Nonempty :=
          Finset.card_pos.mp (by rw [card_filter_triplingOutputTripleId]; decide)
        obtain ⟨i₀, hi₀⟩ := hnon
        refine le_trans ?_ (Finset.le_sup' (fun i ↦ |(P.col j - Λ.col j) i| / q i)
          (Finset.mem_univ i₀))
        rw [hdiff_apply, ite_eq_left_iff.mpr fun hne ↦ absurd (Finset.mem_filter.mp hi₀).2 hne]
        dsimp only [q, N]
        rw [empOutputDist_triplingCountMatrix]
        norm_num
    rw [hl1, hqlinf]
    norm_num
  have hκ1 : kappaPostOne q P Λ = 1 / 30 := by
    rw [kappaPostOne_def]
    simp_rw [hcol_qbal, Finset.inf'_const]
    norm_num
  have hκ2 : kappaPostTwoEReal q P Λ = ⊥ := by
    rw [kappaPostTwoEReal_def]
    refine le_bot_iff.mp ((Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin 90))).trans ?_)
    have hα_top : pinskerAlpha (P.col ⟨0, by decide⟩) (Λ.col ⟨0, by decide⟩) = ⊤ := by
      refine pinskerAlpha_eq_top_of_zero_lt ⟨⟨33, by decide⟩, ?_, ?_⟩
      · dsimp only [Matrix.col_apply, P, N]
        rw [empTransitionMatrix_triplingCountMatrix_apply, ite_eq_right_iff.mpr (by decide)]
      · dsimp only [Matrix.col_apply, Λ, lam, Γ, N]
        rw [dbmrLambda_mul_triplingDefaultGamma_apply, ite_eq_left_iff.mpr (by decide)]
        norm_num
    rw [hα_top]
    simp
  have hκ : kappaPost q P Λ = 1 / 30 := by
    rw [kappaPost_def, hκ1, hκ2, EReal.toReal_bot]
    norm_num
  have hobj_P : dbmrObjectiveReal N P 1 = 8100 * Real.log (1 / 3) := by
    rw [dbmrObjectiveReal_empTransitionMatrix_one, restrictedLogLikelihoodReal_def]
    have hterm : ∀ i j : Fin 90,
        (if N i j = 0 then (0 : ℝ) else N i j * Real.log (P i j)) =
          if triplingOutputTripleId i = triplingInputTripleId j then
            30 * Real.log (1 / 3) else 0 := by
      intro i j
      dsimp only [N, P]
      by_cases h1 : triplingOutputTripleId i = triplingInputTripleId j
      · simp only [triplingCountMatrix_apply, empTransitionMatrix_triplingCountMatrix_apply, h1,
          ↓reduceIte]
        norm_num
      · simp only [triplingCountMatrix_apply, h1, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard3,
      nsmul_eq_mul, Finset.card_fin]
    ring
  have hobj_lam : dbmrObjectiveReal N lam Γ = 8100 * Real.log (1 / 30) := by
    rw [dbmrObjectiveReal_eq_logLikelihoodReal_of_isHardAffiliation N lam hΓ, logLikelihoodReal_def,
      restrictedLogLikelihoodReal_def]
    have hterm : ∀ i j : Fin 90,
        (if N i j = 0 then (0 : ℝ) else N i j * Real.log (Λ i j)) =
          if triplingOutputTripleId i = triplingInputTripleId j then
            30 * Real.log (1 / 30) else 0 := by
      intro i j
      dsimp only [N, Λ, lam, Γ]
      by_cases h1 : triplingOutputTripleId i = triplingInputTripleId j
      · have h2 := himp i j h1
        simp only [triplingCountMatrix_apply, dbmrLambda_mul_triplingDefaultGamma_apply, h1, h2,
          ↓reduceIte]
        norm_num
      · simp only [triplingCountMatrix_apply, h1, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard3,
      nsmul_eq_mul, Finset.card_fin]
    ring
  have hrhs : (kappaPost q P Λ * sampleSize N)⁻¹ *
      (dbmrObjectiveReal N P 1 - dbmrObjectiveReal N lam Γ) = 30 * Real.log 10 := by
    rw [hκ, sampleSize_triplingCountMatrix, hobj_P, hobj_lam]
    have hlog : Real.log (1 / 3 : ℝ) - Real.log (1 / 30 : ℝ) = Real.log 10 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [show 8100 * Real.log (1 / 3 : ℝ) - 8100 * Real.log (1 / 30 : ℝ) =
        8100 * (Real.log (1 / 3 : ℝ) - Real.log (1 / 30 : ℝ)) by ring, hlog]
    ring
  exact ⟨hfrob, hκ1, hκ, hobj_P, hobj_lam, hrhs⟩

end Example21TriplingMap

end Papers.arxiv_2308_07663

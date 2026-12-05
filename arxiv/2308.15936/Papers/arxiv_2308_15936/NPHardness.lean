module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2308_15936.NPHardnessGadgets
public import Papers.arxiv_2308_15936.NPHardnessPolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_15936.ThreeDM2Reduction

/-!
# Proposition 1 (`prop:np2`): `JWDS` is `NP`-Hard

This module completes the formalization of Proposition 1 (`prop:np2`, `main.tex:727-801`) of
Chamalee Wickrama Arachchi and Nikolaj Tatti, *"Jaccard-constrained dense subgraph discovery"*
(`arXiv:2308.15936`):

- `threeDM2ToJWDS_mem_iff`: exact equivalence `inst ∈ ThreeDM2 ↔ threeDM2ToJWDS inst ∈ JWDS`.
- `computableInPolyTime_threeDM2ToJWDS` and `polyTimeReducible_ThreeDM2_JWDS`: polynomial-time
  many-one reduction from `ThreeDM2` to `JWDS`.
- `jwds_npHard : Cslib.Complexity.NPHard encJWDSInstance JWDS` under standard Lean axioms.
- `eq_cond_literal_counterexample`: concrete refutation on `k4Dual 1` of the literal printed `T₃`
  in Eq. (1) (`main.tex:751-752`) and its `/5`-scaled variant, verifying the repaired sharp
  threshold `T₃* = (3/5) λ C(2r, 2) + (6/5) λ p + (2/5) λ r`.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Complexity
open Cslib.Probability
open NPHardnessGadgets

/-! ### Normalization and Multiplicity Analysis (`main.tex:758-799`) -/

/-- Every subgraph sequence `S` on `threeDM2ToJWDSNonempty inst` is dominated by a canonical
sequence with `Q_j = Z` and `S_k = {z₁, z₂, z₃, chosen k}` (`chosen k ∈ allowedLeaves hwf k`). -/
private theorem exists_canonical_ge {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems)
    (S : Fin (threeDM2ToJWDSNonempty inst).snapshots.length →
      Finset (Fin (jwdsReductionNumVerts inst))) :
    ∃ chosen : Fin (2 * inst.numItems) → Fin (jwdsReductionNumVerts inst),
      (∀ k, chosen k ∈ allowedLeaves hwf k) ∧
      jwdsScoreRat (threeDM2ToJWDSNonempty inst).snapshotGraph S (jwdsReductionLam inst) ≤
        jwdsReductionT1 inst + jwdsReductionT2 inst +
          jwdsReductionLam inst * ((3 / 5 : ℚ) * (((2 * inst.numItems).choose 2 : ℕ) : ℚ) +
            (2 / 5 : ℚ) * ∑ x : Fin (jwdsReductionNumVerts inst),
              (((Finset.univ.filter fun k : Fin (2 * inst.numItems) => chosen k = x).card.choose 2 :
                ℕ) : ℚ)) := by
  have hb := wf_bounds hwf hr
  have hn4 : 4 ≤ jwdsReductionNumVerts inst := by omega
  have hlen : 2 * inst.numItems + jwdsReductionNumF inst =
      (threeDM2ToJWDSNonempty inst).snapshots.length :=
    (jwdsReductionSnapshots_length inst).symm
  let n := jwdsReductionNumVerts inst
  let r := inst.numItems
  let q := jwdsReductionNumF inst
  let lam := jwdsReductionLam inst
  let S0 : Fin (2 * r + q) → Finset (Fin n) := fun k => S (Fin.cast hlen k)
  have hscore0 :
      jwdsScoreRat (redSnapGraph inst) S lam =
        jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S0 lam := by
    rw [jwdsScoreRat_eq, jwdsScoreRat_eq, totalDensityRat_cast hlen, jaccardSumRat_cast hlen]
  have hq_pos : 0 < jwdsReductionNumF inst := jwdsReductionNumF_pos hr
  have hq_pos_q : (0 : ℚ) < (jwdsReductionNumF inst : ℚ) := by exact_mod_cast hq_pos
  have hlam_pos : 0 < lam := jwdsReductionLam_pos hr
  have hqlam : (q : ℚ) * lam = 11 / 20 := jwdsReductionNumF_mul_lam hr
  have hn4_ge : (14641 : ℚ) ≤ ((n ^ 4 : ℕ) : ℚ) := by
    have h11 : 11 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hb.2.2 4
    exact_mod_cast le_trans (by norm_num : 14641 ≤ 11 ^ 4) h11
  have h4rlam : 4 * (r : ℚ) * lam ≤ 1 / 1200 := by
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hn4_pos : (0 : ℚ) < ((n ^ 4 : ℕ) : ℚ) := by linarith
    have hq_eq : (q : ℚ) = 2 * (r : ℚ) * ((n ^ 4 : ℕ) : ℚ) := by
      dsimp only [q, r, n]; rw [jwdsReductionNumF_eq_mul]; push_cast; ring
    have hval : 4 * (r : ℚ) * lam = 11 / (10 * ((n ^ 4 : ℕ) : ℚ)) := by
      dsimp only [lam]; rw [jwdsReductionLam_eq_div]
      change 4 * (r : ℚ) * (11 / (20 * (q : ℚ))) = _
      rw [hq_eq]
      field_simp [hr_pos.ne', hn4_pos.ne']
      ring
    rw [hval, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let z3 : Fin n := ⟨3, by omega⟩
  let Z : Finset (Fin n) := {z0, z1, z2, z3}
  -- Step 1: replace all F_j subgraphs with Z
  let S1 : Fin (2 * r + q) → Finset (Fin n) := fun k =>
    if hk : k.val < 2 * r then S0 k else Z
  have hS1_le :
      jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S0 lam ≤
        jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S1 lam := by
    rw [jwdsScoreRat_split _ S0 lam, jwdsScoreRat_split _ S1 lam]
    have hA_eq : (fun k : Fin (2 * r) => S1 (k.castAdd q)) =
        (fun k : Fin (2 * r) => S0 (k.castAdd q)) := by
      funext k; simp [S1]
    have hB_eq : (fun j : Fin q => S1 (j.natAdd (2 * r))) = (fun _ : Fin q => Z) := by
      funext j; simp [S1]
    rw [hA_eq, hB_eq, jaccardSumRat_const]
    have hJJ : jaccardSumRat (fun j : Fin q => S0 (j.natAdd (2 * r))) ≤ (q.choose 2 : ℚ) :=
      jaccardSumRat_le_choose_two _
    have hF_term : ∀ j : Fin q,
        subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (j.natAdd (2 * r))))
            (S0 (j.natAdd (2 * r))) +
          lam * ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) (S0 (j.natAdd (2 * r))) ≤
        subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (j.natAdd (2 * r)))) Z +
          lam * ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) Z := by
      intro j
      by_cases hQZ : S0 (j.natAdd (2 * r)) = Z
      · rw [hQZ]
      · have hadjF := snapshotGraph_adj_F hwf hr j
        have hidx : Fin.cast hlen (j.natAdd (2 * r)) = ⟨2 * r + j.val, by rw [← hlen]; omega⟩ :=
          Fin.ext (by simp [Fin.cast, Fin.natAdd])
        rw [hidx]
        have hZ34 : subgraphDensityRat
            (redSnapGraph inst ⟨2 * r + j.val, by rw [← hlen]; omega⟩) Z = 3 / 4 :=
          subgraphDensityRat_star3_eq hn4 (redSnapGraph inst _) hadjF
        have hQ23 : subgraphDensityRat
            (redSnapGraph inst ⟨2 * r + j.val, by rw [← hlen]; omega⟩)
            (S0 (j.natAdd (2 * r))) ≤ 2 / 3 :=
          subgraphDensityRat_star3_le_of_ne hn4 (redSnapGraph inst _) hadjF hQZ
        have hsum_le : ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) (S0 (j.natAdd (2 * r))) ≤
            (2 * r : ℚ) := by
          calc ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) (S0 (j.natAdd (2 * r)))
              ≤ ∑ _k : Fin (2 * r), (1 : ℚ) :=
                Finset.sum_le_sum fun k _ => jaccard_le_one _ _
            _ = (2 * r : ℚ) := by simp
        have hsum_nn : 0 ≤ ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) Z :=
          Finset.sum_nonneg fun k _ => jaccard_nonneg _ _
        have h1 : lam * ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) (S0 (j.natAdd (2 * r))) ≤
            lam * (2 * r : ℚ) := mul_le_mul_of_nonneg_left hsum_le hlam_pos.le
        have h2 : 0 ≤ lam * ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) Z :=
          mul_nonneg hlam_pos.le hsum_nn
        linarith
    have hsumF := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hF_term j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumF
    have hcomm1 : ∑ j : Fin q, ∑ k : Fin (2 * r),
        jaccard (S0 (k.castAdd q)) (S0 (j.natAdd (2 * r))) =
        ∑ k : Fin (2 * r), ∑ j : Fin q,
          jaccard (S0 (k.castAdd q)) (S0 (j.natAdd (2 * r))) := Finset.sum_comm
    have hcomm2 : ∑ j : Fin q, ∑ k : Fin (2 * r), jaccard (S0 (k.castAdd q)) Z =
        ∑ k : Fin (2 * r), ∑ j : Fin q, jaccard (S0 (k.castAdd q)) Z := Finset.sum_comm
    rw [hcomm1, hcomm2] at hsumF
    have hA' : ∀ k : Fin (2 * r), S1 (k.castAdd q) = S0 (k.castAdd q) := fun k => congrFun hA_eq k
    have hB' : ∀ j : Fin q, S1 (j.natAdd (2 * r)) = Z := fun j => congrFun hB_eq j
    simp_rw [hA', hB', totalDensityRat_eq_sum]
    have hmulJJ : lam * jaccardSumRat (fun j : Fin q => S0 (j.natAdd (2 * r))) ≤
        lam * (q.choose 2 : ℚ) := mul_le_mul_of_nonneg_left hJJ hlam_pos.le
    linarith
  -- Step 2: replace all non-canonical S1 k with {z0, z1, z2, defLeaf k}
  let isCan (k : Fin (2 * r)) (T : Finset (Fin n)) : Prop :=
    ∃ t ∈ allowedLeaves hwf k, T = {z0, z1, z2, t}
  let defLeaf (k : Fin (2 * r)) : Fin n :=
    if hk : k.val < r then ⟨4 + k.val, lt_jwdsReductionNumVerts_w hk⟩
    else ⟨4 + (k.val - r), lt_jwdsReductionNumVerts_w (by omega)⟩
  have hdefLeaf_mem : ∀ k : Fin (2 * r), defLeaf k ∈ allowedLeaves hwf k := by
    intro k; unfold defLeaf allowedLeaves; dsimp only [r]; split_ifs <;> simp
  let chosen : Fin (2 * r) → Fin n := fun k =>
    if h : isCan k (S1 (k.castAdd q)) then Classical.choose h else defLeaf k
  have hchosen_mem : ∀ k, chosen k ∈ allowedLeaves hwf k := by
    intro k; dsimp only [chosen]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hdefLeaf_mem k
  let S2_orig : Fin (threeDM2ToJWDSNonempty inst).snapshots.length → Finset (Fin n) := fun idx =>
    if h : idx.val < 2 * r then {z0, z1, z2, chosen ⟨idx.val, h⟩} else Z
  let S2 : Fin (2 * r + q) → Finset (Fin n) := fun k => S2_orig (Fin.cast hlen k)
  have hscore_with_Z : ∀ T : Fin (2 * r + q) → Finset (Fin n),
      (∀ j : Fin q, T (j.natAdd (2 * r)) = Z) →
      jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) T lam =
        jwdsReductionT1 inst +
          (∑ k : Fin (2 * r),
            (subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q)))
              (T (k.castAdd q)) + (11 / 20 : ℚ) * jaccard (T (k.castAdd q)) Z)) +
          lam * jaccardSumRat (fun k : Fin (2 * r) => T (k.castAdd q)) := by
    intro T hTZ
    rw [jwdsScoreRat_split _ T lam]
    have hTfun : (fun j : Fin q => T (j.natAdd (2 * r))) = fun _ => Z := funext hTZ
    rw [hTfun, jaccardSumRat_const]
    have hdensF : totalDensityRat
          (fun j : Fin q => redSnapGraph inst (Fin.cast hlen (j.natAdd (2 * r)))) (fun _ => Z) =
        (q : ℚ) * (3 / 4) := by
      rw [totalDensityRat_eq_sum]
      have hterm : ∀ j : Fin q,
          subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (j.natAdd (2 * r)))) Z = 3 / 4 := by
        intro j
        have hidx : Fin.cast hlen (j.natAdd (2 * r)) = ⟨2 * r + j.val, by rw [← hlen]; omega⟩ :=
          Fin.ext (by simp [Fin.cast, Fin.natAdd])
        rw [hidx]
        exact subgraphDensityRat_star3_eq hn4 (redSnapGraph inst _) (snapshotGraph_adj_F hwf hr j)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcross : lam * (∑ k : Fin (2 * r), ∑ j : Fin q,
          jaccard (T (k.castAdd q)) (T (j.natAdd (2 * r)))) =
        ∑ k : Fin (2 * r), (11 / 20 : ℚ) * jaccard (T (k.castAdd q)) Z := by
      simp_rw [hTZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc lam * ((q : ℚ) * jaccard (T (k.castAdd q)) Z)
          = ((q : ℚ) * lam) * jaccard (T (k.castAdd q)) Z := by ring
        _ = (11 / 20 : ℚ) * jaccard (T (k.castAdd q)) Z := by rw [hqlam]
    have hT1 : jwdsReductionT1 inst = (q : ℚ) * (3 / 4) + lam * (q.choose 2 : ℚ) :=
      jwdsReductionT1_eq_choose inst
    rw [hdensF, hT1, totalDensityRat_eq_sum, Finset.sum_add_distrib]
    linarith
  have hlocal_canon : ∀ k : Fin (2 * r), ∀ t ∈ allowedLeaves hwf k,
      subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q))) {z0, z1, z2, t} +
        (11 / 20 : ℚ) * jaccard {z0, z1, z2, t} Z = 27 / 25 := by
    intro k t ht
    by_cases hk : k.val < inst.numItems
    · have hidx : Fin.cast hlen (k.castAdd q) = ⟨k.val, by rw [← hlen]; omega⟩ :=
        Fin.ext (by simp [Fin.cast, Fin.castAdd])
      rw [hidx]
      have hadj := snapshotGraph_adj_G hwf hr ⟨k.val, hk⟩
      have ht' : t ∈ ({⟨4 + k.val, lt_jwdsReductionNumVerts_w hk⟩,
          ⟨4 + inst.numItems + (itemSetIndices inst.sets k.val).getD 0 0,
            lt_jwdsReductionNumVerts_v (itemSetIndices_spec hwf hk).1⟩,
          ⟨4 + inst.numItems + (itemSetIndices inst.sets k.val).getD 1 0,
            lt_jwdsReductionNumVerts_v (itemSetIndices_spec hwf hk).2.1⟩} : Finset (Fin n)) := by
        unfold allowedLeaves at ht; simpa [hk] using ht
      exact localVal_star5_eq hn4 (redSnapGraph inst _) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) hadj ht'
    · have hi : k.val - inst.numItems < inst.numItems := by dsimp [r] at k; omega
      have hidx : Fin.cast hlen (k.castAdd q) =
          ⟨inst.numItems + (k.val - inst.numItems), by rw [← hlen]; omega⟩ :=
        Fin.ext (by simp [Fin.cast, Fin.castAdd]; omega)
      rw [hidx]
      have hadj := snapshotGraph_adj_G' hwf hr ⟨k.val - inst.numItems, hi⟩
      have ht' : t ∈ ({⟨4 + (k.val - inst.numItems), lt_jwdsReductionNumVerts_w hi⟩,
          ⟨4 + inst.numItems + inst.sets.length +
              (itemSetIndices inst.sets (k.val - inst.numItems)).getD 0 0,
            lt_jwdsReductionNumVerts_v' (itemSetIndices_spec hwf hi).1⟩,
          ⟨4 + inst.numItems + inst.sets.length +
              (itemSetIndices inst.sets (k.val - inst.numItems)).getD 1 0,
            lt_jwdsReductionNumVerts_v' (itemSetIndices_spec hwf hi).2.1⟩} : Finset (Fin n)) := by
        unfold allowedLeaves at ht; simpa [hk] using ht
      exact localVal_star5_eq hn4 (redSnapGraph inst _) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) hadj ht'
  have hlocal_bad : ∀ k : Fin (2 * r), ∀ T : Finset (Fin n), ¬isCan k T →
      subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q))) T +
        (11 / 20 : ℚ) * jaccard T Z ≤ 259 / 240 := by
    intro k T hnc
    by_cases hk : k.val < inst.numItems
    · have hidx : Fin.cast hlen (k.castAdd q) = ⟨k.val, by rw [← hlen]; omega⟩ :=
        Fin.ext (by simp [Fin.cast, Fin.castAdd])
      rw [hidx]
      have hadj := snapshotGraph_adj_G hwf hr ⟨k.val, hk⟩
      have hnc' : ¬∃ t ∈ ({⟨4 + k.val, lt_jwdsReductionNumVerts_w hk⟩,
          ⟨4 + inst.numItems + (itemSetIndices inst.sets k.val).getD 0 0,
            lt_jwdsReductionNumVerts_v (itemSetIndices_spec hwf hk).1⟩,
          ⟨4 + inst.numItems + (itemSetIndices inst.sets k.val).getD 1 0,
            lt_jwdsReductionNumVerts_v (itemSetIndices_spec hwf hk).2.1⟩} : Finset (Fin n)),
          T = {z0, z1, z2, t} := by
        intro h; apply hnc; rcases h with ⟨t, ht, hT⟩
        exact ⟨t, by unfold allowedLeaves; simpa [hk] using ht, hT⟩
      exact localVal_star5_le_of_not_canonical hn4 (redSnapGraph inst _) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) hadj hnc'
    · have hi : k.val - inst.numItems < inst.numItems := by dsimp [r] at k; omega
      have hidx : Fin.cast hlen (k.castAdd q) =
          ⟨inst.numItems + (k.val - inst.numItems), by rw [← hlen]; omega⟩ :=
        Fin.ext (by simp [Fin.cast, Fin.castAdd]; omega)
      rw [hidx]
      have hadj := snapshotGraph_adj_G' hwf hr ⟨k.val - inst.numItems, hi⟩
      have hnc' : ¬∃ t ∈ ({⟨4 + (k.val - inst.numItems), lt_jwdsReductionNumVerts_w hi⟩,
          ⟨4 + inst.numItems + inst.sets.length +
              (itemSetIndices inst.sets (k.val - inst.numItems)).getD 0 0,
            lt_jwdsReductionNumVerts_v' (itemSetIndices_spec hwf hi).1⟩,
          ⟨4 + inst.numItems + inst.sets.length +
              (itemSetIndices inst.sets (k.val - inst.numItems)).getD 1 0,
            lt_jwdsReductionNumVerts_v' (itemSetIndices_spec hwf hi).2.1⟩} : Finset (Fin n)),
          T = {z0, z1, z2, t} := by
        intro h; apply hnc; rcases h with ⟨t, ht, hT⟩
        exact ⟨t, by unfold allowedLeaves; simpa [hk] using ht, hT⟩
      exact localVal_star5_le_of_not_canonical hn4 (redSnapGraph inst _) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) hadj hnc'
  have hS2_le :
      jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S1 lam ≤
        jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S2 lam := by
    classical
    have hS2Z : ∀ j : Fin q, S2 (j.natAdd (2 * r)) = Z := fun j => by
      have hnot : ¬(Fin.cast hlen (j.natAdd (2 * r))).val < 2 * r := by simp [Fin.cast, Fin.natAdd]
      dsimp only [S2, S2_orig]
      simp only [hnot, ↓reduceDIte]
    rw [hscore_with_Z S1 (fun j => by simp [S1]), hscore_with_Z S2 hS2Z]
    let bad : Finset (Fin (2 * r)) := Finset.univ.filter fun k => ¬isCan k (S1 (k.castAdd q))
    have hS2k : ∀ k : Fin (2 * r), S2 (k.castAdd q) = {z0, z1, z2, chosen k} := fun k => by
      have hlt : (Fin.cast hlen (k.castAdd q)).val < 2 * r := by simp [Fin.cast, Fin.castAdd]
      dsimp only [S2, S2_orig]
      simp only [hlt, ↓reduceDIte]
      rfl
    have hS2_eq_of_not_bad : ∀ k : Fin (2 * r), k ∉ bad → S2 (k.castAdd q) = S1 (k.castAdd q) := by
      intro k hnb
      have hc : isCan k (S1 (k.castAdd q)) := by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnb
        exact hnb
      rw [hS2k k]
      simp only [chosen, hc, ↓reduceDIte]
      exact (Classical.choose_spec hc).2.symm
    have hlocal_gain :
        (bad.card : ℚ) * (1 / 1200) ≤
          (∑ k : Fin (2 * r),
            (subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q)))
              (S2 (k.castAdd q)) + (11 / 20 : ℚ) * jaccard (S2 (k.castAdd q)) Z)) -
          (∑ k : Fin (2 * r),
            (subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q)))
              (S1 (k.castAdd q)) + (11 / 20 : ℚ) * jaccard (S1 (k.castAdd q)) Z)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin (2 * r),
          (if k ∈ bad then (1 / 1200 : ℚ) else 0) ≤
            (subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q)))
              (S2 (k.castAdd q)) + (11 / 20 : ℚ) * jaccard (S2 (k.castAdd q)) Z) -
            (subgraphDensityRat (redSnapGraph inst (Fin.cast hlen (k.castAdd q)))
              (S1 (k.castAdd q)) + (11 / 20 : ℚ) * jaccard (S1 (k.castAdd q)) Z) := by
        intro k
        split_ifs with hkb
        · have hnc : ¬isCan k (S1 (k.castAdd q)) := (Finset.mem_filter.mp hkb).2
          rw [hS2k k, hlocal_canon k (chosen k) (hchosen_mem k)]
          have hle := hlocal_bad k (S1 (k.castAdd q)) hnc
          linarith
        · rw [hS2_eq_of_not_bad k hkb, sub_self]
      calc (bad.card : ℚ) * (1 / 1200)
          = ∑ k : Fin (2 * r), (if k ∈ bad then (1 / 1200 : ℚ) else 0) := by
            simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => hterm k
    have hjac_drop :
        jaccardSumRat (fun k : Fin (2 * r) => S1 (k.castAdd q)) -
          jaccardSumRat (fun k : Fin (2 * r) => S2 (k.castAdd q)) ≤
          4 * (r : ℚ) * (bad.card : ℚ) := by
      rw [jaccardSumRat_eq_sum, jaccardSumRat_eq_sum, ← Finset.sum_sub_distrib]
      have hrow : ∀ k₁ : Fin (2 * r),
          (∑ k₂ ∈ Finset.univ.filter (k₁ < ·), jaccard (S1 (k₁.castAdd q)) (S1 (k₂.castAdd q))) -
          (∑ k₂ ∈ Finset.univ.filter (k₁ < ·), jaccard (S2 (k₁.castAdd q)) (S2 (k₂.castAdd q))) ≤
          ∑ k₂ : Fin (2 * r), ((if k₁ ∈ bad then (1 : ℚ) else 0) +
            (if k₂ ∈ bad then (1 : ℚ) else 0)) := by
        intro k₁
        rw [← Finset.sum_sub_distrib]
        calc ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
              (jaccard (S1 (k₁.castAdd q)) (S1 (k₂.castAdd q)) -
                jaccard (S2 (k₁.castAdd q)) (S2 (k₂.castAdd q)))
            ≤ ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
                ((if k₁ ∈ bad then (1 : ℚ) else 0) + (if k₂ ∈ bad then (1 : ℚ) else 0)) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              by_cases h1 : k₁ ∈ bad
              · have := jaccard_le_one (S1 (k₁.castAdd q)) (S1 (k₂.castAdd q))
                have := jaccard_nonneg (S2 (k₁.castAdd q)) (S2 (k₂.castAdd q))
                split_ifs <;> linarith
              · by_cases h2 : k₂ ∈ bad
                · have := jaccard_le_one (S1 (k₁.castAdd q)) (S1 (k₂.castAdd q))
                  have := jaccard_nonneg (S2 (k₁.castAdd q)) (S2 (k₂.castAdd q))
                  simp only [h1, h2, ↓reduceIte]; linarith
                · rw [hS2_eq_of_not_bad k₁ h1, hS2_eq_of_not_bad k₂ h2, sub_self]
                  simp [h1, h2]
          _ ≤ ∑ k₂ : Fin (2 * r),
                ((if k₁ ∈ bad then (1 : ℚ) else 0) + (if k₂ ∈ bad then (1 : ℚ) else 0)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                split_ifs <;> norm_num
      calc ∑ k₁ : Fin (2 * r),
            ((∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
                jaccard (S1 (k₁.castAdd q)) (S1 (k₂.castAdd q))) -
              (∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
                jaccard (S2 (k₁.castAdd q)) (S2 (k₂.castAdd q))))
          ≤ ∑ k₁ : Fin (2 * r), ∑ k₂ : Fin (2 * r),
              ((if k₁ ∈ bad then (1 : ℚ) else 0) + (if k₂ ∈ bad then (1 : ℚ) else 0)) :=
            Finset.sum_le_sum fun k₁ _ => hrow k₁
        _ = 4 * (r : ℚ) * (bad.card : ℚ) := by
            have hsum_inner : ∑ k₁ : Fin (2 * r), ∑ k₂ : Fin (2 * r),
                  ((if k₁ ∈ bad then (1 : ℚ) else 0) + (if k₂ ∈ bad then (1 : ℚ) else 0)) =
                (∑ k₁ : Fin (2 * r), (2 * (r : ℚ)) * (if k₁ ∈ bad then (1 : ℚ) else 0)) +
                (∑ _k₁ : Fin (2 * r), (bad.card : ℚ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
              push_cast; ring
            rw [hsum_inner, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hmul_drop : lam * (jaccardSumRat (fun k : Fin (2 * r) => S1 (k.castAdd q)) -
          jaccardSumRat (fun k : Fin (2 * r) => S2 (k.castAdd q))) ≤
        lam * (4 * (r : ℚ) * (bad.card : ℚ)) :=
      mul_le_mul_of_nonneg_left hjac_drop hlam_pos.le
    have hbad_nn : (0 : ℚ) ≤ (bad.card : ℚ) := Nat.cast_nonneg _
    have hcmp : lam * (4 * (r : ℚ) * (bad.card : ℚ)) ≤ (bad.card : ℚ) * (1 / 1200) := by
      have : lam * (4 * (r : ℚ) * (bad.card : ℚ)) = (bad.card : ℚ) * (4 * (r : ℚ) * lam) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h4rlam hbad_nn
    linarith
  have hS2_eval :
      jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S2 lam =
      jwdsReductionT1 inst + jwdsReductionT2 inst +
        lam * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
          (2 / 5 : ℚ) * ∑ x : Fin n,
            (((Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card.choose 2 : ℕ) :
              ℚ)) := by
    have hcast : jwdsScoreRat (redSnapGraph inst) S2_orig lam =
        jwdsScoreRat (fun k : Fin (2 * r + q) => redSnapGraph inst (Fin.cast hlen k)) S2 lam := by
      rw [jwdsScoreRat_eq, jwdsScoreRat_eq, totalDensityRat_cast hlen, jaccardSumRat_cast hlen]
    rw [← hcast]
    exact canonical_score_eq hwf hr hchosen_mem
  refine ⟨chosen, hchosen_mem, ?_⟩
  change jwdsScoreRat (redSnapGraph inst) S lam ≤
    jwdsReductionT1 inst + jwdsReductionT2 inst +
      lam * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ∑ x : Fin n,
          (((Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card.choose 2 : ℕ) : ℚ))
  linarith

/-- Multiplicity upper bound (`≤ 3`) and matching extraction from multiplicity-`3` vertices. -/
private theorem canonical_multiplicity_and_matching {inst : ThreeDM2Instance}
    (hwf : inst.WellFormed)
    {chosen : Fin (2 * inst.numItems) → Fin (jwdsReductionNumVerts inst)}
    (hchosen : ∀ k, chosen k ∈ allowedLeaves hwf k) :
    let r := inst.numItems
    let ℓ := inst.sets.length
    let n := jwdsReductionNumVerts inst
    let mult (x : Fin n) : ℕ := (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card
    (∀ x : Fin n, mult x ≤ 3) ∧
      ∃ M : Finset (Fin ℓ), inst.IsMatching M ∧
        (Finset.univ.filter fun x : Fin n => mult x = 3).card ≤ 2 * M.card := by
  intro r ℓ n mult
  have hwf' := ThreeDM2Instance.wellFormed_iff.mp hwf
  have hmem_v : ∀ (j : Fin ℓ) (k : Fin (2 * r)),
      chosen k = ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ →
      k.val < r ∧ k.val ∈ tripleFinset inst.sets[j.val] := by
    intro j k heq
    have hk := hchosen k
    rw [heq] at hk
    unfold allowedLeaves at hk
    split_ifs at hk with hkr
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk
      have hsp := itemSetIndices_spec hwf hkr
      have hjk : j.val = (itemSetIndices inst.sets k.val).getD 0 0 ∨
          j.val = (itemSetIndices inst.sets k.val).getD 1 0 := by omega
      exact ⟨hkr, (hsp.2.2.2 j).mpr hjk⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk
      omega
  have hmem_v' : ∀ (j : Fin ℓ) (k : Fin (2 * r)),
      chosen k = ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ →
      r ≤ k.val ∧ (k.val - r) ∈ tripleFinset inst.sets[j.val] := by
    intro j k heq
    have hk := hchosen k
    rw [heq] at hk
    unfold allowedLeaves at hk
    split_ifs at hk with hkr
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk
      have hsp := itemSetIndices_spec hwf hkr
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk
      have hi : k.val - r < r := by omega
      have hsp := itemSetIndices_spec hwf hi
      have hjk : j.val = (itemSetIndices inst.sets (k.val - r)).getD 0 0 ∨
          j.val = (itemSetIndices inst.sets (k.val - r)).getD 1 0 := by
        dsimp only [r, ℓ] at hk ⊢; omega
      exact ⟨by omega, (hsp.2.2.2 j).mpr hjk⟩
  have htriple_card : ∀ j : Fin ℓ, (tripleFinset inst.sets[j.val]).card = 3 := by
    intro j
    have hvt := hwf'.1 inst.sets[j.val] (List.getElem_mem j.isLt)
    exact card_three_distinct hvt.2.2.2.1 hvt.2.2.2.2.1 hvt.2.2.2.2.2
  have hmult_le : ∀ x : Fin n, mult x ≤ 3 := by
    intro x
    by_cases hx4 : x.val < 4
    · have hempty : (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ heq
        have := allowedLeaves_ge_four hwf k (hchosen k)
        rw [heq] at this; omega
      simp [mult, hempty]
    · by_cases hxw : x.val < 4 + r
      · have hsub : (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x) ⊆
            {⟨x.val - 4, by omega⟩, ⟨r + (x.val - 4), by omega⟩} := by
          intro k hk
          have heq := (Finset.mem_filter.mp hk).2
          have hck := hchosen k
          rw [heq] at hck
          unfold allowedLeaves at hck
          split_ifs at hck with hkr <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hck ⊢; omega)
        have hle2 : mult x ≤ 2 :=
          le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        omega
      · by_cases hxv : x.val < 4 + r + ℓ
        · let j : Fin ℓ := ⟨x.val - (4 + r), by omega⟩
          have hx_eq : x = ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ :=
            Fin.ext (by dsimp [j]; omega)
          have hcard : mult x ≤ (tripleFinset inst.sets[j.val]).card := by
            refine Finset.card_le_card_of_injOn (fun k : Fin (2 * r) => k.val) ?_ ?_
            · intro k hk
              exact (hmem_v j k ((Finset.mem_filter.mp hk).2.trans hx_eq)).2
            · intro k₁ _ k₂ _ heq; exact Fin.ext heq
          rw [htriple_card j] at hcard
          exact hcard
        · let j : Fin ℓ :=
            ⟨x.val - (4 + r + ℓ), by
              have hxlt := x.isLt; have hnv := jwdsReductionNumVerts_eq_add inst
              dsimp only [n, r, ℓ] at *; omega⟩
          have hx_eq : x = ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ :=
            Fin.ext (by dsimp [j]; omega)
          have hcard : mult x ≤ (tripleFinset inst.sets[j.val]).card := by
            refine Finset.card_le_card_of_injOn (fun k : Fin (2 * r) => k.val - r) ?_ ?_
            · intro k hk
              exact (hmem_v' j k ((Finset.mem_filter.mp hk).2.trans hx_eq)).2
            · intro k₁ hk₁ k₂ hk₂ heq
              dsimp only at heq
              have h1 := (hmem_v' j k₁ ((Finset.mem_filter.mp hk₁).2.trans hx_eq)).1
              have h2 := (hmem_v' j k₂ ((Finset.mem_filter.mp hk₂).2.trans hx_eq)).1
              exact Fin.ext (by omega)
          rw [htriple_card j] at hcard
          exact hcard
  let M1 : Finset (Fin ℓ) := Finset.univ.filter fun j =>
    mult ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ = 3
  let M2 : Finset (Fin ℓ) := Finset.univ.filter fun j =>
    mult ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ = 3
  have hM1_match : inst.IsMatching M1 := by
    rw [ThreeDM2Instance.isMatching_iff]
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hfull : ∀ j ∈ M1, ∀ t ∈ tripleFinset inst.sets[j.val],
        ∃ hk : t < 2 * r, chosen ⟨t, hk⟩ =
          ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ := by
      intro j hj t ht
      have hm3 : mult ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ = 3 :=
        (Finset.mem_filter.mp hj).2
      let F := Finset.univ.filter fun k : Fin (2 * r) =>
        chosen k = ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩
      have hsub : F.image (fun k : Fin (2 * r) => k.val) ⊆ tripleFinset inst.sets[j.val] := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
        exact (hmem_v j k (Finset.mem_filter.mp hk).2).2
      have hcard_img : (F.image (fun k : Fin (2 * r) => k.val)).card = 3 := by
        rw [Finset.card_image_of_injective _ Fin.val_injective]
        exact hm3
      have heq_set : F.image (fun k : Fin (2 * r) => k.val) = tripleFinset inst.sets[j.val] :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, htriple_card j])
      rw [← heq_set, Finset.mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      exact ⟨k.isLt, (Finset.mem_filter.mp hk).2⟩
    obtain ⟨hk1, heq1⟩ := hfull j₁ hj₁ u hu1
    obtain ⟨hk2, heq2⟩ := hfull j₂ hj₂ u hu2
    have hval := congrArg Fin.val (heq1.symm.trans heq2)
    simp only at hval
    exact hne (Fin.ext (by omega))
  have hM2_match : inst.IsMatching M2 := by
    rw [ThreeDM2Instance.isMatching_iff]
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hfull : ∀ j ∈ M2, ∀ t ∈ tripleFinset inst.sets[j.val],
        ∃ hk : r + t < 2 * r, chosen ⟨r + t, hk⟩ =
          ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ := by
      intro j hj t ht
      have hm3 : mult ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ = 3 :=
        (Finset.mem_filter.mp hj).2
      let F := Finset.univ.filter fun k : Fin (2 * r) =>
        chosen k = ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩
      have hsub : F.image (fun k : Fin (2 * r) => k.val - r) ⊆ tripleFinset inst.sets[j.val] := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
        exact (hmem_v' j k (Finset.mem_filter.mp hk).2).2
      have hinj : Set.InjOn (fun k : Fin (2 * r) => k.val - r) (F : Set (Fin (2 * r))) := by
        intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        have h1 := (hmem_v' j k₁ (Finset.mem_filter.mp hk₁).2).1
        have h2 := (hmem_v' j k₂ (Finset.mem_filter.mp hk₂).2).1
        exact Fin.ext (by omega)
      have hcard_img : (F.image (fun k : Fin (2 * r) => k.val - r)).card = 3 := by
        rw [Finset.card_image_of_injOn hinj]
        exact hm3
      have heq_set : F.image (fun k : Fin (2 * r) => k.val - r) = tripleFinset inst.sets[j.val] :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, htriple_card j])
      rw [← heq_set, Finset.mem_image] at ht
      obtain ⟨k, hk, hkt⟩ := ht
      have hkr := (hmem_v' j k (Finset.mem_filter.mp hk).2).1
      have hlt : r + t < 2 * r := by omega
      refine ⟨hlt, ?_⟩
      have hk_eq : (⟨r + t, hlt⟩ : Fin (2 * r)) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      exact (Finset.mem_filter.mp hk).2
    obtain ⟨hk1, heq1⟩ := hfull j₁ hj₁ u hu1
    obtain ⟨hk2, heq2⟩ := hfull j₂ hj₂ u hu2
    have hval := congrArg Fin.val (heq1.symm.trans heq2)
    simp only at hval
    exact hne (Fin.ext (by omega))
  have ha_le : (Finset.univ.filter fun x : Fin n => mult x = 3).card ≤ M1.card + M2.card := by
    let img1 := M1.image fun j : Fin ℓ =>
      (⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ : Fin n)
    let img2 := M2.image fun j : Fin ℓ =>
      (⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ : Fin n)
    have hsub : (Finset.univ.filter fun x : Fin n => mult x = 3) ⊆ img1 ∪ img2 := by
      intro x hx
      have hm3 : mult x = 3 := (Finset.mem_filter.mp hx).2
      have hx4 : 4 + r ≤ x.val := by
        by_contra hlt
        by_cases hx0 : x.val < 4
        · have hempty : (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k _ heq
            have := allowedLeaves_ge_four hwf k (hchosen k); rw [heq] at this; omega
          simp [mult, hempty] at hm3
        · have hsubw : (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x) ⊆
              {⟨x.val - 4, by omega⟩, ⟨r + (x.val - 4), by omega⟩} := by
            intro k hk
            have heq := (Finset.mem_filter.mp hk).2
            have hck := hchosen k
            rw [heq] at hck
            unfold allowedLeaves at hck
            split_ifs at hck with hkr <;>
              (simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hck ⊢; omega)
          have hle2 : mult x ≤ 2 :=
            le_trans (Finset.card_le_card hsubw) (le_trans (Finset.card_insert_le _ _) (by simp))
          omega
      by_cases hxv : x.val < 4 + r + ℓ
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨x.val - (4 + r), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hm3 using 2; exact Fin.ext (by dsimp; omega)
      · apply Finset.mem_union_right
        have hlt2 : x.val - (4 + r + ℓ) < ℓ := by
          have hxlt := x.isLt; have hnv := jwdsReductionNumVerts_eq_add inst
          dsimp only [n, r, ℓ] at *; omega
        refine Finset.mem_image.mpr ⟨⟨x.val - (4 + r + ℓ), hlt2⟩, ?_, Fin.ext (by dsimp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hm3 using 2; exact Fin.ext (by dsimp; omega)
    calc (Finset.univ.filter fun x : Fin n => mult x = 3).card
        ≤ (img1 ∪ img2).card := Finset.card_le_card hsub
      _ ≤ img1.card + img2.card := Finset.card_union_le _ _
      _ ≤ M1.card + M2.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  refine ⟨hmult_le, ?_⟩
  by_cases hcmp : M1.card ≤ M2.card
  · exact ⟨M2, hM2_match, by omega⟩
  · exact ⟨M1, hM1_match, by omega⟩

/-- Universal score upper bound in terms of the maximum matching size `pMax`. -/
private theorem score_le_of_matching_bound {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) {pMax : ℕ}
    (hmax : ∀ M : Finset (Fin inst.sets.length), inst.IsMatching M → M.card ≤ pMax)
    (S : Fin (threeDM2ToJWDSNonempty inst).snapshots.length →
      Finset (Fin (jwdsReductionNumVerts inst))) :
    jwdsScoreRat (threeDM2ToJWDSNonempty inst).snapshotGraph S (jwdsReductionLam inst) ≤
      jwdsReductionT1 inst + jwdsReductionT2 inst +
        jwdsReductionT3 ⟨inst.numItems, inst.sets, pMax⟩ := by
  obtain ⟨chosen, hchosen, hscore⟩ := exists_canonical_ge hwf hr S
  obtain ⟨hmult_le, M, hM_match, ha_le⟩ := canonical_multiplicity_and_matching hwf hchosen
  dsimp only at hmult_le ha_le
  let r := inst.numItems
  let n := jwdsReductionNumVerts inst
  let mult (x : Fin n) : ℕ := (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card
  have hpoint : ∀ x : Fin n,
      2 * (mult x).choose 2 ≤ mult x + 3 * (if mult x = 3 then 1 else 0) := by
    intro x
    have hx : mult x ≤ 3 := hmult_le x
    generalize hm : mult x = m at hx ⊢
    interval_cases m <;> decide
  have hsum_mult : ∑ x : Fin n, mult x = 2 * r := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := chosen) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [mult] using this.symm
  have hsum_ineq : 2 * ∑ x : Fin n, (mult x).choose 2 ≤
      2 * r + 3 * (Finset.univ.filter fun x : Fin n => mult x = 3).card := by
    calc 2 * ∑ x : Fin n, (mult x).choose 2
        = ∑ x : Fin n, 2 * (mult x).choose 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ x : Fin n, (mult x + 3 * if mult x = 3 then 1 else 0) :=
          Finset.sum_le_sum fun x _ => hpoint x
      _ = (∑ x : Fin n, mult x) + 3 * ∑ x : Fin n, (if mult x = 3 then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * r + 3 * (Finset.univ.filter fun x : Fin n => mult x = 3).card := by
          rw [hsum_mult, Finset.sum_boole, Nat.cast_id]
  have hM_le : M.card ≤ pMax := hmax M hM_match
  have ha_le' : (Finset.univ.filter fun x : Fin n => mult x = 3).card ≤ 2 * M.card := ha_le
  have hch_le : ∑ x : Fin n, (mult x).choose 2 ≤ r + 3 * pMax := by omega
  have hch_le_q : (∑ x : Fin n, ((mult x).choose 2 : ℚ)) ≤ (r : ℚ) + 3 * (pMax : ℚ) := by
    have : ((∑ x : Fin n, (mult x).choose 2 : ℕ) : ℚ) ≤ ((r + 3 * pMax : ℕ) : ℚ) := by
      exact_mod_cast hch_le
    push_cast at this
    exact this
  have hlam_pos : 0 < jwdsReductionLam inst := jwdsReductionLam_pos hr
  have hT3_eq : jwdsReductionT3 ⟨inst.numItems, inst.sets, pMax⟩ =
      jwdsReductionLam inst * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ((r : ℚ) + 3 * (pMax : ℚ))) :=
    jwdsReductionT3_eq_choose ⟨inst.numItems, inst.sets, pMax⟩
  rw [hT3_eq]
  have hmul : jwdsReductionLam inst * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ∑ x : Fin n, ((mult x).choose 2 : ℚ)) ≤
      jwdsReductionLam inst * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
        (2 / 5 : ℚ) * ((r : ℚ) + 3 * (pMax : ℚ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
  linarith

private theorem threeDM2ToJWDSNonempty_mem_iff {inst : ThreeDM2Instance} (hwf : inst.WellFormed)
    (hr : 0 < inst.numItems) :
    inst ∈ ThreeDM2 ↔ threeDM2ToJWDSNonempty inst ∈ JWDS := by
  rw [mem_ThreeDM2_iff, mem_JWDS_iff]
  have hwf' := ThreeDM2Instance.wellFormed_iff.mp hwf
  have hb := wf_bounds hwf hr
  have hn4 : 4 ≤ jwdsReductionNumVerts inst := by omega
  let n := jwdsReductionNumVerts inst
  let r := inst.numItems
  let ℓ := inst.sets.length
  let lam := jwdsReductionLam inst
  have hlam_pos : 0 < lam := jwdsReductionLam_pos hr
  constructor
  · rintro ⟨_, M, hMcard, hMmatch⟩
    have hMmatch' := ThreeDM2Instance.isMatching_iff.mp hMmatch
    classical
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    let z2 : Fin n := ⟨2, by omega⟩
    let z3 : Fin n := ⟨3, by omega⟩
    let coverSet (i : Fin r) : Option (Fin ℓ) :=
      if h : ∃ j ∈ M, i.val ∈ tripleFinset inst.sets[j.val] then some (Classical.choose h)
      else none
    have hcover_unique : ∀ (i : Fin r) (j : Fin ℓ),
        j ∈ M → i.val ∈ tripleFinset inst.sets[j.val] → coverSet i = some j := by
      intro i j hj hmem
      have hex : ∃ j' ∈ M, i.val ∈ tripleFinset inst.sets[j'.val] := ⟨j, hj, hmem⟩
      simp only [coverSet, hex, ↓reduceDIte, Option.some.injEq]
      have hspec := Classical.choose_spec hex
      by_contra hne
      exact Finset.disjoint_left.mp (hMmatch' _ hspec.1 _ hj hne) hspec.2 hmem
    let chosen : Fin (2 * r) → Fin n := fun k =>
      if hk : k.val < r then
        match coverSet ⟨k.val, hk⟩ with
        | some j => ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩
        | none => ⟨4 + k.val, lt_jwdsReductionNumVerts_w hk⟩
      else
        match coverSet ⟨k.val - r, by omega⟩ with
        | some j => ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩
        | none => ⟨4 + (k.val - r), lt_jwdsReductionNumVerts_w (by omega)⟩
    have hchosen_mem : ∀ k : Fin (2 * r), chosen k ∈ allowedLeaves hwf k := by
      intro k
      dsimp only [chosen]; unfold allowedLeaves
      split_ifs with hk
      · cases hcs : coverSet ⟨k.val, hk⟩ with
        | none => simp
        | some j =>
          have hmem : k.val ∈ tripleFinset inst.sets[j.val] := by
            dsimp only [coverSet] at hcs
            split_ifs at hcs with hex
            have hspec := Classical.choose_spec hex
            rw [← Option.some.inj hcs]; exact hspec.2
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp only [r]
          rcases ((itemSetIndices_spec hwf hk).2.2.2 j).mp hmem with h1 | h2
          · exact Or.inr (Or.inl (by rw [h1]))
          · exact Or.inr (Or.inr (by rw [h2]))
      · have hi : k.val - r < r := by omega
        cases hcs : coverSet ⟨k.val - r, hi⟩ with
        | none =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp only [r]
          exact Or.inl rfl
        | some j =>
          have hmem : k.val - r ∈ tripleFinset inst.sets[j.val] := by
            dsimp only [coverSet] at hcs
            split_ifs at hcs with hex
            have hspec := Classical.choose_spec hex
            rw [← Option.some.inj hcs]; exact hspec.2
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp only [r, ℓ]
          rcases ((itemSetIndices_spec hwf hi).2.2.2 j).mp hmem with h1 | h2
          · exact Or.inr (Or.inl (by rw [h1]))
          · exact Or.inr (Or.inr (by rw [h2]))
    let S_out : Fin (threeDM2ToJWDSNonempty inst).snapshots.length → Finset (Fin n) := fun idx =>
      if h : idx.val < 2 * r then {z0, z1, z2, chosen ⟨idx.val, h⟩} else {z0, z1, z2, z3}
    refine ⟨S_out, ?_⟩
    have hS_val := canonical_score_eq hwf hr hchosen_mem
    let mult (x : Fin n) : ℕ := (Finset.univ.filter fun k : Fin (2 * r) => chosen k = x).card
    have htri : ∀ j : Fin ℓ, (tripleFinset inst.sets[j.val]).card = 3 := by
      intro j
      have hvt := hwf'.1 inst.sets[j.val] (List.getElem_mem j.isLt)
      exact card_three_distinct hvt.2.2.2.1 hvt.2.2.2.2.1 hvt.2.2.2.2.2
    have hcov_card : (Finset.univ.filter fun i : Fin r => (coverSet i).isSome).card =
        3 * inst.target := by
      have hbi : (Finset.univ.filter fun i : Fin r => (coverSet i).isSome).image (fun i => i.val) =
          M.biUnion fun j => tripleFinset inst.sets[j.val] := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨i, his, rfl⟩
          dsimp only [coverSet] at his
          split_ifs at his with hex
          · exact hex
          · simp at his
        · rintro ⟨j, hj, hu⟩
          have hu_lt : u < r := by
            have hvt := hwf'.1 inst.sets[j.val] (List.getElem_mem j.isLt)
            rw [mem_tripleFinset_iff] at hu
            rcases hu with rfl | rfl | rfl <;> omega
          refine ⟨⟨u, hu_lt⟩, ?_, rfl⟩
          rw [hcover_unique ⟨u, hu_lt⟩ j hj hu]; rfl
      have h1 : (Finset.univ.filter fun i : Fin r => (coverSet i).isSome).card =
          (M.biUnion fun j => tripleFinset inst.sets[j.val]).card := by
        rw [← hbi, Finset.card_image_of_injective _ Fin.val_injective]
      rw [h1, Finset.card_biUnion]
      · simp_rw [htri, Finset.sum_const, smul_eq_mul, hMcard, Nat.mul_comm]
      · intro j₁ hj₁ j₂ hj₂ hne; exact hMmatch' j₁ hj₁ j₂ hj₂ hne
    have huncov_card : (Finset.univ.filter fun i : Fin r => coverSet i = none).card =
        r - 3 * inst.target := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin r))) (fun i => (coverSet i).isSome)
      simp only [Finset.card_univ, Fintype.card_fin, hcov_card] at hadd
      have heq : (Finset.univ.filter fun i : Fin r => coverSet i = none) =
          Finset.univ.filter fun i : Fin r => ¬(coverSet i).isSome := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases coverSet i <;> simp
      rw [heq]; omega
    have hmult_v : ∀ j ∈ M,
        mult ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩ = 3 := by
      intro j hj
      rw [← htri j]
      refine Finset.card_bij (fun (k : Fin (2 * r)) _ => k.val) ?_ ?_ ?_
      · intro k hk
        have heq := (Finset.mem_filter.mp hk).2
        dsimp only [chosen] at heq
        split_ifs at heq with hkr
        · cases hcs : coverSet ⟨k.val, hkr⟩ with
          | none => rw [hcs] at heq; have := congrArg Fin.val heq; simp at this; omega
          | some j' =>
            rw [hcs] at heq
            have hj' : j' = j := Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
            rw [hj'] at hcs
            dsimp only [coverSet] at hcs
            split_ifs at hcs with hex
            have hspec := Classical.choose_spec hex
            rw [← Option.some.inj hcs]; exact hspec.2
        · cases hcs : coverSet ⟨k.val - r, by omega⟩ with
          | none => rw [hcs] at heq; have := congrArg Fin.val heq; simp at this; omega
          | some j' => rw [hcs] at heq; have := congrArg Fin.val heq; simp at this; omega
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro u hu
        have hu_lt : u < r := by
          have hvt := hwf'.1 inst.sets[j.val] (List.getElem_mem j.isLt)
          rw [mem_tripleFinset_iff] at hu
          rcases hu with rfl | rfl | rfl <;> omega
        refine ⟨⟨u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only [chosen]; simp only [hu_lt, ↓reduceDIte, hcover_unique ⟨u, hu_lt⟩ j hj hu]
    have hmult_v' : ∀ j ∈ M,
        mult ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩ = 3 := by
      intro j hj
      rw [← htri j]
      refine Finset.card_bij (fun (k : Fin (2 * r)) _ => k.val - r) ?_ ?_ ?_
      · intro k hk
        have heq := (Finset.mem_filter.mp hk).2
        dsimp only [chosen] at heq
        split_ifs at heq with hkr
        · cases hcs : coverSet ⟨k.val, hkr⟩ with
          | none => rw [hcs] at heq; have := congrArg Fin.val heq; simp at this; omega
          | some j' => rw [hcs] at heq; have := congrArg Fin.val heq; simp at this; omega
        · cases hcs : coverSet ⟨k.val - r, by omega⟩ with
          | none => rw [hcs] at heq; have := congrArg Fin.val heq; simp at this; omega
          | some j' =>
            rw [hcs] at heq
            have hj' : j' = j := Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
            rw [hj'] at hcs
            dsimp only [coverSet] at hcs
            split_ifs at hcs with hex
            have hspec := Classical.choose_spec hex
            rw [← Option.some.inj hcs]; exact hspec.2
      · intro k₁ hk₁ k₂ hk₂ heq
        have hge : ∀ k ∈ Finset.univ.filter (fun k : Fin (2 * r) =>
            chosen k = ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩),
            r ≤ k.val := by
          intro k hk
          by_contra hlt
          have h := (Finset.mem_filter.mp hk).2
          dsimp only [chosen] at h
          have hklt : k.val < r := by omega
          simp only [hklt, ↓reduceDIte] at h
          cases hcs : coverSet ⟨k.val, hklt⟩ with
          | none => rw [hcs] at h; have := congrArg Fin.val h; simp at this; omega
          | some j' => rw [hcs] at h; have := congrArg Fin.val h; simp at this; omega
        have h1 := hge k₁ hk₁; have h2 := hge k₂ hk₂
        exact Fin.ext (by omega)
      · intro u hu
        have hu_lt : u < r := by
          have hvt := hwf'.1 inst.sets[j.val] (List.getElem_mem j.isLt)
          rw [mem_tripleFinset_iff] at hu
          rcases hu with rfl | rfl | rfl <;> omega
        refine ⟨⟨r + u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
        dsimp only [chosen]
        have hnot : ¬r + u < r := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨r + u - r, by omega⟩ : Fin r) = ⟨u, hu_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hsub, hcover_unique ⟨u, hu_lt⟩ j hj hu]
    have hmult_w : ∀ i : Fin r, coverSet i = none →
        2 ≤ mult ⟨4 + i.val, lt_jwdsReductionNumVerts_w i.isLt⟩ := by
      intro i hnone
      have hsub : ({⟨i.val, by omega⟩, ⟨r + i.val, by omega⟩} : Finset (Fin (2 * r))) ⊆
          Finset.univ.filter fun k => chosen k =
            ⟨4 + i.val, lt_jwdsReductionNumVerts_w i.isLt⟩ := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hk with rfl | rfl
        · dsimp only [chosen]; simp only [i.isLt, ↓reduceDIte, hnone]
        · dsimp only [chosen]
          have hnot : ¬r + i.val < r := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub' : (⟨r + i.val - r, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
          rw [hsub', hnone]
          exact Fin.ext (by dsimp; omega)
      have h2 : ({⟨i.val, by omega⟩, ⟨r + i.val, by omega⟩} : Finset (Fin (2 * r))).card = 2 := by
        rw [Finset.card_pair]; intro h; have := congrArg Fin.val h; simp at this; omega
      have hle := Finset.card_le_card hsub
      rw [h2] at hle
      exact hle
    let S_V : Finset (Fin n) := M.image fun j =>
      ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩
    let S_V' : Finset (Fin n) := M.image fun j =>
      ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩
    let S_W : Finset (Fin n) := (Finset.univ.filter fun i : Fin r => coverSet i = none).image
      fun i => ⟨4 + i.val, lt_jwdsReductionNumVerts_w i.isLt⟩
    have hdVW : Disjoint S_V S_W := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val heq; simp at this; omega
    have hdVV' : Disjoint S_V S_V' := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val heq; simp at this; omega
    have hdV'W : Disjoint S_V' S_W := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val heq; simp at this; omega
    have hsum_V : ∑ x ∈ S_V, (mult x).choose 2 = 3 * inst.target := by
      rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))]
      have hterm : ∀ j ∈ M,
          (mult ⟨4 + r + j.val, lt_jwdsReductionNumVerts_v j.isLt⟩).choose 2 = 3 := by
        intro j hj; rw [hmult_v j hj]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hMcard, Nat.mul_comm]
    have hsum_V' : ∑ x ∈ S_V', (mult x).choose 2 = 3 * inst.target := by
      rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))]
      have hterm : ∀ j ∈ M,
          (mult ⟨4 + r + ℓ + j.val, lt_jwdsReductionNumVerts_v' j.isLt⟩).choose 2 = 3 := by
        intro j hj; rw [hmult_v' j hj]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hMcard, Nat.mul_comm]
    have hsum_W : r - 3 * inst.target ≤ ∑ x ∈ S_W, (mult x).choose 2 := by
      rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))]
      calc r - 3 * inst.target
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin r => coverSet i = none), 1 := by
            simp [huncov_card]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => coverSet i = none),
              (mult ⟨4 + i.val,
                by dsimp only [n, r, ℓ]; rw [jwdsReductionNumVerts_eq_add]; omega⟩).choose 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h2 := hmult_w i (Finset.mem_filter.mp hi).2
            simpa using Nat.choose_le_choose 2 h2
    have h3p_le : 3 * inst.target ≤ r := by
      have := Finset.card_le_univ (Finset.univ.filter fun i : Fin r => (coverSet i).isSome)
      rw [hcov_card, Fintype.card_fin] at this
      exact this
    have hsum_ge : r + 3 * inst.target ≤ ∑ x : Fin n, (mult x).choose 2 := by
      have hsub : (S_V ∪ S_V') ∪ S_W ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun x : Fin n => (mult x).choose 2)
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdVW, hdV'W⟩),
        Finset.sum_union hdVV', hsum_V, hsum_V'] at hle
      omega
    have hsum_ge_q : (r : ℚ) + 3 * (inst.target : ℚ) ≤
        ∑ x : Fin n, ((mult x).choose 2 : ℚ) := by
      have : ((r + 3 * inst.target : ℕ) : ℚ) ≤ ((∑ x : Fin n, (mult x).choose 2 : ℕ) : ℚ) := by
        exact_mod_cast hsum_ge
      push_cast at this
      exact this
    have hT3_eq : jwdsReductionT3 inst =
        lam * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
          (2 / 5 : ℚ) * ((r : ℚ) + 3 * (inst.target : ℚ))) :=
      jwdsReductionT3_eq_choose inst
    change jwdsReductionT1 inst + jwdsReductionT2 inst + jwdsReductionT3 inst ≤
      jwdsScoreRat (threeDM2ToJWDSNonempty inst).snapshotGraph S_out lam
    rw [hS_val, hT3_eq]
    have hmul : lam * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
          (2 / 5 : ℚ) * ((r : ℚ) + 3 * (inst.target : ℚ))) ≤
        lam * ((3 / 5 : ℚ) * (((2 * r).choose 2 : ℕ) : ℚ) +
          (2 / 5 : ℚ) * ∑ x : Fin n, ((mult x).choose 2 : ℚ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
    linarith
  · rintro ⟨S, hS⟩
    by_contra hno
    have hmax : ∀ M : Finset (Fin ℓ), inst.IsMatching M → M.card < inst.target := by
      intro M hMm
      by_contra hge
      have hle : inst.target ≤ M.card := Nat.le_of_not_lt hge
      obtain ⟨M', hsub, hcard⟩ := Finset.exists_subset_card_eq hle
      exact hno ⟨hwf, M', hcard, ThreeDM2Instance.isMatching_iff.mpr fun j₁ hj₁ j₂ hj₂ hne =>
        ThreeDM2Instance.isMatching_iff.mp hMm j₁ (hsub hj₁) j₂ (hsub hj₂) hne⟩
    cases hp : inst.target with
    | zero =>
      exact hno ⟨hwf, ∅, by simp [hp],
        ThreeDM2Instance.isMatching_iff.mpr fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | succ p' =>
      have hmax' : ∀ M : Finset (Fin ℓ), inst.IsMatching M → M.card ≤ p' := fun M hMm => by
        have := hmax M hMm
        omega
      have hle := score_le_of_matching_bound hwf hr hmax' S
      change jwdsReductionT1 inst + jwdsReductionT2 inst + jwdsReductionT3 inst ≤
          jwdsScoreRat (threeDM2ToJWDSNonempty inst).snapshotGraph S lam at hS
      have hT3_lt : jwdsReductionT3 ⟨inst.numItems, inst.sets, p'⟩ < jwdsReductionT3 inst := by
        have hlt := jwdsReductionT3_lt_succ inst.numItems inst.sets p' hr
        have hinst : (⟨inst.numItems, inst.sets, p' + 1⟩ : ThreeDM2Instance) = inst := by
          cases inst; dsimp only at hp; subst hp; rfl
        rw [hinst] at hlt
        exact hlt
      linarith

/-- Correctness of the complete reduction `threeDM2ToJWDS` (`prop:np2`, `main.tex:727-801`). -/
theorem threeDM2ToJWDS_mem_iff (inst : ThreeDM2Instance) :
    inst ∈ ThreeDM2 ↔ threeDM2ToJWDS inst ∈ JWDS := by
  by_cases hwf : inst.WellFormed
  · have hwf' := ThreeDM2Instance.wellFormed_iff.mp hwf
    by_cases hr : inst.numItems = 0
    · rw [threeDM2ToJWDS_of_zero hwf hr]
      have hsets : inst.sets = [] := by
        cases hs : inst.sets with
        | nil => rfl
        | cons t _ =>
          have hvt := hwf'.1 t (by simp [hs])
          omega
      by_cases hp : inst.target = 0
      · simp only [hp, ↓reduceIte, trivialYesJWDS_mem, iff_true]
        rw [mem_ThreeDM2_iff]
        exact ⟨hwf, ∅, by simp [hp],
          ThreeDM2Instance.isMatching_iff.mpr fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      · simp only [hp, ↓reduceIte, trivialNoJWDS_not_mem, iff_false]
        rw [mem_ThreeDM2_iff]
        rintro ⟨_, M, hMcard, _⟩
        have hM0 : M.card = 0 := by
          have hlen0 : inst.sets.length = 0 := by rw [hsets]; rfl
          have hle := Finset.card_le_univ M
          rw [Fintype.card_fin] at hle
          omega
        exact hp (hMcard.symm.trans hM0)
    · have hr_pos : 0 < inst.numItems := Nat.pos_of_ne_zero hr
      rw [threeDM2ToJWDS_of_pos hwf hr_pos]
      exact threeDM2ToJWDSNonempty_mem_iff hwf hr_pos
  · rw [threeDM2ToJWDS_of_not_wellFormed hwf]
    simp only [trivialNoJWDS_not_mem, iff_false]
    rw [mem_ThreeDM2_iff]
    rintro ⟨hwf', _⟩
    exact hwf hwf'

/-! ### Proposition 1 (`jwds_npHard`) -/

/-- Polynomial-time many-one reduction `ThreeDM2 → JWDS` (`prop:np2`, `main.tex:727-801`). -/
theorem polyTimeReducible_ThreeDM2_JWDS :
    PolyTimeReducible encThreeDM2Instance encJWDSInstance ThreeDM2 JWDS :=
  ⟨threeDM2ToJWDS, computableInPolyTime_threeDM2ToJWDS, threeDM2ToJWDS_mem_iff⟩

/-- **Proposition 1 (`prop:np2`, `main.tex:727-801`)**: The `JWDS` decision problem is `NP`-hard
under standard Lean axioms. -/
theorem jwds_npHard : NPHard encJWDSInstance JWDS :=
  threeDM2_npHard.trans polyTimeReducible_ThreeDM2_JWDS

/-! ### Counterexample to Literal Printed `T₃` in Eq. (1) (`main.tex:751-752`) -/

/-- On the non-degenerate yes-instance `k4Dual 1` (`r = 6`, `ℓ = 4`, `p = 1`), `k4Dual 1 ∈ ThreeDM2`
and the repaired threshold `T₁ + T₂ + T₃*` is achieved (`threeDM2ToJWDS (k4Dual 1) ∈ JWDS`),
whereas **every** subgraph sequence `S` on the reduction graph falls strictly below both the
literal printed threshold `T₁ + T₂ + eqCondLiteralT3 (k4Dual 1)` of Eq. (1) (`main.tex:751-752`)
and its `/5`-scaled variant `T₁ + T₂ + eqCondScaledT3 (k4Dual 1)`. -/
theorem eq_cond_literal_counterexample :
    k4Dual 1 ∈ ThreeDM2 ∧ threeDM2ToJWDS (k4Dual 1) ∈ JWDS ∧
      ∀ S : Fin (threeDM2ToJWDSNonempty (k4Dual 1)).snapshots.length →
        Finset (Fin (jwdsReductionNumVerts (k4Dual 1))),
        jwdsScoreRat (threeDM2ToJWDSNonempty (k4Dual 1)).snapshotGraph S
            (jwdsReductionLam (k4Dual 1)) <
          jwdsReductionT1 (k4Dual 1) + jwdsReductionT2 (k4Dual 1) +
            eqCondScaledT3 (k4Dual 1) ∧
        jwdsScoreRat (threeDM2ToJWDSNonempty (k4Dual 1)).snapshotGraph S
            (jwdsReductionLam (k4Dual 1)) <
          jwdsReductionT1 (k4Dual 1) + jwdsReductionT2 (k4Dual 1) +
            eqCondLiteralT3 (k4Dual 1) := by
  have hmem1 : k4Dual 1 ∈ ThreeDM2 := k4Dual_one_mem
  have hjwds1 : threeDM2ToJWDS (k4Dual 1) ∈ JWDS := (threeDM2ToJWDS_mem_iff _).mp hmem1
  have hmax1 : ∀ M : Finset (Fin (k4Dual 1).sets.length), (k4Dual 1).IsMatching M → M.card ≤ 1 := by
    intro M hMm
    by_contra hgt
    have hge2 : 2 ≤ M.card := by omega
    obtain ⟨M', hsub, hcard2⟩ := Finset.exists_subset_card_eq hge2
    exact k4Dual_two_not_mem (mem_ThreeDM2_iff.mpr ⟨k4Dual_wellFormed 2, M', hcard2,
      ThreeDM2Instance.isMatching_iff.mpr fun j₁ hj₁ j₂ hj₂ hne =>
        ThreeDM2Instance.isMatching_iff.mp hMm j₁ (hsub hj₁) j₂ (hsub hj₂) hne⟩)
  refine ⟨hmem1, hjwds1, fun S => ?_⟩
  have hpos : 0 < (k4Dual 1).numItems := by rw [k4Dual_numItems]; omega
  have hge2 : 2 ≤ (k4Dual 1).numItems := by rw [k4Dual_numItems]; omega
  have hle : jwdsScoreRat (threeDM2ToJWDSNonempty (k4Dual 1)).snapshotGraph S
        (jwdsReductionLam (k4Dual 1)) ≤
      jwdsReductionT1 (k4Dual 1) + jwdsReductionT2 (k4Dual 1) + jwdsReductionT3 (k4Dual 1) :=
    score_le_of_matching_bound (k4Dual_wellFormed 1) hpos hmax1 S
  have hlt_scaled : jwdsReductionT3 (k4Dual 1) < eqCondScaledT3 (k4Dual 1) :=
    jwdsReductionT3_lt_eqCondScaledT3 hpos
  have hlt_lit : eqCondScaledT3 (k4Dual 1) < eqCondLiteralT3 (k4Dual 1) :=
    eqCondScaledT3_lt_eqCondLiteralT3 hpos hge2
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2308_15936

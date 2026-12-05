module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07696.Defs
public import Papers.arxiv_2303_07696.VisibilityBijection

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Candidate Point Sets `S₁`, `S₂`, `S₁(C)`, `S₂(C)` and Bloating (`arXiv:2303.07696`)

This module formalizes the candidate point sets and randomized bloating procedures from
Section 2 of *Convex Covering Using Collections of Convex Polygons
and Set Cover* (`arXiv:2303.07696`, `main.tex` lines 199–208):

* **Maximal segment extensions** (`maxSegmentEndpoints`) of an edge inside a compact planar
  region `P`, with proof that both endpoints belong to `frontier P`.
* **Candidate set `S₁`** (`main.tex` line 199): endpoints of maximal segments in `P` extending
  each boundary edge of `P`, with cardinality bound `|S₁| ≤ 2|V|`.
* **Candidate set `S₂`** (`main.tex` line 200): pairwise intersection points (inside `P`) of
  supporting lines of edges of `P`, with cardinality bound `|S₂| ≤ |V|.choose 2` and proof
  of the inclusion `S₁ ⊆ S₂` for every `PolygonWithHoles`.
* **Polygon-relative candidate sets `S₁(C)` and `S₂(C)`** (`main.tex` line 205), with exact
  linear and quadratic cardinality bounds `|S₁(C)| ≤ 2|E(C)|` and
  `|S₂(C)| ≤ 2|E(C)| + |E(C)|.choose 2`.
* **Bloating (`bloat`)** (`main.tex` lines 205–208): iterative convex-hull growth preserving
  inclusion in `P`, achieving `S`-maximality after any full permutation sweep over `S`, and
  preserving valid coverage when applied (possibly with replications) to a triangulation.

## Main definitions

* `Papers.arxiv_2303_07696.forwardExtParam`,
  `Papers.arxiv_2303_07696.backwardExtParam`,
  `Papers.arxiv_2303_07696.maxSegmentEndpoints`.
* `Papers.arxiv_2303_07696.candidateSetS1`, `Papers.arxiv_2303_07696.candidateSetS2`,
  `Papers.arxiv_2303_07696.polyCandidateSetS1`,
  `Papers.arxiv_2303_07696.polyCandidateSetS2`.
* `Papers.arxiv_2303_07696.bloatStep`, `Papers.arxiv_2303_07696.bloat`.

## Main results

* `Papers.arxiv_2303_07696.card_candidateSetS1_le`: `|S₁| ≤ 2 * |V|` (`main.tex` line 199).
* `Papers.arxiv_2303_07696.card_candidateSetS2_le`: `|S₂| ≤ |V|.choose 2`
  (`main.tex` line 200).
* `Papers.arxiv_2303_07696.candidateSetS1_subset_candidateSetS2`: `S₁ ⊆ S₂` unconditionally
  for every `PolygonWithHoles` (`main.tex` line 200).
* `Papers.arxiv_2303_07696.card_polyCandidateSetS1_le` and
  `Papers.arxiv_2303_07696.card_polyCandidateSetS2_le`: linear and quadratic bounds on
  `S₁(C)` and `S₂(C)` (`main.tex` line 205).
* `Papers.arxiv_2303_07696.isSMaximalConvexPolygon_bloat`: bloating over any enumeration
  of `S` yields an `S`-maximal convex polygon.
* `Papers.arxiv_2303_07696.isConvexCover_replicatedBloat`: bloating replicated triangles
  of any convex cover / triangulation yields a valid collection covering `P`.
-/

public section

namespace Papers.arxiv_2303_07696

open Bornology Set Topology

/-! ### Maximal Segment Extensions Inside a Compact Planar Region -/

/-- The forward extension parameter `t₊ ≥ 1` of the largest segment inside `P` containing
`segment ℝ u v` along the line `t ↦ u + t • (v - u)`. -/
noncomputable def forwardExtParam (P : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {t : ℝ | 1 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, u + s • (v - u) ∈ P}

/-- The backward extension parameter `t₋ ≤ 0` of the largest segment inside `P` containing
`segment ℝ u v` along the line `t ↦ u + t • (v - u)`. -/
noncomputable def backwardExtParam (P : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {t : ℝ | t ≤ 0 ∧ ∀ s ∈ Icc t (1 : ℝ), u + s • (v - u) ∈ P}

/-- The two endpoints `(p₋, p₊)` of the largest segment inside `P` containing `[u, v]`. -/
noncomputable def maxSegmentEndpoints (P : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (u + backwardExtParam P u v • (v - u), u + forwardExtParam P u v • (v - u))

private lemma line_mem_segment_of_Icc {u v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : u + s • (v - u) ∈ segment ℝ u v := by
  refine ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, ?_⟩
  apply plane_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

private lemma forwardExtSet_nonempty {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ u v ⊆ P) :
    ({t : ℝ | 1 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, u + s • (v - u) ∈ P}).Nonempty :=
  ⟨1, le_rfl, fun _ hs ↦ hseg (line_mem_segment_of_Icc hs)⟩

private lemma forwardExtSet_bddAbove {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsBounded P) (hne : u ≠ v) :
    BddAbove {t : ℝ | 1 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, u + s • (v - u) ∈ P} := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall u).mp hP
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  refine ⟨max 1 (C / ‖v - u‖), fun t ht ↦ ?_⟩
  have hmem : u + t • (v - u) ∈ Metric.closedBall u C :=
    hC (ht.2 t ⟨by linarith [ht.1], le_rfl⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])] at hmem
  exact le_trans ((le_div_iff₀ hnorm_pos).mpr hmem) (le_max_right _ _)

private lemma backwardExtSet_nonempty {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ u v ⊆ P) :
    ({t : ℝ | t ≤ 0 ∧ ∀ s ∈ Icc t (1 : ℝ), u + s • (v - u) ∈ P}).Nonempty :=
  ⟨0, le_rfl, fun _ hs ↦ hseg (line_mem_segment_of_Icc hs)⟩

private lemma backwardExtSet_bddBelow {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsBounded P) (hne : u ≠ v) :
    BddBelow {t : ℝ | t ≤ 0 ∧ ∀ s ∈ Icc t (1 : ℝ), u + s • (v - u) ∈ P} := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall u).mp hP
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  refine ⟨min 0 (-(C / ‖v - u‖)), fun t ht ↦ ?_⟩
  have hmem : u + t • (v - u) ∈ Metric.closedBall u C :=
    hC (ht.2 t ⟨le_rfl, by linarith [ht.1]⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonpos ht.1] at hmem
  have hneg : -t ≤ C / ‖v - u‖ := (le_div_iff₀ hnorm_pos).mpr hmem
  exact le_trans (min_le_right _ _) (by linarith)

/-- Along the forward maximal extension `[0, forwardExtParam P u v]`, every point lies in `P`. -/
theorem forwardExtParam_mem {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsCompact P) (hne : u ≠ v)
    (hseg : segment ℝ u v ⊆ P) :
    1 ≤ forwardExtParam P u v ∧
      ∀ s ∈ Icc (0 : ℝ) (forwardExtParam P u v), u + s • (v - u) ∈ P := by
  let A : Set ℝ := {t : ℝ | 1 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, u + s • (v - u) ∈ P}
  have hneA : A.Nonempty := forwardExtSet_nonempty hseg
  have hbddA : BddAbove A := forwardExtSet_bddAbove hP.isBounded hne
  have h1le : 1 ≤ sSup A := le_csSup hbddA ⟨le_rfl, fun _ hs ↦ hseg (line_mem_segment_of_Icc hs)⟩
  refine ⟨h1le, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ u + (sSup A - 1 / ((n : ℝ) + 1)) • (v - u))
        Filter.atTop (𝓝 (u + sSup A • (v - u))) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht : Filter.Tendsto (fun n : ℕ ↦ sSup A - 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (sSup A)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := sSup A)).sub h0
      exact (tendsto_const_nhds (x := u)).add (ht.smul (tendsto_const_nhds (x := v - u)))
    have hmem_n : ∀ n : ℕ, u + (sSup A - 1 / ((n : ℝ) + 1)) • (v - u) ∈ P := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : sSup A - 1 / ((n : ℝ) + 1) < sSup A := by linarith
      obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup hneA hlt
      have hge0 : 0 ≤ sSup A - 1 / ((n : ℝ) + 1) := by
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      exact htA.2 _ ⟨hge0, hst.le⟩
    exact hP.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_n)
  · obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup hneA hslt
    exact htA.2 s ⟨hs.1, hst.le⟩

/-- Along the backward maximal extension `[backwardExtParam P u v, 1]`, every point lies in `P`. -/
theorem backwardExtParam_mem {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsCompact P) (hne : u ≠ v)
    (hseg : segment ℝ u v ⊆ P) :
    backwardExtParam P u v ≤ 0 ∧
      ∀ s ∈ Icc (backwardExtParam P u v) (1 : ℝ), u + s • (v - u) ∈ P := by
  let B : Set ℝ := {t : ℝ | t ≤ 0 ∧ ∀ s ∈ Icc t (1 : ℝ), u + s • (v - u) ∈ P}
  have hneB : B.Nonempty := backwardExtSet_nonempty hseg
  have hbddB : BddBelow B := backwardExtSet_bddBelow hP.isBounded hne
  have hle0 : sInf B ≤ 0 := csInf_le hbddB ⟨le_rfl, fun _ hs ↦ hseg (line_mem_segment_of_Icc hs)⟩
  refine ⟨hle0, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hslt
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ u + (sInf B + 1 / ((n : ℝ) + 1)) • (v - u))
        Filter.atTop (𝓝 (u + sInf B • (v - u))) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht : Filter.Tendsto (fun n : ℕ ↦ sInf B + 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (sInf B)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := sInf B)).add h0
      exact (tendsto_const_nhds (x := u)).add (ht.smul (tendsto_const_nhds (x := v - u)))
    have hmem_n : ∀ n : ℕ, u + (sInf B + 1 / ((n : ℝ) + 1)) • (v - u) ∈ P := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hgt : sInf B < sInf B + 1 / ((n : ℝ) + 1) := by linarith
      obtain ⟨t, htB, hts⟩ := exists_lt_of_csInf_lt hneB hgt
      have hle1 : sInf B + 1 / ((n : ℝ) + 1) ≤ 1 := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      exact htB.2 _ ⟨hts.le, hle1⟩
    exact hP.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_n)
  · obtain ⟨t, htB, hts⟩ := exists_lt_of_csInf_lt hneB hslt
    exact htB.2 s ⟨hts.le, hs.2⟩

/-- The forward maximal-segment endpoint lies on `frontier P` and cannot be extended further
along the ray `v - u` inside `P`. -/
theorem forwardExtEndpoint_mem_frontier {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsCompact P) (hne : u ≠ v)
    (hseg : segment ℝ u v ⊆ P) :
    (maxSegmentEndpoints P u v).2 ∈ frontier P ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioc (0 : ℝ) δ,
        (maxSegmentEndpoints P u v).2 + ε • (v - u) ∉ P := by
  have hmem := forwardExtParam_mem hP hne hseg
  let tPos := forwardExtParam P u v
  let A : Set ℝ := {t : ℝ | 1 ≤ t ∧ ∀ s ∈ Icc (0 : ℝ) t, u + s • (v - u) ∈ P}
  have hbddA : BddAbove A := forwardExtSet_bddAbove hP.isBounded hne
  have hnot_ext : ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioc (0 : ℝ) δ,
      (u + tPos • (v - u)) + ε • (v - u) ∉ P := by
    intro δ hδ
    by_contra hall
    push Not at hall
    have htp : tPos + δ ∈ A := by
      refine ⟨by linarith [hmem.1], fun s hs ↦ ?_⟩
      by_cases hst : s ≤ tPos
      · exact hmem.2 s ⟨hs.1, hst⟩
      · push Not at hst
        have hkey := hall (s - tPos) ⟨sub_pos.mpr hst, by linarith [hs.2]⟩
        convert hkey using 1
        apply plane_ext <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hle : tPos + δ ≤ tPos := le_csSup hbddA htp
    linarith
  refine ⟨⟨subset_closure (hmem.2 tPos ⟨by linarith [hmem.1], le_rfl⟩), ?_⟩, hnot_ext⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨ε, hε, hnotP⟩ := hnot_ext (r / (2 * ‖v - u‖)) (by positivity)
  apply hnotP
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  dsimp only [maxSegmentEndpoints, tPos]
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
  have hmul : ε * ‖v - u‖ ≤ r / 2 := by
    calc ε * ‖v - u‖ ≤ (r / (2 * ‖v - u‖)) * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right hε.2 hnorm_pos.le
      _ = r / 2 := by field_simp [hnorm_pos.ne']
  linarith

/-- The backward maximal-segment endpoint lies on `frontier P` and cannot be extended further
in direction `-(v - u)` inside `P`. -/
theorem backwardExtEndpoint_mem_frontier {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsCompact P) (hne : u ≠ v)
    (hseg : segment ℝ u v ⊆ P) :
    (maxSegmentEndpoints P u v).1 ∈ frontier P ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioc (0 : ℝ) δ,
        (maxSegmentEndpoints P u v).1 - ε • (v - u) ∉ P := by
  have hmem := backwardExtParam_mem hP hne hseg
  let tNeg := backwardExtParam P u v
  let B : Set ℝ := {t : ℝ | t ≤ 0 ∧ ∀ s ∈ Icc t (1 : ℝ), u + s • (v - u) ∈ P}
  have hbddB : BddBelow B := backwardExtSet_bddBelow hP.isBounded hne
  have hnot_ext : ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioc (0 : ℝ) δ,
      (u + tNeg • (v - u)) - ε • (v - u) ∉ P := by
    intro δ hδ
    by_contra hall
    push Not at hall
    have htm : tNeg - δ ∈ B := by
      refine ⟨by linarith [hmem.1], fun s hs ↦ ?_⟩
      by_cases hst : tNeg ≤ s
      · exact hmem.2 s ⟨hst, hs.2⟩
      · push Not at hst
        have hkey := hall (tNeg - s) ⟨sub_pos.mpr hst, by linarith [hs.1]⟩
        convert hkey using 1
        apply plane_ext <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hge : tNeg ≤ tNeg - δ := csInf_le hbddB htm
    linarith
  refine ⟨⟨subset_closure (hmem.2 tNeg ⟨le_rfl, by linarith [hmem.1]⟩), ?_⟩, hnot_ext⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨ε, hε, hnotP⟩ := hnot_ext (r / (2 * ‖v - u‖)) (by positivity)
  apply hnotP
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  dsimp only [maxSegmentEndpoints, tNeg]
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
  have hmul : ε * ‖v - u‖ ≤ r / 2 := by
    calc ε * ‖v - u‖ ≤ (r / (2 * ‖v - u‖)) * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right hε.2 hnorm_pos.le
      _ = r / 2 := by field_simp [hnorm_pos.ne']
  linarith

/-- The entire maximal segment between the two endpoints of `maxSegmentEndpoints P u v` lies
inside `P` and contains `segment ℝ u v`. -/
theorem maxSegmentEndpoints_segment_subset {P : Set (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hP : IsCompact P) (hne : u ≠ v)
    (hseg : segment ℝ u v ⊆ P) :
    segment ℝ u v ⊆ segment ℝ (maxSegmentEndpoints P u v).1 (maxSegmentEndpoints P u v).2 ∧
      segment ℝ (maxSegmentEndpoints P u v).1 (maxSegmentEndpoints P u v).2 ⊆ P := by
  have hf := forwardExtParam_mem hP hne hseg
  have hb := backwardExtParam_mem hP hne hseg
  let tNeg := backwardExtParam P u v
  let tPos := forwardExtParam P u v
  have hspan : 0 < tPos - tNeg := by linarith [hf.1, hb.1]
  constructor
  · rintro x ⟨a, b, ha, hb0, hab, rfl⟩
    let s : ℝ := (b - tNeg) / (tPos - tNeg)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hb.1]) hspan.le
    have hs1 : s ≤ 1 := (div_le_one hspan).mpr (by linarith [hf.1])
    refine ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, by ring, ?_⟩
    have hspan' : forwardExtParam P u v - backwardExtParam P u v ≠ 0 := hspan.ne'
    apply plane_ext <;>
      · simp only [maxSegmentEndpoints, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, s, tNeg, tPos]
        field_simp [hspan']
        have ha' : a = 1 - b := by linarith
        rw [ha']
        ring
  · rintro x ⟨a, b, ha, hb0, hab, rfl⟩
    let s : ℝ := a * tNeg + b * tPos
    have hxeq : a • (maxSegmentEndpoints P u v).1 + b • (maxSegmentEndpoints P u v).2 =
        u + s • (v - u) := by
      apply plane_ext <;>
        · simp only [maxSegmentEndpoints, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, s, tNeg, tPos]
          have ha' : a = 1 - b := by linarith
          rw [ha']
          ring
    rw [hxeq]
    by_cases hs0 : s ≤ 0
    · exact hb.2 s ⟨by dsimp only [s]; nlinarith [hb.1, hf.1], by linarith⟩
    · exact hf.2 s ⟨by linarith, by dsimp only [s]; nlinarith [hb.1, hf.1]⟩

/-! ### Frontier of a `PolygonWithHoles` -/

/-- The frontier of any `SimplePolygon`'s filled region is contained in its boundary. -/
theorem SimplePolygon.frontier_region_subset_boundary {n : ℕ} (P : SimplePolygon n) :
    frontier P.region ⊆ P.boundary := by
  intro x hx
  have hreg_closed : IsClosed P.region := P.isClosed_region
  have hxR : x ∈ P.region := by simpa [hreg_closed.closure_eq] using hx.1
  by_contra hxB
  have hopen : IsOpen (P.region \ P.boundary) := by
    rw [P.region_eq_filledHull]
    exact P.isClosed_boundary.isOpen_filledHull_sdiff
  have hxInt : x ∈ interior P.region :=
    mem_interior.mpr ⟨P.region \ P.boundary, sdiff_subset, hopen, ⟨hxR, hxB⟩⟩
  exact hx.2 hxInt

/-- The frontier of any `PolygonWithHoles`'s region is contained in its boundary. -/
theorem PolygonWithHoles.frontier_region_subset_boundary (P : PolygonWithHoles) :
    frontier P.region ⊆ P.boundary := by
  intro x hx
  have hxR : x ∈ P.region := by simpa [P.isClosed_region.closure_eq] using hx.1
  have hxR' := (PolygonWithHoles.mem_region_iff P).mp hxR
  by_contra hxB
  rw [PolygonWithHoles.mem_boundary_iff] at hxB
  push Not at hxB
  have hx_not_outerB : x ∉ P.outer.boundary := hxB.1
  have hx_not_holeB : ∀ j : Fin P.holeCount, x ∉ (P.hole j).boundary := hxB.2
  have hx_outer_int : x ∈ interior P.outer.region := by
    by_contra hnot
    exact hx_not_outerB (P.outer.frontier_region_subset_boundary
      ⟨subset_closure hxR'.1, hnot⟩)
  have hx_not_hole_reg : ∀ j : Fin P.holeCount, x ∉ (P.hole j).region := by
    intro j hxj
    exact hx_not_holeB j ((P.hole j).frontier_region_subset_boundary
      ⟨subset_closure hxj, hxR'.2 j⟩)
  have hopen_U : IsOpen (interior P.outer.region ∩ ⋂ j : Fin P.holeCount, (P.hole j).regionᶜ) :=
    isOpen_interior.inter (isOpen_iInter_of_finite fun j ↦ (P.hole j).isClosed_region.isOpen_compl)
  have hU_sub : interior P.outer.region ∩ ⋂ j : Fin P.holeCount, (P.hole j).regionᶜ ⊆ P.region := by
    intro y ⟨hyO, hyH⟩
    rw [PolygonWithHoles.mem_region_iff]
    refine ⟨interior_subset hyO, fun j hyj ↦ ?_⟩
    have hyc : y ∉ (P.hole j).region := mem_iInter.mp hyH j
    exact hyc (interior_subset hyj)
  have hx_int : x ∈ interior P.region :=
    mem_interior.mpr ⟨_, hU_sub, hopen_U, ⟨hx_outer_int, mem_iInter.mpr hx_not_hole_reg⟩⟩
  exact hx.2 hx_int

/-! ### Candidate Point Sets `S₁` and `S₂` (`main.tex`, lines 199–200) -/

/-- **Candidate set `S₁`** (`main.tex`, Section 2, line 199): the finite set of endpoints of
the largest segments inside `P` containing each boundary edge of `P`. -/
noncomputable def candidateSetS1 (P : PolygonWithHoles) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact Finset.univ.biUnion fun e : P.EdgeIndex ↦
    let ep := maxSegmentEndpoints P.region (P.edgeEndpoints e).1 (P.edgeEndpoints e).2
    {ep.1, ep.2}

/-- Every point in `S₁` lies in `P.region`. -/
theorem candidateSetS1_subset_region (P : PolygonWithHoles) :
    (candidateSetS1 P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P.region := by
  classical
  intro p hp
  simp only [candidateSetS1, Finset.coe_biUnion, Finset.coe_univ, mem_iUnion,
    Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with ⟨e, -, rfl | rfl⟩
  · have hfr := (backwardExtEndpoint_mem_frontier P.isCompact_region (P.edgeEndpoints_ne e)
      (P.edgeSegment_eq e ▸ P.edgeSegment_subset_region e)).1
    simpa [P.isClosed_region.closure_eq] using hfr.1
  · have hfr := (forwardExtEndpoint_mem_frontier P.isCompact_region (P.edgeEndpoints_ne e)
      (P.edgeSegment_eq e ▸ P.edgeSegment_subset_region e)).1
    simpa [P.isClosed_region.closure_eq] using hfr.1

/-- **Cardinality bound `|S₁| ≤ 2|V|` (`main.tex`, Section 2, line 199)**. -/
theorem card_candidateSetS1_le (P : PolygonWithHoles) :
    (candidateSetS1 P).card ≤ 2 * P.vertexFinset.card := by
  classical
  rw [← P.card_edgeIndex_eq_card_vertexFinset]
  calc (candidateSetS1 P).card
      ≤ ∑ e : P.EdgeIndex,
          ({(maxSegmentEndpoints P.region (P.edgeEndpoints e).1 (P.edgeEndpoints e).2).1,
            (maxSegmentEndpoints P.region (P.edgeEndpoints e).1 (P.edgeEndpoints e).2).2} :
            Finset _).card := Finset.card_biUnion_le
    _ ≤ ∑ _e : P.EdgeIndex, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = 2 * Fintype.card P.EdgeIndex := by simp [mul_comm]

/-- Unique intersection point of the supporting lines of two segments `(u₁, v₁)` and
`(u₂, v₂)`, returning `none` if the lines are parallel (`planarDet = 0`). -/
noncomputable def lineInter? (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    Option (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact
    let D := planarDet (v₁ - u₁) (v₂ - u₂)
    if D = 0 then none
    else some (u₁ + (planarDet (u₂ - u₁) (v₂ - u₂) / D) • (v₁ - u₁))

/-- Symmetry of `lineInter?` in its two segment arguments. -/
theorem lineInter?_symm (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    lineInter? u₁ v₁ u₂ v₂ = lineInter? u₂ v₂ u₁ v₁ := by
  classical
  unfold lineInter?
  have hD : planarDet (v₂ - u₂) (v₁ - u₁) = -planarDet (v₁ - u₁) (v₂ - u₂) := by
    rw [planarDet_eq, planarDet_eq]; simp only [PiLp.sub_apply]; ring
  by_cases h0 : planarDet (v₁ - u₁) (v₂ - u₂) = 0
  · have h0' : planarDet (v₂ - u₂) (v₁ - u₁) = 0 := by linarith
    simp [h0, h0']
  · have h0' : planarDet (v₂ - u₂) (v₁ - u₁) ≠ 0 := by intro h; apply h0; linarith
    simp only [h0, h0', ↓reduceIte, Option.some.injEq]
    apply plane_ext <;>
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hD]
        field_simp [h0]
        simp only [planarDet_eq, PiLp.sub_apply]
        ring

/-- If a point `p` lies on both supporting lines `u₁ + ℝ(v₁ - u₁)` and `u₂ + ℝ(v₂ - u₂)`
with non-parallel directions (`planarDet ≠ 0`), then `lineInter? u₁ v₁ u₂ v₂ = some p`. -/
theorem lineInter?_eq_some_of_mem_lines {u₁ v₁ u₂ v₂ p : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarDet (v₁ - u₁) (v₂ - u₂) ≠ 0)
    {t₁ t₂ : ℝ} (h₁ : p = u₁ + t₁ • (v₁ - u₁)) (h₂ : p = u₂ + t₂ • (v₂ - u₂)) :
    lineInter? u₁ v₁ u₂ v₂ = some p := by
  classical
  unfold lineInter?
  simp only [hdet, ↓reduceIte, Option.some.injEq]
  have h10 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (h₁.symm.trans h₂)
  have h11 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) (h₁.symm.trans h₂)
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h10 h11
  have ht₁ : planarDet (u₂ - u₁) (v₂ - u₂) / planarDet (v₁ - u₁) (v₂ - u₂) = t₁ := by
    rw [div_eq_iff hdet, planarDet_eq, planarDet_eq]
    simp only [PiLp.sub_apply]
    have hmul0 := congrArg ((v₂ 1 - u₂ 1) * ·) h10
    have hmul1 := congrArg ((v₂ 0 - u₂ 0) * ·) h11
    nlinarith
  rw [ht₁, ← h₁]

/-- **Candidate set `S₂`** (`main.tex`, Section 2, line 200): the set of intersection points
inside `P.region` of the supporting lines of pairs of boundary edges of `P`. -/
noncomputable def candidateSetS2 (P : PolygonWithHoles) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let pairs : Finset (Sym2 P.EdgeIndex) := Finset.univ.filter fun e ↦ ¬ e.IsDiag
  exact pairs.biUnion fun s ↦
    match Sym2.lift ⟨fun e₁ e₂ ↦ lineInter? (P.edgeEndpoints e₁).1 (P.edgeEndpoints e₁).2
        (P.edgeEndpoints e₂).1 (P.edgeEndpoints e₂).2,
      fun e₁ e₂ ↦ lineInter?_symm _ _ _ _⟩ s with
    | none => ∅
    | some p => if p ∈ P.region then {p} else ∅

/-- Membership characterization for `candidateSetS2`. -/
theorem mem_candidateSetS2_iff {P : PolygonWithHoles} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ candidateSetS2 P ↔
      p ∈ P.region ∧ ∃ e₁ e₂ : P.EdgeIndex, e₁ ≠ e₂ ∧
        lineInter? (P.edgeEndpoints e₁).1 (P.edgeEndpoints e₁).2
          (P.edgeEndpoints e₂).1 (P.edgeEndpoints e₂).2 = some p := by
  classical
  simp only [candidateSetS2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hnd, hp⟩
    induction s using Sym2.ind with
    | _ e₁ e₂ =>
      have hne : e₁ ≠ e₂ := by simpa [Sym2.mk_isDiag_iff] using hnd
      simp only [Sym2.lift_mk] at hp
      cases h : lineInter? (P.edgeEndpoints e₁).1 (P.edgeEndpoints e₁).2
          (P.edgeEndpoints e₂).1 (P.edgeEndpoints e₂).2 with
      | none => simp [h] at hp
      | some q =>
        simp only [h] at hp
        split_ifs at hp with hq
        · rcases Finset.mem_singleton.mp hp with rfl
          exact ⟨hq, e₁, e₂, hne, h⟩
        · simp at hp
  · rintro ⟨hpP, e₁, e₂, hne, hinter⟩
    refine ⟨s(e₁, e₂), by simpa [Sym2.mk_isDiag_iff] using hne, ?_⟩
    simp [Sym2.lift_mk, hinter, hpP]

/-- **Cardinality bound `|S₂| ≤ |V|.choose 2` (`main.tex`, Section 2, line 200)**:
the number of pairwise line-intersection points is bounded by `|V| choose 2` (hence `≤ |V|²`). -/
theorem card_candidateSetS2_le (P : PolygonWithHoles) :
    (candidateSetS2 P).card ≤ P.vertexFinset.card.choose 2 := by
  classical
  let pairs : Finset (Sym2 P.EdgeIndex) := Finset.univ.filter fun e ↦ ¬ e.IsDiag
  let interOf : Sym2 P.EdgeIndex → Finset (EuclideanSpace ℝ (Fin 2)) := fun s ↦
    match Sym2.lift ⟨fun e₁ e₂ ↦
        lineInter? (P.edgeEndpoints e₁).1 (P.edgeEndpoints e₁).2
          (P.edgeEndpoints e₂).1 (P.edgeEndpoints e₂).2,
      fun e₁ e₂ ↦ lineInter?_symm _ _ _ _⟩ s with
    | none => ∅
    | some p => if p ∈ P.region then {p} else ∅
  have hEqS2 : candidateSetS2 P = pairs.biUnion interOf := rfl
  have hle_pairs : (candidateSetS2 P).card ≤ pairs.card := by
    rw [hEqS2]
    calc (pairs.biUnion interOf).card
        ≤ ∑ s ∈ pairs, (interOf s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ pairs, 1 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          dsimp only [interOf]
          cases Sym2.lift ⟨fun e₁ e₂ ↦
            lineInter? (P.edgeEndpoints e₁).1 (P.edgeEndpoints e₁).2
              (P.edgeEndpoints e₂).1 (P.edgeEndpoints e₂).2,
            fun e₁ e₂ ↦ lineInter?_symm _ _ _ _⟩ s with
          | none => simp
          | some p => dsimp only; split_ifs <;> simp
      _ = pairs.card := by simp
  have hpairs_card : pairs.card = (Fintype.card P.EdgeIndex).choose 2 := by
    have h1 : pairs = (Finset.univ : Finset (Sym2 P.EdgeIndex)) \
        (Finset.univ : Finset P.EdgeIndex).image Sym2.diag := by
      ext s
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · intro hnd ⟨a, ha⟩
        exact hnd (ha ▸ Sym2.mk_isDiag_iff.mpr rfl)
      · intro hnot hdiag
        induction s using Sym2.ind with
        | _ a b =>
          have hab : a = b := Sym2.mk_isDiag_iff.mp hdiag
          subst hab
          exact hnot ⟨a, rfl⟩
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_image_of_injective _ Sym2.diag_injective, Finset.card_univ, Sym2.card]
    generalize Fintype.card P.EdgeIndex = N
    rw [Nat.choose_two_right, Nat.choose_two_right]
    cases N with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      omega
  rw [← P.card_edgeIndex_eq_card_vertexFinset]
  exact hle_pairs.trans hpairs_card.le

private lemma simplePolygon_nonparallel_consec {n : ℕ} (Q : SimplePolygon n)
    (i : Fin n) :
    planarDet (Q.toPolygon (finRotate n i) - Q.toPolygon i)
      (Q.toPolygon (finRotate n (finRotate n i)) - Q.toPolygon (finRotate n i)) ≠ 0 := by
  let _ := Q.neZero
  have hind := Q.hasNondegenerateVertices i
  have h1 : finRotate n i = i + 1 := finRotate_apply i
  have h11 : (1 : Fin n) + 1 = 2 := by
    have h3 := Q.three_le_vertices
    ext
    rw [Fin.val_add]
    change (1 % n + 1 % n) % n = 2 % n
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h2 : finRotate n (i + 1) = i + 2 := by
    rw [finRotate_apply, add_assoc, h11]
  rw [h1, h2]
  intro hdet
  have hne : Q.toPolygon (i + 1) ≠ Q.toPolygon i := by
    rw [← h1]
    exact (Q.hasNondegenerateVertices.hasNondegenerateEdges i).symm
  have hne01 :
      Q.toPolygon (i + 1) 0 - Q.toPolygon i 0 ≠ 0 ∨
        Q.toPolygon (i + 1) 1 - Q.toPolygon i 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (plane_ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  have hcol : ∃ t : ℝ,
      Q.toPolygon (i + 2) - Q.toPolygon (i + 1) =
        t • (Q.toPolygon (i + 1) - Q.toPolygon i) := by
    rcases hne01 with h0 | h1'
    · refine ⟨(Q.toPolygon (i + 2) 0 - Q.toPolygon (i + 1) 0) /
          (Q.toPolygon (i + 1) 0 - Q.toPolygon i 0), plane_ext ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [planarDet_eq] at hdet; simp only [PiLp.sub_apply] at hdet
        field_simp [h0]; linarith
    · refine ⟨(Q.toPolygon (i + 2) 1 - Q.toPolygon (i + 1) 1) /
          (Q.toPolygon (i + 1) 1 - Q.toPolygon i 1), plane_ext ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [planarDet_eq] at hdet; simp only [PiLp.sub_apply] at hdet
        field_simp [h1']; linarith
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1']
  rcases hcol with ⟨t, ht⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)).mp hind
  have hzero := (Fintype.linearIndependent_iff.mp hli)
    (fun k : {x : Fin 3 // x ≠ 0} ↦ if k.1 = 1 then (1 + t) else (-1 : ℝ))
  have hsum : ∑ k : {x : Fin 3 // x ≠ 0},
      (if k.1 = 1 then (1 + t) else (-1 : ℝ)) •
        (![Q.toPolygon i, Q.toPolygon (i + 1), Q.toPolygon (i + 2)] k.1 -ᵥ
          ![Q.toPolygon i, Q.toPolygon (i + 1), Q.toPolygon (i + 2)] 0) = 0 := by
    have hsplit : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨k, hk⟩; fin_cases k <;> simp at hk ⊢
    rw [hsplit, Finset.sum_pair (by decide)]
    simp only [↓reduceIte, Fin.isValue, vsub_eq_sub, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, show (2 : Fin 3) ≠ 1 by decide]
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
    have h1' := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ht
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1'
    apply plane_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] <;>
      linarith
  have h2zero := hzero hsum ⟨2, by decide⟩
  simp at h2zero

private lemma mem_candidateSetS2_of_endpoint {P : PolygonWithHoles} (e : P.EdgeIndex)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hp_line : p = (P.edgeEndpoints e).1 + t • ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1))
    (hp_fr : p ∈ frontier P.region)
    (hdir : EuclideanSpace ℝ (Fin 2)) (hdir_eq : hdir =
      (P.edgeEndpoints e).2 - (P.edgeEndpoints e).1 ∨
      hdir = -((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1))
    (hno_ext : ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioc (0 : ℝ) δ, p + ε • hdir ∉ P.region) :
    p ∈ candidateSetS2 P := by
  have hp_reg : p ∈ P.region := by simpa [P.isClosed_region.closure_eq] using hp_fr.1
  have hp_bdry : p ∈ P.boundary := P.frontier_region_subset_boundary hp_fr
  -- Find an edge `e'` of `P` containing `p`.
  have hex_edge : ∃ e' : P.EdgeIndex, p ∈ P.edgeSegment e' := by
    rcases (PolygonWithHoles.mem_boundary_iff P).mp hp_bdry with hpO | ⟨j, hj⟩
    · rcases (SimplePolygon.mem_boundary_iff P.outer).mp hpO with ⟨i, hi⟩
      exact ⟨Sum.inl i, by rwa [PolygonWithHoles.edgeSegment_inl]⟩
    · rcases (SimplePolygon.mem_boundary_iff (P.hole j)).mp hj with ⟨i, hi⟩
      exact ⟨Sum.inr ⟨j, i⟩, by rwa [PolygonWithHoles.edgeSegment_inr]⟩
  rcases hex_edge with ⟨e', hpe'⟩
  -- Helper: given an edge `e''` containing `p` and not parallel to `e`, `p ∈ candidateSetS2 P`.
  have finish : ∀ e'' : P.EdgeIndex, p ∈ P.edgeSegment e'' →
      planarDet ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1)
        ((P.edgeEndpoints e'').2 - (P.edgeEndpoints e'').1) ≠ 0 →
      p ∈ candidateSetS2 P := by
    intro e'' hpe'' hdet
    have hne_ee : e ≠ e'' := by
      rintro rfl
      apply hdet
      rw [planarDet_eq]; ring
    rw [P.edgeSegment_eq] at hpe''
    rcases hpe'' with ⟨a, b, _, _, hab, hpeq⟩
    have hp_line2 : p = (P.edgeEndpoints e'').1 +
        b • ((P.edgeEndpoints e'').2 - (P.edgeEndpoints e'').1) := by
      rw [← hpeq]
      have ha' : a = 1 - b := by linarith
      apply plane_ext <;>
        · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha']
          ring
    exact mem_candidateSetS2_iff.mpr
      ⟨hp_reg, e, e'', hne_ee, lineInter?_eq_some_of_mem_lines hdet hp_line hp_line2⟩
  by_cases hpar : planarDet ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1)
      ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) = 0
  · -- `e'` is parallel to `e`, so `p` cannot lie in the open interior of `e'` (else `p + ε•hdir`
    -- stays in `e' ⊆ P.region` for all small `ε > 0`); hence `p` is a vertex of `e'`, where the
    -- adjacent edge of that boundary cycle is non-parallel to `e'` and hence to `e`!
    have hd_ne : (P.edgeEndpoints e).2 - (P.edgeEndpoints e).1 ≠ 0 :=
      sub_ne_zero.mpr (P.edgeEndpoints_ne e).symm
    have hd'_ne : (P.edgeEndpoints e').2 - (P.edgeEndpoints e').1 ≠ 0 :=
      sub_ne_zero.mpr (P.edgeEndpoints_ne e').symm
    have hscale : ∃ c : ℝ, c ≠ 0 ∧
        hdir = c • ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) := by
      have hne01 :
          (P.edgeEndpoints e').2 0 - (P.edgeEndpoints e').1 0 ≠ 0 ∨
            (P.edgeEndpoints e').2 1 - (P.edgeEndpoints e').1 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hd'_ne (plane_ext (by simpa using h.1) (by simpa using h.2))
      have hex_k : ∃ k : ℝ,
          (P.edgeEndpoints e).2 - (P.edgeEndpoints e).1 =
            k • ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) := by
        rcases hne01 with h0 | h1
        · refine ⟨((P.edgeEndpoints e).2 0 - (P.edgeEndpoints e).1 0) /
              ((P.edgeEndpoints e').2 0 - (P.edgeEndpoints e').1 0), plane_ext ?_ ?_⟩
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            rw [planarDet_eq] at hpar; simp only [PiLp.sub_apply] at hpar
            field_simp [h0]; linarith
        · refine ⟨((P.edgeEndpoints e).2 1 - (P.edgeEndpoints e).1 1) /
              ((P.edgeEndpoints e').2 1 - (P.edgeEndpoints e').1 1), plane_ext ?_ ?_⟩
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            rw [planarDet_eq] at hpar; simp only [PiLp.sub_apply] at hpar
            field_simp [h1]; linarith
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1]
      rcases hex_k with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := fun h0 ↦ hd_ne (by simpa [h0] using hk)
      rcases hdir_eq with rfl | rfl
      · exact ⟨k, hk_ne, hk⟩
      · exact ⟨-k, neg_ne_zero.mpr hk_ne, by rw [hk, neg_smul]⟩
    rcases hscale with ⟨c, hc_ne, hc_eq⟩
    rw [P.edgeSegment_eq] at hpe'
    rcases hpe' with ⟨a, b, ha, hb, hab, hpeq⟩
    have hp_end : p = (P.edgeEndpoints e').1 ∨ p = (P.edgeEndpoints e').2 := by
      by_contra hnot_end
      push Not at hnot_end
      have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h0 ↦ hnot_end.2 (by
        have hb1 : b = 1 := by linarith
        rw [← hpeq, ← h0, hb1]; simp))
      have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h0 ↦ hnot_end.1 (by
        have ha1 : a = 1 := by linarith
        rw [← hpeq, ← h0, ha1]; simp))
      let δ : ℝ := min a b / |c|
      have hδ_pos : 0 < δ := div_pos (lt_min ha_pos hb_pos) (abs_pos.mpr hc_ne)
      obtain ⟨ε, hε, hnotP⟩ := hno_ext δ hδ_pos
      apply hnotP
      apply P.edgeSegment_subset_region e'
      rw [P.edgeSegment_eq]
      have hεc_abs : |ε * c| ≤ min a b := by
        rw [abs_mul, abs_of_pos hε.1]
        calc ε * |c| ≤ (min a b / |c|) * |c| := mul_le_mul_of_nonneg_right hε.2 (abs_nonneg c)
          _ = min a b := div_mul_cancel₀ _ (abs_ne_zero.mpr hc_ne)
      have h1 : 0 ≤ a - ε * c := by
        have := (abs_le.mp hεc_abs).2
        linarith [min_le_left a b]
      have h2 : 0 ≤ b + ε * c := by
        have := (abs_le.mp hεc_abs).1
        linarith [min_le_right a b]
      refine ⟨a - ε * c, b + ε * c, h1, h2, by linarith, ?_⟩
      rw [← hpeq, hc_eq]
      apply plane_ext <;>
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    -- Pick the adjacent edge `e''` of `e'` sharing the endpoint `p`.
    have hdet_transfer : ∀ w : EuclideanSpace ℝ (Fin 2),
        planarDet ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) w ≠ 0 →
        planarDet ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1) w ≠ 0 := by
      intro w hw h0
      apply hw
      rcases hdir_eq with hd1 | hd2
      · have hrel : (P.edgeEndpoints e).2 - (P.edgeEndpoints e).1 =
            c • ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) := hd1 ▸ hc_eq
        have hcalc : planarDet ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1) w =
            c * planarDet ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) w := by
          rw [hrel, planarDet_eq, planarDet_eq]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcalc] at h0
        exact (mul_eq_zero.mp h0).resolve_left hc_ne
      · have hrel : (P.edgeEndpoints e).2 - (P.edgeEndpoints e).1 =
            (-c) • ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) := by
          have := congrArg Neg.neg (hd2 ▸ hc_eq)
          simpa [neg_smul] using this
        have hcalc : planarDet ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1) w =
            (-c) * planarDet ((P.edgeEndpoints e').2 - (P.edgeEndpoints e').1) w := by
          rw [hrel, planarDet_eq, planarDet_eq]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcalc] at h0
        exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hc_ne)
    cases e' with
    | inl i =>
      rcases hp_end with rfl | rfl
      · let iPrev := (finRotate P.outerCount).symm i
        have hrot : finRotate P.outerCount iPrev = i := (finRotate P.outerCount).apply_symm_apply i
        refine finish (Sum.inl iPrev) ?_ ?_
        · rw [PolygonWithHoles.edgeSegment_inl, PolygonWithHoles.edgeEndpoints_inl, hrot]
          exact right_mem_segment ℝ (P.outer.toPolygon iPrev) (P.outer.toPolygon i)
        · apply hdet_transfer
          have hnp := simplePolygon_nonparallel_consec P.outer iPrev
          rw [hrot] at hnp
          intro hzero
          apply hnp
          rw [planarDet_eq] at hzero ⊢
          simp only [PolygonWithHoles.edgeEndpoints_inl, hrot, PiLp.sub_apply] at hzero ⊢
          linarith
      · let iNext := finRotate P.outerCount i
        refine finish (Sum.inl iNext) ?_ ?_
        · rw [PolygonWithHoles.edgeSegment_inl, PolygonWithHoles.edgeEndpoints_inl]
          exact left_mem_segment ℝ (P.outer.toPolygon iNext)
            (P.outer.toPolygon (finRotate P.outerCount iNext))
        · apply hdet_transfer
          simpa only [PolygonWithHoles.edgeEndpoints_inl] using
            simplePolygon_nonparallel_consec P.outer i
    | inr ji =>
      rcases ji with ⟨j, i⟩
      rcases hp_end with rfl | rfl
      · let iPrev := (finRotate (P.holeSize j)).symm i
        have hrot : finRotate (P.holeSize j) iPrev = i :=
          (finRotate (P.holeSize j)).apply_symm_apply i
        refine finish (Sum.inr ⟨j, iPrev⟩) ?_ ?_
        · rw [PolygonWithHoles.edgeSegment_inr, PolygonWithHoles.edgeEndpoints_inr, hrot]
          exact right_mem_segment ℝ ((P.hole j).toPolygon iPrev) ((P.hole j).toPolygon i)
        · apply hdet_transfer
          have hnp := simplePolygon_nonparallel_consec (P.hole j) iPrev
          rw [hrot] at hnp
          intro hzero
          apply hnp
          rw [planarDet_eq] at hzero ⊢
          simp only [PolygonWithHoles.edgeEndpoints_inr, hrot, PiLp.sub_apply] at hzero ⊢
          linarith
      · let iNext := finRotate (P.holeSize j) i
        refine finish (Sum.inr ⟨j, iNext⟩) ?_ ?_
        · rw [PolygonWithHoles.edgeSegment_inr, PolygonWithHoles.edgeEndpoints_inr]
          exact left_mem_segment ℝ ((P.hole j).toPolygon iNext)
            ((P.hole j).toPolygon (finRotate (P.holeSize j) iNext))
        · apply hdet_transfer
          simpa only [PolygonWithHoles.edgeEndpoints_inr] using
            simplePolygon_nonparallel_consec (P.hole j) i
  · exact finish e' hpe' hpar

/-- **Inclusion `S₁ ⊆ S₂` (`main.tex`, Section 2, line 200)**: for every polygon with holes
`P`, every maximal-segment extension endpoint in `S₁` is the intersection of two non-parallel
boundary-edge lines of `P` inside `P`. -/
theorem candidateSetS1_subset_candidateSetS2 (P : PolygonWithHoles) :
    candidateSetS1 P ⊆ candidateSetS2 P := by
  classical
  intro p hp
  simp only [candidateSetS1, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨e, rfl | rfl⟩
  · have hfr := backwardExtEndpoint_mem_frontier P.isCompact_region (P.edgeEndpoints_ne e)
      (P.edgeSegment_eq e ▸ P.edgeSegment_subset_region e)
    refine mem_candidateSetS2_of_endpoint e rfl hfr.1
      (-((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1)) (Or.inr rfl) ?_
    intro δ hδ
    obtain ⟨ε, hε, hnot⟩ := hfr.2 δ hδ
    refine ⟨ε, hε, ?_⟩
    convert hnot using 1
    simp [smul_neg, sub_eq_add_neg]
  · have hfr := forwardExtEndpoint_mem_frontier P.isCompact_region (P.edgeEndpoints_ne e)
      (P.edgeSegment_eq e ▸ P.edgeSegment_subset_region e)
    exact mem_candidateSetS2_of_endpoint e rfl hfr.1
      ((P.edgeEndpoints e).2 - (P.edgeEndpoints e).1) (Or.inl rfl) hfr.2

/-! ### Polygon-Relative Candidate Sets `S₁(C)` and `S₂(C)` (`main.tex`, line 205) -/

/-- Polygon-relative candidate set `S₁(C)` (`main.tex`, Section 2, line 205): endpoints of
maximal segments in `P` containing each edge of `C`. -/
noncomputable def polyCandidateSetS1 (P : Set (EuclideanSpace ℝ (Fin 2)))
    (edges : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact edges.biUnion fun e ↦
    let ep := maxSegmentEndpoints P e.1 e.2
    {ep.1, ep.2}

/-- Polygon-relative candidate set `S₂(C)` (`main.tex`, Section 2, line 205): union of
`S₁(C)` and all pairwise supporting-line intersection points of edges of `C` that lie in `P`. -/
noncomputable def polyCandidateSetS2 (P : Set (EuclideanSpace ℝ (Fin 2)))
    (edges : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let pairs : Finset (Sym2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    edges.offDiag.image (fun p ↦ s(p.1, p.2))
  let inters : Finset (EuclideanSpace ℝ (Fin 2)) :=
    pairs.biUnion fun s ↦
      match Sym2.lift ⟨fun e₁ e₂ ↦ lineInter? e₁.1 e₁.2 e₂.1 e₂.2,
        fun e₁ e₂ ↦ lineInter?_symm _ _ _ _⟩ s with
      | none => ∅
      | some p => if p ∈ P then {p} else ∅
  exact polyCandidateSetS1 P edges ∪ inters

/-- Linear size bound `|S₁(C)| ≤ 2 |E(C)|` (`main.tex`, Section 2, line 205). -/
theorem card_polyCandidateSetS1_le (P : Set (EuclideanSpace ℝ (Fin 2)))
    (edges : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    (polyCandidateSetS1 P edges).card ≤ 2 * edges.card := by
  classical
  calc (polyCandidateSetS1 P edges).card
      ≤ ∑ e ∈ edges, ({(maxSegmentEndpoints P e.1 e.2).1,
          (maxSegmentEndpoints P e.1 e.2).2} : Finset _).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ edges, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = 2 * edges.card := by simp [mul_comm]

/-- `S₁(C) ⊆ S₂(C)` by definition (`main.tex`, Section 2, line 205). -/
theorem polyCandidateSetS1_subset_S2 (P : Set (EuclideanSpace ℝ (Fin 2)))
    (edges : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    polyCandidateSetS1 P edges ⊆ polyCandidateSetS2 P edges := by
  classical
  exact Finset.subset_union_left

/-- Quadratic size bound `|S₂(C)| ≤ 2 |E(C)| + |E(C)|.choose 2`
(`main.tex`, Section 2, line 205: `|S₂(C)| = O(|C|²)`). -/
theorem card_polyCandidateSetS2_le (P : Set (EuclideanSpace ℝ (Fin 2)))
    (edges : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    (polyCandidateSetS2 P edges).card ≤ 2 * edges.card + edges.card.choose 2 := by
  classical
  let pairs : Finset (Sym2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    edges.offDiag.image (fun p ↦ s(p.1, p.2))
  let interOf : Sym2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2)) := fun s ↦
    match Sym2.lift ⟨fun e₁ e₂ ↦ lineInter? e₁.1 e₁.2 e₂.1 e₂.2,
      fun e₁ e₂ ↦ lineInter?_symm _ _ _ _⟩ s with
    | none => ∅
    | some p => if p ∈ P then {p} else ∅
  let inters : Finset (EuclideanSpace ℝ (Fin 2)) := pairs.biUnion interOf
  have hpairs_le : pairs.card ≤ edges.card.choose 2 := by
    let pairOf : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        Sym2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := fun t ↦
      if h : t.card = 2 then
        let a := (Finset.card_eq_two.mp h).choose
        let b := (Finset.card_eq_two.mp h).choose_spec.choose
        s(a, b)
      else s((0, 0), (0, 0))
    have hsub : pairs ⊆ (edges.powersetCard 2).image pairOf := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨e₁, e₂⟩, hmem, rfl⟩
      rcases Finset.mem_offDiag.mp hmem with ⟨he₁, he₂, hne⟩
      refine Finset.mem_image.mpr ⟨{e₁, e₂},
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset he₁ (Finset.singleton_subset_iff.mpr he₂),
          Finset.card_pair hne⟩, ?_⟩
      have hcard : ({e₁, e₂} : Finset _).card = 2 := Finset.card_pair hne
      simp only [pairOf, hcard, ↓reduceDIte]
      have hspec := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec
      let a := (Finset.card_eq_two.mp hcard).choose
      let b := (Finset.card_eq_two.mp hcard).choose_spec.choose
      have heq : ({e₁, e₂} : Finset _) = {a, b} := hspec.2
      have ha : a = e₁ ∨ a = e₂ := by
        have : a ∈ ({e₁, e₂} : Finset _) := heq ▸ Finset.mem_insert_self a {b}
        simpa using this
      have hb : b = e₁ ∨ b = e₂ := by
        have : b ∈ ({e₁, e₂} : Finset _) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simpa using this
      change s(a, b) = s(e₁, e₂)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hspec.1 (ha.trans hb.symm)).elim
      · rw [ha, hb]
      · rw [ha, hb, Sym2.eq_swap]
      · exact (hspec.1 (ha.trans hb.symm)).elim
    calc pairs.card
        ≤ ((edges.powersetCard 2).image pairOf).card := Finset.card_le_card hsub
      _ ≤ (edges.powersetCard 2).card := Finset.card_image_le
      _ = edges.card.choose 2 := Finset.card_powersetCard 2 edges
  have hinters_le : inters.card ≤ pairs.card := by
    calc inters.card
        ≤ ∑ s ∈ pairs, (interOf s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ pairs, 1 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          dsimp only [interOf]
          cases Sym2.lift ⟨fun (e₁ e₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
            lineInter? e₁.1 e₁.2 e₂.1 e₂.2, fun e₁ e₂ ↦ lineInter?_symm _ _ _ _⟩ s with
          | none => simp
          | some p => dsimp only; split_ifs <;> simp
      _ = pairs.card := by simp
  have hEq : polyCandidateSetS2 P edges = polyCandidateSetS1 P edges ∪ inters := rfl
  rw [hEq]
  calc (polyCandidateSetS1 P edges ∪ inters).card
      ≤ (polyCandidateSetS1 P edges).card + inters.card := Finset.card_union_le _ _
    _ ≤ 2 * edges.card + edges.card.choose 2 :=
        Nat.add_le_add (card_polyCandidateSetS1_le P edges) (hinters_le.trans hpairs_le)

/-! ### Bloating Procedure (`main.tex`, lines 205–208) -/

/-- One bloating step (`main.tex`, Section 2, line 205): try inserting `s` into convex
polygon `C` and taking the convex hull, keeping the enlarged polygon iff it remains inside `P`. -/
noncomputable def bloatStep (P C : Set (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if convexHull ℝ (insert s C) ⊆ P then convexHull ℝ (insert s C) else C

/-- Iterative bloating of a convex polygon `C` inside `P` along a sequence `order` of
candidate points (`main.tex`, Section 2, lines 205–208). -/
noncomputable def bloat (P C : Set (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))
  | [] => C
  | s :: rest => bloat P (bloatStep P C s) rest

/-- Each bloating step enlarges `C` (monotonically). -/
theorem subset_bloatStep (P C : Set (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) :
    C ⊆ bloatStep P C s := by
  classical
  unfold bloatStep
  split_ifs
  · exact (subset_insert s C).trans (subset_convexHull ℝ _)
  · exact Subset.rfl

/-- Bloating always contains the initial polygon `C`. -/
theorem subset_bloat (P C : Set (EuclideanSpace ℝ (Fin 2)))
    (order : List (EuclideanSpace ℝ (Fin 2))) :
    C ⊆ bloat P C order := by
  induction order generalizing C with
  | nil => exact Subset.rfl
  | cons s rest ih => exact (subset_bloatStep P C s).trans (ih _)

/-- Bloating preserves containment inside `P`. -/
theorem bloat_subset {P C : Set (EuclideanSpace ℝ (Fin 2))} (hCP : C ⊆ P)
    (order : List (EuclideanSpace ℝ (Fin 2))) :
    bloat P C order ⊆ P := by
  induction order generalizing C with
  | nil => exact hCP
  | cons s rest ih =>
      apply ih
      classical
      unfold bloatStep
      split_ifs with h
      · exact h
      · exact hCP

/-- Bloating preserves the convex-polygon property. -/
theorem isConvexPolygon_bloat {P C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsConvexPolygon C)
    (order : List (EuclideanSpace ℝ (Fin 2))) :
    IsConvexPolygon (bloat P C order) := by
  induction order generalizing C with
  | nil => exact hC
  | cons s rest ih =>
      apply ih
      classical
      unfold bloatStep
      split_ifs
      · exact hC.convexHull_insert s
      · exact hC

/-- If `C = convexHull ℝ R` with `R ⊆ S` and all points in `order` lie in `S`, then
`bloat P C order` is also the convex hull of a finite subset of `S`. -/
theorem bloat_vertices_subset {P S C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : ∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
      (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
        convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = C)
    {order : List (EuclideanSpace ℝ (Fin 2))} (hord : ∀ s ∈ order, s ∈ S) :
    ∃ R' : Finset (EuclideanSpace ℝ (Fin 2)),
      (R' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
        convexHull ℝ (R' : Set (EuclideanSpace ℝ (Fin 2))) = bloat P C order := by
  induction order generalizing C with
  | nil => exact hC
  | cons s rest ih =>
      apply ih _ (fun x hx ↦ hord x (List.mem_cons_of_mem s hx))
      classical
      unfold bloatStep
      split_ifs
      · rcases hC with ⟨R, hRS, rfl⟩
        refine ⟨insert s R, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact insert_subset (hord s (List.mem_cons_self ..)) hRS
        · rw [Finset.coe_insert]
          apply Subset.antisymm
          · exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))
          · refine convexHull_min ?_ (convex_convexHull ℝ _)
            intro x hx
            rcases mem_insert_iff.mp hx with rfl | hxC
            · exact subset_convexHull ℝ _ (mem_insert _ _)
            · exact convexHull_mono (subset_insert s _) hxC
      · exact hC

/-- **Bloating maximality theorem (`main.tex`, Section 2, line 205)**:
bloating any convex polygon `C ⊆ P` with vertices in `S` over **any** ordering `order` that
visits every element of `S` (and only elements of `S`) produces an `S`-maximal convex polygon
in `P`. -/
theorem isSMaximalConvexPolygon_bloat {P S C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : ∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
      (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
        convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = C)
    (hCP : C ⊆ P)
    {order : List (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ s ∈ order, s ∈ S) (hcov : ∀ s ∈ S, s ∈ order) :
    IsSMaximalConvexPolygon P S (bloat P C order) := by
  rw [isSMaximalConvexPolygon_iff]
  refine ⟨bloat_vertices_subset hC hsub, bloat_subset hCP order, fun s hsS hins ↦ ?_⟩
  have hs_ord : s ∈ order := hcov s hsS
  have hstep : ∀ (L : List (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2))),
      s ∈ L → convexHull ℝ (insert s (bloat P D L)) ⊆ P → s ∈ bloat P D L := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons a rest ih =>
        intro D hsL hfin
        rcases List.mem_cons.mp hsL with rfl | hs_rest
        · have hD_sub : D ⊆ bloat P (bloatStep P D s) rest :=
            (subset_bloatStep P D s).trans (subset_bloat P _ rest)
          have hinsD : convexHull ℝ (insert s D) ⊆ P :=
            (convexHull_mono (insert_subset_insert hD_sub)).trans hfin
          have hstep_eq : bloatStep P D s = convexHull ℝ (insert s D) := by
            classical
            unfold bloatStep
            simp [hinsD]
          have hs_in : s ∈ bloatStep P D s := by
            rw [hstep_eq]
            exact subset_convexHull ℝ _ (mem_insert s D)
          exact subset_bloat P (bloatStep P D s) rest hs_in
        · exact ih (bloatStep P D a) hs_rest hfin
  exact hstep order C hs_ord hins

/-- Collection obtained by bloating each polygon of `𝒯` across `r` candidate orderings
(`main.tex`, Section 2, lines 207–208). -/
noncomputable def replicatedBloat (P : Set (EuclideanSpace ℝ (Fin 2)))
    (𝒯 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) (r : ℕ)
    (orders : Set (EuclideanSpace ℝ (Fin 2)) → Fin r → List (EuclideanSpace ℝ (Fin 2))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact 𝒯.biUnion fun T ↦ Finset.univ.image fun k : Fin r ↦ bloat P T (orders T k)

/-- **Triangulation-replication bloating collection theorem (`main.tex`, Section 2,
lines 207–208)**: bloating every polygon of a convex cover `𝒯` (such as a constrained
Delaunay triangulation) across `r ≥ 1` independent candidate orderings yields a valid
collection covering `P`. -/
theorem isConvexCover_replicatedBloat {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒯 : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (h𝒯 : IsConvexCover P 𝒯)
    {r : ℕ} (hr : 0 < r)
    (orders : Set (EuclideanSpace ℝ (Fin 2)) → Fin r → List (EuclideanSpace ℝ (Fin 2))) :
    IsConvexCover P (replicatedBloat P 𝒯 r orders) := by
  classical
  have h𝒯' := isConvexCover_iff.mp h𝒯
  rw [isConvexCover_iff]
  constructor
  · intro C hC
    simp only [replicatedBloat, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and] at hC
    rcases hC with ⟨T, hT, k, rfl⟩
    exact ⟨isConvexPolygon_bloat (h𝒯'.1 T hT).1 _, bloat_subset (h𝒯'.1 T hT).2 _⟩
  · intro x hx
    have hxU : x ∈ ⋃ T ∈ 𝒯, T := h𝒯'.2 hx
    rcases mem_iUnion₂.mp hxU with ⟨T, hT, hxT⟩
    let k₀ : Fin r := ⟨0, hr⟩
    refine mem_iUnion₂.mpr ⟨bloat P T (orders T k₀), ?_, subset_bloat P T _ hxT⟩
    exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, rfl⟩⟩

end Papers.arxiv_2303_07696

end

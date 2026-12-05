module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, "On a Subset Metric",
arXiv:2302.13433 (2023-02-26), https://arxiv.org/abs/2302.13433. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Topology.SubsetMetric.Basic
public import PaperLib.Topology.SubsetMetric.Defs
public import PaperLib.Topology.SubsetMetric.Metric

/-!
# Errata Witnesses and Proof-Step Counterexamples

This module provides compiling Lean counterexamples on genuine bounded metric spaces satisfying
every standing and local assumption of Castro, Chang, Ha, Hall, and Maharaj,
*On a Subset Metric* (`arXiv:2302.13433`), together with the minor proof-step witnesses noted
in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2302.13433».erratum_theorem1_singleton_zero_weight`: on the one-point bounded
  metric space `Unit` with `M ≡ 0` (which matches both constant diameter and `supDistWeight`),
  `subsetDist M ∅ {()} = 0` even though `∅ ≠ {()}`, and the alternating sequence
  `A n := if Even n then ∅ else {()}` is Cauchy in the subset pseudometric while its
  cardinalities oscillate between `0` and `1`.
- `Papers.«arxiv-2302.13433».erratum_section1_oneVertexGraph_zero_weight`: on the one-vertex finite
  connected graph `⊤ : SimpleGraph Unit`, `supDistWeight` and `diam` vanish identically on
  `SimpleGraph.WithGraphDist G`, and `subsetDist supDistWeight ∅ {WithGraphDist.ofVert ()} = 0`
  despite `∅ ≠ {WithGraphDist.ofVert ()}`.
- `Papers.«arxiv-2302.13433».erratum_remark3_discrete_incomplete`: on the nontrivial bounded
  discrete metric space `{(n + 1)⁻¹ : ℝ | n : ℕ}` with constant weight `M ≡ 1`, `Finset` fails to
  be complete under the subset metric.
- `Papers.«arxiv-2302.13433».erratum_lemma2_proof_card_equality_witness`: on
  `SimpleGraph.WithGraphDist (⊤ : SimpleGraph (Fin 3))` with `M = supDistWeight ≡ 1`,
  `X₁ = {0}`, `X₂ = {1}`, `b = 2 ∉ X₂`, and `χ(0) = 2`, `χ` is optimal for `subsetDist`
  (`subsetDist M X₁ (insert b X₂) = injSubsetDist M χ = 2`), `X₁.card ≤ X₂.card`, and
  `¬ image χ ⊆ X₂`, yet `¬ X₂.card > X₁.card` (while `X₂ \ image χ` remains nonempty).
- `Papers.«arxiv-2302.13433».erratum_remark2_proof_strict_ineq_witness`: on `{0, 1} ⊂ ℝ`, `M 0 = 2`
  and `M 1 = 1` define an admissible subset weight satisfying `M 0 / 2 = M 1`, so strict
  inequality `M x / 2 < M y` fails while `M x / 2 ≤ M y` holds.

## Source correspondence

- `main.tex`:
  - Finite connected graph example (lines 228--229) without `|V| ≠ 1` or `M > 0`:
    `Papers.«arxiv-2302.13433».erratum_section1_oneVertexGraph_zero_weight`.
  - Theorem `\label{metric}` (lines 422--438) and Remark `\label{remark2}` (lines 538--542)
    without `|X| ≠ 1` or `M > 0`:
    `Papers.«arxiv-2302.13433».erratum_theorem1_singleton_zero_weight`.
  - Unlabelled Remark after `\label{remark2}`, first sentence (line 544):
    `Papers.«arxiv-2302.13433».erratum_remark3_discrete_incomplete`.
  - Proof step of Lemma `\label{simple}` (line 373):
    `Papers.«arxiv-2302.13433».erratum_lemma2_proof_card_equality_witness`.
  - Proof step of Remark `\label{remark2}` (line 540):
    `Papers.«arxiv-2302.13433».erratum_remark2_proof_strict_ineq_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13433

open Filter Metric SimpleGraph

/-- On the one-point bounded metric space `Unit` with `M ≡ 0` (matching both `diam` and
`supDistWeight`), `M` is an admissible subset weight, `subsetDist M ∅ {()} = 0` despite `∅ ≠ {()}`,
and the alternating sequence `A n := if Even n then ∅ else {()}` is Cauchy with non-stabilizing
cardinalities. -/
theorem erratum_theorem1_singleton_zero_weight :
    let M : Unit → ℝ := fun _ ↦ 0
    let hM : IsSubsetWeight M := isSubsetWeight_const fun _ _ ↦ by simp
    (∀ x : Unit, supDistWeight x = 0) ∧
      diam (Set.univ : Set Unit) = 0 ∧
      subsetDist M ∅ ({()} : Finset Unit) = 0 ∧
      (∅ : Finset Unit) ≠ {()} ∧
      let A : ℕ → Finset Unit := fun n ↦ if Even n then ∅ else {()}
      @CauchySeq (Finset Unit) ℕ (subsetPseudoMetricSpace hM).toUniformSpace _ A ∧
        ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ N, (A m).card ≠ (A n).card := by
  intro M hM
  obtain ⟨_, hsup, hdiam, hdist0, hne⟩ := unit_zeroWeight_not_definite
  refine ⟨hsup, hdiam, hdist0, hne, ?_⟩
  let A : ℕ → Finset Unit := fun n ↦ if Even n then ∅ else {()}
  have hzero : ∀ m n : ℕ, subsetDist M (A m) (A n) = 0 := fun m n ↦ by
    by_cases hm : Even m <;> by_cases hn : Even n <;>
      simp [A, hm, hn, M, subsetDist_empty_left, subsetDist_empty_right]
  have hCauchy : @CauchySeq (Finset Unit) ℕ (subsetPseudoMetricSpace hM).toUniformSpace _ A := by
    let _ : PseudoMetricSpace (Finset Unit) := subsetPseudoMetricSpace hM
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨0, fun m _ n _ ↦ ?_⟩
    rw [subsetPseudoMetricSpace_dist_eq, hzero m n]
    exact hε
  refine ⟨hCauchy, fun N ↦ ⟨2 * N, by omega, 2 * N + 1, by omega, ?_⟩⟩
  have heven : Even (2 * N) := ⟨N, by ring⟩
  have hodd : ¬ Even (2 * N + 1) := by
    rintro ⟨k, hk⟩
    omega
  simp [heven, hodd]

/-- On the one-vertex finite connected graph `G = ⊤ : SimpleGraph Unit`, `supDistWeight` and
`diam` vanish identically on `SimpleGraph.WithGraphDist G`, and
`subsetDist supDistWeight ∅ {WithGraphDist.ofVert ()} = 0` despite
`∅ ≠ {WithGraphDist.ofVert ()}`. -/
theorem erratum_section1_oneVertexGraph_zero_weight :
    let G : SimpleGraph Unit := ⊤
    let _ : Fact G.Connected :=
      ⟨⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩⟩
    (∀ v : G.WithGraphDist, supDistWeight v = 0) ∧
      diam (Set.univ : Set G.WithGraphDist) = 0 ∧
      subsetDist supDistWeight ∅ ({WithGraphDist.ofVert ()} : Finset G.WithGraphDist) = 0 ∧
      (∅ : Finset G.WithGraphDist) ≠ {WithGraphDist.ofVert ()} := by
  intro G _
  have hdist0 : ∀ u v : G.WithGraphDist, dist u v = 0 := fun u v ↦ by
    rw [dist_withGraphDist, Subsingleton.elim u.toVert v.toVert, realDist_self]
  have hsup : ∀ v : G.WithGraphDist, supDistWeight v = 0 := fun v ↦
    le_antisymm (csSup_le ⟨0, v, dist_self v⟩ fun _ ⟨w, hw⟩ ↦ by rw [← hw, hdist0])
      (supDistWeight_nonneg v)
  refine ⟨hsup, le_antisymm (diam_le_of_forall_dist_le le_rfl fun u _ v _ ↦ by rw [hdist0])
    diam_nonneg, ?_, by simp⟩
  rw [subsetDist_empty_left]
  simp [hsup]

/-- On the nontrivial bounded discrete metric space `{(n + 1)⁻¹ : ℝ | n : ℕ}` with constant
admissible weight `M ≡ 1`, `Finset` fails to be complete under the subset metric. -/
theorem erratum_remark3_discrete_incomplete :
    let R := {x : ℝ // ∃ n : ℕ, x = ((n : ℝ) + 1)⁻¹}
    let _ : DiscreteTopology R := discreteTopology_iff_isOpen_singleton.mpr fun ⟨x, n, hx⟩ ↦ by
      subst hx
      let r : ℝ := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
      have hr : 0 < r := by
        dsimp [r]
        exact sub_pos.mpr (inv_strictAnti₀ (by positivity) (by linarith))
      rw [show ({⟨((n : ℝ) + 1)⁻¹, n, rfl⟩} : Set R) =
          Metric.ball ⟨((n : ℝ) + 1)⁻¹, n, rfl⟩ r from by
        ext ⟨y, m, rfl⟩
        simp only [Set.mem_singleton_iff, Metric.mem_ball]
        refine ⟨fun h ↦ by rw [h, _root_.dist_self]; exact hr, fun h ↦ ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq] at h
        by_contra hm
        have hm_val : m ≠ n := fun hmn ↦ hm (by subst hmn; rfl)
        rcases lt_or_gt_of_ne hm_val with hmn | hnm
        · have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn.le)
          have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hmn
          have hbig : r ≤ ((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
            rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
            · omega
            · have h_recip : ((n : ℝ))⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hm1
              have hdiff : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ ≤
                  ((n : ℝ))⁻¹ - ((n : ℝ) + 1)⁻¹ := by
                have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
                have h1 : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ =
                    (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by field_simp; ring
                have h2 : (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
                  field_simp [hn_ne]; ring
                rw [h1, h2]
                exact inv_anti₀ (by positivity) (by nlinarith)
              linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
          linarith
        · have hm_ge : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
          have hle : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) hm_ge
          have hle' : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
            hle.trans (inv_anti₀ (by positivity) (by linarith))
          rw [abs_of_nonpos (sub_nonpos.mpr hle')] at h
          dsimp [r] at h
          linarith]
      exact Metric.isOpen_ball
    let M : R → ℝ := fun _ ↦ 1
    let hM : IsSubsetWeight M := isSubsetWeight_const fun x y ↦ by
      obtain ⟨n, hn⟩ := x.2
      obtain ⟨m, hm⟩ := y.2
      rw [Subtype.dist_eq, Real.dist_eq, hn, hm, abs_le]
      have hx0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      have hx1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hy0 : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      have hy1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact ⟨by linarith, by linarith⟩
    let hpos : ∀ y : R, 0 < M y := fun _ ↦ zero_lt_one
    ¬ @CompleteSpace (Finset R) (subsetMetricSpace hM hpos).toUniformSpace :=
  not_completeSpace_subsetMetricSpace_recipNat

/-- Equal-cardinality optimal-injection witness on
`SimpleGraph.WithGraphDist (⊤ : SimpleGraph (Fin 3))` with admissible weight
`M = supDistWeight ≡ 1`: taking `X₁ = {0}`, `X₂ = {1}`, `b = 2 ∉ X₂`, and `χ(0) = 2`, we have
`IsSubsetWeight M`, `subsetDist M X₁ (insert b X₂) = injSubsetDist M χ`, `X₁.card ≤ X₂.card`, and
`¬ image χ ⊆ X₂`, yet `¬ X₂.card > X₁.card` (while `X₂ \ image χ` remains nonempty). -/
theorem erratum_lemma2_proof_card_equality_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let _ : Fact G.Connected := ⟨connected_top⟩
    let _ : DecidableEq G.WithGraphDist := fun x y ↦
      if h : x.toVert = y.toVert then isTrue (WithGraphDist.ext h)
      else isFalse (fun hxy ↦ h (congrArg WithGraphDist.toVert hxy))
    let M : G.WithGraphDist → ℝ := supDistWeight
    let v₀ : G.WithGraphDist := WithGraphDist.ofVert 0
    let v₁ : G.WithGraphDist := WithGraphDist.ofVert 1
    let b : G.WithGraphDist := WithGraphDist.ofVert 2
    let X₁ : Finset G.WithGraphDist := {v₀}
    let X₂ : Finset G.WithGraphDist := {v₁}
    let χ : ↥X₁ ↪ ↥(insert b X₂) :=
      ⟨fun _ ↦ ⟨b, Finset.mem_insert_self b X₂⟩, fun x₁ x₂ _ ↦ by
        have h1 : x₁.1 = v₀ := Finset.mem_singleton.mp x₁.2
        have h2 : x₂.1 = v₀ := Finset.mem_singleton.mp x₂.2
        exact Subtype.ext (h1.trans h2.symm)⟩
    IsSubsetWeight M ∧
      b ∉ X₂ ∧
      X₁.card ≤ X₂.card ∧
      subsetDist M X₁ (insert b X₂) = injSubsetDist M χ ∧
      ¬ (Finset.univ.image (fun x : ↥X₁ ↦ (χ x).1) ⊆ X₂) ∧
      ¬ (X₂.card > X₁.card) ∧
      (X₂ \ Finset.univ.image (fun x : ↥X₁ ↦ (χ x).1)).Nonempty := by
  intro G _ _ M v₀ v₁ b X₁ X₂ χ
  have hdist : ∀ u v : G.WithGraphDist, dist u v = if u = v then (0 : ℝ) else 1 := fun u v ↦ by
    rw [dist_withGraphDist, realDist_def]
    by_cases huv : u = v
    · subst huv; simp
    · have huv' : u.toVert ≠ v.toVert := fun h ↦ huv (WithGraphDist.ext h)
      simp [G, SimpleGraph.dist_top, huv', huv]
  have _ : BoundedSpace G.WithGraphDist := boundedSpace_iff.mpr ⟨1, fun u v ↦ by
    rw [hdist]
    split_ifs <;> norm_num⟩
  have hsup : ∀ v : G.WithGraphDist, M v = 1 := fun v ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, v, dist_self v⟩ fun _ ⟨w, hw⟩ ↦ ?_
      rw [← hw, hdist]
      split_ifs <;> norm_num
    · obtain ⟨w, hw⟩ := exists_ne v
      have hle := dist_le_supDistWeight v w
      rw [hdist] at hle
      split_ifs at hle with hvw
      · exact False.elim (hw hvw.symm)
      · exact hle
  have hv01 : v₀ ≠ v₁ := fun h ↦ by
    have := congrArg WithGraphDist.toVert h
    simp [v₀, v₁] at this
  have hv0b : v₀ ≠ b := fun h ↦ by
    have := congrArg WithGraphDist.toVert h
    simp [v₀, b] at this
  have hb1 : b ≠ v₁ := fun h ↦ by
    have := congrArg WithGraphDist.toVert h
    simp [b, v₁] at this
  have hbnot : b ∉ X₂ := Finset.notMem_singleton.mpr hb1
  have hcard12 : X₁.card ≤ X₂.card := by simp [X₁, X₂]
  have hcost : ∀ ψ : ↥X₁ ↪ ↥(insert b X₂), injSubsetDist M ψ = 2 := fun ψ ↦ by
    rw [injSubsetDist_eq_sdiff]
    have hmem0 : v₀ ∈ X₁ := Finset.mem_singleton_self v₀
    have hne0 : v₀ ≠ (ψ ⟨v₀, hmem0⟩).1 := by
      have hm := (ψ ⟨v₀, hmem0⟩).2
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · rw [h]; exact hv0b
      · rw [h]; exact hv01
    have hdist_ψ : dist v₀ (ψ ⟨v₀, hmem0⟩).1 = 1 := by
      rw [hdist, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
    have hsum1 : (∑ x : ↥X₁, dist x.1 (ψ x).1) = 1 := by
      rw [Finset.sum_eq_single ⟨v₀, hmem0⟩]
      · exact hdist_ψ
      · intro x _ hx
        exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hsdiff_card : ((insert b X₂) \ Finset.univ.image fun x : ↥X₁ ↦ (ψ x).1).card = 1 := by
      have hsub : (Finset.univ.image fun x : ↥X₁ ↦ (ψ x).1) ⊆ insert b X₂ := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        exact (ψ x).2
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hbnot,
        Finset.card_image_of_injective _ fun x₁ x₂ h ↦ ψ.injective (Subtype.ext h),
        Finset.card_univ, Fintype.card_coe]
      simp [X₁, X₂]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff_card
    have hsum2 : (∑ y ∈ (insert b X₂) \ Finset.univ.image fun x : ↥X₁ ↦ (ψ x).1, M y) = 1 := by
      rw [hw, Finset.sum_singleton, hsup]
    linarith
  have hopt : subsetDist M X₁ (insert b X₂) = injSubsetDist M χ := by
    have hcard_ins : X₁.card ≤ (insert b X₂).card := by
      rw [Finset.card_insert_of_notMem hbnot]
      simp [X₁, X₂]
    obtain ⟨χ', hχ'⟩ := exists_inj_subsetDist_eq M hcard_ins
    rw [hχ', hcost χ', hcost χ]
  refine ⟨isSubsetWeight_supDistWeight, hbnot, hcard12, hopt, ?_, by simp [X₁, X₂], ?_⟩
  · intro hsub
    exact hbnot (hsub (Finset.mem_image.mpr ⟨⟨v₀, Finset.mem_singleton_self v₀⟩,
      Finset.mem_univ _, rfl⟩))
  · refine ⟨v₁, Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self v₁, fun hm ↦ ?_⟩⟩
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm
    change b = v₁ at h
    exact hb1 h

/-- Witness on `{0, 1} ⊂ ℝ` with `M(0) = 2` and `M(1) = 1`: `M` is an admissible subset weight,
yet `M(0) / 2 = M(1)` so strict inequality `M(0) / 2 < M(1)` fails while non-strict `≤` holds. -/
theorem erratum_remark2_proof_strict_ineq_witness :
    let S := ({0, 1} : Set ℝ)
    let M : S → ℝ := fun x ↦ if x.1 = 0 then 2 else 1
    IsSubsetWeight M ∧
      ¬ (M ⟨0, by simp [S]⟩ / 2 < M ⟨1, by simp [S]⟩) ∧
      ∀ x y : S, M x / 2 ≤ M y := by
  intro S M
  have hS : ∀ x : S, x.1 = 0 ∨ x.1 = 1 := fun x ↦ by
    have hx := x.2
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    exact hx
  have hM : IsSubsetWeight M := fun x y z ↦ by
    rcases hS x with hx | hx <;> rcases hS y with hy | hy <;> rcases hS z with hz | hz <;>
      simp [M, hx, hy, hz, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  refine ⟨hM, ?_, fun x y ↦ ?_⟩
  · simp [M]
  · rcases hS x with hx | hx <;> rcases hS y with hy | hy <;> simp [M, hx, hy] <;> norm_num

end Papers.arxiv_2302_13433

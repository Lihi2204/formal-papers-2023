module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.FSPairs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Improved Multiplicative Upper Bound (`arXiv:2309.07964v1`, Section 4)

Pre-light / post-light index pigeonhole, the `4`-FS-pair bound per fault (`\label{fsc}` and
`\label{cor:fsbound}`), the general chain upper bound `chain_upper_bound`, the greedy
`(f / k)`-fault decomposition `upper_bound_restoration`, and `(8k + 1, f / k)`-restorability
`isRestorableNat_eight_mul_add_one`.

## Main declarations

- `Papers.arxiv_2309_07964.postLightIndices`, `Papers.arxiv_2309_07964.preLightIndices`, and
  `Papers.arxiv_2309_07964.preLight_or_postLight_half`: at least half of the `m - 1` adjacent
  comparisons along any sequence `L` are post-light or pre-light.
- `Papers.arxiv_2309_07964.card_right_fsPairs_le_four` and
  `Papers.arxiv_2309_07964.card_left_fsPairs_le_four`: each faulty edge belongs to at most `4`
  post-light right FS-pairs and at most `4` pre-light left FS-pairs.
- `Papers.arxiv_2309_07964.total_right_fsPairs_le` and
  `Papers.arxiv_2309_07964.total_left_fsPairs_le`: total FS-pairs over post-light or pre-light
  augmented subpaths are at most `4 * F.card`.
- `Papers.arxiv_2309_07964.chain_upper_bound`: general `8 * k + 1` bound for any strict index
  chain whose augmented subpaths admit FS-pair injections of size at least `F.card / k + 1`.
- `Papers.arxiv_2309_07964.upper_bound_restoration`,
  `Papers.arxiv_2309_07964.isRestorableNat_eight_mul_add_one`, and
  `Papers.arxiv_2309_07964.isRestorable_eight_mul_add_one`: every `f`-fault replacement path
  partitions into at most `8 * k + 1` subpaths that are each `(f / k)`-fault replacement paths
  (`1 ≤ k`, `\label{thm:intromain}` Upper Bound).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v1`, Section 4 and
Theorem `\label{thm:intromain}` Upper Bound):
- Section 4.1 (Pre-light / post-light split): `postLightIndices`, `preLightIndices`,
  `preLight_or_postLight_half`.
- Section 4.3 `\label{fsc}`: `card_right_fsPairs_le_four`, `card_left_fsPairs_le_four`.
- Section 4.3 `\label{cor:fsbound}`: `total_right_fsPairs_le`, `total_left_fsPairs_le`.
- Section 1 `\label{thm:intromain}` Upper Bound: `chain_upper_bound`, `upper_bound_restoration`,
  `isRestorableNat_eight_mul_add_one`, `isRestorable_eight_mul_add_one`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section LightIndices

/-- Indices `i < m` whose successor `i + 1 < m` satisfies `L i ≤ L (i + 1)`. -/
def postLightIndices (L : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i ↦ i + 1 < m ∧ L i ≤ L (i + 1))

/-- Indices `0 < i < m` whose predecessor `i - 1` satisfies `L i ≤ L (i - 1)`. -/
def preLightIndices (L : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i ↦ 0 < i ∧ L i ≤ L (i - 1))

lemma postLightIndices_def (L : ℕ → ℕ) (m : ℕ) :
    postLightIndices L m =
      (Finset.range m).filter (fun i ↦ i + 1 < m ∧ L i ≤ L (i + 1)) := rfl

lemma preLightIndices_def (L : ℕ → ℕ) (m : ℕ) :
    preLightIndices L m =
      (Finset.range m).filter (fun i ↦ 0 < i ∧ L i ≤ L (i - 1)) := rfl

@[simp]
lemma mem_postLightIndices {L : ℕ → ℕ} {m i : ℕ} :
    i ∈ postLightIndices L m ↔ i + 1 < m ∧ L i ≤ L (i + 1) := by
  simp only [postLightIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

@[simp]
lemma mem_preLightIndices {L : ℕ → ℕ} {m i : ℕ} :
    i ∈ preLightIndices L m ↔ i < m ∧ 0 < i ∧ L i ≤ L (i - 1) := by
  simp only [preLightIndices, Finset.mem_filter, Finset.mem_range]

/-- Pigeonhole lemma for adjacent comparisons: at least `(m - 1) / 2` indices are post-light or at
least `(m - 1) / 2` indices are pre-light. -/
theorem preLight_or_postLight_half (L : ℕ → ℕ) (m : ℕ) :
    m - 1 ≤ 2 * (postLightIndices L m).card ∨
      m - 1 ≤ 2 * (preLightIndices L m).card := by
  have hsub :
      Finset.range (m - 1) ⊆
        postLightIndices L m ∪ (preLightIndices L m).image (· - 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hle : L j ≤ L (j + 1)
    · exact Finset.mem_union_left _ (mem_postLightIndices.mpr ⟨by omega, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, ?_, by omega⟩)
      refine mem_preLightIndices.mpr ⟨by omega, Nat.succ_pos j, ?_⟩
      simp only [Nat.add_sub_cancel]
      omega
  have hcard : m - 1 ≤ (postLightIndices L m).card + (preLightIndices L m).card := by
    calc
      m - 1 = (Finset.range (m - 1)).card := (Finset.card_range (m - 1)).symm
      _ ≤ (postLightIndices L m ∪ (preLightIndices L m).image (· - 1)).card :=
        Finset.card_le_card hsub
      _ ≤ (postLightIndices L m).card + ((preLightIndices L m).image (· - 1)).card :=
        Finset.card_union_le _ _
      _ ≤ (postLightIndices L m).card + (preLightIndices L m).card :=
        Nat.add_le_add_left Finset.card_image_le _
  omega

end LightIndices

section FSPairCounting

private lemma exists_three_lt_of_card_ge_three {T : Finset ℕ} (hT : 3 ≤ T.card) :
    ∃ a b c : ℕ, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a < b ∧ b < c := by
  have h1 : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' h1
  have ha : a ∈ T := Finset.min'_mem T h1
  let T1 := T.erase a
  have hT1_card : 2 ≤ T1.card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have h2 : T1.Nonempty := Finset.card_pos.mp (by omega)
  let b := T1.min' h2
  have hb1 : b ∈ T1 := Finset.min'_mem T1 h2
  have hb : b ∈ T := Finset.erase_subset _ _ hb1
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le T b hb)
    (Ne.symm (Finset.mem_erase.mp hb1).1)
  let T2 := T1.erase b
  have hT2_card : 1 ≤ T2.card := by
    rw [Finset.card_erase_of_mem hb1]
    omega
  have h3 : T2.Nonempty := Finset.card_pos.mp (by omega)
  let c := T2.min' h3
  have hc2 : c ∈ T2 := Finset.min'_mem T2 h3
  have hc1 : c ∈ T1 := Finset.erase_subset _ _ hc2
  have hc : c ∈ T := Finset.erase_subset _ _ hc1
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le T1 c hc1)
    (Ne.symm (Finset.mem_erase.mp hc2).1)
  exact ⟨a, b, c, ha, hb, hc, hab, hbc⟩

private lemma exists_three_lt_same_endpoint {V : Type*} (e : Sym2 V)
    (P : ℕ → V → Prop) {S : Finset ℕ} (hS : 5 ≤ S.card)
    (hP : ∀ i ∈ S, ∃ z ∈ e, P i z) :
    ∃ z ∈ e, ∃ a b c : ℕ,
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c ∧ P a z ∧ P b z ∧ P c z := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    let Su := S.filter (fun i ↦ P i u)
    let Sv := S.filter (fun i ↦ P i v)
    have hunion : S ⊆ Su ∪ Sv := by
      intro i hi
      obtain ⟨z, hz, hPz⟩ := hP i hi
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hPz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hPz⟩)
    have hcard : S.card ≤ Su.card + Sv.card :=
      (Finset.card_le_card hunion).trans (Finset.card_union_le Su Sv)
    by_cases hSu : 3 ≤ Su.card
    · obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_lt_of_card_ge_three hSu
      rw [Finset.mem_filter] at ha hb hc
      exact ⟨u, Sym2.mem_mk_left u v, a, b, c, ha.1, hb.1, hc.1, hab, hbc, ha.2, hb.2, hc.2⟩
    · have hSv : 3 ≤ Sv.card := by omega
      obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_three_lt_of_card_ge_three hSv
      rw [Finset.mem_filter] at ha hb hc
      exact ⟨v, Sym2.mem_mk_right u v, a, b, c, ha.1, hb.1, hc.1, hab, hbc, ha.2, hb.2, hc.2⟩

private lemma card_right_fsPairs_le_four_aux {V : Type*} {G : SimpleGraph V}
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t}
    (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length) (hstrict : ∀ j < q, c j < c (j + 1))
    (e : Sym2 V) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i + 1 < q - 1 ∧
      (walkSlice π (c i) (c (i + 1) + 1)).length ≤
        (walkSlice π (c (i + 1)) (c (i + 2) + 1)).length ∧
      IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e) :
    S.card ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ S.card := by omega
  let P : ℕ → V → Prop := fun i z ↦
    ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk (π.getVert (c i + (c (i + 1) + 1 - c i))) z,
      p.length + 2 ≤ (walkSlice π (c i) (c (i + 1) + 1)).length
  have hP : ∀ i ∈ S, ∃ z ∈ e, P i z := fun i hi ↦ (hS i hi).2.2.2
  obtain ⟨z, _, i₁, i₂, i₃, hi₁, _, hi₃, hi₁₂, hi₂₃, ⟨p₁, hp₁⟩, _, ⟨p₃, hp₃⟩⟩ :=
    exists_three_lt_same_endpoint e P h5 hP
  have hpost₁ := (hS i₁ hi₁).2.1
  have hi₁_lt : i₁ + 1 < q - 1 := (hS i₁ hi₁).1
  have hi₃_lt : i₃ + 1 < q - 1 := (hS i₃ hi₃).1
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ q → c a ≤ c b :=
    fun hab hb ↦ WalkPartition.chain_mono_le c (fun j hj ↦ (hstrict j hj).le) hab hb
  have hc_i1 : c i₁ < c (i₁ + 1) := hstrict i₁ (by omega)
  have hc_i1_1 : c (i₁ + 1) < c (i₁ + 2) := hstrict (i₁ + 1) (by omega)
  have hc_i1_i3 : c (i₁ + 2) ≤ c i₃ := hmono (by omega) (by omega)
  have hc_i3 : c i₃ < c (i₃ + 1) := hstrict i₃ (by omega)
  have hc_i3_1 : c (i₃ + 1) < c (i₃ + 2) := hstrict (i₃ + 1) (by omega)
  have hc_i3_q : c (i₃ + 2) ≤ c q := hmono (by omega) le_rfl
  let idx₁ := c (i₁ + 1) + 1
  let idx₃ := c (i₃ + 1) + 1
  have hidx_le : idx₁ ≤ idx₃ := by omega
  have hidx₃_len : idx₃ ≤ π.length := by omega
  have hslice_rep : IsReplacementPathFor G (F : Set (Sym2 V)) (walkSlice π idx₁ idx₃) :=
    hrep.of_isSubwalk (walkSlice_isSubwalk π idx₁ idx₃)
  have hs1 : π.getVert (c i₁ + (c (i₁ + 1) + 1 - c i₁)) = π.getVert idx₁ :=
    congrArg π.getVert (by omega)
  have hs3 : π.getVert (c i₃ + (c (i₃ + 1) + 1 - c i₃)) =
      π.getVert (idx₁ + (idx₃ - idx₁)) :=
    congrArg π.getVert (by omega)
  let wF : (G.deleteEdges (F : Set (Sym2 V))).Walk
      (π.getVert idx₁) (π.getVert (idx₁ + (idx₃ - idx₁))) :=
    (p₁.copy hs1 rfl).append (p₃.reverse.copy rfl hs3)
  let wG : G.Walk (π.getVert idx₁) (π.getVert (idx₁ + (idx₃ - idx₁))) :=
    walkOfDeleteEdges (F : Set (Sym2 V)) wF
  have hwG_le := ((isReplacementPathFor_iff_forall_le _).mp hslice_rep).2 wG
    (walkOfDeleteEdges_avoids (F : Set (Sym2 V)) wF)
  have hwG_len : wG.length = p₁.length + p₃.length := by
    simp [wG, wF]
  have hlen1 : (walkSlice π (c i₁) (c (i₁ + 1) + 1)).length = c (i₁ + 1) + 1 - c i₁ :=
    length_walkSlice π (by omega) (by omega)
  have hlen2 : (walkSlice π (c (i₁ + 1)) (c (i₁ + 2) + 1)).length =
      c (i₁ + 2) + 1 - c (i₁ + 1) :=
    length_walkSlice π (by omega) (by omega)
  have hlen3 : (walkSlice π (c i₃) (c (i₃ + 1) + 1)).length = c (i₃ + 1) + 1 - c i₃ :=
    length_walkSlice π (by omega) (by omega)
  have hlen_mid : (walkSlice π idx₁ idx₃).length = idx₃ - idx₁ :=
    length_walkSlice π hidx_le hidx₃_len
  omega

private lemma card_left_fsPairs_le_four_aux {V : Type*} {G : SimpleGraph V}
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t}
    (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length) (hstrict : ∀ j < q, c j < c (j + 1))
    (e : Sym2 V) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < q - 1 ∧ 0 < i ∧
      (walkSlice π (c i) (c (i + 1) + 1)).length ≤
        (walkSlice π (c (i - 1)) (c (i - 1 + 1) + 1)).length ∧
      IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e) :
    S.card ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ S.card := by omega
  let P : ℕ → V → Prop := fun i z ↦
    ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk (π.getVert (c i)) z,
      p.length + 2 ≤ (walkSlice π (c i) (c (i + 1) + 1)).length
  have hP : ∀ i ∈ S, ∃ z ∈ e, P i z := fun i hi ↦ (hS i hi).2.2.2.2
  obtain ⟨z, _, i₁, i₂, i₃, hi₁, _, hi₃, hi₁₂, hi₂₃, ⟨p₁, hp₁⟩, _, ⟨p₃, hp₃⟩⟩ :=
    exists_three_lt_same_endpoint e P h5 hP
  have hi₁_pos : 0 < i₁ := (hS i₁ hi₁).2.1
  have hi₃_lt : i₃ < q - 1 := (hS i₃ hi₃).1
  have hi₃_pos : 0 < i₃ := (hS i₃ hi₃).2.1
  have hpre₃ := (hS i₃ hi₃).2.2.1
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ q → c a ≤ c b :=
    fun hab hb ↦ WalkPartition.chain_mono_le c (fun j hj ↦ (hstrict j hj).le) hab hb
  have hc_i1 : c i₁ < c (i₁ + 1) := hstrict i₁ (by omega)
  have hc_mid : c (i₁ + 1) ≤ c (i₃ - 1) := hmono (by omega) (by omega)
  have hc_prev : c (i₃ - 1) < c (i₃ - 1 + 1) := hstrict (i₃ - 1) (by omega)
  have hc_prev_eq : c (i₃ - 1 + 1) = c i₃ := congrArg c (by omega)
  have hc_i3 : c i₃ < c (i₃ + 1) := hstrict i₃ (by omega)
  have hc_i3_1 : c (i₃ + 1) < c (i₃ + 2) := hstrict (i₃ + 1) (by omega)
  have hc_i3_q : c (i₃ + 2) ≤ c q := hmono (by omega) le_rfl
  have hidx_le : c i₁ ≤ c i₃ := by omega
  have hidx₃_len : c i₃ ≤ π.length := by omega
  have hslice_rep : IsReplacementPathFor G (F : Set (Sym2 V)) (walkSlice π (c i₁) (c i₃)) :=
    hrep.of_isSubwalk (walkSlice_isSubwalk π (c i₁) (c i₃))
  have hs3 : π.getVert (c i₃) = π.getVert (c i₁ + (c i₃ - c i₁)) :=
    congrArg π.getVert (by omega)
  let wF : (G.deleteEdges (F : Set (Sym2 V))).Walk
      (π.getVert (c i₁)) (π.getVert (c i₁ + (c i₃ - c i₁))) :=
    p₁.append (p₃.reverse.copy rfl hs3)
  let wG : G.Walk (π.getVert (c i₁)) (π.getVert (c i₁ + (c i₃ - c i₁))) :=
    walkOfDeleteEdges (F : Set (Sym2 V)) wF
  have hwG_le := ((isReplacementPathFor_iff_forall_le _).mp hslice_rep).2 wG
    (walkOfDeleteEdges_avoids (F : Set (Sym2 V)) wF)
  have hwG_len : wG.length = p₁.length + p₃.length := by
    simp [wG, wF]
  have hlen1 : (walkSlice π (c i₁) (c (i₁ + 1) + 1)).length = c (i₁ + 1) + 1 - c i₁ :=
    length_walkSlice π (by omega) (by omega)
  have hlen2 : (walkSlice π (c (i₃ - 1)) (c (i₃ - 1 + 1) + 1)).length =
      c (i₃ - 1 + 1) + 1 - c (i₃ - 1) :=
    length_walkSlice π (by omega) (by omega)
  have hlen3 : (walkSlice π (c i₃) (c (i₃ + 1) + 1)).length = c (i₃ + 1) + 1 - c i₃ :=
    length_walkSlice π (by omega) (by omega)
  have hlen_mid : (walkSlice π (c i₁) (c i₃)).length = c i₃ - c i₁ :=
    length_walkSlice π hidx_le hidx₃_len
  rw [hlen1] at hp₁
  rw [hlen3] at hp₃
  rw [hlen3, hlen2, hc_prev_eq] at hpre₃
  rw [hlen_mid, hwG_len] at hwG_le
  omega

/-- **FS-Pair Bound (Right)**: Each edge `e` appears in at most `4` right FS-pairs
among post-light augmented subpaths `π'_i := walkSlice π (c i) (c (i + 1) + 1)`. -/
theorem card_right_fsPairs_le_four {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {s t : V} {π : G.Walk s t} (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length) (hstrict : ∀ j < q, c j < c (j + 1))
    (e : Sym2 V)
    [DecidablePred fun i ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1) + 1)).length
    ((postLightIndices L (q - 1)).filter
      (fun i ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card ≤ 4 := by
  intro L
  refine card_right_fsPairs_le_four_aux hrep hcq hstrict e _ fun i hi ↦ ?_
  rw [Finset.mem_filter, mem_postLightIndices] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

/-- **FS-Pair Bound (Left)**: Each edge `e` appears in at most `4` left FS-pairs
among pre-light augmented subpaths `π'_i := walkSlice π (c i) (c (i + 1) + 1)`. -/
theorem card_left_fsPairs_le_four {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {s t : V} {π : G.Walk s t} (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length) (hstrict : ∀ j < q, c j < c (j + 1))
    (e : Sym2 V)
    [DecidablePred fun i ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1) + 1)).length
    ((preLightIndices L (q - 1)).filter
      (fun i ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card ≤ 4 := by
  intro L
  refine card_left_fsPairs_le_four_aux hrep hcq hstrict e _ fun i hi ↦ ?_
  rw [Finset.mem_filter, mem_preLightIndices] at hi
  exact ⟨hi.1.1, hi.1.2.1, hi.1.2.2, hi.2⟩

/-- **Total Right FS-Pair Bound**: The total number of right FS-pairs
across all post-light augmented subpaths `π'_i` is at most `4 * F.card`. -/
theorem total_right_fsPairs_le {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {s t : V} {π : G.Walk s t} (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length) (hstrict : ∀ j < q, c j < c (j + 1))
    [∀ i, DecidablePred fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1) + 1)).length
    ∑ i ∈ postLightIndices L (q - 1),
      (F.filter (fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card ≤
      4 * F.card := by
  intro L
  let I := postLightIndices L (q - 1)
  calc
    ∑ i ∈ I, (F.filter (fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card
      = ∑ i ∈ I, ∑ e ∈ F,
          (if IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ e ∈ F, ∑ i ∈ I,
          (if IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ e ∈ F,
          (I.filter (fun i ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
    _ ≤ ∑ _ ∈ F, 4 :=
          Finset.sum_le_sum fun e _ ↦ card_right_fsPairs_le_four hrep hcq hstrict e
    _ = 4 * F.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- **Total Left FS-Pair Bound**: The total number of left FS-pairs
across all pre-light augmented subpaths `π'_i` is at most `4 * F.card`. -/
theorem total_left_fsPairs_le {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {s t : V} {π : G.Walk s t} (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length) (hstrict : ∀ j < q, c j < c (j + 1))
    [∀ i, DecidablePred fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1) + 1)).length
    ∑ i ∈ preLightIndices L (q - 1),
      (F.filter (fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card ≤
      4 * F.card := by
  intro L
  let I := preLightIndices L (q - 1)
  calc
    ∑ i ∈ I, (F.filter (fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card
      = ∑ i ∈ I, ∑ e ∈ F,
          (if IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ e ∈ F, ∑ i ∈ I,
          (if IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ e ∈ F,
          (I.filter (fun i ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
    _ ≤ ∑ _ ∈ F, 4 :=
          Finset.sum_le_sum fun e _ ↦ card_left_fsPairs_le_four hrep hcq hstrict e
    _ = 4 * F.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end FSPairCounting

section ChainAndMainUpperBound

private lemma card_lt_mul_div_add_one {f k : ℕ} (hk : 1 ≤ k) : f < k * (f / k + 1) := by
  have hkpos : 0 < k := by omega
  have hdiv := Nat.div_add_mod f k
  have hmod := Nat.mod_lt f hkpos
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **General Chain Upper Bound**: Suppose `1 ≤ k`, `π` is a shortest walk in `G \ F`, and
`c 0 < c 1 < ... < c q = π.length` is a strictly increasing index chain such that every
augmented subpath `π'_i := walkSlice π (c i) (c (i + 1) + 1)` (`i + 1 < q`) admits a fault subset
`F_i ⊆ F` of size at least `F.card / k + 1` together with injective maps `φ_L, φ_R : F_i → F`
into left and right base faults of `π'_i`. Then `q ≤ 8 * k + 1`. -/
theorem chain_upper_bound {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {s t : V} {π : G.Walk s t} {k : ℕ} (hk : 1 ≤ k)
    (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) π)
    {q : ℕ} {c : ℕ → ℕ} (hcq : c q = π.length)
    (hstrict : ∀ j < q, c j < c (j + 1))
    (hbase : ∀ i, i + 1 < q →
      ∃ F_i : Finset (Sym2 V), F_i ⊆ F ∧ F.card / k + 1 ≤ F_i.card ∧
        (∃ φ_L : F_i → F, Function.Injective φ_L ∧
          ∀ e : F_i, IsLeftBaseFault G F (walkSlice π (c i) (c (i + 1) + 1)) (φ_L e).1 e.1) ∧
        (∃ φ_R : F_i → F, Function.Injective φ_R ∧
          ∀ e : F_i, IsRightBaseFault G F (walkSlice π (c i) (c (i + 1) + 1)) (φ_R e).1 e.1)) :
    q ≤ 8 * k + 1 := by
  classical
  let L := fun i ↦ (walkSlice π (c i) (c (i + 1) + 1)).length
  have hFlt : F.card < k * (F.card / k + 1) := card_lt_mul_div_add_one hk
  rcases preLight_or_postLight_half L (q - 1) with hpost | hpre
  · let I := postLightIndices L (q - 1)
    have hsum_ge : I.card * (F.card / k + 1) ≤
        ∑ i ∈ I,
          (F.filter (fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card := by
      calc
        I.card * (F.card / k + 1) = ∑ _ ∈ I, (F.card / k + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ I, (F.filter
              (fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mem_postLightIndices] at hi
          obtain ⟨F_i, _, hFi_card, _, ⟨φ_R, hφ_inj, hφ_base⟩⟩ := hbase i (by omega)
          let img := F_i.attach.image (fun e ↦ (φ_R e).1)
          have hsub : img ⊆ F.filter
              (fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e) := by
            intro e_b he_b
            obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he_b
            exact Finset.mem_filter.mpr
              ⟨(φ_R e).2, isRightFSPair_of_isRightBaseFault (hφ_base e)⟩
          have hinj' : Function.Injective (fun e : F_i ↦ (φ_R e).1) :=
            fun e₁ e₂ heq ↦ hφ_inj (Subtype.ext heq)
          have himg_card : img.card = F_i.card := by
            rw [Finset.card_image_of_injective _ hinj', Finset.card_attach]
          have hle := Finset.card_le_card hsub
          omega
    have hsum_le := total_right_fsPairs_le hrep hcq hstrict
    change ∑ i ∈ I,
        (F.filter (fun e ↦ IsRightFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card ≤
        4 * F.card at hsum_le
    have hI_lt : I.card < 4 * k := by
      by_contra hge
      have h4k : 4 * k ≤ I.card := by omega
      have hmul : (4 * k) * (F.card / k + 1) ≤ I.card * (F.card / k + 1) :=
        Nat.mul_le_mul_right _ h4k
      have hstep : 4 * F.card < (4 * k) * (F.card / k + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hFlt (by omega)
      omega
    change q - 1 - 1 ≤ 2 * I.card at hpost
    omega
  · let I := preLightIndices L (q - 1)
    have hsum_ge : I.card * (F.card / k + 1) ≤
        ∑ i ∈ I,
          (F.filter (fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card := by
      calc
        I.card * (F.card / k + 1) = ∑ _ ∈ I, (F.card / k + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ I, (F.filter
              (fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mem_preLightIndices] at hi
          obtain ⟨F_i, _, hFi_card, ⟨φ_L, hφ_inj, hφ_base⟩, _⟩ := hbase i (by omega)
          let img := F_i.attach.image (fun e ↦ (φ_L e).1)
          have hsub : img ⊆ F.filter
              (fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e) := by
            intro e_b he_b
            obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he_b
            exact Finset.mem_filter.mpr
              ⟨(φ_L e).2, isLeftFSPair_of_isLeftBaseFault (hφ_base e)⟩
          have hinj' : Function.Injective (fun e : F_i ↦ (φ_L e).1) :=
            fun e₁ e₂ heq ↦ hφ_inj (Subtype.ext heq)
          have himg_card : img.card = F_i.card := by
            rw [Finset.card_image_of_injective _ hinj', Finset.card_attach]
          have hle := Finset.card_le_card hsub
          omega
    have hsum_le := total_left_fsPairs_le hrep hcq hstrict
    change ∑ i ∈ I,
        (F.filter (fun e ↦ IsLeftFSPair G F (walkSlice π (c i) (c (i + 1) + 1)) e)).card ≤
        4 * F.card at hsum_le
    have hI_lt : I.card < 4 * k := by
      by_contra hge
      have h4k : 4 * k ≤ I.card := by omega
      have hmul : (4 * k) * (F.card / k + 1) ≤ I.card * (F.card / k + 1) :=
        Nat.mul_le_mul_right _ h4k
      have hstep : 4 * F.card < (4 * k) * (F.card / k + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hFlt (by omega)
      omega
    change q - 1 - 1 ≤ 2 * I.card at hpre
    omega

private lemma isFaultReplacementPath_of_length_le_one {V : Type*} (G : SimpleGraph V) (r : ℕ)
    {u v : V} (w : G.Walk u v) (hlen : w.length ≤ 1) :
    IsFaultReplacementPath G r w := by
  cases w with
  | nil => exact isFaultReplacementPath_nil G r u
  | cons hadj w' =>
    cases w' with
    | nil => exact isFaultReplacementPath_cons_nil G r hadj
    | cons _ _ => simp at hlen

private lemma exists_longest_faultReplacement_slice {V : Type*} (G : SimpleGraph V) (r : ℕ)
    {s t : V} (p : G.Walk s t) (a : ℕ) (ha : a < p.length) :
    ∃ b : ℕ, a < b ∧ b ≤ p.length ∧
      IsFaultReplacementPath G r (walkSlice p a b) ∧
      (b < p.length → ¬ IsFaultReplacementPath G r (walkSlice p a (b + 1))) := by
  have hmax : ∃ b, a < b ∧ b ≤ p.length ∧ IsFaultReplacementPath G r (walkSlice p a b) :=
    ⟨a + 1, Nat.lt_succ_self a, ha,
      isFaultReplacementPath_of_length_le_one G r _
        (by rw [length_walkSlice p (Nat.le_succ a) ha]; omega)⟩
  classical
  let S : Finset ℕ := (Finset.Icc (a + 1) p.length).filter
    fun b ↦ IsFaultReplacementPath G r (walkSlice p a b)
  obtain ⟨b0, hb0_mem⟩ := hmax
  have hS_ne : S.Nonempty :=
    ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb0_mem.1, hb0_mem.2.1⟩, hb0_mem.2.2⟩⟩
  let b := S.max' hS_ne
  have hb_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  obtain ⟨ha_lt, hb_le⟩ := Finset.mem_Icc.mp hb_mem.1
  refine ⟨b, ha_lt, hb_le, hb_mem.2, fun hlt hrep ↦ ?_⟩
  have hle := S.le_max' (b + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlt⟩, hrep⟩)
  omega

private noncomputable def greedyFaultReplacementChain {V : Type*} (G : SimpleGraph V) (r : ℕ)
    {s t : V} (p : G.Walk s t) :
    Σ' (q : ℕ) (c : ℕ → ℕ),
      c 0 = 0 ∧ c q = p.length ∧
      (∀ i < q, c i < c (i + 1)) ∧
      (∀ i < q, IsFaultReplacementPath G r (walkSlice p (c i) (c (i + 1)))) ∧
      (∀ i, i + 1 < q → ¬ IsFaultReplacementPath G r (walkSlice p (c i) (c (i + 1) + 1))) :=
  if h0 : p.length = 0 then
    ⟨0, fun _ ↦ 0, rfl, h0.symm, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  else
    let rec go : ∀ (fuel a : ℕ), a ≤ p.length → p.length - a ≤ fuel →
        Σ' (k : ℕ) (c : ℕ → ℕ),
          c 0 = a ∧ c k = p.length ∧
          (∀ i < k, c i < c (i + 1)) ∧
          (∀ i < k, IsFaultReplacementPath G r (walkSlice p (c i) (c (i + 1)))) ∧
          (∀ i, i + 1 < k → ¬ IsFaultReplacementPath G r (walkSlice p (c i) (c (i + 1) + 1)))
      | 0, a, ha, hfuel =>
        have ha_eq : a = p.length := by omega
        ⟨0, fun _ ↦ p.length, ha_eq.symm, rfl, fun _ h ↦ by omega, fun _ h ↦ by omega,
          fun _ h ↦ by omega⟩
      | fuel + 1, a, ha, hfuel =>
        if ha_eq : a = p.length then
          ⟨0, fun _ ↦ p.length, ha_eq.symm, rfl, fun _ h ↦ by omega, fun _ h ↦ by omega,
            fun _ h ↦ by omega⟩
        else
          let hstep := exists_longest_faultReplacement_slice G r p a (lt_of_le_of_ne ha ha_eq)
          let b := Classical.choose hstep
          have hb_spec := Classical.choose_spec hstep
          let hrec := go fuel b hb_spec.2.1 (by omega)
          let c : ℕ → ℕ := fun i ↦ match i with | 0 => a | j + 1 => hrec.2.1 j
          ⟨hrec.1 + 1, c, rfl, hrec.2.2.2.1,
            fun i hi ↦ by
              cases i with
              | zero => dsimp only [c]; rw [hrec.2.2.1]; exact hb_spec.1
              | succ j => exact hrec.2.2.2.2.1 j (Nat.succ_lt_succ_iff.mp hi),
            fun i hi ↦ by
              cases i with
              | zero => dsimp only [c]; rw [hrec.2.2.1]; exact hb_spec.2.2.1
              | succ j => exact hrec.2.2.2.2.2.1 j (Nat.succ_lt_succ_iff.mp hi),
            fun i hi ↦ by
              cases i with
              | zero =>
                have hk_pos : 0 < hrec.1 := Nat.succ_lt_succ_iff.mp hi
                have hb_lt : b < p.length := by
                  have hlt0 : hrec.2.1 0 < hrec.2.1 1 := hrec.2.2.2.2.1 0 hk_pos
                  have hle1 : hrec.2.1 1 ≤ hrec.2.1 hrec.1 := WalkPartition.chain_mono_le hrec.2.1
                    (fun j hj ↦ (hrec.2.2.2.2.1 j hj).le) hk_pos le_rfl
                  have h0 : hrec.2.1 0 = b := hrec.2.2.1
                  have hck : hrec.2.1 hrec.1 = p.length := hrec.2.2.2.1
                  omega
                dsimp only [c]; rw [hrec.2.2.1]
                exact hb_spec.2.2.2 hb_lt
              | succ j => exact hrec.2.2.2.2.2.2 j (Nat.succ_lt_succ_iff.mp hi)⟩
    go p.length 0 (Nat.zero_le _) le_rfl

/-- **Multiplicative Restoration Upper Bound**: For every simple graph `G`, `f : ℕ`, and
`k ≥ 1`, every `f`-fault replacement walk `π : G.Walk s t` partitions into at most `8 * k + 1`
subpaths that are each `(f / k)`-fault replacement paths in `G`. -/
theorem upper_bound_restoration {V : Type*} (G : SimpleGraph V) {f k : ℕ} (hk : 1 ≤ k)
    {s t : V} (π : G.Walk s t) (hπ : IsFaultReplacementPath G f π) :
    ∃ part : WalkPartition G π,
      part.length ≤ 8 * k + 1 ∧
        part.All (fun {_ _} sub ↦ IsFaultReplacementPath G (f / k) sub) := by
  obtain ⟨F, hF_card, hF_edge, hrep⟩ := hπ
  obtain ⟨q, c, hc0, hcq, hstrict, hseg, haug⟩ := greedyFaultReplacementChain G (f / k) π
  have hbase : ∀ i, i + 1 < q →
      ∃ F_i : Finset (Sym2 V), F_i ⊆ F ∧ F.card / k + 1 ≤ F_i.card ∧
        (∃ φ_L : F_i → F, Function.Injective φ_L ∧
          ∀ e : F_i, IsLeftBaseFault G F (walkSlice π (c i) (c (i + 1) + 1)) (φ_L e).1 e.1) ∧
        (∃ φ_R : F_i → F, Function.Injective φ_R ∧
          ∀ e : F_i, IsRightBaseFault G F (walkSlice π (c i) (c (i + 1) + 1)) (φ_R e).1 e.1) := by
    intro i hi
    let π'_i := walkSlice π (c i) (c (i + 1) + 1)
    have hrep_i : IsReplacementPathFor G (F : Set (Sym2 V)) π'_i :=
      hrep.of_isSubwalk (walkSlice_isSubwalk π (c i) (c (i + 1) + 1))
    obtain ⟨F_i, hFiF, hFi_rep, _, hL, hR⟩ :=
      exists_minimal_faultSet_and_injections G F π'_i hrep_i
    have hnot : ¬ IsFaultReplacementPath G (f / k) π'_i := haug i hi
    have hcard_gt : f / k < F_i.card := by
      by_contra hle
      exact hnot ⟨F_i, by omega, fun e he ↦ hF_edge e (hFiF he), hFi_rep⟩
    have hdiv : F.card / k ≤ f / k := Nat.div_le_div_right hF_card
    exact ⟨F_i, hFiF, by omega, hL, hR⟩
  have hq : q ≤ 8 * k + 1 := chain_upper_bound hk hrep hcq hstrict hbase
  let hmono : ∀ i < q, c i ≤ c (i + 1) := fun i hi ↦ (hstrict i hi).le
  refine ⟨WalkPartition.ofChain π q c hc0 hcq hmono, ?_, ?_⟩
  · simpa [WalkPartition.length_ofChain] using hq
  · exact WalkPartition.all_ofChain π q c hc0 hcq hmono _ hseg

/-- **Main Result Upper Bound**: For all `f : ℕ` and `k ≥ 1`,
`(8 * k + 1, f / k)` is restorable in `IsRestorableNat`. -/
theorem isRestorableNat_eight_mul_add_one {f k : ℕ} (hk : 1 ≤ k) :
    IsRestorableNat.{u} f (8 * k + 1) (f / k) := by
  intro V G s t p hp
  obtain ⟨part, hlen, hall⟩ := upper_bound_restoration G hk p hp
  have hnil : ∀ a : V, IsIntFaultReplacementPath G ((f / k : ℕ) : ℤ) (Walk.nil : G.Walk a a) :=
    fun a ↦ (isIntFaultReplacementPath_natCast G (f / k) _).mpr (isFaultReplacementPath_nil G _ a)
  have hall' : part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath G ((f / k : ℕ) : ℤ) sub) :=
    hall.mono fun sub hsub ↦ (isIntFaultReplacementPath_natCast G (f / k) sub).mpr hsub
  refine ⟨part.padNil (8 * k + 1 - part.length), ?_, hall'.padNil hnil _⟩
  rw [WalkPartition.length_padNil]
  omega

/-- Signed integer version of `(8 * k + 1, f / k)`-restorability for all `f : ℕ` and `k ≥ 1`. -/
theorem isRestorable_eight_mul_add_one {f k : ℕ} (hk : 1 ≤ k) :
    IsRestorable.{u} f (8 * k + 1) ((f / k : ℕ) : ℤ) :=
  isRestorableNat_eight_mul_add_one.{u} hk

end ChainAndMainUpperBound

end

end Papers.arxiv_2309_07964

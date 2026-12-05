module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.TriangleMatching
import Papers.arxiv_2309_12059.TriangleMatchingBase

/-!
# Concrete non-degenerate witnesses (`q₁`–`q₆` from `main.tex`)

This module instantiates the paper's six benchmark queries `q₁`–`q₆` (`main.tex:441, 496, 561,
562, 836, 1038`) and proves joint non-vacuity of every major theorem's hypotheses on genuine
non-degenerate objects:

* `q₁ = R(xu; xv) ∧ R(vy; uy)`: non-redundant, satisfies `thm_sjf_to_sj` (`coNP`-complete).
* `q₂ = R(xu; xy) ∧ R(uy; xz)`: `TwoWayDet`, admits a concrete fork-tripath (`coNP`-complete via
  `theorem_conp_hardness`).
* `q₃ = R(x; y) ∧ R(y; z)` and `q₄ = R(xx; uv) ∧ R(xy; ux)`: tractable via `thm_hp_X_plus`.
* `q₅ = R(x; yx) ∧ R(y; xu)`: `TwoWayDet`, admits no tripath (`P` via
  `corollary_no_tripath_implies_cqk`).
* `q₆ = R(x; yz) ∧ R(z; xy)`: `TwoWayDet` clique-query admitting a concrete triangle-tripath and
  no fork-tripath (`P` via `cor_clique_query_is_ptime` & `thm_no_fork_triangle_path`, yet outside
  `C_q^k` for all `k` via `thm_triangle_tripath_lower_bound`).
-/

public section

namespace Papers.arxiv_2309_12059

open Cslib.Complexity

/-! ### Benchmark schemas and queries `q₁`–`q₆` -/

/-- Schema `[4, 2]` (arity `4`, key arity `2`) used by `q₁`, `q₂`, and `q₄`. -/
@[expose] def schema42 : Schema := ⟨4, 2, by omega, by omega⟩

/-- Schema `[2, 1]` (arity `2`, key arity `1`) used by `q₃`. -/
@[expose] def schema21 : Schema := ⟨2, 1, by omega, by omega⟩

/-- Schema `[3, 1]` (arity `3`, key arity `1`) used by `q₅` and `q₆`. -/
@[expose] def schema31 : Schema := ⟨3, 1, by omega, by omega⟩

/-- `q₁ = R(\underline{xu} xv) ∧ R(\underline{vy} uy)` (`main.tex:441`). -/
@[expose] def queryQ1 : Query schema42 := ⟨![0, 1, 0, 2], ![2, 3, 1, 3]⟩

/-- `q₂ = R(\underline{xu} xy) ∧ R(\underline{uy} xz)` (`main.tex:496`). -/
@[expose] def queryQ2 : Query schema42 := ⟨![0, 1, 0, 2], ![1, 2, 0, 3]⟩

/-- `q₃ = R(\underline{x} y) ∧ R(\underline{y} z)` (`main.tex:561`). -/
@[expose] def queryQ3 : Query schema21 := ⟨![0, 1], ![1, 2]⟩

/-- `q₄ = R(\underline{xx} uv) ∧ R(\underline{xy} ux)` (`main.tex:562`). -/
@[expose] def queryQ4 : Query schema42 := ⟨![0, 0, 1, 2], ![0, 3, 1, 0]⟩

/-- `q₅ = R(\underline{x} yx) ∧ R(\underline{y} xu)` (`main.tex:836`). -/
@[expose] def queryQ5 : Query schema31 := ⟨![0, 1, 0], ![1, 0, 2]⟩

/-- `q₆ = R(\underline{x} yz) ∧ R(\underline{z} xy)` (`main.tex:1038`). -/
@[expose] def queryQ6 : Query schema31 := ⟨![0, 1, 2], ![2, 0, 1]⟩

/-! ### Joint-hypothesis witnesses -/

/-- `q₁` satisfies every hypothesis of `thm_sjf_to_sj`, hence `CertainLang queryQ1` is
`coNP`-complete. -/
theorem witness_q1_coNPComplete :
    NonRedundant queryQ1 ∧
    ¬(vars queryQ1.atomA ∩ vars queryQ1.atomB ⊆ key schema42 queryQ1.atomA) ∧
    ¬(vars queryQ1.atomA ∩ vars queryQ1.atomB ⊆ key schema42 queryQ1.atomB) ∧
    ¬(key schema42 queryQ1.atomA ⊆ key schema42 queryQ1.atomB) ∧
    ¬(key schema42 queryQ1.atomB ⊆ key schema42 queryQ1.atomA) ∧
    (¬(key schema42 queryQ1.atomA ⊆ vars queryQ1.atomB) ∨
      ¬(key schema42 queryQ1.atomB ⊆ vars queryQ1.atomA)) ∧
    coNPComplete (encDB schema42.arity) (CertainLang queryQ1) := by
  have hnr : NonRedundant queryQ1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact absurd (congrFun h ⟨0, by decide⟩) (by decide)
    · rintro ⟨h, hA, hB⟩
      have h1 := hA ⟨1, by decide⟩; change h 1 = 1 at h1
      have h2 := hB ⟨2, by decide⟩; change h 1 = 0 at h2
      omega
    · rintro ⟨h, hA, _⟩
      have h0 := hA ⟨0, by decide⟩; change h 0 = 2 at h0
      have h2 := hA ⟨2, by decide⟩; change h 0 = 1 at h2
      omega
  have h1a : ¬(vars queryQ1.atomA ∩ vars queryQ1.atomB ⊆ key schema42 queryQ1.atomA) := by decide
  have h1b : ¬(vars queryQ1.atomA ∩ vars queryQ1.atomB ⊆ key schema42 queryQ1.atomB) := by decide
  have h1c : ¬(key schema42 queryQ1.atomA ⊆ key schema42 queryQ1.atomB) := by decide
  have h1d : ¬(key schema42 queryQ1.atomB ⊆ key schema42 queryQ1.atomA) := by decide
  have h2 : ¬(key schema42 queryQ1.atomA ⊆ vars queryQ1.atomB) ∨
      ¬(key schema42 queryQ1.atomB ⊆ vars queryQ1.atomA) := Or.inl (by decide)
  exact ⟨hnr, h1a, h1b, h1c, h1d, h2, thm_sjf_to_sj hnr h1a h1b h1c h1d h2⟩

/-- `q₂` is `TwoWayDet` and admits a concrete 6-block fork-tripath, hence `CertainLang queryQ2` is
`coNP`-complete via `theorem_conp_hardness`. -/
theorem witness_q2_fork_coNPComplete :
    TwoWayDet queryQ2 ∧ AdmitsForkTripath queryQ2 ∧
    coNPComplete (encDB schema42.arity) (CertainLang queryQ2) := by
  have htwd : TwoWayDet queryQ2 := ⟨by decide, by decide, by decide, by decide⟩
  let d : Fact ℕ schema42.arity := ![1, 1, 1, 2]
  let d' : Fact ℕ schema42.arity := ![1, 1, 1, 5]
  let l1b : Fact ℕ schema42.arity := ![1, 5, 1, 6]
  let l1a : Fact ℕ schema42.arity := ![1, 5, 1, 7]
  let u1 : Fact ℕ schema42.arity := ![5, 7, 1, 8]
  let e : Fact ℕ schema42.arity := ![1, 2, 1, 3]
  let e' : Fact ℕ schema42.arity := ![1, 2, 1, 9]
  let u0 : Fact ℕ schema42.arity := ![2, 9, 1, 10]
  let f : Fact ℕ schema42.arity := ![2, 3, 1, 4]
  let T : Tripath (α := ℕ) queryQ2 := {
    stem := [(u0, u0), (e, e')]
    leftBranch := [(d', d), (l1a, l1b), (u1, u1)]
    rightBranch := [(f, f)]
    stem_len := by decide
    left_len := by decide
    right_len := by decide
    stem_blocks := by
      intro i hi hpos
      have hi1 : i = 1 := by simp at hi; omega
      subst hi1; refine ⟨funext fun j => by fin_cases j <;> rfl, fun h => ?_⟩
      have h3 := congrFun h ⟨3, by decide⟩; change (3 : ℕ) = 9 at h3; omega
    left_blocks := by
      intro i hi hlt
      match i with
      | 0 =>
        refine ⟨funext fun j => by fin_cases j <;> rfl, fun h => ?_⟩
        have h3 := congrFun h ⟨3, by decide⟩; change (5 : ℕ) = 2 at h3; omega
      | 1 =>
        refine ⟨funext fun j => by fin_cases j <;> rfl, fun h => ?_⟩
        have h3 := congrFun h ⟨3, by decide⟩; change (7 : ℕ) = 6 at h3; omega
      | _ + 2 => simp at hlt; omega
    right_blocks := by intro i hi hlt; simp at hlt
    keys_nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (
        exfalso
        have h0 := congrFun hab ⟨0, by decide⟩
        have h1 := congrFun hab ⟨1, by decide⟩
        first | exact absurd h0 (by decide) | exact absurd h1 (by decide))
    stem_edges := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      right
      refine ⟨fun | 0 => 1 | 1 => 2 | 2 => 9 | _ => 10, fun j => ?_, fun j => ?_⟩ <;>
        fin_cases j <;> rfl
    left_edges := by
      intro i hi
      match i with
      | 0 =>
        left
        refine ⟨fun | 0 => 1 | 1 => 1 | 2 => 5 | _ => 6, fun j => ?_, fun j => ?_⟩ <;>
          fin_cases j <;> rfl
      | 1 =>
        left
        refine ⟨fun | 0 => 1 | 1 => 5 | 2 => 7 | _ => 8, fun j => ?_, fun j => ?_⟩ <;>
          fin_cases j <;> rfl
      | _ + 2 => simp at hi; omega
    right_edges := by intro i hi; simp at hi
    center_de := ⟨fun | 0 => 1 | 1 => 1 | 2 => 2 | _ => 3,
      fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl⟩
    center_ef := ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4,
      fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl⟩
    escape_root := by decide
    escape_left := by decide
    escape_right := by decide
  }
  have hfork : T.IsForkTripath := by
    rintro ⟨μ, hA, -⟩
    have h0 := hA ⟨0, by decide⟩; change μ 0 = 2 at h0
    have h2 := hA ⟨2, by decide⟩; change μ 0 = 1 at h2
    omega
  have hadm : AdmitsForkTripath queryQ2 := ⟨T, hfork⟩
  exact ⟨htwd, hadm, theorem_conp_hardness htwd hadm⟩

/-- `q₃` and `q₄` satisfy the syntactic conditions of `thm_hp_X_plus`, hence lie in `P`. -/
theorem witness_q3_q4_in_P :
    (vars queryQ3.atomA ∩ vars queryQ3.atomB ⊆ key schema21 queryQ3.atomB) ∧
    (key schema42 queryQ4.atomA ⊆ key schema42 queryQ4.atomB) ∧
    CertainLang queryQ3 ∈ P (encDB schema21.arity) ∧
    CertainLang queryQ4 ∈ P (encDB schema42.arity) := by
  have h3 : vars queryQ3.atomA ∩ vars queryQ3.atomB ⊆ key schema21 queryQ3.atomB := by decide
  have h4 : key schema42 queryQ4.atomA ⊆ key schema42 queryQ4.atomB := by decide
  exact ⟨h3, h4, thm_hp_X_plus (Or.inr h3), thm_hp_X_plus (Or.inl h4)⟩

/-- `q₅` is `TwoWayDet` and admits no tripath at all, hence `CertainLang queryQ5 ∈ P` via
`corollary_no_tripath_implies_cqk`. -/
theorem witness_q5_no_tripath_in_P :
    TwoWayDet queryQ5 ∧ ¬AdmitsTripath queryQ5 ∧
    CertainLang queryQ5 ∈ P (encDB schema31.arity) := by
  have htwd : TwoWayDet queryQ5 := ⟨by decide, by decide, by decide, by decide⟩
  have hnt : ¬AdmitsTripath queryQ5 := by
    rintro ⟨T⟩
    rcases T.center_de with ⟨μ₁, hA1, hB1⟩
    rcases T.center_ef with ⟨μ₂, hA2, hB2⟩
    have hkeq : KeyEq schema31 T.d T.f := by
      funext i
      fin_cases i
      have h1 := hA1 ⟨0, by decide⟩; change μ₁ 0 = T.d ⟨0, by decide⟩ at h1
      have h2 := hB1 ⟨1, by decide⟩; change μ₁ 0 = T.e ⟨1, by decide⟩ at h2
      have h3 := hA2 ⟨1, by decide⟩; change μ₂ 1 = T.e ⟨1, by decide⟩ at h3
      have h4 := hB2 ⟨0, by decide⟩; change μ₂ 1 = T.f ⟨0, by decide⟩ at h4
      exact h1.symm.trans (h2.trans (h3.symm.trans h4))
    exact T.isBranching_center.2.2.2.2 hkeq
  exact ⟨htwd, hnt, corollary_no_tripath_implies_cqk htwd hnt⟩

private theorem queryQ6_tri_closed {α : Type*} {a b c : Fact α schema31.arity}
    (hab : MatchesPair queryQ6 a b) (hbc : MatchesPair queryQ6 b c) :
    MatchesPair queryQ6 c a := by
  rcases hab with ⟨μ₁, hA1, hB1⟩
  rcases hbc with ⟨μ₂, hA2, hB2⟩
  refine ⟨fun | 0 => a ⟨1, by decide⟩ | 1 => a ⟨2, by decide⟩ | _ => a ⟨0, by decide⟩,
    fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact ((hA1 ⟨1, by decide⟩).symm.trans (hB1 ⟨2, by decide⟩)).trans
        ((hA2 ⟨2, by decide⟩).symm.trans (hB2 ⟨0, by decide⟩))
    · exact ((hA1 ⟨2, by decide⟩).symm.trans (hB1 ⟨0, by decide⟩)).trans
        ((hA2 ⟨0, by decide⟩).symm.trans (hB2 ⟨1, by decide⟩))
    · exact ((hA1 ⟨0, by decide⟩).symm.trans (hB1 ⟨1, by decide⟩)).trans
        ((hA2 ⟨1, by decide⟩).symm.trans (hB2 ⟨2, by decide⟩))
  · fin_cases i <;> rfl

/-- `q₆` is a `TwoWayDet` clique-query admitting a concrete triangle-tripath and no fork-tripath:
it lies in `P` (via `cor_clique_query_is_ptime` and `thm_no_fork_triangle_path`) while no fixed
`C_q^k` computes `CertainLang queryQ6` (`thm_triangle_tripath_lower_bound`). -/
theorem witness_q6_triangle_clique :
    TwoWayDet queryQ6 ∧ IsCliqueQuery queryQ6 ∧
    AdmitsTriangleTripath queryQ6 ∧ ¬AdmitsForkTripath queryQ6 ∧
    CertainLang queryQ6 ∈ P (encDB schema31.arity) ∧
    (∀ k, CertainLang queryQ6 ≠ CertKLang queryQ6 k) := by
  have htwd : TwoWayDet queryQ6 := ⟨by decide, by decide, by decide, by decide⟩
  have hcl : IsCliqueQuery queryQ6 := by
    intro D
    by_contra hnc
    obtain ⟨a, _, b, _, c, _, hab, hbc, hnca⟩ := exists_protoFork_of_not_isCliqueDatabase htwd hnc
    exact hnca (queryQ6_tri_closed hab hbc)
  have hnf : ¬AdmitsForkTripath queryQ6 := by
    rintro ⟨T, hfork⟩
    exact hfork (queryQ6_tri_closed T.center_de T.center_ef)
  let d : Fact ℕ schema31.arity := ![0, 1, 2]
  let e : Fact ℕ schema31.arity := ![2, 0, 1]
  let e' : Fact ℕ schema31.arity := ![2, 3, 4]
  let u0 : Fact ℕ schema31.arity := ![4, 2, 3]
  let f : Fact ℕ schema31.arity := ![1, 2, 0]
  let T : Tripath (α := ℕ) queryQ6 := {
    stem := [(u0, u0), (e, e')]
    leftBranch := [(d, d)]
    rightBranch := [(f, f)]
    stem_len := by decide
    left_len := by decide
    right_len := by decide
    stem_blocks := by
      intro i hi hpos
      have hi1 : i = 1 := by simp at hi; omega
      subst hi1
      refine ⟨funext fun j => by fin_cases j; rfl, fun h => ?_⟩
      have h1 := congrFun h ⟨1, by decide⟩; change (0 : ℕ) = 3 at h1; omega
    left_blocks := by intro i hi hlt; simp at hlt
    right_blocks := by intro i hi hlt; simp at hlt
    keys_nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (
        exfalso
        have h0 := congrFun hab ⟨0, by decide⟩
        exact absurd h0 (by decide))
    stem_edges := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      right
      exact ⟨fun | 0 => 2 | 1 => 3 | _ => 4,
        fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl⟩
    left_edges := by intro i hi; simp at hi
    right_edges := by intro i hi; simp at hi
    center_de := ⟨fun | 0 => 0 | 1 => 1 | _ => 2,
      fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl⟩
    center_ef := ⟨fun | 0 => 2 | 1 => 0 | _ => 1,
      fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> rfl⟩
    escape_root := by decide
    escape_left := by decide
    escape_right := by decide
  }
  have htri : AdmitsTriangleTripath queryQ6 := ⟨T, queryQ6_tri_closed T.center_de T.center_ef⟩
  exact ⟨htwd, hcl, htri, hnf, (cor_clique_query_is_ptime hcl).2,
    thm_triangle_tripath_lower_bound htwd htri⟩

end Papers.arxiv_2309_12059

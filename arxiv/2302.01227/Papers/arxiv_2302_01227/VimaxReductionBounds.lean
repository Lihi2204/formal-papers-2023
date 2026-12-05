module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.VimaxReductionGraph

import Mathlib.Tactic.IntervalCases

/-!
# Partition Sets, Capacity Evaluations, and Degree Bounds for the 3-SAT to VIMAX Reduction

Defines the structural vertex partitions (`redMidSet`, `redSrcSet`, `redSnkSet`, `redLeftSet`,
`redRightSet`, `redKeyRightSet`), capacity zeroing and evaluation lemmas (`cap_eval_*`),
forward-closedness across `{k, d₂} ∪ SnkLeaves`, and total outgoing/incoming capacity bounds at
`d₁` and `d₂` for the reduction graph `threeSATToVimax`.

## Main declarations

- **Partition sets**: `redMidSet`, `redMidSet_def`, `redSrcSet`, `redSrcSet_def`, `redSnkSet`,
  `redSnkSet_def`, `redLeftSet`, `redLeftSet_def`, `redRightSet`, `redRightSet_def`,
  `redKeyRightSet`, `redKeyRightSet_def`, `mem_redKeyRightSet_iff`, `mem_redLeftSet_iff`,
  `mem_redLeftSet_iff_notMem_redKeyRightSet`.
- **Capacity evaluations**: `deleteVertsCap_red_eq_zero`, `deleteVertsCap_red_of_notMem`,
  `vimaxRedCapRaw_eq_zero_of`, `cap_eval_kd2`, `cap_eval_d1_varA`, `cap_eval_varA_varT`,
  `cap_eval_varA_varF`, `cap_eval_varT_varB`, `cap_eval_varF_varB`, `cap_eval_varT_d2`,
  `cap_eval_varF_d2`, `cap_eval_varB_k`, `cap_eval_d1_clauseU`, `cap_eval_clauseV_k`,
  `cap_eval_srcLeaf_d1`, `cap_eval_d2_snkLeaf`, `cap_eval_clauseU_varT`,
  `cap_eval_clauseU_varF`, `cap_eval_varT_clauseV`, `cap_eval_varF_clauseV`.
- **Closed sets & degree bounds**: `redRightSet_forwardClosed`, `redKeyRightSet_forwardClosed`,
  `outCap_d1_le`, `inCap_d2_le`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Appendix A,
  , lines 741–761, Figure `np_proof.png`): vertex partitions, arc capacity
  evaluations, forward-closed cut conditions, and `d₁`/`d₂` degree bounds.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset
open scoped Papers.arxiv_2302_01227

/-! ### 1. Partition Sets and Membership Equivalence -/

/-- Interior variable and clause gadget vertices `V'`. -/
def redMidSet (Φ : Computability.ThreeSATInstance) : Finset (Fin (vimaxRedNV Φ)) :=
  (univ.image (redVarA Φ)) ∪ (univ.image (redVarB Φ)) ∪ (univ.image (redVarT Φ)) ∪
  (univ.image (redVarF Φ)) ∪ (univ.image (redClauseU Φ)) ∪ (univ.image (redClauseV Φ))

/-- Definitional unfolding of `redMidSet`. -/
theorem redMidSet_def (Φ : Computability.ThreeSATInstance) :
    redMidSet Φ =
      (univ.image (redVarA Φ)) ∪ (univ.image (redVarB Φ)) ∪ (univ.image (redVarT Φ)) ∪
      (univ.image (redVarF Φ)) ∪ (univ.image (redClauseU Φ)) ∪ (univ.image (redClauseV Φ)) := by
  unfold redMidSet; rfl

/-- Source-side leaf vertices feeding `d₁`. -/
def redSrcSet (Φ : Computability.ThreeSATInstance) : Finset (Fin (vimaxRedNV Φ)) :=
  univ.image (redSrcLeaf Φ)

/-- Definitional unfolding of `redSrcSet`. -/
theorem redSrcSet_def (Φ : Computability.ThreeSATInstance) :
    redSrcSet Φ = univ.image (redSrcLeaf Φ) := by
  unfold redSrcSet; rfl

/-- Sink-side leaf vertices fed by `d₂`. -/
def redSnkSet (Φ : Computability.ThreeSATInstance) : Finset (Fin (vimaxRedNV Φ)) :=
  univ.image (redSnkLeaf Φ)

/-- Definitional unfolding of `redSnkSet`. -/
theorem redSnkSet_def (Φ : Computability.ThreeSATInstance) :
    redSnkSet Φ = univ.image (redSnkLeaf Φ) := by
  unfold redSnkSet; rfl

/-- Left partition `{d₁} ∪ SrcLeaves ∪ V'`. -/
def redLeftSet (Φ : Computability.ThreeSATInstance) : Finset (Fin (vimaxRedNV Φ)) :=
  insert (redD1 Φ) (redSrcSet Φ ∪ redMidSet Φ)

/-- Definitional unfolding of `redLeftSet`. -/
theorem redLeftSet_def (Φ : Computability.ThreeSATInstance) :
    redLeftSet Φ = insert (redD1 Φ) (redSrcSet Φ ∪ redMidSet Φ) := by
  unfold redLeftSet; rfl

/-- Right partition `{d₂} ∪ SnkLeaves`. -/
def redRightSet (Φ : Computability.ThreeSATInstance) : Finset (Fin (vimaxRedNV Φ)) :=
  insert (redD2 Φ) (redSnkSet Φ)

/-- Definitional unfolding of `redRightSet`. -/
theorem redRightSet_def (Φ : Computability.ThreeSATInstance) :
    redRightSet Φ = insert (redD2 Φ) (redSnkSet Φ) := by
  unfold redRightSet; rfl

/-- Right partition together with the key vertex `{k, d₂} ∪ SnkLeaves`. -/
def redKeyRightSet (Φ : Computability.ThreeSATInstance) : Finset (Fin (vimaxRedNV Φ)) :=
  insert (redK Φ) (redRightSet Φ)

/-- Definitional unfolding of `redKeyRightSet`. -/
theorem redKeyRightSet_def (Φ : Computability.ThreeSATInstance) :
    redKeyRightSet Φ = insert (redK Φ) (redRightSet Φ) := by
  unfold redKeyRightSet; rfl

/-- Characterization of `x ∈ redKeyRightSet Φ` in terms of vertex index `x.1`. -/
theorem mem_redKeyRightSet_iff (Φ : Computability.ThreeSATInstance)
    (x : Fin (vimaxRedNV Φ)) :
    x ∈ redKeyRightSet Φ ↔
      x.1 = 1 ∨ x.1 = 2 ∨
        3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ ≤ x.1 := by
  have hx : x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * vimaxRedM Φ := by
    simpa [vimaxRedNV_def] using x.2
  simp only [redKeyRightSet, redRightSet, redSnkSet, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | ⟨q, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; simp
  · rintro (h1 | h2 | h3)
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Or.inl (Fin.ext h2))
    · right; right
      exact ⟨⟨x.1 - (3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ), by omega⟩,
        Fin.ext (by simp; omega)⟩

/-- Characterization of `x ∈ redLeftSet Φ` in terms of vertex index `x.1`. -/
theorem mem_redLeftSet_iff (Φ : Computability.ThreeSATInstance)
    (x : Fin (vimaxRedNV Φ)) :
    x ∈ redLeftSet Φ ↔
      x.1 = 0 ∨ (3 ≤ x.1 ∧ x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ) := by
  simp only [redLeftSet, redSrcSet, redMidSet, mem_insert, mem_union, mem_image, mem_univ,
    true_and]
  constructor
  · rintro (rfl | ⟨p, rfl⟩ | (((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩))
    all_goals first | exact Or.inl rfl | (right; simp; omega)
  · rintro (h0 | ⟨h3, hlt⟩)
    · exact Or.inl (Fin.ext h0)
    · right
      by_cases hvar : x.1 < 3 + 4 * Φ.numVars
      · right; let i : Fin Φ.numVars := ⟨(x.1 - 3) / 4, by omega⟩
        have hm : (x.1 - 3) % 4 < 4 := Nat.mod_lt _ (by omega)
        interval_cases hmod : (x.1 - 3) % 4
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, Fin.ext (by simp [i]; omega)⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Fin.ext (by simp [i]; omega)⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Fin.ext (by simp [i]; omega)⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨i, Fin.ext (by simp [i]; omega)⟩))
      · by_cases hcl : x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length
        · right; let j : Fin Φ.clauses.length := ⟨(x.1 - (3 + 4 * Φ.numVars)) / 2, by omega⟩
          have hm : (x.1 - (3 + 4 * Φ.numVars)) % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases hmod : (x.1 - (3 + 4 * Φ.numVars)) % 2
          · exact Or.inl (Or.inr ⟨j, Fin.ext (by simp [j]; omega)⟩)
          · exact Or.inr ⟨j, Fin.ext (by simp [j]; omega)⟩
        · exact Or.inl ⟨⟨x.1 - (3 + 4 * Φ.numVars + 2 * Φ.clauses.length), by omega⟩,
            Fin.ext (by simp; omega)⟩

/-- Complementarity of `redLeftSet Φ` and `redKeyRightSet Φ` inside `Fin (vimaxRedNV Φ)`. -/
theorem mem_redLeftSet_iff_notMem_redKeyRightSet (Φ : Computability.ThreeSATInstance)
    (x : Fin (vimaxRedNV Φ)) :
    x ∈ redLeftSet Φ ↔ x ∉ redKeyRightSet Φ := by
  rw [mem_redLeftSet_iff, mem_redKeyRightSet_iff]
  have hx : x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * vimaxRedM Φ := by
    simpa [vimaxRedNV_def] using x.2
  omega

/-! ### 2. Capacity Zeroing and Arc Evaluation Lemmas -/

/-- Zero raw capacity implies zero deleted capacity on `(u, w)`. -/
theorem deleteVertsCap_red_eq_zero (Φ : Computability.ThreeSATInstance)
    (S : Set (Fin (vimaxRedNV Φ))) {u w : Fin (vimaxRedNV Φ)}
    (h0 : vimaxRedCapRaw Φ u.1 w.1 = 0) :
    deleteVertsCap (redCap Φ) S (.edge : UnitHom _ u w) = 0 := by
  have hnn := deleteVertsCap_nonneg (redCap_nonneg Φ) S u w .edge
  have hle := deleteVertsCap_le (redCap_nonneg Φ) S u w .edge
  rw [redCap_apply, h0, Nat.cast_zero] at hle
  exact le_antisymm hle hnn

/-- Surviving endpoints preserve `redCap Φ` under vertex deletion `S`. -/
theorem deleteVertsCap_red_of_notMem {Φ : Computability.ThreeSATInstance}
    {S : Set (Fin (vimaxRedNV Φ))} {u w : Fin (vimaxRedNV Φ)} (hu : u ∉ S) (hw : w ∉ S) :
    deleteVertsCap (redCap Φ) S (.edge : UnitHom _ u w) = (vimaxRedCapRaw Φ u.1 w.1 : ℤ) := by
  rw [deleteVertsCap_apply_of_notMem (redCap Φ) hu hw, redCap_apply]

/-- Sufficient conditions for `vimaxRedCapRaw Φ u.1 v.1 = 0`. -/
theorem vimaxRedCapRaw_eq_zero_of {Φ : Computability.ThreeSATInstance}
    {u v : Fin (vimaxRedNV Φ)}
    (h1 : ¬(u.1 = 1 ∧ v.1 = 2))
    (h2a : ¬(u.1 = 0 ∧ ∃ i : Fin Φ.numVars, v.1 = 3 + 4 * i.1))
    (h2b : ¬(∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 ∧
      (v.1 = 3 + 4 * i.1 + 2 ∨ v.1 = 3 + 4 * i.1 + 3)))
    (h3a : ¬(∃ i : Fin Φ.numVars, (u.1 = 3 + 4 * i.1 + 2 ∨ u.1 = 3 + 4 * i.1 + 3) ∧
      (v.1 = 3 + 4 * i.1 + 1 ∨ v.1 = 2)))
    (h3b : ¬(∃ i : Fin Φ.numVars, u.1 = 3 + 4 * i.1 + 1 ∧ v.1 = 1))
    (h3c : ¬(u.1 = 0 ∧ ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1))
    (h3d : ¬(∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ v.1 = 1))
    (h3e : ¬(∃ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
      u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * i.1 + 2 ∧
      clauseHasLit Φ j.1 i.1 true = true))
    (h3f : ¬(∃ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
      u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * i.1 + 3 ∧
      clauseHasLit Φ j.1 i.1 false = true))
    (h3g : ¬(∃ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
      u.1 = 3 + 4 * i.1 + 2 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
      clauseHasLit Φ j.1 i.1 true = true))
    (h3h : ¬(∃ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
      u.1 = 3 + 4 * i.1 + 3 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
      clauseHasLit Φ j.1 i.1 false = true))
    (h4a : ¬(∃ p : Fin (vimaxRedM Φ), u.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + p.1 ∧
      v.1 = 0))
    (h4b : ¬(u.1 = 2 ∧ ∃ q : Fin (vimaxRedM Φ),
      v.1 = 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1)) :
    vimaxRedCapRaw Φ u.1 v.1 = 0 := by
  rw [vimaxRedCapRaw_eq]
  simp only [h1, h2a, h2b, h3a, h3b, h3c, h3d, h3e, h3f, h3g, h3h, h4a, h4b, or_self, ↓reduceIte]

/-- Capacity on `(k, d₂)` is `n + m`. -/
theorem cap_eval_kd2 (Φ : Computability.ThreeSATInstance) :
    vimaxRedCapRaw Φ (redK Φ).1 (redD2 Φ).1 = Φ.numVars + Φ.clauses.length := by
  rw [vimaxRedCapRaw_eq]; simp

/-- Capacity on `(d₁, a_i)` is `2`. -/
theorem cap_eval_d1_varA (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redD1 Φ).1 (redVarA Φ i).1 = 2 := by
  rw [vimaxRedCapRaw_eq, ite_eq_right (by simp), ite_eq_left (by simp)]

/-- Capacity on `(a_i, t_i)` is `2`. -/
theorem cap_eval_varA_varT (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarA Φ i).1 (redVarT Φ i).1 = 2 := by
  rw [vimaxRedCapRaw_eq, ite_eq_right (by simp), ite_eq_left (Or.inr ⟨i, rfl, Or.inl rfl⟩)]

/-- Capacity on `(a_i, f_i)` is `2`. -/
theorem cap_eval_varA_varF (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarA Φ i).1 (redVarF Φ i).1 = 2 := by
  rw [vimaxRedCapRaw_eq, ite_eq_right (by simp), ite_eq_left (Or.inr ⟨i, rfl, Or.inr rfl⟩)]

private lemma cap_eval_eq_one {Φ : Computability.ThreeSATInstance} {u v : Fin (vimaxRedNV Φ)}
    (h1 : ¬(u.1 = 1 ∧ v.1 = 2))
    (h2 : ¬((u.1 = 0 ∧ ∃ k : Fin Φ.numVars, v.1 = 3 + 4 * k.1) ∨
      ∃ k : Fin Φ.numVars, u.1 = 3 + 4 * k.1 ∧
        (v.1 = 3 + 4 * k.1 + 2 ∨ v.1 = 3 + 4 * k.1 + 3)))
    (h3 : (∃ k : Fin Φ.numVars, (u.1 = 3 + 4 * k.1 + 2 ∨ u.1 = 3 + 4 * k.1 + 3) ∧
        (v.1 = 3 + 4 * k.1 + 1 ∨ v.1 = 2)) ∨
      (∃ k : Fin Φ.numVars, u.1 = 3 + 4 * k.1 + 1 ∧ v.1 = 1) ∨
      (u.1 = 0 ∧ ∃ j : Fin Φ.clauses.length, v.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∨
      (∃ j : Fin Φ.clauses.length, u.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ v.1 = 1) ∨
      (∃ (j : Fin Φ.clauses.length) (k : Fin Φ.numVars),
        u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * k.1 + 2 ∧
        clauseHasLit Φ j.1 k.1 true = true) ∨
      (∃ (j : Fin Φ.clauses.length) (k : Fin Φ.numVars),
        u.1 = 3 + 4 * Φ.numVars + 2 * j.1 ∧ v.1 = 3 + 4 * k.1 + 3 ∧
        clauseHasLit Φ j.1 k.1 false = true) ∨
      (∃ (k : Fin Φ.numVars) (j : Fin Φ.clauses.length),
        u.1 = 3 + 4 * k.1 + 2 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
        clauseHasLit Φ j.1 k.1 true = true) ∨
      (∃ (k : Fin Φ.numVars) (j : Fin Φ.clauses.length),
        u.1 = 3 + 4 * k.1 + 3 ∧ v.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧
        clauseHasLit Φ j.1 k.1 false = true)) :
    vimaxRedCapRaw Φ u.1 v.1 = 1 := by
  simp only [vimaxRedCapRaw_eq, h1, h2, h3, ↓reduceIte]

/-- Capacity on `(t_i, b_i)` is `1`. -/
theorem cap_eval_varT_varB (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarT Φ i).1 (redVarB Φ i).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inl ⟨i, Or.inl rfl, Or.inl rfl⟩)

/-- Capacity on `(f_i, b_i)` is `1`. -/
theorem cap_eval_varF_varB (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarF Φ i).1 (redVarB Φ i).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inl ⟨i, Or.inr rfl, Or.inl rfl⟩)

/-- Capacity on `(t_i, d₂)` is `1`. -/
theorem cap_eval_varT_d2 (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarT Φ i).1 (redD2 Φ).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inl ⟨i, Or.inl rfl, Or.inr rfl⟩)

/-- Capacity on `(f_i, d₂)` is `1`. -/
theorem cap_eval_varF_d2 (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarF Φ i).1 (redD2 Φ).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inl ⟨i, Or.inr rfl, Or.inr rfl⟩)

/-- Capacity on `(b_i, k)` is `1`. -/
theorem cap_eval_varB_k (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) :
    vimaxRedCapRaw Φ (redVarB Φ i).1 (redK Φ).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inr (Or.inl ⟨i, rfl, rfl⟩))

/-- Capacity on `(d₁, u_j)` is `1`. -/
theorem cap_eval_d1_clauseU (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    vimaxRedCapRaw Φ (redD1 Φ).1 (redClauseU Φ j).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by
      rintro (⟨_, i, h⟩ | ⟨i, h, _⟩)
      · have := i.2; simp at h; omega
      · simp at h; omega)
    (Or.inr (Or.inr (Or.inl ⟨rfl, j, rfl⟩)))

/-- Capacity on `(v_j, k)` is `1`. -/
theorem cap_eval_clauseV_k (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    vimaxRedCapRaw Φ (redClauseV Φ j).1 (redK Φ).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨i, h, _⟩) <;> simp at h; omega)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩))))

/-- Capacity on `(srcLeaf p, d₁)` is `3 * n + m`. -/
theorem cap_eval_srcLeaf_d1 (Φ : Computability.ThreeSATInstance) (p : Fin (vimaxRedM Φ)) :
    vimaxRedCapRaw Φ (redSrcLeaf Φ p).1 (redD1 Φ).1 = 3 * Φ.numVars + Φ.clauses.length := by
  have hp := p.2
  have h1 : ¬((redSrcLeaf Φ p).1 = 1 ∧ (redD1 Φ).1 = 2) := by simp
  have h2 : ¬(((redSrcLeaf Φ p).1 = 0 ∧ ∃ i : Fin Φ.numVars, (redD1 Φ).1 = 3 + 4 * i.1) ∨
      ∃ i : Fin Φ.numVars, (redSrcLeaf Φ p).1 = 3 + 4 * i.1 ∧
        ((redD1 Φ).1 = 3 + 4 * i.1 + 2 ∨ (redD1 Φ).1 = 3 + 4 * i.1 + 3)) := by
    rintro (⟨h, _⟩ | ⟨i, h, _⟩)
    · simp at h
    · have := i.2; simp at h; omega
  simp only [vimaxRedCapRaw_eq, h1, h2, ↓reduceIte]
  split_ifs with h3 h4
  · exfalso
    rcases h3 with ⟨i, _, h | h⟩ | ⟨i, h, _⟩ | ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, i, _, h, _⟩ |
      ⟨j, i, _, h, _⟩ | ⟨i, j, h, _⟩ | ⟨i, j, h, _⟩
    · simp at h
    · simp at h
    · have := i.2; simp at h; omega
    · simp at h
    · have := j.2; simp at h; omega
    · simp at h
    · simp at h
    · have := i.2; simp at h; omega
    · have := i.2; simp at h; omega
  · rfl
  · exact False.elim (h4 (Or.inl ⟨p, rfl, rfl⟩))

/-- Capacity on `(d₂, snkLeaf q)` is `3 * n + m`. -/
theorem cap_eval_d2_snkLeaf (Φ : Computability.ThreeSATInstance) (q : Fin (vimaxRedM Φ)) :
    vimaxRedCapRaw Φ (redD2 Φ).1 (redSnkLeaf Φ q).1 = 3 * Φ.numVars + Φ.clauses.length := by
  have hq := q.2
  have h1 : ¬((redD2 Φ).1 = 1 ∧ (redSnkLeaf Φ q).1 = 2) := by simp
  have h2 : ¬(((redD2 Φ).1 = 0 ∧ ∃ i : Fin Φ.numVars, (redSnkLeaf Φ q).1 = 3 + 4 * i.1) ∨
      ∃ i : Fin Φ.numVars, (redD2 Φ).1 = 3 + 4 * i.1 ∧
        ((redSnkLeaf Φ q).1 = 3 + 4 * i.1 + 2 ∨ (redSnkLeaf Φ q).1 = 3 + 4 * i.1 + 3)) := by
    rintro (⟨h, _⟩ | ⟨i, h, _⟩) <;> simp at h; omega
  simp only [vimaxRedCapRaw_eq, h1, h2, ↓reduceIte]
  split_ifs with h3 h4
  · exfalso
    rcases h3 with ⟨i, h | h, _⟩ | ⟨i, h, _⟩ | ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, i, h, _⟩ |
      ⟨j, i, h, _⟩ | ⟨i, j, h, _⟩ | ⟨i, j, h, _⟩
    · simp at h
    · simp at h
    · simp at h; omega
    · simp at h
    · simp at h; omega
    · simp at h; omega
    · simp at h; omega
    · simp at h
    · simp at h
  · rfl
  · exact False.elim (h4 (Or.inr ⟨rfl, q, rfl⟩))

/-- Capacity on `(u_j, t_i)` is `1` when clause `j` contains `x_i`. -/
theorem cap_eval_clauseU_varT (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) (i : Fin Φ.numVars) (hc : clauseHasLit Φ j.1 i.1 true = true) :
    vimaxRedCapRaw Φ (redClauseU Φ j).1 (redVarT Φ i).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by
      rintro (⟨h, _⟩ | ⟨k, h, _⟩)
      · simp at h
      · have := k.2; simp at h; omega)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl, hc⟩)))))

/-- Capacity on `(u_j, f_i)` is `1` when clause `j` contains `¬x_i`. -/
theorem cap_eval_clauseU_varF (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) (i : Fin Φ.numVars) (hc : clauseHasLit Φ j.1 i.1 false = true) :
    vimaxRedCapRaw Φ (redClauseU Φ j).1 (redVarF Φ i).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by
      rintro (⟨h, _⟩ | ⟨k, h, _⟩)
      · simp at h
      · have := k.2; simp at h; omega)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl, hc⟩))))))

/-- Capacity on `(t_i, v_j)` is `1` when clause `j` contains `x_i`. -/
theorem cap_eval_varT_clauseV (Φ : Computability.ThreeSATInstance)
    (i : Fin Φ.numVars) (j : Fin Φ.clauses.length) (hc : clauseHasLit Φ j.1 i.1 true = true) :
    vimaxRedCapRaw Φ (redVarT Φ i).1 (redClauseV Φ j).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, hc⟩)))))))

/-- Capacity on `(f_i, v_j)` is `1` when clause `j` contains `¬x_i`. -/
theorem cap_eval_varF_clauseV (Φ : Computability.ThreeSATInstance)
    (i : Fin Φ.numVars) (j : Fin Φ.clauses.length) (hc : clauseHasLit Φ j.1 i.1 false = true) :
    vimaxRedCapRaw Φ (redVarF Φ i).1 (redClauseV Φ j).1 = 1 :=
  cap_eval_eq_one (by simp)
    (by rintro (⟨h, _⟩ | ⟨k, h, _⟩) <;> simp at h; omega)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hc⟩)))))))

/-! ### 3. Forward-Closed Sets and Hub Degree Bounds -/

/-- `redRightSet Φ` has zero outgoing capacity to its complement. -/
theorem redRightSet_forwardClosed (Φ : Computability.ThreeSATInstance)
    (S : Set (Fin (vimaxRedNV Φ))) (u : Fin (vimaxRedNV Φ)) (hu : u ∈ redRightSet Φ)
    (w : Fin (vimaxRedNV Φ)) (hw : w ∉ redRightSet Φ) :
    deleteVertsCap (redCap Φ) S (.edge : UnitHom _ u w) = 0 := by
  refine deleteVertsCap_red_eq_zero Φ S ?_
  simp only [redRightSet, redSnkSet, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
    at hu hw
  rcases hu with rfl | ⟨q, rfl⟩
  · have hwsnk : ∀ q : Fin (vimaxRedM Φ),
        w.1 ≠ 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + vimaxRedM Φ + q.1 :=
      fun q h ↦ hw.2 q (Fin.ext h.symm)
    exact vimaxRedCapRaw_eq_zero_of (by simp)
      (by rintro ⟨h, _⟩; simp at h) (by rintro ⟨i, h, _⟩; simp at h; omega)
      (by rintro ⟨i, h | h, _⟩ <;> simp at h) (by rintro ⟨i, h, _⟩; simp at h; omega)
      (by simp) (by rintro ⟨j, h, _⟩; simp at h; omega)
      (by rintro ⟨j, i, h, _⟩; simp at h; omega) (by rintro ⟨j, i, h, _⟩; simp at h; omega)
      (by rintro ⟨i, j, h, _⟩; simp at h) (by rintro ⟨i, j, h, _⟩; simp at h)
      (by rintro ⟨p, h, _⟩; simp at h; omega) (by rintro ⟨_, q, h⟩; exact hwsnk q h)
  · have hq := q.2
    exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
      (by rintro ⟨h, _⟩; simp at h)
      (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨i, h | h, _⟩ <;> (have := i.2; simp at h; omega))
      (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
      (by simp)
      (by rintro ⟨j, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨p, h, _⟩; have := p.2; simp at h; omega)
      (by simp; omega)

/-- `redKeyRightSet Φ` has zero outgoing capacity to its complement. -/
theorem redKeyRightSet_forwardClosed (Φ : Computability.ThreeSATInstance)
    (S : Set (Fin (vimaxRedNV Φ))) (u : Fin (vimaxRedNV Φ)) (hu : u ∈ redKeyRightSet Φ)
    (w : Fin (vimaxRedNV Φ)) (hw : w ∉ redKeyRightSet Φ) :
    deleteVertsCap (redCap Φ) S (.edge : UnitHom _ u w) = 0 := by
  rw [redKeyRightSet_def] at hu
  rcases mem_insert.mp hu with rfl | huR
  · refine deleteVertsCap_red_eq_zero Φ S ?_
    have hwd2 : w.1 ≠ 2 := fun h ↦
      hw (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (Fin.ext h)))))
    exact vimaxRedCapRaw_eq_zero_of (by simp [hwd2])
      (by simp) (by rintro ⟨i, h, _⟩; simp at h; omega)
      (by rintro ⟨i, h | h, _⟩ <;> simp at h) (by rintro ⟨i, h, _⟩; simp at h)
      (by simp) (by rintro ⟨j, h, _⟩; simp at h)
      (by rintro ⟨j, i, h, _⟩; simp at h; omega) (by rintro ⟨j, i, h, _⟩; simp at h; omega)
      (by rintro ⟨i, j, h, _⟩; simp at h) (by rintro ⟨i, j, h, _⟩; simp at h)
      (by rintro ⟨p, h, _⟩; simp at h; omega) (by simp)
  · exact redRightSet_forwardClosed Φ S u huR w
      (fun h ↦ hw (by rw [redKeyRightSet_def]; exact mem_insert.mpr (Or.inr h)))

/-- Total outgoing capacity from `d₁` is at most `3 * n + m`. -/
theorem outCap_d1_le (Φ : Computability.ThreeSATInstance) :
    (∑ w : Fin (vimaxRedNV Φ), (vimaxRedCapRaw Φ (redD1 Φ).1 w.1 : ℤ)) ≤
      3 * Φ.numVars + Φ.clauses.length := by
  rw [← sum_subset (subset_univ ((univ.image (redVarA Φ)) ∪ (univ.image (redClauseU Φ))))
    fun w _ hw ↦ ?_]
  · have hdisj : Disjoint (univ.image (redVarA Φ)) (univ.image (redClauseU Φ)) := by
      rw [disjoint_left]; intro x hx1 hx2
      rcases mem_image.mp hx1 with ⟨i, _, rfl⟩; rcases mem_image.mp hx2 with ⟨j, _, h⟩
      have := congrArg Fin.val h; simp at this; omega
    rw [sum_union hdisj, sum_image (redVarA_inj Φ), sum_image (redClauseU_inj Φ)]
    simp only [cap_eval_d1_varA, cap_eval_d1_clauseU, Nat.cast_ofNat, Nat.cast_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; omega
  · simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists, Fin.ext_iff] at hw
    have h0 : vimaxRedCapRaw Φ (redD1 Φ).1 w.1 = 0 :=
      vimaxRedCapRaw_eq_zero_of (by simp)
        (by rintro ⟨_, i, h⟩; exact hw.1 i h.symm)
        (by rintro ⟨i, h, _⟩; simp at h; omega)
        (by rintro ⟨i, h | h, _⟩ <;> simp at h)
        (by rintro ⟨i, h, _⟩; simp at h)
        (by rintro ⟨_, j, h⟩; exact hw.2 j h.symm)
        (by rintro ⟨j, h, _⟩; simp at h)
        (by rintro ⟨j, i, h, _⟩; simp at h; omega)
        (by rintro ⟨j, i, h, _⟩; simp at h; omega)
        (by rintro ⟨i, j, h, _⟩; simp at h)
        (by rintro ⟨i, j, h, _⟩; simp at h)
        (by rintro ⟨p, h, _⟩; simp at h; omega) (by simp)
    rw [h0]; rfl

/-- Total incoming capacity into `d₂` is at most `3 * n + m`. -/
theorem inCap_d2_le (Φ : Computability.ThreeSATInstance) :
    (∑ u : Fin (vimaxRedNV Φ), (vimaxRedCapRaw Φ u.1 (redD2 Φ).1 : ℤ)) ≤
      3 * Φ.numVars + Φ.clauses.length := by
  let S : Finset (Fin (vimaxRedNV Φ)) :=
    insert (redK Φ) ((univ.image (redVarT Φ)) ∪ (univ.image (redVarF Φ)))
  rw [← sum_subset (subset_univ S) fun u _ hu ↦ ?_]
  · have hkNot : redK Φ ∉ (univ.image (redVarT Φ)) ∪ (univ.image (redVarF Φ)) := by
      simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists]
      exact ⟨fun i h ↦ by have := congrArg Fin.val h; simp at this,
        fun i h ↦ by have := congrArg Fin.val h; simp at this⟩
    have hdisj : Disjoint (univ.image (redVarT Φ)) (univ.image (redVarF Φ)) := by
      rw [disjoint_left]; intro x hx1 hx2
      rcases mem_image.mp hx1 with ⟨i, _, rfl⟩; rcases mem_image.mp hx2 with ⟨j, _, h⟩
      have := congrArg Fin.val h; simp at this; omega
    rw [sum_insert hkNot, sum_union hdisj, sum_image (redVarT_inj Φ), sum_image (redVarF_inj Φ)]
    simp only [cap_eval_kd2, cap_eval_varT_d2, cap_eval_varF_d2, Nat.cast_add, Nat.cast_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; omega
  · simp only [S, mem_insert, mem_union, mem_image, mem_univ, true_and, not_or, not_exists,
      Fin.ext_iff] at hu
    have h0 : vimaxRedCapRaw Φ u.1 (redD2 Φ).1 = 0 :=
      vimaxRedCapRaw_eq_zero_of (by rintro ⟨h, _⟩; exact hu.1 h)
        (by rintro ⟨_, i, h⟩; simp at h; omega)
        (by rintro ⟨i, _, h | h⟩ <;> simp at h)
        (by
          rintro ⟨i, h | h, _⟩
          · exact hu.2.1 i h.symm
          · exact hu.2.2 i h.symm)
        (by simp) (by rintro ⟨_, j, h⟩; simp at h; omega) (by simp)
        (by rintro ⟨j, i, _, h, _⟩; simp at h)
        (by rintro ⟨j, i, _, h, _⟩; simp at h)
        (by rintro ⟨i, j, _, h, _⟩; simp at h; omega)
        (by rintro ⟨i, j, _, h, _⟩; simp at h; omega)
        (by simp) (by rintro ⟨_, q, h⟩; simp at h; omega)
    rw [h0]; rfl

end Papers.arxiv_2302_01227

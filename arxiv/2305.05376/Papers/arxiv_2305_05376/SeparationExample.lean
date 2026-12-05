module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zanyar A. Ameen, "A note on somewhat fuzzy
   continuity", arXiv:2305.05376 (v1), https://arxiv.org/abs/2305.05376, DOI:
   https://doi.org/10.22105/jfea.2022.356442.1230. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05376.SomewhatFuzzyContinuity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Example 2.4 and Non-Reversibility Witnesses (`arXiv:2305.05376v1`)

This module formalizes Example 2.4 and the non-reversibility of the
implications in Diagrams 1 and 2 of Zanyar A. Ameen, *A note on somewhat fuzzy continuity*
(`arXiv:2305.05376v1`), on canonical Chang fuzzy topological spaces
(`FuzzyTopology.FuzzyTopologicalSpace`) using standard Lean axioms:

1. **Piecewise-linear fuzzy sets on `[0, 1]`** (`unitInterval`): `exMu`, `exLambda`,
   `exSigma = exMu ⊔ exLambda`, `exAlpha`, and `exBeta`.
2. **Five-element Chang fuzzy topology** (`exTopology`): verification that
   $\mathcal{T} = \{0, \mu, \lambda, \sigma, 1\}$ is a Chang fuzzy topology on $\mathbb{I}$.
3. **Diagram 1 separation** (Example 2.4):
   - `exAlpha` is fuzzy semiopen (`exAlpha_isFuzzySemiopen`) without being fuzzy open
     (`exAlpha_not_isOpen`).
   - `exBeta` is somewhat fuzzy open (`exBeta_isSomewhatFuzzyOpen`) without being fuzzy semiopen
     (`exBeta_not_isFuzzySemiopen`).
4. **Diagram 2 separation**: via the canonical three-element generated fuzzy topologies
   `threeSetTopology exAlpha` and `threeSetTopology exBeta`, the identity map on `unitInterval`
   separates fuzzy semicontinuity from fuzzy continuity, somewhat fuzzy continuity from fuzzy
   semicontinuity, fuzzy semiopenness from fuzzy openness, and somewhat fuzzy openness from fuzzy
   semiopenness.

## Main declarations

- `Papers.arxiv_2305_05376.exMu`, `Papers.arxiv_2305_05376.exLambda`,
  `Papers.arxiv_2305_05376.exSigma`, `Papers.arxiv_2305_05376.exAlpha`,
  `Papers.arxiv_2305_05376.exBeta`: the five fuzzy sets of Example 2.4 on `unitInterval`.
- `Papers.arxiv_2305_05376.exTopology`,
  `Papers.arxiv_2305_05376.exTopology_sSup`,
  `Papers.arxiv_2305_05376.exTopology_isOpen_iff`:
  Chang fuzzy topology $\mathcal{T} = \{0, \mu, \lambda, \sigma, 1\}$ on `unitInterval`.
- `Papers.arxiv_2305_05376.exAlpha_isFuzzySemiopen`,
  `Papers.arxiv_2305_05376.exAlpha_not_isOpen`: `α` is fuzzy semiopen and not fuzzy open.
- `Papers.arxiv_2305_05376.exBeta_isSomewhatFuzzyOpen`,
  `Papers.arxiv_2305_05376.exBeta_not_isFuzzySemiopen`:
  `β` is somewhat fuzzy open and not fuzzy semiopen.
- `Papers.arxiv_2305_05376.threeSetTopology`,
  `Papers.arxiv_2305_05376.threeSetTopology_isOpen_iff`,
  `Papers.arxiv_2305_05376.id_isFuzzySemicontinuous_not_isFuzzyContinuous`,
  `Papers.arxiv_2305_05376.id_isSomewhatFuzzyContinuous_not_isFuzzySemicontinuous`,
  `Papers.arxiv_2305_05376.id_isFuzzySemiopenMap_not_isFuzzyOpenMap`,
  `Papers.arxiv_2305_05376.id_isSomewhatFuzzyOpenMap_not_isFuzzySemiopenMap`:
  non-reversibility witnesses for Diagram 2 and intended-domain non-vacuity of Theorem 2.5.

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Example 2.4 (`\label{ex1}`, lines 160–200): `exMu`, `exLambda`, `exSigma`, `exAlpha`, `exBeta`,
  `exTopology`, `exAlpha_isFuzzySemiopen`, `exAlpha_not_isOpen`,
  `exBeta_isSomewhatFuzzyOpen`, `exBeta_not_isFuzzySemiopen`.
- Diagram 1 (`\label{D1}`, lines 150–160) & Diagram 2 (`\label{D2}`, lines 204–224):
  non-reversibility witnesses in `threeSetTopology` and `exTopology`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05376

open unitInterval FuzzySet FuzzyTopology

section ExampleSets

private lemma projIcc_unit_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    Set.projIcc (0 : ℝ) 1 zero_le_one r = 0 :=
  Set.projIcc_of_le_left zero_le_one hr

private lemma projIcc_unit_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    Set.projIcc (0 : ℝ) 1 zero_le_one r = 1 :=
  Set.projIcc_of_right_le zero_le_one hr

private lemma coe_projIcc_unit_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r := by
  rw [Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

/-- The piecewise-linear fuzzy set `exMu` on `unitInterval`: `0` on `[0, 1/2]` and `2x - 1` on
`[1/2, 1]`. -/
def exMu : LFuzzySet unitInterval unitInterval where
  memGrade x := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (x : ℝ) - 1)

/-- Pointwise evaluation of `exMu` on `[0, 1/2]`. -/
lemma exMu_of_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) : exMu x = 0 :=
  projIcc_unit_of_nonpos (by linarith)

/-- Pointwise evaluation of `exMu` on `[1/2, 1]`. -/
lemma coe_exMu_of_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    (exMu x : ℝ) = 2 * (x : ℝ) - 1 :=
  coe_projIcc_unit_of_mem (by linarith) (by linarith [unitInterval.le_one x])

/-- The piecewise-linear fuzzy set `exLambda` on `unitInterval`: `1` on `[0, 1/4]`, `-4x + 2` on
`[1/4, 1/2]`, and `0` on `[1/2, 1]`. -/
def exLambda : LFuzzySet unitInterval unitInterval where
  memGrade x := Set.projIcc (0 : ℝ) 1 zero_le_one (-4 * (x : ℝ) + 2)

/-- Pointwise evaluation of `exLambda` on `[0, 1/4]`. -/
lemma exLambda_of_le_quarter {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 4) : exLambda x = 1 :=
  projIcc_unit_of_one_le (by linarith)

/-- Pointwise evaluation of `exLambda` on `[1/4, 1/2]`. -/
lemma coe_exLambda_of_quarter_le_half {x : unitInterval}
    (hx1 : 1 / 4 ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 1 / 2) :
    (exLambda x : ℝ) = -4 * (x : ℝ) + 2 :=
  coe_projIcc_unit_of_mem (by linarith) (by linarith)

/-- Pointwise evaluation of `exLambda` on `[1/2, 1]`. -/
lemma exLambda_of_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) : exLambda x = 0 :=
  projIcc_unit_of_nonpos (by linarith)

/-- The piecewise-linear fuzzy set `exSigma = exMu ⊔ exLambda` on `unitInterval`: `1` on
`[0, 1/4]`, `-4x + 2` on `[1/4, 1/2]`, and `2x - 1` on `[1/2, 1]`. -/
def exSigma : LFuzzySet unitInterval unitInterval := exMu ⊔ exLambda

/-- Definitional unfolding of `exSigma`. -/
lemma exSigma_def : exSigma = exMu ⊔ exLambda := by rfl

/-- Pointwise evaluation of `exSigma` on `[0, 1/4]`. -/
lemma exSigma_of_le_quarter {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 4) : exSigma x = 1 := by
  change exMu x ⊔ exLambda x = 1
  rw [exMu_of_le_half (by linarith), exLambda_of_le_quarter hx]
  exact bot_sup_eq 1

/-- Pointwise evaluation of `exSigma` on `[1/4, 1/2]`. -/
lemma coe_exSigma_of_quarter_le_half {x : unitInterval}
    (hx1 : 1 / 4 ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 1 / 2) :
    (exSigma x : ℝ) = -4 * (x : ℝ) + 2 := by
  have h1 : exMu x = 0 := exMu_of_le_half hx2
  have h2 : exSigma x = exLambda x := by
    change exMu x ⊔ exLambda x = exLambda x
    rw [h1]
    exact bot_sup_eq (exLambda x)
  rw [h2, coe_exLambda_of_quarter_le_half hx1 hx2]

/-- Pointwise evaluation of `exSigma` on `[1/2, 1]`. -/
lemma coe_exSigma_of_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    (exSigma x : ℝ) = 2 * (x : ℝ) - 1 := by
  have h1 : exLambda x = 0 := exLambda_of_half_le hx
  have h2 : exSigma x = exMu x := by
    change exMu x ⊔ exLambda x = exMu x
    rw [h1]
    exact sup_bot_eq (exMu x)
  rw [h2, coe_exMu_of_half_le hx]

/-- The piecewise-linear fuzzy set `exAlpha` on `unitInterval`: `0` on `[0, 1/4]` and
`4x/3 - 1/3` on `[1/4, 1]`. -/
def exAlpha : LFuzzySet unitInterval unitInterval where
  memGrade x := Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (x : ℝ) / 3 - 1 / 3)

/-- Pointwise evaluation of `exAlpha` on `[0, 1/4]`. -/
lemma exAlpha_of_le_quarter {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 4) : exAlpha x = 0 :=
  projIcc_unit_of_nonpos (by linarith)

/-- Pointwise evaluation of `exAlpha` on `[1/4, 1]`. -/
lemma coe_exAlpha_of_quarter_le {x : unitInterval} (hx : 1 / 4 ≤ (x : ℝ)) :
    (exAlpha x : ℝ) = 4 * (x : ℝ) / 3 - 1 / 3 :=
  coe_projIcc_unit_of_mem (by linarith) (by linarith [unitInterval.le_one x])

/-- The piecewise-linear fuzzy set `exBeta` on `unitInterval`: `2x` on `[0, 1/2]` and `1` on
`[1/2, 1]`. -/
def exBeta : LFuzzySet unitInterval unitInterval where
  memGrade x := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (x : ℝ))

/-- Pointwise evaluation of `exBeta` on `[0, 1/2]`. -/
lemma coe_exBeta_of_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    (exBeta x : ℝ) = 2 * (x : ℝ) :=
  coe_projIcc_unit_of_mem (by linarith [unitInterval.nonneg x]) (by linarith)

/-- Pointwise evaluation of `exBeta` on `[1/2, 1]`. -/
lemma exBeta_of_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) : exBeta x = 1 :=
  projIcc_unit_of_one_le (by linarith)

end ExampleSets

section ExampleTopology

private lemma exMu_inf_exLambda : exMu ⊓ exLambda = ⊥ := by
  ext x
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · simp [exMu_of_le_half hx]
  · simp [exLambda_of_half_le hx]

private lemma exMu_le_exSigma : exMu ≤ exSigma := le_sup_left

private lemma exLambda_le_exSigma : exLambda ≤ exSigma := le_sup_right

private lemma exMu_inf_exSigma : exMu ⊓ exSigma = exMu :=
  inf_of_le_left exMu_le_exSigma

private lemma exLambda_inf_exSigma : exLambda ⊓ exSigma = exLambda :=
  inf_of_le_left exLambda_le_exSigma

/-- Closure of the five-element collection `{0, μ, λ, σ, 1}` under arbitrary joins. -/
lemma exTopology_sSup (S : Set (LFuzzySet unitInterval unitInterval))
    (hS : ∀ ν ∈ S, ν = ⊥ ∨ ν = exMu ∨ ν = exLambda ∨ ν = exSigma ∨ ν = ⊤) :
    sSup S = ⊥ ∨ sSup S = exMu ∨ sSup S = exLambda ∨ sSup S = exSigma ∨ sSup S = ⊤ := by
  by_cases htop : ⊤ ∈ S
  · exact Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm le_top (le_sSup htop)))))
  · by_cases hsig : exSigma ∈ S
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      refine le_antisymm (sSup_le fun ν hν ↦ ?_) (le_sSup hsig)
      rcases hS ν hν with rfl | rfl | rfl | rfl | rfl
      · exact bot_le
      · exact exMu_le_exSigma
      · exact exLambda_le_exSigma
      · exact le_rfl
      · exact absurd hν htop
    · by_cases hmu : exMu ∈ S <;> by_cases hlam : exLambda ∈ S
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        refine le_antisymm (sSup_le fun ν hν ↦ ?_) (sup_le (le_sSup hmu) (le_sSup hlam))
        rcases hS ν hν with rfl | rfl | rfl | rfl | rfl
        · exact bot_le
        · exact exMu_le_exSigma
        · exact exLambda_le_exSigma
        · exact absurd hν hsig
        · exact absurd hν htop
      · refine Or.inr (Or.inl ?_)
        refine le_antisymm (sSup_le fun ν hν ↦ ?_) (le_sSup hmu)
        rcases hS ν hν with rfl | rfl | rfl | rfl | rfl
        · exact bot_le
        · exact le_rfl
        · exact absurd hν hlam
        · exact absurd hν hsig
        · exact absurd hν htop
      · refine Or.inr (Or.inr (Or.inl ?_))
        refine le_antisymm (sSup_le fun ν hν ↦ ?_) (le_sSup hlam)
        rcases hS ν hν with rfl | rfl | rfl | rfl | rfl
        · exact bot_le
        · exact absurd hν hmu
        · exact le_rfl
        · exact absurd hν hsig
        · exact absurd hν htop
      · refine Or.inl ?_
        refine le_antisymm (sSup_le fun ν hν ↦ ?_) bot_le
        rcases hS ν hν with rfl | rfl | rfl | rfl | rfl
        · exact le_rfl
        · exact absurd hν hmu
        · exact absurd hν hlam
        · exact absurd hν hsig
        · exact absurd hν htop

/-- The five-element Chang fuzzy topology `{⊥, exMu, exLambda, exSigma, ⊤}` on `unitInterval`. -/
def exTopology : FuzzyTopologicalSpace unitInterval where
  IsOpen ν := ν = ⊥ ∨ ν = exMu ∨ ν = exLambda ∨ ν = exSigma ∨ ν = ⊤
  isOpen_bot := Or.inl rfl
  isOpen_top := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inf := by
    rintro ν₁ ν₂ (rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (bot_inf_eq _)
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inr (Or.inl (inf_idem exMu))
    · exact Or.inl exMu_inf_exLambda
    · exact Or.inr (Or.inl exMu_inf_exSigma)
    · exact Or.inr (Or.inl (inf_top_eq _))
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inl (inf_comm exLambda exMu ▸ exMu_inf_exLambda)
    · exact Or.inr (Or.inr (Or.inl (inf_idem exLambda)))
    · exact Or.inr (Or.inr (Or.inl exLambda_inf_exSigma))
    · exact Or.inr (Or.inr (Or.inl (inf_top_eq _)))
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inr (Or.inl (inf_comm exSigma exMu ▸ exMu_inf_exSigma))
    · exact Or.inr (Or.inr (Or.inl (inf_comm exSigma exLambda ▸ exLambda_inf_exSigma)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (inf_idem exSigma))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (inf_top_eq _))))
    · exact Or.inl (inf_bot_eq _)
    · exact Or.inr (Or.inl (top_inf_eq _))
    · exact Or.inr (Or.inr (Or.inl (top_inf_eq _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (top_inf_eq _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (top_inf_eq _))))
  isOpen_sSup := by
    intro S hS
    exact exTopology_sSup S hS

/-- Characterization of fuzzy open sets in `exTopology`. -/
lemma exTopology_isOpen_iff {ν : LFuzzySet unitInterval unitInterval} :
    exTopology.IsOpen ν ↔
      ν = ⊥ ∨ ν = exMu ∨ ν = exLambda ∨ ν = exSigma ∨ ν = ⊤ := Iff.rfl

private lemma exMu_le_exAlpha : exMu ≤ exAlpha := by
  intro x
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [exMu_of_le_half hx]
    exact bot_le
  · rw [← Subtype.coe_le_coe, coe_exMu_of_half_le hx,
      coe_exAlpha_of_quarter_le (by linarith)]
    linarith [unitInterval.le_one x]

private lemma exMu_le_exBeta : exMu ≤ exBeta := by
  intro x
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [exMu_of_le_half hx]
    exact bot_le
  · rw [exBeta_of_half_le hx]
    exact le_top

private lemma not_exLambda_le_exAlpha : ¬ (exLambda ≤ exAlpha) := by
  intro h
  have h0 := h 0
  have hl : exLambda 0 = 1 := exLambda_of_le_quarter (by norm_num)
  have ha : exAlpha 0 = 0 := exAlpha_of_le_quarter (by norm_num)
  rw [← Subtype.coe_le_coe, hl, ha] at h0
  norm_num at h0

private lemma not_exLambda_le_exBeta : ¬ (exLambda ≤ exBeta) := by
  intro h
  have h0 := h 0
  have hl : exLambda 0 = 1 := exLambda_of_le_quarter (by norm_num)
  have hb : (exBeta 0 : ℝ) = 0 := by simpa using coe_exBeta_of_le_half (x := 0) (by norm_num)
  rw [← Subtype.coe_le_coe, hl, hb] at h0
  norm_num at h0

private lemma interior_exAlpha : exTopology.interior exAlpha = exMu := by
  refine le_antisymm ?_ (FuzzyTopologicalSpace.le_interior
    (by rw [exTopology_isOpen_iff]; exact Or.inr (Or.inl rfl)) exMu_le_exAlpha)
  rw [FuzzyTopologicalSpace.interior_def]
  refine sSup_le fun ν hν ↦ ?_
  have hopen : exTopology.IsOpen ν := hν.1
  rw [exTopology_isOpen_iff] at hopen
  rcases hopen with rfl | rfl | rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · exact absurd hν.2 not_exLambda_le_exAlpha
  · exact absurd (exLambda_le_exSigma.trans hν.2) not_exLambda_le_exAlpha
  · exact absurd (exLambda_le_exSigma.trans (le_top.trans hν.2)) not_exLambda_le_exAlpha

private lemma interior_exBeta : exTopology.interior exBeta = exMu := by
  refine le_antisymm ?_ (FuzzyTopologicalSpace.le_interior
    (by rw [exTopology_isOpen_iff]; exact Or.inr (Or.inl rfl)) exMu_le_exBeta)
  rw [FuzzyTopologicalSpace.interior_def]
  refine sSup_le fun ν hν ↦ ?_
  have hopen : exTopology.IsOpen ν := hν.1
  rw [exTopology_isOpen_iff] at hopen
  rcases hopen with rfl | rfl | rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · exact absurd hν.2 not_exLambda_le_exBeta
  · exact absurd (exLambda_le_exSigma.trans hν.2) not_exLambda_le_exBeta
  · exact absurd (exLambda_le_exSigma.trans (le_top.trans hν.2)) not_exLambda_le_exBeta

private lemma exMu_le_compl_exLambda : exMu ≤ exLambda.compl := by
  intro x
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · rw [exMu_of_le_half hx]
    exact bot_le
  · rw [LFuzzySet.compl_apply, exLambda_of_half_le hx, unitInterval.symm_zero]
    exact le_top

private lemma not_exMu_le_compl_exMu : ¬ (exMu ≤ exMu.compl) := by
  intro h
  have h1 := h 1
  have hm : (exMu 1 : ℝ) = 1 := by
    rw [coe_exMu_of_half_le (by norm_num)]
    norm_num
  rw [← Subtype.coe_le_coe, LFuzzySet.compl_apply, unitInterval.coe_symm_eq, hm] at h1
  linarith

private lemma closure_exMu : exTopology.closure exMu = exLambda.compl := by
  refine le_antisymm (FuzzyTopologicalSpace.closure_le ?_ exMu_le_compl_exLambda) ?_
  · rw [exTopology.isClosed_compl_iff, exTopology_isOpen_iff]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [FuzzyTopologicalSpace.closure_def]
    refine le_sInf fun ν hν ↦ ?_
    have hc : exTopology.IsOpen ν.compl := exTopology.isClosed_iff.mp hν.1
    rw [exTopology_isOpen_iff] at hc
    rcases hc with h | h | h | h | h
    · have : ν = ⊤ := by simpa using congrArg LFuzzySet.compl h
      rw [this]
      exact le_top
    · have : ν = exMu.compl := by simpa using congrArg LFuzzySet.compl h
      rw [this] at hν
      exact absurd hν.2 not_exMu_le_compl_exMu
    · have : ν = exLambda.compl := by simpa using congrArg LFuzzySet.compl h
      rw [this]
    · have : ν = exSigma.compl := by simpa using congrArg LFuzzySet.compl h
      have hle : exMu ≤ exMu.compl := by
        refine hν.2.trans ?_
        rw [this, LFuzzySet.compl_le_compl_iff]
        exact exMu_le_exSigma
      exact absurd hle not_exMu_le_compl_exMu
    · have : ν = ⊥ := by simpa using congrArg LFuzzySet.compl h
      rw [this] at hν
      exact absurd (hν.2.trans (bot_le : (⊥ : LFuzzySet unitInterval unitInterval) ≤
        exMu.compl)) not_exMu_le_compl_exMu

/-- The fuzzy set `exAlpha` is fuzzy semiopen in `exTopology`. -/
theorem exAlpha_isFuzzySemiopen : IsFuzzySemiopen exTopology exAlpha := by
  rw [isFuzzySemiopen_iff, interior_exAlpha, closure_exMu]
  intro x
  rcases le_total (x : ℝ) (1 / 4) with hx1 | hx1
  · rw [exAlpha_of_le_quarter hx1]
    exact bot_le
  · rcases le_total (x : ℝ) (1 / 2) with hx2 | hx2
    · rw [← Subtype.coe_le_coe, coe_exAlpha_of_quarter_le hx1,
        LFuzzySet.compl_apply, unitInterval.coe_symm_eq, coe_exLambda_of_quarter_le_half hx1 hx2]
      linarith
    · rw [LFuzzySet.compl_apply, exLambda_of_half_le hx2, unitInterval.symm_zero]
      exact le_top

/-- The fuzzy set `exAlpha` is not fuzzy open in `exTopology`. -/
theorem exAlpha_not_isOpen : ¬ exTopology.IsOpen exAlpha := by
  intro h
  rw [exTopology_isOpen_iff] at h
  let halfPt : unitInterval := ⟨1 / 2, by norm_num⟩
  have ha : (exAlpha halfPt : ℝ) = 1 / 3 := by
    rw [coe_exAlpha_of_quarter_le (by norm_num)]
    norm_num [halfPt]
  rcases h with h | h | h | h | h
  · have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f halfPt : ℝ)) h
    simp only [LFuzzySet.bot_apply] at h0
    change (exAlpha halfPt : ℝ) = (0 : unitInterval) at h0
    rw [ha] at h0
    norm_num at h0
  · have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f halfPt : ℝ)) h
    have hm : exMu halfPt = 0 := exMu_of_le_half (x := halfPt) (by norm_num)
    rw [hm] at h0
    change (exAlpha halfPt : ℝ) = (0 : unitInterval) at h0
    rw [ha] at h0
    norm_num at h0
  · have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f halfPt : ℝ)) h
    have hl : exLambda halfPt = 0 := exLambda_of_half_le (x := halfPt) (by norm_num)
    rw [hl] at h0
    change (exAlpha halfPt : ℝ) = (0 : unitInterval) at h0
    rw [ha] at h0
    norm_num at h0
  · have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f halfPt : ℝ)) h
    have hs : (exSigma halfPt : ℝ) = 0 := by
      rw [coe_exSigma_of_half_le (by norm_num)]
      norm_num [halfPt]
    rw [hs, ha] at h0
    norm_num at h0
  · have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f halfPt : ℝ)) h
    simp only [LFuzzySet.top_apply] at h0
    change (exAlpha halfPt : ℝ) = (1 : unitInterval) at h0
    rw [ha] at h0
    norm_num at h0

/-- The fuzzy set `exBeta` is somewhat fuzzy open in `exTopology`. -/
theorem exBeta_isSomewhatFuzzyOpen : IsSomewhatFuzzyOpen exTopology exBeta := by
  rw [isSomewhatFuzzyOpen_iff, interior_exBeta]
  refine Or.inr fun h ↦ ?_
  have h1 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f 1 : ℝ)) h
  have hm : (exMu 1 : ℝ) = 1 := by
    rw [coe_exMu_of_half_le (by norm_num)]
    norm_num
  simp only [LFuzzySet.bot_apply] at h1
  change (exMu 1 : ℝ) = (0 : unitInterval) at h1
  rw [hm] at h1
  norm_num at h1

/-- The fuzzy set `exBeta` is not fuzzy semiopen in `exTopology`. -/
theorem exBeta_not_isFuzzySemiopen : ¬ IsFuzzySemiopen exTopology exBeta := by
  intro h
  rw [isFuzzySemiopen_iff, interior_exBeta, closure_exMu] at h
  let quarterPt : unitInterval := ⟨1 / 4, by norm_num⟩
  have hq := h quarterPt
  have hb : (exBeta quarterPt : ℝ) = 1 / 2 := by
    rw [coe_exBeta_of_le_half (by norm_num)]
    norm_num [quarterPt]
  have hl : exLambda quarterPt = 1 := exLambda_of_le_quarter (x := quarterPt) (by norm_num)
  rw [← Subtype.coe_le_coe, LFuzzySet.compl_apply, hl, unitInterval.symm_one, hb] at hq
  change (1 / 2 : ℝ) ≤ (0 : unitInterval) at hq
  norm_num at hq

end ExampleTopology

section Diagram2Witnesses

/-- The three-element Chang fuzzy topology `{⊥, η, ⊤}` generated by a single fuzzy set `η` on
`X`. -/
def threeSetTopology {X : Type*} (η : LFuzzySet unitInterval X) :
    FuzzyTopologicalSpace X where
  IsOpen ν := ν = ⊥ ∨ ν = η ∨ ν = ⊤
  isOpen_bot := Or.inl rfl
  isOpen_top := Or.inr (Or.inr rfl)
  isOpen_inf := by
    rintro ν₁ ν₂ (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  isOpen_sSup := by
    intro S hS
    by_cases htop : ⊤ ∈ S
    · exact Or.inr (Or.inr (le_antisymm le_top (le_sSup htop)))
    · by_cases heta : η ∈ S
      · refine Or.inr (Or.inl (le_antisymm (sSup_le fun ν hν ↦ ?_) (le_sSup heta)))
        rcases hS ν hν with rfl | rfl | rfl
        · exact bot_le
        · exact le_rfl
        · exact absurd hν htop
      · refine Or.inl (le_antisymm (sSup_le fun ν hν ↦ ?_) bot_le)
        rcases hS ν hν with rfl | rfl | rfl
        · exact le_rfl
        · exact absurd hν heta
        · exact absurd hν htop

/-- Characterization of fuzzy open sets in `threeSetTopology η`. -/
@[simp, grind =]
lemma threeSetTopology_isOpen_iff {X : Type*} {η ν : LFuzzySet unitInterval X} :
    (threeSetTopology η).IsOpen ν ↔ ν = ⊥ ∨ ν = η ∨ ν = ⊤ := Iff.rfl

private lemma comap_id {X : Type*} (ν : LFuzzySet unitInterval X) :
    ν.comap (id : X → X) = ν := by
  ext x; rfl

private lemma map_id {X : Type*} (ν : LFuzzySet unitInterval X) :
    ν.map (id : X → X) = ν := LFuzzySet.map_id ν

/-- The identity map from `exTopology` to `threeSetTopology exAlpha` is fuzzy semicontinuous
without being fuzzy continuous. -/
theorem id_isFuzzySemicontinuous_not_isFuzzyContinuous :
    IsFuzzySemicontinuous exTopology (threeSetTopology exAlpha) id ∧
      ¬ IsFuzzyContinuous exTopology (threeSetTopology exAlpha) id := by
  rw [isFuzzySemicontinuous_iff, isFuzzyContinuous_iff]
  constructor
  · rintro β (rfl | rfl | rfl)
    · rw [comap_id]; exact isFuzzySemiopen_bot exTopology
    · rw [comap_id]; exact exAlpha_isFuzzySemiopen
    · rw [comap_id]; exact isFuzzySemiopen_top exTopology
  · intro hcont
    have h1 := hcont exAlpha (Or.inr (Or.inl rfl))
    rw [comap_id] at h1
    exact exAlpha_not_isOpen h1

/-- The identity map from `exTopology` to `threeSetTopology exBeta` is somewhat fuzzy continuous
without being fuzzy semicontinuous. -/
theorem id_isSomewhatFuzzyContinuous_not_isFuzzySemicontinuous :
    IsSomewhatFuzzyContinuous exTopology (threeSetTopology exBeta) id ∧
      ¬ IsFuzzySemicontinuous exTopology (threeSetTopology exBeta) id := by
  rw [isSomewhatFuzzyContinuous_iff, isFuzzySemicontinuous_iff]
  constructor
  · rintro β (rfl | rfl | rfl)
    · rw [comap_id]; exact isSomewhatFuzzyOpen_bot exTopology
    · rw [comap_id]; exact exBeta_isSomewhatFuzzyOpen
    · rw [comap_id, isSomewhatFuzzyOpen_iff, exTopology.interior_top]
      refine Or.inr fun h ↦ ?_
      have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f 0 : ℝ)) h
      simp at h0
  · intro hsemi
    have h1 := hsemi exBeta (Or.inr (Or.inl rfl))
    rw [comap_id] at h1
    exact exBeta_not_isFuzzySemiopen h1

/-- The identity map from `threeSetTopology exAlpha` to `exTopology` is fuzzy semiopen without
being fuzzy open. -/
theorem id_isFuzzySemiopenMap_not_isFuzzyOpenMap :
    IsFuzzySemiopenMap (threeSetTopology exAlpha) exTopology id ∧
      ¬ IsFuzzyOpenMap (threeSetTopology exAlpha) exTopology id := by
  rw [isFuzzySemiopenMap_iff, isFuzzyOpenMap_iff]
  constructor
  · rintro α (rfl | rfl | rfl)
    · rw [map_id]; exact isFuzzySemiopen_bot exTopology
    · rw [map_id]; exact exAlpha_isFuzzySemiopen
    · rw [map_id]; exact isFuzzySemiopen_top exTopology
  · intro hopen
    have h1 := hopen exAlpha (Or.inr (Or.inl rfl))
    rw [map_id] at h1
    exact exAlpha_not_isOpen h1

/-- The identity map from `threeSetTopology exBeta` to `exTopology` is somewhat fuzzy open without
being fuzzy semiopen. -/
theorem id_isSomewhatFuzzyOpenMap_not_isFuzzySemiopenMap :
    IsSomewhatFuzzyOpenMap (threeSetTopology exBeta) exTopology id ∧
      ¬ IsFuzzySemiopenMap (threeSetTopology exBeta) exTopology id := by
  rw [isSomewhatFuzzyOpenMap_iff, isFuzzySemiopenMap_iff]
  constructor
  · rintro α (rfl | rfl | rfl)
    · rw [map_id]; exact isSomewhatFuzzyOpen_bot exTopology
    · rw [map_id]; exact exBeta_isSomewhatFuzzyOpen
    · rw [map_id, isSomewhatFuzzyOpen_iff, exTopology.interior_top]
      refine Or.inr fun h ↦ ?_
      have h0 := congrArg (fun f : LFuzzySet unitInterval unitInterval ↦ (f 0 : ℝ)) h
      simp at h0
  · intro hsemi
    have h1 := hsemi exBeta (Or.inr (Or.inl rfl))
    rw [map_id] at h1
    exact exBeta_not_isFuzzySemiopen h1

end Diagram2Witnesses

end Papers.arxiv_2305_05376

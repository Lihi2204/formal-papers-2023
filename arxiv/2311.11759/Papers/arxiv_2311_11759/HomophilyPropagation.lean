module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Unveiling
   the Unseen Potential of Graph Learning through MLPs: Effective Graph Learners Using
   Propagation-Embracing MLPs", arXiv:2311.11759 (v1), https://arxiv.org/abs/2311.11759v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11759.Defs

/-!
# Label and Soft-Label Propagation Formulas Under Uniform Graph Homophily

Formalization of the Appendix A propagation calculations of
Yong-Min Shin and Won-Yong Shin, *Unveiling the Unseen Potential of Graph Learning through MLPs:
Effective Graph Learners Using Propagation-Embracing MLPs* (`arXiv:2311.11759v1`), proved under
standard Lean axioms.

On a finite `d`-regular graph `G : SimpleGraph V` (`0 < d`) whose vertex labels `y : V → Y`
(`2 ≤ |Y|`) satisfy uniform node homophily `h`, this module derives the closed-form entrywise
propagation formulas for `(A + I) Y` (Equation (A.2)), `(γ A + (1 - γ) I) Y`
(Equation (A.3)), `(γ \tilde{A} + (1 - γ) I) Y` (Equation (A.4)), clean uniform soft-label teacher
predictions (Equations (A.6)–(A.7)), and imperfect
teacher predictions with error rate `ε` (Equations (A.8)–(A.9)) across deterministic
neighbor-group decompositions, independent-error expectations, and single-node perturbations.

## Main declarations

- `Papers.arxiv_2311_11759.uniformSoftLabelMatrix`,
  `Papers.arxiv_2311_11759.IsUniformHomophilousGraph`: uniform soft-label prediction matrix and
  `d`-regular uniform node-homophily predicate.
- `Papers.arxiv_2311_11759.adjAddOne_mul_oneHotLabel_apply`,
  `Papers.arxiv_2311_11759.unnormProp_mul_oneHotLabel_apply`,
  `Papers.arxiv_2311_11759.pdStep_oneHotLabel_apply`,
  `Papers.arxiv_2311_11759.cleanBeta`, `Papers.arxiv_2311_11759.cleanBetaPrime`,
  `Papers.arxiv_2311_11759.pdStep_uniformSoftLabel_apply`: closed-form entrywise propagation
  identities.
- `Papers.arxiv_2311_11759.betaQEps`, `Papers.arxiv_2311_11759.betaPrimeQEps`,
  `Papers.arxiv_2311_11759.HasGroupPredictionDecomposition`,
  `Papers.arxiv_2311_11759.expectedImperfectSoftLabelMatrix`,
  `Papers.arxiv_2311_11759.IsImperfectTeacherAt`: imperfect-teacher post-propagation class scores
  `\beta_{q,\epsilon}`, `\beta'_{q,\epsilon}` and neighborhood models, together with
  `HasGroupPredictionDecomposition.toIsImperfectTeacherAt`,
  `isImperfectTeacherAt_expectedImperfectSoftLabelMatrix`, `isImperfectTeacherAt_of_single_error`,
  `pdStep_imperfect_true_apply`, and `pdStep_imperfect_other_apply`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.11759v1`), Section 7
(`main.tex` lines 770–778) and Appendix A (`\label{section:SupplHomophily}`, `main.tex` lines
837–978):
- Equation (A.2) and Equations (A.3)–(A.4) (`main.tex` lines 856–911):
  `adjAddOne_mul_oneHotLabel_apply`, `unnormProp_mul_oneHotLabel_apply`,
  `pdStep_oneHotLabel_apply`.
- Equations (A.6)–(A.7) (`\label{eq:beta_q}`, `main.tex` lines 950–953):
  `cleanBeta`, `cleanBetaPrime`, `pdStep_uniformSoftLabel_apply`.
- Equations (A.8)–(A.9) (`main.tex` lines 963–975): `betaQEps`, `betaPrimeQEps`,
  `HasGroupPredictionDecomposition`, `expectedImperfectSoftLabelMatrix`, `IsImperfectTeacherAt`,
  `pdStep_imperfect_true_apply`, `pdStep_imperfect_other_apply`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2311_11759

/-! ### 1. Clean Label and Soft-Label Propagation Formulas (Appendix A, Eqs. (A.2)–(A.7)) -/

/-- Uniform soft-label matrix assigning confidence `p` to `(i, y i)` and `(1 - p) / (|Y| - 1)` to
each non-ground-truth class `c ≠ y i`. -/
def uniformSoftLabelMatrix {V Y : Type*} [Fintype Y] [DecidableEq Y] (y : V → Y) (p : ℝ) :
    Matrix V Y ℝ :=
  Matrix.of fun i c ↦ if y i = c then p else (1 - p) / ((Fintype.card Y : ℝ) - 1)

/-- Definitional expansion of `uniformSoftLabelMatrix`. -/
theorem uniformSoftLabelMatrix_def {V Y : Type*} [Fintype Y] [DecidableEq Y] (y : V → Y)
    (p : ℝ) :
    uniformSoftLabelMatrix y p =
      Matrix.of fun i c ↦ if y i = c then p else (1 - p) / ((Fintype.card Y : ℝ) - 1) := by rfl

@[simp]
theorem uniformSoftLabelMatrix_apply {V Y : Type*} [Fintype Y] [DecidableEq Y] (y : V → Y)
    (p : ℝ) (i : V) (c : Y) :
    uniformSoftLabelMatrix y p i c =
      if y i = c then p else (1 - p) / ((Fintype.card Y : ℝ) - 1) := by rfl

/-- Setting `p = 1` reduces `uniformSoftLabelMatrix y 1` to `oneHotLabelMatrix y`. -/
@[simp]
theorem uniformSoftLabelMatrix_one {V Y : Type*} [Fintype Y] [DecidableEq Y] (y : V → Y) :
    uniformSoftLabelMatrix y 1 = oneHotLabelMatrix y := by
  ext i c
  rw [uniformSoftLabelMatrix_apply, oneHotLabelMatrix_apply]
  split_ifs <;> simp

/-- Uniform node-homophily condition on a finite `d`-regular graph (`0 < d`, `2 ≤ |Y|`): for
every vertex `v`, a fraction `h` of its `d` neighbors share label `y v` and a fraction
`(1 - h) / (|Y| - 1)` belong to each other class `c ≠ y v`. -/
def IsUniformHomophilousGraph {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (y : V → Y) (h : ℝ) : Prop :=
  0 < d ∧ G.IsRegularOfDegree d ∧ 2 ≤ Fintype.card Y ∧
    ∀ v : V, ∀ c : Y,
      ∑ u ∈ G.neighborFinset v, (if y u = c then (1 : ℝ) else 0) =
        if y v = c then h * (d : ℝ) else (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ)

/-- Definitional expansion of `IsUniformHomophilousGraph`. -/
theorem isUniformHomophilousGraph_def {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (y : V → Y) (h : ℝ) :
    IsUniformHomophilousGraph G d y h ↔
      0 < d ∧ G.IsRegularOfDegree d ∧ 2 ≤ Fintype.card Y ∧
        ∀ v : V, ∀ c : Y,
          ∑ u ∈ G.neighborFinset v, (if y u = c then (1 : ℝ) else 0) =
            if y v = c then h * (d : ℝ) else (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) := by
  rfl

private lemma adjMatrix_mul_apply {V Y : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V Y ℝ) (v : V) (c : Y) :
    (G.adjMatrix ℝ * M) v c = ∑ u ∈ G.neighborFinset v, M u c := by
  rw [Matrix.mul_apply]
  have hfilt : Finset.univ.filter (fun u ↦ G.Adj v u) = G.neighborFinset v := by
    ext u; simp [SimpleGraph.mem_neighborFinset]
  calc ∑ u : V, G.adjMatrix ℝ v u * M u c
      = ∑ u : V, if G.Adj v u then M u c else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by simp [SimpleGraph.adjMatrix_apply]
    _ = ∑ u ∈ G.neighborFinset v, M u c := by rw [← Finset.sum_filter, hfilt]

/-- Entrywise expansion of `pdStep G γ M` on a `d`-regular graph (`0 < d`) via neighbors. -/
theorem pdStep_apply_of_regular {V Y : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (γ : ℝ) (M : Matrix V Y ℝ) (v : V) (c : Y) :
    pdStep G γ M v c =
      (1 - γ) * M v c + γ * ((∑ u ∈ G.neighborFinset v, M u c) / (d : ℝ)) := by
  rw [pdStep_apply, G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg hd,
    SimpleGraph.normAdjMatrix_def, ← Matrix.mul_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, adjMatrix_mul_apply, one_div_mul_eq_div]

/-- Post-propagation score `\beta` on the ground-truth class under clean uniform soft-label
propagation. -/
def cleanBeta (K : ℕ) (γ h p : ℝ) : ℝ :=
  (1 - γ) * p + γ * h * p + γ * ((1 - h) / ((K : ℝ) - 1)) * (1 - p)

/-- Definitional expansion of `cleanBeta`. -/
theorem cleanBeta_def (K : ℕ) (γ h p : ℝ) :
    cleanBeta K γ h p =
      (1 - γ) * p + γ * h * p + γ * ((1 - h) / ((K : ℝ) - 1)) * (1 - p) := by rfl

/-- Post-propagation score `\beta'` on non-ground-truth classes under clean uniform soft-label
propagation. -/
def cleanBetaPrime (K : ℕ) (γ h p : ℝ) : ℝ :=
  (1 - γ) * ((1 - p) / ((K : ℝ) - 1)) + γ * (h / ((K : ℝ) - 1)) * (1 - p) +
    γ * ((1 - h) / ((K : ℝ) - 1)) * p +
    γ * (1 - h) * (((K : ℝ) - 2) / ((K : ℝ) - 1) ^ 2) * (1 - p)

/-- Definitional expansion of `cleanBetaPrime`. -/
theorem cleanBetaPrime_def (K : ℕ) (γ h p : ℝ) :
    cleanBetaPrime K γ h p =
      (1 - γ) * ((1 - p) / ((K : ℝ) - 1)) + γ * (h / ((K : ℝ) - 1)) * (1 - p) +
        γ * ((1 - h) / ((K : ℝ) - 1)) * p +
        γ * (1 - h) * (((K : ℝ) - 2) / ((K : ℝ) - 1) ^ 2) * (1 - p) := by rfl

section CleanPropagationFormulas

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {y : V → Y} {h : ℝ}

/-- Entrywise formula for `(A + I) Y` on a `d`-regular uniform homophilous graph. -/
theorem adjAddOne_mul_oneHotLabel_apply (hg : IsUniformHomophilousGraph G d y h)
    (v : V) (c : Y) :
    ((G.adjMatrix ℝ + (1 : Matrix V V ℝ)) * oneHotLabelMatrix y) v c =
      if y v = c then h * (d : ℝ) + 1
      else (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) := by
  rcases (isUniformHomophilousGraph_def G d y h).mp hg with ⟨_, _, _, hnb⟩
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, adjMatrix_mul_apply]
  simp only [oneHotLabelMatrix_apply, hnb v c]
  split_ifs <;> ring

/-- Entrywise formula for `(γ A + (1 - γ) I) Y` on a `d`-regular uniform homophilous graph. -/
theorem unnormProp_mul_oneHotLabel_apply (hg : IsUniformHomophilousGraph G d y h)
    (γ : ℝ) (v : V) (c : Y) :
    ((γ • G.adjMatrix ℝ + (1 - γ) • (1 : Matrix V V ℝ)) * oneHotLabelMatrix y) v c =
      if y v = c then γ * h * (d : ℝ) + (1 - γ)
      else γ * ((1 - h) / ((Fintype.card Y : ℝ) - 1)) * (d : ℝ) := by
  rcases (isUniformHomophilousGraph_def G d y h).mp hg with ⟨_, _, _, hnb⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, adjMatrix_mul_apply]
  simp only [oneHotLabelMatrix_apply, hnb v c]
  split_ifs <;> ring

/-- Entrywise formula for `(γ \tilde{A} + (1 - γ) I) Y` on one-hot labels under uniform
homophily. -/
theorem pdStep_oneHotLabel_apply (hg : IsUniformHomophilousGraph G d y h)
    (γ : ℝ) (v : V) (c : Y) :
    pdStep G γ (oneHotLabelMatrix y) v c =
      if y v = c then γ * h + (1 - γ)
      else γ * ((1 - h) / ((Fintype.card Y : ℝ) - 1)) := by
  rcases (isUniformHomophilousGraph_def G d y h).mp hg with ⟨hd, hreg, _, hnb⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [pdStep_apply_of_regular G hd hreg]
  simp only [oneHotLabelMatrix_apply, hnb v c]
  split_ifs <;> field_simp [hd_ne] <;> ring

/-- Entrywise formula for `(γ \tilde{A} + (1 - γ) I) P^t` on clean uniform soft-label
predictions. -/
theorem pdStep_uniformSoftLabel_apply (hg : IsUniformHomophilousGraph G d y h)
    (γ p : ℝ) (v : V) (c : Y) :
    pdStep G γ (uniformSoftLabelMatrix y p) v c =
      if y v = c then cleanBeta (Fintype.card Y) γ h p
      else cleanBetaPrime (Fintype.card Y) γ h p := by
  rcases (isUniformHomophilousGraph_def G d y h).mp hg with ⟨hd, hreg, hY, hnb⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hY' : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
  have hK1 : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  have hlin : ∀ u : V, uniformSoftLabelMatrix y p u c =
      (1 - p) / ((Fintype.card Y : ℝ) - 1) +
        (p - (1 - p) / ((Fintype.card Y : ℝ) - 1)) * (if y u = c then (1 : ℝ) else 0) := by
    intro u
    rw [uniformSoftLabelMatrix_apply]
    split_ifs <;> ring
  have hsum : ∑ u ∈ G.neighborFinset v, uniformSoftLabelMatrix y p u c =
      (d : ℝ) * ((1 - p) / ((Fintype.card Y : ℝ) - 1)) +
        (p - (1 - p) / ((Fintype.card Y : ℝ) - 1)) *
          ∑ u ∈ G.neighborFinset v, (if y u = c then (1 : ℝ) else 0) := by
    simp only [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      G.card_neighborFinset_eq_degree, hreg v, nsmul_eq_mul]
  rw [pdStep_apply_of_regular G hd hreg, hsum, hnb v c, uniformSoftLabelMatrix_apply,
    cleanBeta_def, cleanBetaPrime_def]
  split_ifs <;> field_simp [hd_ne, hK1] <;> ring

end CleanPropagationFormulas

/-! ### 2. Imperfect Teacher Neighborhood Models and Post-Propagation Scores -/

/-- Post-propagation score `\beta_{q, \epsilon}` on ground-truth class `c₀` with self-confidence
`q` and neighbor teacher-error rate `ε`. -/
def betaQEps (K : ℕ) (γ h p ε q : ℝ) : ℝ :=
  (1 - γ) * q + γ * h * ((1 - ε) * p + ε * ((1 - p) / ((K : ℝ) - 1))) +
    γ * (1 - h) * (ε / ((K : ℝ) - 1) * p + ((K : ℝ) - 1 - ε) / ((K : ℝ) - 1) ^ 2 * (1 - p))

/-- Definitional expansion of `betaQEps`. -/
theorem betaQEps_def (K : ℕ) (γ h p ε q : ℝ) :
    betaQEps K γ h p ε q =
      (1 - γ) * q + γ * h * ((1 - ε) * p + ε * ((1 - p) / ((K : ℝ) - 1))) +
        γ * (1 - h) *
          (ε / ((K : ℝ) - 1) * p + ((K : ℝ) - 1 - ε) / ((K : ℝ) - 1) ^ 2 * (1 - p)) := by rfl

/-- Post-propagation score `\beta'_{q, \epsilon}` on each non-ground-truth class `c ≠ c₀` with
self-confidence `q` and neighbor teacher-error rate `ε`. -/
def betaPrimeQEps (K : ℕ) (γ h p ε q : ℝ) : ℝ :=
  (1 - γ) * ((1 - q) / ((K : ℝ) - 1)) +
    γ * h * (ε / ((K : ℝ) - 1) * p + ((K : ℝ) - 1 - ε) / ((K : ℝ) - 1) ^ 2 * (1 - p)) +
    γ * ((1 - h) / ((K : ℝ) - 1)) * (ε / ((K : ℝ) - 1) * (1 - p) + (1 - ε) * p) +
    γ * (1 - h) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) *
      (ε / ((K : ℝ) - 1) * p + ((K : ℝ) - 1 - ε) / ((K : ℝ) - 1) ^ 2 * (1 - p))

/-- Definitional expansion of `betaPrimeQEps`. -/
theorem betaPrimeQEps_def (K : ℕ) (γ h p ε q : ℝ) :
    betaPrimeQEps K γ h p ε q =
      (1 - γ) * ((1 - q) / ((K : ℝ) - 1)) +
        γ * h * (ε / ((K : ℝ) - 1) * p + ((K : ℝ) - 1 - ε) / ((K : ℝ) - 1) ^ 2 * (1 - p)) +
        γ * ((1 - h) / ((K : ℝ) - 1)) * (ε / ((K : ℝ) - 1) * (1 - p) + (1 - ε) * p) +
        γ * (1 - h) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) *
          (ε / ((K : ℝ) - 1) * p + ((K : ℝ) - 1 - ε) / ((K : ℝ) - 1) ^ 2 * (1 - p)) := by rfl

/-- At `ε = 0` and `q = p`, `betaQEps` reduces to `cleanBeta` (`2 ≤ K`). -/
theorem betaQEps_zero_eps_eq_cleanBeta {K : ℕ} (hK : 2 ≤ K) (γ h p : ℝ) :
    betaQEps K γ h p 0 p = cleanBeta K γ h p := by
  have hK' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [betaQEps_def, cleanBeta_def]
  field_simp [hK1]
  ring

/-- At `ε = 0` and `q = p`, `betaPrimeQEps` reduces to `cleanBetaPrime` (`2 ≤ K`). -/
theorem betaPrimeQEps_zero_eps_eq_cleanBetaPrime {K : ℕ} (hK : 2 ≤ K) (γ h p : ℝ) :
    betaPrimeQEps K γ h p 0 p = cleanBetaPrime K γ h p := by
  have hK' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [betaPrimeQEps_def, cleanBetaPrime_def]
  field_simp [hK1]
  ring

/-- Expected teacher soft-label matrix under independent per-node error probability `ε` across
`V \ {v₀}` (uniformly distributed over wrong classes `c ≠ y u`) and confidence `q` at
`(v₀, y v₀)`. -/
def expectedImperfectSoftLabelMatrix {V Y : Type*} [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (y : V → Y) (p ε : ℝ) (v₀ : V) (q : ℝ) : Matrix V Y ℝ :=
  Matrix.of fun i c ↦
    if i = v₀ then
      if y v₀ = c then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
    else if y i = c then
      (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
    else
      ε / ((Fintype.card Y : ℝ) - 1) * p +
        ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p)

/-- Definitional expansion of `expectedImperfectSoftLabelMatrix`. -/
theorem expectedImperfectSoftLabelMatrix_def {V Y : Type*} [DecidableEq V] [Fintype Y]
    [DecidableEq Y] (y : V → Y) (p ε : ℝ) (v₀ : V) (q : ℝ) :
    expectedImperfectSoftLabelMatrix y p ε v₀ q =
      Matrix.of fun i c ↦
        if i = v₀ then
          if y v₀ = c then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
        else if y i = c then
          (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
        else
          ε / ((Fintype.card Y : ℝ) - 1) * p +
            ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p) := by rfl

@[simp]
theorem expectedImperfectSoftLabelMatrix_apply {V Y : Type*} [DecidableEq V] [Fintype Y]
    [DecidableEq Y] (y : V → Y) (p ε : ℝ) (v₀ : V) (q : ℝ) (i : V) (c : Y) :
    expectedImperfectSoftLabelMatrix y p ε v₀ q i c =
      if i = v₀ then
        if y v₀ = c then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
      else if y i = c then
        (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
      else
        ε / ((Fintype.card Y : ℝ) - 1) * p +
          ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p) := by rfl

/-- Combinatorial group-level teacher-prediction decomposition around `v₀` (`y v₀ = c₀`) on a
uniform homophilous graph `G`: within each ground-truth label class `c` of `G.neighborFinset v₀`,
a `(1 - ε)` fraction predicts `c` and an `ε / (|Y| - 1)` fraction predicts each wrong class
`c' ≠ c`. -/
def HasGroupPredictionDecomposition {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (y : V → Y) (h p ε : ℝ)
    (v₀ : V) (c₀ : Y) (q : ℝ) (P : Matrix V Y ℝ) : Prop :=
  y v₀ = c₀ ∧ IsUniformHomophilousGraph G d y h ∧
    P v₀ c₀ = q ∧
    (∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1)) ∧
    ∃ yHat : V → Y,
      (∀ u ∈ G.neighborFinset v₀, ∀ c : Y,
        P u c = if yHat u = c then p else (1 - p) / ((Fintype.card Y : ℝ) - 1)) ∧
      ∀ c c' : Y,
        (((G.neighborFinset v₀).filter (fun u ↦ y u = c ∧ yHat u = c')).card : ℝ) =
          (if c' = c then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1)) *
            (((G.neighborFinset v₀).filter (fun u ↦ y u = c)).card : ℝ)

/-- Definitional expansion of `HasGroupPredictionDecomposition`. -/
theorem hasGroupPredictionDecomposition_def {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (y : V → Y) (h p ε : ℝ)
    (v₀ : V) (c₀ : Y) (q : ℝ) (P : Matrix V Y ℝ) :
    HasGroupPredictionDecomposition G d y h p ε v₀ c₀ q P ↔
      y v₀ = c₀ ∧ IsUniformHomophilousGraph G d y h ∧
        P v₀ c₀ = q ∧
        (∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1)) ∧
        ∃ yHat : V → Y,
          (∀ u ∈ G.neighborFinset v₀, ∀ c : Y,
            P u c = if yHat u = c then p else (1 - p) / ((Fintype.card Y : ℝ) - 1)) ∧
          ∀ c c' : Y,
            (((G.neighborFinset v₀).filter (fun u ↦ y u = c ∧ yHat u = c')).card : ℝ) =
              (if c' = c then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1)) *
                (((G.neighborFinset v₀).filter (fun u ↦ y u = c)).card : ℝ) := by
  rfl

/-- Neighborhood-average aggregation profile on a `d`-regular graph `G` (`0 < d`, `2 ≤ |Y|`) at
target node `v₀` with ground-truth class `c₀`, satisfied by `HasGroupPredictionDecomposition`,
`expectedImperfectSoftLabelMatrix`, and single-node perturbations of `uniformSoftLabelMatrix`. -/
def IsImperfectTeacherAt {V Y : Type*} [Fintype V] [Fintype Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (h p ε : ℝ)
    (v₀ : V) (c₀ : Y) (q : ℝ) (P : Matrix V Y ℝ) : Prop :=
  0 < d ∧ G.IsRegularOfDegree d ∧ 2 ≤ Fintype.card Y ∧
    P v₀ c₀ = q ∧
    (∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1)) ∧
    (∑ u ∈ G.neighborFinset v₀, P u c₀) / (d : ℝ) =
      h * ((1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))) +
        (1 - h) * (ε / ((Fintype.card Y : ℝ) - 1) * p +
          ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p)) ∧
    ∀ c : Y, c ≠ c₀ →
      (∑ u ∈ G.neighborFinset v₀, P u c) / (d : ℝ) =
        h * (ε / ((Fintype.card Y : ℝ) - 1) * p +
          ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p)) +
        (1 - h) / ((Fintype.card Y : ℝ) - 1) *
          (ε / ((Fintype.card Y : ℝ) - 1) * (1 - p) + (1 - ε) * p) +
        (1 - h) * (((Fintype.card Y : ℝ) - 2) / ((Fintype.card Y : ℝ) - 1)) *
          (ε / ((Fintype.card Y : ℝ) - 1) * p +
            ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p))

/-- Definitional expansion of `IsImperfectTeacherAt`. -/
theorem isImperfectTeacherAt_def {V Y : Type*} [Fintype V] [Fintype Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (h p ε : ℝ)
    (v₀ : V) (c₀ : Y) (q : ℝ) (P : Matrix V Y ℝ) :
    IsImperfectTeacherAt G d h p ε v₀ c₀ q P ↔
      0 < d ∧ G.IsRegularOfDegree d ∧ 2 ≤ Fintype.card Y ∧
        P v₀ c₀ = q ∧
        (∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1)) ∧
        (∑ u ∈ G.neighborFinset v₀, P u c₀) / (d : ℝ) =
          h * ((1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))) +
            (1 - h) * (ε / ((Fintype.card Y : ℝ) - 1) * p +
              ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p)) ∧
        ∀ c : Y, c ≠ c₀ →
          (∑ u ∈ G.neighborFinset v₀, P u c) / (d : ℝ) =
            h * (ε / ((Fintype.card Y : ℝ) - 1) * p +
              ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p)) +
            (1 - h) / ((Fintype.card Y : ℝ) - 1) *
              (ε / ((Fintype.card Y : ℝ) - 1) * (1 - p) + (1 - ε) * p) +
            (1 - h) * (((Fintype.card Y : ℝ) - 2) / ((Fintype.card Y : ℝ) - 1)) *
              (ε / ((Fintype.card Y : ℝ) - 1) * p +
                ((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2 * (1 - p)) := by
  rfl

/-- Summing the class-wise group predictions in `HasGroupPredictionDecomposition` yields
`IsImperfectTeacherAt`. -/
theorem HasGroupPredictionDecomposition.toIsImperfectTeacherAt {V Y : Type*}
    [Fintype V] [Fintype Y] [DecidableEq Y] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {y : V → Y} {h p ε : ℝ} {v₀ : V} {c₀ : Y} {q : ℝ} {P : Matrix V Y ℝ}
    (hg : HasGroupPredictionDecomposition G d y h p ε v₀ c₀ q P) :
    IsImperfectTeacherAt G d h p ε v₀ c₀ q P := by
  rcases (hasGroupPredictionDecomposition_def G d y h p ε v₀ c₀ q P).mp hg with
    ⟨hy₀, hg_unif, hP₀, hP_ne, yHat, hP_nb, hfrac⟩
  rcases (isUniformHomophilousGraph_def G d y h).mp hg_unif with ⟨hd, hreg, hY, hnb⟩
  let K : ℝ := Fintype.card Y
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hY' : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
  have hK1 : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  let S : Y → Finset V := fun c ↦ (G.neighborFinset v₀).filter (fun u ↦ y u = c)
  let hit : ℝ := (1 - ε) * p + ε * ((1 - p) / (K - 1))
  let miss : ℝ := ε / (K - 1) * p + (K - 1 - ε) / (K - 1) ^ 2 * (1 - p)
  have hS_card : ∀ c : Y, ((S c).card : ℝ) =
      if c₀ = c then h * (d : ℝ) else (1 - h) / (K - 1) * (d : ℝ) := fun c ↦ by
    have h1 : ((S c).card : ℝ) =
        ∑ u ∈ G.neighborFinset v₀, (if y u = c then (1 : ℝ) else 0) := by simp [S]
    rw [h1, hnb v₀ c, hy₀]
  have hS_sum : ∀ c c₁ : Y, ∑ u ∈ S c, P u c₁ =
      ((S c).card : ℝ) * if c₁ = c then hit else miss := by
    intro c c₁
    rw [Finset.sum_congr rfl (fun u hu ↦ hP_nb u (Finset.mem_filter.mp hu).1 c₁),
      ← Finset.sum_filter_add_sum_filter_not (S c) (fun u ↦ yHat u = c₁)]
    rw [Finset.sum_eq_card_nsmul (b := p) (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]),
      Finset.sum_eq_card_nsmul (b := (1 - p) / ((Fintype.card Y : ℝ) - 1))
        (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]),
      nsmul_eq_mul, nsmul_eq_mul]
    have hpart : (((S c).filter (fun u ↦ ¬ yHat u = c₁)).card : ℝ) =
        ((S c).card : ℝ) - (((S c).filter (fun u ↦ yHat u = c₁)).card : ℝ) := by
      have hsum1 := Finset.sum_filter_add_sum_filter_not (S c) (fun u ↦ yHat u = c₁)
        (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
      linarith
    have hflt : (S c).filter (fun u ↦ yHat u = c₁) =
        (G.neighborFinset v₀).filter (fun u ↦ y u = c ∧ yHat u = c₁) := by
      simp [S, Finset.filter_filter]
    rw [hpart, hflt, hfrac c c₁]
    dsimp only [hit, miss, K, S]
    split_ifs
    · field_simp [hK1]; ring
    · field_simp [hK1]
  have hfiber : ∀ c₁ : Y, ∑ u ∈ G.neighborFinset v₀, P u c₁ = ∑ c : Y, ∑ u ∈ S c, P u c₁ :=
    fun c₁ ↦ (Finset.sum_fiberwise_of_maps_to (fun u _ ↦ Finset.mem_univ (y u)) _).symm
  have hcard1 : ((Finset.univ.erase c₀).card : ℝ) = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [isImperfectTeacherAt_def]
  refine ⟨hd, hreg, hY, hP₀, hP_ne, ?_, ?_⟩
  · rw [hfiber c₀, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀),
      hS_sum c₀ c₀, hS_card c₀]
    have herase : ∑ c ∈ Finset.univ.erase c₀, ∑ u ∈ S c, P u c₀ =
        ((Finset.univ.erase c₀).card : ℝ) * (((1 - h) / (K - 1) * (d : ℝ)) * miss) := by
      rw [Finset.sum_eq_card_nsmul fun c hc ↦ ?_, nsmul_eq_mul]
      have hne : c₀ ≠ c := (Finset.mem_erase.mp hc).1.symm
      rw [hS_sum c c₀, hS_card c]
      simp only [hne, ↓reduceIte]
    rw [herase, hcard1]
    simp only [↓reduceIte]
    dsimp only [hit, miss, K]
    field_simp [hd_ne, hK1]
  · intro c₁ hc₁
    have hc₁_mem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hc₁, Finset.mem_univ c₁⟩
    rw [hfiber c₁, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀),
      ← Finset.add_sum_erase (Finset.univ.erase c₀) _ hc₁_mem,
      hS_sum c₀ c₁, hS_card c₀, hS_sum c₁ c₁, hS_card c₁]
    have hcard2 : (((Finset.univ.erase c₀).erase c₁).card : ℝ) = K - 2 := by
      rw [Finset.card_erase_of_mem hc₁_mem, Finset.card_erase_of_mem (Finset.mem_univ c₀),
        Finset.card_univ, show Fintype.card Y - 1 - 1 = Fintype.card Y - 2 by omega,
        Nat.cast_sub hY, Nat.cast_ofNat]
    have herase2 : ∑ c ∈ (Finset.univ.erase c₀).erase c₁, ∑ u ∈ S c, P u c₁ =
        (((Finset.univ.erase c₀).erase c₁).card : ℝ) * (((1 - h) / (K - 1) * (d : ℝ)) * miss) := by
      rw [Finset.sum_eq_card_nsmul fun c hc ↦ ?_, nsmul_eq_mul]
      have hne1 : c₁ ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hne0 : c₀ ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
      rw [hS_sum c c₁, hS_card c]
      simp only [hne0, hne1, ↓reduceIte]
    rw [herase2, hcard2]
    simp only [hc₁, hc₁.symm, ↓reduceIte]
    dsimp only [hit, miss, K]
    field_simp [hd_ne, hK1]
    ring

/-- On any `d`-regular uniform homophilous graph `G`, `expectedImperfectSoftLabelMatrix y p ε v₀ q`
satisfies `IsImperfectTeacherAt G d h p ε v₀ c₀ q` when `y v₀ = c₀`. -/
theorem isImperfectTeacherAt_expectedImperfectSoftLabelMatrix {V Y : Type*}
    [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {y : V → Y} {h p ε : ℝ}
    {v₀ : V} {c₀ : Y} {q : ℝ} (hy₀ : y v₀ = c₀)
    (hunif : IsUniformHomophilousGraph G d y h) :
    IsImperfectTeacherAt G d h p ε v₀ c₀ q
      (expectedImperfectSoftLabelMatrix y p ε v₀ q) := by
  rcases (isUniformHomophilousGraph_def G d y h).mp hunif with ⟨hd, hreg, hY, hnb⟩
  let K : ℝ := Fintype.card Y
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hY' : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
  have hK1 : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  let hit : ℝ := (1 - ε) * p + ε * ((1 - p) / (K - 1))
  let miss : ℝ := ε / (K - 1) * p + (K - 1 - ε) / (K - 1) ^ 2 * (1 - p)
  have hnb_sum : ∀ c : Y,
      ∑ u ∈ G.neighborFinset v₀, expectedImperfectSoftLabelMatrix y p ε v₀ q u c =
        (d : ℝ) * miss + (hit - miss) *
          ∑ u ∈ G.neighborFinset v₀, (if y u = c then (1 : ℝ) else 0) := by
    intro c
    have hcongr : ∑ u ∈ G.neighborFinset v₀, expectedImperfectSoftLabelMatrix y p ε v₀ q u c =
        ∑ u ∈ G.neighborFinset v₀,
          (miss + (hit - miss) * (if y u = c then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ u).mp hu)).symm
      rw [expectedImperfectSoftLabelMatrix_apply]
      simp only [hne, ↓reduceIte]
      dsimp only [hit, miss, K]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      G.card_neighborFinset_eq_degree, hreg v₀, nsmul_eq_mul]
  rw [isImperfectTeacherAt_def]
  refine ⟨hd, hreg, hY, ?_, ?_, ?_, ?_⟩
  · simp [hy₀]
  · intro c hc
    simp [hy₀, hc.symm]
  · rw [hnb_sum c₀, hnb v₀ c₀, hy₀]
    simp only [↓reduceIte]
    dsimp only [hit, miss, K]
    field_simp [hd_ne, hK1]
    ring
  · intro c hc
    rw [hnb_sum c, hnb v₀ c, hy₀]
    simp only [hc.symm, ↓reduceIte]
    dsimp only [hit, miss, K]
    field_simp [hd_ne, hK1]
    ring

/-- Perturbing `uniformSoftLabelMatrix y p` at a single vertex `v₀` (`y v₀ = c₀`) on a uniform
homophilous graph satisfies `IsImperfectTeacherAt G d h p 0 v₀ c₀ q P`. -/
theorem isImperfectTeacherAt_of_single_error {V Y : Type*} [Fintype V] [Fintype Y]
    [DecidableEq Y] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {y : V → Y} {h p : ℝ}
    {v₀ : V} {c₀ : Y} {q : ℝ} {P : Matrix V Y ℝ} (hy₀ : y v₀ = c₀)
    (hunif : IsUniformHomophilousGraph G d y h) (hP₀ : P v₀ c₀ = q)
    (hP_ne : ∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1))
    (hP_other : ∀ u : V, u ≠ v₀ → P u = uniformSoftLabelMatrix y p u) :
    IsImperfectTeacherAt G d h p 0 v₀ c₀ q P := by
  refine HasGroupPredictionDecomposition.toIsImperfectTeacherAt
    ((hasGroupPredictionDecomposition_def G d y h p 0 v₀ c₀ q P).mpr
      ⟨hy₀, hunif, hP₀, hP_ne, y, fun u hu c ↦ ?_, fun c c' ↦ ?_⟩)
  · have hne : u ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ u).mp hu)).symm
    rw [congrFun (hP_other u hne) c, uniformSoftLabelMatrix_apply]
  · by_cases hcc' : c' = c
    · subst hcc'
      simp
    · have hflt : (G.neighborFinset v₀).filter (fun u ↦ y u = c ∧ y u = c') = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, rfl, heq⟩
        exact hcc' heq.symm
      rw [hflt]
      simp [hcc']

/-- Post-propagation score on the ground-truth class `c₀` at `v₀` under `IsImperfectTeacherAt`. -/
theorem pdStep_imperfect_true_apply {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {h p ε : ℝ} {v₀ : V} {c₀ : Y}
    {q : ℝ} {P : Matrix V Y ℝ} (ht : IsImperfectTeacherAt G d h p ε v₀ c₀ q P) (γ : ℝ) :
    pdStep G γ P v₀ c₀ = betaQEps (Fintype.card Y) γ h p ε q := by
  rcases (isImperfectTeacherAt_def G d h p ε v₀ c₀ q P).mp ht with ⟨hd, hreg, _, hP₀, _, hnb₀, _⟩
  rw [pdStep_apply_of_regular G hd hreg, hP₀, hnb₀, betaQEps_def]
  ring

/-- Post-propagation score on any non-ground-truth class `c ≠ c₀` under `IsImperfectTeacherAt`. -/
theorem pdStep_imperfect_other_apply {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {h p ε : ℝ} {v₀ : V} {c₀ c : Y} {q : ℝ}
    {P : Matrix V Y ℝ} (ht : IsImperfectTeacherAt G d h p ε v₀ c₀ q P) (γ : ℝ) (hc : c ≠ c₀) :
    pdStep G γ P v₀ c = betaPrimeQEps (Fintype.card Y) γ h p ε q := by
  rcases (isImperfectTeacherAt_def G d h p ε v₀ c₀ q P).mp ht with
    ⟨hd, hreg, _, _, hP_ne, _, hnb_ne⟩
  rw [pdStep_apply_of_regular G hd hreg, hP_ne c hc, hnb_ne c hc, betaPrimeQEps_def]
  ring

end Papers.arxiv_2311_11759

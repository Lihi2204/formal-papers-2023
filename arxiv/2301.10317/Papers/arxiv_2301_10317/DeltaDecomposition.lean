module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "A Direct Reduction from
   the Polynomial to the Adversary Method", arXiv:2301.10317, https://arxiv.org/abs/2301.10317.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2301_10317.Preliminaries
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `Δ`-Decomposition of `ℝ^X`

Formalization of Section 3 (`sec:delta`) of Aleksandrs Belovs, *"A Direct Reduction from the
Polynomial to the Adversary Method"* (`arXiv:2301.10317`): the assignment vectors `v_α`, the
nested subspaces `Π_{≤ k}` and `Π'_{≤ k}`, the orthogonal layers `Π_k = Π_{≤ k} - Π_{≤ k-1}`,
the uniform-distribution Kronecker-product example (`main.tex:506-514`), Claims 10–12 (`clm:Pi`,
`clm:PiPrim`, `clm:standard`), and the standard form of the adversary operator (`eqn:standard`,
`eqn:standardGamma'`).

## Main definitions

* `Papers.arxiv_2301_10317.assignVec`: `v_α = ∑_{x ∼ α} √(μ_x) |x⟩ ∈ ℝ^X`.
* `Papers.arxiv_2301_10317.piLeSubmodule`, `Papers.arxiv_2301_10317.piLeProj`,
  `Papers.arxiv_2301_10317.piLeMat`: the subspace `Π_{≤ k}`, its orthogonal projection, and its
  matrix representation.
* `Papers.arxiv_2301_10317.piLayerProj`, `Papers.arxiv_2301_10317.piLayerMat`: the orthogonal
  layer projectors `Π_k = Π_{≤ k} - Π_{≤ k-1}`.
* `Papers.arxiv_2301_10317.piLePrimSubmodule`, `Papers.arxiv_2301_10317.piLePrimProj`,
  `Papers.arxiv_2301_10317.piLePrimMat`: the coordinate-pinned subspace `Π'_{≤ k}(j)` and its
  projection/matrix.
* `Papers.arxiv_2301_10317.standardAdvOp`, `Papers.arxiv_2301_10317.standardAdvMat`,
  `Papers.arxiv_2301_10317.standardDiffOp`, `Papers.arxiv_2301_10317.standardDiffMat`:
  the standard adversary operator `∑_{k < m} Π_{≤ k}` and its `Δ_j`-image
  `∑_{k < m} (Π_{≤ k} - Π'_{≤ k}(j))`.

## Main results

* `Papers.arxiv_2301_10317.piLeSubmodule_mono`,
  `Papers.arxiv_2301_10317.piLeSubmodule_n_eq_top`,
  `Papers.arxiv_2301_10317.piLeSubmodule_n_eq_span_pos`, and
  `Papers.arxiv_2301_10317.piLeSubmodule_n_counterexample`: Claim 10 (`clm:Pi`), including the
  support characterization and counterexample when `μ` vanishes on some input.
* `Papers.arxiv_2301_10317.uniform_piLayerMat_eq_sum_kron`: the uniform-measure example on
  `[q]^n` (`main.tex:506-514`).
* `Papers.arxiv_2301_10317.piLePrimSubmodule_mono`,
  `Papers.arxiv_2301_10317.piLeSubmodule_le_piLePrimSubmodule`,
  `Papers.arxiv_2301_10317.piLePrimSubmodule_le_piLeSubmodule`, and
  `Papers.arxiv_2301_10317.deltaMaskBy_piLePrimMat_eq_zero`: Claim 11 (`clm:PiPrim`).
* `Papers.arxiv_2301_10317.standardAdvOp_eq_sum_layers`,
  `Papers.arxiv_2301_10317.norm_standardAdvMat`,
  `Papers.arxiv_2301_10317.standardAdvMat_agreesOnDelta`,
  `Papers.arxiv_2301_10317.norm_standardDiffOp_le_one`, and
  `Papers.arxiv_2301_10317.norm_standardDiffMat_eq_one`: (`eqn:standard`),
  (`eqn:standardGamma'`), and Claim 12 (`clm:standard`).
-/

public section

namespace Papers.arxiv_2301_10317

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

section DeltaCore

variable {n : ℕ} {α ι : Type*}

/-- Assignment vector `v_α = ∑_{x ∼ α} √(μ_x) |x⟩ ∈ ℝ^ι`. -/
@[expose] noncomputable def assignVec (val : ι → Fin n → α) (μ : ι → ℝ)
    (a : Assignment n α) : EuclideanSpace ℝ ι :=
  let _ := Classical.decPred (fun x ↦ a.Agrees (val x))
  WithLp.toLp 2 fun x ↦ if a.Agrees (val x) then √(μ x) else 0

theorem assignVec_apply (val : ι → Fin n → α) (μ : ι → ℝ) (a : Assignment n α) (x : ι)
    [Decidable (a.Agrees (val x))] :
    (assignVec val μ a).ofLp x = if a.Agrees (val x) then √(μ x) else 0 := by
  classical
  simp only [assignVec]
  split_ifs <;> rfl

theorem assignVec_empty (val : ι → Fin n → α) (μ : ι → ℝ) :
    assignVec val μ Assignment.empty = deltaVec μ := by
  classical
  ext x
  simp [assignVec_apply, deltaVec_apply]

theorem assignVec_eq_sum_extend [Fintype α] (val : ι → Fin n → α) (μ : ι → ℝ)
    {a : Assignment n α} {i : Fin n} (hi : a i = none) :
    assignVec val μ a = ∑ v : α, assignVec val μ (a.extend i v) := by
  classical
  ext x
  simp only [assignVec_apply, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hax : a.Agrees (val x)
  · simp only [hax, ↓reduceIte]
    rw [sum_eq_single (val x i)]
    · have hex : (a.extend i (val x i)).Agrees (val x) :=
        (Assignment.agrees_extend_iff hi (val x i)).mpr ⟨hax, rfl⟩
      simp [hex]
    · intro v _ hv
      have hnot : ¬ (a.extend i v).Agrees (val x) := by
        rw [Assignment.agrees_extend_iff hi v]
        exact fun h ↦ hv h.2.symm
      simp [hnot]
    · intro hmem; exact (hmem (mem_univ _)).elim
  · simp only [hax, ↓reduceIte]
    symm
    refine sum_eq_zero fun v _ ↦ ?_
    have hnot : ¬ (a.extend i v).Agrees (val x) := by
      rw [Assignment.agrees_extend_iff hi v]
      exact fun h ↦ hax h.1
    simp [hnot]

/-- Inner product of two compatible assignment vectors equals `Pr_{x ∼ μ}[x ∼ α ∧ x ∼ β]`. -/
theorem inner_assignVec_of_compatible [Fintype ι] (val : ι → Fin n → α) {μ : ι → ℝ}
    (hμ : IsMeasure μ) {a b : Assignment n α} (hcompat : a.Compatible b) :
    inner ℝ (assignVec val μ a) (assignVec val μ b) = probAgrees val μ (a.merge b) := by
  classical
  rw [PiLp.inner_apply, probAgrees_eq_sum_ite]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, assignVec_apply]
  by_cases ha : a.Agrees (val x) <;> by_cases hb : b.Agrees (val x)
  · have hm : (a.merge b).Agrees (val x) := (Assignment.agrees_merge_iff hcompat).mpr ⟨ha, hb⟩
    simp [ha, hb, hm, Real.mul_self_sqrt (hμ x)]
  · have hm : ¬ (a.merge b).Agrees (val x) := by
      rw [Assignment.agrees_merge_iff hcompat]; exact fun h ↦ hb h.2
    simp [ha, hb, hm]
  · have hm : ¬ (a.merge b).Agrees (val x) := by
      rw [Assignment.agrees_merge_iff hcompat]; exact fun h ↦ ha h.1
    simp [ha, hb, hm]
  · have hm : ¬ (a.merge b).Agrees (val x) := by
      rw [Assignment.agrees_merge_iff hcompat]; exact fun h ↦ ha h.1
    simp [ha, hb, hm]

/-- Inner product of two incompatible assignment vectors vanishes. -/
theorem inner_assignVec_of_not_compatible [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    {a b : Assignment n α} (hcompat : ¬ a.Compatible b) :
    inner ℝ (assignVec val μ a) (assignVec val μ b) = 0 := by
  classical
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun x _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, assignVec_apply]
  by_cases ha : a.Agrees (val x)
  · have hb : ¬ b.Agrees (val x) := fun hb ↦ hcompat (Assignment.compatible_of_agrees ha hb)
    simp [ha, hb]
  · simp [ha]

/-- The subspace `Π_{≤ k} = span_{α : |α| = k} v_α` of `ℝ^ι`. -/
@[expose] noncomputable def piLeSubmodule (val : ι → Fin n → α) (μ : ι → ℝ) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {v | ∃ a : Assignment n α, a.weight = k ∧ v = assignVec val μ a}

/-- The orthogonal projector `Π_{≤ k} : ℝ^ι →L[ℝ] ℝ^ι` onto `piLeSubmodule val μ k`. -/
@[expose] noncomputable def piLeProj [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) (k : ℕ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (piLeSubmodule val μ k).starProjection

/-- `Π_{≤ k}` fixes every vector in `piLeSubmodule val μ k`. -/
theorem piLeProj_apply_of_mem [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) {k : ℕ}
    {v : EuclideanSpace ℝ ι} (hv : v ∈ piLeSubmodule val μ k) :
    piLeProj val μ k v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

/-- Matrix representation of the orthogonal projector `Π_{≤ k}` in the standard basis. -/
@[expose] noncomputable def piLeMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm (piLeProj val μ k).toLinearMap

/-- Orthogonal layer projector `Π_k = Π_{≤ k} - Π_{≤ k-1}` (`Π_0 = Π_{≤ 0}`). -/
@[expose] noncomputable def piLayerProj [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) :
    ℕ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  | 0 => piLeProj val μ 0
  | k + 1 => piLeProj val μ (k + 1) - piLeProj val μ k

/-- Matrix representation of the orthogonal layer projector `Π_k`. -/
@[expose] noncomputable def piLayerMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm (piLayerProj val μ k).toLinearMap

/-- The coordinate-pinned subspace `Π'_{≤ k}(j) = span_{α : |α| = k, α defined on j} v_α`. -/
@[expose] noncomputable def piLePrimSubmodule (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ
    {v | ∃ a : Assignment n α, a.weight = k ∧ a.definedAt j ∧ v = assignVec val μ a}

/-- Orthogonal projector `Π'_{≤ k}(j)` onto `piLePrimSubmodule val μ j k`. -/
@[expose] noncomputable def piLePrimProj [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (piLePrimSubmodule val μ j k).starProjection

/-- Matrix representation of `Π'_{≤ k}(j)`. -/
@[expose] noncomputable def piLePrimMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (j : Fin n) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm (piLePrimProj val μ j k).toLinearMap

/-- Standard adversary operator `∑_{k = 0}^{m - 1} Π_{≤ k}` (`eqn:standard`). -/
@[expose] noncomputable def standardAdvOp [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) (m : ℕ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k ∈ range m, piLeProj val μ k

theorem standardAdvOp_eq_sum [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) (m : ℕ) :
    standardAdvOp val μ m = ∑ k ∈ range m, piLeProj val μ k := rfl

/-- Matrix representation of `standardAdvOp`. -/
@[expose] noncomputable def standardAdvMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  ∑ k ∈ range m, piLeMat val μ k

/-- The `Δ_j`-equivalent difference operator `∑_{k = 0}^{m - 1} (Π_{≤ k} - Π'_{≤ k}(j))`
(`eqn:standardGamma'`). -/
@[expose] noncomputable def standardDiffOp [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (m : ℕ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k ∈ range m, (piLeProj val μ k - piLePrimProj val μ j k)

theorem standardDiffOp_eq_sum [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) (j : Fin n) (m : ℕ) :
    standardDiffOp val μ j m = ∑ k ∈ range m, (piLeProj val μ k - piLePrimProj val μ j k) := rfl

/-- Matrix representation of `standardDiffOp`. -/
@[expose] noncomputable def standardDiffMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (j : Fin n) (m : ℕ) : Matrix ι ι ℝ :=
  ∑ k ∈ range m, (piLeMat val μ k - piLePrimMat val μ j k)

theorem assignVec_mem_piLeSubmodule (val : ι → Fin n → α) (μ : ι → ℝ)
    {a : Assignment n α} {k : ℕ} (hk : a.weight = k) :
    assignVec val μ a ∈ piLeSubmodule val μ k :=
  Submodule.subset_span ⟨a, hk, rfl⟩

theorem assignVec_mem_piLePrimSubmodule (val : ι → Fin n → α) (μ : ι → ℝ)
    {a : Assignment n α} {j : Fin n} {k : ℕ} (hk : a.weight = k) (hj : a.definedAt j) :
    assignVec val μ a ∈ piLePrimSubmodule val μ j k :=
  Submodule.subset_span ⟨a, hk, hj, rfl⟩

theorem deltaVec_mem_piLeSubmodule_zero (val : ι → Fin n → α) (μ : ι → ℝ) :
    deltaVec μ ∈ piLeSubmodule val μ 0 := by
  rw [← assignVec_empty val μ]
  exact assignVec_mem_piLeSubmodule val μ Assignment.weight_empty

theorem toEuclideanLin_piLeMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (k : ℕ) :
    Matrix.toEuclideanLin (piLeMat val μ k) = (piLeProj val μ k).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem toEuclideanLin_piLePrimMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) :
    Matrix.toEuclideanLin (piLePrimMat val μ j k) = (piLePrimProj val μ j k).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

private theorem clm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Type*} (s : Finset β)
    (f : β → E →L[ℝ] F) (v : E) :
    (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem toEuclideanLin_standardAdvMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (m : ℕ) :
    Matrix.toEuclideanLin (standardAdvMat val μ m) = (standardAdvOp val μ m).toLinearMap := by
  apply LinearMap.ext
  intro v
  simp only [standardAdvMat, standardAdvOp, map_sum, LinearMap.sum_apply,
    toEuclideanLin_piLeMat, ContinuousLinearMap.coe_coe, clm_sum_apply]

theorem toEuclideanLin_standardDiffMat [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (j : Fin n) (m : ℕ) :
    Matrix.toEuclideanLin (standardDiffMat val μ j m) =
      (standardDiffOp val μ j m).toLinearMap := by
  apply LinearMap.ext
  intro v
  simp only [standardDiffMat, standardDiffOp, map_sum, map_sub, LinearMap.sum_apply,
    LinearMap.sub_apply, toEuclideanLin_piLeMat, toEuclideanLin_piLePrimMat,
    ContinuousLinearMap.coe_coe, clm_sum_apply, sub_apply]

/-! ### Claim 10 (`clm:Pi`) -/

/-- **Claim 10 (`clm:Pi`), part 1**: for `k < n`, `Π_{≤ k} ⊆ Π_{≤ k+1}`. -/
theorem piLeSubmodule_mono [Finite α] (val : ι → Fin n → α) (μ : ι → ℝ)
    {k : ℕ} (hk : k < n) :
    piLeSubmodule val μ k ≤ piLeSubmodule val μ (k + 1) := by
  have := Fintype.ofFinite α
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, haw, rfl⟩
  obtain ⟨i, hi⟩ := Assignment.exists_not_definedAt_of_weight_lt (haw ▸ hk)
  rw [assignVec_eq_sum_extend val μ hi]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  exact assignVec_mem_piLeSubmodule val μ
    ((Assignment.weight_extend_of_eq_none hi v).trans (congrArg (· + 1) haw))

/-- Transitive monotonicity: for `k₁ ≤ k₂ ≤ n`, `Π_{≤ k₁} ⊆ Π_{≤ k₂}`. -/
theorem piLeSubmodule_mono_le [Finite α] (val : ι → Fin n → α) (μ : ι → ℝ)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) :
    piLeSubmodule val μ k₁ ≤ piLeSubmodule val μ k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h2n)).trans
        (piLeSubmodule_mono val μ (Nat.lt_of_succ_le h2n))

theorem assignVec_mem_piLeSubmodule_of_le [Finite α] (val : ι → Fin n → α) (μ : ι → ℝ)
    {a : Assignment n α} {k : ℕ} (hak : a.weight ≤ k) (hkn : k ≤ n) :
    assignVec val μ a ∈ piLeSubmodule val μ k :=
  piLeSubmodule_mono_le val μ hak hkn (assignVec_mem_piLeSubmodule val μ rfl)

/-- Exact characterization of `Π_{≤ n}`: for injective `val` and measure `μ`,
`Π_{≤ n} = span { |x⟩ | 0 < μ x }`. -/
theorem piLeSubmodule_n_eq_span_pos [DecidableEq ι] {val : ι → Fin n → α}
    (hval : Function.Injective val) {μ : ι → ℝ} (hμ : IsMeasure μ) :
    piLeSubmodule val μ n =
      Submodule.span ℝ {v | ∃ x : ι, 0 < μ x ∧ v = EuclideanSpace.single x 1} := by
  classical
  have hofInput (y : ι) :
      assignVec val μ (Assignment.ofInput (val y)) = √(μ y) • EuclideanSpace.single y 1 := by
    ext x
    simp only [assignVec_apply, Assignment.agrees_ofInput_iff, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hv : val x ≠ val y := fun h ↦ hxy (hval h)
      simp [hv, hxy]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, haw, rfl⟩
    obtain ⟨u, rfl⟩ := Assignment.eq_ofInput_of_weight_eq haw
    by_cases hex : ∃ y : ι, val y = u
    · obtain ⟨y, rfl⟩ := hex
      rw [hofInput y]
      rcases (hμ y).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hpos, rfl⟩)
    · have hzero : assignVec val μ (Assignment.ofInput u) = 0 := by
        ext x
        have hne : val x ≠ u := fun h ↦ hex ⟨x, h⟩
        simp [assignVec_apply, Assignment.agrees_ofInput_iff, hne]
      rw [hzero]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hypos, rfl⟩
    have hsqrt : √(μ y) ≠ 0 := (Real.sqrt_pos.mpr hypos).ne'
    have hmem : assignVec val μ (Assignment.ofInput (val y)) ∈ piLeSubmodule val μ n :=
      assignVec_mem_piLeSubmodule val μ (Assignment.weight_ofInput (val y))
    rw [hofInput y] at hmem
    have hsmul := Submodule.smul_mem (piLeSubmodule val μ n) (√(μ y))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hsqrt, one_smul] at hsmul

/-- **Claim 10 (`clm:Pi`), part 2 (repaired with full support)**: if `val` is injective and
`μ x > 0` for all `x`, then `Π_{≤ n} = ℝ^ι`. -/
theorem piLeSubmodule_n_eq_top [Finite ι] {val : ι → Fin n → α} (hval : Function.Injective val)
    {μ : ι → ℝ} (hμ : ∀ x, 0 < μ x) :
    piLeSubmodule val μ n = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  rw [piLeSubmodule_n_eq_span_pos hval (fun x ↦ (hμ x).le), eq_top_iff]
  intro v _
  rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
  have hb : EuclideanSpace.basisFun ι ℝ x = EuclideanSpace.single x 1 := by
    ext y; simp [EuclideanSpace.basisFun_apply, eq_comm]
  rw [hb]
  exact Submodule.subset_span ⟨x, hμ x, rfl⟩

/-- **Formalization note counterexample to literal `clm:Pi` (`main.tex:488`)**: without assuming
strict positivity `μ x > 0` on `X`, even for a valid probability distribution `μ` on
`X = {0, 1}^1`, the subspace `Π_{≤ n}` need not equal `ℝ^X`. -/
theorem piLeSubmodule_n_counterexample :
    ∃ (μ : (Fin 1 → Bool) → ℝ),
      IsProbDist μ ∧ piLeSubmodule (n := 1) id μ 1 ≠ ⊤ := by
  let μ : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 0 else 1
  have hmeas : IsMeasure μ := fun x ↦ by by_cases h : x 0 <;> simp [μ, h]
  have hprob : IsProbDist μ := by
    refine ⟨hmeas, ?_⟩
    rw [sum_eq_single (fun _ : Fin 1 ↦ false)]
    · simp [μ]
    · intro x _ hne
      have hx0 : x 0 = true := by
        by_contra h
        have hfalse : x 0 = false := Bool.eq_false_iff.mpr h
        exact hne (funext fun i ↦ by fin_cases i; exact hfalse)
      simp [μ, hx0]
    · intro hmem; exact (hmem (mem_univ _)).elim
  refine ⟨μ, hprob, ?_⟩
  intro htop
  rw [piLeSubmodule_n_eq_span_pos Function.injective_id hmeas] at htop
  let e1 : EuclideanSpace ℝ (Fin 1 → Bool) := EuclideanSpace.single (fun _ ↦ true) 1
  have hmem : e1 ∈ Submodule.span ℝ
      {v : EuclideanSpace ℝ (Fin 1 → Bool) |
        ∃ x, 0 < μ x ∧ v = EuclideanSpace.single x 1} := by
    rw [htop]; exact Submodule.mem_top
  have hcoord0 : ∀ v ∈ Submodule.span ℝ
      {v : EuclideanSpace ℝ (Fin 1 → Bool) |
        ∃ x, 0 < μ x ∧ v = EuclideanSpace.single x 1},
      v.ofLp (fun _ ↦ true) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hxpos, rfl⟩ := hw
      have hne : x ≠ fun _ ↦ true := by
        intro heq
        simp [μ, heq] at hxpos
      simp [Ne.symm hne]
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul c u _ hu => simp [hu]
  have h0 := hcoord0 e1 hmem
  simp [e1] at h0

/-! ### Claim 11 (`clm:PiPrim`) -/

theorem piLePrimSubmodule_zero (val : ι → Fin n → α) (μ : ι → ℝ) (j : Fin n) :
    piLePrimSubmodule val μ j 0 = ⊥ := by
  rw [piLePrimSubmodule, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨a, haw, hdef, rfl⟩
  have ha := Assignment.eq_empty_of_weight_eq_zero haw
  subst ha
  exact (Assignment.not_definedAt_empty j hdef).elim

/-- **Claim 11(a) (`clm:PiPrim`)**: for `k < n`, `Π'_{≤ k}(j) ⊆ Π'_{≤ k+1}(j)`. -/
theorem piLePrimSubmodule_mono [Finite α] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) {k : ℕ} (hk : k < n) :
    piLePrimSubmodule val μ j k ≤ piLePrimSubmodule val μ j (k + 1) := by
  have := Fintype.ofFinite α
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, haw, hdef, rfl⟩
  obtain ⟨i, hi⟩ := Assignment.exists_not_definedAt_of_weight_lt (haw ▸ hk)
  rw [assignVec_eq_sum_extend val μ hi]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  exact assignVec_mem_piLePrimSubmodule val μ
    ((Assignment.weight_extend_of_eq_none hi v).trans (congrArg (· + 1) haw))
    (Assignment.definedAt_extend_of_definedAt hdef i v)

/-- Transitive monotonicity of `Π'_{≤ k}(j)` for `k₁ ≤ k₂ ≤ n`. -/
theorem piLePrimSubmodule_mono_le [Finite α] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) :
    piLePrimSubmodule val μ j k₁ ≤ piLePrimSubmodule val μ j k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h2n)).trans
        (piLePrimSubmodule_mono val μ j (Nat.lt_of_succ_le h2n))

/-- **Claim 11(b), first inclusion (`clm:PiPrim`)**: for `k < n`, `Π_{≤ k} ⊆ Π'_{≤ k+1}(j)`. -/
theorem piLeSubmodule_le_piLePrimSubmodule [Finite α] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) {k : ℕ} (hk : k < n) :
    piLeSubmodule val μ k ≤ piLePrimSubmodule val μ j (k + 1) := by
  have := Fintype.ofFinite α
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, haw, rfl⟩
  cases haj : a j with
  | none =>
    rw [assignVec_eq_sum_extend val μ haj]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    exact assignVec_mem_piLePrimSubmodule val μ
      ((Assignment.weight_extend_of_eq_none haj v).trans (congrArg (· + 1) haw))
      (Assignment.definedAt_extend_self a j v)
  | some b =>
    have hdef : a.definedAt j := Assignment.definedAt_of_eq_some haj
    obtain ⟨i, hi⟩ := Assignment.exists_not_definedAt_of_weight_lt (haw ▸ hk)
    rw [assignVec_eq_sum_extend val μ hi]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    exact assignVec_mem_piLePrimSubmodule val μ
      ((Assignment.weight_extend_of_eq_none hi v).trans (congrArg (· + 1) haw))
      (Assignment.definedAt_extend_of_definedAt hdef i v)

/-- **Claim 11(b), second inclusion (`clm:PiPrim`)**: `Π'_{≤ k}(j) ⊆ Π_{≤ k}`. -/
theorem piLePrimSubmodule_le_piLeSubmodule (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) :
    piLePrimSubmodule val μ j k ≤ piLeSubmodule val μ k :=
  Submodule.span_mono fun _ ⟨a, haw, _, h⟩ ↦ ⟨a, haw, h⟩

/-- The fiber subspace `Π'_{≤ k, b}(j) = span_{α : |α| = k, α(j) = b} v_α`. -/
@[expose] noncomputable def piLePrimFiberSubmodule (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) (b : α) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ
    {v | ∃ a : Assignment n α, a.weight = k ∧ a j = some b ∧ v = assignVec val μ a}

theorem piLePrimFiberSubmodule_le (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) (b : α) :
    piLePrimFiberSubmodule val μ j k b ≤ piLePrimSubmodule val μ j k :=
  Submodule.span_mono fun _ ⟨a, haw, haj, h⟩ ↦
    ⟨a, haw, Assignment.definedAt_of_eq_some haj, h⟩

theorem piLePrimFiberSubmodule_coord_eq_zero (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) (b : α) {v : EuclideanSpace ℝ ι}
    (hv : v ∈ piLePrimFiberSubmodule val μ j k b) {x : ι} (hx : val x j ≠ b) :
    v.ofLp x = 0 := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, _, haj, rfl⟩ := hw
    have hnot : ¬ a.Agrees (val x) := fun hag ↦ hx (hag j b haj)
    classical
    simp [assignVec_apply, hnot]
  | zero => simp
  | add u w _ _ hu hw => simp [hu, hw]
  | smul c u _ hu => simp [hu]

theorem piLePrimSubmodule_eq_iSup_fiber (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) (k : ℕ) :
    piLePrimSubmodule val μ j k = ⨆ b : α, piLePrimFiberSubmodule val μ j k b := by
  refine le_antisymm ?_ (iSup_le fun b ↦ piLePrimFiberSubmodule_le val μ j k b)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, haw, hdef, rfl⟩
  obtain ⟨b, haj⟩ := Assignment.exists_some_of_definedAt hdef
  exact le_iSup (piLePrimFiberSubmodule val μ j k) b
    (Submodule.subset_span ⟨a, haw, haj, rfl⟩)

/-- Applying `Π'_{≤ k}(j)` to a standard basis vector `|y⟩` equals applying the fiber projection
`Π'_{≤ k, y_j}(j)`, hence lies in `piLePrimFiberSubmodule val μ j k (val y j)`. -/
theorem piLePrimProj_single_eq_fiber [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (j : Fin n) (k : ℕ) (y : ι) :
    piLePrimProj val μ j k (EuclideanSpace.single y 1) =
      (piLePrimFiberSubmodule val μ j k (val y j)).starProjection
        (EuclideanSpace.single y 1) := by
  set u := (EuclideanSpace.single y (1 : ℝ) : EuclideanSpace ℝ ι)
  set w := (piLePrimFiberSubmodule val μ j k (val y j)).starProjection u
  have hw_mem : w ∈ piLePrimSubmodule val μ j k :=
    piLePrimFiberSubmodule_le val μ j k (val y j) (Submodule.starProjection_apply_mem _ _)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun z hz ↦ ?_
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, haw, hdef, rfl⟩ := hv
    obtain ⟨b, haj⟩ := Assignment.exists_some_of_definedAt hdef
    have hzb : assignVec val μ a ∈ piLePrimFiberSubmodule val μ j k b :=
      Submodule.subset_span ⟨a, haw, haj, rfl⟩
    by_cases hb : b = val y j
    · subst hb
      exact Submodule.starProjection_inner_eq_zero u _ hzb
    · rw [PiLp.inner_apply]
      refine sum_eq_zero fun x _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
      by_cases hxb : val x j = b
      · have hne_y : x ≠ y := fun hxy ↦ hb (hxb.symm.trans (congrArg (fun t ↦ val t j) hxy))
        have hu0 : u.ofLp x = 0 := by simp [u, hne_y]
        have hw0 : w.ofLp x = 0 :=
          piLePrimFiberSubmodule_coord_eq_zero val μ j k (val y j)
            (Submodule.starProjection_apply_mem _ _) (hxb.trans_ne hb)
        simp [hu0, hw0]
      · have hz0 : (assignVec val μ a).ofLp x = 0 :=
          piLePrimFiberSubmodule_coord_eq_zero val μ j k b hzb hxb
        simp [hz0]
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
  | smul c z₁ _ h₁ => rw [inner_smul_right, h₁, mul_zero]

/-- **Claim 11(c) (`clm:PiPrim`)**: `Δ_j ∘ Π'_{≤ k}(j) = 0`. -/
theorem deltaMaskBy_piLePrimMat_eq_zero [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (val : ι → Fin n → α) (μ : ι → ℝ) (j : Fin n) (k : ℕ) :
    deltaMaskBy val val j (piLePrimMat val μ j k) = 0 := by
  ext x y
  simp only [deltaMaskBy_apply, Matrix.zero_apply]
  split_ifs with hxy
  · have hentry : piLePrimMat val μ j k x y =
        (piLePrimProj val μ j k (EuclideanSpace.single y 1)).ofLp x := by
      have hlin := congrArg (fun L ↦ (L (EuclideanSpace.single y 1)).ofLp x)
        (toEuclideanLin_piLePrimMat val μ j k)
      simpa [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct,
        PiLp.ofLp_single, Pi.single_apply] using hlin
    rw [hentry, piLePrimProj_single_eq_fiber]
    exact piLePrimFiberSubmodule_coord_eq_zero val μ j k (val y j)
      (Submodule.starProjection_apply_mem _ _) hxy
  · rfl

/-! ### Standard form of the adversary (`eqn:standard`, `eqn:standardGamma'`, Claim 12) -/

/-- **Equation (`eqn:standard`)**: `∑_{k = 0}^{m - 1} Π_{≤ k} = ∑_{k = 0}^m (m - k) Π_k`. -/
theorem standardAdvOp_eq_sum_layers [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) (m : ℕ) :
    standardAdvOp val μ m =
      ∑ k ∈ range (m + 1), ((m - k : ℕ) : ℝ) • piLayerProj val μ k := by
  induction m with
  | zero => simp [standardAdvOp]
  | succ m ih =>
    have htele : ∀ k : ℕ, piLeProj val μ k = ∑ r ∈ range (k + 1), piLayerProj val μ r := by
      intro k
      induction k with
      | zero => simp [piLayerProj]
      | succ r ihr => rw [sum_range_succ, ← ihr, piLayerProj, add_sub_cancel]
    rw [standardAdvOp, sum_range_succ, ← standardAdvOp, ih, htele m]
    rw [sum_range_succ (f := fun k ↦ ((m + 1 - k : ℕ) : ℝ) • piLayerProj val μ k)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hcast : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
      have : m + 1 - k = (m - k) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hcast, add_smul, one_smul]

theorem standardAdvOp_apply_deltaVec [Finite α] [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    {m : ℕ} (hm : m ≤ n + 1) :
    standardAdvOp val μ m (deltaVec μ) = (m : ℝ) • deltaVec μ := by
  rw [standardAdvOp, clm_sum_apply]
  have hterm : ∀ k ∈ range m, piLeProj val μ k (deltaVec μ) = deltaVec μ := by
    intro k hk
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hmem : deltaVec μ ∈ piLeSubmodule val μ k :=
      piLeSubmodule_mono_le val μ (Nat.zero_le k) hkn (deltaVec_mem_piLeSubmodule_zero val μ)
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  calc ∑ k ∈ range m, piLeProj val μ k (deltaVec μ)
      = ∑ _k ∈ range m, deltaVec μ := sum_congr rfl hterm
    _ = (m : ℝ) • deltaVec μ := by
        rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ]

theorem norm_standardAdvOp_le [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ) (m : ℕ) :
    ‖standardAdvOp val μ m‖ ≤ m := by
  rw [standardAdvOp]
  calc ‖∑ k ∈ range m, piLeProj val μ k‖
      ≤ ∑ k ∈ range m, ‖piLeProj val μ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range m, (1 : ℝ) := sum_le_sum fun k _ ↦ Submodule.starProjection_norm_le _
    _ = m := by simp

/-- Norm of the standard adversary matrix `∑_{k < m} Π_{≤ k}` is `m` whenever `m ≤ n + 1` and
`μ` is a nontrivial measure (`main.tex:566`). -/
theorem norm_standardAdvMat [Finite α] [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    {μ : ι → ℝ} (hpos : ∃ x : ι, 0 < μ x) {m : ℕ} (hm : m ≤ n + 1) :
    ‖standardAdvMat val μ m‖ = m := by
  have hnorm_eq : ‖standardAdvMat val μ m‖ = ‖standardAdvOp val μ m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_standardAdvMat]
    rfl
  rw [hnorm_eq]
  refine le_antisymm (norm_standardAdvOp_le val μ m) ?_
  have hδne : deltaVec μ ≠ 0 := by
    obtain ⟨x, hx⟩ := hpos
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp x) h0
    simp only [deltaVec_apply, WithLp.ofLp_zero, Pi.zero_apply] at this
    exact (Real.sqrt_pos.mpr hx).ne' this
  have hδpos : 0 < ‖deltaVec μ‖ := norm_pos_iff.mpr hδne
  have hle := (standardAdvOp val μ m).le_opNorm (deltaVec μ)
  rw [standardAdvOp_apply_deltaVec val μ hm, norm_smul, Real.norm_natCast] at hle
  exact le_of_mul_le_mul_right hle hδpos

/-- **Equation (`eqn:standardGamma'`)**:
`∑_{k < m} Π_{≤ k} ↦^{Δ_j} ∑_{k < m} (Π_{≤ k} - Π'_{≤ k}(j))`. -/
theorem standardAdvMat_agreesOnDelta [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (val : ι → Fin n → α) (μ : ι → ℝ) (j : Fin n) (m : ℕ) :
    AgreesOnDeltaBy val val j (standardAdvMat val μ m) (standardDiffMat val μ j m) := by
  rw [agreesOnDeltaBy_iff]
  have hsub : standardAdvMat val μ m - standardDiffMat val μ j m =
      ∑ k ∈ range m, piLePrimMat val μ j k := by
    rw [standardAdvMat, standardDiffMat, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ by abel
  rw [hsub]
  ext x y
  simp only [deltaMaskBy_apply, Matrix.sum_apply, Matrix.zero_apply]
  split_ifs with hxy
  · refine sum_eq_zero fun k _ ↦ ?_
    have h0 := congrFun (congrFun (deltaMaskBy_piLePrimMat_eq_zero val μ j k) x) y
    simpa [deltaMaskBy_apply, hxy] using h0
  · rfl

/-- Helper: difference of orthogonal projections `P_V - P_U` for `U ≤ V` maps every vector into
`V ⊓ Uᗮ` and is self-adjoint idempotent. -/
private theorem sub_starProjection_mem_and_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Submodule ℝ E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hUV : U ≤ V) (v : E) :
    (V.starProjection v - U.starProjection v) ∈ V ∧
      (V.starProjection v - U.starProjection v) ∈ Uᗮ ∧
      inner ℝ v (V.starProjection v - U.starProjection v) =
        ‖V.starProjection v - U.starProjection v‖ ^ 2 := by
  have hmemV : V.starProjection v - U.starProjection v ∈ V :=
    V.sub_mem (Submodule.starProjection_apply_mem V v)
      (hUV (Submodule.starProjection_apply_mem U v))
  have horthU : V.starProjection v - U.starProjection v ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h1 : inner ℝ u (v - V.starProjection v) = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero v u (hUV hu)
    have h2 : inner ℝ u (v - U.starProjection v) = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero v u hu
    have hrew : V.starProjection v - U.starProjection v =
        (v - U.starProjection v) - (v - V.starProjection v) := by abel
    rw [hrew, inner_sub_right, h2, h1, sub_zero]
  have hself : inner ℝ v (V.starProjection v - U.starProjection v) =
      ‖V.starProjection v - U.starProjection v‖ ^ 2 := by
    set w := V.starProjection v - U.starProjection v
    have h1 : inner ℝ (v - V.starProjection v) w = 0 :=
      Submodule.starProjection_inner_eq_zero v w hmemV
    have h2 : inner ℝ (U.starProjection v) w = 0 :=
      (Submodule.mem_orthogonal U w).mp horthU (U.starProjection v)
        (Submodule.starProjection_apply_mem U v)
    have hrew : v = (v - V.starProjection v) + w + U.starProjection v := by
      simp only [w]; abel
    conv_lhs => rw [hrew]
    rw [inner_add_left, inner_add_left, h1, h2, zero_add, add_zero, real_inner_self_eq_norm_sq]
  exact ⟨hmemV, horthU, hself⟩

/-- **Claim 12 (`clm:standard`), upper bound**: for `m ≤ n + 1`, the operator norm of
`∑_{k = 0}^{m - 1} (Π_{≤ k} - Π'_{≤ k}(j))` is at most `1`. -/
theorem norm_standardDiffOp_le_one [Finite α] [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) {m : ℕ} (hm : m ≤ n + 1) :
    ‖standardDiffOp val μ j m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let w : ℕ → EuclideanSpace ℝ ι := fun k ↦
    piLeProj val μ k v - piLePrimProj val μ j k v
  have hsum_eq : standardDiffOp val μ j m v = ∑ k ∈ range m, w k := by
    rw [standardDiffOp, clm_sum_apply]
    rfl
  have hpair : ∀ r ∈ range m, ∀ k ∈ range m, r ≠ k → inner ℝ (w r) (w k) = 0 := by
    intro r hr k hk hrk
    wlog hlt : r < k generalizing r k
    · rw [real_inner_comm]
      exact this k hk r hr hrk.symm (lt_of_le_of_ne (not_lt.mp hlt) hrk.symm)
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hrn : r < n := by omega
    have hwr_mem : w r ∈ piLePrimSubmodule val μ j k := by
      have h1 : w r ∈ piLeSubmodule val μ r :=
        (sub_starProjection_mem_and_ortho (piLePrimSubmodule_le_piLeSubmodule val μ j r) v).1
      exact piLePrimSubmodule_mono_le val μ j hlt hkn
        (piLeSubmodule_le_piLePrimSubmodule val μ j hrn h1)
    have hwk_orth : w k ∈ (piLePrimSubmodule val μ j k)ᗮ :=
      (sub_starProjection_mem_and_ortho (piLePrimSubmodule_le_piLeSubmodule val μ j k) v).2.1
    exact (Submodule.mem_orthogonal _ _).mp hwk_orth (w r) hwr_mem
  have hsum_sq : ‖∑ k ∈ range m, w k‖ ^ 2 = ∑ k ∈ range m, ‖w k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [inner_sum, sum_eq_single r]
    · exact real_inner_self_eq_norm_sq (w r)
    · intro k hk hkr; exact hpair r hr k hk hkr.symm
    · intro hmem; exact (hmem hr).elim
  have hinner_v : inner ℝ v (∑ k ∈ range m, w k) = ‖∑ k ∈ range m, w k‖ ^ 2 := by
    rw [inner_sum, hsum_sq]
    refine sum_congr rfl fun k _ ↦
      (sub_starProjection_mem_and_ortho (piLePrimSubmodule_le_piLeSubmodule val μ j k) v).2.2
  have hpyth : ‖v - ∑ k ∈ range m, w k‖ ^ 2 + ‖∑ k ∈ range m, w k‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, hinner_v]
    ring
  rw [hsum_eq]
  have hsq : ‖∑ k ∈ range m, w k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖v - ∑ k ∈ range m, w k‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Evaluating `standardDiffOp val μ j m` on `δ_μ` reproduces `δ_μ` whenever `1 ≤ m ≤ n + 1`. -/
theorem standardDiffOp_apply_deltaVec [Finite α] [Fintype ι] (val : ι → Fin n → α) (μ : ι → ℝ)
    (j : Fin n) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    standardDiffOp val μ j m (deltaVec μ) = deltaVec μ := by
  rw [standardDiffOp, clm_sum_apply, sum_eq_single 0]
  · simp only [sub_apply]
    have h1 : piLeProj val μ 0 (deltaVec μ) = deltaVec μ :=
      Submodule.starProjection_eq_self_iff.mpr (deltaVec_mem_piLeSubmodule_zero val μ)
    have h2 : piLePrimProj val μ j 0 (deltaVec μ) = 0 := by
      have hmem : piLePrimProj val μ j 0 (deltaVec μ) ∈ piLePrimSubmodule val μ j 0 :=
        Submodule.starProjection_apply_mem _ _
      rw [piLePrimSubmodule_zero] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    rw [h1, h2, sub_zero]
  · intro k hk hk0
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hn0 : 0 < n := by omega
    have hmemPrim : deltaVec μ ∈ piLePrimSubmodule val μ j k :=
      piLePrimSubmodule_mono_le val μ j hk1 hkn
        (piLeSubmodule_le_piLePrimSubmodule val μ j hn0 (deltaVec_mem_piLeSubmodule_zero val μ))
    have hmemLe : deltaVec μ ∈ piLeSubmodule val μ k :=
      piLePrimSubmodule_le_piLeSubmodule val μ j k hmemPrim
    rw [sub_apply, piLeProj, Submodule.starProjection_eq_self_iff.mpr hmemLe,
      piLePrimProj, Submodule.starProjection_eq_self_iff.mpr hmemPrim, sub_self]
  · intro hmem; exact (hmem (mem_range.mpr (by omega))).elim

/-- **Claim 12 (`clm:standard`), exact equality**: for `1 ≤ m ≤ n + 1` and any nontrivial measure
`μ`, the operator norm of `∑_{k = 0}^{m - 1} (Π_{≤ k} - Π'_{≤ k}(j))` is `1`. -/
theorem norm_standardDiffMat_eq_one [Finite α] [Fintype ι] [DecidableEq ι] (val : ι → Fin n → α)
    {μ : ι → ℝ} (hpos : ∃ x : ι, 0 < μ x) (j : Fin n) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    ‖standardDiffMat val μ j m‖ = 1 := by
  have hnorm_eq : ‖standardDiffMat val μ j m‖ = ‖standardDiffOp val μ j m‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_standardDiffMat]
    rfl
  rw [hnorm_eq]
  refine le_antisymm (norm_standardDiffOp_le_one val μ j hmn) ?_
  have hδne : deltaVec μ ≠ 0 := by
    obtain ⟨x, hx⟩ := hpos
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp x) h0
    simp only [deltaVec_apply, WithLp.ofLp_zero, Pi.zero_apply] at this
    exact (Real.sqrt_pos.mpr hx).ne' this
  have hδpos : 0 < ‖deltaVec μ‖ := norm_pos_iff.mpr hδne
  have hle := (standardDiffOp val μ j m).le_opNorm (deltaVec μ)
  rw [standardDiffOp_apply_deltaVec val μ j hm1 hmn] at hle
  have : 1 * ‖deltaVec μ‖ ≤ ‖standardDiffOp val μ j m‖ * ‖deltaVec μ‖ := by linarith
  exact le_of_mul_le_mul_right this hδpos

end DeltaCore

/-! ### Uniform distribution Kronecker-product example (`main.tex:506-514`) -/

section UniformExample

/-- Uniform averaging projector `E₀ = J_q / q` on `ℝ^α`. -/
@[expose] noncomputable def uniformE0 (α : Type*) [Fintype α] : Matrix α α ℝ :=
  Matrix.of fun _ _ ↦ 1 / (Fintype.card α : ℝ)

/-- Complementary projector `E₁ = I_q - E₀` on `ℝ^α`. -/
@[expose] noncomputable def uniformE1 (α : Type*) [Fintype α] [DecidableEq α] : Matrix α α ℝ :=
  1 - uniformE0 α

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Tensor-product projector `E_{s_1} ⊗ ⋯ ⊗ E_{s_n}` on `ℝ^{[q]^n}` for `s ∈ {0, 1}^n`. -/
@[expose] noncomputable def kronLayerMat (s : Fin n → Bool) :
    Matrix (Fin n → α) (Fin n → α) ℝ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, (if s i then uniformE1 α else uniformE0 α) (x i) (y i)

private theorem uniformE_transpose (b : Bool) :
    (if b then uniformE1 α else uniformE0 α)ᵀ = if b then uniformE1 α else uniformE0 α := by
  cases b <;> ext a c <;> simp [uniformE1, uniformE0, Matrix.one_apply, eq_comm]

private theorem kronLayerMat_transpose (s : Fin n → Bool) :
    (kronLayerMat (α := α) s)ᵀ = kronLayerMat s := by
  ext x y
  simp only [transpose_apply, kronLayerMat, Matrix.of_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  have := congrFun (congrFun (uniformE_transpose (α := α) (s i)) (y i)) (x i)
  simpa [transpose_apply] using this.symm

private theorem sum_kronLayerMat_eq_one :
    ∑ s : Fin n → Bool, kronLayerMat (α := α) s = 1 := by
  ext x y
  simp only [Matrix.sum_apply, kronLayerMat, Matrix.of_apply]
  have hfact :
      ∑ s : Fin n → Bool,
        ∏ i : Fin n, (if s i then uniformE1 α else uniformE0 α) (x i) (y i) =
      ∏ i : Fin n, ((uniformE0 α + uniformE1 α) (x i) (y i)) := by
    rw [← Fintype.prod_sum fun i (b : Bool) ↦
      (if b then uniformE1 α else uniformE0 α) (x i) (y i)]
    refine prod_congr rfl fun i _ ↦ ?_
    simp [add_comm]
  rw [hfact]
  have hadd : uniformE0 α + uniformE1 α = 1 := by simp [uniformE1]
  simp only [hadd, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    exact prod_eq_zero (mem_univ i₀) (by simp [hi₀])

/-- **Example (`main.tex:506-514`)**: for `X = [q]^n` with the uniform distribution `μ_x = q^{-n}`
and `k ≤ n`, the orthogonal projector `Π_{≤ k}` is the sum of tensor products
`E_{s_1} ⊗ ⋯ ⊗ E_{s_n}` over all `s ∈ {0, 1}^n` of Hamming weight `≤ k`. -/
theorem uniform_piLeMat_eq_sum_kron [Nonempty α] {k : ℕ} (hk : k ≤ n) :
    let μ : (Fin n → α) → ℝ := fun _ ↦ 1 / (Fintype.card α : ℝ) ^ n
    piLeMat (n := n) (α := α) id μ k =
      ∑ s : Fin n → Bool with (univ.filter fun i ↦ s i = true).card ≤ k,
        kronLayerMat (α := α) s := by
  intro μ
  set S_le : Finset (Fin n → Bool) :=
    univ.filter fun s ↦ (univ.filter fun i ↦ s i = true).card ≤ k
  set P : Matrix (Fin n → α) (Fin n → α) ℝ := ∑ s ∈ S_le, kronLayerMat (α := α) s
  have hq : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP_symm : Pᵀ = P := by
    simp only [P, transpose_sum]
    exact sum_congr rfl fun s _ ↦ kronLayerMat_transpose s
  have hP_proj_vec : ∀ v : EuclideanSpace ℝ (Fin n → α),
      v ∈ piLeSubmodule id μ k → Matrix.toEuclideanLin P v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, haw, rfl⟩ := hw
      have hkron_zero : ∀ s : Fin n → Bool, s ∉ S_le →
          Matrix.toEuclideanLin (kronLayerMat (α := α) s) (assignVec id μ a) = 0 := by
        intro s hs
        have hgt : k < (univ.filter fun i ↦ s i = true).card := by
          simpa [S_le] using hs
        have hnot_sub : ¬ (univ.filter fun i ↦ s i = true) ⊆ a.dom := by
          intro hsub
          have := (card_le_card hsub).trans_eq haw
          omega
        obtain ⟨i₀, hi₀s, hi₀a⟩ := Finset.not_subset.mp hnot_sub
        have hsi₀ : s i₀ = true := (mem_filter.mp hi₀s).2
        have hai₀ : a i₀ = none :=
          Assignment.eq_none_of_not_definedAt (fun h ↦ hi₀a (Assignment.mem_dom_iff.mpr h))
        ext x
        simp only [toEuclideanLin_apply_ofLp, kronLayerMat,
          Matrix.of_apply, WithLp.ofLp_zero, Pi.zero_apply]
        have hfact :
            ∑ y : Fin n → α,
              (∏ i : Fin n, (if s i then uniformE1 α else uniformE0 α) (x i) (y i)) *
                (assignVec id μ a).ofLp y =
            √(1 / (Fintype.card α : ℝ) ^ n) *
              ∏ i : Fin n, ∑ c : α,
                (if s i then uniformE1 α else uniformE0 α) (x i) c *
                  (match a i with | none => (1 : ℝ) | some b => if c = b then 1 else 0) := by
          symm
          rw [Fintype.prod_sum fun i c ↦
            (if s i then uniformE1 α else uniformE0 α) (x i) c *
              (match a i with | none => (1 : ℝ) | some b => if c = b then 1 else 0)]
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [Finset.prod_mul_distrib, mul_comm (√(1 / (Fintype.card α : ℝ) ^ n))]
          have hind :
              (∏ i : Fin n, match a i with | none => (1 : ℝ) | some b => if y i = b then 1 else 0) =
                if a.Agrees y then 1 else 0 := by
            by_cases hay : a.Agrees y
            · simp only [hay, ↓reduceIte]
              refine prod_eq_one fun i _ ↦ ?_
              cases hai : a i with
              | none => rfl
              | some b => simp [hay i b hai]
            · simp only [hay, ↓reduceIte]
              have hex : ∃ i b, a i = some b ∧ y i ≠ b := by
                by_contra hall
                push Not at hall
                exact hay fun i b hab ↦ hall i b hab
              obtain ⟨i, b, hab, hne⟩ := hex
              exact prod_eq_zero (mem_univ i) (by simp [hab, hne])
          classical
          rw [hind, assignVec_apply]
          by_cases hay : a.Agrees y <;> simp [hay, μ]
        rw [hfact]
        have hzero_i₀ :
            ∑ c : α, (if s i₀ then uniformE1 α else uniformE0 α) (x i₀) c *
              (match a i₀ with | none => (1 : ℝ) | some b => if c = b then 1 else 0) = 0 := by
          simp only [hsi₀, ↓reduceIte, hai₀, mul_one, uniformE1, Matrix.sub_apply,
            Matrix.one_apply, uniformE0, Matrix.of_apply, sum_sub_distrib, sum_ite_eq,
            mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
          field_simp [hq]
          ring
        rw [prod_eq_zero (mem_univ i₀) hzero_i₀, mul_zero]
      have hall_sum :
          Matrix.toEuclideanLin (∑ s : Fin n → Bool, kronLayerMat (α := α) s)
            (assignVec id μ a) = assignVec id μ a := by
        rw [sum_kronLayerMat_eq_one]
        ext x; simp
      conv_rhs => rw [← hall_sum]
      simp only [P, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      exact sum_subset (subset_univ S_le) fun s _ hs ↦ hkron_zero s hs
    | zero => simp
    | add u w _ _ hu hw => simp [map_add, hu, hw]
    | smul c u _ hu => simp [map_smul, hu]
  have hP_range : ∀ y : Fin n → α,
      Matrix.toEuclideanLin P (EuclideanSpace.single y 1) ∈ piLeSubmodule id μ k := by
    intro y
    simp only [P, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs_card : (univ.filter fun i ↦ s i = true).card ≤ k := (mem_filter.mp hs).2
    have hkn : (univ.filter fun i ↦ s i = true).card ≤ n := by
      calc (univ.filter fun i ↦ s i = true).card ≤ (univ : Finset (Fin n)).card := card_le_univ _
        _ = n := by simp
    set S_s : Finset (Fin n) := univ.filter fun i ↦ s i = true
    have hcol :
        Matrix.toEuclideanLin (kronLayerMat (α := α) s) (EuclideanSpace.single y 1) =
          ∑ T ∈ S_s.powerset,
            ((-1 : ℝ) ^ (S_s.card - T.card) *
              (1 / (Fintype.card α : ℝ)) ^ (n - T.card) *
              (√(1 / (Fintype.card α : ℝ) ^ n))⁻¹) •
            assignVec id μ (fun i ↦ if i ∈ T then some (y i) else none) := by
      have hsqrt_pos : 0 < √(1 / (Fintype.card α : ℝ) ^ n) :=
        Real.sqrt_pos.mpr (by positivity)
      ext x
      simp only [toEuclideanLin_apply_ofLp, kronLayerMat,
        Matrix.of_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      have hfactor_E : ∀ i : Fin n,
          (if s i then uniformE1 α else uniformE0 α) (x i) (y i) =
            if i ∈ S_s then (if x i = y i then (1 : ℝ) else 0) + (-1 / (Fintype.card α : ℝ))
            else 1 / (Fintype.card α : ℝ) := by
        intro i
        by_cases hsi : s i = true
        · have hi : i ∈ S_s := mem_filter.mpr ⟨mem_univ i, hsi⟩
          simp only [hsi, ↓reduceIte, hi, uniformE1, Matrix.sub_apply, Matrix.one_apply,
            uniformE0, Matrix.of_apply]
          ring
        · have hi : i ∉ S_s := by simp [S_s, hsi]
          have hsf : s i = false := Bool.eq_false_iff.mpr hsi
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, hi, uniformE0, Matrix.of_apply]
      calc ∏ i : Fin n, (if s i then uniformE1 α else uniformE0 α) (x i) (y i)
          = (∏ i ∈ S_s, ((if x i = y i then (1 : ℝ) else 0) + (-1 / (Fintype.card α : ℝ)))) *
              (∏ _i ∈ S_sᶜ, (1 / (Fintype.card α : ℝ))) := by
              rw [← prod_mul_prod_compl S_s]
              congr 1
              · exact prod_congr rfl fun i hi ↦ by simp [hfactor_E i, hi]
              · exact prod_congr rfl fun i hi ↦ by simp [hfactor_E i, mem_compl.mp hi]
        _ = (∑ T ∈ S_s.powerset,
              (∏ i ∈ T, (if x i = y i then (1 : ℝ) else 0)) *
                (∏ _i ∈ S_s \ T, (-1 / (Fintype.card α : ℝ)))) *
              (1 / (Fintype.card α : ℝ)) ^ (n - S_s.card) := by
              rw [Finset.prod_add, prod_const, card_compl, Fintype.card_fin]
        _ = ∑ T ∈ S_s.powerset,
              (-1 : ℝ) ^ (S_s.card - T.card) *
                (1 / (Fintype.card α : ℝ)) ^ (n - T.card) *
                (√(1 / (Fintype.card α : ℝ) ^ n))⁻¹ *
                (assignVec id μ (fun i ↦ if i ∈ T then some (y i) else none)).ofLp x := by
              rw [sum_mul]
              refine sum_congr rfl fun T hT ↦ ?_
              have hTS : T ⊆ S_s := mem_powerset.mp hT
              have hTcard : T.card ≤ S_s.card := card_le_card hTS
              let aT : Assignment n α := fun i ↦ if i ∈ T then some (y i) else none
              have hprod_ind :
                  (∏ i ∈ T, if x i = y i then (1 : ℝ) else 0) =
                    if aT.Agrees x then 1 else 0 := by
                by_cases hax : aT.Agrees x
                · simp only [hax, ↓reduceIte]
                  refine prod_eq_one fun i hi ↦ ?_
                  have := hax i (y i) (by simp [aT, hi])
                  simp [this]
                · simp only [hax, ↓reduceIte]
                  have hex : ∃ i ∈ T, x i ≠ y i := by
                    by_contra hall
                    push Not at hall
                    refine hax fun i v hv ↦ ?_
                    by_cases hi : i ∈ T
                    · simp only [aT, hi, ↓reduceIte, Option.some.injEq] at hv
                      rw [← hv]; exact hall i hi
                    · simp [aT, hi] at hv
                  obtain ⟨i, hi, hne⟩ := hex
                  exact prod_eq_zero hi (by simp [hne])
              rw [hprod_ind, prod_const, card_sdiff_of_subset hTS]
              have hneg_pow :
                  (-1 / (Fintype.card α : ℝ)) ^ (S_s.card - T.card) =
                    (-1 : ℝ) ^ (S_s.card - T.card) *
                      (1 / (Fintype.card α : ℝ)) ^ (S_s.card - T.card) := by
                rw [← mul_pow]; congr 1; ring
              rw [hneg_pow]
              have hpow_combine :
                  (1 / (Fintype.card α : ℝ)) ^ (S_s.card - T.card) *
                    (1 / (Fintype.card α : ℝ)) ^ (n - S_s.card) =
                  (1 / (Fintype.card α : ℝ)) ^ (n - T.card) := by
                rw [← pow_add]
                congr 1
                omega
              classical
              change (if aT.Agrees x then 1 else 0) * _ * _ =
                _ * (assignVec id μ aT).ofLp x
              rw [assignVec_apply]
              by_cases hax : aT.Agrees x
              · simp only [hax, id_eq, ↓reduceIte, one_mul, μ]
                calc (-1 : ℝ) ^ (S_s.card - T.card) *
                        (1 / (Fintype.card α : ℝ)) ^ (S_s.card - T.card) *
                        (1 / (Fintype.card α : ℝ)) ^ (n - S_s.card)
                    = (-1 : ℝ) ^ (S_s.card - T.card) *
                        ((1 / (Fintype.card α : ℝ)) ^ (S_s.card - T.card) *
                          (1 / (Fintype.card α : ℝ)) ^ (n - S_s.card)) := by ring
                  _ = (-1 : ℝ) ^ (S_s.card - T.card) *
                        (1 / (Fintype.card α : ℝ)) ^ (n - T.card) := by rw [hpow_combine]
                  _ = (-1 : ℝ) ^ (S_s.card - T.card) *
                        (1 / (Fintype.card α : ℝ)) ^ (n - T.card) *
                        ((√(1 / (Fintype.card α : ℝ) ^ n))⁻¹ *
                          √(1 / (Fintype.card α : ℝ) ^ n)) := by
                        rw [inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
                  _ = _ := by ring
              · simp [hax]
    rw [hcol]
    refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    have hTS : T ⊆ S_s := mem_powerset.mp hT
    let aT : Assignment n α := fun i ↦ if i ∈ T then some (y i) else none
    have hweight : aT.weight = T.card := by
      have hdom : aT.dom = T := by
        ext i; rw [Assignment.mem_dom_iff_isSome]; by_cases hi : i ∈ T <;> simp [aT, hi]
      rw [Assignment.weight_eq_card_dom, hdom]
    exact assignVec_mem_piLeSubmodule_of_le id μ
      (hweight.le.trans ((card_le_card hTS).trans hs_card)) hk
  have hP_eq_proj : ∀ v : EuclideanSpace ℝ (Fin n → α),
      piLeProj id μ k v = Matrix.toEuclideanLin P v := by
    intro v
    have hmem : Matrix.toEuclideanLin P v ∈ piLeSubmodule id μ k := by
      rw [← (EuclideanSpace.basisFun (Fin n → α) ℝ).sum_repr v, map_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hb : EuclideanSpace.basisFun (Fin n → α) ℝ y = EuclideanSpace.single y 1 := by
        ext z; simp [EuclideanSpace.basisFun_apply, eq_comm]
      rw [hb]
      exact hP_range y
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    have hPw : Matrix.toEuclideanLin P w = w := hP_proj_vec w hw
    have hadj : inner ℝ (Matrix.toEuclideanLin P v) w = inner ℝ v (Matrix.toEuclideanLin P w) := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      have hsym := congrFun (congrFun hP_symm y) x
      simp only [transpose_apply] at hsym
      rw [hsym]; ring
    rw [inner_sub_left, hadj, hPw, sub_self]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_piLeMat]
  exact LinearMap.ext hP_eq_proj

/-- **Example (`main.tex:506-514`)**: for `X = [q]^n` with the uniform distribution `μ_x = q^{-n}`
and `k ≤ n`, the orthogonal layer projector `Π_k` equals
`∑_{s ∈ {0, 1}^n : |s| = k} E_{s_1} ⊗ ⋯ ⊗ E_{s_n}`. -/
theorem uniform_piLayerMat_eq_sum_kron [Nonempty α] {k : ℕ} (hk : k ≤ n) :
    let μ : (Fin n → α) → ℝ := fun _ ↦ 1 / (Fintype.card α : ℝ) ^ n
    piLayerMat (n := n) (α := α) id μ k =
      ∑ s : Fin n → Bool with (univ.filter fun i ↦ s i = true).card = k,
        kronLayerMat (α := α) s := by
  intro μ
  cases k with
  | zero =>
    have h := uniform_piLeMat_eq_sum_kron (n := n) (α := α) (k := 0) (Nat.zero_le n)
    simpa only [piLayerMat, piLayerProj, piLeMat, Nat.le_zero] using h
  | succ k =>
    have h1 := uniform_piLeMat_eq_sum_kron (n := n) (α := α) (k := k + 1) hk
    have h0 := uniform_piLeMat_eq_sum_kron (n := n) (α := α) (k := k) (Nat.le_of_succ_le hk)
    have hsub : piLayerMat (n := n) (α := α) id μ (k + 1) =
        piLeMat id μ (k + 1) - piLeMat id μ k := by
      simp [piLayerMat, piLayerProj, piLeMat, map_sub]
    rw [hsub, h1, h0]
    have hdisj : Disjoint
        (univ.filter fun s : Fin n → Bool ↦ (univ.filter fun i ↦ s i = true).card ≤ k)
        (univ.filter fun s : Fin n → Bool ↦ (univ.filter fun i ↦ s i = true).card = k + 1) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have := (mem_filter.mp hs1).2
      have := (mem_filter.mp hs2).2
      omega
    have hunion :
        (univ.filter fun s : Fin n → Bool ↦ (univ.filter fun i ↦ s i = true).card ≤ k + 1) =
        (univ.filter fun s : Fin n → Bool ↦ (univ.filter fun i ↦ s i = true).card ≤ k) ∪
        (univ.filter fun s : Fin n → Bool ↦ (univ.filter fun i ↦ s i = true).card = k + 1) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    rw [hunion, sum_union hdisj, add_sub_cancel_left]

end UniformExample

end Papers.arxiv_2301_10317

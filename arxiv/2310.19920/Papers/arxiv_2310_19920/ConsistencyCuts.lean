module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Rajabalizadeh, Danial Davarnia,
   "Solving a Class of Cut-Generating Linear Programs via Machine Learning", arXiv:2310.19920,
   https://arxiv.org/abs/2310.19920v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2310_19920.ConsistencyDefs
public import Papers.arxiv_2310_19920.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_19920.RLTLiftProject

/-!
# Consistency Cut CGLPs, Clausal Separation, and Inequality Reformulation

Formalization under standard Lean axioms of Algorithm 1, equality and clausal consistency cuts, the
inequality-constrained consistency CGLP reformulation, and the conic equivalence with the polyhedral
support-function framework of Section 2 for Atefeh Rajabalizadeh and Danial Davarnia, *Solving a
Class of Cut-Generating Linear Programs via Machine Learning* (`arXiv:2310.19920`, INFORMS Journal
on Computing, 2023).

## Main declarations

- **Cut Augmentation & Algorithm 1**:
  `cutAugmentedMat`, `cutAugmentedRhs`, `extendFromAssign`, `algConsistencyMat`,
  `algConsistencyRhs`, `algPartialLPConsistency_correct`.
- **Equality Consistency CGLP & Clausal Cuts**:
  `consistencyCglpVal_eq_zero_or_top`, `consistencyCglpVal_eq_top_iff_exists_isOptimalRay`,
  `mem_rltProjSet_iff_consistencyCglpVal_eq_zero`, `InconsistentAssign`,
  `exists_consistency_optimalRay_family`, `cglpAugmentedMat`, `cglpAugmentedRhs`,
  `remark_pruning_global_validity`, `prop_cglp`,
  `notMem_clausalValidCut_of_mem_partialAssignSlice`,
  `mem_clausalValidCut_of_isBinaryVec_of_ne`, `clausalAugmentedMat`, `clausalAugmentedRhs`,
  `remark_consistency_clausal`.
- **Inequality CGLP Reformulation & Conic Bridge**:
  `rltBarLinearSet`, `rltBarLinearSet_eq_rltLinearSet`, `prop_new_cglp`,
  `ineqConsistencyConstraintFamily`, `ineqConsistencyCglp_iff_cglpProperCone`.

## Source correspondence

- `CGLP.tex` lines 628--639:
  `algPartialLPConsistency_correct`.
- `CGLP.tex` lines 643--662:
  `consistencyCglpVal_eq_zero_or_top`, `consistencyCglpVal_eq_top_iff_exists_isOptimalRay`,
  `mem_rltProjSet_iff_consistencyCglpVal_eq_zero`, `exists_consistency_optimalRay_family`,
  `prop_cglp`.
- `CGLP.tex` lines 667--678:
  `notMem_clausalValidCut_of_mem_partialAssignSlice`, `mem_clausalValidCut_of_isBinaryVec_of_ne`,
  `remark_consistency_clausal`, `remark_pruning_global_validity`.
- `CGLP.tex` lines 683--745 and 932 (Proposition 7 and conic CGLP bridge):
  `rltBarLinearSet`, `rltBarLinearSet_eq_rltLinearSet`, `prop_new_cglp`,
  `ineqConsistencyConstraintFamily`, `ineqConsistencyCglp_iff_cglpProperCone`.

## Formalization Notes

None. Note that in Proposition 6 (`CGLP.tex` lines 651--652), the dual equality constraints
act via the transposes `A_Jᵀ x = 0` and `Bᵀ x = 0` (matching Proposition 7, `CGLP.tex`
lines 692--693), as formalized in `ConsistencyDefs.consistencyCglpCone`.
-/

public section

namespace Papers.arxiv_2310_19920

open Matrix Optimization

/-! ### Part 3: Consistency CGLPs, Clausal Cuts, Inequality Reformulation, and Conic Bridge -/

section ConsistencyCuts

/-- Constraint matrix obtained by appending a family of linear cut rows `cutRow` to `A`. -/
def cutAugmentedMat {m cutIdx : Type*} {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (cutRow : cutIdx → Fin n → ℝ) :
    Matrix (m ⊕ cutIdx) (Fin n) ℝ :=
  Matrix.fromRows A (Matrix.of cutRow)

lemma cutAugmentedMat_def {m cutIdx : Type*} {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (cutRow : cutIdx → Fin n → ℝ) :
    cutAugmentedMat A cutRow = Matrix.fromRows A (Matrix.of cutRow) := by rfl

/-- Right-hand side vector obtained by appending `cutRhs` to `b`. -/
def cutAugmentedRhs {m cutIdx : Type*}
    (b : m → ℝ) (cutRhs : cutIdx → ℝ) : m ⊕ cutIdx → ℝ :=
  Sum.elim b cutRhs

lemma cutAugmentedRhs_def {m cutIdx : Type*} (b : m → ℝ) (cutRhs : cutIdx → ℝ) :
    cutAugmentedRhs b cutRhs = Sum.elim b cutRhs := by rfl

/-- Zero-extension of an `I`-indexed vector `u : I → ℝ` to `Fin n → ℝ`. -/
def extendFromAssign {n : ℕ} (I : Finset (Fin n)) (u : I → ℝ) : Fin n → ℝ :=
  fun k ↦ if hk : k ∈ I then u ⟨k, hk⟩ else 0

lemma extendFromAssign_def {n : ℕ} (I : Finset (Fin n)) (u : I → ℝ) :
    extendFromAssign I u = fun k ↦ if hk : k ∈ I then u ⟨k, hk⟩ else 0 := by rfl

@[simp, grind =]
lemma extendFromAssign_apply {n : ℕ} (I : Finset (Fin n)) (u : I → ℝ) (k : Fin n) :
    extendFromAssign I u k = if hk : k ∈ I then u ⟨k, hk⟩ else 0 := by rfl

private lemma extendFromAssign_dotProduct {n : ℕ} (I : Finset (Fin n)) (u : I → ℝ)
    (α : Fin n → ℝ) :
    extendFromAssign I u ⬝ᵥ α = u ⬝ᵥ (fun i : I ↦ α i.1) := by
  simp only [dotProduct, extendFromAssign_apply, dite_mul, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ I) (fun k _ hk ↦ dite_eq_right hk)]
  rw [← I.sum_attach]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left i.2]

@[simp, grind =]
lemma cutAugmentedMat_mulVec_le_iff {m cutIdx : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {cutRow : cutIdx → Fin n → ℝ} {cutRhs : cutIdx → ℝ}
    {α : Fin n → ℝ} :
    cutAugmentedMat A cutRow *ᵥ α ≤ cutAugmentedRhs b cutRhs ↔
      A *ᵥ α ≤ b ∧ ∀ c : cutIdx, cutRow c ⬝ᵥ α ≤ cutRhs c := by
  simp only [cutAugmentedMat, cutAugmentedRhs, Matrix.fromRows_mulVec, Pi.le_def, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, mulVec, Matrix.of_apply]

private lemma zeroOneSolSet_cutAugmented_eq {m cutIdx : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {cutRow : cutIdx → Fin n → ℝ} {cutRhs : cutIdx → ℝ}
    (hvalid : ∀ α ∈ zeroOneSolSet A b, ∀ c : cutIdx, cutRow c ⬝ᵥ α ≤ cutRhs c) :
    zeroOneSolSet (cutAugmentedMat A cutRow) (cutAugmentedRhs b cutRhs) = zeroOneSolSet A b := by
  ext α
  simp only [mem_zeroOneSolSet_iff, cutAugmentedMat_mulVec_le_iff]
  exact ⟨fun ⟨⟨hA, _⟩, hb⟩ ↦ ⟨hA, hb⟩,
    fun ⟨hA, hb⟩ ↦ ⟨⟨hA, hvalid α (mem_zeroOneSolSet_iff.mpr ⟨hA, hb⟩)⟩, hb⟩⟩

private lemma hasPartialLPConsistency_cutAugmented_of_sep {m cutIdx : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr0 : 0 < r) (hr : r ≤ n - I.card)
    {u : cutIdx → I → ℝ} {rhs : cutIdx → ℝ}
    (hsep : ∀ vI : I → ℝ, IsBinaryAssign vI → (∀ c : cutIdx, u c ⬝ᵥ vI ≤ rhs c) →
      vI ∈ rltProjSet (r := r) A b I) :
    HasPartialLPConsistency
      (cutAugmentedMat A fun c ↦ extendFromAssign I (u c)) (cutAugmentedRhs b rhs) I r := by
  rw [hasPartialLPConsistency_def]
  refine ⟨hr0, hr, fun vI hvI ⟨α₀, hα₀LP, hα₀I⟩ J _ hJcard ↦ ?_⟩
  have hα₀_eq : (fun i : I ↦ α₀ i.1) = vI := funext (mem_partialAssignSlice_iff.mp hα₀I)
  obtain ⟨⟨hA₀, hcuts₀⟩, _⟩ :=
    (mem_lpRelaxSet_iff.mp hα₀LP).imp_left cutAugmentedMat_mulVec_le_iff.mp
  have hvI_cuts : ∀ c : cutIdx, u c ⬝ᵥ vI ≤ rhs c := fun c ↦ by
    simpa [extendFromAssign_dotProduct, hα₀_eq] using hcuts₀ c
  obtain ⟨vJ, α, hvJ, hαLP, hαI, hαJ⟩ :=
    exists_binary_extension_of_mem_rltProjSet hbnd hr0 hvI (hsep vI hvI hvI_cuts) hJcard
  have hα_eq : (fun i : I ↦ α i.1) = vI := funext (mem_partialAssignSlice_iff.mp hαI)
  refine ⟨vJ, hvJ, α, ⟨mem_lpRelaxSet_iff.mpr ⟨cutAugmentedMat_mulVec_le_iff.mpr
    ⟨(mem_lpRelaxSet_iff.mp hαLP).1, fun c ↦ ?_⟩, (mem_lpRelaxSet_iff.mp hαLP).2⟩, hαI⟩, hαJ⟩
  simpa [extendFromAssign_dotProduct, hα_eq] using hvI_cuts c

private lemma coneSup_char {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (h0 : (0 : ι → ℝ) ∈ C) (hsmul : ∀ {t : ℝ}, 0 ≤ t → ∀ {x}, x ∈ C → t • x ∈ C) (c : ι → ℝ) :
    (sSup ((fun x : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' C) = 0 ↔ ∀ x ∈ C, c ⬝ᵥ x ≤ 0) ∧
    (sSup ((fun x : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' C) = ⊤ ↔ ∃ x ∈ C, 0 < c ⬝ᵥ x) := by
  set val : EReal := sSup ((fun x : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' C)
  have hge0 : (0 : EReal) ≤ val := by
    simpa using le_sSup (Set.mem_image_of_mem (fun x : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) h0)
  have hzero : val = 0 ↔ ∀ x ∈ C, c ⬝ᵥ x ≤ 0 := by
    refine ⟨fun hval x hx ↦ ?_, fun hle ↦ le_antisymm ?_ hge0⟩
    · have hle : ((c ⬝ᵥ x : ℝ) : EReal) ≤ 0 :=
        hval ▸ le_sSup (Set.mem_image_of_mem (fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) hx)
      exact EReal.coe_le_coe_iff.mp hle
    · exact sSup_le fun _ ⟨x, hx, hzx⟩ ↦ hzx ▸ EReal.coe_le_coe_iff.mpr (hle x hx)
  refine ⟨hzero, ⟨fun htop ↦ ?_, fun ⟨x, hx, hpos⟩ ↦ ?_⟩⟩
  · by_contra! hle
    exact EReal.zero_ne_top ((hzero.mpr hle).symm.trans htop)
  · refine eq_top_iff.mpr (le_of_forall_lt fun z hz ↦ ?_)
    cases z with
    | bot => exact lt_of_lt_of_le EReal.bot_lt_zero hge0
    | top => exact absurd hz (lt_irrefl _)
    | coe M =>
        let t : ℝ := max 1 ((M + 1) / (c ⬝ᵥ x))
        have ht0 : 0 ≤ t := by positivity
        have htx : t • x ∈ C := hsmul ht0 hx
        have hlt : M < c ⬝ᵥ (t • x) := by
          rw [dotProduct_smul, smul_eq_mul]
          have hge : (M + 1) / (c ⬝ᵥ x) ≤ t := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hge hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
          (le_sSup (Set.mem_image_of_mem (fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) htx))

private lemma consistencyCglpCone_zero_and_smul {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    (0 : RLTRowIdx m n r → ℝ) ∈ consistencyCglpCone (r := r) A b I ∧
      ∀ {t : ℝ}, 0 ≤ t → ∀ {x}, x ∈ consistencyCglpCone (r := r) A b I →
        t • x ∈ consistencyCglpCone (r := r) A b I := by
  refine ⟨mem_consistencyCglpCone_iff.mpr ⟨le_rfl, mulVec_zero _, mulVec_zero _⟩,
    fun {t} ht {x} hx ↦ ?_⟩
  rw [mem_consistencyCglpCone_iff] at hx ⊢
  exact ⟨fun i ↦ mul_nonneg ht (hx.1 i),
    by rw [mulVec_smul, hx.2.1, smul_zero], by rw [mulVec_smul, hx.2.2, smul_zero]⟩

private lemma ineqConsistencyCglpCone_zero_and_smul {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    (0 : RLTRowIdx m n r → ℝ) ∈ ineqConsistencyCglpCone (r := r) A b I ∧
      ∀ {t : ℝ}, 0 ≤ t → ∀ {x}, x ∈ ineqConsistencyCglpCone (r := r) A b I →
        t • x ∈ ineqConsistencyCglpCone (r := r) A b I := by
  refine ⟨mem_ineqConsistencyCglpCone_iff.mpr ⟨le_rfl, (mulVec_zero _).ge, (mulVec_zero _).ge⟩,
    fun {t} ht {x} hx ↦ ?_⟩
  rw [mem_ineqConsistencyCglpCone_iff] at hx ⊢
  exact ⟨fun i ↦ mul_nonneg ht (hx.1 i),
    by rw [mulVec_smul]; exact fun j ↦ mul_nonneg ht (hx.2.1 j),
    by rw [mulVec_smul]; exact fun j ↦ mul_nonneg ht (hx.2.2 j)⟩

/-- Because `consistencyCglpCone A b I` is a cone containing `0`, the optimal value
`consistencyCglpVal A b I vI` equals either `0` or `⊤`. -/
theorem consistencyCglpVal_eq_zero_or_top {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (vI : I → ℝ) :
    consistencyCglpVal (r := r) A b I vI = 0 ∨ consistencyCglpVal (r := r) A b I vI = ⊤ := by
  classical
  obtain ⟨h0, hsmul⟩ := consistencyCglpCone_zero_and_smul (r := r) A b I
  have hc := coneSup_char h0 hsmul (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b)
  rw [consistencyCglpVal_def]
  by_cases h : ∀ x ∈ consistencyCglpCone (r := r) A b I,
      (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x ≤ 0
  · exact Or.inl (hc.1.mpr h)
  · push Not at h
    exact Or.inr (hc.2.mpr h)

/-- `consistencyCglpVal A b I vI = ⊤` if and only if the consistency CGLP admits an optimal
unboundedness ray `xBar`. -/
theorem consistencyCglpVal_eq_top_iff_exists_isOptimalRay {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {vI : I → ℝ} :
    consistencyCglpVal (r := r) A b I vI = ⊤ ↔
      ∃ xBar : RLTRowIdx m n r → ℝ,
        IsOptimalRay (consistencyCglpCone (r := r) A b I)
          (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) xBar := by
  classical
  obtain ⟨h0, hsmul⟩ := consistencyCglpCone_zero_and_smul (r := r) A b I
  rw [consistencyCglpVal_def,
    (coneSup_char h0 hsmul (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b)).2]
  exact exists_congr fun xBar ↦ by rw [isOptimalRay_iff, dotProduct_comm]

/-- Farkas characterization of the RLT projection: `vI ∈ rltProjSet A b I` if and only if
`consistencyCglpVal A b I vI = 0`. -/
theorem mem_rltProjSet_iff_consistencyCglpVal_eq_zero {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {vI : I → ℝ} :
    vI ∈ rltProjSet (r := r) A b I ↔ consistencyCglpVal (r := r) A b I vI = 0 := by
  classical
  let D := Matrix.fromCols (rltMatUnfixed (r := r) A b I) (rltMatBeta (r := r) A b)
  let d := rltRhs (r := r) A b - rltMatI (r := r) A b I *ᵥ vI
  have hprimal : vI ∈ rltProjSet (r := r) A b I ↔ ∃ y, D *ᵥ y ≤ d := by
    rw [mem_rltProjSet_iff]
    refine ⟨fun ⟨αU, β, hmem⟩ ↦ ⟨Sum.elim αU β, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y ∘ Sum.inl, y ∘ Sum.inr, ?_⟩⟩
    · rw [mem_rltLinearSet_iff, Pi.le_def] at hmem
      rw [Matrix.fromCols_mulVec_sumElim, Pi.le_def]
      intro row; have h := hmem row; simp only [d, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
    · rw [Matrix.fromCols_mulVec, Pi.le_def] at hy
      rw [mem_rltLinearSet_iff, Pi.le_def]
      intro row; have h := hy row; simp only [d, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
  rw [hprimal, Matrix.exists_mulVec_le_iff_not_exists_dual D d]
  obtain ⟨h0, hsmul⟩ := consistencyCglpCone_zero_and_smul (r := r) A b I
  rw [consistencyCglpVal_def,
    (coneSup_char h0 hsmul (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b)).1]
  push Not
  refine forall_congr' fun x ↦ ?_
  have hDt : Dᵀ *ᵥ x = 0 ↔
      (rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x = 0 ∧ (rltMatBeta (r := r) A b)ᵀ *ᵥ x = 0 := by
    simp only [D, Matrix.transpose_fromCols, Matrix.fromRows_mulVec, funext_iff, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  have hdot : x ⬝ᵥ d = -((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x) := by
    simp only [d, dotProduct_comm x, sub_dotProduct, neg_sub]
  rw [mem_consistencyCglpCone_iff, hDt, hdot]
  exact ⟨fun hx ⟨hx0, hxU, hxB⟩ ↦ by linarith [hx hx0 ⟨hxU, hxB⟩],
    fun hx hx0 ⟨hxU, hxB⟩ ↦ by linarith [hx ⟨hx0, hxU, hxB⟩]⟩

private lemma rltCone_cut_valid_of_mem_rltProjSet {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {vI : I → ℝ}
    (hvI : vI ∈ rltProjSet (r := r) A b I) {x : RLTRowIdx m n r → ℝ}
    (hx : x ∈ consistencyCglpCone (r := r) A b I) :
    ((rltMatI (r := r) A b I)ᵀ *ᵥ x) ⬝ᵥ vI ≤ x ⬝ᵥ rltRhs (r := r) A b := by
  classical
  have h0 := mem_rltProjSet_iff_consistencyCglpVal_eq_zero.mp hvI
  obtain ⟨h0c, hsmul⟩ := consistencyCglpCone_zero_and_smul (r := r) A b I
  rw [consistencyCglpVal_def, (coneSup_char h0c hsmul _).1] at h0
  have hle := h0 x hx
  rw [dotProduct_comm, dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hle
  linarith

/-- Augmented constraint matrix adding all valid projected inequalities indexed by
`consistencyCglpCone A b I`. -/
def algConsistencyMat {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Matrix (m ⊕ consistencyCglpCone (r := r) A b I) (Fin n) ℝ :=
  cutAugmentedMat A fun x ↦ extendFromAssign I ((rltMatI (r := r) A b I)ᵀ *ᵥ x.1)

lemma algConsistencyMat_def {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    algConsistencyMat (r := r) A b I =
      cutAugmentedMat A fun x ↦ extendFromAssign I ((rltMatI (r := r) A b I)ᵀ *ᵥ x.1) := by rfl

/-- Augmented right-hand side vector adding `x ⬝ᵥ rltRhs A b` for all
`x : consistencyCglpCone A b I`. -/
def algConsistencyRhs {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    m ⊕ consistencyCglpCone (r := r) A b I → ℝ :=
  cutAugmentedRhs b fun x ↦ x.1 ⬝ᵥ rltRhs (r := r) A b

lemma algConsistencyRhs_def {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    algConsistencyRhs (r := r) A b I =
      cutAugmentedRhs b fun x ↦ x.1 ⬝ᵥ rltRhs (r := r) A b := by rfl

/-- Augmenting `(A, b)` by all valid inequalities in `consistencyCglpCone A b I` preserves the
feasible 0--1 solution set and achieves partial LP-consistency of rank `r` over `I`. -/
theorem algPartialLPConsistency_correct {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr0 : 0 < r) (hr : r ≤ n - I.card) :
    zeroOneSolSet (algConsistencyMat (r := r) A b I) (algConsistencyRhs (r := r) A b I) =
      zeroOneSolSet A b ∧
    HasPartialLPConsistency
      (algConsistencyMat (r := r) A b I) (algConsistencyRhs (r := r) A b I) I r := by
  classical
  refine ⟨zeroOneSolSet_cutAugmented_eq fun α hα x ↦ ?_,
    hasPartialLPConsistency_cutAugmented_of_sep hbnd hr0 hr fun vI _ hcuts ↦ ?_⟩
  · rw [extendFromAssign_dotProduct]
    exact rltCone_cut_valid_of_mem_rltProjSet (mem_rltProjSet_of_mem_zeroOneSolSet hα) x.2
  · rw [mem_rltProjSet_iff_consistencyCglpVal_eq_zero, consistencyCglpVal_def]
    obtain ⟨h0c, hsmul⟩ := consistencyCglpCone_zero_and_smul (r := r) A b I
    rw [(coneSup_char h0c hsmul _).1]
    intro x hx
    have hc := hcuts ⟨x, hx⟩
    rw [dotProduct_comm, dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    linarith

/-- Type of binary partial assignments `vI : I → ℝ` that are rank-`r` inconsistent in the sense
that `consistencyCglpVal A b I vI = ⊤`. -/
abbrev InconsistentAssign {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (r : ℕ) : Type :=
  {vI : I → ℝ // IsBinaryAssign vI ∧ consistencyCglpVal (r := r) A b I vI = ⊤}

/-- Every inconsistent binary partial assignment admits an optimal unboundedness ray of the
consistency CGLP, yielding a complete optimal-ray family `xBar`. -/
theorem exists_consistency_optimalRay_family {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    ∃ xBar : InconsistentAssign A b I r → RLTRowIdx m n r → ℝ,
      ∀ v : InconsistentAssign A b I r,
        IsOptimalRay (consistencyCglpCone (r := r) A b I)
          (rltMatI (r := r) A b I *ᵥ v.1 - rltRhs (r := r) A b) (xBar v) := by
  classical
  choose xBar hxBar using fun v : InconsistentAssign A b I r ↦
    consistencyCglpVal_eq_top_iff_exists_isOptimalRay.mp v.2.2
  exact ⟨xBar, hxBar⟩

/-- Constraint matrix obtained by adding one consistency cut `((rltMatI A b I)ᵀ *ᵥ xBar v) α_I ≤
(xBar v) ⬝ᵥ d` for each `v : InconsistentAssign A b I r`. -/
def cglpAugmentedMat {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (xBar : InconsistentAssign A b I r → RLTRowIdx m n r → ℝ) :
    Matrix (m ⊕ InconsistentAssign A b I r) (Fin n) ℝ :=
  cutAugmentedMat A fun v ↦ extendFromAssign I ((rltMatI (r := r) A b I)ᵀ *ᵥ xBar v)

lemma cglpAugmentedMat_def {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (xBar : InconsistentAssign A b I r → RLTRowIdx m n r → ℝ) :
    cglpAugmentedMat A b I xBar =
      cutAugmentedMat A fun v ↦ extendFromAssign I ((rltMatI (r := r) A b I)ᵀ *ᵥ xBar v) := by rfl

/-- Right-hand side vector obtained by adding `(xBar v) ⬝ᵥ rltRhs A b` for each
`v : InconsistentAssign A b I r`. -/
def cglpAugmentedRhs {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (xBar : InconsistentAssign A b I r → RLTRowIdx m n r → ℝ) :
    m ⊕ InconsistentAssign A b I r → ℝ :=
  cutAugmentedRhs b fun v ↦ xBar v ⬝ᵥ rltRhs (r := r) A b

lemma cglpAugmentedRhs_def {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (xBar : InconsistentAssign A b I r → RLTRowIdx m n r → ℝ) :
    cglpAugmentedRhs A b I xBar = cutAugmentedRhs b fun v ↦ xBar v ⬝ᵥ rltRhs (r := r) A b := by
  rfl

/-- Global validity and node-pruning soundness of consistency cuts: every dual vector in
`consistencyCglpCone A b I` defines a globally valid inequality on `zeroOneSolSet A b`, and
`consistencyCglpVal A b I vI = ⊤` certifies that no feasible 0--1 solution extends `vI`. -/
theorem remark_pruning_global_validity {m : Type*} [Fintype m] {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    (∀ x ∈ consistencyCglpCone (r := r) A b I, ∀ α ∈ zeroOneSolSet A b,
      ((rltMatI (r := r) A b I)ᵀ *ᵥ x) ⬝ᵥ (fun i : I ↦ α i.1) ≤ x ⬝ᵥ rltRhs (r := r) A b) ∧
    (∀ vI : I → ℝ, consistencyCglpVal (r := r) A b I vI = ⊤ →
      zeroOneSolSet A b ∩ partialAssignSlice I vI = ∅) := by
  refine ⟨fun x hx α hα ↦
    rltCone_cut_valid_of_mem_rltProjSet (mem_rltProjSet_of_mem_zeroOneSolSet hα) hx,
    fun vI htop ↦ Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hαS, hαI⟩ ↦ ?_⟩
  have heq : (fun i : I ↦ α i.1) = vI := funext (mem_partialAssignSlice_iff.mp hαI)
  have h0 : consistencyCglpVal (r := r) A b I vI = 0 :=
    mem_rltProjSet_iff_consistencyCglpVal_eq_zero.mp (heq ▸ mem_rltProjSet_of_mem_zeroOneSolSet hαS)
  exact EReal.zero_ne_top (h0.symm.trans htop)

/-- Adding one optimal-ray consistency cut for every `v : InconsistentAssign A b I r` preserves
`zeroOneSolSet A b` and achieves partial LP-consistency of rank `r` (hence of some rank `r' ≥ r`)
over `I`. -/
theorem prop_cglp {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr0 : 0 < r) (hr : r ≤ n - I.card)
    {xBar : InconsistentAssign A b I r → RLTRowIdx m n r → ℝ}
    (hxBar : ∀ v : InconsistentAssign A b I r,
      IsOptimalRay (consistencyCglpCone (r := r) A b I)
        (rltMatI (r := r) A b I *ᵥ v.1 - rltRhs (r := r) A b) (xBar v)) :
    zeroOneSolSet (cglpAugmentedMat A b I xBar) (cglpAugmentedRhs A b I xBar) =
      zeroOneSolSet A b ∧
    HasPartialLPConsistency (cglpAugmentedMat A b I xBar) (cglpAugmentedRhs A b I xBar) I r ∧
    ∃ r' : ℕ, r ≤ r' ∧
      HasPartialLPConsistency (cglpAugmentedMat A b I xBar) (cglpAugmentedRhs A b I xBar) I r' := by
  have hZ : zeroOneSolSet (cglpAugmentedMat A b I xBar) (cglpAugmentedRhs A b I xBar) =
      zeroOneSolSet A b := zeroOneSolSet_cutAugmented_eq fun α hα v ↦ by
    rw [extendFromAssign_dotProduct]
    exact (remark_pruning_global_validity (r := r) A b I).1 _ (isOptimalRay_iff.mp (hxBar v)).1 α hα
  have hP : HasPartialLPConsistency
      (cglpAugmentedMat A b I xBar) (cglpAugmentedRhs A b I xBar) I r := by
    refine hasPartialLPConsistency_cutAugmented_of_sep hbnd hr0 hr fun vI hvI hcuts ↦ ?_
    rw [mem_rltProjSet_iff_consistencyCglpVal_eq_zero]
    rcases consistencyCglpVal_eq_zero_or_top (r := r) A b I vI with h0 | htop
    · exact h0
    · let v : InconsistentAssign A b I r := ⟨vI, hvI, htop⟩
      have hray := (isOptimalRay_iff.mp (hxBar v)).2
      have hcut := hcuts v
      rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hray
      linarith
  exact ⟨hZ, hP, r, le_rfl, hP⟩

/-- Every point `α` in the affine coordinate slice `partialAssignSlice I vI` violates the clausal
inequality `clausalValidCut I vI`. -/
theorem notMem_clausalValidCut_of_mem_partialAssignSlice {n : ℕ}
    {I : Finset (Fin n)} {vI : I → ℝ} {α : Fin n → ℝ}
    (hα : α ∈ partialAssignSlice I vI) :
    α ∉ clausalValidCut I vI := by
  rw [mem_clausalValidCut_iff]
  have hs0 : (∑ i : I, if vI i = 0 then α i.1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [mem_partialAssignSlice_iff.mp hα i]; split_ifs with h <;> simp [h]
  have hs1 : (∑ i : I, if vI i = 1 then 1 - α i.1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [mem_partialAssignSlice_iff.mp hα i]; split_ifs with h <;> simp [h]
  rw [hs0, hs1]
  linarith

/-- Every binary vector `α ∈ {0, 1}ⁿ` outside `partialAssignSlice I vI` satisfies the clausal
inequality `clausalValidCut I vI` associated with any binary partial assignment `vI`. -/
theorem mem_clausalValidCut_of_isBinaryVec_of_ne {n : ℕ}
    {I : Finset (Fin n)} {vI : I → ℝ} {α : Fin n → ℝ}
    (hbin : IsBinaryVec α) (hne : α ∉ partialAssignSlice I vI) (hvI : IsBinaryAssign vI) :
    α ∈ clausalValidCut I vI := by
  classical
  rw [mem_partialAssignSlice_iff, not_forall] at hne
  obtain ⟨i₀, hi₀⟩ := hne
  rw [mem_clausalValidCut_iff, ← Finset.sum_add_distrib]
  have hunit := isUnitIntervalVec_iff.mp hbin.isUnitIntervalVec
  have hnonneg : ∀ i ∈ (Finset.univ : Finset I),
      0 ≤ (if vI i = 0 then α i.1 else 0) + (if vI i = 1 then 1 - α i.1 else 0) := fun i _ ↦ by
    have h0 : 0 ≤ if vI i = 0 then α i.1 else 0 := by split_ifs <;> linarith [(hunit i.1).1]
    have h1 : 0 ≤ if vI i = 1 then 1 - α i.1 else 0 := by split_ifs <;> linarith [(hunit i.1).2]
    linarith
  have hone : (1 : ℝ) ≤
      (if vI i₀ = 0 then α i₀.1 else 0) + (if vI i₀ = 1 then 1 - α i₀.1 else 0) := by
    rcases (isBinary_iff _).mp (isBinaryAssign_iff.mp hvI i₀) with hv0 | hv1 <;>
      rcases (isBinary_iff _).mp (isBinaryVec_iff.mp hbin i₀.1) with hα0 | hα1
    · exact absurd (hα0.trans hv0.symm) hi₀
    · simp [hv0, hα1]
    · simp [hv1, hα0]
    · exact absurd (hα1.trans hv1.symm) hi₀
  exact hone.trans (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

private noncomputable def clausalCutVec {n : ℕ} (I : Finset (Fin n)) (vI : I → ℝ) : I → ℝ :=
  fun i ↦ (if vI i = 1 then (1 : ℝ) else 0) - (if vI i = 0 then (1 : ℝ) else 0)

private noncomputable def clausalCutRhs {n : ℕ} (I : Finset (Fin n)) (vI : I → ℝ) : ℝ :=
  (∑ i : I, if vI i = 1 then (1 : ℝ) else 0) - 1

private lemma clausalCutVec_le_iff {n : ℕ} {I : Finset (Fin n)} {vI : I → ℝ} {α : Fin n → ℝ} :
    extendFromAssign I (clausalCutVec I vI) ⬝ᵥ α ≤ clausalCutRhs I vI ↔
      α ∈ clausalValidCut I vI := by
  classical
  rw [extendFromAssign_dotProduct, mem_clausalValidCut_iff]
  simp only [dotProduct, clausalCutVec, clausalCutRhs, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul]
  have h1 : (∑ i : I, if vI i = 1 then (1 : ℝ) else 0) - (∑ i : I, if vI i = 1 then α i.1 else 0) =
      ∑ i : I, if vI i = 1 then 1 - α i.1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  constructor <;> intro h <;> linarith

/-- Clausal-cut augmented constraint matrix separating every `v : InconsistentAssign A b I r`
using only the indicator `consistencyCglpVal A b I v = ⊤` without optimal CGLP rays. -/
noncomputable def clausalAugmentedMat {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (r : ℕ) :
    Matrix (m ⊕ InconsistentAssign A b I r) (Fin n) ℝ :=
  cutAugmentedMat A fun v ↦ extendFromAssign I (clausalCutVec I v.1)

/-- Clausal-cut augmented right-hand side vector associated with `clausalAugmentedMat A b I r`. -/
noncomputable def clausalAugmentedRhs {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) (r : ℕ) :
    m ⊕ InconsistentAssign A b I r → ℝ :=
  cutAugmentedRhs b fun v ↦ clausalCutRhs I v.1

@[simp, grind =]
lemma clausalAugmentedMat_mulVec_le_iff {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)} {α : Fin n → ℝ} :
    clausalAugmentedMat A b I r *ᵥ α ≤ clausalAugmentedRhs A b I r ↔
      A *ᵥ α ≤ b ∧ ∀ v : InconsistentAssign A b I r, α ∈ clausalValidCut I v.1 := by
  rw [clausalAugmentedMat, clausalAugmentedRhs, cutAugmentedMat_mulVec_le_iff]
  exact and_congr_right' (forall_congr' fun _ ↦ clausalCutVec_le_iff)

/-- Clausal consistency cuts are globally valid whenever `consistencyCglpVal A b I vI = ⊤`, and
augmenting `(A, b)` by clausal cuts over `InconsistentAssign A b I r` preserves `zeroOneSolSet A b`
and achieves partial LP-consistency of rank `r` over `I` using only `consistencyCglpVal`. -/
theorem remark_consistency_clausal {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr0 : 0 < r) (hr : r ≤ n - I.card) :
    (∀ vI : I → ℝ, IsBinaryAssign vI → consistencyCglpVal (r := r) A b I vI = ⊤ →
      zeroOneSolSet A b ⊆ clausalValidCut I vI) ∧
    zeroOneSolSet (clausalAugmentedMat A b I r) (clausalAugmentedRhs A b I r) =
      zeroOneSolSet A b ∧
    HasPartialLPConsistency (clausalAugmentedMat A b I r) (clausalAugmentedRhs A b I r) I r := by
  have hvalid : ∀ vI : I → ℝ, IsBinaryAssign vI → consistencyCglpVal (r := r) A b I vI = ⊤ →
      zeroOneSolSet A b ⊆ clausalValidCut I vI := fun vI hvI htop α hα ↦ by
    have hnot : α ∉ partialAssignSlice I vI := fun hαI ↦ by
      have hemp := (remark_pruning_global_validity (r := r) A b I).2 vI htop
      exact Set.eq_empty_iff_forall_notMem.mp hemp α ⟨hα, hαI⟩
    exact mem_clausalValidCut_of_isBinaryVec_of_ne (mem_zeroOneSolSet_iff.mp hα).2 hnot hvI
  refine ⟨hvalid, zeroOneSolSet_cutAugmented_eq fun α hα v ↦
    clausalCutVec_le_iff.mpr (hvalid v.1 v.2.1 v.2.2 hα),
    hasPartialLPConsistency_cutAugmented_of_sep hbnd hr0 hr fun vI hvI hcuts ↦ ?_⟩
  rw [mem_rltProjSet_iff_consistencyCglpVal_eq_zero]
  rcases consistencyCglpVal_eq_zero_or_top (r := r) A b I vI with h0 | htop
  · exact h0
  · let v : InconsistentAssign A b I r := ⟨vI, hvI, htop⟩
    let αExt := extendFromAssign I vI
    have hslice : αExt ∈ partialAssignSlice I vI := mem_partialAssignSlice_iff.mpr fun i ↦ by
      simp [αExt, i.2]
    have hmem : αExt ∈ clausalValidCut I vI := by
      rw [← clausalCutVec_le_iff, extendFromAssign_dotProduct]
      have heq : (fun i : I ↦ αExt i.1) = vI := funext (mem_partialAssignSlice_iff.mp hslice)
      rw [heq]
      exact hcuts v
    exact absurd hmem (notMem_clausalValidCut_of_mem_partialAssignSlice hslice)

/-- Augmented RLT linear set `R̄(S_LP) = R(S_LP) ∩ {α_{N \ I} ≥ 0, β ≥ 0}` with explicit
nonnegativity bounds on the eliminated variables. -/
def rltBarLinearSet {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    Set ((I → ℝ) × ({k : Fin n // k ∉ I} → ℝ) × (RLTProdIdx n r → ℝ)) :=
  {z | z ∈ rltLinearSet (r := r) A b I ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2}

lemma rltBarLinearSet_def {m : Type*} {n r : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n)) :
    rltBarLinearSet (r := r) A b I =
      {z | z ∈ rltLinearSet (r := r) A b I ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2} := by rfl

@[simp, grind =]
lemma mem_rltBarLinearSet_iff {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    {z : (I → ℝ) × ({k : Fin n // k ∉ I} → ℝ) × (RLTProdIdx n r → ℝ)} :
    z ∈ rltBarLinearSet (r := r) A b I ↔
      z ∈ rltLinearSet (r := r) A b I ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 := by rfl

/-- Under explicit `[0, 1]` variable bounds and `r ≤ n - |I|`, `rltBarLinearSet A b I` equals
`rltLinearSet A b I`. -/
theorem rltBarLinearSet_eq_rltLinearSet {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr : r ≤ n - I.card) :
    rltBarLinearSet (r := r) A b I = rltLinearSet (r := r) A b I := by
  ext ⟨αI, αU, β⟩
  simp only [mem_rltBarLinearSet_iff, Pi.le_def, Pi.zero_apply]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, nonneg_of_mem_rltLinearSet hbnd hr h⟩⟩

/-- Equivalence of the equality-constrained and inequality-constrained consistency CGLP optimal
values: `consistencyCglpVal A b I vI = ineqConsistencyCglpVal A b I vI` for every `vI : I → ℝ`
(in particular for every binary partial assignment `vI`). -/
theorem prop_new_cglp {m : Type*} [Fintype m] {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr : r ≤ n - I.card) (vI : I → ℝ) :
    consistencyCglpVal (r := r) A b I vI = ineqConsistencyCglpVal (r := r) A b I vI := by
  classical
  set D₀ : Matrix (RLTRowIdx m n r) ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r) ℝ :=
    Matrix.fromCols (rltMatUnfixed (r := r) A b I) (rltMatBeta (r := r) A b)
  set DBar : Matrix (RLTRowIdx m n r ⊕ ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r))
      ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r) ℝ := Matrix.fromRows D₀ (-1)
  set d₀ := rltRhs (r := r) A b - rltMatI (r := r) A b I *ᵥ vI
  set dBar : RLTRowIdx m n r ⊕ ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r) → ℝ := Sum.elim d₀ 0
  have hBarPrimal : (∃ αU β, (vI, αU, β) ∈ rltBarLinearSet (r := r) A b I) ↔
      ∃ y, DBar *ᵥ y ≤ dBar := by
    refine ⟨fun ⟨αU, β, hlin, hαU, hβ⟩ ↦ ⟨Sum.elim αU β, ?_⟩,
      fun ⟨y, hy⟩ ↦ ⟨y ∘ Sum.inl, y ∘ Sum.inr, ?_⟩⟩
    · rw [mem_rltLinearSet_iff, Pi.le_def] at hlin
      simp only [Pi.add_apply] at hlin
      rw [show DBar *ᵥ Sum.elim αU β =
        Sum.elim (rltMatUnfixed (r := r) A b I *ᵥ αU + rltMatBeta (r := r) A b *ᵥ β)
          (-Sum.elim αU β) by
        simp only [DBar, D₀, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
          neg_mulVec, one_mulVec]]
      simp only [dBar, d₀, Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
      exact ⟨fun row ↦ by linarith [hlin row], hαU, hβ⟩
    · rw [show DBar *ᵥ y =
        Sum.elim (rltMatUnfixed (r := r) A b I *ᵥ (y ∘ Sum.inl) +
          rltMatBeta (r := r) A b *ᵥ (y ∘ Sum.inr)) (-y) by
        simp only [DBar, D₀, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec,
          neg_mulVec, one_mulVec]] at hy
      simp only [dBar, d₀, Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, neg_nonpos] at hy
      refine ⟨mem_rltLinearSet_iff.mpr (Pi.le_def.mpr fun row ↦ ?_), hy.2.1, hy.2.2⟩
      simp only [Pi.add_apply]
      linarith [hy.1 row]
  have hBarDual : (¬ ∃ w, 0 ≤ w ∧ DBarᵀ *ᵥ w = 0 ∧ w ⬝ᵥ dBar < 0) ↔
      ∀ x ∈ ineqConsistencyCglpCone (r := r) A b I,
        (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x ≤ 0 := by
    push Not
    refine ⟨fun h x hx ↦ ?_, fun h w hw0 hwEq ↦ ?_⟩
    · rw [mem_ineqConsistencyCglpCone_iff] at hx
      let yz := Sum.elim ((rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x)
        ((rltMatBeta (r := r) A b)ᵀ *ᵥ x)
      let w := Sum.elim x yz
      have hw0 : 0 ≤ w := by
        simp only [w, yz, Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
        exact ⟨hx.1, hx.2.1, hx.2.2⟩
      have hwEq : DBarᵀ *ᵥ w = 0 := by
        have hD0x : D₀ᵀ *ᵥ x = yz := by
          simp only [D₀, yz, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
        simp only [DBar, w, Matrix.transpose_fromRows, Matrix.transpose_neg, Matrix.transpose_one,
          Matrix.fromCols_mulVec_sumElim, neg_mulVec, one_mulVec, hD0x, add_neg_cancel]
      have hdot := h w hw0 hwEq
      have hw_dot : w ⬝ᵥ dBar = -((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x) := by
        simp [w, dBar, d₀, dotProduct_comm x, sub_dotProduct]
      linarith
    · let x : RLTRowIdx m n r → ℝ := w ∘ Sum.inl
      have hx0 : 0 ≤ x := fun i ↦ hw0 (Sum.inl i)
      have hyz0 : 0 ≤ w ∘ Sum.inr := fun j ↦ hw0 (Sum.inr j)
      have hD0 : D₀ᵀ *ᵥ x = w ∘ Sum.inr := by
        have h1 : D₀ᵀ *ᵥ x + -(w ∘ Sum.inr) = 0 := by
          simpa only [DBar, x, Matrix.transpose_fromRows, Matrix.transpose_neg,
            Matrix.transpose_one, Matrix.fromCols_mulVec, neg_mulVec, one_mulVec] using hwEq
        exact eq_of_sub_eq_zero h1
      have hD0_split : Sum.elim ((rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x)
          ((rltMatBeta (r := r) A b)ᵀ *ᵥ x) = w ∘ Sum.inr := by
        simpa only [D₀, Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using hD0
      have hxCone : x ∈ ineqConsistencyCglpCone (r := r) A b I := by
        rw [mem_ineqConsistencyCglpCone_iff]
        refine ⟨hx0, fun k ↦ ?_, fun K ↦ ?_⟩
        · have hk : ((rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x) k = (w ∘ Sum.inr) (Sum.inl k) :=
            congr_fun hD0_split (Sum.inl k)
          exact hk ▸ hyz0 (Sum.inl k)
        · have hK : ((rltMatBeta (r := r) A b)ᵀ *ᵥ x) K = (w ∘ Sum.inr) (Sum.inr K) :=
            congr_fun hD0_split (Sum.inr K)
          exact hK ▸ hyz0 (Sum.inr K)
      have hw_dot : w ⬝ᵥ dBar = -((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x) := by
        have hsum : w = Sum.elim x (w ∘ Sum.inr) := by ext (_ | _) <;> rfl
        rw [hsum]
        simp [dBar, d₀, dotProduct_comm x, sub_dotProduct]
      linarith [h x hxCone]
  obtain ⟨h0i, hsmuli⟩ := ineqConsistencyCglpCone_zero_and_smul (r := r) A b I
  have hineq_zero : ineqConsistencyCglpVal (r := r) A b I vI = 0 ↔
      vI ∈ rltProjSet (r := r) A b I := by
    rw [ineqConsistencyCglpVal_def, (coneSup_char h0i hsmuli _).1, ← hBarDual,
      ← Matrix.exists_mulVec_le_iff_not_exists_dual DBar dBar, ← hBarPrimal,
      rltBarLinearSet_eq_rltLinearSet hbnd hr, mem_rltProjSet_iff]
  have hineq_or : ineqConsistencyCglpVal (r := r) A b I vI = 0 ∨
      ineqConsistencyCglpVal (r := r) A b I vI = ⊤ := by
    rw [ineqConsistencyCglpVal_def]
    by_cases h : ∀ x ∈ ineqConsistencyCglpCone (r := r) A b I,
        (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ⬝ᵥ x ≤ 0
    · exact Or.inl ((coneSup_char h0i hsmuli _).1.mpr h)
    · push Not at h; exact Or.inr ((coneSup_char h0i hsmuli _).2.mpr h)
  rcases consistencyCglpVal_eq_zero_or_top (r := r) A b I vI with h0 | htop
  · rw [h0, hineq_zero.mpr (mem_rltProjSet_iff_consistencyCglpVal_eq_zero.mpr h0)]
  · rw [htop]
    rcases hineq_or with hi0 | hitop
    · have hc0 := mem_rltProjSet_iff_consistencyCglpVal_eq_zero.mp (hineq_zero.mp hi0)
      exact absurd (hc0.symm.trans htop) EReal.zero_ne_top
    · exact hitop.symm

/-- Stacked constraint-vector family `a : Fin M → EuclideanSpace ℝ (Fin N)` encoding the
inequalities `-(rltMatUnfixed A b I)ᵀ x ≤ 0` and `-(rltMatBeta A b)ᵀ x ≤ 0` of
`ineqConsistencyCglpCone A b I` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def ineqConsistencyConstraintFamily {m : Type*} {n r M N : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (eRow : Fin N ≃ RLTRowIdx m n r)
    (eCol : Fin M ≃ ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r)) :
    Fin M → EuclideanSpace ℝ (Fin N) :=
  fun j ↦ WithLp.toLp 2 fun l : Fin N ↦
    match eCol j with
    | Sum.inl k => -rltMatUnfixed (r := r) A b I (eRow l) k
    | Sum.inr K => -rltMatBeta (r := r) A b (eRow l) K

lemma ineqConsistencyConstraintFamily_def {m : Type*} {n r M N : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (eRow : Fin N ≃ RLTRowIdx m n r)
    (eCol : Fin M ≃ ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r)) :
    ineqConsistencyConstraintFamily (r := r) A b I eRow eCol =
      fun j ↦ WithLp.toLp 2 fun l : Fin N ↦
        match eCol j with
        | Sum.inl k => -rltMatUnfixed (r := r) A b I (eRow l) k
        | Sum.inr K => -rltMatBeta (r := r) A b (eRow l) K := by rfl

@[simp]
lemma ineqConsistencyConstraintFamily_ofLp_apply {m : Type*} {n r M N : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (eRow : Fin N ≃ RLTRowIdx m n r)
    (eCol : Fin M ≃ ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r))
    (j : Fin M) (l : Fin N) :
    (ineqConsistencyConstraintFamily (r := r) A b I eRow eCol j).ofLp l =
      match eCol j with
      | Sum.inl k => -rltMatUnfixed (r := r) A b I (eRow l) k
      | Sum.inr K => -rltMatBeta (r := r) A b (eRow l) K := by rfl

/-- Conic bridge from Section 3 to Section 2: reindexing `RLTRowIdx m n r` by `eRow` and the
eliminated RLT columns by `eCol` identifies `ineqConsistencyCglpCone A b I` with
`cglpProperCone` and `ineqConsistencyCglpVal A b I vI` with `supportVal`. -/
theorem ineqConsistencyCglp_iff_cglpProperCone {m : Type*} [Fintype m] {n r M N : ℕ}
    (A : Matrix m (Fin n) ℝ) (b : m → ℝ) (I : Finset (Fin n))
    (eRow : Fin N ≃ RLTRowIdx m n r)
    (eCol : Fin M ≃ ({k : Fin n // k ∉ I} ⊕ RLTProdIdx n r)) :
    (∀ x : RLTRowIdx m n r → ℝ,
      x ∈ ineqConsistencyCglpCone (r := r) A b I ↔
        WithLp.toLp 2 (x ∘ eRow) ∈
          cglpProperCone (ineqConsistencyConstraintFamily (r := r) A b I eRow eCol)) ∧
    (∀ vI : I → ℝ,
      ineqConsistencyCglpVal (r := r) A b I vI =
        supportVal (cglpProperCone (ineqConsistencyConstraintFamily (r := r) A b I eRow eCol))
          (WithLp.toLp 2 ((rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) ∘ eRow))) := by
  classical
  set a := ineqConsistencyConstraintFamily (r := r) A b I eRow eCol
  have hmem : ∀ x : RLTRowIdx m n r → ℝ,
      x ∈ ineqConsistencyCglpCone (r := r) A b I ↔
        WithLp.toLp 2 (x ∘ eRow) ∈ cglpProperCone a := by
    intro x
    rw [mem_ineqConsistencyCglpCone_iff, mem_cglpProperCone_iff_split]
    have hpos : (0 ≤ x) ↔ ∀ l : Fin N, 0 ≤ (WithLp.toLp 2 (x ∘ eRow)).ofLp l := by
      rw [Pi.le_def]
      exact ⟨fun h l ↦ h (eRow l), fun h row ↦ by simpa using h (eRow.symm row)⟩
    have hinl : ∀ k : {k : Fin n // k ∉ I},
        inner ℝ (a (eCol.symm (Sum.inl k))) (WithLp.toLp 2 (x ∘ eRow)) =
          -((rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x) k := fun k ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec, dotProduct,
        ← eRow.sum_comp (fun row ↦ (rltMatUnfixed (r := r) A b I)ᵀ k row * x row),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [a, ineqConsistencyConstraintFamily, Equiv.apply_symm_apply, transpose_apply,
        Function.comp_apply]
      ring
    have hinr : ∀ K : RLTProdIdx n r,
        inner ℝ (a (eCol.symm (Sum.inr K))) (WithLp.toLp 2 (x ∘ eRow)) =
          -((rltMatBeta (r := r) A b)ᵀ *ᵥ x) K := fun K ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec, dotProduct,
        ← eRow.sum_comp (fun row ↦ (rltMatBeta (r := r) A b)ᵀ K row * x row),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [a, ineqConsistencyConstraintFamily, Equiv.apply_symm_apply, transpose_apply,
        Function.comp_apply]
      ring
    have hcols : (0 ≤ (rltMatUnfixed (r := r) A b I)ᵀ *ᵥ x ∧
        0 ≤ (rltMatBeta (r := r) A b)ᵀ *ᵥ x) ↔
        ∀ j : Fin M, inner ℝ (a j) (WithLp.toLp 2 (x ∘ eRow)) ≤ 0 := by
      simp only [Pi.le_def, Pi.zero_apply]
      refine ⟨fun ⟨hU, hB⟩ j ↦ ?_, fun hall ↦ ⟨fun k ↦ ?_, fun K ↦ ?_⟩⟩
      · rw [← eCol.symm_apply_apply j]
        rcases eCol j with k | K
        · rw [hinl k, neg_nonpos]; exact hU k
        · rw [hinr K, neg_nonpos]; exact hB K
      · have hk := hall (eCol.symm (Sum.inl k)); rwa [hinl k, neg_nonpos] at hk
      · have hK := hall (eCol.symm (Sum.inr K)); rwa [hinr K, neg_nonpos] at hK
    rw [hpos, hcols, and_comm]
  refine ⟨hmem, fun vI ↦ ?_⟩
  rw [ineqConsistencyCglpVal_def, supportVal_def]
  congr 1
  ext z
  simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨WithLp.toLp 2 (x ∘ eRow), (hmem x).mp hx, ?_⟩,
    fun ⟨y, hy, hzy⟩ ↦ ⟨y.ofLp ∘ eRow.symm, ?_, ?_⟩⟩
  · rw [← hzx]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Function.comp_apply]
    simp_rw [mul_comm (x _)]
    exact eRow.sum_comp (fun row ↦ (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) row * x row)
  · apply (hmem (y.ofLp ∘ eRow.symm)).mpr
    have heq : WithLp.toLp 2 ((y.ofLp ∘ eRow.symm) ∘ eRow) = y := by
      ext l; simp
    rwa [heq]
  · rw [← hzy]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Function.comp_apply]
    simp_rw [mul_comm (y.ofLp _)]
    have hsum := (eRow.sum_comp (fun row ↦
      (rltMatI (r := r) A b I *ᵥ vI - rltRhs (r := r) A b) row * y.ofLp (eRow.symm row))).symm
    simpa only [Equiv.symm_apply_apply] using hsum

end ConsistencyCuts

end Papers.arxiv_2310_19920

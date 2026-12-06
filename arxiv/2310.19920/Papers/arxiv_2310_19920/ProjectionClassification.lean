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

public import Papers.arxiv_2310_19920.Defs

import Mathlib.Tactic.Linarith
import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Polyhedral Projection, Support Function Duality, and Class-0 Polar Classification

Formalization under standard Lean axioms of the polyhedral projection and cut-generating linear
program (CGLP) characterization, the reformulation of the projection cone as a general polyhedral
proper cone, the polar-cone classification of class-0 and class-1 objective vectors, the lifting
reduction for convex hull membership (CHM), and the boundary-perturbation representation of
class-0 vectors for Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating
Linear Programs via Machine Learning* (`arXiv:2310.19920`, INFORMS Journal on Computing, 2023).

## Main declarations

- **Polyhedral projection & CGLP**:
  `projBeta_liftedPolyhedron_eq`, `cglpMaxVal_eq_zero_or_top`,
  `cglpMaxVal_eq_zero_iff_mem_projBeta`, `mem_projBeta_of_cglpMaxVal_eq_zero`,
  `cglpMaxVal_pos_iff_exists_isOptimalRay`, `cglpMaxVal_eq_top_iff_exists_isOptimalRay`,
  `IsOptimalRay.tendsto_or_unbounded`, `separates_projBeta_of_isOptimalRay`,
  `notMem_projBeta_of_isOptimalRay`, `prop_projection`.
- **Cone reformulation bridge**:
  `projectionSplitRows`, `projectionCone_equiv_cglpProperCone`, `cglpMaxVal_eq_supportVal`.
- **Support-function dichotomy, polar classification & CHM**:
  `supportVal_eq_zero_or_top`, `isClassZero_or_isClassOne`, `isClassOne_iff_not_isClassZero`,
  `isClassOne_iff_exists_pos_inner`, `prop_polar`, `isClassOne_iff_notMem_polar`, `chmLift`,
  `remark_chm`, `mem_convexHull_range_iff_supportVal_polar_eq_zero`.
- **Class-0 boundary vicinity & coordinate perturbations**:
  `zero_mem_frontier_polar_iff`, `isClassZero_of_frontier_add_normComb`, `prop_class0_vicinity`,
  `norm_add_smul_normComb_sub_le`, `norm_add_smul_normComb_sub_eq`, `cor_class0`.

## Source correspondence

- `CGLP.tex` lines 240--256: `projBeta_liftedPolyhedron_eq`,
  `cglpMaxVal_eq_zero_or_top`, `cglpMaxVal_eq_zero_iff_mem_projBeta`,
  `separates_projBeta_of_isOptimalRay`, `prop_projection`.
- `CGLP.tex` lines 321--328: `projectionCone_equiv_cglpProperCone`, `cglpMaxVal_eq_supportVal`,
  `supportVal_eq_zero_or_top`, `isClassZero_or_isClassOne`, `isClassOne_iff_not_isClassZero`.
- `CGLP.tex` lines 336--345: `prop_polar`, `isClassOne_iff_notMem_polar`.
- `CGLP.tex` lines 347--355: `chmLift`, `remark_chm`,
  `mem_convexHull_range_iff_supportVal_polar_eq_zero`.
- `CGLP.tex` lines 392--407: `zero_mem_frontier_polar_iff`,
  `isClassZero_of_frontier_add_normComb`, `prop_class0_vicinity`,
  `norm_add_smul_normComb_sub_le`, `norm_add_smul_normComb_sub_eq`.
- `CGLP.tex` lines 413--430: `cor_class0`.

## Formalization Notes

- In Proposition 3 (`CGLP.tex` lines 392--403), the forward implication relies
  on the origin lying in the topological boundary `frontier C°` of the polar cone `C°`. This holds
  if and only if `C ≠ {0}` (`zero_mem_frontier_polar_iff`): when `C = {0}`, `C° = ℝⁿ` has empty
  boundary `frontier C° = ∅`, whereas `0` still belongs to class-0. Moreover, when `c = 0`, the
  source proof's choice `ε = ‖∑ᵢ w̄ᵢ aⁱ‖` yields `ε = 0` rather than `ε > 0`; taking `w = 0` and
  `ε = 1` with `d(0) = 0` restores `ε > 0`. The reverse implication holds unconditionally
  (`isClassZero_of_frontier_add_normComb`), and the full equivalence holds under `C ≠ {0}`
  (`prop_class0_vicinity`).
- In `CGLP.tex` line 407, the step-length equality `‖(u + ε d(w)) - u‖ = ε` for `ε > 0` requires
  `∑ᵢ wᵢ aⁱ ≠ 0` (`norm_add_smul_normComb_sub_eq`), since `d(w) = 0` whenever `∑ᵢ wᵢ aⁱ = 0`; in
  general `‖(u + ε d(w)) - u‖ ≤ ε` holds unconditionally (`norm_add_smul_normComb_sub_le`).
-/

public section

namespace Papers.arxiv_2310_19920

open Matrix

/-! ### Polyhedral Projection and CGLP Separation -/

section PolyhedralProjection

variable {r p q : Type*}

/-- The projection `proj_β(S)` of `S = {(α, β) | A α + B β ≤ γ}` onto the `β`-coordinates is cut
out by the dual inequalities `x ⬝ᵥ (B *ᵥ β) ≤ x ⬝ᵥ γ` over all `x ∈ projectionCone A`. -/
theorem projBeta_liftedPolyhedron_eq [Fintype r] [Fintype p] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) :
    projBeta (liftedPolyhedron A B γ) =
      {β : q → ℝ | ∀ x ∈ projectionCone A, x ⬝ᵥ (B *ᵥ β) ≤ x ⬝ᵥ γ} := by
  ext β
  simp only [mem_projBeta_iff, mem_liftedPolyhedron_iff, Set.mem_ofPred_eq, mem_projectionCone_iff]
  have hle : ∀ α : p → ℝ, A *ᵥ α + B *ᵥ β ≤ γ ↔ A *ᵥ α ≤ γ - B *ᵥ β := fun α ↦ by
    simp only [Pi.le_def, Pi.add_apply, le_sub_iff_add_le]
  simp_rw [hle, Matrix.exists_mulVec_le_iff_not_exists_dual]
  push Not
  refine forall_congr' fun x ↦ ⟨fun hx ⟨hx0, hAx⟩ ↦ ?_, fun hx hx0 hAx ↦ ?_⟩
  · have hsub := hx hx0 hAx
    rw [dotProduct_sub, sub_nonneg] at hsub
    exact hsub
  · rw [dotProduct_sub, sub_nonneg]
    exact hx ⟨hx0, hAx⟩

private lemma cglpMaxVal_eq_zero_iff_forall_le [Fintype r] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} :
    cglpMaxVal A B γ βBar = 0 ↔ ∀ x ∈ projectionCone A, x ⬝ᵥ (B *ᵥ βBar - γ) ≤ 0 := by
  refine ⟨fun h0 x hx ↦ ?_, fun hle ↦ le_antisymm ?_ (zero_le_cglpMaxVal A B γ βBar)⟩
  · have h := le_cglpMaxVal (B := B) (γ := γ) (βBar := βBar) hx
    rw [h0] at h
    exact EReal.coe_nonpos.mp h
  · exact cglpMaxVal_le_iff.mpr fun x hx ↦ EReal.coe_nonpos.mpr (hle x hx)

/-- The extended-real optimal value of the CGLP over the homogeneous cone `projectionCone A` is
always either `0` or `⊤`. -/
theorem cglpMaxVal_eq_zero_or_top [Fintype r] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) (βBar : q → ℝ) :
    cglpMaxVal A B γ βBar = 0 ∨ cglpMaxVal A B γ βBar = ⊤ := by
  by_cases hle : ∀ x ∈ projectionCone A, x ⬝ᵥ (B *ᵥ βBar - γ) ≤ 0
  · exact Or.inl (cglpMaxVal_eq_zero_iff_forall_le.mpr hle)
  · right
    push Not at hle
    rcases hle with ⟨x, hx, hpos⟩
    induction hval : cglpMaxVal A B γ βBar using EReal.rec with
    | bot =>
      have h0 := zero_le_cglpMaxVal A B γ βBar
      rw [hval] at h0
      exact absurd h0 (by simp)
    | coe M =>
      set d : ℝ := x ⬝ᵥ (B *ᵥ βBar - γ)
      set t : ℝ := (|M| + 1) / d
      have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
      have htx : t • x ∈ projectionCone A := smul_mem_projectionCone ht hx
      have hbound := le_cglpMaxVal (B := B) (γ := γ) (βBar := βBar) htx
      rw [hval, EReal.coe_le_coe_iff, smul_dotProduct, smul_eq_mul] at hbound
      have htd : t * d = |M| + 1 := div_mul_cancel₀ (|M| + 1) hpos.ne'
      linarith [le_abs_self M]
    | top => rfl

/-- The CGLP optimal value at `βBar` equals `0` if and only if `βBar` belongs to the projected
polyhedron `projBeta (liftedPolyhedron A B γ)`. -/
theorem cglpMaxVal_eq_zero_iff_mem_projBeta [Fintype r] [Fintype p] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} :
    cglpMaxVal A B γ βBar = 0 ↔ βBar ∈ projBeta (liftedPolyhedron A B γ) := by
  rw [cglpMaxVal_eq_zero_iff_forall_le, projBeta_liftedPolyhedron_eq, Set.mem_ofPred_eq]
  refine forall₂_congr fun x _ ↦ ?_
  rw [dotProduct_sub, sub_nonpos]

/-- If the CGLP optimal value at `βBar` equals `0`, then `βBar` belongs to
`projBeta (liftedPolyhedron A B γ)`. -/
theorem mem_projBeta_of_cglpMaxVal_eq_zero [Fintype r] [Fintype p] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ}
    (h : cglpMaxVal A B γ βBar = 0) :
    βBar ∈ projBeta (liftedPolyhedron A B γ) :=
  cglpMaxVal_eq_zero_iff_mem_projBeta.mp h

/-- The CGLP optimal value at `βBar` is strictly positive if and only if `projectionCone A` admits
an optimal ray for the objective `B *ᵥ βBar - γ`. -/
theorem cglpMaxVal_pos_iff_exists_isOptimalRay [Fintype r] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} :
    0 < cglpMaxVal A B γ βBar ↔
      ∃ xBar : r → ℝ, IsOptimalRay (projectionCone A) (B *ᵥ βBar - γ) xBar := by
  have h0le := zero_le_cglpMaxVal A B γ βBar
  have hpos_iff : 0 < cglpMaxVal A B γ βBar ↔ cglpMaxVal A B γ βBar ≠ 0 :=
    ⟨fun h heq ↦ lt_irrefl 0 (heq ▸ h), fun hne ↦ lt_of_le_of_ne h0le hne.symm⟩
  rw [hpos_iff, ne_eq, cglpMaxVal_eq_zero_iff_forall_le]
  push Not
  simp only [isOptimalRay_iff]

/-- The CGLP optimal value at `βBar` equals `⊤` if and only if `projectionCone A` admits an optimal
ray for the objective `B *ᵥ βBar - γ`. -/
theorem cglpMaxVal_eq_top_iff_exists_isOptimalRay [Fintype r] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} :
    cglpMaxVal A B γ βBar = ⊤ ↔
      ∃ xBar : r → ℝ, IsOptimalRay (projectionCone A) (B *ᵥ βBar - γ) xBar := by
  rw [← cglpMaxVal_pos_iff_exists_isOptimalRay]
  rcases cglpMaxVal_eq_zero_or_top A B γ βBar with h0 | htop
  · rw [h0]; simp
  · rw [htop]; simp

/-- Scaling an optimal ray `xBar` of `projectionCone A` by positive scalars yields feasible cone
elements attaining arbitrarily large objective values. -/
theorem IsOptimalRay.tendsto_or_unbounded [Fintype r]
    {A : Matrix r p ℝ} {c xBar : r → ℝ}
    (hx : IsOptimalRay (projectionCone A) c xBar) (M : ℝ) :
    ∃ t > (0 : ℝ), t • xBar ∈ projectionCone A ∧ M < (t • xBar) ⬝ᵥ c := by
  rw [isOptimalRay_iff] at hx
  rcases hx with ⟨hxC, hpos⟩
  refine ⟨(|M| + 1) / (xBar ⬝ᵥ c), div_pos (by positivity) hpos, ?_, ?_⟩
  · exact smul_mem_projectionCone (div_nonneg (by positivity) hpos.le) hxC
  · rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ (|M| + 1) hpos.ne']
    linarith [le_abs_self M]

/-- Any optimal ray `xBar` of the CGLP at `βBar` yields a valid linear inequality
`xBar ⬝ᵥ (B *ᵥ β) ≤ xBar ⬝ᵥ γ` on `projBeta (liftedPolyhedron A B γ)` that is strictly violated
at `βBar`. -/
theorem separates_projBeta_of_isOptimalRay [Fintype r] [Fintype p] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} {xBar : r → ℝ}
    (hx : IsOptimalRay (projectionCone A) (B *ᵥ βBar - γ) xBar) :
    (∀ β ∈ projBeta (liftedPolyhedron A B γ), xBar ⬝ᵥ (B *ᵥ β) ≤ xBar ⬝ᵥ γ) ∧
      xBar ⬝ᵥ γ < xBar ⬝ᵥ (B *ᵥ βBar) := by
  rw [isOptimalRay_iff] at hx
  rcases hx with ⟨hxC, hpos⟩
  refine ⟨fun β hβ ↦ ?_, ?_⟩
  · rw [projBeta_liftedPolyhedron_eq] at hβ
    exact hβ xBar hxC
  · rw [dotProduct_sub, sub_pos] at hpos
    exact hpos

/-- Existence of an optimal ray at `βBar` certifies that `βBar` lies outside
`projBeta (liftedPolyhedron A B γ)`. -/
theorem notMem_projBeta_of_isOptimalRay [Fintype r] [Fintype p] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} {xBar : r → ℝ}
    (hx : IsOptimalRay (projectionCone A) (B *ᵥ βBar - γ) xBar) :
    βBar ∉ projBeta (liftedPolyhedron A B γ) := by
  intro hmem
  have hsep := separates_projBeta_of_isOptimalRay hx
  exact lt_irrefl _ ((hsep.1 βBar hmem).trans_lt hsep.2)

/-- Combined CGLP characterization of polyhedral projection: dual inequality description of
`projBeta (liftedPolyhedron A B γ)`, zero-value membership criterion, and strict separation of
infeasible points via optimal rays. -/
theorem prop_projection [Fintype r] [Fintype p] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) :
    projBeta (liftedPolyhedron A B γ) =
      {β : q → ℝ | ∀ x ∈ projectionCone A, x ⬝ᵥ (B *ᵥ β) ≤ x ⬝ᵥ γ} ∧
    (∀ βBar : q → ℝ,
      cglpMaxVal A B γ βBar = 0 ↔ βBar ∈ projBeta (liftedPolyhedron A B γ)) ∧
    (∀ βBar : q → ℝ,
      (0 < cglpMaxVal A B γ βBar ↔
        ∃ xBar : r → ℝ, IsOptimalRay (projectionCone A) (B *ᵥ βBar - γ) xBar) ∧
      ∀ xBar : r → ℝ, IsOptimalRay (projectionCone A) (B *ᵥ βBar - γ) xBar →
        (∀ β ∈ projBeta (liftedPolyhedron A B γ), xBar ⬝ᵥ (B *ᵥ β) ≤ xBar ⬝ᵥ γ) ∧
          xBar ⬝ᵥ γ < xBar ⬝ᵥ (B *ᵥ βBar) ∧
          βBar ∉ projBeta (liftedPolyhedron A B γ)) := by
  refine ⟨projBeta_liftedPolyhedron_eq A B γ,
    fun _ ↦ cglpMaxVal_eq_zero_iff_mem_projBeta, fun _ ↦ ⟨cglpMaxVal_pos_iff_exists_isOptimalRay,
      fun _ hx ↦ ?_⟩⟩
  have hsep := separates_projBeta_of_isOptimalRay hx
  exact ⟨hsep.1, hsep.2, notMem_projBeta_of_isOptimalRay hx⟩

end PolyhedralProjection

/-! ### Cone Reformulation Bridge to `cglpProperCone` -/

section ConeBridge

/-- Encoding of the `p` homogeneous equality constraints `Aᵀ *ᵥ x = 0` of `projectionCone A` as
`p + p` inequality normal vectors `(A ·, j)` and `-(A ·, j)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def projectionSplitRows {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    Fin (p + p) → EuclideanSpace ℝ (Fin n) :=
  Fin.append (fun j : Fin p ↦ WithLp.toLp 2 (fun i : Fin n ↦ A i j))
    (fun j : Fin p ↦ -WithLp.toLp 2 (fun i : Fin n ↦ A i j))

lemma projectionSplitRows_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    projectionSplitRows A =
      Fin.append (fun j : Fin p ↦ WithLp.toLp 2 (fun i : Fin n ↦ A i j))
        (fun j : Fin p ↦ -WithLp.toLp 2 (fun i : Fin n ↦ A i j)) := by rfl

@[simp, grind =]
lemma projectionSplitRows_castAdd {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    projectionSplitRows A (Fin.castAdd p j) = WithLp.toLp 2 (fun i : Fin n ↦ A i j) := by
  simp [projectionSplitRows_def]

@[simp, grind =]
lemma projectionSplitRows_addNat {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    projectionSplitRows A (j.addNat p) = -WithLp.toLp 2 (fun i : Fin n ↦ A i j) := by
  rw [← Fin.natAdd_eq_addNat, projectionSplitRows_def, Fin.append_right]

lemma projectionSplitRows_natAdd {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    projectionSplitRows A (Fin.natAdd p j) = -WithLp.toLp 2 (fun i : Fin n ↦ A i j) := by
  simp

private lemma inner_col_eq_mulVec_transpose {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (j : Fin p) :
    inner ℝ (WithLp.toLp 2 fun i : Fin n ↦ A i j) (WithLp.toLp 2 x) = (Aᵀ *ᵥ x) j := by
  rw [PiLp.inner_apply]
  simp only [mulVec, dotProduct, transpose_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Splitting `Aᵀ *ᵥ x = 0` into the `p + p` opposing halfspaces `projectionSplitRows A` identifies
`projectionCone A` with `cglpProperCone (projectionSplitRows A)` in `EuclideanSpace ℝ (Fin n)`. -/
theorem projectionCone_equiv_cglpProperCone {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) :
    x ∈ projectionCone A ↔ WithLp.toLp 2 x ∈ cglpProperCone (projectionSplitRows A) := by
  rw [mem_projectionCone_iff, mem_cglpProperCone_iff_split, Fin.forall_fin_add]
  have hnonneg : (0 : Fin n → ℝ) ≤ x ↔ ∀ j : Fin n, 0 ≤ (WithLp.toLp 2 x).ofLp j := Iff.rfl
  rw [hnonneg, and_comm]
  refine and_congr_left fun _ ↦ ⟨fun hAx ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hle, hge⟩ ↦ ?_⟩
  · rw [projectionSplitRows_castAdd, inner_col_eq_mulVec_transpose, hAx]
    exact le_rfl
  · rw [projectionSplitRows_natAdd, inner_neg_left, inner_col_eq_mulVec_transpose, hAx]
    simp
  · ext j
    have h1 := hle j
    rw [projectionSplitRows_castAdd, inner_col_eq_mulVec_transpose] at h1
    have h2 := hge j
    rw [projectionSplitRows_natAdd, inner_neg_left, neg_nonpos,
      inner_col_eq_mulVec_transpose] at h2
    exact le_antisymm h1 h2

/-- Under `projectionSplitRows A`, the CGLP optimal value `cglpMaxVal A B γ βBar` coincides with
the support function `supportVal` of `cglpProperCone (projectionSplitRows A)` at
`WithLp.toLp 2 (B *ᵥ βBar - γ)`. -/
theorem cglpMaxVal_eq_supportVal {n p : ℕ} {q : Type*} [Fintype q]
    (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin n) q ℝ) (γ : Fin n → ℝ) (βBar : q → ℝ) :
    cglpMaxVal A B γ βBar =
      supportVal (cglpProperCone (projectionSplitRows A)) (WithLp.toLp 2 (B *ᵥ βBar - γ)) := by
  rw [cglpMaxVal_def, supportVal_def]
  congr 1
  ext z
  simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ⟨WithLp.toLp 2 x, (projectionCone_equiv_cglpProperCone A x).mp hx, ?_⟩,
    fun ⟨y, hy, hz⟩ ↦ ⟨y.ofLp, (projectionCone_equiv_cglpProperCone A y.ofLp).mpr hy, ?_⟩⟩
  · rw [← hz, PiLp.inner_apply]
    simp [dotProduct]
  · rw [← hz, PiLp.inner_apply]
    simp [dotProduct]

end ConeBridge

/-! ### Support Function Dichotomy, Polar Cone Classification, and CHM -/

section PolarAndCHM

private lemma supportVal_eq_zero_iff_forall_le {n : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} :
    supportVal C c = 0 ↔ ∀ x ∈ C, inner ℝ c x ≤ 0 := by
  refine ⟨fun h0 x hx ↦ ?_, fun hle ↦ le_antisymm ?_ (zero_le_supportVal C c)⟩
  · have h := le_supportVal (C := C) (c := c) hx
    rw [h0] at h
    exact EReal.coe_nonpos.mp h
  · exact supportVal_le_iff.mpr fun x hx ↦ EReal.coe_nonpos.mpr (hle x hx)

/-- For any proper cone `C` in `EuclideanSpace ℝ (Fin n)`, the support function `supportVal C c`
takes only the values `0` or `⊤`. -/
theorem supportVal_eq_zero_or_top {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    supportVal C c = 0 ∨ supportVal C c = ⊤ := by
  by_cases hle : ∀ x ∈ C, inner ℝ c x ≤ 0
  · exact Or.inl (supportVal_eq_zero_iff_forall_le.mpr hle)
  · right
    push Not at hle
    rcases hle with ⟨x, hx, hpos⟩
    induction hval : supportVal C c using EReal.rec with
    | bot =>
      have h0 := zero_le_supportVal C c
      rw [hval] at h0
      exact absurd h0 (by simp)
    | coe M =>
      set d : ℝ := inner ℝ c x
      set t : ℝ := (|M| + 1) / d
      have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
      have htx : t • x ∈ C := Submodule.smul_mem C.toPointedCone (⟨t, ht⟩ : {r : ℝ // 0 ≤ r}) hx
      have hbound := le_supportVal (C := C) (c := c) htx
      rw [hval, EReal.coe_le_coe_iff, real_inner_smul_right] at hbound
      have htd : t * d = |M| + 1 := div_mul_cancel₀ (|M| + 1) hpos.ne'
      linarith [le_abs_self M]
    | top => rfl

/-- The support function `supportVal C c` of a proper cone `C` equals `0` if and only if `c` lies
in the polar cone `C.polar`. -/
theorem supportVal_eq_zero_iff_mem_polar {n : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} :
    supportVal C c = 0 ↔ c ∈ C.polar := by
  rw [supportVal_eq_zero_iff_forall_le, ProperCone.mem_polar_iff]
  exact forall₂_congr fun x _ ↦ by rw [real_inner_comm]

/-- Every objective vector `c ∈ ℝⁿ` belongs either to class-0 (`z*(c) = 0`) or to class-1
(`z*(c) = ⊤`). -/
theorem isClassZero_or_isClassOne {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    IsClassZero a c ∨ IsClassOne a c := by
  rw [isClassZero_iff, isClassOne_iff]
  exact supportVal_eq_zero_or_top (cglpProperCone a) c

/-- Objective vector `c` belongs to class-1 if and only if it does not belong to class-0. -/
theorem isClassOne_iff_not_isClassZero {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔ ¬ IsClassZero a c := by
  rw [isClassOne_iff, isClassZero_iff]
  rcases supportVal_eq_zero_or_top (cglpProperCone a) c with h0 | htop
  · rw [h0]; simp
  · rw [htop]; simp

/-- Objective vector `c` belongs to class-0 if and only if it does not belong to class-1. -/
theorem isClassZero_iff_not_isClassOne {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassZero a c ↔ ¬ IsClassOne a c := by
  rw [isClassOne_iff_not_isClassZero, not_not]

/-- Objective vector `c` belongs to class-1 if and only if `cglpProperCone a` contains a vector
forming a strictly positive inner product with `c`. -/
theorem isClassOne_iff_exists_pos_inner {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔ ∃ x ∈ cglpProperCone a, 0 < inner ℝ c x := by
  rw [isClassOne_iff_not_isClassZero, isClassZero_iff, supportVal_eq_zero_iff_forall_le]
  push Not
  rfl

/-- The binary CGLP indicator equals `1` if and only if `c` belongs to class-1. -/
theorem cglpIndicator_eq_one_iff_isClassOne {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    cglpIndicator a c = 1 ↔ IsClassOne a c := by
  rw [cglpIndicator_eq_one_iff, isClassOne_iff_not_isClassZero]

/-- An objective vector `c ∈ ℝⁿ` belongs to class-0 if and only if `c` belongs to the polar cone
`(cglpProperCone a).polar`. -/
theorem prop_polar {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassZero a c ↔ c ∈ (cglpProperCone a).polar := by
  rw [isClassZero_iff, supportVal_eq_zero_iff_mem_polar]

/-- An objective vector `c ∈ ℝⁿ` belongs to class-1 if and only if `c` lies outside the polar cone
`(cglpProperCone a).polar`. -/
theorem isClassOne_iff_notMem_polar {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔ c ∉ (cglpProperCone a).polar := by
  rw [isClassOne_iff_not_isClassZero, prop_polar]

/-- Extended vector `(1, x) ∈ ℝⁿ⁺¹` lifting `x ∈ ℝⁿ` by prepending homogenization coordinate `1`
for convex hull membership. -/
noncomputable def chmLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) x.ofLp)

lemma chmLift_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    chmLift x = WithLp.toLp 2 (Fin.cons (1 : ℝ) x.ofLp) := by rfl

@[simp, grind =]
lemma chmLift_ofLp_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (chmLift x).ofLp 0 = 1 := by
  simp [chmLift_def]

@[simp, grind =]
lemma chmLift_ofLp_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (chmLift x).ofLp i.succ = x.ofLp i := by
  simp [chmLift_def]

private lemma mem_convexHull_range_iff_exists_weights {k n : ℕ}
    {pts : Fin k → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)} :
    xBar ∈ convexHull ℝ (Set.range pts) ↔
      ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = xBar := by
  refine ⟨fun hx ↦ ?_, fun ⟨lam, hlam, hsum1, hcomb⟩ ↦ ?_⟩
  · let S : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = y}
    have hsub : Set.range pts ⊆ S := by
      rintro _ ⟨i₀, rfl⟩
      classical
      refine ⟨Pi.single i₀ 1, fun i ↦ ?_, ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      · simp
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hconv : Convex ℝ S := by
      rintro y₁ ⟨lam₁, hlam₁, hsum₁, rfl⟩ y₂ ⟨lam₂, hlam₂, hsum₂, rfl⟩ a b ha hb hab
      refine ⟨fun i ↦ a * lam₁ i + b * lam₂ i, fun i ↦ add_nonneg (mul_nonneg ha (hlam₁ i))
        (mul_nonneg hb (hlam₂ i)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rw [← hcomb]
    exact (convex_convexHull ℝ (Set.range pts)).sum_mem (fun i _ ↦ hlam i) hsum1
      fun i _ ↦ subset_convexHull ℝ (Set.range pts) (Set.mem_range_self i)

/-- A point `xBar ∈ ℝⁿ` belongs to the convex hull of `pts 0, ..., pts (k - 1)` if and only if its
lifted vector `chmLift xBar = (1, xBar)` belongs to the finitely generated cone spanned by
`chmLift (pts i) = (1, pts i)`. -/
theorem remark_chm {k n : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (xBar : EuclideanSpace ℝ (Fin n)) :
    xBar ∈ convexHull ℝ (Set.range pts) ↔
      chmLift xBar ∈ ProperCone.fgSpan (fun i ↦ chmLift (pts i)) := by
  rw [mem_convexHull_range_iff_exists_weights, ProperCone.mem_fgSpan_iff]
  refine ⟨fun ⟨lam, hlam, hsum1, hcomb⟩ ↦ ⟨lam, hlam, ?_⟩, fun ⟨lam, hlam, hlift⟩ ↦ ?_⟩
  · ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [hsum1]
    · have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hcomb
      simpa using hi
  · refine ⟨lam, hlam, ?_, ?_⟩
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v.ofLp 0) hlift
      simpa using h0
    · ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v.ofLp i.succ) hlift
      simpa using hi

/-- Convex hull membership `xBar ∈ convexHull ℝ (Set.range pts)` is equivalent to the support
function of the polar cone `(ProperCone.fgSpan (fun i ↦ chmLift (pts i))).polar` vanishing at
`chmLift xBar`. -/
theorem mem_convexHull_range_iff_supportVal_polar_eq_zero {k n : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (xBar : EuclideanSpace ℝ (Fin n)) :
    xBar ∈ convexHull ℝ (Set.range pts) ↔
      supportVal (ProperCone.fgSpan (fun i ↦ chmLift (pts i))).polar (chmLift xBar) = 0 := by
  rw [remark_chm, supportVal_eq_zero_iff_mem_polar, ProperCone.polar_polar]

end PolarAndCHM

/-! ### Class-0 Boundary Vicinity and Coordinate Perturbations -/

section ClassZeroVicinity

/-- The origin lies on the topological boundary of the polar cone `(cglpProperCone a).polar` if and
only if the primal cone `cglpProperCone a` is not reduced to `{0}`. -/
theorem zero_mem_frontier_polar_iff {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
        frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) ↔
      (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) ≠ {0} := by
  rw [frontier, (cglpProperCone a).polar.isClosed.closure_eq, Set.mem_sdiff]
  have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ (cglpProperCone a).polar :=
    (cglpProperCone a).polar.zero_mem
  refine ⟨fun ⟨_, hnotint⟩ hC0 ↦ hnotint ?_, fun hCne ↦ ⟨h0mem, fun hint ↦ ?_⟩⟩
  · have hpol : ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) = Set.univ := by
      ext y
      simp only [SetLike.mem_coe, ProperCone.mem_polar_iff, Set.mem_univ, iff_true]
      intro x hx
      have hx0 : x = 0 := by
        have : x ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))) := hC0 ▸ hx
        simpa using this
      rw [hx0, inner_zero_left]
    rw [hpol, interior_univ]
    exact Set.mem_univ 0
  · have hex : ∃ x₀ ∈ cglpProperCone a, x₀ ≠ 0 := by
      by_contra! hall
      apply hCne
      ext x
      simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨hall x, fun hx0 ↦ hx0 ▸ (cglpProperCone a).zero_mem⟩
    rcases hex with ⟨x₀, hx₀C, hx₀ne⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨r, hr, hball⟩
    have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀ne
    set t : ℝ := r / (2 * ‖x₀‖)
    have ht : 0 < t := div_pos hr (by positivity)
    have hy_ball : t • x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hhalf : r / (2 * ‖x₀‖) * ‖x₀‖ = r / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right r 2 hnorm.ne']
      linarith
    have hy_pol : t • x₀ ∈ (cglpProperCone a).polar := hball hy_ball
    have hle := ProperCone.mem_polar_iff.mp hy_pol x₀ hx₀C
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hgt : 0 < t * ‖x₀‖ ^ 2 := mul_pos ht (sq_pos_of_pos hnorm)
    linarith

private lemma normComb_mem_polar {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {w : Fin (m + n) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    normComb a w ∈ (cglpProperCone a).polar := by
  rw [normComb_eq_inv_norm_smul_sum]
  have hsum : ∑ i : Fin (m + n), w i • constraintVec a i ∈ (cglpProperCone a).polar := by
    rw [polar_cglpProperCone, ProperCone.mem_fgSpan_iff]
    exact ⟨w, hw, rfl⟩
  exact Submodule.smul_mem (cglpProperCone a).polar.toPointedCone
    (⟨_, inv_nonneg.mpr (norm_nonneg _)⟩ : {r : ℝ // 0 ≤ r}) hsum

/-- Any vector of the form `u + ε • normComb a w` with `u` on the boundary of the polar cone,
`ε > 0`, and nonnegative weights `w ≥ 0` belongs to class-0. -/
theorem isClassZero_of_frontier_add_normComb {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {u c : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hc : c = u + ε • normComb a w) :
    IsClassZero a c := by
  rw [prop_polar, hc]
  have hu_pol : u ∈ (cglpProperCone a).polar := by
    have hcl := hu.1
    rwa [(cglpProperCone a).polar.isClosed.closure_eq] at hcl
  have hd_pol : ε • normComb a w ∈ (cglpProperCone a).polar :=
    Submodule.smul_mem (cglpProperCone a).polar.toPointedCone
      (⟨ε, hε.le⟩ : {r : ℝ // 0 ≤ r}) (normComb_mem_polar hw)
  exact Submodule.add_mem (cglpProperCone a).polar.toPointedCone hu_pol hd_pol

/-- When the primal cone `cglpProperCone a` is nontrivial, `c ∈ ℝⁿ` belongs to class-0 if and only
if `c = u + ε • normComb a w` for some boundary point `u ∈ frontier (cglpProperCone a).polar`,
step length `ε > 0`, and nonnegative weight vector `w ≥ 0`. -/
theorem prop_class0_vicinity {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hC : (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) ≠ {0})
    (c : EuclideanSpace ℝ (Fin n)) :
    IsClassZero a c ↔
      ∃ u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))),
        ∃ ε > (0 : ℝ), ∃ w : Fin (m + n) → ℝ,
          (∀ i, 0 ≤ w i) ∧ c = u + ε • normComb a w := by
  refine ⟨fun hc ↦ ?_, fun ⟨u, hu, ε, hε, w, hw, hc⟩ ↦
    isClassZero_of_frontier_add_normComb hu hε hw hc⟩
  have h0fr : (0 : EuclideanSpace ℝ (Fin n)) ∈
      frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) :=
    (zero_mem_frontier_polar_iff a).mpr hC
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨0, h0fr, 1, zero_lt_one, 0, fun _ ↦ le_rfl, by simp⟩
  · have hc_fg : c ∈ ProperCone.fgSpan (constraintVec a) := by
      rw [← polar_cglpProperCone]
      exact prop_polar.mp hc
    rcases ProperCone.mem_fgSpan_iff.mp hc_fg with ⟨wBar, hwBar, hsum⟩
    have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    refine ⟨0, h0fr, ‖c‖, hnorm, wBar, hwBar, ?_⟩
    rw [zero_add, normComb_def, hsum, normVec_def, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]

/-- For `ε > 0`, perturbing `u` by `ε • normComb a w` moves `u` by Euclidean distance at most
`ε`. -/
theorem norm_add_smul_normComb_sub_le {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) (w : Fin (m + n) → ℝ) :
    ‖(u + ε • normComb a w) - u‖ ≤ ε := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε, normComb_def]
  exact mul_le_of_le_one_right hε.le (norm_normVec_le_one _)

/-- When `ε > 0` and `∑ i, w i • constraintVec a i ≠ 0`, perturbing `u` by `ε • normComb a w` moves
`u` by exact Euclidean distance `ε`. -/
theorem norm_add_smul_normComb_sub_eq {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∑ i : Fin (m + n), w i • constraintVec a i ≠ 0) :
    ‖(u + ε • normComb a w) - u‖ = ε := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε, normComb_def,
    norm_normVec_of_ne_zero hw, mul_one]

/-- Perturbing any constraint vector `constraintVec a i` by `εBar • normVec v` for `εBar > 0` and a
nonpositive direction `v ≤ 0` yields a class-0 objective vector. -/
theorem cor_class0 {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin (m + n))
    {εBar : ℝ} (hεBar : 0 < εBar)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ j : Fin n, v.ofLp j ≤ 0) :
    IsClassZero a (constraintVec a i + εBar • normVec v) := by
  rw [prop_polar, polar_cglpProperCone, ProperCone.mem_fgSpan_iff]
  classical
  let wNeg : Fin (m + n) → ℝ :=
    Fin.append (0 : Fin m → ℝ) (fun k : Fin n ↦ εBar * ‖v‖⁻¹ * (-v.ofLp k))
  refine ⟨Pi.single i 1 + wNeg, fun idx ↦ ?_, ?_⟩
  · simp only [Pi.add_apply]
    have h1 : 0 ≤ (Pi.single i (1 : ℝ) : Fin (m + n) → ℝ) idx := by
      by_cases hidx : idx = i
      · subst hidx; simp
      · simp [hidx]
    have h2 : 0 ≤ wNeg idx := by
      refine Fin.addCases (fun _ ↦ ?_) (fun k ↦ ?_) idx
      · simp [wNeg]
      · simp only [wNeg, Fin.append_right]
        exact mul_nonneg (mul_nonneg hεBar.le (inv_nonneg.mpr (norm_nonneg v)))
          (neg_nonneg.mpr (hv k))
    exact add_nonneg h1 h2
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hsingle : ∑ idx : Fin (m + n),
        (Pi.single i (1 : ℝ) : Fin (m + n) → ℝ) idx • constraintVec a idx = constraintVec a i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro idx _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hsingle]
    congr 1
    rw [Fin.sum_univ_add]
    have hleft : ∑ j : Fin m, wNeg (Fin.castAdd n j) • constraintVec a (Fin.castAdd n j) = 0 := by
      simp [wNeg]
    rw [hleft, zero_add, normVec_def, smul_smul]
    ext k
    simp only [wNeg, Fin.append_right, constraintVec_natAdd, smul_neg,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.ofLp_neg, Pi.neg_apply, PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [mul_assoc]
    · intro j _ hjk; simp [hjk.symm]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

end ClassZeroVicinity

end Papers.arxiv_2310_19920

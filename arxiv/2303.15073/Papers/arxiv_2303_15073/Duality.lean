module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.FacesAndVertices
public import Papers.arxiv_2303_15073.DualityFarkas

/-!
# Duality, Complementary Slackness, and Rank-One Vertex Optimality for RLT Relaxations

This module formalizes the linear programming dual `(RLT-D)` of the Reformulation-Linearization
Technique `(RLT)` relaxation of a nonconvex quadratic program `(QP)`, proves weak and strong
duality via affine Farkas duality, establishes primal-dual complementary slackness optimality
conditions, and derives active/inactive block optimality and uniqueness characterizations for
rank-one lifted vertices `(v, v vᵀ)`.

## Main declarations

- `Papers.arxiv_2303_15073.IsRLTDualFeasible`, `Papers.arxiv_2303_15073.rltDualObj`,
  `Papers.arxiv_2303_15073.rltDualOptVal`: dual feasibility, objective, and optimal value of
  `(RLT-D)`.
- `Papers.arxiv_2303_15073.rltObj_sub_rltDualObj_eq`,
  `Papers.arxiv_2303_15073.rltDualObj_le_rltObj`,
  `Papers.arxiv_2303_15073.rltDualOptVal_le_rltOptVal`,
  `Papers.arxiv_2303_15073.exists_isRLTDualFeasible_le_of_forall_le`,
  `Papers.arxiv_2303_15073.rltOptVal_eq_rltDualOptVal`: gap identity, weak duality, Farkas
  certificate, and strong duality.
- `Papers.arxiv_2303_15073.rltDualResidualMat`,
  `Papers.arxiv_2303_15073.isMinOn_rltFeasible_iff_exists_dual`,
  `Papers.arxiv_2303_15073.rltDualObj_eq_rltObj_of_complSlack`,
  `Papers.arxiv_2303_15073.rltDualObj_le_of_complSlack`,
  `Papers.arxiv_2303_15073.rltDualOptVal_eq_of_complSlack`: residual matrix and complementary
  slackness.
- `Papers.arxiv_2303_15073.eq_zero_of_extremePoint_active_quad_eq_zero`: full-column-rank
  vanishing principle on `Matrix.SymmFrobenius n` at extreme points of `qpFeasible`.
- `Papers.arxiv_2303_15073.isMinOn_symmOuter_rltFeasible_iff_of_mem`,
  `Papers.arxiv_2303_15073.isMinOn_symmOuter_rltFeasible_iff`,
  `Papers.arxiv_2303_15073.eq_symmOuter_of_isMinOn_of_pos`,
  `Papers.arxiv_2303_15073.isMinOn_symmOuter_fromCols_iff`,
  `Papers.arxiv_2303_15073.eq_symmOuter_fromCols_of_isMinOn_of_pos`: rank-one vertex optimality
  and uniqueness in general and 2-block forms.

## Source correspondence

Formalizes the first part of Section 4 of `arXiv:2303.15073` (with Proposition
4.2 formalized in `Papers.arxiv_2303_15073.MidpointOptimality`):
- `(RLT-D)`: `IsRLTDualFeasible`, `rltDualObj`, `rltDualOptVal`, `rltObj_sub_rltDualObj_eq`,
  `rltDualObj_le_rltObj`, `rltDualOptVal_le_rltOptVal`,
  `exists_isRLTDualFeasible_le_of_forall_le`, `rltOptVal_eq_rltDualOptVal`.
- Lemma 4.1 (`\label{opt_cond}`, `\eqref{opt_form}`, `\eqref{opt_c}`, `\eqref{opt_Q}`,
  `\eqref{opt_cs1}`, `\eqref{opt_cs2}`): `rltDualResidualMat`,
  `isMinOn_rltFeasible_iff_exists_dual`, `rltDualObj_eq_rltObj_of_complSlack`,
  `rltDualObj_le_of_complSlack`, `rltDualOptVal_eq_of_complSlack`.
- Proposition 4.1 (`\label{type1vertices}`, `\eqref{defuStype1}`):
  `eq_zero_of_extremePoint_active_quad_eq_zero`,
  `isMinOn_symmOuter_rltFeasible_iff_of_mem`, `isMinOn_symmOuter_rltFeasible_iff`,
  `eq_symmOuter_of_isMinOn_of_pos`, `isMinOn_symmOuter_fromCols_iff`,
  `eq_symmOuter_fromCols_of_isMinOn_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Algebraic and polyhedral helpers -/

section Helpers

private lemma dotProduct_eq_zero_iff_of_nonneg {m : Type*} [Fintype m] {u r : m → ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r) : u ⬝ᵥ r = 0 ↔ ∀ i, 0 < r i → u i = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hu i) (hr i))]
  refine ⟨fun h i hri ↦ (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_right hri.ne',
    fun h i _ ↦ ?_⟩
  rcases eq_or_lt_of_le (hr i) with hri | hri
  · have hri0 : r i = 0 := hri.symm; rw [hri0, mul_zero]
  · rw [h i hri, zero_mul]

private lemma double_sum_mul_eq_zero_iff_of_nonneg {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    (∑ i : m, ∑ j : m, A i j * B i j) = 0 ↔ ∀ i j, 0 < B i j → A i j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB i j))]
  refine ⟨fun h i j hBij ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hsum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun k _ ↦ mul_nonneg (hA i k) (hB i k))
    have hi := hsum.mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hi).resolve_right hBij.ne'
  · rcases eq_or_lt_of_le (hB i j) with hBij | hBij
    · have hBij0 : B i j = 0 := hBij.symm; rw [hBij0, mul_zero]
    · rw [h i j hBij, zero_mul]

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (u : m → ℝ) (x : n → ℝ) : (A *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (Aᵀ *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At an extreme point `v` of `qpFeasible G g H h`, the columns of `H` together with the active
columns of `G` at `v` span `ℝ^n`; consequently, any symmetric matrix `W : Matrix.SymmFrobenius n`
satisfying `Hᵀ * W.toMatrix = 0` and `(Gᵀ * W.toMatrix * G) i j = 0` on
`activeIneq G g v × activeIneq G g v` is zero. -/
theorem eq_zero_of_extremePoint_active_quad_eq_zero
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : n → ℝ} (hv : v ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    {W : Matrix.SymmFrobenius n} (hHW : Hᵀ * W.toMatrix = 0)
    (hGW : ∀ i ∈ activeIneq G g v, ∀ j ∈ activeIneq G g v, (Gᵀ * W.toMatrix * G) i j = 0) :
    W = 0 := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite p
  let Act := {i : m // i ∈ activeIneq G g v}
  let Idx := Act ⊕ p
  let A : Matrix n Idx ℝ := Matrix.of fun a idx ↦
    match idx with | Sum.inl i => G a i.1 | Sum.inr k => H a k
  have hker : ∀ d : n → ℝ, Aᵀ *ᵥ d = 0 → d = 0 := fun d hd ↦
    (mem_extremePoints_qpFeasible_iff.mp hv).2 d
      (fun i hi ↦ by
        have hi' : i ∈ activeIneq G g v := mem_activeIneq_iff.mpr hi
        simpa [A, Matrix.mulVec, dotProduct] using congrFun hd (Sum.inl ⟨i, hi'⟩))
      (by ext k; simpa [A, Matrix.mulVec, dotProduct] using congrFun hd (Sum.inr k))
  have hsurj : ∀ y : n → ℝ, ∃ u : Idx → ℝ, A *ᵥ u = y := fun y ↦ by
    let B : Matrix (Idx ⊕ Idx) n ℝ := Matrix.fromRows Aᵀ (-Aᵀ)
    have hhom : ∀ d : n → ℝ, B *ᵥ d ≤ 0 → y ⬝ᵥ d ≤ 0 := fun d hd ↦ by
      have hd0 : Aᵀ *ᵥ d = 0 := by
        ext idx
        have h1 : (B *ᵥ d) (Sum.inl idx) ≤ 0 := hd (Sum.inl idx)
        have h2 : (B *ᵥ d) (Sum.inr idx) ≤ 0 := hd (Sum.inr idx)
        simp only [B, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr,
          Matrix.neg_mulVec, Pi.neg_apply] at h1 h2
        exact le_antisymm h1 (neg_nonpos.mp h2)
      rw [hker d hd0, dotProduct_zero]
    obtain ⟨ξ, _, hBξ⟩ := (B.farkas_homogeneous y).mpr hhom
    refine ⟨fun idx ↦ ξ (Sum.inl idx) - ξ (Sum.inr idx), ?_⟩
    ext a; have ha := congrFun hBξ a
    have hBT : Bᵀ = Matrix.fromCols A (-A) := by simp [B, Matrix.transpose_fromRows]
    rw [hBT, Matrix.fromCols_mulVec] at ha
    simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply] at ha
    have hsub : (A *ᵥ fun idx ↦ ξ (Sum.inl idx) - ξ (Sum.inr idx)) a =
        (A *ᵥ (ξ ∘ Sum.inl)) a - (A *ᵥ (ξ ∘ Sum.inr)) a := by
      change (A *ᵥ ((ξ ∘ Sum.inl) - (ξ ∘ Sum.inr))) a = _; rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith
  have hAWA : Aᵀ * W.toMatrix * A = 0 := by
    ext idx₁ idx₂
    have hentry (k : p) (idx : Idx) : (Aᵀ * W.toMatrix * A) (Sum.inr k) idx = 0 := by
      have hk (b : n) : (∑ a : n, H a k * W.toMatrix a b) = 0 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hHW k) b
      have h1 : (Aᵀ * W.toMatrix * A) (Sum.inr k) idx =
          ∑ b : n, (∑ a : n, H a k * W.toMatrix a b) * A b idx := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1]; simp [hk]
    rcases idx₁ with i | k
    · rcases idx₂ with j | k
      · simpa [A, Matrix.mul_apply, Matrix.transpose_apply] using hGW i.1 i.2 j.1 j.2
      · have hsymm : (Aᵀ * W.toMatrix * A) (Sum.inl i) (Sum.inr k) =
            (Aᵀ * W.toMatrix * A) (Sum.inr k) (Sum.inl i) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [W.toMatrix_apply_comm a b]; ring
        rw [hsymm, hentry k (Sum.inl i)]; rfl
    · rw [hentry k idx₂]; rfl
  ext a b; obtain ⟨u₁, hu₁⟩ := hsurj (Pi.single a 1); obtain ⟨u₂, hu₂⟩ := hsurj (Pi.single b 1)
  have hquad : (A *ᵥ u₁) ⬝ᵥ (W.toMatrix *ᵥ (A *ᵥ u₂)) = u₁ ⬝ᵥ ((Aᵀ * W.toMatrix * A) *ᵥ u₂) := by
    rw [mulVec_dotProduct_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsingle : (Pi.single a (1 : ℝ)) ⬝ᵥ (W.toMatrix *ᵥ Pi.single b (1 : ℝ)) =
      W.toMatrix a b := by
    simp [Matrix.mulVec_single]
  rw [← hsingle, ← hu₁, ← hu₂, hquad, hAWA, Matrix.zero_mulVec, dotProduct_zero, map_zero,
    Matrix.zero_apply]

end Helpers

/-! ### Dual problem `(RLT-D)`, duality gap, weak duality, and strong duality -/

section DualProblem
variable {n m p : Type*} [Fintype m] [Fintype p]

/-- Feasibility predicate for a dual tuple `(u, w, R, S)` of `(RLT-D)`:
`0 ≤ u`, `S` is entrywise nonnegative, `-G u + H w - Rᵀ h - G S g = c`, and
`Rᵀ Hᵀ + H R + G S Gᵀ = Q`. -/
def IsRLTDualFeasible (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ)
    (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m) : Prop :=
  0 ≤ u ∧ (∀ i j, 0 ≤ S.toMatrix i j) ∧
    -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g) = c ∧
    Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix

lemma isRLTDualFeasible_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ)
    (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m) :
    IsRLTDualFeasible Q c G g H h u w R S =
      (0 ≤ u ∧ (∀ i j, 0 ≤ S.toMatrix i j) ∧
        -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g) = c ∧
        Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix) := rfl

@[simp, grind =] lemma isRLTDualFeasible_iff {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m} :
    IsRLTDualFeasible Q c G g H h u w R S ↔
      0 ≤ u ∧ (∀ i j, 0 ≤ S.toMatrix i j) ∧
        -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g) = c ∧
        Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix := Iff.rfl

/-- Dual objective function `-uᵀ g + wᵀ h - (1/2) gᵀ S g` of `(RLT-D)`. -/
noncomputable def rltDualObj (g : m → ℝ) (h : p → ℝ)
    (u : m → ℝ) (w : p → ℝ) (S : Matrix.SymmFrobenius m) : ℝ :=
  -(u ⬝ᵥ g) + w ⬝ᵥ h - (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g))

lemma rltDualObj_def (g : m → ℝ) (h : p → ℝ)
    (u : m → ℝ) (w : p → ℝ) (S : Matrix.SymmFrobenius m) :
    rltDualObj g h u w S = -(u ⬝ᵥ g) + w ⬝ᵥ h - (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g)) := rfl

@[simp, grind =] lemma rltDualObj_zero (g : m → ℝ) (h : p → ℝ) :
    rltDualObj g h 0 0 0 = 0 := by simp [rltDualObj_def]

/-- Extended-real optimal value of the dual linear program `(RLT-D)`, equal to `⊥` if `(RLT-D)` is
infeasible and `⊤` if unbounded above. -/
noncomputable def rltDualOptVal (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) : EReal :=
  sSup {val : EReal | ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
    IsRLTDualFeasible Q c G g H h u w R S ∧ val = (rltDualObj g h u w S : EReal)}

lemma rltDualOptVal_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltDualOptVal Q c G g H h =
      sSup {val : EReal | ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ)
        (S : Matrix.SymmFrobenius m),
        IsRLTDualFeasible Q c G g H h u w R S ∧ val = (rltDualObj g h u w S : EReal)} := rfl

/-- Every dual-feasible tuple `(u, w, R, S)` gives a lower bound on `rltDualOptVal`. -/
theorem le_rltDualOptVal_of_isRLTDualFeasible {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S) :
    (rltDualObj g h u w S : EReal) ≤ rltDualOptVal Q c G g H h := by
  rw [rltDualOptVal_def]; exact le_sSup ⟨u, w, R, S, hd, rfl⟩

/-- `rltDualOptVal` equals `⊥` if and only if `(RLT-D)` has no dual-feasible solution. -/
theorem rltDualOptVal_eq_bot_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltDualOptVal Q c G g H h = ⊥ ↔
      ¬ ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
          IsRLTDualFeasible Q c G g H h u w R S := by
  rw [rltDualOptVal_def]; constructor
  · rintro hbot ⟨u, w, R, S, hd⟩
    exact (EReal.bot_lt_coe (rltDualObj g h u w S)).not_ge (hbot ▸ le_sSup ⟨u, w, R, S, hd, rfl⟩)
  · intro hno
    have hempty : {val : EReal | ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ)
        (S : Matrix.SymmFrobenius m),
          IsRLTDualFeasible Q c G g H h u w R S ∧ val = (rltDualObj g h u w S : EReal)} = ∅ := by
      ext val; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, w, R, S, hd, _⟩; exact hno ⟨u, w, R, S, hd⟩
    rw [hempty, sSup_empty]

end DualProblem

section StrongDuality
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Exact primal-dual algebraic gap identity: for any `(x, X) ∈ rltFeasible G g H h` and any
tuple `(u, w, R, S)` satisfying the linear dual equality constraints for `(Q, c)` (without
requiring sign conditions on `u` or `S`), the objective difference
`rltObj Q c (x, X) - rltDualObj g h u w S` equals
`u ⬝ᵥ (g - Gᵀ *ᵥ x) + (1/2) ∑ i, ∑ j, S i j * rltQuadMat G g x X i j`. -/
theorem rltObj_sub_rltDualObj_eq
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hz : (x, X) ∈ rltFeasible G g H h)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hc : -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g) = c)
    (hQ : Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix) :
    rltObj Q c (x, X) - rltDualObj g h u w S =
      u ⬝ᵥ (g - Gᵀ *ᵥ x) +
        (1 / 2 : ℝ) * ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g x X i j := by
  obtain ⟨_, hHx, hHX, _⟩ := mem_rltFeasible_iff.mp hz
  rw [rltObj_def, rltDualObj_def, Matrix.SymmFrobenius.inner_eq_trace_mul, ← hQ, ← hc]
  have hXH : X.toMatrix * H = Matrix.vecMulVec x h := by
    have htr := congrArg Matrix.transpose hHX
    rw [Matrix.transpose_mul, X.transpose_toMatrix, Matrix.transpose_transpose] at htr
    rw [htr]; ext a k; simp [Matrix.vecMulVec_apply, mul_comm]
  have htr_R1 : ((Rᵀ * Hᵀ) * X.toMatrix).trace = (Rᵀ *ᵥ h) ⬝ᵥ x := by
    rw [Matrix.mul_assoc, hHX]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have htr_R2 : ((H * R) * X.toMatrix).trace = (Rᵀ *ᵥ h) ⬝ᵥ x := by
    rw [Matrix.trace_mul_cycle H R X.toMatrix, hXH]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have htr_GSG : ((G * S.toMatrix * Gᵀ) * X.toMatrix).trace =
      ∑ i : m, ∑ j : m, S.toMatrix i j * (Gᵀ * X.toMatrix * G) i j := by
    have hcyc : ((G * S.toMatrix * Gᵀ) * X.toMatrix).trace =
        (S.toMatrix * (Gᵀ * X.toMatrix * G)).trace := by
      rw [Matrix.mul_assoc G S.toMatrix Gᵀ,
        Matrix.trace_mul_cycle G (S.toMatrix * Gᵀ) X.toMatrix,
        Matrix.trace_mul_comm (X.toMatrix * G) (S.toMatrix * Gᵀ),
        Matrix.mul_assoc S.toMatrix Gᵀ (X.toMatrix * G), ← Matrix.mul_assoc Gᵀ X.toMatrix G]
    rw [hcyc]
    have hcomm (i j : m) : (Gᵀ * X.toMatrix * G) j i = (Gᵀ * X.toMatrix * G) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [X.toMatrix_apply_comm a b]; ring
    simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcomm i j]
  have htr_sum : ((Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ) * X.toMatrix).trace =
      2 * ((Rᵀ *ᵥ h) ⬝ᵥ x) + ∑ i : m, ∑ j : m, S.toMatrix i j * (Gᵀ * X.toMatrix * G) i j := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      htr_R1, htr_R2, htr_GSG]; ring
  have hGu : (-G *ᵥ u) ⬝ᵥ x = -(u ⬝ᵥ (Gᵀ *ᵥ x)) := by
    rw [Matrix.neg_mulVec, neg_dotProduct, mulVec_dotProduct_eq]
  have hHw : (H *ᵥ w) ⬝ᵥ x = w ⬝ᵥ h := by rw [mulVec_dotProduct_eq, hHx]
  have hGSg : (G *ᵥ (S.toMatrix *ᵥ g)) ⬝ᵥ x =
      (1 / 2 : ℝ) * ∑ i : m, ∑ j : m,
        S.toMatrix i j * ((Gᵀ *ᵥ x) i * g j + g i * (Gᵀ *ᵥ x) j) := by
    have hbase : (G *ᵥ (S.toMatrix *ᵥ g)) ⬝ᵥ x =
        ∑ i : m, ∑ j : m, S.toMatrix i j * ((Gᵀ *ᵥ x) i * g j) := by
      rw [mulVec_dotProduct_eq, dotProduct_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : (∑ i : m, ∑ j : m, S.toMatrix i j * (g i * (Gᵀ *ᵥ x) j)) =
        ∑ i : m, ∑ j : m, S.toMatrix i j * ((Gᵀ *ᵥ x) i * g j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [S.toMatrix_apply_comm j i]; ring
    have hadd : (∑ i : m, ∑ j : m, S.toMatrix i j * ((Gᵀ *ᵥ x) i * g j + g i * (Gᵀ *ᵥ x) j)) =
        (∑ i : m, ∑ j : m, S.toMatrix i j * ((Gᵀ *ᵥ x) i * g j)) +
          (∑ i : m, ∑ j : m, S.toMatrix i j * (g i * (Gᵀ *ᵥ x) j)) := by
      simp only [← Finset.sum_add_distrib, mul_add]
    rw [hbase, hadd, hswap]; ring
  have hgSg : g ⬝ᵥ (S.toMatrix *ᵥ g) = ∑ i : m, ∑ j : m, S.toMatrix i j * (g i * g j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcd : (-G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g)) ⬝ᵥ x =
      -(u ⬝ᵥ (Gᵀ *ᵥ x)) + w ⬝ᵥ h - (Rᵀ *ᵥ h) ⬝ᵥ x - (G *ᵥ (S.toMatrix *ᵥ g)) ⬝ᵥ x := by
    simp only [sub_dotProduct, add_dotProduct, hGu, hHw]
  have hquad_sum : (∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g x X i j) =
      (∑ i : m, ∑ j : m, S.toMatrix i j * (Gᵀ * X.toMatrix * G) i j) -
        (∑ i : m, ∑ j : m, S.toMatrix i j * ((Gᵀ *ᵥ x) i * g j + g i * (Gᵀ *ᵥ x) j)) +
        (∑ i : m, ∑ j : m, S.toMatrix i j * (g i * g j)) := by
    simp only [rltQuadMat_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change (1 / 2 : ℝ) * ((Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ) * X.toMatrix).trace +
      (-G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g)) ⬝ᵥ x -
      (-(u ⬝ᵥ g) + w ⬝ᵥ h - (1 / 2 : ℝ) * (g ⬝ᵥ (S.toMatrix *ᵥ g))) = _
  rw [htr_sum, hcd, hGSg, hgSg, dotProduct_sub, hquad_sum]; ring

/-- Weak duality for `(RLT)` and `(RLT-D)`: every dual-feasible objective value lower-bounds every
primal-feasible objective value. -/
theorem rltDualObj_le_rltObj {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {z : (n → ℝ) × Matrix.SymmFrobenius n} (hz : z ∈ rltFeasible G g H h)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S) :
    rltDualObj g h u w S ≤ rltObj Q c z := by
  obtain ⟨hGx, _, _, hQmat⟩ := mem_rltFeasible_iff.mp hz
  obtain ⟨hu, hS, hc, hQ⟩ := isRLTDualFeasible_iff.mp hd
  have hgap := rltObj_sub_rltDualObj_eq (x := z.1) (X := z.2) hz hc hQ
  have hu_nonneg : 0 ≤ u ⬝ᵥ (g - Gᵀ *ᵥ z.1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (sub_nonneg.mpr (hGx i))
  have hS_nonneg : 0 ≤ ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g z.1 z.2 i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS i j) (hQmat i j)
  linarith

/-- Extended-real weak duality `rltDualOptVal ≤ rltOptVal`. -/
theorem rltDualOptVal_le_rltOptVal (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    rltDualOptVal Q c G g H h ≤ rltOptVal Q c G g H h := by
  rw [rltDualOptVal_def]; refine sSup_le ?_; rintro _ ⟨u, w, R, S, hd, rfl⟩
  exact le_rltOptVal_iff.mpr fun z hz ↦ rltDualObj_le_rltObj hz hd

/-- Lower-bound Farkas certificate for `(RLT)`: if `qpFeasible G g H h` is nonempty and every
RLT-feasible point has objective value at least `δ : ℝ`, then there exists a dual-feasible tuple
`(u, w, R, S)` of `(RLT-D)` with dual objective value at least `δ`. -/
theorem exists_isRLTDualFeasible_le_of_forall_le {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) {δ : ℝ}
    (hδ : ∀ z ∈ rltFeasible G g H h, δ ≤ rltObj Q c z) :
    ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
      IsRLTDualFeasible Q c G g H h u w R S ∧ δ ≤ rltDualObj g h u w S := by
  obtain ⟨u, w, R, S, hu, hS, hc, hQ, hle⟩ := farkas_dual_of_rlt_lower_bound hne hδ
  exact ⟨u, w, R, S, isRLTDualFeasible_iff.mpr ⟨hu, hS, hc, hQ⟩, by rwa [rltDualObj_def]⟩

/-- Strong linear programming duality between `(RLT)` and `(RLT-D)` whenever `qpFeasible G g H h`
is nonempty: `rltOptVal Q c G g H h = rltDualOptVal Q c G g H h`. -/
theorem rltOptVal_eq_rltDualOptVal {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) :
    rltOptVal Q c G g H h = rltDualOptVal Q c G g H h := by
  refine le_antisymm ?_ (rltDualOptVal_le_rltOptVal Q c G g H h)
  cases hval : rltOptVal Q c G g H h with
  | bot => exact bot_le
  | coe δ =>
    obtain ⟨u, w, R, S, hd, hle⟩ :=
      exists_isRLTDualFeasible_le_of_forall_le hne (le_rltOptVal_iff.mp hval.symm.le)
    exact (EReal.coe_le_coe_iff.mpr hle).trans (le_rltDualOptVal_of_isRLTDualFeasible hd)
  | top =>
    have hempty := (rltOptVal_eq_top_iff Q c G g H h).mp hval
    obtain ⟨z, hz⟩ := (nonempty_rltFeasible_iff G g H h).mpr hne
    rw [hempty] at hz; exact False.elim hz

end StrongDuality

/-! ### Complementary slackness optimality conditions -/

section OptimalityConditions

/-- Symmetric `m × m` residual matrix `Gᵀ X G + r gᵀ + g rᵀ - g gᵀ` bundled in
`Matrix.SymmFrobenius m`. -/
def rltDualResidualMat {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (X : Matrix.SymmFrobenius n) (r : m → ℝ) :
    Matrix.SymmFrobenius m :=
  Matrix.SymmFrobenius.ofIsSymm
    (Gᵀ * X.toMatrix * G + Matrix.vecMulVec r g + Matrix.vecMulVec g r -
      Matrix.vecMulVec g g) <| by
    have hGX : (Gᵀ * X.toMatrix * G).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        X.transpose_toMatrix, Matrix.mul_assoc]
    ext i j
    have h1 : (Gᵀ * X.toMatrix * G) j i = (Gᵀ * X.toMatrix * G) i j :=
      congrFun (congrFun hGX i) j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      h1]; ring

lemma rltDualResidualMat_def {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (X : Matrix.SymmFrobenius n) (r : m → ℝ) :
    (rltDualResidualMat G g X r).toMatrix =
      Gᵀ * X.toMatrix * G + Matrix.vecMulVec r g + Matrix.vecMulVec g r -
        Matrix.vecMulVec g g := rfl

@[simp, grind =] lemma toMatrix_rltDualResidualMat_apply {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (X : Matrix.SymmFrobenius n) (r : m → ℝ) (i j : m) :
    (rltDualResidualMat G g X r).toMatrix i j =
      (Gᵀ * X.toMatrix * G) i j + r i * g j + g i * r j - g i * g j := rfl

/-- Evaluating `rltDualResidualMat G g X r` at the primal slack `r = g - Gᵀ *ᵥ x` recovers
`rltQuadMat G g x X`. -/
theorem toMatrix_rltDualResidualMat_sub {n m : Type*} [Fintype n]
    (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) (X : Matrix.SymmFrobenius n) :
    (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)).toMatrix = rltQuadMat G g x X :=
  (rltQuadMat_eq_residual G g x X).symm

/-- Frobenius inner product of `S` against `rltDualResidualMat G g X (g - Gᵀ *ᵥ x)` equals
`∑ i, ∑ j, S i j * rltQuadMat G g x X i j`. -/
theorem inner_rltDualResidualMat_sub {n m : Type*} [Fintype n] [Fintype m]
    (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) (X : Matrix.SymmFrobenius n)
    (S : Matrix.SymmFrobenius m) :
    inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) =
      ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g x X i j := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, toMatrix_rltDualResidualMat_sub]

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Zero-duality-gap certificate from complementary slackness: if `(x, X)` is RLT-feasible and
`(u, w, R, S)` is dual-feasible with `u ⬝ᵥ (g - Gᵀ *ᵥ x) = 0` and
`inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) = 0`, then
`rltDualObj g h u w S = rltObj Q c (x, X)`. -/
theorem rltDualObj_eq_rltObj_of_complSlack {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hz : (x, X) ∈ rltFeasible G g H h)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S) (hu : u ⬝ᵥ (g - Gᵀ *ᵥ x) = 0)
    (hS : inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) = 0) :
    rltDualObj g h u w S = rltObj Q c (x, X) := by
  obtain ⟨_, _, hc, hQ⟩ := isRLTDualFeasible_iff.mp hd
  have hgap := rltObj_sub_rltDualObj_eq hz hc hQ
  rw [← inner_rltDualResidualMat_sub, hu, hS] at hgap; linarith

/-- Any dual-feasible witness `(u, w, R, S)` satisfying complementary slackness with an
RLT-feasible point `(x, X)` maximizes `rltDualObj` over all dual-feasible tuples. -/
theorem rltDualObj_le_of_complSlack {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hz : (x, X) ∈ rltFeasible G g H h)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S) (hu : u ⬝ᵥ (g - Gᵀ *ᵥ x) = 0)
    (hS : inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) = 0)
    {u' : m → ℝ} {w' : p → ℝ} {R' : Matrix p n ℝ} {S' : Matrix.SymmFrobenius m}
    (hd' : IsRLTDualFeasible Q c G g H h u' w' R' S') :
    rltDualObj g h u' w' S' ≤ rltDualObj g h u w S := by
  rw [rltDualObj_eq_rltObj_of_complSlack hz hd hu hS]; exact rltDualObj_le_rltObj hz hd'

/-- Any dual-feasible witness `(u, w, R, S)` satisfying complementary slackness with an
RLT-feasible point `(x, X)` attains `rltDualOptVal`. -/
theorem rltDualOptVal_eq_of_complSlack {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hz : (x, X) ∈ rltFeasible G g H h)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S) (hu : u ⬝ᵥ (g - Gᵀ *ᵥ x) = 0)
    (hS : inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) = 0) :
    (rltDualObj g h u w S : EReal) = rltDualOptVal Q c G g H h := by
  refine le_antisymm (le_rltDualOptVal_of_isRLTDualFeasible hd) ?_
  rw [rltDualOptVal_def]; refine sSup_le ?_; rintro _ ⟨u', w', R', S', hd', rfl⟩
  exact EReal.coe_le_coe_iff.mpr (rltDualObj_le_of_complSlack hz hd hu hS hd')

/-- Necessary and sufficient primal-dual optimality conditions for `(RLT)`: an RLT-feasible point
`(x, X)` minimizes `rltObj Q c` over `rltFeasible G g H h` if and only if there exists a
dual-feasible tuple `(u, w, R, S)` of `(RLT-D)` satisfying `u ⬝ᵥ (g - Gᵀ *ᵥ x) = 0` and
`inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) = 0`. -/
theorem isMinOn_rltFeasible_iff_exists_dual {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} {X : Matrix.SymmFrobenius n} (hz : (x, X) ∈ rltFeasible G g H h) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h) (x, X) ↔
      ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
        IsRLTDualFeasible Q c G g H h u w R S ∧ u ⬝ᵥ (g - Gᵀ *ᵥ x) = 0 ∧
          inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) = 0 := by
  constructor
  · intro hmin
    have hne : (qpFeasible G g H h).Nonempty := ⟨x, fst_mem_qpFeasible_of_mem_rltFeasible hz⟩
    obtain ⟨u, w, R, S, hd, hle⟩ :=
      exists_isRLTDualFeasible_le_of_forall_le hne (fun z hzf ↦ hmin hzf)
    obtain ⟨hGx, _, _, hQmat⟩ := mem_rltFeasible_iff.mp hz
    obtain ⟨hu, hS, hc, hQ⟩ := isRLTDualFeasible_iff.mp hd
    have hgap := rltObj_sub_rltDualObj_eq hz hc hQ
    rw [← inner_rltDualResidualMat_sub] at hgap
    have hu_nn : 0 ≤ u ⬝ᵥ (g - Gᵀ *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (sub_nonneg.mpr (hGx i))
    have hS_nn : 0 ≤ inner ℝ S (rltDualResidualMat G g X (g - Gᵀ *ᵥ x)) := by
      rw [inner_rltDualResidualMat_sub]
      exact Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS i j) (hQmat i j)
    refine ⟨u, w, R, S, hd, ?_, ?_⟩ <;> linarith
  · rintro ⟨u, w, R, S, hd, hu, hS⟩ z hzf
    change rltObj Q c (x, X) ≤ rltObj Q c z
    rw [← rltDualObj_eq_rltObj_of_complSlack hz hd hu hS]; exact rltDualObj_le_rltObj hzf hd

end OptimalityConditions

/-! ### Optimality and uniqueness at rank-one lifted vertices -/

section Type1Vertices

section General
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- For any QP-feasible point `v ∈ qpFeasible G g H h`, its rank-one lift `(v, symmOuter v)`
minimizes `rltObj Q c` on `rltFeasible G g H h` if and only if `(RLT-D)` admits a dual-feasible
solution `(u, w, R, S)` whose `u`-entries vanish on inequalities strictly inactive at `v` and whose
`S`-entries vanish when both indices are strictly inactive at `v`. -/
theorem isMinOn_symmOuter_rltFeasible_iff_of_mem {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : n → ℝ} (hv : v ∈ qpFeasible G g H h) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v) ↔
      ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
        IsRLTDualFeasible Q c G g H h u w R S ∧
          (∀ i, (Gᵀ *ᵥ v) i < g i → u i = 0) ∧
          (∀ i j, (Gᵀ *ᵥ v) i < g i → (Gᵀ *ᵥ v) j < g j → S.toMatrix i j = 0) := by
  rw [isMinOn_rltFeasible_iff_exists_dual (symmOuter_mem_rltFeasible hv)]
  refine exists_congr fun u ↦ exists_congr fun w ↦
    exists_congr fun R ↦ exists_congr fun S ↦ and_congr_right fun hd ↦ ?_
  obtain ⟨hu_nn, hS_nn, _, _⟩ := isRLTDualFeasible_iff.mp hd
  have hr_nn : 0 ≤ g - Gᵀ *ᵥ v := fun i ↦ sub_nonneg.mpr ((mem_qpFeasible_iff.mp hv).1 i)
  have hu_iff : u ⬝ᵥ (g - Gᵀ *ᵥ v) = 0 ↔ ∀ i, (Gᵀ *ᵥ v) i < g i → u i = 0 := by
    rw [dotProduct_eq_zero_iff_of_nonneg hu_nn hr_nn]
    exact forall_congr' fun _ ↦ imp_congr_left sub_pos
  have hS_iff : inner ℝ S (rltDualResidualMat G g (symmOuter v) (g - Gᵀ *ᵥ v)) = 0 ↔
      ∀ i j, (Gᵀ *ᵥ v) i < g i → (Gᵀ *ᵥ v) j < g j → S.toMatrix i j = 0 := by
    rw [inner_rltDualResidualMat_sub,
      double_sum_mul_eq_zero_iff_of_nonneg hS_nn
        (mem_rltFeasible_iff.mp (symmOuter_mem_rltFeasible hv)).2.2.2]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply]
    have hlt (k : m) (hk : g k - (Gᵀ *ᵥ v) k ≠ 0) : (Gᵀ *ᵥ v) k < g k :=
      lt_of_le_of_ne ((mem_qpFeasible_iff.mp hv).1 k) fun heq ↦ hk (sub_eq_zero.mpr heq.symm)
    have hpos : 0 < (g i - (Gᵀ *ᵥ v) i) * (g j - (Gᵀ *ᵥ v) j) ↔
        (Gᵀ *ᵥ v) i < g i ∧ (Gᵀ *ᵥ v) j < g j :=
      ⟨fun hm ↦ ⟨hlt i (left_ne_zero_of_mul hm.ne'), hlt j (right_ne_zero_of_mul hm.ne')⟩,
        fun ⟨hi, hj⟩ ↦ mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj)⟩
    rw [hpos, and_imp]
  exact and_congr hu_iff hS_iff

/-- Necessary and sufficient optimality conditions for a rank-one lifted vertex `(v, symmOuter v)`
associated with an extreme point `v` of `qpFeasible G g H h`. -/
theorem isMinOn_symmOuter_rltFeasible_iff {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : n → ℝ} (hv : v ∈ Set.extremePoints ℝ (qpFeasible G g H h)) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v) ↔
      ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
        IsRLTDualFeasible Q c G g H h u w R S ∧
          (∀ i, (Gᵀ *ᵥ v) i < g i → u i = 0) ∧
          (∀ i j, (Gᵀ *ᵥ v) i < g i → (Gᵀ *ᵥ v) j < g j → S.toMatrix i j = 0) :=
  isMinOn_symmOuter_rltFeasible_iff_of_mem hv.1

/-- Uniqueness of the optimal solution `(v, symmOuter v)` at an extreme point `v` of `qpFeasible`
when `u` is strictly positive on `activeIneq G g v` and `S` is strictly positive on
`activeIneq G g v × activeIneq G g v`. -/
theorem eq_symmOuter_of_isMinOn_of_pos {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : n → ℝ} (hv : v ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S)
    (hu_zero : ∀ i, (Gᵀ *ᵥ v) i < g i → u i = 0)
    (hS_zero : ∀ i j, (Gᵀ *ᵥ v) i < g i → (Gᵀ *ᵥ v) j < g j → S.toMatrix i j = 0)
    (hu_pos : ∀ i ∈ activeIneq G g v, 0 < u i)
    (hS_pos : ∀ i ∈ activeIneq G g v, ∀ j ∈ activeIneq G g v, 0 < S.toMatrix i j)
    {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltFeasible G g H h) (hz_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) z) :
    z = (v, symmOuter v) := by
  have hv_rlt : (v, symmOuter v) ∈ rltFeasible G g H h := symmOuter_mem_rltFeasible hv.1
  have hv_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) (v, symmOuter v) :=
    (isMinOn_symmOuter_rltFeasible_iff hv).mpr ⟨u, w, R, S, hd, hu_zero, hS_zero⟩
  obtain ⟨hu_nn, hS_nn, hc, hQ⟩ := isRLTDualFeasible_iff.mp hd
  have hv_gap := rltObj_sub_rltDualObj_eq hv_rlt hc hQ
  have hu_cs_v : u ⬝ᵥ (g - Gᵀ *ᵥ v) = 0 :=
    (dotProduct_eq_zero_iff_of_nonneg hu_nn
      (fun i ↦ sub_nonneg.mpr (hv.1.1 i))).mpr fun i hi ↦ hu_zero i (sub_pos.mp hi)
  have hS_cs_v :
      (∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g v (symmOuter v) i j) = 0 := by
    refine (double_sum_mul_eq_zero_iff_of_nonneg hS_nn
      (mem_rltFeasible_iff.mp hv_rlt).2.2.2).mpr fun i j hij ↦ ?_
    rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.sub_apply] at hij
    have hlt (k : m) (hk : g k - (Gᵀ *ᵥ v) k ≠ 0) : (Gᵀ *ᵥ v) k < g k :=
      lt_of_le_of_ne (hv.1.1 k) fun heq ↦ hk (sub_eq_zero.mpr heq.symm)
    exact hS_zero i j
      (hlt i (left_ne_zero_of_mul hij.ne')) (hlt j (right_ne_zero_of_mul hij.ne'))
  rw [hu_cs_v, hS_cs_v] at hv_gap
  have hle_zv : rltObj Q c z ≤ rltObj Q c (v, symmOuter v) := hz_min hv_rlt
  have hle_vz : rltObj Q c (v, symmOuter v) ≤ rltObj Q c z := hv_min hz
  have hobj_eq : rltObj Q c z = rltDualObj g h u w S := by linarith
  obtain ⟨hGz, hHz, hHXz, hQz⟩ := mem_rltFeasible_iff.mp hz
  have hz_gap := rltObj_sub_rltDualObj_eq (x := z.1) (X := z.2) hz hc hQ
  rw [hobj_eq, sub_self] at hz_gap
  have hu_nn_z : 0 ≤ u ⬝ᵥ (g - Gᵀ *ᵥ z.1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) (sub_nonneg.mpr (hGz i))
  have hS_nn_z : 0 ≤ ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g z.1 z.2 i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS_nn i j) (hQz i j)
  have hu_cs_z : u ⬝ᵥ (g - Gᵀ *ᵥ z.1) = 0 := by linarith
  have hS_cs_z : (∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g z.1 z.2 i j) = 0 := by linarith
  have hz1_eq_v : z.1 = v := by
    refine sub_eq_zero.mp
      ((mem_extremePoints_qpFeasible_iff.mp hv).2 (z.1 - v) (fun i hi ↦ ?_) ?_)
    · have hri : ¬ 0 < (g - Gᵀ *ᵥ z.1) i := fun hpos ↦
        (hu_pos i (mem_activeIneq_iff.mpr hi)).ne'
          ((dotProduct_eq_zero_iff_of_nonneg hu_nn
            (fun k ↦ sub_nonneg.mpr (hGz k))).mp hu_cs_z i hpos)
      have hle : g i - (Gᵀ *ᵥ z.1) i ≤ 0 := not_lt.mp hri
      have hzi : (Gᵀ *ᵥ z.1) i = g i := by linarith [hGz i]
      rw [Matrix.mulVec_sub, Pi.sub_apply, hzi, hi, sub_self]
    · rw [Matrix.mulVec_sub, hHz, hv.1.2, sub_self]
  have hz2_eq : z.2 = symmOuter v := by
    refine sub_eq_zero.mp
      (eq_zero_of_extremePoint_active_quad_eq_zero hv ?_ fun i hi j hj ↦ ?_)
    · obtain ⟨_, _, hHXv, _⟩ := mem_rltFeasible_iff.mp hv_rlt
      rw [map_sub, Matrix.mul_sub, hHXz, hz1_eq_v, hHXv, sub_self]
    · have hq0 : rltQuadMat G g z.1 z.2 i j = 0 := by
        by_contra hne
        exact (hS_pos i hi j hj).ne'
          ((double_sum_mul_eq_zero_iff_of_nonneg hS_nn hQz).mp hS_cs_z i j
            (lt_of_le_of_ne (hQz i j) (Ne.symm hne)))
      rw [hz1_eq_v] at hq0
      have hqv : rltQuadMat G g v (symmOuter v) i j = 0 := by
        rw [rltQuadMat_symmOuter, Matrix.vecMulVec_apply, Pi.sub_apply,
          mem_activeIneq_iff.mp hi, sub_self, zero_mul]
      have hsub : rltQuadMat G g v z.2 i j - rltQuadMat G g v (symmOuter v) i j = 0 := by
        rw [hq0, hqv, sub_self]
      rw [rltQuadMat_apply, rltQuadMat_apply] at hsub
      simp only [map_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]; linarith
  exact Prod.ext hz1_eq_v hz2_eq

end General

section BlockPartition

private lemma outer_block_zero {n m₀ m₁ : Type*} [Fintype n]
    {G₀ : Matrix n m₀ ℝ} {G₁ : Matrix n m₁ ℝ} {g₀ : m₀ → ℝ} {g₁ : m₁ → ℝ}
    {v : n → ℝ} (hG₀ : G₀ᵀ *ᵥ v = g₀) {u₀ : m₀ → ℝ}
    {S₀₀ : Matrix.SymmFrobenius m₀} {S₀₁ : Matrix m₀ m₁ ℝ} {S : Matrix.SymmFrobenius (m₀ ⊕ m₁)}
    (hS_eq : S.toMatrix = Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ 0) :
    (∀ idx,
      ((Matrix.fromCols G₀ G₁)ᵀ *ᵥ v) idx < Sum.elim g₀ g₁ idx → Sum.elim u₀ 0 idx = 0) ∧
    (∀ idx₁ idx₂,
      ((Matrix.fromCols G₀ G₁)ᵀ *ᵥ v) idx₁ < Sum.elim g₀ g₁ idx₁ →
      ((Matrix.fromCols G₀ G₁)ᵀ *ᵥ v) idx₂ < Sum.elim g₀ g₁ idx₂ → S.toMatrix idx₁ idx₂ = 0) :=
  ⟨fun | Sum.inl i, hi => False.elim ((ne_of_lt hi) (congrFun hG₀ i)) | Sum.inr _, _ => rfl,
   fun | Sum.inl i, _, hi, _ => False.elim ((ne_of_lt hi) (congrFun hG₀ i))
       | Sum.inr _, Sum.inl j, _, hj => False.elim ((ne_of_lt hj) (congrFun hG₀ j))
       | Sum.inr _, Sum.inr _, _, _ => by rw [hS_eq]; rfl⟩

variable {n m₀ m₁ p : Type*} [Fintype n] [Fintype m₀] [Fintype m₁] [Fintype p]

/-- Block-partitioned optimality characterization at a rank-one lifted vertex `(v, symmOuter v)`
for `G = Matrix.fromCols G₀ G₁` and `g = Sum.elim g₀ g₁` with `G₀ᵀ *ᵥ v = g₀` and
`G₁ᵀ *ᵥ v < g₁` coordinatewise. -/
theorem isMinOn_symmOuter_fromCols_iff {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G₀ : Matrix n m₀ ℝ} {G₁ : Matrix n m₁ ℝ} {g₀ : m₀ → ℝ} {g₁ : m₁ → ℝ}
    {H : Matrix n p ℝ} {h : p → ℝ} {v : n → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (qpFeasible (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h))
    (hG₀ : G₀ᵀ *ᵥ v = g₀) (hG₁ : ∀ i : m₁, (G₁ᵀ *ᵥ v) i < g₁ i) :
    IsMinOn (rltObj Q c) (rltFeasible (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h)
        (v, symmOuter v) ↔
      ∃ (u₀ : m₀ → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S₀₀ : Matrix.SymmFrobenius m₀)
        (S₀₁ : Matrix m₀ m₁ ℝ) (S : Matrix.SymmFrobenius (m₀ ⊕ m₁)),
        S.toMatrix = Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ 0 ∧
          IsRLTDualFeasible Q c (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h
            (Sum.elim u₀ 0) w R S := by
  rw [isMinOn_symmOuter_rltFeasible_iff hv]; constructor
  · rintro ⟨u, w, R, S, hd, hu_zero, hS_zero⟩
    let u₀ : m₀ → ℝ := fun i ↦ u (Sum.inl i)
    let S₀₀ : Matrix.SymmFrobenius m₀ :=
      Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ S.toMatrix (Sum.inl i) (Sum.inl j))
        (by ext i j; simp [S.toMatrix_apply_comm])
    let S₀₁ : Matrix m₀ m₁ ℝ := Matrix.of fun i j ↦ S.toMatrix (Sum.inl i) (Sum.inr j)
    have hu_eq : u = Sum.elim u₀ 0 := funext fun
      | Sum.inl _ => rfl
      | Sum.inr i => hu_zero (Sum.inr i) (hG₁ i)
    have hS_eq : S.toMatrix = Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ 0 := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simp [S₀₁, S.toMatrix_apply_comm (Sum.inr i) (Sum.inl j)]
      · simpa using hS_zero (Sum.inr i) (Sum.inr j) (hG₁ i) (hG₁ j)
    exact ⟨u₀, w, R, S₀₀, S₀₁, S, hS_eq, hu_eq ▸ hd⟩
  · rintro ⟨u₀, w, R, S₀₀, S₀₁, S, hS_eq, hd⟩
    obtain ⟨hu_z, hS_z⟩ := outer_block_zero hG₀ (u₀ := u₀) hS_eq
    exact ⟨Sum.elim u₀ 0, w, R, S, hd, hu_z, hS_z⟩

/-- Block-partitioned uniqueness of the optimal solution `(v, symmOuter v)` when `u₀ > 0` and
`S₀₀ > 0` entrywise. -/
theorem eq_symmOuter_fromCols_of_isMinOn_of_pos {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G₀ : Matrix n m₀ ℝ} {G₁ : Matrix n m₁ ℝ} {g₀ : m₀ → ℝ} {g₁ : m₁ → ℝ}
    {H : Matrix n p ℝ} {h : p → ℝ} {v : n → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (qpFeasible (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h))
    (hG₀ : G₀ᵀ *ᵥ v = g₀) (hG₁ : ∀ i : m₁, (G₁ᵀ *ᵥ v) i < g₁ i)
    {u₀ : m₀ → ℝ} {w : p → ℝ} {R : Matrix p n ℝ}
    {S₀₀ : Matrix.SymmFrobenius m₀} {S₀₁ : Matrix m₀ m₁ ℝ} {S : Matrix.SymmFrobenius (m₀ ⊕ m₁)}
    (hS_eq : S.toMatrix = Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ 0)
    (hd : IsRLTDualFeasible Q c (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h
      (Sum.elim u₀ 0) w R S)
    (hu₀_pos : ∀ i : m₀, 0 < u₀ i) (hS₀₀_pos : ∀ i j : m₀, 0 < S₀₀.toMatrix i j)
    {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltFeasible (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h)
    (hz_min : IsMinOn (rltObj Q c) (rltFeasible (Matrix.fromCols G₀ G₁) (Sum.elim g₀ g₁) H h) z) :
    z = (v, symmOuter v) := by
  obtain ⟨hu_z, hS_z⟩ := outer_block_zero hG₀ (u₀ := u₀) hS_eq
  refine eq_symmOuter_of_isMinOn_of_pos hv hd hu_z hS_z
    (fun | Sum.inl i, _ => hu₀_pos i
         | Sum.inr i, hi => False.elim ((ne_of_lt (hG₁ i)) (mem_activeIneq_iff.mp hi)))
    (fun | Sum.inl i, _, Sum.inl j, _ => by rw [hS_eq]; exact hS₀₀_pos i j
         | Sum.inl _, _, Sum.inr j, hj =>
             False.elim ((ne_of_lt (hG₁ j)) (mem_activeIneq_iff.mp hj))
         | Sum.inr i, hi, _, _ => False.elim ((ne_of_lt (hG₁ i)) (mem_activeIneq_iff.mp hi)))
    hz hz_min

end BlockPartition

end Type1Vertices

end Papers.arxiv_2303_15073

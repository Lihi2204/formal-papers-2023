module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennesaret Tjusila, Mathieu Besançon, Mark
   Turner, Thorsten Koch, "How Many Clues To Give? A Bilevel Formulation For The Minimum Sudoku
   Clue Problem", arXiv:2305.01697, https://arxiv.org/abs/2305.01697v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01697.Defs
public import Papers.arxiv_2305_01697.BilevelFormulation
public import Papers.arxiv_2305_01697.FCPGeneralization
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specialization of `FCP A` to MSCP and Line-349 Counterexample

Formalization of the Sudoku specialization and line-349 counterexample for Section 6
(`paper.tex:331, 335-357`; see `README.md` `## Formalization Notes`) of Tjusila, Besançon, Turner,
and Koch (`arXiv:2305.01697v1`):

1. **Genuine Sudoku LP polytope specialization (`fcp_specializes_to_mscp`)**:
   `IsSudokuLPFeasible`, `sudokuLPPolytope`, `isPolytope_sudokuLPPolytope`,
   `IsSudokuCert`, `isPolytopeCertRep_sudokuLPPolytope`, `fcp_follower_specializes_to_mscp`,
   `fcp_specializes_to_mscp`, `sudokuLPMixedIntBilevelProgram`, and
   `mem_mixedIntInducibleRegion_sudokuLPMixedInt_iff`.
2. **Exact `[0, 1]^2` counterexample to omitting `1 - x_i ≥ y_i` for `c^*_i = 0`
   (`paper.tex:349`)**:
   `isPolytope_pi_Icc_zero_one`, `Q₀₁`, `Q₀₁_def`, `IsFollowerFeasibleFCPUnrepaired`,
   `IsBilevelFeasibleFCPUnrepaired`, and `fcp_unrepaired_line349_counterexample`.
-/

public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

/-! ### 1. Genuine Sudoku LP Polytope Specialization (`fcp_specializes_to_mscp`) -/

/-- LP relaxation of the Sudoku ILP constraints `(G0)–(G3)`. -/
def IsSudokuLPFeasible {s : ℕ} (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) : Prop :=
  (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
  (∀ i j, ∑ k : Fin (s ^ 2), x i j k = 1) ∧
  (∀ i k, ∑ j : Fin (s ^ 2), x i j k = 1) ∧
  (∀ j k, ∑ i : Fin (s ^ 2), x i j k = 1) ∧
  (∀ (p q : Fin s) (k : Fin (s ^ 2)),
    ∑ a : Fin s, ∑ b : Fin s,
      x (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k = 1)

theorem isSudokuLPFeasible_def {s : ℕ}
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    IsSudokuLPFeasible x =
      ((∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
        (∀ i j, ∑ k : Fin (s ^ 2), x i j k = 1) ∧
        (∀ i k, ∑ j : Fin (s ^ 2), x i j k = 1) ∧
        (∀ j k, ∑ i : Fin (s ^ 2), x i j k = 1) ∧
        (∀ (p q : Fin s) (k : Fin (s ^ 2)),
          ∑ a : Fin s, ∑ b : Fin s,
            x (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k = 1)) := by
  rfl

@[simp] theorem isSudokuLPFeasible_iff {s : ℕ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} :
    IsSudokuLPFeasible x ↔ (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
      (∀ i j, ∑ k : Fin (s ^ 2), x i j k = 1) ∧ (∀ i k, ∑ j : Fin (s ^ 2), x i j k = 1) ∧
      (∀ j k, ∑ i : Fin (s ^ 2), x i j k = 1) ∧ (∀ (p q : Fin s) (k : Fin (s ^ 2)),
        ∑ a : Fin s, ∑ b : Fin s,
          x (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k = 1) := by rfl

/-- Binary Sudoku ILP feasibility is equivalent to LP feasibility together with
`{0, 1}`-integrality of every entry. -/
theorem isSudokuILPFeasible_iff_isSudokuLPFeasible_and_binary {s : ℕ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} :
    IsSudokuILPFeasible x ↔ IsSudokuLPFeasible x ∧ ∀ i j k, x i j k = 0 ∨ x i j k = 1 := by
  rw [isSudokuILPFeasible_def, isSudokuLPFeasible_iff]
  refine ⟨fun ⟨h01, h0, h1, h2, h3⟩ ↦ ⟨⟨fun i j k ↦ ?_, h0, h1, h2, h3⟩, h01⟩,
    fun ⟨⟨_, h0, h1, h2, h3⟩, h01⟩ ↦ ⟨h01, h0, h1, h2, h3⟩⟩
  rcases h01 i j k with h | h <;> simp [h]

/-- The Sudoku LP polytope in `Fin l → ℝ` associated with a bijection `e`. -/
def sudokuLPPolytope {s l : ℕ} (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    Set (Fin l → ℝ) :=
  {xf | IsSudokuLPFeasible fun i j k ↦ xf (e.symm (i, j, k))}

theorem sudokuLPPolytope_def {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    sudokuLPPolytope e = {xf | IsSudokuLPFeasible fun i j k ↦ xf (e.symm (i, j, k))} := by rfl

@[simp] theorem mem_sudokuLPPolytope_iff {s l : ℕ}
    {e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)} {xf : Fin l → ℝ} :
    xf ∈ sudokuLPPolytope e ↔ IsSudokuLPFeasible fun i j k ↦ xf (e.symm (i, j, k)) := by rfl

private def linearSubConst {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := f x - c
  linear := f.toLinearMap
  map_vadd' p v := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.sub continuous_const

@[simp] private theorem linearSubConst_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : StrongDual ℝ E) (c : ℝ) (x : E) :
    linearSubConst f c x = f x - c := by rfl

private def signedLinearSubConst {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (upper : Bool) (f : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ :=
  if upper then linearSubConst f c else linearSubConst (-f) (-c)

/-- Finite sum index type for the affine inequalities defining `sudokuLPPolytope`. -/
abbrev SudokuLPIneqIdx (s : ℕ) :=
  (Bool × Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  (Fin 3 × Bool × Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  (Bool × Fin s × Fin s × Fin (s ^ 2))

/-- Continuous affine maps cutting out `sudokuLPPolytope e`. -/
def sudokuLPAffineMap {s l : ℕ} (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2))
    (idx : SudokuLPIneqIdx s) : (Fin l → ℝ) →ᴬ[ℝ] ℝ :=
  match idx with
  | Sum.inl (b, i, j, k) =>
    if b then linearSubConst (ContinuousLinearMap.proj (e.symm (i, j, k))) 1
    else linearSubConst (-ContinuousLinearMap.proj (e.symm (i, j, k))) 0
  | Sum.inr (Sum.inl (0, b, i, j)) =>
    signedLinearSubConst b (∑ k : Fin (s ^ 2), ContinuousLinearMap.proj (e.symm (i, j, k))) 1
  | Sum.inr (Sum.inl (1, b, i, k)) =>
    signedLinearSubConst b (∑ j : Fin (s ^ 2), ContinuousLinearMap.proj (e.symm (i, j, k))) 1
  | Sum.inr (Sum.inl (2, b, j, k)) =>
    signedLinearSubConst b (∑ i : Fin (s ^ 2), ContinuousLinearMap.proj (e.symm (i, j, k))) 1
  | Sum.inr (Sum.inr (b, p, q, k)) =>
    signedLinearSubConst b (∑ a : Fin s, ∑ c : Fin s, ContinuousLinearMap.proj
      (e.symm (Matrix.sudokuBlockEquiv s (p, a), Matrix.sudokuBlockEquiv s (q, c), k))) 1

/-- `sudokuLPPolytope e` is the polyhedral sublevel set
`{xf | ∀ idx, sudokuLPAffineMap e idx xf ≤ 0}`. -/
theorem sudokuLPPolytope_eq_setOf_affine {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    sudokuLPPolytope e = {xf | ∀ idx : SudokuLPIneqIdx s, sudokuLPAffineMap e idx xf ≤ 0} := by
  ext xf; rw [mem_sudokuLPPolytope_iff, isSudokuLPFeasible_iff]
  have hsgn : ∀ (f : StrongDual ℝ (Fin l → ℝ)) (xf : Fin l → ℝ),
      (signedLinearSubConst true f 1 xf ≤ 0 ∧ signedLinearSubConst false f 1 xf ≤ 0) ↔
        f xf = 1 := fun f xf ↦ by
    simp only [signedLinearSubConst, ↓reduceIte, Bool.false_eq_true, linearSubConst_apply,
      neg_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  constructor
  · rintro ⟨h01, hG0, hG1, hG2, hG3⟩ (⟨b, i, j, k⟩ | ⟨t, b, u, v⟩ | ⟨b, p, q, k⟩)
    · cases b <;> simp only [sudokuLPAffineMap, ↓reduceIte, Bool.false_eq_true,
        linearSubConst_apply, neg_apply, ContinuousLinearMap.proj_apply] <;>
        linarith [(h01 i j k).1, (h01 i j k).2]
    · fin_cases t <;> cases b <;> simp only [sudokuLPAffineMap, signedLinearSubConst, ↓reduceIte,
        Bool.false_eq_true, linearSubConst_apply, neg_apply, sum_apply,
        ContinuousLinearMap.proj_apply] <;> linarith [hG0 u v, hG1 u v, hG2 u v]
    · cases b <;> simp only [sudokuLPAffineMap, signedLinearSubConst, ↓reduceIte,
        Bool.false_eq_true, linearSubConst_apply, neg_apply, sum_apply,
        ContinuousLinearMap.proj_apply] <;> linarith [hG3 p q k]
  · intro hall
    refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_, fun i k ↦ ?_, fun j k ↦ ?_, fun p q k ↦ ?_⟩
    · have h0 := hall (Sum.inl (false, i, j, k)); have h1 := hall (Sum.inl (true, i, j, k))
      simp only [sudokuLPAffineMap, ↓reduceIte, Bool.false_eq_true, linearSubConst_apply,
        neg_apply, ContinuousLinearMap.proj_apply] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · simpa [sudokuLPAffineMap, sum_apply] using
        (hsgn (∑ k, ContinuousLinearMap.proj (e.symm (i, j, k))) xf).mp
          ⟨hall (Sum.inr (Sum.inl (0, true, i, j))), hall (Sum.inr (Sum.inl (0, false, i, j)))⟩
    · simpa [sudokuLPAffineMap, sum_apply] using
        (hsgn (∑ j, ContinuousLinearMap.proj (e.symm (i, j, k))) xf).mp
          ⟨hall (Sum.inr (Sum.inl (1, true, i, k))), hall (Sum.inr (Sum.inl (1, false, i, k)))⟩
    · simpa [sudokuLPAffineMap, sum_apply] using
        (hsgn (∑ i, ContinuousLinearMap.proj (e.symm (i, j, k))) xf).mp
          ⟨hall (Sum.inr (Sum.inl (2, true, j, k))), hall (Sum.inr (Sum.inl (2, false, j, k)))⟩
    · simpa [sudokuLPAffineMap, sum_apply] using
        (hsgn (∑ a, ∑ c, ContinuousLinearMap.proj (e.symm
          (Matrix.sudokuBlockEquiv s (p, a), Matrix.sudokuBlockEquiv s (q, c), k))) xf).mp
          ⟨hall (Sum.inr (Sum.inr (true, p, q, k))), hall (Sum.inr (Sum.inr (false, p, q, k)))⟩

/-- `sudokuLPPolytope e` is a genuine convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_sudokuLPPolytope {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    Convex.IsPolytope (sudokuLPPolytope e) := by
  have hpoly : TauCeti.IsConvexPolyhedron (sudokuLPPolytope e) := by
    rw [sudokuLPPolytope_eq_setOf_affine e]
    exact TauCeti.isConvexPolyhedron_setOf_forall (sudokuLPAffineMap e)
  have hne : (sudokuLPPolytope e).Nonempty := by
    by_cases hs : s = 0
    · refine ⟨fun _ ↦ 0, ?_⟩; subst hs; rw [mem_sudokuLPPolytope_iff, isSudokuLPFeasible_iff]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun j ↦ Fin.elim0 j, fun p ↦ Fin.elim0 p⟩
    · have hsq : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (Nat.pos_of_ne_zero hs)
      have hn1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hsq
      have hn0 : (s : ℝ) ^ 2 ≠ 0 := by linarith
      let invSq : ℝ := ((s : ℝ) ^ 2)⁻¹
      refine ⟨fun _ ↦ invSq, ?_⟩; rw [mem_sudokuLPPolytope_iff, isSudokuLPFeasible_iff]
      have hbox : 0 ≤ invSq ∧ invSq ≤ 1 :=
        ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ hn1⟩
      have hsum_sq : (∑ _ : Fin (s ^ 2), invSq) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, invSq]
        push_cast; exact mul_inv_cancel₀ hn0
      have hsum_blk : (∑ _ : Fin s, ∑ _ : Fin s, invSq) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, invSq]
        rw [← mul_assoc, ← sq, mul_inv_cancel₀ hn0]
      exact ⟨fun _ _ _ ↦ hbox, fun _ _ ↦ hsum_sq, fun _ _ ↦ hsum_sq, fun _ _ ↦ hsum_sq,
        fun _ _ _ ↦ hsum_blk⟩
  have hsub : sudokuLPPolytope e ⊆ Set.pi Set.univ fun _ : Fin l ↦ Set.Icc (0 : ℝ) 1 := by
    intro xf hxf idx _
    have h01 := (mem_sudokuLPPolytope_iff.mp hxf).1 (e idx).1 (e idx).2.1 (e idx).2.2
    simpa using h01
  have hcomp : IsCompact (sudokuLPPolytope e) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hpoly.isClosed hsub
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

/-- Certificate relation `R_Sudoku` for $s^2 \times s^2$ Sudoku grids under `e`. -/
def IsSudokuCert {s l : ℕ} (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    Unit → (Fin l → Bool) → Prop :=
  fun _ b ↦ ∃ G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
    G.IsSudokuMatrixFinSq ∧ b = fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2)

theorem isSudokuCert_def {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) (u : Unit) (b : Fin l → Bool) :
    IsSudokuCert e u b = (∃ G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
      G.IsSudokuMatrixFinSq ∧ b = fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2)) := by
  rfl

@[simp] theorem isSudokuCert_iff {s l : ℕ}
    {e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)} {u : Unit} {b : Fin l → Bool} :
    IsSudokuCert e u b ↔ ∃ G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
      G.IsSudokuMatrixFinSq ∧ b = fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2) := by
  rfl

/-- `sudokuLPPolytope e` is a genuine polytope certificate representation of
`IsSudokuCert e ()`. -/
theorem isPolytopeCertRep_sudokuLPPolytope {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    IsPolytopeCertRep (IsSudokuCert e) () (sudokuLPPolytope e) := by
  rw [isPolytopeCertRep_iff]
  refine ⟨isPolytope_sudokuLPPolytope e, fun b ↦ ?_⟩
  let xb : Fin l → ℝ := fun idx ↦ if b idx then 1 else 0
  let x3 : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ := fun i j k ↦ xb (e.symm (i, j, k))
  have hx3_bin : ∀ i j k, x3 i j k = 0 ∨ x3 i j k = 1 := fun i j k ↦ by
    dsimp only [x3, xb]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hx3_iff : IsSudokuILPFeasible x3 ↔ IsSudokuLPFeasible x3 :=
    isSudokuILPFeasible_iff_isSudokuLPFeasible_and_binary.trans (and_iff_left hx3_bin)
  rw [mem_sudokuLPPolytope_iff, isSudokuCert_iff, ← hx3_iff, isSudokuILPFeasible_iff_exists_grid]
  refine ⟨fun ⟨G, hG, hb⟩ ↦ ⟨G, hG, by ext i j k; simp [x3, xb, hb, gridIndicatorVar_apply]⟩,
    fun ⟨G, hG, hxG⟩ ↦ ⟨G, hG, by
      ext idx
      have hcell := congrFun (congrFun (congrFun hxG (e idx).1) (e idx).2.1) (e idx).2.2
      simp only [x3, xb, gridIndicatorVar_apply] at hcell
      cases hb : b idx <;> by_cases hGeq : G (e idx).1 (e idx).2.1 = (e idx).2.2 <;> simp_all⟩⟩

/-- Under a 1-hot encoding `e`, follower feasibility in `FCP A` over `sudokuLPPolytope e`
specializes to MSCP follower feasibility. -/
theorem fcp_follower_specializes_to_mscp {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2))
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    let cStar : Fin l → Bool := fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2)
    let yFlat : Fin l → ℝ :=
      fun idx ↦ if G (e idx).1 (e idx).2.1 = (e idx).2.2 then y (e idx).1 (e idx).2.1 else 0
    let xFlat : Fin l → ℝ := fun idx ↦ x (e idx).1 (e idx).2.1 (e idx).2.2
    IsFollowerFeasibleFCP (sudokuLPPolytope e) cStar yFlat xFlat z ↔
      IsFollowerFeasibleMSCP G y x z := by
  intro cStar yFlat xFlat
  have hx_unflat : (fun i j k ↦ xFlat (e.symm (i, j, k))) = x := by ext i j k; simp [xFlat]
  have hx_bin_iff : (∀ idx : Fin l, xFlat idx = 0 ∨ xFlat idx = 1) ↔
      (∀ i j k, x i j k = 0 ∨ x i j k = 1) :=
    ⟨fun h i j k ↦ by simpa [xFlat] using h (e.symm (i, j, k)), fun h idx ↦ h _ _ _⟩
  have hNG_iff : IsSudokuILPFeasible x → (z = 0 ∨ z = 1) →
      ((∑ idx : Fin l, if cStar idx then xFlat idx else 1 - xFlat idx) - z ≤ (l : ℝ) - 1 ↔
        (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j)) - z ≤
          ((s ^ 4 : ℕ) : ℝ) - 1) := by
    rintro ⟨hx01, hG0, _, _, _⟩ hz01
    have hsum_reidx : (∑ idx : Fin l, if cStar idx then xFlat idx else 1 - xFlat idx) =
        ∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), ∑ k : Fin (s ^ 2),
          if G i j = k then x i j k else 1 - x i j k := by
      have hcomp := e.sum_comp (fun p : Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2) ↦
        if G p.1 p.2.1 = p.2.2 then x p.1 p.2.1 p.2.2 else 1 - x p.1 p.2.1 p.2.2)
      simp only [cStar, xFlat, decide_eq_true_eq] at hcomp ⊢
      exact hcomp.trans (by simp only [Fintype.sum_prod_type])
    have hcell : ∀ i j : Fin (s ^ 2),
        (∑ k : Fin (s ^ 2), if G i j = k then x i j k else 1 - x i j k) =
          2 * x i j (G i j) + ((s : ℝ) ^ 2) - 2 := fun i j ↦ by
      have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin (s ^ 2) ↦
        if G i j = k then x i j k else 1 - x i j k) (Finset.mem_univ (G i j))
      have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin (s ^ 2) ↦ x i j k)
        (Finset.mem_univ (G i j))
      have hG0ij := hG0 i j
      have herase : ∑ k ∈ Finset.univ.erase (G i j),
          (if G i j = k then x i j k else 1 - x i j k) =
          ∑ k ∈ Finset.univ.erase (G i j), (1 - x i j k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
      rw [herase, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      have hpos : 0 < s ^ 2 := by
        by_contra h0; have heq0 : s ^ 2 = 0 := by omega
        have hi0 : Fin (s ^ 2) := i; rw [heq0] at hi0; exact Fin.elim0 hi0
      have hcast : ((s ^ 2 - 1 : ℕ) : ℝ) = ((s : ℝ) ^ 2) - 1 := by
        simpa [Nat.cast_pow] using Nat.cast_sub (R := ℝ) hpos
      simp only [↓reduceIte, nsmul_eq_mul, mul_one, hcast] at h1; linarith
    rw [hsum_reidx]
    simp only [hcell, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlR : (l : ℝ) = (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
      have hl : l = s ^ 2 * (s ^ 2 * s ^ 2) := by
        simpa [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr e
      exact_mod_cast hl
    have hM_nat : ∃ M : ℕ, M ≤ (s ^ 2) ^ 2 ∧
        (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j)) = (M : ℝ) := by
      have hbin : ∀ i j, x i j (G i j) = if x i j (G i j) = 1 then 1 else 0 := fun i j ↦ by
        rcases hx01 i j (G i j) with h | h <;> simp [h]
      refine ⟨∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), if x i j (G i j) = 1 then 1 else 0,
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (by split_ifs <;> decide : (if x i j (G i j) = 1 then 1 else 0) ≤ 1)).trans_eq
          (by simp [sq]), ?_⟩
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hbin i j
    rcases hM_nat with ⟨M, hM_le, hM⟩
    rw [hM, hlR]; push_cast
    have hz_nonneg : 0 ≤ z := by rcases hz01 with rfl | rfl <;> norm_num
    by_cases hMeq : M = (s ^ 2) ^ 2
    · subst hMeq; push_cast; constructor <;> intro h <;> linarith
    · have hMltR : (M : ℝ) + 1 ≤ (s : ℝ) ^ 4 := by
        have h1 : M + 1 ≤ (s ^ 2) ^ 2 := by omega
        have h2 : ((M + 1 : ℕ) : ℝ) ≤ (((s ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith
      have hs4 : (s : ℝ) ^ 4 = (s : ℝ) ^ 2 * (s : ℝ) ^ 2 := by ring
      constructor <;> intro _ <;> linarith
  rw [isFollowerFeasibleFCP_iff, isFollowerFeasibleMSCP_iff, mem_sudokuLPPolytope_iff]
  constructor
  · rintro ⟨hxLP, hle1, _, hNG, hxbin, hz01⟩; rw [hx_unflat] at hxLP
    have hxILP : IsSudokuILPFeasible x :=
      isSudokuILPFeasible_iff_isSudokuLPFeasible_and_binary.mpr ⟨hxLP, hx_bin_iff.mp hxbin⟩
    refine ⟨hxILP, fun i j ↦ ?_, (hNG_iff hxILP hz01).mp hNG, hz01⟩
    simpa [yFlat, xFlat] using hle1 (e.symm (i, j, G i j)) (by simp [cStar])
  · rintro ⟨hxILP, hF1, hN1, hz01⟩
    have hxLP_bin := isSudokuILPFeasible_iff_isSudokuLPFeasible_and_binary.mp hxILP
    refine ⟨by simpa [hx_unflat] using hxLP_bin.1, ?_, ?_, (hNG_iff hxILP hz01).mpr hN1,
      hx_bin_iff.mpr hxLP_bin.2, hz01⟩
    · intro idx hcs
      have hGeq : G (e idx).1 (e idx).2.1 = (e idx).2.2 := by simpa [cStar] using hcs
      simpa [yFlat, xFlat, hGeq] using hF1 (e idx).1 (e idx).2.1
    · intro idx hcs
      have hGne : G (e idx).1 (e idx).2.1 ≠ (e idx).2.2 := by simpa [cStar] using hcs
      have hxle1 : xFlat idx ≤ 1 := by
        rcases hxILP.1 (e idx).1 (e idx).2.1 (e idx).2.2 with h | h <;> simp [xFlat, h]
      simp only [yFlat, hGne, ↓reduceIte]; linarith

/-- Bilevel feasibility in `FCP A` over `sudokuLPPolytope e` specializes to bilevel feasibility
in MSCP under the 1-hot encoding when `y` is binary. -/
theorem fcp_specializes_to_mscp {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2))
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    let cStar : Fin l → Bool := fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2)
    let yFlat : Fin l → ℝ :=
      fun idx ↦ if G (e idx).1 (e idx).2.1 = (e idx).2.2 then y (e idx).1 (e idx).2.1 else 0
    let xFlat : Fin l → ℝ := fun idx ↦ x (e idx).1 (e idx).2.1 (e idx).2.2
    IsBilevelFeasibleFCP (sudokuLPPolytope e) cStar yFlat xFlat z ↔
      IsBilevelFeasibleMSCP G y x z := by
  intro cStar yFlat xFlat
  have hyFlat01 : ∀ idx : Fin l, yFlat idx = 0 ∨ yFlat idx = 1 := fun idx ↦ by
    dsimp only [yFlat]; split_ifs <;> [exact hy _ _; exact Or.inl rfl]
  rw [isBilevelFeasibleFCP_iff, mem_followerOptSetFCP_iff,
    isBilevelFeasibleMSCP_iff, mem_followerOptSetMSCP_iff]
  refine ⟨fun ⟨hz1, _, hxfeas, hxopt⟩ ↦ ⟨hy, hz1,
      (fcp_follower_specializes_to_mscp e G y x z).mp hxfeas, fun x' z' hfeas' ↦
        hxopt _ z' ((fcp_follower_specializes_to_mscp e G y x' z').mpr hfeas')⟩,
    fun ⟨_, hz1, hxfeas, hxopt⟩ ↦ ⟨hz1, hyFlat01,
      (fcp_follower_specializes_to_mscp e G y x z).mpr hxfeas, fun xf' z' hfeas' ↦ ?_⟩⟩
  let x' : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ := fun i j k ↦ xf' (e.symm (i, j, k))
  have hxf'_eq : (fun idx ↦ x' (e idx).1 (e idx).2.1 (e idx).2.2) = xf' := by ext idx; simp [x']
  rw [← hxf'_eq] at hfeas'
  exact hxopt x' z' ((fcp_follower_specializes_to_mscp e G y x' z').mp hfeas')

/-- Canonical `MixedIntBilevelProgram` specialization onto `sudokuLPPolytope e`. -/
noncomputable def sudokuLPMixedIntBilevelProgram {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2))
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    Optimization.Bilevel.MixedIntBilevelProgram (Fin l) (Fin l ⊕ Unit)
      (FCPUpperConIdx l) (FCPLowerConIdx l (SudokuLPIneqIdx s)) :=
  fcpMixedIntBilevelProgram (sudokuLPAffineMap e)
    (fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2))

theorem sudokuLPMixedIntBilevelProgram_def {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2))
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    sudokuLPMixedIntBilevelProgram e G =
      fcpMixedIntBilevelProgram (sudokuLPAffineMap e)
        (fun idx ↦ decide (G (e idx).1 (e idx).2.1 = (e idx).2.2)) := by
  rfl

/-- The mixed-integer inducible region of `sudokuLPMixedIntBilevelProgram e G` matches
`IsBilevelFeasibleMSCP G y x z` under the 1-hot encoding when `y` is binary. -/
theorem mem_mixedIntInducibleRegion_sudokuLPMixedInt_iff {s l : ℕ}
    (e : Fin l ≃ Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2))
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    let yFlat : Fin l → ℝ :=
      fun idx ↦ if G (e idx).1 (e idx).2.1 = (e idx).2.2 then y (e idx).1 (e idx).2.1 else 0
    let xFlat : Fin l → ℝ := fun idx ↦ x (e idx).1 (e idx).2.1 (e idx).2.2
    (yFlat, packFCPLower xFlat z) ∈ Optimization.Bilevel.mixedIntInducibleRegion
        (sudokuLPMixedIntBilevelProgram e G) ↔
      IsBilevelFeasibleMSCP G y x z := by
  intro yFlat xFlat
  rw [sudokuLPMixedIntBilevelProgram_def,
    mem_mixedIntInducibleRegion_fcpMixedIntBilevelProgram_iff,
    ← sudokuLPPolytope_eq_setOf_affine e]
  exact fcp_specializes_to_mscp e G hy x z

/-! ### 2. Exact `[0, 1]^2` Counterexample to Omitting `c^*_i = 0` (`paper.tex:349`) -/

/-- The unit hypercube `[0, 1]^l = Set.Icc (0 : Fin l → ℝ) 1` is a genuine convex polytope. -/
theorem isPolytope_pi_Icc_zero_one {l : ℕ} : Convex.IsPolytope (Set.Icc (0 : Fin l → ℝ) 1) := by
  have hne : (Set.Icc (0 : Fin l → ℝ) 1).Nonempty := ⟨0, le_rfl, fun _ ↦ zero_le_one⟩
  have hpi : Set.Icc (0 : Fin l → ℝ) 1 = Set.pi Set.univ fun _ : Fin l ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def]
  have hcomp : IsCompact (Set.Icc (0 : Fin l → ℝ) 1) :=
    hpi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let g : Fin l ⊕ Fin l → ((Fin l → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ linearSubConst (-ContinuousLinearMap.proj i) 0)
      (fun i ↦ linearSubConst (ContinuousLinearMap.proj i) 1)
  have hpoly : TauCeti.IsConvexPolyhedron (Set.Icc (0 : Fin l → ℝ) 1) := by
    rw [show Set.Icc (0 : Fin l → ℝ) 1 = {x | ∀ idx, g idx x ≤ 0} from by
      ext x; simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Set.mem_ofPred_eq,
        Sum.forall, g, Sum.elim_inl, Sum.elim_inr, linearSubConst_apply, neg_apply,
        ContinuousLinearMap.proj_apply]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by linarith [h0 i], fun i ↦ by linarith [h1 i]⟩,
        fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ by linarith [h0 i], fun i ↦ by linarith [h1 i]⟩⟩]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

/-- The unit square `[0, 1]^2 ⊆ ℝ^2`. -/
def Q₀₁ : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) 1

theorem Q₀₁_def : Q₀₁ = Set.Icc (0 : Fin 2 → ℝ) 1 := by rfl

@[simp] theorem mem_Q₀₁_iff {x : Fin 2 → ℝ} : x ∈ Q₀₁ ↔ (0 : Fin 2 → ℝ) ≤ x ∧ x ≤ 1 := by rfl

/-- Unrepaired follower feasibility omitting `y_i ≤ 1 - x_i` when `c^*_i = 0`
(`paper.tex:349`). -/
def IsFollowerFeasibleFCPUnrepaired {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y x : Fin l → ℝ) (z : ℝ) : Prop :=
  x ∈ Q ∧ (∀ i : Fin l, cStar i = true → y i ≤ x i) ∧
  (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 ∧
  (∀ i : Fin l, x i = 0 ∨ x i = 1) ∧ (z = 0 ∨ z = 1)

theorem isFollowerFeasibleFCPUnrepaired_def {l : ℕ} (Q : Set (Fin l → ℝ))
    (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    IsFollowerFeasibleFCPUnrepaired Q cStar y x z =
      (x ∈ Q ∧ (∀ i : Fin l, cStar i = true → y i ≤ x i) ∧
        (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 ∧
        (∀ i : Fin l, x i = 0 ∨ x i = 1) ∧ (z = 0 ∨ z = 1)) := by rfl

@[simp] theorem isFollowerFeasibleFCPUnrepaired_iff {l : ℕ} {Q : Set (Fin l → ℝ)}
    {cStar : Fin l → Bool} {y x : Fin l → ℝ} {z : ℝ} :
    IsFollowerFeasibleFCPUnrepaired Q cStar y x z ↔
      x ∈ Q ∧ (∀ i : Fin l, cStar i = true → y i ≤ x i) ∧
        (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 ∧
        (∀ i : Fin l, x i = 0 ∨ x i = 1) ∧ (z = 0 ∨ z = 1) := by rfl

/-- Unrepaired bilevel feasibility omitting `y_i ≤ 1 - x_i` for `c^*_i = 0`. -/
def IsBilevelFeasibleFCPUnrepaired {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y x : Fin l → ℝ) (z : ℝ) : Prop :=
  z = 1 ∧ (∀ i : Fin l, y i = 0 ∨ y i = 1) ∧ IsFollowerFeasibleFCPUnrepaired Q cStar y x z ∧
    ∀ x' z', IsFollowerFeasibleFCPUnrepaired Q cStar y x' z' → z ≤ z'

theorem isBilevelFeasibleFCPUnrepaired_def {l : ℕ} (Q : Set (Fin l → ℝ))
    (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    IsBilevelFeasibleFCPUnrepaired Q cStar y x z =
      (z = 1 ∧ (∀ i : Fin l, y i = 0 ∨ y i = 1) ∧ IsFollowerFeasibleFCPUnrepaired Q cStar y x z ∧
        ∀ x' z', IsFollowerFeasibleFCPUnrepaired Q cStar y x' z' → z ≤ z') := by rfl

@[simp] theorem isBilevelFeasibleFCPUnrepaired_iff {l : ℕ} {Q : Set (Fin l → ℝ)}
    {cStar : Fin l → Bool} {y x : Fin l → ℝ} {z : ℝ} :
    IsBilevelFeasibleFCPUnrepaired Q cStar y x z ↔
      z = 1 ∧ (∀ i : Fin l, y i = 0 ∨ y i = 1) ∧ IsFollowerFeasibleFCPUnrepaired Q cStar y x z ∧
        ∀ x' z', IsFollowerFeasibleFCPUnrepaired Q cStar y x' z' → z ≤ z' := by rfl

/-- Exact `[0, 1]^2` counterexample showing why omitting `1 - x_i ≥ y_i` for `c^*_i = 0` at
`paper.tex:349` fails (see `README.md` `## Formalization Notes`), while the repaired model succeeds
on `(l = 2, Q₀₁)`. -/
theorem fcp_unrepaired_line349_counterexample :
    let cStar : Fin 2 → Bool := fun _ ↦ false
    let R_all : Unit → (Fin 2 → Bool) → Prop := fun _ _ ↦ True
    IsPolytopeCertRep R_all () Q₀₁ ∧ IsFCPYes R_all () cStar 2 ∧
      (¬ ∃ y x, IsBilevelFeasibleFCPUnrepaired Q₀₁ cStar y x 1) ∧
      (∃ y x, IsBilevelFeasibleFCP Q₀₁ cStar y x 1 ∧ (∑ i : Fin 2, y i) = 2) := by
  intro cStar R_all
  rw [isPolytopeCertRep_iff, isFCPYes_iff]
  refine ⟨⟨isPolytope_pi_Icc_zero_one, fun b ↦ ?_⟩,
    ⟨fun _ ↦ some false, clueSize_le_length _,
      isSatisfyingCert_iff.mpr ⟨trivial, fun _ _ h ↦ Option.some.inj h⟩,
      fun x hx ↦ funext fun i ↦ (isSatisfyingCert_iff.mp hx).2 i false rfl⟩,
    ?_, ?_⟩
  · dsimp only [R_all]; rw [mem_Q₀₁_iff, true_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hbi : b i <;> simp [hbi]
  · rintro ⟨y, x, hbil⟩
    have hbad : IsFollowerFeasibleFCPUnrepaired Q₀₁ cStar y (fun _ : Fin 2 ↦ (1 : ℝ)) 0 := by
      refine ⟨⟨fun _ ↦ zero_le_one, le_rfl⟩, fun i h ↦ by dsimp only [cStar] at h; simp at h, ?_,
        fun _ ↦ Or.inr rfl, Or.inl rfl⟩
      dsimp only [cStar]; simp
    linarith [(isBilevelFeasibleFCPUnrepaired_iff.mp hbil).2.2.2 _ 0 hbad]
  · let y : Fin 2 → ℝ := fun _ ↦ 1; let x : Fin 2 → ℝ := fun _ ↦ 0
    have hfeas : IsFollowerFeasibleFCP Q₀₁ cStar y x 1 := by
      rw [isFollowerFeasibleFCP_iff]
      refine ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, fun i h ↦ by dsimp only [cStar] at h; simp at h,
        fun i _ ↦ by norm_num [y, x], ?_, fun _ ↦ Or.inl rfl, Or.inr rfl⟩
      dsimp only [cStar, x]; simp
    refine ⟨y, x, ?_, by norm_num [y]⟩
    rw [isBilevelFeasibleFCP_iff, mem_followerOptSetFCP_iff]
    refine ⟨rfl, fun _ ↦ Or.inr rfl, hfeas, fun x' z' hfeas' ↦ ?_⟩
    obtain ⟨_, _, h0, hNG, hx'01, hz'01⟩ := isFollowerFeasibleFCP_iff.mp hfeas'
    rcases hz'01 with rfl | rfl
    · have hx'0 : ∀ i : Fin 2, x' i = 0 := fun i ↦ by
        have hle := h0 i rfl; rcases hx'01 i with hzero | hone
        · exact hzero
        · norm_num [y, hone] at hle
      dsimp only [cStar] at hNG; simp [hx'0] at hNG; linarith
    · exact le_rfl

/-- Intended-domain witness for `IsBilevelFeasibleFCPUnrepaired` when `c^*_i = 1` on every
coordinate (`Q₀₁` with `cStar = ![true, true]`), confirming that `IsBilevelFeasibleFCPUnrepaired`
is non-vacuous and fails specifically because `1 - x_i ≥ y_i` is omitted when `c^*_i = 0`. -/
theorem exists_isBilevelFeasibleFCPUnrepaired_true :
    ∃ y x, IsBilevelFeasibleFCPUnrepaired Q₀₁ (fun _ : Fin 2 ↦ true) y x 1 := by
  let cStar : Fin 2 → Bool := fun _ ↦ true
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hfeas : IsFollowerFeasibleFCPUnrepaired Q₀₁ cStar y x 1 := by
    rw [isFollowerFeasibleFCPUnrepaired_iff]
    refine ⟨⟨fun _ ↦ zero_le_one, le_rfl⟩, fun _ _ ↦ le_rfl, ?_, fun _ ↦ Or.inr rfl, Or.inr rfl⟩
    dsimp only [cStar, x]; simp
  refine ⟨y, x, isBilevelFeasibleFCPUnrepaired_iff.mpr
    ⟨rfl, fun _ ↦ Or.inr rfl, hfeas, fun x' z' hfeas' ↦ ?_⟩⟩
  obtain ⟨_, h1, hNG, hx'01, hz'01⟩ := isFollowerFeasibleFCPUnrepaired_iff.mp hfeas'
  rcases hz'01 with rfl | rfl
  · have hx'1 : ∀ i : Fin 2, x' i = 1 := fun i ↦ by
      have hle := h1 i rfl; rcases hx'01 i with hzero | hone
      · norm_num [y, hzero] at hle
      · exact hone
    simp [hx'1] at hNG; linarith
  · exact le_rfl

end Papers.arxiv_2305_01697

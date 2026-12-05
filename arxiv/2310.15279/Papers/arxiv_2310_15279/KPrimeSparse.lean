module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.PerturbationLemma

import Papers.arxiv_2310_15279.InverseNormBounds
import Papers.arxiv_2310_15279.KernelProjFormula
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparseness Bounds for Restricted Kernel Projectors `K_B` and `K'` (Section 5.2)

Formalizes the column-restricted kernel projector `kernelProjRestrict`, `kPrime`, `deltaA`,
equation `\eqref{eq:ainv-kprime}`, and parameterized column-subset row-sum bounds
(`EdgeSubsetSparsity`, `sum_abs_kernelProjRestrict_row_le`, and
`sum_abs_kernelProjRestrict_row_le_of_scb_zero`) for Dukes and Nimegeers
(`arXiv:2310.15279v3`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Column-restricted kernel projector `kernelProjRestrict` and `kPrime` -/

/-- Matrix obtained from `kernelProj h w` by keeping columns in `B` and zeroing columns outside
`B`. -/
noncomputable def kernelProjRestrict {h w : ℕ} (B : Finset (SudokuEdge h w)) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  Matrix.of fun e f ↦ if f ∈ B then kernelProj h w e f else 0

lemma kernelProjRestrict_def {h w : ℕ} (B : Finset (SudokuEdge h w)) :
    kernelProjRestrict B = Matrix.of fun e f ↦ if f ∈ B then kernelProj h w e f else 0 := by rfl

@[grind =]
lemma kernelProjRestrict_apply {h w : ℕ} (B : Finset (SudokuEdge h w)) (e f : SudokuEdge h w) :
    kernelProjRestrict B e f = if f ∈ B then kernelProj h w e f else 0 := by rfl

/-- Zeroed-residual-column kernel perturbation `K'` for partial Sudoku `S`, agreeing with `K` on
non-residual columns `E(G_{hw}) \ E(G_S)` and zero on `E(G_S)`. -/
noncomputable def kPrime {h w : ℕ}
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  kernelProjRestrict (Finset.univ \ residualEdgeFinset S)

lemma kPrime_def {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    kPrime S = kernelProjRestrict (Finset.univ \ residualEdgeFinset S) := by rfl

@[grind =]
lemma kPrime_apply {h w : ℕ} (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w)))
    (e f : SudokuEdge h w) :
    kPrime S e f = if f ∈ residualEdgeFinset S then 0 else kernelProj h w e f := by
  simp only [kPrime_def, kernelProjRestrict_apply, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hf : f ∈ residualEdgeFinset S <;> simp [hf]

/-- Full perturbation matrix `ΔA = ΔM + η K'`. -/
noncomputable def deltaA (h w : ℕ) (η : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    Matrix (SudokuEdge h w) (SudokuEdge h w) ℝ :=
  normalMatrixDelta S + η • kPrime S

lemma deltaA_def (h w : ℕ) (η : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    deltaA h w η S = normalMatrixDelta S + η • kPrime S := by rfl

@[grind =]
lemma deltaA_apply (h w : ℕ) (η : ℝ)
    (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (e f : SudokuEdge h w) :
    deltaA h w η S e f = normalMatrixDelta S e f + η * kPrime S e f := by rfl

/-- Right-orthogonality of `normalMatrix h w` and `kernelProjRestrict B`: `M * K_B = 0`. -/
theorem normalMatrix_mul_kernelProjRestrict {h w : ℕ} (B : Finset (SudokuEdge h w)) :
    normalMatrix h w * kernelProjRestrict B = 0 := by
  ext e f; rw [Matrix.zero_apply, Matrix.mul_apply]
  by_cases hf : f ∈ B
  · calc ∑ g : SudokuEdge h w, normalMatrix h w e g * kernelProjRestrict B g f
        = ∑ g : SudokuEdge h w, normalMatrix h w e g * kernelProj h w g f := by
          refine Finset.sum_congr rfl fun g _ ↦ by simp [kernelProjRestrict_apply, hf]
      _ = (normalMatrix h w * kernelProj h w) e f := by rw [Matrix.mul_apply]
      _ = 0 := by rw [normalMatrix_mul_kernelProj, Matrix.zero_apply]
  · simp [kernelProjRestrict_apply, hf]

/-- Left absorption of `kernelProjRestrict B` by `kernelProj h w`: `K * K_B = K_B`. -/
theorem kernelProj_mul_kernelProjRestrict {h w : ℕ} (B : Finset (SudokuEdge h w)) :
    kernelProj h w * kernelProjRestrict B = kernelProjRestrict B := by
  ext e f; rw [Matrix.mul_apply]
  by_cases hf : f ∈ B
  · calc ∑ g : SudokuEdge h w, kernelProj h w e g * kernelProjRestrict B g f
        = ∑ g : SudokuEdge h w, kernelProj h w e g * kernelProj h w g f := by
          refine Finset.sum_congr rfl fun g _ ↦ by simp [kernelProjRestrict_apply, hf]
      _ = (kernelProj h w * kernelProj h w) e f := by rw [Matrix.mul_apply]
      _ = kernelProj h w e f := by rw [kernelProj_mul_self]
      _ = kernelProjRestrict B e f := by simp [kernelProjRestrict_apply, hf]
  · simp [kernelProjRestrict_apply, hf]

/-- Equation `\eqref{eq:ainv-kprime}` for general column subsets: `A⁻¹ * (η K_B) = K_B`. -/
theorem shiftedNormalMatrix_inv_mul_smul_kernelProjRestrict {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {η : ℝ} (hη : η ≠ 0) (B : Finset (SudokuEdge h w)) :
    (shiftedNormalMatrix h w η)⁻¹ * (η • kernelProjRestrict B) = kernelProjRestrict B := by
  have hA : shiftedNormalMatrix h w η * kernelProjRestrict B = η • kernelProjRestrict B := by
    rw [shiftedNormalMatrix_def, Matrix.add_mul, normalMatrix_mul_kernelProjRestrict, zero_add,
      Matrix.smul_mul, kernelProj_mul_kernelProjRestrict]
  have hdet : IsUnit (shiftedNormalMatrix h w η).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedNormalMatrix hh hw hη)
  rw [← hA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Equation `\eqref{eq:ainv-kprime}`: `(M + η K)⁻¹ * (η K') = K'` for `h, w ≥ 2`, `η ≠ 0`. -/
theorem shiftedNormalMatrix_inv_mul_smul_kPrime {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {η : ℝ} (hη : η ≠ 0) (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (shiftedNormalMatrix h w η)⁻¹ * (η • kPrime S) = kPrime S :=
  shiftedNormalMatrix_inv_mul_smul_kernelProjRestrict hh hw hη _

/-- Matrix identity `(M + η K)⁻¹ * ΔA = (M + η K)⁻¹ * ΔM + K'` for `h, w ≥ 2`, `η ≠ 0`. -/
theorem shiftedNormalMatrix_inv_mul_deltaA_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {η : ℝ} (hη : η ≠ 0) (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) :
    (shiftedNormalMatrix h w η)⁻¹ * deltaA h w η S =
      (shiftedNormalMatrix h w η)⁻¹ * normalMatrixDelta S + kPrime S := by
  rw [deltaA_def, Matrix.mul_add, shiftedNormalMatrix_inv_mul_smul_kPrime hh hw hη S]

/-! ### Parameterized edge-subset sparsity and residual-complement bridge -/

/-- Parameterized sparsity specification for a column subset `B : Finset (SudokuEdge h w)`: bounds
the number of edges of `B` in each row/col/box/bundle/symbol class in terms of `(e1, erb, ecb)`. -/
structure EdgeSubsetSparsity {h w : ℕ} (B : Finset (SudokuEdge h w))
    (e1 erb ecb : ℝ) : Prop where
  /-- Nonnegativity of the single-line density parameter `e1`. -/
  he1 : 0 ≤ e1
  /-- Nonnegativity of the row-bundle symbol density parameter `erb`. -/
  herb : 0 ≤ erb
  /-- Nonnegativity of the column-bundle symbol density parameter `ecb`. -/
  hecb : 0 ≤ ecb
  /-- Bound on `rc` edges of `B` in each row `i`. -/
  rc_row : ∀ i, ((Finset.univ.filter (fun j ↦ SudokuEdge.rc i j ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on `rc` edges of `B` in each column `j`. -/
  rc_col : ∀ j, ((Finset.univ.filter (fun i ↦ SudokuEdge.rc i j ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on `rc` edges of `B` in each box `ℓ`. -/
  rc_box : ∀ ℓ, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
    sudokuBox p.1 p.2 = ℓ ∧ SudokuEdge.rc p.1 p.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on `rc` edges of `B` in each row bundle `p`. -/
  rc_rb : ∀ p, ((Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
    rowBundle ij.1 = p ∧ SudokuEdge.rc ij.1 ij.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * h
  /-- Bound on `rc` edges of `B` in each column bundle `q`. -/
  rc_cb : ∀ q, ((Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
    colBundle ij.2 = q ∧ SudokuEdge.rc ij.1 ij.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * w
  /-- Bound on all `rc` edges in `B`. -/
  rc_all : ((Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
    SudokuEdge.rc ij.1 ij.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2
  /-- Bound on `rs` edges of `B` in each row `i`. -/
  rs_row : ∀ i, ((Finset.univ.filter (fun k ↦ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on `rs` edges of `B` in each row bundle `p`. -/
  rs_rb : ∀ p, ((Finset.univ.filter (fun ik : Fin (h * w) × Fin (h * w) ↦
    rowBundle ik.1 = p ∧ SudokuEdge.rs ik.1 ik.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * h
  /-- Bound on `rs` edges of `B` for symbol `k` in each row bundle `p`. -/
  rs_srb : ∀ p k, ((Finset.univ.filter (fun i ↦
    rowBundle i = p ∧ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤ erb * (h : ℕ)
  /-- Bound on `rs` edges of `B` for each symbol `k`. -/
  rs_sym : ∀ k, ((Finset.univ.filter (fun i ↦ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on all `rs` edges in `B`. -/
  rs_all : ((Finset.univ.filter (fun ik : Fin (h * w) × Fin (h * w) ↦
    SudokuEdge.rs ik.1 ik.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2
  /-- Bound on `cs` edges of `B` in each column `j`. -/
  cs_col : ∀ j, ((Finset.univ.filter (fun k ↦ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on `cs` edges of `B` in each column bundle `q`. -/
  cs_cb : ∀ q, ((Finset.univ.filter (fun jk : Fin (h * w) × Fin (h * w) ↦
    colBundle jk.1 = q ∧ SudokuEdge.cs jk.1 jk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * w
  /-- Bound on `cs` edges of `B` for symbol `k` in each column bundle `q`. -/
  cs_scb : ∀ q k, ((Finset.univ.filter (fun j ↦
    colBundle j = q ∧ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤ ecb * (w : ℕ)
  /-- Bound on `cs` edges of `B` for each symbol `k`. -/
  cs_sym : ∀ k, ((Finset.univ.filter (fun j ↦ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on all `cs` edges in `B`. -/
  cs_all : ((Finset.univ.filter (fun jk : Fin (h * w) × Fin (h * w) ↦
    SudokuEdge.cs jk.1 jk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2
  /-- Bound on `bs` edges of `B` in each box `ℓ`. -/
  bs_box : ∀ ℓ, ((Finset.univ.filter (fun k ↦ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on `bs` edges of `B` in each box row bundle `p`. -/
  bs_brb : ∀ p, ((Finset.univ.filter (fun ℓk : Fin (h * w) × Fin (h * w) ↦
    boxRowBundle ℓk.1 = p ∧ SudokuEdge.bs ℓk.1 ℓk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * h
  /-- Bound on `bs` edges of `B` in each box column bundle `q`. -/
  bs_bcb : ∀ q, ((Finset.univ.filter (fun ℓk : Fin (h * w) × Fin (h * w) ↦
    boxColBundle ℓk.1 = q ∧ SudokuEdge.bs ℓk.1 ℓk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * w
  /-- Bound on `bs` edges of `B` for symbol `k` in each box row bundle `p`. -/
  bs_srb : ∀ p k, ((Finset.univ.filter (fun ℓ ↦
    boxRowBundle ℓ = p ∧ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ erb * (h : ℕ)
  /-- Bound on `bs` edges of `B` for symbol `k` in each box column bundle `q`. -/
  bs_scb : ∀ q k, ((Finset.univ.filter (fun ℓ ↦
    boxColBundle ℓ = q ∧ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ ecb * (w : ℕ)
  /-- Bound on `bs` edges of `B` for each symbol `k`. -/
  bs_sym : ∀ k, ((Finset.univ.filter (fun ℓ ↦ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)
  /-- Bound on all `bs` edges in `B`. -/
  bs_all : ((Finset.univ.filter (fun ℓk : Fin (h * w) × Fin (h * w) ↦
    SudokuEdge.bs ℓk.1 ℓk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2

private lemma card_filter_le_of_surj_option {α β : Type*} [Fintype α]
    {P : α → Prop} [DecidablePred P] {t : Finset β} (g : β → Option α)
    (hsurj : ∀ a, P a → ∃ b ∈ t, g b = some a) :
    ((Finset.univ.filter P).card : ℝ) ≤ (t.card : ℝ) := by
  classical
  have hsub : (Finset.univ.filter P).image some ⊆ t.image g := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hgb⟩ := hsurj a (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨b, hb, hgb⟩
  exact Nat.cast_le.mpr <| calc (Finset.univ.filter P).card
      = ((Finset.univ.filter P).image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective α)).symm
    _ ≤ (t.image g).card := Finset.card_le_card hsub
    _ ≤ t.card := Finset.card_image_le

private lemma card_filter_prod_fst_le {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} [DecidablePred P] {Q : α → β → Prop} [∀ a, DecidablePred (Q a)] {C : ℝ}
    (hC : ∀ a, P a → ((Finset.univ.filter (Q a)).card : ℝ) ≤ C) :
    ((Finset.univ.filter (fun p : α × β ↦ P p.1 ∧ Q p.1 p.2)).card : ℝ) ≤
      ((Finset.univ.filter P).card : ℝ) * C := by
  classical
  have hcard : (Finset.univ.filter (fun p : α × β ↦ P p.1 ∧ Q p.1 p.2)).card =
      ∑ a ∈ Finset.univ.filter P, (Finset.univ.filter (Q a)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.univ.filter P) (g := Prod.fst)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun b hb ↦ ⟨(a, b), ?_, rfl⟩)
    · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2 ▸ h1.2⟩
    · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩, rfl⟩
  rw [hcard, Nat.cast_sum]
  calc ∑ a ∈ Finset.univ.filter P, ((Finset.univ.filter (Q a)).card : ℝ)
      ≤ ∑ _a ∈ Finset.univ.filter P, C := Finset.sum_le_sum fun a ha ↦
        hC a (Finset.mem_filter.mp ha).2
    _ = ((Finset.univ.filter P).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma card_bundle_prod_le {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} [DecidablePred P] {Q : α → β → Prop} [∀ a, DecidablePred (Q a)]
    {m : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hP : ((Finset.univ.filter P).card : ℝ) ≤ (m : ℕ))
    (hQ : ∀ a, ((Finset.univ.filter (Q a)).card : ℝ) ≤ C) :
    ((Finset.univ.filter (fun p : α × β ↦ P p.1 ∧ Q p.1 p.2)).card : ℝ) ≤ C * (m : ℕ) :=
  (card_filter_prod_fst_le (fun a _ ↦ hQ a)).trans
    ((mul_le_mul_of_nonneg_right hP hC0).trans (le_of_eq (mul_comm _ _)))

private lemma card_bundle_prod_snd_le {α β : Type*} [Fintype α] [Fintype β]
    {P : β → Prop} [DecidablePred P] {Q : α → β → Prop} [∀ a b, Decidable (Q a b)]
    {m : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hP : ((Finset.univ.filter P).card : ℝ) ≤ (m : ℕ))
    (hQ : ∀ b, ((Finset.univ.filter (fun a ↦ Q a b)).card : ℝ) ≤ C) :
    ((Finset.univ.filter (fun p : α × β ↦ P p.2 ∧ Q p.1 p.2)).card : ℝ) ≤ C * (m : ℕ) := by
  classical
  have heq : (Finset.univ.filter (fun p : α × β ↦ P p.2 ∧ Q p.1 p.2)).card =
      (Finset.univ.filter (fun p : β × α ↦ P p.1 ∧ Q p.2 p.1)).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ by rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  rw [heq]
  exact card_bundle_prod_le (Q := fun b a ↦ Q a b) hC0 hP hQ

private lemma card_filter_univ_prod_le {n : ℕ} {ε : ℝ}
    {Q : Fin n → Fin n → Prop} [∀ a, DecidablePred (Q a)]
    (hQ : ∀ a, ((Finset.univ.filter (Q a)).card : ℝ) ≤ ε * (n : ℕ)) :
    ((Finset.univ.filter (fun p : Fin n × Fin n ↦ Q p.1 p.2)).card : ℝ) ≤ ε * (n : ℕ) ^ 2 := by
  have h1 := card_filter_prod_fst_le (P := fun _ : Fin n ↦ True) (Q := Q) (fun a _ ↦ hQ a)
  simp only [true_and, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
  linarith

private lemma card_filter_fiber_le {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (f : α → γ) {P : α → Prop} [DecidablePred P] {C : ℝ}
    (hC : ∀ c : γ, ((Finset.univ.filter (fun a ↦ f a = c ∧ P a)).card : ℝ) ≤ C) :
    ((Finset.univ.filter P).card : ℝ) ≤ (Fintype.card γ : ℝ) * C := by
  classical
  have hcard : (Finset.univ.filter P).card =
      ∑ c : γ, (Finset.univ.filter (fun a ↦ f a = c ∧ P a)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset γ)) (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.card_eq_sum_ones, Finset.filter_filter]
    congr 1; ext a; simp [and_comm]
  rw [hcard, Nat.cast_sum]
  calc ∑ c : γ, ((Finset.univ.filter (fun a ↦ f a = c ∧ P a)).card : ℝ)
      ≤ ∑ _c : γ, C := Finset.sum_le_sum fun c _ ↦ hC c
    _ = (Fintype.card γ : ℝ) * C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma card_boxRowBundle_eq_le (h w : ℕ) (p : Fin w) :
    ((Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p)).card : ℝ) ≤ (h : ℕ) := by
  have hle : (Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p)).card ≤
      (Finset.univ : Finset (Fin h)).card := by
    refine Finset.card_le_card_of_injOn boxColBundle (fun _ _ ↦ Finset.mem_univ _)
      fun ℓ₁ h1 ℓ₂ h2 heq ↦ ?_
    have hdiv : ℓ₁.1 / h = ℓ₂.1 / h := by
      simpa only [val_boxRowBundle] using congrArg Fin.val
        ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm)
    have hmod : ℓ₁.1 % h = ℓ₂.1 % h := by simpa only [val_boxColBundle] using congrArg Fin.val heq
    exact Fin.ext (by rw [← Nat.div_add_mod ℓ₁.1 h, ← Nat.div_add_mod ℓ₂.1 h, hdiv, hmod])
  simpa using (Nat.cast_le (α := ℝ)).mpr hle

private lemma card_boxColBundle_eq_le (h w : ℕ) (q : Fin h) :
    ((Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q)).card : ℝ) ≤ (w : ℕ) := by
  have hle : (Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q)).card ≤
      (Finset.univ : Finset (Fin w)).card := by
    refine Finset.card_le_card_of_injOn boxRowBundle (fun _ _ ↦ Finset.mem_univ _)
      fun ℓ₁ h1 ℓ₂ h2 heq ↦ ?_
    have hdiv : ℓ₁.1 / h = ℓ₂.1 / h := by simpa only [val_boxRowBundle] using congrArg Fin.val heq
    have hmod : ℓ₁.1 % h = ℓ₂.1 % h := by
      simpa only [val_boxColBundle] using congrArg Fin.val
        ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm)
    exact Fin.ext (by rw [← Nat.div_add_mod ℓ₁.1 h, ← Nat.div_add_mod ℓ₂.1 h, hdiv, hmod])
  simpa using (Nat.cast_le (α := ℝ)).mpr hle

private lemma card_rowBundle_eq_le (h w : ℕ) (p : Fin w) :
    ((Finset.univ.filter (fun i : Fin (h * w) ↦ rowBundle i = p)).card : ℝ) ≤ (h : ℕ) := by
  rw [← rowsInBundle_def, card_rowsInBundle]

private lemma card_colBundle_eq_le (h w : ℕ) (q : Fin h) :
    ((Finset.univ.filter (fun j : Fin (h * w) ↦ colBundle j = q)).card : ℝ) ≤ (w : ℕ) := by
  rw [← colsInBundle_def, card_colsInBundle]

private lemma edgeSubsetSparsity_rc {h w : ℕ} {e1 : ℝ} (he1 : 0 ≤ e1)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (B : Finset (SudokuEdge h w)) (hB : B = Finset.univ \ residualEdgeFinset S)
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hbox : ∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ e1 * (h * w : ℕ)) :
    (∀ i, ((Finset.univ.filter (fun j ↦ SudokuEdge.rc i j ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (∀ j, ((Finset.univ.filter (fun i ↦ SudokuEdge.rc i j ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (∀ ℓ, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      sudokuBox p.1 p.2 = ℓ ∧ SudokuEdge.rc p.1 p.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (∀ p, ((Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
      rowBundle ij.1 = p ∧ SudokuEdge.rc ij.1 ij.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * h) ∧
    (∀ q, ((Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
      colBundle ij.2 = q ∧ SudokuEdge.rc ij.1 ij.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * w) ∧
    (((Finset.univ.filter (fun ij : Fin (h * w) × Fin (h * w) ↦
      SudokuEdge.rc ij.1 ij.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2) := by
  have hrc_mem : ∀ i j, SudokuEdge.rc i j ∈ B ↔ S i j ≠ none := fun i j ↦ by
    simp [hB, mem_residualEdgeFinset_iff, isResidualEdge_rc]
  have hrc_row : ∀ i, ((Finset.univ.filter (fun j ↦ SudokuEdge.rc i j ∈ B)).card : ℝ) ≤
      e1 * (h * w : ℕ) := fun i ↦ by
    have heq : Finset.univ.filter (fun j ↦ SudokuEdge.rc i j ∈ B) = filledColsInRow S i :=
      Finset.ext fun j ↦ by simp [hrc_mem, mem_filledColsInRow_iff]
    rw [heq]; exact hrow i
  have hrc_col : ∀ j, ((Finset.univ.filter (fun i ↦ SudokuEdge.rc i j ∈ B)).card : ℝ) ≤
      e1 * (h * w : ℕ) := fun j ↦ by
    have heq : Finset.univ.filter (fun i ↦ SudokuEdge.rc i j ∈ B) = filledRowsInCol S j :=
      Finset.ext fun i ↦ by simp [hrc_mem, mem_filledRowsInCol_iff]
    rw [heq]; exact hcol j
  have hrc_box : ∀ ℓ, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      sudokuBox p.1 p.2 = ℓ ∧ SudokuEdge.rc p.1 p.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) := fun ℓ ↦ by
    have heq : Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
        sudokuBox p.1 p.2 = ℓ ∧ SudokuEdge.rc p.1 p.2 ∈ B) = filledCellsInBox S ℓ := by
      ext p; simp [hrc_mem, mem_filledCellsInBox_iff]
    rw [heq]; exact hbox ℓ
  have he1n : 0 ≤ e1 * (h * w : ℕ) := mul_nonneg he1 (Nat.cast_nonneg _)
  refine ⟨hrc_row, hrc_col, hrc_box, ?_, ?_, ?_⟩
  · intro p; convert card_bundle_prod_le (Q := fun i j ↦ SudokuEdge.rc i j ∈ B) he1n
      (card_rowBundle_eq_le h w p) hrc_row
  · intro q; convert card_bundle_prod_snd_le (Q := fun i j ↦ SudokuEdge.rc i j ∈ B) he1n
      (card_colBundle_eq_le h w q) hrc_col
  · convert card_filter_univ_prod_le (Q := fun i j ↦ SudokuEdge.rc i j ∈ B) hrc_row

private lemma edgeSubsetSparsity_rs {h w : ℕ} {e1 erb : ℝ} (he1 : 0 ≤ e1)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (B : Finset (SudokuEdge h w)) (hB : B = Finset.univ \ residualEdgeFinset S)
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsym : ∀ k, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      S p.1 p.2 = some k)).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsrb : ∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ erb * (h : ℕ)) :
    (∀ i, ((Finset.univ.filter (fun k ↦ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (∀ p, ((Finset.univ.filter (fun ik : Fin (h * w) × Fin (h * w) ↦
      rowBundle ik.1 = p ∧ SudokuEdge.rs ik.1 ik.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * h) ∧
    (∀ p k, ((Finset.univ.filter (fun i ↦
      rowBundle i = p ∧ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤ erb * (h : ℕ)) ∧
    (∀ k, ((Finset.univ.filter (fun i ↦ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (((Finset.univ.filter (fun ik : Fin (h * w) × Fin (h * w) ↦
      SudokuEdge.rs ik.1 ik.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2) := by
  have hrs_mem : ∀ i k, SudokuEdge.rs i k ∈ B ↔ ∃ j, S i j = some k := fun i k ↦ by
    simp [hB, mem_residualEdgeFinset_iff, isResidualEdge_rs]
  have hrs_row : ∀ i, ((Finset.univ.filter (fun k ↦ SudokuEdge.rs i k ∈ B)).card : ℝ) ≤
      e1 * (h * w : ℕ) := fun i ↦
    (card_filter_le_of_surj_option (t := filledColsInRow S i) (S i) fun k hk ↦ by
      obtain ⟨j, hj⟩ := (hrs_mem i k).mp hk
      exact ⟨j, mem_filledColsInRow_iff.mpr (by simp [hj]), hj⟩).trans (hrow i)
  have he1n : 0 ≤ e1 * (h * w : ℕ) := mul_nonneg he1 (Nat.cast_nonneg _)
  refine ⟨hrs_row, ?_, ?_, ?_, ?_⟩
  · intro p; convert card_bundle_prod_le (Q := fun i k ↦ SudokuEdge.rs i k ∈ B) he1n
      (card_rowBundle_eq_le h w p) hrs_row
  · refine fun p k ↦ (card_filter_le_of_surj_option (t := symCellsInRowBundle S p k)
      (fun c ↦ some c.1) fun i ⟨hp, hk⟩ ↦ by
        obtain ⟨j, hj⟩ := (hrs_mem i k).mp hk
        exact ⟨(i, j), mem_symCellsInRowBundle_iff.mpr ⟨hp, hj⟩, rfl⟩).trans (hsrb p k)
  · refine fun k ↦ (card_filter_le_of_surj_option
      (t := Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ S p.1 p.2 = some k))
      (fun c ↦ some c.1) fun i hi ↦ by
        obtain ⟨j, hj⟩ := (hrs_mem i k).mp hi
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩).trans (hsym k)
  · convert card_filter_univ_prod_le (Q := fun i k ↦ SudokuEdge.rs i k ∈ B) hrs_row

private lemma edgeSubsetSparsity_cs {h w : ℕ} {e1 ecb : ℝ} (he1 : 0 ≤ e1)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (B : Finset (SudokuEdge h w)) (hB : B = Finset.univ \ residualEdgeFinset S)
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsym : ∀ k, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      S p.1 p.2 = some k)).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hscb : ∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ecb * (w : ℕ)) :
    (∀ j, ((Finset.univ.filter (fun k ↦ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (∀ q, ((Finset.univ.filter (fun jk : Fin (h * w) × Fin (h * w) ↦
      colBundle jk.1 = q ∧ SudokuEdge.cs jk.1 jk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * w) ∧
    (∀ q k, ((Finset.univ.filter (fun j ↦
      colBundle j = q ∧ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤ ecb * (w : ℕ)) ∧
    (∀ k, ((Finset.univ.filter (fun j ↦ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (((Finset.univ.filter (fun jk : Fin (h * w) × Fin (h * w) ↦
      SudokuEdge.cs jk.1 jk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2) := by
  have hcs_mem : ∀ j k, SudokuEdge.cs j k ∈ B ↔ ∃ i, S i j = some k := fun j k ↦ by
    simp [hB, mem_residualEdgeFinset_iff, isResidualEdge_cs]
  have hcs_col : ∀ j, ((Finset.univ.filter (fun k ↦ SudokuEdge.cs j k ∈ B)).card : ℝ) ≤
      e1 * (h * w : ℕ) := fun j ↦
    (card_filter_le_of_surj_option (t := filledRowsInCol S j) (fun i ↦ S i j) fun k hk ↦ by
      obtain ⟨i, hi⟩ := (hcs_mem j k).mp hk
      exact ⟨i, mem_filledRowsInCol_iff.mpr (by simp [hi]), hi⟩).trans (hcol j)
  have he1n : 0 ≤ e1 * (h * w : ℕ) := mul_nonneg he1 (Nat.cast_nonneg _)
  refine ⟨hcs_col, ?_, ?_, ?_, ?_⟩
  · intro q; convert card_bundle_prod_le (Q := fun j k ↦ SudokuEdge.cs j k ∈ B) he1n
      (card_colBundle_eq_le h w q) hcs_col
  · refine fun q k ↦ (card_filter_le_of_surj_option (t := symCellsInColBundle S q k)
      (fun c ↦ some c.2) fun j ⟨hq, hk⟩ ↦ by
        obtain ⟨i, hi⟩ := (hcs_mem j k).mp hk
        exact ⟨(i, j), mem_symCellsInColBundle_iff.mpr ⟨hq, hi⟩, rfl⟩).trans (hscb q k)
  · refine fun k ↦ (card_filter_le_of_surj_option
      (t := Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ S p.1 p.2 = some k))
      (fun c ↦ some c.2) fun j hj ↦ by
        obtain ⟨i, hi⟩ := (hcs_mem j k).mp hj
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩).trans (hsym k)
  · convert card_filter_univ_prod_le (Q := fun j k ↦ SudokuEdge.cs j k ∈ B) hcs_col

private lemma edgeSubsetSparsity_bs {h w : ℕ} {e1 erb ecb : ℝ} (he1 : 0 ≤ e1)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (B : Finset (SudokuEdge h w)) (hB : B = Finset.univ \ residualEdgeFinset S)
    (hbox : ∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsym : ∀ k, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      S p.1 p.2 = some k)).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsrb : ∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ erb * (h : ℕ))
    (hscb : ∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ecb * (w : ℕ)) :
    (∀ ℓ, ((Finset.univ.filter (fun k ↦ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (∀ p, ((Finset.univ.filter (fun ℓk : Fin (h * w) × Fin (h * w) ↦
      boxRowBundle ℓk.1 = p ∧ SudokuEdge.bs ℓk.1 ℓk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * h) ∧
    (∀ q, ((Finset.univ.filter (fun ℓk : Fin (h * w) × Fin (h * w) ↦
      boxColBundle ℓk.1 = q ∧ SudokuEdge.bs ℓk.1 ℓk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) * w) ∧
    (∀ p k, ((Finset.univ.filter (fun ℓ ↦
      boxRowBundle ℓ = p ∧ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ erb * (h : ℕ)) ∧
    (∀ q k, ((Finset.univ.filter (fun ℓ ↦
      boxColBundle ℓ = q ∧ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ ecb * (w : ℕ)) ∧
    (∀ k, ((Finset.univ.filter (fun ℓ ↦ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ)) ∧
    (((Finset.univ.filter (fun ℓk : Fin (h * w) × Fin (h * w) ↦
      SudokuEdge.bs ℓk.1 ℓk.2 ∈ B)).card : ℝ) ≤ e1 * (h * w : ℕ) ^ 2) := by
  have hbs_mem : ∀ ℓ k, SudokuEdge.bs ℓ k ∈ B ↔ ∃ p ∈ boxCells ℓ, S p.1 p.2 = some k :=
    fun ℓ k ↦ by simp [hB, mem_residualEdgeFinset_iff, isResidualEdge_bs]
  have hbs_box : ∀ ℓ, ((Finset.univ.filter (fun k ↦ SudokuEdge.bs ℓ k ∈ B)).card : ℝ) ≤
      e1 * (h * w : ℕ) := fun ℓ ↦
    (card_filter_le_of_surj_option (t := filledCellsInBox S ℓ) (fun c ↦ S c.1 c.2) fun k hk ↦ by
      obtain ⟨c, hc, hck⟩ := (hbs_mem ℓ k).mp hk
      exact ⟨c, mem_filledCellsInBox_iff.mpr ⟨mem_boxCells_iff.mp hc, by simp [hck]⟩, hck⟩).trans
      (hbox ℓ)
  have he1n : 0 ≤ e1 * (h * w : ℕ) := mul_nonneg he1 (Nat.cast_nonneg _)
  refine ⟨hbs_box, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; convert card_bundle_prod_le (Q := fun ℓ k ↦ SudokuEdge.bs ℓ k ∈ B) he1n
      (card_boxRowBundle_eq_le h w p) hbs_box
  · intro q; convert card_bundle_prod_le (Q := fun ℓ k ↦ SudokuEdge.bs ℓ k ∈ B) he1n
      (card_boxColBundle_eq_le h w q) hbs_box
  · refine fun p k ↦ (card_filter_le_of_surj_option (t := symCellsInRowBundle S p k)
      (fun c ↦ some (sudokuBox c.1 c.2)) fun ℓ ⟨hp, hk⟩ ↦ by
        obtain ⟨c, hc, hck⟩ := (hbs_mem ℓ k).mp hk
        have hbx : sudokuBox c.1 c.2 = ℓ := mem_boxCells_iff.mp hc
        exact ⟨c, mem_symCellsInRowBundle_iff.mpr
          ⟨(boxRowBundle_sudokuBox c.1 c.2).symm.trans (hbx ▸ hp), hck⟩, congrArg some hbx⟩).trans
      (hsrb p k)
  · refine fun q k ↦ (card_filter_le_of_surj_option (t := symCellsInColBundle S q k)
      (fun c ↦ some (sudokuBox c.1 c.2)) fun ℓ ⟨hq, hk⟩ ↦ by
        obtain ⟨c, hc, hck⟩ := (hbs_mem ℓ k).mp hk
        have hbx : sudokuBox c.1 c.2 = ℓ := mem_boxCells_iff.mp hc
        exact ⟨c, mem_symCellsInColBundle_iff.mpr
          ⟨(boxColBundle_sudokuBox c.1 c.2).symm.trans (hbx ▸ hq), hck⟩, congrArg some hbx⟩).trans
      (hscb q k)
  · refine fun k ↦ (card_filter_le_of_surj_option
      (t := Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ S p.1 p.2 = some k))
      (fun c ↦ some (sudokuBox c.1 c.2)) fun ℓ hℓ ↦ by
        obtain ⟨c, hc, hck⟩ := (hbs_mem ℓ k).mp hℓ
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩,
          congrArg some (mem_boxCells_iff.mp hc)⟩).trans (hsym k)
  · convert card_filter_univ_prod_le (Q := fun ℓ k ↦ SudokuEdge.bs ℓ k ∈ B) hbs_box

/-- General sparsity constructor on `Finset.univ \ residualEdgeFinset S` from separate row/col/box,
global-symbol, row-bundle-symbol, and column-bundle-symbol bounds. -/
theorem edgeSubsetSparsity_compl_residual_general {h w : ℕ} {e1 erb ecb : ℝ}
    (he1 : 0 ≤ e1) (herb : 0 ≤ erb) (hecb : 0 ≤ ecb)
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hrow : ∀ i, ((filledColsInRow S i).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hcol : ∀ j, ((filledRowsInCol S j).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hbox : ∀ ℓ, ((filledCellsInBox S ℓ).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsym : ∀ k, ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦
      S p.1 p.2 = some k)).card : ℝ) ≤ e1 * (h * w : ℕ))
    (hsrb : ∀ p k, ((symCellsInRowBundle S p k).card : ℝ) ≤ erb * (h : ℕ))
    (hscb : ∀ q k, ((symCellsInColBundle S q k).card : ℝ) ≤ ecb * (w : ℕ)) :
    EdgeSubsetSparsity (Finset.univ \ residualEdgeFinset S) e1 erb ecb := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := edgeSubsetSparsity_rc he1 _ rfl hrow hcol hbox
  obtain ⟨s1, s2, s3, s4, s5⟩ := edgeSubsetSparsity_rs he1 _ rfl hrow hsym hsrb
  obtain ⟨c1, c2, c3, c4, c5⟩ := edgeSubsetSparsity_cs he1 _ rfl hcol hsym hscb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := edgeSubsetSparsity_bs he1 _ rfl hbox hsym hsrb hscb
  exact ⟨he1, herb, hecb, r1, r2, r3, r4, r5, r6, s1, s2, s3, s4, s5,
    c1, c2, c3, c4, c5, b1, b2, b3, b4, b5, b6, b7⟩

/-- Every `ε`-dense partial Sudoku array `S` (with `0 ≤ ε`) yields `EdgeSubsetSparsity` with
parameters `(ε, ε, ε)` on the non-residual edge set `Finset.univ \ residualEdgeFinset S`. -/
theorem edgeSubsetSparsity_compl_residual {h w : ℕ} {ε : ℝ}
    {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}
    (hdense : IsEpsDenseSudoku ε S) (hε : 0 ≤ ε) :
    EdgeSubsetSparsity (Finset.univ \ residualEdgeFinset S) ε ε ε := by
  obtain ⟨hrow, hcol, hbox, hsrb, hscb⟩ := isEpsDenseSudoku_iff.mp hdense
  refine edgeSubsetSparsity_compl_residual_general hε hε hε hrow hcol hbox (fun k ↦ ?_) hsrb hscb
  refine (card_filter_fiber_le (fun p : Fin (h * w) × Fin (h * w) ↦ rowBundle p.1)
    (C := ε * (h : ℕ)) (fun p ↦ by
      have heq : Finset.univ.filter (fun c : Fin (h * w) × Fin (h * w) ↦
          rowBundle c.1 = p ∧ S c.1 c.2 = some k) = symCellsInRowBundle S p k :=
        Finset.ext fun c ↦ by simp [mem_symCellsInRowBundle_iff]
      rw [heq]; exact hsrb p k)).trans ?_
  simp only [Fintype.card_fin, Nat.cast_mul]; linarith

/-! ### Relation characterization helpers and restricted relation degrees `degSub` -/

private lemma eqBit_val_zero {α : Type*} [DecidableEq α] (x y : α) (h : (eqBit x y).1 = 0) :
    x = y := by
  have h' : eqBit x y = 0 := Fin.ext h; rw [eqBit_def] at h'; split_ifs at h' <;> simp_all

private lemma rowRel_val_zero {h w : ℕ} (i₁ i₂ : Fin (h * w)) (h : (rowRel i₁ i₂).1 = 0) :
    i₁ = i₂ := by
  have h' : rowRel i₁ i₂ = 0 := Fin.ext h; rw [rowRel_def] at h'; split_ifs at h' <;> simp_all

private lemma rowRel_val_one {h w : ℕ} (i₁ i₂ : Fin (h * w)) (h : (rowRel i₁ i₂).1 = 1) :
    rowBundle i₂ = rowBundle i₁ := by
  have h' : rowRel i₁ i₂ = 1 := Fin.ext h; rw [rowRel_def] at h'; split_ifs at h' <;> simp_all

private lemma rowRel_lt_two {h w : ℕ} (i₁ i₂ : Fin (h * w)) (h : (rowRel i₁ i₂).1 < 2) :
    rowBundle i₁ = rowBundle i₂ := by
  rw [rowRel_def] at h; split_ifs at h with h1 h2
  <;> [exact congrArg rowBundle h1; exact h2; exact absurd h (by decide)]

private lemma colRel_val_zero {h w : ℕ} (j₁ j₂ : Fin (h * w)) (h : (colRel j₁ j₂).1 = 0) :
    j₁ = j₂ := by
  have h' : colRel j₁ j₂ = 0 := Fin.ext h; rw [colRel_def] at h'; split_ifs at h' <;> simp_all

private lemma colRel_val_one {h w : ℕ} (j₁ j₂ : Fin (h * w)) (h : (colRel j₁ j₂).1 = 1) :
    colBundle j₂ = colBundle j₁ := by
  have h' : colRel j₁ j₂ = 1 := Fin.ext h; rw [colRel_def] at h'; split_ifs at h' <;> simp_all

private lemma colRel_lt_two {h w : ℕ} (j₁ j₂ : Fin (h * w)) (h : (colRel j₁ j₂).1 < 2) :
    colBundle j₁ = colBundle j₂ := by
  rw [colRel_def] at h; split_ifs at h with h1 h2
  <;> [exact congrArg colBundle h1; exact h2; exact absurd h (by decide)]

private lemma boxRel_val_zero {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) (h : (boxRel ℓ₁ ℓ₂).1 = 0) :
    ℓ₁ = ℓ₂ := by
  have h' : boxRel ℓ₁ ℓ₂ = 0 := Fin.ext h; rw [boxRel_def] at h'; split_ifs at h' <;> simp_all

private lemma boxRel_val_one {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) (h : (boxRel ℓ₁ ℓ₂).1 = 1) :
    boxRowBundle ℓ₂ = boxRowBundle ℓ₁ := by
  have h' : boxRel ℓ₁ ℓ₂ = 1 := Fin.ext h; rw [boxRel_def] at h'; split_ifs at h' <;> simp_all

private lemma boxRel_val_two {h w : ℕ} (ℓ₁ ℓ₂ : Fin (h * w)) (h : (boxRel ℓ₁ ℓ₂).1 = 2) :
    boxColBundle ℓ₂ = boxColBundle ℓ₁ := by
  have h' : boxRel ℓ₁ ℓ₂ = 2 := Fin.ext h; rw [boxRel_def] at h'; split_ifs at h' <;> simp_all

private noncomputable def degSub {h w : ℕ} (B : Finset (SudokuEdge h w))
    (e : SudokuEdge h w) (r : Fin 69) : ℝ :=
  (((B.filter (fun f ↦ edgeRelIdx e f = r)).card : ℕ) : ℝ)

private lemma degSub_nonneg {h w : ℕ} (B : Finset (SudokuEdge h w))
    (e : SudokuEdge h w) (r : Fin 69) : 0 ≤ degSub B e r := by
  dsimp only [degSub]; positivity

private lemma degSub_eq_zero_of_forall {h w : ℕ} {B : Finset (SudokuEdge h w)}
    {e : SudokuEdge h w} {r : Fin 69} (h : ∀ f ∈ B, edgeRelIdx e f ≠ r) :
    degSub B e r = 0 := by
  dsimp only [degSub]
  rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h), Nat.cast_zero]

private lemma degSub_diag_le {h w : ℕ} {B : Finset (SudokuEdge h w)}
    {e : SudokuEdge h w} {r : Fin 69} (h : ∀ f ∈ B, edgeRelIdx e f = r → f = e) :
    degSub B e r ≤ if e ∈ B then (1 : ℝ) else 0 := by
  dsimp only [degSub]
  split_ifs with he
  · exact_mod_cast Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦
      (h f₁ (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₁).2).trans
        (h f₂ (Finset.mem_filter.mp hf₂).1 (Finset.mem_filter.mp hf₂).2).symm
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf hidx ↦
      he (h f hf hidx ▸ hf)), Nat.cast_zero]

private lemma degSub_le_filter {h w : ℕ} {α : Type*} [Fintype α]
    {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w} {r : Fin 69}
    {Q : α → Prop} [DecidablePred Q] (g : α → SudokuEdge h w)
    (hcov : ∀ f ∈ B, edgeRelIdx e f = r → ∃ a, Q a ∧ g a = f) :
    degSub B e r ≤ ((Finset.univ.filter Q).card : ℝ) := by
  classical
  dsimp only [degSub]
  refine (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_image_le (f := g)))
  obtain ⟨a, ha, hga⟩ := hcov f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hga⟩

private lemma degSub_add_le_filter {h w : ℕ} {α : Type*} [Fintype α]
    {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w} {r₁ r₂ : Fin 69} (hne : r₁ ≠ r₂)
    {Q : α → Prop} [DecidablePred Q] (g : α → SudokuEdge h w)
    (hcov : ∀ f ∈ B, edgeRelIdx e f = r₁ ∨ edgeRelIdx e f = r₂ → ∃ a, Q a ∧ g a = f) :
    degSub B e r₁ + degSub B e r₂ ≤ ((Finset.univ.filter Q).card : ℝ) := by
  classical
  dsimp only [degSub]
  have hdisj : Disjoint (B.filter (fun f ↦ edgeRelIdx e f = r₁))
      (B.filter (fun f ↦ edgeRelIdx e f = r₂)) :=
    Finset.disjoint_left.mpr fun f h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj]
  refine (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_image_le (f := g)))
  obtain ⟨a, ha, hga⟩ : ∃ a, Q a ∧ g a = f := by
    rcases Finset.mem_union.mp hf with h1 | h2
    · exact hcov f (Finset.mem_filter.mp h1).1 (Or.inl (Finset.mem_filter.mp h1).2)
    · exact hcov f (Finset.mem_filter.mp h2).1 (Or.inr (Finset.mem_filter.mp h2).2)
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hga⟩

private lemma degSub_add3_le_filter {h w : ℕ} {α : Type*} [Fintype α]
    {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w} {r₁ r₂ r₃ : Fin 69}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    {Q : α → Prop} [DecidablePred Q] (g : α → SudokuEdge h w)
    (hcov : ∀ f ∈ B,
      edgeRelIdx e f = r₁ ∨ edgeRelIdx e f = r₂ ∨ edgeRelIdx e f = r₃ → ∃ a, Q a ∧ g a = f) :
    degSub B e r₁ + degSub B e r₂ + degSub B e r₃ ≤ ((Finset.univ.filter Q).card : ℝ) := by
  classical
  dsimp only [degSub]
  let F1 := B.filter (fun f ↦ edgeRelIdx e f = r₁)
  let F2 := B.filter (fun f ↦ edgeRelIdx e f = r₂)
  let F3 := B.filter (fun f ↦ edgeRelIdx e f = r₃)
  have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun f ha hb ↦
    h12 ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hd123 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_left.mpr fun f ha hb ↦ by
    rcases Finset.mem_union.mp ha with ha' | ha'
    · exact h13 ((Finset.mem_filter.mp ha').2.symm.trans (Finset.mem_filter.mp hb).2)
    · exact h23 ((Finset.mem_filter.mp ha').2.symm.trans (Finset.mem_filter.mp hb).2)
  change (F1.card : ℝ) + F2.card + F3.card ≤ _
  rw [← Nat.cast_add, ← Nat.cast_add, ← Finset.card_union_of_disjoint hd12,
    ← Finset.card_union_of_disjoint hd123]
  refine (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_image_le (f := g)))
  obtain ⟨a, ha, hga⟩ : ∃ a, Q a ∧ g a = f := by
    rcases Finset.mem_union.mp hf with h12' | h3
    · rcases Finset.mem_union.mp h12' with h1 | h2
      · exact hcov f (Finset.mem_filter.mp h1).1 (Or.inl (Finset.mem_filter.mp h1).2)
      · exact hcov f (Finset.mem_filter.mp h2).1 (Or.inr (Or.inl (Finset.mem_filter.mp h2).2))
    · exact hcov f (Finset.mem_filter.mp h3).1 (Or.inr (Or.inr (Finset.mem_filter.mp h3).2))
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hga⟩

private abbrev pairRC {h w : ℕ} (p : Fin (h * w) × Fin (h * w)) : SudokuEdge h w := .rc p.1 p.2
private abbrev pairRS {h w : ℕ} (p : Fin (h * w) × Fin (h * w)) : SudokuEdge h w := .rs p.1 p.2
private abbrev pairCS {h w : ℕ} (p : Fin (h * w) × Fin (h * w)) : SudokuEdge h w := .cs p.1 p.2
private abbrev pairBS {h w : ℕ} (p : Fin (h * w) × Fin (h * w)) : SudokuEdge h w := .bs p.1 p.2

private lemma sum_abs_kernelProjRestrict_row_eq {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (B : Finset (SudokuEdge h w)) (e : SudokuEdge h w) :
    ∑ f : SudokuEdge h w, |kernelProjRestrict B e f| =
      (1 / (12 * (h * w : ℝ) ^ 2)) * ∑ r : Fin 69, degSub B e r * |kCoeff h w r| := by
  have hc0 : (0 : ℝ) < 12 * (h * w : ℝ) ^ 2 := by positivity
  have hterm : ∀ f : SudokuEdge h w, |kernelProjRestrict B e f| =
      if f ∈ B then |kCoeff h w (edgeRelIdx e f)| / (12 * (h * w : ℝ) ^ 2) else 0 := fun f ↦ by
    rw [kernelProjRestrict_apply]
    split_ifs with hf
    · rw [kernelProj_apply hh hw, abs_div, abs_of_pos hc0]
    · exact abs_zero
  simp_rw [hterm, ← Finset.sum_filter (s := Finset.univ) (p := fun f ↦ f ∈ B)]
  have hf_eq : Finset.univ.filter (fun f : SudokuEdge h w ↦ f ∈ B) = B := by ext f; simp
  rw [hf_eq, ← Finset.sum_fiberwise_of_maps_to (s := B) (t := (Finset.univ : Finset (Fin 69)))
    (g := fun f ↦ edgeRelIdx e f) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2], Finset.sum_const,
    nsmul_eq_mul, degSub]; ring

private lemma sum_degSub_eq_active {h w : ℕ} (B : Finset (SudokuEdge h w))
    (e : SudokuEdge h w) (S : Finset (Fin 69)) (hact : ∀ f : SudokuEdge h w, edgeRelIdx e f ∈ S) :
    ∑ r : Fin 69, degSub B e r * |kCoeff h w r| =
      ∑ r ∈ S, degSub B e r * |kCoeff h w r| := by
  refine (Finset.sum_subset (Finset.subset_univ S) fun r _ hr ↦ ?_).symm
  rw [degSub_eq_zero_of_forall fun f _ hidx ↦ hr (by rw [← hidx]; exact hact f), zero_mul]

private lemma exists_nonneg_shift_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℝ, 0 ≤ a ∧ (n : ℝ) = 2 + a :=
  ⟨(n : ℝ) - 2, by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith, by ring⟩

private lemma mul_kCoeff_le {h w : ℕ} {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w}
    {r : Fin 69} {y : ℝ} (hbd : degSub B e r ≤ y) :
    degSub B e r * |kCoeff h w r| ≤ y * |kCoeff h w r| :=
  mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma diag_kCoeff_le {h w : ℕ} {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w}
    {r : Fin 69} {b C : ℝ} (hbd : degSub B e r ≤ b) (hb : 0 ≤ b) (hc : |kCoeff h w r| ≤ C) :
    degSub B e r * |kCoeff h w r| ≤ b * C :=
  (mul_kCoeff_le hbd).trans (mul_le_mul_of_nonneg_left hc hb)

/-! ### Active relation sets and row-wise `degSub` bounds for `rc`, `rs`, `cs`, `bs` -/

private def rcActive : Finset (Fin 69) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
   ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩,
   ⟨11, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨37, by decide⟩,
   ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩}

private def rsActive : Finset (Fin 69) :=
  {⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩,
   ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨27, by decide⟩,
   ⟨28, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩}

private def csActive : Finset (Fin 69) :=
  {⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩,
   ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩,
   ⟨36, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩}

private def bsActive : Finset (Fin 69) :=
  {⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨49, by decide⟩,
   ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨57, by decide⟩, ⟨58, by decide⟩,
   ⟨59, by decide⟩, ⟨60, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩,
   ⟨64, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩, ⟨68, by decide⟩}

private lemma mem_rcActive {h w : ℕ} (i₁ j₁ : Fin (h * w)) (f : SudokuEdge h w) :
    edgeRelIdx (.rc i₁ j₁) f ∈ rcActive := by
  cases f with
  | rc _ _ =>
    simp only [edgeRelIdx_rc_rc]
    exact (show ∀ a b : Fin 3, ⟨3 * a.1 + b.1, by omega⟩ ∈ rcActive by decide) _ _
  | rs _ _ =>
    simp only [edgeRelIdx_rc_rs]
    exact (show ∀ a : Fin 3, ⟨9 + a.1, by omega⟩ ∈ rcActive by decide) _
  | cs _ _ =>
    simp only [edgeRelIdx_rc_cs]
    exact (show ∀ b : Fin 3, ⟨21 + b.1, by omega⟩ ∈ rcActive by decide) _
  | bs _ _ =>
    simp only [edgeRelIdx_rc_bs]
    exact (show ∀ c : Fin 4, ⟨37 + c.1, by omega⟩ ∈ rcActive by decide) _

private lemma mem_rsActive {h w : ℕ} (i₁ k₁ : Fin (h * w)) (f : SudokuEdge h w) :
    edgeRelIdx (.rs i₁ k₁) f ∈ rsActive := by
  cases f with
  | rc _ _ =>
    simp only [edgeRelIdx_rs_rc]
    exact (show ∀ a : Fin 3, ⟨12 + a.1, by omega⟩ ∈ rsActive by decide) _
  | rs _ _ =>
    simp only [edgeRelIdx_rs_rs]
    exact (show ∀ (a : Fin 3) (b : Fin 2), ⟨15 + 2 * a.1 + b.1, by omega⟩ ∈ rsActive by decide) _ _
  | cs _ _ =>
    simp only [edgeRelIdx_rs_cs]
    exact (show ∀ b : Fin 2, ⟨27 + b.1, by omega⟩ ∈ rsActive by decide) _
  | bs _ _ =>
    simp only [edgeRelIdx_rs_bs]
    exact (show ∀ a b : Fin 2, ⟨45 + 2 * a.1 + b.1, by omega⟩ ∈ rsActive by decide) _ _

private lemma mem_csActive {h w : ℕ} (j₁ k₁ : Fin (h * w)) (f : SudokuEdge h w) :
    edgeRelIdx (.cs j₁ k₁) f ∈ csActive := by
  cases f with
  | rc _ _ =>
    simp only [edgeRelIdx_cs_rc]
    exact (show ∀ a : Fin 3, ⟨24 + a.1, by omega⟩ ∈ csActive by decide) _
  | rs _ _ =>
    simp only [edgeRelIdx_cs_rs]
    exact (show ∀ b : Fin 2, ⟨29 + b.1, by omega⟩ ∈ csActive by decide) _
  | cs _ _ =>
    simp only [edgeRelIdx_cs_cs]
    exact (show ∀ (a : Fin 3) (b : Fin 2), ⟨31 + 2 * a.1 + b.1, by omega⟩ ∈ csActive by decide) _ _
  | bs _ _ =>
    simp only [edgeRelIdx_cs_bs]
    exact (show ∀ a b : Fin 2, ⟨53 + 2 * a.1 + b.1, by omega⟩ ∈ csActive by decide) _ _

private lemma mem_bsActive {h w : ℕ} (ℓ₁ k₁ : Fin (h * w)) (f : SudokuEdge h w) :
    edgeRelIdx (.bs ℓ₁ k₁) f ∈ bsActive := by
  cases f with
  | rc _ _ =>
    simp only [edgeRelIdx_bs_rc]
    exact (show ∀ a : Fin 4, ⟨41 + a.1, by omega⟩ ∈ bsActive by decide) _
  | rs _ _ =>
    simp only [edgeRelIdx_bs_rs]
    exact (show ∀ a b : Fin 2, ⟨49 + 2 * a.1 + b.1, by omega⟩ ∈ bsActive by decide) _ _
  | cs _ _ =>
    simp only [edgeRelIdx_bs_cs]
    exact (show ∀ a b : Fin 2, ⟨57 + 2 * a.1 + b.1, by omega⟩ ∈ bsActive by decide) _ _
  | bs _ _ =>
    simp only [edgeRelIdx_bs_bs]
    exact (show ∀ (a : Fin 4) (b : Fin 2), ⟨61 + 2 * a.1 + b.1, by omega⟩ ∈ bsActive by decide) _ _

private lemma degSub_rc_bounds {h w : ℕ} {B : Finset (SudokuEdge h w)} {e1 erb ecb : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (i₁ j₁ : Fin (h * w)) :
    degSub B (.rc i₁ j₁) ⟨0, by decide⟩ ≤ (if SudokuEdge.rc i₁ j₁ ∈ B then (1 : ℝ) else 0) ∧
    degSub B (.rc i₁ j₁) ⟨1, by decide⟩ + degSub B (.rc i₁ j₁) ⟨2, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rc i₁ j₁) ⟨3, by decide⟩ + degSub B (.rc i₁ j₁) ⟨6, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rc i₁ j₁) ⟨1, by decide⟩ + degSub B (.rc i₁ j₁) ⟨3, by decide⟩ +
      degSub B (.rc i₁ j₁) ⟨4, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rc i₁ j₁) ⟨5, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.rc i₁ j₁) ⟨7, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.rc i₁ j₁) ⟨8, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.rc i₁ j₁) ⟨9, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rc i₁ j₁) ⟨10, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.rc i₁ j₁) ⟨11, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.rc i₁ j₁) ⟨21, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rc i₁ j₁) ⟨22, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.rc i₁ j₁) ⟨23, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.rc i₁ j₁) ⟨37, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rc i₁ j₁) ⟨38, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.rc i₁ j₁) ⟨39, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.rc i₁ j₁) ⟨40, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 := by
  have hrc : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rc i₁ j₁) f = ⟨n, hn⟩ → n < 9 →
      ∃ i₂ j₂, f = .rc i₂ j₂ ∧ 3 * (rowRel i₁ i₂).1 + (colRel j₁ j₂).1 = n := fun {_ _ f} h _ ↦ by
    cases f with
    | rc i₂ j₂ => exact ⟨i₂, j₂, rfl, by simpa [edgeRelIdx_rc_rc] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_rc_rs, edgeRelIdx_rc_cs, edgeRelIdx_rc_bs, Fin.ext_iff] at h; omega
  have hrs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rc i₁ j₁) f = ⟨n, hn⟩ → 9 ≤ n → n < 12 →
      ∃ i₂ k₂, f = .rs i₂ k₂ ∧ 9 + (rowRel i₁ i₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | rs i₂ k₂ => exact ⟨i₂, k₂, rfl, by simpa [edgeRelIdx_rc_rs] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_cs, edgeRelIdx_rc_bs, Fin.ext_iff] at h; omega
  have hcs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rc i₁ j₁) f = ⟨n, hn⟩ → 21 ≤ n → n < 24 →
      ∃ j₂ k₂, f = .cs j₂ k₂ ∧ 21 + (colRel j₁ j₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | cs j₂ k₂ => exact ⟨j₂, k₂, rfl, by simpa [edgeRelIdx_rc_cs] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_bs, Fin.ext_iff] at h; omega
  have hbs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rc i₁ j₁) f = ⟨n, hn⟩ → 37 ≤ n → n < 41 →
      ∃ ℓ₂ k₂, f = .bs ℓ₂ k₂ ∧ 37 + (boxRel (sudokuBox i₁ j₁) ℓ₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | bs ℓ₂ k₂ => exact ⟨ℓ₂, k₂, rfl, by simpa [edgeRelIdx_rc_bs] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_cs, Fin.ext_iff] at h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact degSub_diag_le fun f _ hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega)
      rw [rowRel_val_zero i₁ i (by omega), colRel_val_zero j₁ j (by omega)]
  · exact (degSub_add_le_filter (by decide) (SudokuEdge.rc i₁) fun f hf hor ↦ by
      rcases hor with hidx | hidx <;>
      · obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega)
        have hi := rowRel_val_zero i₁ i (by omega); subst hi
        exact ⟨j, hf, rfl⟩).trans (hs.rc_row i₁)
  · exact (degSub_add_le_filter (by decide) (fun i ↦ SudokuEdge.rc i j₁) fun f hf hor ↦ by
      rcases hor with hidx | hidx <;>
      · obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega)
        have hj := colRel_val_zero j₁ j (by omega); subst hj
        exact ⟨i, hf, rfl⟩).trans (hs.rc_col j₁)
  · exact (degSub_add3_le_filter (by decide) (by decide) (by decide) pairRC fun f hf hor ↦ by
      rcases hor with hidx | hidx | hidx <;>
      · obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega)
        have hrb := rowRel_lt_two i₁ i (by omega); have hcb := colRel_lt_two j₁ j (by omega)
        exact ⟨(i, j), ⟨sudokuBox_eq_iff.mpr ⟨by simp [hrb], by simp [hcb]⟩, hf⟩, rfl⟩).trans
      (hs.rc_box (sudokuBox i₁ j₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega)
      exact ⟨(i, j), ⟨rowRel_val_one i₁ i (by omega), hf⟩, rfl⟩).trans (hs.rc_rb (rowBundle i₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega)
      exact ⟨(i, j), ⟨colRel_val_one j₁ j (by omega), hf⟩, rfl⟩).trans (hs.rc_cb (colBundle j₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, _⟩ := hrc hidx (by omega); exact ⟨(i, j), hf, rfl⟩).trans hs.rc_all
  · exact (degSub_le_filter (SudokuEdge.rs i₁) fun f hf hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      have hi := rowRel_val_zero i₁ i (by omega); subst hi; exact ⟨k, hf, rfl⟩).trans (hs.rs_row i₁)
  · exact (degSub_le_filter pairRS fun f hf hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      exact ⟨(i, k), ⟨rowRel_val_one i₁ i (by omega), hf⟩, rfl⟩).trans (hs.rs_rb (rowBundle i₁))
  · exact (degSub_le_filter pairRS fun f hf hidx ↦ by
      obtain ⟨i, k, rfl, _⟩ := hrs hidx (by omega) (by omega)
      exact ⟨(i, k), hf, rfl⟩).trans hs.rs_all
  · exact (degSub_le_filter (SudokuEdge.cs j₁) fun f hf hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      have hj := colRel_val_zero j₁ j (by omega); subst hj; exact ⟨k, hf, rfl⟩).trans (hs.cs_col j₁)
  · exact (degSub_le_filter pairCS fun f hf hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      exact ⟨(j, k), ⟨colRel_val_one j₁ j (by omega), hf⟩, rfl⟩).trans (hs.cs_cb (colBundle j₁))
  · exact (degSub_le_filter pairCS fun f hf hidx ↦ by
      obtain ⟨j, k, rfl, _⟩ := hcs hidx (by omega) (by omega)
      exact ⟨(j, k), hf, rfl⟩).trans hs.cs_all
  · exact (degSub_le_filter (SudokuEdge.bs (sudokuBox i₁ j₁)) fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      have hℓ := boxRel_val_zero (sudokuBox i₁ j₁) ℓ (by omega); subst hℓ; exact ⟨k, hf, rfl⟩).trans
      (hs.bs_box (sudokuBox i₁ j₁))
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      have hbrb := boxRel_val_one (sudokuBox i₁ j₁) ℓ (by omega)
      rw [boxRowBundle_sudokuBox] at hbrb
      exact ⟨(ℓ, k), ⟨hbrb, hf⟩, rfl⟩).trans (hs.bs_brb (rowBundle i₁))
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      have hbcb := boxRel_val_two (sudokuBox i₁ j₁) ℓ (by omega)
      rw [boxColBundle_sudokuBox] at hbcb
      exact ⟨(ℓ, k), ⟨hbcb, hf⟩, rfl⟩).trans (hs.bs_bcb (colBundle j₁))
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, _⟩ := hbs hidx (by omega) (by omega)
      exact ⟨(ℓ, k), hf, rfl⟩).trans hs.bs_all

private lemma degSub_sym_le {h w : ℕ} {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w}
    {r : Fin 69} {g : Fin (h * w) → Fin (h * w) → SudokuEdge h w} {k₁ : Fin (h * w)} {C : ℝ}
    (hmap : ∀ f ∈ B, edgeRelIdx e f = r → ∃ x k, f = g x k ∧ (eqBit k₁ k).1 = 0)
    (hC : ((Finset.univ.filter (fun x ↦ g x k₁ ∈ B)).card : ℝ) ≤ C) :
    degSub B e r ≤ C :=
  (degSub_le_filter (fun x ↦ g x k₁) fun f hf hidx ↦ by
    obtain ⟨x, k, rfl, hk⟩ := hmap f hf hidx
    have hk' := eqBit_val_zero k₁ k hk; subst hk'; exact ⟨x, hf, rfl⟩).trans hC

private lemma degSub_pred_sym_le {h w : ℕ} {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w}
    {r : Fin 69} {g : Fin (h * w) → Fin (h * w) → SudokuEdge h w} {k₁ : Fin (h * w)}
    {P : Fin (h * w) → Prop} [DecidablePred P] {C : ℝ}
    (hmap : ∀ f ∈ B, edgeRelIdx e f = r → ∃ x k, f = g x k ∧ P x ∧ (eqBit k₁ k).1 = 0)
    (hC : ((Finset.univ.filter (fun x ↦ P x ∧ g x k₁ ∈ B)).card : ℝ) ≤ C) :
    degSub B e r ≤ C :=
  (degSub_le_filter (fun x ↦ g x k₁) fun f hf hidx ↦ by
    obtain ⟨x, k, rfl, hP, hk⟩ := hmap f hf hidx
    have hk' := eqBit_val_zero k₁ k hk; subst hk'; exact ⟨x, ⟨hP, hf⟩, rfl⟩).trans hC

private lemma degSub_sa_of_range {h w : ℕ} {B : Finset (SudokuEdge h w)} {e : SudokuEdge h w}
    {g : Fin (h * w) → Fin (h * w) → SudokuEdge h w} {k₁ : Fin (h * w)}
    {P : Fin (h * w) → Fin (h * w) → ℕ → Prop} {lo hi : ℕ} (n_s n_a : ℕ)
    (hns : n_s < 69) (hna : n_a < 69)
    (hlo : lo ≤ n_s) (hhi : n_a < hi) (hrs_lt : n_s < hi) (hra_ge : lo ≤ n_a)
    (hzero : ∀ {x k}, P x k n_s → (eqBit k₁ k).1 < 2 → (eqBit k₁ k).1 = 0)
    (hmap : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx e f = ⟨n, hn⟩ → lo ≤ n → n < hi →
      ∃ x k, f = g x k ∧ P x k n)
    {C_s C_a : ℝ}
    (hCs : ((Finset.univ.filter (fun x ↦ g x k₁ ∈ B)).card : ℝ) ≤ C_s)
    (hCa : ((Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ g p.1 p.2 ∈ B)).card : ℝ) ≤
      C_a) :
    degSub B e ⟨n_s, hns⟩ ≤ C_s ∧ degSub B e ⟨n_a, hna⟩ ≤ C_a := by
  refine ⟨degSub_sym_le (fun f _ hf ↦ ?_) hCs,
    (degSub_le_filter (fun p : Fin (h * w) × Fin (h * w) ↦ g p.1 p.2) fun f hf h ↦ ?_).trans hCa⟩
  · obtain ⟨x, k, rfl, hp⟩ := hmap hf hlo hrs_lt; exact ⟨x, k, rfl, hzero hp (eqBit k₁ k).2⟩
  · obtain ⟨x, k, rfl, _⟩ := hmap h hra_ge hhi; exact ⟨(x, k), hf, rfl⟩

private lemma degSub_rs_bounds {h w : ℕ} {B : Finset (SudokuEdge h w)} {e1 erb ecb : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (i₁ k₁ : Fin (h * w)) :
    degSub B (.rs i₁ k₁) ⟨12, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨13, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.rs i₁ k₁) ⟨14, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.rs i₁ k₁) ⟨15, by decide⟩ ≤ (if SudokuEdge.rs i₁ k₁ ∈ B then (1 : ℝ) else 0) ∧
    degSub B (.rs i₁ k₁) ⟨16, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨17, by decide⟩ ≤ erb * (h : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨18, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.rs i₁ k₁) ⟨19, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨20, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.rs i₁ k₁) ⟨27, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨28, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.rs i₁ k₁) ⟨45, by decide⟩ ≤ erb * (h : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨46, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.rs i₁ k₁) ⟨47, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.rs i₁ k₁) ⟨48, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 := by
  have hrc : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rs i₁ k₁) f = ⟨n, hn⟩ → 12 ≤ n → n < 15 →
      ∃ i₂ j₂, f = .rc i₂ j₂ ∧ 12 + (rowRel i₁ i₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | rc i₂ j₂ => exact ⟨i₂, j₂, rfl, by simpa [edgeRelIdx_rs_rc] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_rs_rs, edgeRelIdx_rs_cs, edgeRelIdx_rs_bs, Fin.ext_iff] at h; omega
  have hrs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rs i₁ k₁) f = ⟨n, hn⟩ → 15 ≤ n → n < 21 →
      ∃ i₂ k₂, f = .rs i₂ k₂ ∧ 15 + 2 * (rowRel i₁ i₂).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | rs i₂ k₂ => exact ⟨i₂, k₂, rfl, by simpa [edgeRelIdx_rs_rs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_cs, edgeRelIdx_rs_bs, Fin.ext_iff] at h; omega
  have hrs_sa := degSub_sa_of_range 19 20 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hrs (hs.rs_sym k₁) hs.rs_all
  have hcs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rs i₁ k₁) f = ⟨n, hn⟩ → 27 ≤ n → n < 29 →
      ∃ j₂ k₂, f = .cs j₂ k₂ ∧ 27 + (eqBit k₁ k₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | cs j₂ k₂ => exact ⟨j₂, k₂, rfl, by simpa [edgeRelIdx_rs_cs] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_bs, Fin.ext_iff] at h; omega
  have hcs_sa := degSub_sa_of_range 27 28 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hcs (hs.cs_sym k₁) hs.cs_all
  have hbs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.rs i₁ k₁) f = ⟨n, hn⟩ → 45 ≤ n → n < 49 →
      ∃ ℓ₂ k₂, f = .bs ℓ₂ k₂ ∧
        45 + 2 * (eqBit (rowBundle i₁) (boxRowBundle ℓ₂)).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | bs ℓ₂ k₂ => exact ⟨ℓ₂, k₂, rfl, by simpa [edgeRelIdx_rs_bs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_cs, Fin.ext_iff] at h; omega
  have hbs_sa := degSub_sa_of_range 47 48 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hbs (hs.bs_sym k₁) hs.bs_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hrs_sa.1, hrs_sa.2, hcs_sa.1, hcs_sa.2, ?_, ?_,
    hbs_sa.1, hbs_sa.2⟩
  · exact (degSub_le_filter (SudokuEdge.rc i₁) fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      have hi := rowRel_val_zero i₁ i (by omega); subst hi; exact ⟨j, hf, rfl⟩).trans (hs.rc_row i₁)
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      exact ⟨(i, j), ⟨rowRel_val_one i₁ i (by omega), hf⟩, rfl⟩).trans (hs.rc_rb (rowBundle i₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, _⟩ := hrc hidx (by omega) (by omega)
      exact ⟨(i, j), hf, rfl⟩).trans hs.rc_all
  · exact degSub_diag_le fun f _ hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      rw [rowRel_val_zero i₁ i (by omega), eqBit_val_zero k₁ k (by omega)]
  · exact (degSub_le_filter (SudokuEdge.rs i₁) fun f hf hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      have hi := rowRel_val_zero i₁ i (by omega); subst hi; exact ⟨k, hf, rfl⟩).trans (hs.rs_row i₁)
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      exact ⟨i, k, rfl, rowRel_val_one i₁ i (by omega), by omega⟩) (hs.rs_srb (rowBundle i₁) k₁)
  · exact (degSub_le_filter pairRS fun f hf hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      exact ⟨(i, k), ⟨rowRel_val_one i₁ i (by omega), hf⟩, rfl⟩).trans (hs.rs_rb (rowBundle i₁))
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      exact ⟨ℓ, k, rfl, (eqBit_val_zero (rowBundle i₁) (boxRowBundle ℓ) (by omega)).symm, by omega⟩)
      (hs.bs_srb (rowBundle i₁) k₁)
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      have := (eqBit k₁ k).isLt
      exact ⟨(ℓ, k), ⟨(eqBit_val_zero (rowBundle i₁) (boxRowBundle ℓ) (by omega)).symm, hf⟩,
        rfl⟩).trans (hs.bs_brb (rowBundle i₁))

private lemma degSub_cs_bounds {h w : ℕ} {B : Finset (SudokuEdge h w)} {e1 erb ecb : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (j₁ k₁ : Fin (h * w)) :
    degSub B (.cs j₁ k₁) ⟨24, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨25, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.cs j₁ k₁) ⟨26, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.cs j₁ k₁) ⟨29, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨30, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.cs j₁ k₁) ⟨31, by decide⟩ ≤ (if SudokuEdge.cs j₁ k₁ ∈ B then (1 : ℝ) else 0) ∧
    degSub B (.cs j₁ k₁) ⟨32, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨33, by decide⟩ ≤ ecb * (w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨34, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.cs j₁ k₁) ⟨35, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨36, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.cs j₁ k₁) ⟨53, by decide⟩ ≤ ecb * (w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨54, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.cs j₁ k₁) ⟨55, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.cs j₁ k₁) ⟨56, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 := by
  have hrc : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.cs j₁ k₁) f = ⟨n, hn⟩ → 24 ≤ n → n < 27 →
      ∃ i₂ j₂, f = .rc i₂ j₂ ∧ 24 + (colRel j₁ j₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | rc i₂ j₂ => exact ⟨i₂, j₂, rfl, by simpa [edgeRelIdx_cs_rc] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_cs_rs, edgeRelIdx_cs_cs, edgeRelIdx_cs_bs, Fin.ext_iff] at h; omega
  have hrs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.cs j₁ k₁) f = ⟨n, hn⟩ → 29 ≤ n → n < 31 →
      ∃ i₂ k₂, f = .rs i₂ k₂ ∧ 29 + (eqBit k₁ k₂).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | rs i₂ k₂ => exact ⟨i₂, k₂, rfl, by simpa [edgeRelIdx_cs_rs] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_cs, edgeRelIdx_cs_bs, Fin.ext_iff] at h; omega
  have hrs_sa := degSub_sa_of_range 29 30 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hrs (hs.rs_sym k₁) hs.rs_all
  have hcs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.cs j₁ k₁) f = ⟨n, hn⟩ → 31 ≤ n → n < 37 →
      ∃ j₂ k₂, f = .cs j₂ k₂ ∧ 31 + 2 * (colRel j₁ j₂).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | cs j₂ k₂ => exact ⟨j₂, k₂, rfl, by simpa [edgeRelIdx_cs_cs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_bs, Fin.ext_iff] at h; omega
  have hcs_sa := degSub_sa_of_range 35 36 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hcs (hs.cs_sym k₁) hs.cs_all
  have hbs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.cs j₁ k₁) f = ⟨n, hn⟩ → 53 ≤ n → n < 57 →
      ∃ ℓ₂ k₂, f = .bs ℓ₂ k₂ ∧
        53 + 2 * (eqBit (colBundle j₁) (boxColBundle ℓ₂)).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | bs ℓ₂ k₂ => exact ⟨ℓ₂, k₂, rfl, by simpa [edgeRelIdx_cs_bs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs, Fin.ext_iff] at h; omega
  have hbs_sa := degSub_sa_of_range 55 56 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hbs (hs.bs_sym k₁) hs.bs_all
  refine ⟨?_, ?_, ?_, hrs_sa.1, hrs_sa.2, ?_, ?_, ?_, ?_, hcs_sa.1, hcs_sa.2, ?_, ?_,
    hbs_sa.1, hbs_sa.2⟩
  · exact (degSub_le_filter (fun i ↦ SudokuEdge.rc i j₁) fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      have hj := colRel_val_zero j₁ j (by omega); subst hj; exact ⟨i, hf, rfl⟩).trans (hs.rc_col j₁)
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      exact ⟨(i, j), ⟨colRel_val_one j₁ j (by omega), hf⟩, rfl⟩).trans (hs.rc_cb (colBundle j₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, _⟩ := hrc hidx (by omega) (by omega)
      exact ⟨(i, j), hf, rfl⟩).trans hs.rc_all
  · exact degSub_diag_le fun f _ hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      rw [colRel_val_zero j₁ j (by omega), eqBit_val_zero k₁ k (by omega)]
  · exact (degSub_le_filter (SudokuEdge.cs j₁) fun f hf hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      have hj := colRel_val_zero j₁ j (by omega); subst hj; exact ⟨k, hf, rfl⟩).trans (hs.cs_col j₁)
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      exact ⟨j, k, rfl, colRel_val_one j₁ j (by omega), by omega⟩) (hs.cs_scb (colBundle j₁) k₁)
  · exact (degSub_le_filter pairCS fun f hf hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      exact ⟨(j, k), ⟨colRel_val_one j₁ j (by omega), hf⟩, rfl⟩).trans (hs.cs_cb (colBundle j₁))
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      exact ⟨ℓ, k, rfl, (eqBit_val_zero (colBundle j₁) (boxColBundle ℓ) (by omega)).symm, by omega⟩)
      (hs.bs_scb (colBundle j₁) k₁)
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      have := (eqBit k₁ k).isLt
      exact ⟨(ℓ, k), ⟨(eqBit_val_zero (colBundle j₁) (boxColBundle ℓ) (by omega)).symm, hf⟩,
        rfl⟩).trans (hs.bs_bcb (colBundle j₁))

private lemma degSub_bs_bounds {h w : ℕ} {B : Finset (SudokuEdge h w)} {e1 erb ecb : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (ℓ₁ k₁ : Fin (h * w)) :
    degSub B (.bs ℓ₁ k₁) ⟨41, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨42, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.bs ℓ₁ k₁) ⟨43, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.bs ℓ₁ k₁) ⟨44, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.bs ℓ₁ k₁) ⟨49, by decide⟩ ≤ erb * (h : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨50, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.bs ℓ₁ k₁) ⟨51, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨52, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.bs ℓ₁ k₁) ⟨57, by decide⟩ ≤ ecb * (w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨58, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.bs ℓ₁ k₁) ⟨59, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨60, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 ∧
    degSub B (.bs ℓ₁ k₁) ⟨61, by decide⟩ ≤ (if SudokuEdge.bs ℓ₁ k₁ ∈ B then (1 : ℝ) else 0) ∧
    degSub B (.bs ℓ₁ k₁) ⟨62, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨63, by decide⟩ ≤ erb * (h : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨64, by decide⟩ ≤ e1 * (h * w : ℕ) * h ∧
    degSub B (.bs ℓ₁ k₁) ⟨65, by decide⟩ ≤ ecb * (w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨66, by decide⟩ ≤ e1 * (h * w : ℕ) * w ∧
    degSub B (.bs ℓ₁ k₁) ⟨67, by decide⟩ ≤ e1 * (h * w : ℕ) ∧
    degSub B (.bs ℓ₁ k₁) ⟨68, by decide⟩ ≤ e1 * (h * w : ℕ) ^ 2 := by
  have hrc : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.bs ℓ₁ k₁) f = ⟨n, hn⟩ → 41 ≤ n → n < 45 →
      ∃ i₂ j₂, f = .rc i₂ j₂ ∧ 41 + (boxRel ℓ₁ (sudokuBox i₂ j₂)).1 = n := fun {_ _ f} h _ _ ↦ by
    cases f with
    | rc i₂ j₂ => exact ⟨i₂, j₂, rfl, by simpa [edgeRelIdx_bs_rc] using congrArg Fin.val h⟩
    | _ => simp only [edgeRelIdx_bs_rs, edgeRelIdx_bs_cs, edgeRelIdx_bs_bs, Fin.ext_iff] at h; omega
  have hrs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.bs ℓ₁ k₁) f = ⟨n, hn⟩ → 49 ≤ n → n < 53 →
      ∃ i₂ k₂, f = .rs i₂ k₂ ∧
        49 + 2 * (eqBit (boxRowBundle ℓ₁) (rowBundle i₂)).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | rs i₂ k₂ => exact ⟨i₂, k₂, rfl, by simpa [edgeRelIdx_bs_rs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_cs, edgeRelIdx_bs_bs, Fin.ext_iff] at h; omega
  have hrs_sa := degSub_sa_of_range 51 52 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hrs (hs.rs_sym k₁) hs.rs_all
  have hcs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.bs ℓ₁ k₁) f = ⟨n, hn⟩ → 57 ≤ n → n < 61 →
      ∃ j₂ k₂, f = .cs j₂ k₂ ∧
        57 + 2 * (eqBit (boxColBundle ℓ₁) (colBundle j₂)).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | cs j₂ k₂ => exact ⟨j₂, k₂, rfl, by simpa [edgeRelIdx_bs_cs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_bs, Fin.ext_iff] at h; omega
  have hcs_sa := degSub_sa_of_range 59 60 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hcs (hs.cs_sym k₁) hs.cs_all
  have hbs : ∀ {n : ℕ} {hn : n < 69} {f}, edgeRelIdx (.bs ℓ₁ k₁) f = ⟨n, hn⟩ → 61 ≤ n → n < 69 →
      ∃ ℓ₂ k₂, f = .bs ℓ₂ k₂ ∧ 61 + 2 * (boxRel ℓ₁ ℓ₂).1 + (eqBit k₁ k₂).1 = n :=
    fun {_ _ f} h _ _ ↦ by
      cases f with
      | bs ℓ₂ k₂ => exact ⟨ℓ₂, k₂, rfl, by simpa [edgeRelIdx_bs_bs] using congrArg Fin.val h⟩
      | _ =>
        simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs, Fin.ext_iff] at h; omega
  have hbs_sa := degSub_sa_of_range 67 68 (by decide) (by decide) (by omega) (by omega)
    (by omega) (by omega) (fun h _ ↦ by omega) hbs (hs.bs_sym k₁) hs.bs_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrs_sa.1, hrs_sa.2, ?_, ?_, hcs_sa.1, hcs_sa.2,
    ?_, ?_, ?_, ?_, ?_, ?_, hbs_sa.1, hbs_sa.2⟩
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      exact ⟨(i, j), ⟨(boxRel_val_zero ℓ₁ (sudokuBox i j) (by omega)).symm, hf⟩, rfl⟩).trans
      (hs.rc_box ℓ₁)
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      have hbrb := boxRel_val_one ℓ₁ (sudokuBox i j) (by omega); rw [boxRowBundle_sudokuBox] at hbrb
      exact ⟨(i, j), ⟨hbrb, hf⟩, rfl⟩).trans (hs.rc_rb (boxRowBundle ℓ₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, h⟩ := hrc hidx (by omega) (by omega)
      have hbcb := boxRel_val_two ℓ₁ (sudokuBox i j) (by omega); rw [boxColBundle_sudokuBox] at hbcb
      exact ⟨(i, j), ⟨hbcb, hf⟩, rfl⟩).trans (hs.rc_cb (boxColBundle ℓ₁))
  · exact (degSub_le_filter pairRC fun f hf hidx ↦ by
      obtain ⟨i, j, rfl, _⟩ := hrc hidx (by omega) (by omega)
      exact ⟨(i, j), hf, rfl⟩).trans hs.rc_all
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      exact ⟨i, k, rfl, (eqBit_val_zero (boxRowBundle ℓ₁) (rowBundle i) (by omega)).symm, by omega⟩)
      (hs.rs_srb (boxRowBundle ℓ₁) k₁)
  · exact (degSub_le_filter pairRS fun f hf hidx ↦ by
      obtain ⟨i, k, rfl, h⟩ := hrs hidx (by omega) (by omega)
      have := (eqBit k₁ k).isLt
      exact ⟨(i, k), ⟨(eqBit_val_zero (boxRowBundle ℓ₁) (rowBundle i) (by omega)).symm, hf⟩,
        rfl⟩).trans (hs.rs_rb (boxRowBundle ℓ₁))
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      exact ⟨j, k, rfl, (eqBit_val_zero (boxColBundle ℓ₁) (colBundle j) (by omega)).symm, by omega⟩)
      (hs.cs_scb (boxColBundle ℓ₁) k₁)
  · exact (degSub_le_filter pairCS fun f hf hidx ↦ by
      obtain ⟨j, k, rfl, h⟩ := hcs hidx (by omega) (by omega)
      have := (eqBit k₁ k).isLt
      exact ⟨(j, k), ⟨(eqBit_val_zero (boxColBundle ℓ₁) (colBundle j) (by omega)).symm, hf⟩,
        rfl⟩).trans (hs.cs_cb (boxColBundle ℓ₁))
  · exact degSub_diag_le fun f _ hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      rw [boxRel_val_zero ℓ₁ ℓ (by omega), eqBit_val_zero k₁ k (by omega)]
  · exact (degSub_le_filter (SudokuEdge.bs ℓ₁) fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      have hℓ := boxRel_val_zero ℓ₁ ℓ (by omega); subst hℓ; exact ⟨k, hf, rfl⟩).trans (hs.bs_box ℓ₁)
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      exact ⟨ℓ, k, rfl, boxRel_val_one ℓ₁ ℓ (by omega), by omega⟩) (hs.bs_srb (boxRowBundle ℓ₁) k₁)
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      exact ⟨(ℓ, k), ⟨boxRel_val_one ℓ₁ ℓ (by omega), hf⟩, rfl⟩).trans (hs.bs_brb (boxRowBundle ℓ₁))
  · exact degSub_pred_sym_le (fun f _ hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      exact ⟨ℓ, k, rfl, boxRel_val_two ℓ₁ ℓ (by omega), by omega⟩) (hs.bs_scb (boxColBundle ℓ₁) k₁)
  · exact (degSub_le_filter pairBS fun f hf hidx ↦ by
      obtain ⟨ℓ, k, rfl, h⟩ := hbs hidx (by omega) (by omega)
      exact ⟨(ℓ, k), ⟨boxRel_val_two ℓ₁ ℓ (by omega), hf⟩, rfl⟩).trans (hs.bs_bcb (boxColBundle ℓ₁))

/-! ### Parameterized row-sum bounds for `kernelProjRestrict B` -/

private lemma sum_degSub_bs_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {B : Finset (SudokuEdge h w)} {e1 erb ecb ecb_row E : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (he1E : e1 ≤ E) (herbE : erb ≤ E) (hecbE : ecb_row ≤ E)
    (hE : 0 ≤ E) (ℓ₁ k₁ : Fin (h * w))
    (b57 : degSub B (.bs ℓ₁ k₁) ⟨57, by decide⟩ ≤ ecb_row * (w : ℕ))
    (b65 : degSub B (.bs ℓ₁ k₁) ⟨65, by decide⟩ ≤ ecb_row * (w : ℕ)) :
    ∑ r : Fin 69, degSub B (.bs ℓ₁ k₁) r * |kCoeff h w r| ≤
      66 * (h : ℝ) ^ 2 * w ^ 2 * E +
        (if SudokuEdge.bs ℓ₁ k₁ ∈ B then (1 : ℝ) else 0) *
          (6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w) := by
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have hite_nn : (0 : ℝ) ≤ if SudokuEdge.bs ℓ₁ k₁ ∈ B then 1 else 0 := by split_ifs <;> norm_num
  have habs := abs_kCoeff_val_eq hh hw
  rw [sum_degSub_eq_active B _ bsActive (mem_bsActive ℓ₁ k₁)]
  simp only [bsActive, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true]
  obtain ⟨b41, b42, b43, b44, b49, b50, b51, b52, _, b58, b59, b60,
    b61, b62, b63, b64, _, b66, b67, b68⟩ := degSub_bs_bounds hs ℓ₁ k₁
  simp only [Nat.cast_mul] at b41 b42 b43 b44 b49 b50 b51 b52 b57 b58 b59 b60
  simp only [Nat.cast_mul] at b62 b63 b64 b65 b66 b67 b68
  have hm61 := diag_kCoeff_le b61 hite_nn
    (C := 6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w)
    (by simp only [habs]; rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity)
  have m41 := mul_kCoeff_le b41; have m42 := mul_kCoeff_le b42; have m43 := mul_kCoeff_le b43
  have m44 := mul_kCoeff_le b44; have m49 := mul_kCoeff_le b49; have m50 := mul_kCoeff_le b50
  have m51 := mul_kCoeff_le b51; have m52 := mul_kCoeff_le b52; have m57 := mul_kCoeff_le b57
  have m58 := mul_kCoeff_le b58; have m59 := mul_kCoeff_le b59; have m60 := mul_kCoeff_le b60
  have m62 := mul_kCoeff_le b62; have m63 := mul_kCoeff_le b63; have m64 := mul_kCoeff_le b64
  have m65 := mul_kCoeff_le b65; have m66 := mul_kCoeff_le b66; have m67 := mul_kCoeff_le b67
  have m68 := mul_kCoeff_le b68
  simp only [habs] at hm61 m41 m42 m43 m44 m49 m50 m51 m52 m57 m58 m59 m60 ⊢
  simp only [habs] at m62 m63 m64 m65 m66 m67 m68
  have hE1 := mul_le_mul_of_nonneg_left he1E
    (show 0 ≤ 42 * (h : ℝ) ^ 2 * w ^ 2 - 11 * (h : ℝ) ^ 2 * w - 11 * (h : ℝ) * w ^ 2 -
      (h : ℝ) * w by rw [hh_eq, hw_eq]; ring_nf; positivity)
  have hE2 := mul_le_mul_of_nonneg_left herbE
    (show 0 ≤ 12 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) ^ 2 * w - 6 * (h : ℝ) * w +
      4 * (h : ℝ) by rw [hh_eq, hw_eq]; ring_nf; positivity)
  have hE3 := mul_le_mul_of_nonneg_left hecbE
    (show 0 ≤ 12 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) * w ^ 2 - 6 * (h : ℝ) * w +
      4 * (w : ℝ) by rw [hh_eq, hw_eq]; ring_nf; positivity)
  have hE4 := mul_le_mul_of_nonneg_right
    (show 66 * (h : ℝ) ^ 2 * w ^ 2 - 17 * (h : ℝ) ^ 2 * w - 17 * (h : ℝ) * w ^ 2 -
      13 * (h : ℝ) * w + 4 * (h : ℝ) + 4 * (w : ℝ) ≤ 66 * (h : ℝ) ^ 2 * w ^ 2 by
      rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity) hE
  linarith

private lemma sum_abs_kernelProjRestrict_row_le_aux {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {B : Finset (SudokuEdge h w)} {e1 erb ecb ecb_row : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (_hecb_row : 0 ≤ ecb_row)
    (e : SudokuEdge h w)
    (hscb_cs : ∀ j₁ k₁, e = .cs j₁ k₁ →
      degSub B e ⟨33, by decide⟩ ≤ ecb_row * (w : ℕ) ∧
      degSub B e ⟨53, by decide⟩ ≤ ecb_row * (w : ℕ))
    (hscb_bs : ∀ ℓ₁ k₁, e = .bs ℓ₁ k₁ →
      degSub B e ⟨57, by decide⟩ ≤ ecb_row * (w : ℕ) ∧
      degSub B e ⟨65, by decide⟩ ≤ ecb_row * (w : ℕ)) :
    ∑ f : SudokuEdge h w, |kernelProjRestrict B e f| ≤
      (11 / 2) * max e1 (max erb ecb_row) +
        if e ∈ B then ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) else 0 := by
  rw [sum_abs_kernelProjRestrict_row_eq hh hw B e]
  set E := max e1 (max erb ecb_row)
  have he1E : e1 ≤ E := le_max_left _ _
  have herbE : erb ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
  have hecbE : ecb_row ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
  have hE : 0 ≤ E := le_trans hs.he1 he1E
  obtain ⟨a, ha, hh_eq⟩ := exists_nonneg_shift_two hh
  obtain ⟨b, hb, hw_eq⟩ := exists_nonneg_shift_two hw
  have hden : (0 : ℝ) < 12 * (h * w : ℝ) ^ 2 := by positivity
  have hdiag_eq : (1 / (12 * (h * w : ℝ) ^ 2)) *
        (66 * (h : ℝ) ^ 2 * w ^ 2 * E +
          (if e ∈ B then (1 : ℝ) else 0) *
            (6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w)) =
        (11 / 2) * E +
          if e ∈ B then ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) else 0 := by
    have hn0 : (h : ℝ) * w ≠ 0 := by positivity
    split_ifs <;> · field_simp [hn0]; ring
  rw [← hdiag_eq]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hden.le)
  have hite_nn : (0 : ℝ) ≤ if e ∈ B then 1 else 0 := by split_ifs <;> norm_num
  have habs := abs_kCoeff_val_eq hh hw
  cases e with
  | rc i₁ j₁ =>
    rw [sum_degSub_eq_active B _ rcActive (mem_rcActive i₁ j₁)]
    simp only [rcActive, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true]
    obtain ⟨b0, b12, b36, b134, b5, b7, b8, b9, b10, b11, b21, b22, b23, b37, b38, b39, b40⟩ :=
      degSub_rc_bounds hs i₁ j₁
    simp only [Nat.cast_mul] at b12 b36 b134 b5 b7 b8 b9 b10 b11 b21 b22 b23 b37 b38 b39 b40
    have hm0 := diag_kCoeff_le b0 hite_nn
      (C := 6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w)
      (by simp only [habs]; rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity)
    have hm12346 : degSub B (.rc i₁ j₁) ⟨1, by decide⟩ * |kCoeff h w ⟨1, by decide⟩| +
        degSub B (.rc i₁ j₁) ⟨2, by decide⟩ * |kCoeff h w ⟨2, by decide⟩| +
        degSub B (.rc i₁ j₁) ⟨3, by decide⟩ * |kCoeff h w ⟨3, by decide⟩| +
        degSub B (.rc i₁ j₁) ⟨4, by decide⟩ * |kCoeff h w ⟨4, by decide⟩| +
        degSub B (.rc i₁ j₁) ⟨6, by decide⟩ * |kCoeff h w ⟨6, by decide⟩| ≤
        (18 * (h : ℝ) * w - 4 * h - 4 * w - 2) * (e1 * ((h : ℝ) * w)) := by
      simp only [habs]
      have h1 := mul_le_mul_of_nonneg_left b12
        (show 0 ≤ 6 * (h : ℝ) * w - 4 * w - 1 by rw [hh_eq, hw_eq]; ring_nf; positivity)
      have h2 := mul_le_mul_of_nonneg_left b36
        (show 0 ≤ 6 * (h : ℝ) * w - 4 * h - 1 by rw [hh_eq, hw_eq]; ring_nf; positivity)
      have h3 := mul_le_mul_of_nonneg_left b134 (show 0 ≤ 6 * (h : ℝ) * w by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h)
          (degSub_nonneg B (.rc i₁ j₁) ⟨1, by decide⟩),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (degSub_nonneg B (.rc i₁ j₁) ⟨3, by decide⟩),
        mul_nonneg (show (0 : ℝ) ≤ 4 * (h : ℝ) + 4 * w + 1 by positivity)
          (degSub_nonneg B (.rc i₁ j₁) ⟨4, by decide⟩)]
    have m5 := mul_kCoeff_le b5; have m7 := mul_kCoeff_le b7; have m8 := mul_kCoeff_le b8
    have m9 := mul_kCoeff_le b9; have m10 := mul_kCoeff_le b10; have m11 := mul_kCoeff_le b11
    have m21 := mul_kCoeff_le b21; have m22 := mul_kCoeff_le b22; have m23 := mul_kCoeff_le b23
    have m37 := mul_kCoeff_le b37; have m38 := mul_kCoeff_le b38
    have m39 := mul_kCoeff_le b39; have m40 := mul_kCoeff_le b40
    simp only [habs] at hm0 hm12346 m5 m7 m8 m9 m10 m11 m21 m22 m23 m37 m38 m39 m40 ⊢
    have hE1 := mul_le_mul_of_nonneg_left he1E
      (show 0 ≤ 56 * (h : ℝ) ^ 2 * w ^ 2 - 7 * (h : ℝ) ^ 2 * w - 7 * (h : ℝ) * w ^ 2 -
        3 * (h : ℝ) * w by rw [hh_eq, hw_eq]; ring_nf; positivity)
    have hE2 := mul_le_mul_of_nonneg_right
      (show 56 * (h : ℝ) ^ 2 * w ^ 2 - 7 * (h : ℝ) ^ 2 * w - 7 * (h : ℝ) * w ^ 2 -
        3 * (h : ℝ) * w ≤ 66 * (h : ℝ) ^ 2 * w ^ 2 by
        rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity) hE
    linarith
  | rs i₁ k₁ =>
    rw [sum_degSub_eq_active B _ rsActive (mem_rsActive i₁ k₁)]
    simp only [rsActive, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true]
    obtain ⟨b12, b13, b14, b15, b16, b17, b18, b19, b20, b27, b28, b45, b46, b47, b48⟩ :=
      degSub_rs_bounds hs i₁ k₁
    simp only [Nat.cast_mul] at b12 b13 b14 b16 b17 b18 b19 b20 b27 b28 b45 b46 b47 b48
    have hm15 := diag_kCoeff_le b15 hite_nn
      (C := 6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w)
      (by simp only [habs]; rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity)
    have m12 := mul_kCoeff_le b12; have m13 := mul_kCoeff_le b13; have m14 := mul_kCoeff_le b14
    have m16 := mul_kCoeff_le b16; have m17 := mul_kCoeff_le b17; have m18 := mul_kCoeff_le b18
    have m19 := mul_kCoeff_le b19; have m20 := mul_kCoeff_le b20; have m27 := mul_kCoeff_le b27
    have m28 := mul_kCoeff_le b28; have m45 := mul_kCoeff_le b45; have m46 := mul_kCoeff_le b46
    have m47 := mul_kCoeff_le b47; have m48 := mul_kCoeff_le b48
    simp only [habs] at hm15 m12 m13 m14 m16 m17 m18 m19 m20 m27 m28 m45 m46 m47 m48 ⊢
    have hE1 := mul_le_mul_of_nonneg_left he1E
      (show 0 ≤ 32 * (h : ℝ) ^ 2 * w ^ 2 + (h : ℝ) ^ 2 * w - 6 * (h : ℝ) * w ^ 2 -
        5 * (h : ℝ) * w by rw [hh_eq, hw_eq]; ring_nf; positivity)
    have hE2 := mul_le_mul_of_nonneg_left herbE
      (show 0 ≤ 12 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) * w by
        rw [hh_eq, hw_eq]; ring_nf; positivity)
    have hE3 := mul_le_mul_of_nonneg_right
      (show 44 * (h : ℝ) ^ 2 * w ^ 2 + (h : ℝ) ^ 2 * w - 6 * (h : ℝ) * w ^ 2 -
        11 * (h : ℝ) * w ≤ 66 * (h : ℝ) ^ 2 * w ^ 2 by
        rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity) hE
    linarith
  | cs j₁ k₁ =>
    rw [sum_degSub_eq_active B _ csActive (mem_csActive j₁ k₁)]
    simp only [csActive, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true]
    obtain ⟨b24, b25, b26, b29, b30, b31, b32, _, b34, b35, b36, _, b54, b55, b56⟩ :=
      degSub_cs_bounds hs j₁ k₁
    obtain ⟨b33, b53⟩ := hscb_cs j₁ k₁ rfl
    simp only [Nat.cast_mul] at b24 b25 b26 b29 b30 b32 b33 b34 b35 b36 b53 b54 b55 b56
    have hm31 := diag_kCoeff_le b31 hite_nn
      (C := 6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w)
      (by simp only [habs]; rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity)
    have m24 := mul_kCoeff_le b24; have m25 := mul_kCoeff_le b25; have m26 := mul_kCoeff_le b26
    have m29 := mul_kCoeff_le b29; have m30 := mul_kCoeff_le b30; have m32 := mul_kCoeff_le b32
    have m33 := mul_kCoeff_le b33; have m34 := mul_kCoeff_le b34; have m35 := mul_kCoeff_le b35
    have m36 := mul_kCoeff_le b36; have m53 := mul_kCoeff_le b53; have m54 := mul_kCoeff_le b54
    have m55 := mul_kCoeff_le b55; have m56 := mul_kCoeff_le b56
    simp only [habs] at hm31 m24 m25 m26 m29 m30 m32 m33 m34 m35 m36 m53 m54 m55 m56 ⊢
    have hE1 := mul_le_mul_of_nonneg_left he1E
      (show 0 ≤ 32 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) ^ 2 * w + (h : ℝ) * w ^ 2 -
        5 * (h : ℝ) * w by rw [hh_eq, hw_eq]; ring_nf; positivity)
    have hE2 := mul_le_mul_of_nonneg_left hecbE
      (show 0 ≤ 12 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) * w by
        rw [hh_eq, hw_eq]; ring_nf; positivity)
    have hE3 := mul_le_mul_of_nonneg_right
      (show 44 * (h : ℝ) ^ 2 * w ^ 2 - 6 * (h : ℝ) ^ 2 * w + (h : ℝ) * w ^ 2 -
        11 * (h : ℝ) * w ≤ 66 * (h : ℝ) ^ 2 * w ^ 2 by
        rw [← sub_nonneg, hh_eq, hw_eq]; ring_nf; positivity) hE
    linarith
  | bs ℓ₁ k₁ =>
    obtain ⟨b57, b65⟩ := hscb_bs ℓ₁ k₁ rfl
    exact sum_degSub_bs_le hh hw hs he1E herbE hecbE hE ℓ₁ k₁ b57 b65

/-- General parameterized row-sum bound for `kernelProjRestrict B`: for all `h, w ≥ 2`,
`∑ f, |K_B(e, f)| ≤ (11 / 2) * max e1 (max erb ecb)` for `e ∉ B`, and plus
`(h + w) / (2 n) + 1 / (6 n)` for `e ∈ B`. -/
theorem sum_abs_kernelProjRestrict_row_le {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {B : Finset (SudokuEdge h w)} {e1 erb ecb : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) (e : SudokuEdge h w) :
    ∑ f : SudokuEdge h w, |kernelProjRestrict B e f| ≤
      (11 / 2) * max e1 (max erb ecb) +
        if e ∈ B then ((h : ℝ) + w) / (2 * (h * w : ℝ)) + 1 / (6 * (h * w : ℝ)) else 0 :=
  sum_abs_kernelProjRestrict_row_le_aux hh hw hs hs.hecb e
    (fun j₁ k₁ he ↦ by
      subst he; have hcs := degSub_cs_bounds hs j₁ k₁
      exact ⟨hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun ℓ₁ k₁ he ↦ by
      subst he; have hbs := degSub_bs_bounds hs ℓ₁ k₁
      exact ⟨hbs.2.2.2.2.2.2.2.2.1, hbs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)

/-- Column-bundle-free residual row-sum bound for `kernelProjRestrict B` (used for `K''` in the
thin-box setting of Section 6): when `e ∉ B` and the four `scb`-constrained relations
(`r ∈ {33, 53, 57, 65}`) contribute zero edges in `B`, the row sum is at most
`(11 / 2) * max e1 erb`, independent of `ecb` and with no `1 / h` or `1 / w` error term. -/
theorem sum_abs_kernelProjRestrict_row_le_of_scb_zero {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    {B : Finset (SudokuEdge h w)} {e1 erb ecb : ℝ}
    (hs : EdgeSubsetSparsity B e1 erb ecb) {e : SudokuEdge h w} (he : e ∉ B)
    (h33 : ∀ j₁ k₁, e = .cs j₁ k₁ → ∀ j₂, colBundle j₁ = colBundle j₂ → SudokuEdge.cs j₂ k₁ ∉ B)
    (h53 : ∀ j₁ k₁, e = .cs j₁ k₁ →
      ∀ ℓ₂, boxColBundle ℓ₂ = colBundle j₁ → SudokuEdge.bs ℓ₂ k₁ ∉ B)
    (h57 : ∀ ℓ₁ k₁, e = .bs ℓ₁ k₁ →
      ∀ j₂, colBundle j₂ = boxColBundle ℓ₁ → SudokuEdge.cs j₂ k₁ ∉ B)
    (h65 : ∀ ℓ₁ k₁, e = .bs ℓ₁ k₁ →
      ∀ ℓ₂, boxColBundle ℓ₂ = boxColBundle ℓ₁ → SudokuEdge.bs ℓ₂ k₁ ∉ B) :
    ∑ f : SudokuEdge h w, |kernelProjRestrict B e f| ≤ (11 / 2) * max e1 erb := by
  have hz : ∀ {e' r}, (∀ f ∈ B, edgeRelIdx e' f = r → False) →
      degSub B e' r ≤ (0 : ℝ) * (w : ℕ) := fun h ↦ by
    rw [degSub_eq_zero_of_forall (fun f hf hr ↦ h f hf hr)]; norm_num
  have haux := sum_abs_kernelProjRestrict_row_le_aux hh hw hs (le_refl (0 : ℝ)) e
    (fun j₁ k₁ heq ↦ by
      subst heq; refine ⟨hz fun f hf hidx ↦ ?_, hz fun f hf hidx ↦ ?_⟩
      · cases f with
        | cs j₂ k₂ =>
          simp only [edgeRelIdx_cs_cs, Fin.ext_iff] at hidx
          exact (eqBit_val_zero k₁ k₂ (by omega) ▸
            h33 j₁ k₁ rfl j₂ (colRel_val_one j₁ j₂ (by omega)).symm) hf
        | _ =>
          simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_bs, Fin.ext_iff] at hidx
          omega
      · cases f with
        | bs ℓ₂ k₂ =>
          simp only [edgeRelIdx_cs_bs, Fin.ext_iff] at hidx
          exact (eqBit_val_zero k₁ k₂ (by omega) ▸
            h53 j₁ k₁ rfl ℓ₂ (eqBit_val_zero _ _ (by omega)).symm) hf
        | _ =>
          simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs, Fin.ext_iff] at hidx
          omega)
    (fun ℓ₁ k₁ heq ↦ by
      subst heq; refine ⟨hz fun f hf hidx ↦ ?_, hz fun f hf hidx ↦ ?_⟩
      · cases f with
        | cs j₂ k₂ =>
          simp only [edgeRelIdx_bs_cs, Fin.ext_iff] at hidx
          exact (eqBit_val_zero k₁ k₂ (by omega) ▸
            h57 ℓ₁ k₁ rfl j₂ (eqBit_val_zero _ _ (by omega)).symm) hf
        | _ =>
          simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_bs, Fin.ext_iff] at hidx
          omega
      · cases f with
        | bs ℓ₂ k₂ =>
          simp only [edgeRelIdx_bs_bs, Fin.ext_iff] at hidx
          exact (eqBit_val_zero k₁ k₂ (by omega) ▸
            h65 ℓ₁ k₁ rfl ℓ₂ (boxRel_val_two ℓ₁ ℓ₂ (by omega))) hf
        | _ =>
          simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs, Fin.ext_iff] at hidx
          omega)
  simpa [he, max_eq_left hs.herb] using haux

end Papers.arxiv_2310_15279

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.Defs
public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maya Diagrams, Ribbons, Duality, and Free Fermionic Schur Functions

This module formalizes infinite-column stabilization (Section 4), Maya diagrams, skew ribbons,
diagonal evaluations, explicit ribbon weights, weight duality (Section 4.2), and the definitions
and finite-grid representations of free fermionic Schur functions and dual free fermionic Schur
functions (Section 5) from Slava Naprienko, *Free fermionic Schur functions* (`arXiv:2301.12110`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Section 4.2: Maya diagrams and charged partitions -/

/-- The Maya $\alpha$-set $\alpha_c(\mu) = \{\mu_i - i + c \mid i \in \mathbb{N}\}$. -/
def alphaSet (c : ℤ) (μ : YoungDiagram) : Set ℤ := μ.shiftedBetaSet c
theorem alphaSet_def (c : ℤ) (μ : YoungDiagram) : alphaSet c μ = μ.shiftedBetaSet c := by rfl
@[simp, grind =] theorem mem_alphaSet_iff {c : ℤ} {μ : YoungDiagram} {q : ℤ} :
    q ∈ alphaSet c μ ↔ ∃ i : ℕ, (μ.rowLen i : ℤ) - (i : ℤ) + c = q := by
  simp [alphaSet, YoungDiagram.mem_shiftedBetaSet_iff]
/-- The Maya $\beta$-set $\beta_c(\mu) = \mathbb{Z} \setminus \alpha_c(\mu)$. -/
def betaSetCompl (c : ℤ) (μ : YoungDiagram) : Set ℤ := (μ.shiftedBetaSet c)ᶜ
@[simp, grind =] theorem mem_betaSetCompl_compl_iff {c : ℤ} {μ : YoungDiagram} {q : ℤ} :
    q ∈ betaSetCompl c μ ↔ q ∉ alphaSet c μ := by rfl
theorem disjoint_alphaSet_betaSetCompl (c : ℤ) (μ : YoungDiagram) :
    Disjoint (alphaSet c μ) (betaSetCompl c μ) := disjoint_compl_right
@[simp] theorem alphaSet_union_betaSetCompl (c : ℤ) (μ : YoungDiagram) :
    alphaSet c μ ∪ betaSetCompl c μ = Set.univ := Set.union_compl_self _
theorem isMayaSet_alphaSet (c : ℤ) (μ : YoungDiagram) : Abacus.IsMayaSet (alphaSet c μ) :=
  Abacus.isMayaSet_shiftedBetaSet c μ
theorem add_mem_alphaSet_iff (c : ℤ) (μ : YoungDiagram) (q : ℤ) :
    q + c ∈ alphaSet c μ ↔ q ∈ alphaSet 0 μ := by
  simp only [mem_alphaSet_iff, add_zero]; exact exists_congr fun _ ↦ ⟨by omega, by omega⟩
@[simp] theorem alphaSet_bot (c : ℤ) : alphaSet c ⊥ = {q : ℤ | q ≤ c} :=
  YoungDiagram.shiftedBetaSet_bot c
theorem alphaSet_inj {c₁ c₂ : ℤ} {μ₁ μ₂ : YoungDiagram} :
    alphaSet c₁ μ₁ = alphaSet c₂ μ₂ ↔ c₁ = c₂ ∧ μ₁ = μ₂ := YoungDiagram.shiftedBetaSet_inj
theorem mem_alphaSet_of_le {c : ℤ} {μ : YoungDiagram} {q : ℤ} (hq : q ≤ c - (μ.colLen 0 : ℤ)) :
    q ∈ alphaSet c μ := by
  rw [mem_alphaSet_iff]; refine ⟨(c - q).toNat, ?_⟩
  rw [μ.rowLen_eq_zero_of_colLen_le (by omega), Int.toNat_of_nonneg (by omega)]; omega
theorem notMem_alphaSet_of_gt {c : ℤ} {μ : YoungDiagram} {q : ℤ} (hq : (μ.rowLen 0 : ℤ) + c < q) :
    q ∉ alphaSet c μ := by
  rw [mem_alphaSet_iff]; rintro ⟨i, rfl⟩; have := μ.rowLen_anti 0 i (Nat.zero_le i); omega

/-- Column characterization: $q \in \beta_c(\mu) \iff \exists j,\, j + 1 - \mu'_j + c = q$. -/
theorem mem_betaSetCompl_iff {c : ℤ} {μ : YoungDiagram} {q : ℤ} :
    q ∈ betaSetCompl c μ ↔ ∃ j : ℕ, (j : ℤ) + 1 - (μ.colLen j : ℤ) + c = q := by
  classical rw [mem_betaSetCompl_compl_iff, mem_alphaSet_iff]
  refine ⟨fun hnot ↦ ?_, fun ⟨j, hj⟩ ⟨i, hi⟩ ↦ by
    have := μ.rowLen_add_colLen_ne_add_add_one i j; omega⟩
  have hex : ∃ k : ℕ, (μ.rowLen k : ℤ) - (k : ℤ) + c < q := ⟨μ.colLen 0 + (c - q + 1).toNat, by
    rw [μ.rowLen_eq_zero_of_colLen_le (Nat.le_add_right _ _)]; omega⟩
  let k₀ := Nat.find hex; have hk₀ : (μ.rowLen k₀ : ℤ) - (k₀ : ℤ) + c < q := Nat.find_spec hex
  let j₀ := (q - c + (k₀ : ℤ) - 1).toNat
  have hj₀ : (j₀ : ℤ) = q - c + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
  have hcol_le : μ.colLen j₀ ≤ k₀ := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr
    (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega))
  have hk₀_le : k₀ ≤ μ.colLen j₀ := by
    rcases eq_or_ne k₀ 0 with _ | _; · omega
    have := not_lt.mp (Nat.find_min hex (by omega : k₀ - 1 < k₀))
    have : (μ.rowLen (k₀ - 1) : ℤ) - ((k₀ - 1 : ℕ) : ℤ) + c ≠ q := fun h ↦ hnot ⟨k₀ - 1, h⟩
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega :
      j₀ < μ.rowLen (k₀ - 1))); omega
  exact ⟨j₀, by omega⟩
/-- Conjugate Maya relation: $q \in \alpha_c(\mu') \iff 1 - q + 2c \in \beta_c(\mu)$. -/
theorem mem_alphaSet_transpose_iff (c : ℤ) (μ : YoungDiagram) (q : ℤ) :
    q ∈ alphaSet c μ.transpose ↔ 1 - q + 2 * c ∈ betaSetCompl c μ := by
  rw [mem_alphaSet_iff, mem_betaSetCompl_iff]
  exact exists_congr fun i ↦ by rw [μ.rowLen_transpose]; omega
theorem mem_alphaSet_zero_transpose_iff (μ : YoungDiagram) (q : ℤ) :
    q ∈ alphaSet 0 μ.transpose ↔ 1 - q ∉ alphaSet 0 μ := by
  simpa using mem_alphaSet_transpose_iff 0 μ q

/-! ### Section 4: Finite window truncation and stabilization of infinite operators -/
section WindowOperators

/-- Finite subsequence $a^{n,m} = (a_{-n+1}, \dots, a_m)$ on `Fin (n + m)`. -/
def windowSeq {R : Type*} (n m : ℕ) (a : ℤ → R) : Fin (n + m) → R :=
  fun k ↦ a ((k : ℤ) - (n : ℤ) + 1)
@[simp, grind =] theorem windowSeq_apply {R : Type*} (n m : ℕ) (a : ℤ → R) (k : Fin (n + m)) :
    windowSeq n m a k = a ((k : ℤ) - (n : ℤ) + 1) := by rfl
/-- Finite window projection $v^{n,m} \in \mathrm{ColState}(n + m)$ of $|\mu; c\rangle$. -/
noncomputable def windowState (n m : ℕ) (c : ℤ) (μ : YoungDiagram) : ColState (n + m) :=
  fun k ↦ by classical exact decide (((k : ℤ) - (n : ℤ) + 1) ∈ alphaSet c μ)
@[simp] theorem windowState_eq_true_iff {n m : ℕ} {c : ℤ} {μ : YoungDiagram} {k : Fin (n + m)} :
    windowState n m c μ k = true ↔ ((k : ℤ) - (n : ℤ) + 1) ∈ alphaSet c μ := by simp [windowState]
@[simp] theorem windowState_eq_false_iff {n m : ℕ} {c : ℤ} {μ : YoungDiagram} {k : Fin (n + m)} :
    windowState n m c μ k = false ↔ ((k : ℤ) - (n : ℤ) + 1) ∉ alphaSet c μ := by simp [windowState]

section FiniteNormalized
variable {K : Type*} [Field K]

/-- Normalized finite matrix coefficient for $\mathcal{A}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpA (a b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ) (μ lam : YoungDiagram) : K :=
  opA (windowSeq n m a) (windowSeq n m b) x y (windowState n m c μ) (windowState n m c lam) /
    (dualShiftedPowNat y (dualSeq b) n * dualShiftedPowNat x b m)
theorem finNormOpA_def (a b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ) (μ lam : YoungDiagram) :
    finNormOpA a b x y n m c μ lam =
      opA (windowSeq n m a) (windowSeq n m b) x y (windowState n m c μ) (windowState n m c lam) /
        (dualShiftedPowNat y (dualSeq b) n * dualShiftedPowNat x b m) := by rfl
/-- Normalized finite matrix coefficient for $\mathcal{B}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpB (a b : ℤ → K) (x y : K) (n m : ℕ) (c₁ c₂ : ℤ)
    (μ lam : YoungDiagram) : K :=
  opB (windowSeq n m a) (windowSeq n m b) x y (windowState n m c₁ μ) (windowState n m c₂ lam) /
    (dualShiftedPowNat y (dualSeq b) n * shiftedPowNat x a m)
/-- Normalized finite matrix coefficient for $\mathcal{C}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpC (a b : ℤ → K) (x y : K) (n m : ℕ) (c₁ c₂ : ℤ)
    (μ lam : YoungDiagram) : K :=
  opC (windowSeq n m a) (windowSeq n m b) x y (windowState n m c₁ μ) (windowState n m c₂ lam) /
    (shiftedPowNat y (dualSeq a) n * dualShiftedPowNat x b m)
/-- Normalized finite matrix coefficient for $\mathcal{D}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpD (a b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ) (μ lam : YoungDiagram) : K :=
  opD (windowSeq n m a) (windowSeq n m b) x y (windowState n m c μ) (windowState n m c lam) /
    (shiftedPowNat y (dualSeq a) n * shiftedPowNat x a m)
/-- Normalized finite matrix coefficient for $\widehat{\mathcal{A}}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpAHat (a b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ)
    (lam μ : YoungDiagram) : K :=
  dualOpA (windowSeq n m a) (windowSeq n m b) x y (windowState n m c lam) (windowState n m c μ) /
    (dualShiftedPowNat y (dualSeq a) n * dualShiftedPowNat x a m)
theorem finNormOpAHat_def (a b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ) (lam μ : YoungDiagram) :
    finNormOpAHat a b x y n m c lam μ =
      dualOpA (windowSeq n m a) (windowSeq n m b) x y (windowState n m c lam)
          (windowState n m c μ) /
        (dualShiftedPowNat y (dualSeq a) n * dualShiftedPowNat x a m) := by rfl
/-- Normalized finite matrix coefficient for $\widehat{\mathcal{B}}(x, y)$ on `[-n + 1, m]`
(with the L1359 typo $(x; b)^m \to (x \mid b)^m$ corrected so the right-tail factor cancels
$\widehat{b}_2 = x - b_k$ and the ratio stabilizes as $m \to \infty$). -/
noncomputable def finNormOpBHat (a b : ℤ → K) (x y : K) (n m : ℕ) (c₁ c₂ : ℤ)
    (lam μ : YoungDiagram) : K :=
  dualOpB (windowSeq n m a) (windowSeq n m b) x y (windowState n m c₁ lam) (windowState n m c₂ μ) /
    (dualShiftedPowNat y (dualSeq a) n * shiftedPowNat x b m)
/-- Normalized finite matrix coefficient for $\widehat{\mathcal{C}}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpCHat (a b : ℤ → K) (x y : K) (n m : ℕ) (c₁ c₂ : ℤ)
    (lam μ : YoungDiagram) : K :=
  dualOpC (windowSeq n m a) (windowSeq n m b) x y (windowState n m c₁ lam) (windowState n m c₂ μ) /
    (shiftedPowNat y (dualSeq b) n * dualShiftedPowNat x a m)
/-- Normalized finite matrix coefficient for $\widehat{\mathcal{D}}(x, y)$ on `[-n + 1, m]`. -/
noncomputable def finNormOpDHat (a b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ)
    (lam μ : YoungDiagram) : K :=
  dualOpD (windowSeq n m a) (windowSeq n m b) x y (windowState n m c lam) (windowState n m c μ) /
    (shiftedPowNat y (dualSeq b) n * shiftedPowNat x b m)
end FiniteNormalized

/-- Canonical negative stabilization bound for charged partitions `(μ, c)` and `(lam, c)`. -/
def windowNegBound (c : ℤ) (μ lam : YoungDiagram) : ℕ :=
  max (max (μ.colLen 0) (lam.colLen 0) + c.natAbs + 1) 1
theorem windowNegBound_def (c : ℤ) (μ lam : YoungDiagram) :
    windowNegBound c μ lam = max (max (μ.colLen 0) (lam.colLen 0) + c.natAbs + 1) 1 := by rfl
/-- Canonical positive stabilization bound for charged partitions `(μ, c)` and `(lam, c)`. -/
def windowPosBound (c : ℤ) (μ lam : YoungDiagram) : ℕ :=
  max (max (μ.rowLen 0) (lam.rowLen 0) + c.natAbs + 1) 1
theorem windowPosBound_def (c : ℤ) (μ lam : YoungDiagram) :
    windowPosBound c μ lam = max (max (μ.rowLen 0) (lam.rowLen 0) + c.natAbs + 1) 1 := by rfl
theorem windowNegBound_symm (c : ℤ) (μ lam : YoungDiagram) :
    windowNegBound c μ lam = windowNegBound c lam μ := by
  simp [windowNegBound, max_comm (μ.colLen 0)]
theorem windowPosBound_symm (c : ℤ) (μ lam : YoungDiagram) :
    windowPosBound c μ lam = windowPosBound c lam μ := by
  simp [windowPosBound, max_comm (μ.rowLen 0)]
theorem one_le_windowNegBound (c : ℤ) (μ lam : YoungDiagram) : 1 ≤ windowNegBound c μ lam :=
  le_max_right _ _
theorem one_le_windowPosBound (c : ℤ) (μ lam : YoungDiagram) : 1 ≤ windowPosBound c μ lam :=
  le_max_right _ _
/-- Stabilization inequalities for `windowNegBound` and `windowPosBound`. -/
theorem windowBounds_ineq (c : ℤ) (μ lam : YoungDiagram) :
    (μ.colLen 0 : ℤ) + 1 ≤ windowNegBound c μ lam + c ∧
    (lam.colLen 0 : ℤ) + 1 ≤ windowNegBound c μ lam + c ∧
    (μ.rowLen 0 : ℤ) + c + 1 ≤ windowPosBound c μ lam ∧
    (lam.rowLen 0 : ℤ) + c + 1 ≤ windowPosBound c μ lam := by
  have : -(c.natAbs : ℤ) ≤ c ∧ c ≤ (c.natAbs : ℤ) :=
    ⟨neg_le_of_abs_le (by simp), le_of_abs_le (by simp)⟩
  simp only [windowNegBound, windowPosBound]; omega
theorem mem_alphaSet_of_le_neg_windowNegBound {c : ℤ} {μ lam : YoungDiagram} {q : ℤ}
    (hq : q ≤ -(windowNegBound c μ lam : ℤ) + 1) : q ∈ alphaSet c μ ∧ q ∈ alphaSet c lam := by
  have hb := windowBounds_ineq c μ lam
  exact ⟨mem_alphaSet_of_le (by omega), mem_alphaSet_of_le (by omega)⟩
theorem notMem_alphaSet_of_gt_windowPosBound {c : ℤ} {μ lam : YoungDiagram} {q : ℤ}
    (hq : (windowPosBound c μ lam : ℤ) < q) : q ∉ alphaSet c μ ∧ q ∉ alphaSet c lam := by
  have hb := windowBounds_ineq c μ lam
  exact ⟨notMem_alphaSet_of_gt (by omega), notMem_alphaSet_of_gt (by omega)⟩

/-! #### Single-row horizontal-edge forcing and evaluation -/
section Forcing
variable {R : Type*} [CommRing R]

/-- Prefix occupancy difference `# {j < k | v j = true} - # {j < k | w j = true}` for `opA`. -/
def horizDiff {M : ℕ} (v w : ColState M) (k : Fin (M + 1)) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k.1), ((v j).toNat - (w j).toNat : ℤ)
theorem horizDiff_def {M : ℕ} (v w : ColState M) (k : Fin (M + 1)) :
    horizDiff v w k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k.1), ((v j).toNat - (w j).toNat : ℤ) := by
  rfl
@[simp] theorem horizDiff_zero {M : ℕ} (v w : ColState M) : horizDiff v w 0 = 0 := by
  simp [horizDiff]
theorem horizDiff_succ {M : ℕ} (v w : ColState M) (k : Fin M) :
    horizDiff v w k.succ = horizDiff v w k.castSucc + ((v k).toNat - (w k).toNat : ℤ) := by
  have hf : Finset.univ.filter (fun j : Fin M ↦ j.1 < k.succ.1) =
      insert k (Finset.univ.filter (fun j : Fin M ↦ j.1 < k.castSucc.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [horizDiff, horizDiff, hf, Finset.sum_insert (by simp)]; ring
theorem horizDiff_swap {M : ℕ} (v w : ColState M) (k : Fin (M + 1)) :
    horizDiff w v k = -horizDiff v w k := by
  simp only [horizDiff, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Row admissibility for `opA`: `horizDiff v w k ∈ {0, 1}` everywhere and `0` at `Fin.last M`. -/
def IsRowAdmissible {M : ℕ} (v w : ColState M) : Prop :=
  (∀ k : Fin (M + 1), horizDiff v w k = 0 ∨ horizDiff v w k = 1) ∧ horizDiff v w (Fin.last M) = 0
theorem isRowAdmissible_iff {M : ℕ} (v w : ColState M) :
    IsRowAdmissible v w ↔
      (∀ k : Fin (M + 1), horizDiff v w k = 0 ∨ horizDiff v w k = 1) ∧
        horizDiff v w (Fin.last M) = 0 := Iff.rfl
instance instDecidableIsRowAdmissible {M : ℕ} (v w : ColState M) :
    Decidable (IsRowAdmissible v w) :=
  inferInstanceAs (Decidable ((∀ k : Fin (M + 1), horizDiff v w k = 0 ∨ horizDiff v w k = 1) ∧
    horizDiff v w (Fin.last M) = 0))
/-- Unique forced horizontal-edge configuration for `opA` on `(v, w)`. -/
def forcedHoriz {M : ℕ} (v w : ColState M) : Fin (M + 1) → Bool :=
  fun k ↦ decide (horizDiff v w k = 1)
@[simp] theorem forcedHoriz_zero {M : ℕ} (v w : ColState M) : forcedHoriz v w 0 = false := by
  simp [forcedHoriz]
private theorem rowTransfer_eq_ite_forcedHoriz {M : ℕ}
    (wt : Fin M → Bool → Bool → Bool → Bool → R) (v w : ColState M) (a b : Fin M → ℤ)
    (diff : Fin (M + 1) → ℤ) (hdiff0 : diff 0 = 0)
    (hdiff_succ : ∀ j : Fin M, diff j.succ = diff j.castSucc + (a j - b j))
    (hcons : ∀ (j : Fin M) (l r : Bool),
      (r.toNat : ℤ) - (l.toNat : ℤ) ≠ a j - b j → wt j l (v j) (w j) r = 0) :
    rowTransferOp wt false false v w =
      if (∀ k : Fin (M + 1), diff k = 0 ∨ diff k = 1) ∧ diff (Fin.last M) = 0 then
        ∏ k : Fin M, wt k (decide (diff k.castSucc = 1)) (v k) (w k) (decide (diff k.succ = 1))
      else 0 := by
  have huniq : ∀ {h : Fin (M + 1) → Bool}, h 0 = false →
      (∏ k : Fin M, wt k (h k.castSucc) (v k) (w k) (h k.succ)) ≠ 0 →
      ∀ k : Fin (M + 1), ((h k).toNat : ℤ) = diff k := fun h0 hprod k ↦ by
    induction k using Fin.induction with
    | zero => simp [h0, hdiff0]
    | succ j ih =>
      rw [hdiff_succ, ← ih]; by_contra hne
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ j) (hcons j _ _ (by omega)))
  rw [rowTransferOp_apply]; split_ifs with hadm
  · let h₀ : {h : Fin (M + 1) → Bool // h 0 = false ∧ h (Fin.last M) = false} :=
      ⟨fun k ↦ decide (diff k = 1), by simp [hdiff0], by simp [hadm.2]⟩
    refine Fintype.sum_eq_single h₀ fun h hne ↦ by_contra fun hprod ↦ hne (Subtype.ext (funext
      fun k ↦ by
        have hk := huniq h.2.1 hprod k
        cases hvk : h.1 k <;> (rw [hvk] at hk; simp [h₀, ← hk])))
  · refine Fintype.sum_eq_zero _ fun h ↦ by_contra fun hprod ↦ hadm ?_
    have hall := huniq h.2.1 hprod
    refine ⟨fun k ↦ ?_, by have hl := hall (Fin.last M); rw [h.2.2] at hl; simpa using hl.symm⟩
    have hk := hall k; cases hvk : h.1 k <;> (rw [hvk] at hk; simp [← hk])

/-- **Unique horizontal-edge forcing lemma for `opA`**. -/
theorem opA_eq_ite_forcedHoriz {M : ℕ} (a b : Fin M → R) (x y : R) (v w : ColState M) :
    opA a b x y v w = if IsRowAdmissible v w then
      ∏ k : Fin M, vertexWeight x y (a k) (b k)
        (forcedHoriz v w k.castSucc) (v k) (w k) (forcedHoriz v w k.succ) else 0 := by
  rw [opA_def, opM_def]
  exact rowTransfer_eq_ite_forcedHoriz _ v w _ _ (horizDiff v w) (horizDiff_zero v w)
    (horizDiff_succ v w) (fun j l r hne ↦ vertexWeight_eq_zero_of_ne_sum x y (a j) (b j) (by omega))
/-- **Unique horizontal-edge forcing lemma for `dualOpA`**. -/
theorem dualOpA_eq_ite_forcedHoriz {M : ℕ} (a b : Fin M → R) (x y : R) (v w : ColState M) :
    dualOpA a b x y v w = if IsRowAdmissible w v then
      ∏ k : Fin M, dualVertexWeight x y (a k) (b k)
        (forcedHoriz w v k.castSucc) (v k) (w k) (forcedHoriz w v k.succ) else 0 := by
  rw [dualOpA_def, dualOpM_def]
  exact rowTransfer_eq_ite_forcedHoriz _ v w _ _ (horizDiff w v) (horizDiff_zero w v)
    (horizDiff_succ w v)
    (fun j l r hne ↦ dualVertexWeight_eq_zero_of_ne_sum x y (a j) (b j) (by omega))
end Forcing
end WindowOperators

/-! ### Section 4.2: Skew diagrams, ribbons, and Maya characterization -/
section SkewRibbons

/-- The skew diagram $\lambda / \mu = \lambda.\mathrm{cells} \setminus \mu.\mathrm{cells}$. -/
def skewCells (μ lam : YoungDiagram) : Finset (ℕ × ℕ) := lam.cells \ μ.cells
@[simp, grind =] theorem mem_skewCells_iff {μ lam : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ skewCells μ lam ↔ p ∈ lam ∧ p ∉ μ := by simp [skewCells]
@[simp] theorem skewCells_self (μ : YoungDiagram) : skewCells μ μ = ∅ := Finset.sdiff_self _
/-- Content $c(\alpha) = j - i \in \mathbb{Z}$ of a box $\alpha = (i, j)$. -/
def cellContent (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - (p.1 : ℤ)
@[simp, grind =] theorem cellContent_apply (p : ℕ × ℕ) :
    cellContent p = (p.2 : ℤ) - (p.1 : ℤ) := by rfl
/-- Box `p = (i, j)` has a left neighbor `(i, j - 1)` in `S`. -/
def hasLeftNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop := 0 < p.2 ∧ (p.1, p.2 - 1) ∈ S
theorem hasLeftNeighbor_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    hasLeftNeighbor S p ↔ 0 < p.2 ∧ (p.1, p.2 - 1) ∈ S := Iff.rfl
/-- Box `p = (i, j)` has a right neighbor `(i, j + 1)` in `S`. -/
def hasRightNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop := (p.1, p.2 + 1) ∈ S
theorem hasRightNeighbor_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    hasRightNeighbor S p ↔ (p.1, p.2 + 1) ∈ S := Iff.rfl
/-- Box `p = (i, j)` has a top neighbor `(i - 1, j)` in `S`. -/
def hasTopNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ (p.1 - 1, p.2) ∈ S
theorem hasTopNeighbor_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    hasTopNeighbor S p ↔ 0 < p.1 ∧ (p.1 - 1, p.2) ∈ S := Iff.rfl
/-- Box `p = (i, j)` has a bottom neighbor `(i + 1, j)` in `S`. -/
def hasBottomNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop := (p.1 + 1, p.2) ∈ S
theorem hasBottomNeighbor_iff {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    hasBottomNeighbor S p ↔ (p.1 + 1, p.2) ∈ S := Iff.rfl
instance instDecidableHasLeftNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (hasLeftNeighbor S p) := inferInstanceAs (Decidable (0 < p.2 ∧ (p.1, p.2 - 1) ∈ S))
instance instDecidableHasRightNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (hasRightNeighbor S p) := inferInstanceAs (Decidable ((p.1, p.2 + 1) ∈ S))
instance instDecidableHasTopNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (hasTopNeighbor S p) := inferInstanceAs (Decidable (0 < p.1 ∧ (p.1 - 1, p.2) ∈ S))
instance instDecidableHasBottomNeighbor (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (hasBottomNeighbor S p) := inferInstanceAs (Decidable ((p.1 + 1, p.2) ∈ S))
/-- A finite set `S` of cells contains no $2 \times 2$ block of squares. -/
def SetNoTwoByTwo (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ, ¬ ((i, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i + 1, j) ∈ S ∧ (i + 1, j + 1) ∈ S)
/-- The skew diagram $\lambda / \mu$ contains no $2 \times 2$ block of squares. -/
def HasNoTwoByTwo (μ lam : YoungDiagram) : Prop := SetNoTwoByTwo (skewCells μ lam)
/-- A nonempty finite cell set with no $2 \times 2$ block, distinct contents forming a contiguous
interval `[k, K]`, and orthogonally adjacent consecutive-content boxes. -/
def IsRibbon (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ hne : S.Nonempty, SetNoTwoByTwo S ∧ Set.InjOn cellContent (S : Set (ℕ × ℕ)) ∧
    (∀ q : ℤ, S.inf' hne cellContent ≤ q → q ≤ S.sup' hne cellContent →
      ∃ p ∈ S, cellContent p = q) ∧
    (∀ p ∈ S, ∀ p' ∈ S, cellContent p + 1 = cellContent p' →
      (p.1 = p'.1 ∧ p.2 + 1 = p'.2) ∨ (p'.1 + 1 = p.1 ∧ p.2 = p'.2))
theorem isRibbon_iff {S : Finset (ℕ × ℕ)} :
    IsRibbon S ↔
      ∃ hne : S.Nonempty, SetNoTwoByTwo S ∧ Set.InjOn cellContent (S : Set (ℕ × ℕ)) ∧
        (∀ q : ℤ, S.inf' hne cellContent ≤ q → q ≤ S.sup' hne cellContent →
          ∃ p ∈ S, cellContent p = q) ∧
        (∀ p ∈ S, ∀ p' ∈ S, cellContent p + 1 = cellContent p' →
          (p.1 = p'.1 ∧ p.2 + 1 = p'.2) ∨ (p'.1 + 1 = p.1 ∧ p.2 = p'.2)) := Iff.rfl

theorem hasNoTwoByTwo_iff_injOn_cellContent {μ lam : YoungDiagram} :
    HasNoTwoByTwo μ lam ↔ Set.InjOn cellContent (skewCells μ lam : Set (ℕ × ℕ)) := by
  refine ⟨fun hno ↦ ?_, fun hinj i j ⟨h00, _, _, h11⟩ ↦ by
    have := hinj h00 h11 (by simp [cellContent]); simp at this⟩
  have hstep : ∀ d i₁ j₁ : ℕ,
      (i₁, j₁) ∈ skewCells μ lam → (i₁ + d, j₁ + d) ∈ skewCells μ lam → d = 0
    | 0, _, _, _, _ => rfl
    | d + 1, i₁, j₁, h1, h2 => by
      rw [mem_skewCells_iff] at h1 h2
      have h11 : (i₁ + 1, j₁ + 1) ∈ lam := lam.up_left_mem (by omega) (by omega) h2.1
      have hnot : ∀ a b, i₁ ≤ a → j₁ ≤ b → (a, b) ∉ μ :=
        fun a b ha hb h ↦ h1.2 (μ.up_left_mem ha hb h)
      refine False.elim (hno i₁ j₁ ?_); simp only [mem_skewCells_iff]
      exact ⟨h1, ⟨lam.up_left_mem (by omega) le_rfl h11, hnot _ _ le_rfl (by omega)⟩,
        ⟨lam.up_left_mem le_rfl (by omega) h11, hnot _ _ (by omega) le_rfl⟩,
        ⟨h11, hnot _ _ (by omega) (by omega)⟩⟩
  intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
  simp only [Finset.mem_coe, cellContent_apply] at hp₁ hp₂ heq
  rcases le_total i₁ i₂ with _ | _
  · have := hstep (i₂ - i₁) i₁ j₁ hp₁ (by convert hp₂ using 1; ext <;> omega); ext <;> omega
  · have := hstep (i₁ - i₂) i₂ j₂ hp₂ (by convert hp₁ using 1; ext <;> omega); ext <;> omega

private def diagCell (q : ℤ) (d : ℕ) : ℕ × ℕ := ((max (-q) 0).toNat + d, (max q 0).toNat + d)
private lemma cellContent_diagCell (q : ℤ) (d : ℕ) : cellContent (diagCell q d) = q := by
  simp only [cellContent_apply, diagCell, Nat.cast_add]; omega
private lemma eq_diagCell_of_cellContent {p : ℕ × ℕ} {q : ℤ} (hp : cellContent p = q) :
    ∃ d : ℕ, p = diagCell q d := by
  rcases p with ⟨i, j⟩; simp only [cellContent_apply] at hp
  rcases le_or_gt q 0 with hq | hq
  · exact ⟨j, by simp [diagCell, max_eq_left (by omega : 0 ≤ -q), max_eq_right hq]; omega⟩
  · exact ⟨i, by
      simp [diagCell, max_eq_right (by omega : -q ≤ 0), max_eq_left (by omega : 0 ≤ q)]; omega⟩

/-- Number of cells of content `q` in a Young diagram `ν`. -/
noncomputable def diagLen (ν : YoungDiagram) (q : ℤ) : ℕ :=
  (ν.cells.filter (fun p ↦ cellContent p = q)).card
private lemma diagCell_mem_iff_lt_diagLen (ν : YoungDiagram) (q : ℤ) (t : ℕ) :
    diagCell q t ∈ ν ↔ t < diagLen ν q := by
  have hinj : Function.Injective (diagCell q) := fun a b h ↦ by simp [diagCell] at h; omega
  have himg : ν.cells.filter (fun p ↦ cellContent p = q) =
      (Finset.range (diagLen ν q)).image (diagCell q) := by
    refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; exact le_rfl)
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hp
    obtain ⟨d, rfl⟩ := eq_diagCell_of_cellContent hp.2
    refine Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr ?_, rfl⟩
    have hcard := Finset.card_le_card (s := (Finset.range (d + 1)).image (diagCell q))
      (t := ν.cells.filter (fun p ↦ cellContent p = q)) fun x hx ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hs
        exact Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr (ν.up_left_mem
          (Nat.add_le_add_left (by omega) _) (Nat.add_le_add_left (by omega) _) hp.1),
          cellContent_diagCell q s⟩
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  have hmem : diagCell q t ∈ ν ↔ diagCell q t ∈ ν.cells.filter (fun p ↦ cellContent p = q) := by
    rw [Finset.mem_filter, YoungDiagram.mem_cells]; exact ⟨(⟨·, cellContent_diagCell q t⟩), (·.1)⟩
  rw [hmem, himg, Finset.mem_image]
  exact ⟨fun ⟨s, hs, heq⟩ ↦ by rw [Finset.mem_range] at hs; have := hinj heq; omega,
    fun ht ↦ ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩
private lemma mem_alphaSet_zero_iff_diagCell_left (ν : YoungDiagram) (q : ℤ) :
    q ∈ alphaSet 0 ν ↔
      let p := diagCell q (diagLen ν q)
      p.2 = 0 ∨ (p.1, p.2 - 1) ∈ ν := by
  set d := diagLen ν q; set p := diagCell q d
  have hp_not : p ∉ ν := by rw [diagCell_mem_iff_lt_diagLen]; omega
  have hp_cont : cellContent p = q := cellContent_diagCell q d
  have hrow_p : ν.rowLen p.1 ≤ p.2 := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hp_not)
  refine ⟨fun hα ↦ ?_, fun hcond ↦ mem_alphaSet_iff.mpr ⟨p.1, ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_alphaSet_iff.mp hα
    by_cases hj0 : p.2 = 0; · exact Or.inl hj0
    right; rcases lt_trichotomy i p.1 with hlt | rfl | hgt
    · have hd : 0 < d := by_contra fun hd0 ↦ by
        simp only [p, diagCell, show d = 0 by omega, add_zero] at hlt hj0
        rcases le_or_gt q 0 with hq | hq
        · simp [max_eq_right hq] at hj0
        · simp [max_eq_right (by omega : -q ≤ 0)] at hlt
      have hprev := YoungDiagram.mem_iff_lt_rowLen.mp
        ((diagCell_mem_iff_lt_diagLen ν q (d - 1)).mpr (by omega))
      have := ν.rowLen_anti i (p.1 - 1) (by omega)
      have h1 : (max (-q) 0).toNat + (d - 1) = p.1 - 1 := by simp only [p, diagCell]; omega
      have h2 : (max q 0).toNat + (d - 1) = p.2 - 1 := by simp only [p, diagCell]; omega
      rw [h1, h2] at hprev; simp only [cellContent_apply] at hp_cont; omega
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by simp only [cellContent_apply] at hp_cont; omega)
    · have := ν.rowLen_anti p.1 i (by omega); simp only [cellContent_apply] at hp_cont; omega
  · have hge : p.2 ≤ ν.rowLen p.1 := hcond.elim (by omega)
      (fun hl ↦ Nat.le_of_lt_succ (by have := YoungDiagram.mem_iff_lt_rowLen.mp hl; omega))
    simp only [cellContent_apply] at hp_cont; omega
/-- Diagonal length recurrence across consecutive contents `q` and `q + 1`. -/
theorem diagLen_succ_eq (ν : YoungDiagram) (q : ℤ) [Decidable (q + 1 ∈ alphaSet 0 ν)] :
    (diagLen ν (q + 1) : ℤ) = (diagLen ν q : ℤ) + (if q ≤ -1 then 1 else 0) -
      if q + 1 ∈ alphaSet 0 ν then 1 else 0 := by
  set d' := diagLen ν (q + 1); set p' := diagCell (q + 1) d'
  have hp'_not : p' ∉ ν := by rw [diagCell_mem_iff_lt_diagLen]; omega
  have hmem_iff := mem_alphaSet_zero_iff_diagCell_left ν (q + 1)
  have hup : ∀ t, diagCell q t = (p'.1 + 1, p'.2) → diagLen ν q ≤ t := fun t heq ↦
    not_lt.mp (mt (diagCell_mem_iff_lt_diagLen ν q t).mpr
      (heq ▸ fun hm ↦ hp'_not (ν.up_left_mem (Nat.le_succ _) le_rfl hm)))
  have hnot_le : ∀ t, diagCell q t = (p'.1, p'.2 - 1) → (p'.1, p'.2 - 1) ∉ ν →
      diagLen ν q ≤ t := fun t heq hn ↦
    not_lt.mp (mt (diagCell_mem_iff_lt_diagLen ν q t).mpr (heq ▸ hn))
  have hlow : ∀ t, t + 1 ≤ d' →
      diagCell q t = ((diagCell (q + 1) (d' - 1)).1, (diagCell (q + 1) (d' - 1)).2 - 1) →
      t < diagLen ν q := fun t ht heq ↦ (diagCell_mem_iff_lt_diagLen ν q t).mp
    (heq ▸ ν.up_left_mem le_rfl (Nat.pred_le _)
      ((diagCell_mem_iff_lt_diagLen ν _ _).mpr (by omega)))
  by_cases hα : q + 1 ∈ alphaSet 0 ν
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h]; have hcond := hmem_iff.mp hα; split_ifs with hq
    · have := hup d' (by simp [p', diagCell]; omega); rcases eq_or_ne d' 0 with _ | _; · omega
      have hl := hcond.resolve_left (by change p'.2 ≠ 0; simp [p', diagCell]; omega)
      have := (diagCell_mem_iff_lt_diagLen ν q (d' - 1)).mp
        (by convert hl using 1; simp [diagCell]; omega); omega
    · have hl := hcond.resolve_left (by change p'.2 ≠ 0; simp [p', diagCell]; omega)
      have := (diagCell_mem_iff_lt_diagLen ν q d').mp
        (by convert hl using 1; simp [diagCell]; omega)
      have := hup (d' + 1) (by simp [p', diagCell]; omega); omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    have hcond : p'.2 ≠ 0 ∧ (p'.1, p'.2 - 1) ∉ ν :=
      ⟨fun h0 ↦ hα (hmem_iff.mpr (Or.inl h0)), fun hl ↦ hα (hmem_iff.mpr (Or.inr hl))⟩
    split_ifs with hq
    · have hd'_pos : 0 < d' :=
        by_contra fun hd0 ↦ hcond.1 (by simp only [p', diagCell, show d' = 0 by omega]; omega)
      have := hnot_le (d' - 1) (by simp [p', diagCell]; omega) hcond.2
      rcases eq_or_ne (d' - 1) 0 with _ | _; · omega
      have := hlow (d' - 2) (by omega) (by simp [diagCell]; omega); omega
    · have := hnot_le d' (by simp [p', diagCell]; omega) hcond.2
      rcases eq_or_ne d' 0 with _ | _; · omega
      have := hlow (d' - 1) (by omega) (by simp [diagCell]; omega); omega
private lemma diagLen_eq_zero_of_lt {ν : YoungDiagram} {q : ℤ} (hq : q ≤ -(ν.colLen 0 : ℤ)) :
    diagLen ν q = 0 := by_contra fun hne ↦ by
  have := YoungDiagram.mem_iff_lt_colLen.mp
    ((diagCell_mem_iff_lt_diagLen ν q 0).mpr (Nat.pos_of_ne_zero hne))
  have := ν.colLen_anti 0 (diagCell q 0).2 (Nat.zero_le _); simp [diagCell] at *; omega
private lemma diagLen_eq_zero_of_ge {ν : YoungDiagram} {q : ℤ} (hq : (ν.rowLen 0 : ℤ) ≤ q) :
    diagLen ν q = 0 := by_contra fun hne ↦ by
  have := YoungDiagram.mem_iff_lt_rowLen.mp
    ((diagCell_mem_iff_lt_diagLen ν q 0).mpr (Nat.pos_of_ne_zero hne))
  have := ν.rowLen_anti 0 (diagCell q 0).1 (Nat.zero_le _); simp [diagCell] at *; omega
private lemma horizDiff_windowState_eq_diagLen_sub_of_le {n m : ℕ} {c : ℤ} {μ lam : YoungDiagram}
    (hμ : (μ.colLen 0 : ℤ) ≤ (n : ℤ) + c) (hlam : (lam.colLen 0 : ℤ) ≤ (n : ℤ) + c)
    (k : Fin (n + m + 1)) :
    horizDiff (windowState n m c μ) (windowState n m c lam) k =
      (diagLen lam ((k : ℤ) - (n : ℤ) - c) : ℤ) - (diagLen μ ((k : ℤ) - (n : ℤ) - c) : ℤ) := by
  induction k using Fin.induction with
  | zero =>
    rw [horizDiff_zero]
    change _ = (diagLen lam ((0 : ℤ) - (n : ℤ) - c) : ℤ) - (diagLen μ ((0 : ℤ) - (n : ℤ) - c) : ℤ)
    rw [diagLen_eq_zero_of_lt (ν := lam) (by omega), diagLen_eq_zero_of_lt (ν := μ) (by omega)]; rfl
  | succ j ih =>
    classical
    rw [horizDiff_succ, ih]; set q := ((j.castSucc : ℕ) : ℤ) - (n : ℤ) - c
    rw [(by simp [q]; ring : ((j.succ : ℕ) : ℤ) - (n : ℤ) - c = q + 1),
      diagLen_succ_eq lam q, diagLen_succ_eq μ q]
    have hval : ∀ ν : YoungDiagram, ((windowState n m c ν j).toNat : ℤ) =
        if q + 1 ∈ alphaSet 0 ν then 1 else 0 := fun ν ↦ by
      have hiff : windowState n m c ν j = true ↔ q + 1 ∈ alphaSet 0 ν := by
        rw [windowState_eq_true_iff, ← add_mem_alphaSet_iff c ν]
        convert Iff.rfl using 2; simp [q]; ring
      by_cases h : q + 1 ∈ alphaSet 0 ν
      · simp [h, hiff.mpr h]
      · simp [h, Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht)]
    rw [hval μ, hval lam]; by_cases h1 : q ≤ -1 <;> by_cases h2 : q + 1 ∈ alphaSet 0 μ <;>
      by_cases h3 : q + 1 ∈ alphaSet 0 lam <;> simp [h1, h2, h3] <;> omega

/-- **Horizontal-edge occupancy equals skew diagonal count**. -/
theorem horizDiff_windowState_eq_diagLen_sub {n m : ℕ} {c : ℤ} {μ lam : YoungDiagram}
    (hn : windowNegBound c μ lam ≤ n) (k : Fin (n + m + 1)) :
    horizDiff (windowState n m c μ) (windowState n m c lam) k =
      (diagLen lam ((k : ℤ) - (n : ℤ) - c) : ℤ) - (diagLen μ ((k : ℤ) - (n : ℤ) - c) : ℤ) :=
  have hb := windowBounds_ineq c μ lam
  horizDiff_windowState_eq_diagLen_sub_of_le (by omega) (by omega) k
/-- Diagonal-length gap characterization for `μ ≤ lam` with no $2 \times 2$ block. -/
theorem diagLen_eq_of_le_noTwoByTwo {μ lam : YoungDiagram}
    (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam) (q : ℤ) :
    diagLen μ q ≤ diagLen lam q ∧ diagLen lam q ≤ diagLen μ q + 1 ∧
      (q ∈ (skewCells μ lam).image cellContent ↔ diagLen lam q = diagLen μ q + 1) := by
  have hinj := hasNoTwoByTwo_iff_injOn_cellContent.mp hno
  have hsub : diagLen μ q ≤ diagLen lam q := by_contra fun hgt ↦
    (by rw [diagCell_mem_iff_lt_diagLen]; omega : diagCell q (diagLen lam q) ∉ lam)
      (hle ((diagCell_mem_iff_lt_diagLen μ q _).mpr (by omega)))
  have hgap : diagLen lam q ≤ diagLen μ q + 1 := by_contra fun hgt ↦ by
    have hc : ∀ t, t = diagLen μ q ∨ t = diagLen μ q + 1 → diagCell q t ∈ skewCells μ lam :=
      fun t ht ↦ by rw [mem_skewCells_iff, diagCell_mem_iff_lt_diagLen,
        diagCell_mem_iff_lt_diagLen]; omega
    have heq := hinj (hc _ (Or.inl rfl)) (hc _ (Or.inr rfl))
      (by rw [cellContent_diagCell, cellContent_diagCell])
    simp only [diagCell, Prod.mk.injEq] at heq; omega
  refine ⟨hsub, hgap, Finset.mem_image.trans ⟨fun ⟨p, hp, hq_eq⟩ ↦ ?_,
    fun heq ↦ ⟨diagCell q (diagLen μ q), ?_, cellContent_diagCell q _⟩⟩⟩
  · obtain ⟨t, rfl⟩ := eq_diagCell_of_cellContent hq_eq
    rw [mem_skewCells_iff, diagCell_mem_iff_lt_diagLen, diagCell_mem_iff_lt_diagLen] at hp; omega
  · rw [mem_skewCells_iff, diagCell_mem_iff_lt_diagLen, diagCell_mem_iff_lt_diagLen]; omega
/-- Row admissibility characterization on any sufficiently wide window `(n, m)`. -/
theorem isRowAdmissible_windowState_iff_of_le {n m : ℕ} {c : ℤ} {μ lam : YoungDiagram}
    (hμL : (μ.colLen 0 : ℤ) ≤ (n : ℤ) + c) (hlL : (lam.colLen 0 : ℤ) ≤ (n : ℤ) + c)
    (hμR : (μ.rowLen 0 : ℤ) + c ≤ (m : ℤ)) (hlR : (lam.rowLen 0 : ℤ) + c ≤ (m : ℤ)) :
    IsRowAdmissible (windowState n m c μ) (windowState n m c lam) ↔
      μ ≤ lam ∧ HasNoTwoByTwo μ lam := by
  refine ⟨fun ⟨h01, _⟩ ↦ ?_, fun ⟨hle, hno⟩ ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · have hdiag : ∀ q : ℤ, diagLen μ q ≤ diagLen lam q ∧ diagLen lam q ≤ diagLen μ q + 1 := fun q ↦
      if hlow : q ≤ -(n : ℤ) - c then by
        rw [diagLen_eq_zero_of_lt (ν := μ) (by omega), diagLen_eq_zero_of_lt (ν := lam) (by omega)]
        omega
      else if hhigh : (m : ℤ) - c < q then by
        rw [diagLen_eq_zero_of_ge (ν := μ) (by omega), diagLen_eq_zero_of_ge (ν := lam) (by omega)]
        omega
      else by
        have hk01 := h01 ⟨(q + (n : ℤ) + c).toNat, by omega⟩
        rw [horizDiff_windowState_eq_diagLen_sub_of_le hμL hlL,
          (by omega : (((q + (n : ℤ) + c).toNat : ℤ) - (n : ℤ) - c) = q)] at hk01; omega
    refine ⟨fun p hp ↦ ?_, hasNoTwoByTwo_iff_injOn_cellContent.mpr fun p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
    · obtain ⟨t, hp_eq⟩ := eq_diagCell_of_cellContent (rfl : cellContent p = cellContent p)
      rw [hp_eq, diagCell_mem_iff_lt_diagLen] at hp ⊢
      exact lt_of_lt_of_le hp (hdiag (cellContent p)).1
    · simp only [Finset.mem_coe, mem_skewCells_iff] at hp₁ hp₂
      obtain ⟨t₁, hp₁_eq⟩ := eq_diagCell_of_cellContent (rfl : cellContent p₁ = cellContent p₁)
      obtain ⟨t₂, hp₂_eq⟩ := eq_diagCell_of_cellContent (heq.symm : cellContent p₂ = cellContent p₁)
      rw [hp₁_eq, diagCell_mem_iff_lt_diagLen, diagCell_mem_iff_lt_diagLen] at hp₁
      rw [hp₂_eq, diagCell_mem_iff_lt_diagLen, diagCell_mem_iff_lt_diagLen] at hp₂
      rw [hp₁_eq, hp₂_eq]; have := hdiag (cellContent p₁); exact congrArg _ (by omega)
  · rw [horizDiff_windowState_eq_diagLen_sub_of_le hμL hlL]
    have := diagLen_eq_of_le_noTwoByTwo hle hno ((k : ℤ) - (n : ℤ) - c); omega
  · rw [horizDiff_windowState_eq_diagLen_sub_of_le hμL hlL]; simp only [Fin.val_last, Nat.cast_add]
    rw [diagLen_eq_zero_of_ge (ν := lam) (by omega), diagLen_eq_zero_of_ge (ν := μ) (by omega)]; rfl
/-- **Row admissibility characterization** on any stabilized window `(n, m)`. -/
theorem isRowAdmissible_windowState_iff {n m : ℕ} {c : ℤ} {μ lam : YoungDiagram}
    (hn : windowNegBound c μ lam ≤ n) (hm : windowPosBound c μ lam ≤ m) :
    IsRowAdmissible (windowState n m c μ) (windowState n m c lam) ↔
      μ ≤ lam ∧ HasNoTwoByTwo μ lam :=
  have hb := windowBounds_ineq c μ lam
  isRowAdmissible_windowState_iff_of_le (by omega) (by omega) (by omega) (by omega)

/-- Reindex a product over `Fin (n + m)` to `Finset.Icc (-n + 1) m`. -/
theorem prod_window_eq_prod_Icc {M : Type*} [CommMonoid M] (n m : ℕ) (f : ℤ → M) :
    (∏ k : Fin (n + m), f ((k : ℤ) - (n : ℤ) + 1)) = ∏ q ∈ Finset.Icc (-(n : ℤ) + 1) m, f q :=
  Finset.prod_bij (fun (k : Fin (n + m)) _ ↦ (k : ℤ) - (n : ℤ) + 1)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun q hq ↦ ⟨⟨(q + (n : ℤ) - 1).toNat, by rw [Finset.mem_Icc] at hq; omega⟩,
      Finset.mem_univ _, by rw [Finset.mem_Icc] at hq; simp; omega⟩) (fun _ _ ↦ rfl)
private lemma dualShiftedPowNat_eq_prod_Icc {R : Type*} [CommRing R] (b : ℤ → R) (x y : R)
    (n m : ℕ) :
    dualShiftedPowNat y (dualSeq b) n = ∏ q ∈ Finset.Icc (-(n : ℤ) + 1) 0, (1 + b q * y) ∧
    dualShiftedPowNat x b m = ∏ q ∈ Finset.Icc (1 : ℤ) m, (1 - b q * x) := by
  refine ⟨?_, ?_⟩
  · rw [dualShiftedPowNat_dualSeq]
    exact Finset.prod_bij (fun (i : ℕ) _ ↦ -(i : ℤ))
      (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨(-q).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hq; omega),
        by rw [Finset.mem_Icc] at hq; omega⟩) (fun _ _ ↦ by simp)
  · rw [dualShiftedPowNat_def]
    exact Finset.prod_bij (fun (i : ℕ) _ ↦ (i : ℤ) + 1)
      (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨(q - 1).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hq; omega),
        by rw [Finset.mem_Icc] at hq; omega⟩) (fun _ _ ↦ rfl)
private lemma prod_Icc_norm_eq {K : Type*} [Field K] (d : ℤ → K) (x y : K) (n m : ℕ) (f : ℤ → K) :
    (∏ q ∈ Finset.Icc (-(n : ℤ) + 1) m, f q) /
        (dualShiftedPowNat y (dualSeq d) n * dualShiftedPowNat x d m) =
      ∏ q ∈ Finset.Icc (-(n : ℤ) + 1) m,
        f q / (if q ≤ 0 then 1 + d q * y else 1 - d q * x) := by
  have ⟨hd1, hd2⟩ := dualShiftedPowNat_eq_prod_Icc d x y n m
  have hden : dualShiftedPowNat y (dualSeq d) n * dualShiftedPowNat x d m =
      ∏ q ∈ Finset.Icc (-(n : ℤ) + 1) m, if q ≤ 0 then 1 + d q * y else 1 - d q * x := by
    have hsp : Finset.Icc (-(n : ℤ) + 1) m = Finset.Icc (-(n : ℤ) + 1) 0 ∪ Finset.Icc 1 m := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsp, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega), hd1, hd2]
    congr 1 <;> refine Finset.prod_congr rfl fun q hq ↦ by rw [Finset.mem_Icc] at hq; simp; omega
  rw [hden, Finset.prod_div_distrib]
/-- Forced horizontal edges and vertical states on a stabilized window for `μ ≤ lam`. -/
theorem forcedHoriz_windowState_eq {n m : ℕ} {μ lam : YoungDiagram} (c : ℤ)
    (hn : windowNegBound c μ lam ≤ n) (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam)
    (k : Fin (n + m)) [Decidable ((k : ℤ) - (n : ℤ) + 1 - c ∈ alphaSet 0 μ)]
    [Decidable ((k : ℤ) - (n : ℤ) + 1 - c ∈ alphaSet 0 lam)] :
    let p := (k : ℤ) - (n : ℤ) + 1; let C := (skewCells μ lam).image cellContent
    forcedHoriz (windowState n m c μ) (windowState n m c lam) k.castSucc = decide (p - 1 - c ∈ C) ∧
      forcedHoriz (windowState n m c μ) (windowState n m c lam) k.succ = decide (p - c ∈ C) ∧
      windowState n m c μ k = decide (p - c ∈ alphaSet 0 μ) ∧
      windowState n m c lam k = decide (p - c ∈ alphaSet 0 lam) := by
  intro p C
  have hf : ∀ (j : Fin (n + m + 1)) (q : ℤ), ((j : ℕ) : ℤ) - (n : ℤ) - c = q →
      forcedHoriz (windowState n m c μ) (windowState n m c lam) j = decide (q ∈ C) := by
    intro j q hq; simp only [forcedHoriz, decide_eq_decide]
    rw [horizDiff_windowState_eq_diagLen_sub hn, hq, (diagLen_eq_of_le_noTwoByTwo hle hno q).2.2]
    have := (diagLen_eq_of_le_noTwoByTwo hle hno q).1; omega
  have hw : ∀ (ν : YoungDiagram) [Decidable (p - c ∈ alphaSet 0 ν)],
      windowState n m c ν k = decide (p - c ∈ alphaSet 0 ν) := fun ν _ ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, decide_eq_true_iff, ← add_mem_alphaSet_iff c ν]
    simp [p]
  exact ⟨hf k.castSucc (p - 1 - c) (by simp [p]), hf k.succ (p - c) (by simp [p]; ring),
    hw μ, hw lam⟩

/-- Content bounds for cells of a skew diagram $\lambda / \mu$. -/
theorem skewCells_content_bounds {μ lam : YoungDiagram} {u : ℤ}
    (hu : u ∈ (skewCells μ lam).image cellContent) :
    -(lam.colLen 0 : ℤ) + 1 ≤ u ∧ u ≤ (lam.rowLen 0 : ℤ) - 1 := by
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hu; rw [mem_skewCells_iff] at hp
  have := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hp.1) (lam.colLen_anti 0 j (by omega))
  have := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hp.1) (lam.rowLen_anti 0 i (by omega))
  simp only [cellContent_apply]; omega

/-! #### Stabilization of finite windows and infinite row transfer operators -/
section Stabilization
variable {K : Type*} [Field K]

private lemma finNorm_eq_of_ge_core {n m n₀ m₀ : ℕ} (c : ℤ) (μ lam : YoungDiagram) (d : ℤ → K)
    (x y : K) (hn₀ : n₀ = windowNegBound c μ lam) (hm₀ : m₀ = windowPosBound c μ lam)
    (hn : n₀ ≤ n) (hm : m₀ ≤ m)
    (hy : ∀ k : ℕ, n₀ ≤ k → k < n → 1 + d (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, m₀ ≤ k → k < m → 1 - d ((k : ℤ) + 1) * x ≠ 0)
    (wt : ℤ → Bool → Bool → Bool → Bool → K) (hfttf : ∀ p, wt p false true true false = 1 + d p * y)
    (hffff : ∀ p, wt p false false false false = 1 - d p * x)
    (top bot : YoungDiagram) (hpair : top = μ ∧ bot = lam ∨ top = lam ∧ bot = μ) :
    (if IsRowAdmissible (windowState n m c μ) (windowState n m c lam) then
      ∏ k : Fin (n + m), wt ((k : ℤ) - (n : ℤ) + 1)
        (forcedHoriz (windowState n m c μ) (windowState n m c lam) k.castSucc)
        (windowState n m c top k) (windowState n m c bot k)
        (forcedHoriz (windowState n m c μ) (windowState n m c lam) k.succ) else 0) /
      (dualShiftedPowNat y (dualSeq d) n * dualShiftedPowNat x d m) =
    (if IsRowAdmissible (windowState n₀ m₀ c μ) (windowState n₀ m₀ c lam) then
      ∏ k : Fin (n₀ + m₀), wt ((k : ℤ) - (n₀ : ℤ) + 1)
        (forcedHoriz (windowState n₀ m₀ c μ) (windowState n₀ m₀ c lam) k.castSucc)
        (windowState n₀ m₀ c top k) (windowState n₀ m₀ c bot k)
        (forcedHoriz (windowState n₀ m₀ c μ) (windowState n₀ m₀ c lam) k.succ) else 0) /
      (dualShiftedPowNat y (dualSeq d) n₀ * dualShiftedPowNat x d m₀) := by
  subst hn₀ hm₀; classical
  by_cases h : μ ≤ lam ∧ HasNoTwoByTwo μ lam
  · rw [ite_eq_left_iff.mpr fun hna ↦ absurd ((isRowAdmissible_windowState_iff hn hm).mpr h) hna,
      ite_eq_left_iff.mpr fun hna ↦
        absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr h) hna]
    set n₀ := windowNegBound c μ lam; set m₀ := windowPosBound c μ lam
    let C := (skewCells μ lam).image cellContent
    let F (p : ℤ) : K := wt p (decide (p - 1 - c ∈ C)) (decide (p - c ∈ alphaSet 0 top))
      (decide (p - c ∈ alphaSet 0 bot)) (decide (p - c ∈ C))
    have hrew : ∀ (n' m' : ℕ) (hn' : n₀ ≤ n'), (∏ k : Fin (n' + m'), wt ((k : ℤ) - (n' : ℤ) + 1)
        (forcedHoriz (windowState n' m' c μ) (windowState n' m' c lam) k.castSucc)
        (windowState n' m' c top k) (windowState n' m' c bot k)
        (forcedHoriz (windowState n' m' c μ) (windowState n' m' c lam) k.succ)) =
        ∏ p ∈ Finset.Icc (-(n' : ℤ) + 1) m', F p := fun n' m' hn' ↦ by
      rw [← prod_window_eq_prod_Icc n' m' F]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      obtain ⟨hl, hr, hμ, hlam⟩ := forcedHoriz_windowState_eq c hn' h.1 h.2 k
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp only [F, C]; rw [hl, hr, hμ, hlam])
    rw [hrew n m hn, hrew n₀ m₀ le_rfl, prod_Icc_norm_eq, prod_Icc_norm_eq]
    refine (Finset.prod_subset (Finset.Icc_subset_Icc (by omega) (by omega))
      fun p hp hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hp hnot; have := windowBounds_ineq c μ lam
    have h1 : p - 1 - c ∉ C := fun hm ↦ by have := skewCells_content_bounds hm; omega
    have h2 : p - c ∉ C := fun hm ↦ by have := skewCells_content_bounds hm; omega
    rcases lt_or_ge p (-(n₀ : ℤ) + 1) with hlt | hge
    · have hα := mem_alphaSet_of_le_neg_windowNegBound (c := c) (μ := μ) (lam := lam)
        (by omega : p ≤ _)
      have hα' : p - c ∈ alphaSet 0 top ∧ p - c ∈ alphaSet 0 bot := by
        have : p - c ∈ alphaSet 0 μ := (add_mem_alphaSet_iff c μ _).mp (by simpa using hα.1)
        have : p - c ∈ alphaSet 0 lam := (add_mem_alphaSet_iff c lam _).mp (by simpa using hα.2)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
      have hne := hy (-p).toNat (by omega) (by omega)
      simp only [F, h1, h2, hα'.1, hα'.2, decide_false, decide_true, hfttf,
        show p ≤ 0 by omega, ↓reduceIte]
      exact div_self ((by omega : -(((-p).toNat : ℕ) : ℤ) = p) ▸ hne)
    · have hα := notMem_alphaSet_of_gt_windowPosBound (c := c) (μ := μ) (lam := lam)
        (by omega : (m₀ : ℤ) < p)
      have hα' : p - c ∉ alphaSet 0 top ∧ p - c ∉ alphaSet 0 bot := by
        have h1' : p - c ∉ alphaSet 0 μ :=
          fun hm ↦ hα.1 (by simpa using (add_mem_alphaSet_iff c μ _).mpr hm)
        have h2' : p - c ∉ alphaSet 0 lam :=
          fun hm ↦ hα.2 (by simpa using (add_mem_alphaSet_iff c lam _).mpr hm)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
      have hne := hx (p - 1).toNat (by omega) (by omega)
      simp only [F, h1, h2, hα'.1, hα'.2, decide_false, hffff, show ¬ p ≤ 0 by omega, ↓reduceIte]
      exact div_self ((by omega : (((p - 1).toNat : ℕ) : ℤ) + 1 = p) ▸ hne)
  · rw [ite_eq_right_iff.mpr fun ha ↦ absurd ((isRowAdmissible_windowState_iff hn hm).mp ha) h,
      ite_eq_right_iff.mpr fun ha ↦
        absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mp ha) h, zero_div, zero_div]

/-- **Stabilization theorem for `finNormOpA`** (Section 4). -/
theorem finNormOpA_eq_of_ge (a b : ℤ → K) (x y : K) {n m : ℕ} (c : ℤ) (μ lam : YoungDiagram)
    (hn : windowNegBound c μ lam ≤ n) (hm : windowPosBound c μ lam ≤ m)
    (hy : ∀ k : ℕ, windowNegBound c μ lam ≤ k → k < n → 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, windowPosBound c μ lam ≤ k → k < m → 1 - b ((k : ℤ) + 1) * x ≠ 0) :
    finNormOpA a b x y n m c μ lam =
      finNormOpA a b x y (windowNegBound c μ lam) (windowPosBound c μ lam) c μ lam := by
  rw [finNormOpA, finNormOpA, opA_eq_ite_forcedHoriz, opA_eq_ite_forcedHoriz]
  exact finNorm_eq_of_ge_core c μ lam b x y rfl rfl hn hm hy hx
    (fun p ↦ vertexWeight x y (a p) (b p)) (fun _ ↦ vertexWeight_fttf _ _ _ _)
    (fun _ ↦ vertexWeight_ffff _ _ _ _) μ lam (Or.inl ⟨rfl, rfl⟩)
/-- **Stabilization theorem for `finNormOpAHat`** (Section 4). -/
theorem finNormOpAHat_eq_of_ge (a b : ℤ → K) (x y : K) {n m : ℕ} (c : ℤ) (lam μ : YoungDiagram)
    (hn : windowNegBound c μ lam ≤ n) (hm : windowPosBound c μ lam ≤ m)
    (hy : ∀ k : ℕ, windowNegBound c μ lam ≤ k → k < n → 1 + a (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, windowPosBound c μ lam ≤ k → k < m → 1 - a ((k : ℤ) + 1) * x ≠ 0) :
    finNormOpAHat a b x y n m c lam μ =
      finNormOpAHat a b x y (windowNegBound c μ lam) (windowPosBound c μ lam) c lam μ := by
  rw [finNormOpAHat, finNormOpAHat, dualOpA_eq_ite_forcedHoriz, dualOpA_eq_ite_forcedHoriz]
  exact finNorm_eq_of_ge_core c μ lam a x y rfl rfl hn hm hy hx
    (fun p ↦ dualVertexWeight x y (a p) (b p)) (fun _ ↦ dualVertexWeight_fttf _ _ _ _)
    (fun _ ↦ dualVertexWeight_ffff _ _ _ _) lam μ (Or.inr ⟨rfl, rfl⟩)

/-- Stabilized infinite-column row transfer matrix coefficient
$\langle \mu; c \mid \mathcal{A}_{a,b}(x, y) \mid \lambda; c \rangle$. -/
noncomputable def infOpA (a b : ℤ → K) (x y : K) (c : ℤ) (μ lam : YoungDiagram) : K :=
  finNormOpA a b x y (windowNegBound c μ lam) (windowPosBound c μ lam) c μ lam
theorem infOpA_def (a b : ℤ → K) (x y : K) (c : ℤ) (μ lam : YoungDiagram) :
    infOpA a b x y c μ lam =
      finNormOpA a b x y (windowNegBound c μ lam) (windowPosBound c μ lam) c μ lam := by rfl
/-- Stabilized dual infinite-column row transfer matrix coefficient
$\langle \lambda; c \mid \widehat{\mathcal{A}}_{a,b}(x, y) \mid \mu; c \rangle$. -/
noncomputable def infOpAHat (a b : ℤ → K) (x y : K) (c : ℤ) (lam μ : YoungDiagram) : K :=
  finNormOpAHat a b x y (windowNegBound c μ lam) (windowPosBound c μ lam) c lam μ
theorem infOpAHat_def (a b : ℤ → K) (x y : K) (c : ℤ) (lam μ : YoungDiagram) :
    infOpAHat a b x y c lam μ =
      finNormOpAHat a b x y (windowNegBound c μ lam) (windowPosBound c μ lam) c lam μ := by rfl
theorem infOpA_eq_finNormOpA (a b : ℤ → K) (x y : K) {n m : ℕ} (c : ℤ) (μ lam : YoungDiagram)
    (hn : windowNegBound c μ lam ≤ n) (hm : windowPosBound c μ lam ≤ m)
    (hy : ∀ k : ℕ, windowNegBound c μ lam ≤ k → k < n → 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, windowPosBound c μ lam ≤ k → k < m → 1 - b ((k : ℤ) + 1) * x ≠ 0) :
    infOpA a b x y c μ lam = finNormOpA a b x y n m c μ lam :=
  (finNormOpA_eq_of_ge a b x y c μ lam hn hm hy hx).symm
theorem infOpAHat_eq_finNormOpAHat (a b : ℤ → K) (x y : K) {n m : ℕ} (c : ℤ)
    (lam μ : YoungDiagram) (hn : windowNegBound c μ lam ≤ n) (hm : windowPosBound c μ lam ≤ m)
    (hy : ∀ k : ℕ, windowNegBound c μ lam ≤ k → k < n → 1 + a (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k : ℕ, windowPosBound c μ lam ≤ k → k < m → 1 - a ((k : ℤ) + 1) * x ≠ 0) :
    infOpAHat a b x y c lam μ = finNormOpAHat a b x y n m c lam μ :=
  (finNormOpAHat_eq_of_ge a b x y c lam μ hn hm hy hx).symm

end Stabilization

/-- **Vanishing of `infOpA`** unless `μ ≤ lam ∧ HasNoTwoByTwo μ lam`. -/
theorem infOpA_eq_zero_of_not_le_or_twoByTwo {K : Type*} [Field K]
    (a b : ℤ → K) (x y : K) (c : ℤ) {μ lam : YoungDiagram}
    (h : ¬ (μ ≤ lam ∧ HasNoTwoByTwo μ lam)) : infOpA a b x y c μ lam = 0 := by
  rw [infOpA, finNormOpA, opA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun ha ↦
    False.elim (h ((isRowAdmissible_windowState_iff le_rfl le_rfl).mp ha)), zero_div]
/-- **Vanishing of `infOpAHat`** unless `μ ≤ lam ∧ HasNoTwoByTwo μ lam`. -/
theorem infOpAHat_eq_zero_of_not_le_or_twoByTwo {K : Type*} [Field K]
    (a b : ℤ → K) (x y : K) (c : ℤ) {lam μ : YoungDiagram}
    (h : ¬ (μ ≤ lam ∧ HasNoTwoByTwo μ lam)) : infOpAHat a b x y c lam μ = 0 := by
  rw [infOpAHat, finNormOpAHat, dualOpA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun ha ↦
    False.elim (h ((isRowAdmissible_windowState_iff le_rfl le_rfl).mp ha)), zero_div]

/-- Maximal contiguous end-content of `C : Finset ℤ` starting at `k`. -/
noncomputable def maxContigContent (C : Finset ℤ) (k : ℤ) : ℤ :=
  if h : ∃ q ∈ C, k ≤ q ∧ Finset.Icc k q ⊆ C then
    (C.filter (fun q ↦ k ≤ q ∧ Finset.Icc k q ⊆ C)).max'
      (let ⟨q, hqC, hkq, hsub⟩ := h; ⟨q, Finset.mem_filter.mpr ⟨hqC, hkq, hsub⟩⟩)
  else k - 1
/-- Specification of `maxContigContent`: maximal contiguous right endpoint in `C`. -/
theorem maxContigContent_spec {C : Finset ℤ} {k : ℤ} (hk : k ∈ C) :
    k ≤ maxContigContent C k ∧ Finset.Icc k (maxContigContent C k) ⊆ C ∧
      maxContigContent C k + 1 ∉ C := by
  have hself : Finset.Icc k k ⊆ C := by rw [Finset.Icc_self]; exact Finset.singleton_subset_iff.2 hk
  let S := C.filter (fun q ↦ k ≤ q ∧ Finset.Icc k q ⊆ C)
  have hne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, le_rfl, hself⟩⟩
  have hK : maxContigContent C k = S.max' hne := dite_eq_left ⟨k, hk, le_rfl, hself⟩
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  refine ⟨hK ▸ hmem.2.1, hK ▸ hmem.2.2, fun hK1 ↦ ?_⟩; rw [hK] at hK1
  have hsub1 : Finset.Icc k (S.max' hne + 1) ⊆ C := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx
    exact (eq_or_lt_of_le hx.2).elim (· ▸ hK1) fun _ ↦
      hmem.2.2 (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
  have := Finset.le_max' S (S.max' hne + 1) (Finset.mem_filter.mpr ⟨hK1, by omega, hsub1⟩); omega
/-- Connected ribbon components of $\lambda / \mu$, sliced by maximal contiguous intervals. -/
noncomputable def ribbons (μ lam : YoungDiagram) : Finset (Finset (ℕ × ℕ)) :=
  let C := (skewCells μ lam).image cellContent
  (C.filter (fun k ↦ k - 1 ∉ C)).image
    (fun k ↦ (skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧
      cellContent p ≤ maxContigContent C k))
theorem ribbons_def (μ lam : YoungDiagram) :
    ribbons μ lam =
      let C := (skewCells μ lam).image cellContent
      (C.filter (fun k ↦ k - 1 ∉ C)).image
        (fun k ↦ (skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧
          cellContent p ≤ maxContigContent C k)) := by rfl

/-- Adjacency of consecutive-content cells in a skew diagram with no $2 \times 2$ block. -/
theorem skew_step_adj {μ lam : YoungDiagram} (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam)
    {p p' : ℕ × ℕ} (hp : p ∈ skewCells μ lam) (hp' : p' ∈ skewCells μ lam)
    (hc : cellContent p + 1 = cellContent p') :
    ((p.1 = p'.1 ∧ p.2 + 1 = p'.2) ∧ cellContent p' ∉ alphaSet 0 lam ∧
        cellContent p' ∉ alphaSet 0 μ) ∨
      ((p'.1 + 1 = p.1 ∧ p.2 = p'.2) ∧ cellContent p' ∈ alphaSet 0 lam ∧
        cellContent p' ∈ alphaSet 0 μ) := by
  classical
  set q := cellContent p
  have hdq := (diagLen_eq_of_le_noTwoByTwo hle hno q).2.2.mp (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hdq' := (diagLen_eq_of_le_noTwoByTwo hle hno (q + 1)).2.2.mp
    (Finset.mem_image.mpr ⟨p', hp', hc.symm⟩)
  have hcell : ∀ r ∈ skewCells μ lam, r = diagCell (cellContent r) (diagLen μ (cellContent r)) := by
    intro r hr; obtain ⟨t, ht⟩ := eq_diagCell_of_cellContent (rfl : cellContent r = cellContent r)
    have := (diagLen_eq_of_le_noTwoByTwo hle hno (cellContent r)).2.1
    have hm : diagCell (cellContent r) t ∈ skewCells μ lam := ht ▸ hr
    rw [mem_skewCells_iff, diagCell_mem_iff_lt_diagLen, diagCell_mem_iff_lt_diagLen] at hm
    exact ht.trans (congrArg (diagCell _) (by omega))
  have hp_eq : p = diagCell q (diagLen μ q) := hcell p hp
  have hp'_eq : p' = diagCell (q + 1) (diagLen μ (q + 1)) := by
    simpa only [q, hc] using hcell p' hp'
  have e1 := diagLen_succ_eq μ q; have e2 := diagLen_succ_eq lam q
  by_cases hm : q + 1 ∈ alphaSet 0 μ
  · have hl : q + 1 ∈ alphaSet 0 lam :=
      by_contra fun hl ↦ by simp only [hm, hl, ↓reduceIte] at e1 e2; omega
    right; rw [← hc]; refine ⟨?_, hl, hm⟩; simp only [hm, ↓reduceIte] at e1
    rw [hp_eq, hp'_eq]; simp only [diagCell]; split_ifs at e1 <;> constructor <;> omega
  · have hl : q + 1 ∉ alphaSet 0 lam := fun hl ↦ by simp only [hm, hl, ↓reduceIte] at e1 e2; omega
    left; rw [← hc]; refine ⟨?_, hl, hm⟩; simp only [hm, ↓reduceIte] at e1
    rw [hp_eq, hp'_eq]; simp only [diagCell]; split_ifs at e1 <;> constructor <;> omega
/-- Minimal and maximal content of each ribbon slice. -/
theorem ribbon_inf_sup_eq {μ lam : YoungDiagram} {k : ℤ}
    (hkC : k ∈ (skewCells μ lam).image cellContent) :
    let K₀ := maxContigContent ((skewCells μ lam).image cellContent) k
    let r := (skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧ cellContent p ≤ K₀)
    ∃ hne : r.Nonempty, r.inf' hne cellContent = k ∧ r.sup' hne cellContent = K₀ := by
  intro K₀ r; obtain ⟨hkK, hIccK, _⟩ := maxContigContent_spec hkC
  obtain ⟨p₀, hp₀, hc₀⟩ := Finset.mem_image.mp hkC
  obtain ⟨pK, hpK, hcK⟩ := Finset.mem_image.mp (hIccK (Finset.mem_Icc.mpr ⟨hkK, le_rfl⟩))
  have h0 : p₀ ∈ r := Finset.mem_filter.mpr ⟨hp₀, hc₀ ▸ le_rfl, hc₀ ▸ hkK⟩
  have hK : pK ∈ r := Finset.mem_filter.mpr ⟨hpK, hcK ▸ hkK, hcK ▸ le_rfl⟩
  exact ⟨⟨p₀, h0⟩, le_antisymm ((Finset.inf'_le _ h0).trans (by omega))
      (Finset.le_inf' ⟨p₀, h0⟩ _ fun p hp ↦ (Finset.mem_filter.mp hp).2.1),
    le_antisymm (Finset.sup'_le ⟨p₀, h0⟩ _ fun p hp ↦ (Finset.mem_filter.mp hp).2.2)
      ((le_of_eq hcK.symm).trans (Finset.le_sup' cellContent hK))⟩

/-- **Maya ribbon lemma** (`lem:ribbonmaya`): every `r ∈ ribbons μ lam` (for `μ ≤ lam` with no
$2 \times 2$ block) is an `IsRibbon` whose minimal/maximal contents `k, K` satisfy
$k \in \alpha_0(\mu) \setminus \alpha_0(\lambda)$, $K + 1 \in \alpha_0(\lambda) \setminus
\alpha_0(\mu)$, and interior bottom/left neighbors characterize $\alpha_0(\lambda) \cap
\alpha_0(\mu)$ and $(\alpha_0(\lambda) \cup \alpha_0(\mu))^c$. -/
theorem ribbon_maya {μ lam : YoungDiagram} (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam)
    {r : Finset (ℕ × ℕ)} (hr : r ∈ ribbons μ lam) :
    ∃ hne : r.Nonempty, IsRibbon r ∧
      let k := r.inf' hne cellContent; let K := r.sup' hne cellContent
      k ∈ alphaSet 0 μ \ alphaSet 0 lam ∧
      (∀ p ∈ r, hasBottomNeighbor r p → cellContent p ∈ alphaSet 0 lam ∩ alphaSet 0 μ) ∧
      (∀ p ∈ r, hasLeftNeighbor r p → cellContent p ∉ alphaSet 0 lam ∪ alphaSet 0 μ) ∧
      K + 1 ∈ alphaSet 0 lam \ alphaSet 0 μ := by
  classical
  let C := (skewCells μ lam).image cellContent
  obtain ⟨k₀, hk₀_filt, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hk₀C, hk₀_prev⟩ := Finset.mem_filter.mp hk₀_filt
  let K₀ := maxContigContent C k₀; obtain ⟨hkK₀, hIcc, hK1_not⟩ := maxContigContent_spec hk₀C
  obtain ⟨hne, hinf_eq, hsup_eq⟩ := ribbon_inf_sup_eq (μ := μ) (lam := lam) hk₀C
  let r := (skewCells μ lam).filter (fun p ↦ k₀ ≤ cellContent p ∧ cellContent p ≤ K₀)
  have hr_sub : r ⊆ skewCells μ lam := Finset.filter_subset _ _
  refine ⟨hne, ⟨hne, fun i j ⟨h1, h2, h3, h4⟩ ↦
    hno i j ⟨hr_sub h1, hr_sub h2, hr_sub h3, hr_sub h4⟩,
    (hasNoTwoByTwo_iff_injOn_cellContent.mp hno).mono (Finset.coe_subset.mpr hr_sub),
    fun q h1 h2 ↦ by
      rw [hinf_eq] at h1; rw [hsup_eq] at h2
      obtain ⟨p, hp_sk, hpc⟩ := Finset.mem_image.mp (hIcc (Finset.mem_Icc.mpr ⟨h1, h2⟩))
      exact ⟨p, Finset.mem_filter.mpr ⟨hp_sk, hpc ▸ h1, hpc ▸ h2⟩, hpc⟩,
    fun p hp p' hp' hc ↦ (skew_step_adj hle hno (hr_sub hp) (hr_sub hp') hc).elim
      (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩, ?_⟩
  dsimp only; rw [hinf_eq, hsup_eq]
  have hd_eq : ∀ q ∉ C, diagLen lam q = diagLen μ q := fun q hq ↦ by
    have hb := diagLen_eq_of_le_noTwoByTwo hle hno q; have := mt hb.2.2.mpr hq; omega
  have := hd_eq (k₀ - 1) hk₀_prev; have := hd_eq (K₀ + 1) hK1_not
  have := (diagLen_eq_of_le_noTwoByTwo hle hno k₀).2.2.mp hk₀C
  have := (diagLen_eq_of_le_noTwoByTwo hle hno K₀).2.2.mp (hIcc (Finset.mem_Icc.mpr ⟨hkK₀, le_rfl⟩))
  have ep1 := diagLen_succ_eq μ (k₀ - 1); have ep2 := diagLen_succ_eq lam (k₀ - 1)
  rw [sub_add_cancel] at ep1 ep2
  have eK1 := diagLen_succ_eq μ K₀; have eK2 := diagLen_succ_eq lam K₀
  refine ⟨⟨by by_contra hm; rw [ite_eq_right hm] at ep1; split_ifs at ep2 <;> omega,
      fun hl ↦ by rw [ite_eq_left hl] at ep2; split_ifs at ep1 <;> omega⟩,
    fun p hp hbot ↦ by
      rcases skew_step_adj hle hno (hr_sub hbot) (hr_sub hp) (by simp [cellContent]; omega) with
        ⟨⟨_, _⟩, _⟩ | ⟨_, hl, hm⟩; · omega
      exact ⟨hl, hm⟩,
    fun p hp hleft ↦ by
      have := hleft.1
      rcases skew_step_adj hle hno (hr_sub hleft.2) (hr_sub hp) (by simp [cellContent]; omega) with
        ⟨_, hl, hm⟩ | ⟨⟨_, _⟩, _⟩; · exact fun hu ↦ hu.elim hl hm
      omega,
    ⟨by by_contra hl; rw [ite_eq_right hl] at eK2; split_ifs at eK1 <;> omega,
      fun hm ↦ by rw [ite_eq_left hm] at eK1; split_ifs at eK2 <;> omega⟩⟩

/-! #### Diagonal values (`lem:operatoremptydiagram`) -/
theorem opA_self {M : ℕ} {R : Type*} [CommRing R] (a b : Fin M → R) (x y : R) (v : ColState M) :
    opA a b x y v v = ∏ k : Fin M, if v k then 1 + b k * y else 1 - b k * x := by
  have ha : IsRowAdmissible v v := ⟨fun _ ↦ Or.inl (by simp [horizDiff]), by simp [horizDiff]⟩
  rw [opA_eq_ite_forcedHoriz, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hf : ∀ j, forcedHoriz v v j = false := fun _ ↦ by simp [forcedHoriz, horizDiff]
  rw [hf, hf]; cases v k <;> simp
theorem dualOpA_self {M : ℕ} {R : Type*} [CommRing R] (a b : Fin M → R) (x y : R)
    (v : ColState M) :
    dualOpA a b x y v v = ∏ k : Fin M, if v k then 1 + a k * y else 1 - a k * x := by
  have ha : IsRowAdmissible v v := ⟨fun _ ↦ Or.inl (by simp [horizDiff]), by simp [horizDiff]⟩
  rw [dualOpA_eq_ite_forcedHoriz, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hf : ∀ j, forcedHoriz v v j = false := fun _ ↦ by simp [forcedHoriz, horizDiff]
  rw [hf, hf]; cases v k <;> simp

/-- Reindex a diagonal window product to `Finset.Icc (-n + 1) m`. -/
theorem prod_windowState_diag {K : Type*} [Field K] (b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ)
    (lam : YoungDiagram) :
    (∏ k : Fin (n + m), if windowState n m c lam k then
        1 + windowSeq n m b k * y else 1 - windowSeq n m b k * x) =
      ∏ q ∈ Finset.Icc (-(n : ℤ) + 1) m,
        by classical exact if q ∈ alphaSet c lam then 1 + b q * y else 1 - b q * x := by
  classical rw [← prod_window_eq_prod_Icc n m]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hm : ((k : ℤ) - (n : ℤ) + 1) ∈ alphaSet c lam <;> simp [hm]
private lemma window_diag_prod_div {K : Type*} [Field K] (b : ℤ → K) (x y : K) (n m : ℕ) (c : ℤ)
    (lam : YoungDiagram) (hy : ∀ i < n, 1 + b (-(i : ℤ)) * y ≠ 0)
    (hx : ∀ i < m, 1 - b ((i : ℤ) + 1) * x ≠ 0) :
    (∏ k : Fin (n + m), if windowState n m c lam k then
        1 + windowSeq n m b k * y else 1 - windowSeq n m b k * x) /
      (dualShiftedPowNat y (dualSeq b) n * dualShiftedPowNat x b m) =
      (∏ q ∈ Abacus.mayaCutoffFinset (alphaSet c lam) 1 m, (1 + b q * y) / (1 - b q * x)) *
      (∏ q ∈ Abacus.mayaCutoffFinset (betaSetCompl c lam) (-(n : ℤ) + 1) 0,
        (1 - b q * x) / (1 + b q * y)) := by
  classical
  obtain ⟨hd2, hd1⟩ := dualShiftedPowNat_eq_prod_Icc b x y n m
  have hsp : Finset.Icc (-(n : ℤ) + 1) m = Finset.Icc (-(n : ℤ) + 1) 0 ∪ Finset.Icc 1 m := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [prod_windowState_diag, hd1, hd2, hsp,
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega),
    mul_div_mul_comm, mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  have hcut : ∀ (S : Set ℤ) (lo hi : ℤ) (g : ℤ → K),
      (∏ q ∈ Finset.Icc lo hi, if q ∈ S then g q else 1) =
        ∏ q ∈ Abacus.mayaCutoffFinset S lo hi, g q := fun S lo hi g ↦ by
    rw [← Finset.prod_filter]; congr 1; ext q; simp [Abacus.mem_mayaCutoffFinset]
  rw [← hcut, ← hcut]; congr 1
  · refine Finset.prod_congr rfl fun q hq ↦ ?_; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hq
    by_cases hm : q ∈ alphaSet c lam; · simp [hm]
    have hne := hx (q - 1).toNat (Nat.cast_lt (α := ℤ).mp (by omega))
    simp [hm, (by omega : (((q - 1).toNat : ℕ) : ℤ) + 1 = q) ▸ hne]
  · refine Finset.prod_congr rfl fun q hq ↦ ?_; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hq
    by_cases hm : q ∈ alphaSet c lam
    · have hne := hy (-q).toNat (Nat.cast_lt (α := ℤ).mp (by omega))
      simp [hm, (by omega : -(((-q).toNat : ℕ) : ℤ) = q) ▸ hne]
    · simp [hm]

/-- **Diagonal values of `infOpA` at general charge `c`**. -/
theorem infOpA_diag {K : Type*} [Field K] (a b : ℤ → K) (x y : K) (c : ℤ) (lam : YoungDiagram)
    (hy : ∀ i < windowNegBound c lam lam, 1 + b (-(i : ℤ)) * y ≠ 0)
    (hx : ∀ i < windowPosBound c lam lam, 1 - b ((i : ℤ) + 1) * x ≠ 0) :
    infOpA a b x y c lam lam =
      (∏ q ∈ Abacus.mayaCutoffFinset (alphaSet c lam) 1 (windowPosBound c lam lam),
        (1 + b q * y) / (1 - b q * x)) *
      (∏ q ∈ Abacus.mayaCutoffFinset (betaSetCompl c lam) (-(windowNegBound c lam lam : ℤ) + 1) 0,
        (1 - b q * x) / (1 + b q * y)) := by
  rw [infOpA, finNormOpA, opA_self]; exact window_diag_prod_div b x y _ _ c lam hy hx
/-- **Diagonal values of `infOpAHat` at general charge `c`**. -/
theorem infOpAHat_diag {K : Type*} [Field K] (a b : ℤ → K) (x y : K) (c : ℤ) (lam : YoungDiagram)
    (hy : ∀ i < windowNegBound c lam lam, 1 + a (-(i : ℤ)) * y ≠ 0)
    (hx : ∀ i < windowPosBound c lam lam, 1 - a ((i : ℤ) + 1) * x ≠ 0) :
    infOpAHat a b x y c lam lam =
      (∏ q ∈ Abacus.mayaCutoffFinset (alphaSet c lam) 1 (windowPosBound c lam lam),
        (1 + a q * y) / (1 - a q * x)) *
      (∏ q ∈ Abacus.mayaCutoffFinset (betaSetCompl c lam) (-(windowNegBound c lam lam : ℤ) + 1) 0,
        (1 - a q * x) / (1 + a q * y)) := by
  rw [infOpAHat, finNormOpAHat, dualOpA_self]; exact window_diag_prod_div a x y _ _ c lam hy hx
/-- **Charge-zero diagonal product formula** (`lem:operatoremptydiagram`). -/
theorem infOpA_diag_zero {K : Type*} [Field K] (a b : ℤ → K) (x y : K) (lam : YoungDiagram)
    {N : ℕ} (hN : max (lam.colLen 0) (lam.rowLen 0) + 1 ≤ N)
    (hy : ∀ i < N, 1 + b (-(i : ℤ)) * y ≠ 0) (hx : ∀ i < N, 1 - b ((i : ℤ) + 1) * x ≠ 0) :
    infOpA a b x y 0 lam lam =
      ∏ i ∈ Finset.range N,
        ((1 - b ((i : ℤ) + 1 - (lam.colLen i : ℤ)) * x) / (1 - b ((i : ℤ) + 1) * x)) *
          ((1 + b ((lam.rowLen i : ℤ) - (i : ℤ)) * y) / (1 + b (-(i : ℤ)) * y)) := by
  classical
  rw [infOpA_eq_finNormOpA a b x y 0 lam lam (by simp [windowNegBound]; omega)
      (by simp [windowPosBound]; omega) (fun k _ ↦ hy k) (fun k _ ↦ hx k),
    finNormOpA, opA_self, prod_windowState_diag, dualShiftedPowNat_dualSeq, dualShiftedPowNat_def]
  have hfilt1 : (Finset.Icc (-(N : ℤ) + 1) N).filter (· ∈ alphaSet 0 lam) =
      (Finset.range N).image (fun i : ℕ ↦ (lam.rowLen i : ℤ) - (i : ℤ)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, mem_alphaSet_iff, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun ⟨⟨_, _⟩, i, hi⟩ ↦ ⟨i, by_contra fun hge ↦ by
        rw [lam.rowLen_eq_zero_of_colLen_le (by omega)] at hi; omega, by omega⟩, fun ⟨i, _, _⟩ ↦
      have := lam.rowLen_anti 0 i (Nat.zero_le i); ⟨⟨by omega, by omega⟩, i, by omega⟩⟩
  have hfilt2 : (Finset.Icc (-(N : ℤ) + 1) N).filter (· ∉ alphaSet 0 lam) =
      (Finset.range N).image (fun j : ℕ ↦ (j : ℤ) + 1 - (lam.colLen j : ℤ)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, ← mem_betaSetCompl_compl_iff,
      mem_betaSetCompl_iff, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨⟨_, _⟩, j, hj⟩ ↦ ⟨j, by_contra fun hge ↦ by
        rw [← lam.rowLen_transpose, lam.transpose.rowLen_eq_zero_of_colLen_le
          (by rw [lam.colLen_transpose]; omega)] at hj; omega, by omega⟩, fun ⟨j, _, _⟩ ↦
      have := lam.colLen_anti 0 j (Nat.zero_le j); ⟨⟨by omega, by omega⟩, j, by omega⟩⟩
  rw [Finset.prod_ite, hfilt1, hfilt2,
    Finset.prod_image (fun i _ j _ _ ↦ by
      have := lam.rowLen_anti i j; have := lam.rowLen_anti j i; omega),
    Finset.prod_image (fun i _ j _ _ ↦ by
      have := lam.colLen_anti i j; have := lam.colLen_anti j i; omega),
    mul_comm (∏ i ∈ Finset.range N, (1 + b (-(i : ℤ)) * y)), mul_div_mul_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring
theorem infOpA_bot_bot {K : Type*} [Field K] (a b : ℤ → K) (x y : K)
    (hy0 : 1 + b 0 * y ≠ 0) (hx1 : 1 - b 1 * x ≠ 0) : infOpA a b x y 0 ⊥ ⊥ = 1 := by
  simpa [div_self hx1, div_self hy0] using
    infOpA_diag_zero a b x y ⊥ (N := 1) (by simp) (by simpa) (by simpa)

end SkewRibbons

end Papers.arxiv_2301_12110

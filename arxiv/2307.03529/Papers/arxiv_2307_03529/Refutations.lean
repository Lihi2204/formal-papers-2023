module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Holor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2307_03529.Defs
public import Papers.arxiv_2307_03529.SISHardnessRPCATensor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Case-2 Refutations of Theorem 4.10, Algorithm 5, and Theorem 4.14

This module proves unconditional, `sorry`-free disproofs under standard Lean axioms for two
irreparably false claims in `arXiv:2307.03529` whose downstream theorems are omitted accordingly
(see `README.md`, `## Refuted Key Results` and `## Formalization Notes`):

* **Theorem 4.10 (`thm:iso-rs`, `main.tex:854-866`) and Algorithm 5 (`alg:rpca`,
  `main.tex:877-898`)**:
  1. `refute_thm_iso_rs_uniqueness`: for all `n, k, r ≥ 1` and every linear map `𝒜`, the
     decomposition `L + S = E₀₀` is never unique (`(0, E₀₀)` and `(E₀₀, 0)` are both valid
     solutions).
  2. `refute_thm_iso_rs_sdp_literal`: for the literal maximum-column-sum `1`-norm in
     `main.tex:865`, on the valid integer RPCA matrix `X₀ = diag(1_{< k+r})` (`k, r ≥ 1, k+r ≤ n`),
     for every weight `0 < λ < k + r` and noiseless `𝒜 = id`, `(0, X₀)` strictly beats every
     feasible pair `(L, S)` with `nnz(S) ≤ r`, so the SDP never recovers a valid decomposition.
  3. `refute_thm_iso_rs_sdp_entrywise_l1`: even if repaired to the standard entrywise `ℓ₁` norm
     and any weight `λ > 0`, on the same valid integer RPCA matrix `X₀ = diag(1_{< k+r})`:
     if `λ > 1`, `(X₀, 0)` (`rank = k + r > k`) is the unique minimizer; if `0 < λ < 1`,
     `(0, X₀)` (`nnz = k + r > r`) is the unique minimizer; if `λ = 1`, both invalid pairs attain
     the global minimum `k + r`. Hence Algorithm 5 fails to recover `X₀` (returning `None`).
* **Theorem 4.14 (`thm:iso-tensor`, `main.tex:940-943`)**:
  `refute_thm_iso_tensor` and `refute_thm_iso_tensor_randomized`: the theorem statement omits any
  rank constraint on `X ∈ ℝ^{n₁ × ⋯ × n_d}`. Whenever `m < ∏ n_i`, every linear map
  `𝒜 : ℝ^{n₁ × ⋯ × n_d} → ℝ^m` has a nontrivial kernel, yielding `Z ∈ ker 𝒜` with `‖Z‖_F > 2ε`.
  Consequently, no deterministic estimator achieves error `≤ ε` on both `0` and `Z`, and no
  randomized estimator succeeds with probability `> 1/2` on both `0` and `Z`.
-/

public section

namespace Papers.arxiv_2307_03529

open Matrix Matrix.OrderedSVD
open scoped BigOperators Matrix NNReal ENNReal

/-! ### Part 1: Matrix Norms and Trace–Nuclear-Norm Duality -/

section MatrixNorms

/-- Maximum absolute column sum (`1`-norm as defined in Theorem 4.10, `main.tex:865`):
`‖M‖_1 = max_j ∑_i |M i j|`. -/
@[expose] noncomputable def matColSumNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun j : Fin n ↦ ∑ i : Fin n, ‖M i j‖₊ : ℝ≥0) : ℝ)

/-- Entrywise `ℓ₁` norm `∑_i ∑_j |M i j|` (the standard RPCA sparsity surrogate). -/
@[expose] noncomputable def matEntryL1Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

theorem matColSumNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matColSumNorm M :=
  NNReal.coe_nonneg _

theorem abs_entry_le_matColSumNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matColSumNorm M := by
  have h1 : ‖M i j‖₊ ≤ ∑ i' : Fin n, ‖M i' j‖₊ :=
    Finset.single_le_sum (f := fun i' : Fin n ↦ ‖M i' j‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have h2 : ∑ i' : Fin n, ‖M i' j‖₊ ≤
      Finset.univ.sup fun j' : Fin n ↦ ∑ i' : Fin n, ‖M i' j'‖₊ :=
    Finset.le_sup (f := fun j' : Fin n ↦ ∑ i' : Fin n, ‖M i' j'‖₊) (Finset.mem_univ j)
  have h3 : (‖M i j‖₊ : ℝ) ≤ matColSumNorm M := by
    exact_mod_cast h1.trans h2
  simpa [Real.norm_eq_abs] using h3

theorem matEntryL1Norm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matEntryL1Norm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem matEntryL1Norm_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matEntryL1Norm M = 0 ↔ M = 0 := by
  unfold matEntryL1Norm
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin n, |M i j'| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h i (Finset.mem_univ i)
    have hij : |M i j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j (Finset.mem_univ j)
    exact abs_eq_zero.mp hij
  · rintro rfl
    simp

/-- Partial trace bound by nuclear norm: for every real `n × n` matrix `M` and every subset
`T ⊆ Fin n`, `∑ i ∈ T, M i i ≤ nuclearNorm M`. -/
theorem sum_diag_le_nuclearNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Fin n)) :
    ∑ i ∈ T, M i i ≤ nuclearNorm M := by
  obtain ⟨U, V, hSVD⟩ := exists_svd_factorization M
  have hU_col : ∀ t : Fin n, ∑ i : Fin n, ((U : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 = 1 := by
    intro t
    have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
    have htt := congrFun (congrFun hU t) t
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Matrix.one_apply_eq] at htt
    simpa only [sq] using htt
  have hV_col : ∀ t : Fin n, ∑ i : Fin n, ((V : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 = 1 := by
    intro t
    have hV := Matrix.mem_unitaryGroup_iff'.mp V.property
    have htt := congrFun (congrFun hV t) t
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Matrix.one_apply_eq] at htt
    simpa only [sq] using htt
  have hdiag : ∀ i : Fin n, M i i =
      ∑ t : Fin n, singVal M (Fin.cast (min_self n).symm t) *
        ((U : Matrix (Fin n) (Fin n) ℝ) i t * (V : Matrix (Fin n) (Fin n) ℝ) i t) := by
    intro i
    have hi := congrFun (congrFun hSVD i) i
    rw [hi]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    have hinner : ∀ x : Fin n,
        (∑ y : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i y *
          rectDiag n n (fun j ↦ (RCLike.ofReal (singVal M j) : ℝ)) y x) =
        (U : Matrix (Fin n) (Fin n) ℝ) i x * singVal M (Fin.cast (min_self n).symm x) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [rectDiag_apply, ↓reduceDIte, RCLike.ofReal_real_eq_id, id_eq]
        congr 1
      · intro y _ hyx
        have hne : y.val ≠ x.val := fun h ↦ hyx (Fin.ext h)
        simp [rectDiag_apply, hne]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hinner t]
    ring
  have hsum : ∑ i ∈ T, M i i =
      ∑ t : Fin n, singVal M (Fin.cast (min_self n).symm t) *
        (∑ i ∈ T, (U : Matrix (Fin n) (Fin n) ℝ) i t * (V : Matrix (Fin n) (Fin n) ℝ) i t) := by
    simp_rw [hdiag, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum, nuclearNorm_def]
  have hcast_sum : ∑ t : Fin (min n n), singVal M t =
      ∑ t : Fin n, singVal M (Fin.cast (min_self n).symm t) := by
    refine (Finset.sum_equiv (finCongr (min_self n).symm) (by simp) fun t _ ↦ ?_).symm
    rfl
  rw [hcast_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hcs :
      ∑ i ∈ T, (U : Matrix (Fin n) (Fin n) ℝ) i t * (V : Matrix (Fin n) (Fin n) ℝ) i t ≤ 1 := by
    have h2 : ∀ i ∈ T,
        2 * ((U : Matrix (Fin n) (Fin n) ℝ) i t * (V : Matrix (Fin n) (Fin n) ℝ) i t) ≤
        ((U : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 + ((V : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 := by
      intro i _
      nlinarith [sq_nonneg ((U : Matrix (Fin n) (Fin n) ℝ) i t -
        (V : Matrix (Fin n) (Fin n) ℝ) i t)]
    have hsum2 : 2 * ∑ i ∈ T, (U : Matrix (Fin n) (Fin n) ℝ) i t *
          (V : Matrix (Fin n) (Fin n) ℝ) i t ≤
        ∑ i ∈ T, ((U : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 +
        ∑ i ∈ T, ((V : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum h2
    have hU_sub : ∑ i ∈ T, ((U : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hU_col t)
    have hV_sub : ∑ i ∈ T, ((V : Matrix (Fin n) (Fin n) ℝ) i t) ^ 2 ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hV_col t)
    linarith
  have hσ : 0 ≤ singVal M (Fin.cast (min_self n).symm t) := singVal_nonneg M _
  nlinarith

/-- Indicator diagonal matrix with `1` on the first `m` diagonal entries and `0` elsewhere. -/
@[expose] def partialDiag {n : ℕ} (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val < m then (1 : ℝ) else 0

/-- Integer indicator diagonal matrix with `1` on the first `m` diagonal entries. -/
@[expose] def partialDiagInt {n : ℕ} (m : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val < m then (1 : ℤ) else 0

private theorem partialDiag_eq_map {n m : ℕ} :
    partialDiag (n := n) m = (partialDiagInt (n := n) m).map (Int.cast : ℤ → ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hm : i.val < m <;> simp [partialDiag, partialDiagInt, hm]
  · simp [partialDiag, partialDiagInt, hij]

private theorem partialDiag_rank {n m : ℕ} (hmn : m ≤ n) :
    (partialDiag (n := n) m).rank = m := by
  have h1 : (partialDiag (n := n) m).rank ≤ m := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun (i : Fin n) (t : Fin m) ↦ if i.val = t.val then 1 else 0,
      Matrix.of fun (t : Fin m) (j : Fin n) ↦ if t.val = j.val then 1 else 0, ?_⟩
    ext i j
    simp only [partialDiag, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < m
      · rw [ite_eq_left rfl, ite_eq_left hi, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
        · simp
        · intro t _ ht
          have : i.val ≠ t.val := fun h ↦ ht (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_left rfl, ite_eq_right hi]
        refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
        have : i.val ≠ t.val := by omega
        simp [this]
    · rw [ite_eq_right hij]
      refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
      by_cases h1 : i.val = t.val
      · have h2 : t.val ≠ j.val := fun h ↦ hij (Fin.ext (h1.trans h))
        simp [h1, h2]
      · simp [h1]
  have h2 : m ≤ (partialDiag (n := n) m).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let emb : Fin m ↪ Fin n := ⟨fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt hmn⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    refine ⟨emb, emb, ?_⟩
    have hsub : (partialDiag (n := n) m).submatrix emb emb = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [partialDiag, emb, Matrix.submatrix_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq]
        change (if a.val < m then (1 : ℝ) else 0) = 1
        exact ite_eq_left a.isLt
      · have hne : emb a ≠ emb b := fun h ↦ hab (emb.injective h)
        simp [partialDiag, hab, hne]
    rw [hsub, Matrix.det_one]
    exact one_ne_zero
  exact Nat.le_antisymm h1 h2

private theorem partialDiag_nuclearNorm {n m : ℕ} (hmn : m ≤ n) :
    nuclearNorm (partialDiag (n := n) m) = (m : ℝ) := by
  let σ : Fin (min n n) → ℝ := fun t ↦ if t.val < m then 1 else 0
  have hσ_nn : ∀ t, 0 ≤ σ t := fun t ↦ by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_anti : Antitone σ := by
    intro a b hab
    have hab' : a.val ≤ b.val := Fin.le_def.mp hab
    dsimp only [σ]
    by_cases h1 : a.val < m <;> by_cases h2 : b.val < m
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso; omega
    · simp [h1, h2]
  have hfac : partialDiag (n := n) m =
      ((1 : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      rectDiag n n σ *
      ((1 : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [partialDiag, rectDiag_apply, σ]
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [partialDiag, hij, rectDiag_apply, hne]
  have hsing := singVal_eq_of_svd_factorization (partialDiag (n := n) m) σ hσ_nn hσ_anti 1 1 hfac
  rw [nuclearNorm_def, hsing]
  have hcard : (Finset.univ.filter fun t : Fin (min n n) ↦ t.val < m).card = m := by
    have hmin : min n n = n := min_self n
    have heq : (Finset.univ.filter fun t : Fin (min n n) ↦ t.val < m).card =
        (Finset.univ.filter fun t : Fin n ↦ t.val < m).card := by
      refine Finset.card_bij (fun t _ ↦ Fin.cast hmin t) ?_ ?_ ?_
      · intro t ht; simpa using ht
      · intro a _ b _ h; exact Fin.cast_injective hmin h
      · intro t ht
        refine ⟨Fin.cast hmin.symm t, by simpa using ht, by simp⟩
    rw [heq, Fin.card_filter_val_lt, min_eq_right hmn]
  calc ∑ t : Fin (min n n), σ t
      = ∑ t ∈ Finset.univ.filter (fun t : Fin (min n n) ↦ t.val < m), (1 : ℝ) := by
          rw [Finset.sum_filter]
    _ = (m : ℝ) := by simp [hcard]

private theorem partialDiag_matNnz {n m : ℕ} (hmn : m ≤ n) :
    matNnz (partialDiag (n := n) m) = m := by
  rw [matNnz_eq_card_filter]
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij (fun (p : Fin n × Fin n) hp ↦ (⟨p.1.val, by
        have hne : partialDiag (n := n) m p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
        simp only [partialDiag, Matrix.diagonal_apply] at hne
        split_ifs at hne with h1 h2
        · exact h2
        · contradiction
        · contradiction⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have hne₁ : partialDiag (n := n) m p₁.1 p₁.2 ≠ 0 := (Finset.mem_filter.mp hp₁).2
      have hne₂ : partialDiag (n := n) m p₂.1 p₂.2 ≠ 0 := (Finset.mem_filter.mp hp₂).2
      simp only [partialDiag, Matrix.diagonal_apply] at hne₁ hne₂
      have h1 : p₁.1 = p₁.2 := by by_contra hne; simp [hne] at hne₁
      have h2 : p₂.1 = p₂.2 := by by_contra hne; simp [hne] at hne₂
      have hv : p₁.1.val = p₂.1.val := congrArg (Fin.val : Fin m → ℕ) h
      exact Prod.ext (Fin.ext hv) (by rw [← h1, ← h2]; exact Fin.ext hv)
    · intro t _
      let i : Fin n := ⟨t.val, lt_of_lt_of_le t.isLt hmn⟩
      refine ⟨(i, i), ?_, by ext; rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [partialDiag, i, t.isLt]⟩
  · simp

private theorem partialDiag_matColSumNorm {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    matColSumNorm (partialDiag (n := n) m) = 1 := by
  unfold matColSumNorm
  have hle : (Finset.univ.sup fun j : Fin n ↦ ∑ i : Fin n, ‖partialDiag (n := n) m i j‖₊) ≤ 1 := by
    rw [Finset.sup_le_iff]
    intro j _
    rw [Finset.sum_eq_single j]
    · by_cases hj : j.val < m <;> simp [partialDiag, hj]
    · intro i _ hij; simp [partialDiag, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hge : (1 : ℝ≥0) ≤
      Finset.univ.sup fun j : Fin n ↦ ∑ i : Fin n, ‖partialDiag (n := n) m i j‖₊ := by
    let j0 : Fin n := ⟨0, lt_of_lt_of_le (by omega) hmn⟩
    have hval : ∑ i : Fin n, ‖partialDiag (n := n) m i j0‖₊ = 1 := by
      rw [Finset.sum_eq_single j0]
      · simp [partialDiag, j0, show 0 < m by omega]
      · intro i _ hij; simp [partialDiag, hij]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [← hval]
    exact Finset.le_sup (f := fun j : Fin n ↦ ∑ i : Fin n, ‖partialDiag (n := n) m i j‖₊)
      (Finset.mem_univ j0)
  exact_mod_cast le_antisymm hle hge

private theorem partialDiag_matEntryL1Norm {n m : ℕ} (hmn : m ≤ n) :
    matEntryL1Norm (partialDiag (n := n) m) = (m : ℝ) := by
  unfold matEntryL1Norm
  have hrow : ∀ i : Fin n, ∑ j : Fin n, |partialDiag (n := n) m i j| =
      if i.val < m then (1 : ℝ) else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · by_cases hi : i.val < m <;> simp [partialDiag, hi]
    · intro j _ hji; simp [partialDiag, hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hmn]
  simp

end MatrixNorms

/-! ### Part 2: Refutations of Theorem 4.10 (`thm:iso-rs`) and Algorithm 5 (`alg:rpca`) -/

section RefuteRPCA

/-- **Case-2 Refutation 1 of Theorem 4.10 (`thm:iso-rs`, `main.tex:854-866`)**:
Uniqueness of the decomposition `(L₀, S₀)` fails for every dimension `n ≥ 1`, every rank bound
`k ≥ 1`, every sparsity bound `r ≥ 1`, and every linear measurement map `𝒜`: the two distinct
valid decompositions `(0, E₀₀)` and `(E₀₀, 0)` satisfy `L₁ + S₁ = L₂ + S₂ = E₀₀` (hence
`𝒜 (L₁ + S₁) = 𝒜 (L₂ + S₂)`), `rank(L_i) ≤ k`, and `nnz(S_i) ≤ r`. -/
theorem refute_thm_iso_rs_uniqueness {n k r α : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin α → ℝ)) :
    ∃ L₁ S₁ L₂ S₂ : Matrix (Fin n) (Fin n) ℝ,
      L₁.rank ≤ k ∧ matNnz S₁ ≤ r ∧
      L₂.rank ≤ k ∧ matNnz S₂ ≤ r ∧
      L₁ + S₁ = L₂ + S₂ ∧
      𝒜 (L₁ + S₁) = 𝒜 (L₂ + S₂) ∧
      (L₁, S₁) ≠ (L₂, S₂) := by
  let E : Matrix (Fin n) (Fin n) ℝ := partialDiag 1
  refine ⟨0, E, E, 0, ?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · simp
  · rw [partialDiag_matNnz hn]; exact hr
  · rw [partialDiag_rank hn]; exact hk
  · simp
  · intro h
    have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) = E := congrArg Prod.fst h
    have h00 := congrFun (congrFun h0 ⟨0, hn⟩) ⟨0, hn⟩
    simp [E, partialDiag] at h00

/-- **Case-2 Refutation 2 of Theorem 4.10 (`thm:iso-rs`, `main.tex:863-865`) and Algorithm 5
(`alg:rpca`, `main.tex:877-898`) under the literal maximum-column-sum `1`-norm**:
For every `k, r ≥ 1` with `k + r ≤ n`, the integer matrix `X₀ = partialDiag (k + r)` admits a
valid binary RPCA decomposition `X₀ = L₀ + S₀` (`rank(L₀) = k`, `nnz(S₀) = r`, entries in
`{0, 1}`). Yet for every weight `0 < λ < k + r` (even noiselessly with `𝒜 = id`, `ε = 0`), the
invalid pair `(0, X₀)` (which has `nnz(X₀) = k + r > r`) achieves strictly smaller SDP objective
`‖L‖_* + λ ‖S‖_1` than **every** feasible pair `(L, S)` with `L + S = X₀` and `nnz(S) ≤ r`. -/
theorem refute_thm_iso_rs_sdp_literal {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : k + r ≤ n)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < (k + r : ℝ)) :
    let X₀ : Matrix (Fin n) (Fin n) ℝ := partialDiag (k + r)
    (∃ L₀ S₀ : Matrix (Fin n) (Fin n) ℤ,
      IsRPCADecomp k r (partialDiagInt (k + r)) L₀ S₀ ∧
      MatInEntryBound 1 L₀ ∧ MatInEntryBound 1 S₀) ∧
    (0 + X₀ = X₀ ∧ r < matNnz X₀) ∧
    ∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = X₀ → matNnz S ≤ r →
      nuclearNorm (0 : Matrix (Fin n) (Fin n) ℝ) + lam * matColSumNorm X₀ <
        nuclearNorm L + lam * matColSumNorm S := by
  intro X₀
  refine ⟨?_, ⟨by simp, by rw [partialDiag_matNnz hkr]; omega⟩, ?_⟩
  · let L₀ : Matrix (Fin n) (Fin n) ℤ := partialDiagInt k
    let S₀ : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.diagonal fun i : Fin n ↦ if k ≤ i.val ∧ i.val < k + r then 1 else 0
    refine ⟨L₀, S₀, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp only [partialDiagInt, L₀, S₀, Matrix.add_apply, Matrix.diagonal_apply_eq]
        split_ifs <;> omega
      · simp [partialDiagInt, L₀, S₀, hij]
    · rw [matRank_eq_rank_map, ← partialDiag_eq_map, partialDiag_rank (by omega)]
    · rw [matNnz_eq_card_filter]
      have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦ S₀ p.1 p.2 ≠ 0).card = r := by
        trans (Finset.univ : Finset (Fin r)).card
        · refine Finset.card_bij (fun (p : Fin n × Fin n) hp ↦ (⟨p.1.val - k, by
              have hne : S₀ p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
              simp only [S₀, Matrix.diagonal_apply] at hne
              split_ifs at hne with h1 h2 <;> omega⟩ : Fin r)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            have hne₁ : S₀ p₁.1 p₁.2 ≠ 0 := (Finset.mem_filter.mp hp₁).2
            have hne₂ : S₀ p₂.1 p₂.2 ≠ 0 := (Finset.mem_filter.mp hp₂).2
            simp only [S₀, Matrix.diagonal_apply] at hne₁ hne₂
            have h1 : p₁.1 = p₁.2 := by by_contra hne; simp [hne] at hne₁
            have h2 : p₂.1 = p₂.2 := by by_contra hne; simp [hne] at hne₂
            have hk1 : k ≤ p₁.1.val := by
              rw [ite_eq_left h1] at hne₁
              split_ifs at hne₁ with hc
              · exact hc.1
              · contradiction
            have hk2 : k ≤ p₂.1.val := by
              rw [ite_eq_left h2] at hne₂
              split_ifs at hne₂ with hc
              · exact hc.1
              · contradiction
            have hv : p₁.1.val - k = p₂.1.val - k := congrArg Fin.val h
            exact Prod.ext (Fin.ext (by omega)) (by rw [← h1, ← h2]; exact Fin.ext (by omega))
          · intro t _
            let i : Fin n := ⟨k + t.val, by omega⟩
            refine ⟨(i, i), ?_, by ext; simp [i]⟩
            simp [S₀, i, t.isLt]
        · simp
      exact hcard.le
    · intro i j
      by_cases hij : i = j
      · subst hij; simp only [L₀, partialDiagInt, Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
      · simp [L₀, partialDiagInt, hij]
    · intro i j
      by_cases hij : i = j
      · subst hij; simp only [S₀, Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
      · simp [S₀, hij]
  · intro L S hLS hSnnz
    rw [nuclearNorm_zero, zero_add, partialDiag_matColSumNorm (by omega) hkr, mul_one]
    by_cases hM : 1 ≤ matColSumNorm S
    · have hLne : L ≠ 0 := by
        intro hL0
        rw [hL0, zero_add] at hLS
        rw [hLS, partialDiag_matNnz hkr] at hSnnz
        omega
      have hLnuc_pos : 0 < nuclearNorm L :=
        lt_of_le_of_ne (nuclearNorm_nonneg L)
          (Ne.symm (mt (nuclearNorm_eq_zero_iff L).mp hLne))
      nlinarith
    · push Not at hM
      let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k + r
      have hTcard : (T.card : ℝ) = (k + r : ℝ) := by
        have h1 : T.card = k + r := by
          rw [Fin.card_filter_val_lt, min_eq_right hkr]
        exact_mod_cast h1
      have htr : ∑ i ∈ T, L i i ≤ nuclearNorm L := sum_diag_le_nuclearNorm L T
      have hdiag_ge : ∀ i ∈ T, 1 - matColSumNorm S ≤ L i i := by
        intro i hi
        have hi_lt : i.val < k + r := (Finset.mem_filter.mp hi).2
        have hsum_ii : L i i + S i i = 1 := by
          have := congrFun (congrFun hLS i) i
          simpa [X₀, partialDiag, hi_lt] using this
        have hS_le : S i i ≤ matColSumNorm S :=
          (le_abs_self (S i i)).trans (abs_entry_le_matColSumNorm S i i)
        linarith
      have hsum_ge : (k + r : ℝ) * (1 - matColSumNorm S) ≤ ∑ i ∈ T, L i i := by
        calc (k + r : ℝ) * (1 - matColSumNorm S)
            = ∑ _i ∈ T, (1 - matColSumNorm S) := by rw [Finset.sum_const, nsmul_eq_mul, hTcard]
          _ ≤ ∑ i ∈ T, L i i := Finset.sum_le_sum hdiag_ge
      nlinarith

/-- **Case-2 Refutation 3 of Theorem 4.10 (`thm:iso-rs`) and Algorithm 5 (`alg:rpca`) even under
the repaired entrywise `ℓ₁` norm and ANY positive weight `λ > 0`**:
On the same valid integer RPCA matrix `X₀ = partialDiag (k + r)` (`k, r ≥ 1, k + r ≤ n`), for
every `λ > 0` the convex program `min_{L + S = X₀} (‖L‖_* + λ ‖S‖_{ℓ₁})` fails to uniquely recover
any valid RPCA decomposition `(L, S)` with `rank(L) ≤ k ∧ nnz(S) ≤ r`:
* if `λ > 1`, `(X₀, 0)` (which has `rank(X₀) = k + r > k`) is the **unique** global minimizer;
* if `0 < λ < 1`, `(0, X₀)` (which has `nnz(X₀) = k + r > r`) is the **unique** global minimizer;
* if `λ = 1`, both invalid pairs `(X₀, 0)` and `(0, X₀)` attain the global minimum `k + r`. -/
theorem refute_thm_iso_rs_sdp_entrywise_l1 {n k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : k + r ≤ n)
    {lam : ℝ} (hlam_pos : 0 < lam) :
    let X₀ : Matrix (Fin n) (Fin n) ℝ := partialDiag (k + r)
    let obj : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ :=
      fun L S ↦ nuclearNorm L + lam * matEntryL1Norm S
    (1 < lam → k < X₀.rank ∧
      ∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = X₀ → (L, S) ≠ (X₀, 0) → obj X₀ 0 < obj L S) ∧
    (lam < 1 → r < matNnz X₀ ∧
      ∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = X₀ → (L, S) ≠ (0, X₀) → obj 0 X₀ < obj L S) ∧
    (lam = 1 → k < X₀.rank ∧ r < matNnz X₀ ∧
      obj X₀ 0 = (k + r : ℝ) ∧ obj 0 X₀ = (k + r : ℝ) ∧
      ∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = X₀ → (k + r : ℝ) ≤ obj L S) := by
  intro X₀ obj
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k + r
  have hTcard : (T.card : ℝ) = (k + r : ℝ) := by
    have h1 : T.card = k + r := by rw [Fin.card_filter_val_lt, min_eq_right hkr]
    exact_mod_cast h1
  have hlower : ∀ L S : Matrix (Fin n) (Fin n) ℝ, L + S = X₀ →
      (k + r : ℝ) ≤ nuclearNorm L + matEntryL1Norm S := by
    intro L S hLS
    have htr : ∑ i ∈ T, L i i ≤ nuclearNorm L := sum_diag_le_nuclearNorm L T
    have hSdiag : ∑ i ∈ T, |S i i| ≤ matEntryL1Norm S := by
      unfold matEntryL1Norm
      have h1 : ∑ i ∈ T, |S i i| ≤ ∑ i ∈ T, ∑ j : Fin n, |S i j| :=
        Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (f := fun j : Fin n ↦ |S i j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsum : ∑ i ∈ T, (L i i + S i i) = (k + r : ℝ) := by
      have : ∀ i ∈ T, L i i + S i i = 1 := by
        intro i hi
        have hi_lt : i.val < k + r := (Finset.mem_filter.mp hi).2
        have := congrFun (congrFun hLS i) i
        simpa [X₀, partialDiag, hi_lt] using this
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hTcard, mul_one]
    have hsum_le : ∑ i ∈ T, (L i i + S i i) ≤ (∑ i ∈ T, L i i) + ∑ i ∈ T, |S i i| := by
      rw [Finset.sum_add_distrib]
      gcongr
      exact le_abs_self _
    linarith
  have hobj_X0 : obj X₀ 0 = (k + r : ℝ) := by
    simp [obj, X₀, partialDiag_nuclearNorm hkr, matEntryL1Norm]
  have hobj_0X : obj 0 X₀ = lam * (k + r : ℝ) := by
    simp [obj, X₀, nuclearNorm_zero, partialDiag_matEntryL1Norm hkr]
  have hrank : k < X₀.rank := by rw [partialDiag_rank hkr]; omega
  have hnnz : r < matNnz X₀ := by rw [partialDiag_matNnz hkr]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    refine ⟨hrank, fun L S hLS hne ↦ ?_⟩
    have hSne : S ≠ 0 := by
      intro hS0
      apply hne
      rw [hS0, add_zero] at hLS
      exact Prod.ext hLS hS0
    have hSL1_pos : 0 < matEntryL1Norm S :=
      lt_of_le_of_ne (matEntryL1Norm_nonneg S)
        (Ne.symm (mt (matEntryL1Norm_eq_zero_iff S).mp hSne))
    have hlo := hlower L S hLS
    rw [hobj_X0]
    dsimp only [obj]
    nlinarith
  · intro hlt
    refine ⟨hnnz, fun L S hLS hne ↦ ?_⟩
    have hLne : L ≠ 0 := by
      intro hL0
      apply hne
      rw [hL0, zero_add] at hLS
      exact Prod.ext hL0 hLS
    have hLnuc_pos : 0 < nuclearNorm L :=
      lt_of_le_of_ne (nuclearNorm_nonneg L)
        (Ne.symm (mt (nuclearNorm_eq_zero_iff L).mp hLne))
    have hlo := hlower L S hLS
    rw [hobj_0X]
    dsimp only [obj]
    nlinarith
  · intro h1
    refine ⟨hrank, hnnz, hobj_X0, by rw [hobj_0X, h1, one_mul], fun L S hLS ↦ ?_⟩
    dsimp only [obj]
    rw [h1, one_mul]
    exact hlower L S hLS

end RefuteRPCA

/-! ### Part 3: Refutation of Theorem 4.14 (`thm:iso-tensor`) -/

section RefuteTensor

/-- Frobenius norm on `Holor ℝ ds` via row-major vectorization `holorToVec`. -/
@[expose] noncomputable def holorFrobNorm {ds : List ℕ} (X : Holor ℝ ds) : ℝ :=
  Real.sqrt (∑ flat : Fin ds.prod, (holorToVec X flat) ^ 2)

theorem holorFrobNorm_nonneg {ds : List ℕ} (X : Holor ℝ ds) : 0 ≤ holorFrobNorm X :=
  Real.sqrt_nonneg _

theorem holorFrobNorm_smul {ds : List ℕ} (c : ℝ) (X : Holor ℝ ds) :
    holorFrobNorm (c • X) = |c| * holorFrobNorm X := by
  unfold holorFrobNorm
  simp_rw [holorToVec_apply]
  have hsum : ∑ flat : Fin ds.prod, ((c • X) ((holorFlattenEquiv ds).symm flat)) ^ 2 =
      c ^ 2 * ∑ flat : Fin ds.prod, (X ((holorFlattenEquiv ds).symm flat)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun flat _ ↦ ?_
    change (c * X ((holorFlattenEquiv ds).symm flat)) ^ 2 = _
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem holorFrobNorm_eq_zero_iff {ds : List ℕ} (X : Holor ℝ ds) :
    holorFrobNorm X = 0 ↔ X = 0 := by
  unfold holorFrobNorm
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    funext idx
    have hflat := h (holorFlattenEquiv ds idx) (Finset.mem_univ _)
    have hsq : (X idx) ^ 2 = 0 := by
      simpa only [holorToVec_apply, Equiv.symm_apply_apply] using hflat
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    intro flat _
    rw [holorToVec_apply]
    change (0 : ℝ) ^ 2 = 0
    norm_num

theorem holorFrobNorm_sub_le_add {ds : List ℕ} (X Y Z : Holor ℝ ds) :
    holorFrobNorm (X - Z) ≤ holorFrobNorm (X - Y) + holorFrobNorm (Y - Z) := by
  let toE : Holor ℝ ds → EuclideanSpace ℝ (Fin ds.prod) :=
    fun W ↦ WithLp.toLp 2 (holorToVec W)
  have hnorm : ∀ W : Holor ℝ ds, holorFrobNorm W = ‖toE W‖ := by
    intro W
    rw [EuclideanSpace.norm_eq, holorFrobNorm]
    congr 1
    refine Finset.sum_congr rfl fun flat _ ↦ ?_
    simp [toE, Real.norm_eq_abs, sq_abs]
  rw [hnorm, hnorm, hnorm]
  have hsub : toE (X - Z) = toE (X - Y) + toE (Y - Z) := by
    ext flat
    change X ((holorFlattenEquiv ds).symm flat) - Z ((holorFlattenEquiv ds).symm flat) =
      (X ((holorFlattenEquiv ds).symm flat) - Y ((holorFlattenEquiv ds).symm flat)) +
      (Y ((holorFlattenEquiv ds).symm flat) - Z ((holorFlattenEquiv ds).symm flat))
    ring
  rw [hsub]
  exact norm_add_le _ _

/-- Explicit kernel counterexample for Theorem 4.14 (`thm:iso-tensor`, `main.tex:940-943`):
whenever `m < ∏ n_i`, every linear map `𝒜 : Holor ℝ ds →ₗ[ℝ] (Fin m → ℝ)` admits `Z ∈ ker 𝒜`
with `‖Z‖_F > 2ε`, forcing error `> ε` on at least one of `0` or `Z`. -/
theorem refute_thm_iso_tensor_witness {ds : List ℕ} {m : ℕ} (hm : m < ds.prod) {ε : ℝ}
    (hε : 0 < ε) (𝒜 : Holor ℝ ds →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ Z : Holor ℝ ds,
      𝒜 Z = 0 ∧ 2 * ε < holorFrobNorm Z ∧
      ∀ E : (Fin m → ℝ) → Holor ℝ ds,
        ε < holorFrobNorm (E (𝒜 0) - 0) ∨ ε < holorFrobNorm (E (𝒜 Z) - Z) := by
  let eLin : Holor ℝ ds ≃ₗ[ℝ] (Fin ds.prod → ℝ) :=
    { toFun := holorToVec
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v idx ↦ v (holorFlattenEquiv ds idx)
      left_inv := fun X ↦ by
        funext idx
        change holorToVec X (holorFlattenEquiv ds idx) = X idx
        rw [holorToVec_apply, Equiv.symm_apply_apply]
      right_inv := fun v ↦ by
        funext flat
        exact (holorToVec_apply (fun idx ↦ v (holorFlattenEquiv ds idx)) flat).trans
          (congrArg v ((holorFlattenEquiv ds).apply_symm_apply flat)) }
  have : Module.Finite ℝ (Holor ℝ ds) := Module.Finite.equiv eLin.symm
  have hfin_dom : Module.finrank ℝ (Holor ℝ ds) = ds.prod := by
    rw [eLin.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hfin_cod : Module.finrank ℝ (Fin m → ℝ) = m := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker 𝒜) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker 𝒜
    have hrange_le : Module.finrank ℝ (LinearMap.range 𝒜) ≤ m :=
      (Submodule.finrank_le _).trans_eq hfin_cod
    omega
  have hker_ne : LinearMap.ker 𝒜 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨Z₀, hZ₀_ker, hZ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hZ₀_norm_pos : 0 < holorFrobNorm Z₀ :=
    lt_of_le_of_ne (holorFrobNorm_nonneg Z₀)
      (Ne.symm (mt (holorFrobNorm_eq_zero_iff Z₀).mp hZ₀_ne))
  let c : ℝ := (2 * ε + 1) / holorFrobNorm Z₀
  have hc_pos : 0 < c := div_pos (by linarith) hZ₀_norm_pos
  let Z : Holor ℝ ds := c • Z₀
  have hAZ : 𝒜 Z = 0 := by
    dsimp only [Z]
    rw [map_smul, LinearMap.mem_ker.mp hZ₀_ker, smul_zero]
  have hZ_norm : holorFrobNorm Z = 2 * ε + 1 := by
    dsimp only [Z]
    rw [holorFrobNorm_smul, abs_of_pos hc_pos]
    dsimp only [c]
    field_simp [hZ₀_norm_pos.ne']
  refine ⟨Z, hAZ, by linarith, fun E ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  have htri : holorFrobNorm (0 - Z) ≤
      holorFrobNorm (0 - E (𝒜 0)) + holorFrobNorm (E (𝒜 0) - Z) :=
    holorFrobNorm_sub_le_add 0 (E (𝒜 0)) Z
  have hsymm : holorFrobNorm (0 - E (𝒜 0)) = holorFrobNorm (E (𝒜 0) - 0) := by
    have : (0 : Holor ℝ ds) - E (𝒜 0) = (-1 : ℝ) • (E (𝒜 0) - 0) := by
      funext idx; change 0 - E (𝒜 0) idx = (-1 : ℝ) * (E (𝒜 0) idx - 0); ring
    rw [this, holorFrobNorm_smul]
    simp
  have h0Z : holorFrobNorm (0 - Z) = holorFrobNorm Z := by
    have : (0 : Holor ℝ ds) - Z = (-1 : ℝ) • Z := by
      funext idx; change 0 - Z idx = (-1 : ℝ) * Z idx; ring
    rw [this, holorFrobNorm_smul]
    simp
  have hEq : 𝒜 Z = 𝒜 0 := by rw [hAZ, map_zero]
  have hEZ : holorFrobNorm (E (𝒜 0) - Z) = holorFrobNorm (E (𝒜 Z) - Z) := by rw [hEq]
  rw [h0Z, hsymm, hEZ] at htri
  linarith [hboth.1, hboth.2]

/-- **Case-2 Refutation of Theorem 4.14 (`thm:iso-tensor`, `main.tex:940-943`, deterministic)**:
Because Theorem 4.14 places no rank constraint on `X ∈ ℝ^{n₁ × ⋯ × n_d}`, whenever `m < ∏ n_i`,
no deterministic estimator `E : (Fin m → ℝ) → Holor ℝ ds` can recover every tensor `X` from
`𝒜 X` within Frobenius error `ε`. -/
theorem refute_thm_iso_tensor {ds : List ℕ} {m : ℕ} (hm : m < ds.prod) {ε : ℝ} (hε : 0 < ε)
    (𝒜 : Holor ℝ ds →ₗ[ℝ] (Fin m → ℝ)) :
    ¬ ∃ E : (Fin m → ℝ) → Holor ℝ ds,
        ∀ X : Holor ℝ ds, holorFrobNorm (E (𝒜 X) - X) ≤ ε := by
  obtain ⟨Z, _, _, hE⟩ := refute_thm_iso_tensor_witness hm hε 𝒜
  rintro ⟨E, hrec⟩
  rcases hE E with h0 | hZ
  · exact not_le_of_gt h0 (hrec 0)
  · exact not_le_of_gt hZ (hrec Z)

/-- Explicit kernel success-probability sum bound for Theorem 4.14 (`thm:iso-tensor`):
for `Z ∈ ker 𝒜` with `‖Z‖_F > 2ε`, any randomized estimator's success probabilities on `0` and
`Z` sum to at most `1`. -/
theorem refute_thm_iso_tensor_randomized_sum_le {ds : List ℕ} {m : ℕ} (hm : m < ds.prod) {ε : ℝ}
    (hε : 0 < ε) (𝒜 : Holor ℝ ds →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ Z : Holor ℝ ds,
      𝒜 Z = 0 ∧ 2 * ε < holorFrobNorm Z ∧
      ∀ E : (Fin m → ℝ) → PMF (Holor ℝ ds),
        (∑' X : Holor ℝ ds, if holorFrobNorm (X - 0) ≤ ε then E (𝒜 0) X else 0) +
        (∑' X : Holor ℝ ds, if holorFrobNorm (X - Z) ≤ ε then E (𝒜 Z) X else 0) ≤ 1 := by
  obtain ⟨Z, hAZ, hZnorm, _⟩ := refute_thm_iso_tensor_witness hm hε 𝒜
  refine ⟨Z, hAZ, hZnorm, fun E ↦ ?_⟩
  have hEq : 𝒜 Z = 𝒜 0 := by rw [hAZ, map_zero]
  rw [hEq, ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  calc (∑' X : Holor ℝ ds,
          ((if holorFrobNorm (X - 0) ≤ ε then E (𝒜 0) X else 0) +
           (if holorFrobNorm (X - Z) ≤ ε then E (𝒜 0) X else 0)))
      ≤ ∑' X : Holor ℝ ds, E (𝒜 0) X := by
        refine CompleteLattice.summable.tsum_le_tsum (fun X ↦ ?_) CompleteLattice.summable
        by_cases h1 : holorFrobNorm (X - 0) ≤ ε
        · have h2 : ¬ holorFrobNorm (X - Z) ≤ ε := by
            intro h2
            have htri := holorFrobNorm_sub_le_add 0 X Z
            have hsymm : holorFrobNorm (0 - X) = holorFrobNorm (X - 0) := by
              have : (0 : Holor ℝ ds) - X = (-1 : ℝ) • (X - 0) := by
                funext idx; change 0 - X idx = (-1 : ℝ) * (X idx - 0); ring
              rw [this, holorFrobNorm_smul]; simp
            have h0Z : holorFrobNorm (0 - Z) = holorFrobNorm Z := by
              have : (0 : Holor ℝ ds) - Z = (-1 : ℝ) • Z := by
                funext idx; change 0 - Z idx = (-1 : ℝ) * Z idx; ring
              rw [this, holorFrobNorm_smul]; simp
            rw [h0Z, hsymm] at htri
            linarith
          simp only [ite_eq_left h1, ite_eq_right h2, add_zero, le_rfl]
        · split_ifs <;> simp
    _ = 1 := (E (𝒜 0)).tsum_coe

/-- **Case-2 Refutation of Theorem 4.14 (`thm:iso-tensor`, randomized form)**:
Whenever `m < ∏ n_i`, no randomized estimator `E : (Fin m → ℝ) → PMF (Holor ℝ ds)` can recover
every tensor `X` within Frobenius error `ε` with probability strictly greater than `1/2`. -/
theorem refute_thm_iso_tensor_randomized {ds : List ℕ} {m : ℕ} (hm : m < ds.prod) {ε : ℝ}
    (hε : 0 < ε) (𝒜 : Holor ℝ ds →ₗ[ℝ] (Fin m → ℝ)) :
    ¬ ∃ E : (Fin m → ℝ) → PMF (Holor ℝ ds),
        ∀ X : Holor ℝ ds,
          (1 / 2 : ℝ≥0∞) <
            ∑' Y : Holor ℝ ds, if holorFrobNorm (Y - X) ≤ ε then E (𝒜 X) Y else 0 := by
  obtain ⟨Z, _, _, hsum⟩ := refute_thm_iso_tensor_randomized_sum_le hm hε 𝒜
  rintro ⟨E, hrec⟩
  have hgt : (1 : ℝ≥0∞) <
      (∑' Y : Holor ℝ ds, if holorFrobNorm (Y - 0) ≤ ε then E (𝒜 0) Y else 0) +
      (∑' Y : Holor ℝ ds, if holorFrobNorm (Y - Z) ≤ ε then E (𝒜 Z) Y else 0) := by
    rw [← ENNReal.add_halves (1 : ℝ≥0∞)]
    exact ENNReal.add_lt_add (hrec 0) (hrec Z)
  exact not_le_of_gt hgt (hsum E)

end RefuteTensor

/-! ### Part 4: Joint Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness showing that all hypotheses of
`refute_thm_iso_rs_uniqueness`, `refute_thm_iso_rs_sdp_literal`,
`refute_thm_iso_rs_sdp_entrywise_l1`, and `refute_thm_iso_tensor` are jointly satisfiable on
nontrivial dimensions (`n = 4, k = 1, r = 1, α = 2, ds = [2, 2, 2], m = 4, ε = 1/2`). -/
theorem refutations_standing_nonvacuous :
    ∃ (n k r α : ℕ) (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin α → ℝ))
      (lam : ℝ) (ds : List ℕ) (m : ℕ) (ε : ℝ) (ℬ : Holor ℝ ds →ₗ[ℝ] (Fin m → ℝ)),
      1 ≤ n ∧ 1 ≤ k ∧ 1 ≤ r ∧ k + r ≤ n ∧ 0 < lam ∧ lam < (k + r : ℝ) ∧
      m < ds.prod ∧ 0 < ε ∧ 𝒜 ≠ 0 ∧ ℬ ≠ 0 := by
  let 𝒜 : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun M i ↦ M ⟨i.val, by omega⟩ ⟨0, by decide⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ℬ : Holor ℝ [2, 2, 2] →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun X i ↦ holorToVec X ⟨i.val, lt_of_lt_of_le i.isLt (by decide)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨4, 1, 1, 2, 𝒜, 1, [2, 2, 2], 4, (1 / 2 : ℝ), ℬ,
    by decide, by decide, by decide, by decide, by norm_num, by norm_num, by decide, by norm_num,
    ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrArg (fun f ↦ f (partialDiag 1)) h) ⟨0, by decide⟩
    simp [𝒜, partialDiag] at h0
  · intro h
    let X1 : Holor ℝ [2, 2, 2] := fun _ ↦ 1
    have h0 := congrFun (congrArg (fun f ↦ f X1) h) ⟨0, by decide⟩
    have hval : ℬ X1 ⟨0, by decide⟩ = 1 := rfl
    have hzero : (0 : Holor ℝ [2, 2, 2] →ₗ[ℝ] (Fin 4 → ℝ)) X1 ⟨0, by decide⟩ = 0 := rfl
    rw [hval, hzero] at h0
    norm_num at h0

end Papers.arxiv_2307_03529

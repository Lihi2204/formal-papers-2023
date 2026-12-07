module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v3), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NuclearProjection
public import PaperLib.Optimization.Conic.HardMargin
public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.RegPathBasics
public import Papers.arxiv_2308_16898.Separability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Local and Global Regularization Path Convergence

Formalization under standard Lean axioms of the local and global regularization path convergence
theorems from Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak,
*"Transformers as Support Vector Machines"* (`arXiv:2308.16898v3`).

## Main declarations

- **Local and global sequential regularization path convergence**: `local_reg_path_seq`,
  `local_reg_path_seq_global`, `tendsto_infDist_of_forall_near`, `cor_gm`,
  `cor_global_reg_path_frobenius`, `cor_global_reg_path_frobenius_of_le`,
  `cor_global_reg_path_nuclear`, `cor_global_reg_path`, `cor_global_reg_path_of_le`.
- **Single-output local and global regularization path convergence**: `local_reg_path_single`,
  `thm_global_reg_path_W`, `thm_global_reg_path_W_of_feasible`, `thm_global_reg_path_KQ`,
  `thm_global_reg_path_KQ_of_min_le`.

## Source correspondence

- `sections/inductive_bias.tex`:
  - Theorem 2: `thm_global_reg_path_W`,
    `thm_global_reg_path_W_of_feasible`, `thm_global_reg_path_KQ`,
    `thm_global_reg_path_KQ_of_min_le`.
- `sections/local-reg-path.tex`:
  - Theorem 7: `local_reg_path_single`.
- `supp/reg_path_analysis.tex`:
  - Theorem 9: `local_reg_path_seq`, `local_reg_path_seq_global`.
  - Corollary 1: `cor_gm`.
  - Corollary 2: `cor_global_reg_path_frobenius`,
    `cor_global_reg_path_frobenius_of_le`, `cor_global_reg_path_nuclear`,
    `cor_global_reg_path`, `cor_global_reg_path_of_le`.

## Formalization Notes

1. **Assumption A derivative-negativity omission (`sections/inductive_bias.tex`)**: Theorems 2,
7, and 9 and Corollaries 1 and 2 require
   `LossAssumption ℓ` (`∀ u, deriv ℓ u < 0`) so that `deriv ℓ` is strictly negative on compact
   score intervals.
2. **Factorized regularization path rank feasibility (`sections/inductive_bias.tex`)**: Theorem
2 for the $(K, Q)$-parameterization requires
   rank-constrained feasibility `∃ W, W.rank ≤ m ∧ SeparatesTokens X z opt W` (which follows
   automatically from unconstrained `(Att-SVM)` feasibility when `min n d ≤ m`, formalized in
   `thm_global_reg_path_KQ_of_min_le`).
3. **Support-neighbor non-vacuity (`sections/sa-local-gd.tex`;
   `supp/reg_path.tex`)**: Theorems 7 and 9 include
   `HasNonemptyNeighborsWhenHigh` / `HasNonemptySeqNeighborsWhenHigh` so that support neighbors
   exist whenever higher-score tokens are present.
4. **Rank-constrained Frobenius non-uniqueness (`supp/reg_path_analysis.tex`)**: For `m < d`,
the rank constraint `W.rank ≤ m` is nonconvex and
   admits multiple distinct minimum-Frobenius-norm solutions
   (`counterexample_seqAttSVM_frobenius_nonunique_rank_one`); `cor_global_reg_path` assumes
   uniqueness explicitly for general `m`, while `cor_global_reg_path_of_le` proves the
   unconditional result when `d ≤ m`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Softmax, Score, and Calculus Helpers -/

section Helpers

private lemma sum_softmaxVec_le_card_mul_exp_mul_sum {T : ℕ} (u : Fin T → ℝ)
    (L H : Finset (Fin T)) {t₀ : Fin T} (ht₀ : t₀ ∈ L) {Δ : ℝ} (hΔ : ∀ τ ∈ H, u τ ≤ u t₀ - Δ) :
    ∑ τ ∈ H, softmaxVec u τ ≤ (H.card : ℝ) * Real.exp (-Δ) * ∑ t ∈ L, softmaxVec u t := by
  have hden_pos : 0 < ∑ j : Fin T, Real.exp (u j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (u j)) ⟨⟨0, Fin.pos t₀⟩, Finset.mem_univ _⟩
  simp only [softmaxVec_apply, ← Finset.sum_div, mul_div_assoc']
  have hsum_H : ∑ τ ∈ H, Real.exp (u τ) ≤ (H.card : ℝ) * (Real.exp (-Δ) * Real.exp (u t₀)) :=
    (Finset.sum_le_sum fun τ hτ ↦
      Real.exp_le_exp.mpr ((hΔ τ hτ).trans_eq (sub_eq_neg_add (u t₀) Δ))).trans_eq
      (by simp_rw [Real.exp_add, Finset.sum_const, nsmul_eq_mul])
  exact div_le_div_of_nonneg_right (hsum_H.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun t _ ↦ Real.exp_nonneg (u t)) ht₀)
      (Real.exp_nonneg _)) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm)) hden_pos.le

private lemma one_sub_softmaxVec_eq_sum_erase {T : ℕ} (u : Fin T → ℝ) (α : Fin T) :
    1 - softmaxVec u α =
      (∑ t ∈ Finset.univ.erase α, Real.exp (u t)) /
        (Real.exp (u α) + ∑ t ∈ Finset.univ.erase α, Real.exp (u t)) := by
  classical
  have hser := Finset.sum_nonneg (s := Finset.univ.erase α) fun j _ ↦ Real.exp_nonneg (u j)
  rw [softmaxVec_apply, (Finset.add_sum_erase Finset.univ (fun j ↦ Real.exp (u j))
    (Finset.mem_univ α)).symm, one_sub_div (by linarith [Real.exp_pos (u α)])]; ring

private lemma one_sub_softmaxVec_le_card_mul_exp {T : ℕ} (u : Fin T → ℝ) (α : Fin T) {M : ℝ}
    (hM : ∀ t : Fin T, t ≠ α → M ≤ u α - u t) :
    1 - softmaxVec u α ≤ (T : ℝ) * Real.exp (-M) := by
  classical
  rw [one_sub_softmaxVec_eq_sum_erase]
  have hser := Finset.sum_nonneg (s := Finset.univ.erase α) fun t _ ↦ Real.exp_nonneg (u t)
  refine ((div_le_div_of_nonneg_left hser (Real.exp_pos (u α))
    (le_add_of_nonneg_right hser)).trans_eq
    (by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ (Real.exp_sub _ _).symm)).trans
    (((Finset.sum_le_sum fun t ht ↦ Real.exp_le_exp.mpr
      (show u t - u α ≤ -M by linarith [hM t (Finset.ne_of_mem_erase ht)])).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ (Finset.univ.erase α)).trans_eq (Fintype.card_fin T))
      (Real.exp_nonneg _)))

private lemma inv_one_add_exp_le_one_sub_softmaxVec {T : ℕ} (u : Fin T → ℝ) (α t₀ : Fin T)
    (ht₀ : t₀ ≠ α) {B : ℝ} (hB : u α - u t₀ ≤ B) :
    1 / (1 + Real.exp B) ≤ 1 - softmaxVec u α := by
  classical
  rw [one_sub_softmaxVec_eq_sum_erase]
  set S_err : ℝ := ∑ t ∈ Finset.univ.erase α, Real.exp (u t)
  have hle_S : Real.exp (u t₀) ≤ S_err := Finset.single_le_sum (fun _ _ ↦ Real.exp_nonneg _)
    (Finset.mem_erase.mpr ⟨ht₀, Finset.mem_univ t₀⟩)
  have hα_pos := Real.exp_pos (u α); have ht₀_pos := Real.exp_pos (u t₀)
  have h_eq : 1 / (1 + Real.exp (u α - u t₀)) =
      Real.exp (u t₀) / (Real.exp (u α) + Real.exp (u t₀)) := by
    rw [div_eq_div_iff (by positivity) (add_pos hα_pos ht₀_pos).ne', one_mul, mul_add, mul_one,
      ← Real.exp_add, add_sub_cancel, add_comm]
  refine ((div_le_div_of_nonneg_left zero_le_one (by linarith [Real.exp_pos (u α - u t₀)])
    (add_le_add_right (Real.exp_le_exp.mpr hB) 1)).trans_eq h_eq).trans ?_
  rw [div_le_div_iff₀ (add_pos hα_pos ht₀_pos) (by linarith)]; nlinarith


private lemma rank_smul_le {m n : ℕ} (c : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    (c • W).rank ≤ W.rank :=
  Submodule.finrank_mono fun _ ⟨x, hx⟩ ↦ ⟨c • x, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, ← Matrix.smul_mulVec]; exact hx⟩


private lemma exists_deriv_bounds_of_lossAssumption {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ c_down c_up : ℝ, 0 < c_down ∧ 0 < c_up ∧
      (∀ u ∈ Set.Icc (-M) M, ∀ v ∈ Set.Icc (-M) M, u ≤ v → c_down * (v - u) ≤ ℓ u - ℓ v) ∧
      (∀ u ∈ Set.Icc (-M) M, ∀ v ∈ Set.Icc (-M) M, |ℓ u - ℓ v| ≤ c_up * |u - v|) := by
  obtain ⟨_, M₀, _, hM₀, _, hLip⟩ := hℓ.2.2.2 (-M) M
  have hcont_deriv : ContinuousOn (deriv ℓ) (Set.Icc (-M) M) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨M₀, hM₀⟩) fun u hu v hv ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hLip u hu v hv).continuousOn
  have hne : (Set.Icc (-M) M).Nonempty := ⟨0, by constructor <;> linarith⟩
  obtain ⟨u_min, _, hu_min⟩ := isCompact_Icc.exists_isMinOn hne hcont_deriv
  obtain ⟨u_max, hu_max_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_deriv
  have hmin_le_max : deriv ℓ u_min ≤ deriv ℓ u_max := hu_min hu_max_mem
  have hmax_neg : deriv ℓ u_max < 0 := hℓ.2.2.1 u_max
  let c_down : ℝ := -deriv ℓ u_max; let c_up : ℝ := 1 - deriv ℓ u_min
  have hslope_le : ∀ u v : ℝ, u ∈ Set.Icc (-M) M → v ∈ Set.Icc (-M) M → u ≤ v →
      c_down * (v - u) ≤ ℓ u - ℓ v ∧ ℓ u - ℓ v ≤ c_up * (v - u) := by
    intro u v hu hv huv; rcases huv.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ℓ (deriv ℓ) hlt
        hℓ.1.continuous.continuousOn (fun x _ ↦ (hℓ.1 x).hasDerivAt)
      have hξ_Icc : ξ ∈ Set.Icc (-M) M := ⟨hu.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hv.2⟩
      have hξ_min : deriv ℓ u_min ≤ deriv ℓ ξ := hu_min hξ_Icc
      have hξ_max : deriv ℓ ξ ≤ deriv ℓ u_max := hu_max hξ_Icc
      rw [show ℓ u - ℓ v = (-deriv ℓ ξ) * (v - u) by
        have h1 : deriv ℓ ξ * (v - u) = ℓ v - ℓ u := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq
        linarith]
      exact ⟨mul_le_mul_of_nonneg_right (by dsimp only [c_down]; linarith) (sub_nonneg.mpr huv),
        mul_le_mul_of_nonneg_right (by dsimp only [c_up]; linarith) (sub_nonneg.mpr huv)⟩
  refine ⟨c_down, c_up, by dsimp only [c_down]; linarith, by dsimp only [c_up]; linarith,
    fun u hu v hv huv ↦ (hslope_le u v hu hv huv).1, fun u hu v hv ↦ ?_⟩
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr (hℓ.2.1.antitone huv)), abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]; exact (hslope_le u v hu hv huv).2
  · rw [abs_sub_comm (ℓ u) (ℓ v), abs_of_nonneg (sub_nonneg.mpr (hℓ.2.1.antitone hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]; exact (hslope_le v u hv hu hvu).2


private lemma lowHigh_union_eq_univ {T d : ℕ} (h : (Fin d → ℝ) → ℝ) (y : ℝ)
    (X₀ : Matrix (Fin T) (Fin d) ℝ) (α₀ : Fin T) :
    insert α₀ (lowScoreTokens h y X₀ α₀) ∪ highScoreTokens h y X₀ α₀ = Finset.univ := by
  ext t; simp only [Finset.mem_union, Finset.mem_insert, mem_lowScoreTokens_iff,
    mem_highScoreTokens_iff, Finset.mem_univ, iff_true]
  by_cases ht : t = α₀
  · exact Or.inl (Or.inl ht)
  · rcases lt_or_ge (tokenScoreGen h y (X₀ t)) (tokenScoreGen h y (X₀ α₀)) with hlt | hge
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr ⟨ht, hge⟩

private lemma lowHigh_partition_sum {T d : ℕ} (h : (Fin d → ℝ) → ℝ) (y : ℝ)
    (X₀ : Matrix (Fin T) (Fin d) ℝ) (α₀ : Fin T) (f : Fin T → ℝ) :
    ∑ t : Fin T, f t =
      f α₀ + (∑ t ∈ lowScoreTokens h y X₀ α₀, f t) + ∑ τ ∈ highScoreTokens h y X₀ α₀, f τ := by
  classical
  rw [← lowHigh_union_eq_univ h y X₀ α₀, Finset.sum_union (Finset.disjoint_insert_left.mpr
    ⟨notMem_highScoreTokens_self _ _ _ _, disjoint_lowScoreTokens_highScoreTokens _ _ _ _⟩),
    Finset.sum_insert (notMem_lowScoreTokens_self h y X₀ α₀), add_assoc]

end Helpers


/-! ### 5. Local and Global Regularization Path Convergence -/

section RegPathConvergence

private lemma pos_nonempty_of_dims {n T K : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    (α : Fin n → Fin K → Fin T) : Nonempty (SeqMarginIdx α) := by
  let i₀ : Fin n := ⟨0, hn⟩; let k₀ : Fin K := ⟨0, hK⟩
  by_cases h0 : (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = α i₀ k₀
  · exact ⟨⟨(i₀, k₀, ⟨1, hT⟩), fun h1 ↦ by
      have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm); omega⟩⟩
  · exact ⟨⟨(i₀, k₀, ⟨0, Nat.zero_lt_of_lt hT⟩), h0⟩⟩

private lemma pos_phi_of_isSeqAttSVM {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_nonneg : ∀ W, 0 ≤ φ W)
    (hφ_zero : ∀ W, φ W = 0 → W = 0) {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsSeqAttSVM φ m X Z α W_mm) :
    0 < φ W_mm :=
  @Optimization.IsHardMarginOptimal.apply_pos_of_eq_zero_imp (SeqMarginIdx α)
    (Matrix (Fin d) (Fin d) ℝ) _ _ (pos_nonempty_of_dims hn hK hT α) φ {W | W.rank ≤ m}
    (seqMarginVec X Z α) W_mm hφ_nonneg hφ_zero
    ((isSeqAttSVM_iff_isHardMarginOptimal φ X Z α W_mm).mp hsvm)

private lemma abs_tokenScoreGen_add_sum_sub_le {T d : ℕ} {h : (Fin d → ℝ) → ℝ}
    {L_h : ℝ} (hL_h_nonneg : 0 ≤ L_h)
    (hL_h : ∀ u v : Fin d → ℝ, |h u - h v| ≤ L_h * ‖WithLp.toLp 2 (u - v)‖)
    (y : ℝ) (X₀ : Matrix (Fin T) (Fin d) ℝ) (α₀ : Fin T) (S : Finset (Fin T)) (w : Fin T → ℝ)
    (u₀ : Fin d → ℝ) (hw : ∀ t ∈ S, 0 ≤ w t) {B : ℝ}
    (hB : ∀ t ∈ S, |y| * L_h * ‖WithLp.toLp 2 (X₀ t - X₀ α₀)‖ ≤ B) :
    |tokenScoreGen h y (u₀ + ∑ t ∈ S, w t • (X₀ t - X₀ α₀)) - tokenScoreGen h y u₀| ≤
      B * ∑ t ∈ S, w t := by
  have hnorm : ‖WithLp.toLp 2 (∑ t ∈ S, w t • (X₀ t - X₀ α₀))‖ ≤
      ∑ t ∈ S, w t * ‖WithLp.toLp 2 (X₀ t - X₀ α₀)‖ := by
    rw [show WithLp.toLp 2 (∑ t ∈ S, w t • (X₀ t - X₀ α₀)) =
      ∑ t ∈ S, w t • WithLp.toLp 2 (X₀ t - X₀ α₀) by ext j; simp [Finset.sum_apply]]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw t ht)])
  simp only [tokenScoreGen_apply, ← mul_sub, abs_mul]
  have hstep1 : |y| * |h (u₀ + ∑ t ∈ S, w t • (X₀ t - X₀ α₀)) - h u₀| ≤
      |y| * (L_h * ∑ t ∈ S, w t * ‖WithLp.toLp 2 (X₀ t - X₀ α₀)‖) :=
    mul_le_mul_of_nonneg_left ((hL_h _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [add_sub_cancel_left]; exact hnorm) hL_h_nonneg)) (abs_nonneg y)
  have hstep2 : |y| * (L_h * ∑ t ∈ S, w t * ‖WithLp.toLp 2 (X₀ t - X₀ α₀)‖) =
      ∑ t ∈ S, w t * (|y| * L_h * ‖WithLp.toLp 2 (X₀ t - X₀ α₀)‖) := by
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  exact hstep1.trans (hstep2.trans_le ((Finset.sum_le_sum fun t ht ↦
    mul_le_mul_of_nonneg_left (hB t ht) (hw t ht)).trans_eq (by rw [← Finset.sum_mul, mul_comm])))

private lemma score_bounds_of_headPreservesTopScore {n T K d : ℕ}
    {h : Fin K → (Fin d → ℝ) → ℝ} {Y : Fin n → Fin K → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X α) (hT : 1 < T) :
    ∃ (B c_α : ℝ), 0 < B ∧ 0 < c_α ∧
      (∀ (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin n) (k : Fin K),
        tokenScoreGen (h k) (Y i k) (attnOutput (X i) W z) ≤
          tokenScoreGen (h k) (Y i k) (X i (α i k)) -
            c_α * ∑ t ∈ lowScoreTokens (h k) (Y i k) (X i) (α i k), attnProbs (X i) W z t +
            B * ∑ τ ∈ highScoreTokens (h k) (Y i k) (X i) (α i k), attnProbs (X i) W z τ) ∧
      (∀ (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin n) (k : Fin K),
        |tokenScoreGen (h k) (Y i k) (attnOutput (X i) W z) -
          tokenScoreGen (h k) (Y i k) (X i (α i k))| ≤
          B * (1 - attnProbs (X i) W z (α i k))) := by
  classical
  have hT_pos : 0 < T := lt_trans zero_lt_one hT
  obtain ⟨⟨L_h, hL_h_nonneg, hL_h⟩, ⟨c_α, hc_α_pos, hc_α⟩⟩ := hh
  let fB : Fin n × Fin K × Fin T × Fin T → ℝ :=
    fun p ↦ |Y p.1 p.2.1| * L_h * ‖WithLp.toLp 2 (X p.1 p.2.2.1 - X p.1 p.2.2.2)‖
  let B : ℝ := 1 + ∑ p : Fin n × Fin K × Fin T × Fin T, fB p
  have hB_pos : 0 < B := by
    have hsum : 0 ≤ ∑ p : Fin n × Fin K × Fin T × Fin T, fB p :=
      Finset.sum_nonneg fun p _ ↦ by dsimp only [fB]; positivity
    dsimp only [B]; linarith only [hsum]
  have hB_ge : ∀ (i : Fin n) (k : Fin K) (t τ : Fin T),
      |Y i k| * L_h * ‖WithLp.toLp 2 (X i t - X i τ)‖ ≤ B := fun i k t τ ↦ by
    have h1 := Finset.single_le_sum (s := Finset.univ) (f := fB)
      (fun p _ ↦ by dsimp only [fB]; positivity) (Finset.mem_univ (i, k, t, τ))
    dsimp only [B, fB] at h1 ⊢; linarith only [h1]
  refine ⟨B, c_α, hB_pos, hc_α_pos, fun W z i k ↦ ?_, fun W z i k ↦ ?_⟩
  · let low := lowScoreTokens (h k) (Y i k) (X i) (α i k)
    let high := highScoreTokens (h k) (Y i k) (X i) (α i k)
    let P : ℝ := ∑ t ∈ low, attnProbs (X i) W z t
    let Q : ℝ := ∑ τ ∈ high, attnProbs (X i) W z τ
    have hnot_low : α i k ∉ low := notMem_lowScoreTokens_self (h k) (Y i k) (X i) (α i k)
    have hsum_one : attnProbs (X i) W z (α i k) + P + Q = 1 := by
      have h1 := lowHigh_partition_sum (h k) (Y i k) (X i) (α i k) (attnProbs (X i) W z)
      rw [sum_attnProbs (X i) W z hT_pos] at h1; linarith only [h1]
    let s' : Fin T → ℝ := fun t ↦
      if t = α i k then attnProbs (X i) W z (α i k) + Q else attnProbs (X i) W z t
    have hlow_s' : ∑ t ∈ low, s' t = P := Finset.sum_congr rfl fun t ht ↦ by
      simp [s', show t ≠ α i k from fun h_eq ↦ hnot_low (h_eq ▸ ht)]
    let x' : Fin d → ℝ := ∑ t ∈ insert (α i k) low, s' t • X i t
    have hx'_score : tokenScoreGen (h k) (Y i k) x' ≤
        tokenScoreGen (h k) (Y i k) (X i (α i k)) - c_α * P := by
      have hs'_sum : ∑ t ∈ insert (α i k) low, s' t = 1 := by
        rw [Finset.sum_insert hnot_low]; simp only [s', ↓reduceIte, hlow_s']
        linarith only [hsum_one]
      have h1 := hc_α i k s' (fun t _ ↦ by
        dsimp only [s']; split_ifs
        · exact add_nonneg (attnProbs_nonneg _ _ _ _)
            (Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _)
        · exact attnProbs_nonneg _ _ _ _) hs'_sum
      rwa [show 1 - s' (α i k) = P by simp only [s', ↓reduceIte]; linarith only [hsum_one]] at h1
    have hout_eq : attnOutput (X i) W z =
        x' + ∑ τ ∈ high, attnProbs (X i) W z τ • (X i τ - X i (α i k)) := by
      have hlow_sum : ∑ t ∈ low, s' t • X i t = ∑ t ∈ low, attnProbs (X i) W z t • X i t :=
        Finset.sum_congr rfl fun t ht ↦ by
          have hne : t ≠ α i k := fun h_eq ↦ hnot_low (h_eq ▸ ht)
          dsimp only [s']; split_ifs with h_eq
          · exact absurd h_eq hne
          · rfl
      rw [attnOutput_eq_sum_smul, ← lowHigh_union_eq_univ (h k) (Y i k) (X i) (α i k),
        Finset.sum_union (Finset.disjoint_insert_left.mpr
          ⟨notMem_highScoreTokens_self _ _ _ _, disjoint_lowScoreTokens_highScoreTokens _ _ _ _⟩),
        Finset.sum_insert hnot_low]
      ext j; dsimp only [x']; rw [Finset.sum_insert hnot_low, hlow_sum]
      simp only [s', Q, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, add_mul, mul_sub, Finset.sum_mul, Finset.sum_sub_distrib]; ring
    have hgap : tokenScoreGen (h k) (Y i k) (attnOutput (X i) W z) -
        tokenScoreGen (h k) (Y i k) x' ≤ B * Q := by
      rw [hout_eq]
      exact (abs_le.mp (abs_tokenScoreGen_add_sum_sub_le hL_h_nonneg (hL_h k) (Y i k) (X i)
        (α i k) high (attnProbs (X i) W z) x' (fun _ _ ↦ attnProbs_nonneg _ _ _ _)
        (fun τ _ ↦ hB_ge i k τ (α i k)))).2
    linarith only [hx'_score, hgap]
  · have hsum_one := sum_attnProbs (X i) W z hT_pos
    have hout_eq : attnOutput (X i) W z =
        X i (α i k) +
          ∑ t ∈ Finset.univ.erase (α i k), attnProbs (X i) W z t • (X i t - X i (α i k)) := by
      rw [attnOutput_eq_sum_smul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (α i k))]
      ext j
      have hj : attnProbs (X i) W z (α i k) * X i (α i k) j +
          ∑ t ∈ Finset.univ.erase (α i k), attnProbs (X i) W z t * X i (α i k) j =
            X i (α i k) j := by
        have h1 := congrArg (· * X i (α i k) j) ((Finset.add_sum_erase Finset.univ
          (attnProbs (X i) W z) (Finset.mem_univ (α i k))).trans hsum_one)
        rwa [add_mul, Finset.sum_mul, one_mul] at h1
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib]; linarith only [hj]
    have herase_sum : ∑ t ∈ Finset.univ.erase (α i k), attnProbs (X i) W z t =
        1 - attnProbs (X i) W z (α i k) := by
      have h1 := hsum_one
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (α i k))] at h1; linarith only [h1]
    have hgap := abs_tokenScoreGen_add_sum_sub_le hL_h_nonneg (hL_h k) (Y i k) (X i) (α i k)
      (Finset.univ.erase (α i k)) (attnProbs (X i) W z) (X i (α i k))
      (fun _ _ ↦ attnProbs_nonneg _ _ _ _) (fun t _ ↦ hB_ge i k t (α i k))
    rwa [← hout_eq, herase_sum] at hgap

private lemma exists_margin_violation_of_dist_ge {n T K d m : ℕ}
    (hn : 0 < n) (hK : 0 < K) (hT : 1 < T) {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {Z : Fin n → Matrix (Fin K) (Fin d) ℝ}
    {α : Fin n → Fin K → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsSeqAttSVM φ m X Z α W_mm) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν > 0, ∀ (R : ℝ) (W_R : Matrix (Fin d) (Fin d) ℝ),
      0 < R → W_R.rank ≤ m → φ W_R ≤ R →
      (∀ W₀, IsSeqAttSVM φ m X Z α W₀ → δ ≤ ‖((R * (1 / φ W_mm))⁻¹ • W_R) - W₀‖) →
      ∃ (i : Fin n) (k : Fin K) (t : Fin T), t ≠ α i k ∧
        (X i (α i k) - X i t) ⬝ᵥ ((((R * (1 / φ W_mm))⁻¹ • W_R) *ᵥ Z i k)) ≤ 1 - ν := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_pos_mul_norm_le_of_norm_props hφ_nonneg hφ_zero hφ_smul hφ_add
  have hne_idx := pos_nonempty_of_dims hn hK hT α
  have hopt_mm := (isSeqAttSVM_iff_isHardMarginOptimal φ X Z α W_mm).mp hsvm
  have hW_mm_pos := pos_phi_of_isSeqAttSVM hn hK hT hφ_nonneg hφ_zero hsvm
  let instMod : Module ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusInnerProductSpace.toModule
  let f : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Fin d → Fin d → ℝ) (Matrix (Fin d) (Fin d) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _ instMod :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) (Fin d → Fin d → ℝ) (Matrix (Fin d) (Fin d) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _ instMod
      ⟨fun g ↦ Matrix.of g, fun _ _ ↦ rfl⟩
      (fun r g ↦ by apply ext_inner_right ℝ; intro C; rw [RingHom.id_apply, inner_smul_left,
        RCLike.conj_to_real]; exact Matrix.frobenius_inner_smul_left r (Matrix.of g) C)
  let e : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Fin d → Fin d → ℝ) (Matrix (Fin d) (Fin d) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _ instMod :=
    { toLinearMap := f, invFun := fun W i j ↦ W i j, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  have hfin : @FiniteDimensional ℝ (Matrix (Fin d) (Fin d) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup instMod := Module.Finite.equiv e
  obtain ⟨ν₁, hν₁_pos, hgap⟩ := @Optimization.exists_margin_suboptimal_of_dist_ge
    (SeqMarginIdx α) (Matrix (Fin d) (Fin d) ℝ) _ _ hfin
    {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ m} (Matrix.isClosed_rank_le m) φ
    (continuous_of_norm_props hφ_nonneg hφ_smul hφ_add) ⟨c₂, hc₂_pos, hc₂⟩
    (seqMarginVec X Z α) hopt_mm.hardMarginFeasible (δ / 2) (half_pos hδ)
  let Ξ : ℝ := 1 / φ W_mm; have hΞ_pos : 0 < Ξ := one_div_pos.mpr hW_mm_pos
  let η₀ : ℝ := min (1 / 2) (c₂ * δ / (2 * φ W_mm))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  let ν : ℝ := min (η₀ / 2) (min 1 ν₁)
  refine ⟨ν, lt_min (half_pos hη₀_pos) (lt_min zero_lt_one hν₁_pos),
    fun R W_R hR hW_rank hW_le hdist ↦ ?_⟩
  let W_tilde : Matrix (Fin d) (Fin d) ℝ := (R * Ξ)⁻¹ • W_R
  have hex_j : ∃ j : SeqMarginIdx α, ⟪seqMarginVec X Z α j, W_tilde⟫_ℝ ≤ 1 - ν := by
    by_cases hW_zero : W_R = 0
    · obtain ⟨j₀⟩ := hne_idx; refine ⟨j₀, ?_⟩
      simp only [W_tilde, hW_zero, smul_zero, inner_zero_right]
      have hν_le : ν ≤ η₀ / 2 := min_le_left _ _
      have hη_le : η₀ ≤ 1 / 2 := min_le_left _ _; linarith
    · have hW_pos : 0 < φ W_R :=
        lt_of_le_of_ne (hφ_nonneg W_R) fun h0 ↦ hW_zero (hφ_zero W_R h0.symm)
      let θ : ℝ := φ W_R / R; have hθ_pos : 0 < θ := div_pos hW_pos hR
      have hθ_le : θ ≤ 1 := (div_le_one hR).mpr hW_le
      let W' : Matrix (Fin d) (Fin d) ℝ := ((φ W_R) * Ξ)⁻¹ • W_R
      have hW'_phi : φ W' = φ W_mm := by
        dsimp only [W', Ξ]
        rw [hφ_smul, abs_of_pos (inv_pos.mpr (mul_pos hW_pos (one_div_pos.mpr hW_mm_pos))),
          one_div, mul_inv, inv_inv, mul_right_comm, inv_mul_cancel₀ hW_pos.ne', one_mul]
      have hW_tilde_eq : W_tilde = θ • W' := by
        dsimp only [W_tilde, W', θ]; rw [smul_smul]; congr 1
        field_simp [hR.ne', hW_pos.ne', hΞ_pos.ne']
      by_cases hθ_sub : θ ≤ 1 - η₀
      · by_contra! hnot
        let s : ℝ := 1 - η₀ / 2
        have hs_pos : 0 < s := by have : η₀ ≤ 1 / 2 := min_le_left _ _; dsimp only [s]; linarith
        have hν_le_η : ν ≤ η₀ / 2 := min_le_left _ _
        let W'' : Matrix (Fin d) (Fin d) ℝ := s⁻¹ • W_tilde
        have hW''_mem : W'' ∈ Optimization.hardMarginSet {W | W.rank ≤ m} (seqMarginVec X Z α) := by
          refine ⟨(rank_smul_le _ W_tilde).trans ((rank_smul_le _ W_R).trans hW_rank), fun j ↦ ?_⟩
          dsimp only [W'']; rw [real_inner_comm, Matrix.frobenius_inner_smul_left,
            RCLike.conj_to_real, real_inner_comm]
          have hs_lt : s < ⟪seqMarginVec X Z α j, W_tilde⟫_ℝ := by
            have := hnot j; dsimp only [s]; linarith
          exact (mul_inv_cancel₀ hs_pos.ne').symm.trans_le
            ((mul_le_mul_of_nonneg_right hs_lt.le (inv_nonneg.mpr hs_pos.le)).trans_eq
              (mul_comm _ _))
        have hopt_le : φ W_mm ≤ s⁻¹ * (θ * φ W_mm) := (hopt_mm.2 W'' hW''_mem).trans_eq (by
          dsimp only [W'']; rw [hφ_smul, abs_of_pos (inv_pos.mpr hs_pos), hW_tilde_eq,
            hφ_smul, abs_of_pos hθ_pos, hW'_phi])
        have h2 : 1 ≤ s⁻¹ * θ := le_of_mul_le_mul_right (by linarith) hW_mm_pos
        have h3 : s ≤ θ := by
          have := mul_le_mul_of_nonneg_left h2 hs_pos.le
          rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
        dsimp only [s] at h3; linarith
      · push Not at hθ_sub
        have hW'_norm : ‖W'‖ ≤ φ W_mm / c₂ := by
          rw [le_div_iff₀' hc₂_pos]; exact (hc₂ W').trans_eq hW'_phi
        have hdiff_norm : ‖W' - W_tilde‖ ≤ δ / 2 := by
          have hη₀_le : η₀ ≤ c₂ * δ / (2 * φ W_mm) := min_le_right _ _
          rw [show W' - W_tilde = (1 - θ) • W' by rw [hW_tilde_eq]; ext a b; simp [sub_mul],
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_le)]
          exact (mul_le_mul (by linarith) hW'_norm (norm_nonneg W') hη₀_pos.le).trans
            ((mul_le_mul_of_nonneg_right hη₀_le (by positivity)).trans_eq
              (by field_simp [hc₂_pos.ne', hW_mm_pos.ne']))
        have hW'_dist :
            ∀ W₀, Optimization.IsHardMarginOptimal φ {W | W.rank ≤ m} (seqMarginVec X Z α) W₀ →
              δ / 2 ≤ ‖W' - W₀‖ := fun W₀ hW₀ ↦ by
          have h0 : δ ≤ ‖W_tilde - W₀‖ :=
            hdist W₀ ((isSeqAttSVM_iff_isHardMarginOptimal φ X Z α W₀).mpr hW₀)
          have htri : ‖W_tilde - W₀‖ ≤ ‖W_tilde - W'‖ + ‖W' - W₀‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (W_tilde - W') (W' - W₀)
          rw [norm_sub_rev W_tilde W'] at htri; linarith
        obtain ⟨j, hj⟩ := hgap W' ((rank_smul_le _ W_R).trans hW_rank)
          (hW'_phi.trans hopt_mm.apply_eq_hardMarginOptVal).le hW'_dist
        refine ⟨j, ?_⟩
        rw [hW_tilde_eq, real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          real_inner_comm]
        have hν_le_1 : ν ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hν_le_ν₁ : ν ≤ ν₁ := (min_le_right _ _).trans (min_le_right _ _)
        rcases le_or_gt ⟪seqMarginVec X Z α j, W'⟫_ℝ 0 with hneg | hpos
        · linarith [mul_nonpos_of_nonneg_of_nonpos hθ_pos.le hneg]
        · linarith [mul_le_mul_of_nonneg_right hθ_le hpos.le]
  obtain ⟨⟨⟨i, k, t⟩, ht⟩, hj⟩ := hex_j
  exact ⟨i, k, t, ht, by simpa only [W_tilde, Ξ, seqMarginVec_apply,
    ← dotProduct_mulVec_eq_frobenius_inner] using hj⟩

private lemma exp_sub_max_contradiction {C_lhs C_rhs R Ξ ν c_min : ℝ}
    (hC_lhs_pos : 0 < C_lhs) (hC_rhs_pos : 0 < C_rhs) (hR_pos : 0 < R) (hΞ_pos : 0 < Ξ)
    (hc_min_pos : 0 < c_min) (hc_min_le1 : c_min ≤ 1) (hc_min_leν : c_min ≤ ν)
    (hR_ge_log : (1 + Real.log (C_rhs / C_lhs)) / (c_min * Ξ) ≤ R)
    (hcomb : C_lhs / (1 + Real.exp ((1 - ν) * (R * Ξ))) ≤ (C_rhs / 2) * Real.exp (-(R * Ξ))) :
    False := by
  have hden_pos : 0 < 1 + Real.exp ((1 - ν) * (R * Ξ)) := by
    linarith [Real.exp_pos ((1 - ν) * (R * Ξ))]
  have hprod : C_lhs * Real.exp (R * Ξ) ≤ (C_rhs / 2) * (1 + Real.exp ((1 - ν) * (R * Ξ))) := by
    have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden_pos).mp hcomb)
      (Real.exp_pos (R * Ξ)).le
    calc C_lhs * Real.exp (R * Ξ)
        ≤ ((C_rhs / 2) * Real.exp (-(R * Ξ)) * (1 + Real.exp ((1 - ν) * (R * Ξ)))) *
            Real.exp (R * Ξ) := h1
      _ = (C_rhs / 2) * (1 + Real.exp ((1 - ν) * (R * Ξ))) *
            (Real.exp (-(R * Ξ)) * Real.exp (R * Ξ)) := by ring
      _ = (C_rhs / 2) * (1 + Real.exp ((1 - ν) * (R * Ξ))) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set M_arg : ℝ := max 0 ((1 - ν) * (R * Ξ))
  have h1_add_le : 1 + Real.exp ((1 - ν) * (R * Ξ)) ≤ 2 * Real.exp M_arg := by
    linarith [Real.exp_zero ▸ Real.exp_le_exp.mpr (le_max_left 0 ((1 - ν) * (R * Ξ))),
      Real.exp_le_exp.mpr (le_max_right 0 ((1 - ν) * (R * Ξ)))]
  have hprod2 : C_lhs * Real.exp (R * Ξ) ≤ C_rhs * Real.exp M_arg :=
    (hprod.trans (mul_le_mul_of_nonneg_left h1_add_le (by positivity))).trans_eq (by ring)
  have hmul_neg : C_lhs * Real.exp (R * Ξ - M_arg) ≤ C_rhs := by
    calc C_lhs * Real.exp (R * Ξ - M_arg)
        = (C_lhs * Real.exp (R * Ξ)) * Real.exp (-M_arg) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      _ ≤ (C_rhs * Real.exp M_arg) * Real.exp (-M_arg) :=
            mul_le_mul_of_nonneg_right hprod2 (Real.exp_nonneg (-M_arg))
      _ = C_rhs := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsub_ge : c_min * Ξ * R ≤ R * Ξ - M_arg := by
    have hRX_pos : 0 < R * Ξ := mul_pos hR_pos hΞ_pos
    rw [show c_min * Ξ * R = c_min * (R * Ξ) by ring]; dsimp only [M_arg]
    rcases le_total 0 ((1 - ν) * (R * Ξ)) with hle0 | hge0
    · rw [max_eq_right hle0, show R * Ξ - (1 - ν) * (R * Ξ) = ν * (R * Ξ) by ring]
      exact mul_le_mul_of_nonneg_right hc_min_leν hRX_pos.le
    · rw [max_eq_left hge0, sub_zero]
      exact (mul_le_mul_of_nonneg_right hc_min_le1 hRX_pos.le).trans_eq (one_mul _)
  have hexp_gt : C_rhs < C_lhs * Real.exp (R * Ξ - M_arg) := by
    have h1 := (Real.exp_log (div_pos hC_rhs_pos hC_lhs_pos)).symm.trans_lt
      (Real.exp_lt_exp.mpr (show Real.log (C_rhs / C_lhs) < R * Ξ - M_arg by
        linarith [(div_le_iff₀ (mul_pos hc_min_pos hΞ_pos)).mp hR_ge_log]))
    exact ((div_lt_iff₀ hC_lhs_pos).mp h1).trans_eq (mul_comm _ _)
  linarith

private lemma reg_path_seq_core {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsSeqAttSVM φ m X Z α W_mm)
    (C_set : Set (Matrix (Fin d) (Fin d) ℝ)) (R_min : ℝ)
    (hC_rank : ∀ W ∈ C_set, W.rank ≤ m)
    (hC_feas : ∀ R ≥ R_min, R • ((1 / φ W_mm) • W_mm) ∈ C_set)
    {B c_α : ℝ} (hB_pos : 0 < B) (hc_α_pos : 0 < c_α)
    (hB_lip : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin n) (k : Fin K),
      |tokenScoreGen (h k) (Y i k) (attnOutput (X i) W z) -
        tokenScoreGen (h k) (Y i k) (X i (α i k))| ≤
        B * (1 - attnProbs (X i) W z (α i k)))
    (hC_score : ∀ W ∈ C_set, ∀ (i : Fin n) (k : Fin K),
      tokenScoreGen (h k) (Y i k) (attnOutput (X i) W (Z i k)) ≤
        tokenScoreGen (h k) (Y i k) (X i (α i k)) -
          (c_α / 4) * (1 - attnProbs (X i) W (Z i k) (α i k))) :
    ∀ δ > 0, ∀ᶠ R in Filter.atTop, ∀ W_R,
      IsConicSeqRegPath φ C_set ℓ h Y X Z R W_R →
      ∃ W₀ ∈ {W₀ | IsSeqAttSVM φ m X Z α W₀}, ‖(R * (1 / φ W_mm))⁻¹ • W_R - W₀‖ < δ := by
  intro δ hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW_mm_pos := pos_phi_of_isSeqAttSVM hn hK hT hφ_nonneg hφ_zero hsvm
  let Ξ : ℝ := 1 / φ W_mm; have hΞ_pos : 0 < Ξ := one_div_pos.mpr hW_mm_pos
  let W_sb : Matrix (Fin d) (Fin d) ℝ := Ξ • W_mm
  have hW_sb_phi : φ W_sb = 1 := by
    dsimp only [W_sb, Ξ]; rw [hφ_smul, abs_of_pos hΞ_pos, one_div_mul_cancel hW_mm_pos.ne']
  let M_0 : ℝ := ∑ i : Fin n, ∑ k : Fin K, |tokenScoreGen (h k) (Y i k) (X i (α i k))|
  have hscore_α_abs : ∀ (i : Fin n) (k : Fin K),
      |tokenScoreGen (h k) (Y i k) (X i (α i k))| ≤ M_0 := fun i k ↦
    (Finset.single_le_sum (s := Finset.univ)
      (f := fun k' : Fin K ↦ |tokenScoreGen (h k') (Y i k') (X i (α i k'))|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (s := Finset.univ)
        (f := fun i' : Fin n ↦ ∑ k' : Fin K, |tokenScoreGen (h k') (Y i' k') (X i' (α i' k'))|)
        (fun _ _ ↦ Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i))
  let M_γ : ℝ := M_0 + B
  have hM_γ_nonneg : 0 ≤ M_γ := by
    have h0 := (abs_nonneg _).trans (hscore_α_abs ⟨0, hn⟩ ⟨0, hK⟩); dsimp only [M_γ]; linarith
  have hscore_α_mem : ∀ (i : Fin n) (k : Fin K),
      tokenScoreGen (h k) (Y i k) (X i (α i k)) ∈ Set.Icc (-M_γ) M_γ := fun i k ↦ by
    have h1 := hscore_α_abs i k; dsimp only [M_γ]; exact abs_le.mp (by linarith)
  have hscore_W_mem : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (k : Fin K),
      tokenScoreGen (h k) (Y i k) (attnOutput (X i) W (Z i k)) ∈ Set.Icc (-M_γ) M_γ :=
    fun W i k ↦ by
      have hdiff := (hB_lip W (Z i k) i k).trans ((mul_le_mul_of_nonneg_left
        (by linarith [attnProbs_nonneg (X i) W (Z i k) (α i k)]) hB_pos.le).trans_eq (mul_one B))
      have htri := abs_add_le (tokenScoreGen (h k) (Y i k) (attnOutput (X i) W (Z i k)) -
        tokenScoreGen (h k) (Y i k) (X i (α i k))) (tokenScoreGen (h k) (Y i k) (X i (α i k)))
      rw [sub_add_cancel] at htri; have h1 := hscore_α_abs i k; dsimp only [M_γ]
      exact abs_le.mp (by linarith)
  obtain ⟨c_down, c_up, hc_down_pos, hc_up_pos, hderiv_lo, hderiv_hi⟩ :=
    exists_deriv_bounds_of_lossAssumption hℓ hM_γ_nonneg
  obtain ⟨ν, hν_pos, hviol⟩ := exists_margin_violation_of_dist_ge hn hK hT
    hφ_nonneg hφ_zero hφ_smul hφ_add hsvm hδ
  let c_min : ℝ := min 1 ν; have hc_min_pos : 0 < c_min := lt_min zero_lt_one hν_pos
  let C_lhs : ℝ := c_down * c_α / (4 * (n : ℝ))
  let C_rhs : ℝ := 2 * (K : ℝ) * c_up * B * (T : ℝ)
  have hC_lhs_pos : 0 < C_lhs := by positivity
  have hC_rhs_pos : 0 < C_rhs := by positivity
  let R_thresh : ℝ := max (max R_min 1) ((1 + Real.log (C_rhs / C_lhs)) / (c_min * Ξ))
  filter_upwards [Filter.eventually_ge_atTop R_thresh] with R hR W_R hpath
  have hR_pos : 0 < R :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_left _ _).trans hR))
  by_contra! hnot_near
  obtain ⟨i₁, k₁, t₁, ht₁_ne, ht₁_viol⟩ :=
    hviol R W_R hR_pos (hC_rank W_R hpath.1) hpath.2.1 (fun W₀ hW₀ ↦ hnot_near W₀ hW₀)
  let L_star : ℝ :=
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin K, ℓ (tokenScoreGen (h k) (Y i k) (X i (α i k)))
  have hrisk_diff : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      seqEmpRiskW ℓ h Y X Z W - L_star = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin K,
        (ℓ (tokenScoreGen (h k) (Y i k) (attnOutput (X i) W (Z i k))) -
          ℓ (tokenScoreGen (h k) (Y i k) (X i (α i k)))) := fun W ↦ by
    rw [seqEmpRiskW_def]; dsimp only [L_star, tokenScoreGen_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm)
  have hW_R_lb :
      C_lhs / (1 + Real.exp ((1 - ν) * (R * Ξ))) ≤ seqEmpRiskW ℓ h Y X Z W_R - L_star := by
    have hterm_nonneg : ∀ (i : Fin n) (k : Fin K), 0 ≤
        ℓ (tokenScoreGen (h k) (Y i k) (attnOutput (X i) W_R (Z i k))) -
          ℓ (tokenScoreGen (h k) (Y i k) (X i (α i k))) := fun i k ↦ by
      have hp : (0 : ℝ) ≤ (c_α / 4) * (1 - attnProbs (X i) W_R (Z i k) (α i k)) :=
        mul_nonneg (by positivity) (by linarith [attnProbs_le_one (X i) W_R (Z i k) (α i k)])
      exact sub_nonneg.mpr (hℓ.2.1.antitone (by linarith [hC_score W_R hpath.1 i k]))
    have hlogit_viol : attnLogits (X i₁) W_R (Z i₁ k₁) (α i₁ k₁) -
        attnLogits (X i₁) W_R (Z i₁ k₁) t₁ ≤ (1 - ν) * (R * Ξ) := by
      have hRX_pos : 0 < R * Ξ := mul_pos hR_pos hΞ_pos
      rw [attnLogits_apply, attnLogits_apply, ← sub_dotProduct,
        show (X i₁ (α i₁ k₁) - X i₁ t₁) ⬝ᵥ (W_R *ᵥ Z i₁ k₁) = (R * Ξ) *
          ((X i₁ (α i₁ k₁) - X i₁ t₁) ⬝ᵥ (((R * Ξ)⁻¹ • W_R) *ᵥ Z i₁ k₁)) by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hRX_pos.ne', one_mul]]
      exact (mul_le_mul_of_nonneg_left ht₁_viol hRX_pos.le).trans_eq (mul_comm _ _)
    have hprob_lb := inv_one_add_exp_le_one_sub_softmaxVec
      (attnLogits (X i₁) W_R (Z i₁ k₁)) (α i₁ k₁) t₁ ht₁_ne hlogit_viol
    change 1 / (1 + Real.exp ((1 - ν) * (R * Ξ))) ≤
      1 - attnProbs (X i₁) W_R (Z i₁ k₁) (α i₁ k₁) at hprob_lb
    have hscore_gap : (c_α / 4) / (1 + Real.exp ((1 - ν) * (R * Ξ))) ≤
        tokenScoreGen (h k₁) (Y i₁ k₁) (X i₁ (α i₁ k₁)) -
          tokenScoreGen (h k₁) (Y i₁ k₁) (attnOutput (X i₁) W_R (Z i₁ k₁)) := by
      linarith [hC_score W_R hpath.1 i₁ k₁,
        mul_le_mul_of_nonneg_left hprob_lb (by positivity : (0 : ℝ) ≤ c_α / 4),
        show (c_α / 4) * (1 / (1 + Real.exp ((1 - ν) * (R * Ξ)))) =
          (c_α / 4) / (1 + Real.exp ((1 - ν) * (R * Ξ))) by ring]
    have hloss_gap : (c_down * c_α / 4) / (1 + Real.exp ((1 - ν) * (R * Ξ))) ≤
        ℓ (tokenScoreGen (h k₁) (Y i₁ k₁) (attnOutput (X i₁) W_R (Z i₁ k₁))) -
          ℓ (tokenScoreGen (h k₁) (Y i₁ k₁) (X i₁ (α i₁ k₁))) := by
      have hmvt := hderiv_lo _ (hscore_W_mem W_R i₁ k₁) _ (hscore_α_mem i₁ k₁)
        (by linarith [show 0 ≤ (c_α / 4) / (1 + Real.exp ((1 - ν) * (R * Ξ))) by positivity])
      linarith [mul_le_mul_of_nonneg_left hscore_gap hc_down_pos.le,
        show c_down * ((c_α / 4) / (1 + Real.exp ((1 - ν) * (R * Ξ)))) =
          (c_down * c_α / 4) / (1 + Real.exp ((1 - ν) * (R * Ξ))) by ring]
    rw [hrisk_diff W_R]
    exact (mul_le_mul_of_nonneg_left ((hloss_gap.trans
      (Finset.single_le_sum (fun k _ ↦ hterm_nonneg i₁ k) (Finset.mem_univ k₁))).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg i k)
        (Finset.mem_univ i₁))) (one_div_nonneg.mpr hn_pos.le)).trans_eq'
      (by dsimp only [C_lhs]; ring)
  have hW_sb_ub :
      seqEmpRiskW ℓ h Y X Z (R • W_sb) - L_star ≤ (C_rhs / 2) * Real.exp (-(R * Ξ)) := by
    have hterm_ub : ∀ (i : Fin n) (k : Fin K), ℓ (tokenScoreGen (h k) (Y i k)
        (attnOutput (X i) (R • W_sb) (Z i k))) - ℓ (tokenScoreGen (h k) (Y i k) (X i (α i k))) ≤
        c_up * B * (T : ℝ) * Real.exp (-(R * Ξ)) := fun i k ↦ by
      have hmargin : ∀ t : Fin T, t ≠ α i k →
          R * Ξ ≤ attnLogits (X i) (R • W_sb) (Z i k) (α i k) -
            attnLogits (X i) (R • W_sb) (Z i k) t := fun t ht ↦ by
        rw [attnLogits_apply, attnLogits_apply, ← sub_dotProduct,
          show (X i (α i k) - X i t) ⬝ᵥ ((R • W_sb) *ᵥ Z i k) =
            (R * Ξ) * ((X i (α i k) - X i t) ⬝ᵥ (W_mm *ᵥ Z i k)) by
            dsimp only [W_sb]; rw [smul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]]
        linarith [mul_le_mul_of_nonneg_left (hsvm.2.1 i k t ht) (mul_pos hR_pos hΞ_pos).le]
      exact ((le_abs_self _).trans (hderiv_hi _ (hscore_W_mem (R • W_sb) i k) _
        (hscore_α_mem i k))).trans (((mul_le_mul_of_nonneg_left
          ((hB_lip (R • W_sb) (Z i k) i k).trans (mul_le_mul_of_nonneg_left
            (one_sub_softmaxVec_le_card_mul_exp (attnLogits (X i) (R • W_sb) (Z i k)) (α i k)
              hmargin) hB_pos.le)) hc_up_pos.le)).trans_eq (by ring))
    rw [hrisk_diff (R • W_sb)]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦
      (Finset.sum_le_sum fun k _ ↦ hterm_ub i k).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
      (one_div_nonneg.mpr hn_pos.le)).trans_eq (by dsimp only [C_rhs]; field_simp [hn_pos.ne'])
  have hmin_risk := hpath.2.2 (R • W_sb)
    (hC_feas R ((le_max_left _ _).trans ((le_max_left _ _).trans hR)))
    (by rw [hφ_smul, abs_of_pos hR_pos, hW_sb_phi, mul_one])
  exact exp_sub_max_contradiction hC_lhs_pos hC_rhs_pos hR_pos hΞ_pos hc_min_pos
    (min_le_left 1 ν) (min_le_right 1 ν) ((le_max_right _ _).trans hR)
    (by linarith only [hW_R_lb, hW_sb_ub, hmin_risk])

private lemma local_cone_score_bound {n T K d m : ℕ} (hT : 1 < T)
    {h : Fin K → (Fin d → ℝ) → ℝ} {Y : Fin n → Fin K → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {Z : Fin n → Matrix (Fin K) (Fin d) ℝ}
    {α : Fin n → Fin K → Fin T} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {B c_α c₁ ε R₀ : ℝ}
    (hB_pos : 0 < B) (hc_α_pos : 0 < c_α) (hε_pos : 0 < ε) (hc₁_pos : 0 < c₁)
    (hc₁ : ∀ W : Matrix (Fin d) (Fin d) ℝ, c₁ * φ W ≤ ‖W‖)
    (hR₀ : (1 + Real.log (1 + (T : ℝ) + 4 * B * (T : ℝ) / c_α)) / (ε * c₁) ≤ R₀)
    (hscore_PQ : ∀ (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin n) (k : Fin K),
      tokenScoreGen (h k) (Y i k) (attnOutput (X i) W z) ≤
        tokenScoreGen (h k) (Y i k) (X i (α i k)) -
          c_α * ∑ t ∈ lowScoreTokens (h k) (Y i k) (X i) (α i k), attnProbs (X i) W z t +
          B * ∑ τ ∈ highScoreTokens (h k) (Y i k) (X i) (α i k), attnProbs (X i) W z τ)
    {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W ∈ seqSeparatingCone m h Y X Z α ε ∩ {W | R₀ ≤ φ W}) (i : Fin n) (k : Fin K) :
    tokenScoreGen (h k) (Y i k) (attnOutput (X i) W (Z i k)) ≤
      tokenScoreGen (h k) (Y i k) (X i (α i k)) -
        (c_α / 4) * (1 - attnProbs (X i) W (Z i k) (α i k)) := by
  obtain ⟨hW_cone, hW_ge_R₀⟩ := hW; change R₀ ≤ φ W at hW_ge_R₀
  let low := lowScoreTokens (h k) (Y i k) (X i) (α i k)
  let high := highScoreTokens (h k) (Y i k) (X i) (α i k)
  let P : ℝ := ∑ t ∈ low, attnProbs (X i) W (Z i k) t
  let Q : ℝ := ∑ τ ∈ high, attnProbs (X i) W (Z i k) τ
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ attnProbs_nonneg _ _ _ _
  have hPQ_sum : P + Q = 1 - attnProbs (X i) W (Z i k) (α i k) := by
    have h1 := lowHigh_partition_sum (h k) (Y i k) (X i) (α i k) (attnProbs (X i) W (Z i k))
    rw [sum_attnProbs (X i) W (Z i k) (lt_trans zero_lt_one hT)] at h1; linarith
  let ε_φ : ℝ := ε * c₁; have hε_φ_pos : 0 < ε_φ := mul_pos hε_pos hc₁_pos
  let M_R : ℝ := 1 + (T : ℝ) + 4 * B * (T : ℝ) / c_α; have hM_R_pos : 0 < M_R := by positivity
  have hexp_le_inv : Real.exp (-(ε_φ * φ W)) ≤ M_R⁻¹ := by
    have h1 : Real.log M_R ≤ ε_φ * φ W := by
      have hmul := mul_le_mul_of_nonneg_left (hR₀.trans hW_ge_R₀) hε_φ_pos.le
      rw [mul_div_cancel₀ _ hε_φ_pos.ne'] at hmul; linarith
    rw [Real.exp_neg]
    exact inv_anti₀ hM_R_pos ((Real.exp_log hM_R_pos).symm.trans_le (Real.exp_le_exp.mpr h1))
  have hQ_tail : Q ≤ (T : ℝ) * Real.exp (-(ε_φ * φ W)) * P := by
    by_cases hhigh : high.Nonempty
    · obtain ⟨t₀, ht₀_low, ht₀_sep⟩ :=
        ((mem_seqSeparatingCone_iff h Y X Z α W ε).mp hW_cone).2 i k hhigh
      have hΔ : ∀ τ ∈ high,
          attnLogits (X i) W (Z i k) τ ≤ attnLogits (X i) W (Z i k) t₀ - ε_φ * φ W := fun τ hτ ↦ by
        have h1 := ht₀_sep τ hτ
        have h2 : ε_φ * φ W ≤ ε * ‖W‖ := by
          dsimp only [ε_φ]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc₁ W) hε_pos.le
        simp only [attnLogits_apply]; rw [sub_dotProduct] at h1; linarith
      exact (sum_softmaxVec_le_card_mul_exp_mul_sum (attnLogits (X i) W (Z i k))
        low high ht₀_low hΔ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (high.card_le_univ).trans_eq (Fintype.card_fin T))
        (Real.exp_nonneg _)) hP_nonneg)
    · rw [Finset.not_nonempty_iff_eq_empty] at hhigh; rw [show Q = 0 by simp [Q, hhigh]]; positivity
  have hQ_le_P : Q ≤ P := hQ_tail.trans ((mul_le_mul_of_nonneg_right ((mul_le_mul
    (by dsimp only [M_R]; linarith [show (0 : ℝ) ≤ 4 * B * (T : ℝ) / c_α by positivity])
    hexp_le_inv (Real.exp_nonneg _) hM_R_pos.le).trans_eq (mul_inv_cancel₀ hM_R_pos.ne'))
    hP_nonneg).trans_eq (one_mul P))
  have hBQ : B * Q ≤ (c_α / 4) * P := by
    have hBT_le : B * (T : ℝ) ≤ (c_α / 4) * M_R := by
      have h1 : 4 * B * (T : ℝ) / c_α ≤ M_R := by
        dsimp only [M_R]; linarith [show (0 : ℝ) ≤ 1 + (T : ℝ) by positivity]
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c_α / 4),
        show (c_α / 4) * (4 * B * (T : ℝ) / c_α) = B * (T : ℝ) by field_simp [hc_α_pos.ne']]
    have hBT_exp : B * (T : ℝ) * Real.exp (-(ε_φ * φ W)) ≤ c_α / 4 := by
      calc B * (T : ℝ) * Real.exp (-(ε_φ * φ W))
          ≤ ((c_α / 4) * M_R) * M_R⁻¹ :=
            mul_le_mul hBT_le hexp_le_inv (Real.exp_nonneg _) (by positivity)
        _ = (c_α / 4) * (M_R * M_R⁻¹) := by ring
        _ = c_α / 4 := by rw [mul_inv_cancel₀ hM_R_pos.ne', mul_one]
    exact (mul_le_mul_of_nonneg_left hQ_tail hB_pos.le).trans
      ((by ring : B * ((T : ℝ) * Real.exp (-(ε_φ * φ W)) * P) =
        (B * (T : ℝ) * Real.exp (-(ε_φ * φ W))) * P).le.trans
        (mul_le_mul_of_nonneg_right hBT_exp hP_nonneg))
  have hscore1 : tokenScoreGen (h k) (Y i k) (attnOutput (X i) W (Z i k)) ≤
      tokenScoreGen (h k) (Y i k) (X i (α i k)) - c_α * P + B * Q := hscore_PQ W (Z i k) i k
  have hcP : 0 ≤ c_α * P := mul_nonneg hc_α_pos.le hP_nonneg
  have hcQ : (c_α / 4) * Q ≤ (c_α / 4) * P := mul_le_mul_of_nonneg_left hQ_le_P (by positivity)
  have hquarter : (c_α / 4) * (P + Q) ≤ c_α * P - (c_α / 4) * P := by rw [mul_add]; linarith
  rw [← hPQ_sum]; linarith

/-- **Local Regularization Path Convergence**: under local token optimality
`IsSeqLocallyOptimalIndices` and support-neighbor non-vacuity `HasNonemptySeqNeighborsWhenHigh`,
for every sufficiently small `ε > 0` and sufficiently large `R₀ > 0`, any minimizer `W_R` of the
conic regularization path over `seqSeparatingCone m h Y X Z α ε ∩ {W | R₀ ≤ φ W}` converges
directionally (normalized by `R * Ξ` where `Ξ = 1 / φ W_mm`) to the `(S◇-SVM)` optimal set
`{W₀ | IsSeqAttSVM φ m X Z α W₀}` as `R → +∞`. -/
theorem local_reg_path_seq {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X α) {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsSeqLocallyOptimalIndices φ m h Y X Z α W_mm)
    (hne : HasNonemptySeqNeighborsWhenHigh h Y X Z α W_mm) :
    let Ξ := 1 / φ W_mm
    let W_svm := {W₀ | IsSeqAttSVM φ m X Z α W₀}
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ R₀_min > 0, ∀ R₀ ≥ R₀_min, ∀ δ > 0,
      ∀ᶠ R in Filter.atTop, ∀ W_R,
        IsConicSeqRegPath φ (seqSeparatingCone m h Y X Z α ε ∩ {W | R₀ ≤ φ W})
          ℓ h Y X Z R W_R →
        ∃ W₀ ∈ W_svm, ‖(R * Ξ)⁻¹ • W_R - W₀‖ < δ := by
  intro Ξ W_svm
  have hW_mm_pos := pos_phi_of_isSeqAttSVM hn hK hT hφ_nonneg hφ_zero hloc.1
  obtain ⟨C_ub, hC_ub_pos, hC_ub⟩ := norm_props_apply_le_mul_norm hφ_nonneg hφ_smul hφ_add
  let c₁ : ℝ := 1 / C_ub; have hc₁_pos : 0 < c₁ := one_div_pos.mpr hC_ub_pos
  have hc₁ : ∀ W : Matrix (Fin d) (Fin d) ℝ, c₁ * φ W ≤ ‖W‖ := fun W ↦ by
    dsimp only [c₁]; rw [one_div_mul_eq_div, div_le_iff₀ hC_ub_pos, mul_comm]; exact hC_ub W
  obtain ⟨B, c_α, hB_pos, hc_α_pos, hscore_PQ, hB_lip⟩ :=
    score_bounds_of_headPreservesTopScore hh hT
  obtain ⟨ε₀, hε₀_pos, hcone_mm⟩ := mem_seqSeparatingCone_of_locallyOptimal hloc hne
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_le ↦ ?_⟩
  let M_R : ℝ := 1 + (T : ℝ) + 4 * B * (T : ℝ) / c_α
  have hM_R_ge_one : 1 ≤ M_R := by
    dsimp only [M_R]; linarith [show (0 : ℝ) ≤ (T : ℝ) + 4 * B * (T : ℝ) / c_α by positivity]
  let R₀_min : ℝ := (1 + Real.log M_R) / (ε * c₁)
  have hR₀_min_pos : 0 < R₀_min := by
    have := Real.log_nonneg hM_R_ge_one; dsimp only [R₀_min]; positivity
  refine ⟨R₀_min, hR₀_min_pos, fun R₀ hR₀ ↦ ?_⟩
  have hW_sb_cone : ∀ R ≥ R₀, R • ((1 / φ W_mm) • W_mm) ∈
      seqSeparatingCone m h Y X Z α ε ∩ {W | R₀ ≤ φ W} := fun R hR ↦ by
    have hsc_pos : 0 < R * (1 / φ W_mm) :=
      mul_pos (lt_of_lt_of_le (lt_of_lt_of_le hR₀_min_pos hR₀) hR) (one_div_pos.mpr hW_mm_pos)
    obtain ⟨hrank_mm, hsep_mm⟩ :=
      (mem_seqSeparatingCone_iff h Y X Z α W_mm ε).mp (hcone_mm ε hε_le)
    rw [smul_smul]; refine ⟨(mem_seqSeparatingCone_iff h Y X Z α _ ε).mpr
      ⟨(rank_smul_le _ W_mm).trans hrank_mm, fun i k hhigh ↦ ?_⟩, ?_⟩
    · obtain ⟨t, ht_low, ht_sep⟩ := hsep_mm i k hhigh
      refine ⟨t, ht_low, fun τ hτ ↦ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hsc_pos.le, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ht_sep τ hτ) hsc_pos.le
    · change R₀ ≤ φ ((R * (1 / φ W_mm)) • W_mm)
      rw [hφ_smul, abs_of_pos hsc_pos, mul_assoc, one_div_mul_cancel hW_mm_pos.ne', mul_one]
      exact hR
  exact reg_path_seq_core hn hK hT hℓ hφ_nonneg hφ_zero hφ_smul hφ_add hloc.1
    (seqSeparatingCone m h Y X Z α ε ∩ {W | R₀ ≤ φ W}) R₀ (fun _ hW ↦ hW.1.1) hW_sb_cone
    hB_pos hc_α_pos hB_lip (fun W hW i k ↦
      local_cone_score_bound hT hB_pos hc_α_pos hε_pos hc₁_pos hc₁ hR₀ hscore_PQ hW i k)

/-- **Global / Unique-Optimal Regularization Path Convergence**: when every `(i, k)` has a
uniquely optimal token `opt i k` and `W_mm` solves `(S◇-SVM)` for `opt`, any minimizer `W_R` of the
unconstrained-cone rank-`≤ m` regularization path converges directionally (normalized by `R * Ξ`
where `Ξ = 1 / φ W_mm`) to `{W₀ | IsSeqAttSVM φ m X Z opt W₀}` as `R → +∞`. -/
theorem local_reg_path_seq_global {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt) {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsSeqAttSVM φ m X Z opt W_mm) :
    let Ξ := 1 / φ W_mm
    let W_svm := {W₀ | IsSeqAttSVM φ m X Z opt W₀}
    ∀ δ > 0, ∀ᶠ R in Filter.atTop, ∀ W_R,
      IsConicSeqRegPath φ {W | W.rank ≤ m} ℓ h Y X Z R W_R →
      ∃ W₀ ∈ W_svm, ‖(R * Ξ)⁻¹ • W_R - W₀‖ < δ := by
  intro Ξ W_svm
  obtain ⟨B, c_α, hB_pos, hc_α_pos, hscore_PQ, hB_lip⟩ :=
    score_bounds_of_headPreservesTopScore hh hT
  refine reg_path_seq_core hn hK hT hℓ hφ_nonneg hφ_zero hφ_smul hφ_add hsvm
    {W | W.rank ≤ m} 1 (fun _ hW ↦ hW)
    (fun R _ ↦ (rank_smul_le R ((1 / φ W_mm) • W_mm)).trans
      ((rank_smul_le (1 / φ W_mm) W_mm).trans hsvm.1))
    hB_pos hc_α_pos hB_lip fun W _ i k ↦ ?_
  have hhigh_empty := highScoreTokens_eq_empty_of_isUniqueOptimalToken (hopt i k)
  have hpart := lowHigh_partition_sum (h k) (Y i k) (X i) (opt i k) (attnProbs (X i) W (Z i k))
  rw [sum_attnProbs (X i) W (Z i k) (lt_trans zero_lt_one hT), hhigh_empty,
    Finset.sum_empty, add_zero] at hpart
  have h1 := hscore_PQ W (Z i k) i k
  rw [hhigh_empty, Finset.sum_empty, mul_zero, add_zero, eq_sub_of_add_eq' hpart.symm] at h1
  exact h1.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith only [hc_α_pos])
    (sub_nonneg.mpr (attnProbs_le_one (X i) W (Z i k) (opt i k)))) _)

/-- If `W_svm` is nonempty and `f R` enters every `δ`-neighborhood of `W_svm` for sufficiently
large `R`, then `Metric.infDist (f R) W_svm → 0` as `R → +∞`. -/
theorem tendsto_infDist_of_forall_near {E : Type*} [PseudoMetricSpace E]
    {W_svm : Set E} (hne : W_svm.Nonempty) {f : ℝ → E}
    (hnear : ∀ δ > 0, ∀ᶠ R in Filter.atTop, ∃ W₀ ∈ W_svm, dist (f R) W₀ < δ) :
    Filter.Tendsto (fun R : ℝ ↦ Metric.infDist (f R) W_svm) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hnear ε hε] with R hR
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, Metric.infDist_lt_iff hne]

/-- **Global Convergence of Conic Regularization Path**: under unique optimal tokens `opt` and
`(S◇-SVM)` feasibility `∃ W, W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W`, any path `W_bar` on
`IsConicSeqRegPath φ {W | W.rank ≤ m}` converges in `Metric.infDist` after `R⁻¹` scaling to the
unit-`φ`-norm `(S◇-SVM)` optimal set
`(fun W₀ ↦ (φ W₀)⁻¹ • W₀) '' {W₀ | IsSeqAttSVM φ m X Z opt W₀}`. -/
theorem cor_gm {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt) {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop, IsConicSeqRegPath φ {W | W.rank ≤ m} ℓ h Y X Z R (W_bar R)) :
    Filter.Tendsto
      (fun R : ℝ ↦ Metric.infDist (R⁻¹ • W_bar R)
        ((fun W₀ ↦ (φ W₀)⁻¹ • W₀) '' {W₀ | IsSeqAttSVM φ m X Z opt W₀}))
      Filter.atTop (nhds 0) := by
  obtain ⟨W_mm, hsvm⟩ := exists_isSeqAttSVM_of_feasible hφ_nonneg hφ_zero hφ_smul hφ_add hfeas
  have hW_mm_pos := pos_phi_of_isSeqAttSVM hn hK hT hφ_nonneg hφ_zero hsvm
  let Ξ : ℝ := 1 / φ W_mm; have hΞ_pos : 0 < Ξ := one_div_pos.mpr hW_mm_pos
  refine tendsto_infDist_of_forall_near (W_svm := (fun W₀ ↦ (φ W₀)⁻¹ • W₀) '' _)
    ⟨(φ W_mm)⁻¹ • W_mm, W_mm, hsvm, rfl⟩ fun δ hδ ↦ ?_
  have hconv := local_reg_path_seq_global hn hK hT hℓ hh hφ_nonneg hφ_zero hφ_smul hφ_add
    hopt hsvm (δ / Ξ) (div_pos hδ hΞ_pos)
  filter_upwards [hpath, hconv, Filter.eventually_gt_atTop (0 : ℝ)] with R hR_path hR_near hR_pos
  obtain ⟨W₀, hW₀_svm, hW₀_dist⟩ := hR_near (W_bar R) hR_path
  have hphi_eq : φ W₀ = φ W_mm :=
    le_antisymm (hW₀_svm.2.2 W_mm hsvm.1 hsvm.2.1) (hsvm.2.2 W₀ hW₀_svm.1 hW₀_svm.2.1)
  refine ⟨(φ W₀)⁻¹ • W₀, ⟨W₀, hW₀_svm, rfl⟩, ?_⟩
  rw [dist_eq_norm, show R⁻¹ • W_bar R - (φ W₀)⁻¹ • W₀ = Ξ • ((R * Ξ)⁻¹ • W_bar R - W₀) by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hphi_eq, Ξ]
    field_simp [hR_pos.ne', hW_mm_pos.ne'], norm_smul, Real.norm_of_nonneg hΞ_pos.le]
  exact (mul_lt_mul_of_pos_left hW₀_dist hΞ_pos).trans_eq (mul_div_cancel₀ δ hΞ_pos.ne')

private lemma isSeqAttSVM_frobenius_unique_of_le {n T K d m : ℕ} (hm : d ≤ m)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {Z : Fin n → Matrix (Fin K) (Fin d) ℝ}
    {opt : Fin n → Fin K → Fin T} {W₁ W₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W₁)
    (h₂ : IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W₂) : W₁ = W₂ := by
  have hC_eq : {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ m} = Set.univ := by
    ext W; simp [W.rank_le_width.trans hm]
  have h₁' := (isSeqAttSVM_iff_isHardMarginOptimal (fun A ↦ ‖A‖) X Z opt W₁).mp h₁
  have h₂' := (isSeqAttSVM_iff_isHardMarginOptimal (fun A ↦ ‖A‖) X Z opt W₂).mp h₂
  rw [hC_eq] at h₁' h₂'
  exact Optimization.unique_isHardMarginOptimal_norm (fun _ _ _ _ _ _ _ _ _ ↦ trivial) h₁' h₂'

/-- **Frobenius-norm sequential regularization path convergence**: when `W_mm` is the unique
Frobenius-norm `(S◇-SVM)` solution, `R⁻¹ • W_bar R` converges to `‖W_mm‖⁻¹ • W_mm`. -/
theorem cor_global_reg_path_frobenius {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W_mm)
    (huniq : ∀ W', IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W' → W' = W_mm)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop,
      IsConicSeqRegPath (fun A ↦ ‖A‖) {W | W.rank ≤ m} ℓ h Y X Z R (W_bar R)) :
    Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_bar R) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  have hgm := cor_gm hn hK hT hℓ hh (fun _ ↦ norm_nonneg _)
    (fun _ h0 ↦ norm_eq_zero.mp h0) (fun c W ↦ by rw [norm_smul, Real.norm_eq_abs])
    (fun _ _ ↦ norm_add_le _ _) hopt ⟨W_mm, hW_mm.1, hW_mm.2.1⟩ hpath
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.mp hgm) δ hδ] with R hR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg,
    Metric.infDist_lt_iff (s := (fun W₀ ↦ ‖W₀‖⁻¹ • W₀) '' _)
      ⟨‖W_mm‖⁻¹ • W_mm, W_mm, hW_mm, rfl⟩] at hR
  obtain ⟨A, ⟨W₀, hW₀, rfl⟩, hA_dist⟩ := hR
  rwa [huniq W₀ hW₀] at hA_dist

/-- When `d ≤ m`, uniqueness of the Frobenius-norm `(S◇-SVM)` solution is automatic by convexity. -/
theorem cor_global_reg_path_frobenius_of_le {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    (hm : d ≤ m) {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W_mm)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop,
      IsConicSeqRegPath (fun A ↦ ‖A‖) {W | W.rank ≤ m} ℓ h Y X Z R (W_bar R)) :
    Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_bar R) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) :=
  cor_global_reg_path_frobenius hn hK hT hℓ hh hopt hW_mm
    (fun _ hW' ↦ isSeqAttSVM_frobenius_unique_of_le hm hW' hW_mm) hpath

/-- **Nuclear-norm factorized sequential regularization path convergence**: under unique optimal
tokens `opt` and rank-`≤ m` separability feasibility, `R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ)` converges in
`Metric.infDist` to `(fun W ↦ C_star⁻¹ • W) '' {W | IsSeqAttSVM Matrix.nuclearNorm m X Z opt W}`
where `C_star` is the optimal nuclear-norm objective value. -/
theorem cor_global_reg_path_nuclear {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W)
    {K_bar Q_bar : ℝ → Matrix (Fin d) (Fin m) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop,
      ‖K_bar R‖ ^ 2 + ‖Q_bar R‖ ^ 2 ≤ 2 * R ∧
        ∀ K Q : Matrix (Fin d) (Fin m) ℝ, ‖K‖ ^ 2 + ‖Q‖ ^ 2 ≤ 2 * R →
          seqEmpRiskKQ ℓ h Y X Z (K_bar R) (Q_bar R) ≤ seqEmpRiskKQ ℓ h Y X Z K Q) :
    let C_star := sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W})
    Filter.Tendsto
      (fun R : ℝ ↦ Metric.infDist (R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ))
        ((fun W ↦ C_star⁻¹ • W) '' {W | IsSeqAttSVM Matrix.nuclearNorm m X Z opt W}))
      Filter.atTop (nhds 0) := by
  intro C_star
  have hgm := cor_gm hn hK hT hℓ hh (fun W ↦ Matrix.nuclearNorm_nonneg W)
    (fun W h0 ↦ Matrix.nuclearNorm_eq_zero_iff.mp h0) (fun c W ↦ Matrix.nuclearNorm_smul c W)
    (fun W₁ W₂ ↦ Matrix.nuclearNorm_add_le W₁ W₂) hopt hfeas
    (hpath.mono fun R hR ↦
      (isConicSeqRegPath_nuclearNorm_iff_kq ℓ h Y X Z R ((K_bar R) * (Q_bar R)ᵀ)).mpr
        ⟨K_bar R, Q_bar R, (rfl : (K_bar R) * (Q_bar R)ᵀ = (K_bar R) * (Q_bar R)ᵀ), hR.1, hR.2⟩)
  rwa [show ((fun W₀ : Matrix (Fin d) (Fin d) ℝ ↦ (Matrix.nuclearNorm W₀)⁻¹ • W₀) ''
      {W₀ | IsSeqAttSVM Matrix.nuclearNorm m X Z opt W₀}) =
    ((fun W ↦ C_star⁻¹ • W) '' {W | IsSeqAttSVM Matrix.nuclearNorm m X Z opt W}) by
    ext A; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine exists_congr fun W ↦ and_congr_right fun hW ↦ ?_
    have hleast :
        IsLeast (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W})
          (Matrix.nuclearNorm W) :=
      ⟨⟨W, ⟨hW.1, hW.2.1⟩, rfl⟩, by rintro _ ⟨W', hW', rfl⟩; exact hW.2.2 W' hW'.1 hW'.2⟩
    dsimp only [C_star]; rw [hleast.csInf_eq]] at hgm

/-- **Sequential Global Regularization Path Convergence**: combines Frobenius-norm convergence for
`W_bar` and nuclear-norm directional convergence for `(K_bar R) * (Q_bar R)ᵀ`. -/
theorem cor_global_reg_path {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W_mm)
    (huniq : ∀ W', IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W' → W' = W_mm)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {K_bar Q_bar : ℝ → Matrix (Fin d) (Fin m) ℝ}
    (hpathW : ∀ᶠ R in Filter.atTop,
      IsConicSeqRegPath (fun A ↦ ‖A‖) {W | W.rank ≤ m} ℓ h Y X Z R (W_bar R))
    (hpathKQ : ∀ᶠ R in Filter.atTop,
      ‖K_bar R‖ ^ 2 + ‖Q_bar R‖ ^ 2 ≤ 2 * R ∧
        ∀ K Q : Matrix (Fin d) (Fin m) ℝ, ‖K‖ ^ 2 + ‖Q‖ ^ 2 ≤ 2 * R →
          seqEmpRiskKQ ℓ h Y X Z (K_bar R) (Q_bar R) ≤ seqEmpRiskKQ ℓ h Y X Z K Q) :
    let C_star := sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W})
    Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_bar R) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) ∧
      Filter.Tendsto
        (fun R : ℝ ↦ Metric.infDist (R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ))
          ((fun W ↦ C_star⁻¹ • W) '' {W | IsSeqAttSVM Matrix.nuclearNorm m X Z opt W}))
        Filter.atTop (nhds 0) :=
  ⟨cor_global_reg_path_frobenius hn hK hT hℓ hh hopt hW_mm huniq hpathW,
    cor_global_reg_path_nuclear hn hK hT hℓ hh hopt ⟨W_mm, hW_mm.1, hW_mm.2.1⟩ hpathKQ⟩

/-- **Unconditional Sequential Global Regularization Path Convergence (`d ≤ m`)**: when `d ≤ m`,
uniqueness of the Frobenius-norm `(S◇-SVM)` solution is automatic by convexity, so no extra
uniqueness hypothesis is needed. -/
theorem cor_global_reg_path_of_le {n T K d m : ℕ} (hn : 0 < n) (hK : 0 < K) (hT : 1 < T)
    (hm : d ≤ m) {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {opt : Fin n → Fin K → Fin T}
    (hh : HeadPreservesTopScore h Y X opt)
    (hopt : ∀ (i : Fin n) (k : Fin K),
      IsUniqueOptimalToken (fun t ↦ tokenScoreGen (h k) (Y i k) (X i t)) (opt i k))
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : IsSeqAttSVM (fun A ↦ ‖A‖) m X Z opt W_mm)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {K_bar Q_bar : ℝ → Matrix (Fin d) (Fin m) ℝ}
    (hpathW : ∀ᶠ R in Filter.atTop,
      IsConicSeqRegPath (fun A ↦ ‖A‖) {W | W.rank ≤ m} ℓ h Y X Z R (W_bar R))
    (hpathKQ : ∀ᶠ R in Filter.atTop,
      ‖K_bar R‖ ^ 2 + ‖Q_bar R‖ ^ 2 ≤ 2 * R ∧
        ∀ K Q : Matrix (Fin d) (Fin m) ℝ, ‖K‖ ^ 2 + ‖Q‖ ^ 2 ≤ 2 * R →
          seqEmpRiskKQ ℓ h Y X Z (K_bar R) (Q_bar R) ≤ seqEmpRiskKQ ℓ h Y X Z K Q) :
    let C_star := sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeqSeparatesTokens X Z opt W})
    Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_bar R) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) ∧
      Filter.Tendsto
        (fun R : ℝ ↦ Metric.infDist (R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ))
          ((fun W ↦ C_star⁻¹ • W) '' {W | IsSeqAttSVM Matrix.nuclearNorm m X Z opt W}))
        Filter.atTop (nhds 0) :=
  cor_global_reg_path hn hK hT hℓ hh hopt hW_mm
    (fun _ hW' ↦ isSeqAttSVM_frobenius_unique_of_le hm hW' hW_mm) hpathW hpathKQ

/-- **Single-Output Local Regularization Path Convergence**: specialization of sequential local
regularization path convergence to `K = 1` with linear prediction head `linearHead v`. -/
theorem local_reg_path_single {n T d m : ℕ} (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsNormRankSVM φ m X z α W_mm)
    (hloc : ∀ (i : Fin n) (t : Fin T), t ∈ neighborTokens X z α W_mm i →
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (α i)))
    (hne : HasNonemptyNeighborsWhenHigh v Y X z α W_mm) :
    let Ξ := 1 / φ W_mm
    let W_svm := {W₀ | IsNormRankSVM φ m X z α W₀}
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ R₀_min > 0, ∀ R₀ ≥ R₀_min, ∀ δ > 0,
      ∀ᶠ R in Filter.atTop, ∀ W_R,
        (W_R ∈ separatingCone m (linearHead v) Y X z α ε ∩ {W | R₀ ≤ φ W} ∧ φ W_R ≤ R ∧
          ∀ W ∈ separatingCone m (linearHead v) Y X z α ε ∩ {W | R₀ ≤ φ W}, φ W ≤ R →
            empRiskW ℓ v Y X z W_R ≤ empRiskW ℓ v Y X z W) →
        ∃ W₀ ∈ W_svm, ‖(R * Ξ)⁻¹ • W_R - W₀‖ < δ := by
  intro Ξ W_svm
  obtain ⟨ε₀, hε₀, hmain⟩ := local_reg_path_seq hn zero_lt_one hT hℓ
    (linearHead_const_preservesTopScore v (fun i _ ↦ Y i) X (fun i _ ↦ α i))
    hφ_nonneg hφ_zero hφ_smul hφ_add
    (single_isSeqLocallyOptimal hsvm hloc) (single_hasNonemptySeqNeighbors hne)
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_le ↦ ?_⟩
  obtain ⟨R₀_min, hR₀_min, hR₀_all⟩ := hmain ε hε_pos hε_le
  refine ⟨R₀_min, hR₀_min, fun R₀ hR₀ δ hδ ↦ ?_⟩
  filter_upwards [hR₀_all R₀ hR₀ δ hδ] with R hR W_R hpath
  obtain ⟨W₀, hW₀_seq, hW₀_dist⟩ := hR W_R (by
    rw [seqSeparatingCone_single]; refine ⟨hpath.1, hpath.2.1, fun W hW hW_le ↦ ?_⟩
    rw [seqEmpRiskW_single, seqEmpRiskW_single]; exact hpath.2.2 W hW hW_le)
  exact ⟨W₀, (single_isSeqAttSVM_iff φ X z α W₀).mp hW₀_seq, hW₀_dist⟩

/-- **Global Regularization Path Convergence (`W`-Parameterization)**: under unique optimal tokens
`opt` and `(Att-SVM)` solution `W_mm`, the Frobenius-norm regularization path `W_bar` satisfies
`R⁻¹ • W_bar R → ‖W_mm‖⁻¹ • W_mm` as `R → +∞`. -/
theorem thm_global_reg_path_W {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hW_mm : IsAttSVM X z opt W_mm)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop, IsRegPathW ℓ v Y X z R (W_bar R)) :
    Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_bar R) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) :=
  cor_global_reg_path_frobenius_of_le hn zero_lt_one hT le_rfl hℓ
    (linearHead_const_preservesTopScore v (fun i _ ↦ Y i) X (fun i _ ↦ opt i))
    (fun i _ ↦ hopt i) ((single_isSeqAttSVM_iff (fun A ↦ ‖A‖) X z opt W_mm).mpr
      ⟨W_mm.rank_le_width, hW_mm.1, fun W' _ hW' ↦ hW_mm.2 W' hW'⟩)
    (hpath.mono fun R ⟨hnorm, hmin⟩ ↦ ⟨(W_bar R).rank_le_width, hnorm, fun W _ hW_norm ↦ by
      rw [seqEmpRiskW_single, seqEmpRiskW_single]; exact hmin W hW_norm⟩)

/-- Existential form of `thm_global_reg_path_W` assuming only `(Att-SVM)` feasibility. -/
theorem thm_global_reg_path_W_of_feasible {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z opt W)
    {W_bar : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop, IsRegPathW ℓ v Y X z R (W_bar R)) :
    ∃ W_mm, IsAttSVM X z opt W_mm ∧
      Filter.Tendsto (fun R : ℝ ↦ R⁻¹ • W_bar R) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  obtain ⟨W_mm, hW_mm⟩ := exists_isAttSVM_of_feasible hfeas
  exact ⟨W_mm, hW_mm, thm_global_reg_path_W hn hT hℓ hopt hW_mm hpath⟩

/-- **Global Regularization Path Convergence (`(K, Q)`-Parameterization)**: under unique optimal
tokens `opt` and rank-`≤ m` separability feasibility, `R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ)` converges in
`Metric.infDist` to `(fun W ↦ C_star⁻¹ • W) '' {W | IsAttSVMStar m X z opt W}` where `C_star` is
the optimal `(Att-SVM_*)` nuclear norm. -/
theorem thm_global_reg_path_KQ {n T d m : ℕ} (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, W.rank ≤ m ∧ SeparatesTokens X z opt W)
    {K_bar Q_bar : ℝ → Matrix (Fin d) (Fin m) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop, IsRegPathKQ ℓ v Y X z R (K_bar R) (Q_bar R)) :
    let C_star := sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeparatesTokens X z opt W})
    Filter.Tendsto
      (fun R : ℝ ↦ Metric.infDist (R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ))
        ((fun W ↦ C_star⁻¹ • W) '' {W | IsAttSVMStar m X z opt W}))
      Filter.atTop (nhds 0) := by
  intro C_star
  obtain ⟨W_f, hrank_f, hsep_f⟩ := hfeas
  have hconv := cor_global_reg_path_nuclear hn zero_lt_one hT hℓ
    (linearHead_const_preservesTopScore v (fun i _ ↦ Y i) X (fun i _ ↦ opt i))
    (fun i _ ↦ hopt i) (Z := singleQueryMat z) ⟨W_f, hrank_f, fun i _ t ht ↦ hsep_f i t ht⟩
    (hpath.mono fun R hR ↦ ⟨hR.1, fun K Q hKQ ↦ by
      change seqEmpRiskW ℓ (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (singleQueryMat z)
          ((K_bar R) * (Q_bar R)ᵀ) ≤
        seqEmpRiskW ℓ (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (singleQueryMat z) (K * Qᵀ)
      rw [seqEmpRiskW_single, seqEmpRiskW_single]; exact hR.2 K Q hKQ⟩)
  dsimp only at hconv ⊢
  rw [show ((fun W : Matrix (Fin d) (Fin d) ℝ ↦
      (sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧
        SeqSeparatesTokens X (singleQueryMat z) (fun i _ ↦ opt i) W}))⁻¹ • W) ''
      {W | IsSeqAttSVM Matrix.nuclearNorm m X (singleQueryMat z) (fun i _ ↦ opt i) W}) =
    ((fun W ↦ (sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeparatesTokens X z opt W}))⁻¹ • W) ''
      {W | IsAttSVMStar m X z opt W}) by
    have hfeas_eq : {W : Matrix (Fin d) (Fin d) ℝ |
        W.rank ≤ m ∧ SeqSeparatesTokens X (singleQueryMat z) (fun i _ ↦ opt i) W} =
      {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ m ∧ SeparatesTokens X z opt W} := by
      ext W; simp only [Set.mem_ofPred_eq, seqSeparatesTokens_iff, separatesTokens_iff,
        Fin.forall_fin_one]
    rw [hfeas_eq]; ext A
    simp only [Set.mem_image, Set.mem_ofPred_eq, single_isSeqAttSVM_iff, isAttSVMStar_def,
      isNormRankSVM_iff]] at hconv
  exact hconv

/-- **Overparameterized / Low-Data `(K, Q)` Regularization Path Convergence**: when `min n d ≤ m`,
unconstrained `(Att-SVM)` feasibility automatically implies rank-`≤ m` separability feasibility
(via orthogonal row projection onto `span {z_i}`), yielding convergence of
`R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ)` to the unit-normalized `(Att-SVM_*)` solution set. -/
theorem thm_global_reg_path_KQ_of_min_le {n T d m : ℕ} (hn : 0 < n) (hT : 1 < T)
    (hmin : min n d ≤ m) {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ}
    {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z opt W)
    {K_bar Q_bar : ℝ → Matrix (Fin d) (Fin m) ℝ}
    (hpath : ∀ᶠ R in Filter.atTop, IsRegPathKQ ℓ v Y X z R (K_bar R) (Q_bar R)) :
    let C_star := sInf (Matrix.nuclearNorm '' {W | W.rank ≤ m ∧ SeparatesTokens X z opt W})
    Filter.Tendsto
      (fun R : ℝ ↦ Metric.infDist (R⁻¹ • ((K_bar R) * (Q_bar R)ᵀ))
        ((fun W ↦ C_star⁻¹ • W) '' {W | IsAttSVMStar m X z opt W}))
      Filter.atTop (nhds 0) := by
  refine thm_global_reg_path_KQ hn hT hℓ hopt ?_ hpath
  obtain ⟨W, hsep⟩ := hfeas
  rcases min_le_iff.mp hmin with hn_le | hd_le
  · let z_euc : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (z i)
    refine ⟨W * (Submodule.span ℝ (Set.range z_euc)).orthProjMatrix,
      (Matrix.rank_mul_orthProjMatrix_span_le_card W z_euc).trans
        (by simpa only [Fintype.card_fin] using hn_le),
      separatesTokens_mul_orthProjMatrix_span hsep⟩
  · exact ⟨W, W.rank_le_width.trans hd_le, hsep⟩

end RegPathConvergence

end Papers.arxiv_2308_16898

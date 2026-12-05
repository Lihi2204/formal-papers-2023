module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v1), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NuclearProjection
public import PaperLib.Optimization.Conic.HardMargin
public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.Separability

/-!
# Regularization Path Foundations, Burer–Monteiro Equivalence, and Separating Cones

Foundational lemmas for the local and global regularization path theory from Davoud Ataee
Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak, *"Transformers as Support Vector
Machines"* (`arXiv:2308.16898v1`): optimal-token risk lower bounds, Burer–Monteiro factorization
equivalence for regularization paths, separating cone characterizations of local token optimality,
and matrix-norm coercivity / hard-margin SVM attainment.

## Main declarations

- **Empirical risk lower bound and asymptotic attainment**: `empRiskW_gt_optRisk`,
  `empRiskW_gt_optRisk_of_strictAnti`, `tendsto_empRiskW_smul_atTop`.
- **Burer–Monteiro factorization equivalence for regularization paths**:
  `isConicSeqRegPath_nuclearNorm_iff_kq`, `isRegPathKQ_iff_isConicRegPath_nuclearNorm`,
  `isConicRegPath_nuclearNorm_single_iff_exists_isRegPathKQ`.
- **Separating cones and local token optimality**: `mem_seqSeparatingCone_of_locallyOptimal`,
  `notMem_seqSeparatingCone_of_not_locallyOptimal`, `mem_separatingCone_of_locallyOptimal`,
  `notMem_separatingCone_of_not_locallyOptimal`,
  `mem_separatingCone_of_normRankSVM_locallyOptimal`.
- **Matrix norm coercivity and hard-margin SVM attainment**: `norm_props_apply_le_mul_norm`,
  `continuous_of_norm_props`, `exists_pos_mul_norm_le_of_norm_props`,
  `SeqMarginIdx`, `seqMarginVec`, `isSeqAttSVM_iff_isHardMarginOptimal`,
  `exists_isSeqAttSVM_of_feasible`, `exists_isAttSVM_of_feasible`,
  `existsUnique_isAttSVM_of_feasible`.

## Source correspondence

- `sections/inductive_bias.tex` and `supp/app-sa-basics.tex`:
  - Lemma 2: `empRiskW_gt_optRisk`, `tendsto_empRiskW_smul_atTop`.
- `sections/local-reg-path.tex`:
  - Lemma 5: `mem_separatingCone_of_locallyOptimal`,
    `notMem_separatingCone_of_not_locallyOptimal`,
    `mem_separatingCone_of_normRankSVM_locallyOptimal`.
- `supp/reg_path.tex`:
  - Lemma 15: `isConicSeqRegPath_nuclearNorm_iff_kq`,
    `isRegPathKQ_iff_isConicRegPath_nuclearNorm`,
    `isConicRegPath_nuclearNorm_single_iff_exists_isRegPathKQ`.
- `supp/reg_path_analysis.tex`:
  - Lemma 16: `mem_seqSeparatingCone_of_locallyOptimal`,
    `notMem_seqSeparatingCone_of_not_locallyOptimal`.

## Formalization Notes

1. **Support-neighbor non-vacuity (`sections/sa-local-gd.tex`;
   `supp/reg_path.tex`)**: Lemma 5 and Lemma 16 include
   `HasNonemptyNeighborsWhenHigh` / `HasNonemptySeqNeighborsWhenHigh` so that support neighbors
   exist whenever higher-score tokens are present.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Softmax and Single-Output Embedding Helpers -/

section Helpers

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℝ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma softmaxVec_le_exp_sub {T : ℕ} (u : Fin T → ℝ) (t₀ t : Fin T) :
    softmaxVec u t ≤ Real.exp (u t - u t₀) := by
  rw [softmaxVec_apply]
  exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _)
    (Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (u j)) (Finset.mem_univ t₀))).trans_eq
    (Real.exp_sub _ _).symm


private lemma tendsto_attnProbs_of_separatesTokens {n T d : ℕ} (hT : 0 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z opt W) (i : Fin n) (t : Fin T) :
    Filter.Tendsto (fun R : ℝ ↦ attnProbs (X i) (R • W) (z i) t) Filter.atTop
      (nhds (if t = opt i then 1 else 0)) := by
  classical
  have hne : ∀ j : Fin T, j ≠ opt i →
      Filter.Tendsto (fun R : ℝ ↦ attnProbs (X i) (R • W) (z i) j) Filter.atTop (nhds 0) :=
    fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
      (Eventually.of_forall fun R ↦ attnProbs_nonneg (X i) (R • W) (z i) j)
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
          refine (softmaxVec_le_exp_sub (attnLogits (X i) (R • W) (z i)) (opt i) j).trans
            (Real.exp_le_exp.mpr ?_)
          simp only [attnLogits_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hm := hsep i j hj; rw [sub_dotProduct] at hm
          linarith [mul_le_mul_of_nonneg_left hm hR])
  by_cases ht : t = opt i
  · subst ht; simp only [↓reduceIte]
    rw [show (fun R : ℝ ↦ attnProbs (X i) (R • W) (z i) (opt i)) =
      fun R : ℝ ↦ 1 - ∑ j ∈ Finset.univ.erase (opt i), attnProbs (X i) (R • W) (z i) j by
      ext R; have h1 := sum_attnProbs (X i) (R • W) (z i) hT
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (opt i))] at h1; linarith]
    simpa only [Finset.sum_const_zero, sub_zero] using tendsto_const_nhds.sub
      (tendsto_sum_finset (Finset.univ.erase (opt i)) (a := fun _ ↦ (0 : ℝ))
        fun j hj ↦ hne j (Finset.ne_of_mem_erase hj))
  · simp only [ht, ↓reduceIte]; exact hne t ht


private lemma matrix_eq_sum_single {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    W = ∑ a : Fin d, ∑ b : Fin d, W a b • Matrix.single a b (1 : ℝ) := by
  classical
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i (fun a _ ha ↦ by
      rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, ha])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.sum_apply,
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [Matrix.single, hb])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [Matrix.single]


/-- Any nonnegative, positively homogeneous, subadditive functional on `d × d` matrices is
bounded above by a positive constant multiple of the Frobenius norm. -/
theorem norm_props_apply_le_mul_norm {d : ℕ} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂) :
    ∃ C > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, φ W ≤ C * ‖W‖ := by
  have hφ_sum : ∀ {k : ℕ} (s : Finset (Fin k)) (f : Fin k → Matrix (Fin d) (Fin d) ℝ),
      φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, φ (f i) := by
    intro k s f; classical
    induction s using Finset.induction_on with
    | empty => simp [show φ 0 = 0 by simpa using hφ_smul 0 0]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (hφ_add _ _).trans (by linarith)
  let C : ℝ := 1 + ∑ a : Fin d, ∑ b : Fin d, φ (Matrix.single a b 1)
  have hsum_nn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, φ (Matrix.single a b 1) :=
    Finset.sum_nonneg (s := Finset.univ) fun a _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun b _ ↦ hφ_nonneg _
  refine ⟨C, by dsimp only [C]; linarith, fun W ↦ ?_⟩
  conv_lhs => rw [matrix_eq_sum_single W]
  refine ((hφ_sum _ _).trans (Finset.sum_le_sum fun a _ ↦ hφ_sum _ _)).trans ?_
  simp_rw [hφ_smul]
  refine ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
    (Real.norm_eq_abs (W a b) ▸ Matrix.norm_apply_le_frobenius_norm W a b)
    (hφ_nonneg _)).trans_eq (by simp_rw [← Finset.mul_sum]; rw [mul_comm])).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg W))


/-- Embed single-output query vectors `z : Fin n → Fin d → ℝ` as `K = 1` query matrices. -/
abbrev singleQueryMat {n d : ℕ} (z : Fin n → (Fin d → ℝ)) :
    Fin n → Matrix (Fin 1) (Fin d) ℝ := fun i _ ↦ z i

/-- Single-output specialization of `seqEmpRiskW` recovers `empRiskW`. -/
theorem seqEmpRiskW_single {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ)
    (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    seqEmpRiskW ℓ (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (singleQueryMat z) W =
      empRiskW ℓ v Y X z W := by
  simp [seqEmpRiskW_def, empRiskW_def, empRiskGen_def, singleQueryMat]


/-- Single-output specialization of `seqSeparatingCone` recovers `separatingCone`. -/
theorem seqSeparatingCone_single {n T d : ℕ} (m : ℕ) (h : (Fin d → ℝ) → ℝ)
    (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) (ε : ℝ) :
    seqSeparatingCone m (fun _ : Fin 1 ↦ h) (fun i _ ↦ Y i) X (singleQueryMat z) (fun i _ ↦ α i) ε =
      separatingCone m h Y X z α ε := by
  ext W; rw [mem_seqSeparatingCone_iff, mem_separatingCone_iff]
  simp only [Fin.forall_fin_one, singleQueryMat]


/-- Single-output specialization of `IsSeqAttSVM` recovers `IsNormRankSVM`. -/
theorem single_isSeqAttSVM_iff {n T d m : ℕ} (φ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    IsSeqAttSVM φ m X (singleQueryMat z) (fun i _ ↦ α i) W ↔ IsNormRankSVM φ m X z α W := by
  simp only [isSeqAttSVM_iff, isNormRankSVM_iff, seqSeparatesTokens_iff, separatesTokens_iff,
    Fin.forall_fin_one, singleQueryMat]


/-- Lift single-output local optimality to `K = 1` sequential local optimality. -/
theorem single_isSeqLocallyOptimal {n T d m : ℕ} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {h : (Fin d → ℝ) → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsNormRankSVM φ m X z α W_mm)
    (hloc : ∀ (i : Fin n) (t : Fin T), t ∈ neighborTokens X z α W_mm i →
      tokenScoreGen h (Y i) (X i t) < tokenScoreGen h (Y i) (X i (α i))) :
    IsSeqLocallyOptimalIndices φ m (fun _ : Fin 1 ↦ h) (fun i _ ↦ Y i) X
      (singleQueryMat z) (fun i _ ↦ α i) W_mm :=
  ⟨(single_isSeqAttSVM_iff φ X z α W_mm).mpr hsvm, fun i _ t ht ↦ hloc i t
    ((mem_neighborTokens_iff _ _ _ _ _ _).mpr ((mem_seqNeighborTokens_iff _ _ _ _ _ _ _).mp ht))⟩


/-- Lift single-output support-neighbor non-vacuity to `K = 1` sequential form. -/
theorem single_hasNonemptySeqNeighbors {n T d : ℕ}
    {h : (Fin d → ℝ) → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hne : ∀ i : Fin n, (highScoreTokens h (Y i) (X i) (α i)).Nonempty →
      (neighborTokens X z α W_mm i).Nonempty) :
    HasNonemptySeqNeighborsWhenHigh (fun _ : Fin 1 ↦ h) (fun i _ ↦ Y i) X
      (singleQueryMat z) (fun i _ ↦ α i) W_mm := fun i _ hhigh ↦
  let ⟨t, ht⟩ := hne i hhigh
  ⟨t, (mem_seqNeighborTokens_iff _ _ _ _ _ _ _).mpr ((mem_neighborTokens_iff _ _ _ _ _ _).mp ht)⟩


end Helpers

/-! ### 1. Optimal Tokens Minimize Empirical Risk -/

section MinRisk

/-- Strict anti-monotonicity of `ℓ` implies that whenever every sequence has an optimal token
`opt i` and at least one token is strictly suboptimal, the empirical risk `empRiskW` at any `W` is
strictly greater than the optimal-token risk. -/
theorem empRiskW_gt_optRisk_of_strictAnti {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : StrictAnti ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    (hnotall : ∃ (i : Fin n) (t : Fin T),
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (opt i)))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (tokenScore v (Y i) (X i (opt i))) <
      empRiskW ℓ v Y X z W := by
  obtain ⟨i₀, t₀, hlt₀⟩ := hnotall; have hT : 0 < T := Fin.pos t₀
  have hsum_const : ∀ i : Fin n,
      (∑ t : Fin T, attnProbs (X i) W (z i) t * tokenScore v (Y i) (X i (opt i))) =
        tokenScore v (Y i) (X i (opt i)) := fun i ↦ by
    rw [← Finset.sum_mul, sum_attnProbs (X i) W (z i) hT, one_mul]
  have hscore_le : ∀ i : Fin n,
      tokenScore v (Y i) (attnOutput (X i) W (z i)) ≤ tokenScore v (Y i) (X i (opt i)) := fun i ↦
    (tokenScore_attnOutput_eq_sum v (Y i) (X i) W (z i)).trans_le ((Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (hopt i t) (attnProbs_nonneg _ _ _ _)).trans_eq (hsum_const i))
  have hscore_lt :
      tokenScore v (Y i₀) (attnOutput (X i₀) W (z i₀)) < tokenScore v (Y i₀) (X i₀ (opt i₀)) :=
    (tokenScore_attnOutput_eq_sum v (Y i₀) (X i₀) W (z i₀)).trans_lt ((Finset.sum_lt_sum
      (f := fun t ↦ attnProbs (X i₀) W (z i₀) t * tokenScore v (Y i₀) (X i₀ t))
      (g := fun t ↦ attnProbs (X i₀) W (z i₀) t * tokenScore v (Y i₀) (X i₀ (opt i₀)))
      (fun t _ ↦ mul_le_mul_of_nonneg_left (hopt i₀ t) (attnProbs_nonneg _ _ _ _))
      ⟨t₀, Finset.mem_univ t₀,
        mul_lt_mul_of_pos_left hlt₀ (attnProbs_pos (X i₀) W (z i₀) hT t₀)⟩).trans_eq
      (hsum_const i₀))
  simpa only [empRiskW_def, empRiskGen_def, tokenScore_def, tokenScoreGen_def] using
    mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ hℓ.antitone (hscore_le i))
      ⟨i₀, Finset.mem_univ i₀, hℓ hscore_lt⟩)
      (one_div_pos.mpr (Nat.cast_pos.mpr (Fin.pos i₀)))

/-- Under the loss assumption, whenever every sequence has an optimal token `opt i` and not all
tokens are optimal, the empirical risk `empRiskW ℓ v Y X z W` strictly exceeds the optimal-token
risk `(1 / n) * ∑ i, ℓ (tokenScore v (Y i) (X i (opt i)))`. -/
theorem empRiskW_gt_optRisk {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : LossAssumptionRaw ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    (hnotall : ∃ (i : Fin n) (t : Fin T),
      tokenScore v (Y i) (X i t) < tokenScore v (Y i) (X i (opt i)))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (tokenScore v (Y i) (X i (opt i))) <
      empRiskW ℓ v Y X z W :=
  empRiskW_gt_optRisk_of_strictAnti hℓ.2.1 hopt hnotall W

/-- If `W` separates the tokens `opt` (`SeparatesTokens X z opt W`), then scaling `W` by `R → +∞`
drives `empRiskW ℓ v Y X z (R • W)` to `(1 / n) * ∑ i, ℓ (tokenScore v (Y i) (X i (opt i)))`. -/
theorem tendsto_empRiskW_smul_atTop {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : LossAssumptionRaw ℓ)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hsep : SeparatesTokens X z opt W) :
    Filter.Tendsto (fun R : ℝ ↦ empRiskW ℓ v Y X z (R • W)) Filter.atTop
      (nhds ((1 / (n : ℝ)) * ∑ i : Fin n, ℓ (tokenScore v (Y i) (X i (opt i))))) := by
  by_cases hn : n = 0
  · subst hn; simp [empRiskW_def, empRiskGen_def]
  · have hT : 0 < T := Fin.pos (opt ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hterm : ∀ i : Fin n,
        Filter.Tendsto (fun R : ℝ ↦ ℓ (Y i * linearHead v (attnOutput (X i) (R • W) (z i))))
          Filter.atTop (nhds (ℓ (tokenScore v (Y i) (X i (opt i))))) := fun i ↦ by
      have hout : Filter.Tendsto (fun R : ℝ ↦ attnOutput (X i) (R • W) (z i)) Filter.atTop
          (nhds (X i (opt i))) := by
        rw [show (fun R : ℝ ↦ attnOutput (X i) (R • W) (z i)) =
          fun R : ℝ ↦ ∑ t : Fin T, attnProbs (X i) (R • W) (z i) t • X i t by
          ext R j; exact congrFun (attnOutput_eq_sum_smul (X i) (R • W) (z i)) j]
        have hlim := tendsto_sum_finset Finset.univ
          (a := fun t : Fin T ↦ (if t = opt i then (1 : ℝ) else 0) • X i t)
          fun t _ ↦ (tendsto_attnProbs_of_separatesTokens hT hsep i t).smul tendsto_const_nhds
        rwa [show (∑ t : Fin T, (if t = opt i then (1 : ℝ) else 0) • X i t) = X i (opt i) by
          ext j; rw [Finset.sum_apply, Finset.sum_eq_single (opt i)
            (fun t _ ht ↦ by simp [ht]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
          simp] at hlim
      exact (hℓ.1.continuous.tendsto _).comp (tendsto_const_nhds.mul (by
        simpa only [linearHead_apply, dotProduct, Function.comp_apply] using
          tendsto_sum_finset Finset.univ (a := fun j : Fin d ↦ v j * X i (opt i) j)
            fun j _ ↦ tendsto_const_nhds.mul ((continuous_apply j).tendsto _ |>.comp hout)))
    simpa only [empRiskW_def, empRiskGen_def] using (tendsto_sum_finset Finset.univ
      (a := fun i : Fin n ↦ ℓ (tokenScore v (Y i) (X i (opt i)))) fun i _ ↦ hterm i).const_mul
      (1 / (n : ℝ))

end MinRisk

/-! ### 2. Burer–Monteiro Equivalence for Regularization Paths -/

section KQWMapping

/-- Nuclear-norm rank-constrained sequential regularization path solutions `W_R` correspond
bijectively via `W_R = K_R * Q_Rᵀ` to factorized `(KQ-RP)` solutions `(K_R, Q_R)`. -/
theorem isConicSeqRegPath_nuclearNorm_iff_kq {n T K d m : ℕ} (ℓ : ℝ → ℝ)
    (h : Fin K → (Fin d → ℝ) → ℝ) (Y : Fin n → Fin K → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (Z : Fin n → Matrix (Fin K) (Fin d) ℝ)
    (R : ℝ) (W_R : Matrix (Fin d) (Fin d) ℝ) :
    IsConicSeqRegPath Matrix.nuclearNorm {W | W.rank ≤ m} ℓ h Y X Z R W_R ↔
      ∃ K_R Q_R : Matrix (Fin d) (Fin m) ℝ,
        K_R * Q_Rᵀ = W_R ∧ ‖K_R‖ ^ 2 + ‖Q_R‖ ^ 2 ≤ 2 * R ∧
          ∀ K Q : Matrix (Fin d) (Fin m) ℝ, ‖K‖ ^ 2 + ‖Q‖ ^ 2 ≤ 2 * R →
            seqEmpRiskKQ ℓ h Y X Z K_R Q_R ≤ seqEmpRiskKQ ℓ h Y X Z K Q := by
  constructor
  · rintro ⟨hW_rank, hW_norm, hW_min⟩
    obtain ⟨K_R, Q_R, hmul, hnorm_eq⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm W_R hW_rank
    refine ⟨K_R, Q_R, hmul, by linarith, fun K Q hKQ ↦ ?_⟩
    have hnorm_KQ :=
      Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose (rfl : K * Qᵀ = K * Qᵀ)
    simpa only [seqEmpRiskKQ_def, hmul] using hW_min (K * Qᵀ)
      (by simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using
        Matrix.rank_mul_transpose_le K Q) (by linarith)
  · rintro ⟨K_R, Q_R, hmul, hnorm, hmin⟩
    have hnorm_R := Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hmul
    refine ⟨by rw [← hmul]; simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using
      Matrix.rank_mul_transpose_le K_R Q_R, by linarith, fun W hW_rank _ ↦ ?_⟩
    obtain ⟨K, Q, hmul_W, hnorm_eq⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm W hW_rank
    simpa only [seqEmpRiskKQ_def, hmul, hmul_W] using hmin K Q (by linarith)

/-- Single-output specialization relating `IsRegPathKQ` to `IsConicSeqRegPath` with nuclear norm
and rank bound `m` at `K_R * Q_Rᵀ`. -/
theorem isRegPathKQ_iff_isConicRegPath_nuclearNorm {n T d m : ℕ} (ℓ : ℝ → ℝ)
    (v : Fin d → ℝ) (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (R : ℝ) (K_R Q_R : Matrix (Fin d) (Fin m) ℝ) :
    IsRegPathKQ ℓ v Y X z R K_R Q_R ↔
      IsConicSeqRegPath Matrix.nuclearNorm {W | W.rank ≤ m} ℓ
        (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (fun i _ ↦ z i) R (K_R * Q_Rᵀ) ∧
        ‖K_R‖ ^ 2 + ‖Q_R‖ ^ 2 ≤ 2 * R := by
  change IsRegPathKQ ℓ v Y X z R K_R Q_R ↔
    IsConicSeqRegPath Matrix.nuclearNorm {W | W.rank ≤ m} ℓ
      (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (singleQueryMat z) R (K_R * Q_Rᵀ) ∧
      ‖K_R‖ ^ 2 + ‖Q_R‖ ^ 2 ≤ 2 * R
  rw [isConicSeqRegPath_nuclearNorm_iff_kq]
  exact ⟨fun ⟨hnorm, hmin⟩ ↦ ⟨⟨K_R, Q_R, rfl, hnorm, fun K Q hKQ ↦ by
    simpa only [seqEmpRiskKQ_def, seqEmpRiskW_single, empRiskKQ_def] using hmin K Q hKQ⟩, hnorm⟩,
    fun ⟨⟨K', Q', hmul', _, hmin'⟩, hnorm⟩ ↦ ⟨hnorm, fun K Q hKQ ↦ by
      simpa only [seqEmpRiskKQ_def, hmul', seqEmpRiskW_single, empRiskKQ_def] using hmin' K Q hKQ⟩⟩

/-- Existential single-output Burer–Monteiro equivalence: `W_R` lies on the rank-`≤ m`
nuclear-norm regularization path iff `W_R = K_R * Q_Rᵀ` for some `(KQ-RP)` minimizer
`(K_R, Q_R)`. -/
theorem isConicRegPath_nuclearNorm_single_iff_exists_isRegPathKQ {n T d m : ℕ} (ℓ : ℝ → ℝ)
    (v : Fin d → ℝ) (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (R : ℝ) (W_R : Matrix (Fin d) (Fin d) ℝ) :
    IsConicSeqRegPath Matrix.nuclearNorm {W | W.rank ≤ m} ℓ
      (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (fun i _ ↦ z i) R W_R ↔
      ∃ K_R Q_R : Matrix (Fin d) (Fin m) ℝ,
        K_R * Q_Rᵀ = W_R ∧ IsRegPathKQ ℓ v Y X z R K_R Q_R := by
  change IsConicSeqRegPath Matrix.nuclearNorm {W | W.rank ≤ m} ℓ
    (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (singleQueryMat z) R W_R ↔ _
  refine ⟨fun hconic ↦ ?_, fun ⟨K_R, Q_R, hmul, hkq⟩ ↦
    hmul ▸ ((isRegPathKQ_iff_isConicRegPath_nuclearNorm ℓ v Y X z R K_R Q_R).mp hkq).1⟩
  obtain ⟨K_R, Q_R, hmul, hnorm, _⟩ :=
    (isConicSeqRegPath_nuclearNorm_iff_kq ℓ _ _ X (singleQueryMat z) R W_R).mp hconic
  exact ⟨K_R, Q_R, hmul, (isRegPathKQ_iff_isConicRegPath_nuclearNorm ℓ v Y X z R K_R Q_R).mpr
    ⟨hmul.symm ▸ hconic, hnorm⟩⟩

end KQWMapping

/-! ### 3. Separating Cones and Local Token Optimality -/

section SeparatingCones

/-- If `α` is sequentially locally optimal (`IsSeqLocallyOptimalIndices`) with non-empty support
neighbors whenever higher-score tokens exist (`HasNonemptySeqNeighborsWhenHigh`), then `W_mm`
belongs to `seqSeparatingCone m h Y X Z α ε` for all sufficiently small `ε`. -/
theorem mem_seqSeparatingCone_of_locallyOptimal {n T K d m : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsSeqLocallyOptimalIndices φ m h Y X Z α W_mm)
    (hne : HasNonemptySeqNeighborsWhenHigh h Y X Z α W_mm) :
    ∃ ε₀ > 0, ∀ ε, ε ≤ ε₀ → W_mm ∈ seqSeparatingCone m h Y X Z α ε := by
  classical
  let S : Finset (Fin n × Fin K × Fin T) := Finset.univ.filter fun p ↦
    (highScoreTokens (h p.2.1) (Y p.1 p.2.1) (X p.1) (α p.1 p.2.1)).Nonempty ∧
      p.2.2 ∈ highScoreTokens (h p.2.1) (Y p.1 p.2.1) (X p.1) (α p.1 p.2.1)
  by_cases hS : S.Nonempty
  · have hS_ne : S.Nonempty := hS
    obtain ⟨p₀, hp₀⟩ := hS
    have hW_ne : W_mm ≠ 0 := by
      rintro rfl
      have h1 := hloc.1.2.1 p₀.1 p₀.2.1 p₀.2.2
        ((mem_highScoreTokens_iff _ _ _ _ _).mp (Finset.mem_filter.mp hp₀).2.2).1
      simp only [Matrix.zero_mulVec, dotProduct_zero] at h1; linarith
    have hW_norm_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hW_ne
    let g : Fin n × Fin K × Fin T → ℝ := fun p ↦
      if hhigh : (highScoreTokens (h p.2.1) (Y p.1 p.2.1) (X p.1) (α p.1 p.2.1)).Nonempty then
        (X p.1 ((hne p.1 p.2.1 hhigh).choose) - X p.1 p.2.2) ⬝ᵥ (W_mm *ᵥ Z p.1 p.2.1)
      else 1
    have hg_eq : ∀ (i : Fin n) (k : Fin K) (τ : Fin T)
        (hhigh : (highScoreTokens (h k) (Y i k) (X i) (α i k)).Nonempty),
        g (i, k, τ) = (X i ((hne i k hhigh).choose) - X i τ) ⬝ᵥ (W_mm *ᵥ Z i k) := by
      intro i k τ hhigh; dsimp only [g]; split_ifs; rfl
    have hg_pos : ∀ p ∈ S, 0 < g p := by
      rintro ⟨i, k, τ⟩ hp; obtain ⟨_, hhigh, hτ⟩ := Finset.mem_filter.mp hp
      rw [hg_eq i k τ hhigh]
      have ht₀_eq := ((mem_seqNeighborTokens_iff _ _ _ _ _ _ _).mp (hne i k hhigh).choose_spec).2
      obtain ⟨hτ_ne, hτ_score⟩ := (mem_highScoreTokens_iff _ _ _ _ _).mp hτ
      have hτ_gt : 1 < (X i (α i k) - X i τ) ⬝ᵥ (W_mm *ᵥ Z i k) :=
        lt_of_le_of_ne (hloc.1.2.1 i k τ hτ_ne) fun heq ↦ not_lt_of_ge hτ_score
          (hloc.2 i k τ ((mem_seqNeighborTokens_iff _ _ _ _ _ _ _).mpr ⟨hτ_ne, heq.symm⟩))
      simp only [sub_dotProduct] at ht₀_eq hτ_gt ⊢; linarith
    let μ : ℝ := S.inf' hS_ne g
    refine ⟨μ / ‖W_mm‖, div_pos ((Finset.lt_inf'_iff hS_ne).mpr hg_pos) hW_norm_pos,
      fun ε hε ↦ ⟨hloc.1.1, fun i k hhigh ↦ ⟨(hne i k hhigh).choose,
        (mem_lowScoreTokens_iff _ _ _ _ _).mpr (hloc.2 i k _ (hne i k hhigh).choose_spec),
        fun τ hτ ↦ ?_⟩⟩⟩
    have hμ_le : μ ≤ (X i (hne i k hhigh).choose - X i τ) ⬝ᵥ (W_mm *ᵥ Z i k) := by
      have h1 := Finset.inf'_le (f := g) (s := S)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k, τ), hhigh, hτ⟩)
      rwa [hg_eq i k τ hhigh] at h1
    exact ((mul_le_mul_of_nonneg_right hε (norm_nonneg W_mm)).trans_eq
      (div_mul_cancel₀ μ hW_norm_pos.ne')).trans hμ_le
  · refine ⟨1, zero_lt_one, fun ε _ ↦ ⟨hloc.1.1, fun i k ⟨τ, hτ⟩ ↦ ?_⟩⟩
    exact absurd ⟨(i, k, τ), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k, τ), ⟨τ, hτ⟩, hτ⟩⟩ hS

/-- Converse of cone membership: if `W_mm` solves `(S◇-SVM)` for indices `α` that are not
sequentially locally optimal, then `W_mm ∉ seqSeparatingCone m h Y X Z α ε` for every `ε > 0`. -/
theorem notMem_seqSeparatingCone_of_not_locallyOptimal {n T K d m : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} {h : Fin K → (Fin d → ℝ) → ℝ}
    {Y : Fin n → Fin K → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {Z : Fin n → Matrix (Fin K) (Fin d) ℝ} {α : Fin n → Fin K → Fin T}
    {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsSeqAttSVM φ m X Z α W_mm)
    (hnloc : ¬ IsSeqLocallyOptimalIndices φ m h Y X Z α W_mm) :
    ∀ ε > 0, W_mm ∉ seqSeparatingCone m h Y X Z α ε := by
  intro ε hε hmem
  rw [isSeqLocallyOptimalIndices_iff] at hnloc; push Not at hnloc
  obtain ⟨i, k, τ, hτ_nei, hτ_score⟩ := hnloc hsvm
  obtain ⟨hτ_ne, hτ_eq⟩ := (mem_seqNeighborTokens_iff _ _ _ _ _ _ _).mp hτ_nei
  have hτ_high := (mem_highScoreTokens_iff _ _ _ _ _).mpr ⟨hτ_ne, hτ_score⟩
  have hW_ne : W_mm ≠ 0 := by
    rintro rfl; simp only [Matrix.zero_mulVec, dotProduct_zero] at hτ_eq; linarith
  obtain ⟨t, ht_low, ht_sep⟩ :=
    ((mem_seqSeparatingCone_iff h Y X Z α W_mm ε).mp hmem).2 i k ⟨τ, hτ_high⟩
  have ht_lt := (mem_lowScoreTokens_iff _ _ _ _ _).mp ht_low
  have ht_ge := hsvm.2.1 i k t fun heq ↦ by rw [heq] at ht_lt; exact lt_irrefl _ ht_lt
  have hsep_τ := ht_sep τ hτ_high; have hpos : 0 < ε * ‖W_mm‖ := mul_pos hε (norm_pos_iff.mpr hW_ne)
  simp only [sub_dotProduct] at hτ_eq ht_ge hsep_τ; linarith

/-- Single-output specialization of cone membership for locally optimal `(◇-SVM)` solutions. -/
theorem mem_separatingCone_of_normRankSVM_locallyOptimal {n T d m : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} {h : (Fin d → ℝ) → ℝ}
    {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsNormRankSVM φ m X z α W_mm)
    (hloc : ∀ (i : Fin n) (t : Fin T), t ∈ neighborTokens X z α W_mm i →
      tokenScoreGen h (Y i) (X i t) < tokenScoreGen h (Y i) (X i (α i)))
    (hne : ∀ i : Fin n, (highScoreTokens h (Y i) (X i) (α i)).Nonempty →
      (neighborTokens X z α W_mm i).Nonempty) :
    ∃ ε₀ > 0, ∀ ε, ε ≤ ε₀ → W_mm ∈ separatingCone m h Y X z α ε := by
  obtain ⟨ε₀, hε₀, hmem⟩ := mem_seqSeparatingCone_of_locallyOptimal
    (single_isSeqLocallyOptimal hsvm hloc) (single_hasNonemptySeqNeighbors hne)
  exact ⟨ε₀, hε₀, fun ε hε ↦ seqSeparatingCone_single m h Y X z α ε ▸ hmem ε hε⟩

/-- Single-output specialization of cone membership for `IsLocallyOptimalIndices` with
`W_mm.rank ≤ m` and `HasNonemptyNeighborsWhenHigh`. -/
theorem mem_separatingCone_of_locallyOptimal {n T d m : ℕ}
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hloc : IsLocallyOptimalIndices v Y X z α W_mm) (hrank : W_mm.rank ≤ m)
    (hne : HasNonemptyNeighborsWhenHigh v Y X z α W_mm) :
    ∃ ε₀ > 0, ∀ ε, ε ≤ ε₀ → W_mm ∈ separatingCone m (linearHead v) Y X z α ε :=
  mem_separatingCone_of_normRankSVM_locallyOptimal
    ⟨hrank, hloc.1.1, fun W' _ hW' ↦ hloc.1.2 W' hW'⟩ hloc.2 hne

/-- Single-output converse of cone membership: if `W_mm` solves `(Att-SVM)` for indices `α` that
are not locally optimal, then `W_mm ∉ separatingCone m (linearHead v) Y X z α ε` for every
`ε > 0`. -/
theorem notMem_separatingCone_of_not_locallyOptimal {n T d m : ℕ}
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {α : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z α W_mm) (hnloc : ¬ IsLocallyOptimalIndices v Y X z α W_mm) :
    ∀ ε > 0, W_mm ∉ separatingCone m (linearHead v) Y X z α ε := by
  intro ε hε hmem
  have hmem' := (mem_separatingCone_iff (linearHead v) Y X z α W_mm ε).mp hmem
  apply notMem_seqSeparatingCone_of_not_locallyOptimal (m := m)
    ((single_isSeqAttSVM_iff (fun A ↦ ‖A‖) X z α W_mm).mpr
      ⟨hmem'.1, hsvm.1, fun W' _ hW' ↦ hsvm.2 W' hW'⟩)
    (fun (hloc_seq : IsSeqLocallyOptimalIndices (fun A ↦ ‖A‖) m
        (fun _ : Fin 1 ↦ linearHead v) (fun i _ ↦ Y i) X (singleQueryMat z)
        (fun i _ ↦ α i) W_mm) ↦ hnloc ⟨hsvm, fun i t ht ↦ hloc_seq.2 i 0 t
      ((mem_seqNeighborTokens_iff _ _ _ _ _ _ _).mpr ((mem_neighborTokens_iff _ _ _ _ _ _).mp ht))⟩)
    ε hε
  rw [seqSeparatingCone_single]; exact hmem

end SeparatingCones

/-! ### 4. Matrix Norm Coercivity and Hard-Margin SVM Attainment -/

section NormAndAttainment

/-- Every nonnegative, positively homogeneous, subadditive functional `φ` on real `d × d` matrices
is continuous with respect to the Frobenius norm. -/
theorem continuous_of_norm_props {d : ℕ} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂) :
    Continuous φ := by
  obtain ⟨C, hC_pos, hC⟩ := norm_props_apply_le_mul_norm hφ_nonneg hφ_smul hφ_add
  have hφ_neg : ∀ W, φ (-W) = φ W := fun W ↦ by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hφ_smul (-1) W
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC_pos.le⟩) fun W₁ W₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have h1 := sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using hφ_add (W₁ - W₂) W₂)
  have h2 := sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using hφ_add (W₂ - W₁) W₁)
  rw [show W₂ - W₁ = -(W₁ - W₂) by abel, hφ_neg] at h2
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hC (W₁ - W₂))

/-- Every matrix norm `φ` satisfying nonnegativity, definiteness, positive homogeneity, and the
triangle inequality dominates a strictly positive multiple of the Frobenius norm. -/
theorem exists_pos_mul_norm_le_of_norm_props {d : ℕ} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂) :
    ∃ c > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, c * ‖W‖ ≤ φ W :=
  Optimization.exists_pos_mul_norm_le_of_continuous_posHom
    (continuous_of_norm_props hφ_nonneg hφ_smul hφ_add)
    (fun W hW ↦ lt_of_le_of_ne (hφ_nonneg W) fun h0 ↦ hW (hφ_zero W h0.symm))
    (fun c W hc ↦ by rw [hφ_smul, abs_of_nonneg hc])

/-- Index subtype of all non-selected sequential margin constraints `(i, k, t)` with
`t ≠ α i k`. -/
abbrev SeqMarginIdx {n T K : ℕ} (α : Fin n → Fin K → Fin T) :=
  {p : Fin n × Fin K × Fin T // p.2.2 ≠ α p.1 p.2.1}

/-- Outer-product constraint matrix `(X i (α i k) - X i t) (Z i k)ᵀ` for sequential margin
index `j`. -/
def seqMarginVec {n T K d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (j : SeqMarginIdx α) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (X j.1.1 (α j.1.1 j.1.2.1) - X j.1.1 j.1.2.2) (Z j.1.1 j.1.2.1)

@[simp]
lemma seqMarginVec_apply {n T K d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (j : SeqMarginIdx α) :
    seqMarginVec X Z α j =
      Matrix.vecMulVec (X j.1.1 (α j.1.1 j.1.2.1) - X j.1.1 j.1.2.2) (Z j.1.1 j.1.2.1) := rfl

private lemma seqSeparatesTokens_iff_hardMargin {n T K d : ℕ}
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (Z : Fin n → Matrix (Fin K) (Fin d) ℝ)
    (α : Fin n → Fin K → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) :
    SeqSeparatesTokens X Z α W ↔ ∀ j : SeqMarginIdx α, 1 ≤ ⟪seqMarginVec X Z α j, W⟫_ℝ := by
  simp only [seqSeparatesTokens_iff, seqMarginVec, ← dotProduct_mulVec_eq_frobenius_inner,
    Subtype.forall, Prod.forall]

/-- Equivalence between `IsSeqAttSVM` and `Optimization.IsHardMarginOptimal` on the
rank-`≤ m` matrix constraint set. -/
theorem isSeqAttSVM_iff_isHardMarginOptimal {n T K d m : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (Z : Fin n → Matrix (Fin K) (Fin d) ℝ) (α : Fin n → Fin K → Fin T)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    IsSeqAttSVM φ m X Z α W ↔
      Optimization.IsHardMarginOptimal φ {W' | W'.rank ≤ m} (seqMarginVec X Z α) W := by
  rw [isSeqAttSVM_iff, Optimization.isHardMarginOptimal_iff]
  simp only [Optimization.mem_hardMarginSet, Set.mem_ofPred_eq, seqSeparatesTokens_iff_hardMargin]
  tauto

/-- Existence of a sequential `(S◇-SVM)` minimizer whenever the rank-`≤ m` separability problem is
feasible. -/
theorem exists_isSeqAttSVM_of_feasible {n T K d m : ℕ} {φ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hφ_nonneg : ∀ W, 0 ≤ φ W) (hφ_zero : ∀ W, φ W = 0 → W = 0)
    (hφ_smul : ∀ (c : ℝ) W, φ (c • W) = |c| * φ W)
    (hφ_add : ∀ W₁ W₂, φ (W₁ + W₂) ≤ φ W₁ + φ W₂)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {Z : Fin n → Matrix (Fin K) (Fin d) ℝ}
    {α : Fin n → Fin K → Fin T}
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, W.rank ≤ m ∧ SeqSeparatesTokens X Z α W) :
    ∃ W_mm, IsSeqAttSVM φ m X Z α W_mm := by
  obtain ⟨W, hrank, hsep⟩ := hfeas
  obtain ⟨W_mm, hopt⟩ := Matrix.exists_isHardMarginOptimal_rank_le m
    (continuous_of_norm_props hφ_nonneg hφ_smul hφ_add)
    (exists_pos_mul_norm_le_of_norm_props hφ_nonneg hφ_zero hφ_smul hφ_add)
    ⟨W, hrank, (seqSeparatesTokens_iff_hardMargin X Z α W).mp hsep⟩
  exact ⟨W_mm, (isSeqAttSVM_iff_isHardMarginOptimal φ X Z α W_mm).mpr hopt⟩

/-- Existence of an `(Att-SVM)` minimizer whenever `SeparatesTokens X z opt W` is feasible. -/
theorem exists_isAttSVM_of_feasible {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z opt W) :
    ∃ W_mm, IsAttSVM X z opt W_mm :=
  exists_isAttSVM_of_exists_separatesTokens hfeas

/-- Existence and uniqueness of the Frobenius-norm `(Att-SVM)` minimizer under feasibility. -/
theorem existsUnique_isAttSVM_of_feasible {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (hfeas : ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z opt W) :
    ∃! W_mm, IsAttSVM X z opt W_mm := by
  obtain ⟨W_mm, hW_mm⟩ := exists_isAttSVM_of_feasible hfeas
  exact ⟨W_mm, hW_mm, fun W' hW' ↦ hW'.unique hW_mm⟩

end NormAndAttainment


end Papers.arxiv_2308_16898

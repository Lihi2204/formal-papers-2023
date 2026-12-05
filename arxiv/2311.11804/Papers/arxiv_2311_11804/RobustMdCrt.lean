module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xiao, Haiye Huo, Xiang-Gen Xia, "Robust
   Multidimentional Chinese Remainder Theorem for Integer Vector Reconstruction",
   arXiv:2311.11804 (v1), https://arxiv.org/abs/2311.11804v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11804/README.md.
-/

public import Papers.arxiv_2311_11804.ExactMdCrt
public import Papers.arxiv_2311_11804.ReferenceRange

/-!
# Robust Multidimensional Chinese Remainder Theorem for Integer Vector Reconstruction

Formalizes the robust multidimensional Chinese remainder theorem (MD-CRT) over arbitrary nonsingular
integer moduli, Algorithm 1, its specialization to left-scaled commuting coprime moduli
(Proposition 2), and channel-dependent remainder error bounds (Corollary 2).

## Main declarations
* `perturbedRem`, `robustAvgEst`, `IsAlgo1CvpChoice`, `algo1FromCvpTerms`, `algo1Terms`,
  `algo1FoldingVec`, `algo1Est`: erroneous remainders, averaging, and Algorithm 1.
* `theo1_caseA_and_caseB_of_ne_zero`, `theo1_iff_uniqueClosest`,
  `theo1_of_error_lt_robustnessBound`, `lema1_iff_uniqueClosest`, `lema1_of_error_lt_quarter`.
* `specialModuli`, `specialRangeA`, `pro2_iff_uniqueClosest`, `pro2_of_error_lt_quarter`,
  `cor3_individual_bounds`, `cor3_remark_bound_ge_robustnessBound`.

## Source correspondence (`two-column.tex`)
* Sec. `\label{sec3}.B` (Proposition `\label{pro2}`, lines 308–343) & Remark (line 516):
  `perturbedRem`, `robustAvgEst`, `specialModuli`, `specialRangeA`, `pro2_iff_uniqueClosest`,
  `pro2_of_error_lt_quarter`.
* Sec. `\label{sec4}` (`\label{ddon11}`–`\label{haohao}`, Lemma `\label{lema1}`, Theorem
  `\label{theo1}`, Algorithm `\label{algo1}`, lines 345–514): `intRemainder_sub_mem_gcld`,
  `IsAlgo1CvpChoice`, `algo1FromCvpTerms`, `algo1FromCvpTerms_eq_cascaded`, `algo1Terms`,
  `algo1Est`, `theo1_caseA_and_caseB_of_ne_zero`, `theo1_iff_uniqueClosest`,
  `theo1_of_error_lt_robustnessBound`, `lema1_iff_uniqueClosest`, `lema1_of_error_lt_quarter`.
* Sec. `\label{sec4}.C` (Corollary `\label{cor3}` & Remark, lines 844–871):
  `cor3_individual_bounds`, `cor3_remark_bound_ge_robustnessBound`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2311_11804
open Set
open scoped Matrix

/-! ### Section 1: Erroneous remainders, averaging reconstruction, and difference lattices -/

/-- Erroneous remainder `r̃_i = r_i + Δr_i` of `m` modulo `M i` with integer error `Δr i`. -/
noncomputable def perturbedRem {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ)
    (Δr : Fin L → Fin D → ℤ) (i : Fin L) : Fin D → ℤ := intRemainder (M i) m + Δr i
/-- Definitional equation for `perturbedRem`. -/
theorem perturbedRem_def {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ)
    (Δr : Fin L → Fin D → ℤ) : perturbedRem M m Δr = fun i ↦ intRemainder (M i) m + Δr i := by rfl
/-- Evaluation of `perturbedRem` at modulus index `i`. -/
@[simp, grind =] theorem perturbedRem_apply {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (m : Fin D → ℤ) (Δr : Fin L → Fin D → ℤ) (i : Fin L) :
    perturbedRem M m Δr i = intRemainder (M i) m + Δr i := by rfl

/-- Averaging estimator `m̃ = (1 / L) ∑_i (terms_i + r̃_i)` in `Fin D → ℝ`. -/
noncomputable def robustAvgEst {D L : ℕ} (terms r_tilde : Fin L → Fin D → ℤ) : Fin D → ℝ :=
  (L : ℝ)⁻¹ • ∑ i : Fin L, intVecToReal (terms i + r_tilde i)
/-- Definitional equation for `robustAvgEst`. -/
theorem robustAvgEst_def {D L : ℕ} (terms r_tilde : Fin L → Fin D → ℤ) :
    robustAvgEst terms r_tilde = (L : ℝ)⁻¹ • ∑ i, intVecToReal (terms i + r_tilde i) := by rfl

/-- Exact error identity `robustAvgEst terms (perturbedRem M m Δr) - m = (1 / L) ∑_i Δr_i`. -/
theorem robustAvgEst_sub_eq_avg_error {D L : ℕ} [NeZero L]
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {m : Fin D → ℤ} {terms Δr : Fin L → Fin D → ℤ}
    (ht : terms = fun i ↦ M i *ᵥ foldingVec (M i) m) :
    robustAvgEst terms (perturbedRem M m Δr) - intVecToReal m =
      (L : ℝ)⁻¹ • ∑ i : Fin L, intVecToReal (Δr i) := by
  subst ht; have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hterm : ∀ i, intVecToReal (M i *ᵥ foldingVec (M i) m + perturbedRem M m Δr i) =
      intVecToReal m + intVecToReal (Δr i) := fun i ↦ by
    rw [perturbedRem_apply, ← add_assoc, mulVec_foldingVec_add_intRemainder, intVecToReal_add]
  rw [robustAvgEst_def, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hL, one_smul, add_sub_cancel_left]

/-- Seminorm bound `ν (robustAvgEst ... - m) ≤ (∑_i ν (Δr_i)) / L` when `M_i n_i` are recovered. -/
theorem seminorm_robustAvgEst_sub_le_avg {D L : ℕ} [NeZero L] (ν : Seminorm ℝ (Fin D → ℝ))
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {m : Fin D → ℤ} {terms Δr : Fin L → Fin D → ℤ}
    (ht : terms = fun i ↦ M i *ᵥ foldingVec (M i) m) :
    ν (robustAvgEst terms (perturbedRem M m Δr) - intVecToReal m) ≤
      (∑ i : Fin L, ν (intVecToReal (Δr i))) / (L : ℝ) := by
  have hsum : ∀ s : Finset (Fin L),
      ν (∑ i ∈ s, intVecToReal (Δr i)) ≤ ∑ i ∈ s, ν (intVecToReal (Δr i)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]; exact (map_add_le_add ν _ _).trans (by linarith)
  rw [robustAvgEst_sub_eq_avg_error ht, map_smul_eq_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hsum Finset.univ) (Nat.cast_nonneg L)

/-- Channel-wise error bound `ν (Δr_i) ≤ τ_i` implies `ν (robustAvgEst ... - m) ≤ (∑_i τ_i) / L`. -/
theorem seminorm_robustAvgEst_sub_le_sum_div {D L : ℕ} [NeZero L] {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {m : Fin D → ℤ} {terms Δr : Fin L → Fin D → ℤ}
    {τ : Fin L → ℝ} (ht : terms = fun i ↦ M i *ᵥ foldingVec (M i) m)
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ i) :
    ν (robustAvgEst terms (perturbedRem M m Δr) - intVecToReal m) ≤ (∑ i : Fin L, τ i) / (L : ℝ) :=
  (seminorm_robustAvgEst_sub_le_avg ν ht).trans
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ herr i) (Nat.cast_nonneg L))

/-- Uniform error bound `ν (Δr_i) ≤ τ` implies `ν (robustAvgEst ... - m) ≤ τ`. -/
theorem seminorm_robustAvgEst_sub_le_tau {D L : ℕ} [NeZero L] {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {m : Fin D → ℤ} {terms Δr : Fin L → Fin D → ℤ}
    {τ : ℝ} (ht : terms = fun i ↦ M i *ᵥ foldingVec (M i) m)
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ) :
    ν (robustAvgEst terms (perturbedRem M m Δr) - intVecToReal m) ≤ τ :=
  (seminorm_robustAvgEst_sub_le_sum_div ht herr).trans <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ τ (Nat.cast_ne_zero.mpr (NeZero.ne L))]

private lemma exactDivVec_mulVec {D : ℕ} {G : Matrix (Fin D) (Fin D) ℤ} (hG : G.det ≠ 0)
    (n : Fin D → ℤ) : exactDivVec G (G *ᵥ n) = n :=
  intVecToReal_injective <| by
    rw [intVecToReal_exactDivVec hG (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨n, rfl⟩),
      ← intMatToReal_mulVec_intVecToReal, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (intMatToReal_det_ne_zero_iff.mpr hG).isUnit, Matrix.one_mulVec]

/-- Difference-lattice identity: `r_j - r_{l_0} = M_{l_0} n_{l_0} - M_j n_j ∈ L(G)` for GCLD `G`. -/
theorem intRemainder_sub_mem_gcld {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ j : Fin L)
    (m : Fin D → ℤ) {G : Matrix (Fin D) (Fin D) ℤ} (hG : (M l₀).IsGcld (M j) G) :
    intRemainder (M j) m - intRemainder (M l₀) m =
        M l₀ *ᵥ foldingVec (M l₀) m - M j *ᵥ foldingVec (M j) m ∧
      intRemainder (M j) m - intRemainder (M l₀) m ∈ G.intLatticeSubgroup ∧
      intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) ∈
        realLattice (intMatToReal G) := by
  have hsub : intRemainder (M j) m - intRemainder (M l₀) m =
      M l₀ *ᵥ foldingVec (M l₀) m - M j *ᵥ foldingVec (M j) m := by
    rw [intRemainder_def, intRemainder_def]; abel
  have hmem : intRemainder (M j) m - intRemainder (M l₀) m ∈ G.intLatticeSubgroup := by
    rw [hsub, Matrix.isGcld_iff_intLatticeSubgroup_eq_sup.mp hG]
    exact ((M l₀).intLatticeSubgroup ⊔ (M j).intLatticeSubgroup).sub_mem
      (AddSubgroup.mem_sup_left ⟨foldingVec (M l₀) m, rfl⟩)
      (AddSubgroup.mem_sup_right ⟨foldingVec (M j) m, rfl⟩)
  exact ⟨hsub, hmem, mem_realLattice_intMatToReal_iff.mpr hmem⟩

/-- Congruence system `M_{l_0} n_{l_0} ≡ 0 (mod M l₀)` and `≡ r_j - r_{l_0} (mod M j)`. -/
theorem mulVec_foldingVec_modCongr_intRemainder_sub {D L : ℕ}
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (m : Fin D → ℤ) :
    ModCongr (M l₀) (M l₀ *ᵥ foldingVec (M l₀) m) 0 ∧
      (∀ j, ModCongr (M j) (M l₀ *ᵥ foldingVec (M l₀) m)
        (intRemainder (M j) m - intRemainder (M l₀) m)) ∧
      (∀ j, ModCongr (M j) (M l₀ *ᵥ foldingVec (M l₀) m)
        (if j = l₀ then 0 else intRemainder (M j) m - intRemainder (M l₀) m)) := by
  have h0 : ModCongr (M l₀) (M l₀ *ᵥ foldingVec (M l₀) m) 0 :=
    modCongr_zero_iff.mpr ⟨foldingVec (M l₀) m, rfl⟩
  have hj : ∀ j, ModCongr (M j) (M l₀ *ᵥ foldingVec (M l₀) m)
      (intRemainder (M j) m - intRemainder (M l₀) m) := fun j ↦
    modCongr_iff.mpr ⟨foldingVec (M j) m, by rw [intRemainder_def, intRemainder_def]; abel⟩
  exact ⟨h0, hj, fun j ↦ by split_ifs with hjl₀; exacts [hjl₀ ▸ h0, hj j]⟩

/-! ### Section 2: Algorithm 1 (`IsAlgo1CvpChoice`, `algo1FromCvpTerms`, `algo1Terms`) -/

/-- Invariance of `IsClosestLatticePoint` across all GCLD representatives `G` of `A` and `B`. -/
theorem isClosestLatticePoint_of_isGcld {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) (w p : Fin D → ℝ) :
    IsClosestLatticePoint ν (intMatToReal G) w p ↔
      IsClosestLatticePoint ν (intMatToReal (canonicalGcld A B)) w p := by
  simp only [isClosestLatticePoint_iff, realLattice_of_isGcld hG]
private lemma isUniqueClosestLatticePoint_of_isGcld {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {A B G : Matrix (Fin D) (Fin D) ℤ} (hG : A.IsGcld B G) (w p : Fin D → ℝ) :
    IsUniqueClosestLatticePoint ν (intMatToReal G) w p ↔
      IsUniqueClosestLatticePoint ν (intMatToReal (canonicalGcld A B)) w p := by
  simp only [isUniqueClosestLatticePoint_iff, realLattice_of_isGcld hG]

/-- Relational Step 3 of Algorithm 1 allowing arbitrary CVP `\argmin` tie-breaking. -/
def IsAlgo1CvpChoice {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ)) (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (l₀ : Fin L) (r_tilde v : Fin L → Fin D → ℤ) : Prop :=
  v l₀ = 0 ∧ ∀ j, j ≠ l₀ → IsClosestLatticePoint ν (intMatToReal (canonicalGcld (M l₀) (M j)))
    (intVecToReal (r_tilde j - r_tilde l₀)) (intVecToReal (v j))
/-- Definitional equation for `IsAlgo1CvpChoice`. -/
theorem isAlgo1CvpChoice_def {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde v : Fin L → Fin D → ℤ) :
    IsAlgo1CvpChoice ν M l₀ r_tilde v = (v l₀ = 0 ∧ ∀ j, j ≠ l₀ → IsClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (r_tilde j - r_tilde l₀))
      (intVecToReal (v j))) := by rfl
/-- Unfolding equivalence for `IsAlgo1CvpChoice`. -/
@[simp, grind =] theorem isAlgo1CvpChoice_iff {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ : Fin L} {r_tilde v : Fin L → Fin D → ℤ} :
    IsAlgo1CvpChoice ν M l₀ r_tilde v ↔ v l₀ = 0 ∧ ∀ j, j ≠ l₀ → IsClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (r_tilde j - r_tilde l₀))
      (intVecToReal (v j)) := by rfl

/-- Steps 4–5 of Algorithm 1 reconstructing `M_j ñ_j` from a CVP vector tuple `v`. -/
noncomputable def algo1FromCvpTerms {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (v : Fin L → Fin D → ℤ) : Fin L → Fin D → ℤ :=
  let ζ := mdCrtSolve M R (fun j ↦ if j = l₀ then 0 else v j)
  fun j ↦ if j = l₀ then ζ else ζ - v j
/-- Definitional equation for `algo1FromCvpTerms`. -/
theorem algo1FromCvpTerms_def {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (v : Fin L → Fin D → ℤ) :
    algo1FromCvpTerms M R l₀ v = (let ζ := mdCrtSolve M R (fun j ↦ if j = l₀ then 0 else v j)
      fun j ↦ if j = l₀ then ζ else ζ - v j) := by rfl
/-- Pointwise evaluation of `algo1FromCvpTerms`. -/
@[simp, grind =] theorem algo1FromCvpTerms_apply {D L : ℕ} (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
    (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (v : Fin L → Fin D → ℤ) (j : Fin L) :
    algo1FromCvpTerms M R l₀ v j =
      if j = l₀ then mdCrtSolve M R (fun i ↦ if i = l₀ then 0 else v i)
      else mdCrtSolve M R (fun i ↦ if i = l₀ then 0 else v i) - v j := by rfl
/-- Step 4 implemented via `cascadedMdCrt` equals `algo1FromCvpTerms` for consistent residues. -/
theorem algo1FromCvpTerms_eq_cascaded {D n : ℕ}
    {M R_seq : Fin (n + 1) → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    {P_seq Q_seq G_seq : Fin n → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hR0 : Matrix.IsLcrmFamily (fun _ : Fin 1 ↦ M 0) (R_seq 0))
    (hRstep : ∀ i : Fin n, (R_seq i.castSucc).IsLcrm (M i.succ) (R_seq i.succ))
    (hG : ∀ i : Fin n, (R_seq i.castSucc).IsGcld (M i.succ) (G_seq i))
    (hBez : ∀ i : Fin n, R_seq i.castSucc * P_seq i + M i.succ * Q_seq i = G_seq i)
    (hR_last : R_seq (Fin.last n) = R) (l₀ : Fin (n + 1)) {v : Fin (n + 1) → Fin D → ℤ}
    (hcons : IsConsistentCongr M (fun j ↦ if j = l₀ then 0 else v j)) :
    (let ζ := cascadedMdCrt n R_seq P_seq G_seq (fun j ↦ if j = l₀ then 0 else v j)
     fun j ↦ if j = l₀ then ζ else ζ - v j) = algo1FromCvpTerms M R l₀ v := by
  subst hR_last; rw [cascadedMdCrt_eq_mdCrtSolve hM hR0 hRstep hG hBez hcons, algo1FromCvpTerms_def]

/-- Integer lattice point in `G.intLatticeSubgroup` realizing `closestLatticePoint` for `w`. -/
noncomputable def intClosestLatticePoint {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (G : Matrix (Fin D) (Fin D) ℤ) (w : Fin D → ℤ) : Fin D → ℤ :=
  (mem_realLattice_intMatToReal_iff_exists.mp
    (closestLatticePoint_mem_realLattice ν (intMatToReal G) (intVecToReal w))).choose
/-- `intClosestLatticePoint ν G w` always belongs to `G.intLatticeSubgroup`. -/
theorem intClosestLatticePoint_mem_intLatticeSubgroup {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (G : Matrix (Fin D) (Fin D) ℤ) (w : Fin D → ℤ) :
    intClosestLatticePoint ν G w ∈ G.intLatticeSubgroup :=
  (mem_realLattice_intMatToReal_iff_exists.mp
    (closestLatticePoint_mem_realLattice ν (intMatToReal G) (intVecToReal w))).choose_spec.1
/-- Real cast of `intClosestLatticePoint` equals `closestLatticePoint`. -/
@[simp] theorem intVecToReal_intClosestLatticePoint {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (G : Matrix (Fin D) (Fin D) ℤ) (w : Fin D → ℤ) :
    intVecToReal (intClosestLatticePoint ν G w) =
      closestLatticePoint ν (intMatToReal G) (intVecToReal w) :=
  (mem_realLattice_intMatToReal_iff_exists.mp
    (closestLatticePoint_mem_realLattice ν (intMatToReal G) (intVecToReal w))).choose_spec.2
private lemma intClosestLatticePoint_spec {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {G : Matrix (Fin D) (Fin D) ℤ} (hG : G.det ≠ 0) (w : Fin D → ℤ) :
    IsClosestLatticePoint ν (intMatToReal G) (intVecToReal w)
      (intVecToReal (intClosestLatticePoint ν G w)) :=
  intVecToReal_intClosestLatticePoint ν G w ▸
    closestLatticePoint_spec hν (intMatToReal_det_ne_zero_iff.mpr hG) (intVecToReal w)

/-- Concrete Step 3 CVP vector family `v_j` of Algorithm 1. -/
noncomputable def algo1CvpVec {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → Fin D → ℤ)
    (j : Fin L) : Fin D → ℤ :=
  if j = l₀ then 0
  else intClosestLatticePoint ν (canonicalGcld (M l₀) (M j)) (r_tilde j - r_tilde l₀)
/-- Evaluation of `algo1CvpVec` at index `j`. -/
@[simp, grind =] theorem algo1CvpVec_apply {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Fin L → Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → Fin D → ℤ)
    (j : Fin L) : algo1CvpVec ν M l₀ r_tilde j = if j = l₀ then 0
      else intClosestLatticePoint ν (canonicalGcld (M l₀) (M j)) (r_tilde j - r_tilde l₀) := by rfl
/-- `algo1CvpVec` satisfies `IsAlgo1CvpChoice` when `ν` is definite and `M i` are nonsingular. -/
theorem isAlgo1CvpChoice_algo1CvpVec {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} (hM : ∀ i, (M i).det ≠ 0) (l₀ : Fin L)
    (r_tilde : Fin L → Fin D → ℤ) : IsAlgo1CvpChoice ν M l₀ r_tilde (algo1CvpVec ν M l₀ r_tilde) :=
  ⟨by simp, fun j hj ↦ by
    simp only [algo1CvpVec_apply, hj, ↓reduceIte]
    exact intClosestLatticePoint_spec hν (canonicalGcld_det_ne_zero (Or.inl (hM l₀))) _⟩

section Algo1Concrete
variable {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ)) (M : Fin L → Matrix (Fin D) (Fin D) ℤ)
  (R : Matrix (Fin D) (Fin D) ℤ) (l₀ : Fin L) (r_tilde : Fin L → Fin D → ℤ)
/-- Concrete Algorithm 1 folding-lattice term estimates `M_i ñ_i`. -/
noncomputable def algo1Terms : Fin L → Fin D → ℤ :=
  algo1FromCvpTerms M R l₀ (algo1CvpVec ν M l₀ r_tilde)
/-- Definitional equation for `algo1Terms`. -/
theorem algo1Terms_def :
    algo1Terms ν M R l₀ r_tilde = algo1FromCvpTerms M R l₀ (algo1CvpVec ν M l₀ r_tilde) := by rfl
/-- Concrete Algorithm 1 folding vector estimates `ñ_i = M_i⁻¹ (algo1Terms ... i)`. -/
noncomputable def algo1FoldingVec (i : Fin L) : Fin D → ℤ :=
  exactDivVec (M i) (algo1Terms ν M R l₀ r_tilde i)
/-- Evaluation of `algo1FoldingVec` at index `i`. -/
@[simp, grind =] theorem algo1FoldingVec_apply (i : Fin L) :
    algo1FoldingVec ν M R l₀ r_tilde i = exactDivVec (M i) (algo1Terms ν M R l₀ r_tilde i) := by rfl
/-- Concrete Algorithm 1 real-vector reconstruction `m̃ = (1 / L) ∑_i (M_i ñ_i + r̃_i)`. -/
noncomputable def algo1Est : Fin D → ℝ := robustAvgEst (algo1Terms ν M R l₀ r_tilde) r_tilde
/-- Definitional equation for `algo1Est`. -/
theorem algo1Est_def :
    algo1Est ν M R l₀ r_tilde = robustAvgEst (algo1Terms ν M R l₀ r_tilde) r_tilde := by rfl
end Algo1Concrete

/-! ### Section 3: Lemma 1 and Theorem 1 (Case A, Case B, necessity, and sufficiency) -/

private lemma algo1FromCvpTerms_eq_of_eq_intRemainder_sub {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ} {l₀ : Fin L}
    {m : Fin D → ℤ} {v : Fin L → Fin D → ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hR : Matrix.IsLcrmFamily M R) (hrange : InRobustRange (M l₀) R m)
    (hv : ∀ j, j ≠ l₀ → v j = intRemainder (M j) m - intRemainder (M l₀) m) :
    algo1FromCvpTerms M R l₀ v = fun i ↦ M i *ᵥ foldingVec (M i) m := by
  have hb : (fun i ↦ if i = l₀ then 0 else v i) =
      fun i ↦ if i = l₀ then 0 else intRemainder (M i) m - intRemainder (M l₀) m :=
    funext fun i ↦ by split_ifs with hi; exacts [rfl, hv i hi]
  have hζ : mdCrtSolve M R (fun i ↦ if i = l₀ then 0 else v i) = M l₀ *ᵥ foldingVec (M l₀) m :=
    hb ▸ mdCrtSolve_eq_of_mem_intParallelepiped hM hR (inRobustRange_iff.mp hrange)
      (mulVec_foldingVec_modCongr_intRemainder_sub M l₀ m).2.2
  refine funext fun j ↦ ?_
  rw [algo1FromCvpTerms_apply, hζ]; split_ifs with hjl₀; · exact hjl₀ ▸ rfl
  · rw [hv j hjl₀, intRemainder_def, intRemainder_def]; abel

/-- **Case A and Case B necessity decomposition** (Lemma 1 / Theorem 1): if `h k₀ ≠ 0` (`k₀ ≠ l₀`)
and `v j = (r_j - r_{l_0}) + h j` for `j ≠ l₀` (`v l₀ = 0`), either Case A (`∃ j ≠ l₀`,
`h j ∉ L(M j)`, distinct remainders modulo `M j`, failing congruence `j`) or Case B (`∀ j ≠ l₀`,
`h j ∈ L(M j)`, `mdCrtSolve` recovers `M_{l_0} n_{l_0}` yet Step 5 fails at `k₀`), and in both
cases `algo1FromCvpTerms M R l₀ v ≠ fun i ↦ M i *ᵥ foldingVec (M i) m`. -/
theorem theo1_caseA_and_caseB_of_ne_zero {D L : ℕ}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ} {l₀ k₀ : Fin L}
    {m : Fin D → ℤ} {h v : Fin L → Fin D → ℤ} (hM : ∀ i, (M i).det ≠ 0)
    (hR : Matrix.IsLcrmFamily M R) (hrange : InRobustRange (M l₀) R m)
    (hk₀ : k₀ ≠ l₀) (hh_k₀ : h k₀ ≠ 0)
    (hv : ∀ j, v j = if j = l₀ then 0 else (intRemainder (M j) m - intRemainder (M l₀) m) + h j) :
    (((∃ j, j ≠ l₀ ∧ h j ∉ (M j).intLatticeSubgroup ∧
        intRemainder (M j) (v j) ≠
          intRemainder (M j) (intRemainder (M j) m - intRemainder (M l₀) m) ∧
        ¬ ModCongr (M j) (M l₀ *ᵥ foldingVec (M l₀) m) (v j) ∧
        (IsConsistentCongr M (fun i ↦ if i = l₀ then 0 else v i) →
          mdCrtSolve M R (fun i ↦ if i = l₀ then 0 else v i) ≠ M l₀ *ᵥ foldingVec (M l₀) m)) ∨
      ((∀ j, j ≠ l₀ → h j ∈ (M j).intLatticeSubgroup) ∧
        mdCrtSolve M R (fun i ↦ if i = l₀ then 0 else v i) = M l₀ *ᵥ foldingVec (M l₀) m ∧
        algo1FromCvpTerms M R l₀ v k₀ = M k₀ *ᵥ foldingVec (M k₀) m - h k₀ ∧
        algo1FromCvpTerms M R l₀ v k₀ ≠ M k₀ *ᵥ foldingVec (M k₀) m)) ∧
      algo1FromCvpTerms M R l₀ v ≠ fun i ↦ M i *ᵥ foldingVec (M i) m) := by
  classical
  have hsys := (mulVec_foldingVec_modCongr_intRemainder_sub M l₀ m).2.1
  have hall_ne : algo1FromCvpTerms M R l₀ v ≠ fun i ↦ M i *ᵥ foldingVec (M i) m := fun heq ↦ by
    have hl₀_eq := congrFun heq l₀; simp only [algo1FromCvpTerms_apply, ↓reduceIte] at hl₀_eq
    have hk₀_eq := congrFun heq k₀
    simp only [algo1FromCvpTerms_apply, hk₀, ↓reduceIte, hl₀_eq, hv k₀, intRemainder_def] at hk₀_eq
    exact hh_k₀ (by ext d; have hd := congrFun hk₀_eq d; simp at hd ⊢; omega)
  refine ⟨?_, hall_ne⟩
  by_cases hA : ∃ j, j ≠ l₀ ∧ h j ∉ (M j).intLatticeSubgroup
  · rcases hA with ⟨j, hj_ne, hnot_mem⟩
    have hnot_diff : ¬ ModCongr (M j) (v j) (intRemainder (M j) m - intRemainder (M l₀) m) := by
      rw [modCongr_iff, hv j]; simpa [hj_ne] using hnot_mem
    have hnot_mod : ¬ ModCongr (M j) (M l₀ *ᵥ foldingVec (M l₀) m) (v j) := fun hmod ↦
      hnot_diff (hmod.symm.trans (hsys j))
    exact Or.inl ⟨j, hj_ne, hnot_mem, mt (modCongr_iff_intRemainder_eq (hM j)).mpr hnot_diff,
      hnot_mod, fun hcons heq ↦ hnot_mod (by
        simpa [heq, hj_ne] using mdCrtSolve_modCongr hR hcons j)⟩
  · push Not at hA
    have hsolve_eq := mdCrtSolve_eq_of_mem_intParallelepiped
      (b := fun i ↦ if i = l₀ then 0 else v i) hM hR (inRobustRange_iff.mp hrange) fun i ↦ by
        split_ifs with hil₀; · exact hil₀ ▸ (mulVec_foldingVec_modCongr_intRemainder_sub M i m).1
        · simp only [hv i, hil₀, ↓reduceIte]
          simpa using (hsys i).add (modCongr_zero_iff.mpr (hA i hil₀)).symm
    have hterm_k₀ : algo1FromCvpTerms M R l₀ v k₀ = M k₀ *ᵥ foldingVec (M k₀) m - h k₀ := by
      rw [algo1FromCvpTerms_apply, hsolve_eq, hv k₀]
      simp only [hk₀, ↓reduceIte, intRemainder_def]; abel
    exact Or.inr ⟨hA, hsolve_eq, hterm_k₀, by rw [hterm_k₀, ne_eq, sub_eq_self]; exact hh_k₀⟩

/-- **Theorem 1 (necessary and sufficient condition)**: Algorithm 1 recovers all `M_i n_i` under
every valid CVP choice iff `0` is uniquely closest in `L(gcld(M l₀, M j))` to `Δr j - Δr l₀`. -/
theorem theo1_iff_uniqueClosest {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {l₀ : Fin L} {m : Fin D → ℤ} (hrange : InRobustRange (M l₀) R m) (Δr : Fin L → Fin D → ℤ) :
    (∀ v, IsAlgo1CvpChoice ν M l₀ (perturbedRem M m Δr) v →
      algo1FromCvpTerms M R l₀ v = fun i ↦ M i *ᵥ foldingVec (M i) m) ↔
      (∀ j, j ≠ l₀ → IsUniqueClosestLatticePoint ν
        (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0) := by
  have hu_mem : ∀ j, intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) ∈
      realLattice (intMatToReal (canonicalGcld (M l₀) (M j))) := fun j ↦
    (intRemainder_sub_mem_gcld M l₀ j m (isGcld_canonicalGcld (M l₀) (M j))).2.2
  have hpert_diff : ∀ j, intVecToReal (perturbedRem M m Δr j - perturbedRem M m Δr l₀) =
      intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) +
        intVecToReal (Δr j - Δr l₀) := fun j ↦ by ext d; simp [perturbedRem_apply]; ring
  refine ⟨fun hacc j₀ hj₀ ↦ ?_, fun huniq v hv ↦
    algo1FromCvpTerms_eq_of_eq_intRemainder_sub hM hR hrange fun j hj ↦ ?_⟩
  · by_contra hnot
    obtain ⟨h_real, hh_ne, hh_closest⟩ := exists_ne_zero_isClosestLatticePoint_of_not_isUnique_zero
      hν (intMatToReal_det_ne_zero_iff.mpr (canonicalGcld_det_ne_zero (Or.inl (hM l₀)))) hnot
    obtain ⟨hk₀, _, hhk₀_eq⟩ :=
      mem_realLattice_intMatToReal_iff_exists.mp (isClosestLatticePoint_iff.mp hh_closest).1
    have hhk₀_ne : hk₀ ≠ 0 := fun h0 ↦ hh_ne (by rw [← hhk₀_eq, h0, intVecToReal_zero])
    let h : Fin L → Fin D → ℤ := fun j ↦ if j = l₀ then 0 else if j = j₀ then hk₀
      else intClosestLatticePoint ν (canonicalGcld (M l₀) (M j)) (Δr j - Δr l₀)
    let v : Fin L → Fin D → ℤ := fun j ↦
      if j = l₀ then 0 else (intRemainder (M j) m - intRemainder (M l₀) m) + h j
    have hv_choice : IsAlgo1CvpChoice ν M l₀ (perturbedRem M m Δr) v := ⟨by simp [v], fun j hj ↦ by
      rw [hpert_diff j, show intVecToReal (v j) = intVecToReal
          (intRemainder (M j) m - intRemainder (M l₀) m) + intVecToReal (h j) by
        simp [v, hj, intVecToReal_add], isClosestLatticePoint_add_iff (hu_mem j)]
      simp only [h, hj, ↓reduceIte]; split_ifs with hjj₀
      · exact hjj₀ ▸ hhk₀_eq.symm ▸ hh_closest
      · exact intClosestLatticePoint_spec hν (canonicalGcld_det_ne_zero (Or.inl (hM l₀))) _⟩
    exact (theo1_caseA_and_caseB_of_ne_zero hM hR hrange hj₀ (by simpa [h, hj₀] using hhk₀_ne)
      (fun _ ↦ rfl)).2 (hacc v hv_choice)
  · have hcvp := hv.2 j hj
    rw [hpert_diff j, show intVecToReal (v j) =
        intVecToReal (intRemainder (M j) m - intRemainder (M l₀) m) +
          intVecToReal (v j - (intRemainder (M j) m - intRemainder (M l₀) m)) by
      rw [← intVecToReal_add, add_sub_cancel], isClosestLatticePoint_add_iff (hu_mem j)] at hcvp
    exact sub_eq_zero.mp (intVecToReal_eq_zero.mp ((huniq j hj).eq_of_isClosestLatticePoint hcvp))

/-- Concrete `algo1Terms`, `algo1FoldingVec`, and `algo1Est` accuracy under unique-closest `0`. -/
theorem theo1_algo1Terms_eq_of_uniqueClosest {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {l₀ : Fin L} {m : Fin D → ℤ} (hrange : InRobustRange (M l₀) R m) {Δr : Fin L → Fin D → ℤ}
    (huniq : ∀ j, j ≠ l₀ → IsUniqueClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0) :
    algo1Terms ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      algo1FoldingVec ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ foldingVec (M i) m) ∧
      ∀ τ : ℝ, (∀ i, ν (intVecToReal (Δr i)) ≤ τ) →
        ν (algo1Est ν M R l₀ (perturbedRem M m Δr) - intVecToReal m) ≤ τ := by
  have : NeZero L := ⟨(Fin.pos l₀).ne'⟩
  have hterms : algo1Terms ν M R l₀ (perturbedRem M m Δr) = fun i ↦ M i *ᵥ foldingVec (M i) m :=
    (theo1_iff_uniqueClosest hν hM hR hrange Δr).mpr huniq _
      (isAlgo1CvpChoice_algo1CvpVec hν hM l₀ _)
  exact ⟨hterms, funext fun i ↦ by rw [algo1FoldingVec_apply, hterms, exactDivVec_mulVec (hM i)],
    fun τ herr ↦ algo1Est_def ν M R l₀ _ ▸ seminorm_robustAvgEst_sub_le_tau hterms herr⟩
private lemma uniqueClosest_of_lt_refMinDist_div_four {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ : Fin L} {Δr : Fin L → Fin D → ℤ} {τ : ℝ}
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ) (hτ : τ < refMinDist ν M l₀ / 4) :
    ∀ j, j ≠ l₀ → IsUniqueClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0 := fun j hj ↦ by
  have hle := refMinDist_le_pairMinDist ν M hj
  rw [pairMinDist_eq_latticeMinDist_of_isGcld ν (isGcld_canonicalGcld (M l₀) (M j))] at hle
  exact intVecToReal_sub (Δr j) (Δr l₀) ▸
    isUniqueClosestLatticePoint_zero_of_sub_of_le_tau (herr l₀) (herr j) (by linarith)

/-- **Theorem 1 (optimal reference sufficient condition)**: when `IsOptimalRef ν M l₀` and
`τ < robustnessBound ν M`, `robustnessBound ν M = refMinDist ν M l₀ / 4` and Algorithm 1 recovers
`M_i n_i` and `n_i` with `ν (algo1Est ... - m) ≤ τ`. -/
theorem theo1_of_error_lt_robustnessBound {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R)
    {l₀ : Fin L} (hopt : IsOptimalRef ν M l₀) {m : Fin D → ℤ} (hrange : InRobustRange (M l₀) R m)
    {Δr : Fin L → Fin D → ℤ} {τ : ℝ}
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ) (hτ : τ < robustnessBound ν M) :
    robustnessBound ν M = refMinDist ν M l₀ / 4 ∧
      (∀ j, j ≠ l₀ → IsUniqueClosestLatticePoint ν
        (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0) ∧
      algo1Terms ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      algo1FoldingVec ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ foldingVec (M i) m) ∧
      ν (algo1Est ν M R l₀ (perturbedRem M m Δr) - intVecToReal m) ≤ τ := by
  have huniq := uniqueClosest_of_lt_refMinDist_div_four herr (hopt.robustnessBound_eq ▸ hτ)
  obtain ⟨ht, hf, he⟩ := theo1_algo1Terms_eq_of_uniqueClosest hν hM hR hrange huniq
  exact ⟨hopt.robustnessBound_eq, huniq, ht, hf, he τ herr⟩

/-- **Lemma 1 (necessary and sufficient condition)** with reference `0 : Fin (L + 1)`. -/
theorem lema1_iff_uniqueClosest {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R) {m : Fin D → ℤ}
    (hrange : InRobustRange (M 0) R m) (Δr : Fin (L + 1) → Fin D → ℤ) :
    (∀ v, IsAlgo1CvpChoice ν M 0 (perturbedRem M m Δr) v →
      algo1FromCvpTerms M R 0 v = fun i ↦ M i *ᵥ foldingVec (M i) m) ↔
      ∀ i, i ≠ 0 → IsUniqueClosestLatticePoint ν
        (intMatToReal (canonicalGcld (M 0) (M i))) (intVecToReal (Δr i - Δr 0)) 0 :=
  theo1_iff_uniqueClosest hν hM hR hrange Δr
/-- **Lemma 1 (sufficient condition)** with `0 : Fin (L + 1)` and `τ < refMinDist ν M 0 / 4`. -/
theorem lema1_of_error_lt_quarter {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Fin (L + 1) → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R) {m : Fin D → ℤ}
    (hrange : InRobustRange (M 0) R m) {Δr : Fin (L + 1) → Fin D → ℤ} {τ : ℝ}
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ) (hτ : τ < refMinDist ν M 0 / 4) :
    (∀ i, i ≠ 0 → IsUniqueClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M 0) (M i))) (intVecToReal (Δr i - Δr 0)) 0) ∧
      algo1Terms ν M R 0 (perturbedRem M m Δr) = (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      algo1FoldingVec ν M R 0 (perturbedRem M m Δr) = (fun i ↦ foldingVec (M i) m) ∧
      ν (algo1Est ν M R 0 (perturbedRem M m Δr) - intVecToReal m) ≤ τ := by
  obtain ⟨ht, hf, he⟩ := theo1_algo1Terms_eq_of_uniqueClosest hν hM hR hrange
    (uniqueClosest_of_lt_refMinDist_div_four herr hτ)
  exact ⟨uniqueClosest_of_lt_refMinDist_div_four herr hτ, ht, hf, he τ herr⟩

/-! ### Section 4: Proposition 2 (special left-scaled commuting coprime moduli) -/

/-- Special left-scaled moduli family `M_i = M_base * Γ_i`. -/
def specialModuli {D L : ℕ} (M_base : Matrix (Fin D) (Fin D) ℤ)
    (Γ : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) : Matrix (Fin D) (Fin D) ℤ := M_base * Γ i
/-- Definitional equation for `specialModuli`. -/
theorem specialModuli_def {D L : ℕ} (M_base : Matrix (Fin D) (Fin D) ℤ)
    (Γ : Fin L → Matrix (Fin D) (Fin D) ℤ) : specialModuli M_base Γ = fun i ↦ M_base * Γ i := by rfl
/-- Evaluation of `specialModuli` at index `i`. -/
@[simp, grind =] theorem specialModuli_apply {D L : ℕ} (M_base : Matrix (Fin D) (Fin D) ℤ)
    (Γ : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) :
    specialModuli M_base Γ i = M_base * Γ i := by rfl
/-- Dynamic range `A_i = {m ∈ ℤ^D | ⌊M_i⁻¹ m⌋ ∈ N(prodExcept Γ i * U i)}` for `specialModuli`. -/
def specialRangeA {D L : ℕ} (M_base : Matrix (Fin D) (Fin D) ℤ)
    (Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) : Set (Fin D → ℤ) :=
  {m | foldingVec (specialModuli M_base Γ i) m ∈ intParallelepiped (prodExcept Γ i * U i)}
/-- Definitional equation for `specialRangeA`. -/
theorem specialRangeA_def {D L : ℕ} (M_base : Matrix (Fin D) (Fin D) ℤ)
    (Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ) (i : Fin L) : specialRangeA M_base Γ U i =
      {m | foldingVec (specialModuli M_base Γ i) m ∈ intParallelepiped (prodExcept Γ i * U i)} := by
  rfl
/-- Membership characterization for `specialRangeA`. -/
@[simp, grind =] theorem mem_specialRangeA_iff {D L : ℕ} {M_base : Matrix (Fin D) (Fin D) ℤ}
    {Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ} {i : Fin L} {m : Fin D → ℤ} :
    m ∈ specialRangeA M_base Γ U i ↔
      foldingVec (specialModuli M_base Γ i) m ∈ intParallelepiped (prodExcept Γ i * U i) := by rfl
private lemma list_map_prod_eq_mul_erase {D L : ℕ} {Γ : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j)) {l₀ : Fin L} :
    ∀ {l : List (Fin L)}, l.Nodup → l₀ ∈ l → (l.map Γ).prod = Γ l₀ * ((l.erase l₀).map Γ).prod
  | [], _, hmem => nomatch hmem
  | a :: as, hnd, hmem => by
      rcases List.nodup_cons.mp hnd with ⟨_, hnd_as⟩
      by_cases hl₀a : l₀ = a; · subst hl₀a; rw [List.erase_cons_head, List.map_cons, List.prod_cons]
      · rw [List.map_cons, List.prod_cons,
          list_map_prod_eq_mul_erase hcomm hnd_as ((List.mem_cons.mp hmem).resolve_left hl₀a),
          List.erase_cons_tail (by simp [beq_iff_eq, Ne.symm hl₀a]), List.map_cons, List.prod_cons,
          ← Matrix.mul_assoc, (hcomm (Ne.symm hl₀a)).eq, Matrix.mul_assoc]

/-- For `specialModuli M_base Γ`, `R = M_base * (List.ofFn Γ).prod * U l₀` is an LCRM, factors as
`specialModuli M_base Γ l₀ * (prodExcept Γ l₀ * U l₀)`, and identifies `specialRangeA` with
`InRobustRange`. -/
theorem specialModuli_lcrm_and_range {D L : ℕ} {M_base : Matrix (Fin D) (Fin D) ℤ}
    (hM : M_base.det ≠ 0) {Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ} (hΓ : ∀ i, (Γ i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j))
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) {l₀ : Fin L} (hU : IsUnit (U l₀).det)
    (m : Fin D → ℤ) : let R := M_base * (List.ofFn Γ).prod * U l₀
    Matrix.IsLcrmFamily (specialModuli M_base Γ) R ∧
      R = specialModuli M_base Γ l₀ * (prodExcept Γ l₀ * U l₀) ∧
      (m ∈ specialRangeA M_base Γ U l₀ ↔ InRobustRange (specialModuli M_base Γ l₀) R m) := by
  intro R; have : Nonempty (Fin L) := ⟨l₀⟩
  have hfac : R = specialModuli M_base Γ l₀ * (prodExcept Γ l₀ * U l₀) := by
    dsimp only [R]; rw [List.ofFn_eq_map, list_map_prod_eq_mul_erase hcomm (List.nodup_finRange L)
      (List.mem_finRange l₀), ← prodExcept_def, specialModuli_apply]; simp only [Matrix.mul_assoc]
  exact ⟨by dsimp only [R]; rw [Matrix.mul_assoc, specialModuli_def]
            exact (Matrix.isLcrmFamily_mul_left_iff hM).mpr
              (isLcrmFamily_prod_mul_of_isUnit_det hΓ hcomm hcop hU), hfac,
    (inRobustRange_iff_foldingVec_mem (by rw [specialModuli_apply, Matrix.det_mul]
                                          exact mul_ne_zero hM (hΓ l₀)) hfac m).symm⟩

/-- Every distinct pair in `specialModuli M_base Γ` has GCLD `M_base`, real lattice `L(M_base)`,
and pairwise minimum distance `latticeMinDist ν (intMatToReal M_base)`. -/
theorem isGcld_and_pairMinDist_specialModuli {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_base : Matrix (Fin D) (Fin D) ℤ) {Γ : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) {i j : Fin L} (hne : i ≠ j) :
    (specialModuli M_base Γ i).IsGcld (specialModuli M_base Γ j) M_base ∧
      realLattice (intMatToReal (canonicalGcld (specialModuli M_base Γ i)
        (specialModuli M_base Γ j))) = realLattice (intMatToReal M_base) ∧
      pairMinDist ν (specialModuli M_base Γ i) (specialModuli M_base Γ j) =
        latticeMinDist ν (intMatToReal M_base) := by
  have hG : (specialModuli M_base Γ i).IsGcld (specialModuli M_base Γ j) M_base :=
    Matrix.isGcld_mul_left_of_isLeftCoprime M_base (hcop hne)
  exact ⟨hG, (realLattice_of_isGcld hG).symm, pairMinDist_eq_latticeMinDist_of_isGcld ν hG⟩

/-- When `2 ≤ L`, every index `i` of `specialModuli M_base Γ` is an optimal reference with
`refMinDist = maxMinDist = latticeMinDist ν (intMatToReal M_base)` and
`robustnessBound = latticeMinDist ν (intMatToReal M_base) / 4`. -/
theorem specialModuli_refMinDist_and_optimalRef {D L : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M_base : Matrix (Fin D) (Fin D) ℤ) {Γ : Fin L → Matrix (Fin D) (Fin D) ℤ}
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) (hL : 2 ≤ L) :
    (∀ i, refMinDist ν (specialModuli M_base Γ) i = latticeMinDist ν (intMatToReal M_base)) ∧
      maxMinDist ν (specialModuli M_base Γ) = latticeMinDist ν (intMatToReal M_base) ∧
      (∀ i, IsOptimalRef ν (specialModuli M_base Γ) i) ∧
      robustnessBound ν (specialModuli M_base Γ) = latticeMinDist ν (intMatToReal M_base) / 4 := by
  let M := specialModuli M_base Γ
  have hcard : 2 ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hL
  have href : ∀ i, refMinDist ν M i = latticeMinDist ν (intMatToReal M_base) := fun i ↦ by
    rcases erase_nonempty_of_two_le_card hcard i with ⟨j₀, hj₀⟩
    refine le_antisymm ((refMinDist_le_pairMinDist ν M (Finset.mem_erase.mp hj₀).1).trans_eq
      (isGcld_and_pairMinDist_specialModuli ν M_base hcop (Finset.mem_erase.mp hj₀).1.symm).2.2) ?_
    rw [refMinDist_def, le_refMinDistOn_iff ⟨j₀, hj₀⟩]; intro j _ hji; rw [← pairMinDist_def]
    exact ((isGcld_and_pairMinDist_specialModuli ν M_base hcop hji.symm).2.2).symm.le
  let i₀ : Fin L := ⟨0, by omega⟩
  have hmax : maxMinDist ν M = latticeMinDist ν (intMatToReal M_base) := by
    rw [maxMinDist_def]
    refine le_antisymm ((maxMinDistOn_le_iff ⟨i₀, Finset.mem_univ i₀⟩).mpr fun i _ ↦ ?_) ?_
    · rw [← refMinDist_def, href i]
    · simpa [← refMinDist_def, href i₀] using
        refMinDistOn_le_maxMinDistOn ν 1 M (Finset.mem_univ i₀)
  exact ⟨href, hmax, fun i ↦ isOptimalRef_iff.mpr ((href i).trans hmax.symm),
    by rw [robustnessBound_def, hmax]⟩

private lemma algo1FromCvpTerms_specialModuli_mem_intLatticeSubgroup {D L : ℕ}
    {ν : Seminorm ℝ (Fin D → ℝ)} {M_base : Matrix (Fin D) (Fin D) ℤ} (hM : M_base.det ≠ 0)
    {Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ} (hΓ : ∀ i, (Γ i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j))
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j))
    {l₀ : Fin L} (hU : IsUnit (U l₀).det) {r_tilde v : Fin L → Fin D → ℤ}
    (hv : IsAlgo1CvpChoice ν (specialModuli M_base Γ) l₀ r_tilde v) (i : Fin L) :
    algo1FromCvpTerms (specialModuli M_base Γ) (M_base * (List.ofFn Γ).prod * U l₀) l₀ v i ∈
      (specialModuli M_base Γ i).intLatticeSubgroup := by
  let b : Fin L → Fin D → ℤ := fun j ↦ if j = l₀ then 0 else v j
  have hb_mem : ∀ j, b j ∈ M_base.intLatticeSubgroup := fun j ↦ by
    dsimp only [b]; split_ifs with hjl₀; · exact M_base.intLatticeSubgroup.zero_mem
    · have hlat := (isClosestLatticePoint_iff.mp (hv.2 j hjl₀)).1
      rw [(isGcld_and_pairMinDist_specialModuli ν M_base hcop (Ne.symm hjl₀)).2.1] at hlat
      exact mem_realLattice_intMatToReal_iff.mp hlat
  let w : Fin L → Fin D → ℤ := fun j ↦ exactDivVec M_base (b j)
  choose W_hat Q hBez using fun k : Fin L ↦
    Matrix.isLeftCoprime_iff_bezout.mp (isLeftCoprime_prodExcept hcomm hcop k)
  let z₀ : Fin D → ℤ := ∑ k : Fin L, prodExcept Γ k *ᵥ (W_hat k *ᵥ w k)
  have hcons : IsConsistentCongr (specialModuli M_base Γ) b := isConsistentCongr_iff.mpr
    ⟨M_base *ᵥ z₀, fun j ↦ by
      rw [← mulVec_exactDivVec (hb_mem j), specialModuli_apply, modCongr_mul_mulVec_iff hM]
      dsimp only [z₀]; rw [← Finset.add_sum_erase Finset.univ
        (fun k ↦ prodExcept Γ k *ᵥ (W_hat k *ᵥ w k)) (Finset.mem_univ j)]
      have h1 := congrArg (· *ᵥ w j) (hBez j)
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1
      have hmain : ModCongr (Γ j) (prodExcept Γ j *ᵥ (W_hat j *ᵥ w j)) (w j) :=
        modCongr_iff.mpr (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨-(Q j *ᵥ w j), by
          rw [Matrix.mulVec_neg]; ext d; have hd := congrFun h1 d
          simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hd ⊢; omega⟩)
      have hrest : ∑ k ∈ Finset.univ.erase j, prodExcept Γ k *ᵥ (W_hat k *ᵥ w k) ∈
          (Γ j).intLatticeSubgroup := (Γ j).intLatticeSubgroup.sum_mem fun k hk ↦ by
        rcases Matrix.isLeftDivisor_iff.mp
          (isLeftDivisor_prodExcept_of_ne hcomm (Finset.ne_of_mem_erase hk).symm) with ⟨K, hK⟩
        exact Matrix.mem_intLatticeSubgroup_iff.mpr
          ⟨K *ᵥ (W_hat k *ᵥ w k), by rw [hK, ← Matrix.mulVec_mulVec]⟩
      simpa using hmain.add (modCongr_zero_iff.mpr hrest)⟩
  have hmod := mdCrtSolve_modCongr (specialModuli_lcrm_and_range hM hΓ hcomm hcop hU 0).1 hcons i
  rw [algo1FromCvpTerms_apply]; split_ifs with hil₀ <;> simpa [b, hil₀] using modCongr_iff.mp hmod

/-- **Proposition 2 (necessary and sufficient condition)** reduced directly from Theorem 1: for
`M = specialModuli M_base Γ` and `m ∈ specialRangeA M_base Γ U l₀`, Algorithm 1 recovers all
folding vectors `foldingVec (M i) m` under every valid CVP choice iff `0` is uniquely closest in
`L(M_base)` to `Δr j - Δr l₀` for all `j ≠ l₀`. -/
theorem pro2_iff_uniqueClosest {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M_base : Matrix (Fin D) (Fin D) ℤ} (hM : M_base.det ≠ 0)
    {Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ} (hΓ : ∀ i, (Γ i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j))
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) {l₀ : Fin L} (hU : IsUnit (U l₀).det)
    {m : Fin D → ℤ} (hm : m ∈ specialRangeA M_base Γ U l₀) (Δr : Fin L → Fin D → ℤ) :
    let M := specialModuli M_base Γ; let R := M_base * (List.ofFn Γ).prod * U l₀
    (∀ v, IsAlgo1CvpChoice ν M l₀ (perturbedRem M m Δr) v →
      (fun i ↦ exactDivVec (M i) (algo1FromCvpTerms M R l₀ v i)) = fun i ↦ foldingVec (M i) m) ↔
      ∀ j, j ≠ l₀ →
        IsUniqueClosestLatticePoint ν (intMatToReal M_base) (intVecToReal (Δr j - Δr l₀)) 0 := by
  intro M R
  have hM' : ∀ i, (M i).det ≠ 0 := fun i ↦ by
    change (specialModuli M_base Γ i).det ≠ 0; rw [specialModuli_apply, Matrix.det_mul]
    exact mul_ne_zero hM (hΓ i)
  obtain ⟨hR, _, hrange_iff⟩ := specialModuli_lcrm_and_range hM hΓ hcomm hcop hU m
  have hfold_eq : ∀ v, IsAlgo1CvpChoice ν M l₀ (perturbedRem M m Δr) v →
      (((fun i ↦ exactDivVec (M i) (algo1FromCvpTerms M R l₀ v i)) = fun i ↦ foldingVec (M i) m) ↔
        algo1FromCvpTerms M R l₀ v = fun i ↦ M i *ᵥ foldingVec (M i) m) := fun v hv ↦
    ⟨fun hfeq ↦ funext fun i ↦ by
      have hi := congrArg (M i *ᵥ ·) (congrFun hfeq i)
      rwa [mulVec_exactDivVec
        (algo1FromCvpTerms_specialModuli_mem_intLatticeSubgroup hM hΓ hcomm hcop hU hv i)] at hi,
     fun hteq ↦ funext fun i ↦ by rw [congrFun hteq i, exactDivVec_mulVec (hM' i)]⟩
  refine (forall_congr' fun v ↦ imp_congr_right (hfold_eq v)).trans
    ((theo1_iff_uniqueClosest hν hM' hR (hrange_iff.mp hm) Δr).trans ?_)
  exact forall_congr' fun j ↦ imp_congr_right fun hj ↦ (isUniqueClosestLatticePoint_of_isGcld
    (isGcld_and_pairMinDist_specialModuli ν M_base hcop (Ne.symm hj)).1 _ _).symm

/-- **Proposition 2 (quarter-minimum-distance sufficient condition)** reduced from Theorem 1: when
`τ < latticeMinDist ν (intMatToReal M_base) / 4`, Algorithm 1 recovers `foldingVec (M i) m` and
bounds `ν (algo1Est ... - intVecToReal m) ≤ τ`. -/
theorem pro2_of_error_lt_quarter {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M_base : Matrix (Fin D) (Fin D) ℤ} (hM : M_base.det ≠ 0)
    {Γ U : Fin L → Matrix (Fin D) (Fin D) ℤ} (hΓ : ∀ i, (Γ i).det ≠ 0)
    (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j))
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) {l₀ : Fin L} (hU : IsUnit (U l₀).det)
    {m : Fin D → ℤ} (hm : m ∈ specialRangeA M_base Γ U l₀) {Δr : Fin L → Fin D → ℤ} {τ : ℝ}
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ)
    (hτ : τ < latticeMinDist ν (intMatToReal M_base) / 4) :
    let M := specialModuli M_base Γ; let R := M_base * (List.ofFn Γ).prod * U l₀
    (∀ j, j ≠ l₀ →
      IsUniqueClosestLatticePoint ν (intMatToReal M_base) (intVecToReal (Δr j - Δr l₀)) 0) ∧
      algo1FoldingVec ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ foldingVec (M i) m) ∧
      algo1Terms ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      ν (algo1Est ν M R l₀ (perturbedRem M m Δr) - intVecToReal m) ≤ τ := by
  intro M R; have hM' : ∀ i, (M i).det ≠ 0 := fun i ↦ by
    change (specialModuli M_base Γ i).det ≠ 0; rw [specialModuli_apply, Matrix.det_mul]
    exact mul_ne_zero hM (hΓ i)
  obtain ⟨hR, _, hrange_iff⟩ := specialModuli_lcrm_and_range hM hΓ hcomm hcop hU m
  have huniqM : ∀ j, j ≠ l₀ →
      IsUniqueClosestLatticePoint ν (intMatToReal M_base) (intVecToReal (Δr j - Δr l₀)) 0 :=
    fun j _ ↦ intVecToReal_sub (Δr j) (Δr l₀) ▸
      isUniqueClosestLatticePoint_zero_of_sub_of_le_tau (herr l₀) (herr j) hτ
  obtain ⟨hterms, hfold, hest⟩ := theo1_algo1Terms_eq_of_uniqueClosest hν hM' hR (hrange_iff.mp hm)
    (fun j hj ↦ (isUniqueClosestLatticePoint_of_isGcld
      (isGcld_and_pairMinDist_specialModuli ν M_base hcop (Ne.symm hj)).1 _ _).mp (huniqM j hj))
  exact ⟨huniqM, hfold, hterms, hest τ herr⟩

/-! ### Section 5: Corollary 2 (individual remainder error bounds) and `2 × 2` witness -/

/-- **Corollary 2 (channel-dependent remainder error bounds)**: if `ν (Δr_i) ≤ τ_i` with
`τ_{l_0} < refMinDist ν M l₀ / 4` and `τ_i ≤ pairMinDist ν (M l₀) (M i) / 2 - refMinDist / 4` for
`i ≠ l₀`, Algorithm 1 recovers `M_i n_i` and `n_i` and bounds `ν (algo1Est ... - m) ≤ (∑ τ_i)/L`. -/
theorem cor3_individual_bounds {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {R : Matrix (Fin D) (Fin D) ℤ}
    (hM : ∀ i, (M i).det ≠ 0) (hR : Matrix.IsLcrmFamily M R) {l₀ : Fin L} {m : Fin D → ℤ}
    (hrange : InRobustRange (M l₀) R m) {Δr : Fin L → Fin D → ℤ} {τ : Fin L → ℝ}
    (herr : ∀ i, ν (intVecToReal (Δr i)) ≤ τ i) (hτ_ref : τ l₀ < refMinDist ν M l₀ / 4)
    (hτ_other : ∀ i, i ≠ l₀ → τ i ≤ pairMinDist ν (M l₀) (M i) / 2 - refMinDist ν M l₀ / 4) :
    (∀ j, j ≠ l₀ → IsUniqueClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0) ∧
      algo1Terms ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ M i *ᵥ foldingVec (M i) m) ∧
      algo1FoldingVec ν M R l₀ (perturbedRem M m Δr) = (fun i ↦ foldingVec (M i) m) ∧
      ν (algo1Est ν M R l₀ (perturbedRem M m Δr) - intVecToReal m) ≤
        (∑ i : Fin L, τ i) / (L : ℝ) := by
  have : NeZero L := ⟨(Fin.pos l₀).ne'⟩
  have huniq : ∀ j, j ≠ l₀ → IsUniqueClosestLatticePoint ν
      (intMatToReal (canonicalGcld (M l₀) (M j))) (intVecToReal (Δr j - Δr l₀)) 0 := fun j hj ↦ by
    have htri : ν (intVecToReal (Δr j - Δr l₀)) ≤
        ν (intVecToReal (Δr j)) + ν (intVecToReal (Δr l₀)) := by
      rw [intVecToReal_sub]
      simpa [sub_eq_add_neg] using map_add_le_add ν (intVecToReal (Δr j)) (-intVecToReal (Δr l₀))
    have := pairMinDist_eq_latticeMinDist_of_isGcld ν (isGcld_canonicalGcld (M l₀) (M j))
    have := herr j; have := herr l₀; have := hτ_other j hj
    exact isUniqueClosestLatticePoint_zero_of_lt_half (by linarith)
  obtain ⟨hterms, hfold, _⟩ := theo1_algo1Terms_eq_of_uniqueClosest hν hM hR hrange huniq
  exact ⟨huniq, hterms, hfold,
    algo1Est_def ν M R l₀ _ ▸ seminorm_robustAvgEst_sub_le_sum_div hterms herr⟩
/-- **Remark after Corollary 2**: when `IsOptimalRef ν M l₀` and `i ≠ l₀`, the channel-`i` bound
`pairMinDist ν (M l₀) (M i) / 2 - refMinDist ν M l₀ / 4` dominates `robustnessBound ν M`. -/
theorem cor3_remark_bound_ge_robustnessBound {D L : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Fin L → Matrix (Fin D) (Fin D) ℤ} {l₀ i : Fin L}
    (hopt : IsOptimalRef ν M l₀) (hi : i ≠ l₀) :
    robustnessBound ν M ≤ pairMinDist ν (M l₀) (M i) / 2 - refMinDist ν M l₀ / 4 := by
  have := hopt.robustnessBound_eq; have := refMinDist_le_pairMinDist ν M hi; linarith

/-- Concrete non-vacuity witness on non-diagonal `2 × 2` integer moduli under `l2Seminorm 2`:
`m = ![68, 25]` and nonzero errors `Δr = ![![1, 0], ![0, -1]]` jointly satisfy Theorem 1,
Proposition 2, and Corollary 2 with `1 < robustnessBound`. -/
theorem robustMdCrt_fin_two_witness :
    let M_base : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![5, 2], ![-2, 5]]
    let Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![1, 3], ![3, 1]], Matrix.of ![![1, 2], ![2, 1]]]
    let M := specialModuli M_base Γ; let R := M_base * (List.ofFn Γ).prod * 1
    let m : Fin 2 → ℤ := ![68, 25]; let Δr : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, -1]]
    Matrix.IsLcrmFamily M R ∧ IsOptimalRef (l2Seminorm 2) M 0 ∧ InRobustRange (M 0) R m ∧
      (∀ i, l2Seminorm 2 (intVecToReal (Δr i)) ≤ 1) ∧ 1 < robustnessBound (l2Seminorm 2) M ∧
      algo1FoldingVec (l2Seminorm 2) M R 0 (perturbedRem M m Δr) = (fun i ↦ foldingVec (M i) m) ∧
      l2Seminorm 2 (algo1Est (l2Seminorm 2) M R 0 (perturbedRem M m Δr) - intVecToReal m) ≤ 1 := by
  intro M_base Γ M R m Δr
  have hM : M_base.det ≠ 0 := by decide
  have hΓ : ∀ i, (Γ i).det ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
      (change Γ _ * Γ _ = Γ _ * Γ _; decide)
  have hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j) := fun i j hij ↦ by
    have h01 : (Γ 0).IsLeftCoprime (Γ 1) := Matrix.IsLeftCoprime.of_isCoprime_det ⟨1, -3, by decide⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact h01 | exact h01.symm
  have hm_spec : m ∈ specialRangeA M_base Γ (fun _ ↦ 1) 0 := by
    rw [mem_specialRangeA_iff, show m = M_base *ᵥ ![10, 9] by decide, specialModuli_apply,
      (foldingVec_and_intRemainder_mul_mulVec hM (hΓ 0) ![10, 9]).1,
      show Γ 0 = Matrix.of ![![1, 3], ![3, 1]] from rfl,
      remark_range_inequivalence_witnesses.2.2.2.2.1,
      show prodExcept Γ 0 * 1 = Γ 1 by rw [Matrix.mul_one, prodExcept_def]; decide,
      mem_intParallelepiped_iff_exists]
    exact ⟨![2 / 3, 2 / 3], fun i ↦ by fin_cases i <;> norm_num,
      by ext i; fin_cases i <;> simp [Γ, Matrix.mulVec, dotProduct] <;> norm_num⟩
  have hmin_ge : Real.sqrt 29 ≤ latticeMinDist (l2Seminorm 2) (intMatToReal M_base) := by
    obtain ⟨v, hv_mem, hv_ne, hv_eq⟩ := exists_mem_realLattice_ne_zero_eq_latticeMinDist
      (isDefinite_l2Seminorm 2) (intMatToReal_det_ne_zero_iff.mpr hM)
    rcases mem_realLattice_iff.mp hv_mem with ⟨n, rfl⟩
    have hn_pos : 1 ≤ n 0 ^ 2 + n 1 ^ 2 := by
      by_cases h0 : n 0 = 0
      · have h1 : n 1 ≠ 0 := fun h1 ↦ hv_ne (by
          rw [show n = 0 by ext i; fin_cases i <;> simp [h0, h1],
            intVecToReal_zero, Matrix.mulVec_zero])
        nlinarith [Int.one_le_abs h1, sq_abs (n 1)]
      · nlinarith [Int.one_le_abs h0, sq_abs (n 0), sq_nonneg (n 1)]
    have hsq : (29 : ℝ) ≤ l2Seminorm 2 (intMatToReal M_base *ᵥ intVecToReal n) ^ 2 := by
      rw [l2Seminorm_sq, Fin.sum_univ_two]
      simp only [M_base, intMatToReal_apply, intVecToReal_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [show (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 by exact_mod_cast hn_pos,
        show ((5 : ℤ) * (n 0 : ℝ) + (2 : ℤ) * (n 1 : ℝ)) ^ 2 +
          ((-2 : ℤ) * (n 0 : ℝ) + (5 : ℤ) * (n 1 : ℝ)) ^ 2 =
          29 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) by push_cast; ring]
    exact hv_eq ▸ Real.sqrt_le_iff.mpr ⟨apply_nonneg _ _, hsq⟩
  obtain ⟨_, _, hopt_all, hrob_eq⟩ :=
    specialModuli_refMinDist_and_optimalRef (l2Seminorm 2) M_base hcop (by decide)
  have h1_lt_rob : 1 < robustnessBound (l2Seminorm 2) M := by
    linarith [hrob_eq, show (4 : ℝ) < Real.sqrt 29 from Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]
  have herr : ∀ i, l2Seminorm 2 (intVecToReal (Δr i)) ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [Δr, l2Seminorm_apply, Fin.sum_univ_two]
  obtain ⟨hR_lcrm, _, hrange_iff⟩ :=
    specialModuli_lcrm_and_range hM hΓ hcomm hcop (U := fun _ ↦ 1) (l₀ := 0) isUnit_one m
  obtain ⟨_, _, _, hfold, hest⟩ := theo1_of_error_lt_robustnessBound (isDefinite_l2Seminorm 2)
    (fun i ↦ by rw [specialModuli_apply, Matrix.det_mul]; exact mul_ne_zero hM (hΓ i))
    hR_lcrm (hopt_all 0) (hrange_iff.mp hm_spec) herr h1_lt_rob
  exact ⟨hR_lcrm, hopt_all 0, hrange_iff.mp hm_spec, herr, h1_lt_rob, hfold, hest⟩

end Papers.arxiv_2311_11804

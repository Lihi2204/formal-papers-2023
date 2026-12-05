module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.PrpsCounterexampleHelpers
public import Papers.arxiv_2310_01918.Theorem5

import all Papers.arxiv_2310_01918.Model
import Mathlib.Probability.Independence.Integration

/-!
# PRPS Counterexample: Necessity of `m₀ / (λ_{m,r} n) → 0` (`hm0_rate`)

Constructs a Rademacher stochastic PRPS model (`k₀ = 1`) satisfying every stated assumption of
`aism.tex` Section 4 (`Theorem 5`)—including BOTH replicated `hWr_cond1` and full-`W` `hW_cond1`
with `C_W = 1`, `hW_cond2`, `hW_orth`, `hms_r`, `hξrc_pd`, and `hadd_cond`—while
`m₀ / (λ_{m,r} n) → ∞`. Shows that `theorem5_prps_theorem1`,
`theorem5_prps_theorem3_{uniform,seq,tendsto_seq,fixed_k}`, `theorem5_prps_corollary2_k_max`, and
`theorem5_prps_theorem4{,_ruvDimHat,_fixed_K,_k_max}` all fail because unaveraged non-replicated
noise blows up the estimator norm `‖est (k_hat)‖` on the unused bottom rows where `W = 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section ModelAPI
private lemma onesCol_eq (m : ℕ) : onesCol m = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
private lemma centeringPerp_eq (m : ℕ) : centeringPerp m = 1 - centeringProj m := rfl
private lemma repProj_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private lemma repPerp_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repPerp M = 1 - repProj M := rfl
private lemma negCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma negControlSubmatrix_add {m n nc : ℕ} (hnc : nc ≤ n)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc (A + B) = negControlSubmatrix hnc A + negControlSubmatrix hnc B := rfl
private lemma negControlSubmatrix_sub {m n nc : ℕ} (hnc : nc ≤ n)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc (A - B) = negControlSubmatrix hnc A - negControlSubmatrix hnc B := rfl
private lemma negControlSubmatrix_mul {m p n nc : ℕ} (hnc : nc ≤ n)
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    negControlSubmatrix hnc (A * B) = A * negControlSubmatrix hnc B := by
  ext i j; simp [negCtrl_eq, Matrix.mul_apply]
private lemma submatrix_add_id {a b n : ℕ} (f : Fin a → Fin b) (A B : Matrix (Fin b) (Fin n) ℝ) :
    (A + B).submatrix f id = A.submatrix f id + B.submatrix f id := rfl
private lemma submatrix_sub_id {a b n : ℕ} (f : Fin a → Fin b) (A B : Matrix (Fin b) (Fin n) ℝ) :
    (A - B).submatrix f id = A.submatrix f id - B.submatrix f id := rfl
private lemma submatrix_mul_id {a b p n : ℕ} (f : Fin a → Fin b) (A : Matrix (Fin b) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) : (A * B).submatrix f id = A.submatrix f id * B := by
  ext r j; simp [Matrix.mul_apply]
private lemma lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl

private lemma opNorm_one_fin_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) v
  rw [Matrix.spectralNorm_eq_l2OpNorm, show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v by
    ext i; change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ ↦ (1 : ℝ)) i = 1; simp,
    show ‖v‖ = 1 by rw [EuclideanSpace.norm_eq]; simp [v], mul_one] at hle
  exact hle

private lemma l2_opNorm_submatrix_rows_le {a b n : ℕ} {f : Fin a → Fin b}
    (hf : Function.Injective f) (A : Matrix (Fin b) (Fin n) ℝ) : ‖A.submatrix f id‖ ≤ ‖A‖ := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.spectralNorm_le_iff (norm_nonneg A)).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  have h1 : ‖(A.submatrix f id).toEuclideanLin x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin a, ‖((A.submatrix f id).toEuclideanLin x) i‖ ^ 2
        = ∑ i : Fin a, ‖(A.toEuclideanLin x) (f i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          change ‖((A.submatrix f id) *ᵥ x.ofLp) i‖ ^ 2 = ‖(A *ᵥ x.ofLp) (f i)‖ ^ 2
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ j ∈ Finset.univ.image f, ‖(A.toEuclideanLin x) j‖ ^ 2 :=
          (Finset.sum_image (f := fun j : Fin b ↦ ‖(A.toEuclideanLin x) j‖ ^ 2)
            fun _ _ _ _ h ↦ hf h).symm
      _ ≤ ∑ j : Fin b, ‖(A.toEuclideanLin x) j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa [Matrix.spectralNorm_eq_l2OpNorm] using A.norm_toEuclideanLin_le_spectralNorm x) 2)
end ModelAPI

/-! ### 1. PRPS Model Dimensions, Matrices, and Deterministic Identities -/

section Hm0Model

/-- Pseudo-sample count `s_pr(q) = q + 2`. -/
abbrev hm0CeSpr (q : ℕ) : ℕ := q + 2
/-- Pseudo-assay count `m_pa(q) = 2 * s_pr(q) = 2 * (q + 2)`. -/
abbrev hm0CeMpa (q : ℕ) : ℕ := 2 * hm0CeSpr q
/-- Real replicated sample count `s_rr(q) = q + 2`. -/
abbrev hm0CeSrr (q : ℕ) : ℕ := q + 2
/-- Real replicated assay count `m_rr(q) = 2 * s_rr(q) = 2 * (q + 2)`. -/
abbrev hm0CeMrr (q : ℕ) : ℕ := 2 * hm0CeSrr q
/-- Non-replicated assay count `s_nr(q) = 2 * (q + 2)^10`. -/
abbrev hm0CeSnr (q : ℕ) : ℕ := 2 * (q + 2) ^ 10
/-- Unused non-replicated bottom rows `s_nr'(q) = s_nr(q) - 2 * m_pa(q)`. -/
abbrev hm0CeUnusedSnr (q : ℕ) : ℕ := hm0CeSnr q - 2 * hm0CeMpa q
/-- Negative-control genes `n_c(q) = (q + 2)^4`. -/
abbrev hm0CeNc (q : ℕ) : ℕ := (q + 2) ^ 4
/-- Total genes `n(q) = 2 * (q + 2)^4`. -/
abbrev hm0CeN (q : ℕ) : ℕ := 2 * (q + 2) ^ 4

theorem hm0CeNc_le_N (q : ℕ) : hm0CeNc q ≤ hm0CeN q := by dsimp [hm0CeNc, hm0CeN]; omega

theorem hm0Ce_two_mpa_le_snr (q : ℕ) : 2 * hm0CeMpa q ≤ hm0CeSnr q := by
  have h1 : 4 ≤ (q + 2) ^ 9 :=
    (by norm_num : 4 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left (by omega) 9)
  have h2 : 4 * (q + 2) ≤ (q + 2) ^ 9 * (q + 2) := Nat.mul_le_mul_right (q + 2) h1
  have hpow : (q + 2) ^ 10 = (q + 2) ^ 9 * (q + 2) := by ring
  dsimp [hm0CeMpa, hm0CeSpr, hm0CeSnr]; omega

theorem hm0Ce_pow10_le_unusedSnr (q : ℕ) : (q + 2) ^ 10 ≤ hm0CeUnusedSnr q := by
  have h1 : 4 ≤ (q + 2) ^ 9 :=
    (by norm_num : 4 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left (by omega) 9)
  have h2 : 4 * (q + 2) ≤ (q + 2) ^ 9 * (q + 2) := Nat.mul_le_mul_right (q + 2) h1
  have hpow : (q + 2) ^ 10 = (q + 2) ^ 9 * (q + 2) := by ring
  dsimp [hm0CeUnusedSnr, hm0CeSnr, hm0CeMpa, hm0CeSpr]; omega

/-- Pseudo-assay mapping matrix `M_pr(q)`. -/
def hm0CeMpr (q : ℕ) : Matrix (Fin (hm0CeMpa q)) (Fin (hm0CeSpr q)) ℝ := pairMap (hm0CeSpr q)
theorem hm0CeMpr_def (q : ℕ) : hm0CeMpr q = pairMap (hm0CeSpr q) := by rfl

/-- Real replicated mapping matrix `M_rr(q)`. -/
def hm0CeMrrMat (q : ℕ) : Matrix (Fin (hm0CeMrr q)) (Fin (hm0CeSrr q)) ℝ := pairMap (hm0CeSrr q)
theorem hm0CeMrrMat_def (q : ℕ) : hm0CeMrrMat q = pairMap (hm0CeSrr q) := by rfl

/-- Disjoint-pair PRPS averaging matrix `A_a(q)`. -/
noncomputable def hm0CeAa (q : ℕ) : Matrix (Fin (hm0CeMpa q)) (Fin (hm0CeMrr q + hm0CeSnr q)) ℝ :=
  disjointPairAa (hm0CeMpa q) (hm0CeMrr q) (hm0CeSnr q)
theorem hm0CeAa_def (q : ℕ) :
    hm0CeAa q = disjointPairAa (hm0CeMpa q) (hm0CeMrr q) (hm0CeSnr q) := by rfl

/-- Pseudo-sample biological covariate `X_pr(q) = 1_{s_pr}`. -/
def hm0CeXpr (q : ℕ) : Matrix (Fin (hm0CeSpr q)) (Fin 1) ℝ := onesCol (hm0CeSpr q)
theorem hm0CeXpr_def (q : ℕ) : hm0CeXpr q = onesCol (hm0CeSpr q) := by rfl

/-- Initial biological covariate `X_0(q) = 1_{s_rr + s_nr}`. -/
def hm0CeX0 (q : ℕ) : Matrix (Fin (hm0CeSrr q + hm0CeSnr q)) (Fin 1) ℝ :=
  onesCol (hm0CeSrr q + hm0CeSnr q)
theorem hm0CeX0_def (q : ℕ) : hm0CeX0 q = onesCol (hm0CeSrr q + hm0CeSnr q) := by rfl

/-- Initial factor matrix `W_0(q)`: alternating `±√((q + 2) / 2)` on replicated rows and `0`
on all `s_nr` non-replicated rows. -/
noncomputable def hm0CeW0 (q : ℕ) : Matrix (Fin (hm0CeMrr q + hm0CeSnr q)) (Fin 1) ℝ :=
  stackRows (pairAlt (hm0CeSrr q) (Real.sqrt ((q + 2 : ℝ) / 2))) 0
theorem hm0CeW0_def (q : ℕ) :
    hm0CeW0 q = stackRows (pairAlt (hm0CeSrr q) (Real.sqrt ((q + 2 : ℝ) / 2))) 0 := by rfl

/-- Combined PRPS factor matrix `W(q) = prpsStack (A_a q) (W_0 q)`. -/
noncomputable def hm0CeW (q : ℕ) :
    Matrix (Fin ((hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q)) (Fin 1) ℝ :=
  prpsStack (hm0CeAa q) (hm0CeW0 q)
theorem hm0CeW_def (q : ℕ) : hm0CeW q = prpsStack (hm0CeAa q) (hm0CeW0 q) := by rfl

/-- Rademacher factor loadings `α(q) : 1 × n(q)` on slice `0`. -/
def hm0CeAlpha (q : ℕ) (ω : RademacherArraySpace) : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ :=
  rademacherMatrixSlice 0 1 (hm0CeN q) ω
theorem hm0CeAlpha_def (q : ℕ) (ω : RademacherArraySpace) :
    hm0CeAlpha q ω = rademacherMatrixSlice 0 1 (hm0CeN q) ω := by rfl
@[simp] theorem hm0CeAlpha_apply (q : ℕ) (ω : RademacherArraySpace) (a : Fin 1)
    (j : Fin (hm0CeN q)) : hm0CeAlpha q ω a j = ω (0, a.1, j.1) := by
  rw [hm0CeAlpha_def, rademacherMatrixSlice_apply]

/-- Rademacher noise matrix `ε₀(q) : m₀(q) × n(q)` on slice `1`. -/
def hm0CeEps0 (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (hm0CeMrr q + hm0CeSnr q)) (Fin (hm0CeN q)) ℝ :=
  rademacherMatrixSlice 1 (hm0CeMrr q + hm0CeSnr q) (hm0CeN q) ω
theorem hm0CeEps0_def (q : ℕ) (ω : RademacherArraySpace) :
    hm0CeEps0 q ω = rademacherMatrixSlice 1 (hm0CeMrr q + hm0CeSnr q) (hm0CeN q) ω := by rfl
@[simp] theorem hm0CeEps0_apply (q : ℕ) (ω : RademacherArraySpace)
    (i : Fin (hm0CeMrr q + hm0CeSnr q)) (j : Fin (hm0CeN q)) :
    hm0CeEps0 q ω i j = ω (1, i.1, j.1) := by
  rw [hm0CeEps0_def, rademacherMatrixSlice_apply]

/-- Initial PRPS data `Y₀(q) = W₀(q) α(q) + ε₀(q)` (`μ = 0, β = 0`). -/
noncomputable def hm0CeY0 (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (hm0CeMrr q + hm0CeSnr q)) (Fin (hm0CeN q)) ℝ :=
  hm0CeW0 q * hm0CeAlpha q ω + hm0CeEps0 q ω
theorem hm0CeY0_def (q : ℕ) (ω : RademacherArraySpace) :
    hm0CeY0 q ω = hm0CeW0 q * hm0CeAlpha q ω + hm0CeEps0 q ω := by rfl

private noncomputable abbrev hm0CeAlt (q : ℕ) : Matrix (Fin (hm0CeMrr q)) (Fin 1) ℝ :=
  pairAlt (hm0CeSrr q) (Real.sqrt ((q + 2 : ℝ) / 2))

private lemma stackRows_castAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₁) (j : Fin n) :
    stackRows A B (Fin.castAdd m₂ i) j = A i j := by
  rw [stackRows_def, Matrix.submatrix_apply, id_eq, ← finSumFinEquiv_apply_left,
    Equiv.symm_apply_apply, Matrix.fromRows_apply_inl]

private lemma stackRows_natAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₂) (j : Fin n) :
    stackRows A B (Fin.natAdd m₁ i) j = B i j := by
  rw [stackRows_def, Matrix.submatrix_apply, id_eq, ← finSumFinEquiv_apply_right,
    Equiv.symm_apply_apply, Matrix.fromRows_apply_inr]

private lemma hm0CeAa_mul_W0 (q : ℕ) : hm0CeAa q * hm0CeW0 q = 0 := by
  ext g a; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hm0CeAa_def, disjointPairAa_apply, hm0CeW0_def]
  obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i
  · rw [finSumFinEquiv_apply_left]
    have hnot : ¬ (r.1 = hm0CeMrr q + 2 * g.1 ∨ r.1 = hm0CeMrr q + (2 * g.1 + 1)) := by omega
    simp only [Fin.val_castAdd, hnot, ↓reduceIte, zero_mul]
  · rw [finSumFinEquiv_apply_right, stackRows_natAdd]; simp

private lemma hm0CeW_eq (q : ℕ) :
    hm0CeW q = stackRows (stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q))
      (0 : Matrix (Fin (hm0CeSnr q)) (Fin 1) ℝ) := by
  rw [hm0CeW_def, prpsStack_def, hm0CeAa_mul_W0, hm0CeW0_def]
  ext i j; rw [prpsAssocRow_apply]
  rcases finSumFinEquiv.surjective i with ⟨r₁ | r₃, rfl⟩
  · rcases finSumFinEquiv.surjective r₁ with ⟨r₁₁ | r₁₂, rfl⟩
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, stackRows_castAdd,
        stackRows_castAdd, show Fin.cast (Nat.add_assoc (hm0CeMpa q) (hm0CeMrr q) (hm0CeSnr q))
          (Fin.castAdd (hm0CeSnr q) (Fin.castAdd (hm0CeMrr q) r₁₁)) =
          Fin.castAdd (hm0CeMrr q + hm0CeSnr q) r₁₁ from Fin.ext rfl, stackRows_castAdd]
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, stackRows_castAdd,
        stackRows_natAdd, show Fin.cast (Nat.add_assoc (hm0CeMpa q) (hm0CeMrr q) (hm0CeSnr q))
          (Fin.castAdd (hm0CeSnr q) (Fin.natAdd (hm0CeMpa q) r₁₂)) =
          Fin.natAdd (hm0CeMpa q) (Fin.castAdd (hm0CeSnr q) r₁₂) from Fin.ext rfl,
        stackRows_natAdd, stackRows_castAdd]
  · rw [finSumFinEquiv_apply_right, stackRows_natAdd, show Fin.cast (Nat.add_assoc (hm0CeMpa q)
        (hm0CeMrr q) (hm0CeSnr q)) (Fin.natAdd (hm0CeMpa q + hm0CeMrr q) r₃) =
        Fin.natAdd (hm0CeMpa q) (Fin.natAdd (hm0CeMrr q) r₃) from Fin.ext (by simp; omega),
      stackRows_natAdd, stackRows_natAdd]

private lemma firstRows_hm0CeW_eq (q : ℕ) :
    firstRows (hm0CeW q) =
      stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q) := by
  rw [firstRows_def, hm0CeW_eq]; ext i j
  rw [Matrix.submatrix_apply, id_eq, stackRows_castAdd]

private lemma onesCol_transpose_mul_hm0CeW (q : ℕ) :
    (onesCol ((hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q))ᵀ * hm0CeW q = 0 := by
  ext z a; obtain rfl := Fin.eq_zero z; obtain rfl := Fin.eq_zero a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp_rw [Matrix.transpose_apply, onesCol_eq, Matrix.of_apply, one_mul, hm0CeW_eq]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [stackRows_castAdd, stackRows_natAdd, Matrix.zero_apply, Finset.sum_const_zero,
    zero_add, add_zero]
  have hmid : ∑ x : Fin (hm0CeMrr q), hm0CeAlt q x 0 =
      ((onesCol (2 * hm0CeSrr q))ᵀ * hm0CeAlt q) 0 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Matrix.transpose_apply, onesCol_eq, Matrix.of_apply, one_mul]
  rw [hmid, (pairAlt_props _ _).1, Matrix.zero_apply]

private lemma hm0CeMr_transpose_mul_Wr (q : ℕ) :
    (prpsMr (hm0CeMpr q) (hm0CeMrrMat q))ᵀ * firstRows (hm0CeW q) = 0 := by
  rw [prpsMr_def, firstRows_hm0CeW_eq]; ext i a
  rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.zero_apply]
  have hL : ∑ x : Fin (hm0CeMpa q), (blockDiag (hm0CeMpr q) (hm0CeMrrMat q))ᵀ i
      (Fin.castAdd (hm0CeMrr q) x) *
      stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q)
        (Fin.castAdd (hm0CeMrr q) x) a = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [stackRows_castAdd]; simp
  rw [hL, zero_add]
  obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Matrix.transpose_apply, blockDiag_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, zero_mul]
  · have hR : ∑ x : Fin (hm0CeMrr q), (blockDiag (hm0CeMpr q) (hm0CeMrrMat q))ᵀ
        (finSumFinEquiv (Sum.inr r)) (Fin.natAdd (hm0CeMpa q) x) *
        stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q)
          (Fin.natAdd (hm0CeMpa q) x) a = ((hm0CeMrrMat q)ᵀ * hm0CeAlt q) r a := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [stackRows_natAdd, Matrix.transpose_apply, Matrix.transpose_apply, blockDiag_def,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, ← finSumFinEquiv_apply_right,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
    rw [hR, hm0CeMrrMat_def, (pairAlt_props _ _).2.1, Matrix.zero_apply]

private lemma hm0CeWr_gram (q : ℕ) :
    (firstRows (hm0CeW q))ᵀ * firstRows (hm0CeW q) =
      ((q + 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [firstRows_hm0CeW_eq]
  have hgram : (stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q))ᵀ *
      stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q) =
      (hm0CeAlt q)ᵀ * hm0CeAlt q := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_add]
    have h0 : ∑ x : Fin (hm0CeMpa q), (stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ)
        (hm0CeAlt q))ᵀ a (Fin.castAdd (hm0CeMrr q) x) *
        stackRows (0 : Matrix (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q)
          (Fin.castAdd (hm0CeMrr q) x) b = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [Matrix.transpose_apply, stackRows_castAdd]; simp
    rw [h0, zero_add, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Matrix.transpose_apply, Matrix.transpose_apply]
      congr 1 <;> exact stackRows_natAdd _ _ x _
  rw [hgram, (pairAlt_props _ _).2.2.1]
  rw [show (2 * (hm0CeSrr q : ℝ)) * (Real.sqrt ((q + 2 : ℝ) / 2)) ^ 2 = (q + 2 : ℝ) ^ 2 by
    rw [Real.sq_sqrt (by positivity)]; dsimp [hm0CeSrr]; push_cast; ring]

private lemma hm0CeW_gram (q : ℕ) :
    (hm0CeW q)ᵀ * hm0CeW q = ((q + 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsplit : (hm0CeW q)ᵀ * hm0CeW q = (firstRows (hm0CeW q))ᵀ * firstRows (hm0CeW q) := by
    conv_lhs => rw [hm0CeW_eq]
    conv_rhs => rw [firstRows_hm0CeW_eq]
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hbot : ∑ x : Fin (hm0CeSnr q), (stackRows (stackRows (0 : Matrix (Fin (hm0CeMpa q))
        (Fin 1) ℝ) (hm0CeAlt q)) (0 : Matrix (Fin (hm0CeSnr q)) (Fin 1) ℝ))ᵀ a
        (Fin.natAdd (hm0CeMpa q + hm0CeMrr q) x) * stackRows (stackRows (0 : Matrix
          (Fin (hm0CeMpa q)) (Fin 1) ℝ) (hm0CeAlt q))
          (0 : Matrix (Fin (hm0CeSnr q)) (Fin 1) ℝ)
          (Fin.natAdd (hm0CeMpa q + hm0CeMrr q) x) b = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [Matrix.transpose_apply, stackRows_natAdd]; simp
    rw [hbot, add_zero, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Matrix.transpose_apply, Matrix.transpose_apply]
      congr 1 <;> exact stackRows_castAdd _ _ x _
  rw [hsplit, hm0CeWr_gram]

private lemma hm0Ce_eigs (q : ℕ) :
    let hMr := isMappingMatrix_prpsMr (isMap_pairMap (hm0CeSpr q)) (isMap_pairMap (hm0CeSrr q))
    lambdaMinWithin Nat.one_pos hMr (firstRows (hm0CeW q)) = (q + 2 : ℝ) ^ 2 ∧
    lambdaMaxTotal Nat.one_pos (firstRows (hm0CeW q)) = (q + 2 : ℝ) ^ 2 ∧
    lambdaMaxTotal Nat.one_pos (hm0CeW q) = (q + 2 : ℝ) ^ 2 ∧ ‖hm0CeW q‖ = (q + 2 : ℝ) := by
  intro hMr
  have hMr_rep : repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) * firstRows (hm0CeW q) =
      firstRows (hm0CeW q) := by
    rw [repPerp_eq, Matrix.sub_mul, Matrix.one_mul, repProj_eq, Matrix.mul_assoc,
      Matrix.mul_assoc, hm0CeMr_transpose_mul_Wr, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  have hgram_eq : (firstRows (hm0CeW q))ᵀ * repPerp (prpsMr (pairMap (hm0CeSpr q))
      (pairMap (hm0CeSrr q))) * firstRows (hm0CeW q) =
      ((q + 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change (firstRows (hm0CeW q))ᵀ * repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
        firstRows (hm0CeW q) = _
    rw [Matrix.mul_assoc, hMr_rep, hm0CeWr_gram]
  let _ : Nonempty (Fin 1) := ⟨0⟩
  have hmin : lambdaMinWithin Nat.one_pos hMr (firstRows (hm0CeW q)) = (q + 2 : ℝ) ^ 2 := by
    rw [lambdaMinWithin_eq]
    have hH := (posSemidef_transpose_mul_mul (repPerp_posSemidef hMr)
      (firstRows (hm0CeW q))).isHermitian
    refine le_antisymm ?_ (le_minEigenvalue_of_forall_dotProduct hH fun x ↦ ?_)
    · have hq := hH.minEigenvalue_mul_dotProduct_le (fun _ ↦ 1)
      have hdot : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
          ((firstRows (hm0CeW q))ᵀ * repPerp (prpsMr (pairMap (hm0CeSpr q))
            (pairMap (hm0CeSrr q))) * firstRows (hm0CeW q)) *ᵥ (fun _ ↦ 1) = (q + 2 : ℝ) ^ 2 := by
        rw [hgram_eq]; simp [dotProduct, Matrix.mulVec]
      rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = 1 by simp [dotProduct], mul_one,
        hdot] at hq
      exact hq
    · rw [hgram_eq]; simp [dotProduct, Matrix.mulVec]; ring_nf; exact le_rfl
  have hmax_wr : lambdaMaxTotal Nat.one_pos (firstRows (hm0CeW q)) = (q + 2 : ℝ) ^ 2 := by
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, hm0CeWr_gram, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), opNorm_one_fin_one, mul_one]
  have hmax_w : lambdaMaxTotal Nat.one_pos (hm0CeW q) = (q + 2 : ℝ) ^ 2 := by
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, hm0CeW_gram, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), opNorm_one_fin_one, mul_one]
  have hnorm_w : ‖hm0CeW q‖ = (q + 2 : ℝ) := by
    have hsq : ‖hm0CeW q‖ ^ 2 = (q + 2 : ℝ) ^ 2 :=
      (lambdaMaxTotal_eq_sq_l2_opNorm Nat.one_pos (hm0CeW q)).symm.trans hmax_w
    nlinarith [norm_nonneg (hm0CeW q), show (0 : ℝ) ≤ q + 2 by positivity]
  exact ⟨hmin, hmax_wr, hmax_w, hnorm_w⟩

end Hm0Model

/-! ### 2. Verification of All Theorem 5 Hypotheses Except `hm0_rate` -/

section StatedHypotheses

private lemma hm0Ce_xi_rc_and_add_cond :
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (hm0CeW q)
      let ε_rc := negControlSubmatrix (hm0CeNc_le_N q)
        (firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (hm0CeW q)
      let ε_r := firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))
      let ξ_rc := W_r * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) +
        negControlSubmatrix (hm0CeNc_le_N q) ε_r
      let ξ_rd := W_r * nonControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) +
        nonControlSubmatrix (hm0CeNc_le_N q) ε_r
      ‖(CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹ * (ξ_rd * ξ_rdᵀ) * (CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹‖)
      (fun _ ↦ 1) := by
  have hnc_top : Tendsto hm0CeNc atTop atTop := tendsto_atTop_mono (fun q ↦ show q ≤ hm0CeNc q by
    have h1 : q + 2 ≤ (q + 2) ^ 4 := le_self_pow₀ (by omega) (by omega)
    dsimp [hm0CeNc]; omega) tendsto_id
  have hinv_sq : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 2)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).pow 2
  have hmr_rate : Tendsto (fun q ↦ (hm0CeMpa q + hm0CeMrr q : ℝ) ^ 2 / (hm0CeNc q : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun q ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun q ↦ ?_)
      (by simpa only [mul_zero] using hinv_sq.const_mul (16 : ℝ))
    have hq : (0 : ℝ) < q + 2 := by positivity
    dsimp [hm0CeMpa, hm0CeSpr, hm0CeMrr, hm0CeSrr, hm0CeNc]; push_cast
    rw [div_le_iff₀ (by positivity)]
    exact le_of_eq (calc (2 * (q + 2 : ℝ) + 2 * (q + 2)) ^ 2 = 16 * (q + 2 : ℝ) ^ 2 := by ring
      _ = 16 * (q + 2 : ℝ)⁻¹ ^ 2 * (q + 2 : ℝ) ^ 4 := by field_simp [hq.ne'])
  have hmr_pos : ∀ᶠ q in atTop, 0 < hm0CeMpa q + hm0CeMrr q :=
    Eventually.of_forall fun q ↦ by dsimp [hm0CeMpa, hm0CeSpr, hm0CeMrr, hm0CeSrr]; omega
  have hnc_pos_nat : ∀ᶠ q in atTop, 0 < hm0CeNc q :=
    Eventually.of_forall fun q ↦ by dsimp [hm0CeNc]; positivity
  refine ⟨(posDef_xi_rc_and_conj_bound_rademacher 0 1 1 Nat.one_pos (by omega)
      hm0CeMpa hm0CeMrr hm0CeSnr hm0CeN hm0CeNc hm0CeNc_le_N hm0Ce_two_mpa_le_snr hmr_pos
      hnc_pos_nat hnc_top hmr_rate (fun q ↦ firstRows (hm0CeW q))).1,
    hadd_cond_rademacher 0 1 1 Nat.one_pos (by omega)
      hm0CeMpa hm0CeMrr hm0CeSnr hm0CeN hm0CeNc hm0CeNc_le_N hm0Ce_two_mpa_le_snr hmr_pos
      hnc_pos_nat hnc_top hmr_rate 2 (by norm_num) (Eventually.of_forall fun q ↦ by
        dsimp [hm0CeN, hm0CeNc]; push_cast; linarith) (fun q ↦ firstRows (hm0CeW q))⟩

/-- Every Theorem 5 hypothesis (including BOTH `hWr_cond1` and full-`W` `hW_cond1`, `hW_cond2`,
`hW_orth`, `hms_r`, `hξrc_pd`, and `hadd_cond`) holds for the `hm0Ce*` model, while
`m₀ / (λ_{m,r} n) → ∞` (so `hm0_rate` fails). -/
theorem hm0Ce_satisfies_stated_hypotheses :
    (0 < 1) ∧ (∀ q, hm0CeNc q ≤ hm0CeN q) ∧
    (∃ c_nc > 0, ∀ᶠ q in atTop, c_nc * (hm0CeN q : ℝ) ≤ (hm0CeNc q : ℝ)) ∧
    (∀ q, IsMappingMatrix (hm0CeMpr q)) ∧ (∀ q, IsMappingMatrix (hm0CeMrrMat q)) ∧
    (∀ᶠ q in atTop, IsAveragingMatrix 2 1 (hm0CeAa q)) ∧
    (∀ᶠ q in atTop, hm0CeAa q * (prpsM0 (hm0CeMrrMat q) (hm0CeSnr q) * hm0CeX0 q) =
      hm0CeMpr q * hm0CeXpr q) ∧
    Tendsto hm0CeN atTop atTop ∧
    Tendsto (fun q ↦ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) atTop atTop ∧
    (∀ᶠ q in atTop, (onesCol ((hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q))ᵀ * hm0CeW q = 0) ∧
    (∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal Nat.one_pos (firstRows (hm0CeW q)) ≤
        C_W * lambdaMinWithin Nat.one_pos (isMappingMatrix_prpsMr (isMap_pairMap (hm0CeSpr q))
          (isMap_pairMap (hm0CeSrr q))) (firstRows (hm0CeW q))) ∧
    (∃ C_W > 0, ∀ᶠ q in atTop,
      lambdaMaxTotal Nat.one_pos (hm0CeW q) ≤
        C_W * lambdaMinWithin Nat.one_pos (isMappingMatrix_prpsMr (isMap_pairMap (hm0CeSpr q))
          (isMap_pairMap (hm0CeSrr q))) (firstRows (hm0CeW q))) ∧
    Tendsto (fun q ↦ lambdaMinWithin Nat.one_pos
      (isMappingMatrix_prpsMr (isMap_pairMap (hm0CeSpr q)) (isMap_pairMap (hm0CeSrr q)))
      (firstRows (hm0CeW q))) atTop atTop ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (∀ᶠ q in atTop, IsZeroMeanCovFourthMomentCols (hm0CeAlpha q) rademacherArrayMeasure 1 1) ∧
    (∀ᶠ q in atTop, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (hm0CeEps0 q)) ∧
    (∀ᶠ q in atTop, ∀ i j, IdentDistrib (fun ω ↦ hm0CeEps0 q ω i j) id
      rademacherArrayMeasure TauCeti.Probability.rademacherMeasure) ∧
    (∀ᶠ q in atTop, ∀ ω, hm0CeY0 q ω = onesCol (hm0CeMrr q + hm0CeSnr q) *
        (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) +
      prpsM0 (hm0CeMrrMat q) (hm0CeSnr q) * hm0CeX0 q *
        (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) +
      hm0CeW0 q * hm0CeAlpha q ω + hm0CeEps0 q ω) ∧
    (∀ᶠ q in atTop, negControlSubmatrix (hm0CeNc_le_N q)
      (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) = 0) ∧
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (hm0CeW q)
      let ε_rc := negControlSubmatrix (hm0CeNc_le_N q)
        (firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef) ∧
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      let W_r := firstRows (hm0CeW q)
      let ε_r := firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))
      let ξ_rc := W_r * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) +
        negControlSubmatrix (hm0CeNc_le_N q) ε_r
      let ξ_rd := W_r * nonControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) +
        nonControlSubmatrix (hm0CeNc_le_N q) ε_r
      ‖(CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹ * (ξ_rd * ξ_rdᵀ) * (CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹‖)
      (fun _ ↦ 1) ∧
    Tendsto (fun q ↦ ((hm0CeMrr q + hm0CeSnr q : ℕ) : ℝ) /
      (lambdaMinWithin Nat.one_pos (isMappingMatrix_prpsMr (isMap_pairMap (hm0CeSpr q))
        (isMap_pairMap (hm0CeSrr q))) (firstRows (hm0CeW q)) * (hm0CeN q : ℝ))) atTop atTop := by
  refine ⟨Nat.one_pos, hm0CeNc_le_N,
    ⟨1 / 2, by norm_num, Eventually.of_forall fun q ↦ by
      dsimp [hm0CeN, hm0CeNc]; push_cast; linarith⟩,
    fun q ↦ isMap_pairMap (hm0CeSpr q), fun q ↦ isMap_pairMap (hm0CeSrr q),
    Eventually.of_forall fun q ↦ isAveragingMatrix_disjointPairAa (hm0Ce_two_mpa_le_snr q),
    Eventually.of_forall fun q ↦ by
      simpa only [hm0CeAa_def, hm0CeMrrMat_def, hm0CeX0_def, hm0CeMpr_def, hm0CeXpr_def] using
        disjointPairAa_mul_prpsM0_onesCol (hm0Ce_two_mpa_le_snr q) (isMap_pairMap (hm0CeSpr q))
          (isMap_pairMap (hm0CeSrr q)),
    tendsto_atTop_mono (fun q ↦ (show q ≤ hm0CeNc q by
      have h1 : q + 2 ≤ (q + 2) ^ 4 := le_self_pow₀ (by omega) (by omega)
      dsimp [hm0CeNc]; omega).trans (hm0CeNc_le_N q)) tendsto_id,
    tendsto_atTop_mono (fun q ↦ show q ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q) by
      dsimp [hm0CeMpa, hm0CeMrr, hm0CeSpr, hm0CeSrr]; omega) tendsto_id,
    Eventually.of_forall onesCol_transpose_mul_hm0CeW,
    ⟨1, one_pos, Eventually.of_forall fun q ↦ by
      rw [(hm0Ce_eigs q).1, (hm0Ce_eigs q).2.1, one_mul]⟩,
    ⟨1, one_pos, Eventually.of_forall fun q ↦ by
      rw [(hm0Ce_eigs q).1, (hm0Ce_eigs q).2.2.1, one_mul]⟩,
    by simp_rw [fun q ↦ (hm0Ce_eigs q).1]
       exact tendsto_atTop_mono (fun q : ℕ ↦ show (q : ℝ) ≤ (q + 2 : ℝ) ^ 2 by
         nlinarith [Nat.cast_nonneg (α := ℝ) q]) tendsto_natCast_atTop_atTop,
    Matrix.PosDef.one,
    Eventually.of_forall fun q ↦ isZeroMeanCovFourthMomentCols_rademacher 0 1 (hm0CeN q),
    Eventually.of_forall fun q ↦ rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _,
    Eventually.of_forall fun q i j ↦ identDistrib_rademacherMatrixSlice_entry 1 _ _ i j,
    Eventually.of_forall fun q ω ↦ by
      rw [hm0CeY0_def, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add],
    Eventually.of_forall fun q ↦ by ext i j; rw [negCtrl_eq]; rfl,
    hm0Ce_xi_rc_and_add_cond.1, hm0Ce_xi_rc_and_add_cond.2,
    tendsto_atTop_mono (fun q ↦ ?_) tendsto_natCast_atTop_atTop⟩
  rw [(hm0Ce_eigs q).1]
  have hq : (0 : ℝ) < q + 2 := by positivity
  have hpow : (q : ℝ) ≤ (q + 2 : ℝ) ^ 4 :=
    (by linarith : (q : ℝ) ≤ q + 2).trans (le_self_pow₀ (by linarith) (by omega))
  dsimp [hm0CeMrr, hm0CeSrr, hm0CeSnr, hm0CeN]; push_cast; rw [le_div_iff₀ (by positivity)]
  have hmul : (q : ℝ) * ((q + 2 : ℝ) ^ 2 * (2 * (q + 2 : ℝ) ^ 4)) ≤
      (q + 2 : ℝ) ^ 4 * (2 * (q + 2 : ℝ) ^ 6) :=
    mul_le_mul hpow (le_of_eq (by ring)) (by positivity) (by positivity)
  nlinarith [show (q + 2 : ℝ) ^ 4 * (2 * (q + 2 : ℝ) ^ 6) = 2 * (q + 2 : ℝ) ^ 10 by ring]

end StatedHypotheses

/-! ### 3. Failure of PRPS Theorems 1, 3, 4 and Corollary 2 When `hm0_rate` Fails -/

section Refutation

private def hm0CeIUn (q : ℕ) (r : Fin (hm0CeUnusedSnr q)) : Fin (hm0CeMrr q + hm0CeSnr q) :=
  ⟨hm0CeMrr q + (2 * hm0CeMpa q + r.1), by
    have hr := r.2; have hle := hm0Ce_two_mpa_le_snr q
    dsimp [hm0CeUnusedSnr] at hr; omega⟩
private lemma hm0CeIUn_val (q : ℕ) (r : Fin (hm0CeUnusedSnr q)) :
    (hm0CeIUn q r).1 = hm0CeMrr q + (2 * hm0CeMpa q + r.1) := rfl

private def hm0CeIBot (q : ℕ) (r : Fin (hm0CeUnusedSnr q)) :
    Fin ((hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q) :=
  ⟨(hm0CeMpa q + hm0CeMrr q) + (2 * hm0CeMpa q + r.1), by
    have hr := r.2; have hle := hm0Ce_two_mpa_le_snr q
    dsimp [hm0CeUnusedSnr] at hr; omega⟩
private lemma hm0CeIBot_val (q : ℕ) (r : Fin (hm0CeUnusedSnr q)) :
    (hm0CeIBot q r).1 = (hm0CeMpa q + hm0CeMrr q) + (2 * hm0CeMpa q + r.1) := rfl

private lemma hm0CeIUn_inj (q : ℕ) : Function.Injective (hm0CeIUn q) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; rw [hm0CeIUn_val, hm0CeIUn_val] at hv; omega)

private lemma hm0CeIBot_inj (q : ℕ) : Function.Injective (hm0CeIBot q) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; rw [hm0CeIBot_val, hm0CeIBot_val] at hv; omega)

private lemma submatrix_hm0CeIBot_prpsStack {n : ℕ} (q : ℕ)
    (Z₀ : Matrix (Fin (hm0CeMrr q + hm0CeSnr q)) (Fin n) ℝ) :
    (prpsStack (hm0CeAa q) Z₀).submatrix (hm0CeIBot q) id = Z₀.submatrix (hm0CeIUn q) id := by
  ext r j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, prpsStack_def, prpsAssocRow_apply]
  have hcast : Fin.cast (Nat.add_assoc (hm0CeMpa q) (hm0CeMrr q) (hm0CeSnr q)) (hm0CeIBot q r) =
      Fin.natAdd (hm0CeMpa q) (hm0CeIUn q r) :=
    Fin.ext (by simp [hm0CeIBot_val, hm0CeIUn_val]; omega)
  rw [hcast, stackRows_natAdd]

private lemma submatrix_hm0CeIBot_hm0CeW (q : ℕ) :
    (hm0CeW q).submatrix (hm0CeIBot q) id = 0 := by
  rw [hm0CeW_def, submatrix_hm0CeIBot_prpsStack]
  ext r a; rw [Matrix.submatrix_apply, id_eq, Matrix.zero_apply, hm0CeW0_def]
  have hcast : hm0CeIUn q r = Fin.natAdd (hm0CeMrr q) ⟨2 * hm0CeMpa q + r.1, by
      have hr := r.2; have hle := hm0Ce_two_mpa_le_snr q
      dsimp [hm0CeUnusedSnr] at hr; omega⟩ := Fin.ext (by simp [hm0CeIUn_val])
  rw [hcast, stackRows_natAdd]; rfl

private lemma hm0Ce_unused_gram_wp :
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      let eps0cUn := (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix
        (hm0CeIUn q) id
      (eps0cUnᵀ * eps0cUn - ((hm0CeUnusedSnr q : ℝ) / 2) •
        (1 : Matrix (Fin (hm0CeNc q)) (Fin (hm0CeNc q)) ℝ)).PosSemidef := by
  let Z : ∀ q, RademacherArraySpace → Matrix (Fin (hm0CeNc q)) (Fin (hm0CeUnusedSnr q)) ℝ :=
    fun q ω ↦ ((negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix (hm0CeIUn q) id)ᵀ
  have hZ_iid : ∀ q, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (Z q) := fun q ↦ by
    have heq : Z q = fun ω ↦ ((hm0CeEps0 q ω).submatrix (hm0CeIUn q)
        (fun a : Fin (hm0CeNc q) ↦ ⟨a.1, lt_of_lt_of_le a.2 (hm0CeNc_le_N q)⟩))ᵀ := by
      ext ω a r; rfl
    rw [heq]
    exact ((rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries 1 _ _).submatrix
      (hm0CeIUn_inj q) fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)).transpose
  have hZ_iid' := fun q ↦ (isIIDZeroMeanFourthMomentEntries_def rademacherArrayMeasure (Z q)).mp
    (hZ_iid q)
  have hZ_std : ∀ q, IsStandardizedFourthMomentMatrix (hm0CeEps0 q) rademacherArrayMeasure 1 :=
    fun q ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice 1 _ _
  have hrc : Tendsto (fun q ↦ (hm0CeNc q : ℝ) ^ 2 / (hm0CeUnusedSnr q : ℝ)) atTop (𝓝 0) := by
    have hinv_sq : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 2)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).pow 2
    refine squeeze_zero (fun q ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun q ↦ ?_)
      hinv_sq
    have hq : (0 : ℝ) < q + 2 := by positivity
    have h10 : (q + 2 : ℝ) ^ 10 ≤ (hm0CeUnusedSnr q : ℝ) := by
      exact_mod_cast hm0Ce_pow10_le_unusedSnr q
    calc (hm0CeNc q : ℝ) ^ 2 / (hm0CeUnusedSnr q : ℝ)
        ≤ (q + 2 : ℝ) ^ 8 / (q + 2 : ℝ) ^ 10 := by
          refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h10).trans_eq ?_
          dsimp [hm0CeNc]; push_cast; ring
      _ = ((q : ℝ) + 2)⁻¹ ^ 2 := by field_simp [hq.ne']
  have hrg := (rowGram_sub_diag_wp (fun q ↦ (hZ_iid' q).1)
    (fun q a r ↦ by
      change Measurable fun ω ↦
        hm0CeEps0 q ω (hm0CeIUn q r) ⟨a.1, lt_of_lt_of_le a.2 (hm0CeNc_le_N q)⟩
      simp only [hm0CeEps0_apply]; exact measurable_pi_apply _)
    (fun q a r ↦ (hZ_iid' q).2.2.2.2 a r) (fun q a r ↦ (hZ_iid' q).2.2.2.1 a r)
    (fun q a r ↦ (hZ_std q).integral_sq_entry (hm0CeIUn q r)
      ⟨a.1, lt_of_lt_of_le a.2 (hm0CeNc_le_N q)⟩)
    (fun q a r ↦ (hZ_std q).integral_pow_four_entry_le (hm0CeIUn q r)
      ⟨a.1, lt_of_lt_of_le a.2 (hm0CeNc_le_N q)⟩)
    (d := fun _ _ ↦ (1 : ℝ)) (d_min := 1) (M₄ := 1) (fun _ _ ↦ le_rfl) hrc
    (Eventually.of_forall fun q ↦ lt_of_lt_of_le (by positivity) (hm0Ce_pow10_le_unusedSnr q))).2
    (1 / 2 : ℝ) (by norm_num)
  refine hrg.mono (Eventually.of_forall fun q ω hpsd ↦ ?_)
  have heps_eq : Z q ω * (Z q ω)ᵀ =
      ((negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix (hm0CeIUn q) id)ᵀ *
        (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix (hm0CeIUn q) id := by
    dsimp only [Z]; rw [Matrix.transpose_transpose]
  have hhalf : (1 - 1 / 2 : ℝ) * (hm0CeUnusedSnr q : ℝ) = (hm0CeUnusedSnr q : ℝ) / 2 := by ring
  dsimp only; rwa [heps_eq, hhalf] at hpsd

private lemma sum_prpsStack_col {m_pa m_rr s_nr n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) (j : Fin n) :
    ∑ i : Fin ((m_pa + m_rr) + s_nr), prpsStack A_a Z₀ i j =
      ∑ i₀ : Fin (m_rr + s_nr), (1 + ∑ g : Fin m_pa, A_a g i₀) * Z₀ i₀ j := by
  have h1 : ∑ i : Fin ((m_pa + m_rr) + s_nr), prpsStack A_a Z₀ i j =
      ∑ i : Fin (m_pa + (m_rr + s_nr)), stackRows (A_a * Z₀) Z₀ i j := by
    rw [← (finCongr (Nat.add_assoc m_pa m_rr s_nr)).sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [prpsStack_def, prpsAssocRow_apply]; rfl
  rw [h1, Fin.sum_univ_add]; simp_rw [stackRows_castAdd, stackRows_natAdd, Matrix.mul_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i₀ _ ↦ by rw [← Finset.sum_mul]; ring

private lemma negControlSubmatrix_prpsStack {m_pa m_rr s_nr n n_c : ℕ} (hnc : n_c ≤ n)
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    negControlSubmatrix hnc (prpsStack A_a Z₀) =
      prpsStack A_a (negControlSubmatrix hnc Z₀) := by
  ext i j
  rw [negCtrl_eq, Matrix.of_apply, prpsStack_def, prpsStack_def, prpsAssocRow_apply,
    prpsAssocRow_apply]
  obtain ⟨r | r, hr⟩ := finSumFinEquiv.surjective (Fin.cast (Nat.add_assoc m_pa m_rr s_nr) i)
  · rw [← hr, finSumFinEquiv_apply_left, stackRows_castAdd, stackRows_castAdd]
    simp [Matrix.mul_apply, negCtrl_eq]
  · rw [← hr, finSumFinEquiv_apply_right, stackRows_natAdd, stackRows_natAdd, negCtrl_eq,
      Matrix.of_apply]

private lemma prpsStack_add {m_pa m_rr s_nr n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₁ Z₂ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    prpsStack A_a (Z₁ + Z₂) = prpsStack A_a Z₁ + prpsStack A_a Z₂ := by
  ext i j; rw [Matrix.add_apply, prpsStack_def, prpsStack_def, prpsStack_def,
    prpsAssocRow_apply, prpsAssocRow_apply, prpsAssocRow_apply]
  obtain ⟨r | r, hr⟩ := finSumFinEquiv.surjective (Fin.cast (Nat.add_assoc m_pa m_rr s_nr) i)
  · rw [← hr, finSumFinEquiv_apply_left, stackRows_castAdd, stackRows_castAdd, stackRows_castAdd,
      Matrix.mul_add, Matrix.add_apply]
  · rw [← hr, finSumFinEquiv_apply_right, stackRows_natAdd, stackRows_natAdd, stackRows_natAdd,
      Matrix.add_apply]

private lemma prpsStack_mul {m_pa m_rr s_nr p n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    prpsStack A_a (Z₀ * B) = prpsStack A_a Z₀ * B := by
  have hmul : stackRows (A_a * (Z₀ * B)) (Z₀ * B) = stackRows (A_a * Z₀) Z₀ * B := by
    rw [← Matrix.mul_assoc]; ext i j
    obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [stackRows_def, Matrix.mul_apply]
  rw [prpsStack_def, prpsStack_def, hmul]; ext i j
  simp [Matrix.mul_apply, prpsAssocRow_apply]

private lemma hm0Ce_centeringProj_bot_isLittleO :
    IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(centeringProj ((hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q) *
        negControlSubmatrix (hm0CeNc_le_N q)
          (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))).submatrix (hm0CeIBot q) id‖)
      (fun q ↦ (q + 2 : ℝ) ^ 5) := by
  let m : ℕ → ℕ := fun q ↦ (hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q
  let m₀ : ℕ → ℕ := fun q ↦ hm0CeMrr q + hm0CeSnr q
  let c : ∀ q, Fin (m₀ q) → ℝ := fun q i₀ ↦ 1 + ∑ g : Fin (hm0CeMpa q), hm0CeAa q g i₀
  let ε_c := fun q ω ↦
    negControlSubmatrix (hm0CeNc_le_N q) (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))
  let ε_0c := fun q ω ↦ negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)
  have hc_bd : ∀ q i₀, (c q i₀) ^ 2 ≤ 4 := fun q i₀ ↦ by
    have hsum_nn : 0 ≤ ∑ g : Fin (hm0CeMpa q), hm0CeAa q g i₀ := Finset.sum_nonneg fun g _ ↦ by
      rw [hm0CeAa_def, disjointPairAa_apply]; split_ifs <;> norm_num
    have hsum_le : ∑ g : Fin (hm0CeMpa q), hm0CeAa q g i₀ ≤ 1 / 2 := by
      by_cases hi : hm0CeMrr q ≤ i₀.1 ∧ (i₀.1 - hm0CeMrr q) / 2 < hm0CeMpa q
      · let g₀ : Fin (hm0CeMpa q) := ⟨(i₀.1 - hm0CeMrr q) / 2, hi.2⟩
        rw [Finset.sum_eq_single g₀ (fun g _ hg ↦ by
          rw [hm0CeAa_def, disjointPairAa_apply]
          have hne : ¬ (i₀.1 = hm0CeMrr q + 2 * g.1 ∨ i₀.1 = hm0CeMrr q + (2 * g.1 + 1)) :=
            fun h ↦ hg (Fin.ext (by rcases h with h | h <;> (dsimp [g₀]; omega)))
          simp [hne]) (fun h ↦ absurd (Finset.mem_univ g₀) h), hm0CeAa_def, disjointPairAa_apply]
        split_ifs <;> norm_num
      · rw [Finset.sum_eq_zero fun g _ ↦ by
          rw [hm0CeAa_def, disjointPairAa_apply]
          have hne : ¬ (i₀.1 = hm0CeMrr q + 2 * g.1 ∨ i₀.1 = hm0CeMrr q + (2 * g.1 + 1)) :=
            fun h ↦ hi ⟨by omega, by omega⟩
          simp [hne]]; norm_num
    have hc1 : 1 ≤ c q i₀ := by dsimp [c]; linarith
    have hc2 : c q i₀ ≤ 2 := by dsimp [c]; linarith
    nlinarith
  have hfrob_eq : ∀ q ω,
      frobNormSq ((centeringProj (m q) * ε_c q ω).submatrix (hm0CeIBot q) id) =
        ((hm0CeUnusedSnr q : ℝ) * ((m q : ℝ)⁻¹) ^ 2) * ∑ j : Fin (hm0CeNc q),
          ∑ i₁ : Fin (m₀ q), ∑ i₂ : Fin (m₀ q),
            (c q i₁ * c q i₂) * (ε_0c q ω i₁ j * ε_0c q ω i₂ j) := fun q ω ↦ by
    have hentry : ∀ (r : Fin (hm0CeUnusedSnr q)) (j : Fin (hm0CeNc q)),
        ((centeringProj (m q) * ε_c q ω).submatrix (hm0CeIBot q) id) r j =
          (m q : ℝ)⁻¹ * ∑ i₀ : Fin (m₀ q), c q i₀ * ε_0c q ω i₀ j := fun r j ↦ by
      rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      simp_rw [centeringProj_apply, ← Finset.mul_sum, show ε_c q ω =
        prpsStack (hm0CeAa q) (ε_0c q ω) from negControlSubmatrix_prpsStack _ _ _]
      rw [sum_prpsStack_col]
    rw [frobNormSq_eq_sum_sq]
    calc ∑ r : Fin (hm0CeUnusedSnr q), ∑ j : Fin (hm0CeNc q),
            (((centeringProj (m q) * ε_c q ω).submatrix (hm0CeIBot q) id) r j) ^ 2
        = ∑ _r : Fin (hm0CeUnusedSnr q), ∑ j : Fin (hm0CeNc q),
            ((m q : ℝ)⁻¹) ^ 2 * (∑ i₀ : Fin (m₀ q), c q i₀ * ε_0c q ω i₀ j) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hentry r j, mul_pow]
      _ = ((hm0CeUnusedSnr q : ℝ) * ((m q : ℝ)⁻¹) ^ 2) * ∑ j : Fin (hm0CeNc q),
            ∑ i₁ : Fin (m₀ q), ∑ i₂ : Fin (m₀ q),
              (c q i₁ * c q i₂) * (ε_0c q ω i₁ j * ε_0c q ω i₂ j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, ← mul_assoc]
          refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have hint_pair : ∀ q (j : Fin (hm0CeNc q)) (i₁ i₂ : Fin (m₀ q)),
      Integrable (fun ω ↦ (c q i₁ * c q i₂) * (ε_0c q ω i₁ j * ε_0c q ω i₂ j))
        rademacherArrayMeasure := fun q j i₁ i₂ ↦ by
    let j' : Fin (hm0CeN q) := ⟨j.1, lt_of_lt_of_le j.2 (hm0CeNc_le_N q)⟩
    refine Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _
    · refine ((measurable_pi_apply (1, i₁.1, j'.1)).mul
        (measurable_pi_apply (1, i₂.1, j'.1))).aestronglyMeasurable.congr
        (ae_of_all _ fun ω ↦ ?_)
      simp [ε_0c, negCtrl_eq, hm0CeEps0_apply, j']
    · filter_upwards [ae_sq_rademacherMatrixSlice_eq_one 1 (m₀ q) (hm0CeN q) i₁ j',
        ae_sq_rademacherMatrixSlice_eq_one 1 (m₀ q) (hm0CeN q) i₂ j'] with ω h1 h2
      have h1' : |ε_0c q ω i₁ j| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; simpa [ε_0c, negCtrl_eq, hm0CeEps0_def, j'] using h1.le
      have h2' : |ε_0c q ω i₂ j| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; simpa [ε_0c, negCtrl_eq, hm0CeEps0_def, j'] using h2.le
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1' h2' (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hbigO : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(centeringProj (m q) * ε_c q ω).submatrix (hm0CeIBot q) id‖)
      (fun q ↦ (q + 2 : ℝ) ^ 2) := by
    refine isBigOInProb_of_sq_le_integrable
      (g := fun q ω ↦ frobNormSq ((centeringProj (m q) * ε_c q ω).submatrix (hm0CeIBot q) id))
      (C := 4) (Eventually.of_forall fun _ _ ↦ frobNormSq_nonneg _)
      (Eventually.of_forall fun q ω ↦
        (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_sqrt_frobNormSq _) 2).trans_eq
          (Real.sq_sqrt (frobNormSq_nonneg _)))
      (Eventually.of_forall fun q ↦ by
        simp_rw [hfrob_eq]; exact (integrable_finsetSum _ fun j _ ↦
          integrable_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
            hint_pair q j i₁ i₂).const_mul _)
      (Eventually.of_forall fun q ↦ ?_)
    have hZ := isStandardizedFourthMomentMatrix_rademacherMatrixSlice 1 (m₀ q) (hm0CeN q)
    have hterm : ∀ (j : Fin (hm0CeNc q)) (i₁ i₂ : Fin (m₀ q)),
        ∫ ω, (c q i₁ * c q i₂) * (ε_0c q ω i₁ j * ε_0c q ω i₂ j) ∂rademacherArrayMeasure =
          if i₁ = i₂ then (c q i₁) ^ 2 else 0 := fun j i₁ i₂ ↦ by
      rw [integral_const_mul]
      let j' : Fin (hm0CeN q) := ⟨j.1, lt_of_lt_of_le j.2 (hm0CeNc_le_N q)⟩
      by_cases heq : i₁ = i₂
      · subst heq
        have hsq : (fun ω ↦ ε_0c q ω i₁ j * ε_0c q ω i₁ j) =
            fun ω ↦ (rademacherMatrixSlice 1 (m₀ q) (hm0CeN q) ω i₁ j') ^ 2 := by
          ext ω; simp [ε_0c, negCtrl_eq, hm0CeEps0_def, j', sq]
        rw [hsq, hZ.integral_sq_entry i₁ j', mul_one, ← sq]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm
      · have hne : (i₁, j') ≠ (i₂, j') := fun h ↦ heq (Prod.mk.inj h).1
        have hmul_eq : (fun ω ↦ ε_0c q ω i₁ j * ε_0c q ω i₂ j) = fun ω ↦
            rademacherMatrixSlice 1 (m₀ q) (hm0CeN q) ω i₁ j' *
            rademacherMatrixSlice 1 (m₀ q) (hm0CeN q) ω i₂ j' := by
          ext ω; simp [ε_0c, negCtrl_eq, hm0CeEps0_def, j']
        rw [hmul_eq, ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
            (hZ.iIndepFun.indepFun hne) (hZ.integrable_entry i₁ j').aestronglyMeasurable
            (hZ.integrable_entry i₂ j').aestronglyMeasurable, hZ.integral_entry i₁ j', zero_mul,
          mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    simp_rw [hfrob_eq]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ hint_pair q j i₁ i₂]
    simp_rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      hint_pair q _ i₁ i₂, integral_finsetSum _ fun i₂ _ ↦ hint_pair q _ _ i₂, hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hinner : ∀ _j : Fin (hm0CeNc q), ∑ i₁ : Fin (m₀ q), (c q i₁) ^ 2 ≤ 4 * (m₀ q : ℝ) :=
      fun _ ↦ (Finset.sum_le_sum fun i₁ _ ↦ hc_bd q i₁).trans_eq (by simp [mul_comm])
    have hsum_bd : ∑ _j : Fin (hm0CeNc q), ∑ i₁ : Fin (m₀ q), (c q i₁) ^ 2 ≤
        (hm0CeNc q : ℝ) * (4 * (m₀ q : ℝ)) :=
      (Finset.sum_le_sum fun j _ ↦ hinner j).trans_eq (by simp)
    have hmq_pos : (0 : ℝ) < m q := by dsimp [m, hm0CeSnr]; positivity
    have hun_le_m : (hm0CeUnusedSnr q : ℝ) ≤ (m q : ℝ) := by
      exact_mod_cast (by dsimp [m, hm0CeUnusedSnr]; omega : hm0CeUnusedSnr q ≤ m q)
    have hm0_le_m : (m₀ q : ℝ) ≤ (m q : ℝ) := by
      exact_mod_cast (by dsimp [m, m₀]; omega : m₀ q ≤ m q)
    calc (hm0CeUnusedSnr q : ℝ) * ((m q : ℝ)⁻¹) ^ 2 *
            ∑ j : Fin (hm0CeNc q), ∑ i₁ : Fin (m₀ q), (c q i₁) ^ 2
        ≤ (hm0CeUnusedSnr q : ℝ) * ((m q : ℝ)⁻¹) ^ 2 * ((hm0CeNc q : ℝ) * (4 * (m₀ q : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 4 * (hm0CeNc q : ℝ) * (((hm0CeUnusedSnr q : ℝ) * (m₀ q : ℝ)) * ((m q : ℝ)⁻¹) ^ 2) :=
          by ring
      _ ≤ 4 * (hm0CeNc q : ℝ) * (((m q : ℝ) * (m q : ℝ)) * ((m q : ℝ)⁻¹) ^ 2) := by gcongr
      _ = 4 * ((q + 2 : ℝ) ^ 2) ^ 2 := by
          rw [show (m q : ℝ) * (m q : ℝ) * ((m q : ℝ)⁻¹) ^ 2 = 1 by field_simp [hmq_pos.ne']]
          dsimp [hm0CeNc]; push_cast; ring
  have hinv_cube : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 2)⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).pow 3
  refine (hbigO.mono (C := 1) (Eventually.of_forall fun q ↦ ?_)).mul_tendsto_zero hinv_cube
  have hq : (0 : ℝ) < q + 2 := by positivity
  rw [one_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
  exact le_of_eq (by field_simp [hq.ne'])

private lemma hm0Ce_alpha_opNorm_ae (q : ℕ) :
    ∀ᵐ ω ∂rademacherArrayMeasure, ‖hm0CeW q * hm0CeAlpha q ω‖ ≤ 2 * (q + 2 : ℝ) ^ 3 := by
  filter_upwards [ae_all_iff.mpr fun j ↦
    ae_sq_rademacherMatrixSlice_eq_one 0 1 (hm0CeN q) 0 j] with ω hω
  have haat : hm0CeAlpha q ω * (hm0CeAlpha q ω)ᵀ =
      (hm0CeN q : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b
    change ∑ j : Fin (hm0CeN q), rademacherMatrixSlice 0 1 (hm0CeN q) ω 0 j *
      rademacherMatrixSlice 0 1 (hm0CeN q) ω 0 j = (hm0CeN q : ℝ) * 1
    simp_rw [← sq, hω]; simp
  have hα_sq : ‖hm0CeAlpha q ω‖ ^ 2 ≤ (2 * (q + 2 : ℝ) ^ 2) ^ 2 := by
    rw [← l2_opNorm_mul_transpose_self, haat, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), opNorm_one_fin_one, mul_one]
    dsimp [hm0CeN]; push_cast; nlinarith [sq_nonneg (q + 2 : ℝ)]
  exact (l2_opNorm_mul_le _ _).trans (by
    rw [(hm0Ce_eigs q).2.2.2]
    exact (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hα_sq (by positivity))
      (by positivity)).trans_eq (by ring))

private lemma prps_negControl_ruvEstimate {m_r s_r s_nr n n_c k : ℕ} (hnc : n_c ≤ n)
    (hk_r : k ≤ m_r) {M_r : Matrix (Fin m_r) (Fin s_r) ℝ}
    {Y : Matrix (Fin (m_r + s_nr)) (Fin n) ℝ}
    {U_r : Matrix (Fin m_r) (Fin m_r) ℝ} {d_r : Fin m_r → ℝ}
    (hU_r : IsRuvEigendecomp
      (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r) U_r d_r) :
    let U := blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
    let Y_c := negControlSubmatrix hnc Y; let Y_r := firstRows Y
    let Y_rc := negControlSubmatrix hnc Y_r; let U_rk := firstCols U_r hk_r
    negControlSubmatrix hnc (ruvEstimate hnc U k Y) =
      centeringPerp (m_r + s_nr) * Y_c * projMat (Y_rcᵀ * U_rk) := by
  dsimp only
  have hS_psd : (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r).PosSemidef := by
    simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
      posSemidef_mul_transpose (repPerp M_r * firstRows Y)
  have hd_nn : ∀ i : Fin m_r, 0 ≤ d_r i := fun i ↦
    (hU_r.diag_eq_eigenvalues₀ hS_psd.isHermitian i).symm ▸
      hS_psd.eigenvalues₀_nonneg ⟨i.1, by simp⟩
  have hred := (prps_eigendecomp_and_estimator_reduction hnc hk_r hU_r hd_nn Y).2.2.2.2
  rw [← ruvEstimate_eq_of_le (hk_r.trans (Nat.le_add_right _ _))] at hred
  have hL := congrArg (fun Z ↦ Z.submatrix id Sum.inl) hred
  rw [Matrix.mul_fromCols] at hL
  rw [show centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
      projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r) =
      (Matrix.fromCols (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
          projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r))
        (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
          crossProjMat (negControlSubmatrix hnc (firstRows Y))
            (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r))).submatrix
        id Sum.inl by ext; simp, ← hL]
  ext i j; simp [show splitFinEquiv hnc (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ from
    Fin.ext (by simp [splitFinEquiv_def]), negCtrl_eq]

private lemma hm0Ce_eps0_pk_lb (q : ℕ) (ω : RademacherArraySpace)
    (U_r : Matrix (Fin (hm0CeMpa q + hm0CeMrr q)) (Fin (hm0CeMpa q + hm0CeMrr q)) ℝ)
    (d_r : Fin (hm0CeMpa q + hm0CeMrr q) → ℝ)
    (hU_r : IsRuvEigendecomp
      (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
        firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) *
        (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))ᵀ *
        repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)))
      U_r d_r)
    (k : ℕ) (hk1 : 1 ≤ k) (hk_ms : k ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q))
    (hxi :
      let W_r := firstRows (hm0CeW q)
      let ε_rc := negControlSubmatrix (hm0CeNc_le_N q)
        (firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef)
    (hpsd :
      let eps0cUn := (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix
        (hm0CeIUn q) id
      (eps0cUnᵀ * eps0cUn - ((hm0CeUnusedSnr q : ℝ) / 2) •
        (1 : Matrix (Fin (hm0CeNc q)) (Fin (hm0CeNc q)) ℝ)).PosSemidef) :
    let hk_r := hk_ms.trans (Nat.sub_le _ _)
    let Y_rc := negControlSubmatrix (hm0CeNc_le_N q)
      (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))
    let P_k := projMat (Y_rcᵀ * firstCols U_r hk_r)
    let eps0cUn := (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix
      (hm0CeIUn q) id
    ‖P_k‖ = 1 ∧ (1 / 2 : ℝ) * (q + 2 : ℝ) ^ 5 ≤ ‖eps0cUn * P_k‖ := by
  let m_r := hm0CeMpa q + hm0CeMrr q
  let Y := prpsStack (hm0CeAa q) (hm0CeY0 q ω)
  have hk_r : k ≤ m_r := hk_ms.trans (Nat.sub_le _ _)
  let M_r := prpsMr (hm0CeMpr q) (hm0CeMrrMat q)
  have hM_r : IsMappingMatrix M_r := isMappingMatrix_prpsMr (isMap_pairMap _) (isMap_pairMap _)
  have hA_a : IsAveragingMatrix 2 1 (hm0CeAa q) :=
    isAveragingMatrix_disjointPairAa (hm0Ce_two_mpa_le_snr q)
  have hAa : hm0CeAa q * (prpsM0 (hm0CeMrrMat q) (hm0CeSnr q) * hm0CeX0 q) =
      hm0CeMpr q * hm0CeXpr q := by
    simpa only [hm0CeAa_def, hm0CeMrrMat_def, hm0CeX0_def, hm0CeMpr_def, hm0CeXpr_def] using
      disjointPairAa_mul_prpsM0_onesCol (hm0Ce_two_mpa_le_snr q) (isMap_pairMap _)
        (isMap_pairMap _)
  have hY0 : hm0CeY0 q ω = onesCol (hm0CeMrr q + hm0CeSnr q) *
        (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) +
      prpsM0 (hm0CeMrrMat q) (hm0CeSnr q) * hm0CeX0 q *
        (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) +
      hm0CeW0 q * hm0CeAlpha q ω + hm0CeEps0 q ω := by
    rw [hm0CeY0_def, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add]
  have hYr : firstRows Y = onesCol m_r * (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) +
      M_r * firstRows (prpsX (hm0CeXpr q) (hm0CeX0 q)) *
        (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) +
      (firstRows (hm0CeW q) * hm0CeAlpha q ω +
        firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))) := by
    simpa only [Y, hm0CeW_def, add_assoc] using firstRows_prpsStack_Y0_eq hY0 hA_a hAa
  let ξ_r := firstRows (hm0CeW q) * hm0CeAlpha q ω +
    firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))
  have hξ_sub : negControlSubmatrix (hm0CeNc_le_N q) ξ_r =
      firstRows (hm0CeW q) * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) +
        negControlSubmatrix (hm0CeNc_le_N q)
          (firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))) := by
    dsimp only [ξ_r]; rw [negControlSubmatrix_add, negControlSubmatrix_mul]
  have hd_all := pos_eigenvalues_of_repPerp_and_posDef_gram (hm0CeNc_le_N q) hM_r hYr
    (hξ_sub ▸ hxi) hU_r
  have hd_k : ∀ j : Fin k, 0 < d_r ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ := fun j ↦
    hd_all ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ (lt_of_lt_of_le j.2 hk_ms)
  let Y_rc := negControlSubmatrix (hm0CeNc_le_N q) (firstRows Y)
  let U_rk := firstCols U_r hk_r
  have hUrk_ones : U_rkᵀ * onesCol m_r = 0 :=
    firstCols_transpose_mul_onesCol hM_r (firstRows Y) hU_r hk_r hd_k
  have hYrc_eq : Y_rc = onesCol m_r * (0 : Matrix (Fin 1) (Fin (hm0CeNc q)) ℝ) +
      negControlSubmatrix (hm0CeNc_le_N q) ξ_r := by
    have hzero : negControlSubmatrix (hm0CeNc_le_N q) (0 : Matrix (Fin 1) (Fin (hm0CeN q)) ℝ) =
        0 := rfl
    dsimp only [Y_rc]
    rw [hYr, negControlSubmatrix_add, negControlSubmatrix_add, negControlSubmatrix_mul,
      negControlSubmatrix_mul, hzero]
    simp only [Matrix.mul_zero, zero_add]; rfl
  have hGk_pd := posDef_gram_of_isOrthonormalCols hYrc_eq (hξ_sub ▸ hxi)
    (hU_r.isOrthonormalCols_firstCols hk_r) hUrk_ones
  let B_mat := Y_rcᵀ * U_rk; let P_k := projMat B_mat
  have hBtB_pd : (B_matᵀ * B_mat).PosDef := by
    simpa only [B_mat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      using hGk_pd
  obtain ⟨hP_symm, hP_idem, hP_psd, _, _⟩ := projMat_symm_idempotent_norm_le_one hBtB_pd
  have hP_tr : P_k.trace = (k : ℝ) := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp hBtB_pd.isUnit
    rw [show P_k = projMat B_mat from rfl, projMat_def, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]; simp
  have hP_ne0 : P_k ≠ 0 := fun h0 ↦ by
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [h0, Matrix.trace_zero] at hP_tr; linarith only [hk_pos, hP_tr]
  have hP_norm : ‖P_k‖ = 1 := by
    have hpos : 0 < ‖P_k‖ := norm_pos_iff.mpr hP_ne0
    have hsq : ‖P_k‖ ^ 2 = ‖P_k‖ :=
      (l2_opNorm_transpose_mul_self P_k).symm.trans (by rw [hP_symm, hP_idem])
    exact mul_left_cancel₀ hpos.ne' (by simpa [sq] using hsq)
  let eps0cUn := (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix
    (hm0CeIUn q) id
  have hconj : ((eps0cUn * P_k)ᵀ * (eps0cUn * P_k) -
      ((hm0CeUnusedSnr q : ℝ) / 2) • P_k).PosSemidef := by
    have h1 := posSemidef_transpose_mul_mul hpsd P_k
    have hP_sq : P_kᵀ * P_k = P_k := by
      dsimp only [P_k]; rw [hP_symm, hP_idem]
    have heq : P_kᵀ * (eps0cUnᵀ * eps0cUn - ((hm0CeUnusedSnr q : ℝ) / 2) • 1) * P_k =
        (eps0cUn * P_k)ᵀ * (eps0cUn * P_k) - ((hm0CeUnusedSnr q : ℝ) / 2) • P_k := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hP_sq, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rwa [heq] at h1
  have hnorm_sq_ge : ((hm0CeUnusedSnr q : ℝ) / 2) ≤ ‖eps0cUn * P_k‖ ^ 2 := by
    have hle := l2_opNorm_le_of_posSemidef_sub (hP_psd.smul (by positivity)) hconj
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hP_norm, mul_one,
      l2_opNorm_transpose_mul_self] at hle
  refine ⟨hP_norm, ?_⟩
  have h10 : (q + 2 : ℝ) ^ 10 ≤ (hm0CeUnusedSnr q : ℝ) := by
    exact_mod_cast hm0Ce_pow10_le_unusedSnr q
  have hsq : ((1 / 2 : ℝ) * (q + 2 : ℝ) ^ 5) ^ 2 ≤ ‖eps0cUn * P_k‖ ^ 2 := by
    calc ((1 / 2 : ℝ) * (q + 2 : ℝ) ^ 5) ^ 2 = (1 / 4 : ℝ) * (q + 2 : ℝ) ^ 10 := by ring
      _ ≤ (q + 2 : ℝ) ^ 10 / 2 := by
          nlinarith only [pow_nonneg (by positivity : (0 : ℝ) ≤ q + 2) 10]
      _ ≤ (hm0CeUnusedSnr q : ℝ) / 2 := by linarith only [h10]
      _ ≤ ‖eps0cUn * P_k‖ ^ 2 := hnorm_sq_ge
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma hm0Ce_pointwise_contradiction (q : ℕ) (hq2 : 2 ≤ q) (ω : RademacherArraySpace)
    (U_r : Matrix (Fin (hm0CeMpa q + hm0CeMrr q)) (Fin (hm0CeMpa q + hm0CeMrr q)) ℝ)
    (d_r : Fin (hm0CeMpa q + hm0CeMrr q) → ℝ)
    (hU_r : IsRuvEigendecomp
      (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
        firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) *
        (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))ᵀ *
        repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)))
      U_r d_r)
    (k : ℕ) (hk1 : 1 ≤ k) (hk_ms : k ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q))
    (herr : ‖ruvEstimate (hm0CeNc_le_N q)
        (blockDiag U_r (1 : Matrix (Fin (hm0CeSnr q)) (Fin (hm0CeSnr q)) ℝ)) k
        (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) - hm0CeW q * hm0CeAlpha q ω‖ ≤
      1 * ‖hm0CeW q * hm0CeAlpha q ω‖)
    (hxi :
      let W_r := firstRows (hm0CeW q)
      let ε_rc := negControlSubmatrix (hm0CeNc_le_N q)
        (firstRows (prpsStack (hm0CeAa q) (hm0CeEps0 q ω)))
      let ξ_rc := W_r * negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω) + ε_rc
      (ξ_rc * ξ_rcᵀ).PosDef)
    (hpsd :
      let eps0cUn := (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix
        (hm0CeIUn q) id
      (eps0cUnᵀ * eps0cUn - ((hm0CeUnusedSnr q : ℝ) / 2) •
        (1 : Matrix (Fin (hm0CeNc q)) (Fin (hm0CeNc q)) ℝ)).PosSemidef)
    (hcp_abs : ‖(centeringProj ((hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q) *
        negControlSubmatrix (hm0CeNc_le_N q)
          (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))).submatrix (hm0CeIBot q) id‖ ≤
      (1 / 8 : ℝ) * (q + 2 : ℝ) ^ 5)
    (hwa : ‖hm0CeW q * hm0CeAlpha q ω‖ ≤ 2 * (q + 2 : ℝ) ^ 3) : False := by
  let m := (hm0CeMpa q + hm0CeMrr q) + hm0CeSnr q
  let U := blockDiag U_r (1 : Matrix (Fin (hm0CeSnr q)) (Fin (hm0CeSnr q)) ℝ)
  let Y := prpsStack (hm0CeAa q) (hm0CeY0 q ω)
  have hk_r : k ≤ hm0CeMpa q + hm0CeMrr q := hk_ms.trans (Nat.sub_le _ _)
  obtain ⟨hP_norm, heps_pk_lb⟩ := hm0Ce_eps0_pk_lb q ω U_r d_r hU_r k hk1 hk_ms hxi hpsd
  let Y_c := negControlSubmatrix (hm0CeNc_le_N q) Y
  let Y_rc := negControlSubmatrix (hm0CeNc_le_N q) (firstRows Y)
  let P_k := projMat (Y_rcᵀ * firstCols U_r hk_r)
  let eps0cUn := (negControlSubmatrix (hm0CeNc_le_N q) (hm0CeEps0 q ω)).submatrix
    (hm0CeIUn q) id
  let ε_c := negControlSubmatrix (hm0CeNc_le_N q) (prpsStack (hm0CeAa q) (hm0CeEps0 q ω))
  let α_c := negControlSubmatrix (hm0CeNc_le_N q) (hm0CeAlpha q ω)
  have hYc_eq : centeringPerp m * Y_c = hm0CeW q * α_c + centeringPerp m * ε_c := by
    have hY_full : Y = hm0CeW q * hm0CeAlpha q ω +
        prpsStack (hm0CeAa q) (hm0CeEps0 q ω) := by
      dsimp only [Y]; rw [hm0CeY0_def, prpsStack_add, prpsStack_mul, hm0CeW_def]
    have hYc0 : Y_c = hm0CeW q * α_c + ε_c := by
      dsimp only [Y_c]; rw [hY_full, negControlSubmatrix_add, negControlSubmatrix_mul]
    rw [hYc0, Matrix.mul_add, ← Matrix.mul_assoc,
      centeringPerp_mul_of_onesCol_transpose_mul_eq_zero (onesCol_transpose_mul_hm0CeW q)]
  have hred := prps_negControl_ruvEstimate (hm0CeNc_le_N q) hk_r hU_r
  let est := ruvEstimate (hm0CeNc_le_N q) U k Y - hm0CeW q * hm0CeAlpha q ω
  have hbot_eq : (negControlSubmatrix (hm0CeNc_le_N q) est).submatrix (hm0CeIBot q) id =
      eps0cUn * P_k - ((centeringProj m * ε_c).submatrix (hm0CeIBot q) id) * P_k := by
    have hnc_sub : negControlSubmatrix (hm0CeNc_le_N q) est = centeringPerp m * Y_c * P_k -
        hm0CeW q * α_c := by
      dsimp only [est]; rw [negControlSubmatrix_sub, negControlSubmatrix_mul, hred]
    have hε_bot : ε_c.submatrix (hm0CeIBot q) id = eps0cUn := by
      dsimp only [ε_c, eps0cUn]
      rw [negControlSubmatrix_prpsStack, submatrix_hm0CeIBot_prpsStack]
    rw [hnc_sub, hYc_eq, Matrix.add_mul, submatrix_sub_id, submatrix_add_id]
    have hW0 : ((hm0CeW q * α_c) * P_k).submatrix (hm0CeIBot q) id = 0 := by
      rw [submatrix_mul_id, submatrix_mul_id, submatrix_hm0CeIBot_hm0CeW, Matrix.zero_mul,
        Matrix.zero_mul]
    have hW1 : (hm0CeW q * α_c).submatrix (hm0CeIBot q) id = 0 := by
      rw [submatrix_mul_id, submatrix_hm0CeIBot_hm0CeW, Matrix.zero_mul]
    rw [hW0, hW1, sub_zero, zero_add, submatrix_mul_id,
      show centeringPerp m * ε_c = ε_c - centeringProj m * ε_c by
        rw [centeringPerp_eq, Matrix.sub_mul, Matrix.one_mul],
      submatrix_sub_id, hε_bot, Matrix.sub_mul]
  have htri : ‖eps0cUn * P_k‖ ≤ ‖(negControlSubmatrix (hm0CeNc_le_N q) est).submatrix
      (hm0CeIBot q) id‖ + ‖((centeringProj m * ε_c).submatrix (hm0CeIBot q) id) * P_k‖ := by
    have heq : eps0cUn * P_k = (negControlSubmatrix (hm0CeNc_le_N q) est).submatrix
        (hm0CeIBot q) id + ((centeringProj m * ε_c).submatrix (hm0CeIBot q) id) * P_k := by
      rw [hbot_eq]; abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hsub_le : ‖(negControlSubmatrix (hm0CeNc_le_N q) est).submatrix (hm0CeIBot q) id‖ ≤
      ‖est‖ := (l2_opNorm_submatrix_rows_le (hm0CeIBot_inj q) _).trans
    (l2_opNorm_negControlSubmatrix_le (hm0CeNc_le_N q) _)
  have hcp_le' : ‖((centeringProj m * ε_c).submatrix (hm0CeIBot q) id) * P_k‖ ≤
      (1 / 8 : ℝ) * (q + 2 : ℝ) ^ 5 :=
    (l2_opNorm_mul_le _ _).trans (by rw [hP_norm, mul_one]; exact hcp_abs)
  have hwa_le : ‖hm0CeW q * hm0CeAlpha q ω‖ ≤ (1 / 8 : ℝ) * (q + 2 : ℝ) ^ 5 := by
    have hq4 : (4 : ℝ) ≤ q + 2 := by exact_mod_cast (by omega : 4 ≤ q + 2)
    have h16 : (16 : ℝ) ≤ (q + 2 : ℝ) ^ 2 := by nlinarith only [hq4]
    exact hwa.trans (by nlinarith only [h16, pow_pos (by positivity : (0 : ℝ) < q + 2) 3])
  have herr' : ‖est‖ ≤ ‖hm0CeW q * hm0CeAlpha q ω‖ := by
    dsimp only [est, U, Y]; exact herr.trans (le_of_eq (one_mul _))
  have h5_pos : 0 < (q + 2 : ℝ) ^ 5 := by positivity
  linarith only [h5_pos, heps_pk_lb, htri, hsub_le, hcp_le', hwa_le, herr']

/-- **Core Refutation (`hm0_rate`)**: for ANY ordered eigendecomposition `(U_r, d_r)` and ANY
dimension choice `k_hat` satisfying `1 ≤ k_hat ≤ m_r - s_r` with probability tending to `1`,
`ApproxUnwantedVariation` fails for `ruvEstimate ... (diag(U_r, I_{s_nr})) (k_hat) Y`. -/
theorem not_approxUnwantedVariation_hm0Ce
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (hm0CeMpa q + hm0CeMrr q)) (Fin (hm0CeMpa q + hm0CeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (hm0CeMpa q + hm0CeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
        firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) *
        (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))ᵀ *
        repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)))
      (U_r q ω) (d_r q ω))
    (k_hat : ℕ → RademacherArraySpace → ℕ)
    (hk_hat : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      1 ≤ k_hat q ω ∧ k_hat q ω ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) :
    let U := fun q ω ↦
      blockDiag (U_r q ω) (1 : Matrix (Fin (hm0CeSnr q)) (Fin (hm0CeSnr q)) ℝ)
    let Y := fun q ω ↦ prpsStack (hm0CeAa q) (hm0CeY0 q ω)
    ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) (k_hat q ω) (Y q ω))
        (fun q ω ↦ hm0CeW q * hm0CeAlpha q ω) := by
  intro U Y happrox
  have hξrc := hm0Ce_xi_rc_and_add_cond.1
  have hproj := hm0Ce_centeringProj_bot_isLittleO.withProbTendstoOne_le (δ := 1 / 8) (by norm_num)
  have hfalse : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
      (fun (_ : ℕ) (_ : RademacherArraySpace) ↦ False) := by
    refine (((happrox 1 one_pos).and hk_hat).and ((hξrc.and hm0Ce_unused_gram_wp).and
      (hproj.and (withProb_of_ae hm0Ce_alpha_opNorm_ae)))).mono ?_
    filter_upwards [eventually_ge_atTop 2] with q hq2 ω
      ⟨⟨herr, hk1, hk_ms⟩, ⟨hxi, hpsd⟩, ⟨hcp_bd, hwa⟩⟩
    have hcp_abs := (le_abs_self _).trans (hcp_bd.trans_eq (by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q + 2) ^ 5)]))
    exact hm0Ce_pointwise_contradiction q hq2 ω (U_r q ω) (d_r q ω) (hU_r q ω) (k_hat q ω)
      hk1 hk_ms herr hxi hpsd hcp_abs hwa
  rw [withProbTendstoOne_def] at hfalse
  rw [show (fun _ : ℕ ↦ rademacherArrayMeasure.real {ω : RademacherArraySpace | ¬ False}) =
      fun _ ↦ (1 : ℝ) by ext _; simp] at hfalse
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hfalse)

/-- Explicit existence of an ordered eigendecomposition `(U_r, d_r)` for the `hm0Ce*` model
satisfying every stated PRPS assumption (including `hW_cond1` and `hWr_cond1`) except `hm0_rate`,
for which all of `theorem5_prps_theorem1`,
`theorem5_prps_theorem3_{uniform,seq,tendsto_seq,fixed_k}`, `theorem5_prps_corollary2_k_max`,
and `theorem5_prps_theorem4{,_ruvDimHat,_fixed_K,_k_max}` fail. -/
theorem exists_eigendecomp_not_hm0Ce :
    ∃ (U_r : ∀ q, RademacherArraySpace →
        Matrix (Fin (hm0CeMpa q + hm0CeMrr q)) (Fin (hm0CeMpa q + hm0CeMrr q)) ℝ)
      (d_r : ∀ q, RademacherArraySpace → Fin (hm0CeMpa q + hm0CeMrr q) → ℝ),
      (∀ q ω, IsRuvEigendecomp
        (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
          firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) *
          (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))ᵀ *
          repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)))
        (U_r q ω) (d_r q ω)) ∧
      let U := fun q ω ↦
        blockDiag (U_r q ω) (1 : Matrix (Fin (hm0CeSnr q)) (Fin (hm0CeSnr q)) ℝ)
      let W := fun q ↦ hm0CeW q
      let Y := fun q ω ↦ prpsStack (hm0CeAa q) (hm0CeY0 q ω)
      (¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) 1 (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (¬ ∀ δ : ℝ, 0 < δ → WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
          ∀ k, 1 ≤ k → k ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q) →
            ‖ruvEstimate (hm0CeNc_le_N q) (U q ω) k (Y q ω) - W q * hm0CeAlpha q ω‖ ≤
              δ * ‖W q * hm0CeAlpha q ω‖) ∧
      (∀ k_N : ℕ → ℕ,
        (∀ᶠ q in atTop,
          1 ≤ k_N q ∧ k_N q ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) →
        ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) (k_N q) (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (∀ k_N : ℕ → ℕ, Tendsto k_N atTop atTop →
        (∀ᶠ q in atTop, k_N q ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) →
        ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) (k_N q) (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) k (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω)
            ((hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (∀ K : ℕ → ℕ,
        (∀ᶠ q in atTop, 1 ≤ K q ∧ K q ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) →
        ∀ k_hat : ℕ → RademacherArraySpace → ℕ,
          (WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
            IsRuvDimMaximizer (hm0CeNc_le_N q) (U q ω) (Y q ω) (K q) (k_hat q ω)) →
          ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
            (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) (k_hat q ω) (Y q ω))
            (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (∀ K : ℕ → ℕ,
        (∀ᶠ q in atTop, 1 ≤ K q ∧ K q ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) →
        ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω)
            (ruvDimHat (hm0CeNc_le_N q) (U q ω) (Y q ω) (K q)) (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (∀ K : ℕ, 1 ≤ K → ∀ k_hat : ℕ → RademacherArraySpace → ℕ,
        (WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
          IsRuvDimMaximizer (hm0CeNc_le_N q) (U q ω) (Y q ω) K (k_hat q ω)) →
        ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) (k_hat q ω) (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) ∧
      (∀ k_hat : ℕ → RademacherArraySpace → ℕ,
        (WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
          IsRuvDimMaximizer (hm0CeNc_le_N q) (U q ω) (Y q ω)
            ((hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q)) (k_hat q ω)) →
        ¬ ApproxUnwantedVariation (fun _ ↦ rademacherArrayMeasure) atTop
          (fun q ω ↦ ruvEstimate (hm0CeNc_le_N q) (U q ω) (k_hat q ω) (Y q ω))
          (fun q ω ↦ W q * hm0CeAlpha q ω)) := by
  have hex : ∀ q ω, ∃ p : Matrix (Fin (hm0CeMpa q + hm0CeMrr q))
      (Fin (hm0CeMpa q + hm0CeMrr q)) ℝ × (Fin (hm0CeMpa q + hm0CeMrr q) → ℝ),
      IsRuvEigendecomp (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
        firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) *
        (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))ᵀ *
        repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q))) p.1 p.2 := fun q ω ↦ by
    have hpsd : (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
        firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)) *
        (firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))ᵀ *
        repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q))).PosSemidef := by
      simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
        posSemidef_mul_transpose
          (repPerp (prpsMr (hm0CeMpr q) (hm0CeMrrMat q)) *
            firstRows (prpsStack (hm0CeAa q) (hm0CeY0 q ω)))
    obtain ⟨U₀, hU₀⟩ := exists_isRuvEigendecomp hpsd.isHermitian
    exact ⟨(U₀, _), hU₀⟩
  choose p hp using hex
  let U_r := fun q ω ↦ (p q ω).1; let d_r := fun q ω ↦ (p q ω).2
  have hms := hm0Ce_satisfies_stated_hypotheses.2.2.2.2.2.2.2.2.1
  have h1_wp : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      1 ≤ (1 : ℕ) ∧ 1 ≤ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q) :=
    WithProbTendstoOne.eventually_forall (Eventually.of_forall fun q _ ↦
      ⟨le_rfl, by dsimp [hm0CeMpa, hm0CeSpr, hm0CeMrr, hm0CeSrr]; omega⟩)
  refine ⟨U_r, d_r, hp, not_approxUnwantedVariation_hm0Ce U_r d_r hp (fun _ _ ↦ 1) h1_wp, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hunif ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp (fun _ _ ↦ 1) h1_wp
      fun δ hδ ↦ (hunif δ hδ).mono (Eventually.of_forall fun q ω hbd ↦
        hbd 1 le_rfl (by dsimp [hm0CeMpa, hm0CeSpr, hm0CeMrr, hm0CeSrr]; omega))
  · exact fun k_N hk_N ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp (fun q _ ↦ k_N q)
      (WithProbTendstoOne.eventually_forall (hk_N.mono fun _ h _ ↦ h))
  · exact fun k_N hk_top hk_le ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp (fun q _ ↦ k_N q)
      (WithProbTendstoOne.eventually_forall
        (((hk_top.eventually (eventually_ge_atTop 1)).and hk_le).mono fun _ h _ ↦ h))
  · exact fun k hk ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp (fun _ _ ↦ k)
      (WithProbTendstoOne.eventually_forall
        ((hms.eventually (eventually_ge_atTop k)).mono fun _ hq _ ↦ ⟨hk, hq⟩))
  · exact not_approxUnwantedVariation_hm0Ce U_r d_r hp
      (fun q _ ↦ (hm0CeMpa q + hm0CeMrr q) - (hm0CeSpr q + hm0CeSrr q))
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun q _ ↦
        ⟨by dsimp [hm0CeMpa, hm0CeSpr, hm0CeMrr, hm0CeSrr]; omega, le_rfl⟩))
  · exact fun K hK k_hat hk_hat ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp k_hat
      (hk_hat.mono (hK.mono fun q hKq ω hmax ↦
        let ⟨hk1, hkK, _⟩ := (isRuvDimMaximizer_iff _ _ _ _ _).mp hmax; ⟨hk1, hkK.trans hKq.2⟩))
  · refine fun K hK ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp _
      (WithProbTendstoOne.eventually_forall (hK.mono fun q hKq ω ↦ ?_))
    obtain ⟨hk1, hkK, _⟩ := (isRuvDimMaximizer_iff _ _ _ _ _).mp
      (ruvDimHat_isRuvDimMaximizer (hm0CeNc_le_N q) _ _ (lt_of_lt_of_le Nat.one_pos hKq.1))
    exact ⟨hk1, hkK.trans hKq.2⟩
  · exact fun K hK k_hat hk_hat ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp k_hat
      (hk_hat.mono ((hms.eventually (eventually_ge_atTop K)).mono fun q hmsq ω hmax ↦
        let ⟨hk1, hkK, _⟩ := (isRuvDimMaximizer_iff _ _ _ _ _).mp hmax; ⟨hk1, hkK.trans hmsq⟩))
  · exact fun k_hat hk_hat ↦ not_approxUnwantedVariation_hm0Ce U_r d_r hp k_hat
      (hk_hat.mono (Eventually.of_forall fun q ω hmax ↦
        let ⟨hk1, hkK, _⟩ := (isRuvDimMaximizer_iff _ _ _ _ _).mp hmax; ⟨hk1, hkK⟩))

end Refutation

end Papers.arxiv_2310_01918

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Perron–Frobenius Lemmas and Monotonicity of Vertical Scaling Matrices

This module proves the Perron–Frobenius foundations (Lemmas 3.1–3.2), the monotonicity and
convergence of the spectral radii of the upper and lower vertical scaling matrices
(Theorems 3.3–3.4, `thm:rho-upstar-exist` and `thm:rho-lowstar-exist`), the equality
$\rho_* = \rho^*$ when each $|S_i|$ is strictly positive on $I$ (Theorem 3.5,
`thm:rho-lowstar-equal`), and the column-sum sandwich inequalities
$\gamma_* \le \rho_* \le \rho^* \le \gamma^*$ (Sections 3.1–3.3 of Jiang and Ruan,
`arXiv:2308.07786v2`), using standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2308_07786.perron_frobenius_nonneg`,
  `Papers.arxiv_2308_07786.perron_frobenius_irreducible`: Perron–Frobenius theorems for
  nonnegative and irreducible real matrices.
- `Papers.arxiv_2308_07786.le_perronRoot_of_nonneg_smul_le_mulVec`,
  `Papers.arxiv_2308_07786.le_perronRoot_of_nonneg_mulVec_eq_smul`,
  `Papers.arxiv_2308_07786.perronRoot_mono_of_nonneg`,
  `Papers.arxiv_2308_07786.perronRoot_smul_of_nonneg`: spectral radius comparison and scaling
  lemmas for nonnegative matrices.
- `Papers.arxiv_2308_07786.GenAffineFIF.perronRoot_upperMat_antitone`,
  `Papers.arxiv_2308_07786.GenAffineFIF.tendsto_perronRoot_upperMat`: antitone convergence of
  $\rho(\overline{M}_k)$ to $\rho^*$.
- `Papers.arxiv_2308_07786.GenAffineFIF.perronRoot_lowerMat_monotone`,
  `Papers.arxiv_2308_07786.GenAffineFIF.tendsto_perronRoot_lowerMat`: monotone convergence of
  $\rho(\underline{M}_k)$ to $\rho_*$.
- `Papers.arxiv_2308_07786.GenAffineFIF.tendsto_gammaBar_gammaSup`,
  `Papers.arxiv_2308_07786.GenAffineFIF.tendsto_gammaUnder_gammaInf`: convergence of
  $\overline{\gamma}_k$ to $\gamma^*$ and $\underline{\gamma}_k$ to $\gamma_*$.
- `Papers.arxiv_2308_07786.GenAffineFIF.gammaInf_le_rhoInf`,
  `Papers.arxiv_2308_07786.GenAffineFIF.rhoInf_le_rhoSup`,
  `Papers.arxiv_2308_07786.GenAffineFIF.rhoSup_le_gammaSup`,
  `Papers.arxiv_2308_07786.GenAffineFIF.rhoInf_eq_rhoSup_of_const_sumFunc`,
  `Papers.arxiv_2308_07786.GenAffineFIF.rhoInf_eq_rhoSup_of_pos_S`: sandwich bounds and
  equality criteria for $\rho_*$ and $\rho^*$.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2308_07786

/-! ### Perron–Frobenius Lemmas and Nonnegative Spectral Radius Utilities -/

/-- Every nonnegative square matrix on a nonempty finite index type admits a nonnegative nonzero
eigenvector associated with its Perron root. -/
theorem perron_frobenius_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ A *ᵥ v = Matrix.perronRoot A • v := by
  classical
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hpr := Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A
  have heq : ENNReal.ofReal (Matrix.perronRoot A) = ENNReal.ofReal r := hpr.trans hspec
  have hr_eq : Matrix.perronRoot A = r :=
    (ENNReal.ofReal_eq_ofReal_iff (Matrix.perronRoot_nonneg A) hr0).mp heq
  exact ⟨v, fun i ↦ hv0 i, hvne, hr_eq.symm ▸ hAv⟩

/-- Sub-eigenvector lower bound for the Perron root of a nonnegative matrix: if $v \ge 0$,
$v \neq 0$, and $\mu v \le A v$, then $\mu \le \rho(A)$. -/
theorem le_perronRoot_of_nonneg_smul_le_mulVec {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) {μ : ℝ}
    (h : μ • v ≤ A *ᵥ v) : μ ≤ Matrix.perronRoot A := by
  by_cases hμ : 0 ≤ μ
  · classical
    have h1 := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA (fun i ↦ hv i) hv0 h
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp h1
  · linarith [Matrix.perronRoot_nonneg A]

/-- Nonnegative eigenvector lower bound for the Perron root: if $v \ge 0$, $v \neq 0$, and
$A v = \mu v$, then $\mu \le \rho(A)$. -/
theorem le_perronRoot_of_nonneg_mulVec_eq_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) {μ : ℝ}
    (h : A *ᵥ v = μ • v) : μ ≤ Matrix.perronRoot A :=
  le_perronRoot_of_nonneg_smul_le_mulVec hA hv hv0 h.ge

private lemma perronRoot_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (A : Matrix ι ι ℝ) : Matrix.perronRoot A = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.perronRoot_eq_gelfandRadius, Subsingleton.elim (A.map Complex.ofReal) 0,
    gelfandRadius_zero]

/-- Entrywise monotonicity of the Perron root for nonnegative matrices. -/
theorem perronRoot_mono_of_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [perronRoot_eq_zero_of_isEmpty]
  · obtain ⟨v, hv, hv0, hAv⟩ := perron_frobenius_nonneg hA
    have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
    have hle : Matrix.perronRoot A • v ≤ B *ᵥ v := by
      rw [← hAv]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv j)
    exact le_perronRoot_of_nonneg_smul_le_mulVec hB hv hv0 hle

/-- Positive homogeneity of the Perron root for nonnegative matrices. -/
theorem perronRoot_smul_of_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [perronRoot_eq_zero_of_isEmpty]
  · have hcA : ∀ i j, 0 ≤ (c • A) i j := fun i j ↦ mul_nonneg hc (hA i j)
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp only [zero_smul, zero_mul]
      obtain ⟨v, _, hv0, h0v⟩ :=
        perron_frobenius_nonneg (A := (0 : Matrix ι ι ℝ)) (fun _ _ ↦ le_rfl)
      rw [Matrix.zero_mulVec] at h0v
      rcases smul_eq_zero.mp h0v.symm with hρ | hvz
      · exact hρ
      · exact absurd hvz hv0
    · apply le_antisymm
      · obtain ⟨w, hw, hw0, hcw⟩ := perron_frobenius_nonneg hcA
        have hAw : A *ᵥ w = (c⁻¹ * Matrix.perronRoot (c • A)) • w := by
          have h1 : c • (A *ᵥ w) = Matrix.perronRoot (c • A) • w := by
            simpa [Matrix.smul_mulVec] using hcw
          have h2 := congrArg (fun x ↦ c⁻¹ • x) h1
          simpa [smul_smul, inv_mul_cancel₀ hcpos.ne'] using h2
        have hle := le_perronRoot_of_nonneg_mulVec_eq_smul hA hw hw0 hAw
        have hmul := mul_le_mul_of_nonneg_left hle hcpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul
      · obtain ⟨v, hv, hv0, hAv⟩ := perron_frobenius_nonneg hA
        have hcAv : (c • A) *ᵥ v = (c * Matrix.perronRoot A) • v := by
          rw [Matrix.smul_mulVec, hAv, smul_smul]
        exact le_perronRoot_of_nonneg_mulVec_eq_smul hcA hv hv0 hcAv

private lemma perronRoot_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Matrix.perronRoot Aᵀ = Matrix.perronRoot A := by
  classical
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
    ext i j
    rfl
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, hmap, Matrix.spectralRadius_transpose]

private lemma perronRoot_le_sup'_colSum {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, A i j) := by
  obtain ⟨v, hv_nn, hv_ne, hAv⟩ := perron_frobenius_nonneg hA
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hsum_pos : 0 < ∑ i : ι, v i :=
    Finset.sum_pos' (fun i _ ↦ hv_nn i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hv_nn i₀) hi₀.symm⟩
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, A i j)
  have h_eq1 : (∑ i : ι, (A *ᵥ v) i) = Matrix.perronRoot A * ∑ i : ι, v i := by
    simp only [hAv, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have h_eq2 : (∑ i : ι, (A *ᵥ v) i) = ∑ j : ι, (∑ i : ι, A i j) * v j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  have h_le : (∑ j : ι, (∑ i : ι, A i j) * v j) ≤ M * ∑ j : ι, v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun j : ι ↦ ∑ i : ι, A i j) (Finset.mem_univ j)) (hv_nn j)
  have hmul : Matrix.perronRoot A * ∑ i : ι, v i ≤ M * ∑ i : ι, v i := by
    linarith
  exact le_of_mul_le_mul_right hmul hsum_pos

private lemma pow_entry_le_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ (m : ℕ) (i j : ι), 0 ≤ (A ^ m) i j ∧ (A ^ m) i j ≤ (B ^ m) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> exact ⟨by norm_num, le_rfl⟩
  | m + 1, i, j => by
    have ih := pow_entry_le_of_nonneg hA hAB m
    simp only [pow_succ, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k).1 (hA k j), ?_⟩
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul (ih i k).2 (hAB k j) (hA k j) ((ih i k).1.trans (ih i k).2)

private lemma isIrreducible_of_le {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hAB : ∀ i j, A i j ≤ B i j) : B.IsIrreducible := by
  classical
  have := Fintype.ofFinite ι
  have hAn : ∀ i j, 0 ≤ A i j := fun i j ↦ hA.1 i j
  have hBn : ∀ i j, 0 ≤ B i j := fun i j ↦ (hAn i j).trans (hAB i j)
  rw [Matrix.isIrreducible_iff_forall_hasAccess hBn]
  intro i j
  rw [Matrix.hasAccess_iff_exists_pos]
  obtain ⟨m, hm, hpos⟩ := (Matrix.hasAccess_iff_exists_pos A i j).mp (hA.hasAccess i j)
  exact ⟨m, hm, lt_of_lt_of_le hpos (pow_entry_le_of_nonneg hAn hAB m i j).2⟩

/-- Perron–Frobenius theorem for irreducible nonnegative real matrices: the Perron root is
strictly positive, admits a strictly positive right eigenvector, and strictly increases whenever
any entry increases while no entry decreases. -/
theorem perron_frobenius_irreducible {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    0 < Matrix.perronRoot A ∧
      (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = Matrix.perronRoot A • v) ∧
      (∀ B : Matrix ι ι ℝ, (∀ i j, A i j ≤ B i j) → (∃ i j, A i j < B i j) →
        Matrix.perronRoot A < Matrix.perronRoot B) := by
  obtain ⟨r, u, v, hrpos, hu, hv, hAu, hvA, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hA
  have hr_eq : Matrix.perronRoot A = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hrpos.le hu hAu
  refine ⟨hr_eq ▸ hrpos, ⟨u, hu, hr_eq ▸ hAu⟩, ?_⟩
  intro B hAB ⟨i₀, j₀, hlt⟩
  have hB : B.IsIrreducible := isIrreducible_of_le hA hAB
  obtain ⟨s, w, _, hspos, hw, _, hBw, _, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hB
  have hs_eq : Matrix.perronRoot B = s :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hB hspos.le hw hBw
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) Finset.univ_nonempty
  have h_lhs : v ⬝ᵥ (A *ᵥ w) = r * (v ⬝ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, hvA, smul_dotProduct, smul_eq_mul]
  have h_rhs : v ⬝ᵥ (B *ᵥ w) = s * (v ⬝ᵥ w) := by
    rw [hBw, dotProduct_smul, smul_eq_mul]
  have hstrict : v ⬝ᵥ (A *ᵥ w) < v ⬝ᵥ (B *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hAB i j) (hw j).le) (hv i).le
    · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hAB i₀ j) (hw j).le) (hv i₀).le
      · exact mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right hlt (hw j₀)) (hv i₀)
  rw [h_lhs, h_rhs] at hstrict
  rw [hr_eq, hs_eq]
  exact lt_of_mul_lt_mul_right hstrict hvw_pos.le

/-! ### Auxiliary Lifting Construction for Vertical Scaling Matrices -/

private lemma fin_div_lt_of_eq_mul {L M N : ℕ} (hN : 0 < N) (hL : L = M * N)
    (q : Fin L) : q.1 / N < M := by
  rw [Nat.div_lt_iff_lt_mul hN]
  omega

private lemma mul_add_lt_of_eq_mul {L M N : ℕ} (hL : L = M * N) (m : Fin M) (d : Fin N) :
    m.1 * N + d.1 < L := by
  have h1 : m.1 * N + d.1 < m.1 * N + N := Nat.add_lt_add_left d.isLt _
  have h2 : m.1 * N + N = (m.1 + 1) * N := by ring
  have h3 : (m.1 + 1) * N ≤ M * N := Nat.mul_le_mul_right N m.isLt
  omega

private lemma sum_ite_div_eq {L M N : ℕ} (hN : 0 < N) (hL : L = M * N) (m : Fin M)
    (f : Fin L → ℝ) :
    (∑ q : Fin L, if q.1 / N = m.1 then f q else 0) =
      ∑ d : Fin N, f ⟨m.1 * N + d.1, mul_add_lt_of_eq_mul hL m d⟩ := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (d : Fin N) _ ↦ ⟨m.1 * N + d.1, mul_add_lt_of_eq_mul hL m d⟩)
    ?_ ?_ ?_ ?_
  · intro d _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm m.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt d.isLt, add_zero]
  · intro d₁ _ d₂ _ h
    have hval : m.1 * N + d₁.1 = m.1 * N + d₂.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨⟨q.1 % N, Nat.mod_lt _ hN⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [← hq, Nat.div_add_mod']
  · intro _ _; rfl

private lemma pow_eq_mul_pred {N k : ℕ} (hk : 1 ≤ k) : N ^ k = N ^ (k - 1) * N := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]

private lemma pow_eq_pred_mul {N k : ℕ} (hk : 1 ≤ k) : N ^ k = N * N ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']

private lemma div_pow_pred_lt {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k) (r : Fin (N ^ k)) :
    r.1 / N ^ (k - 1) < N := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1))]
  have h : N * N ^ (k - 1) = N ^ k := (pow_eq_pred_mul hk).symm
  omega

private lemma div_pow_lt {N k : ℕ} (hN : 0 < N) (r : Fin (N ^ (k + 1))) :
    r.1 / N ^ k < N := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hN k)]
  have h : N * N ^ k = N ^ (k + 1) := (pow_succ' N k).symm
  omega

/-- Generic level-$k$ vertical scaling matrix determined by weights $s_{i, j}$. -/
private def baseMat (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 1 ≤ k)
    (s : Fin N → Fin (N ^ k) → ℝ) : Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ :=
  fun r j ↦
    if j.1 / N = r.1 % N ^ (k - 1) then
      s ⟨r.1 / N ^ (k - 1), div_pow_pred_lt hN hk r⟩ j
    else 0

/-- Auxiliary $N^{k+1} \times N^{k+1}$ lifted matrix $M_k^*$ sharing the same Perron root as
`baseMat`. -/
private def liftMat (N : ℕ) (hN : 0 < N) (k : ℕ)
    (s : Fin N → Fin (N ^ k) → ℝ) : Matrix (Fin (N ^ (k + 1))) (Fin (N ^ (k + 1))) ℝ :=
  fun r j ↦
    if j.1 / N = r.1 % N ^ k then
      s ⟨r.1 / N ^ k, div_pow_lt hN r⟩ ⟨r.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩
    else 0

private lemma baseMat_nonneg {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {s : Fin N → Fin (N ^ k) → ℝ} (hs : ∀ i j, 0 ≤ s i j) (r j : Fin (N ^ k)) :
    0 ≤ baseMat N hN k hk s r j := by
  dsimp only [baseMat]
  split_ifs
  · exact hs _ _
  · exact le_rfl

private lemma liftMat_nonneg {N : ℕ} (hN : 0 < N) {k : ℕ}
    {s : Fin N → Fin (N ^ k) → ℝ} (hs : ∀ i j, 0 ≤ s i j) (r j : Fin (N ^ (k + 1))) :
    0 ≤ liftMat N hN k s r j := by
  dsimp only [liftMat]
  split_ifs
  · exact hs _ _
  · exact le_rfl

private lemma baseMat_mulVec_apply {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin N → Fin (N ^ k) → ℝ) (v : Fin (N ^ k) → ℝ) (r : Fin (N ^ k)) :
    (baseMat N hN k hk s *ᵥ v) r =
      ∑ d : Fin N,
        s ⟨r.1 / N ^ (k - 1), div_pow_pred_lt hN hk r⟩
          ⟨(r.1 % N ^ (k - 1)) * N + d.1,
            mul_add_lt_of_eq_mul (pow_eq_mul_pred hk)
              ⟨r.1 % N ^ (k - 1), Nat.mod_lt _ (pow_pos hN (k - 1))⟩ d⟩ *
        v ⟨(r.1 % N ^ (k - 1)) * N + d.1,
            mul_add_lt_of_eq_mul (pow_eq_mul_pred hk)
              ⟨r.1 % N ^ (k - 1), Nat.mod_lt _ (pow_pos hN (k - 1))⟩ d⟩ := by
  simp only [Matrix.mulVec, dotProduct, baseMat, ite_mul, zero_mul]
  exact sum_ite_div_eq hN (pow_eq_mul_pred hk)
    ⟨r.1 % N ^ (k - 1), Nat.mod_lt _ (pow_pos hN (k - 1))⟩
    (fun j ↦ s ⟨r.1 / N ^ (k - 1), div_pow_pred_lt hN hk r⟩ j * v j)

private lemma liftMat_mulVec_apply {N : ℕ} (hN : 0 < N) {k : ℕ}
    (s : Fin N → Fin (N ^ k) → ℝ) (u : Fin (N ^ (k + 1)) → ℝ) (p : Fin (N ^ (k + 1))) :
    (liftMat N hN k s *ᵥ u) p =
      s ⟨p.1 / N ^ k, div_pow_lt hN p⟩ ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩ *
        ∑ c : Fin N, u ⟨(p.1 % N ^ k) * N + c.1,
          mul_add_lt_of_eq_mul (pow_succ N k)
            ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩ c⟩ := by
  simp only [Matrix.mulVec, dotProduct, liftMat, ite_mul, zero_mul]
  rw [sum_ite_div_eq hN (pow_succ N k) ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩
    (fun q ↦ s ⟨p.1 / N ^ k, div_pow_lt hN p⟩ ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩ * u q)]
  rw [← Finset.mul_sum]

private lemma mul_add_div_pow_eq {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    (r : Fin (N ^ k)) (d : Fin N) :
    (r.1 * N + d.1) / N ^ k = r.1 / N ^ (k - 1) ∧
      (r.1 * N + d.1) % N ^ k = (r.1 % N ^ (k - 1)) * N + d.1 := by
  have hpow : N ^ k = N ^ (k - 1) * N := pow_eq_mul_pred hk
  have hdecomp : r.1 = r.1 / N ^ (k - 1) * N ^ (k - 1) + r.1 % N ^ (k - 1) :=
    (Nat.div_add_mod' r.1 (N ^ (k - 1))).symm
  have hrem_lt : (r.1 % N ^ (k - 1)) * N + d.1 < N ^ k := by
    have h1 : (r.1 % N ^ (k - 1)) * N + d.1 < (r.1 % N ^ (k - 1) + 1) * N := by
      have := d.isLt; nlinarith
    have h2 : r.1 % N ^ (k - 1) + 1 ≤ N ^ (k - 1) :=
      Nat.mod_lt r.1 (pow_pos hN (k - 1))
    have h3 : (r.1 % N ^ (k - 1) + 1) * N ≤ N ^ (k - 1) * N := Nat.mul_le_mul_right N h2
    omega
  have heq : r.1 * N + d.1 =
      (r.1 / N ^ (k - 1)) * N ^ k + ((r.1 % N ^ (k - 1)) * N + d.1) := by
    calc r.1 * N + d.1
        = (r.1 / N ^ (k - 1) * N ^ (k - 1) + r.1 % N ^ (k - 1)) * N + d.1 := by rw [← hdecomp]
      _ = r.1 / N ^ (k - 1) * (N ^ (k - 1) * N) + ((r.1 % N ^ (k - 1)) * N + d.1) := by ring
      _ = r.1 / N ^ (k - 1) * N ^ k + ((r.1 % N ^ (k - 1)) * N + d.1) := by rw [← hpow]
  constructor
  · rw [heq, mul_comm (r.1 / N ^ (k - 1)) (N ^ k), Nat.mul_add_div (pow_pos hN k),
      Nat.div_eq_of_lt hrem_lt, add_zero]
  · rw [heq, mul_comm (r.1 / N ^ (k - 1)) (N ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

private lemma perronRoot_liftMat_eq {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    {s : Fin N → Fin (N ^ k) → ℝ} (hs : ∀ i j, 0 ≤ s i j) :
    Matrix.perronRoot (liftMat N hN k s) = Matrix.perronRoot (baseMat N hN k hk s) := by
  have : Nonempty (Fin (N ^ k)) := ⟨⟨0, pow_pos hN k⟩⟩
  have : Nonempty (Fin (N ^ (k + 1))) := ⟨⟨0, pow_pos hN (k + 1)⟩⟩
  apply le_antisymm
  · -- Direction 1: perronRoot (liftMat) ≤ perronRoot (baseMat)
    obtain ⟨u, hu, hu0, hLu⟩ := perron_frobenius_nonneg (liftMat_nonneg hN hs)
    set lam := Matrix.perronRoot (liftMat N hN k s)
    let u' : Fin (N ^ k) → ℝ := fun j ↦
      ∑ d : Fin N, u ⟨j.1 * N + d.1, mul_add_lt_of_eq_mul (pow_succ N k) j d⟩
    have hu'_nonneg : ∀ j, 0 ≤ u' j := fun j ↦ Finset.sum_nonneg fun d _ ↦ hu _
    have hu'_ne : u' ≠ 0 := by
      intro hz
      apply hu0
      ext p
      have hj : p.1 / N < N ^ k := fin_div_lt_of_eq_mul hN (pow_succ N k) p
      have hsum : u' ⟨p.1 / N, hj⟩ = 0 := congrFun hz ⟨p.1 / N, hj⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ ↦ hu _)).mp hsum
        ⟨p.1 % N, Nat.mod_lt _ hN⟩ (Finset.mem_univ _)
      have hp : (⟨p.1 / N * N + p.1 % N,
          mul_add_lt_of_eq_mul (pow_succ N k) ⟨p.1 / N, hj⟩ ⟨p.1 % N, Nat.mod_lt _ hN⟩⟩ :
          Fin (N ^ (k + 1))) = p := Fin.ext (Nat.div_add_mod' p.1 N)
      rwa [hp] at hterm
    have hBu' : baseMat N hN k hk s *ᵥ u' = lam • u' := by
      ext r
      rw [baseMat_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [u']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      let p : Fin (N ^ (k + 1)) := ⟨r.1 * N + d.1, mul_add_lt_of_eq_mul (pow_succ N k) r d⟩
      have hlam_p : lam * u p = (liftMat N hN k s *ᵥ u) p := by
        have := congrFun hLu p
        simpa [Pi.smul_apply, smul_eq_mul] using this.symm
      rw [hlam_p, liftMat_mulVec_apply]
      obtain ⟨hdiv, hmod⟩ := mul_add_div_pow_eq hN hk r d
      have hidx1 : (⟨p.1 / N ^ k, div_pow_lt hN p⟩ : Fin N) =
          ⟨r.1 / N ^ (k - 1), div_pow_pred_lt hN hk r⟩ := Fin.ext hdiv
      have hidx2 : (⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩ : Fin (N ^ k)) =
          ⟨(r.1 % N ^ (k - 1)) * N + d.1,
            mul_add_lt_of_eq_mul (pow_eq_mul_pred hk)
              ⟨r.1 % N ^ (k - 1), Nat.mod_lt _ (pow_pos hN (k - 1))⟩ d⟩ := Fin.ext hmod
      rw [hidx1]
      congr 1
      · exact congrArg (s _) hidx2.symm
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        exact Fin.ext (by dsimp only; rw [hmod])
    exact le_perronRoot_of_nonneg_mulVec_eq_smul (baseMat_nonneg hN hk hs) hu'_nonneg hu'_ne hBu'
  · -- Direction 2: perronRoot (baseMat) ≤ perronRoot (liftMat)
    set μ := Matrix.perronRoot (baseMat N hN k hk s)
    rcases eq_or_lt_of_le (Matrix.perronRoot_nonneg (baseMat N hN k hk s)) with hμ0 | hμpos
    · change 0 = μ at hμ0
      rw [← hμ0]
      exact Matrix.perronRoot_nonneg _
    · obtain ⟨v, hv, hv0, hBv⟩ := perron_frobenius_nonneg (baseMat_nonneg hN hk hs)
      let v' : Fin (N ^ (k + 1)) → ℝ := fun p ↦
        s ⟨p.1 / N ^ k, div_pow_lt hN p⟩ ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩ *
          v ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩
      have hv'_nonneg : ∀ p, 0 ≤ v' p := fun p ↦ mul_nonneg (hs _ _) (hv _)
      have hsum_v' : ∀ ℓ : Fin (N ^ k),
          (∑ d : Fin N, v' ⟨ℓ.1 * N + d.1, mul_add_lt_of_eq_mul (pow_succ N k) ℓ d⟩) =
            μ * v ℓ := by
        intro ℓ
        have hBv_ℓ : μ * v ℓ = (baseMat N hN k hk s *ᵥ v) ℓ := by
          have := congrFun hBv ℓ
          simpa [Pi.smul_apply, smul_eq_mul] using this.symm
        rw [hBv_ℓ, baseMat_mulVec_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        obtain ⟨hdiv, hmod⟩ := mul_add_div_pow_eq hN hk ℓ d
        dsimp only [v']
        have hidx1 : (⟨(ℓ.1 * N + d.1) / N ^ k,
            div_pow_lt hN ⟨ℓ.1 * N + d.1, mul_add_lt_of_eq_mul (pow_succ N k) ℓ d⟩⟩ : Fin N) =
            ⟨ℓ.1 / N ^ (k - 1), div_pow_pred_lt hN hk ℓ⟩ := Fin.ext hdiv
        have hidx2 : (⟨(ℓ.1 * N + d.1) % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩ : Fin (N ^ k)) =
            ⟨(ℓ.1 % N ^ (k - 1)) * N + d.1,
              mul_add_lt_of_eq_mul (pow_eq_mul_pred hk)
                ⟨ℓ.1 % N ^ (k - 1), Nat.mod_lt _ (pow_pos hN (k - 1))⟩ d⟩ := Fin.ext hmod
        rw [hidx1, hidx2]
      have hv'_ne : v' ≠ 0 := by
        intro hz
        apply hv0
        ext ℓ
        have h1 := hsum_v' ℓ
        simp only [hz, Pi.zero_apply, Finset.sum_const_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hμpos.ne'
      have hLv' : liftMat N hN k s *ᵥ v' = μ • v' := by
        ext p
        rw [liftMat_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [hsum_v' ⟨p.1 % N ^ k, Nat.mod_lt _ (pow_pos hN k)⟩]
        dsimp only [v']
        ring
      exact le_perronRoot_of_nonneg_mulVec_eq_smul (liftMat_nonneg hN hs) hv'_nonneg hv'_ne hLv'

private lemma colSum_baseMat {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin N → Fin (N ^ k) → ℝ) (j : Fin (N ^ k)) :
    (∑ r : Fin (N ^ k), baseMat N hN k hk s r j) = ∑ i : Fin N, s i j := by
  dsimp only [baseMat]
  rw [← Finset.sum_filter]
  symm
  have hjdiv : j.1 / N < N ^ (k - 1) := fin_div_lt_of_eq_mul hN (pow_eq_mul_pred hk) j
  have hlt : ∀ i : Fin N, i.1 * N ^ (k - 1) + j.1 / N < N ^ k := fun i ↦ by
    have h1 : i.1 * N ^ (k - 1) + j.1 / N < i.1 * N ^ (k - 1) + N ^ (k - 1) :=
      Nat.add_lt_add_left hjdiv _
    have h2 : i.1 * N ^ (k - 1) + N ^ (k - 1) = (i.1 + 1) * N ^ (k - 1) := by ring
    have h3 : (i.1 + 1) * N ^ (k - 1) ≤ N * N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
    have h4 : N * N ^ (k - 1) = N ^ k := (pow_eq_pred_mul hk).symm
    omega
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ ⟨i.1 * N ^ (k - 1) + j.1 / N, hlt i⟩)
    ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm i.1 (N ^ (k - 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hjdiv]
  · intro i₁ _ i₂ _ h
    have hval : i₁.1 * N ^ (k - 1) + j.1 / N = i₂.1 * N ^ (k - 1) + j.1 / N :=
      congrArg Fin.val h
    have hmul : i₁.1 * N ^ (k - 1) = i₂.1 * N ^ (k - 1) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hN (k - 1)) hmul)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨⟨r.1 / N ^ (k - 1), div_pow_pred_lt hN hk r⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [hr, Nat.div_add_mod']
  · intro i _
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [mul_comm i.1 (N ^ (k - 1)), Nat.mul_add_div (pow_pos hN (k - 1)),
      Nat.div_eq_of_lt hjdiv, add_zero]

/-! ### Monotonicity and Convergence of $\rho(\overline{M}_k)$ and $\rho(\underline{M}_k)$ -/

namespace GenAffineFIF

variable (G : GenAffineFIF)

private lemma upperMat_eq_baseMat (k : ℕ) (hk : 1 ≤ k) :
    G.upperMat k hk = baseMat G.N G.N_pos k hk (G.sBar k) := by
  ext r j
  rw [G.upperMat_apply]
  rfl

private lemma lowerMat_eq_baseMat (k : ℕ) (hk : 1 ≤ k) :
    G.lowerMat k hk = baseMat G.N G.N_pos k hk (G.sUnder k) := by
  ext r j
  rw [G.lowerMat_apply]
  rfl

private lemma sBar_succ_le (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ (k + 1))) :
    G.sBar (k + 1) i j ≤
      G.sBar k i ⟨j.1 / G.N, fin_div_lt_of_eq_mul G.N_pos (pow_succ G.N k) j⟩ := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_sBar (k + 1) i j
  rw [← hEq]
  let ℓ : Fin (G.N ^ k) := ⟨j.1 / G.N, fin_div_lt_of_eq_mul G.N_pos (pow_succ G.N k) j⟩
  let d : Fin G.N := ⟨j.1 % G.N, Nat.mod_lt _ G.N_pos⟩
  have hsub := subIcc_succ_subset G.N_pos G.hx.le k ℓ d
  have hj : (⟨ℓ.1 * G.N + d.1, by
      calc ℓ.1 * G.N + d.1 < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
        _ = (ℓ.1 + 1) * G.N := by ring
        _ ≤ G.N ^ k * G.N := Nat.mul_le_mul_right G.N ℓ.isLt
        _ = G.N ^ (k + 1) := by rw [pow_succ]⟩ : Fin (G.N ^ (k + 1))) = j :=
    Fin.ext (Nat.div_add_mod' j.1 G.N)
  rw [hj] at hsub
  exact G.abs_S_le_sBar (hsub hx)

private lemma sUnder_le_sUnder_succ (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ (k + 1))) :
    G.sUnder k i ⟨j.1 / G.N, fin_div_lt_of_eq_mul G.N_pos (pow_succ G.N k) j⟩ ≤
      G.sUnder (k + 1) i j := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_sUnder (k + 1) i j
  rw [← hEq]
  let ℓ : Fin (G.N ^ k) := ⟨j.1 / G.N, fin_div_lt_of_eq_mul G.N_pos (pow_succ G.N k) j⟩
  let d : Fin G.N := ⟨j.1 % G.N, Nat.mod_lt _ G.N_pos⟩
  have hsub := subIcc_succ_subset G.N_pos G.hx.le k ℓ d
  have hj : (⟨ℓ.1 * G.N + d.1, by
      calc ℓ.1 * G.N + d.1 < ℓ.1 * G.N + G.N := Nat.add_lt_add_left d.isLt _
        _ = (ℓ.1 + 1) * G.N := by ring
        _ ≤ G.N ^ k * G.N := Nat.mul_le_mul_right G.N ℓ.isLt
        _ = G.N ^ (k + 1) := by rw [pow_succ]⟩ : Fin (G.N ^ (k + 1))) = j :=
    Fin.ext (Nat.div_add_mod' j.1 G.N)
  rw [hj] at hsub
  exact G.sUnder_le_abs_S (hsub hx)

/-- The spectral radii of the upper vertical scaling matrices form a nonincreasing sequence:
$\rho(\overline{M}_{k+1}) \le \rho(\overline{M}_k)$ for all $k \ge 1$. -/
theorem perronRoot_upperMat_antitone (k : ℕ) (hk : 1 ≤ k) :
    Matrix.perronRoot (G.upperMat (k + 1) (by omega)) ≤ Matrix.perronRoot (G.upperMat k hk) := by
  have hle : ∀ r j : Fin (G.N ^ (k + 1)),
      G.upperMat (k + 1) (by omega) r j ≤ liftMat G.N G.N_pos k (G.sBar k) r j := by
    intro r j
    rw [G.upperMat_apply]
    dsimp only [liftMat]
    simp only [Nat.add_sub_cancel]
    split_ifs with hcond
    · have h1 := G.sBar_succ_le k ⟨r.1 / G.N ^ k, div_pow_lt G.N_pos r⟩ j
      have hidx : (⟨j.1 / G.N, fin_div_lt_of_eq_mul G.N_pos (pow_succ G.N k) j⟩ :
          Fin (G.N ^ k)) = ⟨r.1 % G.N ^ k, Nat.mod_lt _ (pow_pos G.N_pos k)⟩ := Fin.ext hcond
      rwa [hidx] at h1
    · exact le_rfl
  calc Matrix.perronRoot (G.upperMat (k + 1) (by omega))
      ≤ Matrix.perronRoot (liftMat G.N G.N_pos k (G.sBar k)) :=
        perronRoot_mono_of_nonneg (G.upperMat_nonneg (k + 1) (by omega)) hle
    _ = Matrix.perronRoot (baseMat G.N G.N_pos k hk (G.sBar k)) :=
        perronRoot_liftMat_eq G.N_pos hk (G.sBar_nonneg k)
    _ = Matrix.perronRoot (G.upperMat k hk) := by rw [G.upperMat_eq_baseMat k hk]

/-- The upper spectral radius limit $\rho^*$ is nonnegative. -/
theorem rhoSup_nonneg : 0 ≤ G.rhoSup := by
  rw [G.rhoSup_def]
  exact Real.iInf_nonneg fun k ↦ Matrix.perronRoot_nonneg _

/-- The limit $\rho^*$ bounds every $\rho(\overline{M}_k)$ from below. -/
theorem rhoSup_le_perronRoot_upperMat (k : ℕ) (hk : 1 ≤ k) :
    G.rhoSup ≤ Matrix.perronRoot (G.upperMat k hk) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [G.rhoSup_def]
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Matrix.perronRoot_nonneg _⟩
  exact ciInf_le hbdd m

/-- The sequence $\rho(\overline{M}_{k+1})$ converges to $\rho^*$ as $k \to \infty$. -/
theorem tendsto_perronRoot_upperMat :
    Tendsto (fun k : ℕ ↦ Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k)))
      atTop (𝓝 G.rhoSup) := by
  rw [G.rhoSup_def]
  have hanti : Antitone (fun k : ℕ ↦ Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k))) :=
    antitone_nat_of_succ_le fun k ↦ G.perronRoot_upperMat_antitone (k + 1) (Nat.succ_pos k)
  have hbdd : BddBelow (Set.range fun k : ℕ ↦
      Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Matrix.perronRoot_nonneg _⟩
  exact tendsto_atTop_ciInf hanti hbdd

/-- The spectral radii of the lower vertical scaling matrices form a nondecreasing sequence:
$\rho(\underline{M}_k) \le \rho(\underline{M}_{k+1})$ for all $k \ge 1$. -/
theorem perronRoot_lowerMat_monotone (k : ℕ) (hk : 1 ≤ k) :
    Matrix.perronRoot (G.lowerMat k hk) ≤ Matrix.perronRoot (G.lowerMat (k + 1) (by omega)) := by
  have hle : ∀ r j : Fin (G.N ^ (k + 1)),
      liftMat G.N G.N_pos k (G.sUnder k) r j ≤ G.lowerMat (k + 1) (by omega) r j := by
    intro r j
    rw [G.lowerMat_apply]
    dsimp only [liftMat]
    simp only [Nat.add_sub_cancel]
    split_ifs with hcond
    · have h1 := G.sUnder_le_sUnder_succ k ⟨r.1 / G.N ^ k, div_pow_lt G.N_pos r⟩ j
      have hidx : (⟨j.1 / G.N, fin_div_lt_of_eq_mul G.N_pos (pow_succ G.N k) j⟩ :
          Fin (G.N ^ k)) = ⟨r.1 % G.N ^ k, Nat.mod_lt _ (pow_pos G.N_pos k)⟩ := Fin.ext hcond
      rwa [hidx] at h1
    · exact le_rfl
  calc Matrix.perronRoot (G.lowerMat k hk)
      = Matrix.perronRoot (baseMat G.N G.N_pos k hk (G.sUnder k)) := by
        rw [G.lowerMat_eq_baseMat k hk]
    _ = Matrix.perronRoot (liftMat G.N G.N_pos k (G.sUnder k)) :=
        (perronRoot_liftMat_eq G.N_pos hk (G.sUnder_nonneg k)).symm
    _ ≤ Matrix.perronRoot (G.lowerMat (k + 1) (by omega)) :=
        perronRoot_mono_of_nonneg (liftMat_nonneg G.N_pos (G.sUnder_nonneg k)) hle

/-- At every level $k \ge 1$, $\rho(\underline{M}_k) \le \rho(\overline{M}_k)$. -/
theorem perronRoot_lowerMat_le_perronRoot_upperMat (k : ℕ) (hk : 1 ≤ k) :
    Matrix.perronRoot (G.lowerMat k hk) ≤ Matrix.perronRoot (G.upperMat k hk) :=
  perronRoot_mono_of_nonneg (G.lowerMat_nonneg k hk) (G.lowerMat_le_upperMat k hk)

private lemma bddAbove_perronRoot_lowerMat :
    BddAbove (Set.range fun k : ℕ ↦
      Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k))) := by
  refine ⟨Matrix.perronRoot (G.upperMat 1 le_rfl), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hanti : Antitone (fun n : ℕ ↦ Matrix.perronRoot (G.upperMat (n + 1) (Nat.succ_pos n))) :=
    antitone_nat_of_succ_le fun n ↦ G.perronRoot_upperMat_antitone (n + 1) (Nat.succ_pos n)
  exact (G.perronRoot_lowerMat_le_perronRoot_upperMat (k + 1) (Nat.succ_pos k)).trans
    (hanti (Nat.zero_le k))

/-- Every $\rho(\underline{M}_k)$ is bounded above by the lower spectral radius limit $\rho_*$. -/
theorem perronRoot_lowerMat_le_rhoInf (k : ℕ) (hk : 1 ≤ k) :
    Matrix.perronRoot (G.lowerMat k hk) ≤ G.rhoInf := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [G.rhoInf_def]
  exact le_ciSup G.bddAbove_perronRoot_lowerMat m

/-- The lower spectral radius limit $\rho_*$ is nonnegative. -/
theorem rhoInf_nonneg : 0 ≤ G.rhoInf :=
  (Matrix.perronRoot_nonneg _).trans (G.perronRoot_lowerMat_le_rhoInf 1 le_rfl)

/-- The sequence $\rho(\underline{M}_{k+1})$ converges to $\rho_*$ as $k \to \infty$. -/
theorem tendsto_perronRoot_lowerMat :
    Tendsto (fun k : ℕ ↦ Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)))
      atTop (𝓝 G.rhoInf) := by
  rw [G.rhoInf_def]
  have hmono : Monotone (fun k : ℕ ↦ Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k))) :=
    monotone_nat_of_le_succ fun k ↦ G.perronRoot_lowerMat_monotone (k + 1) (Nat.succ_pos k)
  exact tendsto_atTop_ciSup hmono G.bddAbove_perronRoot_lowerMat

/-! ### Column-Sum Sandwich Inequalities and Equality Criteria -/

private lemma exists_mem_subIcc {x : ℝ} (hx : x ∈ G.domainI) (k : ℕ) :
    ∃ j : Fin (G.N ^ k), x ∈ subIcc G.N G.x₀ G.xN k j := by
  have hNk : (0 : ℝ) < (G.N : ℝ) ^ k := pow_pos G.N_cast_pos k
  have hlen : 0 < G.xN - G.x₀ := G.length_pos
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨⟨G.N ^ k - 1, Nat.sub_lt (pow_pos G.N_pos k) Nat.one_pos⟩, ?_⟩
    rw [subIcc_eq_Icc]
    constructor
    · rw [subIccLeft_def]
      have hsub : ((G.N ^ k - 1 : ℕ) : ℝ) ≤ (G.N : ℝ) ^ k := by
        have : G.N ^ k - 1 ≤ G.N ^ k := Nat.sub_le _ _
        exact_mod_cast this
      have hdiv : ((G.N ^ k - 1 : ℕ) : ℝ) / (G.N : ℝ) ^ k ≤ 1 := (div_le_one hNk).mpr hsub
      have hmul := mul_le_mul_of_nonneg_right hdiv hlen.le
      linarith
    · rw [subIccRight_def]
      have h1 : ((G.N ^ k - 1 : ℕ) : ℝ) + 1 = (G.N : ℝ) ^ k := by
        have hpos : 1 ≤ G.N ^ k := pow_pos G.N_pos k
        have hnat : G.N ^ k - 1 + 1 = G.N ^ k := Nat.sub_add_cancel hpos
        exact_mod_cast hnat
      rw [h1, div_self hNk.ne']
      linarith
  · set t := (x - G.x₀) / (G.xN - G.x₀) * (G.N : ℝ) ^ k
    have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hlen.le) hNk.le
    have htlt : t < (G.N : ℝ) ^ k := by
      have h1 : (x - G.x₀) / (G.xN - G.x₀) < 1 := (div_lt_one hlen).mpr (by linarith)
      have h2 := mul_lt_mul_of_pos_right h1 hNk
      linarith
    let n : ℕ := ⌊t⌋₊
    have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_n : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hn_lt : n < G.N ^ k := by
      have : (n : ℝ) < (G.N : ℝ) ^ k := lt_of_le_of_lt hn_le htlt
      exact_mod_cast this
    refine ⟨⟨n, hn_lt⟩, ?_⟩
    rw [subIcc_eq_Icc, subIccLeft_def, subIccRight_def]
    constructor
    · have hdiv : (n : ℝ) / (G.N : ℝ) ^ k ≤ (x - G.x₀) / (G.xN - G.x₀) := by
        rw [div_le_iff₀ hNk]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv hlen.le
      rw [div_mul_cancel₀ _ hlen.ne'] at hmul
      linarith
    · have hdiv : (x - G.x₀) / (G.xN - G.x₀) ≤ ((n : ℝ) + 1) / (G.N : ℝ) ^ k := by
        rw [le_div_iff₀ hNk]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv hlen.le
      rw [div_mul_cancel₀ _ hlen.ne'] at hmul
      linarith

private lemma abs_sub_le_len_div_pow {k : ℕ} {j : Fin (G.N ^ k)} {x y : ℝ}
    (hx : x ∈ subIcc G.N G.x₀ G.xN k j) (hy : y ∈ subIcc G.N G.x₀ G.xN k j) :
    |x - y| ≤ (G.xN - G.x₀) / (G.N : ℝ) ^ k := by
  rw [← Real.dist_eq, ← diam_subIcc G.N_pos G.hx.le k j]
  exact Metric.dist_le_diam_of_mem (isCompact_subIcc G.N G.x₀ G.xN k j).isBounded hx hy

private lemma tendsto_const_div_pow_zero (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / (G.N : ℝ) ^ k) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((G.N : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr G.N_cast_pos.le)
      (inv_lt_one_of_one_lt₀ G.N_cast_gt_one)
  have hmul : Tendsto (fun k : ℕ ↦ c * ((G.N : ℝ)⁻¹) ^ k) atTop (𝓝 (c * 0)) :=
    hinv.const_mul c
  rw [mul_zero] at hmul
  exact hmul.congr fun k ↦ by rw [inv_pow, div_eq_mul_inv]

private lemma sBar_sub_sUnder_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (i : Fin G.N) (j : Fin (G.N ^ k)),
      G.sBar k i j - G.sUnder k i j ≤ ε := by
  have hi : ∀ i : Fin G.N, ∀ᶠ k : ℕ in atTop,
      ∀ j : Fin (G.N ^ k), G.sBar k i j - G.sUnder k i j ≤ ε := by
    intro i
    have huc : UniformContinuousOn (G.S i) G.domainI :=
      G.isCompact_domainI.uniformContinuousOn_of_continuous (G.continuousOn_S i)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have hlim := (G.tendsto_const_div_pow_zero (G.xN - G.x₀)).eventually (gt_mem_nhds hδ_pos)
    refine hlim.mono fun k hk j ↦ ?_
    obtain ⟨x₁, hx₁, hEq₁⟩ := G.exists_eq_sBar k i j
    obtain ⟨x₂, hx₂, hEq₂⟩ := G.exists_eq_sUnder k i j
    have hx₁I : x₁ ∈ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j hx₁
    have hx₂I : x₂ ∈ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j hx₂
    have hdist : dist x₁ x₂ < δ := by
      rw [Real.dist_eq]
      exact (G.abs_sub_le_len_div_pow hx₁ hx₂).trans_lt hk
    have hSdist : |G.S i x₁ - G.S i x₂| < ε := by
      simpa [Real.dist_eq] using hδ x₁ hx₁I x₂ hx₂I hdist
    have hdiff : G.sBar k i j - G.sUnder k i j ≤ |G.S i x₁ - G.S i x₂| := by
      rw [← hEq₁, ← hEq₂]
      exact (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub (G.S i x₁) (G.S i x₂))
    exact hdiff.trans hSdist.le
  exact (eventually_all.mpr hi).mono fun k hk i j ↦ hk i j

private lemma gammaSup_le_gammaBar (k : ℕ) : G.gammaSup ≤ G.gammaBar k := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_gammaSup
  obtain ⟨j, hj⟩ := G.exists_mem_subIcc hx k
  rw [← hEq, G.sumFunc_apply, G.gammaBar_def]
  exact (Finset.sum_le_sum fun i _ ↦ G.abs_S_le_sBar hj).trans
    (Finset.le_sup' (fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sBar k i j) (Finset.mem_univ j))

/-- The upper column-sum bounds $\overline{\gamma}_k$ converge to $\gamma^*$ as $k \to \infty$. -/
theorem tendsto_gammaBar_gammaSup : Tendsto G.gammaBar atTop (𝓝 G.gammaSup) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < (ε / 2) / G.N := div_pos (half_pos hε) G.N_cast_pos
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (G.sBar_sub_sUnder_eventually_le ((ε / 2) / G.N) hη)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hle : G.gammaBar k ≤ G.gammaSup + ε / 2 := by
    rw [G.gammaBar_def, Finset.sup'_le_iff]
    intro j _
    obtain ⟨x, hx⟩ := subIcc_nonempty (N := G.N) G.hx.le k j
    have hxI : x ∈ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j hx
    have hterm : ∀ i : Fin G.N, G.sBar k i j ≤ |G.S i x| + (ε / 2) / G.N := fun i ↦ by
      have h1 := hK k hk i j
      have h2 : G.sUnder k i j ≤ |G.S i x| := G.sUnder_le_abs_S hx
      linarith
    calc ∑ i : Fin G.N, G.sBar k i j
        ≤ ∑ i : Fin G.N, (|G.S i x| + (ε / 2) / G.N) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = G.sumFunc x + G.N * ((ε / 2) / G.N) := by
          rw [Finset.sum_add_distrib, ← G.sumFunc_apply, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = G.sumFunc x + ε / 2 := by rw [mul_div_cancel₀ _ G.N_cast_pos.ne']
      _ ≤ G.gammaSup + ε / 2 := by linarith [G.sumFunc_le_gammaSup hxI]
  have hge : G.gammaSup ≤ G.gammaBar k := G.gammaSup_le_gammaBar k
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

private lemma gammaUnder_le_gammaInf (k : ℕ) : G.gammaUnder k ≤ G.gammaInf := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_gammaInf
  obtain ⟨j, hj⟩ := G.exists_mem_subIcc hx k
  rw [← hEq, G.sumFunc_apply, G.gammaUnder_def]
  exact (Finset.inf'_le (fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sUnder k i j)
    (Finset.mem_univ j)).trans (Finset.sum_le_sum fun i _ ↦ G.sUnder_le_abs_S hj)

/-- The lower column-sum bounds $\underline{\gamma}_k$ converge to $\gamma_*$ as $k \to \infty$. -/
theorem tendsto_gammaUnder_gammaInf : Tendsto G.gammaUnder atTop (𝓝 G.gammaInf) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < (ε / 2) / G.N := div_pos (half_pos hε) G.N_cast_pos
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (G.sBar_sub_sUnder_eventually_le ((ε / 2) / G.N) hη)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hge : G.gammaInf - ε / 2 ≤ G.gammaUnder k := by
    rw [G.gammaUnder_def, Finset.le_inf'_iff]
    intro j _
    obtain ⟨x, hx⟩ := subIcc_nonempty (N := G.N) G.hx.le k j
    have hxI : x ∈ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j hx
    have hterm : ∀ i : Fin G.N, |G.S i x| - (ε / 2) / G.N ≤ G.sUnder k i j := fun i ↦ by
      have h1 := hK k hk i j
      have h2 : |G.S i x| ≤ G.sBar k i j := G.abs_S_le_sBar hx
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_sub_distrib, ← G.sumFunc_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ G.N_cast_pos.ne'] at hsum
    linarith [G.gammaInf_le_sumFunc hxI]
  have hle : G.gammaUnder k ≤ G.gammaInf := G.gammaUnder_le_gammaInf k
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

/-- At every level $k \ge 1$, the minimum column sum $\underline{\gamma}_k$ bounds
$\rho(\underline{M}_k)$ from below. -/
theorem gammaUnder_le_perronRoot_lowerMat (k : ℕ) (hk : 1 ≤ k) :
    G.gammaUnder k ≤ Matrix.perronRoot (G.lowerMat k hk) := by
  have : Nonempty (Fin (G.N ^ k)) := ⟨⟨0, pow_pos G.N_pos k⟩⟩
  have hnn : ∀ r j, 0 ≤ (G.lowerMat k hk)ᵀ r j := fun r j ↦ G.lowerMat_nonneg k hk j r
  have hc0 : 0 ≤ G.gammaUnder k := by
    rw [G.gammaUnder_def, Finset.le_inf'_iff]
    intro j _
    exact Finset.sum_nonneg fun i _ ↦ G.sUnder_nonneg k i j
  have hrow : ∀ j : Fin (G.N ^ k),
      G.gammaUnder k ≤ ∑ r : Fin (G.N ^ k), (G.lowerMat k hk)ᵀ j r := by
    intro j
    have hsum : (∑ r : Fin (G.N ^ k), (G.lowerMat k hk)ᵀ j r) = ∑ i : Fin G.N, G.sUnder k i j := by
      simp only [Matrix.transpose_apply]
      rw [G.lowerMat_eq_baseMat k hk]
      exact colSum_baseMat G.N_pos hk (G.sUnder k) j
    rw [hsum, G.gammaUnder_def]
    exact Finset.inf'_le (fun j : Fin (G.N ^ k) ↦ ∑ i : Fin G.N, G.sUnder k i j) (Finset.mem_univ j)
  rw [← perronRoot_transpose]
  exact Matrix.le_perronRoot_of_le_rowSum hnn hc0 hrow

/-- At every level $k \ge 1$, the maximum column sum $\overline{\gamma}_k$ bounds
$\rho(\overline{M}_k)$ from above. -/
theorem perronRoot_upperMat_le_gammaBar (k : ℕ) (hk : 1 ≤ k) :
    Matrix.perronRoot (G.upperMat k hk) ≤ G.gammaBar k := by
  have : Nonempty (Fin (G.N ^ k)) := ⟨⟨0, pow_pos G.N_pos k⟩⟩
  have h1 := perronRoot_le_sup'_colSum (G.upperMat_nonneg k hk)
  refine h1.trans_eq ?_
  rw [G.gammaBar_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [G.upperMat_eq_baseMat k hk]
  exact colSum_baseMat G.N_pos hk (G.sBar k) j

/-- Sandwich lower bound $\gamma_* \le \rho_*$. -/
theorem gammaInf_le_rhoInf : G.gammaInf ≤ G.rhoInf := by
  have hle : ∀ k : ℕ,
      G.gammaUnder (k + 1) ≤ Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)) :=
    fun k ↦ G.gammaUnder_le_perronRoot_lowerMat (k + 1) (Nat.succ_pos k)
  have hlim : Tendsto (fun k : ℕ ↦ G.gammaUnder (k + 1)) atTop (𝓝 G.gammaInf) :=
    G.tendsto_gammaUnder_gammaInf.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto hlim G.tendsto_perronRoot_lowerMat (Eventually.of_forall hle)

/-- Ordering between the lower and upper spectral radius limits: $\rho_* \le \rho^*$. -/
theorem rhoInf_le_rhoSup : G.rhoInf ≤ G.rhoSup := by
  have hle : ∀ k : ℕ,
      Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)) ≤
        Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k)) :=
    fun k ↦ G.perronRoot_lowerMat_le_perronRoot_upperMat (k + 1) (Nat.succ_pos k)
  exact le_of_tendsto_of_tendsto G.tendsto_perronRoot_lowerMat G.tendsto_perronRoot_upperMat
    (Eventually.of_forall hle)

/-- Sandwich upper bound $\rho^* \le \gamma^*$. -/
theorem rhoSup_le_gammaSup : G.rhoSup ≤ G.gammaSup := by
  have hle : ∀ k : ℕ,
      Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k)) ≤ G.gammaBar (k + 1) :=
    fun k ↦ G.perronRoot_upperMat_le_gammaBar (k + 1) (Nat.succ_pos k)
  have hlim : Tendsto (fun k : ℕ ↦ G.gammaBar (k + 1)) atTop (𝓝 G.gammaSup) :=
    G.tendsto_gammaBar_gammaSup.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto G.tendsto_perronRoot_upperMat hlim (Eventually.of_forall hle)

/-- If the sum function $\gamma$ is constant on $I$ with value $\gamma_0$, then
$\rho_* = \rho^* = \gamma_0$. -/
theorem rhoInf_eq_rhoSup_of_const_sumFunc {γ₀ : ℝ}
    (hconst : ∀ x ∈ G.domainI, G.sumFunc x = γ₀) :
    G.rhoInf = γ₀ ∧ G.rhoSup = γ₀ := by
  obtain ⟨x₁, hx₁, hEq₁⟩ := G.exists_eq_gammaInf
  obtain ⟨x₂, hx₂, hEq₂⟩ := G.exists_eq_gammaSup
  have hinf : G.gammaInf = γ₀ := by rw [← hEq₁, hconst x₁ hx₁]
  have hsup : G.gammaSup = γ₀ := by rw [← hEq₂, hconst x₂ hx₂]
  have h1 := G.gammaInf_le_rhoInf
  have h2 := G.rhoInf_le_rhoSup
  have h3 := G.rhoSup_le_gammaSup
  constructor <;> linarith

/-- If every vertical scaling function satisfies $|S_i(x)| > 0$ throughout $I$, then the lower
and upper spectral radius limits coincide: $\rho_* = \rho^*$. -/
theorem rhoInf_eq_rhoSup_of_pos_S
    (hpos : ∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 < |G.S i x|) :
    G.rhoInf = G.rhoSup := by
  have hmin_ex : ∀ i : Fin G.N, ∃ m > 0, ∀ x ∈ G.domainI, m ≤ |G.S i x| := by
    intro i
    obtain ⟨x, hx, hmin⟩ :=
      G.isCompact_domainI.exists_isMinOn G.domainI_nonempty (G.continuousOn_S i).abs
    exact ⟨|G.S i x|, hpos i x hx, fun y hy ↦ hmin hy⟩
  choose m hm_pos hm_le using hmin_ex
  have hne : (Finset.univ : Finset (Fin G.N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, G.N_pos⟩⟩
  set sStar : ℝ := Finset.univ.inf' hne m
  have hsStar_pos : 0 < sStar := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hm_pos i
  have hsStar_le : ∀ (k : ℕ) (i : Fin G.N) (j : Fin (G.N ^ k)), sStar ≤ G.sUnder k i j := by
    intro k i j
    obtain ⟨x, hx, hEq⟩ := G.exists_eq_sUnder k i j
    rw [← hEq]
    exact (Finset.inf'_le m (Finset.mem_univ i)).trans
      (hm_le i x (subIcc_subset_Icc G.N_pos G.hx.le k j hx))
  have h_mul : ∀ ε : ℝ, 0 < ε → G.rhoSup ≤ (1 + ε) * G.rhoInf := by
    intro ε hε
    obtain ⟨k₀, hk₀⟩ :=
      eventually_atTop.mp (G.sBar_sub_sUnder_eventually_le (ε * sStar) (mul_pos hε hsStar_pos))
    have hrho_ev : ∀ᶠ k : ℕ in atTop,
        Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k)) ≤
          (1 + ε) * Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)) := by
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
      have hk1 : k₀ ≤ k + 1 := hk.trans (Nat.le_succ k)
      have hsBar_le : ∀ (i : Fin G.N) (j : Fin (G.N ^ (k + 1))),
          G.sBar (k + 1) i j ≤ (1 + ε) * G.sUnder (k + 1) i j := fun i j ↦ by
        have hdiff := hk₀ (k + 1) hk1 i j
        have hmul_le : ε * sStar ≤ ε * G.sUnder (k + 1) i j :=
          mul_le_mul_of_nonneg_left (hsStar_le (k + 1) i j) hε.le
        linarith
      have hentry : ∀ r j : Fin (G.N ^ (k + 1)),
          G.upperMat (k + 1) (Nat.succ_pos k) r j ≤
            ((1 + ε) • G.lowerMat (k + 1) (Nat.succ_pos k)) r j := by
        intro r j
        rw [Matrix.smul_apply, smul_eq_mul, G.upperMat_apply, G.lowerMat_apply]
        split_ifs
        · exact hsBar_le _ j
        · simp
      calc Matrix.perronRoot (G.upperMat (k + 1) (Nat.succ_pos k))
          ≤ Matrix.perronRoot ((1 + ε) • G.lowerMat (k + 1) (Nat.succ_pos k)) :=
            perronRoot_mono_of_nonneg (G.upperMat_nonneg (k + 1) (Nat.succ_pos k)) hentry
        _ = (1 + ε) * Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)) :=
            perronRoot_smul_of_nonneg (G.lowerMat_nonneg (k + 1) (Nat.succ_pos k)) (by linarith)
    have hrhs_lim : Tendsto (fun k : ℕ ↦
        (1 + ε) * Matrix.perronRoot (G.lowerMat (k + 1) (Nat.succ_pos k)))
        atTop (𝓝 ((1 + ε) * G.rhoInf)) :=
      G.tendsto_perronRoot_lowerMat.const_mul (1 + ε)
    exact le_of_tendsto_of_tendsto G.tendsto_perronRoot_upperMat hrhs_lim hrho_ev
  have hsup_le_inf : G.rhoSup ≤ G.rhoInf := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hden : 0 < G.rhoInf + 1 := by linarith [G.rhoInf_nonneg]
    have hε : 0 < δ / (G.rhoInf + 1) := div_pos hδ hden
    have h1 := h_mul (δ / (G.rhoInf + 1)) hε
    have hfrac : G.rhoInf / (G.rhoInf + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h2 : δ / (G.rhoInf + 1) * G.rhoInf ≤ δ := by
      have : δ / (G.rhoInf + 1) * G.rhoInf = δ * (G.rhoInf / (G.rhoInf + 1)) := by ring
      rw [this]
      nlinarith
    linarith
  exact le_antisymm G.rhoInf_le_rhoSup hsup_le_inf

end GenAffineFIF

end Papers.arxiv_2308_07786

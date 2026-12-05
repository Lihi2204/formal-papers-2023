module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Petrov, Nikolai Zamarashkin,
   "Sufficient recovery conditions for noise-buried low rank tensors", arXiv:2312.02088v2,
   https://arxiv.org/abs/2312.02088. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02088.Conditioning
public import Papers.arxiv_2312_02088.Embedding
public import Papers.arxiv_2312_02088.GaussianWidth

/-!
# Compiled-Source Discrepancy Disproofs for `arXiv:2312.02088v2`

This module formalizes compiling counterexamples under standard Lean axioms for two discrepancies
in the compiled source `article.tex` (`arXiv:2312.02088v2`),
documented in `Papers/arxiv_2312_02088/README.md` (`## Formalization Notes`):

1. **Section 4, eq. `\label{eq:unboundcond}` (`article.tex:241-254`)**: the displayed $8 \times 2$
   matrix (`paperUnboundCondBasis`) places $1 / \sqrt{3}$ at $0$-indexed rows $1, 3, 7$
   ($1$-indexed rows $2, 4, 8$). We prove `paperUnboundCondBasis_not_mem_q2Set`: this literal
   matrix does not belong to $\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$. The intended
   $3$-qubit $W$-state boundary matrix (`wStateBasis`, $0$-indexed rows $1, 2, 4$) is proved to
   satisfy $\hat{Q} \in \mathcal{Q}_2 \setminus \bigcup_{\Omega} \mathcal{Q}_{2,\Omega}$ in
   `Papers.arxiv_2312_02088.GaussianWidth`.
2. **Section 4, proof of Lemma 4.5 (`article.tex:512-515`)**: the intermediate Gram residual bound
   $\|\Delta_c\|_F \le 8 \zeta / \Omega^2$ fails under the hypotheses of Lemma 4.5
   (`gram_residual_paper_bound_counterexample`), where the sharp scaling is $O(\zeta / \Omega)$
   (`frobenius_norm_gram_kroneckerFactorMatrix_sub_le`). Lemma 4.5 itself remains valid and is
   proved directly in `Papers.arxiv_2312_02088.Embedding` without using the $\Delta_c$
   Neumann-series estimate.

## Main declarations

* `Papers.arxiv_2312_02088.paperUnboundCondBasis`,
  `Papers.arxiv_2312_02088.isOrthonormalCols_paperUnboundCondBasis`,
  `Papers.arxiv_2312_02088.paperUnboundCondBasis_not_mem_q2Set`:
  literal displayed matrix from `\label{eq:unboundcond}` and disproof of membership in
  $\mathcal{Q}_2$.
* `Papers.arxiv_2312_02088.gram_residual_paper_bound_counterexample`:
  concrete counterexample ($d = \Omega = 100$, $m = 2$, $\zeta = 1$) disproving the intermediate
  bound $\|\Delta_c\|_F \le 8 \zeta / \Omega^2$ from `article.tex:512-515`.

## Source correspondence

* `article.tex`, Section 4 (`\label{eq:unboundcond}`, lines 241–254;
  proof of Lemma 4.5, lines 512–515, 534–545).

## Formalization notes

See `Papers/arxiv_2312_02088/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2312_02088

open Matrix
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Disproof of the Literal Displayed Matrix in `\label{eq:unboundcond}` -/

section UnboundCondErratum

/-- The literal $8 \times 2$ matrix displayed in `arXiv:2312.02088v2` Section 4
(`\label{eq:unboundcond}`, `article.tex:243-253`), with column-2 entries $1/\sqrt{3}$ at
$0$-indexed rows $1, 3, 7$ ($1$-indexed rows $2, 4, 8$). -/
noncomputable def paperUnboundCondBasis : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ :=
  Matrix.of fun p j ↦
    if j = 0 then
      if p.val = 0 then 1 else 0
    else
      if p.val = 1 ∨ p.val = 3 ∨ p.val = 7 then 1 / Real.sqrt 3 else 0

theorem paperUnboundCondBasis_def :
    paperUnboundCondBasis =
      Matrix.of fun p j ↦
        if j = 0 then
          if p.val = 0 then 1 else 0
        else
          if p.val = 1 ∨ p.val = 3 ∨ p.val = 7 then 1 / Real.sqrt 3 else 0 := by rfl

/-- The literal displayed matrix `paperUnboundCondBasis` (`article.tex:243-253`) has orthonormal
columns: $\hat{Q}_{\mathrm{paper}}^T \hat{Q}_{\mathrm{paper}} = I_2$. -/
theorem isOrthonormalCols_paperUnboundCondBasis :
    paperUnboundCondBasis.IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, paperUnboundCondBasis_def, of_apply]
  · change (∑ p : Fin 8, _) = 1; rw [Fin.sum_univ_eight]; norm_num
  · change (∑ p : Fin 8, _) = 0; rw [Fin.sum_univ_eight]; norm_num
  · change (∑ p : Fin 8, _) = 0; rw [Fin.sum_univ_eight]; norm_num
  · have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hval : (∑ p : Fin 8,
        (if (1 : Fin 2) = 0 then if p.val = 0 then (1 : ℝ) else 0
         else if p.val = 1 ∨ p.val = 3 ∨ p.val = 7 then 1 / Real.sqrt 3 else 0) *
        (if (1 : Fin 2) = 0 then if p.val = 0 then (1 : ℝ) else 0
         else if p.val = 1 ∨ p.val = 3 ∨ p.val = 7 then 1 / Real.sqrt 3 else 0)) =
        3 * (1 / Real.sqrt 3) ^ 2 := by
      rw [Fin.sum_univ_eight]
      have h3 : ((3 : Fin 8) : ℕ) = 3 := rfl
      have h4 : ((4 : Fin 8) : ℕ) = 4 := rfl
      have h5 : ((5 : Fin 8) : ℕ) = 5 := rfl
      have h6 : ((6 : Fin 8) : ℕ) = 6 := rfl
      have h7 : ((7 : Fin 8) : ℕ) = 7 := rfl
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        h3, h4, h5, h6, h7, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, true_or, or_true,
        mul_zero, zero_add, add_zero]
      ring
    change (∑ p : Fin 8,
        (if (1 : Fin 2) = 0 then if p.val = 0 then (1 : ℝ) else 0
         else if p.val = 1 ∨ p.val = 3 ∨ p.val = 7 then 1 / Real.sqrt 3 else 0) *
        (if (1 : Fin 2) = 0 then if p.val = 0 then (1 : ℝ) else 0
         else if p.val = 1 ∨ p.val = 3 ∨ p.val = 7 then 1 / Real.sqrt 3 else 0)) = 1
    rw [hval]
    field_simp
    linarith

private theorem exists_mulVec_eq_of_singularValue_one_pos
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hpos : 0 < R.singularValue 1) (y : Fin 2 → ℝ) :
    ∃ α : Fin 2 → ℝ, R *ᵥ α = y := by
  have hlt : 1 < R.rank := (singularValue_pos_iff R 1).mp hpos
  have hle : R.rank ≤ 2 := by simpa using R.rank_le_card_width
  have hrank : Module.finrank ℝ (LinearMap.range R.mulVecLin) =
      Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [← Matrix.rank, Module.finrank_fin_fun]; omega
  have htop : LinearMap.range R.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  have hy : y ∈ LinearMap.range R.mulVecLin := htop ▸ Submodule.mem_top
  exact hy

private theorem isCompact_unitModeFactors_pair_three_two :
    IsCompact {u : (Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) |
      IsUnitModeFactors u.1 ∧ IsUnitModeFactors u.2} := by
  have hS : IsCompact {v : Fin 2 → ℝ | dotProduct v v = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
      refine ⟨1, fun v hv ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
      have hdot : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hv
      fin_cases i
      · change v 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 1)]
      · change v 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 0)]
  have hW : IsCompact {w : Fin 3 → Fin 2 → ℝ | IsUnitModeFactors w} := by
    have heq : {w : Fin 3 → Fin 2 → ℝ | IsUnitModeFactors w} =
        Set.pi Set.univ (fun _ : Fin 3 ↦ {v : Fin 2 → ℝ | dotProduct v v = 1}) := by
      ext w
      simp [isUnitModeFactors_iff]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ hS
  exact hW.prod hW

private theorem iteratedKroneckerVec_three_two (z : Fin 3 → Fin 2 → ℝ) (a b c : Fin 2) :
    iteratedKroneckerVec z
        (⟨a.val + 2 * b.val + 4 * c.val, by
          have := a.isLt; have := b.isLt; have := c.isLt
          change a.val + 2 * b.val + 4 * c.val < 8; omega⟩ : Fin (∏ _ : Fin 3, 2)) =
      z 0 a * z 1 b * z 2 c := by
  have hval : (colMajorEquiv (fun _ : Fin 3 ↦ 2) ![a, b, c] : ℕ) =
      a.val + 2 * b.val + 4 * c.val := by
    rw [val_colMajorEquiv, Fin.sum_univ_three]
    simp
    ring
  have hfin :
      (⟨a.val + 2 * b.val + 4 * c.val, by
        have := a.isLt; have := b.isLt; have := c.isLt
        change a.val + 2 * b.val + 4 * c.val < 8; omega⟩ : Fin (∏ _ : Fin 3, 2)) =
      colMajorEquiv (fun _ : Fin 3 ↦ 2) ![a, b, c] := Fin.ext hval.symm
  rw [hfin, iteratedKroneckerVec_colMajorEquiv, Fin.prod_univ_three]
  simp [mul_assoc]

private theorem paperUnboundCondBasis_unit_in_span_eq {z : Fin 3 → Fin 2 → ℝ}
    (hz : IsUnitModeFactors z)
    (hproj : (paperUnboundCondBasis * paperUnboundCondBasisᵀ) *ᵥ iteratedKroneckerVec z =
      iteratedKroneckerVec z) :
    ∀ s : Fin 3, z s 0 ≠ 0 ∧ z s 1 = 0 := by
  let u := iteratedKroneckerVec z
  let b := (paperUnboundCondBasisᵀ *ᵥ u) 1
  have hu : ∀ p : Fin (∏ _ : Fin 3, 2),
      u p = paperUnboundCondBasis p 0 * (paperUnboundCondBasisᵀ *ᵥ u) 0 +
        paperUnboundCondBasis p 1 * b := fun p ↦ by
    have hp := congrFun hproj p
    rw [← Matrix.mulVec_mulVec] at hp
    simpa [u, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hp.symm
  have h1 : u ⟨1, by decide⟩ = (1 / Real.sqrt 3) * b := by
    simpa [paperUnboundCondBasis_def] using hu ⟨1, by decide⟩
  have h3 : u ⟨3, by decide⟩ = (1 / Real.sqrt 3) * b := by
    simpa [paperUnboundCondBasis_def] using hu ⟨3, by decide⟩
  have h5 : u ⟨5, by decide⟩ = 0 := by
    simpa [paperUnboundCondBasis_def] using hu ⟨5, by decide⟩
  have h7 : u ⟨7, by decide⟩ = (1 / Real.sqrt 3) * b := by
    simpa [paperUnboundCondBasis_def] using hu ⟨7, by decide⟩
  have hminor : u ⟨1, by decide⟩ * u ⟨7, by decide⟩ =
      u ⟨5, by decide⟩ * u ⟨3, by decide⟩ := by
    have k1 : u ⟨1, by decide⟩ = z 0 1 * z 1 0 * z 2 0 := iteratedKroneckerVec_three_two z 1 0 0
    have k3 : u ⟨3, by decide⟩ = z 0 1 * z 1 1 * z 2 0 := iteratedKroneckerVec_three_two z 1 1 0
    have k5 : u ⟨5, by decide⟩ = z 0 1 * z 1 0 * z 2 1 := iteratedKroneckerVec_three_two z 1 0 1
    have k7 : u ⟨7, by decide⟩ = z 0 1 * z 1 1 * z 2 1 := iteratedKroneckerVec_three_two z 1 1 1
    rw [k1, k3, k5, k7]; ring
  have hb : b = 0 := by
    rw [h1, h3, h5, h7, zero_mul] at hminor
    have hmul : (1 / Real.sqrt 3 : ℝ) * b = 0 := mul_self_eq_zero.mp hminor
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hu_zero : ∀ p : Fin (∏ _ : Fin 3, 2), p.val ≠ 0 → u p = 0 := by
    intro p hp0
    rw [hu p, hb, mul_zero, add_zero]
    simp [paperUnboundCondBasis_def, hp0]
  have hu0_sq : u ⟨0, by decide⟩ ^ 2 = 1 := by
    have hnorm : (∑ p : Fin 8, u p * u p) = 1 := hz.dotProduct_iteratedKroneckerVec_self
    rw [Fin.sum_univ_eight] at hnorm
    have h1' : u (1 : Fin 8) = 0 := hu_zero (1 : Fin 8) (by decide)
    have h2' : u (2 : Fin 8) = 0 := hu_zero (2 : Fin 8) (by decide)
    have h3' : u (3 : Fin 8) = 0 := hu_zero (3 : Fin 8) (by decide)
    have h4' : u (4 : Fin 8) = 0 := hu_zero (4 : Fin 8) (by decide)
    have h5' : u (5 : Fin 8) = 0 := hu_zero (5 : Fin 8) (by decide)
    have h6' : u (6 : Fin 8) = 0 := hu_zero (6 : Fin 8) (by decide)
    have h7' : u (7 : Fin 8) = 0 := hu_zero (7 : Fin 8) (by decide)
    rw [h1', h2', h3', h4', h5', h6', h7'] at hnorm
    have h0' : u (0 : Fin 8) * u (0 : Fin 8) = 1 := by linarith
    change u (0 : Fin 8) ^ 2 = 1
    linarith [sq (u (0 : Fin 8))]
  have hprod_sq : z 0 0 ^ 2 * z 1 0 ^ 2 * z 2 0 ^ 2 = 1 := by
    have h0 : u ⟨0, by decide⟩ = z 0 0 * z 1 0 * z 2 0 := iteratedKroneckerVec_three_two z 0 0 0
    rw [h0] at hu0_sq
    linarith [show (z 0 0 * z 1 0 * z 2 0) ^ 2 = z 0 0 ^ 2 * z 1 0 ^ 2 * z 2 0 ^ 2 by ring]
  have hsq_le : ∀ s : Fin 3, z s 0 ^ 2 + z s 1 ^ 2 = 1 := fun s ↦ by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hz.dotProduct_self s
  have hle : ∀ s : Fin 3, z s 0 ^ 2 ≤ 1 := fun s ↦ by linarith [hsq_le s, sq_nonneg (z s 1)]
  have h0_eq : z 0 0 ^ 2 = 1 := by
    have h12 : z 1 0 ^ 2 * z 2 0 ^ 2 ≤ 1 := by
      have := mul_le_mul (hle 1) (hle 2) (sq_nonneg (z 2 0)) zero_le_one
      linarith
    nlinarith [hle 0, sq_nonneg (z 0 0)]
  have h12_eq : z 1 0 ^ 2 * z 2 0 ^ 2 = 1 := by rw [h0_eq, one_mul] at hprod_sq; exact hprod_sq
  have h1_eq : z 1 0 ^ 2 = 1 := by nlinarith [hle 1, hle 2, sq_nonneg (z 1 0)]
  have h2_eq : z 2 0 ^ 2 = 1 := by rw [h1_eq, one_mul] at h12_eq; exact h12_eq
  have hsq_one : ∀ s : Fin 3, z s 0 ^ 2 = 1 := fun s ↦ by fin_cases s <;> assumption
  intro s
  have h0 : z s 0 ^ 2 = 1 := hsq_one s
  have h1 : z s 1 ^ 2 = 0 := by linarith [hsq_le s, h0]
  exact ⟨fun hz0 ↦ by rw [hz0] at h0; norm_num at h0, sq_eq_zero_iff.mp h1⟩

private theorem exists_seq_q2Infty_tendsto {Q₀ : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ}
    (hmem : Q₀ ∈ q2Set (fun _ : Fin 3 ↦ 2)) :
    ∃ Q : ℕ → Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ,
      (∀ k, Q k ∈ q2Infty (fun _ : Fin 3 ↦ 2)) ∧
      Filter.Tendsto Q Filter.atTop (nhds Q₀) := by
  rw [q2Set_def] at hmem
  have hopen : ∀ ε : ℝ, 0 < ε →
      {M : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ |
        ∀ p j, |M p j - Q₀ p j| < ε} ∈ nhds Q₀ := fun ε hε ↦ by
    refine IsOpen.mem_nhds ?_ (fun p j ↦ by simpa using hε)
    have hset : {M : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ |
        ∀ p j, |M p j - Q₀ p j| < ε} =
        ⋂ p, ⋂ j, {M | |M p j - Q₀ p j| < ε} := by ext M; simp
    rw [hset]
    refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous (fun M : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ ↦
        |M p j - Q₀ p j|) := by fun_prop
    exact isOpen_lt hcont continuous_const
  choose Q hQ_ball hQ_mem using fun k : ℕ ↦
    mem_closure_iff_nhds.mp hmem _ (hopen (1 / (k + 1 : ℝ)) (by positivity))
  refine ⟨Q, hQ_mem, tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  calc |Q k p j - Q₀ p j|
      < 1 / (k + 1 : ℝ) := hQ_ball k p j
    _ ≤ 1 / (N + 1 : ℝ) := by gcongr
    _ < ε := hN

private theorem kronecker_rank_two_recurrence
    (α₀ α₁ x00 x01 x10 x11 x20 y00 y01 y10 y11 y20 : ℝ)
    (hx10 : x10 ≠ 0) (hy00 : y00 ≠ 0) :
    α₀ * (x01 * x11 * x20) + α₁ * (y01 * y11 * y20) =
      (x11 / x10) * (α₀ * (x01 * x10 * x20) + α₁ * (y01 * y10 * y20)) +
      (y01 / y00) * (α₀ * (x00 * x11 * x20) + α₁ * (y00 * y11 * y20)) -
      (x11 / x10) * (y01 / y00) * (α₀ * (x00 * x10 * x20) + α₁ * (y00 * y10 * y20)) := by
  field_simp
  ring

private theorem continuous_iteratedKroneckerVec_three_two :
    Continuous (iteratedKroneckerVec (R := ℝ) (d := 3) (n := fun _ : Fin 3 ↦ 2)) := by
  refine continuous_pi fun p ↦ ?_
  have heq : (fun z : Fin 3 → Fin 2 → ℝ ↦ iteratedKroneckerVec z p) =
      fun z ↦ ∏ s : Fin 3, z s ((colMajorEquiv (fun _ : Fin 3 ↦ 2)).symm p s) := by
    ext z
    rw [← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec, colMajorVecEquiv_apply,
      outerProd_apply]
  rw [heq]
  fun_prop

private theorem col1_recurrence_of_q2Infty {Q : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ}
    {w₁ w₂ : Fin 3 → Fin 2 → ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQorth : Q.IsOrthonormalCols) (hW : kroneckerFactorMatrix w₁ w₂ = Q * R)
    (hpos : 0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1)
    (hx10 : w₁ 1 0 ≠ 0) (hy00 : w₂ 0 0 ≠ 0) :
    Q ⟨3, by decide⟩ 1 =
      (w₁ 1 1 / w₁ 1 0) * Q ⟨1, by decide⟩ 1 +
      (w₂ 0 1 / w₂ 0 0) * Q ⟨2, by decide⟩ 1 -
      (w₁ 1 1 / w₁ 1 0) * (w₂ 0 1 / w₂ 0 0) * Q ⟨0, by decide⟩ 1 := by
  have hRpos : 0 < R.singularValue 1 := by
    rwa [hW, hQorth.singularValue_mul_left] at hpos
  obtain ⟨α, hα⟩ := exists_mulVec_eq_of_singularValue_one_pos hRpos ![0, 1]
  have hq : ∀ p : Fin (∏ _ : Fin 3, 2),
      Q p 1 = α 0 * iteratedKroneckerVec w₁ p + α 1 * iteratedKroneckerVec w₂ p := fun p ↦ by
    have hvec : kroneckerFactorMatrix w₁ w₂ *ᵥ α = Q *ᵥ ![0, 1] := by
      rw [hW, ← Matrix.mulVec_mulVec, hα]
    have hp := congrFun hvec p
    rw [kroneckerFactorMatrix_mulVec] at hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, mul_one,
      zero_add] at hp
    exact hp.symm
  have a0 : iteratedKroneckerVec w₁ ⟨0, by decide⟩ = w₁ 0 0 * w₁ 1 0 * w₁ 2 0 :=
    iteratedKroneckerVec_three_two w₁ 0 0 0
  have a1 : iteratedKroneckerVec w₁ ⟨1, by decide⟩ = w₁ 0 1 * w₁ 1 0 * w₁ 2 0 :=
    iteratedKroneckerVec_three_two w₁ 1 0 0
  have a2 : iteratedKroneckerVec w₁ ⟨2, by decide⟩ = w₁ 0 0 * w₁ 1 1 * w₁ 2 0 :=
    iteratedKroneckerVec_three_two w₁ 0 1 0
  have a3 : iteratedKroneckerVec w₁ ⟨3, by decide⟩ = w₁ 0 1 * w₁ 1 1 * w₁ 2 0 :=
    iteratedKroneckerVec_three_two w₁ 1 1 0
  have b0 : iteratedKroneckerVec w₂ ⟨0, by decide⟩ = w₂ 0 0 * w₂ 1 0 * w₂ 2 0 :=
    iteratedKroneckerVec_three_two w₂ 0 0 0
  have b1 : iteratedKroneckerVec w₂ ⟨1, by decide⟩ = w₂ 0 1 * w₂ 1 0 * w₂ 2 0 :=
    iteratedKroneckerVec_three_two w₂ 1 0 0
  have b2 : iteratedKroneckerVec w₂ ⟨2, by decide⟩ = w₂ 0 0 * w₂ 1 1 * w₂ 2 0 :=
    iteratedKroneckerVec_three_two w₂ 0 1 0
  have b3 : iteratedKroneckerVec w₂ ⟨3, by decide⟩ = w₂ 0 1 * w₂ 1 1 * w₂ 2 0 :=
    iteratedKroneckerVec_three_two w₂ 1 1 0
  rw [hq ⟨0, by decide⟩, hq ⟨1, by decide⟩, hq ⟨2, by decide⟩, hq ⟨3, by decide⟩,
    a0, a1, a2, a3, b0, b1, b2, b3]
  exact kronecker_rank_two_recurrence (α 0) (α 1) _ _ _ _ _ _ _ _ _ _ hx10 hy00

private theorem proj_fixed_of_tendsto
    {Q : ℕ → Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ}
    {Q₀ : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ}
    {w : ℕ → Fin 3 → Fin 2 → ℝ} {z : Fin 3 → Fin 2 → ℝ} {φ : ℕ → ℕ}
    (hQφ : Filter.Tendsto (Q ∘ φ) Filter.atTop (nhds Q₀))
    (hw_lim : Filter.Tendsto (w ∘ φ) Filter.atTop (nhds z))
    (hfix : ∀ k, (Q k * (Q k)ᵀ) *ᵥ iteratedKroneckerVec (w k) = iteratedKroneckerVec (w k)) :
    (Q₀ * Q₀ᵀ) *ᵥ iteratedKroneckerVec z = iteratedKroneckerVec z := by
  have hQ_ent : ∀ p j, Filter.Tendsto (fun k ↦ Q (φ k) p j) Filter.atTop (nhds (Q₀ p j)) :=
    fun p j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQφ p) j
  have hkr_lim : Filter.Tendsto (fun k ↦ iteratedKroneckerVec (w (φ k))) Filter.atTop
      (nhds (iteratedKroneckerVec z)) :=
    (continuous_iteratedKroneckerVec_three_two.tendsto z).comp hw_lim
  have hv_ent : ∀ r, Filter.Tendsto (fun k ↦ iteratedKroneckerVec (w (φ k)) r) Filter.atTop
      (nhds (iteratedKroneckerVec z r)) :=
    fun r ↦ tendsto_pi_nhds.mp hkr_lim r
  ext p
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ),
      (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) →
      Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
    intro ι s f g h
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (h a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
  have hlhs : Filter.Tendsto
      (fun k ↦ ∑ r : Fin (∏ _ : Fin 3, 2),
        (∑ j : Fin 2, Q (φ k) p j * Q (φ k) r j) * iteratedKroneckerVec (w (φ k)) r)
      Filter.atTop
      (nhds (∑ r : Fin (∏ _ : Fin 3, 2),
        (∑ j : Fin 2, Q₀ p j * Q₀ r j) * iteratedKroneckerVec z r)) :=
    hsum Finset.univ _ _ fun r _ ↦
      (hsum Finset.univ _ _ fun j _ ↦ (hQ_ent p j).mul (hQ_ent r j)).mul (hv_ent r)
  have hcongr : ∀ k,
      (∑ r : Fin (∏ _ : Fin 3, 2),
        (∑ j : Fin 2, Q (φ k) p j * Q (φ k) r j) * iteratedKroneckerVec (w (φ k)) r) =
      iteratedKroneckerVec (w (φ k)) p := fun k ↦ by
    have hp := congrFun (hfix (φ k)) p
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hp
  have hlim := tendsto_nhds_unique (hlhs.congr hcongr) (hv_ent p)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hlim

private theorem proj_mulVec_kronecker_eq
    {Q : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ}
    {w₁ w₂ : Fin 3 → Fin 2 → ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQorth : Q.IsOrthonormalCols) (hW : kroneckerFactorMatrix w₁ w₂ = Q * R) :
    (Q * Qᵀ) *ᵥ iteratedKroneckerVec w₁ = iteratedKroneckerVec w₁ ∧
    (Q * Qᵀ) *ᵥ iteratedKroneckerVec w₂ = iteratedKroneckerVec w₂ := by
  have h1 : (Q * Qᵀ) * kroneckerFactorMatrix w₁ w₂ = kroneckerFactorMatrix w₁ w₂ := by
    rw [hW, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, isOrthonormalCols_iff.mp hQorth,
      Matrix.one_mul]
  constructor
  · have h2 := congrArg (fun M ↦ M *ᵥ (![1, 0] : Fin 2 → ℝ)) h1
    rw [← Matrix.mulVec_mulVec] at h2
    simpa [kroneckerFactorMatrix_mulVec] using h2
  · have h2 := congrArg (fun M ↦ M *ᵥ (![0, 1] : Fin 2 → ℝ)) h1
    rw [← Matrix.mulVec_mulVec] at h2
    simpa [kroneckerFactorMatrix_mulVec] using h2

/-- Disproof of the literal displayed matrix `\label{eq:unboundcond}` (`article.tex:243-253`):
`paperUnboundCondBasis` does **not** belong to $\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$
(see `Papers/arxiv_2312_02088/README.md`, `## Formalization Notes`). -/
theorem paperUnboundCondBasis_not_mem_q2Set :
    paperUnboundCondBasis ∉ q2Set (fun _ : Fin 3 ↦ 2) := by
  intro hmem
  rcases exists_seq_q2Infty_tendsto hmem with ⟨Q, hQ_mem, hQ_lim⟩
  have hQorth : ∀ k, (Q k).IsOrthonormalCols := fun k ↦ (mem_q2Infty_iff.mp (hQ_mem k)).1
  choose w₁ w₂ R hspec using fun k ↦ (mem_q2Infty_iff.mp (hQ_mem k)).2
  have hw₁ : ∀ k, IsUnitModeFactors (w₁ k) := fun k ↦ (hspec k).1
  have hw₂ : ∀ k, IsUnitModeFactors (w₂ k) := fun k ↦ (hspec k).2.1
  have hW : ∀ k, kroneckerFactorMatrix (w₁ k) (w₂ k) = Q k * R k := fun k ↦ (hspec k).2.2.1
  have hpos : ∀ k, 0 < (kroneckerFactorMatrix (w₁ k) (w₂ k)).singularValue 1 :=
    fun k ↦ (hspec k).2.2.2
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, φ, hφ_mono, hxy_lim⟩ :=
    isCompact_unitModeFactors_pair_three_two.tendsto_subseq (x := fun k ↦ (w₁ k, w₂ k))
      (fun k ↦ ⟨hw₁ k, hw₂ k⟩)
  have hQφ : Filter.Tendsto (Q ∘ φ) Filter.atTop (nhds paperUnboundCondBasis) :=
    hQ_lim.comp hφ_mono.tendsto_atTop
  have hx_lim : Filter.Tendsto (w₁ ∘ φ) Filter.atTop (nhds x) :=
    (continuous_fst.tendsto (x, y)).comp hxy_lim
  have hy_lim : Filter.Tendsto (w₂ ∘ φ) Filter.atTop (nhds y) :=
    (continuous_snd.tendsto (x, y)).comp hxy_lim
  have hx_zero : ∀ s : Fin 3, x s 0 ≠ 0 ∧ x s 1 = 0 :=
    paperUnboundCondBasis_unit_in_span_eq hx
      (proj_fixed_of_tendsto hQφ hx_lim fun k ↦
        (proj_mulVec_kronecker_eq (hQorth k) (hW k)).1)
  have hy_zero : ∀ s : Fin 3, y s 0 ≠ 0 ∧ y s 1 = 0 :=
    paperUnboundCondBasis_unit_in_span_eq hy
      (proj_fixed_of_tendsto hQφ hy_lim fun k ↦
        (proj_mulVec_kronecker_eq (hQorth k) (hW k)).2)
  have hQ_ent : ∀ p : Fin (∏ _ : Fin 3, 2),
      Filter.Tendsto (fun k ↦ Q (φ k) p 1) Filter.atTop (nhds (paperUnboundCondBasis p 1)) :=
    fun p ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQφ p) 1
  have hx11 : Filter.Tendsto (fun k ↦ w₁ (φ k) 1 1) Filter.atTop (nhds (x 1 1)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx_lim 1) 1
  have hx10 : Filter.Tendsto (fun k ↦ w₁ (φ k) 1 0) Filter.atTop (nhds (x 1 0)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx_lim 1) 0
  have hy01 : Filter.Tendsto (fun k ↦ w₂ (φ k) 0 1) Filter.atTop (nhds (y 0 1)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy_lim 0) 1
  have hy00 : Filter.Tendsto (fun k ↦ w₂ (φ k) 0 0) Filter.atTop (nhds (y 0 0)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy_lim 0) 0
  have hu1_lim : Filter.Tendsto (fun k ↦ w₁ (φ k) 1 1 / w₁ (φ k) 1 0) Filter.atTop (nhds 0) := by
    have h := hx11.div hx10 (hx_zero 1).1
    rw [(hx_zero 1).2, zero_div] at h; exact h
  have hv0_lim : Filter.Tendsto (fun k ↦ w₂ (φ k) 0 1 / w₂ (φ k) 0 0) Filter.atTop (nhds 0) := by
    have h := hy01.div hy00 (hy_zero 0).1
    rw [(hy_zero 0).2, zero_div] at h; exact h
  have hev_eq : ∀ᶠ k in Filter.atTop,
      Q (φ k) ⟨3, by decide⟩ 1 =
        (w₁ (φ k) 1 1 / w₁ (φ k) 1 0) * Q (φ k) ⟨1, by decide⟩ 1 +
        (w₂ (φ k) 0 1 / w₂ (φ k) 0 0) * Q (φ k) ⟨2, by decide⟩ 1 -
        (w₁ (φ k) 1 1 / w₁ (φ k) 1 0) * (w₂ (φ k) 0 1 / w₂ (φ k) 0 0) *
          Q (φ k) ⟨0, by decide⟩ 1 := by
    filter_upwards [hx10.eventually_ne (hx_zero 1).1, hy00.eventually_ne (hy_zero 0).1] with
      k hxk hyk
    exact col1_recurrence_of_q2Infty (hQorth (φ k)) (hW (φ k)) (hpos (φ k)) hxk hyk
  have hrhs_lim : Filter.Tendsto
      (fun k ↦ (w₁ (φ k) 1 1 / w₁ (φ k) 1 0) * Q (φ k) ⟨1, by decide⟩ 1 +
        (w₂ (φ k) 0 1 / w₂ (φ k) 0 0) * Q (φ k) ⟨2, by decide⟩ 1 -
        (w₁ (φ k) 1 1 / w₁ (φ k) 1 0) * (w₂ (φ k) 0 1 / w₂ (φ k) 0 0) *
          Q (φ k) ⟨0, by decide⟩ 1) Filter.atTop (nhds 0) := by
    have h1 := ((hu1_lim.mul (hQ_ent ⟨1, by decide⟩)).add
      (hv0_lim.mul (hQ_ent ⟨2, by decide⟩))).sub
      ((hu1_lim.mul hv0_lim).mul (hQ_ent ⟨0, by decide⟩))
    have hz : (0 : ℝ) * paperUnboundCondBasis ⟨1, by decide⟩ 1 +
        0 * paperUnboundCondBasis ⟨2, by decide⟩ 1 -
        0 * 0 * paperUnboundCondBasis ⟨0, by decide⟩ 1 = 0 := by ring
    rwa [hz] at h1
  have heq : paperUnboundCondBasis ⟨3, by decide⟩ 1 = 0 :=
    tendsto_nhds_unique (hQ_ent ⟨3, by decide⟩) (hrhs_lim.congr' (hev_eq.mono fun _ h ↦ h.symm))
  have hpos3 : (0 : ℝ) < paperUnboundCondBasis ⟨3, by decide⟩ 1 := by
    simp [paperUnboundCondBasis_def]
  linarith

end UnboundCondErratum

/-! ### 2. Counterexample to the Intermediate Gram Residual Bound (`article.tex:512-515`) -/

section GramResidualErratum

open scoped Matrix.Norms.Frobenius

private noncomputable def ratCircle (t : ℝ) : Fin 2 → ℝ :=
  ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]

private theorem dotProduct_ratCircle_self (t : ℝ) :
    dotProduct (ratCircle t) (ratCircle t) = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [ratCircle, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one]
  field_simp
  ring

private theorem dotProduct_ratCircle (t s : ℝ) :
    dotProduct (ratCircle t) (ratCircle s) =
      1 - 2 * (t - s) ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2)) := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  simp only [ratCircle, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one]
  field_simp
  ring

private theorem norm_toLp_ratCircle_sub_le (t s : ℝ) :
    ‖WithLp.toLp 2 (ratCircle t - ratCircle s)‖ ≤ 2 * |t - s| := by
  have hsq : ‖WithLp.toLp 2 (ratCircle t - ratCircle s)‖ ^ 2 =
      4 * (t - s) ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Pi.sub_apply,
      ratCircle, cons_val_zero, cons_val_one, cons_val_fin_one]
    have ht : 1 + t ^ 2 ≠ 0 := by positivity
    have hs : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq, mul_pow, sq_abs]
  have h4 : (0 : ℝ) ≤ 4 * (t - s) ^ 2 := by positivity
  have hden : (1 : ℝ) ≤ (1 + t ^ 2) * (1 + s ^ 2) := by
    nlinarith [sq_nonneg t, sq_nonneg s]
  have h24 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h24]
  exact div_le_self h4 hden

private theorem nat_mul_pow_mul_sub_le_pow_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ) * a ^ (n - 1) * (b - a) ≤ b ^ n - a ^ n := by
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, ← geom_sum₂_mul b a (m + 1)]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
    have hterm : ∀ i ∈ Finset.range (m + 1), a ^ m ≤ b ^ i * a ^ (m - i) := fun i hi ↦ by
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc a ^ m = a ^ (i + (m - i)) := by rw [Nat.add_sub_cancel' him]
        _ = a ^ i * a ^ (m - i) := pow_add a i (m - i)
        _ ≤ b ^ i * a ^ (m - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i) (pow_nonneg ha _)
    calc ((m + 1 : ℕ) : ℝ) * a ^ m
        = ∑ _i ∈ Finset.range (m + 1), a ^ m := by simp
      _ ≤ ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) := Finset.sum_le_sum hterm

private theorem gram_residual_counterexample_at {d : ℕ} (hd : d = 100) :
    let Ω : ℝ := 100
    let ζ : ℝ := 1
    let t₀ : ℝ := 1 / 20
    let δ : ℝ := 1 / 20000
    let wt₁ : (s : Fin d) → Fin 2 → ℝ := fun _ ↦ ratCircle 0
    let wt₂ : (s : Fin d) → Fin 2 → ℝ := fun _ ↦ ratCircle t₀
    let w₁ : (s : Fin d) → Fin 2 → ℝ := fun _ ↦ ratCircle δ
    let w₂ : (s : Fin d) → Fin 2 → ℝ := fun _ ↦ ratCircle (t₀ - δ)
    2 ≤ d ∧ (d : ℝ) ≤ Ω ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    IsUnitModeFactors wt₁ ∧ IsUnitModeFactors wt₂ ∧
    IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
    0 < (kroneckerFactorMatrix wt₁ wt₂).singularValue 1 ∧
    cond2 (kroneckerFactorMatrix wt₁ wt₂) ≤ Ω ∧
    (∀ s : Fin d, ‖WithLp.toLp 2 (wt₁ s - w₁ s)‖ ≤ ζ / Ω ^ 2) ∧
    (∀ s : Fin d, ‖WithLp.toLp 2 (wt₂ s - w₂ s)‖ ≤ ζ / Ω ^ 2) ∧
    8 * (ζ / Ω ^ 2) <
      ‖(kroneckerFactorMatrix wt₁ wt₂)ᵀ * kroneckerFactorMatrix wt₁ wt₂ -
        (kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂‖ := by
  intro Ω ζ t₀ δ wt₁ wt₂ w₁ w₂
  have hwt₁ : IsUnitModeFactors wt₁ :=
    isUnitModeFactors_iff.mpr fun _ ↦ dotProduct_ratCircle_self 0
  have hwt₂ : IsUnitModeFactors wt₂ :=
    isUnitModeFactors_iff.mpr fun _ ↦ dotProduct_ratCircle_self t₀
  have hw₁ : IsUnitModeFactors w₁ :=
    isUnitModeFactors_iff.mpr fun _ ↦ dotProduct_ratCircle_self δ
  have hw₂ : IsUnitModeFactors w₂ :=
    isUnitModeFactors_iff.mpr fun _ ↦ dotProduct_ratCircle_self (t₀ - δ)
  have hct_mode : ∀ s : Fin d, dotProduct (wt₁ s) (wt₂ s) = 399 / 401 := fun _ ↦ by
    dsimp only [wt₁, wt₂, t₀]; rw [dotProduct_ratCircle]; norm_num
  have hct : dotProduct (iteratedKroneckerVec wt₁) (iteratedKroneckerVec wt₂) =
      (399 / 401 : ℝ) ^ 100 := by
    rw [dotProduct_iteratedKroneckerVec]
    simp only [hct_mode, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hd]
  have hct_pos : (0 : ℝ) < (399 / 401 : ℝ) ^ 100 := by positivity
  have hct_le : (399 / 401 : ℝ) ^ 100 ≤ 2 / 3 := by
    have hbern : (1 : ℝ) + (100 : ℕ) * (2 / 399 : ℝ) ≤ (1 + 2 / 399 : ℝ) ^ 100 :=
      one_add_mul_le_pow (by norm_num) 100
    have hge : (3 / 2 : ℝ) ≤ (401 / 399 : ℝ) ^ 100 := by
      have h1 : (1 + 2 / 399 : ℝ) = 401 / 399 := by norm_num
      rw [h1] at hbern; push_cast at hbern; linarith
    have hinv : ((401 / 399 : ℝ) ^ 100)⁻¹ = (399 / 401 : ℝ) ^ 100 := by
      rw [← inv_pow]; norm_num
    rw [← hinv]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hcol0 : (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 0) = iteratedKroneckerVec wt₁ :=
    funext fun i ↦ kroneckerFactorMatrix_apply_zero wt₁ wt₂ i
  have hcol1 : (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 1) = iteratedKroneckerVec wt₂ :=
    funext fun i ↦ kroneckerFactorMatrix_apply_one wt₁ wt₂ i
  have hc1 : dotProduct (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 0)
      (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 0) = 1 := by
    rw [hcol0]; exact hwt₁.dotProduct_iteratedKroneckerVec_self
  have hc2 : dotProduct (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 1)
      (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 1) = 1 := by
    rw [hcol1]; exact hwt₂.dotProduct_iteratedKroneckerVec_self
  have hc12 : |dotProduct (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 0)
      (fun i ↦ kroneckerFactorMatrix wt₁ wt₂ i 1)| = (399 / 401 : ℝ) ^ 100 := by
    rw [hcol0, hcol1, hct, abs_of_pos hct_pos]
  refine ⟨by omega, by rw [hd]; norm_num [Ω], zero_lt_one, le_rfl,
    hwt₁, hwt₂, hw₁, hw₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [singularValue_one_unitCols hc1 hc2, hc12]
    exact Real.sqrt_pos.mpr (by linarith)
  · rw [cond2_unitCols hc1 hc2, hc12]
    have hden_pos : 0 < Real.sqrt (1 - (399 / 401 : ℝ) ^ 100) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ hden_pos]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
    dsimp only [Ω]; linarith
  · intro s
    dsimp only [wt₁, w₁, δ, ζ, Ω]
    exact (norm_toLp_ratCircle_sub_le 0 (1 / 20000)).trans (by norm_num)
  · intro s
    dsimp only [wt₂, w₂, t₀, δ, ζ, Ω]
    exact (norm_toLp_ratCircle_sub_le (1 / 20) (1 / 20 - 1 / 20000)).trans (by norm_num)
  · let c' : ℝ := 1 - 2 * (t₀ - 2 * δ) ^ 2 / ((1 + δ ^ 2) * (1 + (t₀ - δ) ^ 2))
    have hc'_mode : ∀ s : Fin d, dotProduct (w₁ s) (w₂ s) = c' := fun _ ↦ by
      dsimp only [w₁, w₂, c']; rw [dotProduct_ratCircle]; ring
    have hc' : dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) = c' ^ 100 := by
      rw [dotProduct_iteratedKroneckerVec]
      simp only [hc'_mode, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hd]
    have hdiff_mode : (19 : ℝ) / 1000000 ≤ c' - 399 / 401 := by
      dsimp only [c', t₀, δ]; norm_num
    have hbern99 : (1 / 2 : ℝ) ≤ (399 / 401 : ℝ) ^ 99 := by
      have h1 : (1 : ℝ) + (99 : ℕ) * (-2 / 401 : ℝ) ≤ (1 + (-2 / 401 : ℝ)) ^ 99 :=
        one_add_mul_le_pow (by norm_num) 99
      have h2 : (1 + (-2 / 401 : ℝ)) = 399 / 401 := by norm_num
      rw [h2] at h1; push_cast at h1; linarith
    have hpow_diff : (9 : ℝ) / 10000 ≤ c' ^ 100 - (399 / 401 : ℝ) ^ 100 := by
      have h1 := nat_mul_pow_mul_sub_le_pow_sub (by norm_num : (0 : ℝ) ≤ 399 / 401)
        (by linarith : (399 / 401 : ℝ) ≤ c') 100
      norm_num at h1
      nlinarith
    have hgram : ∀ (u₁ u₂ : (s : Fin d) → Fin 2 → ℝ),
        IsUnitModeFactors u₁ → IsUnitModeFactors u₂ →
        ((kroneckerFactorMatrix u₁ u₂)ᵀ * kroneckerFactorMatrix u₁ u₂) 0 0 = 1 ∧
        ((kroneckerFactorMatrix u₁ u₂)ᵀ * kroneckerFactorMatrix u₁ u₂) 1 1 = 1 ∧
        ((kroneckerFactorMatrix u₁ u₂)ᵀ * kroneckerFactorMatrix u₁ u₂) 0 1 =
          dotProduct (iteratedKroneckerVec u₁) (iteratedKroneckerVec u₂) ∧
        ((kroneckerFactorMatrix u₁ u₂)ᵀ * kroneckerFactorMatrix u₁ u₂) 1 0 =
          dotProduct (iteratedKroneckerVec u₁) (iteratedKroneckerVec u₂) := fun u₁ u₂ hu₁ hu₂ ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [Matrix.mul_apply, dotProduct] using hu₁.dotProduct_iteratedKroneckerVec_self
      · simpa [Matrix.mul_apply, dotProduct] using hu₂.dotProduct_iteratedKroneckerVec_self
      · simp [Matrix.mul_apply, dotProduct]
      · simp [Matrix.mul_apply, dotProduct, mul_comm]
    obtain ⟨hWt00, hWt11, hWt01, hWt10⟩ := hgram wt₁ wt₂ hwt₁ hwt₂
    obtain ⟨hW00, hW11, hW01, hW10⟩ := hgram w₁ w₂ hw₁ hw₂
    have hsq : ‖(kroneckerFactorMatrix wt₁ wt₂)ᵀ * kroneckerFactorMatrix wt₁ wt₂ -
        (kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂‖ ^ 2 =
        2 * (c' ^ 100 - (399 / 401 : ℝ) ^ 100) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, hWt00, hWt01, hWt10, hWt11, hW00, hW01, hW10, hW11, hct, hc']
      ring
    refine (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [hsq]
    dsimp only [ζ, Ω]
    nlinarith

/-- Concrete counterexample disproving the intermediate Gram residual bound
$\|\Delta_c\|_F \le 8 \zeta / \Omega^2$ in the proof of Lemma 4.5 (`arXiv:2312.02088v2`,
Section 4, `article.tex:512-515`). At $d = \Omega = 100$, $m = 2$, $\zeta = 1$,
$\tau = \zeta / \Omega^2 = 10^{-4}$, there exist unit mode-factor families
$\tilde{w}_1, \tilde{w}_2, w_1, w_2$ satisfying all Lemma 4.5 hypotheses (including
$\sigma_2(\tilde{W}) > 0$, $\mathrm{cond}_2(\tilde{W}) \le \Omega$, and mode-wise errors
$\le \tau$) for which $\|\tilde{W}^T \tilde{W} - W^T W\|_F > 8 \zeta / \Omega^2$
(see `Papers/arxiv_2312_02088/README.md`, `## Formalization Notes`). -/
theorem gram_residual_paper_bound_counterexample :
    ∃ (d m : ℕ) (Ω ζ : ℝ)
      (wt₁ wt₂ w₁ w₂ : (s : Fin d) → Fin m → ℝ),
      2 ≤ d ∧ 2 ≤ m ∧ (d : ℝ) ≤ Ω ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      IsUnitModeFactors wt₁ ∧ IsUnitModeFactors wt₂ ∧
      IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
      0 < (kroneckerFactorMatrix wt₁ wt₂).singularValue 1 ∧
      cond2 (kroneckerFactorMatrix wt₁ wt₂) ≤ Ω ∧
      (∀ s : Fin d, ‖WithLp.toLp 2 (wt₁ s - w₁ s)‖ ≤ ζ / Ω ^ 2) ∧
      (∀ s : Fin d, ‖WithLp.toLp 2 (wt₂ s - w₂ s)‖ ≤ ζ / Ω ^ 2) ∧
      8 * (ζ / Ω ^ 2) <
        ‖(kroneckerFactorMatrix wt₁ wt₂)ᵀ * kroneckerFactorMatrix wt₁ wt₂ -
          (kroneckerFactorMatrix w₁ w₂)ᵀ * kroneckerFactorMatrix w₁ w₂‖ := by
  obtain ⟨h2, hΩ, hζ0, hζ1, hwt₁, hwt₂, hw₁, hw₂, hpos, hcond, h1, h2', hlt⟩ :=
    gram_residual_counterexample_at (d := 100) rfl
  exact ⟨100, 2, 100, 1, _, _, _, _, h2, by decide, hΩ, hζ0, hζ1,
    hwt₁, hwt₂, hw₁, hw₂, hpos, hcond, h1, h2', hlt⟩

end GramResidualErratum

end Papers.arxiv_2312_02088

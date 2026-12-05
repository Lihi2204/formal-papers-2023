module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Elmira Bakirova, Roza
   Uteshova, "Novel approach for solving multipoint boundary value problem for
   integro-differential equation", arXiv:2309.15805, https://arxiv.org/abs/2309.15805. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15805.ExactAlgorithm

import TauCeti.Analysis.Matrix.Normed

/-!
# Quantitative Well-Posedness of the Degenerate-Kernel Multipoint BVP (Theorems 2.1–2.2)

Quantitative well-posedness and invertibility characterization for the degenerate-kernel
multipoint boundary value problem (2.1)–(2.2) (`main.tex`, lines 283–422 & 594–600):

1. **Norm constants and well-posedness constant `𝒩(k, Δ_m)` (Equation (2.24))**:
   `α`, `φ̄(k)`, `ψ̄(T)`, `γ_*(Δ_m)`, and `𝒩(k, Δ_m)`.
2. **Theorem 2.1 (`theorem_2_1`, Equations (2.23)–(2.29))**:
   for `Δ_m ∈ σ(k, [0, T])` with `Q_*(Δ_m)` invertible, (2.1)–(2.2) has a unique solution `x*`
   satisfying `‖x*‖₁ ≤ 𝒩(k, Δ_m) max(‖d‖, ‖f‖₁)`.
3. **Theorem 2.2 (`theorem_2_2`)**:
   for `Δ_m ∈ σ(k, [0, T])`, problem (2.1)–(2.2) is well-posed if and only if `Q_*(Δ_m)` is
   invertible.
4. **Perturbation well-posedness criterion (`wellPosed_of_approx_matrixQStar`, Section 3)**:
   invertibility and well-posedness from an invertible approximation `Q_approx` with
   `‖Q_*(Δ_m) - Q_approx‖ ≤ ε_h` and `‖Q_approx⁻¹‖ * ε_h < 1`.

## Main declarations

* `Papers.arxiv_2309_15805.alphaNorm`,
  `Papers.arxiv_2309_15805.phiBarNorm`,
  `Papers.arxiv_2309_15805.psiBarNorm`,
  `Papers.arxiv_2309_15805.gammaStarNorm`,
  `Papers.arxiv_2309_15805.wellPosedConstN`:
  norm parameters and well-posedness constant `𝒩(k, Δ_m)` from Equation (2.24).
* `Papers.arxiv_2309_15805.theorem_2_1`:
  unique solvability and quantitative a priori bound (2.23).
* `Papers.arxiv_2309_15805.theorem_2_2`:
  equivalence of well-posedness and invertibility of `Q_*(Δ_m)`.
* `Papers.arxiv_2309_15805.wellPosed_of_approx_matrixQStar`:
  perturbation criterion for well-posedness from an approximate matrix `Q_approx`.

## Source correspondence

- Section 2, Equation (2.24) and Theorems 2.1–2.2 (`main.tex`, lines 283–422):
  `Papers.arxiv_2309_15805.alphaNorm`,
  `Papers.arxiv_2309_15805.phiBarNorm`,
  `Papers.arxiv_2309_15805.psiBarNorm`,
  `Papers.arxiv_2309_15805.gammaStarNorm`,
  `Papers.arxiv_2309_15805.wellPosedConstN`,
  `Papers.arxiv_2309_15805.theorem_2_1`,
  `Papers.arxiv_2309_15805.theorem_2_2`.
- Section 3, perturbation criterion (`main.tex`, lines 594–600):
  `Papers.arxiv_2309_15805.wellPosed_of_approx_matrixQStar`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Norm Constants and Well-Posedness Constant `𝒩(k, Δ_m)` (Equation (2.24)) -/

section WellPosednessConstants

/-- Supremum `L∞`-operator norm `α = max_{t ∈ [0, T]} ‖A(t)‖` of `A` on `[0, T]`
(line 284). -/
noncomputable def alphaNorm {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  matSupNorm A

theorem alphaNorm_def {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    alphaNorm A = matSupNorm A := by rw [alphaNorm]

theorem alphaNorm_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    0 ≤ alphaNorm A :=
  matSupNorm_nonneg hT A

/-- Maximum subinterval `L¹`-sum `φ̄(k) = max_{r=1,…,m} ∫_{t_{r-1}}^{t_r} ∑_{j=1}^k ‖φ_j(t)‖ dt`
(lines 286–287). -/
noncomputable def phiBarNorm {n k : ℕ} {T : ℝ}
    (φ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Δ.hm⟩, Finset.mem_univ _⟩ fun r : Fin Δ.m ↦
    ∫ t in Δ.left r..Δ.right r, ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) t‖

theorem phiBarNorm_def {n k : ℕ} {T : ℝ}
    (φ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) :
    phiBarNorm φ Δ = Finset.univ.sup' ⟨⟨0, Δ.hm⟩, Finset.mem_univ _⟩ fun r : Fin Δ.m ↦
      ∫ t in Δ.left r..Δ.right r, ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) t‖ := by
  rw [phiBarNorm]

theorem phiBarNorm_nonneg {n k : ℕ} {T : ℝ}
    (φ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) :
    0 ≤ phiBarNorm φ Δ := by
  rw [phiBarNorm_def]
  let r₀ : Fin Δ.m := ⟨0, Δ.hm⟩
  refine (intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (Δ.left_le_right r₀)
    (f := fun t : ℝ ↦ ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) t‖)
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans ?_
  exact Finset.le_sup' (fun r : Fin Δ.m ↦
    ∫ t in Δ.left r..Δ.right r, ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) t‖)
    (Finset.mem_univ r₀)

/-- Maximum total `L¹`-norm `ψ̄(T) = max_{p=1,…,k} ∫_0^T ‖ψ_p(t)‖ dt` on `[0, T]`
(lines 288–290). -/
noncomputable def psiBarNorm {n k : ℕ} {T : ℝ}
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) : ℝ :=
  ((Finset.univ : Finset (Fin k)).sup fun p : Fin k ↦
    Real.toNNReal (∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) : NNReal)

theorem psiBarNorm_def {n k : ℕ} {T : ℝ}
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) :
    psiBarNorm ψ Δ =
      ((Finset.univ : Finset (Fin k)).sup fun p : Fin k ↦
        Real.toNNReal (∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) : NNReal) := by
  rw [psiBarNorm]

theorem psiBarNorm_nonneg {n k : ℕ} {T : ℝ}
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) :
    0 ≤ psiBarNorm ψ Δ := by
  rw [psiBarNorm_def]
  exact NNReal.coe_nonneg _

/-- `L∞`-operator norm `γ_*(Δ_m) = ‖[Q_*(Δ_m)]⁻¹‖` of the inverse system matrix
(Equation (2.24), line 301). -/
noncomputable def gammaStarNorm {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(matrixQStar A φ ψ Δ B)⁻¹‖

theorem gammaStarNorm_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    gammaStarNorm A φ ψ Δ B = ‖(matrixQStar A φ ψ Δ B)⁻¹‖ := by
  rw [gammaStarNorm]

theorem gammaStarNorm_nonneg {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ gammaStarNorm A φ ψ Δ B :=
  norm_nonneg _

/-- Well-posedness constant `𝒩(k, Δ_m)` of Equation (2.24) (`main.tex`, lines 296–307).
Note: line 301 of `main.tex` prints `(1 + ‖C‖)` as a typographical misprint for `(1 + ‖B_m‖)`,
as confirmed by Equations (2.27)–(2.28) (`main.tex`, lines 352 and 367). -/
noncomputable def wellPosedConstN {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let α := alphaNorm A
  let ω := Δ.mesh
  let φb := phiBarNorm φ Δ
  let ψb := psiBarNorm ψ Δ
  let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
  let γ := gammaStarNorm A φ ψ Δ B
  let Bm := B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ
  Real.exp (α * ω) *
    (φb * (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) + 1) *
    γ * (1 + ‖Bm‖) *
    max 1 (ω * Real.exp (α * ω) * (1 + Real.exp (α * ω) * φb * ginv * ψb)) +
    Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1)

theorem wellPosedConstN_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    wellPosedConstN A φ ψ Δ B =
      let α := alphaNorm A
      let ω := Δ.mesh
      let φb := phiBarNorm φ Δ
      let ψb := psiBarNorm ψ Δ
      let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
      let γ := gammaStarNorm A φ ψ Δ B
      let Bm := B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ
      Real.exp (α * ω) *
        (φb * (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) + 1) *
        γ * (1 + ‖Bm‖) *
        max 1 (ω * Real.exp (α * ω) * (1 + Real.exp (α * ω) * φb * ginv * ψb)) +
        Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) := by
  rw [wellPosedConstN]

theorem wellPosedConstN_nonneg {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ wellPosedConstN A φ ψ Δ B := by
  rw [wellPosedConstN_def]
  dsimp only
  have hα : 0 ≤ alphaNorm A := alphaNorm_nonneg Δ.zero_le_T A
  have hω : 0 ≤ Δ.mesh := Δ.mesh_pos.le
  have hφb : 0 ≤ phiBarNorm φ Δ := phiBarNorm_nonneg φ Δ
  have hψb : 0 ≤ psiBarNorm ψ Δ := psiBarNorm_nonneg ψ Δ
  have hginv : 0 ≤ ‖(1 - matrixG A φ ψ Δ)⁻¹‖ := norm_nonneg _
  have hγ : 0 ≤ gammaStarNorm A φ ψ Δ B := gammaStarNorm_nonneg A φ ψ Δ B
  have hBm : 0 ≤ ‖B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ‖ := norm_nonneg _
  have hexp_sub : 0 ≤ Real.exp (alphaNorm A * Δ.mesh) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα hω))
  positivity

end WellPosednessConstants

/-! ### Quantitative Bounds and Theorems 2.1–2.2 -/

section DegenerateWellPosedness

private theorem continuous_finset_sum_w {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_linftyOp_w {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) :
    @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) M := by
  rwa [Matrix.linftyOpTopologicalSpace_eq]

private theorem continuous_norm_matrix_w {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) : Continuous fun t ↦ ‖M t‖ :=
  (continuous_linftyOp_w hM).norm

private noncomputable def mulVecCLM_w {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

private noncomputable def mulVecOpCLM_w (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := mulVecCLM_w
      map_add' := fun M N ↦ by ext x i; simp [mulVecCLM_w]
      map_smul' := fun c M ↦ by ext x i; simp [mulVecCLM_w] }
    1
    (fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦
        Matrix.linfty_opNorm_mulVec M x)

private theorem continuous_mulVec_w {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M)
    {v : ℝ → (Fin n → ℝ)} (hv : Continuous v) :
    Continuous fun t ↦ M t *ᵥ v t :=
  ((mulVecOpCLM_w n).continuous.comp (continuous_linftyOp_w hM)).clm_apply hv

private theorem intervalIntegral_finset_sum_w {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsi : IntervalIntegrable (fun τ ↦ ∑ i ∈ s', f i τ) MeasureTheory.volume a b := by
      have heq : (fun τ ↦ ∑ i ∈ s', f i τ) = ∑ i ∈ s', f i := by ext τ; simp
      rw [heq]
      exact IntervalIntegrable.sum s' fun i hi ↦
        (hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b
    rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
      ((hf x (Finset.mem_insert_self x s')).intervalIntegrable a b) hsi,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_Icc_eq_sum_subintervals_w {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (Δ : Partition T) {g : ℝ → E} (hg : Continuous g) :
    (∫ τ in (0 : ℝ)..T, g τ) = ∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r, g τ := by
  have hind (k : ℕ) (hk : k ≤ Δ.m) :
      (∫ τ in (0 : ℝ)..Δ.nodes ⟨k, Nat.lt_succ_of_le hk⟩, g τ) =
        ∑ r : Fin k,
          ∫ τ in Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) r.castSucc)..
            Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) r.succ), g τ := by
    induction k with
    | zero => simp [Δ.left_eq]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hprev :
          (∑ i : Fin k,
            ∫ τ in Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) i.castSucc.castSucc)..
              Δ.nodes (Fin.castLE (Nat.lt_succ_of_le hk) i.castSucc.succ), g τ) =
          ∫ τ in (0 : ℝ)..Δ.nodes ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, g τ := by
        rw [ih (Nat.le_of_succ_le hk)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
      have hlast1 : Fin.castLE (Nat.lt_succ_of_le hk) (Fin.last k).castSucc =
          ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := Fin.ext rfl
      have hlast2 : Fin.castLE (Nat.lt_succ_of_le hk) (Fin.last k).succ =
          ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
      rw [hprev, hlast1, hlast2]
      exact (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hm := hind Δ.m le_rfl
  rw [Δ.right_eq] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Partition.left_def, Partition.right_def]
  congr 2

private theorem integral_le_integral_of_nonneg {a t b : ℝ} (_hat : a ≤ t) (htb : t ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (hgnn : ∀ τ, 0 ≤ g τ) :
    (∫ τ in a..t, g τ) ≤ ∫ τ in a..b, g τ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable a t) (hg.intervalIntegrable t b)
  have htail : 0 ≤ ∫ τ in t..b, g τ :=
    intervalIntegral.integral_nonneg htb fun τ _ ↦ hgnn τ
  linarith

private theorem norm_blockVec_le_norm {ι : Type*} [Fintype ι] {n : ℕ}
    (v : ι × Fin n → ℝ) (r : ι) :
    ‖fun i : Fin n ↦ v (r, i)‖ ≤ ‖v‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦
    Finset.le_sup (f := fun q : ι × Fin n ↦ ‖v q‖₊) (Finset.mem_univ (r, i)))

private theorem norm_pairVec_le {ι : Type*} [Fintype ι] {n : ℕ}
    (v : ι × Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ r : ι, ‖fun i : Fin n ↦ v (r, i)‖ ≤ C) :
    ‖v‖ ≤ C := by
  rw [Pi.norm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe]
  refine Finset.sup_le fun q _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  exact (norm_le_pi_norm (fun j : Fin n ↦ v (q.1, j)) q.2).trans (hv q.1)

private theorem norm_extendMatrix_le_alphaNorm {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ‖extendMatrix Δ.zero_le_T A s‖ ≤ alphaNorm A := by
  rw [extendMatrix_apply_mem Δ.zero_le_T A hs, alphaNorm_def]
  exact norm_apply_le_matSupNorm A ⟨s, hs⟩

private theorem sum_integral_norm_phi_le_phiBarNorm {n k : ℕ} {T : ℝ}
    (φ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) (r : Fin Δ.m) :
    (∑ j : Fin k, ∫ t in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (φ j) t‖) ≤
      phiBarNorm φ Δ := by
  rw [← intervalIntegral_finset_sum_w Finset.univ
    (fun j _ ↦ continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (φ j))),
    phiBarNorm_def]
  exact Finset.le_sup' (fun r' : Fin Δ.m ↦
    ∫ t in Δ.left r'..Δ.right r', ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) t‖)
    (Finset.mem_univ r)

private theorem integral_norm_psi_Icc_le_psiBarNorm {n k : ℕ} {T : ℝ}
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T) (p : Fin k) :
    (∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) ≤ psiBarNorm ψ Δ := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖ :=
    intervalIntegral.integral_nonneg Δ.zero_le_T fun _ _ ↦ norm_nonneg _
  calc (∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖)
      = (Real.toNNReal (∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) : ℝ) :=
        (Real.coe_toNNReal _ hnn).symm
    _ ≤ psiBarNorm ψ Δ := by
        rw [psiBarNorm_def]
        exact NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun q : Fin k ↦
            Real.toNNReal (∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ q) t‖))
            (Finset.mem_univ p))

private theorem integral_norm_psi_subinterval_le_psiBarNorm {n k : ℕ} {T : ℝ}
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (Δ : Partition T)
    (p : Fin k) (r : Fin Δ.m) :
    (∫ t in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) ≤ psiBarNorm ψ Δ := by
  have hsum : (∑ s : Fin Δ.m, ∫ t in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) =
      ∫ t in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) t‖ :=
    (integral_Icc_eq_sum_subintervals_w Δ
      (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p)))).symm
  have hsingle : (∫ t in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (ψ p) t‖) ≤
      ∑ s : Fin Δ.m, ∫ t in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) t‖ :=
    Finset.single_le_sum
      (f := fun s : Fin Δ.m ↦ ∫ t in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) t‖)
      (fun s _ ↦ intervalIntegral.integral_nonneg (Δ.left_le_right s) fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ r)
  linarith [integral_norm_psi_Icc_le_psiBarNorm ψ Δ p]

private theorem exp_alphaNorm_sub_left_le {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r : Fin Δ.m) {t : ℝ} (ht : t ≤ Δ.right r) :
    Real.exp (alphaNorm A * (t - Δ.left r)) ≤ Real.exp (alphaNorm A * Δ.mesh) := by
  refine Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (alphaNorm_nonneg Δ.zero_le_T A))
  have hstep := Δ.step_le_mesh r
  rw [Partition.step_def] at hstep
  linarith

private theorem norm_cauchyOp_phi_le {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (P : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r : Fin Δ.m) {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
    ‖cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T P) (Δ.left r) t‖ ≤
      Real.exp (alphaNorm A * Δ.mesh) *
        ∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T P τ‖ := by
  rw [cauchyOp_def]
  have hA_sub : ∀ s ∈ Set.Icc (Δ.left r) (Δ.right r),
      ‖extendMatrix Δ.zero_le_T A s‖ ≤ alphaNorm A :=
    fun s hs ↦ norm_extendMatrix_le_alphaNorm A Δ (Δ.Icc_subset r hs)
  have h1 := norm_integral_linearPropagator_mul_le (continuous_extendMatrix Δ.zero_le_T A)
    hA_sub (continuous_extendMatrix Δ.zero_le_T P).continuousOn ht
  have hint : (∫ τ in Δ.left r..t, ‖extendMatrix Δ.zero_le_T P τ‖) ≤
      ∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T P τ‖ :=
    integral_le_integral_of_nonneg ht.1 ht.2
      (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T P)) (fun _ ↦ norm_nonneg _)
  exact h1.trans (mul_le_mul (exp_alphaNorm_sub_left_le A Δ r ht.2) hint
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le)

private theorem norm_cauchyOp_self_le {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r : Fin Δ.m) {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
    ‖cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t‖ ≤
      Real.exp (alphaNorm A * Δ.mesh) - 1 := by
  rw [cauchyOp_def]
  have hA_sub : ∀ s ∈ Set.Icc (Δ.left r) (Δ.right r),
      ‖extendMatrix Δ.zero_le_T A s‖ ≤ alphaNorm A :=
    fun s hs ↦ norm_extendMatrix_le_alphaNorm A Δ (Δ.Icc_subset r hs)
  have h1 := norm_integral_linearPropagator_mul_self_le
    (continuous_extendMatrix Δ.zero_le_T A) hA_sub ht
  linarith [exp_alphaNorm_sub_left_le A Δ r ht.2]

private theorem norm_cauchyVecOp_le_of_bound {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r : Fin Δ.m) {g : ℝ → (Fin n → ℝ)} (hg : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ τ ∈ Set.Icc (Δ.left r) (Δ.right r), ‖g τ‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
    ‖cauchyVecOp Δ.zero_le_T A g (Δ.left r) t‖ ≤
      Real.exp (alphaNorm A * Δ.mesh) * (Δ.mesh * C) := by
  rw [cauchyVecOp_def]
  have hA_sub : ∀ s ∈ Set.Icc (Δ.left r) (Δ.right r),
      ‖extendMatrix Δ.zero_le_T A s‖ ≤ alphaNorm A :=
    fun s hs ↦ norm_extendMatrix_le_alphaNorm A Δ (Δ.Icc_subset r hs)
  have h1 := norm_integral_linearPropagator_mulVec_le
    (continuous_extendMatrix Δ.zero_le_T A) hA_sub hg.continuousOn ht
  have hint : (∫ τ in Δ.left r..t, ‖g τ‖) ≤ Δ.mesh * C := by
    have hle : (∫ τ in Δ.left r..t, ‖g τ‖) ≤ (t - Δ.left r) * C := by
      refine (intervalIntegral.integral_mono_on ht.1 (hg.norm.intervalIntegrable _ _)
        (intervalIntegrable_const (c := C)) fun τ hτ ↦
          hgC τ (Set.Icc_subset_Icc_right ht.2 hτ)).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstep : t - Δ.left r ≤ Δ.mesh := by
      have hs := Δ.step_le_mesh r
      rw [Partition.step_def] at hs
      linarith [ht.2]
    exact hle.trans (mul_le_mul_of_nonneg_right hstep hC)
  exact h1.trans (mul_le_mul (exp_alphaNorm_sub_left_le A Δ r ht.2) hint
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le)

private theorem norm_cauchyVecOp_f_le {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r : Fin Δ.m) (f : C(Set.Icc 0 T, Fin n → ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
    ‖cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t‖ ≤
      Real.exp (alphaNorm A * Δ.mesh) * (Δ.mesh * ‖f‖) := by
  refine norm_cauchyVecOp_le_of_bound A Δ r (continuous_extendVec Δ.zero_le_T f)
    (norm_nonneg f) (fun τ hτ ↦ ?_) ht
  have hτ0 : τ ∈ Set.Icc 0 T := Δ.Icc_subset r hτ
  rw [extendVec_apply_mem Δ.zero_le_T f hτ0]
  exact ContinuousMap.norm_coe_le_norm f ⟨τ, hτ0⟩

private theorem norm_blockg_le {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ)) (p : Fin k) :
    ‖blockg A ψ Δ f p‖ ≤
      psiBarNorm ψ Δ * (Real.exp (alphaNorm A * Δ.mesh) * (Δ.mesh * ‖f‖)) := by
  rw [blockg_def]
  set C := Real.exp (alphaNorm A * Δ.mesh) * (Δ.mesh * ‖f‖)
  have hC : 0 ≤ C := by
    have hω := Δ.mesh_pos.le
    positivity
  have hsub (r : Fin Δ.m) :
      ‖∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ‖ ≤
      (∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) * C := by
    have hint : IntervalIntegrable (fun τ ↦ ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ * C)
        MeasureTheory.volume (Δ.left r) (Δ.right r) :=
      ((continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p))).mul
        continuous_const).intervalIntegrable _ _
    have hpt : ∀ τ ∈ Set.Ioc (Δ.left r) (Δ.right r),
        ‖extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ‖ ≤
        ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ * C := fun τ hτ ↦
      (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_left
          (norm_cauchyVecOp_f_le A Δ r f ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _))
    exact (intervalIntegral.norm_integral_le_of_norm_le (Δ.left_le_right r)
      (.of_forall hpt) hint).trans_eq (intervalIntegral.integral_mul_const _ _)
  calc ‖∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r,
          extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
            cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ‖
      ≤ ∑ r : Fin Δ.m, ‖∫ τ in Δ.left r..Δ.right r,
          extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
            cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r : Fin Δ.m, (∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) * C :=
        Finset.sum_le_sum fun r _ ↦ hsub r
    _ = (∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) * C :=
        (Finset.sum_mul _ _ _).symm
    _ = (∫ τ in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) * C := by
        rw [integral_Icc_eq_sum_subintervals_w Δ
          (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p)))]
    _ ≤ psiBarNorm ψ Δ * C :=
        mul_le_mul_of_nonneg_right (integral_norm_psi_Icc_le_psiBarNorm ψ Δ p) hC

private theorem norm_blockG_sum_le {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (p : Fin k) :
    (∑ l : Fin k, ‖blockG A φ ψ Δ p l‖) ≤
      psiBarNorm ψ Δ * (Real.exp (alphaNorm A * Δ.mesh) * phiBarNorm φ Δ) := by
  have hpl (l : Fin k) :
      ‖blockG A φ ψ Δ p l‖ ≤
        ∑ s : Fin Δ.m, (∫ τ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
          (Real.exp (alphaNorm A * Δ.mesh) *
            ∫ σ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (φ l) σ‖) := by
    rw [blockG_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    set Cφ := Real.exp (alphaNorm A * Δ.mesh) *
      ∫ σ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (φ l) σ‖
    have hint : IntervalIntegrable (fun τ ↦ ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ * Cφ)
        MeasureTheory.volume (Δ.left s) (Δ.right s) :=
      ((continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p))).mul
        continuous_const).intervalIntegrable _ _
    have hpt : ∀ τ ∈ Set.Ioc (Δ.left s) (Δ.right s),
        ‖extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left s) τ‖ ≤
        ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ * Cφ := fun τ hτ ↦
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left
          (norm_cauchyOp_phi_le A (φ l) Δ s ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _))
    exact (intervalIntegral.norm_integral_le_of_norm_le (Δ.left_le_right s)
      (.of_forall hpt) hint).trans_eq (intervalIntegral.integral_mul_const _ _)
  calc (∑ l : Fin k, ‖blockG A φ ψ Δ p l‖)
      ≤ ∑ l : Fin k, ∑ s : Fin Δ.m,
          (∫ τ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
            (Real.exp (alphaNorm A * Δ.mesh) *
              ∫ σ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (φ l) σ‖) :=
        Finset.sum_le_sum fun l _ ↦ hpl l
    _ = ∑ s : Fin Δ.m,
          (∫ τ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
            (Real.exp (alphaNorm A * Δ.mesh) *
              ∑ l : Fin k, ∫ σ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (φ l) σ‖) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    _ ≤ ∑ s : Fin Δ.m,
          (∫ τ in Δ.left s..Δ.right s, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
            (Real.exp (alphaNorm A * Δ.mesh) * phiBarNorm φ Δ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_integral_norm_phi_le_phiBarNorm φ Δ s)
            (Real.exp_pos _).le)
          (intervalIntegral.integral_nonneg (Δ.left_le_right s) fun _ _ ↦ norm_nonneg _)
    _ = (∫ τ in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
          (Real.exp (alphaNorm A * Δ.mesh) * phiBarNorm φ Δ) := by
        rw [← Finset.sum_mul, integral_Icc_eq_sum_subintervals_w Δ
          (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p)))]
    _ ≤ psiBarNorm ψ Δ * (Real.exp (alphaNorm A * Δ.mesh) * phiBarNorm φ Δ) := by
        have hφb := phiBarNorm_nonneg φ Δ
        refine mul_le_mul_of_nonneg_right (integral_norm_psi_Icc_le_psiBarNorm ψ Δ p) ?_
        positivity

private theorem norm_blockF_le {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ)) (r : Fin Δ.m) :
    ‖blockF A φ ψ Δ f r‖ ≤
      Δ.mesh * Real.exp (alphaNorm A * Δ.mesh) *
        (1 + Real.exp (alphaNorm A * Δ.mesh) * phiBarNorm φ Δ *
          ‖(1 - matrixG A φ ψ Δ)⁻¹‖ * psiBarNorm ψ Δ) * ‖f‖ := by
  let α := alphaNorm A; let ω := Δ.mesh
  let φb := phiBarNorm φ Δ; let ψb := psiBarNorm ψ Δ
  let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
  let gVec : Fin k × Fin n → ℝ := fun q ↦ blockg A ψ Δ f q.1 q.2
  have hgVec : ‖gVec‖ ≤ ψb * (Real.exp (α * ω) * (ω * ‖f‖)) := by
    refine norm_pairVec_le gVec ?_ fun p ↦ norm_blockg_le A ψ Δ f p
    have hψb := psiBarNorm_nonneg ψ Δ
    have hω := Δ.mesh_pos.le
    positivity
  let w : Fin k → Fin n → ℝ := fun j ↦ ∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p
  have hw (j : Fin k) : ‖w j‖ ≤ ginv * ψb * Real.exp (α * ω) * ω * ‖f‖ := by
    have hof : w j = fun i : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ gVec) (j, i) := by
      have hM : (1 - matrixG A φ ψ Δ)⁻¹ = ofBlocks (blockM A φ ψ Δ) := by
        ext ⟨p1, i1⟩ ⟨p2, i2⟩
        simp [blockM_def]
      rw [hM, ofBlocks_mulVec_apply]
    rw [hof]
    calc ‖fun i : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ gVec) (j, i)‖
        ≤ ‖(1 - matrixG A φ ψ Δ)⁻¹ *ᵥ gVec‖ := norm_blockVec_le_norm _ j
      _ ≤ ginv * ‖gVec‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ginv * (ψb * (Real.exp (α * ω) * (ω * ‖f‖))) :=
          mul_le_mul_of_nonneg_left hgVec (norm_nonneg _)
      _ = ginv * ψb * Real.exp (α * ω) * ω * ‖f‖ := by ring
  let integrand : ℝ → (Fin n → ℝ) := fun τ ↦
    (∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ w j) + extendVec Δ.zero_le_T f τ
  have hcont_int : Continuous integrand := by
    refine (continuous_pi fun i : Fin n ↦ ?_).add (continuous_extendVec Δ.zero_le_T f)
    simp only [Finset.sum_apply]
    exact continuous_finset_sum_w Finset.univ fun j _ ↦
      (continuous_apply i).comp (continuous_mulVec_w
        (continuous_extendMatrix Δ.zero_le_T (φ j)) continuous_const)
  rw [blockF_def, cauchyVecOp_def]
  have hA_sub : ∀ s ∈ Set.Icc (Δ.left r) (Δ.right r),
      ‖extendMatrix Δ.zero_le_T A s‖ ≤ α :=
    fun s hs ↦ norm_extendMatrix_le_alphaNorm A Δ (Δ.Icc_subset r hs)
  have h1 := norm_integral_linearPropagator_mulVec_le
    (continuous_extendMatrix Δ.zero_le_T A) hA_sub hcont_int.continuousOn
    (Set.right_mem_Icc.mpr (Δ.left_le_right r))
  have hexp : Real.exp (α * (Δ.right r - Δ.left r)) ≤ Real.exp (α * ω) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (alphaNorm_nonneg Δ.zero_le_T A))
    have hstep := Δ.step_le_mesh r
    rw [Partition.step_def] at hstep
    exact hstep
  let Cw := ginv * ψb * Real.exp (α * ω) * ω * ‖f‖
  have hCw : 0 ≤ Cw := by
    have hψb := psiBarNorm_nonneg ψ Δ
    have hω := Δ.mesh_pos.le
    positivity
  have hint_bound : (∫ τ in Δ.left r..Δ.right r, ‖integrand τ‖) ≤
      ω * (1 + Real.exp (α * ω) * φb * ginv * ψb) * ‖f‖ := by
    have hpt : ∀ τ ∈ Set.Icc (Δ.left r) (Δ.right r),
        ‖integrand τ‖ ≤ (∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) * Cw + ‖f‖ := by
      intro τ hτ
      have hτ0 : τ ∈ Set.Icc 0 T := Δ.Icc_subset r hτ
      have hsum_le : ‖∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ w j‖ ≤
          (∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) * Cw := by
        calc ‖∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ w j‖
            ≤ ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ *ᵥ w j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖ * Cw :=
              Finset.sum_le_sum fun j _ ↦ (Matrix.linfty_opNorm_mulVec _ _).trans
                (mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _))
          _ = (∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) * Cw :=
              (Finset.sum_mul _ _ _).symm
      have hf_le : ‖extendVec Δ.zero_le_T f τ‖ ≤ ‖f‖ := by
        rw [extendVec_apply_mem Δ.zero_le_T f hτ0]
        exact ContinuousMap.norm_coe_le_norm f ⟨τ, hτ0⟩
      exact (norm_add_le _ _).trans (add_le_add hsum_le hf_le)
    have hcont_rhs : Continuous fun τ : ℝ ↦
        (∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) * Cw + ‖f‖ :=
      ((continuous_finset_sum_w Finset.univ fun j _ ↦
        continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (φ j))).mul
        continuous_const).add continuous_const
    have hcont_sum : Continuous fun τ : ℝ ↦ ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖ :=
      continuous_finset_sum_w Finset.univ fun j _ ↦
        continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (φ j))
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (Δ.left_le_right r)
      (hcont_int.norm.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_add
        (f := fun u : ℝ ↦ (∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) u‖) * Cw)
        (g := fun _ : ℝ ↦ ‖f‖)
        ((hcont_sum.mul continuous_const).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hφ_le : (∫ τ in Δ.left r..Δ.right r, ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) ≤
        φb := Finset.le_sup' (fun r' : Fin Δ.m ↦
      ∫ τ in Δ.left r'..Δ.right r', ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖)
      (Finset.mem_univ r)
    have hstep : Δ.right r - Δ.left r ≤ ω := by
      have hs := Δ.step_le_mesh r
      rw [Partition.step_def] at hs
      exact hs
    calc (∫ τ in Δ.left r..Δ.right r, ‖integrand τ‖)
        ≤ (∫ τ in Δ.left r..Δ.right r, ∑ j : Fin k, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) * Cw +
            (Δ.right r - Δ.left r) * ‖f‖ := hmono
      _ ≤ φb * Cw + ω * ‖f‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hφ_le hCw)
            (mul_le_mul_of_nonneg_right hstep (norm_nonneg f))
      _ = ω * (1 + Real.exp (α * ω) * φb * ginv * ψb) * ‖f‖ := by
          dsimp only [Cw]
          ring
  calc ‖∫ τ in Δ.left r..Δ.right r,
          TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ integrand τ‖
      ≤ Real.exp (α * (Δ.right r - Δ.left r)) * ∫ τ in Δ.left r..Δ.right r, ‖integrand τ‖ := h1
    _ ≤ Real.exp (α * ω) * (ω * (1 + Real.exp (α * ω) * φb * ginv * ψb) * ‖f‖) :=
        mul_le_mul hexp hint_bound
          (intervalIntegral.integral_nonneg (Δ.left_le_right r) fun _ _ ↦ norm_nonneg _)
          (Real.exp_pos _).le
    _ = ω * Real.exp (α * ω) * (1 + Real.exp (α * ω) * φb * ginv * ψb) * ‖f‖ := by ring

private theorem norm_vecFStar_le {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    ‖vecFStar A φ ψ Δ B f d‖ ≤
      let α := alphaNorm A
      let ω := Δ.mesh
      let φb := phiBarNorm φ Δ
      let ψb := psiBarNorm ψ Δ
      let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
      let Bm := B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ
      (1 + ‖Bm‖) *
        max 1 (ω * Real.exp (α * ω) * (1 + Real.exp (α * ω) * φb * ginv * ψb)) *
        max ‖d‖ ‖f‖ := by
  dsimp only
  let α := alphaNorm A; let ω := Δ.mesh
  let φb := phiBarNorm φ Δ; let ψb := psiBarNorm ψ Δ
  let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
  let Bm := B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ
  let MF := ω * Real.exp (α * ω) * (1 + Real.exp (α * ω) * φb * ginv * ψb)
  have hMF : 0 ≤ MF := by
    have hω := Δ.mesh_pos.le
    have hφb := phiBarNorm_nonneg φ Δ
    have hψb := psiBarNorm_nonneg ψ Δ
    positivity
  have hmax1 : 1 ≤ max 1 MF := le_max_left 1 MF
  have hmax2 : MF ≤ max 1 MF := le_max_right 1 MF
  have hd_le : ‖d‖ ≤ max 1 MF * max ‖d‖ ‖f‖ := by
    calc ‖d‖ = 1 * ‖d‖ := (one_mul _).symm
      _ ≤ max 1 MF * max ‖d‖ ‖f‖ :=
          mul_le_mul hmax1 (le_max_left _ _) (norm_nonneg d) (zero_le_one.trans hmax1)
  have hMf_le : MF * ‖f‖ ≤ max 1 MF * max ‖d‖ ‖f‖ :=
    mul_le_mul hmax2 (le_max_right _ _) (norm_nonneg f) (zero_le_one.trans hmax1)
  rw [vecFStar_def]
  refine norm_pairVec_le _ (by positivity) fun q ↦ ?_
  dsimp only
  rw [blockFStar_def]
  split_ifs with hq
  · dsimp only
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
    have hFm' : ‖blockF A φ ψ Δ f m'‖ ≤ MF * ‖f‖ := norm_blockF_le A φ ψ Δ f m'
    calc ‖(-d) + Bm *ᵥ blockF A φ ψ Δ f m'‖
        ≤ ‖-d‖ + ‖Bm *ᵥ blockF A φ ψ Δ f m'‖ := norm_add_le _ _
      _ ≤ ‖d‖ + ‖Bm‖ * (MF * ‖f‖) := by
          rw [norm_neg]
          exact add_le_add le_rfl ((Matrix.linfty_opNorm_mulVec Bm _).trans
            (mul_le_mul_of_nonneg_left hFm' (norm_nonneg Bm)))
      _ ≤ max 1 MF * max ‖d‖ ‖f‖ + ‖Bm‖ * (max 1 MF * max ‖d‖ ‖f‖) :=
          add_le_add hd_le (mul_le_mul_of_nonneg_left hMf_le (norm_nonneg Bm))
      _ = (1 + ‖Bm‖) * max 1 MF * max ‖d‖ ‖f‖ := by ring
  · dsimp only
    let p : Fin Δ.m :=
      ⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one).trans q.isLt⟩
    have hFp : ‖blockF A φ ψ Δ f p‖ ≤ MF * ‖f‖ := norm_blockF_le A φ ψ Δ f p
    calc ‖blockF A φ ψ Δ f p‖
        ≤ MF * ‖f‖ := hFp
      _ ≤ max 1 MF * max ‖d‖ ‖f‖ := hMf_le
      _ ≤ (1 + ‖Bm‖) * (max 1 MF * max ‖d‖ ‖f‖) :=
          le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg Bm])
      _ = (1 + ‖Bm‖) * max 1 MF * max ‖d‖ ‖f‖ := by ring

private theorem norm_sum_blockV_mulVec_le {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (lam : Fin Δ.m → Fin n → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlam : ∀ r : Fin Δ.m, ‖lam r‖ ≤ Λ) (p : Fin k) :
    ‖∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i‖ ≤
      psiBarNorm ψ Δ *
        (Real.exp (alphaNorm A * Δ.mesh) - 1 +
          Real.exp (alphaNorm A * Δ.mesh) * phiBarNorm φ Δ * psiBarNorm ψ Δ) * Λ := by
  let α := alphaNorm A
  let ω := Δ.mesh
  let φb := phiBarNorm φ Δ
  let ψb := psiBarNorm ψ Δ
  have hexp_sub : 0 ≤ Real.exp (α * ω) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (alphaNorm_nonneg Δ.zero_le_T A) Δ.mesh_pos.le))
  have hsplit :
      (∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i) =
        (∑ i : Fin Δ.m, (∫ τ in Δ.left i..Δ.right i,
          extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i) +
        ∑ l : Fin k, blockG A φ ψ Δ p l *ᵥ
          ∑ i : Fin Δ.m,
            (∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i := by
    simp_rw [blockV_def, Matrix.add_mulVec, Finset.sum_add_distrib, Matrix.sum_mulVec]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  have hpart1 :
      ‖∑ i : Fin Δ.m, (∫ τ in Δ.left i..Δ.right i,
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i‖ ≤
      ψb * (Real.exp (α * ω) - 1) * Λ := by
    have hi (i : Fin Δ.m) :
        ‖(∫ τ in Δ.left i..Δ.right i,
          extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i‖ ≤
        (∫ τ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
          (Real.exp (α * ω) - 1) * Λ := by
      have hint : IntervalIntegrable
          (fun τ ↦ ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ * (Real.exp (α * ω) - 1))
          MeasureTheory.volume (Δ.left i) (Δ.right i) :=
        ((continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p))).mul
          continuous_const).intervalIntegrable _ _
      have hpt : ∀ τ ∈ Set.Ioc (Δ.left i) (Δ.right i),
          ‖extendMatrix Δ.zero_le_T (ψ p) τ *
            cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ‖ ≤
          ‖extendMatrix Δ.zero_le_T (ψ p) τ‖ * (Real.exp (α * ω) - 1) := fun τ hτ ↦
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left
            (norm_cauchyOp_self_le A Δ i ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _))
      have hM := (intervalIntegral.norm_integral_le_of_norm_le (Δ.left_le_right i)
        (.of_forall hpt) hint).trans_eq (intervalIntegral.integral_mul_const _ _)
      exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hM (hlam i) (norm_nonneg _)
        (mul_nonneg (intervalIntegral.integral_nonneg (Δ.left_le_right i) fun _ _ ↦ norm_nonneg _)
          hexp_sub))
    calc ‖∑ i : Fin Δ.m, (∫ τ in Δ.left i..Δ.right i,
            extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i‖
        ≤ ∑ i : Fin Δ.m, ‖(∫ τ in Δ.left i..Δ.right i,
            extendMatrix Δ.zero_le_T (ψ p) τ *
              cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left i) τ) *ᵥ lam i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin Δ.m, (∫ τ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
            (Real.exp (α * ω) - 1) * Λ :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (∫ τ in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ p) τ‖) *
            (Real.exp (α * ω) - 1) * Λ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul,
            integral_Icc_eq_sum_subintervals_w Δ
              (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ p)))]
      _ ≤ ψb * (Real.exp (α * ω) - 1) * Λ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (integral_norm_psi_Icc_le_psiBarNorm ψ Δ p) hexp_sub) hΛ
  have hshift_psi (l : Fin k) :
      ‖∑ i : Fin Δ.m, (∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖ ≤
        ψb * Λ := by
    have hi (i : Fin Δ.m) :
        ‖(∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖ ≤
          (∫ τ₂ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ l) τ₂‖) * Λ := by
      have hM : ‖∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂‖ ≤
          ∫ τ₂ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ l) τ₂‖ :=
        intervalIntegral.norm_integral_le_integral_norm (Δ.left_le_right i)
      exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hM (hlam i) (norm_nonneg _)
        (intervalIntegral.integral_nonneg (Δ.left_le_right i) fun _ _ ↦ norm_nonneg _))
    calc ‖∑ i : Fin Δ.m,
            (∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖
        ≤ ∑ i : Fin Δ.m,
            ‖(∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin Δ.m,
            (∫ τ₂ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ l) τ₂‖) * Λ :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (∫ τ₂ in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ l) τ₂‖) * Λ := by
          rw [← Finset.sum_mul, integral_Icc_eq_sum_subintervals_w Δ
            (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ l)))]
      _ ≤ ψb * Λ := mul_le_mul_of_nonneg_right (integral_norm_psi_Icc_le_psiBarNorm ψ Δ l) hΛ
  have hpart2 :
      ‖∑ l : Fin k, blockG A φ ψ Δ p l *ᵥ
        ∑ i : Fin Δ.m, (∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖ ≤
      ψb * (Real.exp (α * ω) * φb * ψb) * Λ := by
    have hψb := psiBarNorm_nonneg ψ Δ
    calc ‖∑ l : Fin k, blockG A φ ψ Δ p l *ᵥ
            ∑ i : Fin Δ.m,
              (∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖
        ≤ ∑ l : Fin k, ‖blockG A φ ψ Δ p l *ᵥ
            ∑ i : Fin Δ.m,
              (∫ τ₂ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ l) τ₂) *ᵥ lam i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l : Fin k, ‖blockG A φ ψ Δ p l‖ * (ψb * Λ) :=
          Finset.sum_le_sum fun l _ ↦ (Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul_of_nonneg_left (hshift_psi l) (norm_nonneg _))
      _ = (∑ l : Fin k, ‖blockG A φ ψ Δ p l‖) * (ψb * Λ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (ψb * (Real.exp (α * ω) * φb)) * (ψb * Λ) :=
          mul_le_mul_of_nonneg_right (norm_blockG_sum_le A φ ψ Δ p) (mul_nonneg hψb hΛ)
      _ = ψb * (Real.exp (α * ω) * φb * ψb) * Λ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

private theorem norm_muOf_le {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {lam : Fin Δ.m → Fin n → ℝ}
    {u : PiecewiseCont n Δ} (hu : IsSpecialCauchySolution A φ ψ Δ f lam u)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlam : ∀ r : Fin Δ.m, ‖lam r‖ ≤ Λ) (j : Fin k) :
    ‖muOf Δ ψ u lam j‖ ≤
      let α := alphaNorm A
      let ω := Δ.mesh
      let φb := phiBarNorm φ Δ
      let ψb := psiBarNorm ψ Δ
      let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
      (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) * Λ +
        ginv * ψb * Real.exp (α * ω) * ω * ‖f‖ := by
  dsimp only
  let α := alphaNorm A; let ω := Δ.mesh
  let φb := phiBarNorm φ Δ; let ψb := psiBarNorm ψ Δ
  let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
  have hψb := psiBarNorm_nonneg ψ Δ
  have hφb := phiBarNorm_nonneg φ Δ
  have hω := Δ.mesh_pos.le
  rw [muOf_eq_of_isRegularPartition hreg hu j]
  have hsplit :
      (∑ i : Fin Δ.m,
        (∑ p : Fin k, blockM A φ ψ Δ j p * blockV A φ ψ Δ p i +
          ∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i) =
      (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ ∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i) +
      (∑ i : Fin Δ.m,
        (∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i) := by
    simp_rw [Matrix.add_mulVec, Finset.sum_add_distrib, Matrix.sum_mulVec]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  let vV : Fin k × Fin n → ℝ := fun q ↦ (∑ i : Fin Δ.m, blockV A φ ψ Δ q.1 i *ᵥ lam i) q.2
  have hvV : ‖vV‖ ≤ ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) * Λ := by
    have hexp_sub : 0 ≤ Real.exp (α * ω) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (alphaNorm_nonneg Δ.zero_le_T A) hω))
    refine norm_pairVec_le vV (by positivity) fun p ↦
      norm_sum_blockV_mulVec_le A φ ψ Δ lam hΛ hlam p
  have hM_eq : (1 - matrixG A φ ψ Δ)⁻¹ = ofBlocks (blockM A φ ψ Δ) := by
    ext ⟨p1, i1⟩ ⟨p2, i2⟩
    simp [blockM_def]
  have hA :
      ‖∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ ∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i‖ ≤
      ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) * Λ := by
    have heq : (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ ∑ i : Fin Δ.m, blockV A φ ψ Δ p i *ᵥ lam i) =
        fun l : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ vV) (j, l) := by
      rw [hM_eq]
      exact (ofBlocks_mulVec_apply (blockM A φ ψ Δ) (fun p l ↦ vV (p, l)) j).symm
    rw [heq]
    calc ‖fun l : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ vV) (j, l)‖
        ≤ ‖(1 - matrixG A φ ψ Δ)⁻¹ *ᵥ vV‖ := norm_blockVec_le_norm _ j
      _ ≤ ginv * ‖vV‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ginv * (ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) * Λ) :=
          mul_le_mul_of_nonneg_left hvV (norm_nonneg _)
      _ = ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) * Λ := by ring
  have hB :
      ‖∑ i : Fin Δ.m,
        (∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i‖ ≤
      ψb * Λ := by
    have hi (i : Fin Δ.m) :
        ‖(∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i‖ ≤
          (∫ τ₁ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ j) τ₁‖) * Λ :=
      (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul
        (intervalIntegral.norm_integral_le_integral_norm (Δ.left_le_right i)) (hlam i)
        (norm_nonneg _)
        (intervalIntegral.integral_nonneg (Δ.left_le_right i) fun _ _ ↦ norm_nonneg _))
    calc ‖∑ i : Fin Δ.m,
            (∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i‖
        ≤ ∑ i : Fin Δ.m,
            ‖(∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁) *ᵥ lam i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin Δ.m,
            (∫ τ₁ in Δ.left i..Δ.right i, ‖extendMatrix Δ.zero_le_T (ψ j) τ₁‖) * Λ :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (∫ τ₁ in (0 : ℝ)..T, ‖extendMatrix Δ.zero_le_T (ψ j) τ₁‖) * Λ := by
          rw [← Finset.sum_mul, integral_Icc_eq_sum_subintervals_w Δ
            (continuous_norm_matrix_w (continuous_extendMatrix Δ.zero_le_T (ψ j)))]
      _ ≤ ψb * Λ := mul_le_mul_of_nonneg_right (integral_norm_psi_Icc_le_psiBarNorm ψ Δ j) hΛ
  let vg : Fin k × Fin n → ℝ := fun q ↦ blockg A ψ Δ f q.1 q.2
  have hvg : ‖vg‖ ≤ ψb * (Real.exp (α * ω) * (ω * ‖f‖)) :=
    norm_pairVec_le vg (by positivity) fun p ↦ norm_blockg_le A ψ Δ f p
  have hC :
      ‖∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p‖ ≤
      ginv * ψb * Real.exp (α * ω) * ω * ‖f‖ := by
    have heq : (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p) =
        fun l : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ vg) (j, l) := by
      rw [hM_eq]
      exact (ofBlocks_mulVec_apply (blockM A φ ψ Δ) (fun p l ↦ vg (p, l)) j).symm
    rw [heq]
    calc ‖fun l : Fin n ↦ ((1 - matrixG A φ ψ Δ)⁻¹ *ᵥ vg) (j, l)‖
        ≤ ‖(1 - matrixG A φ ψ Δ)⁻¹ *ᵥ vg‖ := norm_blockVec_le_norm _ j
      _ ≤ ginv * ‖vg‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ginv * (ψb * (Real.exp (α * ω) * (ω * ‖f‖))) :=
          mul_le_mul_of_nonneg_left hvg (norm_nonneg _)
      _ = ginv * ψb * Real.exp (α * ω) * ω * ‖f‖ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    ((add_le_add (norm_add_le _ _) hC).trans
      ((add_le_add (add_le_add hA hB) le_rfl).trans_eq (by ring)))

private theorem norm_uStar_subinterval_le {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {lam : Fin Δ.m → Fin n → ℝ}
    {u : PiecewiseCont n Δ} (hu : IsSpecialCauchySolution A φ ψ Δ f lam u)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlam : ∀ r : Fin Δ.m, ‖lam r‖ ≤ Λ) (r : Fin Δ.m) :
    ‖u r‖ ≤
      let α := alphaNorm A
      let ω := Δ.mesh
      let φb := phiBarNorm φ Δ
      let ψb := psiBarNorm ψ Δ
      let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
      (Real.exp (α * ω) * φb *
          (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) +
        (Real.exp (α * ω) - 1)) * Λ +
      Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) * ‖f‖ := by
  dsimp only
  let α := alphaNorm A; let ω := Δ.mesh
  let φb := phiBarNorm φ Δ; let ψb := psiBarNorm ψ Δ
  let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
  let Mμ := (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) * Λ +
    ginv * ψb * Real.exp (α * ω) * ω * ‖f‖
  have hψb := psiBarNorm_nonneg ψ Δ
  have hφb := phiBarNorm_nonneg φ Δ
  have hω := Δ.mesh_pos.le
  have hexp_sub : 0 ≤ Real.exp (α * ω) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (alphaNorm_nonneg Δ.zero_le_T A) hω))
  have hMμ : 0 ≤ Mμ := by positivity
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨t, ht⟩
  rw [(isSpecialCauchySolution_iff_integral A φ ψ Δ f lam u).mp hu r t ht]
  have hterm1 :
      ‖∑ j : Fin k, cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ
        muOf Δ ψ u lam j‖ ≤ Real.exp (α * ω) * φb * Mμ := by
    calc ‖∑ j : Fin k, cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ
            muOf Δ ψ u lam j‖
        ≤ ∑ j : Fin k, ‖cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ
            muOf Δ ψ u lam j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin k,
            (Real.exp (α * ω) * ∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) *
              Mμ :=
          Finset.sum_le_sum fun j _ ↦ (Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul (norm_cauchyOp_phi_le A (φ j) Δ r ht)
              (norm_muOf_le hreg hu hΛ hlam j) (norm_nonneg _)
              (mul_nonneg (Real.exp_pos _).le
                (intervalIntegral.integral_nonneg (Δ.left_le_right r) fun _ _ ↦ norm_nonneg _)))
      _ = Real.exp (α * ω) *
            (∑ j : Fin k, ∫ τ in Δ.left r..Δ.right r, ‖extendMatrix Δ.zero_le_T (φ j) τ‖) * Mμ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (α * ω) * φb * Mμ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_integral_norm_phi_le_phiBarNorm φ Δ r)
              (Real.exp_pos _).le) hMμ
  have hterm2 :
      ‖cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t *ᵥ lam r‖ ≤
        (Real.exp (α * ω) - 1) * Λ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul (norm_cauchyOp_self_le A Δ r ht) (hlam r) (norm_nonneg _) hexp_sub)
  have hterm3 :
      ‖cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t‖ ≤
        Real.exp (α * ω) * (ω * ‖f‖) :=
    norm_cauchyVecOp_f_le A Δ r f ht
  calc ‖(∑ j : Fin k, cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ
            muOf Δ ψ u lam j) +
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t *ᵥ lam r +
          cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t‖
      ≤ ‖(∑ j : Fin k, cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) t *ᵥ
            muOf Δ ψ u lam j) +
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) t *ᵥ lam r‖ +
          ‖cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) t‖ := norm_add_le _ _
    _ ≤ (Real.exp (α * ω) * φb * Mμ + (Real.exp (α * ω) - 1) * Λ) +
          Real.exp (α * ω) * (ω * ‖f‖) :=
        add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3
    _ = (Real.exp (α * ω) * φb *
          (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) +
        (Real.exp (α * ω) - 1)) * Λ +
        Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) * ‖f‖ := by
        dsimp only [Mμ]
        ring

private theorem isSpecialCauchySolution_sub_left {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {x : C(Set.Icc 0 T, Fin n → ℝ)} (hx : IsDegenerateSolution A φ ψ Δ B f d x) :
    let lam : Fin Δ.m → Fin n → ℝ := fun r ↦ x ⟨Δ.left r, Δ.left_mem_Icc r⟩
    let u : PiecewiseCont n Δ := fun r ↦
      ⟨fun t ↦ x ⟨t.1, Δ.Icc_subset r t.2⟩ - lam r,
        (x.continuous.comp (continuous_inclusion (Δ.Icc_subset r))).sub continuous_const⟩
    IsSpecialCauchySolution A φ ψ Δ f lam u := by
  dsimp only
  let lam : Fin Δ.m → Fin n → ℝ := fun r ↦ x ⟨Δ.left r, Δ.left_mem_Icc r⟩
  let u : PiecewiseCont n Δ := fun r ↦
    ⟨fun t ↦ x ⟨t.1, Δ.Icc_subset r t.2⟩ - lam r,
      (x.continuous.comp (continuous_inclusion (Δ.Icc_subset r))).sub continuous_const⟩
  rw [isSpecialCauchySolution_def, isDegenerateSolution_def, isSolution_def] at *
  refine ⟨fun r ↦ ?_, fun r t ht ↦ ?_⟩
  · dsimp only [u, ContinuousMap.coe_mk]
    exact sub_self _
  · have hfn : Set.EqOn (extendSubinterval r (u r))
        (fun τ ↦ extendVec Δ.zero_le_T x τ - lam r)
        (Set.Ioo (Δ.left r) (Δ.right r)) := by
      intro τ hτ
      have hτ_sub : τ ∈ Set.Icc (Δ.left r) (Δ.right r) := ⟨hτ.1.le, hτ.2.le⟩
      dsimp only
      rw [extendSubinterval_apply_mem r (u r) hτ_sub,
        extendVec_apply_mem Δ.zero_le_T x (Δ.Icc_subset r hτ_sub)]
      rfl
    have hxt : t ∈ Set.Ioo 0 T :=
      ⟨(Δ.zero_le_left r).trans_lt ht.1, ht.2.trans_le (Δ.right_le_T r)⟩
    have ht0T : t ∈ Set.Icc 0 T := ⟨hxt.1.le, hxt.2.le⟩
    have hd := ((hx.1 t hxt).sub (hasDerivAt_const t (lam r))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hfn)
    refine hd.congr_deriv ?_
    rw [sub_zero, fredholmRhs_def]
    dsimp only
    rw [Set.projIcc_of_mem Δ.zero_le_T ht0T,
      extendMatrix_apply_mem Δ.zero_le_T A ht0T,
      extendVec_apply_mem Δ.zero_le_T f ht0T]
    have hplus : extendSubinterval r (u r) t + lam r = x ⟨t, ht0T⟩ := by
      rw [extendSubinterval_apply_mem r (u r) ⟨ht.1.le, ht.2.le⟩]
      simp [u]
    rw [hplus]
    have hint_eq :
        (∫ τ in (0 : ℝ)..T, degenerateKernel φ ψ
          (⟨t, ht0T⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ
          extendVec Δ.zero_le_T x τ) =
        ∑ s : Fin Δ.m, ∑ j : Fin k,
          ∫ τ in Δ.left s..Δ.right s,
            (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
              (extendSubinterval s (u s) τ + lam s) := by
      have hcont_g : Continuous fun τ : ℝ ↦ degenerateKernel φ ψ
          (⟨t, ht0T⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ
          extendVec Δ.zero_le_T x τ :=
        continuous_mulVec_w
          ((degenerateKernel φ ψ).continuous.comp (continuous_const.prodMk continuous_projIcc))
          (continuous_extendVec Δ.zero_le_T x)
      rw [integral_Icc_eq_sum_subintervals_w Δ hcont_g]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcongr2 :
          (∫ τ in Δ.left s..Δ.right s, degenerateKernel φ ψ
            (⟨t, ht0T⟩, Set.projIcc 0 T Δ.zero_le_T τ) *ᵥ
            extendVec Δ.zero_le_T x τ) =
          ∫ τ in Δ.left s..Δ.right s,
            ∑ j : Fin k,
              (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
                (extendSubinterval s (u s) τ + lam s) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le (Δ.left_le_right s)] at hτ
        have hτ_Icc := Δ.Icc_subset s hτ
        rw [Set.projIcc_of_mem Δ.zero_le_T hτ_Icc,
          extendVec_apply_mem Δ.zero_le_T x hτ_Icc,
          extendSubinterval_apply_mem s (u s) hτ]
        simp only [degenerateKernel_apply, Matrix.sum_mulVec, u, ContinuousMap.coe_mk,
          sub_add_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [extendMatrix_apply_mem Δ.zero_le_T (φ j) ht0T,
          extendMatrix_apply_mem Δ.zero_le_T (ψ j) hτ_Icc]
      rw [hcongr2]
      have hcont_u : Continuous fun τ : ℝ ↦ extendSubinterval s (u s) τ := by
        rw [funext (extendSubinterval_def s (u s))]
        exact (u s).continuous.comp continuous_projIcc
      refine intervalIntegral_finset_sum_w Finset.univ (fun j _ ↦ ?_) _ _
      exact continuous_mulVec_w
        (continuous_const.mul (continuous_extendMatrix Δ.zero_le_T (ψ j)))
        (hcont_u.add continuous_const)
    rw [hint_eq]

/-- **Theorem 2.1 (`main.tex`, lines 292–396, Equations (2.23)–(2.29)).**
For a regular partition `Δ_m ∈ σ(k, [0, T])` with `Q_*(Δ_m)` invertible, the degenerate-kernel
multipoint boundary value problem (2.1)–(2.2) has a unique solution `x* ∈ C([0, T], ℝ^n)` for every
`f ∈ C([0, T], ℝ^n)` and `d ∈ ℝ^n`, and `‖x*‖₁ ≤ 𝒩(k, Δ_m) max(‖d‖, ‖f‖₁)`. -/
theorem theorem_2_1 {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit (matrixQStar A φ ψ Δ B))
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    (∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d x) ∧
      ∀ x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d x →
        ‖x‖ ≤ wellPosedConstN A φ ψ Δ B * max ‖d‖ ‖f‖ := by
  have hQdet : IsUnit (matrixQStar A φ ψ Δ B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hunique := (specialCauchyUniquelySolvable_iff_isRegularPartition A φ ψ Δ).mpr hreg
  rw [isSpecialCauchyUniquelySolvable_def] at hunique
  let lamVec : Fin Δ.m × Fin n → ℝ :=
    -(matrixQStar A φ ψ Δ B)⁻¹ *ᵥ vecFStar A φ ψ Δ B f d
  let lamStar : Fin Δ.m → Fin n → ℝ := fun r i ↦ lamVec (r, i)
  have hlam : matrixQStar A φ ψ Δ B *ᵥ (fun q : Fin Δ.m × Fin n ↦ lamStar q.1 q.2) =
      -vecFStar A φ ψ Δ B f d := by
    have heq : (fun q : Fin Δ.m × Fin n ↦ lamStar q.1 q.2) = lamVec := rfl
    rw [heq]
    dsimp only [lamVec]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mulVec]
  obtain ⟨uStar, huStar, _⟩ := hunique f lamStar
  obtain ⟨hmatch, hu0, hsol⟩ := lemma_2_1_b hreg hlam huStar
  let xStar : C(Set.Icc 0 T, Fin n → ℝ) := glueContinuousMap lamStar uStar hmatch hu0
  have huniq_all : ∀ x : C(Set.Icc 0 T, Fin n → ℝ),
      IsDegenerateSolution A φ ψ Δ B f d x → x = xStar := by
    intro x hx
    have hlam_x := lemma_2_1_a hreg hx
    let lamX : Fin Δ.m → Fin n → ℝ := fun r ↦ x ⟨Δ.left r, Δ.left_mem_Icc r⟩
    have hlamX_eq : lamX = lamStar := by
      have hvec : (fun q : Fin Δ.m × Fin n ↦ lamX q.1 q.2) = lamVec := by
        calc (fun q : Fin Δ.m × Fin n ↦ lamX q.1 q.2)
            = 1 *ᵥ (fun q : Fin Δ.m × Fin n ↦ lamX q.1 q.2) := (Matrix.one_mulVec _).symm
          _ = ((matrixQStar A φ ψ Δ B)⁻¹ * matrixQStar A φ ψ Δ B) *ᵥ
                (fun q : Fin Δ.m × Fin n ↦ lamX q.1 q.2) := by
              rw [Matrix.nonsing_inv_mul _ hQdet]
          _ = (matrixQStar A φ ψ Δ B)⁻¹ *ᵥ
                (matrixQStar A φ ψ Δ B *ᵥ (fun q : Fin Δ.m × Fin n ↦ lamX q.1 q.2)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = lamVec := by
              rw [hlam_x]
              simp [lamVec, Matrix.mulVec_neg, Matrix.neg_mulVec]
      ext r i
      exact congr_fun hvec (r, i)
    let uX : PiecewiseCont n Δ := fun r ↦
      ⟨fun t ↦ x ⟨t.1, Δ.Icc_subset r t.2⟩ - lamX r,
        (x.continuous.comp (continuous_inclusion (Δ.Icc_subset r))).sub continuous_const⟩
    have huX : IsSpecialCauchySolution A φ ψ Δ f lamX uX :=
      isSpecialCauchySolution_sub_left hx
    rw [hlamX_eq] at huX
    have huX_eq : uX = uStar := (hunique f lamStar).unique huX huStar
    ext ⟨t, ht⟩
    obtain ⟨r, hr⟩ := Δ.exists_mem_Icc ht
    have hxt : x ⟨t, ht⟩ = lamX r + uX r ⟨t, hr⟩ := by
      simp [uX]
    have hxstar_t : xStar ⟨t, ht⟩ = lamStar r + uStar r ⟨t, hr⟩ := by
      dsimp only [xStar]
      rw [glueContinuousMap_apply]
      rcases hr.2.eq_or_lt with rfl | hlt
      · by_cases hr_last : r.val + 1 < Δ.m
        · let r' : Fin Δ.m := ⟨r.val + 1, hr_last⟩
          have hleft_r' : Δ.left r' = Δ.right r := by
            rw [Partition.left_def, Partition.right_def]; rfl
          have hmem : Δ.right r ∈ Set.Ico (Δ.left r') (Δ.right r') :=
            ⟨hleft_r'.le, hleft_r' ▸ Δ.left_lt_right r'⟩
          have ht_ico : 0 ≤ Δ.right r ∧ Δ.right r < T :=
            ⟨(Δ.zero_le_left r).trans (Δ.left_le_right r),
              hleft_r' ▸ hmem.2.trans_le (Δ.right_le_T r')⟩
          rw [gluePiecewise_def]
          split_ifs with htIco
          · dsimp only
            set hex := (Δ.existsUnique_mem_Ico htIco).exists
            have hr_eq : Classical.choose hex = r' :=
              (Δ.existsUnique_mem_Ico htIco).unique (Classical.choose_spec hex) hmem
            rw [hr_eq, extendSubinterval_apply_mem r' (uStar r') ⟨hmem.1, hmem.2.le⟩]
            have hu0_r' : uStar r' ⟨Δ.right r, ⟨hmem.1, hmem.2.le⟩⟩ = 0 := by
              have hsub :
                  (⟨Δ.right r, ⟨hmem.1, hmem.2.le⟩⟩ : Set.Icc (Δ.left r') (Δ.right r')) =
                  ⟨Δ.left r', Set.left_mem_Icc.mpr (Δ.left_le_right r')⟩ :=
                Subtype.ext hleft_r'.symm
              rw [hsub, hu0 r']
            rw [hu0_r', add_zero, ← hmatch r hr_last]
          · exact absurd ht_ico htIco
        · have hr_eq : r = ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ := by
            ext; dsimp only; omega
          have hright_T : Δ.right r = T := by
            rw [Partition.right_def]
            have hsucc : r.succ = ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by
              ext; simp only [Fin.val_succ, hr_eq]; omega
            rw [hsucc, Δ.right_eq]
          have hnot : ¬(0 ≤ Δ.right r ∧ Δ.right r < T) := fun h ↦ by linarith [h.2]
          rw [gluePiecewise_def]
          split_ifs with hcond
          · exact absurd hcond hnot
          · subst hr_eq
            rfl
      · have ht_ico : 0 ≤ t ∧ t < T := ⟨ht.1, hlt.trans_le (Δ.right_le_T r)⟩
        rw [gluePiecewise_def]
        split_ifs with htIco
        · dsimp only
          set hex := (Δ.existsUnique_mem_Ico htIco).exists
          have hr_eq : Classical.choose hex = r :=
            (Δ.existsUnique_mem_Ico htIco).unique (Classical.choose_spec hex) ⟨hr.1, hlt⟩
          rw [hr_eq, extendSubinterval_apply_mem r (uStar r) hr]
        · exact absurd ht_ico htIco
    rw [hxt, hxstar_t, hlamX_eq, huX_eq]
  refine ⟨⟨xStar, hsol, huniq_all⟩, fun x hx ↦ ?_⟩
  rw [huniq_all x hx]
  let α := alphaNorm A; let ω := Δ.mesh
  let φb := phiBarNorm φ Δ; let ψb := psiBarNorm ψ Δ
  let ginv := ‖(1 - matrixG A φ ψ Δ)⁻¹‖
  let γ := gammaStarNorm A φ ψ Δ B
  let Bm := B (⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩ : Fin Δ.m).succ
  let MF := ω * Real.exp (α * ω) * (1 + Real.exp (α * ω) * φb * ginv * ψb)
  have hΛ_bound : ‖lamVec‖ ≤ γ * (1 + ‖Bm‖) * max 1 MF * max ‖d‖ ‖f‖ := by
    calc ‖lamVec‖
        = ‖(matrixQStar A φ ψ Δ B)⁻¹ *ᵥ vecFStar A φ ψ Δ B f d‖ := by
          dsimp only [lamVec]
          rw [Matrix.neg_mulVec, norm_neg]
      _ ≤ γ * ‖vecFStar A φ ψ Δ B f d‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ γ * ((1 + ‖Bm‖) * max 1 MF * max ‖d‖ ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_vecFStar_le A φ ψ Δ B f d) (norm_nonneg _)
      _ = γ * (1 + ‖Bm‖) * max 1 MF * max ‖d‖ ‖f‖ := by ring
  have hlam_le (r : Fin Δ.m) : ‖lamStar r‖ ≤ ‖lamVec‖ := norm_blockVec_le_norm lamVec r
  have hu_le (r : Fin Δ.m) :
      ‖uStar r‖ ≤
        (Real.exp (α * ω) * φb *
            (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) +
          (Real.exp (α * ω) - 1)) * ‖lamVec‖ +
        Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) * ‖f‖ :=
    norm_uStar_subinterval_le hreg huStar (norm_nonneg lamVec) hlam_le r
  rw [ContinuousMap.norm_le _
    (mul_nonneg (wellPosedConstN_nonneg A φ ψ Δ B) (le_max_of_le_left (norm_nonneg d)))]
  rintro ⟨t, ht⟩
  have hxt_le : ‖xStar ⟨t, ht⟩‖ ≤ ‖lamVec‖ +
      ((Real.exp (α * ω) * φb *
          (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) +
        (Real.exp (α * ω) - 1)) * ‖lamVec‖ +
      Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) * ‖f‖) := by
    dsimp only [xStar]
    rw [glueContinuousMap_apply, gluePiecewise_def]
    split_ifs with htIco
    · dsimp only
      set hex := (Δ.existsUnique_mem_Ico htIco).exists
      let r : Fin Δ.m := Classical.choose hex
      have hr_spec : t ∈ Set.Ico (Δ.left r) (Δ.right r) := Classical.choose_spec hex
      have hmem : t ∈ Set.Icc (Δ.left r) (Δ.right r) := ⟨hr_spec.1, hr_spec.2.le⟩
      rw [extendSubinterval_apply_mem r (uStar r) hmem]
      exact (norm_add_le _ _).trans (add_le_add (hlam_le r)
        ((ContinuousMap.norm_coe_le_norm (uStar r) ⟨t, hmem⟩).trans (hu_le r)))
    · dsimp only
      let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩
      exact (norm_add_le _ _).trans (add_le_add (hlam_le m')
        ((ContinuousMap.norm_coe_le_norm (uStar m') _).trans (hu_le m')))
  have hcoeff_nn : 0 ≤ Real.exp (α * ω) *
      (φb * (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) + 1) := by
    have hφb := phiBarNorm_nonneg φ Δ
    have hψb := psiBarNorm_nonneg ψ Δ
    have hω := Δ.mesh_pos.le
    have hexp_sub : 0 ≤ Real.exp (α * ω) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (alphaNorm_nonneg Δ.zero_le_T A) hω))
    positivity
  have hf_coeff_nn : 0 ≤ Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) := by
    have hφb := phiBarNorm_nonneg φ Δ
    have hψb := psiBarNorm_nonneg ψ Δ
    have hω := Δ.mesh_pos.le
    positivity
  calc ‖xStar ⟨t, ht⟩‖
      ≤ Real.exp (α * ω) *
          (φb * (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) + 1) *
          ‖lamVec‖ +
        Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) * ‖f‖ :=
        hxt_le.trans_eq (by ring)
    _ ≤ Real.exp (α * ω) *
          (φb * (ginv * ψb * (Real.exp (α * ω) - 1 + Real.exp (α * ω) * φb * ψb) + ψb) + 1) *
          (γ * (1 + ‖Bm‖) * max 1 MF * max ‖d‖ ‖f‖) +
        Real.exp (α * ω) * ω * (φb * ginv * ψb * Real.exp (α * ω) + 1) * max ‖d‖ ‖f‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hΛ_bound hcoeff_nn)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hf_coeff_nn)
    _ = wellPosedConstN A φ ψ Δ B * max ‖d‖ ‖f‖ := by
        rw [wellPosedConstN_def]
        dsimp only
        ring

private theorem vecFStar_zero_zero {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    vecFStar A φ ψ Δ B 0 0 = 0 := by
  have hg0 (p : Fin k) : blockg A ψ Δ 0 p = 0 := by
    rw [blockg_def]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hzero : (fun τ : ℝ ↦ extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
        cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T (0 : C(Set.Icc 0 T, Fin n → ℝ)))
          (Δ.left r) τ) = 0 := by
      ext τ i
      simp [cauchyVecOp_def, extendVec_def]
    rw [hzero]
    exact intervalIntegral.integral_zero
  have hF0 (r : Fin Δ.m) : blockF A φ ψ Δ 0 r = 0 := by
    rw [blockF_def, cauchyVecOp_def]
    have hzero : (fun τ : ℝ ↦ TauCeti.linearPropagator (extendMatrix Δ.zero_le_T A) (Δ.right r) τ *ᵥ
        (∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
          (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ 0 p) +
          extendVec Δ.zero_le_T (0 : C(Set.Icc 0 T, Fin n → ℝ)) τ)) = 0 := by
      ext τ i
      simp [hg0, extendVec_def]
    rw [hzero]
    exact intervalIntegral.integral_zero
  ext ⟨q, i⟩
  rw [vecFStar_def]
  dsimp only
  rw [blockFStar_def]
  split_ifs <;> simp [hF0]

private theorem isDegenerateSolution_zero_of_zero {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsDegenerateSolution A φ ψ Δ B 0 0 0 := by
  rw [isDegenerateSolution_def, isSolution_def]
  refine ⟨fun t _ ↦ ?_, by simp⟩
  have hfn : extendVec Δ.zero_le_T (0 : C(Set.Icc 0 T, Fin n → ℝ)) = fun _ ↦ 0 := by
    ext τ i; simp [extendVec_def]
  have hrhs : fredholmRhs Δ.zero_le_T A (degenerateKernel φ ψ) 0 0 t = 0 := by
    rw [fredholmRhs_def]
    dsimp only
    simp [hfn]
  rw [hfn, hrhs]
  exact hasDerivAt_const t (0 : Fin n → ℝ)

/-- **Theorem 2.2 (`main.tex`, lines 401–421).**
For a regular partition `Δ_m ∈ σ(k, [0, T])`, the degenerate-kernel multipoint boundary value
problem (2.1)–(2.2) is well-posed if and only if the `nm × nm` system matrix `Q_*(Δ_m)` is
invertible. -/
theorem theorem_2_2 {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsWellPosed A φ ψ Δ B ↔ IsUnit (matrixQStar A φ ψ Δ B) := by
  constructor
  · intro hwp
    rw [isWellPosed_def] at hwp
    obtain ⟨_, _, hall⟩ := hwp
    obtain ⟨⟨_, _, h0_uniq⟩, _⟩ := hall 0 0
    by_contra hnotQ
    have hdet0 : (matrixQStar A φ ψ Δ B).det = 0 := by
      by_contra hne
      exact hnotQ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let lamTilde : Fin Δ.m → Fin n → ℝ := fun r i ↦ v (r, i)
    have hlamTilde : matrixQStar A φ ψ Δ B *ᵥ (fun q : Fin Δ.m × Fin n ↦ lamTilde q.1 q.2) =
        -vecFStar A φ ψ Δ B 0 0 := by
      rw [vecFStar_zero_zero, neg_zero]
      exact hv_ker
    have hunique := (specialCauchyUniquelySolvable_iff_isRegularPartition A φ ψ Δ).mpr hreg
    rw [isSpecialCauchyUniquelySolvable_def] at hunique
    obtain ⟨uTilde, huTilde, _⟩ := hunique 0 lamTilde
    obtain ⟨hmatch, hu0, hsol_tilde⟩ := lemma_2_1_b hreg hlamTilde huTilde
    have hx_eq : glueContinuousMap lamTilde uTilde hmatch hu0 = 0 :=
      (h0_uniq _ hsol_tilde).trans (h0_uniq 0 (isDegenerateSolution_zero_of_zero A φ ψ Δ B)).symm
    apply hv_ne
    ext ⟨r, i⟩
    have hval := congr_fun (congr_fun (congr_arg DFunLike.coe hx_eq)
      ⟨Δ.left r, Δ.left_mem_Icc r⟩) i
    have ht_ico : 0 ≤ Δ.left r ∧ Δ.left r < T :=
      ⟨Δ.zero_le_left r, (Δ.left_lt_right r).trans_le (Δ.right_le_T r)⟩
    rw [glueContinuousMap_apply, gluePiecewise_def] at hval
    split_ifs at hval with htIco
    · dsimp only at hval
      set hex := (Δ.existsUnique_mem_Ico htIco).exists
      have hr_eq : Classical.choose hex = r :=
        (Δ.existsUnique_mem_Ico htIco).unique (Classical.choose_spec hex)
          ⟨le_rfl, Δ.left_lt_right r⟩
      rw [hr_eq, extendSubinterval_apply_mem r (uTilde r)
        (Set.left_mem_Icc.mpr (Δ.left_le_right r)), hu0 r] at hval
      simpa [lamTilde] using hval
    · exact absurd ht_ico htIco
  · intro hQ
    rw [isWellPosed_def]
    refine ⟨wellPosedConstN A φ ψ Δ B, wellPosedConstN_nonneg A φ ψ Δ B, fun f d ↦ ?_⟩
    obtain ⟨huniq, hbound⟩ := theorem_2_1 hreg hQ f d
    exact ⟨huniq, fun x hx ↦ (hbound x hx).trans_eq (by rw [max_comm])⟩

/-- **Perturbation well-posedness criterion (Section 3, `main.tex`, lines 594–600).**
For a regular partition `Δ_m ∈ σ(k, [0, T])`, if an approximate matrix `Q_approx` is invertible
with `‖Q_*(Δ_m) - Q_approx‖ ≤ ε_h` and `‖Q_approx⁻¹‖ * ε_h < 1`, then `Q_*(Δ_m)` is invertible
and the degenerate-kernel multipoint problem (2.1)–(2.2) is well-posed. -/
theorem wellPosed_of_approx_matrixQStar {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} (hreg : IsRegularPartition A φ ψ Δ)
    (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (Q_approx : Matrix (Fin Δ.m × Fin n) (Fin Δ.m × Fin n) ℝ)
    (hUnit : IsUnit Q_approx) {ε_h : ℝ}
    (hdiff : ‖matrixQStar A φ ψ Δ B - Q_approx‖ ≤ ε_h)
    (hlt : ‖Q_approx⁻¹‖ * ε_h < 1) :
    IsUnit (matrixQStar A φ ψ Δ B) ∧ IsWellPosed A φ ψ Δ B := by
  have hQ : IsUnit (matrixQStar A φ ψ Δ B) :=
    isUnit_of_norm_sub_le_of_mul_lt_one hUnit hdiff hlt
  exact ⟨hQ, (theorem_2_2 hreg B).mpr hQ⟩

end DegenerateWellPosedness

end Papers.arxiv_2309_15805

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.NuclearBall

/-!
# Nuclear-Norm Ball Applications: Robust Reduced Rank Regression, Oracles, and Errata

Formalizes Section 4.1 (`eq:R4NR`), Appendix B (`apx: nuck`), and Appendix C (`apx: In-lmo`)
from Kamiar Asgari and Michael J. Neely, *Nonsmooth Projection-Free Optimization with Functional
Constraints* (`arXiv:2311.11180`).

## Main declarations

- **R4NR**: `r4nrLoss` (`_def`), `convexOn_r4nrLoss`, `abs_r4nrLoss_sub_le`,
  `lipschitzWith_r4nrLoss`, `exists_isMinOn_r4nrLoss_nuclearBall`.
- **Appendix B**: `frobenius_norm_eq_sqrt_trace`, `frobenius_norm_le_nuclearNorm_of_fullSVD`,
  `nuclearBall_frobenius_diameter_bound`, `nuclearNorm_fullSVD_eq`,
  `isMinOn_frobeniusBilin_nuclearBall_of_fullSVD`,
  `isMinOn_frobeniusBilin_neg_nuclearBall_of_fullSVD`, `existsUnique_waterFilling_fullSVD`,
  `isMinOn_frobenius_proj_nuclearBall_of_fullSVD`.
- **Appendix C**: `inexactLmoGap` (`_def`, `_nonneg`, `_eq_add_opNorm`).
- **Errata counterexamples**: `not_nuclearNorm_ge_trace_transpose_mul_self`,
  `not_nuclearNorm_ge_trace_transpose_mul_self_fin_two`, `not_isMinOn_pos_smul_fullSVD_fin_two`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{sec:first-experiment}` (`\label{eq:R4NR}`, lines 1326–1340): `r4nrLoss`–
  `exists_isMinOn_r4nrLoss_nuclearBall`.
- `\label{apx: nuck}` (`\label{eq:DforNuk}`, lines 2841–2896):
  `frobenius_norm_eq_sqrt_trace`–`isMinOn_frobenius_proj_nuclearBall_of_fullSVD` and
  `not_nuclearNorm_ge_trace_transpose_mul_self`–`not_isMinOn_pos_smul_fullSVD_fin_two`.
- `\label{apx: In-lmo}` (lines 2921, 2963–2968): `inexactLmoGap`–`inexactLmoGap_eq_add_opNorm`.

## Formalization Notes

Two statement discrepancies in Appendix B (`\label{apx: nuck}`, `arXiv:2311.11180`):
1. **Missing square root (line 2855)**: writes `‖c‖_* ≥ ‖c‖ := Tr(cᵀ c)` instead of
   `‖c‖_F = √(Tr(cᵀ c))`. Disproved for all `q, p ≥ 1`
   (`not_nuclearNorm_ge_trace_transpose_mul_self`) and on `Fin 2 × Fin 2`
   (`not_nuclearNorm_ge_trace_transpose_mul_self_fin_two`); repaired in
   `frobenius_norm_eq_sqrt_trace` and `frobenius_norm_le_nuclearNorm_of_fullSVD`.
2. **Missing minus sign in `lem:inLmoNuk` (line 2869)**: writes
   `+γ · u_1 v_1ᵀ ∈ argmin_{c ∈ C_γ} ⟨c, z⟩` (`+γ · u_1 v_1ᵀ` maximizes `⟨c, z⟩` and
   minimizes `⟨c, -z⟩`). Disproved on a full orthogonal SVD in `Fin 2 × Fin 2`
   (`not_isMinOn_pos_smul_fullSVD_fin_two`); repaired in
   `isMinOn_frobeniusBilin_nuclearBall_of_fullSVD` and
   `isMinOn_frobeniusBilin_neg_nuclearBall_of_fullSVD`.
-/

@[expose] public section

namespace Papers.arxiv_2311_11180

open PaperLib
open scoped Matrix InnerProductSpace NNReal

section Helpers

open scoped Matrix.Norms.Frobenius in
private lemma norm_toEuclideanLin_le_frobenius_mul_vec {q p : Type*} [Fintype q] [Fintype p]
    [DecidableEq p] (A : Matrix q p ℝ) (x : EuclideanSpace ℝ p) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg x))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
    ← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : (A.toEuclideanLin x).ofLp i = ∑ j : p, A i j * x.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord, sq]
  simpa only [sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

private lemma norm_col_eq_one_of_orthogonal {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin q) ℝ) (k : Fin q) :
    ‖WithLp.toLp 2 (fun a ↦ Q a k)‖ = 1 := by
  have hgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hQ
  have hkk := congrFun (congrFun hgram k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  exact (Finset.sum_congr rfl fun _ _ ↦ sq _).trans hkk

private lemma norm_unit_vec_fin {q : ℕ} (i₀ : Fin q) :
    ‖WithLp.toLp 2 (fun i : Fin q ↦ if i₀ = i then (1 : ℝ) else 0)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ i₀) h

end Helpers

section R4NRLoss

/-- The Robust Reduced Rank Regression (`R4NR`) objective (Section 4.1, `eq:R4NR`). -/
noncomputable def r4nrLoss {n q p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin q))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (c : Matrix (Fin q) (Fin p) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖y i - c.toEuclideanLin (x i)‖

/-- Definitional unfolding of `r4nrLoss`. -/
theorem r4nrLoss_def {n q p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin q))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (c : Matrix (Fin q) (Fin p) ℝ) :
    r4nrLoss y x c = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖y i - c.toEuclideanLin (x i)‖ := rfl

/-- The `R4NR` objective `c ↦ r4nrLoss y x c` is convex on `Matrix (Fin q) (Fin p) ℝ`. -/
theorem convexOn_r4nrLoss {n q p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin q))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ (Set.univ : Set (Matrix (Fin q) (Fin p) ℝ)) (r4nrLoss y x) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  simp only [r4nrLoss_def, smul_eq_mul]
  have hterm (i : Fin n) : ‖y i - (a • c₁ + b • c₂).toEuclideanLin (x i)‖ ≤
      a * ‖y i - c₁.toEuclideanLin (x i)‖ + b * ‖y i - c₂.toEuclideanLin (x i)‖ := by
    have hlin : y i - (a • c₁ + b • c₂).toEuclideanLin (x i) =
        a • (y i - c₁.toEuclideanLin (x i)) + b • (y i - c₂.toEuclideanLin (x i)) := by
      conv_lhs => rw [show y i = a • y i + b • y i by rw [← add_smul, hab, one_smul]]
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_sub, smul_sub]; abel
    calc ‖y i - (a • c₁ + b • c₂).toEuclideanLin (x i)‖
        ≤ ‖a • (y i - c₁.toEuclideanLin (x i))‖ + ‖b • (y i - c₂.toEuclideanLin (x i))‖ := by
            rw [hlin]; exact norm_add_le _ _
      _ = a * ‖y i - c₁.toEuclideanLin (x i)‖ + b * ‖y i - c₂.toEuclideanLin (x i)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsum : ∑ i : Fin n, ‖y i - (a • c₁ + b • c₂).toEuclideanLin (x i)‖ ≤
      a * (∑ i : Fin n, ‖y i - c₁.toEuclideanLin (x i)‖) +
        b * (∑ i : Fin n, ‖y i - c₂.toEuclideanLin (x i)‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))]

open scoped Matrix.Norms.Frobenius in
/-- Quantitative Frobenius Lipschitz bound for `r4nrLoss`:
`|r4nrLoss y x c₁ - r4nrLoss y x c₂| ≤ ((n : ℝ)⁻¹ * ∑ i, ‖x i‖) * ‖c₁ - c₂‖_F`. -/
theorem abs_r4nrLoss_sub_le {n q p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin q))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (c₁ c₂ : Matrix (Fin q) (Fin p) ℝ) :
    |r4nrLoss y x c₁ - r4nrLoss y x c₂| ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖) * ‖c₁ - c₂‖ := by
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [r4nrLoss_def, r4nrLoss_def, ← mul_sub, abs_mul, abs_of_nonneg hn,
    ← Finset.sum_sub_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn
  calc |∑ i : Fin n, (‖y i - c₁.toEuclideanLin (x i)‖ - ‖y i - c₂.toEuclideanLin (x i)‖)|
      ≤ ∑ i : Fin n, |‖y i - c₁.toEuclideanLin (x i)‖ - ‖y i - c₂.toEuclideanLin (x i)‖| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖(c₁ - c₂).toEuclideanLin (x i)‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [sub_sub_sub_cancel_left, norm_sub_rev, map_sub, LinearMap.sub_apply] using
            abs_norm_sub_norm_le (y i - c₁.toEuclideanLin (x i)) (y i - c₂.toEuclideanLin (x i))
    _ ≤ ∑ i : Fin n, ‖c₁ - c₂‖ * ‖x i‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_toEuclideanLin_le_frobenius_mul_vec (c₁ - c₂) (x i)
    _ = (∑ i : Fin n, ‖x i‖) * ‖c₁ - c₂‖ := by rw [← Finset.mul_sum, mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- `r4nrLoss y x` is Lipschitz continuous with constant `(n : ℝ)⁻¹ * ∑ i, ‖x i‖`. -/
theorem lipschitzWith_r4nrLoss {n q p : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin q))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    LipschitzWith (⟨(n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖,
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)⟩ :
      ℝ≥0) (r4nrLoss y x) :=
  LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_r4nrLoss_sub_le y x c₁ c₂

/-- For every `γ ≥ 0`, `r4nrLoss y x` attains its minimum on `Matrix.nuclearBall γ`. -/
theorem exists_isMinOn_r4nrLoss_nuclearBall {n q p : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin q)) (x : Fin n → EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ cStar ∈ Matrix.nuclearBall γ, IsMinOn (r4nrLoss y x) (Matrix.nuclearBall γ) cStar := by
  open scoped Matrix.Norms.Frobenius in
  exact (Matrix.isCompact_nuclearBall γ).exists_isMinOn (Matrix.nonempty_nuclearBall hγ)
    (lipschitzWith_r4nrLoss y x).continuous.continuousOn
end R4NRLoss

section AppendixB
open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius norm trace formula (Section 1.4, line 411): `‖c‖_F = √((cᵀ * c).trace)`. -/
theorem frobenius_norm_eq_sqrt_trace {q p : Type*} [Fintype q] [Fintype p] (c : Matrix q p ℝ) :
    ‖c‖ = Real.sqrt ((cᵀ * c).trace) := by
  rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg c)]

open scoped Matrix.Norms.Frobenius in
/-- Repaired Appendix B Frobenius–nuclear bound: `√((cᵀ * c).trace) ≤ nuclearNorm c`. -/
theorem frobenius_norm_le_nuclearNorm_of_fullSVD {q p : ℕ} (c : Matrix (Fin q) (Fin p) ℝ) :
    Real.sqrt ((cᵀ * c).trace) ≤ Matrix.nuclearNorm c := by
  rw [← frobenius_norm_eq_sqrt_trace c]; exact Matrix.frobenius_norm_le_nuclearNorm c

open scoped Matrix.Norms.Frobenius in
/-- Euclidean diameter bound on `nuclearBall γ` (Appendix B, Eq. `eq:DforNuk`). -/
theorem nuclearBall_frobenius_diameter_bound {q p : ℕ} {γ : ℝ} {c₁ c₂ : Matrix (Fin q) (Fin p) ℝ}
    (h₁ : c₁ ∈ Matrix.nuclearBall γ) (h₂ : c₂ ∈ Matrix.nuclearBall γ) : ‖c₁ - c₂‖ ≤ 2 * γ :=
  Matrix.frobenius_norm_sub_le_two_mul_of_mem_nuclearBall h₁ h₂

/-- Nuclear norm from a full ordered orthogonal SVD `D : Matrix.FullSVD q p`. -/
theorem nuclearNorm_fullSVD_eq {q p : ℕ} {D : Matrix.FullSVD q p} {c : Matrix (Fin q) (Fin p) ℝ}
    (hD : D.IsFullSVD c) : Matrix.nuclearNorm c = ∑ i : Fin (min q p), D.s i :=
  hD.toOrderedThinSVD.1.nuclearNorm_eq

/-- **Repaired Appendix B `lem:inLmoNuk` (with the corrected minus sign)**: given `D.IsFullSVD z`
(`min q p > 0`) and `0 ≤ γ`, `-γ • u₁ v₁ᵀ ∈ Matrix.nuclearBall γ` minimizes
`c ↦ frobeniusBilin _ _ c z` over `Matrix.nuclearBall γ`, achieving `-γ * D.s 0`. -/
theorem isMinOn_frobeniusBilin_nuclearBall_of_fullSVD {q p : ℕ} (hqp : 0 < min q p)
    {D : Matrix.FullSVD q p} {z : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD z)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let i₀ : Fin (min q p) := ⟨0, hqp⟩;
    let u₁ : Fin q → ℝ := fun a ↦ D.U a (Fin.castLE (min_le_left q p) i₀);
    let v₁ : Fin p → ℝ := fun b ↦ D.V b (Fin.castLE (min_le_right q p) i₀);
    -γ • Matrix.vecMulVec u₁ v₁ ∈ Matrix.nuclearBall γ ∧
      IsMinOn (fun c ↦ Matrix.frobeniusBilin (Fin q) (Fin p) c z) (Matrix.nuclearBall γ)
        (-γ • Matrix.vecMulVec u₁ v₁) ∧
      Matrix.frobeniusBilin (Fin q) (Fin p) (-γ • Matrix.vecMulVec u₁ v₁) z = -γ * D.s i₀ := by
  intro i₀ u₁ v₁
  have hthin := hD.toOrderedThinSVD
  have hmax : ∀ i : Fin (min q p), D.toThin.s i ≤ D.toThin.s i₀ :=
    fun i ↦ hthin.2 (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  rcases (Matrix.CompactSVD.isCompactSVD_iff D.toThin z).mp hthin.1 with ⟨hU, hV, _, hZ⟩
  refine ⟨Matrix.neg_smul_vecMulVec_mem_nuclearBall hγ
      (norm_col_eq_one_of_orthogonal hD.1 _).le (norm_col_eq_one_of_orthogonal hD.2.1 _).le,
    PaperLib.Matrix.CompactSVD.IsCompactSVD.isMinOn_frobeniusBilin_nuclearBall hthin.1 hmax γ, ?_⟩
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact congrArg (-γ * ·)
    (Matrix.frobeniusBilin_vecMulVec_of_svd hU hV (hZ.trans D.toThin.eval_def) i₀)

/-- **Repaired Appendix B call for Algorithm 1 (`In-LMO_{C_γ}{-Q; δ}` in Appendix C line 2921)**:
`+γ • u₁ v₁ᵀ ∈ Matrix.nuclearBall γ` minimizes `c ↦ frobeniusBilin _ _ c (-Q)` over
`Matrix.nuclearBall γ`. -/
theorem isMinOn_frobeniusBilin_neg_nuclearBall_of_fullSVD {q p : ℕ} (hqp : 0 < min q p)
    {D : Matrix.FullSVD q p} {Q : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD Q)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let i₀ : Fin (min q p) := ⟨0, hqp⟩;
    let u₁ : Fin q → ℝ := fun a ↦ D.U a (Fin.castLE (min_le_left q p) i₀);
    let v₁ : Fin p → ℝ := fun b ↦ D.V b (Fin.castLE (min_le_right q p) i₀);
    γ • Matrix.vecMulVec u₁ v₁ ∈ Matrix.nuclearBall γ ∧
      IsMinOn (fun c ↦ Matrix.frobeniusBilin (Fin q) (Fin p) c (-Q)) (Matrix.nuclearBall γ)
        (γ • Matrix.vecMulVec u₁ v₁) := by
  intro i₀ u₁ v₁
  have hthin := hD.toOrderedThinSVD
  have hmax : ∀ i : Fin (min q p), D.toThin.s i ≤ D.toThin.s i₀ :=
    fun i ↦ hthin.2 (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  rcases (Matrix.CompactSVD.isCompactSVD_iff D.toThin Q).mp hthin.1 with ⟨hU, hV, hs, hQ⟩
  refine ⟨Matrix.smul_vecMulVec_mem_nuclearBall hγ
      (norm_col_eq_one_of_orthogonal hD.1 _).le (norm_col_eq_one_of_orthogonal hD.2.1 _).le,
    fun c hc ↦ ?_⟩
  have hle : Matrix.frobeniusBilin (Fin q) (Fin p) c Q ≤
      Matrix.frobeniusBilin (Fin q) (Fin p) (γ • Matrix.vecMulVec u₁ v₁) Q :=
    Matrix.frobeniusBilin_le_smul_vecMulVec hU hV hs (hQ.trans D.toThin.eval_def) hmax hc
  change Matrix.frobeniusBilin (Fin q) (Fin p) (γ • Matrix.vecMulVec u₁ v₁) (-Q) ≤
    Matrix.frobeniusBilin (Fin q) (Fin p) c (-Q)
  rw [map_neg, map_neg, neg_le_neg_iff]; exact hle

/-- **Appendix B water-filling existence and uniqueness**: for `D.IsFullSVD z` and
`0 < γ ≤ nuclearNorm z`, there exists a unique `ζ ≥ 0` solving
`∑ i : Fin (min q p), max (D.s i - ζ) 0 = γ`. -/
theorem existsUnique_waterFilling_fullSVD {q p : ℕ} {D : Matrix.FullSVD q p}
    {z : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD z) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ Matrix.nuclearNorm z) :
    ∃! ζ : ℝ, 0 ≤ ζ ∧ ∑ i : Fin (min q p), max (D.s i - ζ) 0 = γ := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D.toThin z).mp hD.toOrderedThinSVD.1 with
    ⟨hU, hV, hs, hz⟩
  have heq (ζ : ℝ) (hζ : 0 ≤ ζ) :
      Matrix.nuclearNorm (Matrix.singularValueThreshold ζ z) =
        ∑ i : Fin (min q p), max (D.s i - ζ) 0 := by
    rw [Matrix.nuclearNorm_singularValueThreshold_eq_of_svd hU hV hs
      (hz.trans D.toThin.eval_def) hζ]; rfl
  obtain ⟨ζ, ⟨hζ, hnn⟩, huniq⟩ :=
    Matrix.existsUnique_threshold_nuclearNorm_singularValueThreshold_eq z hγ_pos hγ_le
  exact ⟨ζ, ⟨hζ, (heq ζ hζ).symm.trans hnn⟩,
    fun ζ' ⟨hζ', hsum'⟩ ↦ huniq ζ' ⟨hζ', (heq ζ' hζ').trans hsum'⟩⟩

/-- **Appendix B Frobenius projection onto `nuclearBall γ`** (lines 2879–2893): for `D.IsFullSVD z`
and `ζ ≥ 0` solving `∑ i, max 0 (D.s i - ζ) = γ`, `∑ i, max 0 (D.s i - ζ) • u_i v_iᵀ` equals
`Matrix.singularValueThreshold ζ z` and is the unique minimizer of `‖z - c‖_F` over
`Matrix.nuclearBall γ`. -/
theorem isMinOn_frobenius_proj_nuclearBall_of_fullSVD {q p : ℕ} {D : Matrix.FullSVD q p}
    {z : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD z) {γ ζ : ℝ} (hζ : 0 ≤ ζ)
    (hsum : ∑ i : Fin (min q p), max 0 (D.s i - ζ) = γ) :
    let P : Matrix (Fin q) (Fin p) ℝ := ∑ i : Fin (min q p), max 0 (D.s i - ζ) •
      Matrix.vecMulVec (fun a ↦ D.U a (Fin.castLE (min_le_left q p) i))
        (fun b ↦ D.V b (Fin.castLE (min_le_right q p) i));
    P = Matrix.singularValueThreshold ζ z ∧ P ∈ Matrix.nuclearBall γ ∧
      (open scoped Matrix.Norms.Frobenius in
        IsMinOn (fun c ↦ ‖z - c‖) (Matrix.nuclearBall γ) P) ∧
      (∀ c ∈ Matrix.nuclearBall γ,
        (open scoped Matrix.Norms.Frobenius in
          IsMinOn (fun x ↦ ‖z - x‖) (Matrix.nuclearBall γ) c) → c = P) := by
  intro P
  rcases (Matrix.CompactSVD.isCompactSVD_iff D.toThin z).mp hD.toOrderedThinSVD.1 with
    ⟨hU, hV, hs, hz⟩
  let D' : Matrix.CompactSVD q p (min q p) :=
    ⟨D.toThin.U, Matrix.nonnegVecShrinkage ζ D.s, D.toThin.V⟩
  have hP_eq : P = Matrix.singularValueThreshold ζ z := by
    rw [Matrix.singularValueThreshold_eq_of_svd hU hV hs (hz.trans D.toThin.eval_def) hζ]
    change P = D'.eval; rw [D'.eval_eq_sum_vecMulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [D', Matrix.nonnegVecShrinkage_apply, max_comm]; rfl
  have hnn : Matrix.nuclearNorm (Matrix.singularValueThreshold ζ z) = γ := by
    rw [Matrix.nuclearNorm_singularValueThreshold_eq_of_svd hU hV hs
      (hz.trans D.toThin.eval_def) hζ]
    simpa only [Matrix.FullSVD.toThin_s, Matrix.nonnegVecShrinkage_apply, max_comm] using hsum
  refine ⟨hP_eq, hP_eq ▸ Matrix.singularValueThreshold_mem_nuclearBall hnn,
    by open scoped Matrix.Norms.Frobenius in
       rw [hP_eq]; exact Matrix.isMinOn_frobenius_norm_nuclearBall_singularValueThreshold hζ hnn,
    fun c hc hcmin ↦ by
      open scoped Matrix.Norms.Frobenius in
      rw [hP_eq]; exact Matrix.eq_singularValueThreshold_of_isMinOn_frobenius_norm_nuclearBall
        hζ hnn hc hcmin⟩

end AppendixB

/-! ### 3. Appendix C: Empirical Inexact LMO Error Formula -/

section AppendixC

/-- Empirical error of an inexact LMO step `cNext` for `-Q` over `Matrix.nuclearBall γ`
(Appendix C, lines 2964–2968). -/
noncomputable def inexactLmoGap {q p : ℕ} (γ : ℝ) (Q cNext : Matrix (Fin q) (Fin p) ℝ) : ℝ :=
  Matrix.frobeniusBilin (Fin q) (Fin p) cNext (-Q) -
    sInf ((fun c ↦ Matrix.frobeniusBilin (Fin q) (Fin p) c (-Q)) '' Matrix.nuclearBall γ)

/-- Definitional unfolding of `inexactLmoGap`. -/
theorem inexactLmoGap_def {q p : ℕ} (γ : ℝ) (Q cNext : Matrix (Fin q) (Fin p) ℝ) :
    inexactLmoGap γ Q cNext = Matrix.frobeniusBilin (Fin q) (Fin p) cNext (-Q) -
      sInf ((fun c ↦ Matrix.frobeniusBilin (Fin q) (Fin p) c (-Q)) '' Matrix.nuclearBall γ) := rfl

/-- Exact spectral-norm evaluation of `inexactLmoGap`: for `0 ≤ γ`,
`inexactLmoGap γ Q cNext = ⟨cNext, -Q⟩_F + γ * ‖Q‖_op`. -/
theorem inexactLmoGap_eq_add_opNorm {q p : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (Q cNext : Matrix (Fin q) (Fin p) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    inexactLmoGap γ Q cNext = Matrix.frobeniusBilin (Fin q) (Fin p) cNext (-Q) + γ * ‖Q‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [inexactLmoGap_def]
  have hsInf : sInf ((fun c ↦ Matrix.frobeniusBilin (Fin q) (Fin p) c (-Q)) ''
      Matrix.nuclearBall γ) = -(γ * ‖Q‖) := by
    by_cases h0 : min q p = 0
    · have hQ0 : Q = 0 := by ext i j; have hlt : i.1 < q ∧ j.1 < p := ⟨i.2, j.2⟩; omega
      simp only [hQ0, neg_zero, map_zero, norm_zero, mul_zero]
      have himg : ((fun _ : Matrix (Fin q) (Fin p) ℝ ↦ (0 : ℝ)) '' Matrix.nuclearBall γ) =
          {(0 : ℝ)} := Set.Subset.antisymm (fun _ ⟨_, _, h⟩ ↦ h ▸ rfl)
        (Set.singleton_subset_iff.mpr ⟨0, Matrix.zero_mem_nuclearBall hγ, rfl⟩)
      rw [himg, csInf_singleton]
    · have hqp : 0 < min q p := Nat.pos_of_ne_zero h0
      obtain ⟨D, hD⟩ := Matrix.exists_fullSVD Q
      let i₀ : Fin (min q p) := ⟨0, hqp⟩
      obtain ⟨hmem, hmin⟩ := isMinOn_frobeniusBilin_neg_nuclearBall_of_fullSVD hqp hD hγ
      have hthin := hD.toOrderedThinSVD
      rcases (Matrix.CompactSVD.isCompactSVD_iff D.toThin Q).mp hthin.1 with ⟨hU, hV, hs, hQ⟩
      have hQ_norm : ‖Q‖ = D.s i₀ := Matrix.l2_opNorm_eq_of_svd_max hU hV hs
        (hQ.trans D.toThin.eval_def) (fun i ↦ hthin.2 (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
      have hval : Matrix.frobeniusBilin (Fin q) (Fin p) (γ • Matrix.vecMulVec
          (fun a ↦ D.U a (Fin.castLE (min_le_left q p) i₀))
          (fun b ↦ D.V b (Fin.castLE (min_le_right q p) i₀))) (-Q) = -(γ * ‖Q‖) := by
        rw [map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, hQ_norm]
        exact congrArg (-(γ * ·))
          (Matrix.frobeniusBilin_vecMulVec_of_svd hU hV (hQ.trans D.toThin.eval_def) i₀)
      exact IsLeast.csInf_eq ⟨⟨_, hmem, hval⟩, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ hval ▸ hmin hc⟩
  rw [hsInf]; ring

/-- For `0 ≤ γ` and `cNext ∈ Matrix.nuclearBall γ`, `0 ≤ inexactLmoGap γ Q cNext`. -/
theorem inexactLmoGap_nonneg {q p : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {Q cNext : Matrix (Fin q) (Fin p) ℝ} (hc : cNext ∈ Matrix.nuclearBall γ) :
    0 ≤ inexactLmoGap γ Q cNext := by
  open scoped Matrix.Norms.L2Operator in
  rw [inexactLmoGap_eq_add_opNorm hγ]
  have habs : |Matrix.frobeniusBilin (Fin q) (Fin p) cNext (-Q)| ≤ ‖Q‖ * γ := by
    rw [Matrix.frobeniusBilin_symm, Matrix.frobeniusBilin_eq_trace_transpose_mul,
      Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, abs_neg]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Q cNext).trans
      (mul_le_mul_of_nonneg_left (Matrix.mem_nuclearBall_iff.mp hc) (norm_nonneg Q))
  linarith [(abs_le.mp habs).1]

end AppendixC

/-! ### 4. Genuine Counterexamples to Appendix B Errata -/

section ErrataCounterexamples

/-- **Counterexample to Appendix B line 2855 (`‖c‖_* ≥ Tr(cᵀ c)`)**: for EVERY nonempty matrix
dimension `q ≥ 1, p ≥ 1`, `c = (2 : ℝ) • Matrix.single 0 0 1` satisfies
`nuclearNorm c = 2 < 4 = (cᵀ * c).trace`. -/
theorem not_nuclearNorm_ge_trace_transpose_mul_self (q p : ℕ) (hq : 0 < q) (hp : 0 < p) :
    let i₀ : Fin q := ⟨0, hq⟩; let j₀ : Fin p := ⟨0, hp⟩;
    let c : Matrix (Fin q) (Fin p) ℝ := (2 : ℝ) • Matrix.single i₀ j₀ 1;
    Matrix.nuclearNorm c = 2 ∧ (cᵀ * c).trace = 4 ∧ ¬ ((cᵀ * c).trace ≤ Matrix.nuclearNorm c) := by
  intro i₀ j₀ c
  let u : Fin q → ℝ := fun i ↦ if i₀ = i then 1 else 0
  let v : Fin p → ℝ := fun j ↦ if j₀ = j then 1 else 0
  have hc_eq : c = (2 : ℝ) • Matrix.vecMulVec u v := by
    ext i j; by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;>
      simp [c, u, v, Matrix.vecMulVec_apply, hi, hj]
  have hnn : Matrix.nuclearNorm c = 2 := by
    rw [hc_eq, Matrix.nuclearNorm_smul, abs_of_nonneg (by norm_num), Matrix.nuclearNorm_vecMulVec,
      norm_unit_vec_fin i₀, norm_unit_vec_fin j₀]; norm_num
  have htr : (cᵀ * c).trace = 4 := by
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, hc_eq, Matrix.frobeniusBilin_apply]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have h1 (i : Fin q) : ∑ j : Fin p, 2 * (u i * v j) * (2 * (u i * v j)) =
        (4 * (u i * u i)) * ∑ j : Fin p, v j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsq {r : ℕ} (k : Fin r) : ∑ l : Fin r, (if k = l then (1 : ℝ) else 0) *
        (if k = l then (1 : ℝ) else 0) = 1 := by
      have h := congrArg (· ^ 2) (norm_unit_vec_fin k)
      rw [EuclideanSpace.real_norm_sq_eq, one_pow] at h; simpa only [sq] using h
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_mul, ← Finset.mul_sum,
      hsq i₀, hsq j₀]; norm_num
  exact ⟨hnn, htr, by linarith⟩

/-- Concrete `Fin 2 × Fin 2` witness disproving Appendix B line 2855 (`‖c‖_* ≥ Tr(cᵀ c)`). -/
theorem not_nuclearNorm_ge_trace_transpose_mul_self_fin_two :
    let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 0];
    Matrix.nuclearNorm c = 2 ∧ (cᵀ * c).trace = 4 ∧ ¬ ((cᵀ * c).trace ≤ Matrix.nuclearNorm c) := by
  intro c
  have hnn : Matrix.nuclearNorm c = 2 := by
    rw [Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num
  have htr : (cᵀ * c).trace = 4 := by
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
    simp only [c, Fin.sum_univ_two, Matrix.diagonal_apply]; norm_num
  exact ⟨hnn, htr, by linarith⟩

/-- **Counterexample to the literal sign in Appendix B `lem:inLmoNuk` (line 2869)**: for
`z = diagonal ![3, 1]` with full SVD `D = ⟨1, ![3, 1], 1⟩` and `γ = 2 > 0`, `+2 • u₁ v₁ᵀ` lies
in `Matrix.nuclearBall 2` but does NOT minimize `c ↦ ⟨c, z⟩_F` over `Matrix.nuclearBall 2`. -/
theorem not_isMinOn_pos_smul_fullSVD_fin_two :
    let z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 : ℝ), 1];
    let D : Matrix.FullSVD 2 2 := ⟨1, ![(3 : ℝ), 1], 1⟩;
    let u₁ : Fin 2 → ℝ := fun a ↦ D.U a 0; let v₁ : Fin 2 → ℝ := fun b ↦ D.V b 0;
    D.IsFullSVD z ∧ (D.Uᵀ * D.U = 1 ∧ D.U * D.Uᵀ = 1) ∧
      (D.Vᵀ * D.V = 1 ∧ D.V * D.Vᵀ = 1) ∧ (2 : ℝ) • Matrix.vecMulVec u₁ v₁ ∈ Matrix.nuclearBall 2 ∧
      ¬ IsMinOn (fun c ↦ Matrix.frobeniusBilin (Fin 2) (Fin 2) c z) (Matrix.nuclearBall 2)
        ((2 : ℝ) • Matrix.vecMulVec u₁ v₁) := by
  intro z D u₁ v₁
  have hD : D.IsFullSVD z := ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
    fun i ↦ by fin_cases i <;> norm_num [D],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢, by
      rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [z, D, Matrix.FullSVD.sigmaMatrix_apply]⟩
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp
  have hZ_svd : z = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![(3 : ℝ), 1] *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp [z]
  have hmem : (2 : ℝ) • Matrix.vecMulVec u₁ v₁ ∈ Matrix.nuclearBall 2 :=
    Matrix.smul_vecMulVec_mem_nuclearBall (by norm_num)
      (norm_col_eq_one_of_orthogonal hD.1 0).le (norm_col_eq_one_of_orthogonal hD.2.1 0).le
  have hnot : ¬ IsMinOn (fun c ↦ Matrix.frobeniusBilin (Fin 2) (Fin 2) c z) (Matrix.nuclearBall 2)
      ((2 : ℝ) • Matrix.vecMulVec u₁ v₁) :=
    Matrix.not_isMinOn_frobeniusBilin_nuclearBall_pos_smul (i₀ := (0 : Fin 2)) (γ := 2)
      hI hI hZ_svd (by norm_num) (by norm_num)
  exact ⟨hD, ⟨by simp [D], by simp [D]⟩, ⟨by simp [D], by simp [D]⟩, hmem, hnot⟩

end ErrataCounterexamples

end Papers.arxiv_2311_11180

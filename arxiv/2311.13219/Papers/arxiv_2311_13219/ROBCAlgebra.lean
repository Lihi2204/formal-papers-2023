module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.Defs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Deterministic `s`-ROBC Scaling, Threshold Variational Bounds, and Sphere Covering Algebra

Deterministic linear-algebraic and combinatorial foundations for the `s`-robust outlier bound
condition (`s`-ROBC) on the symmetric bilinear cone `bilinearCone n`:

1. Unit-sphere Frobenius and trace-norm identities for `symOuter x y = x yᵀ + y xᵀ`, normalized
   `\ell_1` measurement representations, and homogeneous reduction of `HasROBC` from
   `bilinearCone n` to pairs of unit vectors.
2. Indicator-threshold variational inequalities transferring empirical quantile bounds on
   nonnegative sample vectors `ξ : Fin m → ℝ` to uniform lower bounds on `∑_{S^c} ξᵢ` and upper
   bounds on `∑_S ξᵢ` over all subsets `|S| ≤ s m`, together with the converse top-threshold subset
   selection for exact cardinality `|S| = k`.
3. Nuclear-norm Lipschitz perturbation `‖X / ‖X‖_F - X₀ / ‖X₀‖_F‖₁ ≤ 12 ε` on unit-sphere pairs
   and the deterministic `ε`-net covering transfer from finite net `s`-ROBC plus
   `HasUpperNuclearRIP` to global `HasROBC`.

## Main declarations

* **Unit-sphere outer-product algebra & scaling**:
  `Papers.arxiv_2311_13219.frobeniusNorm_symOuter_of_unit`,
  `Papers.arxiv_2311_13219.sqrt_two_le_frobeniusNorm_symOuter_of_unit`,
  `Papers.arxiv_2311_13219.frobeniusNorm_symOuter_le_two_of_unit`,
  `Papers.arxiv_2311_13219.div_frobeniusNorm_measureL1On_symOuter_of_unit`,
  `Papers.arxiv_2311_13219.div_frobeniusNorm_measureL1_symOuter_of_unit`,
  `Papers.arxiv_2311_13219.hasROBC_of_unit_sphere_mul`,
  `Papers.arxiv_2311_13219.hasROBC_of_unit_sphere`.
* **Threshold variational inequalities & subset selection**:
  `Papers.arxiv_2311_13219.sum_indicator_Iic_le_sum_compl_of_card_filter_le`,
  `Papers.arxiv_2311_13219.sum_le_sum_indicator_Ioi_of_card_filter_le`,
  `Papers.arxiv_2311_13219.sum_indicator_Iic_sub_Ioi_le_sum_compl_sub_of_card_filter_le`,
  `Papers.arxiv_2311_13219.sum_compl_sub_eq_sum_indicator_Iic_sub_Ioi_filter_gt`,
  `Papers.arxiv_2311_13219.exists_card_eq_sum_compl_sub_le_sum_indicator_Iic_sub_Ioi`.
* **Nuclear-norm perturbation & sphere-covering `s`-ROBC**:
  `Papers.arxiv_2311_13219.traceNorm_normalized_symOuter_sub_le`,
  `Papers.arxiv_2311_13219.hasROBC_of_sphere_cover_and_upperNuclearRIP`,
  `Papers.arxiv_2311_13219.hasROBC_of_euclidean_sphere_cover_and_upperNuclearRIP`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 3.2, Section 3.3, and Section 6.1 of
`arXiv:2311.13219v1`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Matrix Finset Set
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2311_13219

variable {n m : ℕ}

/-! ### 1. Private Euclidean Vector Helpers -/

private theorem p_vecNorm_nonneg (x : Fin n → ℝ) : 0 ≤ vecNorm x := by
  rw [vecNorm_def]; exact Real.sqrt_nonneg _

private theorem p_vecNorm_eq_zero_iff {x : Fin n → ℝ} : vecNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [vecNorm_def]⟩
  have hsq : dotProduct x x = 0 := by rw [← vecNorm_sq, h, sq, mul_zero]
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

private theorem p_vecNorm_pos_of_ne_zero {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < vecNorm x :=
  lt_of_le_of_ne (p_vecNorm_nonneg x) (Ne.symm (p_vecNorm_eq_zero_iff.not.mpr hx))

private theorem p_sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private theorem p_measureL1_eq_univ (a : Fin m → Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureL1 a X = measureL1On a Finset.univ X := by
  rw [measureL1_def, measureL1On_def]

private theorem p_vecNorm_eq_one_of_unit {x : Fin n → ℝ} (hx : dotProduct x x = 1) :
    vecNorm x = 1 := by
  rw [vecNorm_def, hx, Real.sqrt_one]

private theorem p_abs_dotProduct_le_vecNorm_mul (x y : Fin n → ℝ) :
    |dotProduct x y| ≤ vecNorm x * vecNorm y := by
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hinner : dotProduct x y = ⟪xE, yE⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [xE, yE, dotProduct, mul_comm]
  have hxE : ‖xE‖ = vecNorm x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (p_vecNorm_nonneg x)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, vecNorm_sq, dotProduct_self_eq_sum_sq]
    simp [xE, Real.norm_eq_abs, sq_abs]
  have hyE : ‖yE‖ = vecNorm y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (p_vecNorm_nonneg y)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, vecNorm_sq, dotProduct_self_eq_sum_sq]
    simp [yE, Real.norm_eq_abs, sq_abs]
  rw [hinner, ← hxE, ← hyE]
  exact abs_real_inner_le_norm xE yE

private theorem p_abs_dotProduct_le_one_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) : |dotProduct x y| ≤ 1 := by
  simpa [p_vecNorm_eq_one_of_unit hx, p_vecNorm_eq_one_of_unit hy] using
    p_abs_dotProduct_le_vecNorm_mul x y

/-! ### 2. Unit-Sphere Symmetric Outer-Product Identities and Homogeneous Scaling -/

/-- Right scalar-multiplication homogeneity of `symOuter`. -/
theorem symOuter_smul_right (c : ℝ) (x y : Fin n → ℝ) :
    symOuter x (c • y) = c • symOuter x y := by
  rw [symOuter_comm, symOuter_smul_left, symOuter_comm]

@[simp, grind =] theorem symOuter_zero_right (x : Fin n → ℝ) :
    symOuter x (0 : Fin n → ℝ) = 0 := by
  rw [symOuter_comm, symOuter_zero_left]

/-- Scalar homogeneity of the quadratic measurement operator `measureOp`. -/
theorem measureOp_smul (a : Fin m → Fin n → ℝ) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureOp a (c • X) = c • measureOp a X := by
  ext i; simp [measureOp_apply, Matrix.smul_mulVec, dotProduct_smul]

/-- Scalar homogeneity of the restricted `\ell_1` measurement norm `measureL1On`. -/
theorem measureL1On_smul (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    measureL1On a S (c • X) = |c| * measureL1On a S X := by
  simp only [measureL1On_def, measureOp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    ← Finset.mul_sum]

/-- Scalar homogeneity of the full `\ell_1` measurement norm `measureL1`. -/
theorem measureL1_smul (a : Fin m → Fin n → ℝ) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    measureL1 a (c • X) = |c| * measureL1 a X := by
  rw [p_measureL1_eq_univ, p_measureL1_eq_univ, measureL1On_smul]

@[simp, grind =] theorem measureL1On_zero (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) :
    measureL1On a S (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simpa using measureL1On_smul a S 0 (0 : Matrix (Fin n) (Fin n) ℝ)

@[simp, grind =] theorem measureL1_zero (a : Fin m → Fin n → ℝ) :
    measureL1 a (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [p_measureL1_eq_univ, measureL1On_zero]

/-- For unit vectors `x` and `y`, `‖x yᵀ + y xᵀ‖_F = √(2 (1 + ⟨x, y⟩²))`. -/
theorem frobeniusNorm_symOuter_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    frobeniusNorm (symOuter x y) = Real.sqrt (2 * (1 + (dotProduct x y) ^ 2)) := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_symOuter_sq_of_unit hx hy]
  congr 1; ring

/-- For unit vectors `x` and `y`, `√2 ≤ ‖x yᵀ + y xᵀ‖_F`. -/
theorem sqrt_two_le_frobeniusNorm_symOuter_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    Real.sqrt 2 ≤ frobeniusNorm (symOuter x y) := by
  rw [frobeniusNorm_symOuter_of_unit hx hy]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dotProduct x y)])

/-- For unit vectors `x` and `y`, `0 < ‖x yᵀ + y xᵀ‖_F`. -/
theorem frobeniusNorm_symOuter_pos_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    0 < frobeniusNorm (symOuter x y) :=
  (Real.sqrt_pos.mpr zero_lt_two).trans_le (sqrt_two_le_frobeniusNorm_symOuter_of_unit hx hy)

/-- For unit vectors `x` and `y`, `‖x yᵀ + y xᵀ‖_F ≤ 2`. -/
theorem frobeniusNorm_symOuter_le_two_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    frobeniusNorm (symOuter x y) ≤ 2 := by
  have hρ : (dotProduct x y) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (p_abs_dotProduct_le_one_of_unit hx hy) 2
  rw [frobeniusNorm_symOuter_of_unit hx hy]
  conv_rhs => rw [← p_sqrt_four]
  exact Real.sqrt_le_sqrt (by linarith)

/-- For unit vectors `x` and `y`, the nuclear norm of `x yᵀ + y xᵀ` satisfies
`‖x yᵀ + y xᵀ‖₁ ≤ 2 √(1 + ⟨x, y⟩²) ≤ 2 √2`. -/
theorem traceNorm_symOuter_le_of_unit {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    Matrix.traceNorm (symOuter x y) ≤ 2 * Real.sqrt (1 + (dotProduct x y) ^ 2) ∧
      Matrix.traceNorm (symOuter x y) ≤ 2 * Real.sqrt 2 := by
  have h1 : Matrix.traceNorm (symOuter x y) ≤ 2 * Real.sqrt (1 + (dotProduct x y) ^ 2) := by
    refine (traceNorm_symOuter_le x y).trans_eq ?_
    rw [frobeniusNorm_symOuter_of_unit hx hy, Real.sqrt_mul zero_le_two, ← mul_assoc,
      Real.mul_self_sqrt zero_le_two]
  refine ⟨h1, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (frobeniusNorm_symOuter_le_two_of_unit hx hy)
    (Real.sqrt_nonneg 2)
  exact (traceNorm_symOuter_le x y).trans (by linarith)

/-- Normalized restricted `\ell_1` measurement identity on unit vectors:
`‖\mathcal{A}_S(x yᵀ + y xᵀ)‖₁ / ‖x yᵀ + y xᵀ‖_F` equals
`√(2 / (1 + ⟨x, y⟩²)) ∑_{i ∈ S} |⟨aᵢ, x⟩ ⟨aᵢ, y⟩|`. -/
theorem div_frobeniusNorm_measureL1On_symOuter_of_unit (a : Fin m → Fin n → ℝ)
    (S : Finset (Fin m)) {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    measureL1On a S (symOuter x y) / frobeniusNorm (symOuter x y) =
      Real.sqrt (2 / (1 + (dotProduct x y) ^ 2)) *
        ∑ i ∈ S, |dotProduct (a i) x * dotProduct (a i) y| := by
  have hs_pos : 0 < 1 + (dotProduct x y) ^ 2 := by positivity
  have hsz : Real.sqrt (1 + (dotProduct x y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have h2z : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [measureL1On_symOuter, frobeniusNorm_symOuter_of_unit hx hy,
    Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two, mul_div_right_comm]
  congr 1
  calc (2 : ℝ) / (Real.sqrt 2 * Real.sqrt (1 + (dotProduct x y) ^ 2))
      = (Real.sqrt 2 * Real.sqrt 2) /
          (Real.sqrt 2 * Real.sqrt (1 + (dotProduct x y) ^ 2)) := by
          rw [Real.mul_self_sqrt zero_le_two]
    _ = Real.sqrt 2 / Real.sqrt (1 + (dotProduct x y) ^ 2) :=
          mul_div_mul_left _ _ h2z

/-- Normalized full `\ell_1` measurement identity on unit vectors:
`‖\mathcal{A}(x yᵀ + y xᵀ)‖₁ / ‖x yᵀ + y xᵀ‖_F = √(2 / (1 + ⟨x, y⟩²)) ∑ᵢ |⟨aᵢ, x⟩ ⟨aᵢ, y⟩|`. -/
theorem div_frobeniusNorm_measureL1_symOuter_of_unit (a : Fin m → Fin n → ℝ)
    {x y : Fin n → ℝ} (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    measureL1 a (symOuter x y) / frobeniusNorm (symOuter x y) =
      Real.sqrt (2 / (1 + (dotProduct x y) ^ 2)) *
        ∑ i : Fin m, |dotProduct (a i) x * dotProduct (a i) y| := by
  rw [p_measureL1_eq_univ]
  exact div_frobeniusNorm_measureL1On_symOuter_of_unit a Finset.univ hx hy

/-- Homogeneous reduction of `HasROBC` (multiplicative form) from the full symmetric bilinear cone
`bilinearCone n` to pairs of unit vectors. -/
theorem hasROBC_of_unit_sphere_mul {a : Fin m → Fin n → ℝ} {s c : ℝ}
    (hunit : ∀ x y : Fin n → ℝ, dotProduct x x = 1 → dotProduct y y = 1 →
      ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
        c * frobeniusNorm (symOuter x y) ≤
          (1 / (m : ℝ)) *
            (measureL1On a Sᶜ (symOuter x y) - measureL1On a S (symOuter x y))) :
    HasROBC a s c := by
  rw [hasROBC_def, hasROBCOn_def]
  intro X hX S hS
  rcases mem_bilinearCone_iff.mp hX with ⟨x, y, rfl⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hnx : 0 < vecNorm x := p_vecNorm_pos_of_ne_zero hx0
  have hny : 0 < vecNorm y := p_vecNorm_pos_of_ne_zero hy0
  set u : Fin n → ℝ := (vecNorm x)⁻¹ • x
  set v : Fin n → ℝ := (vecNorm y)⁻¹ • y
  have hu : dotProduct u u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← vecNorm_sq]
    field_simp [hnx.ne']
  have hv : dotProduct v v = 1 := by
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← vecNorm_sq]
    field_simp [hny.ne']
  have hscale : symOuter x y = (vecNorm x * vecNorm y) • symOuter u v := by
    have hx_eq : x = vecNorm x • u := by simp [u, smul_smul, hnx.ne']
    have hy_eq : y = vecNorm y • v := by simp [v, smul_smul, hny.ne']
    conv_lhs => rw [hx_eq, hy_eq]
    rw [symOuter_smul_left, symOuter_smul_right, smul_smul]
  have hpos : 0 ≤ vecNorm x * vecNorm y := mul_nonneg hnx.le hny.le
  rw [hscale, frobeniusNorm_smul, measureL1On_smul, measureL1On_smul, abs_of_nonneg hpos]
  have hmul := mul_le_mul_of_nonneg_left (hunit u v hu hv S hS) hpos
  linarith [show (vecNorm x * vecNorm y) * ((1 / (m : ℝ)) *
        (measureL1On a Sᶜ (symOuter u v) - measureL1On a S (symOuter u v))) =
      (1 / (m : ℝ)) * ((vecNorm x * vecNorm y) * measureL1On a Sᶜ (symOuter u v) -
        (vecNorm x * vecNorm y) * measureL1On a S (symOuter u v)) by ring,
    show (vecNorm x * vecNorm y) * (c * frobeniusNorm (symOuter u v)) =
      c * ((vecNorm x * vecNorm y) * frobeniusNorm (symOuter u v)) by ring]

/-- Homogeneous reduction of `HasROBC` (Frobenius-normalized ratio form) from `bilinearCone n`
to pairs of unit vectors. -/
theorem hasROBC_of_unit_sphere {a : Fin m → Fin n → ℝ} {s c : ℝ}
    (hunit : ∀ x y : Fin n → ℝ, dotProduct x x = 1 → dotProduct y y = 1 →
      ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
        c ≤ (1 / (m : ℝ)) *
          (measureL1On a Sᶜ (symOuter x y) - measureL1On a S (symOuter x y)) /
            frobeniusNorm (symOuter x y)) :
    HasROBC a s c := by
  refine hasROBC_of_unit_sphere_mul fun x y hx hy S hS ↦ ?_
  have hf : 0 < frobeniusNorm (symOuter x y) := frobeniusNorm_symOuter_pos_of_unit hx hy
  exact (le_div_iff₀ hf).mp (hunit x y hx hy S hS)

/-! ### 3. Threshold Variational Inequalities and Converse Subset Selection -/

/-- Lower threshold transfer: if `ξ : Fin m → ℝ` is nonnegative and at most `(1 - s) m` indices
satisfy `ξ i ≤ t`, then for every subset `S` with `|S| ≤ s m`,
`∑ᵢ ξᵢ 1_{(-∞, t]}(ξᵢ) ≤ ∑_{i ∈ S^c} ξᵢ`. -/
theorem sum_indicator_Iic_le_sum_compl_of_card_filter_le {ξ : Fin m → ℝ}
    (hξ : ∀ i : Fin m, 0 ≤ ξ i) {t s : ℝ}
    (hcard : ((Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t).card : ℝ) ≤ (1 - s) * (m : ℝ))
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) :
    ∑ i : Fin m, (Set.Iic t).indicator id (ξ i) ≤ ∑ i ∈ Sᶜ, ξ i := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t
  have hind : ∑ i : Fin m, (Set.Iic t).indicator id (ξ i) = ∑ i ∈ A, ξ i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ξ i ≤ t <;> simp [Set.indicator, hi]
  rw [hind]
  by_cases ht : 0 ≤ t
  · have hA_le_Sc : A.card ≤ Sᶜ.card := by
      have hcompl_card : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
        exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin m)
      exact Nat.cast_le.mp (by linarith : (A.card : ℝ) ≤ (Sᶜ.card : ℝ))
    have hsplit_A : ∑ i ∈ A, ξ i = ∑ i ∈ A ∩ Sᶜ, ξ i + ∑ i ∈ A \ Sᶜ, ξ i := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter A Sᶜ),
        Finset.sdiff_union_inter]
    have hsplit_Sc : ∑ i ∈ Sᶜ, ξ i = ∑ i ∈ A ∩ Sᶜ, ξ i + ∑ i ∈ Sᶜ \ A, ξ i := by
      rw [Finset.inter_comm, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Sᶜ A),
        Finset.sdiff_union_inter]
    have hcard_diff : (A \ Sᶜ).card ≤ (Sᶜ \ A).card := by
      have c1 := Finset.card_inter_add_card_sdiff A Sᶜ
      have c2 := Finset.card_inter_add_card_sdiff Sᶜ A
      rw [Finset.inter_comm] at c2; omega
    have hle1 : ∑ i ∈ A \ Sᶜ, ξ i ≤ ((A \ Sᶜ).card : ℝ) * t := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (A \ Sᶜ) ξ t fun i hi ↦
        (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2
    have hle2 : ((Sᶜ \ A).card : ℝ) * t ≤ ∑ i ∈ Sᶜ \ A, ξ i := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (Sᶜ \ A) ξ t fun i hi ↦ by
        have hnot : ¬ ξ i ≤ t := by
          simpa [A] using (Finset.mem_sdiff.mp hi).2
        linarith
    have hle_mid : ((A \ Sᶜ).card : ℝ) * t ≤ ((Sᶜ \ A).card : ℝ) * t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) ht
    linarith
  · have hA_empty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hle := (Finset.mem_filter.mp hi).2
      have ht' : t < 0 := not_le.mp ht
      linarith [hξ i]
    rw [hA_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ ↦ hξ i

/-- Lower threshold transfer written with `Set.Icc 0 t`: for nonnegative `ξ`, `(Set.Icc 0 t)`
agrees pointwise with `(Set.Iic t)` on `ξ i`. -/
theorem sum_indicator_Icc_le_sum_compl_of_card_filter_le {ξ : Fin m → ℝ}
    (hξ : ∀ i : Fin m, 0 ≤ ξ i) {t s : ℝ}
    (hcard : ((Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t).card : ℝ) ≤ (1 - s) * (m : ℝ))
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) :
    ∑ i : Fin m, (Set.Icc 0 t).indicator id (ξ i) ≤ ∑ i ∈ Sᶜ, ξ i := by
  have heq : (∑ i : Fin m, (Set.Icc 0 t).indicator id (ξ i)) =
      ∑ i : Fin m, (Set.Iic t).indicator id (ξ i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [Set.indicator, Set.mem_Icc, Set.mem_Iic, hξ i]
  rw [heq]
  exact sum_indicator_Iic_le_sum_compl_of_card_filter_le hξ hcard hS

/-- Upper threshold transfer: if `ξ : Fin m → ℝ` is nonnegative and at most `(1 - s) m` indices
satisfy `ξ i ≤ t`, then for every subset `S` with `|S| ≤ s m`,
`∑_{i ∈ S} ξᵢ ≤ ∑ᵢ ξᵢ 1_{(t, ∞)}(ξᵢ)`. -/
theorem sum_le_sum_indicator_Ioi_of_card_filter_le {ξ : Fin m → ℝ}
    (hξ : ∀ i : Fin m, 0 ≤ ξ i) {t s : ℝ}
    (hcard : ((Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t).card : ℝ) ≤ (1 - s) * (m : ℝ))
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) :
    ∑ i ∈ S, ξ i ≤ ∑ i : Fin m, (Set.Ioi t).indicator id (ξ i) := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ t < ξ i
  have hB_compl : B = Aᶜ := by ext i; simp [A, B]
  have hind : ∑ i : Fin m, (Set.Ioi t).indicator id (ξ i) = ∑ i ∈ B, ξ i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : t < ξ i <;> simp [Set.indicator, hi]
  rw [hind]
  by_cases ht : 0 ≤ t
  · have hS_le_B : S.card ≤ B.card := by
      have hAB : (A.card : ℝ) + (B.card : ℝ) = (m : ℝ) := by
        rw [hB_compl]
        exact_mod_cast (Finset.card_add_card_compl A).trans (Fintype.card_fin m)
      exact Nat.cast_le.mp (by linarith : (S.card : ℝ) ≤ (B.card : ℝ))
    have hsplit_S : ∑ i ∈ S, ξ i = ∑ i ∈ S ∩ B, ξ i + ∑ i ∈ S \ B, ξ i := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S B),
        Finset.sdiff_union_inter]
    have hsplit_B : ∑ i ∈ B, ξ i = ∑ i ∈ S ∩ B, ξ i + ∑ i ∈ B \ S, ξ i := by
      rw [Finset.inter_comm, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B S),
        Finset.sdiff_union_inter]
    have hcard_diff : (S \ B).card ≤ (B \ S).card := by
      have c1 := Finset.card_inter_add_card_sdiff S B
      have c2 := Finset.card_inter_add_card_sdiff B S
      rw [Finset.inter_comm] at c2; omega
    have hle1 : ∑ i ∈ S \ B, ξ i ≤ ((S \ B).card : ℝ) * t := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (S \ B) ξ t fun i hi ↦ by
        have hnot : ¬ t < ξ i := by
          simpa [B] using (Finset.mem_sdiff.mp hi).2
        linarith
    have hle2 : ((B \ S).card : ℝ) * t ≤ ∑ i ∈ B \ S, ξ i := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (B \ S) ξ t fun i hi ↦
        (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2.le
    have hle_mid : ((S \ B).card : ℝ) * t ≤ ((B \ S).card : ℝ) * t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) ht
    linarith
  · have ht' : t < 0 := not_le.mp ht
    have hB_univ : B = Finset.univ := by
      ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      linarith [hξ i]
    rw [hB_univ]
    exact Finset.sum_le_univ_sum_of_nonneg hξ

/-- Upper threshold transfer with closed upper ray `Set.Ici t`. -/
theorem sum_le_sum_indicator_Ici_of_card_filter_le {ξ : Fin m → ℝ}
    (hξ : ∀ i : Fin m, 0 ≤ ξ i) {t s : ℝ}
    (hcard : ((Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t).card : ℝ) ≤ (1 - s) * (m : ℝ))
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) :
    ∑ i ∈ S, ξ i ≤ ∑ i : Fin m, (Set.Ici t).indicator id (ξ i) := by
  refine (sum_le_sum_indicator_Ioi_of_card_filter_le hξ hcard hS).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Set.indicator_le_indicator_of_subset Set.Ioi_subset_Ici_self (fun _ ↦ hξ i) (ξ i)

/-- Combined two-sided threshold transfer: if `ξ ≥ 0` and at most `(1 - s) m` entries satisfy
`ξ i ≤ t`, then `(∑ᵢ 1_{(-∞, t]} ξᵢ) - (∑ᵢ 1_{(t, ∞)} ξᵢ) ≤ ∑_{S^c} ξᵢ - ∑_S ξᵢ` for every subset
`S` with `|S| ≤ s m`. -/
theorem sum_indicator_Iic_sub_Ioi_le_sum_compl_sub_of_card_filter_le {ξ : Fin m → ℝ}
    (hξ : ∀ i : Fin m, 0 ≤ ξ i) {t s : ℝ}
    (hcard : ((Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t).card : ℝ) ≤ (1 - s) * (m : ℝ))
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) :
    (∑ i : Fin m, (Set.Iic t).indicator id (ξ i)) -
        (∑ i : Fin m, (Set.Ioi t).indicator id (ξ i)) ≤
      (∑ i ∈ Sᶜ, ξ i) - ∑ i ∈ S, ξ i := by
  linarith [sum_indicator_Iic_le_sum_compl_of_card_filter_le hξ hcard hS,
    sum_le_sum_indicator_Ioi_of_card_filter_le hξ hcard hS]

/-- Exact equality for the upper-tail threshold set `B = {i | t < ξ i}`:
`(∑_{B^c} ξᵢ) - (∑_B ξᵢ) = (∑ᵢ 1_{(-∞, t]} ξᵢ) - (∑ᵢ 1_{(t, ∞)} ξᵢ)`. -/
theorem sum_compl_sub_eq_sum_indicator_Iic_sub_Ioi_filter_gt (ξ : Fin m → ℝ) (t : ℝ) :
    let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ t < ξ i
    (∑ i ∈ Bᶜ, ξ i) - (∑ i ∈ B, ξ i) =
      (∑ i : Fin m, (Set.Iic t).indicator id (ξ i)) -
        ∑ i : Fin m, (Set.Ioi t).indicator id (ξ i) := by
  intro B
  have hB : ∑ i ∈ B, ξ i = ∑ i : Fin m, (Set.Ioi t).indicator id (ξ i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : t < ξ i <;> simp [Set.indicator, hi]
  have hBc : ∑ i ∈ Bᶜ, ξ i = ∑ i : Fin m, (Set.Iic t).indicator id (ξ i) := by
    have hBc_eq : Bᶜ = Finset.univ.filter fun i : Fin m ↦ ξ i ≤ t := by
      ext i; simp [B]
    rw [hBc_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ξ i ≤ t <;> simp [Set.indicator, hi]
  rw [hB, hBc]

/-- Converse subset selection of exact cardinality `k`: for nonnegative `ξ : Fin m → ℝ`, if
`B = {i | t < ξ i}` satisfies `B.card ≤ k` and `k ≤ m`, then there exists `S ⊇ B` with `S.card = k`
such that `(∑_{S^c} ξᵢ) - (∑_S ξᵢ) ≤ (∑ᵢ 1_{(-∞, t]} ξᵢ) - (∑ᵢ 1_{(t, ∞)} ξᵢ)`. -/
theorem exists_card_eq_sum_compl_sub_le_sum_indicator_Iic_sub_Ioi {ξ : Fin m → ℝ}
    (hξ : ∀ i : Fin m, 0 ≤ ξ i) (t : ℝ) {k : ℕ}
    (hBk : (Finset.univ.filter fun i : Fin m ↦ t < ξ i).card ≤ k) (hkm : k ≤ m) :
    ∃ S : Finset (Fin m),
      (Finset.univ.filter fun i : Fin m ↦ t < ξ i) ⊆ S ∧
      S.card = k ∧
      (∑ i ∈ Sᶜ, ξ i) - (∑ i ∈ S, ξ i) ≤
        (∑ i : Fin m, (Set.Iic t).indicator id (ξ i)) -
          ∑ i : Fin m, (Set.Ioi t).indicator id (ξ i) := by
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ t < ξ i
  have hkm' : k ≤ Fintype.card (Fin m) := by simpa using hkm
  obtain ⟨S, hBS, hScard⟩ := Finset.exists_superset_card_eq hBk hkm'
  refine ⟨S, hBS, hScard, ?_⟩
  have hSc_le : ∑ i ∈ Sᶜ, ξ i ≤ ∑ i ∈ Bᶜ, ξ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.mpr hBS) fun i _ _ ↦ hξ i
  have hB_le : ∑ i ∈ B, ξ i ≤ ∑ i ∈ S, ξ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hBS fun i _ _ ↦ hξ i
  linarith [sum_compl_sub_eq_sum_indicator_Iic_sub_Ioi_filter_gt ξ t]

/-! ### 4. Nuclear-Norm Perturbation on the Unit Sphere and Covering `s`-ROBC -/

private theorem p_symOuter_sub_eq_four_vecOuter (x y x₀ y₀ : Fin n → ℝ) :
    symOuter x y - symOuter x₀ y₀ =
      vecOuter (x - x₀) y + vecOuter (y - y₀) x +
        vecOuter x₀ (y - y₀) + vecOuter y₀ (x - x₀) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, symOuter_apply, vecOuter_apply, Pi.sub_apply]
  ring

private theorem p_rank_symOuter_sub_le_four (x y x₀ y₀ : Fin n → ℝ) :
    (symOuter x y - symOuter x₀ y₀).rank ≤ 4 := by
  rw [sub_eq_add_neg]
  exact (Matrix.rank_add_le _ _).trans <| by
    rw [Matrix.rank_neg]
    exact Nat.add_le_add (rank_symOuter_le_two x y) (rank_symOuter_le_two x₀ y₀)

/-- Nuclear-norm Lipschitz perturbation of Frobenius-normalized symmetric outer products on the
unit sphere: if `x, y, x₀, y₀` are unit vectors with `‖x - x₀‖₂ ≤ ε` and `‖y - y₀‖₂ ≤ ε`, then
`‖X / ‖X‖_F - X₀ / ‖X₀‖_F‖₁ ≤ 12 ε` for `X = symOuter x y` and `X₀ = symOuter x₀ y₀`. -/
theorem traceNorm_normalized_symOuter_sub_le {x y x₀ y₀ : Fin n → ℝ} {ε : ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1)
    (hx₀ : dotProduct x₀ x₀ = 1) (hy₀ : dotProduct y₀ y₀ = 1)
    (hxx₀ : vecNorm (x - x₀) ≤ ε) (hyy₀ : vecNorm (y - y₀) ≤ ε) :
    Matrix.traceNorm
        ((frobeniusNorm (symOuter x y))⁻¹ • symOuter x y -
          (frobeniusNorm (symOuter x₀ y₀))⁻¹ • symOuter x₀ y₀) ≤ 12 * ε := by
  have hε : 0 ≤ ε := (p_vecNorm_nonneg (x - x₀)).trans hxx₀
  set X := symOuter x y
  set X₀ := symOuter x₀ y₀
  set ρ := dotProduct x y
  set ρ₀ := dotProduct x₀ y₀
  set s := Real.sqrt (1 + ρ ^ 2)
  set s₀ := Real.sqrt (1 + ρ₀ ^ 2)
  have hs_ge : 1 ≤ s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
  have hs₀_ge : 1 ≤ s₀ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ₀])
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans_le hs₀_ge
  have hρ_diff : |ρ - ρ₀| ≤ 2 * ε := by
    have hid : ρ - ρ₀ = dotProduct (x - x₀) y + dotProduct x₀ (y - y₀) := by
      simp only [ρ, ρ₀, sub_dotProduct, dotProduct_sub]; ring
    have h1 : |dotProduct (x - x₀) y| ≤ ε := by
      calc |dotProduct (x - x₀) y| ≤ vecNorm (x - x₀) * vecNorm y :=
            p_abs_dotProduct_le_vecNorm_mul (x - x₀) y
        _ = vecNorm (x - x₀) := by rw [p_vecNorm_eq_one_of_unit hy, mul_one]
        _ ≤ ε := hxx₀
    have h2 : |dotProduct x₀ (y - y₀)| ≤ ε := by
      calc |dotProduct x₀ (y - y₀)| ≤ vecNorm x₀ * vecNorm (y - y₀) :=
            p_abs_dotProduct_le_vecNorm_mul x₀ (y - y₀)
        _ = vecNorm (y - y₀) := by rw [p_vecNorm_eq_one_of_unit hx₀, one_mul]
        _ ≤ ε := hyy₀
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)
  have hρ_sq_diff : |ρ₀ ^ 2 - ρ ^ 2| ≤ 4 * ε := by
    have hsum : |ρ₀ + ρ| ≤ 2 :=
      (abs_add_le ρ₀ ρ).trans
        (by linarith [p_abs_dotProduct_le_one_of_unit hx hy,
          p_abs_dotProduct_le_one_of_unit hx₀ hy₀])
    calc |ρ₀ ^ 2 - ρ ^ 2| = |(ρ₀ - ρ) * (ρ₀ + ρ)| := by congr 1; ring
      _ = |ρ - ρ₀| * |ρ₀ + ρ| := by rw [abs_mul, abs_sub_comm]
      _ ≤ (2 * ε) * 2 := mul_le_mul hρ_diff hsum (abs_nonneg _) (by positivity)
      _ = 4 * ε := by ring
  have hfrob_sub : frobeniusNorm (X - X₀) ≤ 4 * ε := by
    rw [p_symOuter_sub_eq_four_vecOuter]
    have hA : frobeniusNorm (vecOuter (x - x₀) y) ≤ ε := by
      rw [frobeniusNorm_vecOuter, p_vecNorm_eq_one_of_unit hy, mul_one]; exact hxx₀
    have hB : frobeniusNorm (vecOuter (y - y₀) x) ≤ ε := by
      rw [frobeniusNorm_vecOuter, p_vecNorm_eq_one_of_unit hx, mul_one]; exact hyy₀
    have hC : frobeniusNorm (vecOuter x₀ (y - y₀)) ≤ ε := by
      rw [frobeniusNorm_vecOuter, p_vecNorm_eq_one_of_unit hx₀, one_mul]; exact hyy₀
    have hD : frobeniusNorm (vecOuter y₀ (x - x₀)) ≤ ε := by
      rw [frobeniusNorm_vecOuter, p_vecNorm_eq_one_of_unit hy₀, one_mul]; exact hxx₀
    have ht1 := frobeniusNorm_add_le (vecOuter (x - x₀) y + vecOuter (y - y₀) x +
      vecOuter x₀ (y - y₀)) (vecOuter y₀ (x - x₀))
    have ht2 := frobeniusNorm_add_le (vecOuter (x - x₀) y + vecOuter (y - y₀) x)
      (vecOuter x₀ (y - y₀))
    have ht3 := frobeniusNorm_add_le (vecOuter (x - x₀) y) (vecOuter (y - y₀) x)
    linarith
  have htr_sub : Matrix.traceNorm (X - X₀) ≤ 8 * ε := by
    have hsymm : (X - X₀).IsSymm := by
      rw [Matrix.IsSymm, transpose_sub, (isSymm_symOuter x y).eq, (isSymm_symOuter x₀ y₀).eq]
    have hrk :=
      traceNorm_le_sqrt_rank_mul_frobeniusNorm hsymm (p_rank_symOuter_sub_le_four x y x₀ y₀)
    rw [Nat.cast_ofNat, p_sqrt_four] at hrk
    exact hrk.trans (by linarith)
  have hfX : frobeniusNorm X = Real.sqrt 2 * s := by
    rw [frobeniusNorm_symOuter_of_unit hx hy, Real.sqrt_mul zero_le_two]
  have hfX₀ : frobeniusNorm X₀ = Real.sqrt 2 * s₀ := by
    rw [frobeniusNorm_symOuter_of_unit hx₀ hy₀, Real.sqrt_mul zero_le_two]
  have hdecomp :
      (frobeniusNorm X)⁻¹ • X - (frobeniusNorm X₀)⁻¹ • X₀ =
        (frobeniusNorm X)⁻¹ • (X - X₀) +
          ((frobeniusNorm X)⁻¹ - (frobeniusNorm X₀)⁻¹) • X₀ := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hterm1 : |(frobeniusNorm X)⁻¹| * Matrix.traceNorm (X - X₀) ≤ 8 * ε := by
    have hfX_ge_one : 1 ≤ frobeniusNorm X := by
      have hsq2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
      rw [hfX]; nlinarith
    have hinv_le : |(frobeniusNorm X)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hfX_ge_one))]
      exact inv_le_one_of_one_le₀ hfX_ge_one
    calc |(frobeniusNorm X)⁻¹| * Matrix.traceNorm (X - X₀)
        ≤ 1 * Matrix.traceNorm (X - X₀) :=
          mul_le_mul_of_nonneg_right hinv_le (Matrix.traceNorm_nonneg _)
      _ ≤ 8 * ε := by linarith
  have hterm2 : |(frobeniusNorm X)⁻¹ - (frobeniusNorm X₀)⁻¹| * Matrix.traceNorm X₀ ≤ 4 * ε := by
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hinv_diff :
        |(frobeniusNorm X)⁻¹ - (frobeniusNorm X₀)⁻¹| =
          |s₀ - s| / (Real.sqrt 2 * s * s₀) := by
      rw [hfX, hfX₀]
      have h1 : (Real.sqrt 2 * s)⁻¹ - (Real.sqrt 2 * s₀)⁻¹ =
          (s₀ - s) / (Real.sqrt 2 * s * s₀) := by
        field_simp [h2pos.ne', hs_pos.ne', hs₀_pos.ne']
      rw [h1, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2 * s * s₀)]
    have htrX₀ : Matrix.traceNorm X₀ ≤ 2 * s₀ :=
      (traceNorm_symOuter_le_of_unit hx₀ hy₀).1
    have hs_rat : |s₀ - s| * (s₀ + s) = |ρ₀ ^ 2 - ρ ^ 2| := by
      have hsq_eq : (s₀ - s) * (s₀ + s) = ρ₀ ^ 2 - ρ ^ 2 := by
        have hs2 : s ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
        have hs₀2 : s₀ ^ 2 = 1 + ρ₀ ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      calc |s₀ - s| * (s₀ + s)
          = |(s₀ - s) * (s₀ + s)| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < s₀ + s)]
        _ = |ρ₀ ^ 2 - ρ ^ 2| := by rw [hsq_eq]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [← p_sqrt_four]; exact Real.sqrt_le_sqrt (by norm_num)
    have hden_ge : 2 ≤ s * (s₀ + s) := by nlinarith
    calc |(frobeniusNorm X)⁻¹ - (frobeniusNorm X₀)⁻¹| * Matrix.traceNorm X₀
        ≤ (|s₀ - s| / (Real.sqrt 2 * s * s₀)) * (2 * s₀) := by
          rw [hinv_diff]
          exact mul_le_mul_of_nonneg_left htrX₀ (by positivity)
      _ = (Real.sqrt 2 / (s * (s₀ + s))) * (|s₀ - s| * (s₀ + s)) := by
          have hsum_ne : s₀ + s ≠ 0 := (by positivity : 0 < s₀ + s).ne'
          rw [← Real.sq_sqrt zero_le_two]
          field_simp [h2pos.ne', hs_pos.ne', hs₀_pos.ne', hsum_ne]
          rw [Real.sqrt_sq h2pos.le]
      _ ≤ 1 * (4 * ε) := by
          rw [hs_rat]
          refine mul_le_mul ?_ hρ_sq_diff (abs_nonneg _) zero_le_one
          rw [div_le_one (by positivity)]
          linarith
      _ = 4 * ε := one_mul _
  linarith

/-- **Deterministic sphere-covering transfer for `s`-ROBC**: if `N_net : Finset (Fin n → ℝ)` is an
`ε`-net of the Euclidean unit sphere, `HasUpperNuclearRIP a (1 + δ)` holds (`0 ≤ δ`), and every
pair `(x₀, y₀) ∈ N_net × N_net` satisfies `s`-ROBC with constant `c_net`, then `a` satisfies global
`HasROBC a s (c_net - 12 * (1 + δ) * ε)` on the entire symmetric bilinear cone `bilinearCone n`. -/
theorem hasROBC_of_sphere_cover_and_upperNuclearRIP {a : Fin m → Fin n → ℝ}
    {N_net : Finset (Fin n → ℝ)} {ε δ s c_net : ℝ}
    (hcover : ∀ u : Fin n → ℝ, dotProduct u u = 1 →
      ∃ u₀ ∈ N_net, dotProduct u₀ u₀ = 1 ∧ vecNorm (u - u₀) ≤ ε)
    (hδ : 0 ≤ δ) (hrip : HasUpperNuclearRIP a (1 + δ))
    (hnet : ∀ x₀ ∈ N_net, ∀ y₀ ∈ N_net,
      dotProduct x₀ x₀ = 1 → dotProduct y₀ y₀ = 1 →
        ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          c_net * frobeniusNorm (symOuter x₀ y₀) ≤
            (1 / (m : ℝ)) *
              (measureL1On a Sᶜ (symOuter x₀ y₀) - measureL1On a S (symOuter x₀ y₀))) :
    HasROBC a s (c_net - 12 * (1 + δ) * ε) := by
  refine hasROBC_of_unit_sphere fun x y hx hy S hS ↦ ?_
  obtain ⟨x₀, hx₀_mem, hx₀_unit, hxx₀⟩ := hcover x hx
  obtain ⟨y₀, hy₀_mem, hy₀_unit, hyy₀⟩ := hcover y hy
  set U : Matrix (Fin n) (Fin n) ℝ := (frobeniusNorm (symOuter x y))⁻¹ • symOuter x y
  set U₀ : Matrix (Fin n) (Fin n) ℝ := (frobeniusNorm (symOuter x₀ y₀))⁻¹ • symOuter x₀ y₀
  have hf : 0 < frobeniusNorm (symOuter x y) := frobeniusNorm_symOuter_pos_of_unit hx hy
  have hf₀ : 0 < frobeniusNorm (symOuter x₀ y₀) :=
    frobeniusNorm_symOuter_pos_of_unit hx₀_unit hy₀_unit
  have hnet_U₀ : c_net ≤ (1 / (m : ℝ)) * (measureL1On a Sᶜ U₀ - measureL1On a S U₀) := by
    have h0 := (le_div_iff₀ hf₀).mpr (hnet x₀ hx₀_mem y₀ hy₀_mem hx₀_unit hy₀_unit S hS)
    have hSc : measureL1On a Sᶜ U₀ =
        (frobeniusNorm (symOuter x₀ y₀))⁻¹ * measureL1On a Sᶜ (symOuter x₀ y₀) := by
      rw [measureL1On_smul, abs_of_pos (inv_pos.mpr hf₀)]
    have hS_eq : measureL1On a S U₀ =
        (frobeniusNorm (symOuter x₀ y₀))⁻¹ * measureL1On a S (symOuter x₀ y₀) := by
      rw [measureL1On_smul, abs_of_pos (inv_pos.mpr hf₀)]
    rw [hSc, hS_eq]
    linarith [show (1 / (m : ℝ)) *
          ((frobeniusNorm (symOuter x₀ y₀))⁻¹ * measureL1On a Sᶜ (symOuter x₀ y₀) -
            (frobeniusNorm (symOuter x₀ y₀))⁻¹ * measureL1On a S (symOuter x₀ y₀)) =
        (1 / (m : ℝ)) *
          (measureL1On a Sᶜ (symOuter x₀ y₀) - measureL1On a S (symOuter x₀ y₀)) /
            frobeniusNorm (symOuter x₀ y₀) by ring]
  have htri : measureL1On a Sᶜ U₀ - measureL1On a S U₀ - measureL1 a (U - U₀) ≤
      measureL1On a Sᶜ U - measureL1On a S U := by
    have hSc : measureL1On a Sᶜ U₀ ≤ measureL1On a Sᶜ U + measureL1On a Sᶜ (U - U₀) := by
      have h : U₀ = U - (U - U₀) := by abel
      conv_lhs => rw [h]
      exact measureL1On_sub_le a Sᶜ U (U - U₀)
    have hS1 : measureL1On a S U ≤ measureL1On a S U₀ + measureL1On a S (U - U₀) := by
      have h : U = U₀ + (U - U₀) := by abel
      conv_lhs => rw [h]
      exact measureL1On_add_le a S U₀ (U - U₀)
    linarith [measureL1On_add_compl a S (U - U₀)]
  have hsymm_diff : (U - U₀).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_smul,
      (isSymm_symOuter x y).eq, (isSymm_symOuter x₀ y₀).eq]
  have hrip_diff : (1 / (m : ℝ)) * measureL1 a (U - U₀) ≤ 12 * (1 + δ) * ε := by
    have h1 := (hasUpperNuclearRIP_iff.mp hrip) (U - U₀) hsymm_diff
    have h2 := traceNorm_normalized_symOuter_sub_le hx hy hx₀_unit hy₀_unit hxx₀ hyy₀
    have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + δ)
    linarith
  have hm_nn : 0 ≤ 1 / (m : ℝ) := by positivity
  have hmul_tri := mul_le_mul_of_nonneg_left htri hm_nn
  have hU_ge : c_net - 12 * (1 + δ) * ε ≤
      (1 / (m : ℝ)) * (measureL1On a Sᶜ U - measureL1On a S U) := by
    linarith [show (1 / (m : ℝ)) *
          (measureL1On a Sᶜ U₀ - measureL1On a S U₀ - measureL1 a (U - U₀)) =
        (1 / (m : ℝ)) * (measureL1On a Sᶜ U₀ - measureL1On a S U₀) -
          (1 / (m : ℝ)) * measureL1 a (U - U₀) by ring]
  have hU_rw : (1 / (m : ℝ)) * (measureL1On a Sᶜ U - measureL1On a S U) =
      (1 / (m : ℝ)) *
        (measureL1On a Sᶜ (symOuter x y) - measureL1On a S (symOuter x y)) /
          frobeniusNorm (symOuter x y) := by
    have hSc : measureL1On a Sᶜ U =
        (frobeniusNorm (symOuter x y))⁻¹ * measureL1On a Sᶜ (symOuter x y) := by
      rw [measureL1On_smul, abs_of_pos (inv_pos.mpr hf)]
    have hS_eq : measureL1On a S U =
        (frobeniusNorm (symOuter x y))⁻¹ * measureL1On a S (symOuter x y) := by
      rw [measureL1On_smul, abs_of_pos (inv_pos.mpr hf)]
    rw [hSc, hS_eq]; ring
  rwa [← hU_rw]

/-- EuclideanSpace variant of `hasROBC_of_sphere_cover_and_upperNuclearRIP` for an `ε`-net
`N_net : Finset (EuclideanSpace ℝ (Fin n))`. -/
theorem hasROBC_of_euclidean_sphere_cover_and_upperNuclearRIP {a : Fin m → Fin n → ℝ}
    {N_net : Finset (EuclideanSpace ℝ (Fin n))} {ε δ s c_net : ℝ}
    (hcover : ∀ u : Fin n → ℝ, dotProduct u u = 1 →
      ∃ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 ∧ vecNorm (u - u₀.ofLp) ≤ ε)
    (hδ : 0 ≤ δ) (hrip : HasUpperNuclearRIP a (1 + δ))
    (hnet : ∀ x₀ ∈ N_net, ∀ y₀ ∈ N_net,
      dotProduct x₀.ofLp x₀.ofLp = 1 → dotProduct y₀.ofLp y₀.ofLp = 1 →
        ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s * (m : ℝ) →
          c_net * frobeniusNorm (symOuter x₀.ofLp y₀.ofLp) ≤
            (1 / (m : ℝ)) *
              (measureL1On a Sᶜ (symOuter x₀.ofLp y₀.ofLp) -
                measureL1On a S (symOuter x₀.ofLp y₀.ofLp))) :
    HasROBC a s (c_net - 12 * (1 + δ) * ε) := by
  classical
  refine hasROBC_of_sphere_cover_and_upperNuclearRIP
    (N_net := N_net.image WithLp.ofLp)
    (fun u hu ↦ ?_) hδ hrip (fun x₀ hx₀ y₀ hy₀ hx₀u hy₀u S hS ↦ ?_)
  · obtain ⟨u₀, hu₀_mem, hu₀_unit, hu₀_close⟩ := hcover u hu
    exact ⟨u₀.ofLp, Finset.mem_image_of_mem _ hu₀_mem, hu₀_unit, hu₀_close⟩
  · obtain ⟨x₀', hx₀'_mem, rfl⟩ := Finset.mem_image.mp hx₀
    obtain ⟨y₀', hy₀'_mem, rfl⟩ := Finset.mem_image.mp hy₀
    exact hnet x₀' hx₀'_mem y₀' hy₀'_mem hx₀u hy₀u S hS

end Papers.arxiv_2311_13219
end

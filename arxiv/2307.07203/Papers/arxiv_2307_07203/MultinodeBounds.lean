module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_07203.ResampledCubature

/-!
# Cube Geometry, Radial Polynomial Growth, and $L^\infty$-Shell Packing Bounds

Geometric and analytic foundations for the Multinode Shepard convergence theory of Subsection 2.4
of Cavoretto et al. (`arXiv:2307.07203v1`) and Dell'Accio--Di Tommaso:

1. **Axis-aligned $L^\infty$-cubes $R_r(Q)$**: `closedInfCube`, compactness, convexity, Euclidean
   norm comparisons, and stencil barycenter containment.
2. **Radial-line multivariate polynomial growth bound**: `polyGrowthConst` and
   `abs_eval_le_polyGrowthConst_closedInfCube` bounding $|p(z)|$ on $R_{K R}(a)$ from $|p| \le B$
   on $R_R(a)$ via univariate equidistant Lagrange interpolation along rays.
3. **Mesh parameters $h', h'', h$ and overlap multiplicity $M$**: `msFillParam`, `msDiamParam`,
   `msMeshParam`, `msOverlapCount`, infimum attainment at $r = h$, strict positivity on convex
   bodies, and overlap multiplicity bounds.
4. **$L^\infty$-boundary shell decomposition and $O(k^{s-1})$ packing**: `msShellZero`, `msShell`,
   exact finite shell partition of $\kappa$, and the $4 s (4 k + 2)^{s - 1} M$ shell cardinality
   bound `card_msShell_le`.

## Main declarations

* `Papers.arxiv_2307_07203.closedInfCube`,
  `Papers.arxiv_2307_07203.norm_sub_le_of_mem_closedInfCube`,
  `Papers.arxiv_2307_07203.lt_norm_sub_of_notMem_closedInfCube`,
  `Papers.arxiv_2307_07203.isCompact_closedInfCube`,
  `Papers.arxiv_2307_07203.convex_closedInfCube`,
  `Papers.arxiv_2307_07203.stencilBarycenter_mem_closedInfCube`.
* `Papers.arxiv_2307_07203.polyGrowthConst`,
  `Papers.arxiv_2307_07203.one_le_polyGrowthConst`,
  `Papers.arxiv_2307_07203.abs_eval_le_polyGrowthConst_closedInfCube`.
* `Papers.arxiv_2307_07203.msFillParam`, `Papers.arxiv_2307_07203.msDiamParam`,
  `Papers.arxiv_2307_07203.msMeshParam`, `Papers.arxiv_2307_07203.msOverlapCount`,
  `Papers.arxiv_2307_07203.exists_stencil_inter_closedInfCube_msMeshParam`,
  `Papers.arxiv_2307_07203.exists_mem_subset_closedInfCube_msMeshParam`,
  `Papers.arxiv_2307_07203.msFillParam_pos`, `Papers.arxiv_2307_07203.one_le_msOverlapCount`,
  `Papers.arxiv_2307_07203.msOverlapCount_le_card`.
* `Papers.arxiv_2307_07203.msShellZero`, `Papers.arxiv_2307_07203.msShell`,
  `Papers.arxiv_2307_07203.exists_sum_eq_msShellZero_add_sum_msShell`,
  `Papers.arxiv_2307_07203.card_msShell_le`.

## Source correspondence

`main.tex` (arXiv:2307.07203v1), Subsection 2.4:
`closedInfCube`, `msFillParam`, `msDiamParam`, `msMeshParam`, `msOverlapCount`,
`polyGrowthConst`, `msShellZero`, `msShell`, `card_msShell_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07203

open Filter Set Function RadialBasis Shepard
open scoped BigOperators Topology Polynomial

/-! ### 1. Axis-Aligned Closed $L^\infty$-Cubes $R_r(Q)$ -/

section ClosedInfCube

/-- Axis-aligned closed $L^\infty$-cube
$R_r(Q) = \{P \in \mathbb{R}^s : \forall i, |P_i - Q_i| \le r\}$ with center $Q$ and edge length
$2 r$. -/
def closedInfCube {s : ℕ} (Q : EuclideanSpace ℝ (Fin s)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin s)) :=
  {P | ∀ i : Fin s, |P i - Q i| ≤ r}

theorem closedInfCube_def {s : ℕ} (Q : EuclideanSpace ℝ (Fin s)) (r : ℝ) :
    closedInfCube Q r = {P | ∀ i : Fin s, |P i - Q i| ≤ r} := rfl

@[simp, grind =]
theorem mem_closedInfCube_iff {s : ℕ} {P Q : EuclideanSpace ℝ (Fin s)} {r : ℝ} :
    P ∈ closedInfCube Q r ↔ ∀ i : Fin s, |P i - Q i| ≤ r := Iff.rfl

/-- Symmetry $P \in R_r(Q) \iff Q \in R_r(P)$ of `closedInfCube`. -/
theorem mem_closedInfCube_comm {s : ℕ} {P Q : EuclideanSpace ℝ (Fin s)} {r : ℝ} :
    P ∈ closedInfCube Q r ↔ Q ∈ closedInfCube P r :=
  forall_congr' fun i ↦ by rw [abs_sub_comm]

/-- Center membership $Q \in R_r(Q)$ for $r \ge 0$. -/
theorem self_mem_closedInfCube {s : ℕ} (Q : EuclideanSpace ℝ (Fin s)) {r : ℝ} (hr : 0 ≤ r) :
    Q ∈ closedInfCube Q r := fun _ ↦ by simp [hr]

/-- Monotonicity of `closedInfCube Q r` in the radius $r$. -/
theorem closedInfCube_mono {s : ℕ} {Q : EuclideanSpace ℝ (Fin s)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedInfCube Q r₁ ⊆ closedInfCube Q r₂ :=
  fun _ hP i ↦ (hP i).trans hr

/-- Triangle-inequality cube nesting: $P \in R_{r_1}(Q)$ and $Z \in R_{r_2}(P)$ imply
$Z \in R_{r_1 + r_2}(Q)$. -/
theorem closedInfCube_subset_closedInfCube_add {s : ℕ} {P Q Z : EuclideanSpace ℝ (Fin s)}
    {r₁ r₂ : ℝ} (hPQ : P ∈ closedInfCube Q r₁) (hZP : Z ∈ closedInfCube P r₂) :
    Z ∈ closedInfCube Q (r₁ + r₂) := fun i ↦ by
  have h1 := hPQ i; have h2 := hZP i
  have htri : |Z i - Q i| ≤ |P i - Q i| + |Z i - P i| := by
    rw [show Z i - Q i = (P i - Q i) + (Z i - P i) by ring]; exact abs_add_le _ _
  linarith

/-- Euclidean norm bound $\|P - Q\|_2 \le \sqrt{s}\,r$ on `closedInfCube Q r` ($r \ge 0$). -/
theorem norm_sub_le_of_mem_closedInfCube {s : ℕ} {P Q : EuclideanSpace ℝ (Fin s)} {r : ℝ}
    (hr : 0 ≤ r) (hP : P ∈ closedInfCube Q r) : ‖P - Q‖ ≤ Real.sqrt s * r := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin s, ‖(P - Q) i‖ ^ 2 ≤ (s : ℝ) * r ^ 2 := by
    calc ∑ i : Fin s, ‖(P - Q) i‖ ^ 2
        ≤ ∑ _i : Fin s, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, ← sq_abs r]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hP i).trans (le_abs_self r)) 2
      _ = (s : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin s, ‖(P - Q) i‖ ^ 2)
      ≤ Real.sqrt ((s : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt s * r := by
      rw [Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_sq hr]

/-- Every point outside `closedInfCube Q r` satisfies $\|P - Q\|_2 > r$. -/
theorem lt_norm_sub_of_notMem_closedInfCube {s : ℕ} {P Q : EuclideanSpace ℝ (Fin s)} {r : ℝ}
    (hP : P ∉ closedInfCube Q r) : r < ‖P - Q‖ := by
  rw [mem_closedInfCube_iff, not_forall] at hP
  obtain ⟨i, hi⟩ := hP
  have hcoord : |P i - Q i| ≤ ‖P - Q‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (P - Q) i
  exact (not_le.mp hi).trans_le hcoord

/-- Every closed $L^\infty$-cube $R_r(Q)$ is closed in `EuclideanSpace ℝ (Fin s)`. -/
theorem isClosed_closedInfCube {s : ℕ} (Q : EuclideanSpace ℝ (Fin s)) (r : ℝ) :
    IsClosed (closedInfCube Q r) := by
  have heq : closedInfCube Q r =
      ⋂ i : Fin s, {P : EuclideanSpace ℝ (Fin s) | (|P i - Q i|) ≤ r} := by
    ext P; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le
    (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const)) continuous_const

/-- Every closed $L^\infty$-cube $R_r(Q)$ is compact in `EuclideanSpace ℝ (Fin s)`. -/
theorem isCompact_closedInfCube {s : ℕ} (Q : EuclideanSpace ℝ (Fin s)) (r : ℝ) :
    IsCompact (closedInfCube Q r) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closedInfCube Q r, ?_⟩
  refine (Metric.isBounded_closedBall (x := Q) (r := Real.sqrt s * max r 0)).subset fun P hP ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_le_of_mem_closedInfCube (le_max_right r 0)
    (closedInfCube_mono (le_max_left r 0) hP)

/-- Every closed $L^\infty$-cube $R_r(Q)$ is convex over $\mathbb{R}$. -/
theorem convex_closedInfCube {s : ℕ} (Q : EuclideanSpace ℝ (Fin s)) (r : ℝ) :
    Convex ℝ (closedInfCube Q r) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab i
  have hlin : (a • P₁ + b • P₂) i - Q i = a * (P₁ i - Q i) + b * (P₂ i - Q i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * P₁ i + b * P₂ i - Q i = a * P₁ i + b * P₂ i - (a + b) * Q i := by rw [hab, one_mul]
      _ = a * (P₁ i - Q i) + b * (P₂ i - Q i) := by ring
  rw [hlin]
  calc |a * (P₁ i - Q i) + b * (P₂ i - Q i)|
      ≤ |a * (P₁ i - Q i)| + |b * (P₂ i - Q i)| := abs_add_le _ _
    _ = a * |P₁ i - Q i| + b * |P₂ i - Q i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left (hP₁ i) ha)
          (mul_le_mul_of_nonneg_left (hP₂ i) hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- If a nonempty finite stencil $\tau$ is contained in `closedInfCube Q r`, then so is its
barycenter `stencilBarycenter τ`. -/
theorem stencilBarycenter_mem_closedInfCube {s : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : τ.Nonempty) {Q : EuclideanSpace ℝ (Fin s)} {r : ℝ}
    (hsub : (τ : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedInfCube Q r) :
    stencilBarycenter τ ∈ closedInfCube Q r := by
  have hc : (0 : ℝ) < τ.card := Nat.cast_pos.mpr hτ.card_pos
  rw [stencilBarycenter_def, show (τ.card : ℝ)⁻¹ • ∑ y ∈ τ, y =
      ∑ y ∈ τ, (τ.card : ℝ)⁻¹ • y from Finset.smul_sum]
  exact (convex_closedInfCube Q r).sum_mem (fun _ _ ↦ inv_nonneg.mpr hc.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) fun y hy ↦ hsub hy

end ClosedInfCube

/-! ### 2. Radial-Line Multivariate Polynomial Growth Bound -/

section PolyGrowth

/-- Explicit degree-$d$ polynomial growth factor $(d + 1) d^d$ governing radial extrapolation from
$R_R(a)$ to $R_{K R}(a)$. -/
def polyGrowthConst (d : ℕ) : ℝ := (((d + 1) * d ^ d : ℕ) : ℝ)

theorem polyGrowthConst_def (d : ℕ) : polyGrowthConst d = (((d + 1) * d ^ d : ℕ) : ℝ) := rfl

/-- For every degree $d \in \mathbb{N}$, `1 ≤ polyGrowthConst d`. -/
theorem one_le_polyGrowthConst (d : ℕ) : 1 ≤ polyGrowthConst d := by
  rw [polyGrowthConst_def]
  have hpos : 1 ≤ (d + 1) * d ^ d := by
    cases d with
    | zero => decide
    | succ m => exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos m))
  exact_mod_cast hpos

/-- Strict positivity of `polyGrowthConst d`. -/
theorem polyGrowthConst_pos (d : ℕ) : 0 < polyGrowthConst d :=
  zero_lt_one.trans_le (one_le_polyGrowthConst d)

private lemma exists_polynomial_eval_line {s d : ℕ} {q : EuclideanSpace ℝ (Fin s) → ℝ}
    (hq : q ∈ euclideanPolySubspace s d) (u : EuclideanSpace ℝ (Fin s)) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t : ℝ, P.eval t = q (t • u) := by
  induction hq using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨α, rfl⟩ := hm
    refine ⟨Polynomial.C (∏ i : Fin s, (u i) ^ (α.1 i)) * Polynomial.X ^ (∑ i : Fin s, α.1 i),
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans α.2, fun t ↦ ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      euclideanMonomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  | zero => exact ⟨0, Nat.zero_le d, fun _ ↦ by simp⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hdeg₁, hev₁⟩ := ih₁; obtain ⟨P₂, hdeg₂, hev₂⟩ := ih₂
    exact ⟨P₁ + P₂, (Polynomial.natDegree_add_le P₁ P₂).trans (max_le hdeg₁ hdeg₂),
      fun t ↦ by simp [hev₁ t, hev₂ t]⟩
  | smul c f₁ _ ih₁ =>
    obtain ⟨P₁, hdeg₁, hev₁⟩ := ih₁
    exact ⟨Polynomial.C c * P₁,
      (Polynomial.natDegree_C_mul_le c P₁).trans hdeg₁, fun t ↦ by simp [hev₁ t]⟩

private lemma univariate_poly_growth_unit {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d) {B r₀ K : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ B) (hr₀ : 1 < r₀)
    (hrK : r₀ ≤ K) : |P.eval r₀| ≤ polyGrowthConst d * K ^ d * B := by
  have hK1 : 1 ≤ K := hr₀.le.trans hrK
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  cases d with
  | zero =>
    have hP_const : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have h0 : |P.eval 0| ≤ B := hB 0 ⟨by norm_num, by norm_num⟩
    have heq : P.eval r₀ = P.eval 0 := by rw [hP_const, Polynomial.eval_C, Polynomial.eval_C]
    rw [heq]; simpa [polyGrowthConst_def] using h0
  | succ m =>
    let d' : ℕ := m + 1
    have hd_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast Nat.succ_pos m
    let S : Finset ℕ := Finset.range (d' + 1)
    let v : ℕ → ℝ := fun k ↦ -1 + 2 * (k : ℝ) / (d' : ℝ)
    have hv_mem : ∀ k ∈ S, v k ∈ Set.Icc (-1 : ℝ) 1 := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (d' : ℝ) :=
        by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hv_nn : 0 ≤ 2 * (k : ℝ) / (d' : ℝ) := by positivity
      have hdiv : 2 * (k : ℝ) / (d' : ℝ) ≤ 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
      exact ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
    have hv_inj : Set.InjOn v S := fun k₁ _ k₂ _ heq ↦ by
      dsimp only [v] at heq
      have h1 : 2 * (k₁ : ℝ) / (d' : ℝ) = 2 * (k₂ : ℝ) / (d' : ℝ) := by linarith
      have h2 : 2 * (k₁ : ℝ) = 2 * (k₂ : ℝ) := (div_left_inj₀ hd_pos.ne').mp h1
      exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
    have hdeg_lt : P.degree < S.card := by
      rw [Finset.card_range]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
    have hP_interp : P = Lagrange.interpolate S v (fun k ↦ P.eval (v k)) :=
      Lagrange.eq_interpolate hv_inj hdeg_lt
    have hbasis_le : ∀ k ∈ S, |(Lagrange.basis S v k).eval r₀| ≤ (d' : ℝ) ^ d' * K ^ d' := by
      intro k hk
      rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
      have hfac : ∀ j ∈ S.erase k,
          |(Lagrange.basisDivisor (v k) (v j)).eval r₀| ≤ (d' : ℝ) * K := by
        intro j hj
        obtain ⟨hjk, hjS⟩ := Finset.mem_erase.mp hj
        have hvj := hv_mem j hjS
        have hnum : |r₀ - v j| ≤ 2 * K := by
          rw [abs_of_pos (by linarith [hvj.2])]; linarith [hvj.1]
        have hkj_ge : 1 ≤ |(k : ℝ) - (j : ℝ)| := by
          rcases lt_trichotomy k j with hlt | rfl | hgt
          · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · exact (hjk rfl).elim
          · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hden : 2 / (d' : ℝ) ≤ |v k - v j| := by
          rw [show v k - v j = (2 / (d' : ℝ)) * ((k : ℝ) - (j : ℝ)) by dsimp only [v]; ring,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (d' : ℝ))]
          exact le_mul_of_one_le_right (by positivity) hkj_ge
        have hinv : |v k - v j|⁻¹ ≤ (d' : ℝ) / 2 := by
          have hstep := inv_anti₀ (by positivity : (0 : ℝ) < 2 / (d' : ℝ)) hden
          rwa [inv_div] at hstep
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, abs_mul, abs_inv]
        calc |v k - v j|⁻¹ * |r₀ - v j|
            ≤ ((d' : ℝ) / 2) * (2 * K) :=
              mul_le_mul hinv hnum (abs_nonneg _) (by positivity)
          _ = (d' : ℝ) * K := by ring
      calc ∏ j ∈ S.erase k, |(Lagrange.basisDivisor (v k) (v j)).eval r₀|
          ≤ ∏ _j ∈ S.erase k, ((d' : ℝ) * K) := by
            gcongr with j hj; exact hfac j hj
        _ = ((d' : ℝ) * K) ^ d' := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range]; rfl
        _ = (d' : ℝ) ^ d' * K ^ d' := mul_pow _ _ _
    conv_lhs => rw [hP_interp]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    calc |∑ k ∈ S, (Polynomial.C (P.eval (v k)) * Lagrange.basis S v k).eval r₀|
        ≤ ∑ k ∈ S, |(Polynomial.C (P.eval (v k)) * Lagrange.basis S v k).eval r₀| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S, B * ((d' : ℝ) ^ d' * K ^ d') := Finset.sum_le_sum fun k hk ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
          exact mul_le_mul (hB (v k) (hv_mem k hk)) (hbasis_le k hk) (abs_nonneg _) hB0
      _ = polyGrowthConst d' * K ^ d' * B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, polyGrowthConst_def]
          push_cast; ring

/-- **Radial-line multivariate polynomial growth bound**: if $p \in \mathbb{P}_d(\mathbb{R}^s)$
satisfies $|p(w)| \le B$ on $R_R(a)$ ($R > 0$, $B \ge 0$), then for every $K \ge 1$ and
$z \in R_{K R}(a)$, $|p(z)| \le \mathrm{polyGrowthConst}(d)\,K^d\,B$. -/
theorem abs_eval_le_polyGrowthConst_closedInfCube {s d : ℕ}
    {p : EuclideanSpace ℝ (Fin s) → ℝ} (hp : p ∈ euclideanPolySubspace s d)
    {a : EuclideanSpace ℝ (Fin s)} {R K B : ℝ} (hR : 0 < R) (hK : 1 ≤ K) (hB0 : 0 ≤ B)
    (hpB : ∀ w ∈ closedInfCube a R, |p w| ≤ B) {z : EuclideanSpace ℝ (Fin s)}
    (hz : z ∈ closedInfCube a (K * R)) :
    |p z| ≤ polyGrowthConst d * K ^ d * B := by
  let q : EuclideanSpace ℝ (Fin s) → ℝ := fun x ↦ p (R • x + a)
  have hq_mem : q ∈ euclideanPolySubspace s d :=
    comp_linearMap_add_mem_euclideanPolySubspace hp (R • LinearMap.id) a
  have hq_unit : ∀ x ∈ closedInfCube 0 1, |q x| ≤ B := fun x hx ↦ hpB (R • x + a) fun i ↦ by
    have hxi : |x i| ≤ 1 := by simpa using hx i
    have hlin : (R • x + a) i - a i = R * x i := by simp [smul_eq_mul]
    rw [hlin, abs_mul, abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hxi hR.le).trans_eq (mul_one R)
  let x₀ : EuclideanSpace ℝ (Fin s) := R⁻¹ • (z - a)
  have hx₀_eq : q x₀ = p z := by
    change p (R • (R⁻¹ • (z - a)) + a) = p z
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]
  have hx₀_K : x₀ ∈ closedInfCube 0 K := fun i ↦ by
    simp only [x₀, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left (hz i) (inv_nonneg.mpr hR.le)).trans_eq
      (inv_mul_cancel_right₀ hR.ne' K |> fun h ↦ by field_simp [hR.ne'])
  rw [← hx₀_eq]
  by_cases hx₀_unit : x₀ ∈ closedInfCube 0 1
  · have h1 : 1 ≤ polyGrowthConst d * K ^ d :=
      one_le_mul_of_one_le_of_one_le (one_le_polyGrowthConst d) (one_le_pow₀ hK)
    exact (hq_unit x₀ hx₀_unit).trans (le_mul_of_one_le_left hB0 h1)
  · have hex_gt : ∃ i : Fin s, 1 < |x₀ i| := by
      rw [mem_closedInfCube_iff, not_forall] at hx₀_unit
      obtain ⟨i, hi⟩ := hx₀_unit; exact ⟨i, by simpa using not_le.mp hi⟩
    obtain ⟨i₀, hi₀⟩ := hex_gt
    let r₀ : ℝ := (Finset.univ : Finset (Fin s)).sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ |x₀ i|)
    have hr₀_gt : 1 < r₀ := hi₀.trans_le (Finset.le_sup' (fun i : Fin s ↦ |x₀ i|)
      (Finset.mem_univ i₀))
    have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
    have hr₀_le : r₀ ≤ K := (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by simpa using hx₀_K i
    let u : EuclideanSpace ℝ (Fin s) := r₀⁻¹ • x₀
    have hu_line : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q (t • u)| ≤ B := fun t ht ↦ hq_unit (t • u)
      fun i ↦ by
        have hxi_le : |x₀ i| ≤ r₀ := Finset.le_sup' (fun j : Fin s ↦ |x₀ j|) (Finset.mem_univ i)
        have ht_abs : |t| ≤ 1 := abs_le.mpr ht
        simp only [u, PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hr₀_pos)]
        have hu_le : r₀⁻¹ * |x₀ i| ≤ 1 :=
          (mul_le_mul_of_nonneg_left hxi_le (inv_nonneg.mpr hr₀_pos.le)).trans_eq
            (inv_mul_cancel₀ hr₀_pos.ne')
        exact (mul_le_mul ht_abs hu_le (by positivity) zero_le_one).trans_eq (one_mul 1)
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_polynomial_eval_line hq_mem u
    have hru : r₀ • u = x₀ := by
      simp only [u, smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    rw [← hru, ← hP_eval r₀]
    exact univariate_poly_growth_unit hP_deg hB0 (fun t ht ↦ (hP_eval t).symm ▸ hu_line t ht)
      hr₀_gt hr₀_le

end PolyGrowth

/-! ### 3. Mesh Parameters $h', h'', h$ and Overlap Multiplicity $M$ -/

section MeshParameters

/-- Multinode Shepard fill parameter:
$h' = \inf \{r > 0 : \forall P \in \Omega,\ \exists j \in \kappa,\
R_r(P) \cap \sigma_j \ne \emptyset\}$. -/
noncomputable def msFillParam {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ P ∈ Ω, ∃ j : κ,
    (closedInfCube P r ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty}

theorem msFillParam_def {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    msFillParam Ω σ = sInf {r : ℝ | 0 < r ∧ ∀ P ∈ Ω, ∃ j : κ,
      (closedInfCube P r ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty} := rfl

/-- Multinode Shepard stencil-diameter parameter:
$h'' = \inf \{r > 0 : \forall j \in \kappa,\ \exists P \in \Omega,\
\sigma_j \subseteq R_r(P)\}$. -/
noncomputable def msDiamParam {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ j : κ, ∃ P ∈ Ω,
    (σ j : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedInfCube P r}

theorem msDiamParam_def {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    msDiamParam Ω σ = sInf {r : ℝ | 0 < r ∧ ∀ j : κ, ∃ P ∈ Ω,
      (σ j : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedInfCube P r} := rfl

/-- Combined Multinode Shepard mesh parameter $h = \max(h', h'')$. -/
noncomputable def msMeshParam {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : ℝ :=
  max (msFillParam Ω σ) (msDiamParam Ω σ)

theorem msMeshParam_def {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    msMeshParam Ω σ = max (msFillParam Ω σ) (msDiamParam Ω σ) := rfl

/-- Maximum stencil overlap count:
$M = \sup_{P \in \Omega} \#\{j \in \kappa : R_h(P) \cap \sigma_j \ne \emptyset\}$. -/
noncomputable def msOverlapCount {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : ℕ := by
  classical
  exact sSup ((fun P ↦ (Finset.univ.filter (fun j : κ ↦
    (closedInfCube P (msMeshParam Ω σ) ∩
      (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty)).card) '' Ω)

theorem msOverlapCount_def {s : ℕ} {κ : Type*} [Fintype κ] (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    msOverlapCount Ω σ = (by classical exact sSup ((fun P ↦ (Finset.univ.filter (fun j : κ ↦
      (closedInfCube P (msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty)).card) '' Ω)) := rfl

/-- Nonnegativity of `msFillParam`. -/
theorem msFillParam_nonneg {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : 0 ≤ msFillParam Ω σ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Nonnegativity of `msDiamParam`. -/
theorem msDiamParam_nonneg {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : 0 ≤ msDiamParam Ω σ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Nonnegativity of `msMeshParam`. -/
theorem msMeshParam_nonneg {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : 0 ≤ msMeshParam Ω σ :=
  (msFillParam_nonneg Ω σ).trans (le_max_left _ _)

/-- `msFillParam` is bounded above by `msMeshParam`. -/
theorem msFillParam_le_msMeshParam {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : msFillParam Ω σ ≤ msMeshParam Ω σ :=
  le_max_left _ _

/-- `msDiamParam` is bounded above by `msMeshParam`. -/
theorem msDiamParam_le_msMeshParam {s : ℕ} {κ : Type*} (Ω : Set (EuclideanSpace ℝ (Fin s)))
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) : msDiamParam Ω σ ≤ msMeshParam Ω σ :=
  le_max_right _ _

private lemma fillSet_nonempty {s : ℕ} {κ : Type*} [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : Bornology.IsBounded Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hσ : ∀ j, (σ j).Nonempty) :
    {r : ℝ | 0 < r ∧ ∀ P ∈ Ω, ∃ j : κ,
      (closedInfCube P r ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty}.Nonempty := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›; obtain ⟨y₀, hy₀⟩ := hσ j₀
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall y₀
  refine ⟨max R₀ 0 + 1, by positivity, fun P hP ↦ ⟨j₀, y₀, fun i ↦ ?_, hy₀⟩⟩
  have hdist : ‖y₀ - P‖ ≤ R₀ := by
    simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hR₀ hP
  have hcoord : |y₀ i - P i| ≤ ‖y₀ - P‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y₀ - P) i
  linarith [le_max_left R₀ 0]

private lemma diamSet_nonempty {s : ℕ} {κ : Type*} [Finite κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : Ω.Nonempty)
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    {r : ℝ | 0 < r ∧ ∀ j : κ, ∃ P ∈ Ω,
      (σ j : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedInfCube P r}.Nonempty := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨P₀, hP₀⟩ := hΩ
  let U : Finset (EuclideanSpace ℝ (Fin s)) := Finset.univ.biUnion σ
  obtain ⟨R₀, hR₀⟩ := U.finite_toSet.isBounded.subset_closedBall P₀
  refine ⟨max R₀ 0 + 1, by positivity, fun j ↦ ⟨P₀, hP₀, fun y hy i ↦ ?_⟩⟩
  have hyU : y ∈ (U : Set (EuclideanSpace ℝ (Fin s))) :=
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy⟩)
  have hdist : ‖y - P₀‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hyU
  have hcoord : |y i - P₀ i| ≤ ‖y - P₀‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - P₀) i
  linarith [le_max_left R₀ 0]

/-- Attainment of the fill property at $r = h'$ on any bounded domain $\Omega$ when $\kappa$ is
finite and nonempty and every stencil $\sigma_j$ is nonempty. -/
theorem exists_stencil_inter_closedInfCube_msFillParam {s : ℕ} {κ : Type*} [Finite κ] [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : Bornology.IsBounded Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hσ : ∀ j, (σ j).Nonempty)
    {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) :
    ∃ j : κ, (closedInfCube P (msFillParam Ω σ) ∩
      (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  by_contra hnone
  push Not at hnone
  let U : Finset (EuclideanSpace ℝ (Fin s)) := Finset.univ.biUnion σ
  obtain ⟨j₀⟩ := ‹Nonempty κ›; obtain ⟨y₀, hy₀⟩ := hσ j₀
  have hU_ne : U.Nonempty := ⟨y₀, Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hy₀⟩⟩
  have hout : ∀ y ∈ U, ∃ i : Fin s, msFillParam Ω σ < |y i - P i| := by
    intro y hy
    obtain ⟨j, -, hyj⟩ := Finset.mem_biUnion.mp hy
    have hnot : y ∉ closedInfCube P (msFillParam Ω σ) := fun hm ↦
      (Set.eq_empty_iff_forall_notMem.mp (hnone j)) y ⟨hm, hyj⟩
    rw [mem_closedInfCube_iff, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot; exact ⟨i, not_le.mp hi⟩
  choose idx hidx using fun y : U ↦ hout y.1 y.2
  let rstar : ℝ := U.attach.inf' hU_ne.attach (fun y ↦ |y.1 (idx y) - P (idx y)|)
  have hlt : msFillParam Ω σ < rstar := (Finset.lt_inf'_iff _).mpr fun y _ ↦ hidx y
  obtain ⟨r, ⟨_, hr_cov⟩, hr_lt⟩ := exists_lt_of_csInf_lt (fillSet_nonempty hΩ hσ) hlt
  obtain ⟨j, y, ⟨hy_cube, hy_j⟩⟩ := hr_cov P hP
  have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy_j⟩
  have hle : rstar ≤ |y (idx ⟨y, hyU⟩) - P (idx ⟨y, hyU⟩)| :=
    Finset.inf'_le _ (Finset.mem_attach U ⟨y, hyU⟩)
  linarith [hy_cube (idx ⟨y, hyU⟩)]

/-- Attainment of the fill property at $r = h = \mathrm{msMeshParam}(\Omega, \sigma)$ on a compact
domain $\Omega$. -/
theorem exists_stencil_inter_closedInfCube_msMeshParam {s : ℕ} {κ : Type*} [Finite κ] [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsCompact Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hσ : ∀ j, (σ j).Nonempty)
    {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) :
    ∃ j : κ, (closedInfCube P (msMeshParam Ω σ) ∩
      (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty := by
  obtain ⟨j, y, hy_cube, hy_j⟩ :=
    exists_stencil_inter_closedInfCube_msFillParam hΩ.isBounded hσ hP
  exact ⟨j, y, closedInfCube_mono (msFillParam_le_msMeshParam Ω σ) hy_cube, hy_j⟩

/-- Attainment of the stencil-diameter property at $r = h''$ on nonempty compact $\Omega$. -/
theorem exists_mem_subset_closedInfCube_msDiamParam {s : ℕ} {κ : Type*} [Finite κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) (j : κ) :
    ∃ Q ∈ Ω, (σ j : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedInfCube Q (msDiamParam Ω σ) := by
  have hS_ne := diamSet_nonempty hΩ_ne σ
  have hex : ∀ n : ℕ, ∃ Q ∈ Ω, (σ j : Set (EuclideanSpace ℝ (Fin s))) ⊆
      closedInfCube Q (msDiamParam Ω σ + ((n : ℝ) + 1)⁻¹) := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨r, ⟨_, hr_sub⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (msDiamParam Ω σ) (inv_pos.mpr hn1))
    obtain ⟨Q, hQΩ, hQj⟩ := hr_sub j
    exact ⟨Q, hQΩ, hQj.trans (closedInfCube_mono hr_lt.le)⟩
  choose Qseq hQ_mem hQ_sub using hex
  obtain ⟨Q, hQΩ, φ, hφ_mono, hφ_lim⟩ := hΩ.isSeqCompact hQ_mem
  refine ⟨Q, hQΩ, fun y hy i ↦ ?_⟩
  have hinv : Tendsto (fun k : ℕ ↦ msDiamParam Ω σ + ((φ k : ℝ) + 1)⁻¹) atTop
      (𝓝 (msDiamParam Ω σ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.add (h0.comp hφ_mono.tendsto_atTop)
  have hlhs : Tendsto (fun k : ℕ ↦ |y i - Qseq (φ k) i|) atTop (𝓝 |y i - Q i|) :=
    ((continuous_abs.comp (continuous_const.sub
      (PiLp.continuous_apply 2 _ i))).tendsto Q).comp hφ_lim
  exact le_of_tendsto_of_tendsto hlhs hinv (Eventually.of_forall fun k ↦ hQ_sub (φ k) hy i)

/-- Attainment of the stencil-diameter property at $r = h = \mathrm{msMeshParam}(\Omega, \sigma)$
on nonempty compact $\Omega$. -/
theorem exists_mem_subset_closedInfCube_msMeshParam {s : ℕ} {κ : Type*} [Finite κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) (j : κ) :
    ∃ Q ∈ Ω, (σ j : Set (EuclideanSpace ℝ (Fin s))) ⊆ closedInfCube Q (msMeshParam Ω σ) := by
  obtain ⟨Q, hQΩ, hQ_sub⟩ := exists_mem_subset_closedInfCube_msDiamParam hΩ hΩ_ne σ j
  exact ⟨Q, hQΩ, hQ_sub.trans (closedInfCube_mono (msDiamParam_le_msMeshParam Ω σ))⟩

/-- Strict positivity $0 < h'$ of `msFillParam` on any convex body $\Omega \subset \mathbb{R}^s$
($s \ge 1$) for a finite nonempty family of nonempty stencils. -/
theorem msFillParam_pos {s : ℕ} (hs : 1 ≤ s) {κ : Type*} [Finite κ] [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsConvexBody Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hσ : ∀ j, (σ j).Nonempty) :
    0 < msFillParam Ω σ := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let U : Finset (EuclideanSpace ℝ (Fin s)) := Finset.univ.biUnion σ
  obtain ⟨p₀, hp₀⟩ := hΩ.2.2
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  let i₀ : Fin s := ⟨0, hs⟩
  let e₀ : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single i₀ 1
  let ψ : ℕ → EuclideanSpace ℝ (Fin s) := fun n ↦ p₀ + (δ / ((n : ℝ) + 2)) • e₀
  have he₀_apply : e₀ i₀ = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hψ_inj : Function.Injective ψ := fun m n hmn ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v i₀) hmn
    simp only [ψ, PiLp.add_apply, PiLp.smul_apply, he₀_apply, smul_eq_mul, mul_one,
      add_right_inj] at hc
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have h1 := (div_eq_div_iff hm2.ne' hn2.ne').mp hc; nlinarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  have hnot_sub : ¬ (Finset.range (U.card + 1)).image ψ ⊆ U := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_range] at hle; omega
  obtain ⟨P, hP_img, hP_notU⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hP_img
  have hPΩ : ψ n ∈ Ω := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖ψ n - p₀‖ = δ / ((n : ℝ) + 2) := by
      rw [show ψ n - p₀ = (δ / ((n : ℝ) + 2)) • e₀ from add_sub_cancel_left _ _,
        norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ δ / ((n : ℝ) + 2))]
    rw [hnorm]
    exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨j₀⟩ := ‹Nonempty κ›; obtain ⟨y₀, hy₀⟩ := hσ j₀
  have hU_ne : U.Nonempty := ⟨y₀, Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hy₀⟩⟩
  let dmin : ℝ := U.inf' hU_ne (fun y ↦ ‖y - ψ n‖)
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun y hy ↦
    norm_sub_pos_iff.mpr fun hy_eq ↦ hP_notU (hy_eq ▸ hy)
  have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  refine lt_of_lt_of_le (div_pos hdmin_pos hs_pos)
    (le_csInf (fillSet_nonempty hΩ.1.isBounded hσ) ?_)
  rintro r ⟨hr_pos, hr_cov⟩
  obtain ⟨j, y, hy_cube, hy_j⟩ := hr_cov (ψ n) hPΩ
  have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy_j⟩
  have h1 : dmin ≤ ‖y - ψ n‖ := Finset.inf'_le _ hyU
  have h2 : ‖y - ψ n‖ ≤ r * Real.sqrt s := by
    rw [mul_comm]; exact norm_sub_le_of_mem_closedInfCube hr_pos.le hy_cube
  exact (div_le_iff₀ hs_pos).mpr (h1.trans h2)

private lemma bddAbove_msOverlapCount_image {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    BddAbove ((by classical exact fun P ↦ (Finset.univ.filter (fun j : κ ↦
      (closedInfCube P (msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty)).card) '' Ω) := by
  classical
  refine ⟨Fintype.card κ, ?_⟩
  rintro _ ⟨P, -, rfl⟩
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Pointwise bound on the number of stencils meeting $R_h(P)$ for any $P \in \Omega$. -/
theorem card_filter_le_msOverlapCount {s : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (σ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) :
    (by classical exact (Finset.univ.filter (fun j : κ ↦
      (closedInfCube P (msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty)).card) ≤ msOverlapCount Ω σ := by
  classical
  rw [msOverlapCount_def]
  exact le_csSup (bddAbove_msOverlapCount_image Ω σ) (Set.mem_image_of_mem _ hP)

/-- Upper bound `msOverlapCount Ω σ ≤ Fintype.card κ`. -/
theorem msOverlapCount_le_card {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s))) :
    msOverlapCount Ω σ ≤ Fintype.card κ := by
  classical
  rw [msOverlapCount_def]
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, -, rfl⟩
    exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Lower bound `1 ≤ msOverlapCount Ω σ` on any nonempty compact domain $\Omega$. -/
theorem one_le_msOverlapCount {s : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hσ : ∀ j, (σ j).Nonempty) :
    1 ≤ msOverlapCount Ω σ := by
  classical
  obtain ⟨P₀, hP₀⟩ := hΩ_ne
  obtain ⟨j₀, hj₀⟩ := exists_stencil_inter_closedInfCube_msMeshParam hΩ hσ hP₀
  have hmem : j₀ ∈ Finset.univ.filter (fun j : κ ↦
      (closedInfCube P₀ (msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  exact (Finset.card_pos.mpr ⟨j₀, hmem⟩).trans_le (card_filter_le_msOverlapCount σ hP₀)

end MeshParameters

/-! ### 4. $L^\infty$-Boundary Shell Decomposition and $O(k^{s-1})$ Packing Bound -/

section ShellPacking

/-- Inner shell ($k = 0$) of stencils meeting $R_h(P)$. -/
noncomputable def msShellZero {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    (P : EuclideanSpace ℝ (Fin s)) : Finset κ := by
  classical
  exact Finset.univ.filter fun j : κ ↦
    (closedInfCube P (msMeshParam Ω σ) ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty

theorem msShellZero_def {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    (P : EuclideanSpace ℝ (Fin s)) :
    msShellZero Ω σ P = (by classical exact Finset.univ.filter fun j : κ ↦
      (closedInfCube P (msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty) := rfl

/-- Annular $L^\infty$-shell ($k \ge 1$) of stencils avoiding $R_{(2k - 1) h}(P)$ while meeting
$R_{(2k + 1) h}(P)$. -/
noncomputable def msShell {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    (P : EuclideanSpace ℝ (Fin s)) (k : ℕ) : Finset κ := by
  classical
  exact Finset.univ.filter fun j : κ ↦
    ¬ (closedInfCube P ((2 * (k : ℝ) - 1) * msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty ∧
      (closedInfCube P ((2 * (k : ℝ) + 1) * msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty

theorem msShell_def {s : ℕ} {κ : Type*} [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ (Fin s))) (σ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    (P : EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    msShell Ω σ P k = (by classical exact Finset.univ.filter fun j : κ ↦
      ¬ (closedInfCube P ((2 * (k : ℝ) - 1) * msMeshParam Ω σ) ∩
          (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty ∧
        (closedInfCube P ((2 * (k : ℝ) + 1) * msMeshParam Ω σ) ∩
          (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty) := rfl

@[simp, grind =]
theorem mem_msShellZero_iff {s : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}
    {P : EuclideanSpace ℝ (Fin s)} {j : κ} :
    j ∈ msShellZero Ω σ P ↔
      (closedInfCube P (msMeshParam Ω σ) ∩
        (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty := by
  classical simp [msShellZero_def]

@[simp, grind =]
theorem mem_msShell_iff {s : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}
    {P : EuclideanSpace ℝ (Fin s)} {k : ℕ} {j : κ} :
    j ∈ msShell Ω σ P k ↔
      ¬ (closedInfCube P ((2 * (k : ℝ) - 1) * msMeshParam Ω σ) ∩
          (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty ∧
        (closedInfCube P ((2 * (k : ℝ) + 1) * msMeshParam Ω σ) ∩
          (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty := by
  classical simp [msShell_def]

/-- For $P \in \Omega$, the inner shell `msShellZero Ω σ P` has cardinality at most
`msOverlapCount Ω σ`. -/
theorem card_msShellZero_le {s : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (σ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    {P : EuclideanSpace ℝ (Fin s)} (hP : P ∈ Ω) :
    (msShellZero Ω σ P).card ≤ msOverlapCount Ω σ := by
  rw [msShellZero_def]; exact card_filter_le_msOverlapCount σ hP

/-- Exact finite partition of any stencil sum $\sum_{j \in \kappa} g(j)$ into `msShellZero` and
concentric shells `msShell` for $1 \le k \le N$. -/
theorem exists_sum_eq_msShellZero_add_sum_msShell {s : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} {σ : κ → Finset (EuclideanSpace ℝ (Fin s))}
    (hh : 0 < msMeshParam Ω σ) (hσ : ∀ j, (σ j).Nonempty)
    (P : EuclideanSpace ℝ (Fin s)) :
    ∃ N : ℕ, ∀ g : κ → ℝ, ∑ j : κ, g j =
      (∑ j ∈ msShellZero Ω σ P, g j) +
        ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ msShell Ω σ P k, g j := by
  classical
  let h := msMeshParam Ω σ
  let Pred (j : κ) (m : ℕ) : Prop :=
    (closedInfCube P ((2 * (m : ℝ) + 1) * h) ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty
  have hex : ∀ j : κ, ∃ m : ℕ, Pred j m := fun j ↦ by
    obtain ⟨y, hy⟩ := hσ j
    let m : ℕ := Nat.ceil (‖y - P‖ / (2 * h))
    refine ⟨m, y, fun i ↦ ?_, hy⟩
    have hm_ge : ‖y - P‖ ≤ 2 * (m : ℝ) * h := by
      have h1 : ‖y - P‖ / (2 * h) ≤ (m : ℝ) := Nat.le_ceil _
      exact ((div_le_iff₀ (mul_pos zero_lt_two hh)).mp h1).trans_eq (by ring)
    have hcoord : |y i - P i| ≤ ‖y - P‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - P) i
    linarith
  let idx (j : κ) : ℕ := Nat.find (hex j)
  have hidx_zero : ∀ j : κ, idx j = 0 ↔ j ∈ msShellZero Ω σ P := fun j ↦ by
    rw [msShellZero_def, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h0
      have hspec : Pred j (idx j) := Nat.find_spec (hex j)
      rw [h0] at hspec; simpa [Pred, h] using hspec
    · intro hmem
      have hp0 : Pred j 0 := by simpa [Pred, h] using hmem
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex j) hp0)
  have hidx_pos : ∀ {k : ℕ}, 1 ≤ k → ∀ j : κ, idx j = k ↔ j ∈ msShell Ω σ P k := by
    intro k hk j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [msShell_def, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hnum_eq : (2 * ((m + 1 : ℕ) : ℝ) - 1) * h = (2 * (m : ℝ) + 1) * h := by push_cast; ring
    constructor
    · intro h_eq
      have hspec : Pred j (idx j) := Nat.find_spec (hex j)
      have hmin : ¬ Pred j m := Nat.find_min (hex j) (by omega : m < idx j)
      rw [h_eq] at hspec
      exact ⟨by rwa [hnum_eq], hspec⟩
    · rintro ⟨hnot, hyes⟩
      refine le_antisymm (Nat.find_min' (hex j) hyes) ?_
      by_contra hlt
      have hle : idx j ≤ m := by omega
      have hle_r : (idx j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      have hspec : Pred j (idx j) := Nat.find_spec (hex j)
      obtain ⟨y, hy_cube, hy_j⟩ := hspec
      have hy_m : y ∈ closedInfCube P ((2 * (m : ℝ) + 1) * h) :=
        closedInfCube_mono (mul_le_mul_of_nonneg_right (by linarith) hh.le) hy_cube
      exact hnot ⟨y, by rwa [hnum_eq], hy_j⟩
  let N : ℕ := (Finset.univ : Finset κ).sup idx
  refine ⟨N, fun g ↦ ?_⟩
  have hmaps : ∀ j ∈ (Finset.univ : Finset κ), idx j ∈ Finset.range (N + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [hidx_zero j]
  · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [hidx_pos (Finset.mem_Icc.mp hk).1 j]

private def sideInterval (h : ℝ) (k : ℕ) (side : Fin 4) : Set ℝ :=
  match side.1 with
  | 0 => Set.Icc (-(2 * (k : ℝ) + 1) * h) (-(2 * (k : ℝ)) * h)
  | 1 => Set.Icc (-(2 * (k : ℝ)) * h) (-(2 * (k : ℝ) - 1) * h)
  | 2 => Set.Icc ((2 * (k : ℝ) - 1) * h) ((2 * (k : ℝ)) * h)
  | _ => Set.Icc ((2 * (k : ℝ)) * h) ((2 * (k : ℝ) + 1) * h)

private lemma abs_sub_le_of_mem_sideInterval {h : ℝ} {k : ℕ} (side : Fin 4) {u v : ℝ}
    (hu : u ∈ sideInterval h k side) (hv : v ∈ sideInterval h k side) : |u - v| ≤ h := by
  fin_cases side <;>
    (simp only [sideInterval, Set.mem_Icc] at hu hv; rw [abs_le]; constructor <;> linarith)

private lemma exists_mem_sideInterval {h : ℝ} {k : ℕ} {t : ℝ}
    (hgt : (2 * (k : ℝ) - 1) * h < |t|) (hle : |t| ≤ (2 * (k : ℝ) + 1) * h) :
    ∃ side : Fin 4, t ∈ sideInterval h k side := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hgt hle
    rcases le_total t ((2 * (k : ℝ)) * h) with hmid | hmid
    · exact ⟨2, by simp [sideInterval, hgt.le, hmid]⟩
    · exact ⟨3, by simp [sideInterval, hmid, hle]⟩
  · rw [abs_of_neg ht0] at hgt hle
    rcases le_total t (-(2 * (k : ℝ)) * h) with hmid | hmid
    · exact ⟨0, by simp only [sideInterval, Fin.val_zero, Set.mem_Icc]; constructor <;> linarith⟩
    · exact ⟨1, by simp only [sideInterval, Fin.val_one, Set.mem_Icc]; constructor <;> linarith⟩

private def gridInterval (h : ℝ) (k : ℕ) (m : Fin (4 * k + 2)) : Set ℝ :=
  Set.Icc ((-(2 * (k : ℝ) + 1) + (m.1 : ℝ)) * h) ((-(2 * (k : ℝ) + 1) + (m.1 : ℝ) + 1) * h)

private lemma abs_sub_le_of_mem_gridInterval {h : ℝ} {k : ℕ} (m : Fin (4 * k + 2)) {u v : ℝ}
    (hu : u ∈ gridInterval h k m) (hv : v ∈ gridInterval h k m) : |u - v| ≤ h := by
  simp only [gridInterval, Set.mem_Icc] at hu hv
  rw [abs_le]; constructor <;> linarith

private lemma exists_mem_gridInterval {h : ℝ} (hh : 0 < h) {k : ℕ} {t : ℝ}
    (ht : |t| ≤ (2 * (k : ℝ) + 1) * h) : ∃ m : Fin (4 * k + 2), t ∈ gridInterval h k m := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  let x : ℝ := t / h + (2 * (k : ℝ) + 1)
  have hx0 : 0 ≤ x := by
    have h1 : -(2 * (k : ℝ) + 1) ≤ t / h := (le_div_iff₀ hh).mpr (by linarith)
    linarith
  have hx_top : x ≤ 4 * (k : ℝ) + 2 := by
    have h1 : t / h ≤ 2 * (k : ℝ) + 1 := (div_le_iff₀ hh).mpr ht_hi
    linarith
  let m₀ : ℕ := min (Nat.floor x) (4 * k + 1)
  refine ⟨⟨m₀, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
  have hm_bounds : (m₀ : ℝ) ≤ x ∧ x ≤ (m₀ : ℝ) + 1 := by
    rcases le_or_gt (Nat.floor x) (4 * k + 1) with hfl | hfl
    · have hm_eq : m₀ = Nat.floor x := min_eq_left hfl
      rw [hm_eq]
      exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
    · have hm_eq : m₀ = 4 * k + 1 := min_eq_right hfl.le
      have hge : ((4 * k + 2 : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast (by omega : 4 * k + 2 ≤ Nat.floor x) :
          ((4 * k + 2 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ)).trans (Nat.floor_le hx0)
      rw [hm_eq]; push_cast at hge ⊢; constructor <;> linarith
  have ht_eq : t = (-(2 * (k : ℝ) + 1) + x) * h := by
    dsimp only [x]; field_simp [hh.ne']; ring
  simp only [gridInterval, Set.mem_Icc]
  rw [ht_eq]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [hm_bounds.1]) hh.le,
    mul_le_mul_of_nonneg_right (by linarith [hm_bounds.2]) hh.le⟩

private abbrev ShellBoxIndex (s k : ℕ) : Type :=
  Σ i₀ : Fin s, Fin 4 × (↥(Finset.univ.erase i₀) → Fin (4 * k + 2))

private lemma card_shellBoxIndex (s k : ℕ) :
    Fintype.card (ShellBoxIndex s k) = 4 * s * (4 * k + 2) ^ (s - 1) := by
  classical
  simp only [ShellBoxIndex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_coe]
  have hsum : (∑ i₀ : Fin s, 4 * (4 * k + 2) ^ (Finset.univ.erase i₀).card) =
      ∑ _i₀ : Fin s, 4 * (4 * k + 2) ^ (s - 1) :=
    Finset.sum_congr rfl fun i₀ _ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring

private def shellBox {s : ℕ} (P : EuclideanSpace ℝ (Fin s)) (h : ℝ) (k : ℕ)
    (b : ShellBoxIndex s k) : Set (EuclideanSpace ℝ (Fin s)) :=
  {z | z b.1 - P b.1 ∈ sideInterval h k b.2.1 ∧
    ∀ i : ↥(Finset.univ.erase b.1), z i.1 - P i.1 ∈ gridInterval h k (b.2.2 i)}

private lemma mem_closedInfCube_of_mem_shellBox {s : ℕ} {P u v : EuclideanSpace ℝ (Fin s)}
    {h : ℝ} {k : ℕ} {b : ShellBoxIndex s k} (hu : u ∈ shellBox P h k b)
    (hv : v ∈ shellBox P h k b) : u ∈ closedInfCube v h := fun i ↦ by
  rw [show u i - v i = (u i - P i) - (v i - P i) by ring]
  by_cases hi : i = b.1
  · subst hi; exact abs_sub_le_of_mem_sideInterval b.2.1 hu.1 hv.1
  · let i' : ↥(Finset.univ.erase b.1) := ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    exact abs_sub_le_of_mem_gridInterval (b.2.2 i') (hu.2 i') (hv.2 i')

/-- **$L^\infty$-boundary shell packing bound**: for $h = \mathrm{msMeshParam}(\Omega, \sigma) > 0$,
every shell $k$ around $P$ contains at most $4 s (4 k + 2)^{s - 1} M$ stencils. -/
theorem card_msShell_le {s : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin s))} {X : Finset (EuclideanSpace ℝ (Fin s))}
    (hX_sub : (X : Set (EuclideanSpace ℝ (Fin s))) ⊆ Ω)
    {σ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hσX : ∀ j, σ j ⊆ X)
    (hh : 0 < msMeshParam Ω σ) (P : EuclideanSpace ℝ (Fin s)) (k : ℕ) :
    (msShell Ω σ P k).card ≤ 4 * s * (4 * k + 2) ^ (s - 1) * msOverlapCount Ω σ := by
  classical
  let h := msMeshParam Ω σ
  let Jbox (b : ShellBoxIndex s k) : Finset κ :=
    (msShell Ω σ P k).filter fun j ↦
      (shellBox P h k b ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty
  have hcov_shell : msShell Ω σ P k ⊆ Finset.univ.biUnion Jbox := fun j hj ↦ by
    have hj_mem := hj
    rw [msShell_def, Finset.mem_filter] at hj_mem
    obtain ⟨-, hnot_in, y, hy_out, hy_j⟩ := hj_mem
    have hy_not : y ∉ closedInfCube P ((2 * (k : ℝ) - 1) * h) := fun hm ↦
      hnot_in ⟨y, hm, hy_j⟩
    rw [mem_closedInfCube_iff, not_forall] at hy_not
    obtain ⟨i₀, hi₀⟩ := hy_not
    obtain ⟨side, hside⟩ := exists_mem_sideInterval (not_le.mp hi₀) (hy_out i₀)
    have hgrid : ∀ i : ↥(Finset.univ.erase i₀),
        ∃ m : Fin (4 * k + 2), y i.1 - P i.1 ∈ gridInterval h k m :=
      fun i ↦ exists_mem_gridInterval hh (hy_out i.1)
    choose mfun hmfun using hgrid
    let b : ShellBoxIndex s k := ⟨i₀, (side, mfun)⟩
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨hj, y, ?_, hy_j⟩⟩
    exact ⟨hside, hmfun⟩
  have hcard_box : ∀ b : ShellBoxIndex s k, (Jbox b).card ≤ msOverlapCount Ω σ := fun b ↦ by
    rcases (Jbox b).eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨-, q₀, hq₀_box, hq₀_j₀⟩ := Finset.mem_filter.mp hj₀
      have hq₀_Ω : q₀ ∈ Ω := hX_sub (hσX j₀ hq₀_j₀)
      have hsub_ov : Jbox b ⊆ Finset.univ.filter (fun j : κ ↦
          (closedInfCube q₀ h ∩ (σ j : Set (EuclideanSpace ℝ (Fin s)))).Nonempty) :=
        fun j hj ↦ by
          obtain ⟨-, y, hy_box, hy_j⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, y, mem_closedInfCube_of_mem_shellBox hy_box hq₀_box, hy_j⟩
      exact (Finset.card_le_card hsub_ov).trans (card_filter_le_msOverlapCount σ hq₀_Ω)
  calc (msShell Ω σ P k).card
      ≤ (Finset.univ.biUnion Jbox).card := Finset.card_le_card hcov_shell
    _ ≤ ∑ b : ShellBoxIndex s k, (Jbox b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : ShellBoxIndex s k, msOverlapCount Ω σ := Finset.sum_le_sum fun b _ ↦ hcard_box b
    _ = 4 * s * (4 * k + 2) ^ (s - 1) * msOverlapCount Ω σ := by
        rw [Finset.sum_const, Finset.card_univ, card_shellBoxIndex s k, smul_eq_mul]

end ShellPacking

end Papers.arxiv_2307_07203

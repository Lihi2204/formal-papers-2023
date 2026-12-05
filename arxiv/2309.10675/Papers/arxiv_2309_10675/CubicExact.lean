module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2309_10675.Cubic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
/-!
# Cubic Discriminant Characterization and Minkowski Sum Decomposition
Formalizes the cubic discriminant positivity characterization and $\mathcal{GB} + \mathcal{GB} =
\mathcal{P}$ from Harris and Parrilo, *Improved Nonnegativity Testing in the Bernstein Basis via
Geometric Means* (`arXiv:2309.10675v1`), under standard Lean axioms.
## Main declarations
`discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq`, `exists_complex_roots_discr_eq`, `cubicDiscr`,
`cubicDiscr_eq_bernsteinCoeff`, `instTopologicalSpaceDegreeLE`, `bernsteinHomeomorph`,
`mem_interior_cubicNB_iff`, `mem_interior_cubicP_iff`, `cubicDiscrPos`, `cubicDiscrNonneg`,
`forall_Icc_eval_pos_iff_bernsteinCoeff`, `interior_cubicP_eq_cubicDiscrPos_union_interior_cubicNB`,
`closure_cubicDiscrPos_ssubset_cubicDiscrNonneg`, `cubicP_ne_cubicDiscrNonneg_union_cubicNB`,
`exampleR`, `exampleSPrinted`, `exampleS`, `cubicConeS_add_cubicConeT`, `cubicGB_add_cubicGB`.
## Source correspondence
- `sections/cubic-exact.tex` (L4–18, 45, Def. 6 `\label{eqn:discdef}`, Example 1):
  `discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq`, `exists_complex_roots_discr_eq`, `cubicOfPoly`,
  `cubicDiscr`, `cubicDiscr_eq_polynomial_discr`, `cubicDiscr_eq_prod_three_roots`,
  `cubicDiscr_eq_zero_iff_not_roots_nodup`, `cubicDiscr_eq_bernsteinCoeff`.
- `sections/cubic-exact.tex` (L49–53, Theorem 2 `\label{thm:exactcubic}`),
  `appendix/cubicexact-proofs.tex` (L6–14, 65): `mem_interior_cubicNB_iff`,
  `mem_interior_cubicP_iff`, `cubicDiscrPos`, `cubicDiscrNonneg`,
  `forall_Icc_eval_pos_iff_bernsteinCoeff`,
  `interior_cubicP_eq_cubicDiscrPos_union_interior_cubicNB`.
- `sections/cubic-exact.tex` (L36, L50 Footnote 2, L54–63): `exampleR_properties`,
  `exampleR_notMem_closure_cubicDiscrPos`, `closure_cubicDiscrPos_ssubset_cubicDiscrNonneg`,
  `cubicP_not_subset_cubicDiscrNonneg`, `cubicP_ne_cubicDiscrNonneg_union_cubicNB`,
  `exampleSPrinted_counterexample`, `exampleS_properties`.
- `sections/minkowski_sum.tex` (L1–21, Proposition 2): `cubicConeS`,
  `cubicConeT`, `cubicConeS_subset_cubicGB`, `cubicConeT_subset_cubicGB`,
  `cubicConeS_add_cubicConeT`, `cubicGB_add_cubicGB`.
## Formalization Notes
`sections/cubic-exact.tex` (L61–63, Example 3 `\label{example:strictinterior2}`) prints
$s = (1 - x)^3 - 6 x (1 - x)^2 + 3 x^2 (1 - x) = (1 - x)(1 - 4 x)^2$. Since $b_{3, 2}(x) =
3 x^2 (1 - x)$, both $(-2, 3)$ in `tikz-plots/nb_d2.tex` (L49) and $(1 - x)(1 - 4 x)^2$ equal
$(1 - x)^3 - 6 x (1 - x)^2 + 9 x^2 (1 - x)$ (`exampleS`, `exampleS_properties`); $+ 3 x^2 (1 - x)$
(`exampleSPrinted`) gives $-1 / 4 < 0$ at $1 / 2$ with $D = 216$ (`exampleSPrinted_counterexample`).
-/
namespace Papers.arxiv_2309_10675
public section
noncomputable section
open Polynomial
open scoped Pointwise
/-! ### 1. Polynomial and Cubic Discriminant in the Bernstein Basis -/
/-- Vandermonde product formula $D(p) = a_n^{2 n - 2} \prod_{i < j} (\alpha_i - \alpha_j)^2$. -/
theorem discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq {p : ℝ[X]}
    {α : Fin p.natDegree → ℂ} (hα : p.IsRootEnumeration α) :
    (p.discr : ℂ) = (p.leadingCoeff : ℂ) ^ (2 * p.natDegree - 2) *
      ∏ i : Fin p.natDegree, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
  simpa using Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hα
/-- Splitting of $p \in \mathbb{R}[X]$ over $\mathbb{C}$ with Vandermonde discriminant formula. -/
theorem exists_complex_roots_discr_eq (p : ℝ[X]) :
    ∃ α : Fin p.natDegree → ℂ, p.IsRootEnumeration α ∧
      p.map (algebraMap ℝ ℂ) = Polynomial.C (p.leadingCoeff : ℂ) *
        ∏ i : Fin p.natDegree, (X - Polynomial.C (α i)) ∧
      (p.discr : ℂ) = (p.leadingCoeff : ℂ) ^ (2 * p.natDegree - 2) *
        ∏ i : Fin p.natDegree, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree = Fintype.card (Fin p.natDegree) := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
      Fintype.card_fin]
  obtain ⟨α, hα⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hdeg).mpr
    (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ)))
  exact ⟨α, hα, by simpa using hα.map_eq_C_mul_prod_X_sub_C,
    discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hα⟩
/-- Associated formal cubic record `(p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0)` of $p$. -/
def cubicOfPoly (p : ℝ[X]) : Cubic ℝ := ⟨p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0⟩
/-- Definitional unfolding of `cubicOfPoly`. -/
lemma cubicOfPoly_def (p : ℝ[X]) : cubicOfPoly p = ⟨p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0⟩ :=
  by rfl
/-- Converting `cubicOfPoly p` back to $\mathbb{R}[X]$ recovers $p$ whenever $\deg p \le 3$. -/
theorem toPoly_cubicOfPoly {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    (cubicOfPoly p).toPoly = p := by
  have hdeg := (mem_degreeLE_iff_natDegree_le 3 p).mp hp; ext n; rcases le_or_gt n 3 with hn | hn
  · interval_cases n <;>
      simp [cubicOfPoly_def, Cubic.coeff_eq_d, Cubic.coeff_eq_c, Cubic.coeff_eq_b, Cubic.coeff_eq_a]
  · rw [Cubic.coeff_eq_zero hn, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
/-- The cubic discriminant form $D(p)$ on $\mathbb{R}_3[x]$, defined via `Cubic.discr`. -/
def cubicDiscr (p : ℝ[X]) : ℝ := (cubicOfPoly p).discr
/-- Definitional unfolding of `cubicDiscr`. -/
lemma cubicDiscr_def (p : ℝ[X]) : cubicDiscr p = (cubicOfPoly p).discr := by rfl
private lemma cubicOfPoly_a_ne_zero {p : ℝ[X]} (hp : p.degree = 3) : (cubicOfPoly p).a ≠ 0 := by
  have hnd : p.natDegree = 3 := Polynomial.natDegree_eq_of_degree_eq_some hp
  rw [cubicOfPoly_def, ← hnd, ← Polynomial.leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
/-- When $\deg p = 3$, `cubicDiscr p` coincides with `Polynomial.discr p`. -/
theorem cubicDiscr_eq_polynomial_discr {p : ℝ[X]} (hp : p.degree = 3) : cubicDiscr p = p.discr := by
  rw [cubicDiscr_def, ← Cubic.toPoly_discr (cubicOfPoly_a_ne_zero hp),
    toPoly_cubicOfPoly (Polynomial.mem_degreeLE.mpr hp.le)]
/-- Root-difference formula $D(p) = a_3^4 \prod_{i < j} (\alpha_i - \alpha_j)^2$ for cubics. -/
theorem cubicDiscr_eq_prod_three_roots {p : ℝ[X]} (hp : p.degree = 3) {α₁ α₂ α₃ : ℂ}
    (hroots : (Cubic.map (algebraMap ℝ ℂ) (cubicOfPoly p)).roots = {α₁, α₂, α₃}) :
    (cubicDiscr p : ℂ) =
      (p.coeff 3 : ℂ) ^ 4 * ((α₁ - α₂) ^ 2 * (α₁ - α₃) ^ 2 * (α₂ - α₃) ^ 2) := by
  have h := Cubic.discr_eq_prod_three_roots (φ := algebraMap ℝ ℂ) (cubicOfPoly_a_ne_zero hp) hroots
  rw [cubicDiscr_def, show ((cubicOfPoly p).discr : ℂ) = (algebraMap ℝ ℂ) (cubicOfPoly p).discr
    from rfl, h, show ((algebraMap ℝ ℂ) (cubicOfPoly p).a) = (p.coeff 3 : ℂ) from rfl]; ring
/-- When $\deg p = 3$, `cubicDiscr p = 0` iff $p$ has a repeated complex root. -/
theorem cubicDiscr_eq_zero_iff_not_roots_nodup {p : ℝ[X]} (hp : p.degree = 3) :
    cubicDiscr p = 0 ↔ ¬ (Cubic.map (algebraMap ℝ ℂ) (cubicOfPoly p)).roots.Nodup := by
  rw [cubicDiscr_def]
  simpa [not_iff_not] using (Cubic.discr_ne_zero_iff_roots_nodup (cubicOfPoly_a_ne_zero hp)
    (IsAlgClosed.splits ((cubicOfPoly p).toPoly.map (algebraMap ℝ ℂ)))).not
/-- Explicit Bernstein-basis formula for the cubic discriminant on $\mathbb{R}_3[x]$. -/
theorem cubicDiscr_eq_bernsteinCoeff {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    cubicDiscr p = -27 * (-3 * bernsteinCoeff 3 p 1 ^ 2 * bernsteinCoeff 3 p 2 ^ 2 +
      4 * bernsteinCoeff 3 p 0 * bernsteinCoeff 3 p 2 ^ 3 +
      4 * bernsteinCoeff 3 p 1 ^ 3 * bernsteinCoeff 3 p 3 -
      6 * bernsteinCoeff 3 p 0 * bernsteinCoeff 3 p 1 *
        bernsteinCoeff 3 p 2 * bernsteinCoeff 3 p 3 +
      bernsteinCoeff 3 p 0 ^ 2 * bernsteinCoeff 3 p 3 ^ 2) := by
  let b₀ := bernsteinCoeff 3 p 0; let b₁ := bernsteinCoeff 3 p 1
  let b₂ := bernsteinCoeff 3 p 2; let b₃ := bernsteinCoeff 3 p 3
  have hcubic : cubicOfPoly p =
      ⟨b₃ - 3 * b₂ + 3 * b₁ - b₀, 3 * (b₂ - 2 * b₁ + b₀), 3 * (b₁ - b₀), b₀⟩ := by
    rw [← Cubic.toPoly_injective, toPoly_cubicOfPoly hp, Cubic.toPoly]; conv_lhs =>
      rw [cubic_eq_sum_bernsteinCoeff hp]
    dsimp only [b₀, b₁, b₂, b₃]; simp only [map_sub, map_add, map_mul, map_ofNat]; ring
  rw [cubicDiscr_def, hcubic, Cubic.discr]; dsimp only [b₀, b₁, b₂, b₃]; ring
private def mkCubic (b₀ b₁ b₂ b₃ : ℝ) : ℝ[X] :=
  ∑ i : Fin 4, (![b₀, b₁, b₂, b₃] : Fin 4 → ℝ) i • bernsteinPolynomial ℝ 3 i.1
private lemma mkCubic_mem (b₀ b₁ b₂ b₃ : ℝ) : mkCubic b₀ b₁ b₂ b₃ ∈ Polynomial.degreeLE ℝ 3 :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bernsteinPolynomial_mem_degreeLE 3 i.1)
@[simp] private lemma coeff_mkCubic_0 (a b c d : ℝ) : bernsteinCoeff 3 (mkCubic a b c d) 0 = a :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![a, b, c, d] 0
@[simp] private lemma coeff_mkCubic_1 (a b c d : ℝ) : bernsteinCoeff 3 (mkCubic a b c d) 1 = b :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![a, b, c, d] 1
@[simp] private lemma coeff_mkCubic_2 (a b c d : ℝ) : bernsteinCoeff 3 (mkCubic a b c d) 2 = c :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![a, b, c, d] 2
@[simp] private lemma coeff_mkCubic_3 (a b c d : ℝ) : bernsteinCoeff 3 (mkCubic a b c d) 3 = d :=
  bernsteinCoeff_sum_bernsteinPolynomial 3 ![a, b, c, d] 3
private lemma eval_mkCubic (b₀ b₁ b₂ b₃ x : ℝ) :
    (mkCubic b₀ b₁ b₂ b₃).eval x = b₀ * (1 - x) ^ 3 + b₁ * (3 * x * (1 - x) ^ 2) +
      b₂ * (3 * x ^ 2 * (1 - x)) + b₃ * x ^ 3 := by
  simp [mkCubic, Fin.sum_univ_four, bernsteinPolynomial_three_zero, bernsteinPolynomial_three_one,
    bernsteinPolynomial_three_two, bernsteinPolynomial_three_three]
/-! ### 2. Canonical Topology on $\mathbb{R}_d[x]$ and Interiors -/
/-- Canonical product topology on `Polynomial.degreeLE ℝ d` induced by `degreeLEEquivFin d`. -/
scoped instance instTopologicalSpaceDegreeLE (d : ℕ) :
    TopologicalSpace (Polynomial.degreeLE ℝ d) :=
  TopologicalSpace.induced (degreeLEEquivFin d) inferInstance
/-- Matching scoped topology instance on `Polynomial.degreeLE ℝ 3`. -/
scoped instance instTopologicalSpaceDegreeLEThree :
    TopologicalSpace (Polynomial.degreeLE ℝ 3) := instTopologicalSpaceDegreeLE 3
/-- Inducing the topology along `degreeLEEquivFin d` agrees with `(bernsteinBasis d).equivFun`. -/
theorem instTopologicalSpaceDegreeLE_eq_induced_bernsteinBasis (d : ℕ) :
    instTopologicalSpaceDegreeLE d =
      TopologicalSpace.induced (bernsteinBasis d).equivFun inferInstance := by
  let e := (degreeLEEquivFin d).symm.trans (bernsteinBasis d).equivFun
  ext s; rw [isOpen_induced_iff, isOpen_induced_iff]; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨e.symm ⁻¹' u, hu.preimage e.symm.toLinearMap.continuous_of_finiteDimensional, ?_⟩
    ext q; change e.symm ((bernsteinBasis d).equivFun q) ∈ u ↔ degreeLEEquivFin d q ∈ u
    rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      (bernsteinBasis d).equivFun.symm_apply_apply]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨e ⁻¹' v, hv.preimage e.toLinearMap.continuous_of_finiteDimensional, ?_⟩
    ext q; change e (degreeLEEquivFin d q) ∈ v ↔ (bernsteinBasis d).equivFun q ∈ v
    rw [LinearEquiv.trans_apply, (degreeLEEquivFin d).symm_apply_apply]
/-- Homeomorphism between `Polynomial.degreeLE ℝ d` and `Fin (d + 1) → ℝ` via Bernstein coords. -/
def bernsteinHomeomorph (d : ℕ) : Polynomial.degreeLE ℝ d ≃ₜ (Fin (d + 1) → ℝ) where
  toEquiv := (bernsteinBasis d).equivFun.toEquiv
  continuous_toFun := continuous_def.mpr fun u hu ↦ by
    change @IsOpen _ (instTopologicalSpaceDegreeLE d) ((bernsteinBasis d).equivFun ⁻¹' u)
    rw [instTopologicalSpaceDegreeLE_eq_induced_bernsteinBasis d, isOpen_induced_iff]
    exact ⟨u, hu, rfl⟩
  continuous_invFun := continuous_def.mpr fun s hs ↦ by
    have hs' : @IsOpen _ (instTopologicalSpaceDegreeLE d) s := hs
    rw [instTopologicalSpaceDegreeLE_eq_induced_bernsteinBasis d, isOpen_induced_iff] at hs'
    obtain ⟨u, hu, rfl⟩ := hs'; convert hu using 1
    ext x; exact Iff.of_eq (congrArg (· ∈ u) ((bernsteinBasis d).equivFun.apply_symm_apply x))
/-- Coordinate evaluation of `bernsteinHomeomorph` as `bernsteinCoeff`. -/
@[simp] theorem bernsteinHomeomorph_apply (d : ℕ) (p : Polynomial.degreeLE ℝ d)
    (i : Fin (d + 1)) : bernsteinHomeomorph d p i = bernsteinCoeff d p.1 i.1 := by
  change (bernsteinBasis d).equivFun p i = bernsteinCoeff d p.1 i.1
  rw [Module.Basis.equivFun_apply, bernsteinCoeff_fin p.2 i]
/-- Membership in $\mathcal{NB}^\circ$ holds iff all four Bernstein coefficients are positive. -/
theorem mem_interior_cubicNB_iff {p : Polynomial.degreeLE ℝ 3} :
    p ∈ interior {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicNB} ↔
      ∀ i : Fin 4, 0 < bernsteinCoeff 3 p.1 i.1 := by
  let h : Polynomial.degreeLE ℝ 3 ≃ₜ (Fin 4 → ℝ) := bernsteinHomeomorph 3
  have himg : {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicNB} =
      h ⁻¹' {c : Fin 4 → ℝ | ∀ i : Fin 4, 0 ≤ c i} := by
    ext q; simp [h, bernsteinHomeomorph_apply 3 q, mem_cubicNB_iff]
  rw [himg, ← h.preimage_interior, Set.mem_preimage]; constructor
  · intro hp i
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    let c' : Fin 4 → ℝ := Function.update (h p) i (h p i - ε / 2)
    have hc'_nn : 0 ≤ c' i := hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro j; by_cases hij : j = i
      · subst hij; simp only [c', Function.update_self, Real.dist_eq]
        rw [show h p j - ε / 2 - h p j = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · simp [c', hij, hε]) i
    simp only [c', Function.update_self] at hc'_nn
    linarith [show h p i = bernsteinCoeff 3 p.1 i.1 from bernsteinHomeomorph_apply 3 p i]
  · intro hp
    refine mem_interior.mpr ⟨{c : Fin 4 → ℝ | ∀ i : Fin 4, 0 < c i}, fun _ hc i ↦ (hc i).le, ?_,
      fun i ↦ by simpa [h, bernsteinHomeomorph_apply 3 p i] using hp i⟩
    rw [show {c : Fin 4 → ℝ | ∀ i : Fin 4, 0 < c i} =
      ⋂ i : Fin 4, (fun c : Fin 4 → ℝ ↦ c i) ⁻¹' Set.Ioi 0 by ext c; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
/-- Membership in $\mathcal{P}^\circ$ holds iff $p(x) > 0$ for every $x \in [0, 1]$. -/
theorem mem_interior_cubicP_iff {p : Polynomial.degreeLE ℝ 3} :
    p ∈ interior {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicP} ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < p.1.eval x := by
  let h : Polynomial.degreeLE ℝ 3 ≃ₜ (Fin 4 → ℝ) := bernsteinHomeomorph 3; constructor
  · intro hp x hx
    have himg : {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicP} =
        h ⁻¹' {c : Fin 4 → ℝ | (h.symm c).1 ∈ cubicP} := by ext q; simp
    rw [himg, ← h.preimage_interior, Set.mem_preimage, mem_interior_iff_mem_nhds] at hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hp
    have hC_mem : Polynomial.C (ε / 2) ∈ Polynomial.degreeLE ℝ 3 :=
      (mem_degreeLE_iff_natDegree_le 3 _).mpr (by simp)
    let q : Polynomial.degreeLE ℝ 3 := ⟨p.1 - Polynomial.C (ε / 2), Submodule.sub_mem _ p.2 hC_mem⟩
    have hq_ball : h q ∈ Metric.ball (h p) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
      rw [Real.dist_eq, bernsteinHomeomorph_apply 3 q i, bernsteinHomeomorph_apply 3 p i,
        bernsteinCoeff_sub p.2 hC_mem, bernsteinCoeff_C 3 (ε / 2) (Int.natCast_nonneg i.1)
          (by omega), show bernsteinCoeff 3 p.1 i.1 - ε / 2 - bernsteinCoeff 3 p.1 i.1 = -(ε / 2)
          by ring, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hq_eval := (mem_cubicP_iff.mp (by simpa using hball hq_ball : q.1 ∈ cubicP)).2 x hx
    simp only [q, Polynomial.eval_sub, Polynomial.eval_C] at hq_eval; linarith
  · intro hp
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr zero_le_one) p.1.continuous.continuousOn
    let m : ℝ := p.1.eval x₀; have hm_pos : 0 < m := hp x₀ hx₀
    refine mem_interior.mpr ⟨h ⁻¹' Metric.ball (h p) m, fun q hq ↦ ?_,
      Metric.isOpen_ball.preimage h.continuous, Metric.mem_ball_self hm_pos⟩
    rw [Set.mem_ofPred_eq, mem_cubicP_iff]; refine ⟨q.2, fun x hx ↦ ?_⟩
    have hpoly : ∑ i : Fin 4, bernsteinPolynomial ℝ 3 i.1 = 1 := by
      rw [Fin.sum_univ_eq_sum_range (bernsteinPolynomial ℝ 3), bernsteinPolynomial.sum]
    have hsum_one : ∑ i : Fin 4, (bernsteinPolynomial ℝ 3 i.1).eval x = 1 := by
      simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval x) hpoly
    have hcoeff_ge (i : Fin 4) : bernsteinCoeff 3 p.1 i.1 - m ≤ bernsteinCoeff 3 q.1 i.1 := by
      have hdist := (dist_pi_lt_iff hm_pos).mp (Metric.mem_ball.mp hq) i
      rw [Real.dist_eq, bernsteinHomeomorph_apply 3 q i, bernsteinHomeomorph_apply 3 p i] at hdist
      linarith [(abs_lt.mp hdist).1]
    have hle : ∑ i : Fin 4, (bernsteinCoeff 3 p.1 i.1 - m) * (bernsteinPolynomial ℝ 3 i.1).eval x ≤
        ∑ i : Fin 4, bernsteinCoeff 3 q.1 i.1 * (bernsteinPolynomial ℝ 3 i.1).eval x :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoeff_ge i)
        (Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2)
    rw [eval_eq_sum_bernsteinCoeff q.2 x]
    have hlhs : ∑ i : Fin 4, (bernsteinCoeff 3 p.1 i.1 - m) * (bernsteinPolynomial ℝ 3 i.1).eval x =
        p.1.eval x - m := by
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← eval_eq_sum_bernsteinCoeff p.2 x,
        ← Finset.mul_sum, hsum_one, mul_one]
    linarith [hle, hlhs, show m ≤ p.1.eval x from hmin hx]
/-! ### 3. Discriminant Sets $\mathcal{D}^>, \mathcal{D}^\ge$ and Interior Positivity -/
/-- Strict discriminant set $\mathcal{D}^>$ ($p_0, p_3 > 0$ and $-D(p) > 0$). -/
def cubicDiscrPos : Set ℝ[X] := {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
  0 < bernsteinCoeff 3 p 0 ∧ 0 < bernsteinCoeff 3 p 3 ∧ 0 < -cubicDiscr p}
/-- Definitional unfolding of `cubicDiscrPos`. -/
lemma cubicDiscrPos_def : cubicDiscrPos = {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
    0 < bernsteinCoeff 3 p 0 ∧ 0 < bernsteinCoeff 3 p 3 ∧ 0 < -cubicDiscr p} := by rfl
/-- Membership characterization for `cubicDiscrPos`. -/
@[simp, grind =] theorem mem_cubicDiscrPos_iff {p : ℝ[X]} : p ∈ cubicDiscrPos ↔
    p ∈ Polynomial.degreeLE ℝ 3 ∧ 0 < bernsteinCoeff 3 p 0 ∧ 0 < bernsteinCoeff 3 p 3 ∧
      0 < -cubicDiscr p := by rfl
/-- Nonnegative discriminant set $\mathcal{D}^\ge$ ($p_0, p_3 \ge 0$ and $-D(p) \ge 0$). -/
def cubicDiscrNonneg : Set ℝ[X] := {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
  0 ≤ bernsteinCoeff 3 p 0 ∧ 0 ≤ bernsteinCoeff 3 p 3 ∧ 0 ≤ -cubicDiscr p}
/-- Definitional unfolding of `cubicDiscrNonneg`. -/
lemma cubicDiscrNonneg_def : cubicDiscrNonneg = {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
    0 ≤ bernsteinCoeff 3 p 0 ∧ 0 ≤ bernsteinCoeff 3 p 3 ∧ 0 ≤ -cubicDiscr p} := by rfl
/-- Membership characterization for `cubicDiscrNonneg`. -/
@[simp, grind =] theorem mem_cubicDiscrNonneg_iff {p : ℝ[X]} : p ∈ cubicDiscrNonneg ↔
    p ∈ Polynomial.degreeLE ℝ 3 ∧ 0 ≤ bernsteinCoeff 3 p 0 ∧ 0 ≤ bernsteinCoeff 3 p 3 ∧
      0 ≤ -cubicDiscr p := by rfl
private def homogG (p₀ p₁ p₂ p₃ t : ℝ) : ℝ := p₃ * t ^ 3 + 3 * p₂ * t ^ 2 + 3 * p₁ * t + p₀
private def redDiscr (p₀ p₁ p₂ p₃ : ℝ) : ℝ :=
  p₀ ^ 2 * p₃ ^ 2 - 6 * p₀ * p₁ * p₂ * p₃ + 4 * p₁ ^ 3 * p₃ + 4 * p₀ * p₂ ^ 3 - 3 * p₁ ^ 2 * p₂ ^ 2
private lemma neg_cubicDiscr_eq_mul_redDiscr {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    -cubicDiscr p = 27 * redDiscr (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 1)
      (bernsteinCoeff 3 p 2) (bernsteinCoeff 3 p 3) := by
  rw [cubicDiscr_eq_bernsteinCoeff hp, redDiscr]; ring
private lemma forall_Icc_eval_pos_iff_homogG {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval x) ↔ 0 < bernsteinCoeff 3 p 0 ∧ 0 < bernsteinCoeff 3 p 3 ∧
      ∀ t : ℝ, 0 < t → 0 < homogG (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 1)
        (bernsteinCoeff 3 p 2) (bernsteinCoeff 3 p 3) t := by
  have heval (x : ℝ) : p.eval x = bernsteinCoeff 3 p 0 * (1 - x) ^ 3 +
      bernsteinCoeff 3 p 1 * (3 * x * (1 - x) ^ 2) +
      bernsteinCoeff 3 p 2 * (3 * x ^ 2 * (1 - x)) + bernsteinCoeff 3 p 3 * x ^ 3 := by
    conv_lhs => rw [cubic_eq_sum_bernsteinCoeff hp]; simp
  refine ⟨fun hpos ↦ ⟨by simpa [heval 0] using hpos 0 ⟨le_rfl, zero_le_one⟩,
    by simpa [heval 1] using hpos 1 ⟨zero_le_one, le_rfl⟩, fun t ht ↦ ?_⟩, ?_⟩
  · have hgt := hpos (t / (1 + t))
      ⟨div_nonneg ht.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    rw [show homogG (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 1) (bernsteinCoeff 3 p 2)
      (bernsteinCoeff 3 p 3) t = (1 + t) ^ 3 * p.eval (t / (1 + t)) by
        rw [heval, homogG]; field_simp [show (1 + t : ℝ) ≠ 0 by linarith]; ring]
    exact mul_pos (pow_pos (by linarith) 3) hgt
  · rintro ⟨hp₀, hp₃, hg⟩ x hx; rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simpa [heval 0] using hp₀
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simpa [heval 1] using hp₃
      · rw [show p.eval x = (1 - x) ^ 3 * homogG (bernsteinCoeff 3 p 0) (bernsteinCoeff 3 p 1)
            (bernsteinCoeff 3 p 2) (bernsteinCoeff 3 p 3) (x / (1 - x)) by
          rw [heval, homogG]; field_simp [show (1 - x : ℝ) ≠ 0 by linarith]; ring]
        exact mul_pos (pow_pos (by linarith) 3) (hg _ (div_pos hx0 (by linarith)))
private lemma forall_pos_homogG_iff {p₀ p₁ p₂ p₃ : ℝ} (hp₀ : 0 < p₀) (hp₃ : 0 < p₃) :
    (∀ t : ℝ, 0 < t → 0 < homogG p₀ p₁ p₂ p₃ t) ↔ 0 < redDiscr p₀ p₁ p₂ p₃ ∨ (0 < p₁ ∧ 0 < p₂) := by
  rcases le_or_gt (p₂ ^ 2) (p₁ * p₃) with hH | hH
  · refine iff_of_true (fun t ht ↦ ?_) (Classical.by_cases Or.inr fun hpos ↦ Or.inl ?_)
    · have hid : p₃ * homogG p₀ p₁ p₂ p₃ t = t * ((p₃ * t + 3 / 2 * p₂) ^ 2 + 3 / 4 * p₂ ^ 2) +
          3 * t * (p₁ * p₃ - p₂ ^ 2) + p₀ * p₃ := by dsimp [homogG]; ring
      have hpos : 0 < p₃ * homogG p₀ p₁ p₂ p₃ t := by
        rw [hid]; nlinarith [sq_nonneg (p₃ * t + 3 / 2 * p₂), sq_nonneg p₂,
          mul_nonneg ht.le (sub_nonneg.mpr hH), mul_pos hp₀ hp₃]
      nlinarith
    · have hsyz : p₃ ^ 2 * redDiscr p₀ p₁ p₂ p₃ =
          (p₀ * p₃ ^ 2 - 3 * p₁ * p₂ * p₃ + 2 * p₂ ^ 3) ^ 2 + 4 * (p₁ * p₃ - p₂ ^ 2) ^ 3 := by
        dsimp [redDiscr]; ring
      rcases eq_or_lt_of_le hH with hH_eq | hH_lt
      · have hp₂_np : p₂ ≤ 0 := le_of_not_gt fun hp₂_pos ↦
          hpos ⟨by nlinarith [sq_pos_of_pos hp₂_pos], hp₂_pos⟩
        have hQ_eq : p₀ * p₃ ^ 2 - 3 * p₁ * p₂ * p₃ + 2 * p₂ ^ 3 = p₀ * p₃ ^ 2 - p₂ ^ 3 := by
          linear_combination 3 * p₂ * hH_eq
        have hQ_pos : 0 < p₀ * p₃ ^ 2 - 3 * p₁ * p₂ * p₃ + 2 * p₂ ^ 3 := by
          nlinarith [Odd.pow_nonpos (by decide : Odd 3) hp₂_np, mul_pos hp₀ (sq_pos_of_pos hp₃)]
        have hprod : 0 < p₃ ^ 2 * redDiscr p₀ p₁ p₂ p₃ := by
          rw [hsyz, show p₁ * p₃ - p₂ ^ 2 = 0 by linarith]; nlinarith [sq_pos_of_pos hQ_pos]
        nlinarith [sq_pos_of_pos hp₃]
      · have hprod : 0 < p₃ ^ 2 * redDiscr p₀ p₁ p₂ p₃ := by
          rw [hsyz]; nlinarith [sq_nonneg (p₀ * p₃ ^ 2 - 3 * p₁ * p₂ * p₃ + 2 * p₂ ^ 3),
            pow_pos (sub_pos.mpr hH_lt) 3]
        nlinarith [sq_pos_of_pos hp₃]
  · by_cases hnn : 0 ≤ p₁ ∧ 0 ≤ p₂
    · refine iff_of_true (fun t ht ↦ ?_) ?_
      · dsimp [homogG]; nlinarith [pow_pos ht 3, sq_nonneg t, mul_nonneg hnn.1 ht.le,
          mul_nonneg hnn.2 (sq_nonneg t)]
      · rcases eq_or_lt_of_le hnn.1 with rfl | hp₁_pos
        · refine Or.inl ?_; dsimp [redDiscr]
          nlinarith [pow_nonneg hnn.2 3, mul_pos (sq_pos_of_pos hp₀) (sq_pos_of_pos hp₃)]
        · exact Or.inr ⟨hp₁_pos, lt_of_le_of_ne hnn.2 fun h0 ↦ by rw [← h0] at hH; nlinarith⟩
    · rw [or_iff_left (fun h ↦ hnn ⟨h.1.le, h.2.le⟩)]
      let s := Real.sqrt (p₂ ^ 2 - p₁ * p₃)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hH)
      have hp₁p₃ : p₁ * p₃ = p₂ ^ 2 - s ^ 2 := by linarith [Real.sq_sqrt (sub_nonneg.mpr hH.le)]
      have hp₂_lt_s : p₂ < s := (lt_or_ge p₂ 0).elim (fun _ ↦ by linarith)
        fun hp₂_nn ↦ by nlinarith [lt_of_not_ge fun hp₁_nn ↦ hnn ⟨hp₁_nn, hp₂_nn⟩]
      let tp := (-p₂ + s) / p₃; let tm := (-p₂ - s) / p₃
      have htp_pos : 0 < tp := div_pos (by linarith) hp₃
      have hp₃_tp : p₃ * tp = -p₂ + s := mul_div_cancel₀ _ hp₃.ne'
      have hp₃_tm : p₃ * tm = -p₂ - s := mul_div_cancel₀ _ hp₃.ne'
      have hscale (a : ℝ) : p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ a = (p₃ * a) ^ 3 + 3 * p₂ * (p₃ * a) ^ 2 +
          3 * (p₂ ^ 2 - s ^ 2) * (p₃ * a) + p₀ * p₃ ^ 2 := by rw [← hp₁p₃]; dsimp [homogG]; ring
      have hg_tm_pos : 0 < homogG p₀ p₁ p₂ p₃ tm := by
        have h1 : p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ tm = p₀ * p₃ ^ 2 + (p₂ + s) ^ 2 * (2 * s - p₂) := by
          rw [hscale tm, hp₃_tm]; ring
        have hlhs : 0 < p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ tm := by
          rw [h1]; nlinarith [mul_pos hp₀ (sq_pos_of_pos hp₃), sq_nonneg (p₂ + s)]
        nlinarith [sq_pos_of_pos hp₃]
      have hprod_disc : (p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ tm) * (p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ tp) =
          p₃ ^ 2 * redDiscr p₀ p₁ p₂ p₃ := by
        have hrhs : p₃ ^ 2 * redDiscr p₀ p₁ p₂ p₃ = p₀ ^ 2 * p₃ ^ 4 -
            6 * p₀ * p₂ * p₃ ^ 2 * (p₁ * p₃) + 4 * (p₁ * p₃) ^ 3 + 4 * p₀ * p₂ ^ 3 * p₃ ^ 2 -
            3 * p₂ ^ 2 * (p₁ * p₃) ^ 2 := by dsimp [redDiscr]; ring
        rw [hscale tm, hscale tp, hp₃_tm, hp₃_tp, hrhs, hp₁p₃]; ring
      refine ⟨fun hall ↦ ?_, fun hdisc t ht ↦ ?_⟩
      · have hlhs := mul_pos (mul_pos (sq_pos_of_pos hp₃) hg_tm_pos)
          (mul_pos (sq_pos_of_pos hp₃) (hall tp htp_pos))
        rw [hprod_disc] at hlhs; nlinarith [sq_pos_of_pos hp₃]
      · have hg_tp_pos : 0 < homogG p₀ p₁ p₂ p₃ tp := by
          have hrhs := mul_pos (sq_pos_of_pos hp₃) hdisc; rw [← hprod_disc] at hrhs
          have hf1 := mul_pos (sq_pos_of_pos hp₃) hg_tm_pos
          have hf2 : 0 < p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ tp := by nlinarith
          nlinarith [sq_pos_of_pos hp₃]
        rcases le_or_gt tm t with ht_ge | ht_lt
        · have hdiff : p₃ ^ 2 * (homogG p₀ p₁ p₂ p₃ t - homogG p₀ p₁ p₂ p₃ tp) =
              (p₃ * t + p₂ - s) ^ 2 * (p₃ * t + p₂ + 2 * s) := by
            rw [mul_sub, hscale t, hscale tp, hp₃_tp]; ring
          have hnn_diff : 0 ≤ p₃ ^ 2 * (homogG p₀ p₁ p₂ p₃ t - homogG p₀ p₁ p₂ p₃ tp) := by
            rw [hdiff]; exact mul_nonneg (sq_nonneg _)
              (by linarith [mul_le_mul_of_nonneg_left ht_ge hp₃.le, hp₃_tm])
          nlinarith [sq_pos_of_pos hp₃]
        · have hmul_lt : p₃ * t < -p₂ - s := by linarith [mul_lt_mul_of_pos_left ht_lt hp₃, hp₃_tm]
          have hdecomp : p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ t = p₀ * p₃ ^ 2 +
              (p₃ * t) * ((p₂ + s) * (p₂ - 2 * s) + (p₃ * t + p₂ + s) * (p₃ * t + 2 * p₂ - s)) := by
            rw [hscale t]; ring
          have hlhs : 0 < p₃ ^ 2 * homogG p₀ p₁ p₂ p₃ t := by
            have hpt : 0 < p₃ * t := mul_pos hp₃ ht; rw [hdecomp]
            nlinarith [mul_pos hp₀ (sq_pos_of_pos hp₃),
              mul_pos_of_neg_of_neg (by linarith : p₂ + s < 0) (by linarith : p₂ - 2 * s < 0),
              mul_pos_of_neg_of_neg (by linarith : p₃ * t + p₂ + s < 0)
                (by linarith : p₃ * t + 2 * p₂ - s < 0)]
          nlinarith [sq_pos_of_pos hp₃]
/-- Quantifier-free Bernstein characterization of strict positivity on $[0, 1]$ for cubics. -/
theorem forall_Icc_eval_pos_iff_bernsteinCoeff {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval x) ↔
      0 < bernsteinCoeff 3 p 0 ∧ 0 < bernsteinCoeff 3 p 3 ∧
        (0 < bernsteinCoeff 3 p 0 ^ 2 * bernsteinCoeff 3 p 3 ^ 2 -
            6 * bernsteinCoeff 3 p 0 * bernsteinCoeff 3 p 1 *
              bernsteinCoeff 3 p 2 * bernsteinCoeff 3 p 3 +
            4 * bernsteinCoeff 3 p 1 ^ 3 * bernsteinCoeff 3 p 3 +
            4 * bernsteinCoeff 3 p 0 * bernsteinCoeff 3 p 2 ^ 3 -
            3 * bernsteinCoeff 3 p 1 ^ 2 * bernsteinCoeff 3 p 2 ^ 2 ∨
          (0 < bernsteinCoeff 3 p 1 ∧ 0 < bernsteinCoeff 3 p 2)) := by
  rw [forall_Icc_eval_pos_iff_homogG hp]
  exact ⟨fun ⟨hp₀, hp₃, hg⟩ ↦ ⟨hp₀, hp₃, (forall_pos_homogG_iff hp₀ hp₃).mp hg⟩,
    fun ⟨hp₀, hp₃, hd⟩ ↦ ⟨hp₀, hp₃, (forall_pos_homogG_iff hp₀ hp₃).mpr hd⟩⟩
/-- Exact interior identity $\mathcal{P}^\circ = \mathcal{D}^> \cup \mathcal{NB}^\circ$. -/
theorem interior_cubicP_eq_cubicDiscrPos_union_interior_cubicNB :
    interior {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicP} =
      {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrPos} ∪
        interior {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicNB} := by
  ext q
  rw [mem_interior_cubicP_iff, forall_Icc_eval_pos_iff_homogG q.2, Set.mem_union, Set.mem_ofPred_eq,
    mem_cubicDiscrPos_iff, mem_interior_cubicNB_iff, neg_cubicDiscr_eq_mul_redDiscr q.2]
  exact ⟨fun ⟨h0, h3, hg⟩ ↦ ((forall_pos_homogG_iff h0 h3).mp hg).elim
      (fun hd ↦ Or.inl ⟨q.2, h0, h3, by linarith⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr fun i ↦ by fin_cases i <;> assumption),
    fun h ↦ h.elim
      (fun ⟨_, h0, h3, hd⟩ ↦ ⟨h0, h3, (forall_pos_homogG_iff h0 h3).mpr (Or.inl (by linarith))⟩)
      (fun hnb ↦ ⟨hnb 0, hnb 3,
        (forall_pos_homogG_iff (hnb 0) (hnb 3)).mpr (Or.inr ⟨hnb 1, hnb 2⟩)⟩)⟩
/-! ### 4. Boundary Phenomena, Closure Strictness, and Explicit Cubic Examples -/
/-- Boundary counterexample polynomial $r(X) = (1 - X)^3 - 6 X (1 - X)^2$. -/
def exampleR : ℝ[X] := (1 - X) ^ 3 - 6 * X * (1 - X) ^ 2
/-- Definitional unfolding of `exampleR`. -/
lemma exampleR_def : exampleR = (1 - X) ^ 3 - 6 * X * (1 - X) ^ 2 := by rfl
private lemma exampleR_eq : exampleR = mkCubic 1 (-2) 0 0 := by
  apply Polynomial.funext; intro x; rw [exampleR_def, eval_mkCubic]; simp; ring
/-- The polynomial `exampleR` belongs to `Polynomial.degreeLE ℝ 3`. -/
theorem exampleR_mem_degreeLE : exampleR ∈ Polynomial.degreeLE ℝ 3 :=
  exampleR_eq ▸ mkCubic_mem 1 (-2) 0 0
/-- Properties of `exampleR`: coeffs $(1, -2, 0, 0)$, $r \notin \mathcal{NB}$, $D(r) = 0$,
$r \in \mathcal{D}^\ge$, $r(1 / 2) = -5 / 8$, and $r \notin \mathcal{P}$. -/
theorem exampleR_properties :
    (fun i : Fin 4 ↦ bernsteinCoeff 3 exampleR i.1) = ![1, -2, 0, 0] ∧
      exampleR ∉ cubicNB ∧ cubicDiscr exampleR = 0 ∧ exampleR ∈ cubicDiscrNonneg ∧
      exampleR.eval (1 / 2) = -5 / 8 ∧ exampleR ∉ cubicP := by
  have hd : cubicDiscr exampleR = 0 := by
    rw [cubicDiscr_eq_bernsteinCoeff exampleR_mem_degreeLE, exampleR_eq]; norm_num
  have hev : exampleR.eval (1 / 2) = -5 / 8 := by rw [exampleR_def]; simp; norm_num
  refine ⟨by rw [exampleR_eq]; ext i; fin_cases i <;> simp,
    by rw [exampleR_eq, mem_cubicNB_iff_four]; norm_num, hd, ?_, hev, ?_⟩
  · rw [mem_cubicDiscrNonneg_iff, hd, exampleR_eq]
    exact ⟨mkCubic_mem _ _ _ _, by norm_num, by norm_num, by norm_num⟩
  · rw [mem_cubicP_iff]; rintro ⟨_, hnn⟩; linarith [hnn (1 / 2) ⟨by norm_num, by norm_num⟩]
/-- The polynomial `exampleR` lies in $\mathcal{D}^\ge$ yet is not in $\overline{\mathcal{D}^>}$. -/
theorem exampleR_notMem_closure_cubicDiscrPos :
    (⟨exampleR, exampleR_mem_degreeLE⟩ : Polynomial.degreeLE ℝ 3) ∉
      closure {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrPos} := by
  have heval_cont : Continuous (fun q : Polynomial.degreeLE ℝ 3 ↦ q.1.eval (1 / 2)) := by
    rw [show (fun q : Polynomial.degreeLE ℝ 3 ↦ q.1.eval (1 / 2)) = fun q ↦
      ∑ i : Fin 4, bernsteinHomeomorph 3 q i * (bernsteinPolynomial ℝ 3 i.1).eval (1 / 2) from
      funext fun q ↦ by
        rw [eval_eq_sum_bernsteinCoeff q.2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [bernsteinHomeomorph_apply 3 q i]]
    fun_prop
  have hsub : closure {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrPos} ⊆
      {q : Polynomial.degreeLE ℝ 3 | 0 ≤ q.1.eval (1 / 2)} :=
    closure_minimal (fun q hq ↦ (mem_interior_cubicP_iff.mp
      (interior_cubicP_eq_cubicDiscrPos_union_interior_cubicNB.symm ▸ Or.inl hq)
      (1 / 2) ⟨by norm_num, by norm_num⟩).le) (isClosed_le continuous_const heval_cont)
  intro hmem; linarith [Set.mem_ofPred_eq.mp (hsub hmem), exampleR_properties.2.2.2.2.1]
/-- Strict inclusion $\overline{\mathcal{D}^>} \subsetneq \mathcal{D}^\ge$ in $\mathbb{R}_3[x]$. -/
theorem closure_cubicDiscrPos_ssubset_cubicDiscrNonneg :
    closure {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrPos} ⊂
      {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrNonneg} := by
  have hc (i : Fin 4) :
      Continuous (fun q : Polynomial.degreeLE ℝ 3 ↦ bernsteinCoeff 3 q.1 i.1) := by
    rw [show (fun q : Polynomial.degreeLE ℝ 3 ↦ bernsteinCoeff 3 q.1 i.1) =
      (fun c : Fin 4 → ℝ ↦ c i) ∘ bernsteinHomeomorph 3 from
      funext fun q ↦ (bernsteinHomeomorph_apply 3 q i).symm]
    exact (continuous_apply i).comp (bernsteinHomeomorph 3).continuous
  have hdisc_cont : Continuous (fun q : Polynomial.degreeLE ℝ 3 ↦ -cubicDiscr q.1) := by
    rw [show (fun q : Polynomial.degreeLE ℝ 3 ↦ -cubicDiscr q.1) = fun q ↦
      27 * redDiscr (bernsteinCoeff 3 q.1 (0 : Fin 4).1) (bernsteinCoeff 3 q.1 (1 : Fin 4).1)
        (bernsteinCoeff 3 q.1 (2 : Fin 4).1) (bernsteinCoeff 3 q.1 (3 : Fin 4).1) from
      funext fun q ↦ neg_cubicDiscr_eq_mul_redDiscr q.2]
    dsimp only [redDiscr]; have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    fun_prop
  have hclosed : IsClosed {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrNonneg} := by
    rw [show {q : Polynomial.degreeLE ℝ 3 | q.1 ∈ cubicDiscrNonneg} =
      {q | 0 ≤ bernsteinCoeff 3 q.1 (0 : Fin 4).1} ∩ ({q | 0 ≤ bernsteinCoeff 3 q.1 (3 : Fin 4).1} ∩
        {q | 0 ≤ -cubicDiscr q.1}) by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_cubicDiscrNonneg_iff, q.2,
        true_and]; rfl]
    exact (isClosed_le continuous_const (hc 0)).inter
      ((isClosed_le continuous_const (hc 3)).inter (isClosed_le continuous_const hdisc_cont))
  refine ssubset_iff_subset_not_subset.mpr ⟨closure_minimal (fun _ hq ↦
    let ⟨hq_deg, h0, h3, hd⟩ := mem_cubicDiscrPos_iff.mp hq; ⟨hq_deg, h0.le, h3.le, hd.le⟩)
    hclosed, fun hrev ↦ exampleR_notMem_closure_cubicDiscrPos (hrev exampleR_properties.2.2.2.1)⟩
/-- The set $\mathcal{D}^\ge$ does not contain all of $\mathcal{P}$. -/
theorem cubicP_not_subset_cubicDiscrNonneg : ¬ cubicP ⊆ cubicDiscrNonneg := by
  intro hsub; let p := mkCubic 1 2 2 1
  have hpP : p ∈ cubicP := cubicGB_subset_cubicP (cubicNB_subset_cubicGB (mem_cubicNB_iff_four.mpr
    ⟨mkCubic_mem _ _ _ _, by simp [p], by simp [p], by simp [p], by simp [p]⟩))
  have hpD := (mem_cubicDiscrNonneg_iff.mp (hsub hpP)).2.2.2
  rw [cubicDiscr_eq_bernsteinCoeff (mkCubic_mem 1 2 2 1)] at hpD; norm_num [p] at hpD
/-- Boundary failure $\mathcal{P} \neq \mathcal{D}^\ge \cup \mathcal{NB}$. -/
theorem cubicP_ne_cubicDiscrNonneg_union_cubicNB : cubicP ≠ cubicDiscrNonneg ∪ cubicNB := by
  intro heq; have hmem : exampleR ∈ cubicDiscrNonneg ∪ cubicNB := Or.inl exampleR_properties.2.2.2.1
  rw [← heq] at hmem; exact exampleR_properties.2.2.2.2.2 hmem
/-- Polynomial $(1 - X)^3 - 6 X (1 - X)^2 + 3 X^2 (1 - X)$ with Bernstein coeffs $(1, -2, 1, 0)$. -/
def exampleSPrinted : ℝ[X] := (1 - X) ^ 3 - 6 * X * (1 - X) ^ 2 + 3 * X ^ 2 * (1 - X)
/-- Definitional unfolding of `exampleSPrinted`. -/
lemma exampleSPrinted_def :
    exampleSPrinted = (1 - X) ^ 3 - 6 * X * (1 - X) ^ 2 + 3 * X ^ 2 * (1 - X) := by rfl
/-- `exampleSPrinted` differs from $(1 - X)(1 - 4 X)^2$ and has $s(1 / 2) = -1 / 4$, $D = 216$. -/
theorem exampleSPrinted_counterexample :
    exampleSPrinted ≠ (1 - X) * (1 - 4 * X) ^ 2 ∧ exampleSPrinted.eval (1 / 2) = -1 / 4 ∧
      exampleSPrinted ∉ cubicP ∧ cubicDiscr exampleSPrinted = 216 := by
  have hcb : exampleSPrinted = mkCubic 1 (-2) 1 0 :=
    Polynomial.funext fun x ↦ by rw [exampleSPrinted_def, eval_mkCubic]; simp; ring
  have hev : exampleSPrinted.eval (1 / 2) = -1 / 4 := by rw [exampleSPrinted_def]; simp; norm_num
  refine ⟨fun heq ↦ ?_, hev, ?_, ?_⟩
  · have hval := congrArg (Polynomial.eval (1 / 2 : ℝ)) heq; rw [hev] at hval; norm_num at hval
  · rw [mem_cubicP_iff]; rintro ⟨_, hnn⟩; linarith [hnn (1 / 2) ⟨by norm_num, by norm_num⟩]
  · rw [hcb, cubicDiscr_eq_bernsteinCoeff (mkCubic_mem 1 (-2) 1 0)]; norm_num
/-- Boundary polynomial $s(X) = (1 - X)^3 - 6 X (1 - X)^2 + 9 X^2 (1 - X) = (1 - X)(1 - 4 X)^2$. -/
def exampleS : ℝ[X] := (1 - X) ^ 3 - 6 * X * (1 - X) ^ 2 + 9 * X ^ 2 * (1 - X)
/-- Definitional unfolding of `exampleS`. -/
lemma exampleS_def :
    exampleS = (1 - X) ^ 3 - 6 * X * (1 - X) ^ 2 + 9 * X ^ 2 * (1 - X) := by rfl
/-- Properties of `exampleS`: $s = (1 - X)(1 - 4 X)^2$, coeffs $(1, -2, 3, 0)$, $D(s) = 0$,
$s \notin \mathcal{NB}$, $s \in \mathcal{D}^\ge$, and $s \in \mathcal{P}$. -/
theorem exampleS_properties :
    exampleS = (1 - X) * (1 - 4 * X) ^ 2 ∧ exampleS ∈ Polynomial.degreeLE ℝ 3 ∧
      (fun i : Fin 4 ↦ bernsteinCoeff 3 exampleS i.1) = ![1, -2, 3, 0] ∧
      exampleS ∉ cubicNB ∧ cubicDiscr exampleS = 0 ∧ exampleS ∈ cubicDiscrNonneg ∧
      exampleS ∈ cubicP := by
  have hfac : exampleS = (1 - X) * (1 - 4 * X) ^ 2 := by rw [exampleS_def]; ring
  have hcb : exampleS = mkCubic 1 (-2) 3 0 :=
    Polynomial.funext fun x ↦ by rw [exampleS_def, eval_mkCubic]; simp; ring
  have hdeg : exampleS ∈ Polynomial.degreeLE ℝ 3 := hcb ▸ mkCubic_mem 1 (-2) 3 0
  have hd : cubicDiscr exampleS = 0 := by rw [cubicDiscr_eq_bernsteinCoeff hdeg, hcb]; norm_num
  refine ⟨hfac, hdeg, by rw [hcb]; ext i; fin_cases i <;> simp,
    by rw [hcb, mem_cubicNB_iff_four]; norm_num, hd, ?_, ?_⟩
  · rw [mem_cubicDiscrNonneg_iff, hd, hcb]
    exact ⟨mkCubic_mem _ _ _ _, by norm_num, by norm_num, by norm_num⟩
  · rw [mem_cubicP_iff]; refine ⟨hdeg, fun x hx ↦ ?_⟩; rw [hfac]; simp only [Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow,
      Polynomial.eval_ofNat]; exact mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
/-! ### 5. Minkowski Sum Decomposition $\mathcal{GB} + \mathcal{GB} = \mathcal{P}$ -/
/-- Convex subcone $S \subseteq \mathcal{GB}$ ($(s_0, s_2, \sqrt{3 / 2}\,s_1) \in \mathcal{Q}$,
$s_3 \ge 0$). -/
def cubicConeS : Set ℝ[X] := {s | s ∈ Polynomial.degreeLE ℝ 3 ∧
  (bernsteinCoeff 3 s 0, bernsteinCoeff 3 s 2,
    Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 s 1) ∈ rotatedSOC ∧ 0 ≤ bernsteinCoeff 3 s 3}
/-- Definitional unfolding of `cubicConeS`. -/
lemma cubicConeS_def : cubicConeS = {s | s ∈ Polynomial.degreeLE ℝ 3 ∧
    (bernsteinCoeff 3 s 0, bernsteinCoeff 3 s 2,
      Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 s 1) ∈ rotatedSOC ∧
    0 ≤ bernsteinCoeff 3 s 3} := by rfl
/-- Membership characterization for `cubicConeS`. -/
@[simp, grind =] theorem mem_cubicConeS_iff {s : ℝ[X]} : s ∈ cubicConeS ↔
    s ∈ Polynomial.degreeLE ℝ 3 ∧ (bernsteinCoeff 3 s 0, bernsteinCoeff 3 s 2,
      Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 s 1) ∈ rotatedSOC ∧
      0 ≤ bernsteinCoeff 3 s 3 := by rfl
/-- Convex subcone $T \subseteq \mathcal{GB}$ ($(t_1, t_3, \sqrt{3 / 2}\,t_2) \in \mathcal{Q}$,
$t_0 \ge 0$). -/
def cubicConeT : Set ℝ[X] := {t | t ∈ Polynomial.degreeLE ℝ 3 ∧
  (bernsteinCoeff 3 t 1, bernsteinCoeff 3 t 3,
    Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 t 2) ∈ rotatedSOC ∧ 0 ≤ bernsteinCoeff 3 t 0}
/-- Definitional unfolding of `cubicConeT`. -/
lemma cubicConeT_def : cubicConeT = {t | t ∈ Polynomial.degreeLE ℝ 3 ∧
    (bernsteinCoeff 3 t 1, bernsteinCoeff 3 t 3,
      Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 t 2) ∈ rotatedSOC ∧
    0 ≤ bernsteinCoeff 3 t 0} := by rfl
/-- Membership characterization for `cubicConeT`. -/
@[simp, grind =] theorem mem_cubicConeT_iff {t : ℝ[X]} : t ∈ cubicConeT ↔
    t ∈ Polynomial.degreeLE ℝ 3 ∧ (bernsteinCoeff 3 t 1, bernsteinCoeff 3 t 3,
      Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 t 2) ∈ rotatedSOC ∧
      0 ≤ bernsteinCoeff 3 t 0 := by rfl
private lemma convex_cubicCone_aux (i₀ i₁ i₂ i₃ : ℤ) :
    Convex ℝ {p | p ∈ Polynomial.degreeLE ℝ 3 ∧
      (bernsteinCoeff 3 p i₀, bernsteinCoeff 3 p i₂,
        Real.sqrt (3 / 2 : ℝ) * bernsteinCoeff 3 p i₁) ∈ rotatedSOC ∧
      0 ≤ bernsteinCoeff 3 p i₃} := by
  rintro p ⟨hp, hp_soc, hp3⟩ q ⟨hq, hq_soc, hq3⟩ a b ha hb hab
  have hap := Submodule.smul_mem _ a hp; have hbq := Submodule.smul_mem _ b hq
  have hlin (i : ℤ) : bernsteinCoeff 3 (a • p + b • q) i =
      a * bernsteinCoeff 3 p i + b * bernsteinCoeff 3 q i := by
    rw [bernsteinCoeff_add hap hbq, bernsteinCoeff_smul a hp, bernsteinCoeff_smul b hq]
  refine ⟨Submodule.add_mem _ hap hbq, ?_, by rw [hlin]; positivity⟩
  convert convex_rotatedSOC hp_soc hq_soc ha hb hab using 1
  simp only [hlin, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact Prod.ext rfl (Prod.ext rfl (by ring))
/-- The cone $S$ (`cubicConeS`) is convex. -/
theorem convex_cubicConeS : Convex ℝ cubicConeS := convex_cubicCone_aux 0 1 2 3
/-- The cone $T$ (`cubicConeT`) is convex. -/
theorem convex_cubicConeT : Convex ℝ cubicConeT := convex_cubicCone_aux 1 2 3 0
private lemma neg_two_sqrt_div_three_le_of_rotatedSOC {x y z : ℝ}
    (hsoc : (x, y, Real.sqrt (3 / 2 : ℝ) * z) ∈ rotatedSOC) :
    0 ≤ x ∧ 0 ≤ y ∧ -2 * Real.sqrt (x * y⁺ / 3) ≤ z := by
  obtain ⟨hx, hy, hsq⟩ := mem_rotatedSOC_iff.mp hsoc
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; refine ⟨hx, hy, ?_⟩; rw [posPart_eq_self.mpr hy]
  rcases le_or_gt 0 z with hz | hz
  · linarith [Real.sqrt_nonneg (x * y / 3)]
  · have hbound : z ^ 2 ≤ (-2 * Real.sqrt (x * y / 3)) ^ 2 := by
      rw [show (-2 * Real.sqrt (x * y / 3)) ^ 2 = 4 * Real.sqrt (x * y / 3) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]; linarith
    have hsqrt := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_neg hz,
      abs_of_nonpos (by linarith [Real.sqrt_nonneg (x * y / 3)])] at hsqrt; linarith
/-- Every cubic in $S$ (`cubicConeS`) belongs to $\mathcal{GB}$. -/
theorem cubicConeS_subset_cubicGB : cubicConeS ⊆ cubicGB := fun s hs ↦ by
  obtain ⟨hdeg, hsoc, hs3⟩ := mem_cubicConeS_iff.mp hs
  obtain ⟨hs0, _, hs1_ge⟩ := neg_two_sqrt_div_three_le_of_rotatedSOC hsoc
  refine mem_cubicGB_iff.mpr ⟨hdeg, hs0, hs3, ?_, hs1_ge⟩
  linarith [Real.sqrt_nonneg (bernsteinCoeff 3 s 3 * (bernsteinCoeff 3 s 1)⁺ / 3),
    (mem_rotatedSOC_iff.mp hsoc).2.1]
/-- Every cubic in $T$ (`cubicConeT`) belongs to $\mathcal{GB}$. -/
theorem cubicConeT_subset_cubicGB : cubicConeT ⊆ cubicGB := fun t ht ↦ by
  obtain ⟨hdeg, hsoc, ht0⟩ := mem_cubicConeT_iff.mp ht
  obtain ⟨ht3, _, ht2_ge⟩ := neg_two_sqrt_div_three_le_of_rotatedSOC (swap_mem_rotatedSOC hsoc)
  refine mem_cubicGB_iff.mpr ⟨hdeg, ht0, ht3, ht2_ge, ?_⟩
  linarith [Real.sqrt_nonneg (bernsteinCoeff 3 t 0 * (bernsteinCoeff 3 t 2)⁺ / 3),
    (mem_rotatedSOC_iff.mp hsoc).1]
/-- Addition preserves membership in the nonnegative cubic cone $\mathcal{P}$. -/
theorem add_mem_cubicP {p q : ℝ[X]} (hp : p ∈ cubicP) (hq : q ∈ cubicP) : p + q ∈ cubicP := by
  obtain ⟨hp_deg, hp_nn⟩ := mem_cubicP_iff.mp hp; obtain ⟨hq_deg, hq_nn⟩ := mem_cubicP_iff.mp hq
  exact mem_cubicP_iff.mpr ⟨Submodule.add_mem _ hp_deg hq_deg,
    fun x hx ↦ by rw [Polynomial.eval_add]; exact add_nonneg (hp_nn x hx) (hq_nn x hx)⟩
/-- The nonnegative cubic cone $\mathcal{P}$ is convex. -/
theorem convex_cubicP : Convex ℝ cubicP := by
  rintro p hp q hq a b ha hb _
  obtain ⟨hp_deg, hp_nn⟩ := mem_cubicP_iff.mp hp; obtain ⟨hq_deg, hq_nn⟩ := mem_cubicP_iff.mp hq
  refine mem_cubicP_iff.mpr ⟨Submodule.add_mem _ (Submodule.smul_mem _ a hp_deg)
    (Submodule.smul_mem _ b hq_deg), fun x hx ↦ ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hp_nn x hx)) (mul_nonneg hb (hq_nn x hx))
/-- Minkowski sum decomposition $S + T = \mathcal{P}$ into convex subcones $S, T \subseteq
\mathcal{GB}$. -/
theorem cubicConeS_add_cubicConeT : cubicConeS + cubicConeT = cubicP := by
  refine Set.Subset.antisymm (fun _ ⟨_, hs, _, ht, hst⟩ ↦ hst ▸ add_mem_cubicP
    (cubicGB_subset_cubicP (cubicConeS_subset_cubicGB hs))
    (cubicGB_subset_cubicP (cubicConeT_subset_cubicGB ht))) fun p hpP ↦ ?_
  have hp : p ∈ Polynomial.degreeLE ℝ 3 := (mem_cubicP_iff.mp hpP).1
  obtain ⟨c₁, c₂, hsoc1, hsoc2⟩ := (mem_cubicP_iff_exists_rotatedSOC hp).mp hpP
  let s := mkCubic (bernsteinCoeff 3 p 0) (c₁ / 3) (bernsteinCoeff 3 p 2 - c₂ / 3) 0
  let t := mkCubic 0 (bernsteinCoeff 3 p 1 - c₁ / 3) (c₂ / 3) (bernsteinCoeff 3 p 3)
  have hscale (c : ℝ) : Real.sqrt (3 / 2 : ℝ) * (c / 3) = c / Real.sqrt 6 := by
    have hsq : (Real.sqrt (3 / 2 : ℝ) / 3) ^ 2 = (1 / Real.sqrt 6) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have heq := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at heq
    linear_combination c * heq
  have hs_mem : s ∈ cubicConeS := mem_cubicConeS_iff.mpr ⟨mkCubic_mem _ _ _ _, by
    dsimp only [s]; rw [coeff_mkCubic_0, coeff_mkCubic_1, coeff_mkCubic_2, hscale c₁]
    exact hsoc1, by simp [s]⟩
  have ht_mem : t ∈ cubicConeT := mem_cubicConeT_iff.mpr ⟨mkCubic_mem _ _ _ _, by
    dsimp only [t]; rw [coeff_mkCubic_1, coeff_mkCubic_2, coeff_mkCubic_3, hscale c₂]
    exact hsoc2, by simp [t]⟩
  refine ⟨s, hs_mem, t, ht_mem, Polynomial.funext fun x ↦ ?_⟩; conv_rhs =>
    rw [cubic_eq_sum_bernsteinCoeff hp]
  simp only [Polynomial.eval_add, eval_mkCubic, s, t, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_ofNat]; ring
/-- Exact Minkowski sum characterization $\mathcal{GB} + \mathcal{GB} = \mathcal{P}$. -/
theorem cubicGB_add_cubicGB : cubicGB + cubicGB = cubicP :=
  Set.Subset.antisymm (fun _ ⟨_, hp, _, hq, hpq⟩ ↦
    hpq ▸ add_mem_cubicP (cubicGB_subset_cubicP hp) (cubicGB_subset_cubicP hq))
    (cubicConeS_add_cubicConeT ▸ Set.add_subset_add cubicConeS_subset_cubicGB
      cubicConeT_subset_cubicGB)
end
end
end Papers.arxiv_2309_10675

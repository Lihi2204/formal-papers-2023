module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.UnitaryConvexity
public import Papers.arxiv_2301_13203.LeibnizVarieties
public import Papers.arxiv_2301_13203.CriticalPoints
public import Papers.arxiv_2301_13203.NessMinimization
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-!
# Degeneration Level-1 Leibniz Algebras and Model Critical Points

Formalization of the orbit-closure criterion for degeneration level 1 (`[Lauret2003, Theorem 5.1]`),
the three model level-1 Leibniz algebras $\mu_{hy}$, $\mu_{he}$, $\mu_{sy}$ together with their
moment operators, criticality, and values $F_n([\mu_{hy}]) = 4$, $F_n([\mu_{he}]) = 12$,
$F_n([\mu_{sy}]) = 20$, and the classification of level-1 Leibniz algebras (`[KO2013]`) used in
Theorem 4.7 of Zhiqi Chen, Saiyu Wang, and Hui Zhang,
*The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v3`), proved in Lean with
standard axioms.

## Main declarations

- `AreIsomorphic.refl`, `AreIsomorphic.symm`, `AreIsomorphic.trans`, `scaleGL_smul_algSpace`,
  `glOrbit`, `IsDegeneration`, `HasLevelOne`, `hasLevelOne_of_gl_orbit_eq_unitary_orbit`:
  $\mathrm{GL}(n)$-orbit, degeneration, level-1 predicate, and Lauret's orbit-compactness
  criterion (`[Lauret2003, Theorem 5.1]`).
- `muHyperbolic`, `muHeisenberg`, `muSymNonLie`:
  the three model level-1 Leibniz algebras, their algebraic varieties, criticality, and moment-map
  squared norms (`4`, `12`, and `20`).
- `gl_orbit_eq_unitary_orbit_muSymNonLie`, `hasLevelOne_muSymNonLie`,
  `momentNormSq_eq_twenty_of_areIsomorphic_muSymNonLie`:
  orbit equality $\mathrm{GL}(n)\cdot[\mu_{sy}] = \mathrm{U}(n)\cdot[\mu_{sy}]$ and constancy
  $F_n([\mu]) = 20$ on the isomorphism class of $\mu_{sy}$.
- `levelOne_leibniz_classification`:
  classification of level-1 $n$-dimensional Leibniz algebras (`[KO2013]`).

## Source correspondence

- `main.tex` (`\label{max}`, lines 521--542):
  - `[Lauret2003, Theorem 5.1]`: `hasLevelOne_of_gl_orbit_eq_unitary_orbit`.
  - Model algebras (i)--(iii) and values `4, 12, 20`: `muHyperbolic`, `muHeisenberg`,
    `muSymNonLie`, `momentNormSq_muHyperbolic`, `momentNormSq_muHeisenberg`,
    `momentNormSq_muSymNonLie`, `momentNormSq_eq_twenty_of_areIsomorphic_muSymNonLie`.
  - `[KO2013]` classification: `levelOne_leibniz_classification`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

section OrbitClosureAndLevelOne

variable {n : ℕ}

/-- Reflexivity of algebra isomorphism on `AlgSpace n`. -/
theorem AreIsomorphic.refl (μ : AlgSpace n) : AreIsomorphic μ μ :=
  ⟨LinearEquiv.refl ℂ (Cn n), fun _ _ ↦ rfl⟩

/-- Symmetry of algebra isomorphism on `AlgSpace n`. -/
theorem AreIsomorphic.symm {μ ν : AlgSpace n} (h : AreIsomorphic μ ν) : AreIsomorphic ν μ := by
  rcases h with ⟨φ, hφ⟩
  refine ⟨φ.symm, fun x y ↦ φ.injective ?_⟩
  rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply, φ.apply_symm_apply]

/-- Transitivity of algebra isomorphism on `AlgSpace n`. -/
theorem AreIsomorphic.trans {μ ν σ : AlgSpace n} (h₁ : AreIsomorphic μ ν)
    (h₂ : AreIsomorphic ν σ) : AreIsomorphic μ σ := by
  rcases h₁ with ⟨φ, hφ⟩; rcases h₂ with ⟨ψ, hψ⟩
  refine ⟨φ.trans ψ, fun x y ↦ ?_⟩
  change ψ (φ (μ x y)) = σ (ψ (φ x)) (ψ (φ y)); rw [hφ, hψ]

/-- An algebra isomorphic to a nonzero algebra is nonzero. -/
theorem ne_zero_of_areIsomorphic {μ ν : AlgSpace n} (h : AreIsomorphic μ ν) (hν : ν ≠ 0) :
    μ ≠ 0 := by
  intro hμ; rw [hμ] at h
  rcases areIsomorphic_iff_exists_gl_smul.mp h with ⟨g, rfl⟩
  exact hν (smul_zero g)

/-- Action of a scaled general linear transformation on `AlgSpace n`:
`(scaleGL c g) • μ = c⁻¹ • (g • μ)`. -/
theorem scaleGL_smul_algSpace (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (μ : AlgSpace n) :
    scaleGL c g • μ = ((c⁻¹ : ℂˣ) : ℂ) • (g • μ) := by
  refine AlgSpace.ext fun x y ↦ ?_
  rw [gl_smul_algSpace_apply, AlgSpace.smul_complex_apply, gl_smul_algSpace_apply,
    scaleGL_apply, scaleGL_symm_apply, scaleGL_symm_apply, AlgSpace.map_smul_left,
    AlgSpace.map_smul_right, map_smul, map_smul, smul_smul, smul_smul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

/-- The $\mathrm{GL}(n, \mathbb{C})$-orbit of an algebra structure $\mu \in V_n$. -/
def glOrbit (μ : AlgSpace n) : Set (AlgSpace n) :=
  Set.range (fun g : LinearMap.GeneralLinearGroup ℂ (Cn n) ↦ g • μ)

theorem glOrbit_def (μ : AlgSpace n) :
    glOrbit μ = Set.range (fun g : LinearMap.GeneralLinearGroup ℂ (Cn n) ↦ g • μ) :=
  (rfl)

@[simp, grind =]
theorem mem_glOrbit_iff {μ ν : AlgSpace n} :
    ν ∈ glOrbit μ ↔ ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n), g • μ = ν :=
  Iff.rfl

theorem mem_glOrbit_iff_areIsomorphic {μ ν : AlgSpace n} :
    ν ∈ glOrbit μ ↔ AreIsomorphic μ ν := by
  rw [mem_glOrbit_iff, areIsomorphic_iff_exists_gl_smul]
  exact exists_congr fun _ ↦ eq_comm

/-- Degeneration relation: $\nu \in V_n$ is a degeneration of $\mu \in V_n$ if
$\nu \in \overline{\mathrm{GL}(n, \mathbb{C}) \cdot \mu}$. -/
def IsDegeneration (μ ν : AlgSpace n) : Prop :=
  ν ∈ closure (glOrbit μ)

theorem isDegeneration_def (μ ν : AlgSpace n) :
    IsDegeneration μ ν ↔ ν ∈ closure (glOrbit μ) :=
  Iff.rfl

/-- An algebra $\mu \in V_n$ has degeneration level 1 if $\mu \neq 0$ and every nonzero
degeneration of $\mu$ is isomorphic to $\mu$. -/
def HasLevelOne (μ : AlgSpace n) : Prop :=
  μ ≠ 0 ∧ ∀ ν : AlgSpace n, ν ∈ closure (glOrbit μ) → ν ≠ 0 → AreIsomorphic μ ν

theorem hasLevelOne_def (μ : AlgSpace n) :
    HasLevelOne μ ↔
      μ ≠ 0 ∧ ∀ ν : AlgSpace n, ν ∈ closure (glOrbit μ) → ν ≠ 0 → AreIsomorphic μ ν :=
  Iff.rfl

/-- Lauret's orbit-compactness criterion (`[Lauret2003, Theorem 5.1]`): if $\mu \neq 0$ and
$\mathrm{GL}(n, \mathbb{C}) \cdot [\mu] = \mathrm{U}(n) \cdot [\mu]$, then the only nontrivial
degeneration of $\mu$ is $0$, i.e. $\mu$ has degeneration level 1. -/
theorem hasLevelOne_of_gl_orbit_eq_unitary_orbit {μ : AlgSpace n} (hμ : μ ≠ 0)
    (horb : ∀ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
      ∃ u ∈ UnitarySubgroup n, ∃ c : ℂˣ, g • μ = (c : ℂ) • (u • μ)) :
    HasLevelOne μ := by
  refine ⟨hμ, fun ν hν_cl hν_ne ↦ ?_⟩
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hν_cl
  choose g hg using fun k ↦ mem_glOrbit_iff.mp (hs_mem k)
  choose u hu c hc using fun k ↦ horb (g k)
  obtain ⟨w, ⟨u₀, hu₀, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_unitary_orbit_algSpace μ).isSeqCompact (fun k ↦ ⟨u k, hu k, rfl⟩)
  have hww_ne : ⟪u₀ • μ, u₀ • μ⟫_ℂ ≠ 0 := fun h0 ↦
    (smul_ne_zero_iff_ne u₀).mpr hμ (inner_self_eq_zero.mp h0)
  have hsφ_lim := hs_lim.comp hφ_mono.tendsto_atTop
  have hcont : Continuous (fun v : AlgSpace n ↦ ⟪u₀ • μ, v⟫_ℂ) :=
    continuous_inner.comp (continuous_const.prodMk continuous_id)
  have hden_lim : Filter.Tendsto (fun k ↦ ⟪u₀ • μ, u (φ k) • μ⟫_ℂ) Filter.atTop
      (nhds ⟪u₀ • μ, u₀ • μ⟫_ℂ) := (hcont.tendsto (u₀ • μ)).comp hφ_lim
  let c₀ : ℂ := ⟪u₀ • μ, ν⟫_ℂ / ⟪u₀ • μ, u₀ • μ⟫_ℂ
  have hc_lim : Filter.Tendsto (fun k ↦ (c (φ k) : ℂ)) Filter.atTop (nhds c₀) := by
    refine (((hcont.tendsto ν).comp hsφ_lim).div hden_lim hww_ne).congr' ?_
    filter_upwards [hden_lim.eventually_ne hww_ne] with k hk
    change ⟪u₀ • μ, s (φ k)⟫_ℂ / ⟪u₀ • μ, u (φ k) • μ⟫_ℂ = (c (φ k) : ℂ)
    rw [← hg (φ k), hc (φ k), inner_smul_right, mul_div_cancel_right₀ _ hk]
  have hν_eq : ν = c₀ • (u₀ • μ) := tendsto_nhds_unique hsφ_lim
    ((hc_lim.smul hφ_lim).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [← hc (φ k), hg (φ k)])
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hν_ne (by rw [hν_eq, h0, zero_smul])
  refine areIsomorphic_iff_exists_gl_smul.mpr ⟨scaleGL (Units.mk0 c₀ hc₀_ne)⁻¹ u₀, ?_⟩
  rw [scaleGL_smul_algSpace, inv_inv]; exact hν_eq

end OrbitClosureAndLevelOne

section ModelAlgebras

/-! ### Helper Lemmas for Diagonal Moment Operators -/

private theorem stdBasis_ofLp (n : ℕ) (i j : Fin n) :
    (stdBasis n i).ofLp j = if j = i then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin n) ℂ i).ofLp j = _
  simp [EuclideanSpace.basisFun_apply]

private theorem stdBasis_inner (n : ℕ) (i j : Fin n) :
    ⟪stdBasis n i, stdBasis n j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdBasis n).orthonormal i j

private theorem inner_stdBasis_left (n : ℕ) (i : Fin n) (x : Cn n) :
    ⟪stdBasis n i, x⟫_ℂ = x.ofLp i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [stdBasis_ofLp]
  · intro j _ hji; simp [stdBasis_ofLp, hji]

private theorem sum_if_ne_fin {n : ℕ} (hn : 1 ≤ n) (i0 : Fin n) {α : Type*} [Ring α] :
    ∑ i : Fin n, (if i = i0 then (0 : α) else 1) = (n : α) - 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]

private theorem norm_sq_algSpace_eq_sum {n : ℕ} (μ : AlgSpace n) :
    ‖μ‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖μ (stdBasis n i) (stdBasis n j)‖ ^ 2 := by
  have h1 : (‖μ‖ ^ 2 : ℝ) = (⟪μ, μ⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) μ).symm
  rw [h1, inner_algSpace_eq_sum_inner (stdBasis n) μ μ, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem sum_inner_mul_star_stdBasis {n : ℕ} (u v : Fin n → Cn n) :
    ∑ i : Fin n, ∑ j : Fin n,
        ⟪u i, stdBasis n j⟫_ℂ * starRingEnd ℂ ⟪v i, stdBasis n j⟫_ℂ =
      ∑ i : Fin n, ⟪u i, v i⟫_ℂ :=
  Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [inner_conj_symm (stdBasis n _) (v i)]
    exact (stdBasis n).sum_inner_mul_inner _ _

private theorem inner_momentOp_stdBasis {n : ℕ} (μ : AlgSpace n) (x y : Cn n) :
    ⟪momentOp μ x, y⟫_ℂ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (stdBasis n i) (stdBasis n j), x⟫_ℂ *
            ⟪μ (stdBasis n i) (stdBasis n j), y⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ (stdBasis n i) x, μ (stdBasis n i) y⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ x (stdBasis n i), μ y (stdBasis n i)⟫_ℂ := by
  rw [inner_momentOp_apply (stdBasis n) μ x y,
    sum_inner_mul_star_stdBasis (fun i ↦ μ (stdBasis n i) x) (fun i ↦ μ (stdBasis n i) y),
    sum_inner_mul_star_stdBasis (fun i ↦ μ x (stdBasis n i)) (fun i ↦ μ y (stdBasis n i))]

private theorem sum_inner_right_eq_left_of_isLieAlg {n : ℕ} {μ : AlgSpace n} (h : IsLieAlg μ)
    (p q : Fin n) :
    ∑ i : Fin n, ⟪μ (stdBasis n p) (stdBasis n i), μ (stdBasis n q) (stdBasis n i)⟫_ℂ =
      ∑ i : Fin n, ⟪μ (stdBasis n i) (stdBasis n p), μ (stdBasis n i) (stdBasis n q)⟫_ℂ :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [h.skew (stdBasis n i) (stdBasis n p), h.skew (stdBasis n i) (stdBasis n q),
      inner_neg_left, inner_neg_right, neg_neg]

private theorem momentOp_stdBasis_of_inner {n : ℕ} {μ : AlgSpace n} (ev : Fin n → ℝ)
    (h : ∀ a b : Fin n,
      ⟪momentOp μ (stdBasis n a), stdBasis n b⟫_ℂ =
        if a = b then (ev a : ℂ) else 0) (a : Fin n) :
    momentOp μ (stdBasis n a) = (ev a : ℂ) • stdBasis n a := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [← (stdBasis n).sum_repr' y, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inner_smul_right, inner_smul_right, h a b, inner_smul_left, starRingEnd_apply,
    Complex.star_def, Complex.conj_ofReal, stdBasis_inner]
  split_ifs <;> simp

private theorem norm_sq_hermitianEnd_of_diag {n : ℕ} (H : HermitianEnd n) (ev : Fin n → ℝ)
    (hH : ∀ i : Fin n, H.1 (stdBasis n i) = (ev i : ℂ) • stdBasis n i) :
    ‖H‖ ^ 2 = ∑ i : Fin n, (ev i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hermitianEnd_inner_def,
    LinearMap.trace_eq_sum_inner (H.1 * H.1) (stdBasis n), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (⟪stdBasis n i, H.1 (H.1 (stdBasis n i))⟫_ℂ).re = (ev i) ^ 2
  rw [hH i, map_smul, hH i, inner_smul_right, inner_smul_right, (stdBasis n).inner_eq_one,
    mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

private def diagEnd {n : ℕ} (ev : Fin n → ℂ) : Module.End ℂ (Cn n) :=
  (stdBasis n).toBasis.constr ℂ fun i ↦ ev i • stdBasis n i

private theorem diagEnd_stdBasis {n : ℕ} (ev : Fin n → ℂ) (i : Fin n) :
    diagEnd ev (stdBasis n i) = ev i • stdBasis n i := by
  change ((stdBasis n).toBasis.constr ℂ fun j ↦ ev j • stdBasis n j) ((stdBasis n).toBasis i) = _
  simp

private theorem isAlgDerivation_of_stdBasis {n : ℕ} {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (h : ∀ i j : Fin n,
      D (μ (stdBasis n i) (stdBasis n j)) =
        μ (D (stdBasis n i)) (stdBasis n j) + μ (stdBasis n i) (D (stdBasis n j))) :
    D ∈ derivationSubalgebra μ := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]
  intro x y
  conv_lhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  conv_rhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (h i j)

private theorem algSpace_ext_stdBasis {n : ℕ} {μ ν : AlgSpace n}
    (h : ∀ i j : Fin n, μ (stdBasis n i) (stdBasis n j) = ν (stdBasis n i) (stdBasis n j)) :
    μ = ν := by
  refine AlgSpace.ext fun x y ↦ ?_
  conv_lhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  conv_rhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (h i j)

/-! ### 1. Hyperbolic Lie Algebra $\mu_{hy}$ -/

/-- The hyperbolic Lie algebra $\mu_{hy} \in V_n$ ($n \ge 2$):
$\mu_{hy}(e_0, e_i) = e_i$, $\mu_{hy}(e_i, e_0) = -e_i$ for $i \ge 1$, given by
$\mu_{hy}(x, y) = x_0 y - y_0 x$. -/
def muHyperbolic (n : ℕ) (hn : 2 ≤ n) : AlgSpace n where
  toBilin :=
    let i0 : Fin n := ⟨0, by omega⟩
    LinearMap.mk₂ ℂ
      (fun x y ↦ x.ofLp i0 • y - y.ofLp i0 • x)
      (fun x₁ x₂ y ↦ by simp [add_smul, smul_add]; abel)
      (fun c x y ↦ by simp [smul_sub, smul_smul, mul_comm])
      (fun x y₁ y₂ ↦ by simp [add_smul, smul_add]; abel)
      (fun c x y ↦ by simp [smul_sub, smul_smul, mul_comm])

@[simp, grind =]
theorem muHyperbolic_apply (n : ℕ) (hn : 2 ≤ n) (x y : Cn n) :
    muHyperbolic n hn x y =
      x.ofLp ⟨0, by omega⟩ • y - y.ofLp ⟨0, by omega⟩ • x :=
  (rfl)

theorem muHyperbolic_stdBasis_zero_left (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    (hi : i ≠ ⟨0, by omega⟩) :
    muHyperbolic n hn (stdBasis n ⟨0, by omega⟩) (stdBasis n i) = stdBasis n i := by
  simp [stdBasis_ofLp, Ne.symm hi]

theorem muHyperbolic_stdBasis_zero_right (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    (hi : i ≠ ⟨0, by omega⟩) :
    muHyperbolic n hn (stdBasis n i) (stdBasis n ⟨0, by omega⟩) = -stdBasis n i := by
  simp [stdBasis_ofLp, Ne.symm hi]

theorem muHyperbolic_stdBasis_of_ne_zero (n : ℕ) (hn : 2 ≤ n) {i j : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) (hj : j ≠ ⟨0, by omega⟩) :
    muHyperbolic n hn (stdBasis n i) (stdBasis n j) = 0 := by
  simp [stdBasis_ofLp, Ne.symm hi, Ne.symm hj]

theorem muHyperbolic_ne_zero (n : ℕ) (hn : 2 ≤ n) : muHyperbolic n hn ≠ 0 := by
  intro h0
  have h1 := congrArg (fun μ : AlgSpace n ↦ μ (stdBasis n ⟨0, by omega⟩) (stdBasis n ⟨1, by omega⟩))
    h0
  rw [muHyperbolic_stdBasis_zero_left n hn ⟨1, by omega⟩ (by simp), AlgSpace.zero_apply] at h1
  exact (stdBasis n).toBasis.ne_zero ⟨1, by omega⟩ h1

theorem isLieAlg_muHyperbolic (n : ℕ) (hn : 2 ≤ n) : IsLieAlg (muHyperbolic n hn) := by
  rw [isLieAlg_iff]
  refine ⟨fun x ↦ by simp, fun x y z ↦ ?_⟩
  have h0 (u v : Cn n) :
      (u.ofLp ⟨0, by omega⟩ • v - v.ofLp ⟨0, by omega⟩ • u).ofLp ⟨0, by omega⟩ = 0 := by
    simp [mul_comm]
  simp only [muHyperbolic_apply, h0, zero_smul, zero_sub, sub_zero, smul_sub, smul_smul]
  rw [mul_comm (y.ofLp ⟨0, by omega⟩) (x.ofLp ⟨0, by omega⟩),
    mul_comm (z.ofLp ⟨0, by omega⟩) (x.ofLp ⟨0, by omega⟩),
    mul_comm (z.ofLp ⟨0, by omega⟩) (y.ofLp ⟨0, by omega⟩)]
  abel

theorem isSymLeibnizAlg_muHyperbolic (n : ℕ) (hn : 2 ≤ n) :
    IsSymLeibnizAlg (muHyperbolic n hn) :=
  (isLieAlg_muHyperbolic n hn).isSymLeibnizAlg

theorem isLeibnizAlg_muHyperbolic (n : ℕ) (hn : 2 ≤ n) :
    IsLeibnizAlg (muHyperbolic n hn) :=
  (isLieAlg_muHyperbolic n hn).isLeibnizAlg

private theorem muHyperbolic_stdBasis (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    muHyperbolic n hn (stdBasis n i) (stdBasis n j) =
      if i = ⟨0, by omega⟩ then (if j = ⟨0, by omega⟩ then 0 else stdBasis n j)
      else if j = ⟨0, by omega⟩ then -stdBasis n i else 0 := by
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        muHyperbolic_stdBasis_zero_left n hn j hj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, muHyperbolic_stdBasis_zero_right n hn i hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, muHyperbolic_stdBasis_of_ne_zero n hn hi hj]

theorem norm_sq_muHyperbolic (n : ℕ) (hn : 2 ≤ n) :
    ‖muHyperbolic n hn‖ ^ 2 = 2 * ((n : ℝ) - 1) := by
  rw [norm_sq_algSpace_eq_sum]
  have hrow (i : Fin n) :
      ∑ j : Fin n, ‖muHyperbolic n hn (stdBasis n i) (stdBasis n j)‖ ^ 2 =
        if i = ⟨0, by omega⟩ then (n : ℝ) - 1 else 1 := by
    simp_rw [muHyperbolic_stdBasis]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp only [↓reduceIte]
      have hterm (j : Fin n) :
          ‖if j = ⟨0, by omega⟩ then (0 : Cn n) else stdBasis n j‖ ^ 2 =
            if j = ⟨0, by omega⟩ then (0 : ℝ) else 1 := by
        split_ifs <;> simp [(stdBasis n).orthonormal.1]
      simp_rw [hterm]; exact sum_if_ne_fin (by omega) ⟨0, by omega⟩
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
      · simp [(stdBasis n).orthonormal.1]
      · intro j _ hj; simp [hj]
  simp_rw [hrow]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

theorem momentOp_muHyperbolic_stdBasis (n : ℕ) (hn : 2 ≤ n) (a : Fin n) :
    momentOp (muHyperbolic n hn) (stdBasis n a) =
      if a = ⟨0, by omega⟩ then (-4 * ((n : ℂ) - 1)) • stdBasis n a else 0 := by
  let ev : Fin n → ℝ := fun k ↦ if k = ⟨0, by omega⟩ then -4 * ((n : ℝ) - 1) else 0
  have hdiag : momentOp (muHyperbolic n hn) (stdBasis n a) = (ev a : ℂ) • stdBasis n a := by
    refine momentOp_stdBasis_of_inner ev (fun p q ↦ ?_) a
    rw [inner_momentOp_stdBasis, sum_inner_right_eq_left_of_isLieAlg (isLieAlg_muHyperbolic n hn)]
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ ⟪muHyperbolic n hn (stdBasis n i) (stdBasis n j), stdBasis n p⟫_ℂ *
              ⟪muHyperbolic n hn (stdBasis n i) (stdBasis n j), stdBasis n q⟫_ℂ =
          if p = ⟨0, by omega⟩ then 0 else if p = q then 2 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
      have h1a :
          ∑ j : Fin n,
              starRingEnd ℂ ⟪muHyperbolic n hn (stdBasis n ⟨0, by omega⟩) (stdBasis n j),
                  stdBasis n p⟫_ℂ *
                ⟪muHyperbolic n hn (stdBasis n ⟨0, by omega⟩) (stdBasis n j), stdBasis n q⟫_ℂ =
            if p = ⟨0, by omega⟩ then 0 else if p = q then 1 else 0 := by
        simp_rw [muHyperbolic_stdBasis]; simp only [↓reduceIte]
        by_cases hp : p = ⟨0, by omega⟩
        · subst hp; simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by
            by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj, stdBasis_inner]
        · simp only [hp, ↓reduceIte]
          rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
          · simp [hp, stdBasis_inner]
          · intro j _ hjp; by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj, hjp, stdBasis_inner]
      have h1b :
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              ∑ j : Fin n,
                starRingEnd ℂ ⟪muHyperbolic n hn (stdBasis n i) (stdBasis n j), stdBasis n p⟫_ℂ *
                  ⟪muHyperbolic n hn (stdBasis n i) (stdBasis n j), stdBasis n q⟫_ℂ =
            ∑ j : Fin n,
              starRingEnd ℂ ⟪muHyperbolic n hn (stdBasis n ⟨0, by omega⟩) (stdBasis n j),
                  stdBasis n p⟫_ℂ *
                ⟪muHyperbolic n hn (stdBasis n ⟨0, by omega⟩) (stdBasis n j), stdBasis n q⟫_ℂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
        have h00 : muHyperbolic n hn (stdBasis n ⟨0, by omega⟩) (stdBasis n ⟨0, by omega⟩) = 0 :=
          by simp
        rw [h00, inner_zero_left, map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 := (Finset.mem_erase.mp hi).1
        rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
        · rw [(isLieAlg_muHyperbolic n hn).skew (stdBasis n ⟨0, by omega⟩) (stdBasis n i),
            inner_neg_left, inner_neg_left, map_neg, neg_mul_neg]
        · intro j _ hj
          rw [muHyperbolic_stdBasis_of_ne_zero n hn hi0 hj, inner_zero_left, map_zero, zero_mul]
      rw [h1b, h1a]; split_ifs <;> norm_num
    have h2 :
        ∑ i : Fin n,
            ⟪muHyperbolic n hn (stdBasis n i) (stdBasis n p),
              muHyperbolic n hn (stdBasis n i) (stdBasis n q)⟫_ℂ =
          if p = ⟨0, by omega⟩ then (if q = ⟨0, by omega⟩ then (n : ℂ) - 1 else 0)
          else if p = q then 1 else 0 := by
      simp_rw [muHyperbolic_stdBasis]
      by_cases hp : p = ⟨0, by omega⟩
      · subst hp; simp only [↓reduceIte]
        by_cases hq : q = ⟨0, by omega⟩
        · subst hq; simp only [↓reduceIte]
          have hterm (i : Fin n) :
              ⟪if i = ⟨0, by omega⟩ then (0 : Cn n) else -stdBasis n i,
                if i = ⟨0, by omega⟩ then (0 : Cn n) else -stdBasis n i⟫_ℂ =
                if i = ⟨0, by omega⟩ then (0 : ℂ) else 1 := by
            by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
          simp_rw [hterm]; exact sum_if_ne_fin (by omega) ⟨0, by omega⟩
        · simp only [hq, ↓reduceIte]
          exact Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
      · simp only [hp, ↓reduceIte]
        rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
        · by_cases hq : q = ⟨0, by omega⟩
          · subst hq; simp [hp]
          · simp [hq, stdBasis_inner]
        · intro i _ hi; simp [hi]
    rw [h1, h2]
    by_cases hp : p = ⟨0, by omega⟩
    · subst hp
      by_cases hq : (⟨0, by omega⟩ : Fin n) = q
      · subst hq; simp [ev]; ring
      · simp [hq, Ne.symm hq]
    · by_cases hpq : p = q
      · subst hpq; simp [ev, hp]; ring
      · simp [hp, hpq]
  rw [hdiag]
  by_cases ha : a = ⟨0, by omega⟩ <;> simp [ev, ha]

theorem isCriticalPoint_muHyperbolic (n : ℕ) (hn : 2 ≤ n) :
    IsCriticalPoint (Projectivization.mk ℂ (muHyperbolic n hn) (muHyperbolic_ne_zero n hn)) := by
  let D : Module.End ℂ (Cn n) :=
    diagEnd fun i : Fin n ↦ if i = ⟨0, by omega⟩ then 0 else (4 * ((n : ℂ) - 1))
  rw [isCriticalPoint_mk_iff_exists_derivation]
  refine ⟨-4 * ((n : ℝ) - 1), D, isAlgDerivation_of_stdBasis fun i j ↦ ?_,
    (stdBasis n).toBasis.ext fun i ↦ ?_⟩
  · rw [diagEnd_stdBasis, diagEnd_stdBasis, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
      muHyperbolic_stdBasis]
    by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩ <;>
      simp [D, diagEnd_stdBasis, hi, hj]
  · simp only [(stdBasis n).coe_toBasis, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, momentOp_muHyperbolic_stdBasis n hn i, D, diagEnd_stdBasis]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp only [hi, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
      rw [← add_smul, show -(4 : ℂ) * ((n : ℂ) - 1) + 4 * ((n : ℂ) - 1) = 0 by ring, zero_smul]

theorem momentNormSq_muHyperbolic (n : ℕ) (hn : 2 ≤ n) :
    momentNormSq n (Projectivization.mk ℂ (muHyperbolic n hn) (muHyperbolic_ne_zero n hn)) = 4 := by
  let ev : Fin n → ℝ := fun i ↦ if i = ⟨0, by omega⟩ then -4 * ((n : ℝ) - 1) else 0
  have hM : ‖momentOpHerm (muHyperbolic n hn)‖ ^ 2 = 16 * ((n : ℝ) - 1) ^ 2 := by
    rw [norm_sq_hermitianEnd_of_diag _ ev fun i ↦ by
      rw [momentOpHerm_val, momentOp_muHyperbolic_stdBasis n hn i]
      by_cases hi : i = ⟨0, by omega⟩ <;> simp [ev, hi]]
    rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
    · simp [ev]; ring
    · intro i _ hi; simp [ev, hi]
  have hnm : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← rawMomentNormSq_eq_momentNormSq, rawMomentNormSq_def, hM,
    show ‖muHyperbolic n hn‖ ^ 4 = (‖muHyperbolic n hn‖ ^ 2) ^ 2 by ring,
    norm_sq_muHyperbolic n hn]
  field_simp [hnm]; ring

/-! ### 2. Heisenberg Lie Algebra $\mu_{he}$ -/

/-- The Heisenberg Lie algebra $\mu_{he} \in V_n$ ($n \ge 3$):
$\mu_{he}(e_0, e_1) = e_2$, $\mu_{he}(e_1, e_0) = -e_2$, all other basis products zero. -/
def muHeisenberg (n : ℕ) (hn : 3 ≤ n) : AlgSpace n where
  toBilin :=
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    LinearMap.mk₂ ℂ
      (fun x y ↦ (x.ofLp i0 * y.ofLp i1 - x.ofLp i1 * y.ofLp i0) • stdBasis n i2)
      (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; rw [← add_smul]; congr 1; ring)
      (fun c x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
      (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; rw [← add_smul]; congr 1; ring)
      (fun c x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)

@[simp, grind =]
theorem muHeisenberg_apply (n : ℕ) (hn : 3 ≤ n) (x y : Cn n) :
    muHeisenberg n hn x y =
      (x.ofLp ⟨0, by omega⟩ * y.ofLp ⟨1, by omega⟩ -
          x.ofLp ⟨1, by omega⟩ * y.ofLp ⟨0, by omega⟩) •
        stdBasis n ⟨2, by omega⟩ :=
  (rfl)

theorem muHeisenberg_stdBasis (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) :
    muHeisenberg n hn (stdBasis n i) (stdBasis n j) =
      if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then stdBasis n ⟨2, by omega⟩
      else if i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩ then -stdBasis n ⟨2, by omega⟩
      else 0 := by
  rw [muHeisenberg_apply, stdBasis_ofLp, stdBasis_ofLp, stdBasis_ofLp, stdBasis_ofLp]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; by_cases hj1 : j = ⟨1, by omega⟩ <;> simp_all [h01.symm, Ne.symm]
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1; by_cases hj0 : j = ⟨0, by omega⟩ <;> simp_all [h01.symm, Ne.symm]
    · simp [Ne.symm hi0, Ne.symm hi1, hi0, hi1]

theorem muHeisenberg_ne_zero (n : ℕ) (hn : 3 ≤ n) : muHeisenberg n hn ≠ 0 := by
  intro h0
  have h1 := congrArg (fun μ : AlgSpace n ↦ μ (stdBasis n ⟨0, by omega⟩) (stdBasis n ⟨1, by omega⟩))
    h0
  rw [muHeisenberg_stdBasis, AlgSpace.zero_apply] at h1
  simp only [and_self, ↓reduceIte] at h1
  exact (stdBasis n).toBasis.ne_zero ⟨2, by omega⟩ h1

theorem isLieAlg_muHeisenberg (n : ℕ) (hn : 3 ≤ n) : IsLieAlg (muHeisenberg n hn) := by
  rw [isLieAlg_iff]
  have h20 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have h21 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  refine ⟨fun x ↦ by simp [mul_comm], fun x y z ↦ ?_⟩
  simp [muHeisenberg_apply, stdBasis_ofLp, h20, h21]

theorem isSymLeibnizAlg_muHeisenberg (n : ℕ) (hn : 3 ≤ n) :
    IsSymLeibnizAlg (muHeisenberg n hn) :=
  (isLieAlg_muHeisenberg n hn).isSymLeibnizAlg

theorem isLeibnizAlg_muHeisenberg (n : ℕ) (hn : 3 ≤ n) :
    IsLeibnizAlg (muHeisenberg n hn) :=
  (isLieAlg_muHeisenberg n hn).isLeibnizAlg

theorem norm_sq_muHeisenberg (n : ℕ) (hn : 3 ≤ n) :
    ‖muHeisenberg n hn‖ ^ 2 = 2 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  rw [norm_sq_algSpace_eq_sum]; simp_rw [muHeisenberg_stdBasis]
  rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
  · rw [Finset.sum_eq_single_of_mem ⟨1, by omega⟩ (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
    · simp [h01.symm, (stdBasis n).orthonormal.1]; norm_num
    · intro j _ hj; simp [hj, h01.symm]
    · intro j _ hj; simp [hj, h01]
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.1, hi.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem momentOp_muHeisenberg_stdBasis (n : ℕ) (hn : 3 ≤ n) (a : Fin n) :
    momentOp (muHeisenberg n hn) (stdBasis n a) =
      if a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ then (-4 : ℂ) • stdBasis n a
      else if a = ⟨2, by omega⟩ then (4 : ℂ) • stdBasis n a
      else 0 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  let ev : Fin n → ℝ := fun k ↦
    if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then -4
    else if k = ⟨2, by omega⟩ then 4 else 0
  have hdiag : momentOp (muHeisenberg n hn) (stdBasis n a) = (ev a : ℂ) • stdBasis n a := by
    refine momentOp_stdBasis_of_inner ev (fun p q ↦ ?_) a
    rw [inner_momentOp_stdBasis, sum_inner_right_eq_left_of_isLieAlg (isLieAlg_muHeisenberg n hn)]
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ ⟪muHeisenberg n hn (stdBasis n i) (stdBasis n j), stdBasis n p⟫_ℂ *
              ⟪muHeisenberg n hn (stdBasis n i) (stdBasis n j), stdBasis n q⟫_ℂ =
          if p = ⟨2, by omega⟩ ∧ q = ⟨2, by omega⟩ then 2 else 0 := by
      simp_rw [muHeisenberg_stdBasis]
      rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
      · rw [Finset.sum_eq_single_of_mem ⟨1, by omega⟩ (Finset.mem_univ _),
          Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
        · simp only [and_self, ↓reduceIte, h01.symm, false_and, inner_neg_left, map_neg,
            neg_mul_neg, stdBasis_inner]
          by_cases hp : p = ⟨2, by omega⟩
          · subst hp
            by_cases hq : q = ⟨2, by omega⟩
            · subst hq; simp; norm_num
            · simp [hq, Ne.symm hq]
          · simp [hp, Ne.symm hp]
        · intro j _ hj; simp [hj, h01.symm]
        · intro j _ hj; simp [hj, h01]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.1, hi.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 :
        ∑ i : Fin n,
            ⟪muHeisenberg n hn (stdBasis n i) (stdBasis n p),
              muHeisenberg n hn (stdBasis n i) (stdBasis n q)⟫_ℂ =
          if (p = ⟨0, by omega⟩ ∧ q = ⟨0, by omega⟩) ∨ (p = ⟨1, by omega⟩ ∧ q = ⟨1, by omega⟩)
          then 1 else 0 := by
      simp_rw [muHeisenberg_stdBasis]
      rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
      · by_cases hp0 : p = ⟨0, by omega⟩
        · subst hp0; by_cases hq0 : q = ⟨0, by omega⟩ <;> simp [h01, h01.symm, hq0]
        · by_cases hp1 : p = ⟨1, by omega⟩
          · subst hp1; by_cases hq1 : q = ⟨1, by omega⟩ <;> simp [h01, h01.symm, hq1]
          · simp [hp0, hp1]
      · intro i _ hi; simp [hi.1, hi.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    by_cases hp0 : p = ⟨0, by omega⟩
    · subst hp0
      by_cases hq0 : q = ⟨0, by omega⟩
      · subst hq0; simp [ev, h02]; norm_num
      · simp [h02, hq0, Ne.symm hq0]
    · by_cases hp1 : p = ⟨1, by omega⟩
      · subst hp1
        by_cases hq1 : q = ⟨1, by omega⟩
        · subst hq1; simp [ev, h12]; norm_num
        · simp [h12, hq1, Ne.symm hq1]
      · by_cases hp2 : p = ⟨2, by omega⟩
        · subst hp2
          by_cases hq2 : q = ⟨2, by omega⟩
          · subst hq2; simp [ev, h02.symm, h12.symm]; norm_num
          · simp [h02.symm, h12.symm, hq2, Ne.symm hq2]
        · by_cases hpq : p = q <;> simp_all [ev]
  rw [hdiag]
  by_cases ha01 : a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩
  · simp [ev, ha01]
  · by_cases ha2 : a = ⟨2, by omega⟩ <;> simp [ev, ha01, ha2, h02.symm, h12.symm]

theorem isCriticalPoint_muHeisenberg (n : ℕ) (hn : 3 ≤ n) :
    IsCriticalPoint (Projectivization.mk ℂ (muHeisenberg n hn) (muHeisenberg_ne_zero n hn)) := by
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  let D : Module.End ℂ (Cn n) :=
    diagEnd fun i : Fin n ↦
      if i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ then (8 : ℂ)
      else if i = ⟨2, by omega⟩ then 16 else 12
  rw [isCriticalPoint_mk_iff_exists_derivation]
  refine ⟨(-12 : ℝ), D, isAlgDerivation_of_stdBasis fun i j ↦ ?_,
    (stdBasis n).toBasis.ext fun i ↦ ?_⟩
  · rw [diagEnd_stdBasis, diagEnd_stdBasis, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
      muHeisenberg_stdBasis]
    by_cases h1 : i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, D, diagEnd_stdBasis, true_or, or_true, h02.symm, h12.symm,
        or_self]; rw [← add_smul]; norm_num
    · by_cases h2 : i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [h1, ↓reduceIte, and_self, map_neg, D, diagEnd_stdBasis, true_or, or_true,
          h02.symm, h12.symm, or_self, smul_neg]; rw [← neg_add, ← add_smul]; norm_num
      · simp [h1, h2]
  · simp only [(stdBasis n).coe_toBasis, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, momentOp_muHeisenberg_stdBasis n hn i, D, diagEnd_stdBasis]
    by_cases hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩
    · simp only [hi01, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [← add_smul]; norm_num
    · by_cases hi2 : i = ⟨2, by omega⟩ <;>
        (simp only [hi01, hi2, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_ofNat];
          rw [← add_smul]; norm_num)

theorem momentNormSq_muHeisenberg (n : ℕ) (hn : 3 ≤ n) :
    momentNormSq n (Projectivization.mk ℂ (muHeisenberg n hn) (muHeisenberg_ne_zero n hn)) =
      12 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  let ev : Fin n → ℝ := fun i ↦
    if i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ then -4
    else if i = ⟨2, by omega⟩ then 4 else 0
  have hM : ‖momentOpHerm (muHeisenberg n hn)‖ ^ 2 = 48 := by
    rw [norm_sq_hermitianEnd_of_diag _ ev fun i ↦ by
      rw [momentOpHerm_val, momentOp_muHeisenberg_stdBasis n hn i]
      by_cases hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩
      · simp [ev, hi01]
      · by_cases hi2 : i = ⟨2, by omega⟩ <;> simp [ev, hi01, hi2, h02.symm, h12.symm]]
    let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · simp [S, Finset.sum_insert, h01, h02, h12, ev, h02.symm, h12.symm]; norm_num
    · intro i _ hi; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [ev, hi.1, hi.2.1, hi.2.2]
  rw [← rawMomentNormSq_eq_momentNormSq, rawMomentNormSq_def, hM,
    show ‖muHeisenberg n hn‖ ^ 4 = (‖muHeisenberg n hn‖ ^ 2) ^ 2 by ring,
    norm_sq_muHeisenberg n hn]
  norm_num

/-! ### 3. Two-Dimensional Non-Lie Symmetric Leibniz Algebra Plus Trivial $\mu_{sy}$ -/

/-- The direct sum $\mu_{sy} \in V_n$ ($n \ge 2$) of the two-dimensional non-Lie symmetric Leibniz
algebra with the $(n - 2)$-dimensional trivial algebra:
$\mu_{sy}(e_0, e_0) = e_1$, all other basis products zero. -/
def muSymNonLie (n : ℕ) (hn : 2 ≤ n) : AlgSpace n where
  toBilin :=
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    LinearMap.mk₂ ℂ
      (fun x y ↦ (x.ofLp i0 * y.ofLp i0) • stdBasis n i1)
      (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; rw [← add_smul]; congr 1; ring)
      (fun c x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
      (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; rw [← add_smul]; congr 1; ring)
      (fun c x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)

@[simp, grind =]
theorem muSymNonLie_apply (n : ℕ) (hn : 2 ≤ n) (x y : Cn n) :
    muSymNonLie n hn x y =
      (x.ofLp ⟨0, by omega⟩ * y.ofLp ⟨0, by omega⟩) • stdBasis n ⟨1, by omega⟩ :=
  (rfl)

theorem muSymNonLie_stdBasis (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    muSymNonLie n hn (stdBasis n i) (stdBasis n j) =
      if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then stdBasis n ⟨1, by omega⟩ else 0 := by
  rw [muSymNonLie_apply, stdBasis_ofLp, stdBasis_ofLp]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi; by_cases hj : j = ⟨0, by omega⟩ <;> simp [Ne.symm, hj]
  · simp [Ne.symm hi, hi]

theorem muSymNonLie_ne_zero (n : ℕ) (hn : 2 ≤ n) : muSymNonLie n hn ≠ 0 := by
  intro h0
  have h1 := congrArg (fun μ : AlgSpace n ↦ μ (stdBasis n ⟨0, by omega⟩) (stdBasis n ⟨0, by omega⟩))
    h0
  rw [muSymNonLie_stdBasis, AlgSpace.zero_apply] at h1
  simp only [and_self, ↓reduceIte] at h1
  exact (stdBasis n).toBasis.ne_zero ⟨1, by omega⟩ h1

theorem isSymLeibnizAlg_muSymNonLie (n : ℕ) (hn : 2 ≤ n) :
    IsSymLeibnizAlg (muSymNonLie n hn) := by
  rw [isSymLeibnizAlg_iff]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;> simp [muSymNonLie_apply, stdBasis_ofLp, h01]

theorem isLeibnizAlg_muSymNonLie (n : ℕ) (hn : 2 ≤ n) :
    IsLeibnizAlg (muSymNonLie n hn) :=
  (isSymLeibnizAlg_muSymNonLie n hn).isLeibnizAlg

theorem not_isLieAlg_muSymNonLie (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsLieAlg (muSymNonLie n hn) := by
  intro h
  have h1 := h.mul_self (stdBasis n ⟨0, by omega⟩)
  rw [muSymNonLie_stdBasis] at h1
  simp only [and_self, ↓reduceIte] at h1
  exact (stdBasis n).toBasis.ne_zero ⟨1, by omega⟩ h1

theorem norm_sq_muSymNonLie (n : ℕ) (hn : 2 ≤ n) :
    ‖muSymNonLie n hn‖ ^ 2 = 1 := by
  rw [norm_sq_algSpace_eq_sum]; simp_rw [muSymNonLie_stdBasis]
  rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
    · simp [(stdBasis n).orthonormal.1]
    · intro j _ hj; simp [hj]
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

theorem momentOp_muSymNonLie_stdBasis (n : ℕ) (hn : 2 ≤ n) (a : Fin n) :
    momentOp (muSymNonLie n hn) (stdBasis n a) =
      if a = ⟨0, by omega⟩ then (-4 : ℂ) • stdBasis n a
      else if a = ⟨1, by omega⟩ then (2 : ℂ) • stdBasis n a
      else 0 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  let ev : Fin n → ℝ := fun k ↦
    if k = ⟨0, by omega⟩ then -4 else if k = ⟨1, by omega⟩ then 2 else 0
  have hdiag : momentOp (muSymNonLie n hn) (stdBasis n a) = (ev a : ℂ) • stdBasis n a := by
    refine momentOp_stdBasis_of_inner ev (fun p q ↦ ?_) a
    rw [inner_momentOp_stdBasis]
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ ⟪muSymNonLie n hn (stdBasis n i) (stdBasis n j), stdBasis n p⟫_ℂ *
              ⟪muSymNonLie n hn (stdBasis n i) (stdBasis n j), stdBasis n q⟫_ℂ =
          if p = ⟨1, by omega⟩ ∧ q = ⟨1, by omega⟩ then 1 else 0 := by
      simp_rw [muSymNonLie_stdBasis]
      rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
        · simp only [and_self, ↓reduceIte, stdBasis_inner]
          by_cases hp : p = ⟨1, by omega⟩ <;> by_cases hq : q = ⟨1, by omega⟩ <;>
            simp [hp, hq, Ne.symm]
        · intro j _ hj; simp [hj]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    have h2 :
        ∑ i : Fin n,
            ⟪muSymNonLie n hn (stdBasis n i) (stdBasis n p),
              muSymNonLie n hn (stdBasis n i) (stdBasis n q)⟫_ℂ =
          if p = ⟨0, by omega⟩ ∧ q = ⟨0, by omega⟩ then 1 else 0 := by
      simp_rw [muSymNonLie_stdBasis]
      rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
      · by_cases hp : p = ⟨0, by omega⟩ <;> by_cases hq : q = ⟨0, by omega⟩ <;> simp [hp, hq]
      · intro i _ hi; simp [hi]
    have hsym (x y : Cn n) : muSymNonLie n hn x y = muSymNonLie n hn y x := by
      simp [muSymNonLie_apply, mul_comm]
    have h3 :
        ∑ i : Fin n,
            ⟪muSymNonLie n hn (stdBasis n p) (stdBasis n i),
              muSymNonLie n hn (stdBasis n q) (stdBasis n i)⟫_ℂ =
          if p = ⟨0, by omega⟩ ∧ q = ⟨0, by omega⟩ then 1 else 0 := by
      simp_rw [hsym (stdBasis n p), hsym (stdBasis n q)]; exact h2
    rw [h1, h2, h3]
    by_cases hp0 : p = ⟨0, by omega⟩
    · subst hp0
      by_cases hq0 : q = ⟨0, by omega⟩
      · subst hq0; simp [ev, h01]; norm_num
      · simp [h01, hq0, Ne.symm hq0]
    · by_cases hp1 : p = ⟨1, by omega⟩
      · subst hp1; by_cases hq1 : q = ⟨1, by omega⟩ <;> simp [ev, h01.symm, hq1, Ne.symm]
      · by_cases hpq : p = q <;> simp_all [ev]
  rw [hdiag]
  by_cases ha0 : a = ⟨0, by omega⟩
  · subst ha0; simp [ev]
  · by_cases ha1 : a = ⟨1, by omega⟩ <;> simp [ev, ha0, ha1, h01.symm]

theorem isCriticalPoint_muSymNonLie (n : ℕ) (hn : 2 ≤ n) :
    IsCriticalPoint (Projectivization.mk ℂ (muSymNonLie n hn) (muSymNonLie_ne_zero n hn)) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  let D : Module.End ℂ (Cn n) :=
    diagEnd fun i : Fin n ↦
      if i = ⟨0, by omega⟩ then (6 : ℂ) else if i = ⟨1, by omega⟩ then 12 else 10
  rw [isCriticalPoint_mk_iff_exists_derivation]
  refine ⟨(-10 : ℝ), D, isAlgDerivation_of_stdBasis fun i j ↦ ?_,
    (stdBasis n).toBasis.ext fun i ↦ ?_⟩
  · rw [diagEnd_stdBasis, diagEnd_stdBasis, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
      muSymNonLie_stdBasis]
    by_cases h0 : i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, D, diagEnd_stdBasis, h01.symm]; rw [← add_smul]; norm_num
    · simp [h0]
  · simp only [(stdBasis n).coe_toBasis, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, momentOp_muSymNonLie_stdBasis n hn i, D, diagEnd_stdBasis]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [← add_smul]; norm_num
    · by_cases hi1 : i = ⟨1, by omega⟩ <;>
        (simp only [hi0, hi1, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_ofNat];
          rw [← add_smul]; norm_num)

theorem momentNormSq_muSymNonLie (n : ℕ) (hn : 2 ≤ n) :
    momentNormSq n (Projectivization.mk ℂ (muSymNonLie n hn) (muSymNonLie_ne_zero n hn)) = 20 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  let ev : Fin n → ℝ := fun i ↦
    if i = ⟨0, by omega⟩ then -4 else if i = ⟨1, by omega⟩ then 2 else 0
  have hM : ‖momentOpHerm (muSymNonLie n hn)‖ ^ 2 = 20 := by
    rw [norm_sq_hermitianEnd_of_diag _ ev fun i ↦ by
      rw [momentOpHerm_val, momentOp_muSymNonLie_stdBasis n hn i]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp [ev]
      · by_cases hi1 : i = ⟨1, by omega⟩ <;> simp [ev, hi0, hi1, h01.symm]]
    rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
    · simp [ev, h01.symm]; norm_num
    · intro i _ hi; simp [ev, hi.1, hi.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← rawMomentNormSq_eq_momentNormSq, rawMomentNormSq_def, hM,
    show ‖muSymNonLie n hn‖ ^ 4 = (‖muSymNonLie n hn‖ ^ 2) ^ 2 by ring,
    norm_sq_muSymNonLie n hn]
  norm_num

private theorem exists_orthonormalBasis_of_pair {n : ℕ} (hn : 2 ≤ n) {u₀ u₁ : Cn n}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (Cn n),
      b ⟨0, by omega⟩ = u₀ ∧ b ⟨1, by omega⟩ = u₁ := by
  let pair : Fin 2 → Cn n := ![u₀, u₁]
  have hpair_on : Orthonormal ℂ pair := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [pair, inner_self_eq_norm_sq_to_K, hu₀]
    · simp [pair, horth]
    · change ⟪u₁, u₀⟫_ℂ = if (1 : Fin 2) = 0 then 1 else 0
      rw [ite_eq_right_iff.mpr (by decide), ← inner_conj_symm, horth, map_zero]
    · simp [pair, inner_self_eq_norm_sq_to_K, hu₁]
  let S : Submodule ℂ (Cn n) := Submodule.span ℂ (Set.range pair)
  have hfinSorth : Module.finrank ℂ (Sᗮ) = n - 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_span_eq_card hpair_on.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin] at hsum; omega
  let bOrth := (stdOrthonormalBasis ℂ (Sᗮ)).reindex (finCongr hfinSorth)
  have h2m : 2 + (n - 2) = n := by omega
  let w' : Fin (2 + (n - 2)) → Cn n := Fin.append pair (fun k ↦ (bOrth k : Cn n))
  have hw'_on : Orthonormal ℂ w' := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [w', Fin.append_left]; rw [orthonormal_iff_ite.mp hpair_on]; simp [Fin.castAdd_inj]
    · simp only [w', Fin.append_left, Fin.append_right]
      rw [ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
      exact (Submodule.mem_orthogonal S _).mp (bOrth j₂).2 (pair i₁)
        (Submodule.subset_span ⟨i₁, rfl⟩)
    · simp only [w', Fin.append_left, Fin.append_right]
      rw [ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
        ← inner_conj_symm,
        (Submodule.mem_orthogonal S _).mp (bOrth i₂).2 (pair j₁) (Submodule.subset_span ⟨j₁, rfl⟩),
        map_zero]
    · simp only [w', Fin.append_right]; change ⟪bOrth i₂, bOrth j₂⟫_ℂ = _
      rw [orthonormal_iff_ite.mp bOrth.orthonormal]; simp [Fin.natAdd_inj]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range w') := le_of_eq (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hw'_on.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin, h2m]).symm
  let b := (OrthonormalBasis.mk hw'_on hspan).reindex (finCongr h2m)
  refine ⟨b, ?_, ?_⟩
  · simp only [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    rw [show (finCongr h2m).symm ⟨0, by omega⟩ = Fin.castAdd (n - 2) (0 : Fin 2) from Fin.ext rfl]
    exact Fin.append_left pair (fun k ↦ (bOrth k : Cn n)) (0 : Fin 2)
  · simp only [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    rw [show (finCongr h2m).symm ⟨1, by omega⟩ = Fin.castAdd (n - 2) (1 : Fin 2) from Fin.ext rfl]
    exact Fin.append_left pair (fun k ↦ (bOrth k : Cn n)) (1 : Fin 2)

/-- Every element in the $\mathrm{GL}(n, \mathbb{C})$-orbit of $\mu_{sy}$ is a nonzero scalar
multiple of an element in its $\mathrm{U}(n)$-orbit:
$\mathrm{GL}(n, \mathbb{C}) \cdot [\mu_{sy}] = \mathrm{U}(n) \cdot [\mu_{sy}]$. -/
theorem gl_orbit_eq_unitary_orbit_muSymNonLie (n : ℕ) (hn : 2 ≤ n)
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    ∃ u ∈ UnitarySubgroup n, ∃ c : ℂˣ,
      g • muSymNonLie n hn = (c : ℂ) • (u • muSymNonLie n hn) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let w : Cn n := LinearMap.adjoint g.inv (stdBasis n i0); let v : Cn n := g.1 (stdBasis n i1)
  have hw_inner (x : Cn n) : ⟪w, x⟫_ℂ = (g.toLinearEquiv.symm x).ofLp i0 := by
    rw [← inner_stdBasis_left n i0]; exact LinearMap.adjoint_inner_left g.inv x (stdBasis n i0)
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 := hw_inner (g.toLinearEquiv (stdBasis n i0))
    rw [h0, inner_zero_left, gl_inv_apply_apply, stdBasis_ofLp] at h1
    simp at h1
  have hv_ne : v ≠ 0 := fun h0 ↦
    (stdBasis n).toBasis.ne_zero i1 (g.toLinearEquiv.injective (by simpa [v] using h0))
  have hwv : ⟪w, v⟫_ℂ = 0 := by
    rw [hw_inner v]
    change (g.toLinearEquiv.symm (g.toLinearEquiv (stdBasis n i1))).ofLp i0 = 0
    rw [gl_inv_apply_apply, stdBasis_ofLp, ite_eq_right_iff.mpr fun h ↦ absurd h h01]
  have hnorm1 : ∀ {z : Cn n}, z ≠ 0 → ‖((‖z‖⁻¹ : ℝ) : ℂ) • z‖ = 1 := fun {z} hz ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  obtain ⟨b, hb0, hb1⟩ := exists_orthonormalBasis_of_pair hn (hnorm1 hw_ne) (hnorm1 hv_ne)
    (by simp only [inner_smul_left, inner_smul_right, hwv, mul_zero])
  let U : Cn n ≃ₗᵢ[ℂ] Cn n := (stdBasis n).equiv b (Equiv.refl (Fin n))
  let u := LinearMap.GeneralLinearGroup.ofLinearEquiv U.toLinearEquiv
  have hu : u ∈ UnitarySubgroup n :=
    (mem_unitarySubgroup_iff_forall_inner u).mpr fun x y ↦ U.inner_map_map x y
  have hu_e (i : Fin n) : u.toLinearEquiv (stdBasis n i) = b i := by
    change U (stdBasis n i) = b i
    rw [(stdBasis n).equiv_apply_basis b (Equiv.refl (Fin n)) i, Equiv.refl_apply]
  have hu_coord (x : Cn n) : (u.toLinearEquiv.symm x).ofLp i0 = ((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, x⟫_ℂ := by
    rw [← inner_stdBasis_left n i0, ← inner_apply_of_mem_unitarySubgroup hu,
      gl_apply_inv_apply, hu_e i0, hb0, inner_smul_left, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal]
  have hw_pos : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
  have hv_pos : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne)
  have hscale_ne : ((‖w‖ ^ 2 * ‖v‖ : ℝ) : ℂ) ≠ 0 := by
    push_cast; exact mul_ne_zero (pow_ne_zero 2 hw_pos) hv_pos
  refine ⟨u, hu, Units.mk0 ((‖w‖ ^ 2 * ‖v‖ : ℝ) : ℂ) hscale_ne, AlgSpace.ext fun x y ↦ ?_⟩
  rw [gl_smul_algSpace_apply, AlgSpace.smul_complex_apply, gl_smul_algSpace_apply,
    muSymNonLie_apply, muSymNonLie_apply, map_smul, map_smul, hu_e i1, hb1, hu_coord x, hu_coord y,
    ← hw_inner x, ← hw_inner y]
  change (⟪w, x⟫_ℂ * ⟪w, y⟫_ℂ) • v = ((‖w‖ ^ 2 * ‖v‖ : ℝ) : ℂ) •
    ((((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, x⟫_ℂ * (((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, y⟫_ℂ)) • (((‖v‖⁻¹ : ℝ) : ℂ) • v))
  rw [smul_smul, smul_smul]; congr 1; push_cast; field_simp [hw_pos, hv_pos]

/-- The model algebra $\mu_{sy}$ has degeneration level 1. -/
theorem hasLevelOne_muSymNonLie (n : ℕ) (hn : 2 ≤ n) : HasLevelOne (muSymNonLie n hn) :=
  hasLevelOne_of_gl_orbit_eq_unitary_orbit (muSymNonLie_ne_zero n hn)
    (gl_orbit_eq_unitary_orbit_muSymNonLie n hn)

/-- Every algebra isomorphic to $\mu_{sy}$ satisfies $F_n([\mu]) = 20$. -/
theorem momentNormSq_eq_twenty_of_areIsomorphic_muSymNonLie {n : ℕ} (hn : 2 ≤ n)
    {μ : AlgSpace n} (hμ : μ ≠ 0) (hiso : AreIsomorphic μ (muSymNonLie n hn)) :
    momentNormSq n (Projectivization.mk ℂ μ hμ) = 20 := by
  obtain ⟨g, hg⟩ := areIsomorphic_iff_exists_gl_smul.mp hiso.symm
  obtain ⟨u, hu, c, hgu⟩ := gl_orbit_eq_unitary_orbit_muSymNonLie n hn g
  rw [← rawMomentNormSq_eq_momentNormSq hμ, hg, hgu, rawMomentNormSq_smul c.ne_zero,
    rawMomentNormSq_gl_smul_of_mem_unitarySubgroup hu,
    rawMomentNormSq_eq_momentNormSq (muSymNonLie_ne_zero n hn), momentNormSq_muSymNonLie n hn]

end ModelAlgebras

section LevelOneClassification

/-! ### 4. Graded-Scaling Degeneration and Classification (`[KO2013]`) -/

private theorem stdBasis_equiv_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ (Cn n)) (i : Fin n) :
    ((stdBasis n).toBasis.equiv b (Equiv.refl (Fin n))) (stdBasis n i) = b i := by
  rw [← OrthonormalBasis.coe_toBasis, Module.Basis.equiv_apply, Equiv.refl_apply]

private theorem areIsomorphic_of_stdBasis_eq {n : ℕ} {μ ν : AlgSpace n}
    (ψ : Cn n ≃ₗ[ℂ] Cn n)
    (h : ∀ i j : Fin n,
      ψ (μ (stdBasis n i) (stdBasis n j)) = ν (ψ (stdBasis n i)) (ψ (stdBasis n j))) :
    AreIsomorphic μ ν := by
  refine ⟨ψ, fun u v ↦ ?_⟩
  conv_lhs => rw [← (stdBasis n).sum_repr' u, ← (stdBasis n).sum_repr' v]
  conv_rhs => rw [← (stdBasis n).sum_repr' u, ← (stdBasis n).sum_repr' v]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (h i j)

private theorem exists_basis_extending_fin {n k : ℕ} (hk : k ≤ n) (v : Fin k → Cn n)
    (hv : LinearIndependent ℂ v) :
    ∃ b : Module.Basis (Fin n) ℂ (Cn n), ∀ i : Fin k, b ⟨i.val, by omega⟩ = v i := by
  let S : Submodule ℂ (Cn n) := Submodule.span ℂ (Set.range v)
  have hfinSorth : Module.finrank ℂ (Sᗮ) = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_span_eq_card hv, Fintype.card_fin, finrank_euclideanSpace_fin] at hsum; omega
  let bOrth : Module.Basis (Fin (n - k)) ℂ (Sᗮ) := Module.finBasisOfFinrankEq ℂ (Sᗮ) hfinSorth
  have hkm : k + (n - k) = n := by omega
  let w' : Fin (k + (n - k)) → Cn n := Fin.append v (fun j ↦ (bOrth j : Cn n))
  have hw'_li : LinearIndependent ℂ w' := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    rw [Fin.sum_univ_add] at ha; simp only [w', Fin.append_left, Fin.append_right] at ha
    let s1 : Cn n := ∑ i : Fin k, a (Fin.castAdd (n - k) i) • v i
    let s2 : Cn n := ∑ j : Fin (n - k), a (Fin.natAdd k j) • (bOrth j : Cn n)
    have hsum0 : s1 + s2 = 0 := ha
    have hs1_zero : s1 = 0 := Submodule.disjoint_def.mp
      (Submodule.isCompl_orthogonal (K := S)).disjoint s1
      (Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩))
      (eq_neg_of_add_eq_zero_left hsum0 ▸ Submodule.neg_mem (Sᗮ)
        (Submodule.sum_mem (Sᗮ) fun j _ ↦ Submodule.smul_mem (Sᗮ) _ (bOrth j).2))
    have hs2_zero : s2 = 0 := by rw [hs1_zero, zero_add] at hsum0; exact hsum0
    exact fun i ↦ Fin.addCases (Fintype.linearIndependent_iff.mp hv _ hs1_zero)
      (Fintype.linearIndependent_iff.mp bOrth.linearIndependent _
        (Subtype.ext (by simpa [s2] using hs2_zero))) i
  have hcard : Fintype.card (Fin (k + (n - k))) = Module.finrank ℂ (Cn n) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin, hkm]
  let b : Module.Basis (Fin n) ℂ (Cn n) :=
    (basisOfLinearIndependentOfCardEqFinrank' w' hw'_li hcard).reindex (finCongr hkm)
  refine ⟨b, fun i ↦ ?_⟩
  simp only [b, Module.Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [show (finCongr hkm).symm ⟨i.val, by omega⟩ = Fin.castAdd (n - k) i from Fin.ext rfl]
  exact Fin.append_left v (fun j ↦ (bOrth j : Cn n)) i

private theorem finsupp_sum_eval {n : ℕ} (s : Finset (Fin n)) (f : Fin n → (Fin n →₀ ℂ))
    (m : Fin n) : (∑ r ∈ s, f r) m = ∑ r ∈ s, f r m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem sum_wt2_smul_basis {n : ℕ} (b : Module.Basis (Fin n) ℂ (Cn n))
    (isWt1 : Fin n → Bool) (k : Fin n) (hk : isWt1 k = false) (c : ℂ) :
    ∑ m : Fin n, (if isWt1 m then (0 : ℂ) else b.repr (c • b k) m) • b m = c • b k := by
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [hk]
  · intro m _ hm; cases isWt1 m <;> simp [Finsupp.single_eq_of_ne hm]

private def basisRecon {n : ℕ} (b : Module.Basis (Fin n) ℂ (Cn n)) :
    (Fin n → Fin n → Fin n → ℂ) →ₗ[ℂ] AlgSpace n where
  toFun C :=
    ⟨LinearMap.mk₂ ℂ
      (fun x y ↦ ∑ i, ∑ j, ∑ m, (b.repr x i * b.repr y j * C i j m) • b m)
      (fun _ _ _ ↦ by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, add_smul,
          Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← smul_smul, ← Finset.smul_sum])
      (fun _ _ _ ↦ by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, add_mul, add_smul,
          Finset.sum_add_distrib])
      (fun c x y ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        simp_rw [show ∀ i j m,
          b.repr x i * (c * b.repr y j) * C i j m = c * (b.repr x i * b.repr y j * C i j m)
            by intros; ring]
        simp only [← smul_smul, ← Finset.smul_sum])⟩
  map_add' _ _ := AlgSpace.ext fun _ _ ↦ by simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c C := AlgSpace.ext fun x y ↦ by
    simp only [LinearMap.mk₂_apply, AlgSpace.smul_complex_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [show ∀ i j m,
      b.repr x i * b.repr y j * (c * C i j m) = c * (b.repr x i * b.repr y j * C i j m)
        by intros; ring]
    simp only [← smul_smul, ← Finset.smul_sum]

private theorem basisRecon_basis {n : ℕ} (b : Module.Basis (Fin n) ℂ (Cn n))
    (C : Fin n → Fin n → Fin n → ℂ) (i j : Fin n) :
    basisRecon b C (b i) (b j) = ∑ m : Fin n, C i j m • b m := by
  change ∑ p, ∑ q, ∑ m, (b.repr (b i) p * b.repr (b j) q * C p q m) • b m = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [Module.Basis.repr_self]
    · intro q _ hqj; exact Finset.sum_eq_zero fun m _ ↦ by
        rw [Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_of_ne hqj]; simp
  · intro p _ hpi; exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun m _ ↦ by
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hpi]; simp

private theorem basisRecon_eq {n : ℕ} (b : Module.Basis (Fin n) ℂ (Cn n)) (σ : AlgSpace n) :
    basisRecon b (fun i j m ↦ b.repr (σ (b i) (b j)) m) = σ := by
  refine AlgSpace.ext fun x y ↦ ?_
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  change ∑ i, ∑ j, ∑ m, (b.repr x i * b.repr y j * b.repr (σ (b i) (b j)) m) • b m =
    ∑ j, (b.repr y j) • ∑ i, (b.repr x i) • σ (b i) (b j)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← b.sum_repr (σ (b i) (b j))]
  rw [Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring

private theorem graded_scaling_degeneration {n : ℕ} (b : Module.Basis (Fin n) ℂ (Cn n))
    (isWt1 : Fin n → Bool) (μ : AlgSpace n) :
    ∃ ν : AlgSpace n,
      ν ∈ closure (glOrbit μ) ∧
      ∀ i j : Fin n,
        ν (b i) (b j) =
          if isWt1 i && isWt1 j then
            ∑ m : Fin n,
              (if isWt1 m then (0 : ℂ) else b.repr (μ (b i) (b j)) m) • b m
          else 0 := by
  let C₀ : Fin n → Fin n → Fin n → ℂ := fun i j m ↦
    if isWt1 i && isWt1 j && !isWt1 m then b.repr (μ (b i) (b j)) m else 0
  let ν : AlgSpace n := basisRecon b C₀
  have hν_basis (i j : Fin n) :
      ν (b i) (b j) =
        if isWt1 i && isWt1 j then
          ∑ m : Fin n, (if isWt1 m then (0 : ℂ) else b.repr (μ (b i) (b j)) m) • b m
        else 0 := by
    rw [basisRecon_basis]
    cases hi : isWt1 i <;> cases hj : isWt1 j <;>
      try exact Finset.sum_eq_zero fun m _ ↦ by simp [C₀, hi, hj]
    simp only [Bool.and_self, ↓reduceIte]
    exact Finset.sum_congr rfl fun m _ ↦ by cases hm : isWt1 m <;> simp [C₀, hi, hj, hm]
  let d : Fin n → ℕ := fun i ↦ if isWt1 i then 1 else 2
  let t : ℕ → ℂ := fun k ↦ ((k : ℂ) + 1)⁻¹
  have ht_ne (k : ℕ) : t k ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.succ_ne_zero k))
  let fwd (k : ℕ) : Module.End ℂ (Cn n) := b.constr ℂ fun i ↦ (t k)⁻¹ ^ (d i) • b i
  let inv (k : ℕ) : Module.End ℂ (Cn n) := b.constr ℂ fun i ↦ (t k) ^ (d i) • b i
  let gSeq : ℕ → LinearMap.GeneralLinearGroup ℂ (Cn n) := fun k ↦
    LinearMap.GeneralLinearGroup.ofLinearEquiv <| LinearEquiv.ofLinearMap (fwd k) (inv k)
      (b.ext fun i ↦ by simp [fwd, inv, smul_smul, mul_inv_cancel₀ (pow_ne_zero (d i) (ht_ne k))])
      (b.ext fun i ↦ by simp [fwd, inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero (d i) (ht_ne k))])
  have hg_entry (k : ℕ) (i j m : Fin n) :
      b.repr ((gSeq k • μ) (b i) (b j)) m =
        (t k) ^ (d i + d j - d m) * b.repr (μ (b i) (b j)) m := by
    have hinv (r : Fin n) : (gSeq k).toLinearEquiv.symm (b r) = (t k) ^ (d r) • b r := by
      change inv k (b r) = _; simp [inv]
    have hfwd (r : Fin n) : (gSeq k).toLinearEquiv (b r) = (t k)⁻¹ ^ (d r) • b r := by
      change fwd k (b r) = _; simp [fwd]
    rw [gl_smul_algSpace_apply, hinv i, hinv j, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
      map_smul, map_smul, map_smul, map_smul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hfwd_vec : (gSeq k).toLinearEquiv (μ (b i) (b j)) =
        ∑ r : Fin n, (b.repr (μ (b i) (b j)) r * (t k)⁻¹ ^ (d r)) • b r := by
      conv_lhs => rw [← b.sum_repr (μ (b i) (b j))]
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hfwd r, smul_smul]
    rw [hfwd_vec, map_sum, finsupp_sum_eval, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
      have hge : d m ≤ d i + d j := by
        cases hi : isWt1 i <;> cases hj : isWt1 j <;> cases hm : isWt1 m <;> simp [d, hi, hj, hm]
      have hpow : t k ^ d i * (t k ^ d j * (t k)⁻¹ ^ d m) = t k ^ (d i + d j - d m) := by
        rw [← mul_assoc, ← pow_add,
          show t k ^ (d i + d j) = t k ^ (d i + d j - d m) * t k ^ d m by
            rw [← pow_add, Nat.sub_add_cancel hge],
          mul_assoc, ← mul_pow, mul_inv_cancel₀ (ht_ne k), one_pow, mul_one]
      rw [← hpow]; ring
    · intro r _ hrm
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hrm), smul_zero]
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds (0 : ℂ)) := by
    have hreal : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by rw [one_div]
    exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun k ↦ by simp [t]
  have hC_lim :
      Filter.Tendsto (fun k : ℕ ↦ fun i j m : Fin n ↦ b.repr ((gSeq k • μ) (b i) (b j)) m)
        Filter.atTop (nhds C₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun m ↦ ?_
    simp_rw [hg_entry]
    by_cases h0 : isWt1 i = true ∧ isWt1 j = true ∧ isWt1 m = false
    · rcases h0 with ⟨hi, hj, hm⟩; simp [d, C₀, hi, hj, hm]
    · have hpos : 0 < d i + d j - d m := by
        cases hi : isWt1 i <;> cases hj : isWt1 j <;> cases hm : isWt1 m <;> simp_all [d]
      rw [show C₀ i j m = 0 by
        cases hi : isWt1 i <;> cases hj : isWt1 j <;> cases hm : isWt1 m <;> simp_all [C₀]]
      simpa [zero_pow hpos.ne'] using (ht_lim.pow (d i + d j - d m)).mul_const
        (b.repr (μ (b i) (b j)) m)
  exact ⟨ν, mem_closure_of_tendsto
    ((((basisRecon b).continuous_of_finiteDimensional.tendsto C₀).comp hC_lim).congr fun k ↦
      basisRecon_eq b (gSeq k • μ))
    (Filter.Eventually.of_forall fun k ↦ ⟨gSeq k, rfl⟩), hν_basis⟩

private theorem skew_of_mul_self {n : ℕ} {μ : AlgSpace n} (hself : ∀ x : Cn n, μ x x = 0)
    (x y : Cn n) : μ y x = -μ x y := by
  have hxy := hself (x + y)
  rw [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_add_right,
    hself x, hself y, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_right hxy

private theorem exists_linearForm_of_mem_span_pair {n : ℕ} (hn : 2 ≤ n) {μ : AlgSpace n}
    (hμ : μ ≠ 0) (hself : ∀ x : Cn n, μ x x = 0)
    (hspan : ∀ x y : Cn n, μ x y ∈ Submodule.span ℂ ({x, y} : Set (Cn n))) :
    ∃ φ : Cn n →ₗ[ℂ] ℂ, φ ≠ 0 ∧ ∀ x y : Cn n, μ x y = φ x • y - φ y • x := by
  let e : Fin n → Cn n := fun i ↦ stdBasis n i
  let a : Fin n → Fin n → ℂ := fun i j ↦ (μ (e i) (e j)).ofLp j
  have hpair (i j : Fin n) (hij : i ≠ j) : μ (e i) (e j) = a i j • e j - a j i • e i := by
    rcases Submodule.mem_span_pair.mp (hspan (e i) (e j)) with ⟨α, β, hαβ⟩
    have hα : α = -a j i := by
      have hc := congrArg (fun v : Cn n ↦ v.ofLp i) hαβ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, stdBasis_ofLp,
        ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_one, mul_zero, add_zero] at hc
      rw [hc]; change (μ (e i) (e j)).ofLp i = -a j i; rw [skew_of_mul_self hself (e j) (e i)]; rfl
    have hβ : β = a i j := by
      have hc := congrArg (fun v : Cn n ↦ v.ofLp j) hαβ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, stdBasis_ofLp, ↓reduceIte,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij), mul_one, mul_zero, zero_add] at hc
      exact hc
    rw [← hαβ, hα, hβ, neg_smul, sub_eq_add_neg, add_comm]
  have ha_eq (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : a i j = a i k := by
    rcases Submodule.mem_span_pair.mp (hspan (e i) (e j + e k)) with ⟨α, β, hαβ⟩
    rw [show μ (e i) (e j + e k) = a i j • e j + a i k • e k - (a j i + a k i) • e i by
      rw [AlgSpace.map_add_right, hpair i j hij, hpair i k hik, add_smul]; abel] at hαβ
    have hj := congrArg (fun v : Cn n ↦ v.ofLp j) hαβ
    have hk := congrArg (fun v : Cn n ↦ v.ofLp k) hαβ
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, stdBasis_ofLp,
      ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hik),
      ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hjk),
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at hj hk
    rw [← hj, hk]
  let next : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext_ne (i : Fin n) : i ≠ next i := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp [next] at hval
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show i.val + 1 = n by omega, Nat.mod_self] at hval; omega
  let φVal : Fin n → ℂ := fun i ↦ a i (next i)
  let φ : Cn n →ₗ[ℂ] ℂ := (stdBasis n).toBasis.constr ℂ φVal
  have hφ_e (i : Fin n) : φ (e i) = φVal i := by
    change ((stdBasis n).toBasis.constr ℂ φVal) ((stdBasis n).toBasis i) = φVal i; simp
  let ν : AlgSpace n :=
    ⟨LinearMap.mk₂ ℂ (fun x y ↦ φ x • y - φ y • x)
      (fun _ _ _ ↦ by simp [add_smul, smul_add]; abel)
      (fun _ _ _ ↦ by simp [smul_sub, smul_smul, mul_comm])
      (fun _ _ _ ↦ by simp [add_smul, smul_add]; abel)
      (fun _ _ _ ↦ by simp [smul_sub, smul_smul, mul_comm])⟩
  have hEq : μ = ν := algSpace_ext_stdBasis fun i j ↦ by
    change μ (e i) (e j) = φ (e i) • e j - φ (e j) • e i; rw [hφ_e i, hφ_e j]
    by_cases hij : i = j
    · subst hij; rw [hself, sub_self]
    · rw [hpair i j hij,
        show a i j = φVal i from
          if h : j = next i then h ▸ rfl else ha_eq i j (next i) hij (hnext_ne i) h,
        show a j i = φVal j from
          if h : i = next j then h ▸ rfl else ha_eq j i (next j) (Ne.symm hij) (hnext_ne j) h]
  have hformula (x y : Cn n) : μ x y = φ x • y - φ y • x := by rw [hEq]; rfl
  refine ⟨φ, fun h0 ↦ hμ <| AlgSpace.ext fun x y ↦ ?_, hformula⟩
  rw [hformula x y, h0, LinearMap.zero_apply, LinearMap.zero_apply, zero_smul, zero_smul,
    sub_self]; rfl

private theorem linearIndependent_pair {n : ℕ} {x y : Cn n} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span ℂ ({x} : Set (Cn n))) :
    LinearIndependent ℂ (![x, y] : Fin 2 → Cn n) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  rw [Fin.sum_univ_two] at ha; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have ha1 : a 1 = 0 := by
    by_contra h1ne
    have h2 := congrArg (fun v : Cn n ↦ (a 1)⁻¹ • v) (eq_neg_of_add_eq_zero_right ha)
    simp only [smul_smul, inv_mul_cancel₀ h1ne, one_smul, smul_neg] at h2
    exact hy (Submodule.mem_span_singleton.mpr ⟨-(a 1)⁻¹ * a 0, by simpa [neg_mul] using h2.symm⟩)
  have ha0 : a 0 = 0 := by
    rw [ha1, zero_smul, add_zero, smul_eq_zero] at ha; exact ha.resolve_right hx
  intro i; fin_cases i <;> assumption

private theorem linearIndependent_triple {n : ℕ} {x y z : Cn n} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span ℂ ({x} : Set (Cn n)))
    (hz : z ∉ Submodule.span ℂ ({x, y} : Set (Cn n))) :
    LinearIndependent ℂ (![x, y, z] : Fin 3 → Cn n) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  rw [Fin.sum_univ_three] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at ha
  have ha2 : a 2 = 0 := by
    by_contra h2ne
    have h2 := congrArg (fun v : Cn n ↦ (a 2)⁻¹ • v) (eq_neg_of_add_eq_zero_right ha)
    simp only [smul_smul, inv_mul_cancel₀ h2ne, one_smul, smul_neg, neg_add, smul_add] at h2
    exact hz (Submodule.mem_span_pair.mpr
      ⟨-(a 2)⁻¹ * a 0, -(a 2)⁻¹ * a 1, by simpa [neg_mul] using h2.symm⟩)
  rw [ha2, zero_smul, add_zero] at ha
  have h12 := Fintype.linearIndependent_iff.mp (linearIndependent_pair hx hy) ![a 0, a 1]
    (by simpa [Fin.sum_univ_two] using ha)
  intro i; fin_cases i
  · exact h12 0
  · exact h12 1
  · exact ha2

/-- Classification of degeneration level-1 Leibniz algebras (`[KO2013]`): every $n$-dimensional
($n \ge 2$) Leibniz algebra of degeneration level 1 is isomorphic to $\mu_{hy}$, $\mu_{he}$ (when
$n \ge 3$), or $\mu_{sy}$. -/
theorem levelOne_leibniz_classification {n : ℕ} (hn : 2 ≤ n) {μ : AlgSpace n}
    (hleib : IsLeibnizAlg μ) (h1 : HasLevelOne μ) :
    AreIsomorphic μ (muHyperbolic n hn) ∨
      (∃ h3 : 3 ≤ n, AreIsomorphic μ (muHeisenberg n h3)) ∨
      AreIsomorphic μ (muSymNonLie n hn) := by
  classical
  by_cases hnonlie : ∃ x : Cn n, μ x x ≠ 0
  · rcases hnonlie with ⟨x, hxx⟩
    let y : Cn n := μ x x
    have hx_ne : x ≠ 0 := fun hx0 ↦ hxx (by rw [hx0, AlgSpace.map_zero_left])
    have hy_not_span : y ∉ Submodule.span ℂ ({x} : Set (Cn n)) := fun hmem ↦ by
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hyx : μ y x = 0 := add_right_cancel
        (by simpa [y] using (hleib.left_leibniz x x x).symm : μ y x + μ x y = 0 + μ x y)
      rw [← hc, AlgSpace.map_smul_left, smul_eq_zero] at hyx
      rcases hyx with rfl | h0
      · rw [zero_smul] at hc; exact hxx hc.symm
      · exact hxx h0
    obtain ⟨b, hb⟩ := exists_basis_extending_fin hn (![x, y])
      (linearIndependent_pair hx_ne hy_not_span)
    have hb0 : b ⟨0, by omega⟩ = x := by simpa using hb ⟨0, by decide⟩
    have hb1 : b ⟨1, by omega⟩ = y := by simpa using hb ⟨1, by decide⟩
    let isWt1 : Fin n → Bool := fun i ↦ decide (i = ⟨0, by omega⟩)
    obtain ⟨ν, hν_cl, hν_basis⟩ := graded_scaling_degeneration b isWt1 μ
    let ψ : Cn n ≃ₗ[ℂ] Cn n := (stdBasis n).toBasis.equiv b (Equiv.refl (Fin n))
    have hν_iso : AreIsomorphic (muSymNonLie n hn) ν :=
      areIsomorphic_of_stdBasis_eq ψ fun i j ↦ by
        rw [stdBasis_equiv_apply b i, stdBasis_equiv_apply b j, muSymNonLie_stdBasis, hν_basis i j]
        by_cases hij : i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩
        · rcases hij with ⟨rfl, rfl⟩
          have hwt : (isWt1 ⟨0, by omega⟩ && isWt1 ⟨0, by omega⟩) = true := by simp [isWt1]
          have hwt1 : isWt1 ⟨1, by omega⟩ = false := by simp [isWt1]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd hwt h, stdBasis_equiv_apply b ⟨1, by omega⟩, hb0,
            show μ x x = (1 : ℂ) • b ⟨1, by omega⟩ by rw [one_smul, hb1],
            sum_wt2_smul_basis b isWt1 ⟨1, by omega⟩ hwt1 1, one_smul]
        · have hwt : (isWt1 i && isWt1 j) = false := by
            simp only [isWt1, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp hij
          simp [hij, hwt]
    exact Or.inr (Or.inr ((h1.2 ν hν_cl
      (ne_zero_of_areIsomorphic hν_iso.symm (muSymNonLie_ne_zero n hn))).trans hν_iso.symm))
  · push Not at hnonlie
    have hself : ∀ x : Cn n, μ x x = 0 := hnonlie
    by_cases hnotspan : ∃ x y : Cn n, μ x y ∉ Submodule.span ℂ ({x, y} : Set (Cn n))
    · rcases hnotspan with ⟨x, y, hxy⟩
      let z : Cn n := μ x y
      have hx_ne : x ≠ 0 := fun hx0 ↦
        hxy (by rw [hx0, AlgSpace.map_zero_left]; exact Submodule.zero_mem _)
      have hy_not_span : y ∉ Submodule.span ℂ ({x} : Set (Cn n)) := fun hmem ↦ by
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
        rw [AlgSpace.map_smul_right, hself x, smul_zero] at hxy; exact hxy (Submodule.zero_mem _)
      have hli := linearIndependent_triple hx_ne hy_not_span hxy
      have h3 : 3 ≤ n := by
        have hle := hli.fintype_card_le_finrank
        rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
      obtain ⟨b, hb⟩ := exists_basis_extending_fin h3 (![x, y, z]) hli
      have hb0 : b ⟨0, by omega⟩ = x := by simpa using hb ⟨0, by decide⟩
      have hb1 : b ⟨1, by omega⟩ = y := by simpa using hb ⟨1, by decide⟩
      have hb2 : b ⟨2, by omega⟩ = z := by simpa using hb ⟨2, by decide⟩
      let isWt1 : Fin n → Bool := fun i ↦ decide (i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩)
      have hwt2 : isWt1 ⟨2, by omega⟩ = false := by simp [isWt1]
      obtain ⟨ν, hν_cl, hν_basis⟩ := graded_scaling_degeneration b isWt1 μ
      let ψ : Cn n ≃ₗ[ℂ] Cn n := (stdBasis n).toBasis.equiv b (Equiv.refl (Fin n))
      have hν_iso : AreIsomorphic (muHeisenberg n h3) ν :=
        areIsomorphic_of_stdBasis_eq ψ fun i j ↦ by
          rw [stdBasis_equiv_apply b i, stdBasis_equiv_apply b j, muHeisenberg_stdBasis,
            hν_basis i j]
          by_cases h01_case : i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩
          · rcases h01_case with ⟨rfl, rfl⟩
            have hwt : (isWt1 ⟨0, by omega⟩ && isWt1 ⟨1, by omega⟩) = true := by simp [isWt1]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd hwt h, stdBasis_equiv_apply b ⟨2, by omega⟩,
              hb0, hb1, show μ x y = (1 : ℂ) • b ⟨2, by omega⟩ by rw [one_smul, hb2],
              sum_wt2_smul_basis b isWt1 ⟨2, by omega⟩ hwt2 1, one_smul]
          · by_cases h10_case : i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩
            · rcases h10_case with ⟨rfl, rfl⟩
              have hwt : (isWt1 ⟨1, by omega⟩ && isWt1 ⟨0, by omega⟩) = true := by simp [isWt1]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01_case,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
                ite_eq_left_iff.mpr fun h ↦ absurd hwt h, map_neg,
                stdBasis_equiv_apply b ⟨2, by omega⟩, hb0, hb1, skew_of_mul_self hself x y,
                show -μ x y = (-1 : ℂ) • b ⟨2, by omega⟩ by rw [neg_one_smul, hb2],
                sum_wt2_smul_basis b isWt1 ⟨2, by omega⟩ hwt2 (-1), neg_one_smul]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01_case,
                ite_eq_right_iff.mpr fun h ↦ absurd h h10_case, map_zero]
              by_cases hwt : (isWt1 i && isWt1 j) = true
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwt h]
                have hij_eq : i = j := by
                  simp only [isWt1, Bool.and_eq_true, decide_eq_true_eq] at hwt
                  rcases hwt with ⟨rfl | rfl, rfl | rfl⟩
                  · rfl
                  · exact absurd ⟨rfl, rfl⟩ h01_case
                  · exact absurd ⟨rfl, rfl⟩ h10_case
                  · rfl
                subst hij_eq; exact (Finset.sum_eq_zero fun m _ ↦ by simp [hself (b i)]).symm
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwt]
      exact Or.inr (Or.inl ⟨h3, (h1.2 ν hν_cl
        (ne_zero_of_areIsomorphic hν_iso.symm (muHeisenberg_ne_zero n h3))).trans hν_iso.symm⟩)
    · push Not at hnotspan
      obtain ⟨φ, hφ_ne, hφ_eq⟩ := exists_linearForm_of_mem_span_pair hn h1.1 hself hnotspan
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Cn n, φ v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ_ne (LinearMap.ext hall)
      let e₀ : Cn n := (φ v₀)⁻¹ • v₀
      have hφ_e0 : φ e₀ = 1 := by simp [e₀, inv_mul_cancel₀ hv₀]
      have hfin_ker : Module.finrank ℂ (LinearMap.ker φ) = n - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hsurj : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • e₀, by simp [hφ_e0]⟩
        rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrn; omega
      let bKer := Module.finBasisOfFinrankEq ℂ (LinearMap.ker φ) hfin_ker
      have hm1 : (n - 1) + 1 = n := by omega
      let w' : Fin ((n - 1) + 1) → Cn n := Fin.cons e₀ (fun j ↦ (bKer j : Cn n))
      have hw'_li : LinearIndependent ℂ w' := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        rw [Fin.sum_univ_succ] at ha; simp only [w', Fin.cons_zero, Fin.cons_succ] at ha
        have ha0 : a 0 = 0 := by
          have hφ_ha := congrArg φ ha
          rw [map_add, map_smul, map_sum, map_zero, hφ_e0, smul_eq_mul, mul_one,
            Finset.sum_eq_zero (fun j _ ↦ by rw [map_smul, smul_eq_mul, (bKer j).2, mul_zero]),
            add_zero] at hφ_ha
          exact hφ_ha
        rw [ha0, zero_smul, zero_add] at ha
        exact Fin.cases ha0 (Fintype.linearIndependent_iff.mp bKer.linearIndependent _
          (Subtype.ext (by simpa using ha)))
      have hcard : Fintype.card (Fin ((n - 1) + 1)) = Module.finrank ℂ (Cn n) := by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin, hm1]
      let b := (basisOfLinearIndependentOfCardEqFinrank' w' hw'_li hcard).reindex (finCongr hm1)
      let ψ : Cn n ≃ₗ[ℂ] Cn n := (stdBasis n).toBasis.equiv b (Equiv.refl (Fin n))
      have hφ_ψ (x : Cn n) : φ (ψ x) = x.ofLp ⟨0, by omega⟩ := by
        conv_lhs => rw [← (stdBasis n).sum_repr' x]
        rw [map_sum, map_sum, Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
        · rw [map_smul, map_smul, smul_eq_mul, inner_stdBasis_left, stdBasis_equiv_apply]
          have hb0 : b ⟨0, by omega⟩ = e₀ := by
            simp only [b, Module.Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
            rw [show (finCongr hm1).symm ⟨0, by omega⟩ = (0 : Fin ((n - 1) + 1)) from Fin.ext rfl]
            rfl
          rw [hb0, hφ_e0, mul_one]
        · intro i _ hi
          have hne : i.val ≠ 0 := fun hz ↦ hi (Fin.ext hz)
          have hbi : b i = (bKer ⟨i.val - 1, by omega⟩ : Cn n) := by
            simp only [b, Module.Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
            rw [show (finCongr hm1).symm i = Fin.succ ⟨i.val - 1, by omega⟩ from
              Fin.ext (by dsimp; omega)]
            rfl
          rw [map_smul, map_smul, smul_eq_mul, stdBasis_equiv_apply, hbi,
            (bKer ⟨i.val - 1, by omega⟩).2, mul_zero]
      exact Or.inl (AreIsomorphic.symm ⟨ψ, fun x y ↦ by
        rw [muHyperbolic_apply, map_sub, map_smul, map_smul, ← hφ_ψ x, ← hφ_ψ y, hφ_eq]⟩)

end LevelOneClassification

end

end Papers.arxiv_2301_13203

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03210.InvertedTriangle

import Papers.arxiv_2303_03210.DualSeminorms

/-!
# Sharpness of the $(2^n - 1)$ Inverted Triangle Inequality for Minimal Bases

This module formalizes the real-to-complex Euclidean embedding and the asymptotic sharpness of the
constant $2^n - 1$ in the inverted triangle inequality for $f$-minimal orthonormal bases from
Section 4 (`\section{Lower Bounds}`) of Stefan Gerdjikov and
Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$*
(`arXiv:2303.03210v1`), under standard Lean axioms.

Given $n \ge 1$, any `Fin n`-indexed orthonormal basis `e` of an inner product space `V` over an
`RCLike` scalar field `𝕜`, and $\varepsilon > 0$, we inductively construct a finite set of
real-coordinate vectors whose supremum-of-inner-products norm `f` admits `e` as its unique (up to
`AreEquivalent`) $f$-minimal orthonormal basis while violating the $(2^n - 1 - \varepsilon)$
inverted triangle inequality at an explicit nonzero witness `v`. Specializing to
`EuclideanSpace ℂ (Fin n)` and pulling back along `ofRealLinearIsometry n` yields simultaneous
sharpness on $\mathbb{C}^n$ and $\mathbb{R}^n$.

## Main declarations

In `Papers.arxiv_2303_03210`:

* `ofRealLinearIsometry`, `ofRealLinearIsometry_def`, `ofRealLinearIsometry_apply`,
  `ofRealLinearIsometry_single`, `ofRealLinearIsometry_basisFun`, `inner_ofRealLinearIsometry`:
  canonical real-linear isometric embedding $\mathbb{R}^n \to \mathbb{C}^n$.
* `exists_isMinimalBasis_unique_lt`, `exists_isMinimalBasis_unique_le`: sharpness of $2^n - 1$ for
  $f$-minimal orthonormal bases over any `RCLike` scalar field `𝕜` (strict and non-strict forms).
* `exists_isMinimalBasis_complex_lt`, `exists_isMinimalBasis_complex_le`: simultaneous sharpness
  of $2^n - 1$ for $f$-minimal orthonormal bases on `EuclideanSpace ℂ (Fin n)` and
  `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

* `main.tex` (`\section{Lower Bounds}`,
  lines 347–500): real restriction (lines 360–367) and `\label{min_asymptotic}` (lines 370–500).

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03210

/-! ### 1. Canonical real-to-complex Euclidean embedding -/

/-- The canonical real-linear isometric embedding `ℝⁿ →ₗᵢ[ℝ] ℂⁿ` sending `x` coordinatewise to
`i ↦ (x i : ℂ)`. -/
noncomputable def ofRealLinearIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i ↦ ((x i : ℝ) : ℂ))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖((x i : ℝ) : ℂ)‖ ^ 2 = ‖x i‖ ^ 2; rw [Complex.norm_real]

/-- Explicit function-coercion unfolding equation for `ofRealLinearIsometry`. -/
theorem ofRealLinearIsometry_def (n : ℕ) :
    ⇑(ofRealLinearIsometry n) =
      fun x ↦ (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i ↦ ((x i : ℝ) : ℂ)) := by rfl

/-- Coordinate evaluation of `ofRealLinearIsometry`. -/
@[simp, grind =]
theorem ofRealLinearIsometry_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ofRealLinearIsometry n x i = (x i : ℂ) := by rfl

/-- `ofRealLinearIsometry` maps real coordinate singletons to complex coordinate singletons. -/
@[simp, grind =]
theorem ofRealLinearIsometry_single (n : ℕ) (i : Fin n) (r : ℝ) :
    ofRealLinearIsometry n (EuclideanSpace.single i r) = EuclideanSpace.single i (r : ℂ) := by
  ext j; by_cases h : j = i <;> simp [h]

/-- `ofRealLinearIsometry` maps the standard real orthonormal basis to the standard complex
orthonormal basis. -/
theorem ofRealLinearIsometry_basisFun (n : ℕ) (i : Fin n) :
    ofRealLinearIsometry n (EuclideanSpace.basisFun (Fin n) ℝ i) =
      EuclideanSpace.basisFun (Fin n) ℂ i := by
  simp [EuclideanSpace.basisFun_apply]

/-- `ofRealLinearIsometry` preserves inner products in the sense that
`⟪ofRealLinearIsometry n x, ofRealLinearIsometry n y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ)`. -/
theorem inner_ofRealLinearIsometry (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪ofRealLinearIsometry n x, ofRealLinearIsometry n y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  change ∑ i : Fin n, (y i : ℂ) * star (x i : ℂ) = ↑(∑ i : Fin n, y i * star (x i))
  push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-! ### 2. Private coordinate and real-restriction helpers -/

section CoordHelpers
variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private noncomputable def coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u : Fin k → ℝ) :
    V := ∑ i : Fin k, (u i : 𝕜) • e i
private lemma inner_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u w : Fin k → ℝ) :
    ⟪coordToVec e u, coordToVec e w⟫_𝕜 = ((∑ i : Fin k, u i * w i : ℝ) : 𝕜) := by
  simp only [coordToVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma norm_inner_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u w : Fin k → ℝ) :
    ‖⟪coordToVec e u, coordToVec e w⟫_𝕜‖ = |∑ i : Fin k, u i * w i| := by
  rw [inner_coordToVec, RCLike.norm_ofReal]
private lemma inner_basis_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u : Fin k → ℝ)
    (i : Fin k) : ⟪e i, coordToVec e u⟫_𝕜 = (u i : 𝕜) := by
  simp [coordToVec, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
private lemma norm_inner_coordToVec_basis {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    (u : Fin k → ℝ) (i : Fin k) : ‖⟪coordToVec e u, e i⟫_𝕜‖ = |u i| := by
  rw [← inner_conj_symm, inner_basis_coordToVec, RCLike.conj_ofReal, RCLike.norm_ofReal]
private lemma coordToVec_cons {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) (a : ℝ)
    (u : Fin m → ℝ) : coordToVec e (Fin.cons a u) =
      (a : 𝕜) • e 0 + (𝕜 ∙ e 0)ᗮ.subtype (coordToVec (tailOrthogonal e) u) := by
  rw [coordToVec, Fin.sum_univ_succ, Fin.cons_zero]; congr 1
  simp only [coordToVec, Fin.cons_succ, map_sum, map_smul, Submodule.coe_subtype,
    coe_tailOrthogonal_apply e]
private lemma coordToVec_scale {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (c : ℝ) (u : Fin k → ℝ) :
    coordToVec e (fun j ↦ c * u j) = (c : 𝕜) • coordToVec e u := by
  simp only [coordToVec, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; rfl
private lemma coordToVec_ne_zero {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) {u : Fin k → ℝ}
    {i : Fin k} (hi : u i ≠ 0) : coordToVec e u ≠ 0 := fun h0 ↦
  RCLike.ofReal_ne_zero.mpr hi (by rw [← inner_basis_coordToVec e u i, h0, inner_zero_right])

private noncomputable def coordFinset {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    (L : List (Fin k → ℝ)) : Finset V := by classical exact (L.map (coordToVec e)).toFinset
private lemma mem_coordFinset_iff {k : ℕ} {e : OrthonormalBasis (Fin k) 𝕜 V}
    {L : List (Fin k → ℝ)} {x : V} : x ∈ coordFinset e L ↔ ∃ u ∈ L, coordToVec e u = x := by
  classical simp [coordFinset]
private noncomputable def coordSeminorm {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    (L : List (Fin k → ℝ)) : Seminorm 𝕜 V := finsetSupInner 𝕜 (coordFinset e L)

private lemma norm_inner_le_coordSeminorm {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} {u : Fin k → ℝ} (hu : u ∈ L) (v : V) :
    ‖⟪v, coordToVec e u⟫_𝕜‖ ≤ coordSeminorm e L v :=
  norm_inner_le_finsetSupInner (𝕜 := 𝕜) (mem_coordFinset_iff.mpr ⟨u, hu, rfl⟩) v
private lemma coordSeminorm_le_iff {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} {v : V} {r : ℝ} (hr : 0 ≤ r) :
    coordSeminorm e L v ≤ r ↔ ∀ u ∈ L, ‖⟪v, coordToVec e u⟫_𝕜‖ ≤ r := by
  rw [coordSeminorm, finsetSupInner_le_iff hr]
  exact ⟨fun h u hu ↦ h _ (mem_coordFinset_iff.mpr ⟨u, hu, rfl⟩),
    fun h _ hx ↦ by rcases mem_coordFinset_iff.mp hx with ⟨u, hu, rfl⟩; exact h u hu⟩
private lemma exists_mem_eq_coordSeminorm {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} (hL : L ≠ []) (v : V) :
    ∃ u ∈ L, ‖⟪v, coordToVec e u⟫_𝕜‖ = coordSeminorm e L v := by
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ hL
  obtain ⟨_, hy, hy_eq⟩ := exists_mem_eq_finsetSupInner (𝕜 := 𝕜)
    ⟨coordToVec e u₀, mem_coordFinset_iff.mpr ⟨u₀, hu₀, rfl⟩⟩ v
  rcases mem_coordFinset_iff.mp hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, hy_eq⟩
private lemma coordSeminorm_eq_of_le_of_exists {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} {v : V} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ u ∈ L, ‖⟪v, coordToVec e u⟫_𝕜‖ ≤ M)
    (hex : ∃ u ∈ L, M ≤ ‖⟪v, coordToVec e u⟫_𝕜‖) : coordSeminorm e L v = M := by
  refine le_antisymm ((coordSeminorm_le_iff e hM).mpr hle) ?_
  rcases hex with ⟨u, hu, hMu⟩; exact hMu.trans (norm_inner_le_coordSeminorm e hu v)
private lemma inner_orth_cons_scale {m : ℕ} (e : OrthonormalBasis (Fin (m + 2)) 𝕜 V)
    (v' : (𝕜 ∙ e 0)ᗮ) (a σ : ℝ) (u : Fin (m + 1) → ℝ) :
    ‖⟪(v' : V), coordToVec e (Fin.cons a (fun j ↦ σ * u j))⟫_𝕜‖ =
      |σ| * ‖⟪v', coordToVec (tailOrthogonal e) u⟫_𝕜‖ := by
  have hv0 : ⟪(v' : V), e 0⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.2, map_zero]
  rw [coordToVec_cons, coordToVec_scale, inner_add_right, inner_smul_right, hv0, mul_zero,
    zero_add, map_smul, Submodule.coe_subtype, inner_smul_right, norm_mul, RCLike.norm_ofReal]; rfl
private lemma fin_one_repr_norm (e : OrthonormalBasis (Fin 1) 𝕜 V) (v : V) :
    v = ⟪e 0, v⟫_𝕜 • e 0 ∧ ‖v‖ = ‖⟪e 0, v⟫_𝕜‖ := by
  have hrepr : v = ⟪e 0, v⟫_𝕜 • e 0 := by
    conv_lhs => rw [← e.sum_repr' v]
    exact Fin.sum_univ_one fun i ↦ ⟪e i, v⟫_𝕜 • e i
  refine ⟨hrepr, ?_⟩; conv_lhs => rw [hrepr]; rw [norm_smul, e.orthonormal.1 0, mul_one]
private lemma decomp_orth_zero {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) (v : V) :
    ∃ v' : (𝕜 ∙ e 0)ᗮ,
      v = ⟪e 0, v⟫_𝕜 • e 0 + (v' : V) ∧ ‖v‖ ^ 2 = ‖⟪e 0, v⟫_𝕜‖ ^ 2 + ‖v'‖ ^ 2 := by
  have hmem : v - ⟪e 0, v⟫_𝕜 • e 0 ∈ (𝕜 ∙ e 0)ᗮ := by
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
  let v' : (𝕜 ∙ e 0)ᗮ := ⟨v - ⟪e 0, v⟫_𝕜 • e 0, hmem⟩
  have hv_eq : v = ⟪e 0, v⟫_𝕜 • e 0 + (v' : V) := by simp [v']
  have horth : ⟪⟪e 0, v⟫_𝕜 • e 0, (v' : V)⟫_𝕜 = 0 := by
    rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.2, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e 0, v⟫_𝕜 • e 0) (v' : V) horth
  rw [← hv_eq, norm_smul, e.orthonormal.1 0, mul_one, Submodule.norm_coe, ← sq, ← sq, ← sq] at hp
  exact ⟨v', hv_eq, hp⟩
private lemma tail_collinear_succ {m : ℕ} {e : OrthonormalBasis (Fin (m + 2)) 𝕜 V}
    {j : Fin (m + 1)} {u : V} (hu : ‖u‖ = 1) (horth : ∀ k < j.succ, ⟪e k, u⟫_𝕜 = 0)
    (hstep : ∀ u' : (𝕜 ∙ e 0)ᗮ, (u' : V) = u → ‖u'‖ = 1 →
      (∀ k < j, ⟪tailOrthogonal e k, u'⟫_𝕜 = 0) →
        ∃ α : 𝕜, ‖α‖ = 1 ∧ u' = α • tailOrthogonal e j) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ u = α • e j.succ := by
  obtain ⟨α, hα, hu'_eq⟩ := hstep
    ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth 0 (Fin.succ_pos j))⟩ rfl hu
    fun k hk ↦ by
      simpa only [Submodule.coe_inner, coe_tailOrthogonal_apply e] using
        horth k.succ (Fin.succ_lt_succ_iff.mpr hk)
  refine ⟨α, hα, ?_⟩
  simpa only [Submodule.coe_smul_of_tower, coe_tailOrthogonal_apply e] using
    congrArg (fun x : (𝕜 ∙ e 0)ᗮ ↦ (x : V)) hu'_eq
end CoordHelpers

section RealRestrictionHelpers
private noncomputable def realCoordVec {n : ℕ} (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm w
private lemma realCoordVec_ne_zero {n : ℕ} {w : Fin n → ℝ} {i : Fin n} (hi : w i ≠ 0) :
    realCoordVec w ≠ 0 := fun h0 ↦ hi (by change realCoordVec w i = 0; rw [h0]; rfl)
private lemma ofRealLinearIsometry_realCoordVec {n : ℕ} (w : Fin n → ℝ) :
    ofRealLinearIsometry n (realCoordVec w) =
      coordToVec (EuclideanSpace.basisFun (Fin n) ℂ) w := by
  ext j; simp only [ofRealLinearIsometry_apply, realCoordVec, coordToVec]
  change (w j : ℂ) = (∑ i : Fin n, (w i : ℂ) • EuclideanSpace.basisFun (Fin n) ℂ i) j
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
private lemma restrictReal_eq_zero_imp {n : ℕ} {f : Seminorm ℂ (EuclideanSpace ℂ (Fin n))}
    (hf : ∀ w, f w = 0 → w = 0) :
    ∀ w : EuclideanSpace ℝ (Fin n),
      ((f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap) w = 0 → w = 0 :=
  fun _ hx ↦ (ofRealLinearIsometry n).injective (hf _ hx)
private lemma restrictReal_orth {n : ℕ} {i : Fin n} {u : EuclideanSpace ℝ (Fin n)}
    (horth : ∀ k < i, ⟪EuclideanSpace.basisFun (Fin n) ℝ k, u⟫_ℝ = 0) :
    ∀ k < i, ⟪EuclideanSpace.basisFun (Fin n) ℂ k, ofRealLinearIsometry n u⟫_ℂ = 0 := fun k hk ↦ by
  rw [← ofRealLinearIsometry_basisFun, inner_ofRealLinearIsometry, horth k hk, Complex.ofReal_zero]
private lemma restrictReal_collinear {n : ℕ} {i : Fin n} {u : EuclideanSpace ℝ (Fin n)} {α : ℂ}
    (hα : ‖α‖ = 1) (hu : ofRealLinearIsometry n u = α • EuclideanSpace.basisFun (Fin n) ℂ i) :
    ∃ r : ℝ, ‖r‖ = 1 ∧ u = r • EuclideanSpace.basisFun (Fin n) ℝ i := by
  have hcoord : (u i : ℂ) = α := by
    simpa [EuclideanSpace.basisFun_apply] using congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) hu
  refine ⟨u i, by rw [← Complex.norm_real, hcoord, hα], ?_⟩
  ext j; have hj := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) hu
  rw [ofRealLinearIsometry_apply, ← hcoord] at hj
  rcases eq_or_ne j i with rfl | hji
  · simp [EuclideanSpace.basisFun_apply]
  · simpa [EuclideanSpace.basisFun_apply, hji] using hj
private lemma restrictReal_sum_eq {n : ℕ} (f : Seminorm ℂ (EuclideanSpace ℂ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ‖⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ‖ *
        ((f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap)
          (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      ∑ i : Fin n, ‖⟪ofRealLinearIsometry n v,
        EuclideanSpace.basisFun (Fin n) ℂ i⟫_ℂ‖ * f (EuclideanSpace.basisFun (Fin n) ℂ i) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [← ofRealLinearIsometry_basisFun, inner_ofRealLinearIsometry, Complex.norm_real]; rfl
end RealRestrictionHelpers

/-! ### 3. Asymptotic sharpness for $f$-minimal bases -/

section MinimalLowerBounds

private def minWitness (s : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ := (2 * s ^ 2) ^ (j : ℕ)
private noncomputable def realSgn (d : ℝ) : ℝ := by classical exact if 0 ≤ d then 1 else -1

private lemma realSgn_props (d : ℝ) :
    |realSgn d| = 1 ∧ realSgn d ^ 2 = 1 ∧ realSgn d * d = |d| := by
  dsimp only [realSgn]; split_ifs with hd
  · exact ⟨abs_one, one_pow 2, by rw [one_mul, abs_of_nonneg hd]⟩
  · exact ⟨by simp, by norm_num, by rw [neg_one_mul, abs_of_neg (not_le.mp hd)]⟩

private noncomputable def minBranches (s : ℝ) {m : ℕ} (u : Fin (m + 1) → ℝ) :
    List (Fin (m + 2) → ℝ) :=
  let sgn := realSgn (∑ j : Fin (m + 1), minWitness s m j * u j)
  [Fin.cons 1 (fun j ↦ (sgn * (s * (2 * s + 1))⁻¹) * u j),
   Fin.cons 1 (fun j ↦ (-sgn * (s ^ 2 * (2 * s + 1))⁻¹) * u j)]
private noncomputable def minVecs (s : ℝ) : (m : ℕ) → List (Fin (m + 1) → ℝ)
  | 0 => [fun _ ↦ 1]
  | m + 1 => (minVecs s m).flatMap (minBranches s)
private lemma minVecs_nonempty (s : ℝ) : ∀ m : ℕ, minVecs s m ≠ []
  | 0 => List.cons_ne_nil _ _
  | m + 1 => by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (minVecs_nonempty s m)
    exact fun hnil ↦ List.cons_ne_nil _ _ (List.flatMap_eq_nil_iff.mp hnil u hu)
private lemma minVecs_apply_zero (s : ℝ) : ∀ (m : ℕ) {u : Fin (m + 1) → ℝ},
    u ∈ minVecs s m → u 0 = 1
  | 0, _, hu => by rcases List.mem_singleton.mp hu with rfl; rfl
  | m + 1, _, hu => by
    rcases List.mem_flatMap.mp hu with ⟨_, _, hw⟩
    simp only [minBranches, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> rfl

private lemma min_scale_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    1 < (s * (2 * s + 1))⁻¹ ∧ 1 < (s ^ 2 * (2 * s + 1))⁻¹ ∧
      (s * (2 * s + 1))⁻¹ < (s ^ 2 * (2 * s + 1))⁻¹ := by
  have h1 : 0 < s * (2 * s + 1) := by nlinarith
  have h2 : s * (2 * s + 1) < 1 := by nlinarith
  have h3 : 0 < s ^ 2 * (2 * s + 1) := by positivity
  have h4 : s ^ 2 * (2 * s + 1) < s * (2 * s + 1) := by nlinarith
  exact ⟨(one_lt_inv₀ h1).mpr h2, (one_lt_inv₀ h3).mpr (h4.trans h2), inv_strictAnti₀ h3 h4⟩

private lemma dot_minWitness_cons (s σ : ℝ) {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 2),
        minWitness s (m + 1) i * Fin.cons (α := fun _ ↦ ℝ) 1 (fun j ↦ σ * u j) i) =
      1 + 2 * s ^ 2 * σ * ∑ j : Fin (m + 1), minWitness s m j * u j := by
  rw [Fin.sum_univ_succ (n := m + 1), show minWitness s (m + 1) 0 = 1 by simp [minWitness],
    Fin.cons_zero, mul_one]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [minWitness, Fin.val_succ, pow_succ', Fin.cons_succ]; ring

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private noncomputable def minSeminorm (s : ℝ) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) : Seminorm 𝕜 V := coordSeminorm e (minVecs s m)
private lemma minSeminorm_basis_zero (s : ℝ) {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) :
    minSeminorm s e (e 0) = 1 := by
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ (minVecs_nonempty s m)
  refine coordSeminorm_eq_of_le_of_exists e zero_le_one (fun u hu ↦ ?_) ⟨u₀, hu₀, ?_⟩
  · rw [inner_basis_coordToVec, minVecs_apply_zero s m hu, RCLike.ofReal_one, norm_one]
  · rw [inner_basis_coordToVec, minVecs_apply_zero s m hu₀, RCLike.ofReal_one, norm_one]
private lemma minSeminorm_tail {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 2)) 𝕜 V) (v' : (𝕜 ∙ e 0)ᗮ) :
    minSeminorm s e (v' : V) =
      (s ^ 2 * (2 * s + 1))⁻¹ * minSeminorm s (tailOrthogonal e) v' := by
  obtain ⟨ha1, ha2, ha12⟩ := min_scale_bounds hs0 hs1
  let a₂ : ℝ := (s ^ 2 * (2 * s + 1))⁻¹
  have ha₂_pos : 0 < a₂ := by linarith
  refine coordSeminorm_eq_of_le_of_exists e (mul_nonneg ha₂_pos.le (apply_nonneg _ _))
    (fun u' hu' ↦ ?_) ?_
  · rcases List.mem_flatMap.mp hu' with ⟨u, hu, hbr⟩
    have hle_sup := norm_inner_le_coordSeminorm (tailOrthogonal e) hu v'
    obtain ⟨hsgn_abs, _, _⟩ := realSgn_props (∑ j : Fin (m + 1), minWitness s m j * u j)
    simp only [minBranches, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> rw [inner_orth_cons_scale, abs_mul]
    · rw [hsgn_abs, one_mul, abs_of_pos (by linarith)]
      exact (mul_le_mul_of_nonneg_right ha12.le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hle_sup ha₂_pos.le)
    · rw [abs_neg, hsgn_abs, one_mul, abs_of_pos ha₂_pos]
      exact mul_le_mul_of_nonneg_left hle_sup ha₂_pos.le
  · obtain ⟨u, hu, hu_eq⟩ :=
      exists_mem_eq_coordSeminorm (tailOrthogonal e) (minVecs_nonempty s m) v'
    let sgn := realSgn (∑ j : Fin (m + 1), minWitness s m j * u j)
    refine ⟨Fin.cons 1 (fun j ↦ (-sgn * a₂) * u j),
      List.mem_flatMap.mpr ⟨u, hu, by simp [minBranches, sgn, a₂]⟩, ?_⟩
    rw [inner_orth_cons_scale, abs_mul, abs_neg, (realSgn_props _).1, one_mul,
      abs_of_pos ha₂_pos, hu_eq, minSeminorm]

private lemma norm_le_minSeminorm_and_unique_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) :
    (∀ v : V, ‖v‖ ≤ minSeminorm s e v) ∧
      (∀ v : V, ‖v‖ = 1 → minSeminorm s e v ≤ 1 → ∃ α : 𝕜, ‖α‖ = 1 ∧ v = α • e 0) := by
  induction m generalizing V with
  | zero =>
    have hc : coordToVec e (fun _ ↦ 1) = e 0 := by simp [coordToVec]
    refine ⟨fun v ↦ ?_, fun v hv _ ↦ ?_⟩
    · have hle := norm_inner_le_coordSeminorm e (L := [fun _ ↦ 1]) (List.mem_singleton.mpr rfl) v
      rwa [hc, norm_inner_symm, ← (fin_one_repr_norm e v).2] at hle
    · obtain ⟨hrepr, hnorm⟩ := fin_one_repr_norm e v; exact ⟨⟪e 0, v⟫_𝕜, hnorm.symm.trans hv, hrepr⟩
  | succ m ih =>
    obtain ⟨ih_norm, _⟩ := ih (tailOrthogonal e)
    obtain ⟨ha1, ha2, _⟩ := min_scale_bounds hs0 hs1
    have hkey : ∀ v : V, ∃ (α : 𝕜) (v' : (𝕜 ∙ e 0)ᗮ) (σ : ℝ),
        v = α • e 0 + (v' : V) ∧ ‖v‖ ^ 2 = ‖α‖ ^ 2 + ‖v'‖ ^ 2 ∧ 1 < σ ^ 2 ∧
          ‖α‖ ^ 2 + σ ^ 2 * ‖v'‖ ^ 2 ≤ minSeminorm s e v ^ 2 := fun v ↦ by
      obtain ⟨v', hv_eq, hpyth⟩ := decomp_orth_zero e v
      let α : 𝕜 := ⟪e 0, v⟫_𝕜
      obtain ⟨u, hu, hy_eq⟩ :=
        exists_mem_eq_coordSeminorm (tailOrthogonal e) (minVecs_nonempty s m) v'
      let w' : (𝕜 ∙ e 0)ᗮ := coordToVec (tailOrthogonal e) u
      let β : 𝕜 := ⟪v', w'⟫_𝕜
      have hv'_le_β : ‖v'‖ ≤ ‖β‖ := by have h1 := ih_norm v'; rwa [minSeminorm, ← hy_eq] at h1
      let t : ℝ := RCLike.re (star α) * RCLike.re β + RCLike.im (star α) * RCLike.im β
      let sgn := realSgn (∑ j : Fin (m + 1), minWitness s m j * u j)
      have hsgn_sq : sgn ^ 2 = 1 := (realSgn_props _).2.1
      let σ₁ := sgn * (s * (2 * s + 1))⁻¹
      let σ₂ := -sgn * (s ^ 2 * (2 * s + 1))⁻¹
      have hex_σ : ∃ σ : ℝ, 1 < σ ^ 2 ∧ 0 ≤ σ * t ∧
          Fin.cons 1 (fun j ↦ σ * u j) ∈ minVecs s (m + 1) := by
        have h1 : 1 < σ₁ ^ 2 := by dsimp [σ₁]; rw [mul_pow, hsgn_sq, one_mul]; nlinarith
        have h2 : 1 < σ₂ ^ 2 := by dsimp [σ₂]; rw [mul_pow, neg_sq, hsgn_sq, one_mul]; nlinarith
        have hprod : σ₁ * σ₂ ≤ 0 := by
          have : σ₁ * σ₂ = -((s * (2 * s + 1))⁻¹ * (s ^ 2 * (2 * s + 1))⁻¹) := by
            dsimp [σ₁, σ₂]
            linear_combination -((s * (2 * s + 1))⁻¹ * (s ^ 2 * (2 * s + 1))⁻¹) * hsgn_sq
          rw [this]; exact neg_nonpos.mpr (mul_nonneg (by linarith) (by linarith))
        have hopp : (σ₁ * t) * (σ₂ * t) ≤ 0 := by
          rw [show (σ₁ * t) * (σ₂ * t) = (σ₁ * σ₂) * t ^ 2 by ring]
          exact mul_nonpos_of_nonpos_of_nonneg hprod (sq_nonneg t)
        rcases le_total 0 (σ₁ * t) with hpos | hneg
        · exact ⟨σ₁, h1, hpos, List.mem_flatMap.mpr ⟨u, hu, by simp [minBranches, σ₁, sgn]⟩⟩
        · exact ⟨σ₂, h2, by nlinarith,
            List.mem_flatMap.mpr ⟨u, hu, by simp [minBranches, σ₂, sgn]⟩⟩
      obtain ⟨σ, hσ_sq, hσt, hbr⟩ := hex_σ
      let z : V := coordToVec e (Fin.cons 1 (fun j ↦ σ * u j))
      have hinner_vz : ⟪v, z⟫_𝕜 = star α + (σ : 𝕜) * β := by
        have he0u : ⟪e 0, (w' : V)⟫_𝕜 = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp w'.2
        have hve0 : ⟪v, e 0⟫_𝕜 = star α := by rw [← inner_conj_symm]; rfl
        have hvw' : ⟪v, (w' : V)⟫_𝕜 = β := by
          rw [hv_eq, inner_add_left, inner_smul_left, he0u, mul_zero, zero_add]; rfl
        rw [show z = e 0 + (σ : 𝕜) • (w' : V) by simp [z, w', coordToVec_cons, coordToVec_scale],
          inner_add_right, inner_smul_right, hve0, hvw']
      have hle_z := norm_inner_le_coordSeminorm e hbr v
      have hβ_sq : ‖v'‖ ^ 2 ≤ ‖β‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv'_le_β 2
      have hexp : ‖star α + (σ : 𝕜) * β‖ ^ 2 = ‖α‖ ^ 2 + σ ^ 2 * ‖β‖ ^ 2 + 2 * (σ * t) := by
        dsimp only [t]; rw [RCLike.norm_sq_eq_def, ← norm_star α, RCLike.norm_sq_eq_def,
          RCLike.norm_sq_eq_def, ← RCLike.real_smul_eq_coe_mul]
        simp only [map_add, RCLike.smul_re, RCLike.smul_im]; ring
      refine ⟨α, v', σ, hv_eq, hpyth, hσ_sq, ?_⟩
      calc
        ‖α‖ ^ 2 + σ ^ 2 * ‖v'‖ ^ 2 ≤ ‖α‖ ^ 2 + σ ^ 2 * ‖β‖ ^ 2 + 2 * (σ * t) := by nlinarith
        _ = ‖⟪v, z⟫_𝕜‖ ^ 2 := by rw [hinner_vz, hexp]
        _ ≤ minSeminorm s e v ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_z 2
    refine ⟨fun v ↦ ?_, fun v hv hfv ↦ ?_⟩
    · obtain ⟨α, v', σ, _, hpyth, hσ_sq, hsq_le⟩ := hkey v
      have : ‖v‖ ^ 2 ≤ minSeminorm s e v ^ 2 := by nlinarith [sq_nonneg ‖v'‖]
      nlinarith [norm_nonneg v, apply_nonneg (minSeminorm s e) v]
    · obtain ⟨α, v', σ, hv_eq, hpyth, hσ_sq, hsq_le⟩ := hkey v
      have hfv_sq : minSeminorm s e v ^ 2 ≤ 1 := by nlinarith [apply_nonneg (minSeminorm s e) v]
      have hv'_sq : ‖v'‖ ^ 2 = 0 := by rw [hv, one_pow] at hpyth; nlinarith [sq_nonneg ‖v'‖]
      have hv'_zero : (v' : V) = 0 :=
        Submodule.coe_eq_zero.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg v']))
      rw [hv'_zero, add_zero] at hv_eq
      exact ⟨α, by rwa [hv_eq, norm_smul, e.orthonormal.1 0, mul_one] at hv, hv_eq⟩

private lemma minSeminorm_props {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) :
    (∀ w : V, minSeminorm s e w = 0 → w = 0) ∧ IsMinimalBasis e (minSeminorm s e) ∧
      (∀ (i : Fin (m + 1)) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪e k, u⟫_𝕜 = 0) →
        minSeminorm s e u ≤ minSeminorm s e (e i) → ∃ α : 𝕜, ‖α‖ = 1 ∧ u = α • e i) := by
  refine ⟨fun v hv ↦ norm_eq_zero.mp (le_antisymm
    (hv ▸ (norm_le_minSeminorm_and_unique_zero hs0 hs1 e).1 v) (norm_nonneg v)), ?_⟩
  induction m generalizing V with
  | zero =>
    refine ⟨isMinimalBasis_fin_one e _, fun i u hu _ hle ↦ ?_⟩
    rw [Fin.eq_zero i] at hle ⊢; rw [minSeminorm_basis_zero] at hle
    exact (norm_le_minSeminorm_and_unique_zero hs0 hs1 e).2 u hu hle
  | succ m ih =>
    obtain ⟨ih_min, ih_uniq⟩ := ih (tailOrthogonal e)
    obtain ⟨_, ha2, _⟩ := min_scale_bounds hs0 hs1
    have ha2_pos : 0 < (s ^ 2 * (2 * s + 1))⁻¹ := by linarith
    refine ⟨(isMinimalBasis_succ_iff e _).mpr ⟨fun u hu ↦ ?_, ?_⟩, fun i u hu horth hle ↦ ?_⟩
    · change minSeminorm s e (e 0) ≤ minSeminorm s e u
      rw [minSeminorm_basis_zero, ← mem_sphere_zero_iff_norm.mp hu]
      exact (norm_le_minSeminorm_and_unique_zero hs0 hs1 e).1 u
    · rw [isMinimalBasis_iff] at ih_min ⊢; intro i u hu horth
      simp only [Seminorm.comp_apply, Submodule.coe_subtype, minSeminorm_tail hs0 hs1 e]
      exact mul_le_mul_of_nonneg_left (ih_min i u hu horth) ha2_pos.le
    · refine Fin.cases ?_ (fun j ↦ ?_) i horth hle
      · intro _ hle0; rw [minSeminorm_basis_zero] at hle0
        exact (norm_le_minSeminorm_and_unique_zero hs0 hs1 e).2 u hu hle0
      · intro horth' hle'
        refine tail_collinear_succ hu horth' fun u' hu'_coe hu' horth_u' ↦
          ih_uniq j u' hu' horth_u' (le_of_mul_le_mul_left ?_ ha2_pos)
        rwa [← minSeminorm_tail hs0 hs1 e u', ← minSeminorm_tail hs0 hs1 e (tailOrthogonal e j),
          hu'_coe, coe_tailOrthogonal_apply e]

private lemma minSeminorm_witness_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) :
    let w := coordToVec e (minWitness s m)
    1 ≤ minSeminorm s e w ∧ minSeminorm s e w < 1 + 2 * s ∧ (2 ^ (m + 1) - 1) * minSeminorm s e w <
      ∑ j : Fin (m + 1), |minWitness s m j| * (1 + 2 * s) ^ (2 * (j : ℕ) + 1) *
        minSeminorm s e (e j) := by
  induction m generalizing V with
  | zero =>
    have hw : coordToVec e (minWitness s 0) = e 0 := by simp [coordToVec, minWitness]
    rw [Fin.sum_univ_one]
    simp only [hw, minSeminorm_basis_zero, Fin.val_zero, minWitness, pow_zero, abs_one, mul_zero,
      zero_add, pow_one, one_mul, mul_one]
    exact ⟨le_rfl, by linarith, by norm_num; linarith⟩
  | succ m ih =>
    obtain ⟨ih_ge, ih_lt, ih_sum⟩ := ih (tailOrthogonal e)
    let w' := coordToVec (tailOrthogonal e) (minWitness s m)
    let w := coordToVec e (minWitness s (m + 1))
    let fw : ℝ := minSeminorm s (tailOrthogonal e) w'
    have hden : 0 < 2 * s + 1 := by linarith
    have hs_ne : s ≠ 0 := hs0.ne'
    have h2s_ne : 2 * s + 1 ≠ 0 := hden.ne'
    have hrec : minSeminorm s e w = 1 + 2 * s / (2 * s + 1) * fw := by
      have hfw_nn : 0 ≤ fw := apply_nonneg _ _
      refine coordSeminorm_eq_of_le_of_exists e (by positivity) (fun u' hu' ↦ ?_) ?_
      · rcases List.mem_flatMap.mp hu' with ⟨u, hu, hbr⟩; rw [norm_inner_coordToVec]
        let d := ∑ j : Fin (m + 1), minWitness s m j * u j
        have hd_le : |d| ≤ fw := by
          simpa only [d, fw, w', minSeminorm, norm_inner_coordToVec] using
            norm_inner_le_coordSeminorm (tailOrthogonal e) hu w'
        have hd_lt : |d| < 1 + 2 * s := hd_le.trans_lt ih_lt
        have hsgn_d : realSgn d * d = |d| := (realSgn_props d).2.2
        have hmul_fw : 2 * s / (2 * s + 1) * |d| ≤ 2 * s / (2 * s + 1) * fw :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
        simp only [minBranches, List.mem_cons, List.not_mem_nil, or_false] at hbr
        rcases hbr with rfl | rfl <;> rw [dot_minWitness_cons]
        · rw [show 1 + 2 * s ^ 2 * (realSgn d * (s * (2 * s + 1))⁻¹) * d =
            1 + 2 * s / (2 * s + 1) * |d| by rw [← hsgn_d]; field_simp, abs_of_pos (by positivity)]
          linarith
        · rw [show 1 + 2 * s ^ 2 * (-realSgn d * (s ^ 2 * (2 * s + 1))⁻¹) * d =
            1 - 2 / (2 * s + 1) * |d| by rw [← hsgn_d]; field_simp; ring]
          have h2d_lt : 2 / (2 * s + 1) * |d| < 2 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
          have hsmall : abs (1 - 2 / (2 * s + 1) * |d|) ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ 2 / (2 * s + 1) * |d| by positivity]⟩
          linarith [show 0 ≤ 2 * s / (2 * s + 1) * |d| by positivity]
      · obtain ⟨u, hu, hy_eq⟩ :=
          exists_mem_eq_coordSeminorm (tailOrthogonal e) (minVecs_nonempty s m) w'
        rw [norm_inner_coordToVec] at hy_eq
        let d : ℝ := ∑ j : Fin (m + 1), minWitness s m j * u j
        refine ⟨Fin.cons 1 (fun j ↦ (realSgn d * (s * (2 * s + 1))⁻¹) * u j),
          List.mem_flatMap.mpr ⟨u, hu, by simp [minBranches, d]⟩, ?_⟩
        rw [norm_inner_coordToVec, dot_minWitness_cons, show 1 + 2 * s ^ 2 *
          (realSgn d * (s * (2 * s + 1))⁻¹) * d = 1 + 2 * s / (2 * s + 1) * |d| by
            rw [← (realSgn_props d).2.2]; field_simp, abs_of_pos (by positivity),
          show |d| = fw from hy_eq]
    have hw_ge : 1 ≤ minSeminorm s e w := by
      rw [hrec]
      linarith [show 0 ≤ 2 * s / (2 * s + 1) * fw from
        mul_nonneg (by positivity) (by dsimp [fw]; linarith)]
    have hw_lt : minSeminorm s e w < 1 + 2 * s := by
      rw [hrec]; linarith [show 2 * s / (2 * s + 1) * fw < 2 * s by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; dsimp [fw]; nlinarith]
    refine ⟨hw_ge, hw_lt, ?_⟩
    have hw_le_mul : minSeminorm s e w ≤ (1 + 2 * s) * fw := by dsimp [fw]; nlinarith
    have h2pow : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have hstep : (2 ^ (m + 2) - 1) * minSeminorm s e w < (1 + 2 * s) *
        (1 + 2 * ∑ j : Fin (m + 1), |minWitness s m j| * (1 + 2 * s) ^ (2 * (j : ℕ) + 1) *
          minSeminorm s (tailOrthogonal e) (tailOrthogonal e j)) := by
      rw [show (2 ^ (m + 2) - 1 : ℝ) * minSeminorm s e w = minSeminorm s e w +
        2 * (2 ^ (m + 1) - 1) * minSeminorm s e w by ring]
      dsimp [fw] at hw_le_mul; nlinarith
    refine hstep.trans_eq ?_
    rw [Fin.sum_univ_succ (n := m + 1), show minWitness s (m + 1) 0 = 1 by simp [minWitness],
      abs_one, Fin.val_zero, mul_zero, zero_add, pow_one, minSeminorm_basis_zero, one_mul, mul_one,
      mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he_succ : minSeminorm s e (e j.succ) =
        (s ^ 2 * (2 * s + 1))⁻¹ * minSeminorm s (tailOrthogonal e) (tailOrthogonal e j) := by
      rw [← coe_tailOrthogonal_apply e, minSeminorm_tail hs0 hs1 e (tailOrthogonal e j)]
    rw [show minWitness s (m + 1) j.succ = 2 * s ^ 2 * minWitness s m j by
      simp [minWitness, pow_succ'], abs_mul, abs_of_pos (by positivity : 0 < 2 * s ^ 2), he_succ,
      Fin.val_succ, show 2 * ((j : ℕ) + 1) + 1 = (2 * (j : ℕ) + 1) + 2 by omega, pow_add]
    field_simp; ring

private lemma exists_min_witness_coord {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm 𝕜 V) (w : Fin (m + 1) → ℝ),
      w 0 = 1 ∧ (∀ u : V, f u = 0 → u = 0) ∧ IsMinimalBasis e f ∧
      (∀ (i : Fin (m + 1)) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪e k, u⟫_𝕜 = 0) →
        f u ≤ f (e i) → ∃ α : 𝕜, ‖α‖ = 1 ∧ u = α • e i) ∧
      (2 ^ (m + 1) - 1 - ε) * f (coordToVec e w) <
        ∑ i : Fin (m + 1), ‖⟪coordToVec e w, e i⟫_𝕜‖ * f (e i) := by
  let K : ℕ := 2 * m + 1
  let A : ℝ := 2 ^ (m + 1) - 1 - ε
  let g : ℝ → ℝ := fun x ↦ A * (1 + 2 * x) ^ K
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp ((by fun_prop : Continuous g).continuousAt (x := 0)) ε hε
  let s : ℝ := min (1 / 4) (δ / 2)
  have hs0 : 0 < s := lt_min (by norm_num) (half_pos hδ)
  have hs1 : s < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hscale_le : A * (1 + 2 * s) ^ K ≤ 2 ^ (m + 1) - 1 := by
    have hdist : dist (g s) (g 0) < ε := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq, show g 0 = A by simp [g]] at hdist
    linarith [(abs_lt.mp hdist).2, show A + ε = 2 ^ (m + 1) - 1 by simp [A]]
  let f := minSeminorm s e; let w := minWitness s m
  obtain ⟨hdef, hmin, huniq⟩ := minSeminorm_props hs0 hs1 e
  obtain ⟨hfw_ge, _, hsum_lt⟩ := minSeminorm_witness_bounds hs0 hs1 e
  refine ⟨f, w, by simp [w, minWitness], hdef, hmin, huniq, ?_⟩
  have hsum_le : (∑ j : Fin (m + 1), |w j| * (1 + 2 * s) ^ (2 * (j : ℕ) + 1) * f (e j)) ≤
      (1 + 2 * s) ^ K * ∑ j : Fin (m + 1), ‖⟪coordToVec e w, e j⟫_𝕜‖ * f (e j) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [norm_inner_coordToVec_basis]
    have hpow : (1 + 2 * s) ^ (2 * (j : ℕ) + 1) ≤ (1 + 2 * s) ^ K :=
      pow_le_pow_right₀ (by linarith) (by dsimp [K]; omega)
    nlinarith [mul_nonneg (abs_nonneg (w j)) (apply_nonneg f (e j))]
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ (1 + 2 * s) ^ K by positivity)
  calc
    (1 + 2 * s) ^ K * (A * f (coordToVec e w))
      = (A * (1 + 2 * s) ^ K) * f (coordToVec e w) := by ring
    _ ≤ (2 ^ (m + 1) - 1) * f (coordToVec e w) :=
      mul_le_mul_of_nonneg_right hscale_le (by linarith)
    _ < ∑ j : Fin (m + 1), |w j| * (1 + 2 * s) ^ (2 * (j : ℕ) + 1) * f (e j) := hsum_lt
    _ ≤ (1 + 2 * s) ^ K * ∑ j : Fin (m + 1), ‖⟪coordToVec e w, e j⟫_𝕜‖ * f (e j) := hsum_le

/-- **Sharpness of `2 ^ n - 1` for $f$-minimal orthonormal bases** (strict inequality, `RCLike`
generality): for any `n ≥ 1`, any `Fin n`-indexed orthonormal basis `e` of `V`, and any `ε > 0`,
there exist a positive-definite `𝕜`-seminorm `f` on `V` and a nonzero `v : V` such that `e` is
$f$-minimal, unique up to `AreEquivalent`, and
`(2 ^ n - 1 - ε) * f v < ∑ i, ‖⟪v, e i⟫_𝕜‖ * f (e i)`. -/
theorem exists_isMinimalBasis_unique_lt {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm 𝕜 V) (v : V), v ≠ 0 ∧ (∀ w : V, f w = 0 → w = 0) ∧ IsMinimalBasis e f ∧
      (∀ b : OrthonormalBasis (Fin n) 𝕜 V, IsMinimalBasis b f ↔ AreEquivalent e b) ∧
      (2 ^ n - 1 - ε) * f v < ∑ i : Fin n, ‖⟪v, e i⟫_𝕜‖ * f (e i) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨f, w, hw0, hdef, hmin, huniq, hlt⟩ := exists_min_witness_coord e hε
    exact ⟨f, coordToVec e w, coordToVec_ne_zero e (hw0 ▸ one_ne_zero), hdef, hmin,
      fun b ↦ isMinimalBasis_iff_areEquivalent_of_unique hmin huniq b, hlt⟩

/-- **Sharpness of `2 ^ n - 1` for $f$-minimal orthonormal bases** (non-strict inequality, `RCLike`
generality): weakening the strict bound of `exists_isMinimalBasis_unique_lt` to `≤`. -/
theorem exists_isMinimalBasis_unique_le {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm 𝕜 V) (v : V), v ≠ 0 ∧ (∀ w : V, f w = 0 → w = 0) ∧ IsMinimalBasis e f ∧
      (∀ b : OrthonormalBasis (Fin n) 𝕜 V, IsMinimalBasis b f ↔ AreEquivalent e b) ∧
      (2 ^ n - 1 - ε) * f v ≤ ∑ i : Fin n, ‖⟪v, e i⟫_𝕜‖ * f (e i) := by
  obtain ⟨f, v, hv, hdef, hmin, huniq, hlt⟩ := exists_isMinimalBasis_unique_lt e hn hε
  exact ⟨f, v, hv, hdef, hmin, huniq, hlt.le⟩

/-- **Simultaneous complex and real Euclidean sharpness of `2 ^ n - 1` for $f$-minimal bases**
(strict inequality): for any `n ≥ 1` and `ε > 0`, there exist a norm `f` on
`EuclideanSpace ℂ (Fin n)` and a nonzero `v : EuclideanSpace ℝ (Fin n)` such that the standard
basis is the unique (up to equivalence) $f$-minimal basis on `ℂⁿ`, `v` violates the
$(2^n - 1 - \varepsilon)$ inverted triangle inequality on `ℂⁿ`, and the real restriction of `f`
along `ofRealLinearIsometry n` satisfies the same properties on `ℝⁿ`. -/
theorem exists_isMinimalBasis_complex_lt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm ℂ (EuclideanSpace ℂ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
      v ≠ 0 ∧ (∀ w, f w = 0 → w = 0) ∧ IsMinimalBasis (EuclideanSpace.basisFun (Fin n) ℂ) f ∧
      (∀ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        IsMinimalBasis b f ↔ AreEquivalent (EuclideanSpace.basisFun (Fin n) ℂ) b) ∧
      (2 ^ n - 1 - ε) * f (ofRealLinearIsometry n v) < ∑ i : Fin n,
        ‖⟪ofRealLinearIsometry n v, EuclideanSpace.basisFun (Fin n) ℂ i⟫_ℂ‖ *
          f (EuclideanSpace.basisFun (Fin n) ℂ i) ∧
      let fR : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
        (f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap
      (∀ w, fR w = 0 → w = 0) ∧ IsMinimalBasis (EuclideanSpace.basisFun (Fin n) ℝ) fR ∧
      (∀ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        IsMinimalBasis b fR ↔ AreEquivalent (EuclideanSpace.basisFun (Fin n) ℝ) b) ∧
      (2 ^ n - 1 - ε) * fR v <
        ∑ i : Fin n, ‖⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ‖ *
          fR (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨f, w, hw0, hdef, hmin, huniq, hlt⟩ :=
      exists_min_witness_coord (EuclideanSpace.basisFun (Fin (m + 1)) ℂ) hε
    let fR := (f.restrictScalars ℝ).comp (ofRealLinearIsometry (m + 1)).toLinearMap
    have hminR : IsMinimalBasis (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) fR := by
      rw [isMinimalBasis_iff]; intro i u hu horth
      change f (ofRealLinearIsometry (m + 1) _) ≤ _; rw [ofRealLinearIsometry_basisFun]
      exact (isMinimalBasis_iff _ _).mp hmin i _
        (((ofRealLinearIsometry (m + 1)).norm_map u).trans hu) (restrictReal_orth horth)
    have huniqR : ∀ b, IsMinimalBasis b fR ↔
        AreEquivalent (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) b :=
      isMinimalBasis_iff_areEquivalent_of_unique hminR fun i u hu horth hle ↦ by
        obtain ⟨α, hα, hcol⟩ := huniq i _
          (((ofRealLinearIsometry (m + 1)).norm_map u).trans hu)
          (restrictReal_orth horth) (by rwa [← ofRealLinearIsometry_basisFun])
        exact restrictReal_collinear hα hcol
    let v : EuclideanSpace ℝ (Fin (m + 1)) := realCoordVec w
    have hlt_C : (2 ^ (m + 1) - 1 - ε) * f (ofRealLinearIsometry (m + 1) v) <
        ∑ i : Fin (m + 1), ‖⟪ofRealLinearIsometry (m + 1) v,
          EuclideanSpace.basisFun (Fin (m + 1)) ℂ i⟫_ℂ‖ *
          f (EuclideanSpace.basisFun (Fin (m + 1)) ℂ i) := by
      rw [ofRealLinearIsometry_realCoordVec]; exact hlt
    refine ⟨f, v, realCoordVec_ne_zero (hw0 ▸ one_ne_zero), hdef, hmin,
      fun b ↦ isMinimalBasis_iff_areEquivalent_of_unique hmin huniq b, hlt_C,
      restrictReal_eq_zero_imp hdef, hminR, huniqR, ?_⟩
    rwa [restrictReal_sum_eq]

/-- **Simultaneous complex and real Euclidean sharpness of `2 ^ n - 1` for $f$-minimal bases**
(non-strict inequality): weakening the strict inequalities of
`exists_isMinimalBasis_complex_lt` to `≤`. -/
theorem exists_isMinimalBasis_complex_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm ℂ (EuclideanSpace ℂ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
      v ≠ 0 ∧ (∀ w, f w = 0 → w = 0) ∧ IsMinimalBasis (EuclideanSpace.basisFun (Fin n) ℂ) f ∧
      (∀ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        IsMinimalBasis b f ↔ AreEquivalent (EuclideanSpace.basisFun (Fin n) ℂ) b) ∧
      (2 ^ n - 1 - ε) * f (ofRealLinearIsometry n v) ≤ ∑ i : Fin n,
        ‖⟪ofRealLinearIsometry n v, EuclideanSpace.basisFun (Fin n) ℂ i⟫_ℂ‖ *
          f (EuclideanSpace.basisFun (Fin n) ℂ i) ∧
      let fR : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
        (f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap
      (∀ w, fR w = 0 → w = 0) ∧ IsMinimalBasis (EuclideanSpace.basisFun (Fin n) ℝ) fR ∧
      (∀ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        IsMinimalBasis b fR ↔ AreEquivalent (EuclideanSpace.basisFun (Fin n) ℝ) b) ∧
      (2 ^ n - 1 - ε) * fR v ≤
        ∑ i : Fin n, ‖⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ‖ *
          fR (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  obtain ⟨f, v, hv, hdef, hminC, huniqC, hltC, hdefR, hminR, huniqR, hltR⟩ :=
    exists_isMinimalBasis_complex_lt hn hε
  exact ⟨f, v, hv, hdef, hminC, huniqC, hltC.le, hdefR, hminR, huniqR, hltR.le⟩

end MinimalLowerBounds

end Papers.arxiv_2303_03210

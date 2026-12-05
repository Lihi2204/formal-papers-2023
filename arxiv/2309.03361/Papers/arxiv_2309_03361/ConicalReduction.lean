module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Nurminski, Roman Tarasov, "Linear
   Optimization by Conical Projection", arXiv:2309.03361, https://arxiv.org/abs/2309.03361v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConicalProjection.PolyhedralConical

/-!
# Exact Conical Projection Reduction for Linear Optimization

This module formalizes Section 1.3 of Evgeni Nurminski and Roman Tarasov, *"Linear Optimization by
Conical Projection"* (`arXiv:2309.03361`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Polyhedral feasible sets and exact single-projection equivalence**: representation of outer
   polyhedral feasible sets `polyhedralSet a b = {x : E | ∀ i, inner ℝ (a i) x ≤ b i}`,
   finite-threshold exact projection equivalence `theorem2_exact_projection_equivalence` for
   unique linear minimizers, the bounded-polytope extreme-point specialization
   `theorem2_exact_projection_equivalence_bounded`, and ray-projection objective monotonicity
   `hilbertProjection_ray_obj_antitone`.
2. **Shifted least-norm problem**: translation of the penalized projection problem to the origin
   via `shiftedRhs` and `shiftedPolyhedralSet`, exact set-translation and squared-norm infimum
   identities (`shiftedPolyhedralSet_eq_image`, `shifted_leastNorm_sq_eq`), Hilbert projection
   translation (`proj_sub_smul_eq_add_proj_zero`), and least-norm attainment
   (`isLeast_shifted_leastNorm_sq`).
3. **Homogenized conical projection reformulation and Algorithm 1**: construction of the extended
   finitely generated cone `extendedCone` and target `extendedTarget` in `WithLp 2 (E × ℝ)`,
   conical projection `conicalProjectionPoint` and minimum-distance characterization
   `isLeast_conicalProjectionPoint_dist_sq`, least-norm to conical-distance duality
   `shifted_leastNorm_sq_add_one_eq_inv_conical_dist_sq`, exact recovery via `algorithm1Recover`
   (`algorithm1Recover_eq_hilbertProjection`), and finite-threshold exactness
   `algorithm1_conical_projection_correct`.
4. **Algorithm 1 recovery-formula erratum witness**: explicit bounded one-dimensional counterexample
   `algorithm1_literal_formula_counterexample` demonstrating why the literal Step 3 expression
   `(1 / zStar.snd) • zStar.fst + θ • c` fails to recover the unique LP minimizer while
   `algorithm1Recover` succeeds.

## Main declarations

- `polyhedralSet`, `polyhedralSet_def`, `mem_polyhedralSet_iff`,
  `polyhedralSet_eq_iInter_halfspaces`, `convex_polyhedralSet`, `isClosed_polyhedralSet`,
  `theorem2_exact_projection_equivalence`, `theorem2_exact_projection_equivalence_bounded`,
  `hilbertProjection_ray_obj_antitone`.
- `shiftedRhs`, `shiftedRhs_def`, `shiftedRhs_apply`, `shiftedPolyhedralSet`,
  `shiftedPolyhedralSet_def`, `mem_shiftedPolyhedralSet_iff`, `nonempty_shiftedPolyhedralSet_iff`,
  `convex_shiftedPolyhedralSet`, `isClosed_shiftedPolyhedralSet`, `shiftedPolyhedralSet_eq_image`,
  `shifted_leastNorm_sq_eq`, `proj_sub_smul_eq_add_proj_zero`, `isLeast_shifted_leastNorm_sq`.
- `extendedCone`, `extendedCone_def`, `mem_extendedCone_iff`, `extendedCone_eq_pointedCone_hull`,
  `extendedTarget`, `extendedTarget_def`, `extendedTarget_fst`, `extendedTarget_snd`,
  `conicalProjectionPoint`, `conicalProjectionPoint_def`, `conicalProjectionPoint_mem`,
  `conicalProjectionPoint_snd_nonneg`, `conicalProjectionPoint_snd_le_one`,
  `nonempty_polyhedralSet_iff_conicalProjectionPoint_snd_lt_one`,
  `isLeast_conicalProjectionPoint_dist_sq`, `shifted_leastNorm_sq_add_one_eq_inv_conical_dist_sq`,
  `algorithm1Recover`, `algorithm1Recover_def`, `algorithm1Recover_apply`,
  `algorithm1Recover_eq_hilbertProjection`, `algorithm1_conical_projection_correct`.
- `algorithm1_literal_formula_counterexample`.

## Source correspondence

Anchored to Section 1 of Nurminski–Tarasov (`arXiv:2309.03361`):

- `\label{lineq}`: `polyhedralSet`, `polyhedralSet_eq_iInter_halfspaces`, `convex_polyhedralSet`,
  `isClosed_polyhedralSet`.
- `\label{prl}` (Theorem 2): `theorem2_exact_projection_equivalence` (unbounded-domain
  generalization) and `theorem2_exact_projection_equivalence_bounded` (bounded polyhedron
  specialization).
- `\label{x}`, `\label{nlineq}`: `shiftedRhs`, `shiftedPolyhedralSet`,
  `shiftedPolyhedralSet_eq_image`, `shifted_leastNorm_sq_eq`, `proj_sub_smul_eq_add_proj_zero`,
  `isLeast_shifted_leastNorm_sq`.
- `\label{conic}`, `\label{prep}`: `extendedCone`, `extendedCone_eq_pointedCone_hull`,
  `extendedTarget`.
- `\label{propro}`: `conicalProjectionPoint`, `isLeast_conicalProjectionPoint_dist_sq`,
  `shifted_leastNorm_sq_add_one_eq_inv_conical_dist_sq`.
- `\label{proalgo}` (Algorithm 1): `algorithm1Recover`, `algorithm1Recover_eq_hilbertProjection`,
  `algorithm1_conical_projection_correct`, `algorithm1_literal_formula_counterexample`.

## Formalization Notes

In Section 1 of `arXiv:2309.03361`, Algorithm 1 contains two typographical/sign
discrepancies relative to the derivation in `\label{x}`–`\label{nlineq}` and Section 2:

1. In Step 1, the shift vector is printed as $x^c = x - 0c$ (and $x^0$ is omitted
   from the input header), whereas `\label{nlineq}` defines $b^c = b - A(x^0 - \theta c)$ with
   shift $x^0 - \theta c$.
2. In Step 3, for $\prc{\bar p}{\mathrm{Co}(\bar A)} = (y^c, \xi)$, the
   recovery formula is written as $x^\star = y^c / \xi + \theta c$. As shown in Section 2 (for
   $x^0 = 0$) and proved in `algorithm1Recover_eq_hilbertProjection`, the least-norm point of
   $\{y : A y \leq b^c\}$ is $y^c / (\xi - 1)$ (for $\xi < 1$), so translating back to the original
   coordinates gives $x^\star = y^c / (\xi - 1) + (x^0 - \theta c)$ (`algorithm1Recover`). On the
   bounded 1D LP $\min_{-1 \leq x \leq 1} x$ with $x^0 = 0$ and $\theta = 2$,
   `algorithm1_literal_formula_counterexample` proves that $(y^c, \xi) = (-1/2, 1/2)$, so the
   literal expression $y^c / \xi + \theta c$ evaluates to $1 \neq -1 = x^\star$, whereas
   `algorithm1Recover` yields $-1 = x^\star$.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2309_03361

/-! ### 1. Polyhedral feasible sets and exact single-projection equivalence -/

section PolyhedralProjection

/-- Outer half-space polyhedron `{x : E | ∀ i, inner ℝ (a i) x ≤ b i}` defined by constraint
normals `a : m → E` and right-hand side bounds `b : m → ℝ` in a real inner product space `E`. -/
def polyhedralSet {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) : Set E :=
  Optimization.innerPolyhedron a b

/-- Definitional equality for `polyhedralSet`. -/
lemma polyhedralSet_def {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) :
    polyhedralSet a b = Optimization.innerPolyhedron a b :=
  rfl

/-- Membership in `polyhedralSet a b` holds if and only if `inner ℝ (a i) x ≤ b i` for every
`i`. -/
@[simp, grind =]
lemma mem_polyhedralSet_iff {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : m → E} {b : m → ℝ} {x : E} :
    x ∈ polyhedralSet a b ↔ ∀ i, inner ℝ (a i) x ≤ b i :=
  Optimization.mem_innerPolyhedron_iff

/-- Representation of `polyhedralSet a b` as the indexed intersection of closed half-spaces
`{x : E | inner ℝ (a i) x ≤ b i}`. -/
theorem polyhedralSet_eq_iInter_halfspaces {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : m → E) (b : m → ℝ) :
    polyhedralSet a b = ⋂ i : m, {x : E | inner ℝ (a i) x ≤ b i} := by
  ext x
  simp

/-- Every `polyhedralSet a b` is convex in `E`. -/
theorem convex_polyhedralSet {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) :
    Convex ℝ (polyhedralSet a b) :=
  Optimization.convex_innerPolyhedron a b

/-- Every `polyhedralSet a b` is topologically closed in `E`. -/
theorem isClosed_polyhedralSet {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) :
    IsClosed (polyhedralSet a b) :=
  Optimization.isClosed_innerPolyhedron a b

/-- **Exact finite-threshold projection equivalence**: if `xStar` is the unique minimizer of
`inner ℝ c ·` over a finite-constraint polyhedron `polyhedralSet a b` in a finite-dimensional real
inner product space `E`, then for any `x0 : E` there exists `θc > 0` such that the Hilbert metric
projection of `x0 - θ • c` onto `polyhedralSet a b` equals `xStar` for all `θ ≥ θc`. -/
theorem theorem2_exact_projection_equivalence {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite m]
    (a : m → E) (b : m → ℝ) {c xStar : E} (hxStar : xStar ∈ polyhedralSet a b)
    (huniq : ∀ x ∈ polyhedralSet a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x)
    (x0 : E) :
    ∃ θc > (0 : ℝ), ∀ θ ≥ θc,
      GameTheory.hilbertProjection (polyhedralSet a b) ⟨xStar, hxStar⟩
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)
        (x0 - θ • c) = xStar :=
  Optimization.exists_pos_forall_ge_hilbertProjection_eq_of_unique_min a b hxStar huniq x0

/-- **Bounded-polyhedron exact projection equivalence**: specialization of exact finite-threshold
projection equivalence to a bounded polyhedron `polyhedralSet a b`, proved directly via
Krein–Milman extreme-point representation and vertex separation. -/
theorem theorem2_exact_projection_equivalence_bounded {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite m]
    (a : m → E) (b : m → ℝ) (hbdd : Bornology.IsBounded (polyhedralSet a b))
    {c xStar : E} (hxStar : xStar ∈ polyhedralSet a b)
    (huniq : ∀ x ∈ polyhedralSet a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x)
    (x0 : E) :
    ∃ θc > (0 : ℝ), ∀ θ ≥ θc,
      GameTheory.hilbertProjection (polyhedralSet a b) ⟨xStar, hxStar⟩
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)
        (x0 - θ • c) = xStar := by
  classical
  have hxStar_ext : xStar ∈ Set.extremePoints ℝ (polyhedralSet a b) := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hxStar, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    rw [openSegment_eq_image] at hseg
    obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hseg
    have hle : ∀ x ∈ polyhedralSet a b, inner ℝ c xStar ≤ inner ℝ c x := by
      intro x hx
      rcases eq_or_ne x xStar with rfl | hne
      · exact le_rfl
      · exact (huniq x hx hne).le
    have hEq_inner : inner ℝ c xStar = (1 - t) * inner ℝ c x₁ + t * inner ℝ c x₂ := by
      rw [← hcomb, inner_add_right, inner_smul_right, inner_smul_right]
    have h_one : inner ℝ c xStar = (1 - t) * inner ℝ c xStar + t * inner ℝ c xStar := by
      ring
    by_contra hne₁
    have hlt₁ : inner ℝ c xStar < inner ℝ c x₁ := huniq x₁ hx₁ hne₁
    have hle₂ : inner ℝ c xStar ≤ inner ℝ c x₂ := hle x₂ hx₂
    have hpos : 0 < 1 - t := sub_pos.mpr ht1
    nlinarith
  have hEpts_fin : (Set.extremePoints ℝ (polyhedralSet a b)).Finite :=
    Optimization.finite_extremePoints_innerPolyhedron a b
  let V : Finset E := hEpts_fin.toFinset
  have hV_coe : (V : Set E) = Set.extremePoints ℝ (polyhedralSet a b) :=
    hEpts_fin.coe_toFinset
  have hV_hull : convexHull ℝ (V : Set E) = polyhedralSet a b := by
    rw [hV_coe]
    exact Optimization.convexHull_extremePoints_innerPolyhedron hbdd
  let V' : Finset E := V.erase xStar
  have h_halfspace_conv : ∀ θ : ℝ,
      Convex ℝ {y : E | inner ℝ ((x0 - θ • c) - xStar) (y - xStar) ≤ 0} := by
    intro θ y₁ hy₁ y₂ hy₂ u v hu hv huv
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    have hsplit : (u • y₁ + v • y₂) - xStar = u • (y₁ - xStar) + v • (y₂ - xStar) := by
      calc (u • y₁ + v • y₂) - xStar
          = (u • y₁ + v • y₂) - (u + v) • xStar := by rw [huv, one_smul]
        _ = u • (y₁ - xStar) + v • (y₂ - xStar) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hu hy₁)
      (mul_nonpos_of_nonneg_of_nonpos hv hy₂)
  have h_from_vertices : ∀ θ : ℝ,
      (∀ v ∈ V', inner ℝ ((x0 - θ • c) - xStar) (v - xStar) ≤ 0) →
      GameTheory.hilbertProjection (polyhedralSet a b) ⟨xStar, hxStar⟩
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)
        (x0 - θ • c) = xStar := by
    intro θ hV'
    symm
    refine (GameTheory.eq_hilbertProjection_iff ⟨xStar, hxStar⟩
      (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)).mpr
      ⟨hxStar, fun y hy ↦ ?_⟩
    rw [← hV_hull] at hy
    refine convexHull_min (fun v hv ↦ ?_) (h_halfspace_conv θ) hy
    simp only [Set.mem_ofPred_eq]
    rcases eq_or_ne v xStar with rfl | hne
    · simp
    · exact hV' v (Finset.mem_erase.mpr ⟨hne, hv⟩)
  rcases V'.eq_empty_or_nonempty with hV'_empty | hV'
  · refine ⟨1, zero_lt_one, fun θ _ ↦ h_from_vertices θ fun v hv ↦ ?_⟩
    rw [hV'_empty] at hv
    exact False.elim (Finset.notMem_empty v hv)
  · have hpos_diff : ∀ v ∈ V', 0 < inner ℝ c (v - xStar) := by
      intro v hv
      obtain ⟨hne, hvV⟩ := Finset.mem_erase.mp hv
      have hv_ext : v ∈ Set.extremePoints ℝ (polyhedralSet a b) := hV_coe ▸ hvV
      have hv_mem : v ∈ polyhedralSet a b := extremePoints_subset hv_ext
      rw [inner_sub_right, sub_pos]
      exact huniq v hv_mem hne
    let δ : ℝ := V'.inf' hV' (fun v ↦ inner ℝ c (v - xStar))
    have hδ : 0 < δ := (Finset.lt_inf'_iff hV').mpr hpos_diff
    let M : ℝ := V'.sup' hV' (fun v ↦ inner ℝ (x0 - xStar) (v - xStar))
    let θc : ℝ := (max M 0 + 1) / δ
    have hθc : 0 < θc := div_pos (by linarith [le_max_right M 0]) hδ
    refine ⟨θc, hθc, fun θ hθ ↦ h_from_vertices θ fun v hv ↦ ?_⟩
    have hθ_pos : 0 < θ := lt_of_lt_of_le hθc hθ
    have hv_δ : δ ≤ inner ℝ c (v - xStar) := Finset.inf'_le (fun v ↦ inner ℝ c (v - xStar)) hv
    have hv_M : inner ℝ (x0 - xStar) (v - xStar) ≤ M :=
      Finset.le_sup' (fun v ↦ inner ℝ (x0 - xStar) (v - xStar)) hv
    have hsplit : (x0 - θ • c) - xStar = (x0 - xStar) - θ • c := by abel
    rw [hsplit, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have hmul1 : θ * δ ≤ θ * inner ℝ c (v - xStar) :=
      mul_le_mul_of_nonneg_left hv_δ hθ_pos.le
    have hmul2 : max M 0 + 1 ≤ θ * δ := by
      calc max M 0 + 1 = θc * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ θ * δ := mul_le_mul_of_nonneg_right hθ hδ.le
    linarith [le_max_left M 0]

/-- Along the penalty ray `θ ↦ x0 - θ • c`, the linear objective `inner ℝ c ·` evaluated at
the Hilbert projection onto a nonempty polyhedron `polyhedralSet a b` is antitone in `θ`. -/
theorem hilbertProjection_ray_obj_antitone {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : m → E) (b : m → ℝ) (hne : (polyhedralSet a b).Nonempty) (x0 c : E) :
    Antitone (fun θ : ℝ ↦ inner ℝ c
      (GameTheory.hilbertProjection (polyhedralSet a b) hne
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b) (x0 - θ • c))) := by
  intro θ₁ θ₂ hθ
  rcases eq_or_lt_of_le hθ with rfl | hlt
  · exact le_rfl
  · set p₁ := GameTheory.hilbertProjection (polyhedralSet a b) hne
      (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b) (x0 - θ₁ • c)
    set p₂ := GameTheory.hilbertProjection (polyhedralSet a b) hne
      (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b) (x0 - θ₂ • c)
    have h₁ : inner ℝ ((x0 - θ₁ • c) - p₁) (p₂ - p₁) ≤ 0 :=
      GameTheory.inner_hilbertProjection_le_zero hne (isClosed_polyhedralSet a b).isComplete
        (convex_polyhedralSet a b) (x0 - θ₁ • c)
        (GameTheory.hilbertProjection_mem _ hne _ _ (x0 - θ₂ • c))
    have h₂ : inner ℝ ((x0 - θ₂ • c) - p₂) (p₁ - p₂) ≤ 0 :=
      GameTheory.inner_hilbertProjection_le_zero hne (isClosed_polyhedralSet a b).isComplete
        (convex_polyhedralSet a b) (x0 - θ₂ • c)
        (GameTheory.hilbertProjection_mem _ hne _ _ (x0 - θ₁ • c))
    have hneg : p₁ - p₂ = -(p₂ - p₁) := by abel
    rw [hneg, inner_neg_right] at h₂
    have hcomb : inner ℝ (((x0 - θ₁ • c) - p₁) - ((x0 - θ₂ • c) - p₂)) (p₂ - p₁) ≤ 0 := by
      rw [inner_sub_left]
      linarith
    have hsplit : ((x0 - θ₁ • c) - p₁) - ((x0 - θ₂ • c) - p₂) =
        (θ₂ - θ₁) • c + (p₂ - p₁) := by
      rw [sub_smul]
      abel
    rw [hsplit, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hcomb
    have hprod : (θ₂ - θ₁) * inner ℝ c (p₂ - p₁) ≤ 0 := by
      linarith [sq_nonneg ‖p₂ - p₁‖]
    have hinner_nonpos : inner ℝ c (p₂ - p₁) ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hlt)
    rw [inner_sub_right] at hinner_nonpos
    linarith

end PolyhedralProjection

/-! ### 2. Shifted least-norm reformulation -/

section ShiftedLeastNorm

/-- Shifted constraint right-hand side `b^c = b - A(x^0 - θ c)` translating the origin of the
projection problem to `x^0 - θ c`. -/
def shiftedRhs {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) : m → ℝ :=
  Optimization.shiftedRhs a b x0 c θ

/-- Definitional equality for `shiftedRhs`. -/
lemma shiftedRhs_def {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    shiftedRhs a b x0 c θ = Optimization.shiftedRhs a b x0 c θ :=
  rfl

/-- Coordinatewise formula `b i - inner ℝ (a i) (x0 - θ • c)` for `shiftedRhs`. -/
@[simp, grind =]
lemma shiftedRhs_apply {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) (i : m) :
    shiftedRhs a b x0 c θ i = b i - inner ℝ (a i) (x0 - θ • c) := by
  rw [shiftedRhs_def, Optimization.shiftedRhs_def]

/-- Shifted polyhedral feasible set `X_{θ, c} = {y : E | ∀ i, inner ℝ (a i) y ≤ b^c i}`. -/
def shiftedPolyhedralSet {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) : Set E :=
  polyhedralSet a (shiftedRhs a b x0 c θ)

/-- Definitional equality for `shiftedPolyhedralSet`. -/
lemma shiftedPolyhedralSet_def {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    shiftedPolyhedralSet a b x0 c θ = polyhedralSet a (shiftedRhs a b x0 c θ) :=
  rfl

/-- Membership in `shiftedPolyhedralSet a b x0 c θ` holds if and only if
`y + (x0 - θ • c) ∈ polyhedralSet a b`. -/
@[simp, grind =]
lemma mem_shiftedPolyhedralSet_iff {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : m → E} {b : m → ℝ} {x0 c : E} {θ : ℝ} {y : E} :
    y ∈ shiftedPolyhedralSet a b x0 c θ ↔ y + (x0 - θ • c) ∈ polyhedralSet a b :=
  Optimization.mem_shiftedPolyhedron_iff

/-- Nonemptiness of `shiftedPolyhedralSet a b x0 c θ` is equivalent to nonemptiness of
`polyhedralSet a b`. -/
lemma nonempty_shiftedPolyhedralSet_iff {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    (shiftedPolyhedralSet a b x0 c θ).Nonempty ↔ (polyhedralSet a b).Nonempty :=
  Optimization.nonempty_shiftedPolyhedron_iff a b x0 c θ

/-- Every `shiftedPolyhedralSet a b x0 c θ` is convex in `E`. -/
theorem convex_shiftedPolyhedralSet {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    Convex ℝ (shiftedPolyhedralSet a b x0 c θ) :=
  convex_polyhedralSet a (shiftedRhs a b x0 c θ)

/-- Every `shiftedPolyhedralSet a b x0 c θ` is topologically closed in `E`. -/
theorem isClosed_shiftedPolyhedralSet {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    IsClosed (shiftedPolyhedralSet a b x0 c θ) :=
  isClosed_polyhedralSet a (shiftedRhs a b x0 c θ)

/-- Exact translation identity `shiftedPolyhedralSet a b x0 c θ =
(fun x ↦ x - (x0 - θ • c)) '' polyhedralSet a b`. -/
theorem shiftedPolyhedralSet_eq_image {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    shiftedPolyhedralSet a b x0 c θ =
      (fun x ↦ x - (x0 - θ • c)) '' polyhedralSet a b := by
  ext y
  rw [mem_shiftedPolyhedralSet_iff, Set.mem_image]
  refine ⟨fun hy ↦ ⟨y + (x0 - θ • c), hy, add_sub_cancel_right y (x0 - θ • c)⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa [sub_add_cancel] using hx

/-- Equality of squared-norm infima between projecting `x0 - θ • c` onto `polyhedralSet a b`
and finding the least-norm point in `shiftedPolyhedralSet a b x0 c θ`. -/
theorem shifted_leastNorm_sq_eq {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : m → E) (b : m → ℝ)
    (hne : (polyhedralSet a b).Nonempty) (x0 c : E) (θ : ℝ) :
    sInf ((fun x ↦ ‖x - (x0 - θ • c)‖ ^ 2) '' polyhedralSet a b) =
      sInf ((fun y ↦ ‖y‖ ^ 2) '' shiftedPolyhedralSet a b x0 c θ) := by
  have hneShift : (shiftedPolyhedralSet a b x0 c θ).Nonempty :=
    (nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne
  have himg :
      (fun x ↦ ‖x - (x0 - θ • c)‖ ^ 2) '' polyhedralSet a b =
        (fun y ↦ ‖y‖ ^ 2) '' shiftedPolyhedralSet a b x0 c θ := by
    rw [shiftedPolyhedralSet_eq_image, Set.image_image]
  have hbdd1 : BddBelow ((fun x ↦ ‖x - (x0 - θ • c)‖ ^ 2) '' polyhedralSet a b) :=
    ⟨0, fun _ ⟨_, _, hxEq⟩ ↦ hxEq ▸ sq_nonneg _⟩
  have hbdd2 : BddBelow ((fun y ↦ ‖y‖ ^ 2) '' shiftedPolyhedralSet a b x0 c θ) :=
    ⟨0, fun _ ⟨_, _, hyEq⟩ ↦ hyEq ▸ sq_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hneShift.image _) fun r hr ↦ ?_
    rw [← himg] at hr
    exact csInf_le hbdd1 hr
  · refine le_csInf (hne.image _) fun r hr ↦ ?_
    rw [himg] at hr
    exact csInf_le hbdd2 hr

/-- Translates the Hilbert projection of `x0 - θ • c` onto `polyhedralSet a b` to the Hilbert
projection of `0` onto `shiftedPolyhedralSet a b x0 c θ` plus `x0 - θ • c`. -/
theorem proj_sub_smul_eq_add_proj_zero {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : m → E) (b : m → ℝ)
    (hne : (polyhedralSet a b).Nonempty) (x0 c : E) (θ : ℝ) :
    GameTheory.hilbertProjection (polyhedralSet a b) hne
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)
        (x0 - θ • c) =
      GameTheory.hilbertProjection (shiftedPolyhedralSet a b x0 c θ)
        ((nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne)
        (isClosed_shiftedPolyhedralSet a b x0 c θ).isComplete
        (convex_shiftedPolyhedralSet a b x0 c θ) 0 + (x0 - θ • c) :=
  Optimization.hilbertProjection_sub_smul_eq_add a b hne x0 c θ

/-- Attainment of the shifted least squared norm `‖y‖ ^ 2` over `shiftedPolyhedralSet a b x0 c θ`
at the Hilbert projection of `0`. -/
theorem isLeast_shifted_leastNorm_sq {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : m → E) (b : m → ℝ)
    (hne : (polyhedralSet a b).Nonempty) (x0 c : E) (θ : ℝ) :
    IsLeast ((fun y ↦ ‖y‖ ^ 2) '' shiftedPolyhedralSet a b x0 c θ)
      (‖GameTheory.hilbertProjection (shiftedPolyhedralSet a b x0 c θ)
        ((nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne)
        (isClosed_shiftedPolyhedralSet a b x0 c θ).isComplete
        (convex_shiftedPolyhedralSet a b x0 c θ) 0‖ ^ 2) := by
  set hneShift := (nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne
  set wStar := GameTheory.hilbertProjection (shiftedPolyhedralSet a b x0 c θ)
    hneShift (isClosed_shiftedPolyhedralSet a b x0 c θ).isComplete
    (convex_shiftedPolyhedralSet a b x0 c θ) 0
  refine ⟨⟨wStar, GameTheory.hilbertProjection_mem _ hneShift _ _ 0, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist : ‖0 - wStar‖ ≤ ‖0 - y‖ := by
    rw [GameTheory.norm_sub_hilbertProjection_eq_iInf]
    have hbdd :
        BddBelow (Set.range fun w : (shiftedPolyhedralSet a b x0 c θ : Set E) ↦ ‖0 - w.1‖) :=
      ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨y, hy⟩
  rw [zero_sub, zero_sub, norm_neg, norm_neg] at hdist
  exact sq_le_sq' (by linarith [norm_nonneg wStar, norm_nonneg y]) hdist

end ShiftedLeastNorm

/-! ### 3. Conical projection reformulation and Algorithm 1 -/

section ConicalProjectionAlgorithm

/-- Homogenized finitely generated proper cone `\mathrm{Co}(\bar A)` in `WithLp 2 (E × ℝ)`
generated by `{(a i, -(shiftedRhs a b x0 c θ i)) | i : m}`. -/
noncomputable def extendedCone {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) : ProperCone ℝ (WithLp 2 (E × ℝ)) :=
  Optimization.homogenizedCone a (shiftedRhs a b x0 c θ)

/-- Definitional equality for `extendedCone`. -/
lemma extendedCone_def {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    extendedCone a b x0 c θ = Optimization.homogenizedCone a (shiftedRhs a b x0 c θ) :=
  rfl

/-- Membership in `extendedCone a b x0 c θ` holds if and only if `z` is a nonnegative linear
combination of `Optimization.homogenizedGen a (shiftedRhs a b x0 c θ)`. -/
@[simp, grind =]
lemma mem_extendedCone_iff {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    {a : m → E} {b : m → ℝ} {x0 c : E} {θ : ℝ} {z : WithLp 2 (E × ℝ)} :
    z ∈ extendedCone a b x0 c θ ↔
      ∃ u : m → ℝ, (∀ i, 0 ≤ u i) ∧
        ∑ i, u i • Optimization.homogenizedGen a (shiftedRhs a b x0 c θ) i = z :=
  Optimization.mem_homogenizedCone_iff

/-- Carrier equality expressing `extendedCone a b x0 c θ` as the pointed conical hull of the
rows `{(a i, -b^c i) | i : m}` of `\bar A = [A, -b^c]`. -/
theorem extendedCone_eq_pointedCone_hull {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    (extendedCone a b x0 c θ : Set (WithLp 2 (E × ℝ))) =
      (PointedCone.hull ℝ
        (Set.range fun i ↦ Optimization.homogenizedGen a (shiftedRhs a b x0 c θ) i) :
        Set (WithLp 2 (E × ℝ))) := by
  rw [extendedCone_def, Optimization.homogenizedCone_def, ProperCone.fgSpan_def,
    ProperCone.coe_ofFG]

/-- Target point `(0, 1)` in `WithLp 2 (E × ℝ)` projected onto `extendedCone a b x0 c θ`. -/
def extendedTarget (E : Type*) [Zero E] : WithLp 2 (E × ℝ) :=
  Optimization.homogenizedTarget E

/-- Definitional equality for `extendedTarget`. -/
lemma extendedTarget_def (E : Type*) [Zero E] :
    extendedTarget E = Optimization.homogenizedTarget E :=
  rfl

/-- First coordinate of `extendedTarget E`. -/
@[simp]
lemma extendedTarget_fst (E : Type*) [Zero E] : (extendedTarget E).fst = 0 :=
  Optimization.homogenizedTarget_fst E

/-- Second coordinate of `extendedTarget E`. -/
@[simp]
lemma extendedTarget_snd (E : Type*) [Zero E] : (extendedTarget E).snd = 1 :=
  Optimization.homogenizedTarget_snd E

/-- Orthogonal projection `conicalProjectionPoint a b x0 c θ` of `extendedTarget E` onto
`extendedCone a b x0 c θ`. -/
noncomputable def conicalProjectionPoint {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) : WithLp 2 (E × ℝ) :=
  (extendedCone a b x0 c θ).proj (extendedTarget E)

/-- Definitional equality for `conicalProjectionPoint`. -/
lemma conicalProjectionPoint_def {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    conicalProjectionPoint a b x0 c θ = (extendedCone a b x0 c θ).proj (extendedTarget E) :=
  rfl

/-- `conicalProjectionPoint a b x0 c θ` belongs to `extendedCone a b x0 c θ`. -/
theorem conicalProjectionPoint_mem {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    conicalProjectionPoint a b x0 c θ ∈ extendedCone a b x0 c θ :=
  (extendedCone a b x0 c θ).proj_mem (extendedTarget E)

/-- The vertical coordinate `(conicalProjectionPoint a b x0 c θ).snd` is nonnegative. -/
theorem conicalProjectionPoint_snd_nonneg {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    0 ≤ (conicalProjectionPoint a b x0 c θ).snd :=
  Optimization.proj_snd_nonneg a (shiftedRhs a b x0 c θ)

/-- The vertical coordinate `(conicalProjectionPoint a b x0 c θ).snd` is at most `1`. -/
theorem conicalProjectionPoint_snd_le_one {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    (conicalProjectionPoint a b x0 c θ).snd ≤ 1 :=
  Optimization.proj_snd_le_one a (shiftedRhs a b x0 c θ)

/-- `polyhedralSet a b` is nonempty if and only if `(conicalProjectionPoint a b x0 c θ).snd < 1`. -/
theorem nonempty_polyhedralSet_iff_conicalProjectionPoint_snd_lt_one {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    (polyhedralSet a b).Nonempty ↔ (conicalProjectionPoint a b x0 c θ).snd < 1 := by
  rw [← nonempty_shiftedPolyhedralSet_iff a b x0 c θ]
  exact Optimization.nonempty_innerPolyhedron_iff_proj_snd_lt_one a (shiftedRhs a b x0 c θ)

/-- `conicalProjectionPoint a b x0 c θ` attains the minimum squared Euclidean distance from
`extendedTarget E` to `extendedCone a b x0 c θ`. -/
theorem isLeast_conicalProjectionPoint_dist_sq {E m : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (x0 c : E) (θ : ℝ) :
    IsLeast
      ((fun z : WithLp 2 (E × ℝ) ↦ ‖z - extendedTarget E‖ ^ 2) ''
        (extendedCone a b x0 c θ : Set (WithLp 2 (E × ℝ))))
      (‖conicalProjectionPoint a b x0 c θ - extendedTarget E‖ ^ 2) := by
  refine ⟨⟨conicalProjectionPoint a b x0 c θ, conicalProjectionPoint_mem a b x0 c θ, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hdist :
      ‖extendedTarget E - conicalProjectionPoint a b x0 c θ‖ ≤ ‖extendedTarget E - z‖ := by
    rw [conicalProjectionPoint_def, extendedCone_def, extendedTarget_def,
      ProperCone.norm_sub_proj_eq_iInf]
    have hbdd :
        BddBelow
          (Set.range fun w : (Optimization.homogenizedCone a (shiftedRhs a b x0 c θ) :
              Set (WithLp 2 (E × ℝ))) ↦
            ‖Optimization.homogenizedTarget E - w.1‖) :=
      ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨z, hz⟩
  dsimp only
  rw [norm_sub_rev z (extendedTarget E),
    norm_sub_rev (conicalProjectionPoint a b x0 c θ) (extendedTarget E)]
  have hnn1 : 0 ≤ ‖extendedTarget E - conicalProjectionPoint a b x0 c θ‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖extendedTarget E - z‖ := norm_nonneg _
  exact sq_le_sq' (by linarith) hdist

private lemma conicalLeastNormPoint_conicalProjectionPoint_eq {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (polyhedralSet a b).Nonempty) (x0 c : E) (θ : ℝ) :
    Optimization.conicalLeastNormPoint (conicalProjectionPoint a b x0 c θ) =
      GameTheory.hilbertProjection (shiftedPolyhedralSet a b x0 c θ)
        ((nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne)
        (isClosed_shiftedPolyhedralSet a b x0 c θ).isComplete
        (convex_shiftedPolyhedralSet a b x0 c θ) 0 :=
  Optimization.conicalLeastNormPoint_eq_hilbertProjection_zero
    ((nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne)

/-- Exact reciprocal-distance relation linking the penalized squared-norm infimum over
`polyhedralSet a b` to the squared conical projection distance
`‖conicalProjectionPoint a b x0 c θ - extendedTarget E‖ ^ 2`. -/
theorem shifted_leastNorm_sq_add_one_eq_inv_conical_dist_sq {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (polyhedralSet a b).Nonempty) (x0 c : E) (θ : ℝ) :
    (1 / 2 : ℝ) * (sInf ((fun x ↦ ‖x - (x0 - θ • c)‖ ^ 2) '' polyhedralSet a b) + 1) =
      1 / (2 * ‖conicalProjectionPoint a b x0 c θ - extendedTarget E‖ ^ 2) := by
  have hneShift : (shiftedPolyhedralSet a b x0 c θ).Nonempty :=
    (nonempty_shiftedPolyhedralSet_iff a b x0 c θ).mpr hne
  have hleast := isLeast_shifted_leastNorm_sq a b hne x0 c θ
  rw [shifted_leastNorm_sq_eq a b hne x0 c θ, hleast.csInf_eq, norm_sub_rev,
    ← conicalLeastNormPoint_conicalProjectionPoint_eq a b hne x0 c θ]
  exact Optimization.half_norm_sq_add_one_conicalLeastNormPoint hneShift

/-- Perspective recovery map `z ↦ (1 / (z.snd - 1)) • z.fst + (x0 - θ • c)` reconstructing the
primal linear program point from the conical projection `z = (y^c, ξ)` whenever `ξ < 1`. -/
noncomputable def algorithm1Recover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x0 c : E) (θ : ℝ) (z : WithLp 2 (E × ℝ)) : E :=
  Optimization.conicalLeastNormPoint z + (x0 - θ • c)

/-- Definitional equality for `algorithm1Recover`. -/
lemma algorithm1Recover_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x0 c : E) (θ : ℝ) (z : WithLp 2 (E × ℝ)) :
    algorithm1Recover x0 c θ z = Optimization.conicalLeastNormPoint z + (x0 - θ • c) :=
  rfl

/-- Explicit coordinate formula `(1 / (z.snd - 1)) • z.fst + (x0 - θ • c)` for
`algorithm1Recover`. -/
lemma algorithm1Recover_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x0 c : E) (θ : ℝ) (z : WithLp 2 (E × ℝ)) :
    algorithm1Recover x0 c θ z = (1 / (z.snd - 1)) • z.fst + (x0 - θ • c) := by
  rw [algorithm1Recover_def, Optimization.conicalLeastNormPoint_def]

/-- For any nonempty polyhedron `polyhedralSet a b` and any penalty parameter `θ : ℝ`,
`algorithm1Recover x0 c θ (conicalProjectionPoint a b x0 c θ)` coincides with the Hilbert metric
projection of `x0 - θ • c` onto `polyhedralSet a b`. -/
theorem algorithm1Recover_eq_hilbertProjection {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) (hne : (polyhedralSet a b).Nonempty) (x0 c : E) (θ : ℝ) :
    algorithm1Recover x0 c θ (conicalProjectionPoint a b x0 c θ) =
      GameTheory.hilbertProjection (polyhedralSet a b) hne
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b) (x0 - θ • c) := by
  rw [algorithm1Recover_def, conicalLeastNormPoint_conicalProjectionPoint_eq a b hne x0 c θ,
    ← proj_sub_smul_eq_add_proj_zero a b hne x0 c θ]

/-- **Correctness of conical projection linear optimization**: if `xStar ∈ polyhedralSet a b`
uniquely minimizes `inner ℝ c ·` over `polyhedralSet a b`, then for any starting point `x0 : E`
there exists `θc > 0` such that for all `θ ≥ θc`, `(conicalProjectionPoint a b x0 c θ).snd < 1`
and `algorithm1Recover x0 c θ (conicalProjectionPoint a b x0 c θ) = xStar`. -/
theorem algorithm1_conical_projection_correct {E m : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m]
    (a : m → E) (b : m → ℝ) {c xStar : E} (hxStar : xStar ∈ polyhedralSet a b)
    (huniq : ∀ x ∈ polyhedralSet a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x)
    (x0 : E) :
    ∃ θc > (0 : ℝ), ∀ θ ≥ θc,
      (conicalProjectionPoint a b x0 c θ).snd < 1 ∧
        algorithm1Recover x0 c θ (conicalProjectionPoint a b x0 c θ) = xStar :=
  Optimization.conicalLP_exact_recovery a b hxStar huniq x0

end ConicalProjectionAlgorithm

/-! ### 4. Erratum witness for the literal conical recovery expression -/

section LiteralFormulaCounterexample

/-- Explicit counterexample on the bounded one-dimensional interval `[-1, 1]` cut out by `x ≤ 1`
and `-x ≤ 1`, with `c = 1`, `xStar = -1`, `x0 = 0`, and `θ = 2`, proving that
`zStar = (extendedCone a b x0 c θ).proj (extendedTarget ℝ)` equals `WithLp.toLp 2 (-1 / 2, 1 / 2)`,
that `zStar.snd ≠ 0` and `hilbertProjection (polyhedralSet a b) ... (x0 - θ • c) = xStar`, and
that the literal recovery expression `(1 / zStar.snd) • zStar.fst + θ • c` evaluates to `1 ≠ -1`,
whereas `algorithm1Recover x0 c θ zStar = -1 = xStar`. -/
theorem algorithm1_literal_formula_counterexample :
    ∃ (a b : Fin 2 → ℝ) (c xStar x0 θ : ℝ)
      (hne : (polyhedralSet a b).Nonempty),
      a = ![1, -1] ∧
      b = ![1, 1] ∧
      c = 1 ∧
      xStar = -1 ∧
      x0 = 0 ∧
      θ = 2 ∧
      0 < θ ∧
      polyhedralSet a b = Set.Icc (-1 : ℝ) 1 ∧
      Bornology.IsBounded (polyhedralSet a b) ∧
      xStar ∈ polyhedralSet a b ∧
      (∀ x ∈ polyhedralSet a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x) ∧
      GameTheory.hilbertProjection (polyhedralSet a b) hne
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)
        (x0 - θ • c) = xStar ∧
      let zStar := (extendedCone a b x0 c θ).proj (extendedTarget ℝ)
      zStar = WithLp.toLp 2 ((-1 / 2 : ℝ), (1 / 2 : ℝ)) ∧
      zStar.snd ≠ 0 ∧
      (1 / zStar.snd) • zStar.fst + θ • c = 1 ∧
      (1 / zStar.snd) • zStar.fst + θ • c ≠ xStar ∧
      algorithm1Recover x0 c θ zStar = xStar := by
  let a : Fin 2 → ℝ := ![1, -1]
  let b : Fin 2 → ℝ := ![1, 1]
  let c : ℝ := 1
  let xStar : ℝ := -1
  let x0 : ℝ := 0
  let θ : ℝ := 2
  have hpoly_eq : polyhedralSet a b = Set.Icc (-1 : ℝ) 1 := by
    ext x
    rw [mem_polyhedralSet_iff, Fin.forall_fin_two, Set.mem_Icc]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    constructor <;> intro h <;> constructor <;> linarith
  have hbdd : Bornology.IsBounded (polyhedralSet a b) := by
    rw [hpoly_eq]
    exact Metric.isBounded_Icc (-1 : ℝ) 1
  have hxStar : xStar ∈ polyhedralSet a b := by
    rw [hpoly_eq, Set.mem_Icc]
    norm_num [xStar]
  have hne : (polyhedralSet a b).Nonempty := ⟨xStar, hxStar⟩
  have huniq : ∀ x ∈ polyhedralSet a b, x ≠ xStar → inner ℝ c xStar < inner ℝ c x := by
    intro x hx hne'
    rw [hpoly_eq, Set.mem_Icc] at hx
    simp only [c, xStar, RCLike.inner_apply, conj_trivial]
    have hlt : -1 < x := lt_of_le_of_ne hx.1 (by simpa [xStar] using hne'.symm)
    linarith
  have hproj :
      GameTheory.hilbertProjection (polyhedralSet a b) hne
        (isClosed_polyhedralSet a b).isComplete (convex_polyhedralSet a b)
        (x0 - θ • c) = xStar := by
    symm
    refine (GameTheory.eq_hilbertProjection_iff hne (isClosed_polyhedralSet a b).isComplete
      (convex_polyhedralSet a b)).mpr ⟨hxStar, fun y hy ↦ ?_⟩
    rw [hpoly_eq, Set.mem_Icc] at hy
    simp only [x0, θ, c, xStar, smul_eq_mul, mul_one, zero_sub, sub_neg_eq_add,
      RCLike.inner_apply, conj_trivial]
    nlinarith [hy.1]
  let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((-1 / 2 : ℝ), (1 / 2 : ℝ))
  have hshift0 : shiftedRhs a b x0 c θ 0 = 3 := by
    rw [shiftedRhs_apply]
    simp [a, b, x0, c, θ]
    norm_num
  have hshift1 : shiftedRhs a b x0 c θ 1 = -1 := by
    rw [shiftedRhs_apply]
    simp [a, b, x0, c, θ]
    norm_num
  have hw_mem : w ∈ extendedCone a b x0 c θ := by
    rw [mem_extendedCone_iff]
    refine ⟨![0, 1 / 2], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two, Optimization.homogenizedGen_def, Optimization.homogenizedGen_def,
      hshift0, hshift1]
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    simp [a, w]
    norm_num
  have hw_orth : inner ℝ (extendedTarget ℝ - w) w = 0 := by
    rw [WithLp.prod_inner_apply]
    simp [w]
    norm_num
  have hw_polar : extendedTarget ℝ - w ∈ (extendedCone a b x0 c θ).polar := by
    rw [ProperCone.mem_polar_iff]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_extendedCone_iff.mp hz
    rw [sum_inner, Fin.sum_univ_two, real_inner_smul_left, real_inner_smul_left]
    have hg0 :
        inner ℝ (Optimization.homogenizedGen a (shiftedRhs a b x0 c θ) 0)
          (extendedTarget ℝ - w) = -1 := by
      rw [Optimization.homogenizedGen_def, hshift0, WithLp.prod_inner_apply]
      simp [a, w]
      norm_num
    have hg1 :
        inner ℝ (Optimization.homogenizedGen a (shiftedRhs a b x0 c θ) 1)
          (extendedTarget ℝ - w) = 0 := by
      rw [Optimization.homogenizedGen_def, hshift1, WithLp.prod_inner_apply]
      simp [a, w]
      norm_num
    rw [hg0, hg1]
    linarith [hu 0, hu 1]
  have hzStar_eq : (extendedCone a b x0 c θ).proj (extendedTarget ℝ) = w :=
    (ProperCone.eq_proj_iff.mpr ⟨hw_mem, hw_orth, hw_polar⟩).symm
  refine ⟨a, b, c, xStar, x0, θ, hne, rfl, rfl, rfl, rfl, rfl, rfl, by norm_num,
    hpoly_eq, hbdd, hxStar, huniq, hproj, ?_⟩
  dsimp only
  rw [hzStar_eq]
  refine ⟨rfl, by simp [w], ?_, ?_, ?_⟩
  · simp [w, θ, c]
    norm_num
  · simp [w, θ, c, xStar]
    norm_num
  · rw [algorithm1Recover_apply]
    simp [w, x0, θ, c, xStar]
    norm_num

end LiteralFormulaCounterexample

end Papers.arxiv_2309_03361

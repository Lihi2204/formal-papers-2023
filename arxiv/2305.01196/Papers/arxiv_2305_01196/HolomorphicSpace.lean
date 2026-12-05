/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Boris Shektman, "On
   simultaneous similarity of families of commuting operators", arXiv:2305.01196 (v1),
   https://arxiv.org/abs/2305.01196v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.HardyMultidisk
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscHardyHilbert
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import Papers.arxiv_2305_01196.Defs

/-!
# Holomorphic Function Spaces and the Multivariate Polydisc Hardy Space

This module develops the general holomorphic function space framework and canonical multivariate
polydisc Hardy realization from Section 4 of Kouchekian and Shekhtman, *On simultaneous similarity
of families of commuting operators* (`arXiv:2305.01196v1`):

1. **Holomorphic function spaces (`Papers.arxiv_2305_01196.IsHolomorphicFunctionSpace`)**:
   characterization of normed complex spaces of functions on $\Omega \subseteq \mathbb{C}^m$ in
   which $\mathbb{C}[z_1, \dots, z_m]$ is dense, with canonical polynomial embedding `polyInSpace`,
   injectivity on nonempty open $\Omega$, Closed Graph Theorem bridge
   `exists_bounded_coordMul_of_continuous_eval`, and commutativity, polynomial evaluation, and
   $1$-cyclicity of bounded coordinate-multiplication tuples `M`.
2. **Canonical multivariate polydisc Hardy function space
   (`Complex.PolydiscHardySpace`)**: the canonical Hilbert space of holomorphic functions on the
   open unit polydisc `PolydiscHardy.unitPolydisc m = Metric.ball (0 : Fin m → ℂ) 1`, equipped with
   `IsHolomorphicFunctionSpace`, bounded coordinate multiplications `PolydiscHardy.coordMul`, and
   infinite-dimensionality for $m > 0$.

## Main declarations

* `Papers.arxiv_2305_01196.IsHolomorphicFunctionSpace`,
  `Papers.arxiv_2305_01196.polyInSpace`,
  `Papers.arxiv_2305_01196.polyInSpace_injective`,
  `Papers.arxiv_2305_01196.exists_bounded_coordMul_of_continuous_eval`,
  `Papers.arxiv_2305_01196.isCommutingTuple_of_coordMul`,
  `Papers.arxiv_2305_01196.aevalOfCommute_coordMul_one`,
  `Papers.arxiv_2305_01196.isCyclicTuple_coordMul_one`,
  `Papers.arxiv_2305_01196.isKCyclic_coordMul`: general holomorphic function space API and Closed
  Graph Theorem bridge.
* `Papers.arxiv_2305_01196.PolydiscHardy.unitPolydisc_eq_ball`,
  `Papers.arxiv_2305_01196.PolydiscHardy.instIsHolomorphicFunctionSpace`,
  `Papers.arxiv_2305_01196.PolydiscHardy.instIsHolomorphicFunctionSpaceBall`,
  `Papers.arxiv_2305_01196.PolydiscHardy.coordMul`,
  `Papers.arxiv_2305_01196.PolydiscHardy.coordMul_apply_of_mem`,
  `Papers.arxiv_2305_01196.PolydiscHardy.continuous_eval`,
  `Papers.arxiv_2305_01196.PolydiscHardy.not_finiteDimensional_polydiscHardySpace`,
  `Papers.arxiv_2305_01196.PolydiscHardy.toHardyMultidiskEquiv_polyInSpace_one`:
  `IsHolomorphicFunctionSpace` realization and coordinate multiplication on
  `Complex.PolydiscHardySpace m`.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 4, holomorphic function spaces $\mathcal{X}(\Omega)$ and polydisc Hardy spaces
    (lines 327–335):
    `Papers.arxiv_2305_01196.IsHolomorphicFunctionSpace`,
    `Papers.arxiv_2305_01196.polyInSpace`,
    `Papers.arxiv_2305_01196.isCommutingTuple_of_coordMul`,
    `Papers.arxiv_2305_01196.aevalOfCommute_coordMul_one`,
    `Papers.arxiv_2305_01196.isCyclicTuple_coordMul_one`,
    `Complex.PolydiscHardySpace`,
    `Papers.arxiv_2305_01196.PolydiscHardy.coordMul`.

## Formalization notes

See `Papers/arxiv_2305_01196/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2305_01196/HolomorphicErrata.lean` for sharpness counterexamples documenting the
omitted continuity and invariance hypotheses in Section 4.
-/

public section

namespace Papers.arxiv_2305_01196

open scoped Topology

private theorem polynomial_eq_zero_of_eval_eq_zero_on_ball {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {q : Polynomial ℂ} (hq : ∀ z ∈ Metric.ball z₀ r, Polynomial.eval z q = 0) : q = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot q ?_
  let f : ℕ → ℂ := fun n ↦ z₀ + ((r / (n + 2 : ℝ) : ℝ) : ℂ)
  have hfinj : Function.Injective f := fun m n hmn ↦ by
    have hreal : r / (m + 2 : ℝ) = r / (n + 2 : ℝ) :=
      Complex.ofReal_injective (add_left_cancel hmn)
    have hmul : r * (n + 2 : ℝ) = r * (m + 2 : ℝ) := by
      linarith [(div_eq_div_iff (by positivity : (m + 2 : ℝ) ≠ 0)
        (by positivity : (n + 2 : ℝ) ≠ 0)).mp hreal]
    have hmn_real : (m : ℝ) = (n : ℝ) := by linarith [mul_left_cancel₀ hr.ne' hmul]
    exact_mod_cast hmn_real
  refine Set.infinite_of_injective_forall_mem hfinj fun n ↦ hq (f n) ?_
  rw [Metric.mem_ball, dist_eq_norm, show f n - z₀ = ((r / (n + 2 : ℝ) : ℝ) : ℂ) by simp [f],
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Density is preserved under preimages along a complex linear isometric equivalence. -/
theorem dense_preimage_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) {s : Set F} (hs : Dense s) : Dense (e ⁻¹' s) := fun x ↦ by
  have himg := image_closure_subset_closure_image e.symm.continuous
    ⟨e x, hs (e x), e.symm_apply_apply x⟩
  have hpre : ⇑e ⁻¹' s = ⇑e.symm '' s := (e.toEquiv.image_symm_eq_preimage s).symm
  rwa [hpre]

/-! ### 1. General holomorphic function spaces (`IsHolomorphicFunctionSpace`) -/

/-- A normed complex space `X` of functions `Fin m → ℂ → ℂ` is a *holomorphic function space on
`Ω`* if elements are uniquely determined by their values on `Ω`, vector-space operations act
pointwise on `Ω`, every element is Fréchet-holomorphic on `Ω`, every multivariate polynomial
`p ∈ ℂ[z₁, ..., zₘ]` is represented in `X`, and the polynomial functions are dense in `X`. -/
class IsHolomorphicFunctionSpace {m : ℕ} (Ω : Set (Fin m → ℂ)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X (Fin m → ℂ) ℂ] : Prop where
  /-- Elements of `X` are uniquely determined by their values on `Ω`. -/
  ext_on : ∀ {f g : X}, (∀ z ∈ Ω, f z = g z) → f = g
  /-- Addition in `X` is pointwise on `Ω`. -/
  coe_add_on : ∀ (f g : X) {z : Fin m → ℂ}, z ∈ Ω → (f + g) z = f z + g z
  /-- Complex scalar multiplication in `X` is pointwise on `Ω`. -/
  coe_smul_on : ∀ (c : ℂ) (f : X) {z : Fin m → ℂ}, z ∈ Ω → (c • f) z = c * f z
  /-- Every element of `X` is Fréchet-holomorphic on `Ω`. -/
  differentiableOn : ∀ f : X, DifferentiableOn ℂ (fun z ↦ f z) Ω
  /-- Every multivariate polynomial restricts to an element of `X` on `Ω`. -/
  exists_poly : ∀ p : MvPolynomial (Fin m) ℂ, ∃ f : X, ∀ z ∈ Ω, f z = MvPolynomial.eval z p
  /-- The set of polynomial functions is norm-dense in `X`. -/
  dense_poly :
    Dense {f : X | ∃ p : MvPolynomial (Fin m) ℂ, ∀ z ∈ Ω, f z = MvPolynomial.eval z p}

/-- Canonical $\mathbb{C}$-linear map realizing each multivariate polynomial
`p ∈ ℂ[z₁, ..., zₘ]` as an element of the holomorphic function space `X` on `Ω`. -/
noncomputable def polyInSpace {m : ℕ} (Ω : Set (Fin m → ℂ)) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X (Fin m → ℂ) ℂ]
    [IsHolomorphicFunctionSpace Ω X] : MvPolynomial (Fin m) ℂ →ₗ[ℂ] X where
  toFun p := (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) p).choose
  map_add' p q := IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
    rw [(IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) (p + q)).choose_spec z hz,
      IsHolomorphicFunctionSpace.coe_add_on (Ω := Ω) _ _ hz,
      (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) p).choose_spec z hz,
      (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) q).choose_spec z hz, map_add]
  map_smul' c p := IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
    rw [RingHom.id_apply,
      (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) (c • p)).choose_spec z hz,
      IsHolomorphicFunctionSpace.coe_smul_on (Ω := Ω) c _ hz,
      (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) p).choose_spec z hz,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

section HolomorphicSpaceAPI

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X (Fin m → ℂ) ℂ]
  [IsHolomorphicFunctionSpace Ω X]

/-- The zero element of a holomorphic function space on `Ω` vanishes pointwise on `Ω`. -/
theorem IsHolomorphicFunctionSpace.coe_zero_on {z : Fin m → ℂ} (hz : z ∈ Ω) :
    ((0 : X) : (Fin m → ℂ) → ℂ) z = 0 := by
  simpa using IsHolomorphicFunctionSpace.coe_smul_on (Ω := Ω) (0 : ℂ) (0 : X) hz

theorem polyInSpace_def (p : MvPolynomial (Fin m) ℂ) :
    polyInSpace Ω X p = (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) p).choose := by
  rw [polyInSpace]
  rfl

/-- Evaluating `polyInSpace Ω X p` at any point `z ∈ Ω` recovers `MvPolynomial.eval z p`. -/
@[simp]
theorem polyInSpace_apply_of_mem (p : MvPolynomial (Fin m) ℂ) {z : Fin m → ℂ} (hz : z ∈ Ω) :
    (polyInSpace Ω X p) z = MvPolynomial.eval z p :=
  (IsHolomorphicFunctionSpace.exists_poly (Ω := Ω) (X := X) p).choose_spec z hz

/-- The polynomial embedding `polyInSpace Ω X` has dense range in `X`. -/
theorem denseRange_polyInSpace : DenseRange (polyInSpace Ω X) := by
  have hrange : Set.range (polyInSpace Ω X) =
      {f : X | ∃ p : MvPolynomial (Fin m) ℂ, ∀ z ∈ Ω, f z = MvPolynomial.eval z p} := by
    ext f
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, fun z hz ↦ by rw [← hp, polyInSpace_apply_of_mem p hz]⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
        rw [polyInSpace_apply_of_mem p hz, hp z hz]⟩⟩
  rw [DenseRange, hrange]
  exact IsHolomorphicFunctionSpace.dense_poly (Ω := Ω) (X := X)

private theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_open :
    ∀ {n : ℕ} {U : Set (Fin n → ℂ)}, IsOpen U → U.Nonempty →
      ∀ {p : MvPolynomial (Fin n) ℂ}, (∀ z ∈ U, MvPolynomial.eval z p = 0) → p = 0
  | 0, _, _, ⟨z₀, hz₀⟩, p, hp => by
    have hcomp : MvPolynomial.eval z₀ = (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingHom :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ Fin.elim0 i)
    have h0 : MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0) p = 0 := by
      simpa [hcomp] using hp z₀ hz₀
    exact (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).injective (by simpa using h0)
  | n + 1, U, hU_open, ⟨z₀, hz₀⟩, p, hp => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    set q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n p
    have hq_zero : q = 0 := by
      refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
      change q.coeff k = 0
      let V : Set (Fin n → ℂ) := Metric.ball (fun i : Fin n ↦ z₀ i.succ) ε
      refine mvPolynomial_eq_zero_of_eval_eq_zero_on_open (U := V)
        Metric.isOpen_ball ⟨fun i ↦ z₀ i.succ, Metric.mem_ball_self hε⟩ fun x hx ↦ ?_
      have hmap_zero : Polynomial.map (MvPolynomial.eval x) q = 0 := by
        refine polynomial_eq_zero_of_eval_eq_zero_on_ball (z₀ := z₀ 0) (r := ε) hε fun w hw ↦ ?_
        have hcons_mem : Fin.cons w x ∈ U := hball <| by
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          exact Fin.cases (by simpa [Metric.mem_ball] using hw) fun j ↦ by
            simpa using (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hx) j
        rw [← MvPolynomial.eval_eq_eval_mv_eval' x w p]
        exact hp _ hcons_mem
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        congrArg (fun r : Polynomial ℂ ↦ r.coeff k) hmap_zero
    exact (MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [q] using hq_zero)

/-- On any nonempty open subset `Ω ⊆ Fin m → ℂ`, the canonical polynomial embedding
`polyInSpace Ω X` is injective. -/
theorem polyInSpace_injective (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    Function.Injective (polyInSpace Ω X) := fun p q hpq ↦ by
  have hsub : polyInSpace Ω X (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  refine sub_eq_zero.mp (mvPolynomial_eq_zero_of_eval_eq_zero_on_open hΩ_open hΩ_ne fun z hz ↦ ?_)
  rw [← polyInSpace_apply_of_mem (Ω := Ω) (X := X) (p - q) hz, hsub,
    IsHolomorphicFunctionSpace.coe_zero_on (Ω := Ω) hz]

/-- **Closed Graph Theorem positive bridge**: on a Banach holomorphic function space `X` over `Ω`
with continuous point evaluations, algebraic invariance under multiplication by the `j`-th
coordinate `z ↦ z j` automatically yields a bounded linear operator `Mj : X →L[ℂ] X`. -/
theorem exists_bounded_coordMul_of_continuous_eval [CompleteSpace X]
    (heval : ∀ z ∈ Ω, Continuous fun f : X ↦ f z) (j : Fin m)
    (hinv : ∀ f : X, ∃ g : X, ∀ z ∈ Ω, g z = z j * f z) :
    ∃ Mj : X →L[ℂ] X, ∀ (f : X) (z : Fin m → ℂ), z ∈ Ω → (Mj f) z = z j * f z := by
  let L : X →ₗ[ℂ] X :=
    { toFun := fun f ↦ (hinv f).choose
      map_add' := fun f g ↦ IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
        rw [(hinv (f + g)).choose_spec z hz,
          IsHolomorphicFunctionSpace.coe_add_on (Ω := Ω) _ _ hz,
          IsHolomorphicFunctionSpace.coe_add_on (Ω := Ω) _ _ hz,
          (hinv f).choose_spec z hz, (hinv g).choose_spec z hz, mul_add]
      map_smul' := fun c f ↦ IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
        rw [RingHom.id_apply, (hinv (c • f)).choose_spec z hz,
          IsHolomorphicFunctionSpace.coe_smul_on (Ω := Ω) c _ hz,
          IsHolomorphicFunctionSpace.coe_smul_on (Ω := Ω) c _ hz,
          (hinv f).choose_spec z hz]
        ring }
  have hclosed : IsClosed (L.graph : Set (X × X)) := by
    have hgraph : (L.graph : Set (X × X)) =
        ⋂ z : Ω, {p : X × X | p.2 z.1 = z.1 j * p.1 z.1} := by
      ext ⟨f, g⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Subtype.forall]
      refine ⟨fun h z hz ↦ by rw [h]; exact (hinv f).choose_spec z hz,
        fun h ↦ IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦
          (h z hz).trans ((hinv f).choose_spec z hz).symm⟩
    rw [hgraph]
    exact isClosed_iInter fun z ↦ isClosed_eq ((heval z.1 z.2).comp continuous_snd)
      (continuous_const.mul ((heval z.1 z.2).comp continuous_fst))
  exact ⟨⟨L, L.continuous_of_isClosed_graph hclosed⟩, fun f z hz ↦ (hinv f).choose_spec z hz⟩

/-- Any tuple `M` of bounded coordinate-multiplication operators on a holomorphic function space
over `Ω` is a commuting $m$-tuple. -/
theorem isCommutingTuple_of_coordMul {M : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z) :
    IsCommutingTuple M := fun i j ↦ by
  ext f
  apply IsHolomorphicFunctionSpace.ext_on (Ω := Ω)
  intro z hz
  change (M i (M j f)) z = (M j (M i f)) z
  rw [hM i _ z hz, hM j f z hz, hM j _ z hz, hM i f z hz]
  ring

private theorem aevalOfCommute_coordMul_apply {M : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z)
    (p : MvPolynomial (Fin m) ℂ) (f : X) {z : Fin m → ℂ} (hz : z ∈ Ω) :
    ((MvPolynomial.aevalOfCommute (R := ℂ) (isCommutingTuple_of_coordMul hM) p) f) z =
      MvPolynomial.eval z p * f z := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
      IsHolomorphicFunctionSpace.coe_smul_on (Ω := Ω) c f hz,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, FunLike.coe_add, Pi.add_apply,
      IsHolomorphicFunctionSpace.coe_add_on (Ω := Ω) _ _ hz, hp f, hq f, map_add, add_mul]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aevalOfCommute_X, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hp (M j f), hM j f z hz, map_mul, MvPolynomial.eval_X,
      mul_assoc]

/-- Evaluating any multivariate polynomial `p` at the coordinate-multiplication tuple `M` applied to
the constant function `1 = polyInSpace Ω X 1` yields `polyInSpace Ω X p`. -/
theorem aevalOfCommute_coordMul_one {M : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z)
    (p : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.aevalOfCommute (R := ℂ) (isCommutingTuple_of_coordMul hM) p)
        (polyInSpace Ω X 1) = polyInSpace Ω X p :=
  IsHolomorphicFunctionSpace.ext_on (Ω := Ω) fun z hz ↦ by
    rw [aevalOfCommute_coordMul_apply hM p _ hz, polyInSpace_apply_of_mem 1 hz, map_one, mul_one,
      polyInSpace_apply_of_mem p hz]

/-- The constant function `1 = polyInSpace Ω X 1` is a cyclic vector (`1`-tuple) for any bounded
coordinate-multiplication tuple `M` on a holomorphic function space over `Ω`. -/
theorem isCyclicTuple_coordMul_one {M : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z) :
    IsCyclicTuple (isCommutingTuple_of_coordMul hM) (fun _ : Fin 1 ↦ polyInSpace Ω X 1) := by
  rw [isCyclicTuple_iff_denseRange]
  have hrange : Set.range (polyTupleCombination (isCommutingTuple_of_coordMul hM)
      (fun _ : Fin 1 ↦ polyInSpace Ω X 1)) = Set.range (polyInSpace Ω X) := by
    ext x
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p 0, by
        rw [← hp, polyTupleCombination_apply, Fin.sum_univ_one, aevalOfCommute_coordMul_one hM]⟩,
      fun ⟨p, hp⟩ ↦ ⟨fun _ ↦ p, by
        rw [polyTupleCombination_apply, Fin.sum_univ_one, aevalOfCommute_coordMul_one hM, hp]⟩⟩
  rw [DenseRange, hrange]
  exact denseRange_polyInSpace

/-- Every bounded coordinate-multiplication tuple `M` on a holomorphic function space over `Ω` is
$1$-cyclic. -/
theorem isKCyclic_coordMul {M : Fin m → (X →L[ℂ] X)}
    (hM : ∀ (j : Fin m) (f : X) (z : Fin m → ℂ), z ∈ Ω → (M j f) z = z j * f z) :
    IsKCyclic 1 (isCommutingTuple_of_coordMul hM) :=
  (isCyclicTuple_coordMul_one hM).isKCyclic

end HolomorphicSpaceAPI

/-! ### 2. Canonical multivariate polydisc Hardy space `Complex.PolydiscHardySpace m` -/

namespace PolydiscHardy

open HardyMultidisk
open _root_.PolydiscHardy

/-- The open unit polydisc `unitPolydisc m` coincides with `Metric.ball (0 : Fin m → ℂ) 1`. -/
theorem unitPolydisc_eq_ball (m : ℕ) :
    unitPolydisc m = Metric.ball (0 : Fin m → ℂ) 1 := by
  ext z
  rw [mem_unitPolydisc_iff, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]

private theorem polydiscHardySpace_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Complex.PolydiscHardySpace m) (z : Fin m → ℂ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  induction s using Finset.cons_induction with
  | empty => simp [Complex.PolydiscHardySpace.zero_apply]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Complex.PolydiscHardySpace.add_apply, ih, Finset.sum_cons]

/-- `Complex.PolydiscHardySpace m` is a holomorphic function space on `unitPolydisc m`. -/
instance instIsHolomorphicFunctionSpace (m : ℕ) :
    IsHolomorphicFunctionSpace (unitPolydisc m) (Complex.PolydiscHardySpace m) where
  ext_on := Complex.PolydiscHardySpace.ext
  coe_add_on := fun f g z _ ↦ Complex.PolydiscHardySpace.add_apply f g z
  coe_smul_on := fun c f z _ ↦ Complex.PolydiscHardySpace.smul_apply c f z
  differentiableOn := Complex.PolydiscHardySpace.differentiableOn
  exists_poly := fun p ↦ by
    refine ⟨∑ α ∈ p.support, p.coeff α • Complex.PolydiscHardySpace.monomialBasis m α,
      fun z hz ↦ ?_⟩
    rw [polydiscHardySpace_sum_apply, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Complex.PolydiscHardySpace.smul_apply,
      Complex.PolydiscHardySpace.monomialBasis_apply_of_mem m α hz, mul_comm]
  dense_poly := by
    let P : Submodule ℂ (Complex.PolydiscHardySpace m) :=
      { carrier := {f | ∃ p : MvPolynomial (Fin m) ℂ,
          ∀ z ∈ unitPolydisc m, f z = MvPolynomial.eval z p}
        add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, fun z hz ↦ by
          rw [Complex.PolydiscHardySpace.add_apply, hp z hz, hq z hz, map_add]⟩
        zero_mem' := ⟨0, fun z _ ↦ by
          rw [Complex.PolydiscHardySpace.zero_apply, map_zero]⟩
        smul_mem' := fun c f ⟨p, hp⟩ ↦ ⟨c • p, fun z hz ↦ by
          rw [Complex.PolydiscHardySpace.smul_apply, hp z hz, MvPolynomial.smul_eq_C_mul,
            map_mul, MvPolynomial.eval_C]⟩ }
    have hle : Submodule.span ℂ (Set.range (Complex.PolydiscHardySpace.monomialBasis m)) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1, fun z hz ↦ ?_⟩
      rw [Complex.PolydiscHardySpace.monomialBasis_apply_of_mem m α hz,
        MvPolynomial.eval_monomial, one_mul]
      refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hai : α i = 0 := by simpa using Finsupp.notMem_support_iff.mp hi
      rw [hai, pow_zero]
    change Dense (P : Set (Complex.PolydiscHardySpace m))
    exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Complex.PolydiscHardySpace.monomialBasis m).dense_span).mono hle

/-- `Complex.PolydiscHardySpace m` is a holomorphic function space on
`Metric.ball (0 : Fin m → ℂ) 1`. -/
instance instIsHolomorphicFunctionSpaceBall (m : ℕ) :
    IsHolomorphicFunctionSpace (Metric.ball (0 : Fin m → ℂ) 1) (Complex.PolydiscHardySpace m) := by
  rw [← unitPolydisc_eq_ball]
  exact instIsHolomorphicFunctionSpace m

/-- The bounded linear operator of multiplication by the `j`-th coordinate variable `z j` on
`Complex.PolydiscHardySpace m`, obtained by conjugating `HardyMultidisk.coordShift (Fin m) ℂ j`
along `Complex.PolydiscHardySpace.toHardyMultidiskEquiv m`. -/
noncomputable def coordMul (m : ℕ) (j : Fin m) :
    Complex.PolydiscHardySpace m →L[ℂ] Complex.PolydiscHardySpace m :=
  (Complex.PolydiscHardySpace.toHardyMultidiskEquiv
    m).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((coordShift (Fin m) ℂ j).comp
      (Complex.PolydiscHardySpace.toHardyMultidiskEquiv m).toLinearIsometry.toContinuousLinearMap)

theorem coordMul_def (m : ℕ) (j : Fin m) :
    coordMul m j =
      (Complex.PolydiscHardySpace.toHardyMultidiskEquiv
        m).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((coordShift (Fin m) ℂ j).comp
          (Complex.PolydiscHardySpace.toHardyMultidiskEquiv
            m).toLinearIsometry.toContinuousLinearMap) := by
  rw [coordMul]

/-- Conjugating `coordMul m j` by `Complex.PolydiscHardySpace.toHardyMultidiskEquiv m` yields
`HardyMultidisk.coordShift (Fin m) ℂ j`. -/
theorem toHardyMultidiskEquiv_coordMul (m : ℕ) (j : Fin m) (f : Complex.PolydiscHardySpace m) :
    Complex.PolydiscHardySpace.toHardyMultidiskEquiv m (coordMul m j f) =
      coordShift (Fin m) ℂ j (Complex.PolydiscHardySpace.toHardyMultidiskEquiv m f) := by
  rw [coordMul_def]
  simp

/-- `Complex.PolydiscHardySpace.toHardyMultidiskEquiv m` maps `monomialBasis m α` to
`HardyMultidisk.monomialVec (Fin m) (Finsupp.equivFunOnFinite.symm α) 1`. -/
theorem toHardyMultidiskEquiv_monomialBasis (m : ℕ) (α : Fin m → ℕ) :
    Complex.PolydiscHardySpace.toHardyMultidiskEquiv m
        (Complex.PolydiscHardySpace.monomialBasis m α) =
      monomialVec (Fin m) (Finsupp.equivFunOnFinite.symm α) (1 : ℂ) := by
  ext β₀
  rw [Complex.PolydiscHardySpace.toHardyMultidiskEquiv_apply,
    ← Complex.PolydiscHardySpace.repr_monomialBasis,
    (Complex.PolydiscHardySpace.monomialBasis m).repr_self]
  by_cases h : β₀ = Finsupp.equivFunOnFinite.symm α
  · subst h
    rw [monomialVec_apply_self, lp.single_apply]
    simp
  · have hne : (β₀ : Fin m → ℕ) ≠ α := fun heq ↦
      h (Finsupp.ext fun i ↦ congrFun heq i)
    rw [monomialVec_apply_ne h, lp.single_apply, Pi.single_eq_of_ne hne]

private theorem coordMul_monomialBasis (m : ℕ) (j : Fin m) (α : Fin m → ℕ) :
    coordMul m j (Complex.PolydiscHardySpace.monomialBasis m α) =
      Complex.PolydiscHardySpace.monomialBasis m (fun i ↦ if i = j then α i + 1 else α i) := by
  apply (Complex.PolydiscHardySpace.toHardyMultidiskEquiv m).injective
  rw [toHardyMultidiskEquiv_coordMul, toHardyMultidiskEquiv_monomialBasis,
    toHardyMultidiskEquiv_monomialBasis, coordShift_monomialVec]
  congr 1
  ext i
  by_cases hi : i = j <;> simp [hi]

/-- On `unitPolydisc m`, `coordMul m j` acts as pointwise multiplication by the `j`-th coordinate
`z j`. -/
theorem coordMul_apply_of_mem (m : ℕ) (j : Fin m) (f : Complex.PolydiscHardySpace m)
    {z : Fin m → ℂ} (hz : z ∈ unitPolydisc m) :
    (coordMul m j f) z = z j * f z := by
  let evalZ : Complex.PolydiscHardySpace m →L[ℂ] ℂ :=
    InnerProductSpace.toDual ℂ (Complex.PolydiscHardySpace m)
      (Complex.PolydiscHardySpace.reproducingKernel z hz)
  have hevalZ : ∀ g : Complex.PolydiscHardySpace m, evalZ g = g z := fun g ↦ by
    rw [InnerProductSpace.toDual_apply_apply]
    exact Complex.PolydiscHardySpace.inner_reproducingKernel z hz g
  have hclm : evalZ.comp (coordMul m j) = z j • evalZ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (Complex.PolydiscHardySpace.monomialBasis m).dense_span) ?_
    rintro _ ⟨α, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hevalZ, coordMul_monomialBasis,
      Complex.PolydiscHardySpace.monomialBasis_apply_of_mem m _ hz,
      _root_.smul_apply, hevalZ, smul_eq_mul,
      Complex.PolydiscHardySpace.monomialBasis_apply_of_mem m α hz]
    have hprod : (∏ i : Fin m, z i ^ (if i = j then α i + 1 else α i)) =
        z j ^ (α j + 1) * ∏ i ∈ Finset.univ.erase j, z i ^ α i := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦
        z i ^ (if i = j then α i + 1 else α i)) (Finset.mem_univ j)]
      simp only [ite_true]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [hprod, pow_succ', mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ z i ^ α i) (Finset.mem_univ j)]
  have happ := congrArg (fun T : Complex.PolydiscHardySpace m →L[ℂ] ℂ ↦ T f) hclm
  simpa [evalZ, hevalZ, smul_eq_mul] using happ

/-- On `Metric.ball (0 : Fin m → ℂ) 1`, `coordMul m j` acts as pointwise multiplication by the
`j`-th coordinate `z j`. -/
theorem coordMul_apply_of_mem_ball (m : ℕ) (j : Fin m) (f : Complex.PolydiscHardySpace m)
    {z : Fin m → ℂ} (hz : z ∈ Metric.ball (0 : Fin m → ℂ) 1) :
    (coordMul m j f) z = z j * f z :=
  coordMul_apply_of_mem m j f ((unitPolydisc_eq_ball m).symm ▸ hz)

/-- Point evaluations on `unitPolydisc m` are continuous on `Complex.PolydiscHardySpace m`. -/
theorem continuous_eval (m : ℕ) {z : Fin m → ℂ} (hz : z ∈ unitPolydisc m) :
    Continuous fun f : Complex.PolydiscHardySpace m ↦ f z := by
  let evalZ : Complex.PolydiscHardySpace m →L[ℂ] ℂ :=
    InnerProductSpace.toDual ℂ (Complex.PolydiscHardySpace m)
      (Complex.PolydiscHardySpace.reproducingKernel z hz)
  have hevalZ : evalZ = fun f : Complex.PolydiscHardySpace m ↦ f z := funext fun f ↦ by
    rw [InnerProductSpace.toDual_apply_apply]
    exact Complex.PolydiscHardySpace.inner_reproducingKernel z hz f
  exact hevalZ ▸ evalZ.continuous

/-- For every `m > 0`, the polydisc Hardy space `Complex.PolydiscHardySpace m` is
infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_polydiscHardySpace {m : ℕ} (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (Complex.PolydiscHardySpace m) := by
  intro hfin
  have hcard :=
    (Complex.PolydiscHardySpace.monomialBasis
      m).orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
  have hinj : Function.Injective (fun n : ℕ ↦ fun _ : Fin m ↦ n) := fun a b hab ↦
    congrFun hab ⟨0, hm⟩
  exact @not_finite (Fin m → ℕ) (Infinite.of_injective _ hinj) (Cardinal.mk_lt_aleph0_iff.mp hcard)

/-- `Complex.PolydiscHardySpace.toHardyMultidiskEquiv m` maps `polyInSpace (unitPolydisc m)
(Complex.PolydiscHardySpace m) 1` to `HardyMultidisk.constVec (Fin m) 1`. -/
theorem toHardyMultidiskEquiv_polyInSpace_one (m : ℕ) :
    Complex.PolydiscHardySpace.toHardyMultidiskEquiv m
        (polyInSpace (unitPolydisc m) (Complex.PolydiscHardySpace m) 1) =
      constVec (Fin m) (1 : ℂ) := by
  have hone : polyInSpace (unitPolydisc m) (Complex.PolydiscHardySpace m) 1 =
      Complex.PolydiscHardySpace.monomialBasis m 0 := by
    refine Complex.PolydiscHardySpace.ext fun z hz ↦ ?_
    rw [polyInSpace_apply_of_mem 1 hz, map_one,
      Complex.PolydiscHardySpace.monomialBasis_apply_of_mem m 0 hz]
    simp
  have hzero : Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 := by
    ext i
    simp
  rw [hone, toHardyMultidiskEquiv_monomialBasis, hzero, constVec_def]

end PolydiscHardy

end Papers.arxiv_2305_01196

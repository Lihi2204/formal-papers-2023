module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Generalized Cartesian Symmetry Classes", arXiv:2304.11917, https://arxiv.org/abs/2304.11917.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11917.SymmetryClass
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Generalized Cartesian Symmetry Classes: Induced Linear Operators

This module formalizes induced linear operators $K^{\mathfrak{X}}(T)$ on the generalized
Cartesian symmetry class $V^{\mathfrak{X}}(G)$ for `arXiv:2304.11917`.

## Main declarations

* `Papers.arxiv_2304_11917.cartesianProdMap` and
  `Papers.arxiv_2304_11917.cartesianProdMapAlgHom`: the Cartesian power operator
  $\times^m T : \times^m V \to \times^m V$, $(v_1, \dots, v_m) \mapsto (T v_1, \dots, T v_m)$.
* `Papers.arxiv_2304_11917.inducedOp` and `Papers.arxiv_2304_11917.inducedOpAlgHom`: the
  induced operator $K^{\mathfrak{X}}(T) = (I \otimes \times^m T)|_{V^{\mathfrak{X}}(G)}$ and the
  algebra homomorphism $T \mapsto K^{\mathfrak{X}}(T)$.
* `Papers.arxiv_2304_11917.inducedOp_injective`,
  `Papers.arxiv_2304_11917.isUnit_inducedOp_iff`, and
  `Papers.arxiv_2304_11917.bijective_inducedOp_iff`: injectivity of $K^{\mathfrak{X}}$ and
  invertibility preservation when $V^{\mathfrak{X}}(G) \neq \{0\}$.
* `Papers.arxiv_2304_11917.inducedOp_adjoint` and operator-class characterizations
  (`isStarNormal_inducedOp_iff`, `mem_unitary_inducedOp_iff`, `isSelfAdjoint_inducedOp_iff`,
  `isSymmetric_inducedOp_iff`, `isSkewAdjoint_inducedOp_iff`, `isPositive_inducedOp_iff`,
  `isPositiveDefinite_inducedOp_iff`) under the necessary non-vanishing condition
  $V^{\mathfrak{X}}(G) \neq \{0\}$.
* `Papers.arxiv_2304_11917.inducedOp_mono` and `Papers.arxiv_2304_11917.inducedOp_le_iff`:
  Loewner order preservation and equivalence.
* `Papers.arxiv_2304_11917.finrank_range_inducedOp_eq`,
  `Papers.arxiv_2304_11917.rank_inducedOp_eq`, and
  `Papers.arxiv_2304_11917.det_inducedOp_eq`: rank and determinant formulas.

## Source correspondence

* `main.tex` (`arXiv:2304.11917`), Section 3:
  $\times^m T$, $K^{\mathfrak{X}}(T)$, Theorem `\label{P_1}`, Theorem `\label{*}`,
  Corollary (Loewner monotonicity), Theorem `\label{rank}`, and Corollary (determinant).

## Formalization Notes

* Theorem `\label{*}` in `main.tex` omits the hypothesis $V^{\mathfrak{X}}(G) \neq \{0\}$, which is
  required for all six converse implications (`normal`, `unitary`, `Hermitian`, `skew-Hermitian`,
  `p.s.d.`, `p.d.`); see `README.md#formalization-notes` and
  `Papers/arxiv_2304_11917/Examples.lean`.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexConjugate BigOperators

namespace Papers.arxiv_2304_11917

/-! ### Cartesian power operator $\times^m T$ and induced operator $K^{\mathfrak{X}}(T)$ -/

section InducedOperatorDef

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (m : ℕ)

/-- The Cartesian power operator $\times^m T : \times^m V \to \times^m V$ sending
$(v_1, \dots, v_m)$ to $(T v_1, \dots, T v_m)$. -/
noncomputable def cartesianProdMap (T : V →ₗ[ℂ] V) :
    PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V) where
  toFun x := WithLp.toLp 2 (fun i => T (x i))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

@[simp]
theorem cartesianProdMap_apply (T : V →ₗ[ℂ] V) (x : PiLp 2 (fun _ : Fin m => V)) (i : Fin m) :
    cartesianProdMap V m T x i = T (x i) :=
  rfl

@[simp]
theorem cartesianProdMap_one : cartesianProdMap V m (1 : V →ₗ[ℂ] V) = 1 := by
  ext x i
  rfl

@[simp]
theorem cartesianProdMap_mul (T S : V →ₗ[ℂ] V) :
    cartesianProdMap V m (T * S) = cartesianProdMap V m T * cartesianProdMap V m S := by
  ext x i
  rfl

@[simp]
theorem cartesianProdMap_add (T S : V →ₗ[ℂ] V) :
    cartesianProdMap V m (T + S) = cartesianProdMap V m T + cartesianProdMap V m S := by
  ext x i
  simp

@[simp]
theorem cartesianProdMap_smul (c : ℂ) (T : V →ₗ[ℂ] V) :
    cartesianProdMap V m (c • T) = c • cartesianProdMap V m T := by
  ext x i
  simp

@[simp]
theorem cartesianProdMap_neg (T : V →ₗ[ℂ] V) :
    cartesianProdMap V m (-T) = -cartesianProdMap V m T := by
  ext x i
  simp

@[simp]
theorem cartesianProdMap_sub (T S : V →ₗ[ℂ] V) :
    cartesianProdMap V m (T - S) = cartesianProdMap V m T - cartesianProdMap V m S := by
  ext x i
  simp

@[simp]
theorem cartesianProdMap_zero : cartesianProdMap V m (0 : V →ₗ[ℂ] V) = 0 := by
  ext x i
  simp

/-- The algebra homomorphism $T \mapsto \times^m T$ from $\mathrm{End}(V)$ to
$\mathrm{End}(\times^m V)$. -/
noncomputable def cartesianProdMapAlgHom :
    (V →ₗ[ℂ] V) →ₐ[ℂ] (PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V)) where
  toFun := cartesianProdMap V m
  map_one' := cartesianProdMap_one V m
  map_mul' := cartesianProdMap_mul V m
  map_zero' := cartesianProdMap_zero V m
  map_add' := cartesianProdMap_add V m
  commutes' c := by
    ext x i
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem cartesianProdMap_singleCoordVec (T : V →ₗ[ℂ] V) (v : V) (j : Fin m) :
    cartesianProdMap V m T (singleCoordVec v j) = singleCoordVec (T v) j := by
  ext p
  by_cases hp : p = j <;> simp [hp]

@[simp]
theorem cartesianProdMap_stdCartVec {n : ℕ} (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    cartesianProdMap V m T (stdCartVec e i j) = singleCoordVec (T (e i)) j :=
  cartesianProdMap_singleCoordVec V m T (e i) j

/-- The Cartesian power operator $\times^m T$ commutes with every Cartesian permutation
$Q(\sigma)$. -/
theorem cartesianProdMap_comm_cartesianPerm (T : V →ₗ[ℂ] V) (σ : Equiv.Perm (Fin m)) :
    cartesianProdMap V m T ∘ₗ cartesianPerm V m σ =
      cartesianPerm V m σ ∘ₗ cartesianProdMap V m T := by
  ext x i
  rfl

variable {m} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The operator $I \otimes \times^m T$ commutes with the generalized Cartesian symmetrizer
$C_{\mathfrak{X}}$. -/
theorem cartesianSymmetrizer_comp_id_tensor_cartesianProdMap
    (X : Representation ℂ G U) (T : V →ₗ[ℂ] V) :
    cartesianSymmetrizer X V ∘ₗ TensorProduct.map LinearMap.id (cartesianProdMap V m T) =
      TensorProduct.map LinearMap.id (cartesianProdMap V m T) ∘ₗ cartesianSymmetrizer X V := by
  ext u x
  simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.coe_restrictScalars, TensorProduct.map_tmul,
    LinearMap.id_apply, cartesianSymmetrizer_tmul, map_smul, map_sum]
  rfl

/-- The generalized Cartesian symmetry class $V^{\mathfrak{X}}(G)$ is invariant under
$I \otimes \times^m T$. -/
theorem mapsTo_symmClass_id_tensor_cartesianProdMap
    (X : Representation ℂ G U) (T : V →ₗ[ℂ] V) :
    ∀ z ∈ symmClass X V,
      TensorProduct.map LinearMap.id (cartesianProdMap V m T) z ∈ symmClass X V := by
  rintro z ⟨w, rfl⟩
  refine ⟨TensorProduct.map LinearMap.id (cartesianProdMap V m T) w, ?_⟩
  exact LinearMap.congr_fun
    (cartesianSymmetrizer_comp_id_tensor_cartesianProdMap V X T) w

/-- The induced linear operator
$K^{\mathfrak{X}}(T) = (I \otimes \times^m T)|_{V^{\mathfrak{X}}(G)}$
on the generalized Cartesian symmetry class $V^{\mathfrak{X}}(G)$. -/
noncomputable def inducedOp (X : Representation ℂ G U) (T : V →ₗ[ℂ] V) :
    symmClass X V →ₗ[ℂ] symmClass X V :=
  (TensorProduct.map LinearMap.id (cartesianProdMap V m T)).restrict
    (mapsTo_symmClass_id_tensor_cartesianProdMap V X T)

@[simp]
theorem coe_inducedOp_apply (X : Representation ℂ G U) (T : V →ₗ[ℂ] V)
    (z : symmClass X V) :
    (inducedOp V X T z : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) =
      TensorProduct.map LinearMap.id (cartesianProdMap V m T) z :=
  rfl

/-- Action of $K^{\mathfrak{X}}(T)$ on a generalized Cartesian symmetrized vector
$C_{\mathfrak{X}}(u \otimes x^\times)$. -/
theorem inducedOp_cartesianSymmetrizer_tmul (X : Representation ℂ G U) (T : V →ₗ[ℂ] V)
    (u : U) (x : PiLp 2 (fun _ : Fin m => V)) :
    (inducedOp V X T ⟨cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x),
        cartesianSymmetrizer_mem_symmClass X V _⟩ :
        U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) =
      cartesianSymmetrizer X V (u ⊗ₜ[ℂ] cartesianProdMap V m T x) := by
  rw [coe_inducedOp_apply]
  have hcomm := LinearMap.congr_fun
    (cartesianSymmetrizer_comp_id_tensor_cartesianProdMap V X T).symm (u ⊗ₜ[ℂ] x)
  simpa [LinearMap.comp_apply, TensorProduct.map_tmul] using hcomm

@[simp]
theorem inducedOp_one (X : Representation ℂ G U) :
    inducedOp V X (1 : V →ₗ[ℂ] V) = 1 := by
  ext z
  rw [coe_inducedOp_apply, cartesianProdMap_one]
  change TensorProduct.map LinearMap.id (LinearMap.id : PiLp 2 (fun _ : Fin m => V) →ₗ[ℂ] _) z.1 =
    z.1
  rw [TensorProduct.map_id, LinearMap.id_apply]

@[simp]
theorem inducedOp_mul (X : Representation ℂ G U) (T S : V →ₗ[ℂ] V) :
    inducedOp V X (T * S) = inducedOp V X T * inducedOp V X S := by
  ext z
  rw [coe_inducedOp_apply, cartesianProdMap_mul]
  change TensorProduct.map LinearMap.id (cartesianProdMap V m T ∘ₗ cartesianProdMap V m S) z.1 =
    (TensorProduct.map LinearMap.id (cartesianProdMap V m T) ∘ₗ
      TensorProduct.map LinearMap.id (cartesianProdMap V m S)) z.1
  conv_lhs => rw [← LinearMap.id_comp (LinearMap.id : U →ₗ[ℂ] U), TensorProduct.map_comp]

@[simp]
theorem inducedOp_add (X : Representation ℂ G U) (T S : V →ₗ[ℂ] V) :
    inducedOp V X (T + S) = inducedOp V X T + inducedOp V X S := by
  ext z
  simp [coe_inducedOp_apply, TensorProduct.map_add_right]

@[simp]
theorem inducedOp_smul (X : Representation ℂ G U) (c : ℂ) (T : V →ₗ[ℂ] V) :
    inducedOp V X (c • T) = c • inducedOp V X T := by
  ext z
  simp [coe_inducedOp_apply, TensorProduct.map_smul_right]

@[simp]
theorem inducedOp_neg (X : Representation ℂ G U) (T : V →ₗ[ℂ] V) :
    inducedOp V X (-T) = -inducedOp V X T := by
  rw [← neg_one_smul ℂ T, inducedOp_smul, neg_one_smul]

@[simp]
theorem inducedOp_sub (X : Representation ℂ G U) (T S : V →ₗ[ℂ] V) :
    inducedOp V X (T - S) = inducedOp V X T - inducedOp V X S := by
  rw [sub_eq_add_neg, inducedOp_add, inducedOp_neg, sub_eq_add_neg]

@[simp]
theorem inducedOp_zero (X : Representation ℂ G U) :
    inducedOp V X (0 : V →ₗ[ℂ] V) = 0 := by
  ext z
  simp [coe_inducedOp_apply, TensorProduct.map_zero_right]

/-- The algebra homomorphism $T \mapsto K^{\mathfrak{X}}(T)$ from $\mathrm{End}(V)$ to
$\mathrm{End}(V^{\mathfrak{X}}(G))$. -/
noncomputable def inducedOpAlgHom (X : Representation ℂ G U) :
    (V →ₗ[ℂ] V) →ₐ[ℂ] (symmClass X V →ₗ[ℂ] symmClass X V) where
  toFun := inducedOp V X
  map_one' := inducedOp_one V X
  map_mul' := inducedOp_mul V X
  map_zero' := inducedOp_zero V X
  map_add' := inducedOp_add V X
  commutes' c := by
    ext z
    simp [Algebra.algebraMap_eq_smul_one]

end InducedOperatorDef

/-! ### Non-vanishing helper and induced operator property equivalences -/

section OperatorProperties

variable {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma exists_stabilizerProj_fixed_of_symmClass_ne_bot
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) :
    ∃ (j : Fin m) (u₀ : U), u₀ ≠ 0 ∧ stabilizerProj X j u₀ = u₀ := by
  let u := stdOrthonormalBasis ℂ U
  let e := stdOrthonormalBasis ℂ V
  have hsp : ∃ x : Fin (Module.finrank ℂ U) × Fin (Module.finrank ℂ V) × Fin m,
      cartesianSymmetrizer X V (u x.1 ⊗ₜ[ℂ] stdCartVec e x.2.1 x.2.2) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hne
    rw [symmClass_eq_span_stdCartVec X u e, Submodule.span_eq_bot]
    rintro z ⟨x, rfl⟩
    exact hnone x
  rcases hsp with ⟨⟨k, i, j⟩, hnz⟩
  have hTj : stabilizerProj X j (u k) ≠ 0 :=
    (cartesianSymmetrizer_stdCartVec_eq_zero_iff X hX e (u k) i j).not.mp hnz
  refine ⟨j, stabilizerProj X j (u k), hTj, ?_⟩
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun (stabilizerProj_idem X hX j) (u k)

private lemma inner_inducedOp_singleCoordVec
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} {j : Fin m} (hu₀_fix : stabilizerProj X j u₀ = u₀)
    (T : V →ₗ[ℂ] V) (v : V) :
    ⟪inducedOp V X T ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
        cartesianSymmetrizer_mem_symmClass X V _⟩,
      ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
        cartesianSymmetrizer_mem_symmClass X V _⟩⟫_ℂ =
      ⟪T v, v⟫_ℂ *
        (((Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪(inducedOp V X T ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
      cartesianSymmetrizer_mem_symmClass X V _⟩ :
      U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)),
    cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j)⟫_ℂ = _
  rw [inducedOp_cartesianSymmetrizer_tmul, cartesianProdMap_singleCoordVec]
  classical
  rw [inner_cartesianSymmetrizer_singleCoordVec X hX, ite_eq_left (MulAction.mem_orbit_self j),
    transAvgOp_self_eq_stabilizerProj, hu₀_fix, transSet_self_eq_stabilizer, card_subgroupFinset,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  ring

private lemma norm_sq_cartesianSymmetrizer_singleCoordVec
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} {j : Fin m} (hu₀_fix : stabilizerProj X j u₀ = u₀) (v : V) :
    ‖cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j)‖ ^ 2 =
      ((Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2) *
        ‖v‖ ^ 2 := by
  have h1 := inner_inducedOp_singleCoordVec X hX hu₀_fix (1 : V →ₗ[ℂ] V) v
  simp only [inducedOp_one, one_apply_eq_self] at h1
  rw [Submodule.coe_inner, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  simp only [Complex.coe_algebraMap] at h1
  have hreal :
      ((‖cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j)‖ ^ 2 : ℝ) : ℂ) =
        ((((Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2) *
          ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h1 ⊢
    rw [h1]
    ring
  exact Complex.ofReal_injective hreal

private lemma inducedOp_eq_zero_imp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) {T : V →ₗ[ℂ] V} (hT : inducedOp V X T = 0) :
    T = 0 := by
  obtain ⟨j, u₀, hu₀, hu₀_fix⟩ := exists_stabilizerProj_fixed_of_symmClass_ne_bot X hX hne
  have hcpos :
      (0 : ℝ) < (Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2 := by
    have h1 : (0 : ℝ) < Nat.card (MulAction.stabilizer G j) := Nat.cast_pos.mpr Nat.card_pos
    have h2 : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have h3 : (0 : ℝ) < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
    positivity
  ext v
  have hz :
      (inducedOp V X T ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
        cartesianSymmetrizer_mem_symmClass X V _⟩ :
        U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) = 0 := by
    rw [hT, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  rw [inducedOp_cartesianSymmetrizer_tmul, cartesianProdMap_singleCoordVec] at hz
  have hnorm := norm_sq_cartesianSymmetrizer_singleCoordVec X hX hu₀_fix (T v)
  rw [hz, norm_zero, zero_pow two_ne_zero] at hnorm
  rcases mul_eq_zero.mp hnorm.symm with hc0 | hv0
  · exact absurd hc0 hcpos.ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, the induced operator assignment
$T \mapsto K^{\mathfrak{X}}(T)$ is injective:
$K^{\mathfrak{X}}(T) = K^{\mathfrak{X}}(S) \iff T = S$. -/
theorem inducedOp_injective [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) {T S : V →ₗ[ℂ] V} :
    inducedOp V X T = inducedOp V X S ↔ T = S := by
  constructor
  · intro heq
    rw [← sub_eq_zero]
    apply inducedOp_eq_zero_imp X hX hne
    rw [inducedOp_sub, heq, sub_self]
  · rintro rfl
    rfl

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is a unit (invertible) if and
only if $T$ is a unit. -/
theorem isUnit_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    IsUnit (inducedOp V X T) ↔ IsUnit T := by
  constructor
  · intro hunit
    have hinjT : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      obtain ⟨j, u₀, hu₀, hu₀_fix⟩ := exists_stabilizerProj_fixed_of_symmClass_ne_bot X hX hne
      have hcpos :
          (0 : ℝ) < (Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2 := by
        have h1 : (0 : ℝ) < Nat.card (MulAction.stabilizer G j) := Nat.cast_pos.mpr Nat.card_pos
        have h2 : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
        have h3 : (0 : ℝ) < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
        positivity
      intro v hv
      have hinj : Function.Injective (inducedOp V X T) :=
        ((Module.End.isUnit_iff _).mp hunit).1
      have hmap0 :
          inducedOp V X T ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
            cartesianSymmetrizer_mem_symmClass X V _⟩ = 0 := by
        ext
        rw [inducedOp_cartesianSymmetrizer_tmul, cartesianProdMap_singleCoordVec, hv,
          singleCoordVec_zero, TensorProduct.tmul_zero, map_zero, ZeroMemClass.coe_zero]
      have h0 :
          (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
            cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V) = 0 :=
        hinj (hmap0.trans (map_zero (inducedOp V X T)).symm)
      have hval0 : cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j) = 0 :=
        congrArg Subtype.val h0
      have hnorm := norm_sq_cartesianSymmetrizer_singleCoordVec X hX hu₀_fix v
      rw [hval0, norm_zero, zero_pow two_ne_zero] at hnorm
      rcases mul_eq_zero.mp hnorm.symm with hc0 | hv0
      · exact absurd hc0 hcpos.ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
    exact (Module.End.isUnit_iff T).mpr ⟨hinjT, LinearMap.injective_iff_surjective.mp hinjT⟩
  · intro hunit
    exact hunit.map (inducedOpAlgHom V X).toMonoidHom

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is bijective if and only if $T$
is bijective. -/
theorem bijective_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    Function.Bijective (inducedOp V X T) ↔ Function.Bijective T := by
  rw [← Module.End.isUnit_iff, ← Module.End.isUnit_iff]
  exact isUnit_inducedOp_iff X hX hne T

/-- Unconditional adjoint identity for induced operators:
$K^{\mathfrak{X}}(T)^* = K^{\mathfrak{X}}(T^*)$ for every $T \in \mathrm{End}(V)$. -/
theorem inducedOp_adjoint [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) (T : V →ₗ[ℂ] V) :
    (inducedOp V X T).adjoint = inducedOp V X T.adjoint := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  rintro ⟨z, hz⟩ ⟨w, hw⟩
  change ⟪(TensorProduct.map LinearMap.id (cartesianProdMap V m T.adjoint)) z, w⟫_ℂ =
    ⟪z, (TensorProduct.map LinearMap.id (cartesianProdMap V m T)) w⟫_ℂ
  clear hz hw
  induction z using TensorProduct.inductionOn generalizing w with
  | tmul u₁ x =>
    induction w using TensorProduct.inductionOn with
    | tmul u₂ y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.inner_tmul,
        PiLp.inner_apply, cartesianProdMap_apply, LinearMap.adjoint_inner_left]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, inner_add_right, hw₁, hw₂]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, inner_add_left, hz₁ w, hz₂ w]

/-- Unconditional forward direction: if $T$ is normal, then $K^{\mathfrak{X}}(T)$ is normal. -/
theorem isStarNormal_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : IsStarNormal T) :
    IsStarNormal (inducedOp V X T) := by
  simp only [isStarNormal_iff, Commute, SemiconjBy, LinearMap.star_eq_adjoint, inducedOp_adjoint,
    ← inducedOp_mul] at hT ⊢
  rw [hT]

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is normal if and only if $T$
is normal. -/
theorem isStarNormal_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    IsStarNormal (inducedOp V X T) ↔ IsStarNormal T := by
  simp only [isStarNormal_iff, Commute, SemiconjBy, LinearMap.star_eq_adjoint, inducedOp_adjoint,
    ← inducedOp_mul]
  exact inducedOp_injective X hX hne

/-- Unconditional forward direction: if $T$ is unitary, then $K^{\mathfrak{X}}(T)$ is unitary. -/
theorem mem_unitary_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : T ∈ unitary (V →ₗ[ℂ] V)) :
    inducedOp V X T ∈ unitary (symmClass X V →ₗ[ℂ] symmClass X V) := by
  simp only [Unitary.mem_iff, LinearMap.star_eq_adjoint, inducedOp_adjoint, ← inducedOp_mul,
    ← inducedOp_one] at hT ⊢
  exact ⟨congrArg (inducedOp V X) hT.1, congrArg (inducedOp V X) hT.2⟩

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is unitary if and only if $T$
is unitary. -/
theorem mem_unitary_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    inducedOp V X T ∈ unitary (symmClass X V →ₗ[ℂ] symmClass X V) ↔
      T ∈ unitary (V →ₗ[ℂ] V) := by
  simp only [Unitary.mem_iff, LinearMap.star_eq_adjoint, inducedOp_adjoint, ← inducedOp_mul,
    ← inducedOp_one]
  rw [inducedOp_injective X hX hne, inducedOp_injective X hX hne]

/-- Unconditional forward direction: if $T$ is self-adjoint, then $K^{\mathfrak{X}}(T)$ is
self-adjoint. -/
theorem isSelfAdjoint_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (inducedOp V X T) := by
  rw [LinearMap.isSelfAdjoint_iff', inducedOp_adjoint,
    (LinearMap.isSelfAdjoint_iff'.mp hT)]

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is Hermitian (self-adjoint) if
and only if $T$ is Hermitian. -/
theorem isSelfAdjoint_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    IsSelfAdjoint (inducedOp V X T) ↔ IsSelfAdjoint T := by
  simp only [LinearMap.isSelfAdjoint_iff', inducedOp_adjoint]
  exact inducedOp_injective X hX hne

/-- Unconditional forward direction: if $T$ is symmetric, then $K^{\mathfrak{X}}(T)$ is
symmetric. -/
theorem isSymmetric_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) :
    (inducedOp V X T).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint] at hT ⊢
  exact isSelfAdjoint_inducedOp X hT

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is symmetric if and only if
$T$ is symmetric. -/
theorem isSymmetric_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    (inducedOp V X T).IsSymmetric ↔ T.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSymmetric_iff_isSelfAdjoint]
  exact isSelfAdjoint_inducedOp_iff X hX hne T

/-- Unconditional forward direction: if $T$ is skew-Hermitian, then $K^{\mathfrak{X}}(T)$ is
skew-Hermitian. -/
theorem isSkewAdjoint_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : T.adjoint = -T) :
    (inducedOp V X T).adjoint = -inducedOp V X T := by
  rw [inducedOp_adjoint, hT, inducedOp_neg]

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is skew-Hermitian if and only
if $T$ is skew-Hermitian. -/
theorem isSkewAdjoint_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    (inducedOp V X T).adjoint = -inducedOp V X T ↔ T.adjoint = -T := by
  rw [inducedOp_adjoint, ← inducedOp_neg]
  exact inducedOp_injective X hX hne

private lemma exists_tensor_expansion
    (u : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U)
    (z : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :
    ∃ x : Fin (Module.finrank ℂ U) → PiLp 2 (fun _ : Fin m => V),
      z = ∑ k : Fin (Module.finrank ℂ U), u k ⊗ₜ[ℂ] x k := by
  induction z using TensorProduct.inductionOn with
  | tmul w y =>
    refine ⟨fun k => ⟪u k, w⟫_ℂ • y, ?_⟩
    have hw : w = ∑ k : Fin (Module.finrank ℂ U), ⟪u k, w⟫_ℂ • u k := (u.sum_repr' w).symm
    conv_lhs => rw [hw]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.smul_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    rcases hz₁ with ⟨x₁, rfl⟩
    rcases hz₂ with ⟨x₂, rfl⟩
    refine ⟨fun k => x₁ k + x₂ k, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.tmul_add]

private lemma inner_id_tensor_cartesianProdMap_sum {r : ℕ}
    (u : OrthonormalBasis (Fin r) ℂ U)
    (T : V →ₗ[ℂ] V) (x : Fin r → PiLp 2 (fun _ : Fin m => V)) :
    ⟪(TensorProduct.map LinearMap.id (cartesianProdMap V m T))
        (∑ k : Fin r, u k ⊗ₜ[ℂ] x k),
      ∑ k : Fin r, u k ⊗ₜ[ℂ] x k⟫_ℂ =
      ∑ k : Fin r, ∑ p : Fin m, ⟪T (x k p), x k p⟫_ℂ := by
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, sum_inner, inner_sum,
    TensorProduct.inner_tmul, u.inner_eq_ite, PiLp.inner_apply, cartesianProdMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k
    (fun k' _ hk' => by rw [ite_eq_right hk', zero_mul])
    (fun hnot => absurd (Finset.mem_univ k) hnot), ite_eq_left rfl, one_mul]

/-- Unconditional forward direction: if $T$ is positive semidefinite, then
$K^{\mathfrak{X}}(T)$ is positive semidefinite. -/
theorem isPositive_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : T.IsPositive) :
    (inducedOp V X T).IsPositive := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
      inducedOp_adjoint, hT.adjoint_eq]
  · rintro ⟨z, hz⟩
    change 0 ≤ Complex.re
      ⟪(TensorProduct.map LinearMap.id (cartesianProdMap V m T)) z, z⟫_ℂ
    let u := stdOrthonormalBasis ℂ U
    obtain ⟨x, rfl⟩ := exists_tensor_expansion u z
    rw [inner_id_tensor_cartesianProdMap_sum u T x, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun p _ => hT.re_inner_nonneg_left (x k p)

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is positive semidefinite if
and only if $T$ is positive semidefinite. -/
theorem isPositive_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    (inducedOp V X T).IsPositive ↔ T.IsPositive := by
  refine ⟨fun hK => ⟨(isSymmetric_inducedOp_iff X hX hne T).mp hK.isSymmetric, fun v => ?_⟩,
    isPositive_inducedOp X⟩
  obtain ⟨j, u₀, hu₀, hu₀_fix⟩ := exists_stabilizerProj_fixed_of_symmClass_ne_bot X hX hne
  let c : ℝ := (Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2
  have hcpos : 0 < c := by
    have h1 : (0 : ℝ) < Nat.card (MulAction.stabilizer G j) := Nat.cast_pos.mpr Nat.card_pos
    have h2 : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have h3 : (0 : ℝ) < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
    positivity
  let z₀ : symmClass X V :=
    ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
      cartesianSymmetrizer_mem_symmClass X V _⟩
  have hre : Complex.re ⟪inducedOp V X T z₀, z₀⟫_ℂ = Complex.re ⟪T v, v⟫_ℂ * c := by
    rw [inner_inducedOp_singleCoordVec X hX hu₀_fix T v, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hnonneg : 0 ≤ Complex.re ⟪T v, v⟫_ℂ * c := hre ▸ hK.re_inner_nonneg_left z₀
  exact nonneg_of_mul_nonneg_left hnonneg hcpos

/-- A linear operator $T : E \to E$ on a complex inner product space is *positive definite* if it
is positive semidefinite and $\mathrm{re}\langle T x, x \rangle > 0$ for every nonzero $x \in E$. -/
def IsPositiveDefinite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) : Prop :=
  T.IsPositive ∧ ∀ x : E, x ≠ 0 → 0 < Complex.re ⟪T x, x⟫_ℂ

theorem isPositiveDefinite_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) :
    IsPositiveDefinite T ↔ T.IsPositive ∧ ∀ x : E, x ≠ 0 → 0 < Complex.re ⟪T x, x⟫_ℂ :=
  Iff.rfl

/-- Unconditional forward direction: if $T$ is positive definite, then $K^{\mathfrak{X}}(T)$ is
positive definite. -/
theorem isPositiveDefinite_inducedOp [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {T : V →ₗ[ℂ] V} (hT : IsPositiveDefinite T) :
    IsPositiveDefinite (inducedOp V X T) := by
  refine ⟨isPositive_inducedOp X hT.1, ?_⟩
  rintro ⟨z, hz⟩ hzne
  have hz0 : z ≠ 0 := fun h => hzne (Subtype.ext h)
  let u := stdOrthonormalBasis ℂ U
  obtain ⟨x, rfl⟩ := exists_tensor_expansion u z
  have hex_nz : ∃ (k₀ : Fin (Module.finrank ℂ U)) (p₀ : Fin m), x k₀ p₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hz0
    refine Finset.sum_eq_zero fun k _ => ?_
    have hxk : x k = 0 := by
      ext p
      exact hnone k p
    rw [hxk, TensorProduct.tmul_zero]
  rcases hex_nz with ⟨k₀, p₀, hkp_nz⟩
  change 0 < Complex.re
    ⟪(TensorProduct.map LinearMap.id (cartesianProdMap V m T))
        (∑ k : Fin (Module.finrank ℂ U), u k ⊗ₜ[ℂ] x k),
      ∑ k : Fin (Module.finrank ℂ U), u k ⊗ₜ[ℂ] x k⟫_ℂ
  rw [inner_id_tensor_cartesianProdMap_sum u T x, Complex.re_sum]
  simp_rw [Complex.re_sum]
  refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun p _ =>
    hT.1.re_inner_nonneg_left (x k p)) ⟨k₀, Finset.mem_univ k₀,
    Finset.sum_pos' (fun p _ => hT.1.re_inner_nonneg_left (x k₀ p))
      ⟨p₀, Finset.mem_univ p₀, hT.2 (x k₀ p₀) hkp_nz⟩⟩

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T)$ is positive definite if and
only if $T$ is positive definite. -/
theorem isPositiveDefinite_inducedOp_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) (T : V →ₗ[ℂ] V) :
    IsPositiveDefinite (inducedOp V X T) ↔ IsPositiveDefinite T := by
  refine ⟨fun hK => ⟨(isPositive_inducedOp_iff X hX hne T).mp hK.1, fun v hv => ?_⟩,
    isPositiveDefinite_inducedOp X⟩
  obtain ⟨j, u₀, hu₀, hu₀_fix⟩ := exists_stabilizerProj_fixed_of_symmClass_ne_bot X hX hne
  let c : ℝ := (Nat.card (MulAction.stabilizer G j) : ℝ) / (Nat.card G : ℝ) * ‖u₀‖ ^ 2
  have hcpos : 0 < c := by
    have h1 : (0 : ℝ) < Nat.card (MulAction.stabilizer G j) := Nat.cast_pos.mpr Nat.card_pos
    have h2 : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have h3 : (0 : ℝ) < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
    positivity
  let z₀ : symmClass X V :=
    ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j),
      cartesianSymmetrizer_mem_symmClass X V _⟩
  have hz₀_ne : z₀ ≠ 0 := by
    intro hz0
    have hval : cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] singleCoordVec v j) = 0 :=
      congrArg Subtype.val hz0
    have hnorm := norm_sq_cartesianSymmetrizer_singleCoordVec X hX hu₀_fix v
    rw [hval, norm_zero, zero_pow two_ne_zero] at hnorm
    rcases mul_eq_zero.mp hnorm.symm with hc0 | hv0
    · exact absurd hc0 hcpos.ne'
    · exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hv0))
  have hre : Complex.re ⟪inducedOp V X T z₀, z₀⟫_ℂ = Complex.re ⟪T v, v⟫_ℂ * c := by
    rw [inner_inducedOp_singleCoordVec X hX hu₀_fix T v, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hpos : 0 < Complex.re ⟪T v, v⟫_ℂ * c := hre ▸ hK.2 z₀ hz₀_ne
  exact pos_of_mul_pos_left hpos hcpos.le

/-- If $T \ge S$ in the Loewner partial order on $\mathrm{End}(V)$, then
$K^{\mathfrak{X}}(T) \ge K^{\mathfrak{X}}(S)$ on $\mathrm{End}(V^{\mathfrak{X}}(G))$. -/
theorem inducedOp_mono [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) {S T : V →ₗ[ℂ] V} (hST : S ≤ T) :
    inducedOp V X S ≤ inducedOp V X T := by
  rw [LinearMap.le_def, ← inducedOp_sub]
  exact isPositive_inducedOp X hST

/-- When $V^{\mathfrak{X}}(G) \neq \{0\}$, $K^{\mathfrak{X}}(T) \ge K^{\mathfrak{X}}(S)$ if and
only if $T \ge S$. -/
theorem inducedOp_le_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hne : symmClass X V ≠ ⊥) {S T : V →ₗ[ℂ] V} :
    inducedOp V X S ≤ inducedOp V X T ↔ S ≤ T := by
  rw [LinearMap.le_def, LinearMap.le_def, ← inducedOp_sub]
  exact isPositive_inducedOp_iff X hX hne (T - S)

end OperatorProperties

/-! ### Block-diagonal structure, rank, and determinant -/

section RankAndDeterminant

variable {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma inducedOp_symmClassBasis_apply [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (T : V →ₗ[ℂ] V) (i : Fin (Module.finrank ℂ V)) (j : symmClassBasisIndices X u₀ D) :
    inducedOp V X T (symmClassBasis X hX hu₀ e hD (i, j)) =
      ∑ ℓ : Fin (Module.finrank ℂ V),
        e.toBasis.repr (T (e i)) ℓ • symmClassBasis X hX hu₀ e hD (ℓ, j) := by
  ext
  rw [coe_inducedOp_apply, symmClassBasis_apply]
  dsimp only
  have hcomm := LinearMap.congr_fun
    (cartesianSymmetrizer_comp_id_tensor_cartesianProdMap V X T).symm
    (u₀ ⊗ₜ[ℂ] stdCartVec e i j.1)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] at hcomm
  rw [hcomm, cartesianProdMap_stdCartVec]
  have hTe : T (e i) = ∑ ℓ : Fin (Module.finrank ℂ V), e.toBasis.repr (T (e i)) ℓ • e ℓ :=
    (e.toBasis.sum_repr (T (e i))).symm
  have hsc :
      singleCoordVec (T (e i)) j.1 =
        ∑ ℓ : Fin (Module.finrank ℂ V), e.toBasis.repr (T (e i)) ℓ • stdCartVec e ℓ j.1 := by
    ext p
    rw [hTe, singleCoordVec_apply]
    have hsum_apply : ∀ (s : Finset (Fin (Module.finrank ℂ V)))
        (f : Fin (Module.finrank ℂ V) → PiLp 2 (fun _ : Fin m => V)),
        (∑ ℓ ∈ s, f ℓ) p = ∑ ℓ ∈ s, f ℓ p := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
    rw [hsum_apply]
    by_cases hp : p = j.1
    · subst hp
      simp [stdCartVec_apply]
    · simp [hp, stdCartVec_apply]
  rw [hsc, TensorProduct.tmul_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [TensorProduct.tmul_smul, map_smul, SetLike.val_smul, symmClassBasis_apply]

private lemma toMatrix_inducedOp_symmClassBasis [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (T : V →ₗ[ℂ] V)
    (ℓ : Fin (Module.finrank ℂ V)) (j' : symmClassBasisIndices X u₀ D)
    (i : Fin (Module.finrank ℂ V)) (j : symmClassBasisIndices X u₀ D) :
    LinearMap.toMatrix (symmClassBasis X hX hu₀ e hD) (symmClassBasis X hX hu₀ e hD)
        (inducedOp V X T) (ℓ, j') (i, j) =
      if j' = j then LinearMap.toMatrix e.toBasis e.toBasis T ℓ i else 0 := by
  classical
  let b := symmClassBasis X hX hu₀ e hD
  change (LinearMap.toMatrix b b (inducedOp V X T)) (ℓ, j') (i, j) = _
  rw [LinearMap.toMatrix_apply, inducedOp_symmClassBasis_apply X hX hu₀ e hD T i j, map_sum,
    Finset.sum_apply']
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  change (∑ k, e.toBasis.repr (T (e i)) k * b.repr (b (k, j)) (ℓ, j')) = _
  simp only [b.repr_self, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hj : j' = j
  · subst hj
    rw [ite_eq_left rfl]
    simp only [and_true, mul_ite, mul_one, mul_zero, LinearMap.toMatrix_apply, e.coe_toBasis]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : ¬ (r = ℓ ∧ j = j') := fun h => hj h.2.symm
    rw [ite_eq_right hne, mul_zero]

private noncomputable def diagProductOp (ι : Type*) (T : V →ₗ[ℂ] V) :
    (ι → V) →ₗ[ℂ] (ι → V) where
  toFun f j := T (f j)
  map_add' f g := by
    ext j
    exact map_add T (f j) (g j)
  map_smul' c f := by
    ext j
    exact map_smul T c (f j)

private noncomputable def symmClassPiEquiv [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    (symmClassBasisIndices X u₀ D → V) ≃ₗ[ℂ] symmClass X V :=
  let b := symmClassBasis X hX hu₀ e hD
  { toFun := fun f =>
      ∑ j : symmClassBasisIndices X u₀ D, ∑ ℓ : Fin (Module.finrank ℂ V),
        e.toBasis.repr (f j) ℓ • b (ℓ, j)
    map_add' := fun f g => by
      simp only [Pi.add_apply, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c f => by
      simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finsupp.coe_smul, smul_eq_mul]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => (smul_smul c _ _).symm
    invFun := fun z j =>
      ∑ i : Fin (Module.finrank ℂ V), b.repr z (i, j) • e i
    left_inv := fun f => by
      ext j
      simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul]
      have hinner : ∀ i : Fin (Module.finrank ℂ V),
          (∑ j' : symmClassBasisIndices X u₀ D, ∑ ℓ : Fin (Module.finrank ℂ V),
            e.toBasis.repr (f j') ℓ * if ℓ = i ∧ j' = j then 1 else 0) =
            e.toBasis.repr (f j) i := by
        intro i
        rw [Finset.sum_eq_single j
          (fun j' _ hj' => Finset.sum_eq_zero fun ℓ _ => by
            rw [ite_eq_right (fun h => hj' h.2), mul_zero])
          (fun hnot => absurd (Finset.mem_univ j) hnot)]
        rw [Finset.sum_eq_single i
          (fun ℓ _ hℓ => by rw [ite_eq_right (fun h => hℓ h.1), mul_zero])
          (fun hnot => absurd (Finset.mem_univ i) hnot), ite_eq_left ⟨rfl, rfl⟩, mul_one]
      simp_rw [hinner]
      exact e.toBasis.sum_repr (f j)
    right_inv := fun z => by
      simp only [← e.coe_toBasis, map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      have hcoord : ∀ y : Fin (Module.finrank ℂ V), ∀ x : symmClassBasisIndices X u₀ D,
          (∑ x_1 : Fin (Module.finrank ℂ V),
            b.repr z (x_1, x) * if x_1 = y then (1 : ℂ) else 0) = b.repr z (y, x) := by
        intro y x
        rw [Finset.sum_eq_single y
          (fun x_1 _ hx1 => by rw [ite_eq_right hx1, mul_zero])
          (fun hnot => absurd (Finset.mem_univ y) hnot), ite_eq_left rfl, mul_one]
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      exact (Fintype.sum_prod_type (fun p => b.repr z p • b p)).symm.trans (b.sum_repr z) }

private lemma inducedOp_comp_symmClassPiEquiv [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) (T : V →ₗ[ℂ] V) :
    inducedOp V X T ∘ₗ (symmClassPiEquiv X hX hu₀ e hD).toLinearMap =
      (symmClassPiEquiv X hX hu₀ e hD).toLinearMap ∘ₗ
        diagProductOp (symmClassBasisIndices X u₀ D) T := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change inducedOp V X T (symmClassPiEquiv X hX hu₀ e hD f) =
    symmClassPiEquiv X hX hu₀ e hD (diagProductOp (symmClassBasisIndices X u₀ D) T f)
  simp only [symmClassPiEquiv, LinearEquiv.coe_mk, diagProductOp, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, inducedOp_symmClassBasis_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hTe : T (f j) = ∑ i : Fin (Module.finrank ℂ V), e.toBasis.repr (f j) i • T (e i) := by
    conv_lhs => rw [← e.toBasis.sum_repr (f j), map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul T (e.toBasis.repr (f j) i) (e i)
  rw [hTe, map_sum]
  simp only [map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp_rw [smul_smul, ← Finset.sum_smul]

/-- For an irreducible unitary representation $\mathfrak{X}$ of $G$ over $U$ and
$T \in \mathrm{End}(V)$, $\mathrm{rank}(K^{\mathfrak{X}}(T)) =
\mathrm{rank}(T) |\hat{\mathcal{D}}|$ (`Module.finrank` form). -/
theorem finrank_range_inducedOp_eq [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (T : V →ₗ[ℂ] V) :
    Module.finrank ℂ (LinearMap.range (inducedOp V X T)) =
      Module.finrank ℂ (LinearMap.range T) * (symmClassBasisIndices X u₀ D).card := by
  classical
  let e := stdOrthonormalBasis ℂ V
  let Φ := symmClassPiEquiv X hX hu₀ e hD
  let Tdiag := diagProductOp (symmClassBasisIndices X u₀ D) T
  have hrange_eq :
      LinearMap.range (inducedOp V X T) = (LinearMap.range Tdiag).map Φ.toLinearMap := by
    have hcomp := inducedOp_comp_symmClassPiEquiv X hX hu₀ e hD T
    change inducedOp V X T ∘ₗ Φ.toLinearMap = Φ.toLinearMap ∘ₗ Tdiag at hcomp
    have hsurj : LinearMap.range Φ.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr Φ.surjective
    have h1 : LinearMap.range (inducedOp V X T) =
        LinearMap.range (inducedOp V X T ∘ₗ Φ.toLinearMap) := by
      rw [LinearMap.range_comp, hsurj, Submodule.map_top]
    rw [h1, hcomp, LinearMap.range_comp]
  have hfin1 :
      Module.finrank ℂ (LinearMap.range (inducedOp V X T)) =
        Module.finrank ℂ (LinearMap.range Tdiag) := by
    rw [hrange_eq]
    exact (Submodule.equivMapOfInjective _ Φ.injective _).symm.finrank_eq
  let eRange : LinearMap.range Tdiag ≃ₗ[ℂ] (symmClassBasisIndices X u₀ D → LinearMap.range T) :=
    { toFun := fun f j => ⟨f.1 j, by
        rcases f with ⟨g, h, rfl⟩
        exact ⟨h j, rfl⟩⟩
      map_add' := fun f g => by ext j; rfl
      map_smul' := fun c f => by ext j; rfl
      invFun := fun f => ⟨fun j => (f j).1, ⟨fun j => Classical.choose (f j).2, by
        ext j
        exact Classical.choose_spec (f j).2⟩⟩
      left_inv := fun f => by ext j; rfl
      right_inv := fun f => by ext j; rfl }
  rw [hfin1, eRange.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_comm]

/-- For an irreducible unitary representation $\mathfrak{X}$ of $G$ over $U$ and
$T \in \mathrm{End}(V)$, $\mathrm{rank}(K^{\mathfrak{X}}(T)) =
\mathrm{rank}(T) |\hat{\mathcal{D}}|$ (cardinal `LinearMap.rank` form). -/
theorem rank_inducedOp_eq [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (T : V →ₗ[ℂ] V) :
    LinearMap.rank (inducedOp V X T) =
      Cardinal.lift (LinearMap.rank T) * ((symmClassBasisIndices X u₀ D).card : Cardinal) := by
  rw [LinearMap.rank, LinearMap.rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    finrank_range_inducedOp_eq X hX hu₀ hD T, Cardinal.lift_natCast, Nat.cast_mul]

/-- For an irreducible unitary representation $\mathfrak{X}$ of $G$ over $U$ and
$T \in \mathrm{End}(V)$, $\det K^{\mathfrak{X}}(T) = (\det T)^{|\hat{\mathcal{D}}|}$. -/
theorem det_inducedOp_eq [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (T : V →ₗ[ℂ] V) :
    LinearMap.det (inducedOp V X T) =
      (LinearMap.det T) ^ (symmClassBasisIndices X u₀ D).card := by
  classical
  let e := stdOrthonormalBasis ℂ V
  let b := symmClassBasis X hX hu₀ e hD
  let M := LinearMap.toMatrix b b (inducedOp V X T)
  let A := LinearMap.toMatrix e.toBasis e.toBasis T
  have htri : M.BlockTriangular Prod.snd := by
    rintro ⟨ℓ, j'⟩ ⟨i, j⟩ hj
    dsimp only [M]
    rw [toMatrix_inducedOp_symmClassBasis X hX hu₀ e hD T ℓ j' i j]
    exact ite_eq_right (ne_of_gt hj)
  rw [← LinearMap.det_toMatrix b (inducedOp V X T)]
  change M.det = _
  rw [htri.det_fintype]
  have hblock : ∀ k : symmClassBasisIndices X u₀ D,
      (M.toSquareBlock Prod.snd k).det = A.det := by
    intro k
    let ek : { p : Fin (Module.finrank ℂ V) × symmClassBasisIndices X u₀ D // p.2 = k } ≃
        Fin (Module.finrank ℂ V) :=
      { toFun := fun p => p.1.1
        invFun := fun i => ⟨(i, k), rfl⟩
        left_inv := by
          rintro ⟨⟨i, j⟩, rfl⟩
          rfl
        right_inv := fun i => rfl }
    rw [← Matrix.det_reindex_self ek (M.toSquareBlock Prod.snd k)]
    congr 1
    ext ℓ i
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
      Matrix.of_apply, ek, Equiv.coe_fn_symm_mk]
    dsimp only [M, A]
    rw [toMatrix_inducedOp_symmClassBasis X hX hu₀ e hD T ℓ k i k, ite_eq_left rfl]
  simp_rw [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  dsimp only [A]
  rw [LinearMap.det_toMatrix e.toBasis T]

end RankAndDeterminant

end Papers.arxiv_2304_11917

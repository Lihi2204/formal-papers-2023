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

public import Papers.arxiv_2301_13203.EigenvaluePositivity
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Subspace Restriction and Moment Operator Splitting

Formalization of subspace restriction for algebra multiplications and invariant endomorphisms,
together with the moment-operator splitting formula (`\label{n}`, `main.tex:632--633`) from
Section 4.3 of Zhiqi Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz
algebras* (`arXiv:2301.13203v3`), proved in Lean with standard axioms.

## Main declarations

- `restrictAlgSpace`, `restrictAlgSpace_apply`, `restrictEnd`, `restrictEnd_apply`:
  restriction of algebra products and invariant endomorphisms to a subspace via an orthonormal
  basis.
- `isLeibnizAlg_restrictAlgSpace`, `isSymLeibnizAlg_restrictAlgSpace`,
  `isLieAlg_restrictAlgSpace`, `restrictAlgSpace_eq_zero_iff`:
  preservation of Leibniz, symmetric Leibniz, Lie, and vanishing properties under restriction.
- `restrictEnd_mul`, `inner_restrictEnd`, `adjoint_restrictEnd`,
  `restrictEnd_mem_derivationSubalgebra`, `adjoint_maps_of_maps_orthogonal_compl`,
  `finrank_add_eq_of_orthogonal_sup_top`, `trace_eq_trace_restrictEnd_add`:
  algebraic, adjoint, and trace compatibility for restricted endomorphisms.
- `inner_momentOp_restrictAlgSpace_eq`, `momentOp_restrictAlgSpace_eq`:
  Equation `\label{n}` expressing $\mathrm{M}_\mu|_{\mathfrak{n}}$ in terms of
  $\mathrm{M}_{\mu_{\mathfrak{n}}}$ and commutators with adjoints of multiplication operators.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2301_13203

noncomputable section

section SubspaceRestriction

variable {n m : ℕ}

private theorem stdBasis_eq_basisFun (k : ℕ) :
    stdBasis k = EuclideanSpace.basisFun (Fin k) ℂ := rfl

/-- Restriction of `μ : AlgSpace n` to a `μ`-closed subspace `U ≤ Cn n`, transported to
`AlgSpace m` via an orthonormal basis `e` of `U`. -/
def restrictAlgSpace (μ : AlgSpace n) (U : Submodule ℂ (Cn n))
    (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U) (e : OrthonormalBasis (Fin m) ℂ U) : AlgSpace m where
  toBilin :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            e.repr ⟨μ (e.repr.symm x).1 (e.repr.symm y).1,
              hU _ (e.repr.symm x).2 _ (e.repr.symm y).2⟩
          map_add' := fun _ _ ↦ (congrArg e.repr (Subtype.ext (by simp [map_add]))).trans
            (map_add e.repr _ _)
          map_smul' := fun c _ ↦ (congrArg e.repr (Subtype.ext (by simp [map_smul]))).trans
            (map_smul e.repr c _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦
        (congrArg e.repr (Subtype.ext (by simp [map_add]))).trans (map_add e.repr _ _)
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦
        (congrArg e.repr (Subtype.ext (by simp [map_smul]))).trans (map_smul e.repr c _) }

@[simp, grind =]
theorem restrictAlgSpace_apply (μ : AlgSpace n) (U : Submodule ℂ (Cn n))
    (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U) (e : OrthonormalBasis (Fin m) ℂ U) (x y : Cn m) :
    restrictAlgSpace μ U hU e x y =
      e.repr ⟨μ (e.repr.symm x).1 (e.repr.symm y).1,
        hU _ (e.repr.symm x).2 _ (e.repr.symm y).2⟩ := by rfl

/-- Restriction of a `U`-invariant endomorphism `T : Module.End ℂ (Cn n)` to `U`, transported to
`Module.End ℂ (Cn m)` via an orthonormal basis `e` of `U`. -/
def restrictEnd (T : Module.End ℂ (Cn n)) (U : Submodule ℂ (Cn n))
    (hT : ∀ x ∈ U, T x ∈ U) (e : OrthonormalBasis (Fin m) ℂ U) : Module.End ℂ (Cn m) where
  toFun x := e.repr ⟨T (e.repr.symm x).1, hT _ (e.repr.symm x).2⟩
  map_add' _ _ := (congrArg e.repr (Subtype.ext (by simp [map_add]))).trans (map_add e.repr _ _)
  map_smul' c _ := (congrArg e.repr (Subtype.ext (by simp [map_smul]))).trans (map_smul e.repr c _)

@[simp, grind =]
theorem restrictEnd_apply (T : Module.End ℂ (Cn n)) (U : Submodule ℂ (Cn n))
    (hT : ∀ x ∈ U, T x ∈ U) (e : OrthonormalBasis (Fin m) ℂ U) (x : Cn m) :
    restrictEnd T U hT e x = e.repr ⟨T (e.repr.symm x).1, hT _ (e.repr.symm x).2⟩ := by rfl

theorem isLeibnizAlg_restrictAlgSpace {μ : AlgSpace n} (hμ : IsLeibnizAlg μ)
    {U : Submodule ℂ (Cn n)} (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U)
    (e : OrthonormalBasis (Fin m) ℂ U) : IsLeibnizAlg (restrictAlgSpace μ U hU e) := by
  rw [isLeibnizAlg_def]; intro x y z
  simp only [restrictAlgSpace_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← map_add]; exact congrArg e.repr (Subtype.ext (hμ.left_leibniz _ _ _))

theorem isSymLeibnizAlg_restrictAlgSpace {μ : AlgSpace n} (hμ : IsSymLeibnizAlg μ)
    {U : Submodule ℂ (Cn n)} (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U)
    (e : OrthonormalBasis (Fin m) ℂ U) : IsSymLeibnizAlg (restrictAlgSpace μ U hU e) := by
  rw [isSymLeibnizAlg_def]
  refine ⟨isLeibnizAlg_restrictAlgSpace hμ.isLeibnizAlg hU e, fun x y z ↦ ?_⟩
  simp only [restrictAlgSpace_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← map_add]; exact congrArg e.repr (Subtype.ext (hμ.right_leibniz _ _ _))

theorem isLieAlg_restrictAlgSpace {μ : AlgSpace n} (hμ : IsLieAlg μ)
    {U : Submodule ℂ (Cn n)} (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U)
    (e : OrthonormalBasis (Fin m) ℂ U) : IsLieAlg (restrictAlgSpace μ U hU e) := by
  rw [isLieAlg_def]
  refine ⟨fun x ↦ ?_, isLeibnizAlg_restrictAlgSpace hμ.isLeibnizAlg hU e⟩
  rw [restrictAlgSpace_apply, ← map_zero e.repr]
  exact congrArg e.repr (Subtype.ext (hμ.mul_self _))

theorem restrictAlgSpace_eq_zero_iff (μ : AlgSpace n) (U : Submodule ℂ (Cn n))
    (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U) (e : OrthonormalBasis (Fin m) ℂ U) :
    restrictAlgSpace μ U hU e = 0 ↔ ∀ x ∈ U, ∀ y ∈ U, μ x y = 0 := by
  refine ⟨fun h0 x hx y hy ↦ ?_, fun h0 ↦ AlgSpace.ext fun x y ↦ ?_⟩
  · have hxy := congrArg (fun ν : AlgSpace m ↦ ν (e.repr ⟨x, hx⟩) (e.repr ⟨y, hy⟩)) h0
    simp only [restrictAlgSpace_apply, LinearIsometryEquiv.symm_apply_apply,
      AlgSpace.zero_apply] at hxy
    exact congrArg Subtype.val (e.repr.injective (hxy.trans (map_zero e.repr).symm))
  · rw [restrictAlgSpace_apply, AlgSpace.zero_apply, ← map_zero e.repr]
    exact congrArg e.repr (Subtype.ext (h0 _ (e.repr.symm x).2 _ (e.repr.symm y).2))

/-- Restriction of a composition of `U`-invariant endomorphisms is the composition of
restrictions. -/
theorem restrictEnd_mul (S T : Module.End ℂ (Cn n)) (U : Submodule ℂ (Cn n))
    (hS : ∀ x ∈ U, S x ∈ U) (hT : ∀ x ∈ U, T x ∈ U) (hST : ∀ x ∈ U, (S * T) x ∈ U)
    (e : OrthonormalBasis (Fin m) ℂ U) :
    restrictEnd (S * T) U hST e = restrictEnd S U hS e * restrictEnd T U hT e :=
  LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, restrictEnd_apply, restrictEnd_apply, restrictEnd_apply,
      LinearIsometryEquiv.symm_apply_apply]; rfl

/-- Inner product formula for a restricted endomorphism via the orthonormal basis isometry. -/
theorem inner_restrictEnd (T : Module.End ℂ (Cn n)) (U : Submodule ℂ (Cn n))
    (hT : ∀ x ∈ U, T x ∈ U) (e : OrthonormalBasis (Fin m) ℂ U) (x y : Cn m) :
    ⟪restrictEnd T U hT e x, y⟫_ℂ = ⟪T (e.repr.symm x).1, (e.repr.symm y).1⟫_ℂ := by
  rw [restrictEnd_apply, ← e.repr.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]; rfl

/-- The adjoint of a restricted endomorphism is the restriction of the adjoint when both preserve
the subspace. -/
theorem adjoint_restrictEnd (T : Module.End ℂ (Cn n)) (U : Submodule ℂ (Cn n))
    (hT : ∀ x ∈ U, T x ∈ U) (hTadj : ∀ x ∈ U, LinearMap.adjoint T x ∈ U)
    (e : OrthonormalBasis (Fin m) ℂ U) :
    LinearMap.adjoint (restrictEnd T U hT e) = restrictEnd (LinearMap.adjoint T) U hTadj e :=
  LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [LinearMap.adjoint_inner_left, inner_restrictEnd,
      ← inner_conj_symm x (restrictEnd T U hT e y), inner_restrictEnd, inner_conj_symm,
      LinearMap.adjoint_inner_left]

/-- A derivation preserving a subalgebra restricts to a derivation of the restricted algebra. -/
theorem restrictEnd_mem_derivationSubalgebra {μ : AlgSpace n}
    {U : Submodule ℂ (Cn n)} (hU : ∀ x ∈ U, ∀ y ∈ U, μ x y ∈ U)
    {T : Module.End ℂ (Cn n)} (hT_der : T ∈ derivationSubalgebra μ) (hT : ∀ x ∈ U, T x ∈ U)
    (e : OrthonormalBasis (Fin m) ℂ U) :
    restrictEnd T U hT e ∈ derivationSubalgebra (restrictAlgSpace μ U hU e) := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hT_der ⊢
  intro x y; simp only [restrictEnd_apply, restrictAlgSpace_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rw [← map_add]; exact congrArg e.repr (Subtype.ext (hT_der _ _))

private theorem orthogonal_compl_eq_of_sup_top {U0 Up : Submodule ℂ (Cn n)}
    (hsup : U0 ⊔ Up = ⊤) (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0) :
    U0ᗮ = Up ∧ Upᗮ = U0 := by
  have hle1 : Up ≤ U0ᗮ := fun y hy ↦ (Submodule.mem_orthogonal U0 y).mpr fun x hx ↦ horth x hx y hy
  have hle2 : U0 ≤ Upᗮ := fun x hx ↦ (Submodule.mem_orthogonal Up x).mpr fun y hy ↦ by
    rw [← inner_conj_symm, horth x hx y hy, map_zero]
  refine ⟨le_antisymm (fun v hv ↦ ?_) hle1, le_antisymm (fun v hv ↦ ?_) hle2⟩
  · rcases Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : v ∈ U0 ⊔ Up) with ⟨u, hu, w, hw, rfl⟩
    have hu0 : u = 0 := inner_self_eq_zero.mp <| by
      have h1 := (Submodule.mem_orthogonal U0 (u + w)).mp hv u hu
      rwa [inner_add_right, horth u hu w hw, add_zero] at h1
    simpa [hu0] using hw
  · rcases Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : v ∈ U0 ⊔ Up) with ⟨u, hu, w, hw, rfl⟩
    have hw0 : w = 0 := inner_self_eq_zero.mp <| by
      have h1 := (Submodule.mem_orthogonal Up (u + w)).mp hv w hw
      rwa [inner_add_right, ← inner_conj_symm w u, horth u hu w hw, map_zero, zero_add] at h1
    simpa [hw0] using hu

/-- If an endomorphism preserves both summands of an orthogonal direct sum decomposition
`U0 ⊔ Up = ⊤`, then so does its adjoint. -/
theorem adjoint_maps_of_maps_orthogonal_compl {U0 Up : Submodule ℂ (Cn n)}
    (hsup : U0 ⊔ Up = ⊤) (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0)
    (T : Module.End ℂ (Cn n)) (hT0 : ∀ x ∈ U0, T x ∈ U0) (hTp : ∀ x ∈ Up, T x ∈ Up) :
    (∀ x ∈ U0, LinearMap.adjoint T x ∈ U0) ∧ (∀ x ∈ Up, LinearMap.adjoint T x ∈ Up) := by
  obtain ⟨h0orth, hporth⟩ := orthogonal_compl_eq_of_sup_top hsup horth
  refine ⟨fun x hx ↦ hporth ▸ (Submodule.mem_orthogonal Up _).mpr fun y hy ↦ ?_,
    fun x hx ↦ h0orth ▸ (Submodule.mem_orthogonal U0 _).mpr fun y hy ↦ ?_⟩
  · rw [LinearMap.adjoint_inner_right, ← inner_conj_symm, horth x hx (T y) (hTp y hy), map_zero]
  · rw [LinearMap.adjoint_inner_right, horth (T y) (hT0 y hy) x hx]

/-- Dimension additivity for an orthogonal direct sum decomposition `U0 ⊔ Up = ⊤`. -/
theorem finrank_add_eq_of_orthogonal_sup_top {U0 Up : Submodule ℂ (Cn n)}
    (hsup : U0 ⊔ Up = ⊤) (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0) :
    Module.finrank ℂ U0 + Module.finrank ℂ Up = n := by
  have hinf : U0 ⊓ Up = ⊥ := eq_bot_iff.mpr fun x ⟨hx0, hxp⟩ ↦
    (Submodule.mem_bot ℂ).mpr (inner_self_eq_zero.mp (horth x hx0 x hxp))
  have h := Submodule.finrank_sup_add_finrank_inf_eq U0 Up
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h; exact h.symm

private theorem orthonormalBasis_repr_symm_stdBasis {U : Submodule ℂ (Cn n)}
    (e : OrthonormalBasis (Fin m) ℂ U) (i : Fin m) :
    e.repr.symm (stdBasis m i) = e i :=
  e.repr.injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, stdBasis_eq_basisFun]; ext k
    simp [EuclideanSpace.basisFun_apply, eq_comm]

private theorem exists_combined_orthonormalBasis {m0 mp : ℕ} {U0 Up : Submodule ℂ (Cn n)}
    (hsup : U0 ⊔ Up = ⊤) (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0)
    (e0 : OrthonormalBasis (Fin m0) ℂ U0) (ep : OrthonormalBasis (Fin mp) ℂ Up) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (Cn n), ∀ f : Cn n → ℂ,
      ∑ k : Fin n, f (b k) = (∑ i : Fin m0, f (e0 i : Cn n)) + ∑ j : Fin mp, f (ep j : Cn n) := by
  have hmn : m0 + mp = n := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m0), ← e0.repr.toLinearEquiv.finrank_eq,
      ← finrank_euclideanSpace_fin (𝕜 := ℂ) (n := mp), ← ep.repr.toLinearEquiv.finrank_eq]
    exact finrank_add_eq_of_orthogonal_sup_top hsup horth
  let v : Fin m0 ⊕ Fin mp → Cn n := Sum.elim (fun i ↦ (e0 i : Cn n)) (fun j ↦ (ep j : Cn n))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; rintro (i | j) (i' | j')
    · simpa [v] using orthonormal_iff_ite.mp e0.orthonormal i i'
    · simpa [v] using horth _ (e0 i).2 _ (ep j').2
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      rw [← inner_conj_symm, horth _ (e0 i').2 _ (ep j).2, map_zero]
    · simpa [v] using orthonormal_iff_ite.mp ep.orthonormal j j'
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← hsup]; refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hval : x = ∑ i : Fin m0, ⟪(e0 i : Cn n), x⟫_ℂ • v (Sum.inl i) := by
        simpa [v, map_sum, map_smul] using congrArg U0.subtype (e0.sum_repr' ⟨x, hx⟩).symm
      rw [hval]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · have hval : x = ∑ j : Fin mp, ⟪(ep j : Cn n), x⟫_ℂ • v (Sum.inr j) := by
        simpa [v, map_sum, map_smul] using congrArg Up.subtype (ep.sum_repr' ⟨x, hx⟩).symm
      rw [hval]; exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let eIdx : Fin m0 ⊕ Fin mp ≃ Fin n := finSumFinEquiv.trans (finCongr hmn)
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) := (OrthonormalBasis.mk hv_orth hv_span).reindex eIdx
  refine ⟨b, fun f ↦ ?_⟩
  rw [Fintype.sum_equiv eIdx.symm (fun k ↦ f (b k)) (fun s ↦ f (v s)) fun k ↦ by
    simp [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk], Fintype.sum_sum_type]; rfl

/-- Trace splitting across an orthogonal direct sum decomposition `U0 ⊔ Up = ⊤` for an
endomorphism preserving both summands. -/
theorem trace_eq_trace_restrictEnd_add {m0 mp : ℕ} {U0 Up : Submodule ℂ (Cn n)}
    (hsup : U0 ⊔ Up = ⊤) (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0)
    (e0 : OrthonormalBasis (Fin m0) ℂ U0) (ep : OrthonormalBasis (Fin mp) ℂ Up)
    {T : Module.End ℂ (Cn n)} (hT0 : ∀ x ∈ U0, T x ∈ U0) (hTp : ∀ x ∈ Up, T x ∈ Up) :
    LinearMap.trace ℂ (Cn n) T =
      LinearMap.trace ℂ (Cn m0) (restrictEnd T U0 hT0 e0) +
        LinearMap.trace ℂ (Cn mp) (restrictEnd T Up hTp ep) := by
  obtain ⟨b, hb⟩ := exists_combined_orthonormalBasis hsup horth e0 ep
  rw [LinearMap.trace_eq_sum_inner T b, hb (fun x ↦ ⟪x, T x⟫_ℂ),
    LinearMap.trace_eq_sum_inner (restrictEnd T U0 hT0 e0) (stdBasis m0),
    LinearMap.trace_eq_sum_inner (restrictEnd T Up hTp ep) (stdBasis mp)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_conj_symm (e0 i : Cn n), ← inner_conj_symm (stdBasis m0 i), inner_restrictEnd,
        orthonormalBasis_repr_symm_stdBasis]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_conj_symm (ep i : Cn n), ← inner_conj_symm (stdBasis mp i), inner_restrictEnd,
        orthonormalBasis_repr_symm_stdBasis]

private theorem sum_inner_mul_adjoint (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (A : Module.End ℂ (Cn n)) (X Y : Cn n) :
    ∑ k : Fin n, starRingEnd ℂ ⟪A (b k), X⟫_ℂ * ⟪A (b k), Y⟫_ℂ =
      ⟪(A * LinearMap.adjoint A) X, Y⟫_ℂ := by
  rw [mul_apply_eq_comp, ← LinearMap.adjoint_inner_right,
    ← b.sum_inner_mul_inner (LinearMap.adjoint A X) (LinearMap.adjoint A Y)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, ← inner_conj_symm X]

private theorem sum_inner_adjoint_mul (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (A : Module.End ℂ (Cn n)) (X Y : Cn n) :
    ∑ k : Fin n, ⟪A X, b k⟫_ℂ * starRingEnd ℂ ⟪A Y, b k⟫_ℂ =
      ⟪(LinearMap.adjoint A * A) X, Y⟫_ℂ := by
  rw [mul_apply_eq_comp, LinearMap.adjoint_inner_left, ← b.sum_inner_mul_inner (A X) (A Y)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← inner_conj_symm (b k) (A Y)]

/-- Equation `\label{n}` (`main.tex:632-633`) in inner-product form. -/
theorem inner_momentOp_restrictAlgSpace_eq {m0 mp : ℕ} (μ : AlgSpace n)
    {U0 Up : Submodule ℂ (Cn n)} (hsup : U0 ⊔ Up = ⊤)
    (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0)
    (h00 : ∀ x ∈ U0, ∀ y ∈ U0, μ x y ∈ U0) (hpp : ∀ x ∈ Up, ∀ y ∈ Up, μ x y ∈ Up)
    (e0 : OrthonormalBasis (Fin m0) ℂ U0) (ep : OrthonormalBasis (Fin mp) ℂ Up)
    {X Y : Cn n} (hX : X ∈ Up) (hY : Y ∈ Up) :
    ⟪momentOp μ X, Y⟫_ℂ =
      ⟪momentOp (restrictAlgSpace μ Up hpp ep) (ep.repr ⟨X, hX⟩), ep.repr ⟨Y, hY⟩⟫_ℂ +
        2 * ∑ i : Fin m0,
          ⟪(⁅leftMulOp μ (e0 i : Cn n), LinearMap.adjoint (leftMulOp μ (e0 i : Cn n))⁆ +
              ⁅rightMulOp μ (e0 i : Cn n), LinearMap.adjoint (rightMulOp μ (e0 i : Cn n))⁆) X,
            Y⟫_ℂ := by
  obtain ⟨b, hb⟩ := exists_combined_orthonormalBasis hsup horth e0 ep
  let μn := restrictAlgSpace μ Up hpp ep
  rw [inner_momentOp_apply b μ X Y,
    inner_momentOp_apply (stdBasis mp) μn (ep.repr ⟨X, hX⟩) (ep.repr ⟨Y, hY⟩)]
  have hsum_adj (A : Module.End ℂ (Cn n)) (hA0 : ∀ l : Fin m0, A (e0 l : Cn n) ∈ U0) :
      ∑ j : Fin mp, starRingEnd ℂ ⟪A (ep j : Cn n), X⟫_ℂ * ⟪A (ep j : Cn n), Y⟫_ℂ =
        ⟪(A * LinearMap.adjoint A) X, Y⟫_ℂ := by
    rw [← sum_inner_mul_adjoint b A X Y, hb (fun v ↦ starRingEnd ℂ ⟪A v, X⟫_ℂ * ⟪A v, Y⟫_ℂ)]
    have hz : ∑ l : Fin m0, starRingEnd ℂ ⟪A (e0 l : Cn n), X⟫_ℂ * ⟪A (e0 l : Cn n), Y⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [horth _ (hA0 l) X hX, map_zero, zero_mul]
    rw [hz, zero_add]
  have hsum1 :
      ∑ p : Fin n, ∑ q : Fin n, starRingEnd ℂ ⟪μ (b p) (b q), X⟫_ℂ * ⟪μ (b p) (b q), Y⟫_ℂ =
        (∑ i : Fin mp, ∑ j : Fin mp,
            starRingEnd ℂ ⟪μn (stdBasis mp i) (stdBasis mp j), ep.repr ⟨X, hX⟩⟫_ℂ *
              ⟪μn (stdBasis mp i) (stdBasis mp j), ep.repr ⟨Y, hY⟩⟫_ℂ) +
          (∑ i : Fin m0, ⟪(leftMulOp μ (e0 i : Cn n) *
              LinearMap.adjoint (leftMulOp μ (e0 i : Cn n))) X, Y⟫_ℂ) +
          (∑ i : Fin m0, ⟪(rightMulOp μ (e0 i : Cn n) *
              LinearMap.adjoint (rightMulOp μ (e0 i : Cn n))) X, Y⟫_ℂ) := by
    rw [hb (fun u ↦ ∑ q, starRingEnd ℂ ⟪μ u (b q), X⟫_ℂ * ⟪μ u (b q), Y⟫_ℂ)]
    have hsp (u : Cn n) := hb (fun v ↦ starRingEnd ℂ ⟪μ u v, X⟫_ℂ * ⟪μ u v, Y⟫_ℂ)
    simp_rw [hsp, Finset.sum_add_distrib]
    have h00_z : ∑ i : Fin m0, ∑ j : Fin m0,
        starRingEnd ℂ ⟪μ (e0 i : Cn n) (e0 j : Cn n), X⟫_ℂ *
          ⟪μ (e0 i : Cn n) (e0 j : Cn n), Y⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [horth _ (h00 _ (e0 i).2 _ (e0 j).2) X hX, map_zero, zero_mul]
    have h0p_eq (i : Fin m0) :
        ∑ j : Fin mp, starRingEnd ℂ ⟪μ (e0 i : Cn n) (ep j : Cn n), X⟫_ℂ *
            ⟪μ (e0 i : Cn n) (ep j : Cn n), Y⟫_ℂ =
          ⟪(leftMulOp μ (e0 i : Cn n) *
              LinearMap.adjoint (leftMulOp μ (e0 i : Cn n))) X, Y⟫_ℂ := by
      simpa only [leftMulOp_apply] using
        hsum_adj (leftMulOp μ (e0 i : Cn n)) fun l ↦ by
          rw [leftMulOp_apply]; exact h00 _ (e0 i).2 _ (e0 l).2
    have hp0_eq : ∑ j : Fin mp, ∑ i : Fin m0,
        starRingEnd ℂ ⟪μ (ep j : Cn n) (e0 i : Cn n), X⟫_ℂ *
          ⟪μ (ep j : Cn n) (e0 i : Cn n), Y⟫_ℂ =
        ∑ i : Fin m0, ⟪(rightMulOp μ (e0 i : Cn n) *
            LinearMap.adjoint (rightMulOp μ (e0 i : Cn n))) X, Y⟫_ℂ := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
        simpa only [rightMulOp_apply] using
          hsum_adj (rightMulOp μ (e0 i : Cn n)) fun l ↦ by
            rw [rightMulOp_apply]; exact h00 _ (e0 l).2 _ (e0 i).2
    have hpp_eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin mp))) rfl fun i _ ↦
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin mp))) rfl fun j _ ↦ show
        starRingEnd ℂ ⟪μ (ep i : Cn n) (ep j : Cn n), X⟫_ℂ *
            ⟪μ (ep i : Cn n) (ep j : Cn n), Y⟫_ℂ =
          starRingEnd ℂ ⟪μn (stdBasis mp i) (stdBasis mp j), ep.repr ⟨X, hX⟩⟫_ℂ *
            ⟪μn (stdBasis mp i) (stdBasis mp j), ep.repr ⟨Y, hY⟩⟫_ℂ by
        simp only [μn, restrictAlgSpace_apply, orthonormalBasis_repr_symm_stdBasis,
          ep.repr.inner_map_map]; rfl
    rw [h00_z, zero_add, hpp_eq, hp0_eq, Finset.sum_congr rfl fun i _ ↦ h0p_eq i]; ring
  have hsum_lr (F : Cn n → Module.End ℂ (Cn n)) (Fn : Cn mp → Cn mp → Cn mp)
      (hF' : ∀ i : Fin mp, ∀ u : Cn n, (hu : u ∈ Up) →
        ∃ hFu : F (ep i : Cn n) u ∈ Up,
          ep.repr ⟨F (ep i : Cn n) u, hFu⟩ = Fn (stdBasis mp i) (ep.repr ⟨u, hu⟩)) :
      ∑ p : Fin n, ∑ q : Fin n, ⟪F (b p) X, b q⟫_ℂ * starRingEnd ℂ ⟪F (b p) Y, b q⟫_ℂ =
        (∑ i : Fin mp, ∑ j : Fin mp,
            ⟪Fn (stdBasis mp i) (ep.repr ⟨X, hX⟩), stdBasis mp j⟫_ℂ *
              starRingEnd ℂ ⟪Fn (stdBasis mp i) (ep.repr ⟨Y, hY⟩), stdBasis mp j⟫_ℂ) +
          ∑ i : Fin m0, ⟪(LinearMap.adjoint (F (e0 i : Cn n)) * F (e0 i : Cn n)) X, Y⟫_ℂ := by
    rw [hb (fun u ↦ ∑ q, ⟪F u X, b q⟫_ℂ * starRingEnd ℂ ⟪F u Y, b q⟫_ℂ), add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ sum_inner_adjoint_mul b (F (e0 i : Cn n)) X Y)
    obtain ⟨hFX, hFXe⟩ := hF' i X hX; obtain ⟨hFY, hFYe⟩ := hF' i Y hY
    rw [hb (fun w ↦ ⟪F (ep i : Cn n) X, w⟫_ℂ * starRingEnd ℂ ⟪F (ep i : Cn n) Y, w⟫_ℂ),
      Finset.sum_eq_zero fun l _ ↦ by
        rw [← inner_conj_symm (F (ep i : Cn n) X), horth _ (e0 l).2 _ hFX, map_zero, zero_mul],
      zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← hFXe, ← hFYe, ← ep.repr.symm.inner_map_map, ← ep.repr.symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
        orthonormalBasis_repr_symm_stdBasis]; rfl
  have hsum2 := hsum_lr (leftMulOp μ) (fun a b ↦ μn a b) fun i u hu ↦
    ⟨by rw [leftMulOp_apply]; exact hpp _ (ep i).2 _ hu, by
      simp only [μn, restrictAlgSpace_apply, orthonormalBasis_repr_symm_stdBasis,
        LinearIsometryEquiv.symm_apply_apply, leftMulOp_apply]⟩
  have hsum3 := hsum_lr (rightMulOp μ) (fun a b ↦ μn b a) fun i u hu ↦
    ⟨by rw [rightMulOp_apply]; exact hpp _ hu _ (ep i).2, by
      simp only [μn, restrictAlgSpace_apply, orthonormalBasis_repr_symm_stdBasis,
        LinearIsometryEquiv.symm_apply_apply, rightMulOp_apply]⟩
  simp only [leftMulOp_apply, rightMulOp_apply] at hsum2 hsum3
  rw [hsum1, hsum2, hsum3]
  simp only [LieRing.of_associative_ring_bracket, LinearMap.add_apply, LinearMap.sub_apply,
    inner_add_left, inner_sub_left, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Operator form of Equation `\label{n}` (`main.tex:632-633`) on `Cn mp`. -/
theorem momentOp_restrictAlgSpace_eq {m0 mp : ℕ} (μ : AlgSpace n)
    {U0 Up : Submodule ℂ (Cn n)} (hsup : U0 ⊔ Up = ⊤)
    (horth : ∀ x ∈ U0, ∀ y ∈ Up, ⟪x, y⟫_ℂ = 0)
    (h00 : ∀ x ∈ U0, ∀ y ∈ U0, μ x y ∈ U0) (h0p : ∀ x ∈ U0, ∀ y ∈ Up, μ x y ∈ Up)
    (hp0 : ∀ x ∈ Up, ∀ y ∈ U0, μ x y ∈ Up) (hpp : ∀ x ∈ Up, ∀ y ∈ Up, μ x y ∈ Up)
    (hM : ∀ x ∈ Up, momentOp μ x ∈ Up)
    (e0 : OrthonormalBasis (Fin m0) ℂ U0) (ep : OrthonormalBasis (Fin mp) ℂ Up) :
    let T_raw : Module.End ℂ (Cn n) :=
      ∑ i : Fin m0,
        (⁅leftMulOp μ (e0 i : Cn n), LinearMap.adjoint (leftMulOp μ (e0 i : Cn n))⁆ +
          ⁅rightMulOp μ (e0 i : Cn n), LinearMap.adjoint (rightMulOp μ (e0 i : Cn n))⁆)
    have hT : ∀ x ∈ Up, T_raw x ∈ Up := by
      intro x hx; rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hL := (adjoint_maps_of_maps_orthogonal_compl hsup horth (leftMulOp μ (e0 i : Cn n))
        (fun u hu ↦ by rw [leftMulOp_apply]; exact h00 _ (e0 i).2 u hu)
        (fun u hu ↦ by rw [leftMulOp_apply]; exact h0p _ (e0 i).2 u hu)).2
      have hR := (adjoint_maps_of_maps_orthogonal_compl hsup horth (rightMulOp μ (e0 i : Cn n))
        (fun u hu ↦ by rw [rightMulOp_apply]; exact h00 u hu _ (e0 i).2)
        (fun u hu ↦ by rw [rightMulOp_apply]; exact hp0 u hu _ (e0 i).2)).2
      exact add_mem
        (sub_mem (by rw [mul_apply_eq_comp, leftMulOp_apply]; exact h0p _ (e0 i).2 _ (hL x hx))
          (by rw [mul_apply_eq_comp, leftMulOp_apply]; exact hL _ (h0p _ (e0 i).2 x hx)))
        (sub_mem (by rw [mul_apply_eq_comp, rightMulOp_apply]; exact hp0 _ (hR x hx) _ (e0 i).2)
          (by rw [mul_apply_eq_comp, rightMulOp_apply]; exact hR _ (hp0 x hx _ (e0 i).2)))
    restrictEnd (momentOp μ) Up hM ep =
      momentOp (restrictAlgSpace μ Up hpp ep) + (2 : ℂ) • restrictEnd T_raw Up hT ep := by
  intro T_raw hT
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [inner_restrictEnd, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_smul_left, Complex.conj_ofNat, inner_restrictEnd]
  simpa only [Subtype.coe_eta, LinearIsometryEquiv.apply_symm_apply, T_raw, LinearMap.sum_apply,
    sum_inner] using inner_momentOp_restrictAlgSpace_eq μ hsup horth h00 hpp e0 ep
      (ep.repr.symm x).2 (ep.repr.symm y).2

end SubspaceRestriction

end

end Papers.arxiv_2301_13203

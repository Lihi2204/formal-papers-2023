module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.Defs
public import Papers.arxiv_2310_12966.FlatConnection
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Commutator Ideal Abelianity and Even Dimensionality on Flat Lie Algebras

This module proves Milnor's theorem (1976, Theorem 2.1) that the commutator ideal `[L, L]` of any
finite-dimensional flat Lie algebra `(L, g)` is abelian (`flat_comm_abelian`), together with the
skew-adjoint linear algebra lemmas (`even_finrank_of_skewAdjoint_injective`,
`exists_linearComb_injective_of_commuting_skewAdjoint`) establishing that `[L, L]` has even
dimension (`arXiv:2310.12966v2`, Section 2.1, Theorem 2.1 `thm:milnor`).

## Main declarations

* `Papers.arxiv_2310_12966.even_finrank_of_skewAdjoint_injective`.
* `Papers.arxiv_2310_12966.exists_linearComb_injective_of_commuting_skewAdjoint`.
* `Papers.arxiv_2310_12966.flat_comm_abelian`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.1 (`thm:milnor`).
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Skew-Adjoint Endomorphism Helpers -/

section SkewAdjointHelpers

lemma even_finrank_of_skewAdjoint_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (hskew : ∀ x y : E, @inner ℝ E _ (A x) y = -@inner ℝ E _ x (A y))
    (hinj : Function.Injective A) :
    Even (Module.finrank ℝ E) := by
  induction hn : Module.finrank ℝ E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    rcases n with _ | k
    · exact Even.zero
    · let T : E →ₗ[ℝ] E := -(A ∘ₗ A)
      have hTsym : T.IsSymmetric := fun x y ↦ by
        change @inner ℝ E _ (-(A (A x))) y = @inner ℝ E _ x (-(A (A y)))
        rw [inner_neg_left, inner_neg_right, hskew (A x) y, neg_neg, hskew x (A y)]
      let b := hTsym.eigenvectorBasis hn
      let i0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      let v : E := b i0
      let μ : ℝ := hTsym.eigenvalues hn i0
      have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i0
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [v, h0] at hv_norm
      have hv_inner : @inner ℝ E _ v v = 1 := by
        rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
      have hTv : T v = μ • v := hTsym.apply_eigenvectorBasis hn i0
      have hAAv : A (A v) = (-μ) • v := by
        have h1 : -(A (A v)) = μ • v := hTv
        calc A (A v) = -(-(A (A v))) := (neg_neg _).symm
          _ = -(μ • v) := by rw [h1]
          _ = (-μ) • v := (neg_smul μ v).symm
      have hAv_ne : A v ≠ 0 := fun h0 ↦ hv_ne (hinj (h0.trans (map_zero A).symm))
      have hμ_eq : μ = @inner ℝ E _ (A v) (A v) := by
        calc μ = μ * @inner ℝ E _ v v := by rw [hv_inner, mul_one]
          _ = @inner ℝ E _ (μ • v) v := (real_inner_smul_left v v μ).symm
          _ = @inner ℝ E _ (T v) v := by rw [hTv]
          _ = -@inner ℝ E _ (A (A v)) v := by
              simp only [T, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left]
          _ = @inner ℝ E _ (A v) (A v) := by rw [hskew (A v) v, neg_neg]
      have hμ_pos : 0 < μ := hμ_eq ▸ real_inner_self_pos.mpr hAv_ne
      let s : ℝ := Real.sqrt μ
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ_pos
      have hs_sq : s ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ_pos)
      let w : E := s⁻¹ • A v
      have hvw : @inner ℝ E _ v w = 0 := by
        have hvAv : @inner ℝ E _ v (A v) = 0 := by
          have h0 := hskew v v
          linarith [real_inner_comm (A v) v]
        simp [w, inner_smul_right, hvAv]
      have hww : @inner ℝ E _ w w = 1 := by
        simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← hμ_eq]
        calc s⁻¹ * (s⁻¹ * μ) = (s ^ 2)⁻¹ * μ := by ring
          _ = μ⁻¹ * μ := by rw [hs_sq]
          _ = 1 := inv_mul_cancel₀ hμ_pos.ne'
      have hAv_eq : A v = s • w := by
        simp only [w, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      have hAw_eq : A w = (-s) • v := by
        simp only [w, map_smul, hAAv, smul_smul]
        congr 1
        calc s⁻¹ * -μ = -(s⁻¹ * s ^ 2) := by rw [← hs_sq]; ring
          _ = -s := by field_simp [hs_pos.ne']
      let P : Submodule ℝ E := Submodule.span ℝ ({v, w} : Set E)
      have hP_dim : Module.finrank ℝ P = 2 := by
        let f : (Fin 2 → ℝ) →ₗ[ℝ] E :=
          { toFun := fun c ↦ c 0 • v + c 1 • w
            map_add' := fun c d ↦ by simp [add_smul]; abel
            map_smul' := fun r c ↦ by simp [mul_smul, smul_add] }
        have hf_inj : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro c hc
          rw [LinearMap.mem_ker] at hc
          have h0 : @inner ℝ E _ (c 0 • v + c 1 • w) v = 0 := by
            change @inner ℝ E _ (f c) v = 0; rw [hc, inner_zero_left]
          have h1 : @inner ℝ E _ (c 0 • v + c 1 • w) w = 0 := by
            change @inner ℝ E _ (f c) w = 0; rw [hc, inner_zero_left]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_inner] at h0
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvw, hww] at h1
          rw [real_inner_comm, hvw] at h0
          have hc0 : c 0 = 0 := by linarith
          have hc1 : c 1 = 0 := by linarith
          ext j; fin_cases j <;> simp [hc0, hc1]
        have hf_range : LinearMap.range f = P := by
          ext x
          simp only [P, f, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk,
            Submodule.mem_span_pair]
          exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, hc⟩, fun ⟨a, b, hab⟩ ↦ ⟨![a, b], by simpa using hab⟩⟩
        have eP : (Fin 2 → ℝ) ≃ₗ[ℝ] P :=
          (LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hf_range)
        simpa using eP.finrank_eq.symm
      have hAP : ∀ x ∈ P, A x ∈ P := by
        intro x hx
        rw [Submodule.mem_span_pair] at hx ⊢
        rcases hx with ⟨a, b, rfl⟩
        refine ⟨b * -s, a * s, ?_⟩
        simp only [map_add, map_smul, hAv_eq, hAw_eq, smul_smul]
        abel
      have hAP_orth : ∀ y ∈ Pᗮ, A y ∈ Pᗮ := by
        intro y hy
        rw [Submodule.mem_orthogonal] at hy ⊢
        intro x hx
        have h := hskew x y
        have h0 : @inner ℝ E _ (A x) y = 0 := hy (A x) (hAP x hx)
        linarith
      let A' : Pᗮ →ₗ[ℝ] Pᗮ := A.restrict hAP_orth
      have hA'_skew : ∀ x y : Pᗮ, @inner ℝ Pᗮ _ (A' x) y = -@inner ℝ Pᗮ _ x (A' y) :=
        fun x y ↦ hskew x.1 y.1
      have hA'_inj : Function.Injective A' :=
        fun x y h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
      have hdim_sum := Submodule.finrank_add_finrank_orthogonal P
      rw [hP_dim, hn] at hdim_sum
      have hlt : Module.finrank ℝ Pᗮ < k + 1 := by omega
      obtain ⟨m, hm⟩ := ih (Module.finrank ℝ Pᗮ) hlt A' hA'_skew hA'_inj rfl
      refine ⟨m + 1, ?_⟩
      omega

lemma exists_linearComb_injective_of_commuting_skewAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℕ) (A : Fin r → E →ₗ[ℝ] E)
    (hskew : ∀ i x y, @inner ℝ E _ (A i x) y = -@inner ℝ E _ x (A i y))
    (hcomm : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i)
    (hker : ∀ v : E, (∀ i, A i v = 0) → v = 0) :
    ∃ c : Fin r → ℝ, Function.Injective (∑ i : Fin r, c i • A i : E →ₗ[ℝ] E) := by
  induction r generalizing E with
  | zero =>
    refine ⟨Fin.elim0, fun x y _ ↦ ?_⟩
    have hx : x = 0 := hker x (fun i ↦ Fin.elim0 i)
    have hy : y = 0 := hker y (fun i ↦ Fin.elim0 i)
    exact hx.trans hy.symm
  | succ r ih =>
    let K : Submodule ℝ E := ⨅ i : Fin r, LinearMap.ker (A i.castSucc)
    have hK_inv : ∀ (j : Fin (r + 1)) (u : E), u ∈ K → A j u ∈ K := by
      intro j u hu
      simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hu ⊢
      intro i
      have h1 := congrArg (fun f : E →ₗ[ℝ] E ↦ f u) (hcomm i.castSucc j)
      simp only [LinearMap.comp_apply, hu i, map_zero] at h1
      exact h1
    have hKorth_inv : ∀ (j : Fin (r + 1)) (w : E), w ∈ Kᗮ → A j w ∈ Kᗮ := by
      intro j w hw
      rw [Submodule.mem_orthogonal] at hw ⊢
      intro u hu
      have h := hskew j u w
      have h0 : @inner ℝ E _ (A j u) w = 0 := hw (A j u) (hK_inv j u hu)
      linarith
    let A_W : Fin r → Kᗮ →ₗ[ℝ] Kᗮ := fun i ↦ (A i.castSucc).restrict (hKorth_inv i.castSucc)
    have hW_ker : ∀ w : Kᗮ, (∀ i : Fin r, A_W i w = 0) → w = 0 := by
      intro w hw
      have hwK : (w : E) ∈ K := by
        simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
        exact fun i ↦ congrArg Subtype.val (hw i)
      have hmem : (w : E) ∈ K ⊓ Kᗮ := ⟨hwK, w.2⟩
      rw [Submodule.inf_orthogonal_eq_bot K, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    obtain ⟨c', hc'⟩ := ih A_W
      (fun i x y ↦ hskew i.castSucc x.1 y.1)
      (fun i j ↦ LinearMap.ext fun x ↦ Subtype.ext
        (congrArg (fun f : E →ₗ[ℝ] E ↦ f x.1) (hcomm i.castSucc j.castSucc)))
      hW_ker
    let B : E →ₗ[ℝ] E := ∑ i : Fin r, c' i • A i.castSucc
    have hBK : ∀ u ∈ K, B u = 0 := by
      intro u hu
      simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hu
      simp [B, hu]
    let B_W : Kᗮ →ₗ[ℝ] Kᗮ := ∑ i : Fin r, c' i • A_W i
    have hBW_val : ∀ w : Kᗮ, (B_W w : E) = B w.1 := fun w ↦ by simp [B_W, B, A_W]
    let Ar_W : Kᗮ →ₗ[ℝ] Kᗮ := (A (Fin.last r)).restrict (hKorth_inv (Fin.last r))
    let eB : Kᗮ ≃ₗ[ℝ] Kᗮ := LinearEquiv.ofInjectiveEndo B_W (by simpa [B_W] using hc')
    let T : Module.End ℝ Kᗮ := eB.symm.toLinearMap ∘ₗ Ar_W
    have hfin_eig : Set.Finite {μ : ℝ | Module.End.HasEigenvalue T μ} :=
      Module.End.finite_hasEigenvalue T
    have hfin_t : Set.Finite {t : ℝ | t ≠ 0 ∧ Module.End.HasEigenvalue T (-t⁻¹)} := by
      refine Set.Finite.of_finite_image (f := fun t : ℝ ↦ -t⁻¹) (hfin_eig.subset ?_) ?_
      · rintro _ ⟨t, ⟨_, ht⟩, rfl⟩; exact ht
      · intro t₁ _ t₂ _ h; exact inv_inj.mp (neg_inj.mp h)
    have hinf_nz : Set.Infinite {t : ℝ | t ≠ 0} := by
      have heq : ({t : ℝ | t ≠ 0} : Set ℝ) = Set.univ \ ({0} : Set ℝ) := by ext t; simp
      rw [heq]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
    obtain ⟨t, ht_nz, ht_not_eig⟩ := (hinf_nz.sdiff hfin_t).nonempty
    have ht_not_eig' : ¬ Module.End.HasEigenvalue T (-t⁻¹) := fun h ↦ ht_not_eig ⟨ht_nz, h⟩
    have hBW_t_inj : Function.Injective (B_W + t • Ar_W) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] at hw
      by_contra hw_ne
      apply ht_not_eig'
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw_ne⟩
      have h1 : B_W w = (-t) • Ar_W w := by rw [eq_neg_of_add_eq_zero_left hw, neg_smul]
      have h3 : w = (-t) • T w := by
        have h2 := congrArg eB.symm h1
        rw [map_smul] at h2
        exact (eB.symm_apply_apply w).symm.trans h2
      rw [Module.End.mem_genEigenspace_one]
      calc T w = (1 : ℝ) • T w := (one_smul ℝ _).symm
        _ = ((-t⁻¹) * (-t)) • T w := by
            congr 1; rw [neg_mul_neg, inv_mul_cancel₀ ht_nz]
        _ = (-t⁻¹) • ((-t) • T w) := mul_smul (-t⁻¹) (-t) (T w)
        _ = (-t⁻¹) • w := by rw [← h3]
    let c'' : Fin (r + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) c' t
    refine ⟨c'', ?_⟩
    have hsum_eq : (∑ i : Fin (r + 1), c'' i • A i) = B + t • A (Fin.last r) := by
      rw [Fin.sum_univ_castSucc]; simp [c'', B]
    rw [hsum_eq, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
    have hu_mem : (B + t • A (Fin.last r)) u ∈ K := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hBK u hu, zero_add]
      exact K.smul_mem t (hK_inv (Fin.last r) u hu)
    have hw_mem : (B + t • A (Fin.last r)) w ∈ Kᗮ := by
      have hw_eq : (B + t • A (Fin.last r)) w = ((B_W + t • Ar_W) ⟨w, hw⟩ : E) := by
        simp [hBW_val, Ar_W]
      rw [hw_eq]
      exact ((B_W + t • Ar_W) ⟨w, hw⟩).2
    rw [map_add] at hx
    have hu0_eq : (B + t • A (Fin.last r)) u = 0 := by
      have hmem : (B + t • A (Fin.last r)) u ∈ K ⊓ Kᗮ := by
        refine ⟨hu_mem, ?_⟩
        have heq : (B + t • A (Fin.last r)) u = -((B + t • A (Fin.last r)) w) :=
          eq_neg_of_add_eq_zero_left hx
        rw [heq]
        exact Kᗮ.neg_mem hw_mem
      exact (Submodule.eq_bot_iff (K ⊓ Kᗮ)).mp (Submodule.inf_orthogonal_eq_bot K) _ hmem
    have hw0_eq : (B + t • A (Fin.last r)) w = 0 := by
      rw [hu0_eq, zero_add] at hx; exact hx
    have hu_zero : u = 0 := by
      apply hker u
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, hBK u hu, zero_add,
          smul_eq_zero] at hu0_eq
        exact hu0_eq.resolve_left ht_nz
      · simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu j
    have hw_zero : w = 0 := by
      have h1 : ((B_W + t • Ar_W) ⟨w, hw⟩ : E) = 0 := by
        simpa [hBW_val, Ar_W] using hw0_eq
      exact congrArg Subtype.val (hBW_t_inj ((Subtype.ext h1).trans (map_zero _).symm))
    rw [hu_zero, hw_zero, add_zero]

end SkewAdjointHelpers

/-! ### 2. Milnor's Theorem: `[L, L]` is Abelian -/

section MilnorCommAbelian

/-- Negative Killing form `-tr(ad_x ∘ ad_x)` is nonnegative and anisotropic when `ker(∇) = 0`. -/
private lemma killing_posDef_of_ker_nabla_eq_bot
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g)
    (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x) (hg : g.Nondegenerate)
    (hcurv : ∀ x y z : L,
      leviCivitaConn g hg ⁅x, y⁆ z -
        (leviCivitaConn g hg x (leviCivitaConn g hg y z) -
          leviCivitaConn g hg y (leviCivitaConn g hg x z)) = 0)
    (hinj : ∀ u : L, (∀ x : L, leviCivitaConn g hg u x = 0) → u = 0) :
    (∀ x : L, 0 ≤ -LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x ∘ₗ LieAlgebra.ad ℝ L x)) ∧
    (∀ x : L, -LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x ∘ₗ LieAlgebra.ad ℝ L x) = 0 → x = 0) := by
  classical
  obtain ⟨n0, b0, hb0⟩ := exists_orthonormal_basis_of_isSymm_of_posDef hs hp
  let nab : L →ₗ[ℝ] (L →ₗ[ℝ] L) := leviCivitaConn g hg
  have hnab_hom : ∀ x y : L, nab ⁅x, y⁆ = nab x ∘ₗ nab y - nab y ∘ₗ nab x := by
    intro x y; ext z; exact sub_eq_zero.mp (hcurv x y z)
  let adL : L →ₗ[ℝ] (L →ₗ[ℝ] L) :=
    { toFun := fun x ↦ LieAlgebra.ad ℝ L x
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ add_lie x y z
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦ smul_lie r x z }
  let soSub : Submodule ℝ (L →ₗ[ℝ] L) :=
    { carrier := {A : L →ₗ[ℝ] L | ∀ u v : L, g (A u) v = -g u (A v)}
      add_mem' := fun {A B} hA hB u v ↦ by
        simp only [LinearMap.add_apply, map_add, hA u v, hB u v]; ring
      zero_mem' := fun u v ↦ by simp
      smul_mem' := fun r {A} hA u v ↦ by
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hA u v]; ring }
  have hnab_so : ∀ x : L, nab x ∈ soSub := fun x u v ↦ by
    rw [leviCivitaConn_skew hg x u v, hs.eq u (nab x v)]
  have hQ_diag : ∀ A ∈ soSub, -LinearMap.trace ℝ L (A ∘ₗ A) =
      ∑ p : Fin n0, g (A (b0 p)) (A (b0 p)) := by
    intro A hA
    have hrepr : ∀ (v : L) (q : Fin n0), b0.repr v q = g v (b0 q) := by
      intro v q
      conv_rhs => rw [← b0.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb0,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [LinearMap.trace_eq_matrix_trace ℝ b0, Matrix.trace, Matrix.diag,
      LinearMap.toMatrix_apply, LinearMap.comp_apply, hrepr]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hA (A (b0 p)) (b0 p), hs.eq (A (b0 p)) (A (b0 p))]
    ring
  let coreSo : InnerProductSpace.Core ℝ soSub :=
    { inner := fun A B ↦ -LinearMap.trace ℝ L (A.1 ∘ₗ B.1)
      conj_inner_symm := fun A B ↦ by
        simp only [RCLike.conj_to_real]
        change -LinearMap.trace ℝ L (B.1 * A.1) = -LinearMap.trace ℝ L (A.1 * B.1)
        rw [LinearMap.trace_mul_comm]
      re_inner_nonneg := fun A ↦ by
        simp only [RCLike.re_to_real, hQ_diag A.1 A.2]
        refine Finset.sum_nonneg fun p _ ↦ ?_
        by_cases h0 : A.1 (b0 p) = 0
        · simp [h0]
        · exact le_of_lt (hp _ h0)
      definite := fun A hQ0 ↦ by
        rw [hQ_diag A.1 A.2] at hQ0
        have hnonneg : ∀ p ∈ (Finset.univ : Finset (Fin n0)),
            0 ≤ g (A.1 (b0 p)) (A.1 (b0 p)) := fun p _ ↦
          if h0 : A.1 (b0 p) = 0 then by simp [h0] else le_of_lt (hp _ h0)
        have h0 : ∀ p : Fin n0, A.1 (b0 p) = 0 := by
          intro p
          have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hQ0 p (Finset.mem_univ p)
          by_contra hne
          exact (hp _ hne).ne' hp0
        exact Subtype.ext (b0.ext h0)
      add_left := fun A B C ↦ by
        simp only [Submodule.coe_add, LinearMap.add_comp, map_add]; ring
      smul_left := fun A B r ↦ by
        simp only [Submodule.coe_smul, LinearMap.smul_comp, map_smul, smul_eq_mul,
          RCLike.conj_to_real]; ring }
  let instNSo : NormedAddCommGroup soSub := coreSo.toNormedAddCommGroup
  let instISo : InnerProductSpace ℝ soSub := InnerProductSpace.ofCore coreSo.toCore
  let hSub : Submodule ℝ soSub :=
    { carrier := {A : soSub | ∃ x : L, nab x = A.1}
      add_mem' := fun {A B} hA hB ↦ by
        rcases hA with ⟨x, hx⟩; rcases hB with ⟨y, hy⟩
        exact ⟨x + y, by simp [hx, hy]⟩
      zero_mem' := ⟨0, map_zero nab⟩
      smul_mem' := fun r {A} hA ↦ by
        rcases hA with ⟨x, hx⟩
        exact ⟨r • x, by simp [hx]⟩ }
  let nabMap : L →ₗ[ℝ] hSub :=
    { toFun := fun x ↦ ⟨⟨nab x, hnab_so x⟩, ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add nab x y))
      map_smul' := fun r x ↦ Subtype.ext (Subtype.ext (map_smul nab r x)) }
  let nabEquiv : L ≃ₗ[ℝ] hSub :=
    LinearEquiv.ofBijective nabMap
      ⟨fun x y h ↦ sub_eq_zero.mp (hinj (x - y) fun z ↦ by
          rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
          exact congrArg (fun u : hSub ↦ u.1.1 z) h),
       fun ⟨A, x, hx⟩ ↦ ⟨x, Subtype.ext (Subtype.ext hx)⟩⟩
  let D_op : L → hSub →ₗ[ℝ] hSub := fun x ↦
    { toFun := fun A ↦ ⟨⟨nab x ∘ₗ A.1.1 - A.1.1 ∘ₗ nab x, fun u v ↦ by
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
            hnab_so x _ _, A.1.2 _ _]; ring⟩,
        by
          obtain ⟨y, hy⟩ := A.2
          exact ⟨⁅x, y⁆, by rw [hnab_hom, hy]⟩⟩
      map_add' := fun A B ↦ Subtype.ext (Subtype.ext (by ext u; simp; abel))
      map_smul' := fun r A ↦ Subtype.ext (Subtype.ext (by ext u; simp; module)) }
  have hnab_conj : ∀ x : L,
      adL x = nabEquiv.symm.toLinearMap ∘ₗ D_op x ∘ₗ nabEquiv.toLinearMap := by
    intro x; ext y
    apply nabEquiv.injective
    apply Subtype.ext; apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      nabEquiv, nabMap, D_op, LinearMap.coe_mk, AddHom.coe_mk, adL, LieAlgebra.ad_apply]
    exact hnab_hom x y
  let bh := stdOrthonormalBasis (𝕜 := ℝ) (E := hSub)
  have hB_diag : ∀ x : L, -LinearMap.trace ℝ L (adL x ∘ₗ adL x) =
      ∑ p, @inner ℝ hSub _ (D_op x (bh p)) (D_op x (bh p)) := by
    intro x
    have hD_skew : ∀ A B : hSub, @inner ℝ hSub _ (D_op x A) B = -@inner ℝ hSub _ A (D_op x B) := by
      intro A B
      change -LinearMap.trace ℝ L ((nab x ∘ₗ A.1.1 - A.1.1 ∘ₗ nab x) ∘ₗ B.1.1) =
        -(-LinearMap.trace ℝ L (A.1.1 ∘ₗ (nab x ∘ₗ B.1.1 - B.1.1 ∘ₗ nab x)))
      simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub]
      have t1 : LinearMap.trace ℝ L ((nab x ∘ₗ A.1.1) ∘ₗ B.1.1) =
          LinearMap.trace ℝ L (A.1.1 ∘ₗ (B.1.1 ∘ₗ nab x)) := by
        change LinearMap.trace ℝ L ((nab x * A.1.1) * B.1.1) =
          LinearMap.trace ℝ L (A.1.1 * (B.1.1 * nab x))
        rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
      have t2 : LinearMap.trace ℝ L ((A.1.1 ∘ₗ nab x) ∘ₗ B.1.1) =
          LinearMap.trace ℝ L (A.1.1 ∘ₗ (nab x ∘ₗ B.1.1)) := by
        rw [LinearMap.comp_assoc]
      rw [t1, t2]; ring
    have hconj_tr : LinearMap.trace ℝ L (adL x ∘ₗ adL x) =
        LinearMap.trace ℝ hSub (D_op x ∘ₗ D_op x) := by
      let bL : Module.Basis (Fin (Module.finrank ℝ hSub)) ℝ L := bh.toBasis.map nabEquiv.symm
      rw [LinearMap.trace_eq_matrix_trace ℝ bL, LinearMap.trace_eq_matrix_trace ℝ bh.toBasis]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, bL, Module.Basis.map_apply,
        Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hnab_conj x,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hconj_tr, LinearMap.trace_eq_matrix_trace ℝ bh.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (hD_skew (bh p) (D_op x (bh p))).symm
  refine ⟨fun x ↦ ?_, fun x hB0 ↦ ?_⟩
  · change 0 ≤ -LinearMap.trace ℝ L (adL x ∘ₗ adL x)
    rw [hB_diag x]
    exact Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
  · change -LinearMap.trace ℝ L (adL x ∘ₗ adL x) = 0 at hB0
    rw [hB_diag x] at hB0
    have h0 : ∀ p ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ hSub))),
        @inner ℝ hSub _ (D_op x (bh p)) (D_op x (bh p)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ real_inner_self_nonneg)).mp hB0
    have hcomm_nab : ∀ y : L, ⁅x, y⁆ = 0 := by
      intro y; apply hinj; intro z
      have hA : nabEquiv y = ∑ p, @inner ℝ hSub _ (nabEquiv y) (bh p) • bh p := by
        conv_lhs => rw [← bh.sum_repr (nabEquiv y)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [bh.repr_apply_apply, real_inner_comm]
      have hcomm_p : ∀ p, nab x ∘ₗ (bh p).1.1 - (bh p).1.1 ∘ₗ nab x = 0 := by
        intro p
        have hp_eq := inner_self_eq_zero.mp (h0 p (Finset.mem_univ p))
        exact congrArg (fun A : hSub ↦ A.1.1) hp_eq
      have hny : nab y = ∑ p, @inner ℝ hSub _ (nabEquiv y) (bh p) • (bh p).1.1 := by
        have h1 : nab y = (( ∑ p, @inner ℝ hSub _ (nabEquiv y) (bh p) • bh p : hSub).1.1) :=
          congrArg (fun A : hSub ↦ A.1.1) hA
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
      change (nab ⁅x, y⁆) z = 0
      rw [hnab_hom, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hny]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpz : nab x ((bh p).1.1 z) - (bh p).1.1 (nab x z) = 0 :=
        congrArg (fun f : L →ₗ[ℝ] L ↦ f z) (hcomm_p p)
      rw [← smul_sub, hpz, smul_zero]
    have hH := mean_curvature_sum_eq_zero hflat hs hp hg b0 hb0
    have hnorm_x : ∑ p : Fin n0, g (nab x (b0 p)) (nab x (b0 p)) = 0 := by
      have hcurv_sum : ∑ p : Fin n0,
          g (nab ⁅x, b0 p⁆ (b0 p) -
            (nab x (nab (b0 p) (b0 p)) - nab (b0 p) (nab x (b0 p)))) x = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [hcurv x (b0 p) (b0 p), map_zero, LinearMap.zero_apply]
      have h1 : ∑ p : Fin n0, g (nab ⁅x, b0 p⁆ (b0 p)) x = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [hcomm_nab (b0 p), map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      have h2 : ∑ p : Fin n0, g (nab x (nab (b0 p) (b0 p))) x = 0 := by
        have hsum : ∑ p : Fin n0, nab x (nab (b0 p) (b0 p)) = 0 := by
          rw [← map_sum, hH, map_zero]
        have hsum' : g (∑ p : Fin n0, nab x (nab (b0 p) (b0 p))) x = 0 := by
          rw [hsum, map_zero, LinearMap.zero_apply]
        simpa only [map_sum, LinearMap.sum_apply] using hsum'
      have h3 : ∑ p : Fin n0, g (nab (b0 p) (nab x (b0 p))) x =
          -∑ p : Fin n0, g (nab (b0 p) x) (nab (b0 p) x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hcomm_xb : nab x (b0 p) = nab (b0 p) x := by
          have ht := leviCivitaConn_torsionFree hg x (b0 p)
          rw [hcomm_nab (b0 p)] at ht; exact sub_eq_zero.mp ht
        rw [hcomm_xb, leviCivitaConn_skew hg (b0 p) (nab (b0 p) x) x,
          hs.eq (nab (b0 p) x) (nab (b0 p) x)]
      have hcomm_xb' : ∀ p : Fin n0, nab (b0 p) x = nab x (b0 p) := fun p ↦ by
        have ht := leviCivitaConn_torsionFree hg x (b0 p)
        rw [hcomm_nab (b0 p)] at ht; exact (sub_eq_zero.mp ht).symm
      simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, h1, h2, h3, hcomm_xb']
        at hcurv_sum
      linarith
    have hnonneg_x : ∀ p ∈ (Finset.univ : Finset (Fin n0)),
        0 ≤ g (nab x (b0 p)) (nab x (b0 p)) := fun p _ ↦
      if h0 : nab x (b0 p) = 0 then by simp [h0] else le_of_lt (hp _ h0)
    have hbas_x : ∀ p : Fin n0, nab x (b0 p) = 0 := by
      intro p
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_x).mp hnorm_x p (Finset.mem_univ p)
      by_contra hne; exact (hp _ hne).ne' hp0
    have hnab_x0 : nab x = 0 := b0.ext hbas_x
    exact hinj x fun z ↦ congrArg (fun f : L →ₗ[ℝ] L ↦ f z) hnab_x0

/-- Milnor's theorem (1976, Theorem 2.1, Step 1): if `x ↦ ∇_x` is injective on a flat Lie algebra
`(L, g)`, then `L = 0`. -/
private lemma flat_eq_zero_of_ker_nabla_eq_bot
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g)
    (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x) (hg : g.Nondegenerate)
    (hcurv : ∀ x y z : L,
      leviCivitaConn g hg ⁅x, y⁆ z -
        (leviCivitaConn g hg x (leviCivitaConn g hg y z) -
          leviCivitaConn g hg y (leviCivitaConn g hg x z)) = 0)
    (hinj : ∀ u : L, (∀ x : L, leviCivitaConn g hg u x = 0) → u = 0) :
    ∀ x : L, x = 0 := by
  intro x_target
  classical
  by_contra hx_ne
  have hL_nontriv : Nontrivial L := ⟨⟨x_target, 0, hx_ne⟩⟩
  obtain ⟨hB_nonneg, hB_def⟩ := killing_posDef_of_ker_nabla_eq_bot hflat hs hp hg hcurv hinj
  let nab : L →ₗ[ℝ] (L →ₗ[ℝ] L) := leviCivitaConn g hg
  let adL : L →ₗ[ℝ] (L →ₗ[ℝ] L) :=
    { toFun := fun x ↦ LieAlgebra.ad ℝ L x
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ add_lie x y z
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦ smul_lie r x z }
  have hadL_hom : ∀ x y : L, adL ⁅x, y⁆ = adL x ∘ₗ adL y - adL y ∘ₗ adL x := by
    intro x y; ext z
    simp only [adL, LinearMap.coe_mk, AddHom.coe_mk, LieAlgebra.ad_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]
    rw [leibniz_lie x y z]; abel
  let Bfun : L → L → ℝ := fun x y ↦ -LinearMap.trace ℝ L (adL x ∘ₗ adL y)
  let coreB : InnerProductSpace.Core ℝ L :=
    { inner := Bfun
      conj_inner_symm := fun x y ↦ by
        simp only [RCLike.conj_to_real, Bfun]
        change -LinearMap.trace ℝ L (adL y * adL x) = -LinearMap.trace ℝ L (adL x * adL y)
        rw [LinearMap.trace_mul_comm]
      re_inner_nonneg := fun x ↦ by
        simp only [RCLike.re_to_real, Bfun, adL, LinearMap.coe_mk, AddHom.coe_mk]
        exact hB_nonneg x
      definite := fun x hx ↦
        hB_def x (by simpa only [Bfun, adL, LinearMap.coe_mk, AddHom.coe_mk] using hx)
      add_left := fun x y z ↦ by
        simp only [Bfun, map_add, LinearMap.add_comp]; ring
      smul_left := fun x y r ↦ by
        simp only [Bfun, map_smul, LinearMap.smul_comp, smul_eq_mul, RCLike.conj_to_real]; ring }
  let instNB : NormedAddCommGroup L := coreB.toNormedAddCommGroup
  let instIB : InnerProductSpace ℝ L := InnerProductSpace.ofCore coreB.toCore
  let bhL := stdOrthonormalBasis (𝕜 := ℝ) (E := L)
  let G : L →ₗ[ℝ] L :=
    { toFun := fun x ↦ ∑ i, g x (bhL i) • bhL i
      map_add' := fun x₁ x₂ ↦ by
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hG_inner : ∀ x y : L, @inner ℝ L _ (G x) y = g x y := by
    intro x y
    conv_rhs => rw [← bhL.sum_repr y]
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, real_inner_smul_left, map_sum,
      map_smul, smul_eq_mul, bhL.repr_apply_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hG_sym : G.IsSymmetric := fun x y ↦ by
    rw [hG_inner, real_inner_comm, hG_inner, hs.eq]
  let d := Module.finrank ℝ L
  have hd_pos : 0 < d := Module.finrank_pos_iff.mpr hL_nontriv
  let e := hG_sym.eigenvectorBasis (rfl : Module.finrank ℝ L = d)
  let μ : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGe : ∀ i : Fin d, G (e i) = μ i • e i := hG_sym.apply_eigenvectorBasis rfl
  have he_g : ∀ i j : Fin d, g (e i) (e j) = if i = j then μ i else 0 := by
    intro i j
    rw [← hG_inner, hGe i, real_inner_smul_left]
    by_cases hij : i = j
    · subst hij
      have hn1 : @inner ℝ L _ (e i) (e i) = 1 := by
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
      simp only [↓reduceIte, hn1, mul_one]
    · simp only [hij, ↓reduceIte, e.orthonormal.2 hij, mul_zero]
  have hμ_pos : ∀ i : Fin d, 0 < μ i := by
    intro i
    have hi_ne : e i ≠ 0 := fun h0 ↦ by
      have hn1 := e.orthonormal.1 i
      simp [h0] at hn1
    simpa [he_g i i] using hp _ hi_ne
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ μ
    ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let x₀ : L := e i₀
  let α : Fin d → Fin d → Fin d → ℝ := fun i j k ↦ Bfun ⁅e i, e j⁆ (e k)
  have hα_skew12 : ∀ i j k : Fin d, α j i k = -α i j k := by
    intro i j k
    simp only [α, Bfun, ← lie_skew (e j) (e i), map_neg, LinearMap.neg_comp]
  have hα_skew23 : ∀ i j k : Fin d, α i k j = -α i j k := by
    intro i j k
    simp only [α, Bfun, hadL_hom, LinearMap.sub_comp, map_sub]
    have t1 : LinearMap.trace ℝ L ((adL (e i) ∘ₗ adL (e j)) ∘ₗ adL (e k)) =
        LinearMap.trace ℝ L (adL (e i) ∘ₗ (adL (e j) ∘ₗ adL (e k))) := by
      rw [LinearMap.comp_assoc]
    have t2 : LinearMap.trace ℝ L ((adL (e i) ∘ₗ adL (e k)) ∘ₗ adL (e j)) =
        LinearMap.trace ℝ L (adL (e j) ∘ₗ (adL (e i) ∘ₗ adL (e k))) := by
      change LinearMap.trace ℝ L ((adL (e i) * adL (e k)) * adL (e j)) =
        LinearMap.trace ℝ L (adL (e j) * (adL (e i) * adL (e k)))
      rw [LinearMap.trace_mul_comm]
    have t3 : LinearMap.trace ℝ L ((adL (e j) ∘ₗ adL (e i)) ∘ₗ adL (e k)) =
        LinearMap.trace ℝ L (adL (e j) ∘ₗ (adL (e i) ∘ₗ adL (e k))) := by
      rw [LinearMap.comp_assoc]
    have t4 : LinearMap.trace ℝ L ((adL (e k) ∘ₗ adL (e i)) ∘ₗ adL (e j)) =
        LinearMap.trace ℝ L (adL (e i) ∘ₗ (adL (e j) ∘ₗ adL (e k))) := by
      change LinearMap.trace ℝ L ((adL (e k) * adL (e i)) * adL (e j)) =
        LinearMap.trace ℝ L (adL (e i) * (adL (e j) * adL (e k)))
      rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
    rw [t1, t2, t3, t4]; ring
  have hα_cyc : ∀ i j k : Fin d, α j k i = α i j k := by
    intro i j k
    calc α j k i = -α k j i := hα_skew12 k j i
      _ = α k i j := by rw [hα_skew23 k i j, neg_neg]
      _ = -α i k j := hα_skew12 i k j
      _ = α i j k := by rw [hα_skew23 i j k, neg_neg]
  have hα_sum_sq : ∑ j : Fin d, ∑ k : Fin d, (α i₀ j k) ^ 2 = 1 := by
    have hB1 : Bfun x₀ x₀ = 1 := by
      change @inner ℝ L _ (e i₀) (e i₀) = 1
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i₀, one_pow]
    have hexp : ∀ j : Fin d, ⁅x₀, e j⁆ = ∑ k : Fin d, α i₀ j k • e k := by
      intro j
      conv_lhs => rw [← e.sum_repr ⁅x₀, e j⁆]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [e.repr_apply_apply, real_inner_comm]; rfl
    have hB_calc : Bfun x₀ x₀ = ∑ j : Fin d, ∑ k : Fin d, (α i₀ j k) ^ 2 := by
      simp only [Bfun, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace, Matrix.diag,
        LinearMap.toMatrix_apply, LinearMap.comp_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      change -@inner ℝ L _ ⁅x₀, ⁅x₀, e j⁆⁆ (e j) = ∑ k : Fin d, (α i₀ j k) ^ 2
      rw [hexp j, lie_sum, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lie_smul, real_inner_smul_left]
      have hkj : @inner ℝ L _ ⁅x₀, e k⁆ (e j) = α i₀ k j := rfl
      rw [hkj, hα_skew23 i₀ j k]; ring
    linarith
  let w : Fin d → L := fun j ↦ (Real.sqrt (μ j))⁻¹ • e j
  have hw_g : ∀ j k : Fin d, g (w j) (w k) = if j = k then 1 else 0 := by
    intro j k
    simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul, he_g]
    by_cases hjk : j = k
    · subst hjk
      have hsq : Real.sqrt (μ j) ^ 2 = μ j := Real.sq_sqrt (le_of_lt (hμ_pos j))
      simp only [↓reduceIte]
      calc (Real.sqrt (μ j))⁻¹ * ((Real.sqrt (μ j))⁻¹ * μ j)
          = (Real.sqrt (μ j) ^ 2)⁻¹ * μ j := by ring
        _ = (μ j)⁻¹ * μ j := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ (hμ_pos j).ne'
    · simp [hjk]
  let bw : Module.Basis (Fin d) ℝ L :=
    Module.Basis.mk (v := w)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        have h1 := congrArg (fun v : L ↦ g v (w j)) hc
        rw [map_zero, LinearMap.zero_apply] at h1
        simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          hw_g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          using h1)
      (by
        intro v _
        have hv : v = ∑ j : Fin d, (e.repr v j * Real.sqrt (μ j)) • w j := by
          conv_lhs => rw [← e.sum_repr v]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [w, smul_smul]
          congr 1
          have hsq_pos : Real.sqrt (μ j) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos j)).ne'
          field_simp [hsq_pos]
        rw [hv]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hbw_g : ∀ j k : Fin d, g (bw j) (bw k) = if j = k then 1 else 0 := fun j k ↦ by
    simp only [bw, Module.Basis.coe_mk]; exact hw_g j k
  have hbw_repr : ∀ (v : L) (k : Fin d), bw.repr v k = g v (bw k) := by
    intro v k
    conv_rhs => rw [← bw.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbw_g,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hHw := mean_curvature_sum_eq_zero hflat hs hp hg bw hbw_g
  let C : Fin d → Fin d → ℝ := fun j k ↦ g ⁅x₀, bw j⁆ (bw k)
  let D : Fin d → Fin d → ℝ := fun j k ↦ g ⁅bw j, bw k⁆ x₀
  let S : Fin d → Fin d → ℝ := fun j k ↦ g (nab x₀ (bw j)) (bw k)
  have hS_skew : ∀ j k : Fin d, S k j = -S j k := fun j k ↦ by
    dsimp only [S]
    rw [leviCivitaConn_skew hg x₀ (bw k) (bw j), hs.eq (nab x₀ (bw j)) (bw k)]
  have hC_val : ∀ j k : Fin d, C j k = α i₀ j k * (Real.sqrt (μ k) / Real.sqrt (μ j)) := by
    intro j k
    simp only [C, bw, Module.Basis.coe_mk, w, lie_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    have hexp : ⁅x₀, e j⁆ = ∑ l : Fin d, α i₀ j l • e l := by
      conv_lhs => rw [← e.sum_repr ⁅x₀, e j⁆]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [e.repr_apply_apply, real_inner_comm]; rfl
    rw [hexp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he_g,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq_k : Real.sqrt (μ k) ^ 2 = μ k := Real.sq_sqrt (le_of_lt (hμ_pos k))
    have hsq_j_ne : Real.sqrt (μ j) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos j)).ne'
    have hsq_k_ne : Real.sqrt (μ k) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos k)).ne'
    calc (Real.sqrt (μ k))⁻¹ * ((Real.sqrt (μ j))⁻¹ * (α i₀ j k * μ k))
        = (Real.sqrt (μ k))⁻¹ * ((Real.sqrt (μ j))⁻¹ * (α i₀ j k * Real.sqrt (μ k) ^ 2)) := by
            rw [hsq_k]
      _ = α i₀ j k * (Real.sqrt (μ k) / Real.sqrt (μ j)) := by
            field_simp [hsq_j_ne, hsq_k_ne]
  have hD_val : ∀ j k : Fin d, D j k = α i₀ j k * (μ i₀ / (Real.sqrt (μ j) * Real.sqrt (μ k))) := by
    intro j k
    simp only [D, x₀, bw, Module.Basis.coe_mk, w, lie_smul, smul_lie, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    have hexp : ⁅e j, e k⁆ = ∑ l : Fin d, α j k l • e l := by
      conv_lhs => rw [← e.sum_repr ⁅e j, e k⁆]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [e.repr_apply_apply, real_inner_comm]; rfl
    rw [hexp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he_g,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq_j_ne : Real.sqrt (μ j) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos j)).ne'
    have hsq_k_ne : Real.sqrt (μ k) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos k)).ne'
    rw [hα_cyc i₀ j k]
    field_simp [hsq_j_ne, hsq_k_ne]
  have hKoszul_S : ∀ j k : Fin d, 2 * S j k = C j k - C k j - D j k := by
    intro j k
    have hk := leviCivitaConn_apply_inner hg x₀ (bw j) (bw k)
    have h1 : g ⁅bw k, x₀⁆ (bw j) = -C k j := by
      rw [← lie_skew (bw k) x₀, map_neg, LinearMap.neg_apply]
    have h2 : g ⁅bw k, bw j⁆ x₀ = -D j k := by
      rw [← lie_skew (bw k) (bw j), map_neg, LinearMap.neg_apply]
    change 2 * S j k = C j k + g ⁅bw k, x₀⁆ (bw j) + g ⁅bw k, bw j⁆ x₀ at hk
    linarith
  have hRic : ∑ j : Fin d,
      g (nab ⁅x₀, bw j⁆ (bw j) -
        (nab x₀ (nab (bw j) (bw j)) - nab (bw j) (nab x₀ (bw j)))) x₀ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hcurv x₀ (bw j) (bw j), map_zero, LinearMap.zero_apply]
  have hRic_term1 : ∀ j : Fin d,
      g (nab ⁅x₀, bw j⁆ (bw j)) x₀ = ∑ k : Fin d, (S j k * C j k + C j k * C k j) := by
    intro j
    rw [leviCivitaConn_skew hg ⁅x₀, bw j⁆ (bw j) x₀]
    have ht := leviCivitaConn_torsionFree hg x₀ ⁅x₀, bw j⁆
    have hnab_x0 : nab ⁅x₀, bw j⁆ x₀ = nab x₀ ⁅x₀, bw j⁆ - ⁅x₀, ⁅x₀, bw j⁆⁆ := by
      change nab x₀ ⁅x₀, bw j⁆ - nab ⁅x₀, bw j⁆ x₀ = ⁅x₀, ⁅x₀, bw j⁆⁆ at ht
      calc nab ⁅x₀, bw j⁆ x₀ = nab x₀ ⁅x₀, bw j⁆ - (nab x₀ ⁅x₀, bw j⁆ - nab ⁅x₀, bw j⁆ x₀) := by
              abel
        _ = nab x₀ ⁅x₀, bw j⁆ - ⁅x₀, ⁅x₀, bw j⁆⁆ := by rw [ht]
    rw [hnab_x0, map_sub, LinearMap.sub_apply, neg_sub]
    have hsub1 : g ⁅x₀, ⁅x₀, bw j⁆⁆ (bw j) = ∑ k : Fin d, C j k * C k j := by
      conv_lhs => rw [← bw.sum_repr ⁅x₀, bw j⁆]
      simp only [lie_sum, lie_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, hbw_repr]
      exact Finset.sum_congr rfl fun k _ ↦ rfl
    have hsub2 : g (nab x₀ ⁅x₀, bw j⁆) (bw j) = -∑ k : Fin d, S j k * C j k := by
      conv_lhs => rw [← bw.sum_repr ⁅x₀, bw j⁆]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hbw_repr]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [leviCivitaConn_skew hg x₀ (bw k) (bw j)]
      change C j k * -S j k = -(S j k * C j k); ring
    rw [hsub1, hsub2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ add_comm _ _
  have hRic_term2 : ∑ j : Fin d, g (nab x₀ (nab (bw j) (bw j))) x₀ = 0 := by
    have hsum : ∑ j : Fin d, nab x₀ (nab (bw j) (bw j)) = 0 := by
      rw [← map_sum, hHw, map_zero]
    have hsum' : g (∑ j : Fin d, nab x₀ (nab (bw j) (bw j))) x₀ = 0 := by
      rw [hsum, map_zero, LinearMap.zero_apply]
    simpa only [map_sum, LinearMap.sum_apply] using hsum'
  have hRic_term3 : ∀ j : Fin d,
      g (nab (bw j) (nab x₀ (bw j))) x₀ = ∑ k : Fin d, (-S j k ^ 2 + S j k * C j k) := by
    intro j
    rw [leviCivitaConn_skew hg (bw j) (nab x₀ (bw j)) x₀]
    have ht := leviCivitaConn_torsionFree hg x₀ (bw j)
    have hnab_bx : nab (bw j) x₀ = nab x₀ (bw j) - ⁅x₀, bw j⁆ := by
      change nab x₀ (bw j) - nab (bw j) x₀ = ⁅x₀, bw j⁆ at ht
      calc nab (bw j) x₀ = nab x₀ (bw j) - (nab x₀ (bw j) - nab (bw j) x₀) := by abel
        _ = nab x₀ (bw j) - ⁅x₀, bw j⁆ := by rw [ht]
    rw [hnab_bx, map_sub, LinearMap.sub_apply, neg_sub]
    have hsub1 : g ⁅x₀, bw j⁆ (nab x₀ (bw j)) = ∑ k : Fin d, S j k * C j k := by
      conv_lhs => rw [← bw.sum_repr (nab x₀ (bw j))]
      simp only [map_sum, map_smul, smul_eq_mul, hbw_repr]
      exact Finset.sum_congr rfl fun k _ ↦ rfl
    have hsub2 : g (nab x₀ (bw j)) (nab x₀ (bw j)) = ∑ k : Fin d, S j k ^ 2 := by
      conv_lhs => rw [← bw.sum_repr (nab x₀ (bw j))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hbw_repr, hbw_g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change S j k * S j k = S j k ^ 2; ring
    rw [hsub1, hsub2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, hRic_term1, hRic_term2,
    hRic_term3, zero_sub, sub_neg_eq_add, ← Finset.sum_add_distrib] at hRic
  have hRic_quad : ∑ j : Fin d, ∑ k : Fin d, ((C j k + C k j) ^ 2 - D j k ^ 2) = 0 := by
    have hswap_SC : ∑ j : Fin d, ∑ k : Fin d, S j k * C j k =
        -∑ j : Fin d, ∑ k : Fin d, S j k * C k j := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hS_skew j k]; ring
    have hRic' : ∑ j : Fin d, ∑ k : Fin d,
        (S j k * (C j k - C k j) + C j k * C k j - S j k ^ 2) = 0 := by
      have hsplit : ∑ j : Fin d, ∑ k : Fin d,
          (S j k * C j k + C j k * C k j + (-S j k ^ 2 + S j k * C j k)) =
          (∑ j : Fin d, ∑ k : Fin d, S j k * C j k) +
          (∑ j : Fin d, ∑ k : Fin d, S j k * C j k) +
          (∑ j : Fin d, ∑ k : Fin d, (C j k * C k j - S j k ^ 2)) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit] at hRic
      have hcomb : (-∑ j : Fin d, ∑ k : Fin d, S j k * C k j) +
          (∑ j : Fin d, ∑ k : Fin d, S j k * C j k) +
          (∑ j : Fin d, ∑ k : Fin d, (C j k * C k j - S j k ^ 2)) =
          ∑ j : Fin d, ∑ k : Fin d, (S j k * (C j k - C k j) + C j k * C k j - S j k ^ 2) := by
        simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hcomb]; linarith [hRic, hswap_SC]
    have hterm_id : ∀ j k : Fin d,
        (C j k + C k j) ^ 2 - D j k ^ 2 =
          4 * (S j k * (C j k - C k j) + C j k * C k j - S j k ^ 2) := by
      intro j k
      have h2S := hKoszul_S j k
      linear_combination (2 * S j k - C j k + C k j - D j k) * h2S
    calc ∑ j : Fin d, ∑ k : Fin d, ((C j k + C k j) ^ 2 - D j k ^ 2)
        = ∑ j : Fin d, ∑ k : Fin d,
            4 * (S j k * (C j k - C k j) + C j k * C k j - S j k ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm_id j k
      _ = 4 * ∑ j : Fin d, ∑ k : Fin d,
            (S j k * (C j k - C k j) + C j k * C k j - S j k ^ 2) := by
          simp only [Finset.mul_sum]
      _ = 0 := by rw [hRic', mul_zero]
  have hquad_bound : ∀ j k : Fin d,
      (C j k + C k j) ^ 2 - D j k ^ 2 ≤ -(α i₀ j k) ^ 2 := by
    intro j k
    rw [hC_val j k, hC_val k j, hD_val j k, hα_skew23 i₀ j k]
    have hμj_pos := hμ_pos j
    have hμk_pos := hμ_pos k
    have hμi₀_pos := hμ_pos i₀
    have hμj_le : μ j ≤ μ i₀ := hi₀_max j (Finset.mem_univ j)
    have hμk_le : μ k ≤ μ i₀ := hi₀_max k (Finset.mem_univ k)
    have hsq_j : Real.sqrt (μ j) ^ 2 = μ j := Real.sq_sqrt (le_of_lt hμj_pos)
    have hsq_k : Real.sqrt (μ k) ^ 2 = μ k := Real.sq_sqrt (le_of_lt hμk_pos)
    have hsq_j_ne : Real.sqrt (μ j) ≠ 0 := (Real.sqrt_pos.mpr hμj_pos).ne'
    have hsq_k_ne : Real.sqrt (μ k) ≠ 0 := (Real.sqrt_pos.mpr hμk_pos).ne'
    have hident :
        (α i₀ j k * (Real.sqrt (μ k) / Real.sqrt (μ j)) +
            -α i₀ j k * (Real.sqrt (μ j) / Real.sqrt (μ k))) ^ 2 -
          (α i₀ j k * (μ i₀ / (Real.sqrt (μ j) * Real.sqrt (μ k)))) ^ 2 =
        (α i₀ j k) ^ 2 * (((μ k - μ j) ^ 2 - μ i₀ ^ 2) / (μ j * μ k)) := by
      have hnum : (Real.sqrt (μ k) / Real.sqrt (μ j) - Real.sqrt (μ j) / Real.sqrt (μ k)) ^ 2 =
          (μ k - μ j) ^ 2 / (μ j * μ k) := by
        calc (Real.sqrt (μ k) / Real.sqrt (μ j) - Real.sqrt (μ j) / Real.sqrt (μ k)) ^ 2
            = ((Real.sqrt (μ k) ^ 2 - Real.sqrt (μ j) ^ 2) /
                (Real.sqrt (μ j) * Real.sqrt (μ k))) ^ 2 := by
                congr 1; field_simp [hsq_j_ne, hsq_k_ne]
          _ = (Real.sqrt (μ k) ^ 2 - Real.sqrt (μ j) ^ 2) ^ 2 /
                (Real.sqrt (μ j) ^ 2 * Real.sqrt (μ k) ^ 2) := by ring
          _ = (μ k - μ j) ^ 2 / (μ j * μ k) := by rw [hsq_j, hsq_k]
      have hden : (μ i₀ / (Real.sqrt (μ j) * Real.sqrt (μ k))) ^ 2 = μ i₀ ^ 2 / (μ j * μ k) := by
        calc (μ i₀ / (Real.sqrt (μ j) * Real.sqrt (μ k))) ^ 2
            = μ i₀ ^ 2 / (Real.sqrt (μ j) ^ 2 * Real.sqrt (μ k) ^ 2) := by ring
          _ = μ i₀ ^ 2 / (μ j * μ k) := by rw [hsq_j, hsq_k]
      calc (α i₀ j k * (Real.sqrt (μ k) / Real.sqrt (μ j)) +
              -α i₀ j k * (Real.sqrt (μ j) / Real.sqrt (μ k))) ^ 2 -
            (α i₀ j k * (μ i₀ / (Real.sqrt (μ j) * Real.sqrt (μ k)))) ^ 2
          = (α i₀ j k) ^ 2 *
              ((Real.sqrt (μ k) / Real.sqrt (μ j) - Real.sqrt (μ j) / Real.sqrt (μ k)) ^ 2 -
                (μ i₀ / (Real.sqrt (μ j) * Real.sqrt (μ k))) ^ 2) := by ring
        _ = (α i₀ j k) ^ 2 * (((μ k - μ j) ^ 2 - μ i₀ ^ 2) / (μ j * μ k)) := by
              rw [hnum, hden, sub_div]
    rw [hident]
    have hdiff_le : (μ k - μ j) ^ 2 ≤ μ i₀ ^ 2 - μ j * μ k := by
      have h1 : 0 ≤ (μ i₀ - μ j) * (μ i₀ - μ k) :=
        mul_nonneg (sub_nonneg.mpr hμj_le) (sub_nonneg.mpr hμk_le)
      have h2 : 0 ≤ μ j * μ k := mul_nonneg (le_of_lt hμj_pos) (le_of_lt hμk_pos)
      nlinarith
    have hfrac_le : ((μ k - μ j) ^ 2 - μ i₀ ^ 2) / (μ j * μ k) ≤ -1 := by
      rw [div_le_iff₀ (mul_pos hμj_pos hμk_pos)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac_le (sq_nonneg (α i₀ j k))
    linarith
  have hsum_le : ∑ j : Fin d, ∑ k : Fin d, ((C j k + C k j) ^ 2 - D j k ^ 2) ≤
      ∑ j : Fin d, ∑ k : Fin d, -(α i₀ j k) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hquad_bound j k
  simp only [Finset.sum_neg_distrib, hα_sum_sq, hRic_quad] at hsum_le
  linarith

private lemma finrank_add_finrank_orthogonalBilin
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x)
    (K : Submodule ℝ L) :
    Module.finrank ℝ K + Module.finrank ℝ (K.orthogonalBilin g) = Module.finrank ℝ L := by
  obtain ⟨rK, bK, hbK⟩ := exists_submodule_orthonormal_basis hs hp K
  obtain ⟨rV, bV, hbV⟩ := exists_submodule_orthonormal_basis hs hp (K.orthogonalBilin g)
  let bAll : Fin rK ⊕ Fin rV → L := Sum.elim (fun i ↦ (bK i : L)) (fun j ↦ (bV j : L))
  have hbAll_orth : ∀ p q : Fin rK ⊕ Fin rV, g (bAll p) (bAll q) = if p = q then 1 else 0 := by
    intro p q
    rcases p with i | j <;> rcases q with i' | j'
    · simp only [bAll, Sum.elim_inl, Sum.inl.injEq]; exact hbK i i'
    · simp only [bAll, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (bV j').2 (bK i) (bK i).2
    · simp only [bAll, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact hs.eq (bK i') (bV j) ▸ (bV j).2 (bK i') (bK i').2
    · simp only [bAll, Sum.elim_inr, Sum.inr.injEq]; exact hbV j j'
  let basAll : Module.Basis (Fin rK ⊕ Fin rV) ℝ L :=
    Module.Basis.mk
      (Fintype.linearIndependent_iff.mpr fun c hc p ↦ by
        have h1 := congrArg (fun v : L ↦ g v (bAll p)) hc
        rw [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply] at h1
        have h2 : ∑ x, g (c x • bAll x) (bAll p) = c p := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hbAll_orth, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h2.symm.trans h1)
      (by
        intro w _
        obtain ⟨m, hm, v, hv, rfl⟩ := exists_orth_decomp_of_isSymm_of_posDef hs hp K w
        have hm_eq : m = ∑ i : Fin rK, bK.repr ⟨m, hm⟩ i • bAll (Sum.inl i) :=
          (congrArg Subtype.val (bK.sum_repr ⟨m, hm⟩)).symm.trans
            (by simp only [bAll, Sum.elim_inl, Submodule.coe_sum, Submodule.coe_smul])
        have hv_eq : v = ∑ j : Fin rV, bV.repr ⟨v, hv⟩ j • bAll (Sum.inr j) :=
          (congrArg Subtype.val (bV.sum_repr ⟨v, hv⟩)).symm.trans
            (by simp only [bAll, Sum.elim_inr, Submodule.coe_sum, Submodule.coe_smul])
        rw [hm_eq, hv_eq]
        exact Submodule.add_mem _
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
          (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)))
  have hcard := Module.finrank_eq_card_basis basAll
  have hdK : Module.finrank ℝ K = rK := (Module.finrank_eq_card_basis bK).trans (Fintype.card_fin _)
  have hdV : Module.finrank ℝ (K.orthogonalBilin g) = rV :=
    (Module.finrank_eq_card_basis bV).trans (Fintype.card_fin _)
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- **Milnor's Theorem (1976, Theorem 2.1)**: in any finite-dimensional flat Lie algebra `(L, g)`,
the commutator ideal `[L, L]` is abelian (`[x, y] = 0` for all `x, y ∈ [L, L]`). -/
theorem flat_comm_abelian
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {g : LinearMap.BilinForm ℝ L} (hflat : IsFlatLieAlgebra g)
    (hs : g.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < g x x) (hg : g.Nondegenerate) :
    let comm : Submodule ℝ L :=
      (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule
    ∀ x ∈ comm, ∀ y ∈ comm, ⁅x, y⁆ = 0 := by
  classical
  have hmain : ∀ (n : ℕ) (M : Type _) [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
      (gM : LinearMap.BilinForm ℝ M),
      Module.finrank ℝ M = n →
      IsFlatLieAlgebra gM → gM.IsSymm → (∀ x : M, x ≠ 0 → 0 < gM x x) → gM.Nondegenerate →
      ∀ x ∈ (⁅(⊤ : LieIdeal ℝ M), (⊤ : LieIdeal ℝ M)⁆ : LieIdeal ℝ M).toSubmodule,
      ∀ y ∈ (⁅(⊤ : LieIdeal ℝ M), (⊤ : LieIdeal ℝ M)⁆ : LieIdeal ℝ M).toSubmodule,
      ⁅x, y⁆ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M _ _ _ gM hdim hflatM hsM hpM hgM
      obtain ⟨_, _, hgM', hcurvM⟩ := (isFlatLieAlgebra_iff_curvature_zero gM).mp hflatM
      have hnab_eq : leviCivitaConn gM hgM' = leviCivitaConn gM hgM := by
        rw [Subsingleton.elim hgM' hgM]
      rw [hnab_eq] at hcurvM
      let M₁ : LieIdeal ℝ M :=
        { carrier := {u : M | ∀ z : M, leviCivitaConn gM hgM u z = 0}
          add_mem' := fun {u v} hu hv z ↦ by simp [hu z, hv z]
          zero_mem' := fun z ↦ by simp
          smul_mem' := fun r {u} hu z ↦ by simp [hu z]
          lie_mem := fun {x u} hu z ↦ by
            have hc := hcurvM x u z
            have hu1 : leviCivitaConn gM hgM x (leviCivitaConn gM hgM u z) = 0 := by
              rw [hu z, map_zero]
            have hu2 : leviCivitaConn gM hgM u (leviCivitaConn gM hgM x z) = 0 := hu _
            rw [hu1, hu2, sub_self, sub_zero] at hc
            exact hc }
      have hM₁_abel : ∀ u ∈ M₁.toSubmodule, ∀ v ∈ M₁.toSubmodule, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
        rw [← leviCivitaConn_torsionFree hgM u v, hu v, hv u, sub_zero]
      by_cases hM : M₁.toSubmodule = ⊥
      · intro x _ y _
        have hM0 := flat_eq_zero_of_ker_nabla_eq_bot hflatM hsM hpM hgM hcurvM fun u hu ↦
          (Submodule.eq_bot_iff M₁.toSubmodule).mp hM u hu
        rw [hM0 x, zero_lie]
      · let Vsub : Submodule ℝ M := M₁.toSubmodule.orthogonalBilin gM
        have hV_lie : ∀ {u v : M}, u ∈ Vsub → v ∈ Vsub → ⁅u, v⁆ ∈ Vsub := by
          intro u v hu hv m hm
          have hk := leviCivitaConn_apply_inner hgM m u v
          have hmu : ⁅m, u⁆ ∈ M₁.toSubmodule := by
            rw [← lie_skew m u]
            exact M₁.toSubmodule.neg_mem (M₁.lie_mem hm)
          have hvm : ⁅v, m⁆ ∈ M₁.toSubmodule := M₁.lie_mem hm
          rw [hm u, map_zero, LinearMap.zero_apply, mul_zero,
            hv ⁅m, u⁆ hmu, hu ⁅v, m⁆ hvm, zero_add, zero_add] at hk
          rw [hsM.eq m ⁅u, v⁆, ← lie_skew u v, map_neg, LinearMap.neg_apply, ← hk, neg_zero]
        let V : LieSubalgebra ℝ M :=
          { Vsub with
            lie_mem' := fun {u v} hu hv ↦ hV_lie hu hv }
        have hnab_V : ∀ u v : V, leviCivitaConn gM hgM u.1 v.1 ∈ Vsub := by
          intro u v m hm
          rw [hsM.eq m (leviCivitaConn gM hgM u.1 v.1), leviCivitaConn_skew hgM u.1 v.1 m]
          have h1 : leviCivitaConn gM hgM u.1 m = ⁅u.1, m⁆ := by
            rw [← leviCivitaConn_torsionFree hgM u.1 m, hm u.1, sub_zero]
          rw [h1, v.2 ⁅u.1, m⁆ (M₁.lie_mem hm), neg_zero]
        let gV : LinearMap.BilinForm ℝ V := gM.restrict Vsub
        have hsV : gV.IsSymm := ⟨fun u v ↦ hsM.eq u.1 v.1⟩
        have hpV : ∀ u : V, u ≠ 0 → 0 < gV u u := fun u hu ↦
          hpM u.1 (fun h0 ↦ hu (Subtype.ext h0))
        have hgV : gV.Nondegenerate :=
          ⟨fun u hu ↦ by by_contra hne; exact (hpV u hne).ne' (hu u),
           fun u hu ↦ by by_contra hne; exact (hpV u hne).ne' (hu u)⟩
        have hnabV_eq : ∀ u v : V,
            leviCivitaConn gV hgV u v = ⟨leviCivitaConn gM hgM u.1 v.1, hnab_V u v⟩ := by
          intro u v; rw [← sub_eq_zero]; apply hgV.1; intro w
          rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
          have h1 := leviCivitaConn_apply_inner hgV u v w
          have h2 := leviCivitaConn_apply_inner hgM u.1 v.1 w.1
          have h1' : 2 * gV (leviCivitaConn gV hgV u v) w =
              2 * gV ⟨leviCivitaConn gM hgM u.1 v.1, hnab_V u v⟩ w :=
            h1.trans h2.symm
          linarith
        have hflatV : IsFlatLieAlgebra gV := by
          rw [isFlatLieAlgebra_iff_curvature_zero]
          refine ⟨hsV, hpV, hgV, fun u v w ↦ Subtype.ext ?_⟩
          simp only [hnabV_eq]
          exact hcurvM u.1 v.1 w.1
        have hlt : Module.finrank ℝ V < n := by
          have hsum := finrank_add_finrank_orthogonalBilin hsM hpM M₁.toSubmodule
          have hnt : Nontrivial M₁.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hM
          have hpos : 0 < Module.finrank ℝ M₁.toSubmodule := Module.finrank_pos_iff.mpr hnt
          change Module.finrank ℝ M₁.toSubmodule + Module.finrank ℝ V = Module.finrank ℝ M at hsum
          omega
        have hcommV_abel := ih (Module.finrank ℝ V) hlt V gV rfl hflatV hsV hpV hgV
        let commV : LieIdeal ℝ V := ⁅(⊤ : LieIdeal ℝ V), (⊤ : LieIdeal ℝ V)⁆
        obtain ⟨rM, bM, hbM⟩ := exists_submodule_orthonormal_basis hsM hpM M₁.toSubmodule
        let ρ : V →ₗ[ℝ] (M₁.toSubmodule →ₗ[ℝ] M₁.toSubmodule) :=
          { toFun := fun v ↦
              { toFun := fun m ↦ ⟨⁅v.1, m.1⁆, M₁.lie_mem m.2⟩
                map_add' := fun m₁ m₂ ↦ Subtype.ext (lie_add _ _ _)
                map_smul' := fun r m ↦ Subtype.ext (lie_smul _ _ _) }
            map_add' := fun v₁ v₂ ↦ LinearMap.ext fun m ↦ Subtype.ext (add_lie _ _ _)
            map_smul' := fun r v ↦ LinearMap.ext fun m ↦ Subtype.ext (smul_lie _ _ _) }
        have hρ_hom : ∀ u v : V, ρ ⁅u, v⁆ = ρ u ∘ₗ ρ v - ρ v ∘ₗ ρ u := by
          intro u v; ext m
          simp only [ρ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
            Submodule.coe_sub, LieSubalgebra.coe_bracket]
          rw [leibniz_lie u.1 v.1 m.1]; abel
        have hρ_skew : ∀ (v : V) (m₁ m₂ : M₁.toSubmodule),
            gM (ρ v m₁).1 m₂.1 = -gM m₁.1 (ρ v m₂).1 := by
          intro v m₁ m₂
          change gM ⁅v.1, m₁.1⁆ m₂.1 = -gM m₁.1 ⁅v.1, m₂.1⁆
          have h1 : ⁅v.1, m₁.1⁆ = leviCivitaConn gM hgM v.1 m₁.1 := by
            rw [← leviCivitaConn_torsionFree hgM v.1 m₁.1, m₁.2 v.1, sub_zero]
          have h2 : ⁅v.1, m₂.1⁆ = leviCivitaConn gM hgM v.1 m₂.1 := by
            rw [← leviCivitaConn_torsionFree hgM v.1 m₂.1, m₂.2 v.1, sub_zero]
          rw [h1, h2, leviCivitaConn_skew hgM v.1 m₁.1 m₂.1,
            hsM.eq (leviCivitaConn gM hgM v.1 m₂.1) m₁.1]
        have hskew_tr0 : ∀ v : V, LinearMap.trace ℝ M₁.toSubmodule (ρ v ∘ₗ ρ v) = 0 → ρ v = 0 := by
          intro v htr
          have hrepr : ∀ (z : M₁.toSubmodule) (q : Fin rM), bM.repr z q = gM z.1 (bM q).1 := by
            intro z q
            have h0 := congrArg (fun w : M₁.toSubmodule ↦ gM w.1 (bM q).1) (bM.sum_repr z)
            simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
              LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbM, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
          simp only [LinearMap.trace_eq_matrix_trace ℝ bM, Matrix.trace, Matrix.diag,
            LinearMap.toMatrix_apply, LinearMap.comp_apply, hrepr] at htr
          have hsq_sum : ∑ p : Fin rM, gM (ρ v (bM p)).1 (ρ v (bM p)).1 = 0 := by
            have hterm : ∀ p : Fin rM,
                gM (ρ v (ρ v (bM p))).1 (bM p).1 = -gM (ρ v (bM p)).1 (ρ v (bM p)).1 := fun p ↦ by
              rw [hρ_skew v (ρ v (bM p)) (bM p), hsM.eq (ρ v (bM p)).1 (ρ v (bM p)).1]
            simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero] at htr; exact htr
          have hnonneg : ∀ p ∈ (Finset.univ : Finset (Fin rM)),
              0 ≤ gM (ρ v (bM p)).1 (ρ v (bM p)).1 := fun p _ ↦
            if h0 : (ρ v (bM p)).1 = 0 then by simp [h0] else le_of_lt (hpM _ h0)
          refine bM.ext fun p ↦ Subtype.ext ?_
          have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq_sum p (Finset.mem_univ p)
          by_contra hne; exact (hpM _ hne).ne' hp0
        have hcomm_tr0 : ∀ u v : V, ρ v ∘ₗ ρ ⁅u, v⁆ = ρ ⁅u, v⁆ ∘ₗ ρ v → ρ ⁅u, v⁆ = 0 := by
          intro u v hcv
          apply hskew_tr0 ⁅u, v⁆
          have h1 : ρ ⁅u, v⁆ ∘ₗ ρ ⁅u, v⁆ =
              (ρ u ∘ₗ ρ ⁅u, v⁆) ∘ₗ ρ v - ρ v ∘ₗ (ρ u ∘ₗ ρ ⁅u, v⁆) := by
            calc ρ ⁅u, v⁆ ∘ₗ ρ ⁅u, v⁆ = (ρ u ∘ₗ ρ v - ρ v ∘ₗ ρ u) ∘ₗ ρ ⁅u, v⁆ := by rw [← hρ_hom]
              _ = (ρ u ∘ₗ ρ v) ∘ₗ ρ ⁅u, v⁆ - (ρ v ∘ₗ ρ u) ∘ₗ ρ ⁅u, v⁆ := LinearMap.sub_comp _ _ _
              _ = ρ u ∘ₗ (ρ v ∘ₗ ρ ⁅u, v⁆) - ρ v ∘ₗ (ρ u ∘ₗ ρ ⁅u, v⁆) := by
                  rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
              _ = ρ u ∘ₗ (ρ ⁅u, v⁆ ∘ₗ ρ v) - ρ v ∘ₗ (ρ u ∘ₗ ρ ⁅u, v⁆) := by rw [hcv]
              _ = (ρ u ∘ₗ ρ ⁅u, v⁆) ∘ₗ ρ v - ρ v ∘ₗ (ρ u ∘ₗ ρ ⁅u, v⁆) := by
                  rw [← LinearMap.comp_assoc]
          rw [h1, map_sub]
          change LinearMap.trace ℝ M₁.toSubmodule ((ρ u ∘ₗ ρ ⁅u, v⁆) * ρ v) -
            LinearMap.trace ℝ M₁.toSubmodule (ρ v * (ρ u ∘ₗ ρ ⁅u, v⁆)) = 0
          rw [LinearMap.trace_mul_comm, sub_self]
        have hρ_vc0 : ∀ (v : V) (c : V), c ∈ commV.toSubmodule → ρ ⁅v, c⁆ = 0 := by
          intro v c hc
          apply hcomm_tr0 v c
          have hvc_mem : ⁅v, c⁆ ∈ commV.toSubmodule := commV.lie_mem hc
          have hc_vc : ⁅c, ⁅v, c⁆⁆ = 0 := hcommV_abel c hc ⁅v, c⁆ hvc_mem
          have hhom := hρ_hom c ⁅v, c⁆
          rw [hc_vc, map_zero] at hhom
          exact sub_eq_zero.mp hhom.symm
        have hbr_commV0 : ∀ u v : V, ρ ⁅u, v⁆ = 0 := by
          intro u v
          apply hcomm_tr0 u v
          have huv : ⁅u, v⁆ ∈ commV.toSubmodule :=
            LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
          have h0 := hρ_vc0 v ⁅u, v⁆ huv
          rw [hρ_hom] at h0
          exact sub_eq_zero.mp h0
        have hρ_commV0 : ∀ c : V, c ∈ commV.toSubmodule → ρ c = 0 := by
          intro c hc
          have hc' : c ∈ commV := hc
          refine LieSubmodule.lieSpan_induction ℝ V (p := fun y _ ↦ ρ y = 0) ?_ (map_zero ρ)
            (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
            (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero])
            (fun u v _ _ ↦ hbr_commV0 u v) hc'
          rintro z ⟨u, v, rfl⟩
          exact hbr_commV0 u v
        let K : Submodule ℝ M := M₁.toSubmodule ⊔ commV.toSubmodule.map Vsub.subtype
        have hK_abel : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ = 0 := by
          intro x hx y hy
          rw [Submodule.mem_sup] at hx hy
          rcases hx with ⟨m₁, hm₁, c₁', hc₁', rfl⟩
          rcases hy with ⟨m₂, hm₂, c₂', hc₂', rfl⟩
          rcases Submodule.mem_map.mp hc₁' with ⟨c₁, hc₁, rfl⟩
          rcases Submodule.mem_map.mp hc₂' with ⟨c₂, hc₂, rfl⟩
          have hc1_m2 : ⁅(c₁ : M), m₂⁆ = 0 :=
            congrArg (fun f : M₁.toSubmodule →ₗ[ℝ] M₁.toSubmodule ↦ (f ⟨m₂, hm₂⟩).1)
              (hρ_commV0 c₁ hc₁)
          have hm1_c2 : ⁅m₁, (c₂ : M)⁆ = 0 := by
            rw [← lie_skew m₁ (c₂ : M)]
            have h0 : ⁅(c₂ : M), m₁⁆ = 0 :=
              congrArg (fun f : M₁.toSubmodule →ₗ[ℝ] M₁.toSubmodule ↦ (f ⟨m₁, hm₁⟩).1)
                (hρ_commV0 c₂ hc₂)
            rw [h0, neg_zero]
          have hc1_c2 : ⁅(c₁ : M), (c₂ : M)⁆ = 0 :=
            congrArg Subtype.val (hcommV_abel c₁ hc₁ c₂ hc₂)
          simp only [add_lie, lie_add, Submodule.coe_subtype, hM₁_abel m₁ hm₁ m₂ hm₂, hm1_c2,
            hc1_m2, hc1_c2, add_zero]
        have hcomm_le_K : (⁅(⊤ : LieIdeal ℝ M), (⊤ : LieIdeal ℝ M)⁆ : LieIdeal ℝ M).toSubmodule ≤
            K := by
          have hbr_K : ∀ a b : M, ⁅a, b⁆ ∈ K := by
            intro a b
            obtain ⟨m₁, hm₁, v₁, hv₁, rfl⟩ :=
              exists_orth_decomp_of_isSymm_of_posDef hsM hpM M₁.toSubmodule a
            obtain ⟨m₂, hm₂, v₂, hv₂, rfl⟩ :=
              exists_orth_decomp_of_isSymm_of_posDef hsM hpM M₁.toSubmodule b
            have hm12 : ⁅m₁, m₂⁆ + ⁅m₁, v₂⁆ + ⁅v₁, m₂⁆ ∈ M₁.toSubmodule := by
              have t1 : ⁅m₁, m₂⁆ = 0 := hM₁_abel m₁ hm₁ m₂ hm₂
              have t2 : ⁅m₁, v₂⁆ ∈ M₁.toSubmodule := by
                rw [← lie_skew m₁ v₂]; exact M₁.toSubmodule.neg_mem (M₁.lie_mem hm₁)
              have t3 : ⁅v₁, m₂⁆ ∈ M₁.toSubmodule := M₁.lie_mem hm₂
              rw [t1, zero_add]; exact M₁.toSubmodule.add_mem t2 t3
            have hv12 : ⁅v₁, v₂⁆ ∈ commV.toSubmodule.map Vsub.subtype := by
              refine Submodule.mem_map.mpr ⟨⁅(⟨v₁, hv₁⟩ : V), (⟨v₂, hv₂⟩ : V)⁆,
                LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _), rfl⟩
            have heq : ⁅m₁ + v₁, m₂ + v₂⁆ = (⁅m₁, m₂⁆ + ⁅m₁, v₂⁆ + ⁅v₁, m₂⁆) + ⁅v₁, v₂⁆ := by
              rw [add_lie, lie_add, lie_add]; abel
            rw [heq]
            exact Submodule.add_mem_sup hm12 hv12
          intro z hz
          have hz' : z ∈ (⁅(⊤ : LieIdeal ℝ M), (⊤ : LieIdeal ℝ M)⁆ : LieIdeal ℝ M) := hz
          refine LieSubmodule.lieSpan_induction ℝ M (p := fun y _ ↦ y ∈ K) ?_ K.zero_mem
            (fun a b _ _ ha hb ↦ K.add_mem ha hb)
            (fun r a _ ha ↦ K.smul_mem r ha)
            (fun a b _ _ ↦ hbr_K a b) hz'
          rintro y ⟨a, b, rfl⟩; exact hbr_K a b
        intro x hx y hy
        exact hK_abel x (hcomm_le_K hx) y (hcomm_le_K hy)
  exact hmain (Module.finrank ℝ L) L g rfl hflat hs hp hg

end MilnorCommAbelian

end Papers.arxiv_2310_12966

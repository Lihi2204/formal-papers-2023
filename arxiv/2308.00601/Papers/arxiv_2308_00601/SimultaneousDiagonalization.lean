module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00601.Defs
public import Papers.arxiv_2308_00601.Williamson

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Symplectic.WeightDecomposition

/-!
# Simultaneous Symplectic Diagonalization (`arXiv:2308.00601` Section 3)

Formalization of the core simultaneous symplectic diagonalization results in Section 3 of
Rudra Kamat, *"On Simultaneous Symplectic Diagonalization in the sense of Williamson's Theorem"*
(`arXiv:2308.00601v1`, 2023-07-05): invariant complex subspaces (`lem4` with counterexample and
repair), commutator vs. Poisson bracket (`lem5`), and simultaneous Williamson diagonalization for
positive definite pairs (`simul`) and arbitrary families (`simulcor`). See
`SimultaneousCorollaries.lean` for positive semidefinite diagonalization (`simul2`), the Jordan
block counterexample, the orthosymplectic characterization (Corollary 3.4), `[J A^s, J B^s] = 0`,
and weighted geometric means `A #_t B`.

## Formalization notes

* **Proposition `lem4` backward direction**: `lem4_backward_counterexample` shows that on
  `(ℝ^2, stdSymplecticForm)` with `f(q, p) = q^2 + p^2`, `P = span_ℂ {1 ⊗ (e₁, 0)}` satisfies
  `P = B_i ∩ P` yet is not `F`-invariant; `lem4_iff` gives the sharp repair using
  `(E_{iμ} ∩ P) ⊕ (E_{-iμ} ∩ P)`.
* **Theorem `simul` sign convention**: `simul_sign_discrepancy` records that under `A(v, w) =
  ω(v, F w)` and `ω(x_j, y_j) = 1`, `f(v) = ∑ μ_j (s_j^2 + t_j^2)` with `μ_j > 0` requires
  `F x_j = μ_j y_j`, `F y_j = -μ_j x_j` (whereas `-F = hamEnd ω f` satisfies `-F x_j = -μ_j y_j`
  and `-F y_j = μ_j x_j`).
-/

public section

noncomputable section

open Module Polynomial TauCeti TauCeti.SymplecticForm
open scoped BigOperators InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2308_00601

/-! ### 1. Symplectic Eigenspaces and Proposition `lem4` -/

section PropositionLem4

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma skewEnd_elliptic_basis_eq {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ V} {ν : Fin n → ℝ}
    (hb : ω.IsDarbouxBasis b) (hf : f = ∑ k, ν k • elliptic b k) (j : Fin n) :
    skewEnd ω f (b (j, 0)) = (ν j / 2) • b (j, 1) ∧
      skewEnd ω f (b (j, 1)) = -(ν j / 2) • b (j, 0) := by
  have hham : ω.hamiltonianEnd f = ω.hamiltonianEnd (∑ k, ν k • elliptic b k) := by rw [hf]
  have h0 : ω.hamiltonianEnd f (b (j, 0)) = -ν j • b (j, 1) := by
    rw [hham, hb.hamiltonianEnd_sum_smul_elliptic_apply_fst]
  have h1 : ω.hamiltonianEnd f (b (j, 1)) = ν j • b (j, 0) := by
    rw [hham, hb.hamiltonianEnd_sum_smul_elliptic_apply_snd]
  rw [skewEnd_def]
  constructor
  · rw [LinearMap.smul_apply, h0, smul_smul]; congr 1; ring
  · rw [LinearMap.smul_apply, h1, smul_smul]; congr 1; ring

private lemma complexSkewEnd_mem_eigenspace_of_pair {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    {x y : V} {μ : ℝ} (hx : skewEnd ω f x = μ • y) (hy : skewEnd ω f y = -μ • x) :
    1 ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y ∈
        Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ)) ∧
      1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y ∈
        Module.End.eigenspace (complexSkewEnd ω f) (-(Complex.I * (μ : ℂ))) := by
  have hsmul : ∀ (r : ℝ) (z : V), (1 : ℂ) ⊗ₜ[ℝ] (r • z) = (r : ℂ) ⊗ₜ[ℝ] z := fun r z ↦ by
    rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
  have hsmulI : ∀ (r : ℝ) (z : V), Complex.I ⊗ₜ[ℝ] (r • z) = (Complex.I * (r : ℂ)) ⊗ₜ[ℝ] z :=
    fun r z ↦ by rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_comm]
  constructor
  · rw [Module.End.mem_eigenspace_iff, map_sub, complexSkewEnd_tmul, complexSkewEnd_tmul,
      hx, hy, neg_smul, hsmul, TensorProduct.tmul_neg, hsmulI, sub_neg_eq_add, smul_sub]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hI : Complex.I * (μ : ℂ) * Complex.I = -(μ : ℂ) := by
      calc Complex.I * (μ : ℂ) * Complex.I = (Complex.I * Complex.I) * (μ : ℂ) := by ring
        _ = -(μ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI, TensorProduct.neg_tmul, sub_neg_eq_add, add_comm]
  · rw [Module.End.mem_eigenspace_iff, map_add, complexSkewEnd_tmul, complexSkewEnd_tmul,
      hx, hy, neg_smul, hsmul, TensorProduct.tmul_neg, hsmulI, smul_add]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hI : -(Complex.I * (μ : ℂ)) * Complex.I = (μ : ℂ) := by
      calc -(Complex.I * (μ : ℂ)) * Complex.I = -(Complex.I * Complex.I) * (μ : ℂ) := by ring
        _ = (μ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI, TensorProduct.neg_tmul, add_comm]

private lemma complexSkewEnd_spectral_posDef {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    (hf : f.PosDef) :
    (⨆ lam : ℂ, Module.End.eigenspace (complexSkewEnd ω f) lam = ⊤) ∧
      (∀ lam : ℂ, Module.End.HasEigenvalue (complexSkewEnd ω f) lam →
        ∃ μ ∈ symplecticEigenvalueSet ω f,
          lam = Complex.I * (μ : ℂ) ∨ lam = -(Complex.I * (μ : ℂ))) ∧
      (⨆ μ ∈ symplecticEigenvalueSet ω f, symplecticEigenspace ω f μ = ⊤) := by
  obtain ⟨n, b, ν, hb, hν, hf_eq⟩ :=
    TauCeti.SymplecticForm.exists_isDarbouxBasis_eq_sum_smul_elliptic_of_posDef ω hf
  set F := complexSkewEnd ω f
  let μ : Fin n → ℝ := fun j ↦ ν j / 2
  have hpair : ∀ j,
      1 ⊗ₜ[ℝ] b (j, 0) - Complex.I ⊗ₜ[ℝ] b (j, 1) ∈
        Module.End.eigenspace F (Complex.I * (μ j : ℂ)) ∧
      1 ⊗ₜ[ℝ] b (j, 0) + Complex.I ⊗ₜ[ℝ] b (j, 1) ∈
        Module.End.eigenspace F (-(Complex.I * (μ j : ℂ))) := fun j ↦
    let h := skewEnd_elliptic_basis_eq hb hf_eq j
    complexSkewEnd_mem_eigenspace_of_pair h.1 h.2
  have hne : ∀ j : Fin n, 1 ⊗ₜ[ℝ] b (j, 0) - Complex.I ⊗ₜ[ℝ] b (j, 1) ≠ 0 := fun j h0 ↦ by
    have hre := congrArg (TauCeti.realPart V) h0
    simp only [map_sub, TauCeti.realPart_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul,
      sub_zero, map_zero] at hre
    exact b.ne_zero (j, 0) hre
  have hmem_set : ∀ j : Fin n, μ j ∈ symplecticEigenvalueSet ω f := fun j ↦
    (mem_symplecticEigenvalueSet_iff ω f (μ j)).2
      ⟨half_pos (hν j), (Submodule.ne_bot_iff _).2 ⟨_, (hpair j).1, hne j⟩⟩
  have hspan_top : (⨆ j : Fin n,
      (Module.End.eigenspace F (Complex.I * (μ j : ℂ)) ⊔
        Module.End.eigenspace F (-(Complex.I * (μ j : ℂ))))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_span : x ∈ Submodule.span ℂ (Set.range ⇑(b.baseChange ℂ)) := by
      rw [(b.baseChange ℂ).span_eq]; trivial
    refine Submodule.span_induction (fun y hy ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx_span
    obtain ⟨⟨j, a⟩, rfl⟩ := hy
    rw [Basis.baseChange_apply]
    refine Submodule.mem_iSup_of_mem j ?_
    set vP := (1 : ℂ) ⊗ₜ[ℝ] b (j, 0) - Complex.I ⊗ₜ[ℝ] b (j, 1)
    set vM := (1 : ℂ) ⊗ₜ[ℝ] b (j, 0) + Complex.I ⊗ₜ[ℝ] b (j, 1)
    have hvP : vP ∈ Module.End.eigenspace F (Complex.I * (μ j : ℂ)) ⊔
        Module.End.eigenspace F (-(Complex.I * (μ j : ℂ))) :=
      Submodule.mem_sup_left (hpair j).1
    have hvM : vM ∈ Module.End.eigenspace F (Complex.I * (μ j : ℂ)) ⊔
        Module.End.eigenspace F (-(Complex.I * (μ j : ℂ))) :=
      Submodule.mem_sup_right (hpair j).2
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · have h0 : (1 : ℂ) ⊗ₜ[ℝ] b (j, 0) = (2 : ℂ)⁻¹ • (vP + vM) := by
        simp only [vP, vM, sub_add_add_cancel, ← two_smul ℂ, smul_smul]; norm_num
      rw [h0]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hvP hvM)
    · have h1 : (1 : ℂ) ⊗ₜ[ℝ] b (j, 1) = (Complex.I * (2 : ℂ)⁻¹) • (vP - vM) := by
        have hsub : vP - vM = (-(2 : ℂ)) • (Complex.I ⊗ₜ[ℝ] b (j, 1)) := by
          simp only [vP, vM]; module
        rw [hsub, smul_smul, show Complex.I * (2 : ℂ)⁻¹ * -(2 : ℂ) = -Complex.I by ring,
          neg_smul, TensorProduct.smul_tmul', smul_eq_mul, Complex.I_mul_I,
          TensorProduct.neg_tmul, neg_neg]
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvP hvM)
  have h1 : ⨆ lam : ℂ, Module.End.eigenspace F lam = ⊤ :=
    le_antisymm le_top (hspan_top ▸ iSup_le fun j ↦
      sup_le (le_iSup (Module.End.eigenspace F) _) (le_iSup (Module.End.eigenspace F) _))
  have h2 : ∀ lam : ℂ, Module.End.HasEigenvalue F lam →
      ∃ r ∈ symplecticEigenvalueSet ω f,
        lam = Complex.I * (r : ℂ) ∨ lam = -(Complex.I * (r : ℂ)) := by
    intro lam hlam
    obtain ⟨v, hv, hv0⟩ := hlam.exists_hasEigenvector
    rw [Module.End.genEigenspace_one] at hv
    by_contra! hnot
    have hdisj : ∀ j : Fin n, lam ≠ Complex.I * (μ j : ℂ) ∧ lam ≠ -(Complex.I * (μ j : ℂ)) :=
      fun j ↦ hnot (μ j) (hmem_set j)
    have hle : (⊤ : Submodule ℂ (ℂ ⊗[ℝ] V)) ≤
        ⨆ (c : ℂ) (_ : c ≠ lam), Module.End.eigenspace F c :=
      hspan_top ▸ iSup_le fun j ↦ sup_le
        (le_iSup₂_of_le (Complex.I * (μ j : ℂ)) (hdisj j).1.symm le_rfl)
        (le_iSup₂_of_le (-(Complex.I * (μ j : ℂ))) (hdisj j).2.symm le_rfl)
    have hbot := disjoint_top.mp ((F.eigenspaces_iSupIndep lam).mono_right hle)
    have hv_mem : v ∈ Module.End.eigenspace F lam :=
      Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 (LinearMap.mem_ker.1 hv))
    rw [hbot] at hv_mem
    exact hv0 hv_mem
  have h3 : ⨆ r ∈ symplecticEigenvalueSet ω f, symplecticEigenspace ω f r = ⊤ :=
    le_antisymm le_top (hspan_top ▸ iSup_le fun j ↦
      le_iSup₂_of_le (μ j) (hmem_set j) (by rw [symplecticEigenspace_def]))
  exact ⟨h1, h2, h3⟩

private lemma symplecticEigenspace_iSupIndep (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    iSupIndep fun r : {r : ℝ // r ∈ symplecticEigenvalueSet ω f} ↦
      symplecticEigenspace ω f r.1 := by
  let F := complexSkewEnd ω f
  let s : {r : ℝ // r ∈ symplecticEigenvalueSet ω f} → Set ℂ :=
    fun r ↦ {Complex.I * (r.1 : ℂ), -(Complex.I * (r.1 : ℂ))}
  have hdisj_pair : Pairwise fun r₁ r₂ : {r : ℝ // r ∈ symplecticEigenvalueSet ω f} ↦
      Disjoint (s r₁) (s r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_iff]
    rintro z ⟨hz1, hz2⟩
    have hr1 : 0 < r₁.1 := ((mem_symplecticEigenvalueSet_iff ω f r₁.1).1 r₁.2).1
    have hr2 : 0 < r₂.1 := ((mem_symplecticEigenvalueSet_iff ω f r₂.1).1 r₂.2).1
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;>
      have him := congrArg Complex.im (h1.symm.trans h2) <;>
      simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
    · exact hne (Subtype.ext him)
    · linarith
    · linarith
    · exact hne (Subtype.ext (neg_inj.mp him))
  intro r
  have hset_disj : Disjoint (s r) (⋃ j ≠ r, s j) :=
    Set.disjoint_iUnion_right.mpr fun j ↦ Set.disjoint_iUnion_right.mpr fun hne ↦
      hdisj_pair hne.symm
  refine ((F.eigenspaces_iSupIndep).disjoint_biSup_biSup hset_disj).mono ?_ ?_
  · dsimp only
    rw [symplecticEigenspace_def]
    exact sup_le (le_iSup₂_of_le _ (Set.mem_insert _ _) le_rfl)
      (le_iSup₂_of_le _ (Set.mem_insert_of_mem _ rfl) le_rfl)
  · refine iSup₂_le fun j hj ↦ ?_
    dsimp only
    rw [symplecticEigenspace_def]
    exact sup_le
      (le_iSup₂_of_le (Complex.I * (j.1 : ℂ))
        (Set.mem_iUnion₂.2 ⟨j, hj, Set.mem_insert _ _⟩) le_rfl)
      (le_iSup₂_of_le (-(Complex.I * (j.1 : ℂ)))
        (Set.mem_iUnion₂.2 ⟨j, hj, Set.mem_insert_of_mem _ rfl⟩) le_rfl)

omit [FiniteDimensional ℝ V] in
private lemma iSupIndep_comap_subtype {ι : Type*} {A : ι → Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hA : iSupIndep A) (P : Submodule ℂ (ℂ ⊗[ℝ] V)) :
    iSupIndep fun i ↦ (A i).comap P.subtype := by
  intro i
  rw [disjoint_iff_inf_le]
  intro x ⟨hx₁, hx₂⟩
  have hxO : (x : ℂ ⊗[ℝ] V) ∈ ⨆ j ≠ i, A j := by
    have hmap : P.subtype x ∈ (⨆ j ≠ i, (A j).comap P.subtype).map P.subtype :=
      Submodule.mem_map_of_mem hx₂
    simp_rw [Submodule.map_iSup, Submodule.map_comap_subtype] at hmap
    have hle : (⨆ (j : ι) (_ : j ≠ i), P ⊓ A j) ≤ ⨆ j ≠ i, A j :=
      iSup₂_le fun j hj ↦ le_iSup₂_of_le j hj inf_le_right
    exact hle hmap
  exact Subtype.ext ((disjoint_iff_inf_le.1 (hA i)) ⟨hx₁, hxO⟩)

private lemma aeval_eigenspace_apply {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T : Module.End K W) (p : K[X]) {c : K} {w : W} (hw : w ∈ Module.End.eigenspace T c) :
    Polynomial.aeval T p w = p.eval c • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial k a =>
    have hpow : (T ^ k) w = c ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
          Module.End.mem_eigenspace_iff.1 hw, smul_smul, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow, smul_smul, mul_comm]

private lemma aeval_mem_of_mapsTo {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {T : Module.End K W} {P : Submodule K W} (hP : ∀ u ∈ P, T u ∈ P) (p : K[X])
    {u : W} (hu : u ∈ P) : Polynomial.aeval T p u ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact P.add_mem hp hq
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    refine P.smul_mem a ?_
    induction k generalizing u with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hP _ (ih hu)

private lemma iSup_eigenspace_inf_eq_of_invariant (ω : SymplecticForm V)
    {f : QuadraticForm ℝ V} (hf : f.PosDef) {P : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hP : ∀ u ∈ P, complexSkewEnd ω f u ∈ P) :
    (⨆ μ ∈ symplecticEigenvalueSet ω f,
      (Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ)) ⊓ P) ⊔
        (Module.End.eigenspace (complexSkewEnd ω f) (-(Complex.I * (μ : ℂ))) ⊓ P)) = P := by
  set F := complexSkewEnd ω f
  classical
  obtain ⟨htop, heigs, _⟩ := complexSkewEnd_spectral_posDef hf
  let Λ : Finset ℂ := F.finite_hasEigenvalue.toFinset
  have hΛ : ⨆ lam ∈ Λ, Module.End.eigenspace F lam = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun lam ↦ ?_
    by_cases hlam : F.HasEigenvalue lam
    · exact le_iSup₂_of_le lam (F.finite_hasEigenvalue.mem_toFinset.mpr hlam) le_rfl
    · rw [not_not.mp (Module.End.hasEigenvalue_iff.not.mp hlam)]; exact bot_le
  refine le_antisymm (iSup₂_le fun _ _ ↦ sup_le inf_le_right inf_le_right) fun u hu ↦ ?_
  have hu_top : u ∈ ⨆ lam ∈ Λ, Module.End.eigenspace F lam := by rw [hΛ]; trivial
  rw [iSup_subtype'] at hu_top
  obtain ⟨c, hc_mem, hc_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hu_top
  have hu_eq : u = ∑ lam : Λ, c lam := by
    rw [← hc_sum, Finsupp.sum_fintype c (fun _ xi ↦ xi) (fun _ ↦ rfl)]
  have hcomp_mem : ∀ lam : Λ, c lam ∈ Module.End.eigenspace F lam.1 ⊓ P :=
    fun lam ↦ by
      refine ⟨hc_mem lam, ?_⟩
      let p : ℂ[X] := Lagrange.interpolate Λ id (fun z ↦ if z = lam.1 then (1 : ℂ) else 0)
      have hproj : Polynomial.aeval F p u = c lam := by
        calc Polynomial.aeval F p u
            = ∑ ν : Λ, Polynomial.aeval F p (c ν) := by
              conv_lhs => rw [hu_eq, map_sum]
          _ = ∑ ν : Λ, p.eval ν.1 • c ν :=
              Finset.sum_congr rfl fun ν _ ↦ aeval_eigenspace_apply F p (hc_mem ν)
          _ = ∑ ν : Λ, (if ν.1 = lam.1 then (1 : ℂ) else 0) • c ν :=
              Finset.sum_congr rfl fun ν _ ↦ by
                rw [show p.eval ν.1 = if ν.1 = lam.1 then (1 : ℂ) else 0 from
                  Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ν.2]
          _ = c lam := by
              rw [Finset.sum_eq_single lam]
              · simp
              · intro ν _ hν
                have hne : ν.1 ≠ lam.1 := Subtype.coe_ne_coe.mpr hν
                simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ lam) hnot
      rw [← hproj]
      exact aeval_mem_of_mapsTo hP p hu
  rw [hu_eq]
  refine Submodule.sum_mem _ fun lam _ ↦ ?_
  obtain ⟨μ, hμ, hpm⟩ := heigs lam.1 (F.finite_hasEigenvalue.mem_toFinset.mp lam.2)
  refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
  rcases hpm with h1 | h1
  · exact Submodule.mem_sup_left (h1 ▸ hcomp_mem lam)
  · exact Submodule.mem_sup_right (h1 ▸ hcomp_mem lam)

/-- **Statement-discrepancy counterexample for the backward direction of Proposition `lem4`
(`L504–520`)**: on `V = EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)` with
`stdSymplecticForm` and `f(q, p) = q 0 ^ 2 + p 0 ^ 2`, the 1-dimensional complex subspace
`P = span_ℂ {1 ⊗ (e₁, 0)}` decomposes trivially as the internal direct sum of `B_{iμ} ∩ P` over
symplectic eigenvalues `μ` (specifically `μ = 1` with `B_i = ⊤` and `B_i ∩ P = P`), yet `P` is
NOT `complexSkewEnd ω f`-invariant. -/
theorem lem4_backward_counterexample :
    let V := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
    let ω : SymplecticForm V := TauCeti.stdSymplecticForm
    let B₀ : LinearMap.BilinForm ℝ V :=
      (innerₗ (EuclideanSpace ℝ (Fin 1))).compl₁₂ (LinearMap.fst _ _ _)
          (LinearMap.fst _ _ _) +
        (innerₗ (EuclideanSpace ℝ (Fin 1))).compl₁₂ (LinearMap.snd _ _ _)
          (LinearMap.snd _ _ _)
    let f : QuadraticForm ℝ V := B₀.toQuadraticMap
    let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let P : Submodule ℂ (ℂ ⊗[ℝ] V) :=
      Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] (e₁, (0 : EuclideanSpace ℝ (Fin 1)))}
    f.PosDef ∧
      symplecticEigenvalueSet ω f = {1} ∧
      symplecticEigenspace ω f 1 = ⊤ ∧
      DirectSum.IsInternal (fun μ : symplecticEigenvalueSet ω f ↦
        (symplecticEigenspace ω f μ.1).comap P.subtype) ∧
      (⨆ μ ∈ symplecticEigenvalueSet ω f, symplecticEigenspace ω f μ ⊓ P) = P ∧
      ¬ ∀ u ∈ P, complexSkewEnd ω f u ∈ P := by
  intro V ω B₀ f e₁ P
  have hf_apply : ∀ u : V, f u = ⟪u.1, u.1⟫_ℝ + ⟪u.2, u.2⟫_ℝ := fun _ ↦ rfl
  have hf_pos : f.PosDef := fun u hu ↦ by
    rw [hf_apply]
    rcases ne_or_eq u.1 0 with hu1 | hu1
    · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 hu1) real_inner_self_nonneg
    · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg
        (real_inner_self_pos.2 fun h2 ↦ hu (Prod.ext hu1 h2))
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun u ↦ (-u.2, u.1)
      map_add' := fun u v ↦
        Prod.ext (PiLp.ext fun i ↦ by simp [PiLp.add_apply, PiLp.neg_apply, add_comm])
          (PiLp.ext fun i ↦ by simp [PiLp.add_apply])
      map_smul' := fun r u ↦
        Prod.ext (PiLp.ext fun i ↦ by simp [PiLp.smul_apply, PiLp.neg_apply])
          (PiLp.ext fun i ↦ by simp [PiLp.smul_apply]) }
  have hskew_lin : L = skewEnd ω f := by
    rw [eq_skewEnd_iff]
    intro v w
    have hA : assocForm f v w = ⟪v.1, w.1⟫_ℝ + ⟪v.2, w.2⟫_ℝ := by
      rw [assocForm_apply]
      have hB : B₀ v w = ⟪v.1, w.1⟫_ℝ + ⟪v.2, w.2⟫_ℝ := rfl
      have hBsymm : B₀ w v = B₀ v w := by
        change ⟪w.1, v.1⟫_ℝ + ⟪w.2, v.2⟫_ℝ = ⟪v.1, w.1⟫_ℝ + ⟪v.2, w.2⟫_ℝ
        rw [real_inner_comm w.1 v.1, real_inner_comm w.2 v.2]
      have hfB : ∀ z : V, f z = B₀ z z := fun _ ↦ rfl
      have hB_exp : B₀ (v + w) (v + w) = B₀ v v + B₀ v w + B₀ w v + B₀ w w := by
        change ⟪v.1 + w.1, v.1 + w.1⟫_ℝ + ⟪v.2 + w.2, v.2 + w.2⟫_ℝ =
          (⟪v.1, v.1⟫_ℝ + ⟪v.2, v.2⟫_ℝ) + (⟪v.1, w.1⟫_ℝ + ⟪v.2, w.2⟫_ℝ) +
            (⟪w.1, v.1⟫_ℝ + ⟪w.2, v.2⟫_ℝ) + (⟪w.1, w.1⟫_ℝ + ⟪w.2, w.2⟫_ℝ)
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_add_left, inner_add_right, inner_add_right]
        ring
      rw [hfB, hfB, hfB, hB_exp, hBsymm, hB]
      ring
    rw [hA]
    change TauCeti.stdSymplecticForm v (L w) = ⟪v.1, w.1⟫_ℝ + ⟪v.2, w.2⟫_ℝ
    rw [stdSymplecticForm_apply]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_neg_right,
      real_inner_comm w.1 v.1, real_inner_comm w.2 v.2]
    ring
  have hskew : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      skewEnd ω f u = (-u.2, u.1) := fun u ↦
    congrArg (fun M : Module.End ℝ V ↦ M u) hskew_lin.symm
  let x₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (e₁, 0)
  let y₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, e₁)
  have hx1 : skewEnd ω f x₀ = (1 : ℝ) • y₀ := by
    rw [hskew, one_smul]; exact Prod.ext (by simp [x₀, y₀]) rfl
  have hy1 : skewEnd ω f y₀ = -(1 : ℝ) • x₀ := by
    rw [hskew, neg_smul, one_smul]
    exact Prod.ext (by simp [x₀, y₀]) (by simp [x₀, y₀])
  have hpair := complexSkewEnd_mem_eigenspace_of_pair (ω := ω) (f := f) (μ := 1) hx1 hy1
  simp only [Complex.ofReal_one, mul_one] at hpair
  have hB1 : symplecticEigenspace ω f 1 = ⊤ := by
    rw [symplecticEigenspace_def, Complex.ofReal_one, mul_one, eq_top_iff]
    set vP := (1 : ℂ) ⊗ₜ[ℝ] x₀ - Complex.I ⊗ₜ[ℝ] y₀
    set vM := (1 : ℂ) ⊗ₜ[ℝ] x₀ + Complex.I ⊗ₜ[ℝ] y₀
    have hvP : vP ∈ Module.End.eigenspace (complexSkewEnd ω f) Complex.I ⊔
        Module.End.eigenspace (complexSkewEnd ω f) (-Complex.I) := Submodule.mem_sup_left hpair.1
    have hvM : vM ∈ Module.End.eigenspace (complexSkewEnd ω f) Complex.I ⊔
        Module.End.eigenspace (complexSkewEnd ω f) (-Complex.I) := Submodule.mem_sup_right hpair.2
    have hx₀_mem : (1 : ℂ) ⊗ₜ[ℝ] x₀ ∈
        Module.End.eigenspace (complexSkewEnd ω f) Complex.I ⊔
          Module.End.eigenspace (complexSkewEnd ω f) (-Complex.I) := by
      have h0 : (1 : ℂ) ⊗ₜ[ℝ] x₀ = (2 : ℂ)⁻¹ • (vP + vM) := by
        simp only [vP, vM, sub_add_add_cancel, ← two_smul ℂ, smul_smul]; norm_num
      rw [h0]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hvP hvM)
    have hy₀_mem : (1 : ℂ) ⊗ₜ[ℝ] y₀ ∈
        Module.End.eigenspace (complexSkewEnd ω f) Complex.I ⊔
          Module.End.eigenspace (complexSkewEnd ω f) (-Complex.I) := by
      have h1 : (1 : ℂ) ⊗ₜ[ℝ] y₀ = (Complex.I * (2 : ℂ)⁻¹) • (vP - vM) := by
        have hsub : vP - vM = (-(2 : ℂ)) • (Complex.I ⊗ₜ[ℝ] y₀) := by simp only [vP, vM]; module
        rw [hsub, smul_smul, show Complex.I * (2 : ℂ)⁻¹ * -(2 : ℂ) = -Complex.I by ring,
          neg_smul, TensorProduct.smul_tmul', smul_eq_mul, Complex.I_mul_I,
          TensorProduct.neg_tmul, neg_neg]
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvP hvM)
    have hc : ∀ (c : ℂ) (a : ℝ) (w : V),
        c ⊗ₜ[ℝ] (a • w) = (c * (a : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] w) := fun c a w ↦ by
      rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_comm,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hall : ∀ z : ℂ ⊗[ℝ] V, z ∈ Module.End.eigenspace (complexSkewEnd ω f) Complex.I ⊔
        Module.End.eigenspace (complexSkewEnd ω f) (-Complex.I) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c u =>
        dsimp only [V] at u
        have hu : u = u.1 0 • x₀ + u.2 0 • y₀ := by
          refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_) <;>
            fin_cases i <;>
            simp [x₀, y₀, e₁, PiLp.smul_apply, PiLp.single_eq_same]
        rw [hu, TensorProduct.tmul_add, hc, hc]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx₀_mem) (Submodule.smul_mem _ _ hy₀_mem)
      | add a b ha hb => exact Submodule.add_mem _ ha hb
    exact fun z _ ↦ hall z
  have hset : symplecticEigenvalueSet ω f = {1} := by
    ext μ
    simp only [mem_symplecticEigenvalueSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hE⟩
      obtain ⟨v, hv, hv0⟩ := hE.exists_hasEigenvector
      rw [Module.End.genEigenspace_one] at hv
      have htop : Module.End.eigenspace (complexSkewEnd ω f) Complex.I ⊔
          Module.End.eigenspace (complexSkewEnd ω f) (-Complex.I) = ⊤ := by
        simpa [symplecticEigenspace_def] using hB1
      by_contra hne1
      have hneI : Complex.I * (μ : ℂ) ≠ Complex.I := fun h ↦
        hne1 (by simpa using congrArg Complex.im h)
      have hneNI : Complex.I * (μ : ℂ) ≠ -Complex.I := fun h ↦ by
        have him := congrArg Complex.im h; simp at him; linarith
      have hle : (⊤ : Submodule ℂ (ℂ ⊗[ℝ] V)) ≤
          ⨆ (c : ℂ) (_ : c ≠ Complex.I * (μ : ℂ)),
            Module.End.eigenspace (complexSkewEnd ω f) c :=
        htop ▸ sup_le (le_iSup₂_of_le Complex.I hneI.symm le_rfl)
          (le_iSup₂_of_le (-Complex.I) hneNI.symm le_rfl)
      have hbot := disjoint_top.mp
        (((complexSkewEnd ω f).eigenspaces_iSupIndep (Complex.I * (μ : ℂ))).mono_right hle)
      have hv_mem : v ∈ Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ)) :=
        Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 (LinearMap.mem_ker.1 hv))
      rw [hbot] at hv_mem
      exact hv0 hv_mem
    · rintro rfl
      refine ⟨one_pos, (Submodule.ne_bot_iff _).2 ⟨(1 : ℂ) ⊗ₜ[ℝ] x₀ - Complex.I ⊗ₜ[ℝ] y₀, ?_, ?_⟩⟩
      · rw [Complex.ofReal_one, mul_one]
        exact Module.End.mem_genEigenspace_one.2 (Module.End.mem_eigenspace_iff.1 hpair.1)
      · intro h0
        have hre := congrArg (TauCeti.realPart V) h0
        simp only [map_sub, TauCeti.realPart_tmul, Complex.one_re, one_smul, Complex.I_re,
          zero_smul, sub_zero, map_zero] at hre
        have h1 : e₁ 0 = 0 := by simpa [x₀] using congrArg (fun p : V ↦ p.1 0) hre
        simp [e₁] at h1
  have hind : DirectSum.IsInternal (fun μ : symplecticEigenvalueSet ω f ↦
      (symplecticEigenspace ω f μ.1).comap P.subtype) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_comap_subtype (symplecticEigenspace_iSupIndep ω f) P, ?_⟩
    rw [eq_top_iff]
    intro u _
    refine Submodule.mem_iSup_of_mem ⟨1, by rw [hset]; rfl⟩ ?_
    simp [hB1]
  refine ⟨hf_pos, hset, hB1, hind, by rw [hset]; simp [hB1], fun hinv ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (hinv ((1 : ℂ) ⊗ₜ[ℝ] (e₁, 0)) (Submodule.subset_span rfl))
  have hre := congrArg (fun z ↦ (TauCeti.realPart V z).2 0) hc
  simp only [complexSkewEnd_tmul, hskew, neg_zero, TauCeti.realPart_tmul, Complex.one_re,
    one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hre
  have hzero : ((c.re • (e₁, (0 : EuclideanSpace ℝ (Fin 1)))).2).ofLp 0 = 0 := by
    change c.re * (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0
    simp
  rw [hzero] at hre
  simp [e₁, PiLp.single_eq_same] at hre

/-- **Proposition `lem4` forward direction (`L504–520`)**: if `f` is positive definite and `P` is a
`complexSkewEnd ω f`-invariant complex subspace of `ℂ ⊗[ℝ] V`, then `P` decomposes as the
internal direct sum of `symplecticEigenspace ω f μ ⊓ P` over the distinct positive symplectic
eigenvalues `μ ∈ symplecticEigenvalueSet ω f`. -/
theorem lem4_forward (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : f.PosDef)
    {P : Submodule ℂ (ℂ ⊗[ℝ] V)} (hP : ∀ u ∈ P, complexSkewEnd ω f u ∈ P) :
    DirectSum.IsInternal (fun μ : symplecticEigenvalueSet ω f ↦
      (symplecticEigenspace ω f μ.1).comap P.subtype) ∧
      (iSupIndep (fun μ : symplecticEigenvalueSet ω f ↦ symplecticEigenspace ω f μ.1 ⊓ P) ∧
        (⨆ μ ∈ symplecticEigenvalueSet ω f, symplecticEigenspace ω f μ ⊓ P) = P) := by
  have hsup := iSup_eigenspace_inf_eq_of_invariant ω hf hP
  have hsup_B : (⨆ μ ∈ symplecticEigenvalueSet ω f, symplecticEigenspace ω f μ ⊓ P) = P := by
    refine le_antisymm (iSup₂_le fun _ _ ↦ inf_le_right) ?_
    conv_lhs => rw [← hsup]
    refine iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ hμ ?_
    refine sup_le (inf_le_inf_right P ?_) (inf_le_inf_right P ?_) <;>
      · rw [symplecticEigenspace_def]; first | exact le_sup_left | exact le_sup_right
  have hind_B : iSupIndep (fun μ : symplecticEigenvalueSet ω f ↦ symplecticEigenspace ω f μ.1 ⊓ P)
    :=
    (symplecticEigenspace_iSupIndep ω f).mono fun _ ↦ inf_le_left
  have hind_int : DirectSum.IsInternal (fun μ : symplecticEigenvalueSet ω f ↦
      (symplecticEigenspace ω f μ.1).comap P.subtype) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_comap_subtype (symplecticEigenspace_iSupIndep ω f) P, ?_⟩
    apply Submodule.map_injective_of_injective P.subtype_injective
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    have hmap : (⨆ μ : symplecticEigenvalueSet ω f,
        ((symplecticEigenspace ω f μ.1).comap P.subtype).map P.subtype) =
        ⨆ μ ∈ symplecticEigenvalueSet ω f, symplecticEigenspace ω f μ ⊓ P := by
      simp_rw [Submodule.map_comap_subtype, inf_comm P]
      rw [iSup_subtype]
    rw [hmap, hsup_B]
  exact ⟨hind_int, hind_B, hsup_B⟩

/-- **Sharp repair of Proposition `lem4` (`L504–520`)**: a complex subspace `P ⊆ ℂ ⊗[ℝ] V` is
`complexSkewEnd ω f`-invariant if and only if it decomposes as the internal direct sum of
`(E_{iμ} ∩ P) ⊕ (E_{-iμ} ∩ P)` over the distinct symplectic eigenvalues `μ`. -/
theorem lem4_iff (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : f.PosDef)
    (P : Submodule ℂ (ℂ ⊗[ℝ] V)) :
    (∀ u ∈ P, complexSkewEnd ω f u ∈ P) ↔
      DirectSum.IsInternal (fun μ : symplecticEigenvalueSet ω f ↦
        ((Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ.1 : ℂ)) ⊓ P) ⊔
          (Module.End.eigenspace (complexSkewEnd ω f) (-(Complex.I * (μ.1 : ℂ))) ⊓ P)).comap
          P.subtype) := by
  set F := complexSkewEnd ω f
  constructor
  · intro hP
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · refine iSupIndep_comap_subtype ((symplecticEigenspace_iSupIndep ω f).mono fun μ ↦ ?_) P
      dsimp only
      rw [symplecticEigenspace_def]
      exact sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
    · apply Submodule.map_injective_of_injective P.subtype_injective
      rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
      have hmap : ∀ μ : symplecticEigenvalueSet ω f,
          (((Module.End.eigenspace F (Complex.I * (μ.1 : ℂ)) ⊓ P) ⊔
            (Module.End.eigenspace F (-(Complex.I * (μ.1 : ℂ))) ⊓ P)).comap P.subtype).map
            P.subtype =
          (Module.End.eigenspace F (Complex.I * (μ.1 : ℂ)) ⊓ P) ⊔
            (Module.End.eigenspace F (-(Complex.I * (μ.1 : ℂ))) ⊓ P) := fun μ ↦ by
        rw [Submodule.map_comap_subtype, inf_of_le_right]
        exact sup_le inf_le_right inf_le_right
      simp_rw [hmap, iSup_subtype]
      exact iSup_eigenspace_inf_eq_of_invariant ω hf hP
  · intro hind u hu
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hind
    have htop : (⨆ μ : symplecticEigenvalueSet ω f,
        (((Module.End.eigenspace F (Complex.I * (μ.1 : ℂ)) ⊓ P) ⊔
          (Module.End.eigenspace F (-(Complex.I * (μ.1 : ℂ))) ⊓ P)).comap P.subtype).map
          P.subtype) = P := by
      rw [← Submodule.map_iSup, hind.2, Submodule.map_top, Submodule.range_subtype]
    have hinv_piece : ∀ μ : symplecticEigenvalueSet ω f, ∀ w ∈
        (Module.End.eigenspace F (Complex.I * (μ.1 : ℂ)) ⊓ P) ⊔
          (Module.End.eigenspace F (-(Complex.I * (μ.1 : ℂ))) ⊓ P), F w ∈ P := by
      intro μ w hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add, Module.End.mem_eigenspace_iff.1 hw₁.1, Module.End.mem_eigenspace_iff.1 hw₂.1]
      exact P.add_mem (P.smul_mem _ hw₁.2) (P.smul_mem _ hw₂.2)
    have hsub : P ≤ Submodule.comap F P := by
      conv_lhs => rw [← htop]
      refine iSup_le fun μ w hw ↦ ?_
      rw [Submodule.map_comap_subtype, inf_of_le_right (sup_le inf_le_right inf_le_right)] at hw
      exact hinv_piece μ w hw
    exact hsub hu

end PropositionLem4

/-! ### 2. Commutator and Poisson Bracket (`lem5` + Remark) -/

section LemmaLem5

/-- **Lemma `lem5` (`L523–528`)**: for quadratic forms `f, g` on `(V, ω)`, `skewEnd ω f` and
`skewEnd ω g` commute if and only if `ω.poissonBracket f g = 0`. -/
theorem lem5 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f g : QuadraticForm ℝ V) :
    Commute (skewEnd ω f) (skewEnd ω g) ↔ ω.poissonBracket f g = 0 :=
  commute_skewEnd_iff_poissonBracket ω f g

/-- Algebraic form of Lemma `lem5` using `ω.quadraticPoissonBracket` without norm assumptions. -/
theorem lem5_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f g : QuadraticForm ℝ V) :
    Commute (skewEnd ω f) (skewEnd ω g) ↔ ω.quadraticPoissonBracket f g = 0 :=
  commute_skewEnd_iff_quadraticPoissonBracket ω f g

/-- **Remark to Lemma `lem5` (`L529–530`)**: on `Fin n ⊕ Fin n → ℝ` with `matrixSymplecticForm n`,
for symmetric matrices `M_A, M_B`, `[J M_A, J M_B] = 0` iff the corresponding quadratic forms
Poisson-commute. -/
theorem lem5_matrix_remark (n : ℕ) {M_A M_B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : M_A.IsSymm) (hB : M_B.IsSymm) :
    Commute (Matrix.symplecticJ n * M_A) (Matrix.symplecticJ n * M_B) ↔
      (matrixSymplecticForm n).quadraticPoissonBracket
        M_A.toBilin'.toQuadraticMap M_B.toBilin'.toQuadraticMap = 0 := by
  have hneg : ∀ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      (-M).mulVecLin = -M.mulVecLin := fun M ↦ by ext x i; simp
  rw [← lem5_quadratic (matrixSymplecticForm n), skewEnd_toMatrix_eq n hA,
    skewEnd_toMatrix_eq n hB, hneg, hneg]
  simp only [Commute.neg_left_iff, Commute.neg_right_iff]
  constructor
  · intro h
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h.eq]
  · intro h
    rw [Commute, SemiconjBy] at h ⊢
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul,
      ← Matrix.mulVecLin_mul] at h
    ext i j
    have h' := congrArg (fun L : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) ↦
      L (Pi.single j 1) i) h
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] at h'
    exact h'

end LemmaLem5

/-! ### 3. Simultaneous Williamson Diagonalization (`simulcor` and `simul`) -/

section SimultaneousPosDef

/-- Reconstructs the Williamson quadratic-form expansion from the `skewEnd` action on a
Darboux basis. -/
theorem quadraticForm_eq_of_darbouxBasis_skewEnd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V} {n : ℕ}
    {b : Basis (Fin n × Fin 2) ℝ V} (hb : ω.IsDarbouxBasis b) {μ : Fin n → ℝ}
    (hact : ∀ j, skewEnd ω f (b (j, 0)) = μ j • b (j, 1) ∧
      skewEnd ω f (b (j, 1)) = -μ j • b (j, 0)) (v : V) :
    f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2) := by
  have hf_eq : f = ∑ j, (2 * μ j) • elliptic b j := by
    refine ω.hamiltonianEnd_injective (b.ext fun ⟨j, a⟩ ↦ ?_)
    have h0 : ω.hamiltonianEnd f (b (j, 0)) = -(2 * μ j) • b (j, 1) := by
      have hs := (hact j).1
      rw [skewEnd_def, LinearMap.smul_apply] at hs
      calc ω.hamiltonianEnd f (b (j, 0))
          = (-2 : ℝ) • (-(2⁻¹ : ℝ) • ω.hamiltonianEnd f (b (j, 0))) := by
            rw [smul_smul]; norm_num
        _ = (-2 : ℝ) • (μ j • b (j, 1)) := by rw [hs]
        _ = -(2 * μ j) • b (j, 1) := by rw [smul_smul]; congr 1; ring
    have h1 : ω.hamiltonianEnd f (b (j, 1)) = (2 * μ j) • b (j, 0) := by
      have hs := (hact j).2
      rw [skewEnd_def, LinearMap.smul_apply] at hs
      calc ω.hamiltonianEnd f (b (j, 1))
          = (-2 : ℝ) • (-(2⁻¹ : ℝ) • ω.hamiltonianEnd f (b (j, 1))) := by
            rw [smul_smul]; norm_num
        _ = (-2 : ℝ) • (-μ j • b (j, 0)) := by rw [hs]
        _ = (2 * μ j) • b (j, 0) := by rw [smul_smul]; congr 1; ring
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [hb.hamiltonianEnd_sum_smul_elliptic_apply_fst, h0]
    · rw [hb.hamiltonianEnd_sum_smul_elliptic_apply_snd, h1]
  conv_lhs => rw [hf_eq]
  simp only [sum_apply, smul_apply, elliptic_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Unified simultaneous Williamson diagonalization for an arbitrary Poisson-commuting family `T`
of quadratic forms commuting with at least one positive definite quadratic form `h₀`. -/
theorem simultaneous_williamson_of_posDef_commute {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V) {h₀ : QuadraticForm ℝ V}
    (hh₀ : h₀.PosDef) (T : ι → QuadraticForm ℝ V)
    (hcomm₀ : ∀ i, ω.quadraticPoissonBracket h₀ (T i) = 0)
    (hcomm : ∀ i j, ω.quadraticPoissonBracket (T i) (T j) = 0) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : ι → Fin n → ℝ),
      ω.IsDarbouxBasis b ∧
      (∀ i j, μ i j = T i (b (j, 0))) ∧
      (∀ i j, skewEnd ω (T i) (b (j, 0)) = μ i j • b (j, 1) ∧
        skewEnd ω (T i) (b (j, 1)) = -μ i j • b (j, 0)) ∧
      (∀ i v, T i v = ∑ j, μ i j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner u v := QuadraticMap.polar h₀ u v
      conj_inner_symm u v := by simp [QuadraticMap.polar_comm]
      re_inner_nonneg v := by
        simpa [QuadraticMap.polar_self] using mul_nonneg zero_le_two (hh₀.nonneg v)
      add_left u v w := QuadraticMap.polar_add_left h₀ u v w
      smul_left u v r := by simp [QuadraticMap.polar_smul_left]
      definite v hv := hh₀.anisotropic v (by simpa [QuadraticMap.polar_self] using hv) }
  let _ := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ u v : V, @inner ℝ V _ u v = QuadraticMap.polar h₀ u v := fun _ _ ↦ rfl
  have hskew_ω : ∀ x y : V, ω.toBilinForm x y = -ω.toBilinForm y x := fun x y ↦ by
    change ω x y = -ω y x
    exact (ω.neg_eq y x).symm
  have happly : ∀ (q : QuadraticForm ℝ V) (x y : V),
      ω.toBilinForm (ω.hamiltonianEnd q x) y = QuadraticMap.polar q x y := fun q x y ↦
    ω.apply_hamiltonianEnd q x y
  have hJ := ω.compatible_polarComplexStructure
  have hcomm_inner : ∀ i : ι, Commute (ω.hamiltonianEnd (T i)) ω.innerOperator := fun i ↦ by
    have hg_comm := ω.quadraticPoissonBracket_eq_zero_iff.1 (hcomm₀ i)
    rw [Commute, SemiconjBy]
    refine LinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    simp only [mul_apply_eq_comp]
    have hskew_g : ∀ x y : V,
        @inner ℝ V _ (ω.hamiltonianEnd (T i) x) y =
          -@inner ℝ V _ x (ω.hamiltonianEnd (T i) y) := fun x y ↦ by
      rw [hinner, hinner, ← happly h₀, ← mul_apply_eq_comp,
        LinearMap.congr_fun hg_comm.eq x, mul_apply_eq_comp, happly (T i),
        QuadraticMap.polar_comm, ← happly (T i), hskew_ω, happly h₀]
    rw [hskew_g, ω.inner_innerOperator_apply, ω.inner_innerOperator_apply]
    beta_reduce
    rw [happly (T i), QuadraticMap.polar_comm, ← happly (T i), hskew_ω, neg_neg]
  have hJ_fam : ∀ i : ι,
      IsComplexLinearMap ω.polarComplexStructure ω.polarComplexStructure
        (ω.hamiltonianEnd (T i)) := fun i ↦ by
    have hcomm_gram :
        Commute (ω.hamiltonianEnd (T i)) (ω.innerOperator.adjoint ∘ₗ ω.innerOperator) := by
      rw [ω.adjoint_innerOperator, LinearMap.neg_comp, ← Module.End.mul_eq_comp]
      exact ((hcomm_inner i).mul_right (hcomm_inner i)).neg_right
    have hcomm_abs := LinearMap.commute_operatorAbs_of_commute hcomm_gram
    rw [isComplexLinearMap_iff_apply]
    intro v
    have hsurj : Function.Surjective ω.innerOperator.operatorAbs := by
      rw [← LinearMap.range_eq_top, LinearMap.range_operatorAbs,
        LinearMap.ker_eq_bot.mpr ω.innerOperator_injective, Submodule.bot_orthogonal_eq_top]
    obtain ⟨w, rfl⟩ := hsurj v
    calc ω.hamiltonianEnd (T i) (ω.polarComplexStructure (ω.innerOperator.operatorAbs w))
        = ω.hamiltonianEnd (T i) (ω.innerOperator w) := by
          rw [ω.polarComplexStructure_apply_operatorAbs]
      _ = ω.innerOperator (ω.hamiltonianEnd (T i) w) :=
          LinearMap.congr_fun (hcomm_inner i).eq w
      _ = ω.polarComplexStructure (ω.innerOperator.operatorAbs (ω.hamiltonianEnd (T i) w)) :=
          (ω.polarComplexStructure_apply_operatorAbs _).symm
      _ = ω.polarComplexStructure (ω.hamiltonianEnd (T i) (ω.innerOperator.operatorAbs w)) :=
          congrArg ω.polarComplexStructure (by
            simpa [mul_apply_eq_comp] using LinearMap.congr_fun hcomm_abs.eq.symm w)
  obtain ⟨n, b, c, hb, -, hc⟩ :=
    TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq_of_skewAdjoint hJ
      (fun i ↦ ω.hamiltonianEnd (T i))
      (fun i j _ ↦ ω.quadraticPoissonBracket_eq_zero_iff.1 (hcomm i j))
      (fun i ↦ ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra (T i)) hJ_fam
  let μ : ι → Fin n → ℝ := fun i j ↦ T i (b (j, 0))
  have hre : ∀ i (j : Fin n), (c i j).re = 0 := fun i j ↦ by
    have h₁ := ω.apply_hamiltonianEnd (T i) (b (j, 0)) (b (j, 1))
    have h₂ := ω.apply_hamiltonianEnd (T i) (b (j, 1)) (b (j, 0))
    rw [(hc i j).1] at h₁
    rw [(hc i j).2, QuadraticMap.polar_comm, ← h₁] at h₂
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hb.apply_fst_snd, hb.apply_snd_snd, hb.apply_snd_fst, hb.apply_fst_fst] at h₂
    simp at h₂
    linarith
  have him : ∀ i (j : Fin n), -(c i j).im = 2 * μ i j := fun i j ↦ by
    have h := ω.apply_hamiltonianEnd (T i) (b (j, 0)) (b (j, 0))
    rw [(hc i j).1, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hb.apply_fst_fst, hb.apply_snd_fst] at h
    simpa [μ] using h
  have hskew_j : ∀ i (j : Fin n),
      skewEnd ω (T i) (b (j, 0)) = μ i j • b (j, 1) ∧
        skewEnd ω (T i) (b (j, 1)) = -μ i j • b (j, 0) := fun i j ↦ by
    have hci : (c i j).im = -(2 * μ i j) := neg_eq_iff_eq_neg.mp (him i j)
    have hham0 : ω.hamiltonianEnd (T i) (b (j, 0)) = -(2 * μ i j) • b (j, 1) := by
      rw [(hc i j).1, hre i j, zero_smul, zero_add, hci]
    have hham1 : ω.hamiltonianEnd (T i) (b (j, 1)) = (2 * μ i j) • b (j, 0) := by
      rw [(hc i j).2, hre i j, zero_smul, add_zero, him i j]
    rw [skewEnd_def]
    constructor
    · rw [LinearMap.smul_apply, hham0, smul_smul]; congr 1; ring
    · rw [LinearMap.smul_apply, hham1, smul_smul]; congr 1; ring
  exact ⟨n, b, μ, hb, fun _ _ ↦ rfl, hskew_j,
    fun i ↦ quadraticForm_eq_of_darbouxBasis_skewEnd hb (hskew_j i)⟩

/-- **Corollary `simulcor` (`L592–594`)**: for an arbitrary (possibly infinite) set `ℱ` of
positive definite quadratic forms on `(V, ω)` that pairwise Poisson-commute, there exists a
single Darboux basis `b` simultaneously Williamson-diagonalizing every `f ∈ ℱ`. -/
theorem simultaneous_williamson_family_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (ℱ : Set (QuadraticForm ℝ V))
    (hpos : ∀ f ∈ ℱ, f.PosDef)
    (hcomm : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ω.quadraticPoissonBracket f g = 0) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : QuadraticForm ℝ V → Fin n → ℝ),
      ω.IsDarbouxBasis b ∧
      ∀ f ∈ ℱ,
        (∀ j, 0 < μ f j) ∧
        (∀ j,
          skewEnd ω f (b (j, 0)) = μ f j • b (j, 1) ∧
          skewEnd ω f (b (j, 1)) = -μ f j • b (j, 0)) ∧
        (∀ v, f v = ∑ j, μ f j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  classical
  by_cases hne : ℱ.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    obtain ⟨n, b, μ₀, hb, hμ_eq, hact, hquad⟩ :=
      simultaneous_williamson_of_posDef_commute ω (hpos f₀ hf₀) (fun g : ℱ ↦ g.1)
        (fun g ↦ hcomm f₀ hf₀ g.1 g.2) (fun g₁ g₂ ↦ hcomm g₁.1 g₁.2 g₂.1 g₂.2)
    refine ⟨n, b, fun f j ↦ if hf : f ∈ ℱ then μ₀ ⟨f, hf⟩ j else 0, hb, fun f hf ↦ ?_⟩
    have hμ_val : ∀ j, (if h : f ∈ ℱ then μ₀ ⟨f, h⟩ j else 0) = μ₀ ⟨f, hf⟩ j := fun j ↦ by
      split_ifs; rfl
    simp_rw [hμ_val]
    refine ⟨fun j ↦ ?_, hact ⟨f, hf⟩, hquad ⟨f, hf⟩⟩
    rw [hμ_eq ⟨f, hf⟩ j]
    exact hpos f hf _ (b.ne_zero _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨n, b, hb⟩ := TauCeti.SymplecticForm.exists_isDarbouxBasis ω
    exact ⟨n, b, fun _ _ ↦ 1, hb, fun f hf ↦ by simp [hne] at hf⟩

/-- `poissonBracket` version of Corollary `simulcor` (`L592–594`) on normed spaces. -/
theorem simultaneous_williamson_family_posDef_poissonBracket {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (ℱ : Set (QuadraticForm ℝ V)) (hpos : ∀ f ∈ ℱ, f.PosDef)
    (hcomm : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ω.poissonBracket f g = 0) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : QuadraticForm ℝ V → Fin n → ℝ),
      ω.IsDarbouxBasis b ∧
      ∀ f ∈ ℱ,
        (∀ j, 0 < μ f j) ∧
        (∀ j,
          skewEnd ω f (b (j, 0)) = μ f j • b (j, 1) ∧
          skewEnd ω f (b (j, 1)) = -μ f j • b (j, 0)) ∧
        (∀ v, f v = ∑ j, μ f j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) :=
  simultaneous_williamson_family_posDef ω ℱ hpos fun f hf g hg ↦
    (lem5_quadratic ω f g).1 ((lem5 ω f g).2 (hcomm f hf g hg))

private lemma posDef_toBilin'_toQuadraticMap {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) : M.toBilin'.toQuadraticMap.PosDef := by
  intro v hv
  rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
  simpa using hM.dotProduct_mulVec_pos hv

/-- Extracts the symplectic change-of-basis matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ` from a
Darboux basis `b` of `(Fin n ⊕ Fin n → ℝ, matrixSymplecticForm n)` and relates quadratic-form
diagonalization to `Sᵀ * M * S = Matrix.williamsonDiag d`. -/
theorem symplecticMatrix_of_darbouxBasis {n m : ℕ}
    (b : Basis (Fin m × Fin 2) ℝ (Fin n ⊕ Fin n → ℝ))
    (hb : (matrixSymplecticForm n).IsDarbouxBasis b) :
    ∃ hmn : m = n,
      let b' := b.reindex ((finCongr hmn).prodCongr (Equiv.refl (Fin 2)))
      let c := b'.reindex (darbouxSumEquiv n).symm
      let S := (Pi.basisFun ℝ (Fin n ⊕ Fin n)).toMatrix c
      S ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
        ∀ (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (d : Fin n → ℝ),
          M.IsSymm →
          (∀ v, M.toBilin'.toQuadraticMap v =
            ∑ j, d j * (b'.repr v (j, 0) ^ 2 + b'.repr v (j, 1) ^ 2)) →
          Sᵀ * M * S = Matrix.williamsonDiag d := by
  have hcard : m = n := by
    have hc : Fintype.card (Fin m × Fin 2) = Fintype.card (Fin n ⊕ Fin n) := by
      rw [← finrank_eq_card_basis b, Module.finrank_pi_fintype, Fintype.card_sum]; simp
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hc
    omega
  subst hcard
  let b' := b.reindex ((finCongr rfl).prodCongr (Equiv.refl (Fin 2)))
  let c := b'.reindex (darbouxSumEquiv m).symm
  let p := Pi.basisFun ℝ (Fin m ⊕ Fin m)
  let S := p.toMatrix c
  have hb_eq : b' = b := by ext ⟨j, a⟩; simp [b']
  have hb' : (matrixSymplecticForm m).IsDarbouxBasis b' := hb_eq ▸ hb
  have hS_unit : IsUnit S := ⟨⟨S, c.toMatrix p, by simp [S], by simp [S]⟩, rfl⟩
  have hSc : ∀ x, S *ᵥ p x = c x := fun x ↦ by
    ext i
    simp only [p, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply, S,
      Basis.toMatrix_apply, Pi.basisFun_repr]
  have hmap_eq : (p.map (matrixLinearEquiv S hS_unit)).reindex (darbouxSumEquiv m) = b' := by
    ext ⟨j, a⟩
    simp only [Basis.reindex_apply, Basis.map_apply, matrixLinearEquiv_apply,
      hSc ((darbouxSumEquiv m).symm (j, a)), c, Equiv.symm_apply_apply]
  have hS_symp : S ∈ Matrix.symplecticGroup (Fin m) ℝ := by
    rw [mem_symplecticGroup_iff_isDarbouxBasis_cols m S hS_unit, hmap_eq]; exact hb'
  refine ⟨rfl, hS_symp, fun M d hMsymm hM_quad ↦ ?_⟩
  have hassoc : ∀ u w, assocForm M.toBilin'.toQuadraticMap u w =
      ∑ j, d j * (b'.repr u (j, 0) * b'.repr w (j, 0) +
        b'.repr u (j, 1) * b'.repr w (j, 1)) := fun u w ↦ by
    rw [assocForm_apply, hM_quad (u + w), hM_quad u, hM_quad w]
    simp only [map_add, Finsupp.coe_add, Pi.add_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbilin : ∀ u w, M.toBilin' u w = assocForm M.toBilin'.toQuadraticMap u w := fun u w ↦ by
    rw [assocForm_apply]
    have hsymm : M.toBilin' w u = M.toBilin' u w := by
      rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm.eq, dotProduct_comm]
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply, hsymm]
    ring
  ext x y
  have hentry : (Sᵀ * M * S) x y = M.toBilin' (c x) (c y) := by
    rw [Matrix.toBilin'_apply', ← hSc x, ← hSc y]
    calc (Sᵀ * M * S) x y
        = (p x) ⬝ᵥ ((Sᵀ * M * S) *ᵥ p y) := by
          simp only [p, Pi.basisFun_apply, Matrix.mulVec_single_one, single_one_dotProduct,
            Matrix.col_apply]
      _ = (S *ᵥ p x) ⬝ᵥ (M *ᵥ (S *ᵥ p y)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hentry, hbilin, hassoc]
  rcases x with i | i <;> rcases y with j | j <;>
    by_cases hij : i = j <;> simp [c, b', Matrix.williamsonDiag_def, hij, Finsupp.single_apply]

/-- Matrix version of Corollary `simulcor` (`L592–594`): an arbitrary set `ℱ` of `2n × 2n`
positive definite matrices satisfying `[J A, J B] = 0` for all `A, B ∈ ℱ` is simultaneously
Williamson-diagonalizable by a single symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem simultaneous_williamson_family_posDef_matrix (n : ℕ)
    (ℱ : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) (hpos : ∀ A ∈ ℱ, A.PosDef)
    (hcomm : ∀ A ∈ ℱ, ∀ B ∈ ℱ,
      Commute (Matrix.symplecticJ n * A) (Matrix.symplecticJ n * B)) :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ,
      ∃ μ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → Fin n → ℝ,
        ∀ A ∈ ℱ, (∀ j, 0 < μ A j) ∧ Sᵀ * A * S = Matrix.williamsonDiag (μ A) := by
  let ℱq : Set (QuadraticForm ℝ (Fin n ⊕ Fin n → ℝ)) :=
    (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ A.toBilin'.toQuadraticMap) '' ℱ
  have hpos_q : ∀ f ∈ ℱq, f.PosDef := by
    rintro _ ⟨A, hA, rfl⟩; exact posDef_toBilin'_toQuadraticMap (hpos A hA)
  have hcomm_q : ∀ f ∈ ℱq, ∀ g ∈ ℱq,
      (matrixSymplecticForm n).quadraticPoissonBracket f g = 0 := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact (lem5_matrix_remark n (hpos A hA).isHermitian.isSymm
      (hpos B hB).isHermitian.isSymm).1 (hcomm A hA B hB)
  obtain ⟨m, b, μq, hb, hdiag⟩ :=
    simultaneous_williamson_family_posDef (matrixSymplecticForm n) ℱq hpos_q hcomm_q
  obtain ⟨rfl, hS_symp, hS_eq⟩ := symplecticMatrix_of_darbouxBasis b hb
  refine ⟨_, hS_symp, fun A j ↦ μq A.toBilin'.toQuadraticMap j, fun A hA ↦ ?_⟩
  obtain ⟨hμpos, _, hquad⟩ := hdiag A.toBilin'.toQuadraticMap ⟨A, hA, rfl⟩
  exact ⟨hμpos, hS_eq A (μq A.toBilin'.toQuadraticMap) (hpos A hA).isHermitian.isSymm hquad⟩

/-- **Sign discrepancy in Theorem `simul` (`L532–539`)**: with the paper's conventions
`ω(x_j, y_j) = 1` and `A(v, w) = ω(v, F w)`, one cannot simultaneously have `F x_j = -μ_j y_j`
and `f(v) = ∑ μ_j (s_j^2 + t_j^2)` with `μ_j > 0` when `0 < n` (the actual sign is
`F x_j = μ_j y_j`, while `hamEnd ω f = -F` satisfies `hamEnd ω f x_j = -μ_j y_j`). -/
theorem simul_sign_discrepancy {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V) {n : ℕ} (hn : 0 < n)
    (b : Basis (Fin n × Fin 2) ℝ V) (hb : ω.IsDarbouxBasis b) (μ : Fin n → ℝ)
    (hμ : ∀ j, 0 < μ j)
    (hneg : ∀ j, skewEnd ω f (b (j, 0)) = -μ j • b (j, 1))
    (hf : ∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) : False := by
  let j0 : Fin n := ⟨0, hn⟩
  have h1 : f (b (j0, 0)) = -μ j0 := by
    rw [← assocForm_self f (b (j0, 0)), ← apply_skewEnd ω f, hneg j0]
    have hsmul : ω (b (j0, 0)) ((-μ j0) • b (j0, 1)) = (-μ j0) * ω (b (j0, 0)) (b (j0, 1)) :=
      map_smul (ω.toBilinForm (b (j0, 0))) _ _
    have h12 : ω.toBilinForm (b (j0, 0)) (b (j0, 1)) = 1 := by simp [hb.apply_fst_snd]
    beta_reduce at hsmul h12 ⊢
    rw [hsmul, h12, mul_one]
  have h2 : f (b (j0, 0)) = μ j0 := by
    rw [hf, Finset.sum_eq_single j0]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  linarith [hμ j0]

/-- **Theorem `simul` (`L532–543`, repaired sign)**: two positive definite quadratic forms `f, g`
on `(V, ω)` Poisson-commute if and only if they are simultaneously Williamson-diagonalizable in a
Darboux basis `b`. -/
theorem simultaneous_williamson_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f g : QuadraticForm ℝ V}
    (hf : f.PosDef) (hg : g.PosDef) :
    ω.quadraticPoissonBracket f g = 0 ↔
      ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ γ : Fin n → ℝ),
        ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧ (∀ j, 0 < γ j) ∧
        (∀ j,
          skewEnd ω f (b (j, 0)) = μ j • b (j, 1) ∧
          skewEnd ω f (b (j, 1)) = -μ j • b (j, 0) ∧
          skewEnd ω g (b (j, 0)) = γ j • b (j, 1) ∧
          skewEnd ω g (b (j, 1)) = -γ j • b (j, 0)) ∧
        (∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) ∧
        (∀ v, g v = ∑ j, γ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  constructor
  · intro hcomm
    have hfam_pos : ∀ h ∈ ({f, g} : Set (QuadraticForm ℝ V)), h.PosDef := by
      rintro h (rfl | rfl) <;> assumption
    have hfam_comm : ∀ h₁ ∈ ({f, g} : Set (QuadraticForm ℝ V)),
        ∀ h₂ ∈ ({f, g} : Set (QuadraticForm ℝ V)), ω.quadraticPoissonBracket h₁ h₂ = 0 := by
      rintro h₁ (rfl | rfl) h₂ (rfl | rfl)
      · exact ω.quadraticPoissonBracket_eq_zero_iff.2 (Commute.refl _)
      · exact hcomm
      · rw [← ω.neg_quadraticPoissonBracket, hcomm, neg_zero]
      · exact ω.quadraticPoissonBracket_eq_zero_iff.2 (Commute.refl _)
    obtain ⟨n, b, μ, hb, hdiag⟩ :=
      simultaneous_williamson_family_posDef ω {f, g} hfam_pos hfam_comm
    obtain ⟨hμpos, hμskew, hf_eq⟩ := hdiag f (by simp)
    obtain ⟨hγpos, hγskew, hg_eq⟩ := hdiag g (by simp)
    exact ⟨n, b, μ f, μ g, hb, hμpos, hγpos,
      fun j ↦ ⟨(hμskew j).1, (hμskew j).2, (hγskew j).1, (hγskew j).2⟩, hf_eq, hg_eq⟩
  · rintro ⟨n, b, μ, γ, _, _, _, hact, _, _⟩
    rw [← lem5_quadratic ω f g, Commute, SemiconjBy]
    refine b.ext fun ⟨j, a⟩ ↦ ?_
    simp only [mul_apply_eq_comp]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [(hact j).1, (hact j).2.2.1, map_smul, map_smul, (hact j).2.2.2, (hact j).2.1,
        smul_smul, smul_smul]; congr 1; ring
    · rw [(hact j).2.1, (hact j).2.2.2, map_smul, map_smul, (hact j).2.2.1, (hact j).1,
        smul_smul, smul_smul]; congr 1; ring

/-- `hamEnd` (paper's `G = -F`) and `poissonBracket` version of Theorem `simul` (`L532–543`),
matching `G x_j = -μ_j y_j` and `G y_j = μ_j x_j`. -/
theorem simultaneous_williamson_posDef_hamEnd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {f g : QuadraticForm ℝ V} (hf : f.PosDef) (hg : g.PosDef) :
    ω.poissonBracket f g = 0 ↔
      ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ γ : Fin n → ℝ),
        ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧ (∀ j, 0 < γ j) ∧
        (∀ j,
          hamEnd ω f (b (j, 0)) = -μ j • b (j, 1) ∧
          hamEnd ω f (b (j, 1)) = μ j • b (j, 0) ∧
          hamEnd ω g (b (j, 0)) = -γ j • b (j, 1) ∧
          hamEnd ω g (b (j, 1)) = γ j • b (j, 0)) ∧
        (∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) ∧
        (∀ v, g v = ∑ j, γ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  have hpb : ω.poissonBracket f g = 0 ↔ ω.quadraticPoissonBracket f g = 0 := by
    rw [← lem5 ω f g, lem5_quadratic ω f g]
  rw [hpb, simultaneous_williamson_posDef ω hf hg]
  constructor <;> rintro ⟨n, b, μ, γ, hb, hμ, hγ, hact, hf_eq, hg_eq⟩ <;>
    refine ⟨n, b, μ, γ, hb, hμ, hγ, fun j ↦ ?_, hf_eq, hg_eq⟩
  · simp only [hamEnd_eq_neg_skewEnd, LinearMap.neg_apply, (hact j).1, (hact j).2.1,
      (hact j).2.2.1, (hact j).2.2.2, neg_smul, neg_neg, true_and]
  · simp only [hamEnd_eq_neg_skewEnd, LinearMap.neg_apply, neg_eq_iff_eq_neg,
      neg_smul, neg_neg] at hact
    simpa only [neg_smul] using hact j

/-- Simultaneous Williamson congruence by a symplectic matrix `S` implies `[J M_A, J M_B] = 0`. -/
theorem commute_symplecticJ_mul_of_williamsonDiag {n : ℕ}
    {M_A M_B S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {μ γ : Fin n → ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hSA : Sᵀ * M_A * S = Matrix.williamsonDiag μ)
    (hSB : Sᵀ * M_B * S = Matrix.williamsonDiag γ) :
    Commute (Matrix.symplecticJ n * M_A) (Matrix.symplecticJ n * M_B) := by
  have hS_mul : S * Matrix.symplecticJ n * Sᵀ = Matrix.symplecticJ n :=
    Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hS
  have hS_unit : IsUnit S.det := SymplecticGroup.symplectic_det hS
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hST_unit : IsUnit Sᵀ.det := by rw [Matrix.det_transpose]; exact hS_unit
  have hSTT : Sᵀ * (Sᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Sᵀ hST_unit
  have hST'T : (Sᵀ)⁻¹ * Sᵀ = 1 := Matrix.nonsing_inv_mul Sᵀ hST_unit
  have hA_eq : M_A = (Sᵀ)⁻¹ * Matrix.williamsonDiag μ * S⁻¹ := by
    rw [← hSA, Matrix.mul_assoc, Matrix.mul_assoc, hSS, Matrix.mul_one, ← Matrix.mul_assoc,
      hST'T, Matrix.one_mul]
  have hB_eq : M_B = (Sᵀ)⁻¹ * Matrix.williamsonDiag γ * S⁻¹ := by
    rw [← hSB, Matrix.mul_assoc, Matrix.mul_assoc, hSS, Matrix.mul_one, ← Matrix.mul_assoc,
      hST'T, Matrix.one_mul]
  have hconj : ∀ d : Fin n → ℝ,
      Matrix.symplecticJ n * ((Sᵀ)⁻¹ * Matrix.williamsonDiag d * S⁻¹) =
        S * (Matrix.symplecticJ n * Matrix.williamsonDiag d) * S⁻¹ := fun d ↦ by
    calc Matrix.symplecticJ n * ((Sᵀ)⁻¹ * Matrix.williamsonDiag d * S⁻¹)
        = (S * Matrix.symplecticJ n * Sᵀ) * ((Sᵀ)⁻¹ * Matrix.williamsonDiag d * S⁻¹) := by
          rw [hS_mul]
      _ = S * Matrix.symplecticJ n * (Sᵀ * (Sᵀ)⁻¹) * Matrix.williamsonDiag d * S⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = S * (Matrix.symplecticJ n * Matrix.williamsonDiag d) * S⁻¹ := by
          rw [hSTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hcomm_D : Commute (Matrix.symplecticJ n * Matrix.williamsonDiag μ)
      (Matrix.symplecticJ n * Matrix.williamsonDiag γ) := by
    have hDmul : Matrix.williamsonDiag μ * Matrix.williamsonDiag γ =
        Matrix.williamsonDiag γ * Matrix.williamsonDiag μ := by
      rw [Matrix.williamsonDiag_mul, Matrix.williamsonDiag_mul]
      congr 1; ext i; exact mul_comm _ _
    have hJμ := (Matrix.commute_williamsonDiag_symplecticJ μ).eq
    have hJγ := (Matrix.commute_williamsonDiag_symplecticJ γ).eq
    rw [Commute, SemiconjBy]
    calc (Matrix.symplecticJ n * Matrix.williamsonDiag μ) *
          (Matrix.symplecticJ n * Matrix.williamsonDiag γ)
        = Matrix.symplecticJ n * ((Matrix.williamsonDiag μ * Matrix.symplecticJ n) *
            Matrix.williamsonDiag γ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.symplecticJ n * (Matrix.symplecticJ n * (Matrix.williamsonDiag γ *
            Matrix.williamsonDiag μ)) := by rw [hJμ, Matrix.mul_assoc, hDmul]
      _ = Matrix.symplecticJ n * (Matrix.symplecticJ n * Matrix.williamsonDiag γ *
            Matrix.williamsonDiag μ) := by
          rw [← Matrix.mul_assoc (Matrix.symplecticJ n) (Matrix.williamsonDiag γ)]
      _ = (Matrix.symplecticJ n * Matrix.williamsonDiag γ) *
            (Matrix.symplecticJ n * Matrix.williamsonDiag μ) := by
          conv_lhs => rw [← hJγ]
          simp only [Matrix.mul_assoc]
  rw [hA_eq, hB_eq, hconj μ, hconj γ, Commute, SemiconjBy]
  calc (S * (Matrix.symplecticJ n * Matrix.williamsonDiag μ) * S⁻¹) *
        (S * (Matrix.symplecticJ n * Matrix.williamsonDiag γ) * S⁻¹)
      = S * ((Matrix.symplecticJ n * Matrix.williamsonDiag μ) * (S⁻¹ * S) *
          (Matrix.symplecticJ n * Matrix.williamsonDiag γ)) * S⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = S * ((Matrix.symplecticJ n * Matrix.williamsonDiag γ) *
          (Matrix.symplecticJ n * Matrix.williamsonDiag μ)) * S⁻¹ := by
        rw [hSS', Matrix.mul_one, hcomm_D.eq]
    _ = (S * (Matrix.symplecticJ n * Matrix.williamsonDiag γ) * S⁻¹) *
          (S * (Matrix.symplecticJ n * Matrix.williamsonDiag μ) * S⁻¹) := by
        calc S * ((Matrix.symplecticJ n * Matrix.williamsonDiag γ) *
              (Matrix.symplecticJ n * Matrix.williamsonDiag μ)) * S⁻¹
            = S * ((Matrix.symplecticJ n * Matrix.williamsonDiag γ) * (S⁻¹ * S) *
                (Matrix.symplecticJ n * Matrix.williamsonDiag μ)) * S⁻¹ := by
              rw [hSS', Matrix.mul_one]
          _ = (S * (Matrix.symplecticJ n * Matrix.williamsonDiag γ) * S⁻¹) *
                (S * (Matrix.symplecticJ n * Matrix.williamsonDiag μ) * S⁻¹) := by
              simp only [Matrix.mul_assoc]

/-- Matrix congruence version of Theorem `simul` (`L532–543`): two `2n × 2n` positive definite
matrices `M_A, M_B` satisfy `[J M_A, J M_B] = 0` iff there exists `S ∈ symplecticGroup (Fin n) ℝ`
simultaneously reducing `M_A` and `M_B` to Williamson diagonal matrices. -/
theorem simultaneous_williamson_posDef_matrix (n : ℕ)
    {M_A M_B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : M_A.PosDef) (hB : M_B.PosDef) :
    Commute (Matrix.symplecticJ n * M_A) (Matrix.symplecticJ n * M_B) ↔
      ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ μ γ : Fin n → ℝ,
        (∀ j, 0 < μ j) ∧ (∀ j, 0 < γ j) ∧
        Sᵀ * M_A * S = Matrix.williamsonDiag μ ∧ Sᵀ * M_B * S = Matrix.williamsonDiag γ := by
  constructor
  · intro hcomm
    have hfam_pos : ∀ A ∈ ({M_A, M_B} : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)),
        A.PosDef := by
      rintro A (rfl | rfl) <;> assumption
    have hfam_comm : ∀ A ∈ ({M_A, M_B} : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)),
        ∀ B ∈ ({M_A, M_B} : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)),
          Commute (Matrix.symplecticJ n * A) (Matrix.symplecticJ n * B) := by
      rintro A (rfl | rfl) B (rfl | rfl)
      · exact Commute.refl _
      · exact hcomm
      · exact hcomm.symm
      · exact Commute.refl _
    obtain ⟨S, hS, μ, hdiag⟩ :=
      simultaneous_williamson_family_posDef_matrix n {M_A, M_B} hfam_pos hfam_comm
    obtain ⟨hμ, hSA⟩ := hdiag M_A (by simp)
    obtain ⟨hγ, hSB⟩ := hdiag M_B (by simp)
    exact ⟨S, hS, μ M_A, μ M_B, hμ, hγ, hSA, hSB⟩
  · rintro ⟨S, hS, μ, γ, _, _, hSA, hSB⟩
    exact commute_symplecticJ_mul_of_williamsonDiag hS hSA hSB

end SimultaneousPosDef

end Papers.arxiv_2308_00601

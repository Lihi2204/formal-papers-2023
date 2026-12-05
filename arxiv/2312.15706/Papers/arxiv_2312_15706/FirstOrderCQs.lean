module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.AKKT
public import Papers.arxiv_2312_15706.Background
public import Papers.arxiv_2312_15706.Defs

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Constraint Qualifications and First-Order Optimality for $\ell_0$-Sparse Optimization

Formalization of the first-order theory in Section 4 of Christian Kanzow and
Felix Weiß, *An Exact Penalty Approach for General $\ell_0$-Sparse Optimization Problems*
(`arXiv:2312.15706`, `main_penalty.tex`): tightened NLP local-minimum
reduction, problem-tailored constraint qualifications (`HasSPLICQ`, `HasSPMFCQ`, `HasSPRCPLD`),
S-stationarity (`IsSPSStationary`, `IsSPSStationaryWith`), variational-analytic compatibility, and
KKT equivalence for `(SPOref)` and `(SPOcp)` (`biactiveSet_eq_empty_of_spCpNLP_isKKTPoint`,
`sp_kkt_equivalence_tfae`).

## Main declarations & source correspondence

- `\eqref{TNLP}`: `SparseProgram.eventually_feasible_and_l0Norm_eq_of_tightenedNLP`,
  `SparseProgram.isLocalMinOn_tightenedNLP_of_isLocalMinOn_spo`.
- `\label{Def:SP-CQs}`: `SparseProgram.HasSPLICQ`, `SparseProgram.HasSPMFCQ`,
  `SparseProgram.HasSPRCPLD`, `hasSPLICQ_iff_tightenedNLP_hasLICQ`,
  `hasSPMFCQ_iff_tightenedNLP_hasMFCQ`, `hasSPRCPLD_iff_tightenedNLP_hasRCPLD`,
  `HasSPLICQ.hasSPMFCQ`, `HasSPMFCQ.hasSPRCPLD`.
- `\label{Def:S-stationary}`: `SparseProgram.IsSPSStationaryWith`, `SparseProgram.IsSPSStationary`,
  `isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint`,
  `isSPSStationary_of_isLocalMinOn_hasSPRCPLD`, `isSPSStationary_of_isLocalMinOn_hasSPMFCQ`,
  `existsUnique_isSPSStationaryWith_of_isLocalMinOn_hasSPLICQ`,
  `isSPSStationary_iff_isSStationary_tightenedNLP_of_hasSPMFCQ`.
- `\label{Rem:Biactive-empty}`, `\label{Thm:KKT-Equivalence}`:
  `fderiv_spRefNLP_stationarity_apply`, `fderiv_spCpNLP_stationarity_apply`,
  `snd_eq_canonicalY_of_spCpNLP_isKKTPoint`, `biactiveSet_eq_empty_of_spCpNLP_isKKTPoint`,
  `snd_eq_canonicalY_of_spCpScalarNLP_isKKTPoint`,
  `biactiveSet_eq_empty_of_spCpScalarNLP_isKKTPoint`, `sp_kkt_equivalence_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

namespace SparseProgram

section TightenedNLPReduction
variable {n m p : ℕ}

/-- Near `xStar` feasible for `P`, every point feasible for `P.tightenedNLP xStar` is feasible for
`P` and satisfies `l0Norm x = l0Norm xStar`. -/
theorem eventually_feasible_and_l0Norm_eq_of_tightenedNLP (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar) :
    ∀ᶠ x in 𝓝 xStar, x ∈ (P.tightenedNLP xStar).feasibleSet →
      x ∈ P.feasibleSet ∧ EuclideanSpace.l0Norm x = EuclideanSpace.l0Norm xStar := by
  have hpos : ∀ᶠ x in 𝓝 xStar, ∀ k : Fin n, xStar k ≠ 0 → 0 < x k :=
    Filter.eventually_all.2 fun k ↦ if hk : xStar k = 0 then
      Eventually.of_forall fun _ hne ↦ absurd hk hne else
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.eventually
        (Ioi_mem_nhds (lt_of_le_of_ne (hx.coord_nonneg k) (Ne.symm hk)))).mono fun _ h _ ↦ h
  filter_upwards [hpos] with x hpos_x htnlp
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, P.isFeasible_tightenedNLP_iff] at htnlp
  rcases htnlp with ⟨heq, hzero, hineq⟩
  refine ⟨⟨hineq, heq, fun k ↦ if hk : xStar k = 0 then by rw [hzero k hk]
    else (hpos_x k hk).le⟩, ?_⟩
  classical
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hxk hk0 ↦ hxk (hzero k hk0), fun hk0 ↦ (hpos_x k hk0).ne'⟩

/-- **Tightened NLP local minimum reduction**: any local minimizer of `spoObj P.obj ρ` on
`P.feasibleSet` is a local minimizer of `P.obj` on `(P.tightenedNLP xStar).feasibleSet`. -/
theorem isLocalMinOn_tightenedNLP_of_isLocalMinOn_spo (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hx : P.IsFeasible xStar)
    (hmin : IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar) :
    IsLocalMinOn P.obj (P.tightenedNLP xStar).feasibleSet xStar := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin, P.eventually_feasible_and_l0Norm_eq_of_tightenedNLP hx] with x hx_min hsub
    htnlp
  obtain ⟨hx_feas, hl0⟩ := hsub htnlp
  have hineq := hx_min hx_feas; simp only [spoObj_apply, hl0] at hineq; linarith

end TightenedNLPReduction

/-! ### 2. Problem-Tailored Constraint Qualifications (SP-LICQ, SP-MFCQ, SP-RCPLD) -/

section ConstraintQualifications
variable {n m p : ℕ}

private lemma fderiv_coord_proj (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)).fderiv

private lemma hasStrictFDerivAt_coord_proj (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z k)
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x) x := by
  rw [fderiv_coord_proj]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasStrictFDerivAt

private lemma fderiv_coord_single (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single k 1) := by
  rw [fderiv_coord_proj]
  ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma gradient_coord_single (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x = EuclideanSpace.single k 1 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective <| by
    rw [toDual_gradient, fderiv_coord_single]

private lemma fderiv_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x : E) : fderiv ℝ (fun z ↦ -φ z) x = -fderiv ℝ φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact hφ.hasFDerivAt.neg.fderiv
  · have hneg : ¬ DifferentiableAt ℝ (fun z ↦ -φ z) x := fun h ↦ hφ (by simpa using h.neg)
    rw [fderiv_zero_of_not_differentiableAt hneg, fderiv_zero_of_not_differentiableAt hφ, neg_zero]

private lemma gradient_neg_fun (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∇ (fun z ↦ -φ z) x = -∇ φ x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective <| by
    rw [toDual_gradient, map_neg, toDual_gradient, fderiv_neg_fun]

private lemma fderiv_apply_eq_inner_gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ x d = ⟪∇ φ x, d⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

private lemma linearIndependent_sum_neg_right {V κ ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite κ] [Finite ι₁] [Finite ι₂] (c : κ → V) (a : ι₁ → V) (e : ι₁ ≃ ι₂) :
    LinearIndependent ℝ (Sum.elim c a) ↔
      LinearIndependent ℝ (Sum.elim c (fun j : ι₂ ↦ -a (e.symm j))) := by
  cases nonempty_fintype κ; cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hli g hg ↦ ?_, fun hli g hg ↦ ?_⟩
  · have hz := hli (Sum.elim (fun k ↦ g (Sum.inl k)) (fun i ↦ -g (Sum.inr (e i)))) (by
      rw [Fintype.sum_sum_type] at hg ⊢; simp only [Sum.elim_inl, Sum.elim_inr] at hg ⊢
      have h2 : ∑ i : ι₁, (-g (Sum.inr (e i))) • a i =
          ∑ j : ι₂, g (Sum.inr j) • (-a (e.symm j)) := by
        rw [← e.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ by simp [neg_smul, smul_neg]
      change (∑ k, g (Sum.inl k) • c k) + ∑ i, (-g (Sum.inr (e i))) • a i = 0; rwa [h2])
    rintro (k | j)
    · exact hz (Sum.inl k)
    · have h0 := hz (Sum.inr (e.symm j))
      simp only [Sum.elim_inr, e.apply_symm_apply, neg_eq_zero] at h0; exact h0
  · have hz := hli (Sum.elim (fun k ↦ g (Sum.inl k)) (fun j ↦ -g (Sum.inr (e.symm j)))) (by
      rw [Fintype.sum_sum_type] at hg ⊢; simp only [Sum.elim_inl, Sum.elim_inr] at hg ⊢
      have h2 : ∑ j : ι₂, (-g (Sum.inr (e.symm j))) • (-a (e.symm j)) =
          ∑ i : ι₁, g (Sum.inr i) • a i := by
        rw [← e.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ by simp
      change (∑ k, g (Sum.inl k) • c k) + ∑ j, (-g (Sum.inr (e.symm j))) • (-a (e.symm j)) = 0
      rwa [h2])
    rintro (k | i)
    · exact hz (Sum.inl k)
    · have h0 := hz (Sum.inr (e i))
      simp only [Sum.elim_inr, e.symm_apply_apply, neg_eq_zero] at h0; exact h0

private lemma isPosLinearDependent_neg_right_iff {V κ ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype κ] [Fintype ι₁] [Fintype ι₂] (c : κ → V) (a : ι₁ → V) (e : ι₁ ≃ ι₂) :
    Optimization.IsPosLinearDependent c (fun j : ι₂ ↦ -a (e.symm j)) ↔
      Optimization.IsPosLinearDependent c a := by
  rw [Optimization.isPosLinearDependent_iff, Optimization.isPosLinearDependent_iff]
  refine ⟨fun ⟨μ, lam, hlam_nn, hne, hsum⟩ ↦ ⟨-μ, lam ∘ e, fun i ↦ hlam_nn (e i),
      hne.imp neg_ne_zero.mpr fun hlam h0 ↦ hlam (funext fun j ↦ by
        simpa using congr_fun h0 (e.symm j)), ?_⟩,
    fun ⟨μ, lam, hlam_nn, hne, hsum⟩ ↦ ⟨-μ, lam ∘ e.symm, fun j ↦ hlam_nn (e.symm j),
      hne.imp neg_ne_zero.mpr fun hlam h0 ↦ hlam (funext fun i ↦ by
        simpa using congr_fun h0 (e i)), ?_⟩⟩
  · have hneg := congr_arg Neg.neg hsum; rw [neg_zero, neg_add] at hneg
    have h1 : -(∑ k, μ k • c k) = ∑ k, (-μ) k • c k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.neg_apply, neg_smul]
    have h2 : -(∑ j : ι₂, lam j • (-a (e.symm j))) = ∑ i : ι₁, (lam ∘ e) i • a i := by
      rw [← e.sum_comp, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rwa [h1, h2] at hneg
  · have hneg := congr_arg Neg.neg hsum; rw [neg_zero, neg_add] at hneg
    have h1 : -(∑ k, μ k • c k) = ∑ k, (-μ) k • c k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.neg_apply, neg_smul]
    have h2 : -(∑ i : ι₁, lam i • a i) = ∑ j : ι₂, (lam ∘ e.symm) j • (-a (e.symm j)) := by
      rw [← e.sum_comp, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rwa [h1, h2] at hneg

private lemma isPosLinearDependent_map_equiv {V W κ₁ κ₂ ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype κ₁] [Fintype κ₂] [Fintype ι]
    (L : V →ₗ[ℝ] W) (hL : Function.Injective L) (e : κ₁ ≃ κ₂) (c : κ₁ → V) (a : ι → V) :
    Optimization.IsPosLinearDependent (fun k : κ₂ ↦ L (c (e.symm k))) (fun j : ι ↦ L (a j)) ↔
      Optimization.IsPosLinearDependent c a := by
  rw [Optimization.isPosLinearDependent_iff, Optimization.isPosLinearDependent_iff]
  constructor
  · rintro ⟨μ, lam, hlam_nn, hne, hsum⟩
    refine ⟨μ ∘ e, lam, hlam_nn, hne.imp (fun hμ h0 ↦ hμ (funext fun k ↦ by
        simpa using congr_fun h0 (e.symm k))) id, hL ?_⟩
    rw [map_zero, map_add, map_sum, map_sum, ← hsum]; congr 1
    · rw [← e.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ by simp
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rintro ⟨μ, lam, hlam_nn, hne, hsum⟩
    refine ⟨μ ∘ e.symm, lam, hlam_nn, hne.imp (fun hμ h0 ↦ hμ (funext fun k ↦ by
        simpa using congr_fun h0 (e k))) id, ?_⟩
    have hmap := congr_arg L hsum; rw [map_zero, map_add, map_sum, map_sum] at hmap
    rw [← hmap]; congr 1
    · rw [← e.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ by simp
    · exact Finset.sum_congr rfl fun j _ ↦ by simp

private noncomputable def euclToDualLinear (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap
private lemma euclToDualLinear_injective (n : ℕ) : Function.Injective (euclToDualLinear n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
private lemma euclToDualLinear_ker (n : ℕ) : LinearMap.ker (euclToDualLinear n) = ⊥ :=
  LinearMap.ker_eq_bot.2 (euclToDualLinear_injective n)
private lemma fderiv_eq_euclToDualLinear_gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ x = euclToDualLinear n (∇ φ x) :=
  (toDual_gradient (f := φ) (x := x)).symm
private lemma fderiv_coord_eq_euclToDualLinear (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x =
      euclToDualLinear n (EuclideanSpace.single k 1) := fderiv_coord_single k x

/-- **SP-LICQ** (sparse LICQ) at `xStar`. -/
def HasSPLICQ (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (Sum.elim
    (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
      (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))
    (fun i : {i : Fin m // P.ineqCon i xStar = 0} ↦ ∇ (P.ineqCon i.1) xStar))
lemma hasSPLICQ_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasSPLICQ xStar = LinearIndependent ℝ (Sum.elim
      (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))
      (fun i : {i : Fin m // P.ineqCon i xStar = 0} ↦ ∇ (P.ineqCon i.1) xStar)) := rfl
@[simp, grind =] lemma hasSPLICQ_iff (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) : P.HasSPLICQ xStar ↔ LinearIndependent ℝ (Sum.elim
      (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))
      (fun i : {i : Fin m // P.ineqCon i xStar = 0} ↦ ∇ (P.ineqCon i.1) xStar)) := Iff.rfl

/-- Equivalence of `HasSPLICQ` with standard `HasLICQ` of `P.tightenedNLP xStar`. -/
theorem hasSPLICQ_iff_tightenedNLP_hasLICQ (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasSPLICQ xStar ↔ (P.tightenedNLP xStar).HasLICQ xStar := by
  classical
  let eA : {i : Fin m // P.ineqCon i xStar = 0} ≃
      {i : Fin m // (P.tightenedNLP xStar).ineqCon i xStar = 0} :=
    ⟨fun i ↦ ⟨i.1, by simp [i.2]⟩, fun i ↦ ⟨i.1, by simpa using i.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hEq : (fun u : Fin p ⊕ {k : Fin n // xStar k = 0} ↦
      ∇ ((P.tightenedNLP xStar).eqCon u) xStar) =
      Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)) := by
    funext u; cases u <;> simp [gradient_coord_single]
  have hIneq : (fun i : {i : Fin m // (P.tightenedNLP xStar).ineqCon i xStar = 0} ↦
      ∇ ((P.tightenedNLP xStar).ineqCon i.1) xStar) =
      fun i ↦ -∇ (P.ineqCon (eA.symm i).1) xStar :=
    funext fun i ↦ by change ∇ (fun x ↦ -P.ineqCon i.1 x) xStar = _; rw [gradient_neg_fun]; rfl
  rw [hasSPLICQ_iff, (P.tightenedNLP xStar).hasLICQ_iff_gradient, hEq, hIneq]
  exact linearIndependent_sum_neg_right _ _ eA

/-- **SP-MFCQ** (sparse MFCQ) at `xStar`. -/
def HasSPMFCQ (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  have : DecidablePred (fun i : Fin m ↦ i ∈ P.activeIneq xStar) := Classical.decPred _
  ¬ Optimization.IsPosLinearDependent
      (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))
      (fun i : {i : Fin m // i ∈ P.activeIneq xStar} ↦ ∇ (P.ineqCon i.1) xStar)
lemma hasSPMFCQ_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin m ↦ i ∈ P.activeIneq xStar)] :
    P.HasSPMFCQ xStar ↔ ¬ Optimization.IsPosLinearDependent
      (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))
      (fun i : {i : Fin m // i ∈ P.activeIneq xStar} ↦ ∇ (P.ineqCon i.1) xStar) := by
  obtain rfl : (‹DecidablePred _› : DecidablePred (fun i ↦ i ∈ P.activeIneq xStar)) =
    Classical.decPred _ := Subsingleton.elim _ _
  exact Iff.rfl
@[simp, grind =] lemma hasSPMFCQ_iff (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin m ↦ i ∈ P.activeIneq xStar)] :
    P.HasSPMFCQ xStar ↔ ¬ Optimization.IsPosLinearDependent
      (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))
      (fun i : {i : Fin m // i ∈ P.activeIneq xStar} ↦ ∇ (P.ineqCon i.1) xStar) :=
  P.hasSPMFCQ_def xStar

/-- Equivalence of `HasSPMFCQ` with standard `HasMFCQ` of `P.tightenedNLP xStar`. -/
theorem hasSPMFCQ_iff_tightenedNLP_hasMFCQ (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasSPMFCQ xStar ↔ (P.tightenedNLP xStar).HasMFCQ xStar := by
  classical
  let A₁ := {i : Fin m // i ∈ P.activeIneq xStar}
  let A₂ := {i : Fin m // i ∈ (P.tightenedNLP xStar).activeSet xStar}
  let eA : A₁ ≃ A₂ := ⟨fun i ↦ ⟨i.1, by simp [i.2]⟩, fun i ↦ ⟨i.1, by simpa using i.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let c₀ : Fin p ⊕ {k : Fin n // xStar k = 0} → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
      (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ))
  let a₀ : A₂ → EuclideanSpace ℝ (Fin n) := fun i ↦ -∇ (P.ineqCon (eA.symm i).1) xStar
  have hEq : (fun u ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar) =
      fun u ↦ euclToDualLinear n (c₀ u) := funext fun u ↦ by
    cases u with
    | inl j => exact fderiv_eq_euclToDualLinear_gradient (P.eqCon j) xStar
    | inr k => exact fderiv_coord_eq_euclToDualLinear k.1 xStar
  have hIneq : (fun i : A₂ ↦ fderiv ℝ ((P.tightenedNLP xStar).ineqCon i.1) xStar) =
      fun i : A₂ ↦ euclToDualLinear n (a₀ i) := funext fun i ↦ by
    change fderiv ℝ (fun x ↦ -P.ineqCon i.1 x) xStar = _
    rw [fderiv_neg_fun, fderiv_eq_euclToDualLinear_gradient, ← map_neg]; rfl
  rw [P.hasSPMFCQ_iff xStar, (P.tightenedNLP xStar).hasMFCQ_iff_not_isPosLinearDependent xStar,
    hEq, hIneq]
  have hm : Optimization.IsPosLinearDependent (fun u ↦ euclToDualLinear n (c₀ u))
      (fun i ↦ euclToDualLinear n (a₀ i)) ↔ Optimization.IsPosLinearDependent c₀ a₀ :=
    isPosLinearDependent_map_equiv (euclToDualLinear n) (euclToDualLinear_injective n)
      (Equiv.refl _) c₀ a₀
  exact not_congr (hm.trans (isPosLinearDependent_neg_right_iff c₀
    (fun i : A₁ ↦ ∇ (P.ineqCon i.1) xStar) eA)).symm

/-- Primal Mangasarian–Fromovitz characterization of `HasSPMFCQ` via strict descent directions. -/
theorem hasSPMFCQ_iff_linearIndependent_and_exists (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasSPMFCQ xStar ↔
      LinearIndependent ℝ (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ))) ∧
      ∃ d : EuclideanSpace ℝ (Fin n), (∀ j : Fin p, ⟪∇ (P.eqCon j) xStar, d⟫_ℝ = 0) ∧
        (∀ k ∈ zeroIndices xStar, d k = 0) ∧
        (∀ i ∈ P.activeIneq xStar, ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ < 0) := by
  rw [P.hasSPMFCQ_iff_tightenedNLP_hasMFCQ, (P.tightenedNLP xStar).hasMFCQ_iff_gradient]
  have hEq : (fun u : Fin p ⊕ {k : Fin n // xStar k = 0} ↦
      ∇ ((P.tightenedNLP xStar).eqCon u) xStar) =
      Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)) := by
    funext u; cases u <;> simp [gradient_coord_single]
  rw [hEq]; refine and_congr_right fun _ ↦ exists_congr fun d ↦ ⟨?_, ?_⟩
  · rintro ⟨hdEq, hdIneq⟩
    exact ⟨fun j ↦ hdEq (Sum.inl j), fun k hk ↦ by
      simpa [gradient_coord_single, EuclideanSpace.inner_single_left] using hdEq (Sum.inr ⟨k, hk⟩),
      fun i hi ↦ by simpa [gradient_neg_fun] using hdIneq i (by simpa using hi)⟩
  · rintro ⟨hdEq, hdZero, hdIneq⟩; refine ⟨?_, fun i hi ↦ ?_⟩
    · rintro (j | k)
      · exact hdEq j
      · simpa [gradient_coord_single, EuclideanSpace.inner_single_left] using hdZero k.1 k.2
    · simpa [gradient_neg_fun] using hdIneq i (by simpa using hi)

/-- **SP-RCPLD** (sparse RCPLD) at `xStar`. -/
def HasSPRCPLD (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U ∈ 𝓝 xStar,
    (∀ x ∈ U, Module.finrank ℝ (Submodule.span ℝ (Set.range
        (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) x)
          (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ))))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range
        (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
          (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))))) ∧
    ∀ (I₁ : Finset (Fin p)) (I₂ : Finset {k : Fin n // xStar k = 0}),
      LinearIndependent ℝ (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
        (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ))) →
      Submodule.span ℝ (Set.range (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
        (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))) =
        Submodule.span ℝ (Set.range (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
          (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))) →
      ∀ (J : Finset (Fin m)), (J : Set (Fin m)) ⊆ P.activeIneq xStar →
        Optimization.IsPosLinearDependent
          (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
            (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
          (fun i : J ↦ ∇ (P.ineqCon i.1) xStar) →
        ∀ x ∈ U, ¬ LinearIndependent ℝ
          (Sum.elim (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) x)
              (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
            (fun i : J ↦ ∇ (P.ineqCon i.1) x))

lemma hasSPRCPLD_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasSPRCPLD xStar = (∃ U ∈ 𝓝 xStar,
      (∀ x ∈ U, Module.finrank ℝ (Submodule.span ℝ (Set.range
          (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) x)
            (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ))))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range
          (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
            (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))))) ∧
      ∀ (I₁ : Finset (Fin p)) (I₂ : Finset {k : Fin n // xStar k = 0}),
        LinearIndependent ℝ (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
          (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ))) →
        Submodule.span ℝ (Set.range (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
          (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))) =
          Submodule.span ℝ (Set.range (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
            (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))) →
        ∀ (J : Finset (Fin m)), (J : Set (Fin m)) ⊆ P.activeIneq xStar →
          Optimization.IsPosLinearDependent
            (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
              (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
            (fun i : J ↦ ∇ (P.ineqCon i.1) xStar) →
          ∀ x ∈ U, ¬ LinearIndependent ℝ
            (Sum.elim (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) x)
                (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
              (fun i : J ↦ ∇ (P.ineqCon i.1) x))) := rfl

@[simp, grind =] lemma hasSPRCPLD_iff (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) : P.HasSPRCPLD xStar ↔ ∃ U ∈ 𝓝 xStar,
      (∀ x ∈ U, Module.finrank ℝ (Submodule.span ℝ (Set.range
          (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) x)
            (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ))))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range
          (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
            (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))))) ∧
      ∀ (I₁ : Finset (Fin p)) (I₂ : Finset {k : Fin n // xStar k = 0}),
        LinearIndependent ℝ (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
          (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ))) →
        Submodule.span ℝ (Set.range (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
          (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))) =
          Submodule.span ℝ (Set.range (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
            (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)))) →
        ∀ (J : Finset (Fin m)), (J : Set (Fin m)) ⊆ P.activeIneq xStar →
          Optimization.IsPosLinearDependent
            (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
              (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
            (fun i : J ↦ ∇ (P.ineqCon i.1) xStar) →
          ∀ x ∈ U, ¬ LinearIndependent ℝ
            (Sum.elim (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) x)
                (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
              (fun i : J ↦ ∇ (P.ineqCon i.1) x)) := Iff.rfl

private lemma sprcpld_subfamily_bridge (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (I₁ : Finset (Fin p))
    (I₂ : Finset {k : Fin n // xStar k = 0}) (I : Finset (Fin p ⊕ {k : Fin n // xStar k = 0}))
    (eI : I₁ ⊕ I₂ ≃ I) (heI : ∀ v : I₁ ⊕ I₂, (eI v).1 =
      Sum.map (Subtype.val : I₁ → Fin p) (Subtype.val : I₂ → {k : Fin n // xStar k = 0}) v) :
    (LinearIndependent ℝ (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) xStar) ↔
      LinearIndependent ℝ (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
        (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))) ∧
    (Submodule.span ℝ (Set.range (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) xStar)) =
      Submodule.span ℝ (Set.range (fun u : Fin p ⊕ {k : Fin n // xStar k = 0} ↦
        fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar)) ↔
      Submodule.span ℝ (Set.range (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
        (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))) =
      Submodule.span ℝ (Set.range (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ))))) ∧
    (∀ J : Finset (Fin m), Optimization.IsPosLinearDependent
        (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) xStar)
        (fun i : J ↦ fderiv ℝ ((P.tightenedNLP xStar).ineqCon i.1) xStar) ↔
      Optimization.IsPosLinearDependent
        (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) xStar)
          (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
        (fun i : J ↦ ∇ (P.ineqCon i.1) xStar)) ∧
    (∀ (J : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
      LinearIndependent ℝ (Sum.elim (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) x)
        (fun i : J ↦ fderiv ℝ ((P.tightenedNLP xStar).ineqCon i.1) x)) ↔
      LinearIndependent ℝ (Sum.elim (Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) x)
          (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
        (fun i : J ↦ ∇ (P.ineqCon i.1) x))) := by
  let L := euclToDualLinear n
  let eqG : EuclideanSpace ℝ (Fin n) → Fin p ⊕ {k : Fin n // xStar k = 0} →
      EuclideanSpace ℝ (Fin n) := fun x ↦ Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) x)
    (fun k ↦ EuclideanSpace.single k.1 (1 : ℝ))
  let subEqG : EuclideanSpace ℝ (Fin n) → I₁ ⊕ I₂ → EuclideanSpace ℝ (Fin n) := fun x ↦
    Sum.elim (fun j : I₁ ↦ ∇ (P.eqCon j.1) x)
      (fun k : I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ))
  have hEqF : ∀ x u, fderiv ℝ ((P.tightenedNLP xStar).eqCon u) x = L (eqG x u) := fun x u ↦ by
    cases u with
    | inl j => exact fderiv_eq_euclToDualLinear_gradient (P.eqCon j) x
    | inr k => exact fderiv_coord_eq_euclToDualLinear k.1 x
  have hIneqF : ∀ x i, fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) x = L (-∇ (P.ineqCon i) x) :=
    fun x i ↦ by
      rw [tightenedNLP_ineqCon, fderiv_neg_fun, map_neg, fderiv_eq_euclToDualLinear_gradient]
  have hvec : ∀ x v, eqG x (eI v).1 = subEqG x v := fun x v ↦ by rw [heI v]; cases v <;> rfl
  have hsymm : ∀ x (u : I), fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) x =
      L (subEqG x (eI.symm u)) := fun x u ↦ by
    rw [hEqF, ← hvec x (eI.symm u), eI.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) xStar) =
        (L ∘ subEqG xStar) ∘ eI.symm from funext (hsymm xStar), linearIndependent_equiv eI.symm]
    exact ⟨fun h ↦ h.of_comp L, fun h ↦ h.map' L (euclToDualLinear_ker n)⟩
  · have hs1 : Submodule.span ℝ (Set.range fun u : I ↦
        fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) xStar) =
        (Submodule.span ℝ (Set.range (subEqG xStar))).map L := by
      rw [Submodule.map_span]; congr 1; ext w; simp only [Set.mem_range, Set.mem_image]
      exact ⟨by rintro ⟨u, rfl⟩; exact ⟨_, ⟨eI.symm u, rfl⟩, (hsymm xStar u).symm⟩,
        by rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨eI v, by rw [hEqF, hvec]⟩⟩
    have hs2 : Submodule.span ℝ (Set.range fun u ↦
        fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar) =
        (Submodule.span ℝ (Set.range (eqG xStar))).map L := by
      rw [Submodule.map_span]; congr 1; ext w; simp only [Set.mem_range, Set.mem_image]
      exact ⟨by rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, (hEqF xStar u).symm⟩,
        by rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, hEqF xStar u⟩⟩
    rw [hs1, hs2]
    exact (Submodule.map_injective_of_injective (euclToDualLinear_injective n)).eq_iff
  · intro J
    let negIneq : J → EuclideanSpace ℝ (Fin n) := fun i ↦ -∇ (P.ineqCon i.1) xStar
    have h1 : (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) xStar) =
        fun u ↦ L (subEqG xStar (eI.symm u)) := funext (hsymm xStar)
    have h2 : (fun i : J ↦ fderiv ℝ ((P.tightenedNLP xStar).ineqCon i.1) xStar) =
        fun i ↦ L (negIneq i) := funext fun i ↦ hIneqF xStar i.1
    rw [h1, h2]
    have hm := isPosLinearDependent_map_equiv L (euclToDualLinear_injective n) eI
      (subEqG xStar) negIneq
    exact hm.trans (isPosLinearDependent_neg_right_iff (subEqG xStar)
      (fun i : J ↦ ∇ (P.ineqCon i.1) xStar) (Equiv.refl J))
  · intro J x
    let negIneqX : J → EuclideanSpace ℝ (Fin n) := fun i ↦ -∇ (P.ineqCon i.1) x
    have h1 : Sum.elim (fun u : I ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u.1) x)
        (fun i : J ↦ fderiv ℝ ((P.tightenedNLP xStar).ineqCon i.1) x) =
        (L ∘ Sum.elim (subEqG x) negIneqX) ∘ (eI.symm.sumCongr (Equiv.refl J)) :=
      funext fun w ↦ match w with | Sum.inl u => hsymm x u | Sum.inr i => hIneqF x i.1
    rw [h1, linearIndependent_equiv (eI.symm.sumCongr (Equiv.refl J))]
    have hmap : LinearIndependent ℝ (L ∘ Sum.elim (subEqG x) negIneqX) ↔
        LinearIndependent ℝ (Sum.elim (subEqG x) negIneqX) :=
      ⟨fun h ↦ h.of_comp L, fun h ↦ h.map' L (euclToDualLinear_ker n)⟩
    exact hmap.trans (linearIndependent_sum_neg_right (subEqG x)
      (fun i : J ↦ ∇ (P.ineqCon i.1) x) (Equiv.refl J)).symm

/-- Equivalence of `HasSPRCPLD` with standard `HasRCPLD` of `P.tightenedNLP xStar`. -/
theorem hasSPRCPLD_iff_tightenedNLP_hasRCPLD (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasSPRCPLD xStar ↔ (P.tightenedNLP xStar).HasRCPLD xStar := by
  classical
  let K := {k : Fin n // xStar k = 0}
  let toDEq : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearEquiv
  let eqG : EuclideanSpace ℝ (Fin n) → Fin p ⊕ K → EuclideanSpace ℝ (Fin n) := fun x ↦
    Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) x) (fun k : K ↦ EuclideanSpace.single k.1 (1 : ℝ))
  have hrank : ∀ x, Module.finrank ℝ (Submodule.span ℝ (Set.range fun u : Fin p ⊕ K ↦
      fderiv ℝ ((P.tightenedNLP xStar).eqCon u) x)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range (eqG x))) := fun x ↦ by
    have hEqF : ∀ u : Fin p ⊕ K, fderiv ℝ ((P.tightenedNLP xStar).eqCon u) x = toDEq (eqG x u) := by
      rintro (j | k)
      · exact fderiv_eq_euclToDualLinear_gradient (P.eqCon j) x
      · exact fderiv_coord_eq_euclToDualLinear k.1 x
    have hmap : Submodule.span ℝ (Set.range fun u ↦ fderiv ℝ ((P.tightenedNLP xStar).eqCon u) x) =
        (Submodule.span ℝ (Set.range (eqG x))).map toDEq.toLinearMap := by
      rw [Submodule.map_span]; congr 1; ext w; simp only [Set.mem_range, Set.mem_image]
      exact ⟨by rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, (hEqF u).symm⟩,
        by rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, hEqF u⟩⟩
    rw [hmap]; exact LinearEquiv.finrank_map_eq toDEq _
  rw [hasSPRCPLD_iff, (P.tightenedNLP xStar).hasRCPLD_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun x _ ↦ by rw [hrank x, hrank xStar]) ⟨?_, ?_⟩
  · intro hsp I hI_li hI_span J hJ_sub hpos x hxU
    let I₁ := I.preimage Sum.inl Sum.inl_injective.injOn
    let I₂ := I.preimage Sum.inr Sum.inr_injective.injOn
    let eI : I₁ ⊕ I₂ ≃ I :=
      ⟨Sum.elim (fun j ↦ ⟨Sum.inl j.1, Finset.mem_preimage.1 j.2⟩)
          (fun k ↦ ⟨Sum.inr k.1, Finset.mem_preimage.1 k.2⟩),
        fun u ↦ match h : u.1 with
          | Sum.inl j => Sum.inl ⟨j, Finset.mem_preimage.2 (h ▸ u.2)⟩
          | Sum.inr k => Sum.inr ⟨k, Finset.mem_preimage.2 (h ▸ u.2)⟩,
        by rintro (j | k) <;> rfl, by rintro ⟨j | k, _⟩ <;> rfl⟩
    obtain ⟨hb1, hb2, hb3, hb4⟩ := P.sprcpld_subfamily_bridge xStar I₁ I₂ I eI
      (by rintro (j | k) <;> rfl)
    exact (not_iff_not.2 (hb4 J x)).2
      (hsp I₁ I₂ (hb1.1 hI_li) (hb2.1 hI_span) J (by simpa using hJ_sub) ((hb3 J).1 hpos) x hxU)
  · intro hrcpld I₁ I₂ hI₁₂_li hI₁₂_span J hJ_sub hpos x hxU
    let I := I₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I₂.map ⟨Sum.inr, Sum.inr_injective⟩
    let eI : I₁ ⊕ I₂ ≃ I :=
      ⟨Sum.elim (fun j ↦ ⟨Sum.inl j.1, Finset.mem_union.2 (Or.inl (Finset.mem_map_of_mem _ j.2))⟩)
          (fun k ↦ ⟨Sum.inr k.1, Finset.mem_union.2 (Or.inr (Finset.mem_map_of_mem _ k.2))⟩),
        fun u ↦ match h : u.1 with
          | Sum.inl j => Sum.inl ⟨j, by
              rcases Finset.mem_union.1 (h ▸ u.2) with hm | hm <;> [simpa using hm; simp at hm]⟩
          | Sum.inr k => Sum.inr ⟨k, by
              rcases Finset.mem_union.1 (h ▸ u.2) with hm | hm <;> [simp at hm; simpa using hm]⟩,
        by rintro (j | k) <;> rfl, by rintro ⟨j | k, _⟩ <;> rfl⟩
    obtain ⟨hb1, hb2, hb3, hb4⟩ := P.sprcpld_subfamily_bridge xStar I₁ I₂ I eI
      (by rintro (j | k) <;> rfl)
    exact (not_iff_not.2 (hb4 J x)).1
      (hrcpld I (hb1.2 hI₁₂_li) (hb2.2 hI₁₂_span) J (by simpa using hJ_sub) ((hb3 J).2 hpos) x hxU)

/-- `HasSPLICQ` implies `HasSPMFCQ`. -/
theorem HasSPLICQ.hasSPMFCQ {P : SparseProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : P.HasSPLICQ xStar) : P.HasSPMFCQ xStar :=
  (P.hasSPMFCQ_iff_tightenedNLP_hasMFCQ xStar).2
    ((P.hasSPLICQ_iff_tightenedNLP_hasLICQ xStar).1 h).hasMFCQ

/-- `HasSPMFCQ` implies `HasSPRCPLD` when equality constraint derivatives are continuous at
`xStar`. -/
theorem HasSPMFCQ.hasSPRCPLD {P : SparseProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : P.HasSPMFCQ xStar) (hEqDeriv : ∀ j, ContinuousAt (fderiv ℝ (P.eqCon j)) xStar) :
    P.HasSPRCPLD xStar := by
  rw [P.hasSPRCPLD_iff_tightenedNLP_hasRCPLD]
  refine ((P.hasSPMFCQ_iff_tightenedNLP_hasMFCQ xStar).1 h).hasRCPLD ?_
  rintro (j | k)
  · exact hEqDeriv j
  · rw [show fderiv ℝ ((P.tightenedNLP xStar).eqCon (Sum.inr k)) =
      fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) k.1 from funext (fderiv_coord_proj k.1)]
    exact continuousAt_const

/-- $C^1$ specialization of `HasSPMFCQ.hasSPRCPLD`. -/
theorem HasSPMFCQ.hasSPRCPLD_of_contDiffAt {P : SparseProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : P.HasSPMFCQ xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) : P.HasSPRCPLD xStar :=
  h.hasSPRCPLD fun j ↦ (hEq j).continuousAt_fderiv one_ne_zero

end ConstraintQualifications

/-! ### 3. S-Stationarity, Tightened-NLP KKT Equivalence, and First-Order Necessity -/

section SStationarity
variable {n m p : ℕ}

private lemma eucl_proj_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, (f i) k :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) f s

/-- **S-stationarity** of `xStar` for `SparseProgram` `P` with multipliers `(lam, μ)`. -/
def IsSPSStationaryWith (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : Prop :=
  P.IsFeasible xStar ∧
    (∀ k : Fin n, xStar k ≠ 0 →
      (∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) +
        (∑ j, μ j • ∇ (P.eqCon j) xStar)) k = 0) ∧
    (∀ i : Fin m, 0 ≤ lam i) ∧ (∀ i : Fin m, lam i * P.ineqCon i xStar = 0)
lemma isSPSStationaryWith_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    P.IsSPSStationaryWith xStar lam μ = (P.IsFeasible xStar ∧
      (∀ k : Fin n, xStar k ≠ 0 → (∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) +
        (∑ j, μ j • ∇ (P.eqCon j) xStar)) k = 0) ∧
      (∀ i : Fin m, 0 ≤ lam i) ∧ (∀ i : Fin m, lam i * P.ineqCon i xStar = 0)) := rfl
@[simp, grind =] lemma isSPSStationaryWith_iff (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    P.IsSPSStationaryWith xStar lam μ ↔ P.IsFeasible xStar ∧
      (∀ k : Fin n, xStar k ≠ 0 → (∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) +
        (∑ j, μ j • ∇ (P.eqCon j) xStar)) k = 0) ∧
      (∀ i : Fin m, 0 ≤ lam i) ∧ (∀ i : Fin m, lam i * P.ineqCon i xStar = 0) := Iff.rfl

/-- Characterization of `IsSPSStationaryWith` via `∇ (fun x ↦ P.spLagrangian x lam μ) xStar`. -/
theorem isSPSStationaryWith_iff_spLagrangian (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (hf : DifferentiableAt ℝ P.obj xStar) (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) xStar)
    (hEq : ∀ j, DifferentiableAt ℝ (P.eqCon j) xStar) :
    P.IsSPSStationaryWith xStar lam μ ↔ P.IsFeasible xStar ∧
      (∀ k : Fin n, xStar k ≠ 0 → (∇ (fun x ↦ P.spLagrangian x lam μ) xStar) k = 0) ∧
      (∀ i : Fin m, 0 ≤ lam i) ∧ (∀ i : Fin m, lam i * P.ineqCon i xStar = 0) := by
  rw [isSPSStationaryWith_iff, P.gradient_spLagrangian lam μ hf hIneq hEq]

/-- **S-stationarity** of `xStar` for `(SPO)`: existence of multipliers `(lam, μ)`. -/
def IsSPSStationary (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ), P.IsSPSStationaryWith xStar lam μ
lemma isSPSStationary_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSPSStationary xStar = ∃ lam μ, P.IsSPSStationaryWith xStar lam μ := rfl
@[simp, grind =] lemma isSPSStationary_iff (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsSPSStationary xStar ↔ ∃ lam μ, P.IsSPSStationaryWith xStar lam μ := Iff.rfl

/-- Equivalence between `P.IsSPSStationaryWith xStar lam μ` and KKT stationarity of
`P.tightenedNLP xStar` (together with `0 ≤ xStar`). -/
theorem isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    P.IsSPSStationaryWith xStar lam μ ↔ (∀ k, 0 ≤ xStar k) ∧
      ∃ γ : {k : Fin n // xStar k = 0} → ℝ,
        (P.tightenedNLP xStar).IsKKTPoint xStar (Sum.elim (-μ) γ) lam := by
  classical
  let K := {k : Fin n // xStar k = 0}
  rw [isSPSStationaryWith_iff]
  constructor
  · rintro ⟨hx, hstat, hlam_nn, hcomp⟩
    let r := ∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) +
      (∑ j, μ j • ∇ (P.eqCon j) xStar)
    refine ⟨hx.coord_nonneg, fun k ↦ r k.1,
      ((P.tightenedNLP xStar).isKKTPoint_iff_gradient xStar _ lam).2
        ⟨hx.tightenedNLP_isFeasible, hlam_nn, fun i ↦ by simp [hcomp i], ?_⟩⟩
    ext k; rw [Fintype.sum_sum_type]
    have h1 : (∑ j : Fin p, (Sum.elim (-μ) (fun u : K ↦ r u.1) (Sum.inl j) •
        ∇ ((P.tightenedNLP xStar).eqCon (Sum.inl j)) xStar)) k =
        -(∑ j : Fin p, μ j • ∇ (P.eqCon j) xStar) k := by simp
    have h2 : (∑ u : K, (Sum.elim (-μ) (fun u : K ↦ r u.1) (Sum.inr u) •
        ∇ ((P.tightenedNLP xStar).eqCon (Sum.inr u)) xStar)) k =
        if xStar k = 0 then r k else 0 := by
      rw [eucl_proj_sum Finset.univ]
      simp only [Sum.elim_inr, tightenedNLP_eqCon_inr, gradient_coord_single]
      by_cases hk : xStar k = 0
      · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro u _ hu; simp [show k ≠ u.1 from fun h ↦ hu (Subtype.ext h.symm)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [ite_eq_right hk]; refine Finset.sum_eq_zero fun u _ ↦ ?_
        simp [show k ≠ u.1 from fun h ↦ hk (h ▸ u.2)]
    have h3 : (∑ i : Fin m, (lam i • ∇ ((P.tightenedNLP xStar).ineqCon i) xStar)) k =
        -(∑ i : Fin m, lam i • ∇ (P.ineqCon i) xStar) k := by simp [gradient_neg_fun]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, tightenedNLP_obj]
    rw [h1, h2, h3]
    have hrk : r k = (∇ P.obj xStar) k + (∑ i, lam i • ∇ (P.ineqCon i) xStar) k +
        (∑ j, μ j • ∇ (P.eqCon j) xStar) k := rfl
    by_cases hk : xStar k = 0
    · rw [ite_eq_left hk]; linarith
    · rw [ite_eq_right hk]; have h0 := hstat k hk; change r k = 0 at h0; linarith
  · rintro ⟨hx_nn, γ, hkkt⟩
    rcases ((P.tightenedNLP xStar).isKKTPoint_iff_gradient xStar _ lam).1 hkkt with
      ⟨htfeas, hlam_nn, hcomp, hgrad⟩
    rw [P.isFeasible_tightenedNLP_iff] at htfeas
    refine ⟨⟨htfeas.2.2, htfeas.1, hx_nn⟩, fun k hk ↦ ?_, hlam_nn, fun i ↦ by simpa using hcomp i⟩
    have hgk := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hgrad
    rw [Fintype.sum_sum_type] at hgk
    have hγ0 : (∑ u : K, γ u • ∇ ((P.tightenedNLP xStar).eqCon (Sum.inr u)) xStar) k = 0 := by
      rw [eucl_proj_sum Finset.univ]; refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [gradient_coord_single, show k ≠ u.1 from fun h ↦ hk (h ▸ u.2)]
    have hgk' : ∇ P.obj xStar k - (-(∑ j, μ j • ∇ (P.eqCon j) xStar) k +
        (∑ u : K, γ u • ∇ ((P.tightenedNLP xStar).eqCon (Sum.inr u)) xStar) k) -
        (-(∑ i, lam i • ∇ (P.ineqCon i) xStar) k) = 0 := by simpa [gradient_neg_fun] using hgk
    rw [hγ0, add_zero] at hgk'
    change ∇ P.obj xStar k + (∑ i, lam i • ∇ (P.ineqCon i) xStar) k +
      (∑ j, μ j • ∇ (P.eqCon j) xStar) k = 0; linarith

/-- At a feasible point `xStar` of `P`, `P.IsSPSStationary xStar` iff `xStar` is a KKT point of
`P.tightenedNLP xStar`. -/
theorem isSPSStationary_iff_exists_tightenedNLP_isKKTPoint (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar) :
    P.IsSPSStationary xStar ↔
      ∃ μT lam, (P.tightenedNLP xStar).IsKKTPoint xStar μT lam := by
  refine ⟨fun ⟨lam, μ, hS⟩ ↦ ?_, fun ⟨μT, lam, hkkt⟩ ↦ ?_⟩
  · obtain ⟨_, γ, hkkt⟩ :=
      (P.isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint xStar lam μ).1 hS
    exact ⟨Sum.elim (-μ) γ, lam, hkkt⟩
  · refine ⟨lam, fun j ↦ -μT (Sum.inl j),
      (P.isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint _ _ _).2
        ⟨hx.coord_nonneg, fun k ↦ μT (Sum.inr k), ?_⟩⟩
    rwa [show Sum.elim (-(fun j ↦ -μT (Sum.inl j))) (fun k ↦ μT (Sum.inr k)) = μT by
      ext (j | k) <;> simp]

/-- Under `P.HasSPLICQ xStar`, S-stationary multipliers `(lam, μ)` at `xStar` are unique. -/
theorem IsSPSStationaryWith.unique_multipliers_of_hasSPLICQ {P : SparseProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin m → ℝ} {μ₁ μ₂ : Fin p → ℝ}
    (hlicq : P.HasSPLICQ xStar) (h₁ : P.IsSPSStationaryWith xStar lam₁ μ₁)
    (h₂ : P.IsSPSStationaryWith xStar lam₂ μ₂) : lam₁ = lam₂ ∧ μ₁ = μ₂ := by
  obtain ⟨_, γ₁, hk₁⟩ := (P.isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint _ _ _).1 h₁
  obtain ⟨_, γ₂, hk₂⟩ := (P.isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint _ _ _).1 h₂
  obtain ⟨hμ, hlam⟩ := hk₁.unique_multipliers_of_hasLICQ
    ((P.hasSPLICQ_iff_tightenedNLP_hasLICQ xStar).1 hlicq) hk₂
  exact ⟨hlam, funext fun j ↦ by simpa using congr_fun hμ (Sum.inl j)⟩

/-- **First-order S-stationarity necessity under SP-RCPLD**. -/
theorem isSPSStationary_of_isLocalMinOn_hasSPRCPLD (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hx : P.IsFeasible xStar)
    (hmin : IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar)
    (hf : ContDiffAt ℝ 1 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) (hrcpld : P.HasSPRCPLD xStar) :
    P.IsSPSStationary xStar := by
  have hEq_t : ∀ u, ContDiffAt ℝ 1 ((P.tightenedNLP xStar).eqCon u) xStar := by
    rintro (j | k)
    · exact hEq j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k.1).contDiff.contDiffAt
  have hIneq_t : ∀ i, ContDiffAt ℝ 1 ((P.tightenedNLP xStar).ineqCon i) xStar :=
    fun i ↦ (hIneq i).neg
  have hakkt := (P.tightenedNLP xStar).isAKKTPoint_of_isLocalMinOn hx.tightenedNLP_isFeasible
    (P.isLocalMinOn_tightenedNLP_of_isLocalMinOn_spo hx hmin) hf hEq_t hIneq_t
  have hreg := ((P.hasSPRCPLD_iff_tightenedNLP_hasRCPLD xStar).1 hrcpld).hasAKKTRegularity
    (fun u ↦ (hEq_t u).continuousAt_fderiv one_ne_zero)
    (fun i ↦ (hIneq_t i).continuousAt_fderiv one_ne_zero)
  exact (P.isSPSStationary_iff_exists_tightenedNLP_isKKTPoint hx).2 <|
    (P.tightenedNLP xStar).exists_isKKTPoint_of_isAKKTPoint_hasAKKTRegularity hakkt hreg
      (hf.continuousAt_fderiv one_ne_zero) (fun i ↦ (hIneq_t i).continuousAt)
      (fun i ↦ (hIneq_t i).continuousAt_fderiv one_ne_zero)

/-- **First-order S-stationarity necessity under SP-MFCQ**. -/
theorem isSPSStationary_of_isLocalMinOn_hasSPMFCQ (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hx : P.IsFeasible xStar)
    (hmin : IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar)
    (hf : DifferentiableAt ℝ P.obj xStar) (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) (hmfcq : P.HasSPMFCQ xStar) :
    P.IsSPSStationary xStar := by
  have hEq_t : ∀ u, HasStrictFDerivAt ((P.tightenedNLP xStar).eqCon u)
      (fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar) xStar := by
    rintro (j | k)
    · exact (hEq j).hasStrictFDerivAt_fderiv one_ne_zero
    · exact hasStrictFDerivAt_coord_proj k.1 xStar
  exact (P.isSPSStationary_iff_exists_tightenedNLP_isKKTPoint hx).2 <|
    (P.tightenedNLP xStar).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hx.tightenedNLP_isFeasible
      (P.isLocalMinOn_tightenedNLP_of_isLocalMinOn_spo hx hmin) hf hEq_t
      (fun i ↦ (hIneq i).neg) ((P.hasSPMFCQ_iff_tightenedNLP_hasMFCQ xStar).1 hmfcq)

/-- **First-order S-stationarity necessity and multiplier uniqueness under SP-LICQ**. -/
theorem existsUnique_isSPSStationaryWith_of_isLocalMinOn_hasSPLICQ (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hx : P.IsFeasible xStar)
    (hmin : IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar)
    (hf : DifferentiableAt ℝ P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) (hlicq : P.HasSPLICQ xStar) :
    ∃! q : (Fin m → ℝ) × (Fin p → ℝ), P.IsSPSStationaryWith xStar q.1 q.2 := by
  obtain ⟨lam, μ, hS⟩ := P.isSPSStationary_of_isLocalMinOn_hasSPMFCQ hx hmin hf
    (fun i ↦ (hIneq i).differentiableAt one_ne_zero) hEq hlicq.hasSPMFCQ
  exact ⟨(lam, μ), hS, fun q hq ↦
    let hu := hq.unique_multipliers_of_hasSPLICQ hlicq hS; Prod.ext hu.1 hu.2⟩

/-- **Variational-analytic bridge under SP-MFCQ**: for `0 < ρ`, `P.IsSPSStationary xStar` is
equivalent to composite `IsSStationary` of `(P.obj · : EReal) + l0PenaltyEReal ρ ·` over
`(P.tightenedNLP xStar).feasibleSet`. -/
theorem isSPSStationary_iff_isSStationary_tightenedNLP_of_hasSPMFCQ (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (hx : P.IsFeasible xStar)
    (hf : DifferentiableAt ℝ P.obj xStar) (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) (hmfcq : P.HasSPMFCQ xStar) :
    P.IsSPSStationary xStar ↔
      IsSStationary (fun y ↦ (P.obj y : EReal) + l0PenaltyEReal ρ y)
        (P.tightenedNLP xStar).feasibleSet xStar := by
  classical
  have hEq_t : ∀ u, HasStrictFDerivAt ((P.tightenedNLP xStar).eqCon u)
      (fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar) xStar := by
    rintro (j | k)
    · exact (hEq j).hasStrictFDerivAt_fderiv one_ne_zero
    · exact hasStrictFDerivAt_coord_proj k.1 xStar
  have hmfcq_t := (P.hasSPMFCQ_iff_tightenedNLP_hasMFCQ xStar).1 hmfcq
  rw [isSStationary_add_l0PenaltyEReal_iff_of_differentiableAt hρ hf]
  constructor
  · intro hS
    obtain ⟨μT, lam, hkkt⟩ := (P.isSPSStationary_iff_exists_tightenedNLP_isKKTPoint hx).1 hS
    refine ⟨hx.tightenedNLP_isFeasible, 0, fun _ _ ↦ rfl, ?_⟩
    rw [map_zero, add_zero, (P.tightenedNLP xStar).mem_frechetNormalCone_feasibleSet_iff_of_hasMFCQ
      hx.tightenedNLP_isFeasible hEq_t (fun i ↦ (hIneq i).neg) hmfcq_t]
    exact ⟨μT, lam, hkkt.2.1, hkkt.compl_slackness,
      neg_inj.2 (by have h := hkkt.stationarity; rw [sub_sub, sub_eq_zero] at h; exact h)⟩
  · rintro ⟨_, s, hs0, hN⟩
    rw [(P.tightenedNLP xStar).mem_frechetNormalCone_feasibleSet_iff_of_hasMFCQ
      hx.tightenedNLP_isFeasible hEq_t (fun i ↦ (hIneq i).neg) hmfcq_t] at hN
    obtain ⟨μT, lam, hlam_nn, hcomp, hneg_eq⟩ := hN; rw [neg_inj] at hneg_eq
    refine (P.isSPSStationary_iff_exists_tightenedNLP_isKKTPoint hx).2
      ⟨Sum.elim (fun j ↦ μT (Sum.inl j)) (fun k ↦ μT (Sum.inr k) - s k.1), lam,
        hx.tightenedNLP_isFeasible, hlam_nn, hcomp, ?_⟩
    have hs_decomp : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s =
        ∑ k : {k : Fin n // xStar k = 0},
          s k.1 • fderiv ℝ ((P.tightenedNLP xStar).eqCon (Sum.inr k)) xStar := by
      ext v
      have hlhs : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s v = ∑ k, s k * v k := by
        rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      have hrhs : (∑ k : {k : Fin n // xStar k = 0},
          s k.1 • fderiv ℝ ((P.tightenedNLP xStar).eqCon (Sum.inr k)) xStar) v =
          ∑ k : {k : Fin n // xStar k = 0}, s k.1 * v k.1 := by
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, tightenedNLP_eqCon_inr, fderiv_coord_proj]; rfl
      rw [hlhs, hrhs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ xStar k = 0)]
      have hin : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ xStar k = 0), s k * v k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hs0 k (Finset.mem_filter.1 hk).2, zero_mul]
      rw [hin, add_zero, Finset.sum_subtype (Finset.univ.filter (fun k : Fin n ↦ xStar k = 0))
        (p := fun k : Fin n ↦ xStar k = 0) (fun _ ↦ by simp)]
    have hsum_eq : (∑ u, Sum.elim (fun j ↦ μT (Sum.inl j)) (fun k ↦ μT (Sum.inr k) - s k.1) u •
        fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar) =
        (∑ u, μT u • fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hs_decomp]
      simp only [Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib]; abel
    rw [tightenedNLP_obj, hsum_eq, eq_sub_of_add_eq hneg_eq]; abel

/-- Every S-stationary point under `HasSPMFCQ` is also composite M-stationary on
`(P.tightenedNLP xStar).feasibleSet` when `0 < ρ`. -/
theorem IsSPSStationary.isMStationary_tightenedNLP_of_hasSPMFCQ {P : SparseProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hS : P.IsSPSStationary xStar) (hρ : 0 < ρ)
    (hx : P.IsFeasible xStar) (hf : DifferentiableAt ℝ P.obj xStar)
    (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar) (hmfcq : P.HasSPMFCQ xStar) :
    IsMStationary (fun y ↦ (P.obj y : EReal) + l0PenaltyEReal ρ y)
      (P.tightenedNLP xStar).feasibleSet xStar :=
  ((P.isSPSStationary_iff_isSStationary_tightenedNLP_of_hasSPMFCQ hρ hx hf hIneq hEq hmfcq).1
    hS).isMStationary

end SStationarity

/-! ### 4. Empty Bi-Active Set and KKT Equivalence for `(SPO)`, `(SPOref)`, and `(SPOcp)` -/

section KKTEquivalence
variable {n m p : ℕ}

private lemma fderiv_comp_fst_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ φ z.1) (x, y) (dx, dy) = fderiv ℝ φ x dx := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact DFunLike.congr_fun
      ((hφ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ φ z.1) (x, y) := fun h ↦ hφ <| by
      have hc := h.comp (x := x) ((differentiableAt_id (𝕜 := ℝ) (E := E)).prodMk
        (differentiableAt_const (𝕜 := ℝ) y))
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hφ]; simp

private lemma fderiv_comp_snd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : F → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ ψ z.2) (x, y) (dx, dy) = fderiv ℝ ψ y dy := by
  by_cases hψ : DifferentiableAt ℝ ψ y
  · exact DFunLike.congr_fun
      ((hψ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ ψ z.2) (x, y) := fun h ↦
      hψ (h.comp y ((differentiableAt_const (𝕜 := ℝ) x).prodMk
        (differentiableAt_id (𝕜 := ℝ) (E := F))))
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hψ]; simp

private lemma hasFDerivAt_coord_mul (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1 i * w.2 i)
      (z.2 i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) +
        z.1 i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))) z := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
  change z.1 i * dy i + z.2 i * dx i = z.2 i * dx i + z.1 i * dy i
  ring

private lemma fderiv_coord_mul_apply (i : Fin n) (x y dx dy : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1 i * w.2 i)
      (x, y) (dx, dy) = y i * dx i + x i * dy i := by
  rw [(hasFDerivAt_coord_mul i (x, y)).fderiv]; simp

private lemma fderiv_inner_pair_apply (x y dx dy : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪w.1, w.2⟫_ℝ)
      (x, y) (dx, dy) = ⟪y, dx⟫_ℝ + ⟪x, dy⟫_ℝ := by
  rw [((isBoundedBilinearMap_inner (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt (x, y)).fderiv]
  simp only [IsBoundedBilinearMap.deriv_apply, add_comm]
  rw [real_inner_comm dx y]

private lemma sum_mul_single_one (f : Fin n → ℝ) (k : Fin n) :
    (∑ j : Fin n, f j * (EuclideanSpace.single k (1 : ℝ)) j) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Coordinate decomposition of the stationarity residual for `spRefNLP`. -/
theorem fderiv_spRefNLP_stationarity_apply (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (μ : Fin p → ℝ) (γ : Fin n → ℝ) (lam : Fin m → ℝ) (νx : Fin n → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hpen : ∀ k, DifferentiableAt ℝ (pen k) (y k))
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (P.spRefNLP pen).obj (x, y) -
      (∑ u, Sum.elim (-μ) γ u • fderiv ℝ ((P.spRefNLP pen).eqCon u) (x, y)) -
      (∑ v, Sum.elim lam νx v • fderiv ℝ ((P.spRefNLP pen).ineqCon v) (x, y))) (dx, dy) =
      (∑ k : Fin n, (∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
        (∑ j, μ j • ∇ (P.eqCon j) x)) k * dx k) +
      (∑ k : Fin n, deriv (pen k) (y k) * dy k) -
      (∑ k : Fin n, γ k * (y k * dx k + x k * dy k)) -
      (∑ k : Fin n, νx k * dx k) := by
  have hobj : fderiv ℝ (P.spRefNLP pen).obj (x, y) (dx, dy) =
      ⟪∇ P.obj x, dx⟫_ℝ + ∑ k : Fin n, deriv (pen k) (y k) * dy k := by
    have h1 := hf.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
    have h2 := (hasFDerivAt_penaltyFun fun k ↦ (hpen k).hasDerivAt).comp (x, y)
      (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
    have hc : (P.spRefNLP pen).obj = fun z ↦ P.obj z.1 + penaltyFun pen z.2 := rfl
    rw [hc]; refine (DFunLike.congr_fun ((h1.fun_add h2).fderiv) (dx, dy)).trans ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, fderiv_apply_eq_inner_gradient]
    rfl
  simp only [sub_apply, Fintype.sum_sum_type, add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, hobj]
  have heq1 : ∑ j : Fin p, -μ j * fderiv ℝ ((P.spRefNLP pen).eqCon (Sum.inl j)) (x, y) (dx, dy) =
      -∑ j : Fin p, μ j * ⟪∇ (P.eqCon j) x, dx⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (P.spRefNLP pen).eqCon (Sum.inl j) = fun z ↦ P.eqCon j z.1 := rfl
    rw [hc, fderiv_comp_fst_apply (P.eqCon j), fderiv_apply_eq_inner_gradient]; ring
  have heq2 : ∑ k : Fin n, γ k * fderiv ℝ ((P.spRefNLP pen).eqCon (Sum.inr k)) (x, y) (dx, dy) =
      ∑ k : Fin n, γ k * (y k * dx k + x k * dy k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hc : (P.spRefNLP pen).eqCon (Sum.inr k) = fun w ↦ w.1 k * w.2 k := rfl
      rw [hc, fderiv_coord_mul_apply]
  have hi1 : ∑ i : Fin m, lam i * fderiv ℝ ((P.spRefNLP pen).ineqCon (Sum.inl i)) (x, y) (dx, dy) =
      -∑ i : Fin m, lam i * ⟪∇ (P.ineqCon i) x, dx⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : (P.spRefNLP pen).ineqCon (Sum.inl i) = fun z ↦ -P.ineqCon i z.1 := rfl
    rw [hc, fderiv_comp_fst_apply (fun z ↦ -P.ineqCon i z), fderiv_neg_fun,
      neg_apply, fderiv_apply_eq_inner_gradient]; ring
  have hi2 : ∑ k : Fin n, νx k * fderiv ℝ ((P.spRefNLP pen).ineqCon (Sum.inr k)) (x, y) (dx, dy) =
      ∑ k : Fin n, νx k * dx k :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hc : (P.spRefNLP pen).ineqCon (Sum.inr k) = fun z ↦ z.1 k := rfl
      rw [hc, fderiv_comp_fst_apply (fun z : EuclideanSpace ℝ (Fin n) ↦ z k), fderiv_coord_proj]
      rfl
  let r := ∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, μ j • ∇ (P.eqCon j) x)
  have hr : ⟪∇ P.obj x, dx⟫_ℝ + (∑ i, lam i * ⟪∇ (P.ineqCon i) x, dx⟫_ℝ) +
      (∑ j, μ j * ⟪∇ (P.eqCon j) x, dx⟫_ℝ) = ∑ k : Fin n, r k * dx k := by
    have hr1 : ⟪r, dx⟫_ℝ = ⟪∇ P.obj x, dx⟫_ℝ + (∑ i, lam i * ⟪∇ (P.ineqCon i) x, dx⟫_ℝ) +
        (∑ j, μ j * ⟪∇ (P.eqCon j) x, dx⟫_ℝ) := by
      simp only [r, inner_add_left, sum_inner, real_inner_smul_left]
    rw [← hr1, PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [heq1, heq2, hi1, hi2]; linarith

/-- Coordinate decomposition of the stationarity residual for `spCpNLP`. -/
theorem fderiv_spCpNLP_stationarity_apply (P : SparseProgram n m p)
    (pen : Fin n → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (μ : Fin p → ℝ) (γ : Fin n → ℝ) (lam : Fin m → ℝ) (νx νy : Fin n → ℝ)
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (P.spCpNLP pen).obj (x, y) -
      (∑ u, Sum.elim (-μ) γ u • fderiv ℝ ((P.spCpNLP pen).eqCon u) (x, y)) -
      (∑ v, Sum.elim lam (Sum.elim νx νy) v • fderiv ℝ ((P.spCpNLP pen).ineqCon v) (x, y)))
      (dx, dy) =
      (fderiv ℝ (P.spRefNLP pen).obj (x, y) -
        (∑ u, Sum.elim (-μ) γ u • fderiv ℝ ((P.spRefNLP pen).eqCon u) (x, y)) -
        (∑ v, Sum.elim lam νx v • fderiv ℝ ((P.spRefNLP pen).ineqCon v) (x, y))) (dx, dy) -
      ∑ k : Fin n, νy k * dy k := by
  have hy_sum : (∑ k : Fin n, νy k •
      fderiv ℝ ((P.spCpNLP pen).ineqCon (Sum.inr (Sum.inr k))) (x, y)) (dx, dy) =
      ∑ k : Fin n, νy k * dy k := by
    rw [FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hc : (P.spCpNLP pen).ineqCon (Sum.inr (Sum.inr k)) = fun z ↦ z.2 k := rfl
    rw [hc, fderiv_comp_snd_apply (fun z : EuclideanSpace ℝ (Fin n) ↦ z k), fderiv_coord_proj]; rfl
  have hsplit : (∑ v, Sum.elim lam (Sum.elim νx νy) v •
      fderiv ℝ ((P.spCpNLP pen).ineqCon v) (x, y)) (dx, dy) =
      (∑ v, Sum.elim lam νx v • fderiv ℝ ((P.spRefNLP pen).ineqCon v) (x, y)) (dx, dy) +
        ∑ k : Fin n, νy k * dy k := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hc1 : ∀ i, (P.spCpNLP pen).ineqCon (Sum.inl i) = (P.spRefNLP pen).ineqCon (Sum.inl i) :=
      fun _ ↦ rfl
    have hc2 : ∀ k, (P.spCpNLP pen).ineqCon (Sum.inr (Sum.inl k)) =
        (P.spRefNLP pen).ineqCon (Sum.inr k) := fun _ ↦ rfl
    simp only [Sum.elim_inl, Sum.elim_inr, add_apply, hy_sum, hc1, hc2]; ring
  have h0 : (P.spCpNLP pen).obj = (P.spRefNLP pen).obj := rfl
  have h1 : (P.spCpNLP pen).eqCon = (P.spRefNLP pen).eqCon := rfl
  simp only [sub_apply, h0, h1, hsplit]; ring

private lemma fderiv_spCpScalarNLP_stationarity_apply (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (μ : Fin p → ℝ) (η : ℝ) (lam : Fin m → ℝ) (νx νy : Fin n → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hpen : ∀ k, DifferentiableAt ℝ (pen k) (y k))
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (P.spCpScalarNLP pen).obj (x, y) -
      (∑ u, Sum.elim (-μ) (fun _ : Unit ↦ η) u • fderiv ℝ ((P.spCpScalarNLP pen).eqCon u) (x, y)) -
      (∑ v, Sum.elim lam (Sum.elim νx νy) v •
        fderiv ℝ ((P.spCpScalarNLP pen).ineqCon v) (x, y))) (dx, dy) =
      (∑ k : Fin n, (∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
        (∑ j, μ j • ∇ (P.eqCon j) x)) k * dx k) +
      (∑ k : Fin n, deriv (pen k) (y k) * dy k) -
      (∑ k : Fin n, η * (y k * dx k + x k * dy k)) -
      (∑ k : Fin n, νx k * dx k) - (∑ k : Fin n, νy k * dy k) := by
  have href := P.fderiv_spCpNLP_stationarity_apply pen x y μ (fun _ ↦ η) lam νx νy dx dy
  rw [P.fderiv_spRefNLP_stationarity_apply μ (fun _ ↦ η) lam νx hf hpen dx dy] at href
  have heq_sc : (∑ u, Sum.elim (-μ) (fun _ : Unit ↦ η) u •
      fderiv ℝ ((P.spCpScalarNLP pen).eqCon u) (x, y)) (dx, dy) =
      (∑ u, Sum.elim (-μ) (fun _ : Fin n ↦ η) u •
        fderiv ℝ ((P.spCpNLP pen).eqCon u) (x, y)) (dx, dy) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hc1 : ∀ j, (P.spCpScalarNLP pen).eqCon (Sum.inl j) =
        (P.spCpNLP pen).eqCon (Sum.inl j) := fun _ ↦ rfl
    simp only [Sum.elim_inl, Sum.elim_inr, add_apply, hc1]; congr 1
    rw [Fintype.sum_unique]
    have hsc : fderiv ℝ ((P.spCpScalarNLP pen).eqCon (Sum.inr ())) (x, y) (dx, dy) =
        ⟪y, dx⟫_ℝ + ⟪x, dy⟫_ℝ := fderiv_inner_pair_apply x y dx dy
    have hcp : ∀ k, fderiv ℝ ((P.spCpNLP pen).eqCon (Sum.inr k)) (x, y) (dx, dy) =
        y k * dx k + x k * dy k := fun k ↦ fderiv_coord_mul_apply k x y dx dy
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsc, FunLike.coe_sum,
      Finset.sum_apply, hcp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h0 : (P.spCpScalarNLP pen).obj = (P.spCpNLP pen).obj := rfl
  have h1 : (P.spCpScalarNLP pen).ineqCon = (P.spCpNLP pen).ineqCon := rfl
  rw [← href]; simp only [sub_apply, h0, h1, heq_sc]

/-- **Canonical $y$-vector structure at any KKT point of `spCpNLP`**. -/
theorem snd_eq_canonicalY_of_spCpNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μCp : Fin p ⊕ Fin n → ℝ} {lamCp : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hkkt : (P.spCpNLP pen).IsKKTPoint (xStar, yStar) μCp lamCp) :
    yStar = canonicalY s xStar := by
  have hfeas := (P.isFeasible_spCpNLP_iff pen (xStar, yStar)).1 hkkt.1
  have hμ_eq : Sum.elim (-(fun j ↦ -μCp (Sum.inl j))) (fun k ↦ μCp (Sum.inr k)) = μCp := by
    ext (j | k) <;> simp
  have hlam_eq : Sum.elim (fun i ↦ lamCp (Sum.inl i))
      (Sum.elim (fun k ↦ lamCp (Sum.inr (Sum.inl k)))
        (fun k ↦ lamCp (Sum.inr (Sum.inr k)))) = lamCp := by ext (i | (k | k)) <;> rfl
  ext k; by_cases hxk : xStar k = 0
  · rw [canonicalY_apply_of_eq_zero s hxk]
    have heval := congr_arg (fun L ↦ L ((0, EuclideanSpace.single k 1) : _ × _)) hkkt.stationarity
    rw [← hμ_eq, ← hlam_eq, P.fderiv_spCpNLP_stationarity_apply pen xStar yStar _ _ _ _ _ 0 _,
      P.fderiv_spRefNLP_stationarity_apply _ _ _ _ hf (fun j ↦ (hdiff j) _)] at heval
    simp only [PiLp.zero_apply, mul_zero, zero_add, Finset.sum_const_zero, sub_zero, zero_apply,
      sum_mul_single_one] at heval
    have hγ0 : ∑ j : Fin n,
        μCp (Sum.inr j) * (xStar j * (EuclideanSpace.single k (1 : ℝ)) j) = 0 := by
      have h' := sum_mul_single_one (fun j ↦ μCp (Sum.inr j) * xStar j) k
      simp only [mul_assoc, hxk, mul_zero] at h'; exact h'
    rw [hγ0, sub_zero] at heval
    have hderiv_eq : deriv (pen k) (yStar k) = lamCp (Sum.inr (Sum.inr k)) := by linarith
    have hy_pos : 0 < yStar k := lt_of_lt_of_le (hpen k).s_pos <|
      ((hpen k).deriv_nonneg_iff (hdiff k) _).1 (hderiv_eq ▸ hkkt.2.1 (Sum.inr (Sum.inr k)))
    have hcs := hkkt.compl_slackness (Sum.inr (Sum.inr k))
    have hlam0 : lamCp (Sum.inr (Sum.inr k)) = 0 :=
      (mul_eq_zero.1 (by simpa using hcs)).resolve_right hy_pos.ne'
    exact ((hpen k).deriv_eq_zero_iff (hdiff k) _).1 (hderiv_eq.trans hlam0)
  · rw [canonicalY_apply_of_ne_zero s hxk]; exact (mul_eq_zero.1 (hfeas.2.2.2 k)).resolve_left hxk

/-- **Empty bi-active set at any KKT point of `spCpNLP`**: `biactiveSet xStar yStar = ∅`. -/
theorem biactiveSet_eq_empty_of_spCpNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μCp : Fin p ⊕ Fin n → ℝ} {lamCp : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hkkt : (P.spCpNLP pen).IsKKTPoint (xStar, yStar) μCp lamCp) :
    biactiveSet xStar yStar = ∅ := by
  rw [P.snd_eq_canonicalY_of_spCpNLP_isKKTPoint hpen hdiff hf hkkt, biactiveSet_eq_inter,
    zeroIndices_canonicalY (fun k ↦ (hpen k).s_pos.ne') xStar, Set.inter_compl_self]

/-- **Canonical $y$-vector structure at any KKT point of `spCpScalarNLP`**. -/
theorem snd_eq_canonicalY_of_spCpScalarNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μSc : Fin p ⊕ Unit → ℝ} {lamSc : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hkkt : (P.spCpScalarNLP pen).IsKKTPoint (xStar, yStar) μSc lamSc) :
    yStar = canonicalY s xStar := by
  have hfeas := (P.isFeasible_spCpScalarNLP_iff pen (xStar, yStar)).1 hkkt.1
  have hμ_eq : Sum.elim (-(fun j ↦ -μSc (Sum.inl j))) (fun _ : Unit ↦ μSc (Sum.inr ())) = μSc := by
    ext (j | ⟨⟩) <;> simp
  have hlam_eq : Sum.elim (fun i ↦ lamSc (Sum.inl i))
      (Sum.elim (fun k ↦ lamSc (Sum.inr (Sum.inl k)))
        (fun k ↦ lamSc (Sum.inr (Sum.inr k)))) = lamSc := by ext (i | (k | k)) <;> rfl
  ext k; by_cases hxk : xStar k = 0
  · rw [canonicalY_apply_of_eq_zero s hxk]
    have heval := congr_arg (fun L ↦ L ((0, EuclideanSpace.single k 1) : _ × _)) hkkt.stationarity
    rw [← hμ_eq, ← hlam_eq, P.fderiv_spCpScalarNLP_stationarity_apply _ _ _ _ _ hf
      (fun j ↦ (hdiff j) _) 0 (EuclideanSpace.single k 1)] at heval
    simp only [PiLp.zero_apply, mul_zero, zero_add, Finset.sum_const_zero, sub_zero, zero_apply,
      sum_mul_single_one] at heval
    have hη0 : ∑ j : Fin n,
        μSc (Sum.inr ()) * (xStar j * (EuclideanSpace.single k (1 : ℝ)) j) = 0 := by
      have h' := sum_mul_single_one (fun j ↦ μSc (Sum.inr ()) * xStar j) k
      simp only [mul_assoc, hxk, mul_zero] at h'; exact h'
    rw [hη0, sub_zero] at heval
    have hderiv_eq : deriv (pen k) (yStar k) = lamSc (Sum.inr (Sum.inr k)) := by linarith
    have hy_pos : 0 < yStar k := lt_of_lt_of_le (hpen k).s_pos <|
      ((hpen k).deriv_nonneg_iff (hdiff k) _).1 (hderiv_eq ▸ hkkt.2.1 (Sum.inr (Sum.inr k)))
    have hcs := hkkt.compl_slackness (Sum.inr (Sum.inr k))
    have hlam0 : lamSc (Sum.inr (Sum.inr k)) = 0 :=
      (mul_eq_zero.1 (by simpa using hcs)).resolve_right hy_pos.ne'
    exact ((hpen k).deriv_eq_zero_iff (hdiff k) _).1 (hderiv_eq.trans hlam0)
  · rw [canonicalY_apply_of_ne_zero s hxk]; exact (mul_eq_zero.1 (hfeas.2.2.2 k)).resolve_left hxk

/-- **Empty bi-active set at any KKT point of `spCpScalarNLP`**: `biactiveSet xStar yStar = ∅`. -/
theorem biactiveSet_eq_empty_of_spCpScalarNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μSc : Fin p ⊕ Unit → ℝ} {lamSc : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hkkt : (P.spCpScalarNLP pen).IsKKTPoint (xStar, yStar) μSc lamSc) :
    biactiveSet xStar yStar = ∅ := by
  rw [P.snd_eq_canonicalY_of_spCpScalarNLP_isKKTPoint hpen hdiff hf hkkt, biactiveSet_eq_inter,
    zeroIndices_canonicalY (fun k ↦ (hpen k).s_pos.ne') xStar, Set.inter_compl_self]

/-- Multiplier-preserving equivalence between `P.IsSPSStationaryWith xStar lam μ` and KKT
stationarity of `P.spRefNLP pen` at `(xStar, canonicalY s xStar)`. -/
theorem isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (hf : DifferentiableAt ℝ P.obj xStar) :
    P.IsSPSStationaryWith xStar lam μ ↔
      ∃ (γ νx : Fin n → ℝ), (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
        (Sum.elim (-μ) γ) (Sum.elim lam νx) := by
  classical
  let yStar := canonicalY s xStar
  let r := ∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) + (∑ j, μ j • ∇ (P.eqCon j) xStar)
  constructor
  · rintro ⟨hx, hstat, hlam_nn, hcomp⟩
    let γ : Fin n → ℝ := fun k ↦ if xStar k = 0 then r k / s k else deriv (pen k) 0 / xStar k
    refine ⟨γ, 0, (P.isFeasible_spRefNLP_iff pen _).2 ⟨hx, mul_canonicalY_eq_zero s xStar⟩,
      ?_, ?_, ?_⟩
    · rintro (i | k)
      · exact hlam_nn i
      · simp
    · rintro (i | k) <;> simp [hcomp]
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      rw [P.fderiv_spRefNLP_stationarity_apply μ γ lam 0 hf (fun k ↦ (hdiff k) _)]
      have hsum0 : ∑ k : Fin n, (r k * dx k + deriv (pen k) (yStar k) * dy k -
          γ k * (yStar k * dx k + xStar k * dy k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hxk : xStar k = 0
          · have hyk : yStar k = s k := canonicalY_apply_of_eq_zero s hxk
            have hdk : deriv (pen k) (s k) = 0 := ((hpen k).deriv_eq_zero_iff (hdiff k) (s k)).2 rfl
            have hs_ne : s k ≠ 0 := (hpen k).s_pos.ne'
            simp only [γ, ite_eq_left hxk, hxk, hyk, hdk]
            field_simp [hs_ne]; ring
          · have hyk : yStar k = 0 := canonicalY_apply_of_ne_zero s hxk
            have hrk : r k = 0 := hstat k hxk
            simp only [γ, ite_eq_right hxk, hyk, hrk]
            field_simp [hxk]; ring
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      exact hsum0
  · rintro ⟨γ, νx, hkkt⟩
    have hfeas := (P.isFeasible_spRefNLP_iff pen _).1 hkkt.1
    refine ⟨hfeas.1, fun k hxk ↦ ?_, fun i ↦ hkkt.2.1 (Sum.inl i),
      fun i ↦ by simpa using hkkt.compl_slackness (Sum.inl i)⟩
    have hν0 : νx k = 0 :=
      (mul_eq_zero.1 (by simpa using hkkt.compl_slackness (Sum.inr k))).resolve_right hxk
    have hyk : yStar k = 0 := canonicalY_apply_of_ne_zero s hxk
    have heval := congr_arg (fun L ↦ L ((EuclideanSpace.single k 1, 0) : _ × _)) hkkt.stationarity
    rw [P.fderiv_spRefNLP_stationarity_apply μ γ lam νx hf (fun j ↦ (hdiff j) _)] at heval
    simp only [PiLp.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_apply,
      sum_mul_single_one] at heval
    have hγ0 : ∑ j : Fin n, γ j * (yStar j * (EuclideanSpace.single k (1 : ℝ)) j) = 0 := by
      have h' := sum_mul_single_one (fun j ↦ γ j * yStar j) k
      simp only [mul_assoc, hyk, mul_zero] at h'; exact h'
    rw [hγ0, hν0] at heval; linarith

/-- Multiplier-preserving equivalence between KKT stationarity of `P.spRefNLP pen` and KKT
stationarity of `P.spCpNLP pen` at `(xStar, canonicalY s xStar)`. -/
theorem exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (hf : DifferentiableAt ℝ P.obj xStar) :
    (∃ (γ νx : Fin n → ℝ), (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
      (Sum.elim (-μ) γ) (Sum.elim lam νx)) ↔
    (∃ (γ νx νy : Fin n → ℝ), (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
      (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy))) := by
  let yStar := canonicalY s xStar
  constructor
  · rintro ⟨γ, νx, hkkt⟩
    have hfeas := (P.isFeasible_spRefNLP_iff pen _).1 hkkt.1
    refine ⟨γ, νx, 0, (P.isFeasible_spCpNLP_iff pen _).2
      ⟨hfeas.1, hfeas.1.coord_nonneg, canonicalY_nonneg (fun k ↦ (hpen k).s_pos.le) xStar,
        hfeas.2⟩, ?_, ?_, ?_⟩
    · rintro (i | (k | k))
      · exact hkkt.2.1 (Sum.inl i)
      · exact hkkt.2.1 (Sum.inr k)
      · simp
    · rintro (i | (k | k))
      · exact hkkt.compl_slackness (Sum.inl i)
      · exact hkkt.compl_slackness (Sum.inr k)
      · simp
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      rw [P.fderiv_spCpNLP_stationarity_apply pen xStar yStar μ γ lam νx 0]
      simpa using congr_arg (fun L ↦ L (dx, dy)) hkkt.stationarity
  · rintro ⟨γ, νx, νy, hkkt⟩
    have hfeas := (P.isFeasible_spCpNLP_iff pen _).1 hkkt.1
    rw [← P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff lam μ hf]
    refine ⟨hfeas.1, fun k hxk ↦ ?_, fun i ↦ hkkt.2.1 (Sum.inl i),
      fun i ↦ by simpa using hkkt.compl_slackness (Sum.inl i)⟩
    have hν0 : νx k = 0 := (mul_eq_zero.1
      (by simpa using hkkt.compl_slackness (Sum.inr (Sum.inl k)))).resolve_right hxk
    have hyk : yStar k = 0 := canonicalY_apply_of_ne_zero s hxk
    have heval := congr_arg (fun L ↦ L ((EuclideanSpace.single k 1, 0) : _ × _)) hkkt.stationarity
    rw [P.fderiv_spCpNLP_stationarity_apply pen xStar yStar μ γ lam νx νy,
      P.fderiv_spRefNLP_stationarity_apply μ γ lam νx hf (fun j ↦ (hdiff j) _)] at heval
    simp only [PiLp.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, sub_zero, zero_apply,
      sum_mul_single_one] at heval
    have hγ0 : ∑ j : Fin n, γ j * (yStar j * (EuclideanSpace.single k (1 : ℝ)) j) = 0 := by
      have h' := sum_mul_single_one (fun j ↦ γ j * yStar j) k
      simp only [mul_assoc, hyk, mul_zero] at h'; exact h'
    rw [hγ0, hν0] at heval; linarith

/-- Multiplier-preserving equivalence between `P.IsSPSStationaryWith xStar lam μ` and KKT
stationarity of `P.spCpScalarNLP pen` at `(xStar, canonicalY s xStar)`. -/
theorem isSPSStationaryWith_iff_exists_spCpScalarNLP_isKKTPoint (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (hf : DifferentiableAt ℝ P.obj xStar) :
    P.IsSPSStationaryWith xStar lam μ ↔
      ∃ (η : ℝ) (νx νy : Fin n → ℝ), (P.spCpScalarNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
        (Sum.elim (-μ) (fun _ ↦ η)) (Sum.elim lam (Sum.elim νx νy)) := by
  classical
  let yStar := canonicalY s xStar
  let r := ∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) + (∑ j, μ j • ∇ (P.eqCon j) xStar)
  constructor
  · rintro ⟨hx, hstat, hlam_nn, hcomp⟩
    let bound : Fin n → ℝ := fun k ↦
      if xStar k = 0 then |r k| / s k else |deriv (pen k) 0| / xStar k
    have hbound_nn : ∀ k, 0 ≤ bound k := fun k ↦ by
      dsimp only [bound]; split_ifs with hxk
      · exact div_nonneg (abs_nonneg _) (hpen k).s_pos.le
      · exact div_nonneg (abs_nonneg _) (hx.coord_nonneg k)
    let η : ℝ := -(1 + ∑ k : Fin n, bound k)
    let νx : Fin n → ℝ := fun k ↦ if xStar k = 0 then r k - η * s k else 0
    let νy : Fin n → ℝ := fun k ↦ if xStar k = 0 then 0 else deriv (pen k) 0 - η * xStar k
    refine ⟨η, νx, νy, (P.isFeasible_spCpScalarNLP_iff pen _).2
        ⟨hx, hx.coord_nonneg, canonicalY_nonneg (fun k ↦ (hpen k).s_pos.le) xStar,
          mul_canonicalY_eq_zero s xStar⟩, ?_, ?_, ?_⟩
    · rintro (i | (k | k))
      · exact hlam_nn i
      · simp only [Sum.elim_inr, Sum.elim_inl, νx]
        split_ifs with hxk; swap; · exact le_rfl
        have hb : bound k ≤ ∑ j, bound j :=
          Finset.single_le_sum (fun j _ ↦ hbound_nn j) (Finset.mem_univ k)
        have hbk_eq : bound k = |r k| / s k := by simp [bound, hxk]
        have hbk : |r k| / s k ≤ -η := by dsimp only [η]; linarith
        have hmul := mul_le_mul_of_nonneg_right hbk (hpen k).s_pos.le
        rw [div_mul_cancel₀ _ (hpen k).s_pos.ne'] at hmul; linarith [neg_abs_le (r k)]
      · simp only [Sum.elim_inr, νy]
        split_ifs with hxk; · exact le_rfl
        have hxk_pos : 0 < xStar k := lt_of_le_of_ne (hx.coord_nonneg k) (Ne.symm hxk)
        have hb : bound k ≤ ∑ j, bound j :=
          Finset.single_le_sum (fun j _ ↦ hbound_nn j) (Finset.mem_univ k)
        have hbk_eq : bound k = |deriv (pen k) 0| / xStar k := by simp [bound, hxk]
        have hbk : |deriv (pen k) 0| / xStar k ≤ -η := by dsimp only [η]; linarith
        have hmul := mul_le_mul_of_nonneg_right hbk hxk_pos.le
        rw [div_mul_cancel₀ _ hxk] at hmul; linarith [neg_abs_le (deriv (pen k) 0)]
    · rintro (i | (k | k))
      · simp [hcomp i]
      · simp only [Sum.elim_inr, Sum.elim_inl, νx, spCpScalarNLP_ineqCon_inr_inl]
        split_ifs with hxk <;> simp [hxk]
      · simp only [Sum.elim_inr, νy, spCpScalarNLP_ineqCon_inr_inr]
        by_cases hxk : xStar k = 0 <;> simp [hxk]
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      rw [P.fderiv_spCpScalarNLP_stationarity_apply μ η lam νx νy hf (fun k ↦ (hdiff k) _)]
      have hbal : ∑ k : Fin n, (r k * dx k + deriv (pen k) (yStar k) * dy k -
          η * (yStar k * dx k + xStar k * dy k) - νx k * dx k - νy k * dy k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hxk : xStar k = 0
          · have hyk : yStar k = s k := canonicalY_apply_of_eq_zero s hxk
            have hdk : deriv (pen k) (s k) = 0 := ((hpen k).deriv_eq_zero_iff (hdiff k) (s k)).2 rfl
            simp only [νx, νy, ite_eq_left hxk, hxk, hyk, hdk]; ring
          · have hyk : yStar k = 0 := canonicalY_apply_of_ne_zero s hxk
            have hrk : r k = 0 := hstat k hxk
            simp only [νx, νy, ite_eq_right hxk, hyk, hrk]; ring
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hbal
      exact hbal
  · rintro ⟨η, νx, νy, hkkt⟩
    have hfeas := (P.isFeasible_spCpScalarNLP_iff pen _).1 hkkt.1
    refine ⟨hfeas.1, fun k hxk ↦ ?_, fun i ↦ hkkt.2.1 (Sum.inl i),
      fun i ↦ by simpa using hkkt.compl_slackness (Sum.inl i)⟩
    have hν0 : νx k = 0 := (mul_eq_zero.1
      (by simpa using hkkt.compl_slackness (Sum.inr (Sum.inl k)))).resolve_right hxk
    have hyk : yStar k = 0 := canonicalY_apply_of_ne_zero s hxk
    have heval := congr_arg (fun L ↦ L ((EuclideanSpace.single k 1, 0) : _ × _)) hkkt.stationarity
    rw [P.fderiv_spCpScalarNLP_stationarity_apply μ η lam νx νy hf (fun j ↦ (hdiff j) _)] at heval
    simp only [PiLp.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, sub_zero, zero_apply,
      sum_mul_single_one] at heval
    have hη0 : ∑ j : Fin n, η * (yStar j * (EuclideanSpace.single k (1 : ℝ)) j) = 0 := by
      have h' := sum_mul_single_one (fun j ↦ η * yStar j) k
      simp only [mul_assoc, hyk, mul_zero] at h'; exact h'
    rw [hη0, hν0] at heval; linarith

/-- **Equivalence of S-stationarity and KKT conditions of `(SPOref)` and `(SPOcp)`**: for a
differentiable objective `P.obj` at `xStar` and a differentiable sparse penalty family `(pen, s)`,
S-stationarity of `xStar` is equivalent to KKT stationarity at `(xStar, canonicalY s xStar)` for
`spRefNLP`, `spCpNLP`, and `spCpScalarNLP`. -/
theorem sp_kkt_equivalence_tfae (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ P.obj xStar) :
    List.TFAE
      [ P.IsSPSStationary xStar,
        ∃ μRef lamRef, (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar) μRef lamRef,
        ∃ μCp lamCp, (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar) μCp lamCp,
        ∃ μSc lamSc, (P.spCpScalarNLP pen).IsKKTPoint (xStar, canonicalY s xStar) μSc lamSc ] := by
  tfae_have 1 → 2 := fun ⟨lam, μ, hS⟩ ↦
    let ⟨γ, νx, hkkt⟩ :=
      (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff lam μ hf).1 hS
    ⟨Sum.elim (-μ) γ, Sum.elim lam νx, hkkt⟩
  tfae_have 2 → 3 := by
    rintro ⟨μRef, lamRef, hkkt⟩
    rw [show μRef = Sum.elim (-(fun j ↦ -μRef (Sum.inl j))) (fun k ↦ μRef (Sum.inr k)) by
          ext (j | k) <;> simp,
        show lamRef = Sum.elim (fun i ↦ lamRef (Sum.inl i)) (fun k ↦ lamRef (Sum.inr k)) by
          ext (i | k) <;> rfl] at hkkt
    obtain ⟨γ, νx, νy, hkkt_cp⟩ :=
      (P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff _ _ hf).1 ⟨_, _, hkkt⟩
    exact ⟨_, _, hkkt_cp⟩
  tfae_have 3 → 1 := by
    rintro ⟨μCp, lamCp, hkkt_cp⟩
    rw [show μCp = Sum.elim (-(fun j ↦ -μCp (Sum.inl j))) (fun k ↦ μCp (Sum.inr k)) by
          ext (j | k) <;> simp,
        show lamCp = Sum.elim (fun i ↦ lamCp (Sum.inl i))
          (Sum.elim (fun k ↦ lamCp (Sum.inr (Sum.inl k)))
            (fun k ↦ lamCp (Sum.inr (Sum.inr k)))) by ext (i | (k | k)) <;> rfl] at hkkt_cp
    exact ⟨_, _, (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff _ _ hf).2 <|
      (P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff _ _ hf).2
        ⟨_, _, _, hkkt_cp⟩⟩
  tfae_have 1 → 4 := fun ⟨lam, μ, hS⟩ ↦
    let ⟨η, νx, νy, hkkt⟩ :=
      (P.isSPSStationaryWith_iff_exists_spCpScalarNLP_isKKTPoint hpen hdiff lam μ hf).1 hS
    ⟨_, _, hkkt⟩
  tfae_have 4 → 1 := by
    rintro ⟨μSc, lamSc, hkkt_sc⟩
    rw [show μSc = Sum.elim (-(fun j ↦ -μSc (Sum.inl j))) (fun _ : Unit ↦ μSc (Sum.inr ())) by
          ext (j | ⟨⟩) <;> simp,
        show lamSc = Sum.elim (fun i ↦ lamSc (Sum.inl i))
          (Sum.elim (fun k ↦ lamSc (Sum.inr (Sum.inl k)))
            (fun k ↦ lamSc (Sum.inr (Sum.inr k)))) by ext (i | (k | k)) <;> rfl] at hkkt_sc
    exact ⟨_, _, (P.isSPSStationaryWith_iff_exists_spCpScalarNLP_isKKTPoint hpen hdiff _ _ hf).2
      ⟨_, _, _, hkkt_sc⟩⟩
  tfae_finish

end KKTEquivalence

end SparseProgram

end Papers.arxiv_2312_15706

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tattwamasi Amrutam, Yair Hartman, Hanna
   Oppelmayer, "On the amenable subalgebras of group von Neumann algebras", arXiv:2309.10494v2,
   https://arxiv.org/abs/2309.10494v2, DOI: https://doi.org/10.1016/j.jfa.2024.110718. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10494.Defs

import Mathlib.Analysis.RCLike.ContinuousMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Maximal Amenable Invariant Subalgebra and Singularity (`arXiv:2309.10494`)

Formalization of Section 3 and Theorem A of Tattwamasi Amrutam, Yair Hartman, and Hanna
Oppelmayer, *"On the amenable subalgebras of group von Neumann algebras"* (`arXiv:2309.10494`,
*J. Funct. Anal.* 2025), under standard Lean axioms.

## Main declarations

* `singularity`: **Lemma 3.2 (`singularity`)**, showing that for an amenable subalgebra
  `M ≤ L(G)` and a `G`-equivariant unital `*`-homomorphism `π : C(X, ℂ) →⋆ₐ[ℂ] B(ℓ²(G))` from a
  minimal compact Hausdorff `G`-space `X`, if `δ_x ∈ S^M_{τ_0}(C(X))` and `s • x ≠ x`, then
  `τ_0(a λ(s)*) = 0` for all `a ∈ M`.
* `singularity_counterexample_without_equivariance`: genuine-carrier counterexample showing that the
  unqualified statement of Lemma 3.2 without equivariance of the embedding `C(X, ℂ) ↪ B(ℓ²(G))`
  is false even for a finite abelian group `Multiplicative (ZMod 3 × ZMod 3)`.
* `le_amenableRadical_of_invariant_of_amenable`: **Proposition 3.3 (`maximalamenable`)**, proving
  that every `G`-invariant amenable von Neumann subalgebra `M ≤ L(G)` satisfies `M ≤ L(Rad(G))`.
* `amenableRadicalSubVNA`, `amenableRadicalSubVNA_invariant`,
  `isAmenableSubgroupVN_amenableRadicalSubVNA`, `thm_maximalAmenableSubalgebra`: **Theorem A**,
  establishing that `L(Rad(G))` is the largest `G`-invariant amenable von Neumann subalgebra of
  `L(G)`.
* `isFactor_of_invariant_of_amenableRadical_eq_bot`: **Corollary 3.4 (`subfactors`)**, showing
  that if `Rad(G) = ⊥`, then every `G`-invariant von Neumann subalgebra `M ≤ L(G)` is a factor.
-/

public section

namespace Papers.arxiv_2309_10494

open Filter Set Topology VonNeumannAlgebra ContinuousMap
open scoped ComplexOrder ENNReal InnerProductSpace lp Papers.arxiv_2309_10494

/-! ### Section 1: Singularity Lemma (Lemma 3.2) -/

section Singularity

/-- **Lemma 3.2 (`singularity`):** Let `M ≤ L(G)` be a von Neumann subalgebra and `s : G`.
Suppose `X` is a compact Hausdorff `G`-space and `π : C(X, ℂ) →⋆ₐ[ℂ] B(ℓ²(G))` is a
`G`-equivariant unital `*`-homomorphism. If there exists `x ∈ X` with `s • x ≠ x` such that
`δ_x ∈ S^M_{τ_0}(C(X))`, then `τ_0(a λ(s)*) = 0` for all `a ∈ M`.

(The hypotheses `IsAmenableSubgroupVN M`, `s ≠ 1`, `MulAction.IsMinimal G X`, and injectivity
of `π` from the paper's statement are generalized away here, since `IsAmenableSubgroupVN M` follows
from `hinv`, `s ≠ 1` follows from `s • x ≠ x`, and minimality/injectivity are only needed to
embed `C(X)` via `mulEmbed`.) -/
theorem singularity {G : Type*} [Group G]
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) (s : G)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X]
    (π : C(X, ℂ) →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (heqv : ∀ (g : G) (f : C(X, ℂ)),
      star (leftRegularCLM G g) * π f * leftRegularCLM G g =
        π (f.comp ⟨(g • ·), continuous_const_smul g⟩))
    (x : X) (hsx : s • x ≠ x)
    (hinv : complexDiracState X x ∈ mTauInvariantStates G M π) :
    ∀ a : M.1.toVNA, groupTrace G (⟨a.1, M.2 a.2⟩ * star (leftRegularElem G s)) = 0 := by
  rw [mem_mTauInvariantStates_iff] at hinv
  obtain ⟨_, ψ, hψ, heval⟩ := hinv
  have heval' : ∀ f : C(X, ℂ), ψ (π f) = f x := fun f ↦ by
    rw [heval f, complexDiracState_apply]
  rw [mem_extHypertraceSet_iff] at hψ
  obtain ⟨hψ_state, hψ_trace, hψ_cent⟩ := hψ
  obtain ⟨f₀, hf₀_zero, hf₀_one, hf₀_Icc⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hsx)
  have hf₀_sx : f₀ (s • x) = 0 := hf₀_zero (Set.mem_singleton (s • x))
  have hf₀_x : f₀ x = 1 := hf₀_one (Set.mem_singleton x)
  have hf₀_nonneg : ∀ y : X, 0 ≤ f₀ y := fun y ↦ (hf₀_Icc y).1
  let g₀ : C(X, ℝ) := ⟨fun y ↦ Real.sqrt (f₀ y), Real.continuous_sqrt.comp f₀.continuous⟩
  have hg₀_sq : g₀ * g₀ = f₀ := by
    ext y
    exact Real.mul_self_sqrt (hf₀_nonneg y)
  let shiftS : C(X, X) := ⟨(s • ·), continuous_const_smul s⟩
  let F : C(X, ℂ) := f₀.realToRCLike ℂ
  let Fs : C(X, ℂ) := F.comp shiftS
  let Gs : C(X, ℂ) := (g₀.comp shiftS).realToRCLike ℂ
  have hFs_eq : Fs = Gs * Gs := by
    ext y
    simp only [Fs, Gs, F, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
      ContinuousMap.realToRCLike_apply, shiftS]
    exact_mod_cast (congrArg (fun h : C(X, ℝ) ↦ h (s • y)) hg₀_sq).symm
  have hpiFs : π Fs = π Gs * π Gs := by
    rw [hFs_eq, map_mul]
  have hGs_sa : star (π Gs) = π Gs := by
    rw [← map_star, (ContinuousMap.isSelfAdjoint_realToRCLike (𝕜 := ℂ) (f := _)).star_eq]
  have hcov : star (leftRegularCLM G s) * π F = π Fs * star (leftRegularCLM G s) := by
    have h1 := congrArg (· * star (leftRegularCLM G s)) (heqv s F)
    have hunit : leftRegularCLM G s * star (leftRegularCLM G s) = 1 := by
      rw [star_leftRegularCLM, ← leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one]
    simpa only [mul_assoc, hunit, mul_one] using h1
  intro a
  let aG : groupVonNeumannAlgebra G := ⟨a.1, M.2 a.2⟩
  have htrace : groupTrace G (aG * star (leftRegularElem G s)) =
      ψ (a.1 * star (leftRegularCLM G s)) := by
    rw [← hψ_trace (aG * star (leftRegularElem G s))]
    rfl
  have hFx : F x = 1 := by
    simp [F, ContinuousMap.realToRCLike_apply, hf₀_x]
  have hFsx : Fs x = 0 := by
    simp [Fs, F, shiftS, ContinuousMap.realToRCLike_apply, hf₀_sx]
  have hmult : ψ (a.1 * star (leftRegularCLM G s)) =
      ψ ((a.1 * π Gs) * (π Gs * star (leftRegularCLM G s))) := by
    have h1 : ψ ((a.1 * star (leftRegularCLM G s)) * π F) =
        ψ (a.1 * star (leftRegularCLM G s)) := by
      rw [state_mul_right_of_pointEval hψ_state π x heval' F, hFx, mul_one]
    rw [← h1, mul_assoc, hcov, hpiFs]
    simp only [mul_assoc]
  have hcs := state_norm_mul_le_sqrt hψ_state (a.1 * π Gs) (π Gs * star (leftRegularCLM G s))
  have hleft_zero : ψ ((a.1 * π Gs) * star (a.1 * π Gs)) = 0 := by
    calc ψ ((a.1 * π Gs) * star (a.1 * π Gs))
        = ψ (a.1 * (π Fs * star a.1)) := by
          rw [star_mul, hGs_sa, hpiFs]
          simp only [mul_assoc]
      _ = ψ ((π Fs * star a.1) * a.1) := hψ_cent a.1 a.2 (π Fs * star a.1)
      _ = ψ (π Fs * (star a.1 * a.1)) := by rw [mul_assoc]
      _ = Fs x * ψ (star a.1 * a.1) :=
          state_mul_left_of_pointEval hψ_state π x heval' Fs (star a.1 * a.1)
      _ = 0 := by rw [hFsx, zero_mul]
  rw [htrace, hmult]
  rw [hleft_zero, Complex.zero_re, Real.sqrt_zero, zero_mul] at hcs
  exact norm_le_zero_iff.mp hcs

end Singularity

/-! ### Section 2: Counterexample to Unqualified Lemma 3.2 Without Equivariance -/

section Counterexample

private abbrev CounterexG : Type := Multiplicative (ZMod 3 × ZMod 3)

private def counterexH : Subgroup CounterexG where
  carrier := {g | (Multiplicative.toAdd g).2 = 0}
  mul_mem' {a b} ha hb := by
    change (Multiplicative.toAdd (a * b)).2 = 0
    change (Multiplicative.toAdd a).2 = 0 at ha
    change (Multiplicative.toAdd b).2 = 0 at hb
    simp only [toAdd_mul, Prod.snd_add, ha, hb, add_zero]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change (Multiplicative.toAdd a⁻¹).2 = 0
    change (Multiplicative.toAdd a).2 = 0 at ha
    simp only [toAdd_inv, Prod.snd_neg, ha, neg_zero]

private noncomputable def counterexDiag (f : C(ZMod 3, ℂ)) :
    lp (fun _ : CounterexG ↦ ℂ) ∞ :=
  ⟨fun t ↦ f (Multiplicative.toAdd t).2, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨t, rfl⟩
    exact f.norm_coe_le_norm (Multiplicative.toAdd t).2⟩⟩

private lemma counterexDiag_apply (f : C(ZMod 3, ℂ)) (t : CounterexG) :
    counterexDiag f t = f (Multiplicative.toAdd t).2 := rfl

private noncomputable def counterexPi :
    C(ZMod 3, ℂ) →⋆ₐ[ℂ]
      (lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2) where
  toFun f := lp.diagonalCLM (p := 2) (counterexDiag f)
  map_one' := by
    rw [show counterexDiag 1 = 1 from lp.ext rfl]
    exact lp.diagonalCLM_one
  map_mul' f₁ f₂ := by
    rw [show counterexDiag (f₁ * f₂) = counterexDiag f₁ * counterexDiag f₂ from lp.ext rfl]
    exact lp.diagonalCLM_mul _ _
  map_zero' := by
    rw [show counterexDiag 0 = 0 from lp.ext rfl]
    exact lp.diagonalCLM_zero
  map_add' f₁ f₂ := by
    rw [show counterexDiag (f₁ + f₂) = counterexDiag f₁ + counterexDiag f₂ from lp.ext rfl]
    exact lp.diagonalCLM_add _ _
  commutes' c := by
    ext ξ t
    rw [lp.diagonalCLM_apply, counterexDiag_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    simp
  map_star' f := by
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun t ↦ ?_
    rw [lp.diagonalCLM_apply, lp.diagonalCLM_apply, counterexDiag_apply, counterexDiag_apply,
      ContinuousMap.star_apply, RCLike.inner_apply, RCLike.inner_apply]
    simp only [starRingEnd_apply, star_mul']
    ring

private lemma counterexPi_apply (f : C(ZMod 3, ℂ)) (ξ : lp (fun _ : CounterexG ↦ ℂ) 2)
    (t : CounterexG) :
    counterexPi f ξ t = f (Multiplicative.toAdd t).2 * ξ t := by
  simp [counterexPi, counterexDiag_apply]

private noncomputable def counterexPsi :
    WeakDual ℂ (lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2) :=
  StrongDual.toWeakDual
    ((1 / 3 : ℂ) • ∑ u : ZMod 3,
      (innerSL ℂ (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))).comp
        (ContinuousLinearMap.apply ℂ (lp (fun _ : CounterexG ↦ ℂ) 2)
          (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))))

private lemma counterexPsi_apply
    (T : lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2) :
    counterexPsi T = (1 / 3 : ℂ) * ∑ u : ZMod 3,
      ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
        T (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ := by
  dsimp only [counterexPsi]
  rw [StrongDual.toWeakDual_apply]
  simp only [_root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul]

private lemma counterexPsi_mem_stateSpace :
    counterexPsi ∈
      TauCeti.stateSpace (lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · rw [counterexPsi_apply]
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
    have hthird : (0 : ℂ) ≤ (1 / 3 : ℂ) := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) from by norm_num, Complex.zero_le_real]
      norm_num
    refine mul_nonneg hthird (Finset.sum_nonneg fun u _ ↦ ?_)
    exact hpos.inner_nonneg_right (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))
  · rw [counterexPsi_apply]
    have hdiag (u : ZMod 3) :
        ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
          (1 : lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2)
            (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ = 1 := by
      rw [one_apply_eq_self, inner_groupDelta_left, groupDelta_eq_single, lp.single_apply_self]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    norm_num

private lemma counterexPsi_trace (y : groupVonNeumannAlgebra CounterexG) :
    counterexPsi y.1 = groupTrace CounterexG y := by
  rw [counterexPsi_apply]
  have hterm (u : ZMod 3) :
      ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
        y.1 (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ =
        groupTrace CounterexG y := by
    let g : CounterexG := Multiplicative.ofAdd (u, (0 : ZMod 3))
    have hR : rightRegularCLM CounterexG g⁻¹ (groupDelta (1 : CounterexG)) = groupDelta g := by
      rw [rightRegularCLM_groupDelta, one_mul, inv_inv]
    have hcomm : y.1 (rightRegularCLM CounterexG g⁻¹ (groupDelta (1 : CounterexG))) =
        rightRegularCLM CounterexG g⁻¹ (y.1 (groupDelta (1 : CounterexG))) := by
      have hc := DFunLike.congr_fun
        (mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g⁻¹)
          y.1 y.2)
        (groupDelta (1 : CounterexG))
      simpa only [mul_apply_eq_comp] using hc
    have hunit :
        star (rightRegularCLM CounterexG g⁻¹) * rightRegularCLM CounterexG g⁻¹ = 1 := by
      rw [star_rightRegularCLM, ← rightRegularCLM_mul, inv_inv, mul_inv_cancel,
        rightRegularCLM_one]
    calc ⟪groupDelta g, y.1 (groupDelta g)⟫_ℂ
        = ⟪rightRegularCLM CounterexG g⁻¹ (groupDelta (1 : CounterexG)),
            y.1 (rightRegularCLM CounterexG g⁻¹ (groupDelta (1 : CounterexG)))⟫_ℂ := by rw [hR]
      _ = ⟪rightRegularCLM CounterexG g⁻¹ (groupDelta (1 : CounterexG)),
            rightRegularCLM CounterexG g⁻¹ (y.1 (groupDelta (1 : CounterexG)))⟫_ℂ := by rw [hcomm]
      _ = ⟪groupDelta (1 : CounterexG),
            (star (rightRegularCLM CounterexG g⁻¹) * rightRegularCLM CounterexG g⁻¹)
              (y.1 (groupDelta (1 : CounterexG)))⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪groupDelta (1 : CounterexG), y.1 (groupDelta (1 : CounterexG))⟫_ℂ := by
          rw [hunit, one_apply_eq_self]
      _ = groupTrace CounterexG y := (groupTrace_apply y).symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

private lemma starProjection_comm_of_inv_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {A : H →L[ℂ] H} (h1 : ∀ ξ ∈ K, A ξ ∈ K) (h2 : ∀ ξ ∈ K, (star A) ξ ∈ K) :
    K.starProjection * A = A * K.starProjection :=
  (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨by rw [Module.End.mem_invtSubmodule]; exact h1,
       by rw [Module.End.mem_invtSubmodule]; intro ξ hξ
          rw [← ContinuousLinearMap.star_eq_adjoint]; exact h2 ξ hξ⟩)).eq

private lemma counterexPsi_central
    (m : lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2)
    (hm : m ∈ subgroupVonNeumannAlgebra CounterexG counterexH)
    (T : lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2) :
    counterexPsi (m * T) = counterexPsi (T * m) := by
  let S_sub : Submodule ℂ (lp (fun _ : CounterexG ↦ ℂ) 2) :=
    { carrier := {η | ∀ g : CounterexG, g ∉ counterexH → η g = 0}
      add_mem' := fun ha hb g hg ↦ by simp [ha g hg, hb g hg]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hη g hg ↦ by simp [hη g hg] }
  have hS_closed : IsClosed (S_sub : Set (lp (fun _ : CounterexG ↦ ℂ) 2)) := by
    rw [show (S_sub : Set (lp (fun _ : CounterexG ↦ ℂ) 2)) =
        ⋂ g : CounterexG, ⋂ (_ : g ∉ counterexH),
          {η : lp (fun _ : CounterexG ↦ ℂ) 2 | ⟪groupDelta g, η⟫_ℂ = 0} by
      ext η
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, inner_groupDelta_left]
      rfl]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  let _ : CompleteSpace S_sub := hS_closed.completeSpace_coe
  have hProj_comm :
      S_sub.starProjection ∈ (subgroupVonNeumannAlgebra CounterexG counterexH).commutant := by
    rw [subgroupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    have hgen (h : CounterexG) (hh : h ∈ counterexH) :
        leftRegularCLM CounterexG h * S_sub.starProjection =
          S_sub.starProjection * leftRegularCLM CounterexG h :=
      (starProjection_comm_of_inv_sub
        (fun η hη k hk ↦ by
          rw [leftRegularCLM_apply]
          exact hη (h⁻¹ * k) fun hm' ↦ hk (by simpa using counterexH.mul_mem hh hm'))
        (fun η hη k hk ↦ by
          rw [star_leftRegularCLM, leftRegularCLM_apply, inv_inv]
          exact hη (h * k) fun hm' ↦
            hk (by simpa using counterexH.mul_mem (counterexH.inv_mem hh) hm'))).symm
    rintro U (⟨h, hh, rfl⟩ | hU)
    · exact hgen h hh
    · obtain ⟨h, hh, hEq⟩ := Set.mem_star.mp hU
      rw [show U = leftRegularCLM CounterexG h⁻¹ by rw [← star_leftRegularCLM, hEq, star_star]]
      exact hgen h⁻¹ (counterexH.inv_mem hh)
  have hmem_S (x : lp (fun _ : CounterexG ↦ ℂ) 2 →L[ℂ] lp (fun _ : CounterexG ↦ ℂ) 2)
      (hx : x ∈ subgroupVonNeumannAlgebra CounterexG counterexH) (u : ZMod 3) :
      x (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3)))) ∈ S_sub := by
    let δ := groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3)))
    have hδ : δ ∈ S_sub := fun k hk ↦ by
      dsimp only [δ]
      rw [groupDelta_eq_single, lp.single_apply, Pi.single_eq_of_ne]
      intro heq
      apply hk
      rw [heq]
      rfl
    have hc := DFunLike.congr_fun (mem_commutant_iff.mp hProj_comm x hx) δ
    change x (S_sub.starProjection δ) = S_sub.starProjection (x δ) at hc
    rw [Submodule.starProjection_eq_self_iff.mpr hδ] at hc
    change x δ ∈ S_sub
    rw [hc]
    exact Submodule.starProjection_apply_mem S_sub _
  have hparseval (ξ : lp (fun _ : CounterexG ↦ ℂ) 2) (hξ : ξ ∈ S_sub)
      (η : lp (fun _ : CounterexG ↦ ℂ) 2) :
      ⟪ξ, η⟫_ℂ = ∑ v : ZMod 3,
        ⟪ξ, groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3)))⟫_ℂ *
          ⟪groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))), η⟫_ℂ := by
    rw [lp.inner_eq_tsum, tsum_fintype]
    have hsplit : (∑ g : CounterexG, ⟪ξ g, η g⟫_ℂ) =
        ∑ p : ZMod 3 × ZMod 3,
          ⟪ξ (Multiplicative.ofAdd p), η (Multiplicative.ofAdd p)⟫_ℂ := by
      refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun g ↦ rfl
    rw [hsplit, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hzero : ∀ w : ZMod 3, w ≠ 0 →
        ⟪ξ (Multiplicative.ofAdd (v, w)), η (Multiplicative.ofAdd (v, w))⟫_ℂ = 0 := by
      intro w hw
      have hnot : Multiplicative.ofAdd (v, w) ∉ counterexH := by
        change (Multiplicative.toAdd (Multiplicative.ofAdd (v, w))).2 ≠ 0
        exact hw
      rw [hξ _ hnot, inner_zero_left]
    rw [Finset.sum_eq_single 0 (fun w _ hw ↦ hzero w hw) (by simp)]
    have hinner1 : ⟪ξ, groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3)))⟫_ℂ =
        star (ξ (Multiplicative.ofAdd (v, (0 : ZMod 3)))) := by
      rw [← inner_conj_symm, inner_groupDelta_left]
      rfl
    have hinner2 : ⟪groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))), η⟫_ℂ =
        η (Multiplicative.ofAdd (v, (0 : ZMod 3))) :=
      inner_groupDelta_left _ _
    rw [hinner1, hinner2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have hm_star : star m ∈ subgroupVonNeumannAlgebra CounterexG counterexH := star_mem hm
  have hL : counterexPsi (m * T) = (1 / 3 : ℂ) * ∑ u : ZMod 3, ∑ v : ZMod 3,
      ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
        m (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ *
        ⟪groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))),
          T (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ := by
    rw [counterexPsi_apply]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hadj : ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
        (m * T) (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ =
        ⟪(star m) (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3)))),
          T (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hadj, hparseval _ (hmem_S (star m) hm_star u)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hadj2 : ⟪(star m) (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3)))),
        groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3)))⟫_ℂ =
        ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
          m (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [hadj2]
  have hR : counterexPsi (T * m) = (1 / 3 : ℂ) * ∑ v : ZMod 3, ∑ u : ZMod 3,
      ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
        m (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ *
        ⟪groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))),
          T (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ := by
    rw [counterexPsi_apply]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hadj : ⟪groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))),
        (T * m) (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ =
        star ⟪m (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3)))),
          (star T) (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ := by
      rw [mul_apply_eq_comp, ← inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [hadj, hparseval _ (hmem_S m hm v), star_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [star_mul']
    have h1 : star ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
        (star T) (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ =
        ⟪groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))),
          T (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ := by
      rw [← inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      simp
    have h2 : star ⟪m (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3)))),
        groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3)))⟫_ℂ =
        ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
          m (groupDelta (Multiplicative.ofAdd (v, (0 : ZMod 3))))⟫_ℂ := by
      rw [← inner_conj_symm]
      simp
    rw [h1, h2, mul_comm]
  rw [hL, hR, Finset.sum_comm]

/-- **Counterexample to unqualified Lemma 3.2 without equivariance:** Without the assumption that
the unital `*`-embedding `π : C(X, ℂ) →⋆ₐ[ℂ] B(ℓ²(G))` is `G`-equivariant, all remaining
hypotheses of Lemma 3.2 can hold on a finite discrete group `G` and minimal compact Hausdorff
`G`-space `X` while `τ_0(a λ(s)*) ≠ 0` for some `a ∈ M`. -/
theorem singularity_counterexample_without_equivariance :
    ∃ (G : Type) (_ : Group G) (_ : Countable G)
      (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
      (s : G) (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (π : C(X, ℂ) →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
      (x : X),
      Finite G ∧ IsAmenableSubgroupVN M ∧ s ≠ 1 ∧ MulAction.IsMinimal G X ∧
        Function.Injective π ∧ s • x ≠ x ∧
        complexDiracState X x ∈ mTauInvariantStates G M π ∧
        ∃ a : M.1.toVNA,
          groupTrace G (⟨a.1, M.2 a.2⟩ * star (leftRegularElem G s)) ≠ 0 := by
  let M : SubVonNeumannAlgebra (groupVonNeumannAlgebra CounterexG) :=
    ⟨EffrosMarechal.ofVNA (subgroupVonNeumannAlgebra CounterexG counterexH),
      subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra counterexH⟩
  let instAct : MulAction CounterexG (ZMod 3) :=
    { smul := fun g y ↦ (Multiplicative.toAdd g).1 + y
      one_smul := fun y ↦ zero_add y
      mul_smul := fun g₁ g₂ y ↦ by
        change (Multiplicative.toAdd (g₁ * g₂)).1 + y =
          (Multiplicative.toAdd g₁).1 + ((Multiplicative.toAdd g₂).1 + y)
        simp only [toAdd_mul, Prod.fst_add, add_assoc] }
  let instCont : ContinuousConstSMul CounterexG (ZMod 3) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hmin : @MulAction.IsMinimal CounterexG (ZMod 3) _ _ instAct := by
    refine @MulAction.IsMinimal.mk CounterexG (ZMod 3) _ _ instAct fun y ↦ ?_
    have horb : @MulAction.orbit CounterexG (ZMod 3) instAct.toSMul y = Set.univ := by
      ext z
      refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
      refine ⟨Multiplicative.ofAdd (z - y, (0 : ZMod 3)), ?_⟩
      change (Multiplicative.toAdd (Multiplicative.ofAdd (z - y, (0 : ZMod 3)))).1 + y = z
      simp
    rw [horb]
    exact dense_univ
  have hinj : Function.Injective counterexPi := by
    intro f₁ f₂ hfeq
    ext v
    have hc := congrArg
      (fun ξ : lp (fun _ : CounterexG ↦ ℂ) 2 ↦ ξ (Multiplicative.ofAdd ((0 : ZMod 3), v)))
      (DFunLike.congr_fun hfeq (groupDelta (Multiplicative.ofAdd ((0 : ZMod 3), v))))
    rw [counterexPi_apply, counterexPi_apply] at hc
    have hδ : groupDelta (Multiplicative.ofAdd ((0 : ZMod 3), v))
        (Multiplicative.ofAdd ((0 : ZMod 3), v)) = 1 := by
      rw [groupDelta_eq_single, lp.single_apply_self]
    simpa [hδ] using hc
  have hpsi : counterexPsi ∈
      extHypertraceSet (groupVonNeumannAlgebra CounterexG) M.1.toVNA (groupTrace CounterexG) :=
    mem_extHypertraceSet_iff.mpr
      ⟨counterexPsi_mem_stateSpace, counterexPsi_trace, counterexPsi_central⟩
  have ham : IsAmenableSubgroupVN M :=
    (isAmenableSubgroupVN_iff_extHypertraceSet_nonempty M).mpr ⟨counterexPsi, hpsi⟩
  have hinv :
      complexDiracState (ZMod 3) (0 : ZMod 3) ∈ mTauInvariantStates CounterexG M counterexPi := by
    rw [mem_mTauInvariantStates_iff]
    refine ⟨complexDiracState_mem_stateSpace (ZMod 3) 0, counterexPsi, hpsi, fun f ↦ ?_⟩
    rw [counterexPsi_apply, complexDiracState_apply]
    have hterm (u : ZMod 3) :
        ⟪groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))),
          counterexPi f (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))))⟫_ℂ = f 0 := by
      have heq : counterexPi f (groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3)))) =
          f 0 • groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))) := by
        ext t
        rw [counterexPi_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases ht : t = Multiplicative.ofAdd (u, (0 : ZMod 3))
        · subst ht; rfl
        · have hzero : groupDelta (Multiplicative.ofAdd (u, (0 : ZMod 3))) t = 0 := by
            rw [groupDelta_eq_single, lp.single_apply, Pi.single_eq_of_ne ht]
          simp [hzero]
      rw [heq, inner_smul_right, inner_groupDelta_left, groupDelta_eq_single, lp.single_apply_self,
        mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  let s : CounterexG := Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))
  have hs : s ≠ 1 := by
    intro h
    have h1 := congrArg (fun g : CounterexG ↦ (Multiplicative.toAdd g).1) h
    revert h1
    decide
  have hsx : @HSMul.hSMul CounterexG (ZMod 3) (ZMod 3) (@instHSMul _ _ instAct.toSMul) s 0 ≠ 0 := by
    change (Multiplicative.toAdd s).1 + (0 : ZMod 3) ≠ 0
    decide
  have hs_mem : leftRegularCLM CounterexG s ∈ M.1.toVNA :=
    leftRegularCLM_mem_subgroupVonNeumannAlgebra (show s ∈ counterexH from rfl)
  refine ⟨CounterexG, inferInstance, inferInstance, M, s, ZMod 3, inferInstance, inferInstance,
    inferInstance, instAct, instCont, counterexPi, 0, inferInstance, ham, hs, hmin, hinj,
    hsx, hinv, ⟨leftRegularCLM CounterexG s, hs_mem⟩, ?_⟩
  have htrace : groupTrace CounterexG
      (⟨leftRegularCLM CounterexG s, M.2 hs_mem⟩ * star (leftRegularElem CounterexG s)) = 1 := by
    change groupTrace CounterexG
      (leftRegularElem CounterexG s * star (leftRegularElem CounterexG s)) = 1
    rw [groupTrace_mul_star_leftRegularElem, coe_leftRegularElem, leftRegularCLM_groupDelta,
      mul_one, groupDelta_eq_single, lp.single_apply_self]
  rw [htrace]
  exact one_ne_zero

end Counterexample

/-! ### Section 3: Maximal Amenable Invariant Subalgebra (Proposition 3.3 & Theorem A) -/

section MaximalAmenable

/-- **Proposition 3.3 (`maximalamenable`):** Every `G`-invariant amenable von Neumann subalgebra
`M ≤ L(G)` is contained in `L(Rad(G))`. -/
theorem le_amenableRadical_of_invariant_of_amenable {G : Type*} [Group G]
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    (hinv : ∀ g : G, g • M = M) (ham : IsAmenableSubgroupVN M) :
    M.1.toVNA ≤ subgroupVonNeumannAlgebra G (Group.amenableRadical G) := by
  let X := Group.FurstenbergBoundary G
  let x₀ : X := Classical.arbitrary X
  let R : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) → WeakDual ℝ C(X, ℝ) :=
    restrictMulEmbedReal G X x₀
  let Hype : Set (WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
    extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G)
  let K : Set (WeakDual ℝ C(X, ℝ)) := R '' Hype
  have hK_sub : K ⊆ probStateSet X := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact restrictMulEmbedReal_mem_probStateSet G X x₀ (mem_extHypertraceSet_iff.mp hψ).1
  have hK_ne : K.Nonempty := (exists_extHypertrace_group_of_isAmenable M ham).image R
  have hK_cl : IsClosed K :=
    ((isCompact_extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G)).image
      (continuous_restrictMulEmbedReal G X x₀)).isClosed
  have hK_conv : Convex ℝ K := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    obtain ⟨ψ₁, hψ₁, rfl⟩ := hx₁
    obtain ⟨ψ₂, hψ₂, rfl⟩ := hx₂
    refine ⟨a • ψ₁ + b • ψ₂,
      convex_extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G) hψ₁ hψ₂ ha hb
        hab,
      ?_⟩
    refine DFunLike.ext _ _ fun f ↦ ?_
    have h1 : (a • ψ₁ + b • ψ₂) (mulEmbed G X x₀ (f.realToRCLike ℂ)) =
        (a : ℝ) • ψ₁ (mulEmbed G X x₀ (f.realToRCLike ℂ)) +
          (b : ℝ) • ψ₂ (mulEmbed G X x₀ (f.realToRCLike ℂ)) := rfl
    have h2 : (a • R ψ₁ + b • R ψ₂) f = a * R ψ₁ f + b * R ψ₂ f := rfl
    dsimp only [R] at h2 ⊢
    rw [restrictMulEmbedReal_apply, h1, h2, restrictMulEmbedReal_apply,
      restrictMulEmbedReal_apply]
    simp [Complex.real_smul]
  have hHype_inv : ∀ (g : G) {ψ}, ψ ∈ Hype → stateConjAct G g ψ ∈ Hype := by
    intro g ψ hψ
    obtain ⟨hψ_state, hψ_trace, hψ_cent⟩ := mem_extHypertraceSet_iff.mp hψ
    refine mem_extHypertraceSet_iff.mpr ⟨stateConjAct_mem_stateSpace G g hψ_state, ?_, ?_⟩
    · intro y
      rw [stateConjAct_apply]
      let y' : groupVonNeumannAlgebra G :=
        leftRegularElem G g⁻¹ * y * star (leftRegularElem G g⁻¹)
      have hy' : y'.1 = star (leftRegularCLM G g) * y.1 * leftRegularCLM G g := by
        simp [y', coe_leftRegularElem, star_leftRegularCLM, inv_inv]
      rw [← hy', hψ_trace y', groupTrace_conj_leftRegular]
    · intro m hm T
      rw [stateConjAct_apply, stateConjAct_apply]
      have hu : leftRegularCLM G g * star (leftRegularCLM G g) = 1 := by
        rw [star_leftRegularCLM, ← leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one]
      have hm_conj : star (leftRegularCLM G g) * m * leftRegularCLM G g ∈ M.1.toVNA := by
        rw [← mem_subGroupVN_smul_iff, hinv g]
        exact hm
      calc ψ (star (leftRegularCLM G g) * (m * T) * leftRegularCLM G g)
          = ψ ((star (leftRegularCLM G g) * m * leftRegularCLM G g) *
              (star (leftRegularCLM G g) * T * leftRegularCLM G g)) := by
            congr 1
            simp only [mul_assoc]
            rw [← mul_assoc (leftRegularCLM G g) (star (leftRegularCLM G g)), hu, one_mul]
        _ = ψ ((star (leftRegularCLM G g) * T * leftRegularCLM G g) *
              (star (leftRegularCLM G g) * m * leftRegularCLM G g)) :=
            hψ_cent _ hm_conj _
        _ = ψ (star (leftRegularCLM G g) * (T * m) * leftRegularCLM G g) := by
            congr 1
            simp only [mul_assoc]
            rw [← mul_assoc (leftRegularCLM G g) (star (leftRegularCLM G g)), hu, one_mul]
  have hK_inv : ∀ g : G, weakDualSMul g '' K ⊆ K := by
    rintro g _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    refine ⟨stateConjAct G g ψ, hHype_inv g hψ, ?_⟩
    exact restrictMulEmbedReal_stateConjAct G X x₀ g ψ
  have hK_eq : K = probStateSet X :=
    (furstenbergBoundary_universal_and_kernel.{_, 0} G).2.2.2.1 hK_sub hK_ne hK_cl hK_conv hK_inv
  intro a ha
  refine (mem_subgroupVonNeumannAlgebra_iff_fourier (Group.amenableRadical G)).mpr ⟨M.2 ha, ?_⟩
  intro s hs_not_mem
  have hs_nontriv : ¬ ∀ x : X, s • x = x := by
    rw [(furstenbergBoundary_universal_and_kernel.{_, 0} G).2.2.2.2 s]
    exact hs_not_mem
  push Not at hs_nontriv
  obtain ⟨x, hsx⟩ := hs_nontriv
  have hx_mem : (diracState x).1 ∈ K := by
    rw [hK_eq]
    exact (diracState x).2
  obtain ⟨ψ, hψ, hres⟩ := hx_mem
  have hinv_x : complexDiracState X x ∈ mTauInvariantStates G M (mulEmbed G X x₀) :=
    (restrictMulEmbedReal_mem_mTauInvariant_iff G X M x₀ x).mp ⟨ψ, hψ, hres⟩
  exact singularity M s (mulEmbed G X x₀) (conj_mulEmbed G X x₀) x hsx hinv_x ⟨a, ha⟩

/-- The von Neumann subalgebra `L(Rad(G)) ≤ L(G)` viewed as an element of
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
noncomputable def amenableRadicalSubVNA (G : Type*) [Group G] :
    SubVonNeumannAlgebra (groupVonNeumannAlgebra G) :=
  ⟨EffrosMarechal.ofVNA (subgroupVonNeumannAlgebra G (Group.amenableRadical G)),
    subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra (Group.amenableRadical G)⟩

/-- Definitional unfolding of `amenableRadicalSubVNA`. -/
theorem amenableRadicalSubVNA_def (G : Type*) [Group G] :
    amenableRadicalSubVNA G =
      ⟨EffrosMarechal.ofVNA (subgroupVonNeumannAlgebra G (Group.amenableRadical G)),
        subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra (Group.amenableRadical G)⟩ := by
  rfl

/-- Underlying von Neumann algebra of `amenableRadicalSubVNA G`. -/
@[simp, grind =]
theorem amenableRadicalSubVNA_toVNA (G : Type*) [Group G] :
    (amenableRadicalSubVNA G).1.toVNA =
      subgroupVonNeumannAlgebra G (Group.amenableRadical G) := by
  rfl

/-- `L(Rad(G))` is `G`-invariant under the conjugation action on
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
theorem amenableRadicalSubVNA_invariant (G : Type*) [Group G] :
    ∀ g : G, g • amenableRadicalSubVNA G = amenableRadicalSubVNA G := by
  intro g
  refine Subtype.ext (EffrosMarechal.toVNA_injective ?_)
  rw [subGroupVN_smul_toVNA, amenableRadicalSubVNA_toVNA, subgroupVonNeumannAlgebra_conj]
  have hNorm : (Group.amenableRadical G).Normal := inferInstance
  congr 1
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by
    rintro ⟨y, hy, rfl⟩
    exact hNorm.conj_mem y hy g,
    fun hx ↦ ⟨g⁻¹ * x * g, by simpa using hNorm.conj_mem x hx g⁻¹, by group⟩⟩

/-- `L(Rad(G))` is an amenable von Neumann subalgebra of `L(G)`. -/
theorem isAmenableSubgroupVN_amenableRadicalSubVNA (G : Type*) [Group G] :
    IsAmenableSubgroupVN (amenableRadicalSubVNA G) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := discreteTopology_bot G
  rw [isAmenableSubgroupVN_iff_extHypertraceSet_nonempty, amenableRadicalSubVNA_toVNA]
  exact extHypertraceSet_subgroupVonNeumannAlgebra_nonempty_of_amenable (Group.amenableRadical G)

/-- **Theorem A (`thm:maximalamenablesubalgebra`):** `L(Rad(G))` is the maximal `G`-invariant
amenable von Neumann subalgebra of `L(G)`. -/
theorem thm_maximalAmenableSubalgebra (G : Type*) [Group G] :
    (∀ g : G, g • amenableRadicalSubVNA G = amenableRadicalSubVNA G) ∧
      IsAmenableSubgroupVN (amenableRadicalSubVNA G) ∧
      ∀ M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G),
        (∀ g : G, g • M = M) → IsAmenableSubgroupVN M →
          M.1.toVNA ≤ (amenableRadicalSubVNA G).1.toVNA :=
  ⟨amenableRadicalSubVNA_invariant G, isAmenableSubgroupVN_amenableRadicalSubVNA G,
    fun M hinv ham ↦ le_amenableRadical_of_invariant_of_amenable M hinv ham⟩

/-- **Corollary 3.4 (`subfactors`):** If `Rad(G) = ⊥`, then every `G`-invariant von Neumann
subalgebra `M ≤ L(G)` is a factor. -/
theorem isFactor_of_invariant_of_amenableRadical_eq_bot {G : Type*} [Group G]
    (hrad : Group.amenableRadical G = ⊥)
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    (hinv : ∀ g : G, g • M = M) :
    M.1.toVNA.IsFactor := by
  let Z : SubVonNeumannAlgebra (groupVonNeumannAlgebra G) :=
    ⟨EffrosMarechal.ofVNA M.1.toVNA.center, M.1.toVNA.center_le.trans M.2⟩
  have hZ_inv : ∀ g : G, g • Z = Z := by
    intro g
    refine Subtype.ext (EffrosMarechal.toVNA_injective ?_)
    ext T
    rw [mem_subGroupVN_smul_iff]
    change star (leftRegularCLM G g) * T * leftRegularCLM G g ∈ M.1.toVNA.center ↔
      T ∈ M.1.toVNA.center
    rw [VonNeumannAlgebra.mem_center_iff, VonNeumannAlgebra.mem_center_iff]
    have hM_mem : star (leftRegularCLM G g) * T * leftRegularCLM G g ∈ M.1.toVNA ↔
        T ∈ M.1.toVNA := by
      rw [← mem_subGroupVN_smul_iff, hinv g]
    refine and_congr hM_mem ?_
    rw [mem_commutant_iff, mem_commutant_iff]
    have hu1 : leftRegularCLM G g * star (leftRegularCLM G g) = 1 := by
      rw [star_leftRegularCLM, ← leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one]
    have hu2 : star (leftRegularCLM G g) * leftRegularCLM G g = 1 := by
      rw [star_leftRegularCLM, ← leftRegularCLM_mul, inv_mul_cancel, leftRegularCLM_one]
    constructor
    · intro hcomm x hx
      have hx' : star (leftRegularCLM G g) * x * leftRegularCLM G g ∈ M.1.toVNA := by
        rw [← mem_subGroupVN_smul_iff, hinv g]
        exact hx
      have hc := hcomm _ hx'
      have hc2 := congrArg (fun A ↦ leftRegularCLM G g * A * star (leftRegularCLM G g)) hc
      simpa only [mul_assoc, hu1, hu2, mul_one, one_mul,
        ← mul_assoc (leftRegularCLM G g) (star (leftRegularCLM G g)),
        ← mul_assoc (star (leftRegularCLM G g)) (leftRegularCLM G g)] using hc2
    · intro hcomm y hy
      have hy' : leftRegularCLM G g * y * star (leftRegularCLM G g) ∈ M.1.toVNA := by
        have hmem : y ∈ (g⁻¹ • M).1.toVNA := by
          rw [hinv g⁻¹]
          exact hy
        rw [mem_subGroupVN_smul_iff, star_leftRegularCLM, inv_inv] at hmem
        simpa only [star_leftRegularCLM] using hmem
      have hc := hcomm _ hy'
      have hc2 := congrArg (fun A ↦ star (leftRegularCLM G g) * A * leftRegularCLM G g) hc
      simpa only [mul_assoc, hu1, hu2, mul_one, one_mul,
        ← mul_assoc (leftRegularCLM G g) (star (leftRegularCLM G g)),
        ← mul_assoc (star (leftRegularCLM G g)) (leftRegularCLM G g)] using hc2
  have hZ_comm : ∀ a ∈ Z.1.toVNA, ∀ b ∈ Z.1.toVNA, a * b = b * a := fun a ha b hb ↦
    mul_comm_of_mem_center ha (M.1.toVNA.center_le hb)
  have hZ_am : IsAmenableSubgroupVN Z :=
    (isAmenableSubgroupVN_iff_isInjective Z).mpr
      (isInjective_of_abelian_le_tracial (isTracialCyclicVector_groupDelta_one G) Z.2 hZ_comm)
  have hZ_le := le_amenableRadical_of_invariant_of_amenable Z hZ_inv hZ_am
  rw [hrad, subgroupVonNeumannAlgebra_bot] at hZ_le
  exact isFactor_iff.mpr (le_antisymm hZ_le bot_le)

end MaximalAmenable

end Papers.arxiv_2309_10494

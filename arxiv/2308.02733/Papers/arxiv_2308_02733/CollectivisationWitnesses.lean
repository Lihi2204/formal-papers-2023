module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.InfiniteRankPotential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Non-Vacuous Finite-Rank and Infinite-Rank Witnesses for Vlasov-Poisson Collectivisation

Constructs explicit non-vacuous joint witnesses verifying every hypothesis of the Vlasov-Poisson
collectivisation pipeline (`theorem3_gammaMomentMap_poisson_bracket_eq`,
`hasPhaseVariationalDeriv_vlasovPoisson_finiteRank`, `hasPhaseVariationalDerivOn_vlasovPoisson`,
and `HasTauShiftDeriv`) for both a finite-rank potential operator on $C^*(Q)$ and the genuinely
infinite-rank symmetric potential operator `infPotentialVhat` on $D \subseteq C^*(Q)$, with
strictly nonzero Poisson bracket $\{Q, \mathcal{H}\} = -1$. All theorems are proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».diracFirstMomentDual`,
  `Papers.«arxiv-2308.02733».hasTauShiftDeriv_diracFirstMoment`: Dirac first-moment dual element
  and proof that it satisfies `HasTauShiftDeriv` for any Dirac density $\delta_{q_n}$.
* `Papers.«arxiv-2308.02733».exactMomentReduction_nonvacuous_witness`: joint finite-rank witness
  with symmetric rank-1 $\hat{V}$ on $C^*(Q)$ and $\{Q, \mathcal{H}\} = -1$.
* `Papers.«arxiv-2308.02733».exactMomentReduction_infiniteRank_nonvacuous_witness`: joint
  infinite-rank witness with `¬ FiniteDimensional ℝ (LinearMap.range Vhat)`, point-separating
  $D \subseteq C^*(Q)$, `HasPhaseVariationalDerivOn`, `HasTauShiftDeriv`, and
  $\{Q, \mathcal{H}\} = -1$.

## Source correspondence

* Section 5 (`\label{sec:exact_reduction}`, lines 465–517): joint satisfiability and non-vacuity
  of Theorem 3 (`\label{thm:sw_map_for_moments}`) and Vlasov-Poisson collectivisation.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

private theorem configGrad_eq {N : ℕ} (ψ : ConfigSpace N → ℝ) (q : ConfigSpace N) (i : Fin N) :
    configGrad ψ q i = spatialPartial i ψ q := rfl

/-- Dirac-localized degree-1 moment functional evaluating the $i_0$-th momentum moment at $q_0$.
-/
def diracFirstMomentDual {N : ℕ} (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (q₀ : ConfigSpace N) (i₀ : Fin N) :
    MomentDual N 1 m₀ where
  toFun C := (C ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm₀⟩⟩).val (fun _ ↦ i₀) q₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem diracFirstMomentDual_apply {N : ℕ} (m₀ : ℕ) (hm₀ : 1 ≤ m₀)
    (q₀ : ConfigSpace N) (i₀ : Fin N) (C : SmoothComomentVec N 1 m₀) :
    diracFirstMomentDual m₀ hm₀ q₀ i₀ C =
      (C ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm₀⟩⟩).val (fun _ ↦ i₀) q₀ := by rfl

/-- For any Dirac density $n = \delta_{q_n}$ and any Dirac first-moment element
$\mu = \delta_{q_0} e_{i_0}$, `piDualMap m₀ μ` satisfies `HasTauShiftDeriv N ψ n`. -/
theorem hasTauShiftDeriv_diracFirstMoment {N m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (hn : ∃ qₙ : ConfigSpace N, n = diracConfigDual qₙ)
    (q₀ : ConfigSpace N) (i₀ : Fin N) :
    HasTauShiftDeriv N ψ n (piDualMap m₀ (diracFirstMomentDual m₀ hm₀ q₀ i₀)) := by
  rcases hn with ⟨qₙ, rfl⟩
  rw [hasTauShiftDeriv_iff]
  intro δψ u
  let γ (ε : ℝ) : PhaseSpace N := (q₀, -configGrad ψ q₀ - ε • configGrad δψ q₀)
  have hγ_deriv : HasDerivAt γ (0, -configGrad δψ q₀) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ q₀) 0 0 := hasDerivAt_const 0 q₀
    have h2 : HasDerivAt (fun ε : ℝ ↦ -configGrad ψ q₀ - ε • configGrad δψ q₀)
        (-configGrad δψ q₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (configGrad δψ q₀)).const_sub
        (-configGrad ψ q₀)
    rw [hasDerivAt_iff_hasFDerivAt]
    have hprod := h1.hasFDerivAt.prodMk h2.hasFDerivAt
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (0 : ConfigSpace N)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (-configGrad δψ q₀)) =
        ContinuousLinearMap.toSpanSingleton ℝ (0, -configGrad δψ q₀) :=
      ContinuousLinearMap.ext fun x ↦ by ext1 <;> simp
    rw [heq] at hprod
    exact hprod
  have hshift (ε : ℝ) (z : PhaseSpace N) :
      tauShift (ψ + ε • δψ) z = (z.1, z.2 - configGrad ψ z.1 - ε • configGrad δψ z.1) := by
    have hcoe1 : (⇑(ψ + ε • δψ) : ConfigSpace N → ℝ) = ⇑ψ + ⇑(ε • δψ) := rfl
    have hcoe2 : (⇑(ε • δψ) : ConfigSpace N → ℝ) = ε • ⇑δψ := rfl
    rw [tauShift_apply, hcoe1, configGrad_add, hcoe2, configGrad_smul, sub_sub]
  have hpi (ε : ℝ) :
      piDualMap m₀ (diracFirstMomentDual m₀ hm₀ q₀ i₀)
          (isostaticPartLM N (u.compDiffeo (tauShift (ψ + ε • δψ)))) =
        partialP u (γ ε) i₀ := by
    rw [piDualMap_apply, diracFirstMomentDual_apply, momTaylorExtract_apply, Nat.factorial_one,
      Nat.cast_one, inv_one, one_mul, momIteratedPartial_succ, momIteratedPartial_zero]
    have hs : (((isostaticPartLM N (u.compDiffeo (tauShift (ψ + ε • δψ))) :
        isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
        fun w ↦ u (w.1, w.2 - configGrad ψ w.1 - ε • configGrad δψ w.1) -
          u (w.1, -configGrad ψ w.1 - ε • configGrad δψ w.1) := funext fun w ↦ by
      rw [isostaticPartLM_apply_val, PhaseSpaceFunc.compDiffeo_apply,
        PhaseSpaceFunc.compDiffeo_apply, hshift ε w, hshift ε (w.1, 0)]
      dsimp only; simp only [zero_sub]
    have hψε : ContDiff ℝ ∞ (fun x : ConfigSpace N ↦
        -configGrad ψ x - ε • configGrad δψ x) :=
      ψ.contDiff_configGrad.neg.sub ((contDiff_const (c := ε)).smul δψ.contDiff_configGrad)
    have hd : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
        u (w.1, w.2 - configGrad ψ w.1 - ε • configGrad δψ w.1)) (q₀, 0) :=
      (u.smooth.comp (contDiff_fst.prodMk
        (contDiff_snd.sub (ψ.contDiff_configGrad.comp contDiff_fst) |>.sub
          (((contDiff_const (c := ε)).smul δψ.contDiff_configGrad).comp
            contDiff_fst)))).differentiable (by simp) _
    have hdc : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
        u (w.1, -configGrad ψ w.1 - ε • configGrad δψ w.1)) (q₀, 0) :=
      (u.smooth.comp (contDiff_fst.prodMk (hψε.comp contDiff_fst))).differentiable (by simp) _
    rw [partialP_eq, hs, fderiv_fun_sub hd hdc, sub_apply]
    have hc0 : fderiv ℝ (fun w : PhaseSpace N ↦
        u (w.1, -configGrad ψ w.1 - ε • configGrad δψ w.1)) (q₀, 0) (0, Pi.single i₀ 1) = 0 := by
      change fderiv ℝ ((fun x : ConfigSpace N ↦
          u (x, -configGrad ψ x - ε • configGrad δψ x)) ∘ Prod.fst) (q₀, 0)
        (0, Pi.single i₀ 1) = 0
      rw [fderiv_comp (q₀, 0) ((u.smooth.comp (contDiff_id.prodMk hψε)).differentiable
        (by simp) q₀) differentiableAt_fst, ContinuousLinearMap.comp_apply, fderiv_fst]; simp
    have hemb := hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀ (0 : ConfigSpace N)
    have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i₀ 1))
      (fderiv_comp 0 hd hemb.differentiableAt)
    rw [ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inr_apply] at h1
    have hsub_eq :
        (fun p : ConfigSpace N ↦ u (q₀, p - configGrad ψ q₀ - ε • configGrad δψ q₀)) =
          (fun p ↦ u (q₀, p)) ∘ fun p ↦ p + (-configGrad ψ q₀ - ε • configGrad δψ q₀) :=
      funext fun p ↦ by congr 2; ext j; simp; ring
    have hadd_fderiv : HasFDerivAt (fun p : ConfigSpace N ↦
        p + (-configGrad ψ q₀ - ε • configGrad δψ q₀))
        (ContinuousLinearMap.id ℝ (ConfigSpace N)) 0 :=
      (hasFDerivAt_id 0).add_const _
    have hu_diff : DifferentiableAt ℝ (fun p : ConfigSpace N ↦ u (q₀, p))
        (0 + (-configGrad ψ q₀ - ε • configGrad δψ q₀)) :=
      (u.differentiable _).comp _ (hasFDerivAt_prodMk_right q₀ _).differentiableAt
    rw [hc0, sub_zero, ← h1]
    change fderiv ℝ (fun p : ConfigSpace N ↦
        u (q₀, p - configGrad ψ q₀ - ε • configGrad δψ q₀)) 0 (Pi.single i₀ 1) = _
    rw [hsub_eq, fderiv_comp 0 hu_diff hadd_fderiv.differentiableAt, hadd_fderiv.fderiv,
      ContinuousLinearMap.comp_id, zero_add]
    have h2 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i₀ 1))
      (fderiv_comp (γ ε).2 (u.differentiable (γ ε))
        (hasFDerivAt_prodMk_right q₀ (γ ε).2).differentiableAt)
    rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_right q₀ _).fderiv,
      ContinuousLinearMap.inr_apply, ← partialP_eq] at h2
    exact h2
  have hD_p : HasDerivAt (fun ε : ℝ ↦ partialP u (γ ε) i₀)
      (piDualMap m₀ (diracFirstMomentDual m₀ hm₀ q₀ i₀)
        (isostaticPartLM N (⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift ψ)))) 0 := by
    have hpu : DifferentiableAt ℝ (fun z : PhaseSpace N ↦ partialP u z i₀) (γ 0) :=
      (u.contDiff_partialP_apply i₀).differentiable (by simp) (γ 0)
    have hchain := hpu.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    refine hchain.congr_deriv ?_
    have hpi_lie : piDualMap m₀ (diracFirstMomentDual m₀ hm₀ q₀ i₀)
        (isostaticPartLM N (⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift ψ))) =
        partialP (⁅u, pullbackConfig δψ⁆ : PhaseSpaceFunc N) (γ 0) i₀ := by
      rw [piDualMap_apply, diracFirstMomentDual_apply, momTaylorExtract_apply, Nat.factorial_one,
        Nat.cast_one, inv_one, one_mul, momIteratedPartial_succ, momIteratedPartial_zero]
      have hs0 : (((isostaticPartLM N (⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift ψ)) :
          isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
          fun w ↦ ⁅u, pullbackConfig δψ⁆ (w.1, w.2 - configGrad ψ w.1) -
            ⁅u, pullbackConfig δψ⁆ (w.1, -configGrad ψ w.1) := funext fun w ↦ by
        rw [isostaticPartLM_apply_val, PhaseSpaceFunc.compDiffeo_apply,
          PhaseSpaceFunc.compDiffeo_apply, tauShift_apply, tauShift_apply, zero_sub]
      let g : PhaseSpaceFunc N := ⁅u, pullbackConfig δψ⁆
      have hd : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
          g (w.1, w.2 - configGrad ψ w.1)) (q₀, 0) :=
        (g.smooth.comp (contDiff_fst.prodMk
          (contDiff_snd.sub (ψ.contDiff_configGrad.comp contDiff_fst)))).differentiable
          (by simp) _
      have hdc : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
          g (w.1, -configGrad ψ w.1)) (q₀, 0) :=
        (g.smooth.comp (contDiff_fst.prodMk
          (ψ.contDiff_configGrad.neg.comp contDiff_fst))).differentiable (by simp) _
      rw [partialP_eq, hs0, fderiv_fun_sub hd hdc, sub_apply]
      have hc0 : fderiv ℝ (fun w : PhaseSpace N ↦ g (w.1, -configGrad ψ w.1)) (q₀, 0)
          (0, Pi.single i₀ 1) = 0 := by
        change fderiv ℝ ((fun x : ConfigSpace N ↦ g (x, -configGrad ψ x)) ∘ Prod.fst) (q₀, 0)
          (0, Pi.single i₀ 1) = 0
        rw [fderiv_comp (q₀, 0) ((g.smooth.comp (contDiff_id.prodMk
            ψ.contDiff_configGrad.neg)).differentiable (by simp) q₀) differentiableAt_fst,
          ContinuousLinearMap.comp_apply, fderiv_fst]; simp
      have hemb := hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀ (0 : ConfigSpace N)
      have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i₀ 1))
        (fderiv_comp 0 hd hemb.differentiableAt)
      rw [ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inr_apply] at h1
      have hsub' : HasFDerivAt (fun p : ConfigSpace N ↦ p - configGrad ψ q₀)
          (ContinuousLinearMap.id ℝ (ConfigSpace N)) 0 := (hasFDerivAt_id 0).sub_const _
      have hg_diff : DifferentiableAt ℝ (fun p : ConfigSpace N ↦ g (q₀, p))
          (0 - configGrad ψ q₀) :=
        (g.differentiable _).comp _ (hasFDerivAt_prodMk_right q₀ _).differentiableAt
      rw [hc0, sub_zero, ← h1]
      change fderiv ℝ ((fun p : ConfigSpace N ↦ g (q₀, p)) ∘ fun p ↦ p - configGrad ψ q₀) 0
          (Pi.single i₀ 1) = _
      rw [fderiv_comp 0 hg_diff hsub'.differentiableAt, hsub'.fderiv, ContinuousLinearMap.comp_id,
        zero_sub]
      have h2 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i₀ 1))
        (fderiv_comp (-configGrad ψ q₀) (g.differentiable _)
          (hasFDerivAt_prodMk_right q₀ (-configGrad ψ q₀)).differentiableAt)
      rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_right q₀ _).fderiv,
        ContinuousLinearMap.inr_apply, ← partialP_eq] at h2
      dsimp only [γ]; rw [zero_smul, sub_zero]
      exact h2
    rw [hpi_lie]
    have hlie_z (z : PhaseSpace N) :
        ⁅u, pullbackConfig δψ⁆ z = -∑ i : Fin N, partialP u z i * spatialPartial i δψ z.1 := by
      rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, partialP_pullbackConfig,
        pairing_zero_right, zero_sub, partialQ_pullbackConfig, pairing_comm, pairing_eq_sum]
      congr 1
    have hd_term (i : Fin N) : DifferentiableAt ℝ (fun z : PhaseSpace N ↦
        partialP u z i * spatialPartial i δψ z.1) (γ 0) :=
      ((u.contDiff_partialP_apply i).differentiable (by simp) (γ 0)).mul
        (((δψ.contDiff_configGrad_apply i).comp contDiff_fst).differentiable (by simp) (γ 0))
    have h_fderiv : partialP (⁅u, pullbackConfig δψ⁆ : PhaseSpaceFunc N) (γ 0) i₀ =
        -(∑ i : Fin N, fderiv ℝ (fun z ↦ partialP u z i) (γ 0) (0, Pi.single i₀ 1) *
          spatialPartial i δψ q₀) := by
      rw [partialP_eq, show (⇑(⁅u, pullbackConfig δψ⁆ : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
          fun z ↦ -(∑ i : Fin N, partialP u z i * spatialPartial i δψ z.1) from funext hlie_z,
        fderiv_fun_neg, neg_apply,
        fderiv_fun_sum fun i _ ↦ hd_term i, FunLike.coe_sum, Finset.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd_δψ : DifferentiableAt ℝ (fun z : PhaseSpace N ↦ spatialPartial i δψ z.1) (γ 0) :=
        ((δψ.contDiff_configGrad_apply i).comp contDiff_fst).differentiable (by simp) (γ 0)
      have hc0 : fderiv ℝ (fun z : PhaseSpace N ↦ spatialPartial i δψ z.1) (γ 0)
          (0, Pi.single i₀ 1) = 0 := by
        change fderiv ℝ (spatialPartial i δψ ∘ Prod.fst) (γ 0) (0, Pi.single i₀ 1) = 0
        rw [fderiv_comp (γ 0) ((δψ.contDiff_configGrad_apply i).differentiable (by simp) q₀)
          differentiableAt_fst, ContinuousLinearMap.comp_apply, fderiv_fst]; simp
      rw [fderiv_fun_mul ((u.contDiff_partialP_apply i).differentiable (by simp) (γ 0)) hd_δψ,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hc0, mul_zero, zero_add,
        mul_comm]
    have h_lhs : fderiv ℝ (fun z : PhaseSpace N ↦ partialP u z i₀) (γ 0) (0, -configGrad δψ q₀) =
        -(∑ i : Fin N, fderiv ℝ (fun z ↦ partialP u z i₀) (γ 0) (0, Pi.single i 1) *
          spatialPartial i δψ q₀) := by
      have hvec : (0, -configGrad δψ q₀) =
          -∑ i : Fin N, (spatialPartial i δψ q₀) • ((0, Pi.single i 1) : PhaseSpace N) := by
        ext1
        · simp [Prod.fst_neg, Prod.fst_sum]
        · ext j
          simp [Prod.snd_neg, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, configGrad_eq]
      rw [hvec, map_neg, map_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [h_fderiv, h_lhs]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : fderiv ℝ (fun z : PhaseSpace N ↦ partialP u z i₀) (γ 0) (0, Pi.single i 1) =
        fderiv ℝ (fun z : PhaseSpace N ↦ partialP u z i) (γ 0) (0, Pi.single i₀ 1) := by
      have h1 : fderiv ℝ (fun z : PhaseSpace N ↦ partialP u z i₀) (γ 0) (0, Pi.single i 1) =
          fderiv ℝ (fderiv ℝ u) (γ 0) (0, Pi.single i 1) (0, Pi.single i₀ 1) := by
        let L : (PhaseSpace N →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i₀ 1)
        change fderiv ℝ (⇑L ∘ fderiv ℝ u) (γ 0) (0, Pi.single i 1) = _
        rw [fderiv_comp (γ 0) L.differentiableAt
          ((u.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ 0)),
          L.fderiv]; rfl
      have h2 : fderiv ℝ (fun z : PhaseSpace N ↦ partialP u z i) (γ 0) (0, Pi.single i₀ 1) =
          fderiv ℝ (fderiv ℝ u) (γ 0) (0, Pi.single i₀ 1) (0, Pi.single i 1) := by
        let L : (PhaseSpace N →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i 1)
        change fderiv ℝ (⇑L ∘ fderiv ℝ u) (γ 0) (0, Pi.single i₀ 1) = _
        rw [fderiv_comp (γ 0) L.differentiableAt
          ((u.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ 0)),
          L.fderiv]; rfl
      rw [h1, h2]
      exact (u.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq
        (0, Pi.single i 1) (0, Pi.single i₀ 1)
    rw [hcomm]
  have hfun_eq : (fun ε : ℝ ↦ scovelWeinsteinPhaseMap N (ψ + ε • δψ) (diracConfigDual qₙ)
      (piDualMap m₀ (diracFirstMomentDual m₀ hm₀ q₀ i₀)) u) =
      fun ε ↦ u.compDiffeo (tauShift (ψ + ε • δψ)) (qₙ, 0) + partialP u (γ ε) i₀ :=
    funext fun ε ↦ by
      rw [scovelWeinsteinPhaseMap_apply, diracConfigDual_apply, zeroSectionRestrictLM_apply,
        hpi ε]
  rw [hfun_eq]
  have h1 := hasDerivAt_comp_tauShift_perturbation ψ δψ u (qₙ, 0)
  refine (h1.add hD_p).congr_deriv ?_
  simp [swDerivPsi_apply, scovelWeinsteinPhaseMap_apply]

private theorem witness_bracket_val (V : ConfigSpaceFunc 1) (qₙ q₀ : ConfigSpace 1) :
    let ψ : ConfigSpaceFunc 1 := ConfigSpaceFunc.ofContDiff (fun q ↦ 2 * q 0)
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    let μ : MomentDual 1 1 2 := diracFirstMomentDual 2 (by decide) q₀ 0
    let q_obs : PhaseSpaceFunc 1 := pullbackConfig
      (ConfigSpaceFunc.ofContDiff (fun q ↦ q 0) (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    phaseLiePoissonBracket (gammaMomentMap 2 ψ (diracConfigDual qₙ) μ) q_obs
      (vlasovPoissonSingleParticleHam 1 1 V) = -1 := by
  intro ψ μ q_obs
  let h := vlasovPoissonSingleParticleHam 1 1 V
  have hlie_eq : ⁅q_obs, h⁆ = -⁅(kineticEnergyFunc 1 : PhaseSpaceFunc 1), q_obs⁆ := by
    rw [← lie_skew q_obs h]; congr 1
    dsimp only [h]; rw [vlasovPoissonSingleParticleHam_def, add_lie]
    have hq : ⁅((1 : ℝ) • pullbackConfig V : PhaseSpaceFunc 1), q_obs⁆ = 0 := by
      ext z; simp [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, q_obs]
    rw [hq, add_zero]
  have hq_partial (q : ConfigSpace 1) (i : Fin 1) :
      spatialPartial i (ConfigSpaceFunc.ofContDiff (fun q : ConfigSpace 1 ↦ q 0)
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)) q = 1 := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rw [spatialPartial_eq]
    let L : ConfigSpace 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    change fderiv ℝ L q (Pi.single 0 1) = 1; rw [L.fderiv]; simp [L]
  let u0 : PhaseSpaceFunc 1 := PhaseSpaceFunc.ofContDiff (fun z : PhaseSpace 1 ↦ z.2 0)
    ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd)
  have hneg_eq : (-⁅(kineticEnergyFunc 1 : PhaseSpaceFunc 1), q_obs⁆ : PhaseSpaceFunc 1) = u0 := by
    refine PhaseSpaceFunc.ext fun z ↦ ?_
    rw [PhaseSpaceFunc.neg_apply, lie_kineticEnergyFunc_pullbackConfig, Fin.sum_univ_one]
    change -(-1⁻¹ * (z.2 0 * spatialPartial 0 _ z.1)) = z.2 0
    rw [show spatialPartial 0 _ z.1 = 1 from hq_partial z.1 0]
    ring
  rw [phaseLiePoissonBracket_apply, hlie_eq, hneg_eq, gammaMomentMap_apply]
  have hn_val : diracConfigDual qₙ (ConfigSpaceFunc.ofContDiff (fun q ↦ u0 (q, -configGrad ψ q))
      (u0.smooth.comp (contDiff_id.prodMk ψ.contDiff_configGrad.neg))) = -2 := by
    rw [diracConfigDual_apply, ConfigSpaceFunc.ofContDiff_apply, PhaseSpaceFunc.ofContDiff_apply]
    dsimp only
    rw [Pi.neg_apply, configGrad_eq, spatialPartial_eq]
    let L : ConfigSpace 1 →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 1)
    have hψ_eq : (ψ : ConfigSpace 1 → ℝ) = L := by
      funext q; simp [ψ, L, smul_eq_mul]
    rw [hψ_eq, L.fderiv]; simp [L]
  have hμ_val : μ ⟨fun k ↦ shiftedMomTaylorComoment k.1 ψ u0⟩ = 1 := by
    change (shiftedMomTaylorComoment 1 ψ u0).val (fun _ ↦ 0) q₀ = 1
    rw [shiftedMomTaylorComoment_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      momIteratedPartial_succ, momIteratedPartial_zero, partialP_eq]
    let L : PhaseSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
    change fderiv ℝ L (q₀, -configGrad ψ q₀) (0, Pi.single 0 1) = 1
    rw [L.fderiv]; simp [L]
  erw [hn_val, hμ_val]; norm_num

/-- Non-vacuous finite-rank witness for the full Vlasov-Poisson collectivisation pipeline
($N = 1, m = 1, e = 1, m_0 = 2$), exhibiting a symmetric rank-1 operator $\hat{V}$ on $C^*(Q)$,
nonzero $\psi, n, \bm{\mu}$, and strictly nonzero Poisson bracket $\{Q, \mathcal{H}\} = -1$. -/
theorem exactMomentReduction_nonvacuous_witness :
    let φ₀ : ConfigSpaceFunc 1 := ConfigSpaceFunc.ofContDiff
      (fun q ↦ 1 + Real.sin (q 0))
      (contDiff_const.add ((Real.contDiff_sin (n := ∞)).comp
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)))
    let Vhat : (⊤ : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc 1))) →ₗ[ℝ] ConfigSpaceFunc 1 :=
      { toFun := fun ν ↦ (ν.1 φ₀) • φ₀
        map_add' := fun _ _ ↦ by simp [add_smul]
        map_smul' := fun _ _ ↦ by simp [smul_smul] }
    let ψ : ConfigSpaceFunc 1 := ConfigSpaceFunc.ofContDiff (fun q ↦ 2 * q 0)
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    let n : Module.Dual ℝ (ConfigSpaceFunc 1) := diracConfigDual 0
    let μ : MomentDual 1 1 2 := diracFirstMomentDual 2 (by decide) 0 0
    let q_obs : PhaseSpaceFunc 1 := pullbackConfig
      (ConfigSpaceFunc.ofContDiff (fun q ↦ q 0) (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
    let H := vlasovPoissonHamiltonian 1 1 Vhat
    let h := vlasovPoissonSingleParticleHam 1 1 (Vhat ⟨n, trivial⟩)
    (∀ x y : (⊤ : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc 1))), x.1 (Vhat y) = y.1 (Vhat x)) ∧
    FiniteDimensional ℝ (LinearMap.range Vhat) ∧
    HasPhaseVariationalDeriv H (gammaMomentMap 2 ψ n μ) h ∧
    HasTauShiftDeriv 1 ψ n (piDualMap 2 μ) ∧
    closurePoissonBracketDual μ
        (swDerivPsi ψ n (piDualMap 2 μ) q_obs) (swDerivPsi ψ n (piDualMap 2 μ) h)
        (swDerivN ψ q_obs) (swDerivN ψ h)
        (momTaylorExtract 2 (swDerivS ψ q_obs)) (momTaylorExtract 2 (swDerivS ψ h)) =
      phaseLiePoissonBracket (gammaMomentMap 2 ψ n μ) q_obs h ∧
    phaseLiePoissonBracket (gammaMomentMap 2 ψ n μ) q_obs h = -1 := by
  intro φ₀ Vhat ψ n μ q_obs H h
  have hsym : ∀ x y : (⊤ : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc 1))),
      x.1 (Vhat y) = y.1 (Vhat x) := fun x y ↦ by
    simp only [Vhat, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]; ring
  have hfin : FiniteDimensional ℝ (LinearMap.range Vhat) := by
    refine Submodule.finiteDimensional_of_le (show LinearMap.range Vhat ≤
        Submodule.span ℝ {φ₀} from ?_)
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hH_var : HasPhaseVariationalDeriv H (gammaMomentMap 2 ψ n μ) h := by
    simpa [H, h, pushforwardConfigProj_gammaMomentMap] using
      hasPhaseVariationalDeriv_vlasovPoisson_finiteRank 1 1 Vhat hsym (gammaMomentMap 2 ψ n μ)
  have hτ : HasTauShiftDeriv 1 ψ n (piDualMap 2 μ) :=
    hasTauShiftDeriv_diracFirstMoment (by decide : 1 ≤ 2) ψ n ⟨0, rfl⟩ 0 0
  have hbr := theorem3_gammaMomentMap_poisson_bracket_eq 2 ψ n μ q_obs h
  have hval := witness_bracket_val (Vhat ⟨n, trivial⟩) 0 0
  exact ⟨hsym, hfin, hH_var, hτ, hbr, hval⟩

/-- Non-vacuous infinite-rank witness for Vlasov-Poisson collectivisation ($N = 1, m = 1, e = 1,
m_0 = 2$): exhibits an infinite-rank symmetric potential operator $\hat{V}$ (`¬ FiniteDimensional`)
on a point-separating subspace $D \subseteq C^*(Q)$, a bounded bilinear pairing $B$ on
$\ell^2(\mathbb{N})$, jointly satisfied `HasPhaseVariationalDerivOn` and `HasTauShiftDeriv`
hypotheses, the exact collectivisation Poisson bracket equality, and strictly nonzero bracket value
$\{Q, \mathcal{H}\} = -1$. -/
theorem exactMomentReduction_infiniteRank_nonvacuous_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc 1))
      (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc 1)))
      (Vhat : D →ₗ[ℝ] ConfigSpaceFunc 1)
      (B : E →L[ℝ] E →L[ℝ] ℝ)
      (ψ : ConfigSpaceFunc 1) (x₀ : E) (μ : MomentDual 1 1 2)
      (q_obs : PhaseSpaceFunc 1),
      (∀ σ : ConfigSpaceFunc 1, (∀ δn ∈ D, δn σ = 0) → σ = 0) ∧
      (∀ x y : D, x.1 (Vhat y) = y.1 (Vhat x)) ∧
      (∀ x y : E, ∃ hιy : ι y ∈ D, B x y = (ι x) (Vhat ⟨ι y, hιy⟩)) ∧
      (¬ FiniteDimensional ℝ (LinearMap.range Vhat)) ∧
      (∀ x : E, ∃ hι : ι x ∈ D,
        HasPhaseVariationalDerivOn ι (vlasovPoissonHamiltonian 1 1 Vhat)
          (gammaMomentMap 2 ψ (ι x) μ)
          (vlasovPoissonSingleParticleHam 1 1 (Vhat ⟨ι x, hι⟩))) ∧
      HasTauShiftDeriv 1 ψ (ι x₀) (piDualMap 2 μ) ∧
      (∃ hι0 : ι x₀ ∈ D,
        let h := vlasovPoissonSingleParticleHam 1 1 (Vhat ⟨ι x₀, hι0⟩)
        closurePoissonBracketDual μ
            (swDerivPsi ψ (ι x₀) (piDualMap 2 μ) q_obs) (swDerivPsi ψ (ι x₀) (piDualMap 2 μ) h)
            (swDerivN ψ q_obs) (swDerivN ψ h)
            (momTaylorExtract 2 (swDerivS ψ q_obs)) (momTaylorExtract 2 (swDerivS ψ h)) =
          phaseLiePoissonBracket (gammaMomentMap 2 ψ (ι x₀) μ) q_obs h ∧
        phaseLiePoissonBracket (gammaMomentMap 2 ψ (ι x₀) μ) q_obs h = -1) := by
  have hN : (1 : ℕ) ≤ 1 := le_rfl
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let ι := lpEvalDual hN
  let D := infPotentialD hN
  let Vhat := infPotentialVhat hN
  let B := infPotentialB hN
  let q₀ : ConfigSpace 1 := yNode hN 0
  let x₀ : E := lp.single 2 0 (1 : ℝ)
  let ψ : ConfigSpaceFunc 1 := ConfigSpaceFunc.ofContDiff (fun q ↦ 2 * q 0)
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
  let μ : MomentDual 1 1 2 := diracFirstMomentDual 2 (by decide) q₀ 0
  let q_obs : PhaseSpaceFunc 1 := pullbackConfig
    (ConfigSpaceFunc.ofContDiff (fun q ↦ q 0) (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
  refine ⟨E, inferInstance, inferInstance, ι, D, Vhat, B, ψ, x₀, μ, q_obs,
    infPotentialD_sep hN, infPotentialVhat_symm hN,
    fun x y ↦ ⟨lpEvalDual_mem_infPotentialD hN y, infPotentialB_apply hN x y⟩,
    infPotentialVhat_not_finiteDimensional hN, ?_, ?_, ?_⟩
  · intro x
    refine ⟨lpEvalDual_mem_infPotentialD hN x, hasPhaseVariationalDerivOn_vlasovPoisson 1 1 ι
      (lpEvalDual_mem_infPotentialD hN) Vhat (infPotentialVhat_symm hN) B (infPotentialB_apply hN)
      (gammaMomentMap 2 ψ (ι x) μ) x (pushforwardConfigProj_gammaMomentMap ψ (ι x) μ)⟩
  · exact hasTauShiftDeriv_diracFirstMoment (by decide : 1 ≤ 2) ψ (ι x₀)
      ⟨q₀, lpEvalDual_single_zero hN⟩ q₀ 0
  · refine ⟨lpEvalDual_mem_infPotentialD hN x₀,
      theorem3_gammaMomentMap_poisson_bracket_eq 2 ψ (ι x₀) μ q_obs _, ?_⟩
    have hx₀ : ι x₀ = diracConfigDual q₀ := lpEvalDual_single_zero hN
    have hwb := witness_bracket_val (Vhat ⟨ι x₀, lpEvalDual_mem_infPotentialD hN x₀⟩) q₀ q₀
    dsimp only at hwb
    rw [← hx₀] at hwb
    exact hwb

end Papers.arxiv_2308_02733

end

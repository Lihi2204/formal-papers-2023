module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.FractionalReformulation
public import Papers.arxiv_2301_00161.QCQPSubproblems
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global Maximizers for Active RIS Sum-Rate and QCQP Subproblems

Compact-domain existence of global optimal solutions for the original sum-rate maximization
problem $\mathcal{P}_o$ (`eqn:problem`), its merged polar-factor reformulation $\mathcal{P}_1$
(`eqn:problem_6`), the transmit precoding QCQP subproblem $\mathcal{P}_2$ (`eqn:problem_9`), and
the active RIS reflect beamforming QCQP subproblem $\mathcal{P}_3$ (`eqn:problem_10`) from
Section IV of `arXiv:2301.00161v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_00161.exists_global_maximizer_merged`: existence of a global maximizer for
  merged problem $\mathcal{P}_1$ when `0 < net.σvSq`.
* `Papers.arxiv_2301_00161.exists_global_maximizer_original`: existence of a global maximizer for
  original problem $\mathcal{P}_o$ when `0 < net.σvSq`.
* `Papers.arxiv_2301_00161.exists_precodingQCQP_maximizer`: existence of a global maximizer for
  transmit precoding subproblem $\mathcal{P}_2$ when `0 ≤ precodingPowerBound net ψ`.
* `Papers.arxiv_2301_00161.exists_risQCQP_maximizer`: existence of a global maximizer for active
  RIS beamforming subproblem $\mathcal{P}_3$ when `bsPowerUsed w ≤ net.pBSMax` and
  `0 < net.σvSq`.

## Source correspondence

* Section IV (`eqn:problem`, `eqn:problem_6`), Subsubsection 3 (`eqn:problem_9`), and
  Subsubsection 4 (`eqn:problem_10`): compactness of the power-constrained feasible sets and
  attainment of global maxima for $\mathcal{P}_o$, $\mathcal{P}_1$, $\mathcal{P}_2$, and
  $\mathcal{P}_3$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

private lemma continuous_sum_univ {E α : Type*} [TopologicalSpace E] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {ι : Type*} [Fintype ι]
    (f : ι → E → α) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hgen : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hgen Finset.univ

private lemma continuous_quadForm {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    (v : E → ι → ℂ) (hv : ∀ i, Continuous fun x ↦ v x i) (M : Matrix ι ι ℂ) :
    Continuous fun x ↦ (star (v x) ⬝ᵥ M.mulVec (v x)).re :=
  Complex.continuous_re.comp (continuous_sum_univ _ fun i ↦
    Continuous.mul (continuous_star.comp (hv i))
      (continuous_sum_univ _ fun j ↦ continuous_const.mul (hv j)))

private lemma continuous_bsPowerUsed_lp (M K : ℕ) :
    Continuous fun w : EuclideanSpace ℂ (Fin K × Fin M) ↦
      bsPowerUsed (unstackPrecoding w.ofLp) := by
  simp_rw [bsPowerUsed_def, euclideanNormSq_def]
  exact continuous_sum_univ _ fun k ↦ continuous_sum_univ _ fun m ↦
    (PiLp.continuous_apply 2 (fun _ : Fin K × Fin M ↦ ℂ) (k, m)).norm.pow 2

private lemma continuous_concaveQuadObj {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (b : ι → ℂ) :
    Continuous fun x : EuclideanSpace ℂ ι ↦
      (2 * (star b ⬝ᵥ x.ofLp) - star x.ofLp ⬝ᵥ Q.mulVec x.ofLp).re := by
  rw [show (fun x : EuclideanSpace ℂ ι ↦
      (2 * (star b ⬝ᵥ x.ofLp) - star x.ofLp ⬝ᵥ Q.mulVec x.ofLp).re) =
      fun x : EuclideanSpace ℂ ι ↦
        (2 * (star b ⬝ᵥ x.ofLp)).re - (star x.ofLp ⬝ᵥ Q.mulVec x.ofLp).re from
    funext fun x ↦ Complex.sub_re _ _]
  exact Continuous.sub
    (Complex.continuous_re.comp (continuous_const.mul (continuous_sum_univ _ fun i ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i))))
    (continuous_quadForm (fun x : EuclideanSpace ℂ ι ↦ x.ofLp) (PiLp.continuous_apply 2 _) Q)

private lemma continuous_logb_one_add_div {α : Type*} [TopologicalSpace α] (b : ℝ)
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) (hg_pos : ∀ x, 0 < g x) :
    Continuous fun x ↦ Real.logb b (1 + f x ^ 2 / g x) :=
  Continuous.div_const
    (Continuous.log (continuous_const.add ((hf.pow 2).div hg fun x ↦ (hg_pos x).ne'))
      fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (sq_nonneg _) (hg_pos x).le))) _

private lemma continuous_sumRateMerged_sum {M K N : ℕ} (net : ActiveRISNetwork M K N) :
    Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
      sumRateMerged net ⟨fun k m ↦ p.ofLp (Sum.inl (k, m)), fun n ↦ p.ofLp (Sum.inr n)⟩ := by
  simp_rw [sumRateMerged_def, userSINR_def]
  refine continuous_sum_univ _ fun k ↦ ?_
  have hw_c : ∀ j m, Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
      p.ofLp (Sum.inl (j, m)) :=
    fun j m ↦ PiLp.continuous_apply 2 (fun _ : (Fin K × Fin M) ⊕ Fin N ↦ ℂ) (Sum.inl (j, m))
  have hψ_c : ∀ n, Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
      p.ofLp (Sum.inr n) :=
    fun n ↦ PiLp.continuous_apply 2 (fun _ : (Fin K × Fin M) ⊕ Fin N ↦ ℂ) (Sum.inr n)
  have hdot : ∀ j : Fin K,
      Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
        dotProduct
          (equivChannelConj net (risBeamformingMatrix (fun n ↦ p.ofLp (Sum.inr n))) k)
          (fun m ↦ p.ofLp (Sum.inl (j, m))) := fun j ↦ by
    simp_rw [risBeamformingMatrix_def, dotProduct, equivChannelConj_diagonal]
    exact continuous_sum_univ _ fun m ↦ Continuous.mul
      (continuous_const.add (continuous_sum_univ _ fun n ↦
        (continuous_const.mul (hψ_c n).star).mul continuous_const))
      (hw_c j m)
  have hden : Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
      userInterferencePlusNoise net (fun k m ↦ p.ofLp (Sum.inl (k, m)))
        (risBeamformingMatrix (fun n ↦ p.ofLp (Sum.inr n))) k := by
    simp_rw [userInterferencePlusNoise_def, risBeamformingMatrix_def, risNoiseGainSq_diagonal]
    have hinter : Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
        ∑ j ∈ Finset.univ.erase k,
          ‖dotProduct (equivChannelConj net
            (Matrix.diagonal fun n ↦ star (p.ofLp (Sum.inr n))) k)
            (fun m ↦ p.ofLp (Sum.inl (j, m)))‖ ^ 2 := by
      classical
      induction (Finset.univ.erase k) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((hdot a).norm.pow 2).add ih
    exact Continuous.add (Continuous.add hinter
      (Continuous.mul (continuous_sum_univ _ fun n ↦ continuous_const.mul
        ((hψ_c n).star.norm.pow 2)) continuous_const))
      continuous_const
  exact continuous_logb_one_add_div 2 (hdot k).norm hden
    (fun p ↦ userInterferencePlusNoise_pos net _ _ k)

private lemma norm_lp_le_of_bsPowerUsed {M K : ℕ} {B : ℝ}
    {w : EuclideanSpace ℂ (Fin K × Fin M)}
    (hw : bsPowerUsed (unstackPrecoding w.ofLp) ≤ B) : ‖w‖ ≤ Real.sqrt B := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [bsPowerUsed_def, euclideanNormSq_def, unstackPrecoding_apply,
    Fintype.sum_prod_type] using hw

private lemma norm_lp_le_of_risReflectPowerUsed {M K N : ℕ} {net : ActiveRISNetwork M K N}
    {w : Fin K → Fin M → ℂ} {ψ : EuclideanSpace ℂ (Fin N)} (hσv : 0 < net.σvSq)
    (hψ : risReflectPowerUsed net w (risBeamformingMatrix ψ.ofLp) ≤ net.pAMax) :
    ‖ψ‖ ≤ Real.sqrt (net.pAMax / net.σvSq) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  rw [risBeamformingMatrix_def, risReflectPowerUsed_diagonal] at hψ
  have h1 : 0 ≤ ∑ k : Fin K, euclideanNormSq (fun r ↦ star (ψ.ofLp r) * (net.G.mulVec (w k)) r) :=
    Finset.sum_nonneg fun _ _ ↦ euclideanNormSq_nonneg _
  have hmul : (∑ r : Fin N, ‖star (ψ.ofLp r)‖ ^ 2) * net.σvSq ≤ net.pAMax := by linarith
  simp_rw [norm_star] at hmul
  exact (le_div_iff₀ hσv).mpr hmul

/-- **Existence of a global maximizer for $\mathcal{P}_1$** when `0 < net.σvSq`. -/
theorem exists_global_maximizer_merged {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (hσv : 0 < net.σvSq) :
    ∃ mbStar : MergedRISBeamforming M K N,
      IsFeasibleMerged net mbStar ∧
        ∀ mb : MergedRISBeamforming M K N,
          IsFeasibleMerged net mb → sumRateMerged net mb ≤ sumRateMerged net mbStar := by
  let S : Set (EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N)) :=
    {p | IsFeasibleMerged net ⟨fun k m ↦ p.ofLp (Sum.inl (k, m)), fun n ↦ p.ofLp (Sum.inr n)⟩}
  have hw_c : ∀ k m, Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
      p.ofLp (Sum.inl (k, m)) :=
    fun k m ↦ PiLp.continuous_apply 2 (fun _ : (Fin K × Fin M) ⊕ Fin N ↦ ℂ) (Sum.inl (k, m))
  have hψ_c : ∀ n, Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
      p.ofLp (Sum.inr n) :=
    fun n ↦ PiLp.continuous_apply 2 (fun _ : (Fin K × Fin M) ⊕ Fin N ↦ ℂ) (Sum.inr n)
  have hS_closed : IsClosed S := by
    have hbs_cont : Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
        bsPowerUsed (fun k m ↦ p.ofLp (Sum.inl (k, m))) := by
      simp_rw [bsPowerUsed_def, euclideanNormSq_def]
      exact continuous_sum_univ _ fun k ↦ continuous_sum_univ _ fun m ↦ (hw_c k m).norm.pow 2
    have hris_cont : Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
        risReflectPowerUsed net (fun k m ↦ p.ofLp (Sum.inl (k, m)))
          (risBeamformingMatrix (fun n ↦ p.ofLp (Sum.inr n))) := by
      simp_rw [risBeamformingMatrix_def, risReflectPowerUsed_diagonal, euclideanNormSq_def]
      refine Continuous.add (continuous_sum_univ _ fun k ↦ continuous_sum_univ _ fun n ↦ ?_)
        (Continuous.mul (continuous_sum_univ _ fun n ↦ ?_) continuous_const)
      · have hmv : Continuous fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
            (net.G.mulVec (fun m ↦ p.ofLp (Sum.inl (k, m)))) n := by
          simp_rw [Matrix.mulVec, dotProduct]
          exact continuous_sum_univ _ fun m ↦ continuous_const.mul (hw_c k m)
        exact ((hψ_c n).star.mul hmv).norm.pow 2
      · exact (hψ_c n).star.norm.pow 2
    have heq : S =
        ((fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
          bsPowerUsed (fun k m ↦ p.ofLp (Sum.inl (k, m)))) ⁻¹' Set.Iic net.pBSMax) ∩
        ((fun p : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) ↦
          risReflectPowerUsed net (fun k m ↦ p.ofLp (Sum.inl (k, m)))
            (risBeamformingMatrix (fun n ↦ p.ofLp (Sum.inr n)))) ⁻¹' Set.Iic net.pAMax) := by
      ext p; rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
        Set.mem_Iic, Set.mem_Iic, isFeasibleMerged_def]
    rw [heq]; exact (isClosed_Iic.preimage hbs_cont).inter (isClosed_Iic.preimage hris_cont)
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (net.pBSMax + net.pAMax / net.σvSq), fun p hp ↦ ?_⟩
    rw [Set.mem_ofPred_eq, isFeasibleMerged_def] at hp
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : (∑ x : Fin K, ∑ y : Fin M, ‖p.ofLp (Sum.inl (x, y))‖ ^ 2) ≤ net.pBSMax := by
      simpa only [bsPowerUsed_def, euclideanNormSq_def] using hp.1
    have h2 : (∑ x : Fin N, ‖p.ofLp (Sum.inr x)‖ ^ 2) ≤ net.pAMax / net.σvSq := by
      have hris := hp.2; rw [risBeamformingMatrix_def, risReflectPowerUsed_diagonal] at hris
      have hnn : 0 ≤ ∑ k : Fin K, euclideanNormSq
          (fun n ↦ star (p.ofLp (Sum.inr n)) *
            (net.G.mulVec (fun m ↦ p.ofLp (Sum.inl (k, m)))) n) :=
        Finset.sum_nonneg fun _ _ ↦ euclideanNormSq_nonneg _
      have hmul : (∑ n : Fin N, ‖star (p.ofLp (Sum.inr n))‖ ^ 2) * net.σvSq ≤ net.pAMax := by
        linarith
      simp_rw [norm_star] at hmul; exact (le_div_iff₀ hσv).mpr hmul
    linarith
  have hS_ne : S.Nonempty := ⟨0, by rw [Set.mem_ofPred_eq]; exact isFeasibleMerged_zero net⟩
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩).exists_isMaxOn
      hS_ne (continuous_sumRateMerged_sum net).continuousOn
  rw [Set.mem_ofPred_eq] at hpStar_mem
  refine ⟨⟨fun k m ↦ pStar.ofLp (Sum.inl (k, m)), fun n ↦ pStar.ofLp (Sum.inr n)⟩,
    hpStar_mem, fun mb hmb ↦ ?_⟩
  rcases mb with ⟨w, ψ⟩
  let pMb : EuclideanSpace ℂ ((Fin K × Fin M) ⊕ Fin N) :=
    WithLp.toLp 2 (Sum.elim (stackPrecoding w) ψ)
  have hmb_eq : (⟨fun k m ↦ pMb.ofLp (Sum.inl (k, m)),
      fun n ↦ pMb.ofLp (Sum.inr n)⟩ : MergedRISBeamforming M K N) = ⟨w, ψ⟩ := rfl
  have hpMb_mem : pMb ∈ S := by rw [Set.mem_ofPred_eq, hmb_eq]; exact hmb
  have hle := hpStar_max hpMb_mem
  change sumRateMerged net ⟨fun k m ↦ pMb.ofLp (Sum.inl (k, m)),
    fun n ↦ pMb.ofLp (Sum.inr n)⟩ ≤ _ at hle
  rwa [hmb_eq] at hle

/-- **Existence of a global maximizer for $\mathcal{P}_o$** when `0 < net.σvSq`. -/
theorem exists_global_maximizer_original {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (hσv : 0 < net.σvSq) :
    ∃ bfStar : ActiveRISBeamforming M K N,
      IsFeasibleOriginal net bfStar ∧
        ∀ bf : ActiveRISBeamforming M K N,
          IsFeasibleOriginal net bf → sumRate net bf ≤ sumRate net bfStar := by
  obtain ⟨mbStar, hfeas, hmax⟩ := exists_global_maximizer_merged net hσv
  refine ⟨fromMerged mbStar, ?_, fun bf hbf ↦ ?_⟩
  · rw [isFeasibleOriginal_iff_isFeasibleMerged, toMerged_fromMerged]; exact hfeas
  · rw [sumRate_eq_sumRateMerged, sumRate_eq_sumRateMerged, toMerged_fromMerged]
    exact hmax bf.toMerged ((isFeasibleOriginal_iff_isFeasibleMerged net bf).mp hbf)

/-- Existence of a global maximizer for subproblem $\mathcal{P}_2$. -/
theorem exists_precodingQCQP_maximizer {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ)
    (hbound : 0 ≤ precodingPowerBound net ψ) :
    ∃ wStar : Fin K → Fin M → ℂ,
      IsFeasibleP2 net ψ wStar ∧
        ∀ w' : Fin K → Fin M → ℂ, IsFeasibleP2 net ψ w' →
          precodingQCQPObj net ψ ρ ϖ w' ≤ precodingQCQPObj net ψ ρ ϖ wStar := by
  let S : Set (EuclideanSpace ℂ (Fin K × Fin M)) :=
    {w | IsFeasibleP2 net ψ (unstackPrecoding w.ofLp)}
  have hS_closed : IsClosed S := by
    have heq : S =
        ((fun w : EuclideanSpace ℂ (Fin K × Fin M) ↦
          bsPowerUsed (unstackPrecoding w.ofLp)) ⁻¹' Set.Iic net.pBSMax) ∩
        ((fun w : EuclideanSpace ℂ (Fin K × Fin M) ↦
          (star w.ofLp ⬝ᵥ (precodingConstraintMat net ψ).mulVec w.ofLp).re) ⁻¹'
          Set.Iic (precodingPowerBound net ψ)) := by
      ext w; rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
        Set.mem_Iic, Set.mem_Iic, isFeasibleP2_def, bsPowerUsed_eq_stackPrecoding]; rfl
    rw [heq]
    exact (isClosed_Iic.preimage (continuous_bsPowerUsed_lp M K)).inter
      (isClosed_Iic.preimage (continuous_quadForm (fun w : EuclideanSpace ℂ (Fin K × Fin M) ↦
        w.ofLp) (PiLp.continuous_apply 2 _) _))
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt net.pBSMax, fun w hw ↦ ?_⟩
    rw [Set.mem_ofPred_eq, isFeasibleP2_def, ← bsPowerUsed_eq_stackPrecoding] at hw
    exact norm_lp_le_of_bsPowerUsed hw.1
  have hS_ne : S.Nonempty := ⟨0, by
    rw [Set.mem_ofPred_eq, isFeasibleP2_def]
    change euclideanNormSq (0 : Fin K × Fin M → ℂ) ≤ net.pBSMax ∧
      (star (0 : Fin K × Fin M → ℂ) ⬝ᵥ
        (precodingConstraintMat net ψ).mulVec 0).re ≤ precodingPowerBound net ψ
    simp [net.pBSMax_nonneg, hbound]⟩
  obtain ⟨wStar, hwStar_mem, hwStar_max⟩ :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩).exists_isMaxOn
      hS_ne (continuous_concaveQuadObj (precodingQuadMat net ψ ϖ)
        (precodingLinearVec net ψ ρ ϖ)).continuousOn
  rw [Set.mem_ofPred_eq] at hwStar_mem
  refine ⟨unstackPrecoding wStar.ofLp, hwStar_mem, fun w' hw' ↦ ?_⟩
  exact hwStar_max (show WithLp.toLp 2 (stackPrecoding w') ∈ S by
    rw [Set.mem_ofPred_eq]; exact hw')

/-- Existence of a global maximizer for subproblem $\mathcal{P}_3$. -/
theorem exists_risQCQP_maximizer {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ)
    (hw : bsPowerUsed w ≤ net.pBSMax) (hσv : 0 < net.σvSq) :
    ∃ ψStar : Fin N → ℂ,
      IsFeasibleP3 net w ψStar ∧
        ∀ ψ' : Fin N → ℂ, IsFeasibleP3 net w ψ' →
          risQCQPObj net w ρ ϖ ψ' ≤ risQCQPObj net w ρ ϖ ψStar := by
  let S : Set (EuclideanSpace ℂ (Fin N)) := {ψ | IsFeasibleP3 net w ψ.ofLp}
  have hS_closed : IsClosed S := by
    have heq : S =
        (fun ψ : EuclideanSpace ℂ (Fin N) ↦
          (star ψ.ofLp ⬝ᵥ (risConstraintMat net w).mulVec ψ.ofLp).re) ⁻¹' Set.Iic net.pAMax := by
      ext ψ
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, isFeasibleP3_def, and_iff_right hw]
    rw [heq]
    exact isClosed_Iic.preimage (continuous_quadForm (fun ψ : EuclideanSpace ℂ (Fin N) ↦ ψ.ofLp)
      (PiLp.continuous_apply 2 _) _)
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (net.pAMax / net.σvSq), fun ψ hψ ↦ ?_⟩
    rw [Set.mem_ofPred_eq, ← isFeasibleMerged_iff_isFeasibleP3, isFeasibleMerged_def] at hψ
    exact norm_lp_le_of_risReflectPowerUsed hσv hψ.2
  have hS_ne : S.Nonempty := ⟨0, by
    rw [Set.mem_ofPred_eq, isFeasibleP3_def]
    change bsPowerUsed w ≤ net.pBSMax ∧
      (star (0 : Fin N → ℂ) ⬝ᵥ (risConstraintMat net w).mulVec 0).re ≤ net.pAMax
    simp [hw, net.pAMax_nonneg]⟩
  obtain ⟨ψStar, hψStar_mem, hψStar_max⟩ :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩).exists_isMaxOn
      hS_ne (continuous_concaveQuadObj (risQuadMat net w ϖ)
        (risLinearVec net w ρ ϖ)).continuousOn
  rw [Set.mem_ofPred_eq] at hψStar_mem
  refine ⟨ψStar.ofLp, hψStar_mem, fun ψ' hψ' ↦ ?_⟩
  exact hψStar_max (show WithLp.toLp 2 ψ' ∈ S by rw [Set.mem_ofPred_eq]; exact hψ')

end Papers.arxiv_2301_00161

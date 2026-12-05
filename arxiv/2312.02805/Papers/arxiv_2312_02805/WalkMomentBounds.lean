module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.ExpectedMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration

/-!
# Empirical Partition Limits, Walk-Edge Multiplicities, and Variance Helpers

Convergence of finite-`N` kernel sums (`Lemma 3.6`, `tendsto_empiricalPartitionSum`), shared
closed-walk trace, variance, Chebyshev concentration, pair-walk coupling, and centered Bernoulli
edge-multiplicity identities (`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».tendsto_empiricalPartitionSum`: Lemma 3.6
  (`\label{pap1-integrability}`, Eq. `(\ref{eq:limitmoments})`).
* `Papers.«arxiv-2312.02805».walkEdgeMult`, `partEdgeMult`, `integral_walkProd_centered_eq_prod`,
  `abs_integral_walkProd_centered_le`, `variance_const_mul_sum_eq`,
  `tendstoInProb_of_tendsto_mean_of_tendsto_variance`: shared trace and variance infrastructure.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 3.1
(`Lemma \ref{pap1-integrability}`) and Section 3.2 (`Lemma \ref{pap1-traceconcentrate}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Lemma 3.6: Convergence of empirical partition sums -/

/-- Lemma 3.6 (`\label{pap1-integrability}`, Eq. `(\ref{eq:limitmoments})`): the finite-`N`
empirical partition sum `empiricalPartitionSum f w N π` converges to `ierHomDensity` of
`partitionGraph π`. -/
theorem tendsto_empiricalPartitionSum
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    Tendsto (fun N : ℕ ↦ empiricalPartitionSum f w N π) atTop
      (𝓝 (ierHomDensity (partitionGraph π) f μ_w)) := by
  classical
  let m := (gammaPi π).parts.card
  let eV : (gammaPi π).parts ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let H' : SimpleGraph (Fin m) :=
    { Adj := fun a b ↦ (partitionGraph π).Adj (eV.symm a) (eV.symm b)
      symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
  let iso : partitionGraph π ≃g H' :=
    { toEquiv := eV, map_rel_iff' := fun {u v} ↦ by simp only [H', Equiv.symm_apply_apply] }
  rw [ierHomDensity_congr_equiv iso f μ_w, ierHomDensity_def]
  let S₀ : Set (Fin m → ℝ) := {x : Fin m → ℝ | ∀ j, 0 ≤ x j}
  let g : (Fin m → ℝ) → ℝ := fun x ↦ ∏ e ∈ H'.edgeFinset,
    Sym2.lift ⟨fun a b ↦ (f (x a) (x b) + f (x b) (x a)) / 2, fun _ _ ↦ by ring⟩ e
  have hpair (c d : Fin m) : ContinuousOn (fun x : Fin m → ℝ ↦ f (x c) (x d)) S₀ :=
    hf.continuousOn.comp
      (((continuous_apply c).prodMk (continuous_apply d)).continuousOn (s := S₀))
      fun _ hx ↦ ⟨hx c, hx d⟩
  have hg_cont : ContinuousOn g S₀ := by
    rw [show g = ∏ e ∈ H'.edgeFinset, fun x : Fin m → ℝ ↦
        Sym2.lift ⟨fun a b ↦ (f (x a) (x b) + f (x b) (x a)) / 2, fun _ _ ↦ by ring⟩ e from
      funext fun x ↦ by simp [g]]
    refine Finset.prod_induction _ (fun G ↦ ContinuousOn G S₀)
      (fun _ _ ha hb ↦ ha.mul hb) continuousOn_const fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk]
      exact ContinuousOn.div_const (ContinuousOn.add (hpair a b) (hpair b a)) 2
  obtain ⟨C_f, _, hC⟩ := hf.exists_pos_bound
  have hg_bdd : ∃ M : ℝ, ∀ x : Fin m → ℝ, (∀ j, 0 ≤ x j) → |g x| ≤ M := by
    refine ⟨C_f ^ H'.edgeFinset.card, fun x hx ↦ ?_⟩
    have hnn : ∀ e ∈ H'.edgeFinset, 0 ≤ Sym2.lift ⟨fun a b ↦
        (f (x a) (x b) + f (x b) (x a)) / 2, fun _ _ ↦ by ring⟩ e := fun e _ ↦ by
      induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.lift_mk]
        exact div_nonneg (add_nonneg (hf.nonneg (hx a) (hx b)) (hf.nonneg (hx b) (hx a)))
          (by norm_num)
    rw [abs_of_nonneg (Finset.prod_nonneg hnn), ← Finset.prod_const C_f]
    refine Finset.prod_le_prod₀ hnn fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b => simp only [Sym2.lift_mk]; linarith [hC (hx a) (hx b), hC (hx b) (hx a)]
  have hedge : H'.edgeFinset =
      (partitionGraph π).edgeFinset.map ⟨Sym2.map eV, Sym2.map.injective eV.injective⟩ := by
    ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    induction e using Sym2.ind with
    | _ u' v' =>
      refine ⟨fun h ↦ ⟨s(eV.symm u', eV.symm v'), h, by simp⟩, fun ⟨e₀, he₀, heq⟩ ↦ ?_⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        rw [← heq]; simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk, H', eV.symm_apply_apply]
        exact he₀
  have hrew : ∀ N : ℕ, empiricalPartitionSum f w N π = ((N : ℝ) ^ m)⁻¹ *
      ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective,
        g (fun j ↦ w N (idx j)) := fun N ↦ by
    rw [empiricalPartitionSum_def]; congr 1
    refine Finset.sum_bij (fun idx hidx a ↦ embOfTupleFiber idx hidx (eV.symm a))
      (fun idx hidx ↦ mem_filter.mpr ⟨mem_univ _,
        (embOfTupleFiber idx hidx).injective.comp eV.symm.injective⟩)
      (fun idx₁ h₁ idx₂ h₂ heq ↦ funext fun j ↦ by
        have h3 := congrFun heq (eV ⟨(gammaPi π).part j, (gammaPi π).part_mem.mpr (mem_univ j)⟩)
        rwa [eV.symm_apply_apply, embOfTupleFiber_part, embOfTupleFiber_part] at h3)
      (fun v hv ↦ by
        let idx : Fin k → Fin N :=
          fun j ↦ v (eV ⟨(gammaPi π).part j, (gammaPi π).part_mem.mpr (mem_univ j)⟩)
        have hidx : idx ∈ tupleFiber N (gammaPi π) := by
          rw [mem_tupleFiber]; intro j j'
          rw [(mem_filter.mp hv).2.eq_iff, eV.injective.eq_iff, Subtype.ext_iff]
        refine ⟨idx, hidx, funext fun a ↦ ?_⟩
        rw [embOfTupleFiber_apply]
        have hp : (gammaPi π).part
            ((eV.symm a).1.min' ((gammaPi π).nonempty_of_mem_parts (eV.symm a).2)) =
            (eV.symm a).1 := (gammaPi π).part_eq_of_mem (eV.symm a).2 (min'_mem _ _)
        change v (eV ⟨(gammaPi π).part ((eV.symm a).1.min' _), _⟩) = v a
        rw [show (⟨(gammaPi π).part ((eV.symm a).1.min' _), _⟩ : (gammaPi π).parts) =
          eV.symm a from Subtype.ext hp, eV.apply_symm_apply])
      fun idx hidx ↦ by
        dsimp only [g]; rw [hedge, Finset.prod_map]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ U W =>
          simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.lift_mk,
            eV.symm_apply_apply, embOfTupleFiber_apply]
  simp_rw [hrew]; exact hw.tendsto_injective_sum m hg_cont hg_bdd

/-! ### 2. Shared trace-expansion, variance, Chebyshev, and pair-walk helpers -/

/-- Extracts `IsProbabilityMeasure P` from `IsSymmetricBernoulliMatrix P M p`. -/
theorem isProb_of_symmBernoulli {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) : IsProbabilityMeasure P :=
  (isSymmetricBernoulliMatrix_def P M p ▸ h).1

/-- Shifted reciprocal convergence `((N + 1 : ℝ))⁻¹ → 0`. -/
theorem tendsto_inv_natCast_succ :
    Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- Upper bound `ierEdgeProb ε_N f w_N i j ≤ C_f * ε_N`. -/
theorem ierEdgeProb_le_C_mul {ε_N C_f : ℝ} {f : ℝ → ℝ → ℝ} {w_N : ℕ → ℝ}
    (hε0 : 0 ≤ ε_N) (hf : IsIERKernel f) (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {i j : ℕ} (hi : 0 ≤ w_N i) (hj : 0 ≤ w_N j) : ierEdgeProb ε_N f w_N i j ≤ C_f * ε_N :=
  (ierEdgeProb_le_mul hε0 hf hi hj).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC hi hj) hε0)

/-- Product upper bound for edge probabilities over an upper-triangular edge finset `S`. -/
theorem prod_ierEdgeProb_le {N : ℕ} {ε_N C_f : ℝ} {f : ℝ → ℝ → ℝ} {w_N : ℕ → ℝ}
    (hε0 : 0 ≤ ε_N) (hf : IsIERKernel f) (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hw : ∀ i : Fin N, 0 ≤ w_N i) (S : Finset (UpperTriIndex N)) :
    ∏ e ∈ S, ierEdgeProb ε_N f w_N e.1.1.val e.1.2.val ≤ (C_f * ε_N) ^ S.card := by
  rw [← Finset.prod_const (C_f * ε_N)]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (ierEdgeProb_mem_Icc _ _ _ _ _).1)
    fun e _ ↦ ierEdgeProb_le_C_mul hε0 hf hC (hw e.1.1) (hw e.1.2)

/-- Scalar multiplication commutes with diagonal zeroing. -/
theorem zeroDiag_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    zeroDiag (c • A) = c • zeroDiag A := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [zeroDiag_apply_diag, Matrix.smul_apply, smul_eq_mul, mul_zero]
  · simp only [zeroDiag_apply_of_ne _ hij, Matrix.smul_apply, smul_eq_mul]

/-- Entrywise measurability of `zeroDiag (A ω)`. -/
theorem measurable_zeroDiag_entries {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hm : ∀ i j, Measurable fun ω ↦ A ω i j) (i j : Fin N) :
    Measurable fun ω ↦ zeroDiag (A ω) i j := by
  by_cases hij : i = j
  · subst hij; simp only [zeroDiag_apply_diag]; exact measurable_const
  · rw [show (fun ω ↦ zeroDiag (A ω) i j) = fun ω ↦ A ω i j from
      funext fun ω ↦ zeroDiag_apply_of_ne _ hij]
    exact hm i j

/-- Uniform entrywise absolute bound for `zeroDiag A` from an entrywise bound on `A`. -/
theorem abs_zeroDiag_le_of_abs_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (i j : Fin N) : |zeroDiag A i j| ≤ B := by
  by_cases hij : i = j
  · subst hij; simp only [zeroDiag_apply_diag, abs_zero]; exact hB
  · rw [zeroDiag_apply_of_ne _ hij]; exact hA i j

/-- Measurability of the closed-walk entry product `walkProd A idx`. -/
theorem measurable_walkProd {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hm : ∀ i j, Measurable fun ω ↦ A ω i j)
    (idx : Fin k → Fin N) : Measurable (walkProd A idx) := by
  rw [show walkProd A idx = fun ω ↦ ∏ j : Fin k, A ω (idx j) (idx (cyclicShiftPerm k j)) from
    funext (walkProd_def A idx)]
  exact Finset.measurable_prod univ fun _ _ ↦ hm _ _

/-- Uniform `|walkProd A idx ω| ≤ 1` bound when entries have magnitude at most `1`. -/
theorem abs_walkProd_le_one {Ω : Type*} {N k : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ ω i j, |A ω i j| ≤ 1) (idx : Fin k → Fin N) (ω : Ω) : |walkProd A idx ω| ≤ 1 := by
  rw [walkProd_def, abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hA ω _ _

/-- Normalized trace of `(c • A ω) ^ k` expanded over all closed walks `idx : Fin k → Fin N`. -/
theorem normalizedTrace_smul_walk_eq {Ω : Type*} {N k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) (A : Ω → Matrix (Fin N) (Fin N) ℝ) (ω : Ω) :
    ((N : ℝ))⁻¹ * ((c • A ω) ^ k).trace =
      ((N : ℝ))⁻¹ * c ^ k * ∑ idx : Fin k → Fin N, walkProd A idx ω := by
  rw [trace_pow_eq_sum_closedWalk hk, mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine sum_congr rfl fun idx _ ↦ ?_
  rw [walkProd_def, show c ^ k = ∏ _j : Fin k, c from by
      rw [prod_const, card_univ, Fintype.card_fin], ← prod_mul_distrib]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- Normalized trace of `(c • A ω) ^ k` grouped by partition `tupleFiber N σ`. -/
theorem normalizedTrace_smul_sigma_eq {Ω : Type*} {N k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) (A : Ω → Matrix (Fin N) (Fin N) ℝ) (ω : Ω) :
    ((N : ℝ))⁻¹ * ((c • A ω) ^ k).trace =
      ((N : ℝ))⁻¹ * c ^ k * ∑ σ : Finpartition (univ : Finset (Fin k)),
        ∑ idx ∈ tupleFiber N σ, walkProd A idx ω := by
  rw [normalizedTrace_smul_walk_eq hk c A ω, ← biUnion_tupleFiber_eq_univ N,
    sum_biUnion fun _ _ _ _ hne ↦ disjoint_tupleFiber N hne]

/-- Normalized trace of `(zeroDiag (c • A ω)) ^ k` restricted to loopless partitions `σ`. -/
theorem normalizedTrace_zeroDiag_smul_sigma_eq {Ω : Type*} {N k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) (A : Ω → Matrix (Fin N) (Fin N) ℝ) (ω : Ω) :
    ((N : ℝ))⁻¹ * ((zeroDiag (c • A ω)) ^ k).trace =
      ((N : ℝ))⁻¹ * c ^ k * ∑ σ : Finpartition (univ : Finset (Fin k)),
        if IsLooplessWalk σ then ∑ idx ∈ tupleFiber N σ, walkProd A idx ω else 0 := by
  rw [zeroDiag_smul, normalizedTrace_smul_sigma_eq hk c (fun ω' ↦ zeroDiag (A ω')) ω]
  congr 1; refine sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hloop
  · exact sum_congr rfl fun idx hidx ↦ walkProd_zeroDiag_eq_of_isLooplessWalk _ hloop hidx ω
  · exact sum_eq_zero fun idx hidx ↦
      walkProd_zeroDiag_eq_zero_of_not_isLooplessWalk _ hloop hidx ω

/-- Square-integrability of centered normalized traces for bounded measurable matrix ensembles. -/
theorem integrable_normalizedTrace_pow {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    (hm : ∀ i j, Measurable fun ω ↦ A ω i j) {B : ℝ} (hB : ∀ ω i j, |A ω i j| ≤ B) (k : ℕ) :
    Integrable (fun ω ↦ (((N : ℝ))⁻¹ * ((A ω) ^ k).trace -
        ∫ ω', ((N : ℝ))⁻¹ * ((A ω') ^ k).trace ∂P) ^ 2) P := by
  have hmT : Measurable fun ω ↦ ((N : ℝ))⁻¹ * ((A ω) ^ k).trace := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, trace_one, Fintype.card_fin]; exact measurable_const
    · simp_rw [trace_pow_eq_sum_closedWalk hk]
      exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        Finset.measurable_prod _ fun _ _ ↦ hm _ _)
  let B₀ := max B 0
  have hbdd : ∀ ω, |((N : ℝ))⁻¹ * ((A ω) ^ k).trace| ≤
      max 1 (((N : ℝ))⁻¹ * ((N : ℝ) ^ k * B₀ ^ k)) := fun ω ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp [inv_mul_cancel₀ hN0]
    · rw [trace_pow_eq_sum_closedWalk hk, abs_mul, abs_of_nonneg (by positivity)]
      refine le_max_of_le_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc |∑ idx : Fin k → Fin N, ∏ j : Fin k, A ω (idx j) (idx (cyclicShiftPerm k j))|
          ≤ ∑ idx : Fin k → Fin N, |∏ j : Fin k, A ω (idx j) (idx (cyclicShiftPerm k j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _idx : Fin k → Fin N, B₀ ^ k := sum_le_sum fun idx _ ↦ by
            rw [abs_prod, show B₀ ^ k = ∏ _j : Fin k, B₀ from
              by rw [prod_const, card_univ, Fintype.card_fin]]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun j _ ↦ (hB _ _ _).trans (le_max_left B 0)
        _ = (N : ℝ) ^ k * B₀ ^ k := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow]
  set K := max 1 (((N : ℝ))⁻¹ * ((N : ℝ) ^ k * B₀ ^ k))
  set m := ∫ ω', ((N : ℝ))⁻¹ * ((A ω') ^ k).trace ∂P
  exact Integrable.of_bound (((hmT.sub_const m).pow_const 2).aestronglyMeasurable) ((K + |m|) ^ 2)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hbdd ω])) 2)

/-- Variance expansion for `c * ∑ i, Y i` over a finite index type `ι`. -/
theorem variance_const_mul_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) {Y : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (Y i)) {K : ℝ} (hK : ∀ i ω, |Y i ω| ≤ K) :
    ∫ ω, (c * ∑ i : ι, Y i ω - ∫ ω', c * ∑ i : ι, Y i ω' ∂P) ^ 2 ∂P =
      c ^ 2 * ∑ i₁ : ι, ∑ i₂ : ι,
        (∫ ω, Y i₁ ω * Y i₂ ω ∂P - (∫ ω, Y i₁ ω ∂P) * (∫ ω, Y i₂ ω ∂P)) := by
  let K₀ := max K 0
  have hY_int (i : ι) : Integrable (Y i) P := Integrable.of_bound (hm i).aestronglyMeasurable K₀
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hK i ω).trans (le_max_left K 0))
  have hYY_int (i₁ i₂ : ι) : Integrable (fun ω ↦ Y i₁ ω * Y i₂ ω) P :=
    Integrable.of_bound ((hm i₁).mul (hm i₂)).aestronglyMeasurable (K₀ ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul ((hK i₁ ω).trans (le_max_left K 0))
          ((hK i₂ ω).trans (le_max_left K 0)) (abs_nonneg _) (le_max_right K 0))
  let T : Ω → ℝ := fun ω ↦ c * ∑ i : ι, Y i ω
  have hT_int : Integrable T P := (integrable_finsetSum univ fun i _ ↦ hY_int i).const_mul c
  have hT2_int : Integrable (fun ω ↦ (T ω) ^ 2) P := by
    refine Integrable.of_bound
      ((measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ hm i)).pow_const 2).aestronglyMeasurable
      ((|c| * ((Fintype.card ι : ℝ) * K₀)) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [show T ω = c * ∑ i : ι, Y i ω from rfl, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∑ i : ι, Y i ω| ≤ ∑ i : ι, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, K₀ := sum_le_sum fun i _ ↦ (hK i ω).trans (le_max_left K 0)
      _ = (Fintype.card ι : ℝ) * K₀ := by rw [sum_const, card_univ, nsmul_eq_mul]
  set m := ∫ ω', T ω' ∂P
  have hvar : ∫ ω, (T ω - m) ^ 2 ∂P = ∫ ω, (T ω) ^ 2 ∂P - m ^ 2 := by
    have h1 : Integrable (fun ω ↦ 2 * m * T ω) P := hT_int.const_mul (2 * m)
    have hsub : Integrable (fun ω ↦ (T ω) ^ 2 - 2 * m * T ω) P := hT2_int.sub h1
    rw [show (fun ω ↦ (T ω - m) ^ 2) = fun ω ↦ ((T ω) ^ 2 - 2 * m * T ω) + m ^ 2 from
        funext fun ω ↦ by ring,
      integral_add hsub (integrable_const (m ^ 2)), integral_sub hT2_int h1,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change ∫ ω, T ω ^ 2 ∂P - 2 * m * m + m ^ 2 = ∫ ω, T ω ^ 2 ∂P - m ^ 2; ring
  have hm2_eq : m ^ 2 = c ^ 2 * ∑ i₁ : ι, ∑ i₂ : ι, (∫ ω, Y i₁ ω ∂P) * (∫ ω, Y i₂ ω ∂P) := by
    have hm_eq : m = c * ∑ i : ι, ∫ ω, Y i ω ∂P := by
      dsimp only [m, T]; rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hY_int i]
    rw [hm_eq, mul_pow]; congr 1; rw [sq, Finset.sum_mul_sum]
  have hET2_eq : ∫ ω, (T ω) ^ 2 ∂P =
      c ^ 2 * ∑ i₁ : ι, ∑ i₂ : ι, ∫ ω, Y i₁ ω * Y i₂ ω ∂P := by
    rw [show (fun ω ↦ (T ω) ^ 2) = fun ω ↦ c ^ 2 * ∑ i₁ : ι, ∑ i₂ : ι, Y i₁ ω * Y i₂ ω from
        funext fun ω ↦ by dsimp only [T]; rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul_sum],
      integral_const_mul,
      integral_finsetSum univ fun i₁ _ ↦ integrable_finsetSum univ fun i₂ _ ↦ hYY_int i₁ i₂]
    exact congrArg _ (sum_congr rfl fun i₁ _ ↦ integral_finsetSum univ fun i₂ _ ↦ hYY_int i₁ i₂)
  rw [hvar, hET2_eq, hm2_eq, ← mul_sub]; congr 1; rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

/-- Chebyshev concentration: mean convergence and vanishing variance imply convergence in
probability. -/
theorem tendstoInProb_of_tendsto_mean_of_tendsto_variance
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {T : ∀ N, Ω N → ℝ}
    (hT2_int : ∀ N, Integrable (fun ω ↦ (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2) (P N))
    {m : ℝ} (hmean : Tendsto (fun N ↦ ∫ ω, T N ω ∂(P N)) atTop (𝓝 m))
    (hvar : Tendsto (fun N ↦ ∫ ω, (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2 ∂(P N)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P N).real {ω | δ ≤ |T N ω - m|}) atTop (𝓝 0) := by
  have hup : Tendsto (fun N ↦ ((δ / 2) ^ 2)⁻¹ *
      ∫ ω, (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2 ∂(P N)) atTop (𝓝 0) := by
    simpa using hvar.const_mul (((δ / 2) ^ 2)⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hup
  filter_upwards [hmean.eventually (Metric.ball_mem_nhds m (half_pos hδ))] with N hN
  rw [Real.dist_eq] at hN
  have hsub : {ω | δ ≤ |T N ω - m|} ⊆
      {ω | (δ / 2) ^ 2 ≤ (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2} := fun ω (hω : δ ≤ |T N ω - m|) ↦ by
    have htri : δ / 2 ≤ |T N ω - ∫ ω', T N ω' ∂(P N)| := by
      have := abs_sub_le (T N ω) (∫ ω', T N ω' ∂(P N)) m; linarith
    change (δ / 2) ^ 2 ≤ (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2
    rw [← sq_abs (T N ω - ∫ ω', T N ω' ∂(P N))]
    exact pow_le_pow_left₀ (half_pos hδ).le htri 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hT2_int N) ((δ / 2) ^ 2)
  have hpos : 0 < (δ / 2) ^ 2 := pow_pos (half_pos hδ) 2
  have hdiv : (P N).real {ω | (δ / 2) ^ 2 ≤ (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2} ≤
      ((δ / 2) ^ 2)⁻¹ * ∫ ω, (T N ω - ∫ ω', T N ω' ∂(P N)) ^ 2 ∂(P N) := by
    rw [← mul_le_mul_iff_right₀ hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact hmarkov
  exact (measureReal_mono hsub).trans hdiv

/-- Left half of a concatenated pair walk `Fin (k + k) → Fin N`. -/
def splitLeft {N k : ℕ} (idx : Fin (k + k) → Fin N) : Fin k → Fin N :=
  fun j ↦ idx (finSumFinEquiv (Sum.inl j))

/-- Right half of a concatenated pair walk `Fin (k + k) → Fin N`. -/
def splitRight {N k : ℕ} (idx : Fin (k + k) → Fin N) : Fin k → Fin N :=
  fun j ↦ idx (finSumFinEquiv (Sum.inr j))

private def pairTupleEquiv (N k : ℕ) :
    (Fin k → Fin N) × (Fin k → Fin N) ≃ (Fin (k + k) → Fin N) where
  toFun p j := Sum.elim p.1 p.2 (finSumFinEquiv.symm j)
  invFun idx := (splitLeft idx, splitRight idx)
  left_inv p := Prod.ext
    (funext fun j ↦ by simp only [splitLeft, Equiv.symm_apply_apply, Sum.elim_inl])
    (funext fun j ↦ by simp only [splitRight, Equiv.symm_apply_apply, Sum.elim_inr])
  right_inv idx := funext fun j ↦ by
    dsimp only
    cases hj : finSumFinEquiv.symm j with
    | inl a => rw [Sum.elim_inl, splitLeft, ← hj, Equiv.apply_symm_apply]
    | inr b => rw [Sum.elim_inr, splitRight, ← hj, Equiv.apply_symm_apply]

/-- Regroups a double sum over walk pairs `(idx₁, idx₂)` by `(2k)`-tuple fibers `σ`. -/
theorem sum_pair_tupleFiber {N k : ℕ} (cov : (Fin k → Fin N) × (Fin k → Fin N) → ℝ) :
    ∑ idx₁ : Fin k → Fin N, ∑ idx₂ : Fin k → Fin N, cov (idx₁, idx₂) =
      ∑ σ : Finpartition (univ : Finset (Fin (k + k))),
        ∑ idx ∈ tupleFiber N σ, cov (splitLeft idx, splitRight idx) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (pairTupleEquiv N k).symm,
    ← biUnion_tupleFiber_eq_univ N, sum_biUnion fun _ _ _ _ hne ↦ disjoint_tupleFiber N hne]
  rfl

/-- Number of distinct vertices visited by a pair walk `idx ∈ tupleFiber N σ` equals `#σ.parts`. -/
theorem card_union_image_split_eq_card_parts {N k : ℕ}
    {σ : Finpartition (univ : Finset (Fin (k + k)))} {idx : Fin (k + k) → Fin N}
    (hidx : idx ∈ tupleFiber N σ) :
    (univ.image (splitLeft idx) ∪ univ.image (splitRight idx)).card = #σ.parts := by
  have hunion : univ.image (splitLeft idx) ∪ univ.image (splitRight idx) = univ.image idx := by
    ext x; simp only [mem_union, mem_image, mem_univ, true_and, splitLeft, splitRight]
    refine ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨_, hj⟩) (fun ⟨j, hj⟩ ↦ ⟨_, hj⟩), fun ⟨j, hj⟩ ↦ ?_⟩
    cases hs : finSumFinEquiv.symm j with
    | inl a => exact Or.inl ⟨a, by simpa [← hs, Equiv.apply_symm_apply] using hj⟩
    | inr b => exact Or.inr ⟨b, by simpa [← hs, Equiv.apply_symm_apply] using hj⟩
  have himg : univ.image idx = univ.image (embOfTupleFiber idx hidx) := by
    ext x; simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
        by rw [embOfTupleFiber_part, hj]⟩,
      fun ⟨U, hU⟩ ↦ ⟨U.1.min' (σ.nonempty_of_mem_parts U.2),
        by simpa [embOfTupleFiber_apply] using hU⟩⟩
  rw [hunion, himg, Finset.card_image_of_injective _ (embOfTupleFiber idx hidx).injective,
    card_univ, Fintype.card_coe]

/-- Bounds a covariance double sum via fiber-wise vertex-count bounds `U / N ^ #σ.parts`. -/
theorem sum_pair_tupleFiber_le {N k : ℕ} (hN : 0 < (N : ℝ))
    (cov : (Fin k → Fin N) × (Fin k → Fin N) → ℝ) (c U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ (σ : Finpartition (univ : Finset (Fin (k + k))))
        {idx : Fin (k + k) → Fin N}, idx ∈ tupleFiber N σ →
      c * cov (splitLeft idx, splitRight idx) ≤ U / (N : ℝ) ^ σ.parts.card) :
    c * ∑ idx₁ : Fin k → Fin N, ∑ idx₂ : Fin k → Fin N, cov (idx₁, idx₂) ≤
      (Fintype.card (Finpartition (univ : Finset (Fin (k + k)))) : ℝ) * U := by
  rw [sum_pair_tupleFiber cov, Finset.mul_sum]
  refine (sum_le_sum fun σ _ ↦ ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  rw [Finset.mul_sum]
  calc ∑ idx ∈ tupleFiber N σ, c * cov (splitLeft idx, splitRight idx)
      ≤ ∑ _idx ∈ tupleFiber N σ, U / (N : ℝ) ^ σ.parts.card :=
        sum_le_sum fun idx hidx ↦ hbound σ hidx
    _ = ((tupleFiber N σ).card : ℝ) * (U / (N : ℝ) ^ σ.parts.card) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ σ.parts.card * (U / (N : ℝ) ^ σ.parts.card) := by
        gcongr; rw [card_tupleFiber]; exact_mod_cast Nat.descFactorial_le_pow N σ.parts.card
    _ = U := mul_div_cancel₀ _ (by positivity)

/-! ### 3. Walk-edge multiplicities and centered Bernoulli product expectations -/

/-- Edge multiplicity of `e : UpperTriIndex N` in a closed walk `idx : Fin k → Fin N`. -/
def walkEdgeMult {N k : ℕ} (idx : Fin k → Fin N) (e : UpperTriIndex N) : ℕ :=
  (univ.filter fun j : Fin k ↦ upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e).card

/-- Edge multiplicity of `s : Sym2 σ.parts` in a partition `σ` of `Fin k`. -/
def partEdgeMult {k : ℕ} (σ : Finpartition (univ : Finset (Fin k)))
    (s : Sym2 σ.parts) : ℕ :=
  (univ.filter fun j : Fin k ↦
    s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
      ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩) = s).card

theorem partEdgeMult_def {k : ℕ} (σ : Finpartition (univ : Finset (Fin k)))
    (s : Sym2 σ.parts) :
    partEdgeMult σ s =
      (univ.filter fun j : Fin k ↦
        s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
          ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩) = s).card := by rfl

/-- Total edge multiplicity along a closed walk equals `k`. -/
theorem sum_walkEdgeMult {N k : ℕ} (idx : Fin k → Fin N) :
    ∑ e ∈ walkUpperEdges idx, walkEdgeMult idx e = k := by
  simp only [walkEdgeMult]
  rw [← card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    hne (h1.symm.trans h2), show (walkUpperEdges idx).biUnion (fun e ↦ univ.filter fun j : Fin k ↦
      upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e) = univ from by
    ext j; simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true, walkUpperEdges_def]
    exact ⟨_, mem_image_of_mem _ (mem_univ j), rfl⟩, card_univ, Fintype.card_fin]

/-- Total edge multiplicity along `walkSym2Finset σ` equals `k`. -/
theorem sum_partEdgeMult {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    ∑ s ∈ walkSym2Finset σ, partEdgeMult σ s = k := by
  simp only [partEdgeMult]
  rw [← card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    hne (h1.symm.trans h2), show (walkSym2Finset σ).biUnion (fun s ↦ univ.filter fun j : Fin k ↦
      s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
        ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩) = s) = univ from by
    ext j; simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true, walkSym2Finset_def]
    exact ⟨_, mem_image_of_mem _ (mem_univ j), rfl⟩, card_univ, Fintype.card_fin]

/-- Edge multiplicity transfers along `liftUpperOfEmb (embOfTupleFiber idx hidx)`. -/
theorem walkEdgeMult_liftUpperOfEmb {N k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} {idx : Fin k → Fin N}
    (hidx : idx ∈ tupleFiber N σ) (s : Sym2 σ.parts) :
    walkEdgeMult idx (liftUpperOfEmb (embOfTupleFiber idx hidx) s) = partEdgeMult σ s := by
  simp only [walkEdgeMult, partEdgeMult]; congr 1; refine Finset.filter_congr fun j _ ↦ ?_
  have hstep : upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) =
      liftUpperOfEmb (embOfTupleFiber idx hidx)
        s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
          ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩) := by
    rw [liftUpperOfEmb_def]; dsimp only [Sym2.lift_mk]
    rw [embOfTupleFiber_part, embOfTupleFiber_part]
  rw [hstep, (liftUpperOfEmb_injective (embOfTupleFiber idx hidx)).eq_iff]

/-- Edges outside `walkUpperEdges idx` have zero multiplicity. -/
theorem walkEdgeMult_eq_zero_of_notMem {N k : ℕ} {idx : Fin k → Fin N}
    {e : UpperTriIndex N} (he : e ∉ walkUpperEdges idx) : walkEdgeMult idx e = 0 := by
  rw [walkEdgeMult, card_eq_zero, filter_eq_empty_iff]
  intro j _ h; rw [walkUpperEdges_def] at he; exact he (h ▸ mem_image_of_mem _ (mem_univ j))

/-- Every edge in `walkUpperEdges idx` has multiplicity at least `1`. -/
theorem one_le_walkEdgeMult_of_mem {N k : ℕ} {idx : Fin k → Fin N}
    {e : UpperTriIndex N} (he : e ∈ walkUpperEdges idx) : 1 ≤ walkEdgeMult idx e := by
  rw [walkUpperEdges_def] at he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
  exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩

private lemma walkProd_eq_prod_pow_of_subset {Ω : Type*} {N k : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ω, (A ω).IsSymm) {idx : Fin k → Fin N}
    {S : Finset (UpperTriIndex N)} (hS : walkUpperEdges idx ⊆ S) (ω : Ω) :
    walkProd A idx ω = ∏ e ∈ S, (A ω e.1.1 e.1.2) ^ walkEdgeMult idx e := by
  have hstep (j : Fin k) : A ω (idx j) (idx (cyclicShiftPerm k j)) =
      A ω (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.1
        (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.2 := by
    rw [upperTriOfPair_def]; split_ifs; exacts [rfl, (hA ω).apply _ _]
  rw [walkProd_def]; simp_rw [hstep]
  have hfib := (Finset.prod_fiberwise_of_maps_to (s := univ) (t := walkUpperEdges idx)
    (g := fun j : Fin k ↦ upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)))
    (fun j _ ↦ by rw [walkUpperEdges_def]; exact mem_image_of_mem _ (mem_univ j))
    (fun j ↦ A ω (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.1
      (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.2)).symm
  have hprod_walk : ∏ e ∈ walkUpperEdges idx,
        ∏ j ∈ univ with upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e,
          A ω (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.1
            (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.2 =
      ∏ e ∈ walkUpperEdges idx, (A ω e.1.1 e.1.2) ^ walkEdgeMult idx e :=
    prod_congr rfl fun e _ ↦ by
      rw [prod_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2], prod_const, walkEdgeMult]
  rw [hfib, hprod_walk]
  exact prod_subset hS fun e _ he ↦ by rw [walkEdgeMult_eq_zero_of_notMem he, pow_zero]

private lemma integral_prod_pow_upperTriFinset_centered {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (S : Finset (UpperTriIndex N))
    (c : UpperTriIndex N → ℕ) :
    ∫ ω, (∏ e ∈ S, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ c e) ∂P =
      ∏ e ∈ S, ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ c e ∂P := by
  have hmE := (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.2.1
  have hind : iIndepFun
      (fun (e : S) ω ↦ (M ω e.1.1.1 e.1.1.2 - p e.1.1.1 e.1.1.2) ^ c e.1) P :=
    ((isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.2.2.1.comp
      (fun e (t : ℝ) ↦ (t - p e.1.1 e.1.2) ^ c e)
      (fun e ↦ (measurable_id.sub_const _).pow_const _)).precomp Subtype.val_injective
  have hm : ∀ e : S, AEStronglyMeasurable
      (fun ω ↦ (M ω e.1.1.1 e.1.1.2 - p e.1.1.1 e.1.1.2) ^ c e.1) P := fun e ↦
    (((hmE e.1.1.1 e.1.1.2).sub_const _).pow_const _).aestronglyMeasurable
  simp_rw [show ∀ ω, (∏ e ∈ S, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ c e) =
      ∏ e : S, (M ω e.1.1.1 e.1.1.2 - p e.1.1.1 e.1.1.2) ^ c e.1 from
    fun ω ↦ (Finset.prod_coe_sort S fun e : UpperTriIndex N ↦
      (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ c e).symm]
  rw [hind.integral_fun_prod_eq_prod_integral hm,
    ← Finset.prod_coe_sort S fun e : UpperTriIndex N ↦
      ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ c e ∂P]

/-- First centered Bernoulli moment vanishes. -/
theorem integral_centered_entry_pow_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (e : UpperTriIndex N) :
    ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ 1 ∂P = 0 := by
  have hprob := isProb_of_symmBernoulli hM; simp only [pow_one]
  rw [integral_sub (hM.integrable_entry _ _) (integrable_const _), hM.integral_entry,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

/-- Second centered Bernoulli moment equals `p * (1 - p)`. -/
theorem integral_centered_entry_pow_two {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (e : UpperTriIndex N) :
    ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ 2 ∂P = p e.1.1 e.1.2 * (1 - p e.1.1 e.1.2) := by
  have hprob := isProb_of_symmBernoulli hM
  have hsq : (fun ω ↦ (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ 2) =
      fun ω ↦ (1 - 2 * p e.1.1 e.1.2) * M ω e.1.1 e.1.2 + (p e.1.1 e.1.2) ^ 2 :=
    funext fun ω ↦ by rw [sub_sq, hM.entry_sq ω e.1.1 e.1.2]; ring
  rw [hsq, integral_add ((hM.integrable_entry _ _).const_mul _) (integrable_const _),
    integral_const_mul, hM.integral_entry, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Centered Bernoulli entries have absolute value at most `1`. -/
theorem abs_centered_entry_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (ω : Ω) (i j : Fin N) : |M ω i j - p i j| ≤ 1 := by
  have hp := (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.1 i j
  rcases ((isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.1 ω).2 i j with h0 | h1
  · rw [h0, zero_sub, abs_neg, abs_of_nonneg hp.2.1]; exact hp.2.2
  · rw [h1, abs_of_nonneg (sub_nonneg.mpr hp.2.2)]; linarith [hp.2.1]

private lemma isSymm_centered {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (ω : Ω) : (M ω - Matrix.of p).IsSymm := by
  have hp := (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.1
  ext i j; simp [(hM.isSymm ω).apply i j, (hp j i).1]

/-- Bound `|E[(M_{ij} - p_{ij})^m]| ≤ p_{ij}` for `m ≥ 1`. -/
theorem abs_integral_centered_entry_pow_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (e : UpperTriIndex N) {m : ℕ} (hm : 1 ≤ m) :
    |∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ m ∂P| ≤ p e.1.1 e.1.2 := by
  have hprob := isProb_of_symmBernoulli hM
  have hp := (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.1 e.1.1 e.1.2
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [integral_centered_entry_pow_one hM e, abs_zero]; exact hp.2.1
  · have hmE := (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.2.1 e.1.1 e.1.2
    have hX_abs (ω : Ω) := abs_centered_entry_le_one hM ω e.1.1 e.1.2
    have hintm : Integrable (fun ω ↦ |M ω e.1.1 e.1.2 - p e.1.1 e.1.2| ^ m) P :=
      Integrable.of_bound (((hmE.sub_const _).norm.pow_const m).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
          exact pow_le_one₀ (abs_nonneg _) (hX_abs ω))
    have hint2 : Integrable (fun ω ↦ (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ 2) P :=
      Integrable.of_bound (((hmE.sub_const _).pow_const 2).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hX_abs ω))
    calc |∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ m ∂P|
        ≤ ∫ ω, |(M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ m| ∂P := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ = ∫ ω, |M ω e.1.1 e.1.2 - p e.1.1 e.1.2| ^ m ∂P := by simp_rw [abs_pow]
      _ ≤ ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ 2 ∂P :=
          integral_mono hintm hint2 fun ω ↦ by
            rw [← sq_abs (M ω e.1.1 e.1.2 - p e.1.1 e.1.2)]
            exact pow_le_pow_of_le_one (abs_nonneg _) (hX_abs ω) hm2
      _ = p e.1.1 e.1.2 * (1 - p e.1.1 e.1.2) := integral_centered_entry_pow_two hM e
      _ ≤ p e.1.1 e.1.2 := mul_le_of_le_one_right hp.2.1 (by linarith [hp.2.1])

/-- Factorizes `E[walkProd (M - p) idx]` over `walkUpperEdges idx`. -/
theorem integral_walkProd_centered_eq_prod {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (idx : Fin k → Fin N) :
    ∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx ω ∂P =
      ∏ e ∈ walkUpperEdges idx,
        ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ walkEdgeMult idx e ∂P := by
  have hfun : (fun ω ↦ walkProd (fun ω' ↦ M ω' - Matrix.of p) idx ω) =
      fun ω ↦ ∏ e ∈ walkUpperEdges idx,
        (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ walkEdgeMult idx e :=
    funext fun ω ↦ by
      simpa using walkProd_eq_prod_pow_of_subset (isSymm_centered hM) (Subset.refl _) ω
  rw [hfun, integral_prod_pow_upperTriFinset_centered hM]

/-- A centered walk expectation vanishes if some edge has multiplicity `1`. -/
theorem integral_walkProd_centered_eq_zero_of_exists_mult_one
    {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) {idx : Fin k → Fin N}
    (h1 : ∃ e ∈ walkUpperEdges idx, walkEdgeMult idx e = 1) :
    ∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx ω ∂P = 0 := by
  obtain ⟨e₀, he₀, hm1⟩ := h1
  rw [integral_walkProd_centered_eq_prod hM]
  exact Finset.prod_eq_zero he₀ (by rw [hm1]; exact integral_centered_entry_pow_one hM e₀)

/-- Bound on `|E[walkProd (M - p) idx]|` by the product of edge probabilities. -/
theorem abs_integral_walkProd_centered_le
    {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (idx : Fin k → Fin N) :
    |∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx ω ∂P| ≤
      ∏ e ∈ walkUpperEdges idx, p e.1.1 e.1.2 := by
  rw [integral_walkProd_centered_eq_prod hM, abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun e he ↦ abs_integral_centered_entry_pow_le hM e (one_le_walkEdgeMult_of_mem he)

/-- Factorizes `E[walkProd (M - p) idx₁ * walkProd (M - p) idx₂]` over union of edges. -/
theorem integral_walkProd_centered_mul_eq
    {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (idx₁ idx₂ : Fin k → Fin N) :
    ∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₁ ω *
        walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₂ ω ∂P =
      ∏ e ∈ walkUpperEdges idx₁ ∪ walkUpperEdges idx₂,
        ∫ ω, (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^
          (walkEdgeMult idx₁ e + walkEdgeMult idx₂ e) ∂P := by
  have hfun : (fun ω ↦ walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₁ ω *
        walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₂ ω) =
      fun ω ↦ ∏ e ∈ walkUpperEdges idx₁ ∪ walkUpperEdges idx₂,
        (M ω e.1.1 e.1.2 - p e.1.1 e.1.2) ^ (walkEdgeMult idx₁ e + walkEdgeMult idx₂ e) := by
    ext ω
    rw [walkProd_eq_prod_pow_of_subset (isSymm_centered hM) subset_union_left ω,
      walkProd_eq_prod_pow_of_subset (isSymm_centered hM) subset_union_right ω,
      ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ by simp [pow_add]
  rw [hfun, integral_prod_pow_upperTriFinset_centered hM]

/-- Centered walk expectations factor when `walkUpperEdges idx₁` and `walkUpperEdges idx₂`
are disjoint. -/
theorem cov_centered_disjoint_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) {idx₁ idx₂ : Fin k → Fin N}
    (hdisj : Disjoint (walkUpperEdges idx₁) (walkUpperEdges idx₂)) :
    ∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₁ ω *
        walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₂ ω ∂P =
      (∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₁ ω ∂P) *
        (∫ ω, walkProd (fun ω' ↦ M ω' - Matrix.of p) idx₂ ω ∂P) := by
  rw [integral_walkProd_centered_mul_eq hM, integral_walkProd_centered_eq_prod hM,
    integral_walkProd_centered_eq_prod hM, Finset.prod_union hdisj]
  congr 1
  · exact prod_congr rfl fun e he ↦ by
      rw [walkEdgeMult_eq_zero_of_notMem (Finset.disjoint_left.mp hdisj he), add_zero]
  · exact prod_congr rfl fun e he ↦ by
      rw [walkEdgeMult_eq_zero_of_notMem (Finset.disjoint_right.mp hdisj he), zero_add]

/-- Identification `walkSym2Finset (gammaPi π) = (partitionGraph π).edgeFinset` for special
symmetric partitions. -/
theorem walkSym2Finset_gammaPi_eq {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hss : π ∈ specialSymmetricFinset k) :
    walkSym2Finset (gammaPi π) = (partitionGraph π).edgeFinset := by
  rw [walkSym2Finset_eq_edgeFinset_of_isLooplessWalk (isLooplessWalk_gammaPi hss)]
  ext e; simp only [SimpleGraph.mem_edgeFinset, partitionGraph_def]

/-- Identifies the product of kernel weights over `walkUpperEdges idx` with the summand of
`empiricalPartitionSum`. -/
theorem prod_walkUpperEdges_eq_empirical_summand {N m : ℕ}
    {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {w : ℕ → ℕ → ℝ} (hw : ∀ i : Fin N, 0 ≤ w N i)
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hss : π ∈ specialSymmetricFinset (2 * m))
    {idx : Fin (2 * m) → Fin N} (hidx : idx ∈ tupleFiber N (gammaPi π)) :
    ∏ e ∈ walkUpperEdges idx, f (w N e.1.1.val) (w N e.1.2.val) =
      ∏ e ∈ (partitionGraph π).edgeFinset,
        Sym2.lift ⟨fun U W ↦
          (f (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))
            (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2)))) +
           f (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2))))
            (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))) / 2,
          fun _ _ ↦ by ring⟩ e := by
  rw [walkUpperEdges_eq_image_liftUpperOfEmb hidx, walkSym2Finset_gammaPi_eq hss,
    Finset.prod_image fun a _ b _ h ↦ liftUpperOfEmb_injective _ h]
  refine prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ U W =>
    rw [liftUpperOfEmb_def]; dsimp only [Sym2.lift_mk]
    have hsym : f (w N (upperTriOfPair (embOfTupleFiber idx hidx U)
          (embOfTupleFiber idx hidx W)).1.1.val)
          (w N (upperTriOfPair (embOfTupleFiber idx hidx U)
            (embOfTupleFiber idx hidx W)).1.2.val) =
        f (w N (embOfTupleFiber idx hidx U).val) (w N (embOfTupleFiber idx hidx W).val) := by
      rw [upperTriOfPair_def]; split_ifs; exacts [rfl, hf.symm (hw _) (hw _)]
    rw [hsym, embOfTupleFiber_apply, embOfTupleFiber_apply, hf.symm (hw _) (hw _)]; ring

end Papers.arxiv_2312_02805

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.SpectralProcess

import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Karhunen–Loève Trace Identity, Ky Fan Bessel Inequality, and Optimality A

This module proves the continuous Karhunen–Loève spectral trace identity and finite-dimensional
subspace approximation optimality (Optimality A) from `arXiv:2311.03201v1` (Sections 2 and 4):

1. **Ky Fan / Bessel eigenvalue sum bound (`kyFan_bessel_sum_le`)**: for any bounded nonnegative
   family $(\nu_i)_{i \in \iota}$ with decreasing rearrangement $(\lambda_r)_{r \ge 0}$ and weights
   $0 \le w_i \le 1$ summing to at most $k$, $\sum_i \nu_i w_i \le \sum_{r < k} \lambda_r$.
2. **Trace identity and summability (`kl_trace_identity`, `summable_klEigenvalue`,
   `tendsto_klEigenvalue_atTop`)**: $\sum_{r=0}^\infty \lambda_r = \int_D K(s, s)\,ds < \infty$
   (Equation (3) of `arXiv:2311.03201v1`) and $\lambda_r \to 0$.
3. **Optimality A (`kl_optimality_A_lower_bound`, `kl_optimality_A_attained`)**: every
   $k$-dimensional subspace $W_k \le H$ satisfies
   $\int_D E(Y(s) - \Pi[Y(s) \mid W_k])^2\,ds \ge \sum_{i = k}^\infty \lambda_i$, and whenever
   $k \le \dim H$ (including $\dim H = \infty$) this lower bound is attained (Equation (4) and
   Optimality A of `arXiv:2311.03201v1`).

## Main declarations

* `CenteredSpatialProcess.kyFan_bessel_sum_le`: Ky Fan / Bessel spectral weight bound.
* `CenteredSpatialProcess.klEigenvalue_eq_decreasingRearrangement`: identification of
  `klEigenvalue` with the decreasing rearrangement of an eigenbasis of `kernelIntegralOp`.
* `CenteredSpatialProcess.kl_trace_identity`: trace identity
  $\sum_{r=0}^\infty \lambda_r = \int_D K(s, s)\,ds$.
* `CenteredSpatialProcess.integral_projection_error_eq_sub`: decomposition of integrated projection
  error along an orthonormal basis of $W$.
* `CenteredSpatialProcess.kl_optimality_A_lower_bound` and
  `CenteredSpatialProcess.kl_optimality_A_attained`: Optimality A lower bound and attainment.

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 2, Equations (`\label{eqn:sum-eigens}`, `\label{KL-optim}`):
  `kl_trace_identity`, `kl_optimality_A_lower_bound`, `kl_optimality_A_attained`.
* Section 4, Optimality A: `kl_optimality_A_lower_bound`, `kl_optimality_A_attained`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

private lemma tsum_subtype_eq_of_support_subset {ι : Type*} (f : ι → ℝ) (S : Set ι)
    (hsupp : Function.support f ⊆ S) : ∑' x : S, f x.1 = ∑' x : ι, f x := by
  rw [tsum_subtype S f, Set.indicator_eq_self.mpr hsupp]

private lemma tsum_comm_of_summable_prod {α β : Type*} {f : α → β → ℝ}
    (hf : Summable (fun p : α × β ↦ f p.1 p.2)) :
    ∑' a : α, ∑' b : β, f a b = ∑' b : β, ∑' a : α, f a b :=
  hf.tsum_comm.symm

private lemma card_fin_le (m : ℕ) (t : Fin m) :
    (Finset.univ.filter fun u : Fin m ↦ u ≤ t).card = t.1 + 1 := by
  rw [← Finset.card_range (t.1 + 1)]
  refine Finset.card_bij (fun (u : Fin m) _ ↦ u.1)
    (fun u hu ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, by have := t.isLt; have := Finset.mem_range.mp hr; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hr))⟩, rfl⟩)

private lemma hilbertBasis_tsum_inner_sq {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (x : E) :
    Summable (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) ∧ ∑' i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have hsumm := b.summable_inner_mul_inner x x
  have htsum := b.tsum_inner_mul_inner x x
  have heq : (fun i : ι ↦ ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) = fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2 := by
    ext i
    rw [real_inner_comm x (b i), sq]
  rw [heq] at hsumm htsum
  rw [real_inner_self_eq_norm_sq] at htsum
  exact ⟨hsumm, htsum⟩

private lemma orthonormalBasis_sum_inner_sq {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have h := hilbertBasis_tsum_inner_sq b.toHilbertBasis x
  simpa using h.2

private lemma exists_finrank_subspace_sup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (W₀ : Submodule ℝ E)
    [FiniteDimensional ℝ W₀] (hW₀ : Module.finrank ℝ W₀ ≤ k)
    (hdim : ¬ FiniteDimensional ℝ E ∨ k ≤ Module.finrank ℝ E) :
    ∃ (W : Submodule ℝ E) (_ : FiniteDimensional ℝ W), W₀ ≤ W ∧ Module.finrank ℝ W = k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hW₀
  induction m generalizing k with
  | zero =>
    exact ⟨W₀, inferInstance, le_rfl, by omega⟩
  | succ m ih =>
    have hdim1 : ¬ FiniteDimensional ℝ E ∨ k - 1 ≤ Module.finrank ℝ E :=
      hdim.imp id (fun h ↦ by omega)
    obtain ⟨W, hfinW, hW₀W, hrankW⟩ := ih (by omega) hdim1 (by omega)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      rcases hdim with hnotfin | hle
      · apply hnotfin
        have htop_fin : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ hfinW
        exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℝ) (M := E))
      · have hrank_top : Module.finrank ℝ W = Module.finrank ℝ E := by
          rw [htop]
          exact finrank_top ℝ E
        omega
    have hex_v : ∃ v : E, v ∉ W := by
      by_contra hall
      push Not at hall
      apply hW_ne_top
      exact eq_top_iff.mpr fun v _ ↦ hall v
    obtain ⟨v, hv⟩ := hex_v
    let L : Submodule ℝ E := Submodule.span ℝ {v}
    have hdisj : Disjoint W L := by
      rw [Submodule.disjoint_span_singleton]
      exact fun hvW ↦ (hv hvW).elim
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
    have hrankL : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
    have hfinL : FiniteDimensional ℝ L :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
    let W' : Submodule ℝ E := W ⊔ L
    have hfinW' : FiniteDimensional ℝ W' := Submodule.finiteDimensional_sup W L
    have hrankW' : Module.finrank ℝ W' = k := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W L
      rw [hdisj.eq_bot, finrank_bot, add_zero, hrankW, hrankL] at hsup
      dsimp only [W']
      omega
    exact ⟨W', hfinW', hW₀W.trans le_sup_left, hrankW'⟩

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

/-- Ky Fan / Bessel finite-sum bound for any bounded nonnegative family `nu : ι → ℝ` whose
decreasing rearrangement is `lam`: if `0 ≤ w i ≤ 1` and `∑' i, w i ≤ k`, then
`∑' i, nu i * w i ≤ ∑ r ∈ Finset.range k, lam r`. -/
theorem kyFan_bessel_sum_le {ι : Type*} (nu : ι → ℝ) (hnu_nn : ∀ i, 0 ≤ nu i)
    (hbdd : BddAbove (Set.range nu)) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_le_one : ∀ i, w i ≤ 1) (hw_sum : Summable w) (k : ℕ) (hw_tot : ∑' i, w i ≤ k) :
    ∑' i, nu i * w i ≤ ∑ r ∈ Finset.range k, TauCeti.decreasingRearrangement nu r := by
  classical
  set a : ℝ := TauCeti.decreasingRearrangement nu k
  have ha_nn : 0 ≤ a := TauCeti.decreasingRearrangement_nonneg k
  have hfin : {i | a < nu i}.Finite := TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k
  set S : Finset ι := hfin.toFinset
  have hS_card : S.card ≤ k :=
    TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦
      hfin.mem_toFinset.mp hi
  have ⟨M, hM⟩ := hbdd
  have hM' : ∀ i : ι, nu i ≤ max M 0 := fun i ↦ (hM ⟨i, rfl⟩).trans (le_max_left _ _)
  have hnu_w_sum : Summable (fun i ↦ nu i * w i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hnu_nn i) (hw_nn i))
      (fun i ↦ mul_le_mul_of_nonneg_right (hM' i) (hw_nn i))
      (hw_sum.mul_left (max M 0))
  have ha_w_sum : Summable (fun i ↦ a * w i) := hw_sum.mul_left a
  have hsplit_nu : ∑' i, nu i * w i =
      (∑ i ∈ S, nu i * w i) + ∑' i : {i // i ∉ S}, nu i * w i :=
    (Summable.sum_add_tsum_subtype_compl hnu_w_sum S).symm
  have hsplit_a : ∑' i, a * w i =
      (∑ i ∈ S, a * w i) + ∑' i : {i // i ∉ S}, a * w i :=
    (Summable.sum_add_tsum_subtype_compl ha_w_sum S).symm
  have hcompl_le : ∑' i : {i // i ∉ S}, nu i * w i ≤ ∑' i : {i // i ∉ S}, a * w i := by
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (hnu_w_sum.subtype _) (ha_w_sum.subtype _)
    have hle_a : nu i.1 ≤ a := by
      by_contra hgt
      push Not at hgt
      exact i.2 (hfin.mem_toFinset.mpr hgt)
    exact mul_le_mul_of_nonneg_right hle_a (hw_nn i.1)
  have htot_a : ∑' i, a * w i ≤ a * (k : ℝ) := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hw_tot ha_nn
  have hS_bound : ∑ i ∈ S, (nu i - a) * w i ≤ ∑ i ∈ S, (nu i - a) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hgt : a < nu i := hfin.mem_toFinset.mp hi
    exact mul_le_of_le_one_right (sub_nonneg.mpr hgt.le) (hw_le_one i)
  have hstep1 : ∑' i, nu i * w i ≤ (∑ i ∈ S, nu i) + ((k : ℝ) - S.card) * a := by
    have hsub_eq : (∑ i ∈ S, nu i * w i) - ∑ i ∈ S, a * w i = ∑ i ∈ S, (nu i - a) * w i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_sub : ∑ i ∈ S, (nu i - a) = (∑ i ∈ S, nu i) - (S.card : ℝ) * a := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hS_le_range : ∑ i ∈ S, nu i ≤
      ∑ r ∈ Finset.range S.card, TauCeti.decreasingRearrangement nu r := by
    let e : S ≃ Fin S.card := Finset.equivFin S
    let f : Fin S.card → ℝ := fun t ↦ nu (e.symm t).1
    let σ := Tuple.sortDesc f
    have hsum_S : ∑ i ∈ S, nu i = ∑ t : Fin S.card, f (σ t) := by
      have h1 : ∑ i ∈ S, nu i = ∑ x : S, nu x.1 := (Finset.sum_coe_sort S nu).symm
      rw [h1, ← e.symm.sum_comp, ← Equiv.sum_comp σ]
    rw [hsum_S, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    let T : Finset ι := (Finset.univ.filter fun u : Fin S.card ↦ u ≤ t).image
      (fun u ↦ (e.symm (σ u)).1)
    have hcard_T : T.card = t.1 + 1 := by
      have hinj : Set.InjOn (fun u : Fin S.card ↦ (e.symm (σ u)).1)
          (Finset.univ.filter fun u : Fin S.card ↦ u ≤ t) := fun u₁ _ u₂ _ h ↦
        σ.injective (e.symm.injective (Subtype.ext h))
      rw [Finset.card_image_of_injOn hinj, card_fin_le]
    refine TauCeti.le_decreasingRearrangement hbdd hcard_T fun i hi ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact (Tuple.antitone_sortDesc f) (Finset.mem_filter.mp hu).2
  have htail_a : ((k : ℝ) - S.card) * a ≤
      ∑ r ∈ Finset.Ico S.card k, TauCeti.decreasingRearrangement nu r := by
    have hsum_const : ∑ _r ∈ Finset.Ico S.card k, a = ((k : ℝ) - S.card) * a := by
      simp [Nat.cast_sub hS_card, sub_mul]
    rw [← hsum_const]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_lt : r ≤ k := (Finset.mem_Ico.mp hr).2.le
    exact TauCeti.antitone_decreasingRearrangement hr_lt
  have hrange_split : ∑ r ∈ Finset.range k, TauCeti.decreasingRearrangement nu r =
      (∑ r ∈ Finset.range S.card, TauCeti.decreasingRearrangement nu r) +
        ∑ r ∈ Finset.Ico S.card k, TauCeti.decreasingRearrangement nu r := by
    rw [← Finset.sum_range_add_sum_Ico _ hS_card]
  linarith

/-- Any eigenvector Hilbert basis `(s, e, nu)` of `proc.kernelIntegralOp` realizes
`proc.klEigenvalue r = TauCeti.decreasingRearrangement nu r`. -/
theorem klEigenvalue_eq_decreasingRearrangement {s : Type*}
    (e : HilbertBasis s ℝ (Lp ℝ 2 proc.domainMeasure))
    (nu : s → ℝ) (hTe : ∀ i, proc.kernelIntegralOp (e i) = nu i • e i)
    (hnu_nn : ∀ i, 0 ≤ nu i) (r : ℕ) :
    proc.klEigenvalue r = TauCeti.decreasingRearrangement nu r := by
  have horth : Pairwise fun i j ↦
      ⟪proc.kernelIntegralOp (e i), proc.kernelIntegralOp (e j)⟫_ℝ = 0 :=
    fun i j hij ↦ by
      dsimp only
      rw [hTe i, hTe j, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hij,
        mul_zero, mul_zero]
  have hnorm : ∀ i, ‖proc.kernelIntegralOp (e i)‖ = nu i := fun i ↦ by
    rw [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, abs_of_nonneg (hnu_nn i)]
  rw [proc.klEigenvalue_def, e.singularValue_eq_decreasingRearrangement horth r]
  simp_rw [hnorm]

private lemma hilbertBasis_lintegral_tsum_eq {J : Type*}
    (b : HilbertBasis J ℝ proc.processHilbertSpace) :
    ∃ (J₀ : Set J), Countable J₀ ∧
      Function.support (fun j : J ↦ ‖proc.analysisOp (b j)‖ ^ 2) ⊆ J₀ ∧
      (∀ u : proc.domain,
        HasSum (fun j : J₀ ↦ ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2)
          (proc.covKernel (u, u))) ∧
      (∑' j : J₀, ∫⁻ u : proc.domain,
        ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ ∂proc.domainMeasure < ⊤) := by
  have hpt (u : proc.domain) :
      Summable (fun j : J ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2) ∧
        ∑' j : J, ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2 = proc.covKernel (u, u) := by
    let yu : proc.processHilbertSpace := ⟨proc.field u, proc.field_mem_processHilbertSpace u⟩
    obtain ⟨hsumm, hp⟩ := hilbertBasis_tsum_inner_sq b yu
    have heq : (fun j : J ↦ ⟪b j, yu⟫_ℝ ^ 2) =
        fun j : J ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
      ext j
      rw [real_inner_comm]
      rfl
    rw [heq] at hp hsumm
    refine ⟨hsumm, hp.trans ?_⟩
    rw [← real_inner_self_eq_norm_sq]
    exact proc.inner_field_eq u u
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq proc.domain
  let J₀ : Set J := ⋃ m : ℕ, {j : J | ⟪proc.field (q m), (b j : Lp ℝ 2 P)⟫_ℝ ≠ 0}
  have hJ₀_count : J₀.Countable := by
    refine Set.countable_iUnion fun m ↦ ?_
    have hsupp : {j : J | ⟪proc.field (q m), (b j : Lp ℝ 2 P)⟫_ℝ ≠ 0} =
        Function.support (fun j : J ↦ ⟪proc.field (q m), (b j : Lp ℝ 2 P)⟫_ℝ ^ 2) := by
      ext j
      simp [Function.mem_support]
    rw [hsupp]
    exact (hpt (q m)).1.countable_support
  have : Countable J₀ := hJ₀_count.to_subtype
  have hj_zero_of_not_mem {j : J} (hj : j ∉ J₀) (u : proc.domain) :
      ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ = 0 := by
    have hcont : Continuous (fun s : proc.domain ↦ ⟪proc.field s, (b j : Lp ℝ 2 P)⟫_ℝ) :=
      proc.continuous_field_subtype.inner continuous_const
    have hfun : (fun s : proc.domain ↦ ⟪proc.field s, (b j : Lp ℝ 2 P)⟫_ℝ) = fun _ ↦ 0 := by
      refine hq.equalizer hcont continuous_const (funext fun m ↦ ?_)
      by_contra hne
      exact hj (Set.mem_iUnion.mpr ⟨m, hne⟩)
    exact congrFun hfun u
  have hsupp_norm : Function.support (fun j : J ↦ ‖proc.analysisOp (b j)‖ ^ 2) ⊆ J₀ := by
    intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    by_contra hnot
    apply hj
    rw [proc.norm_sq_analysisOp]
    have hzero : (fun u : proc.domain ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2) = fun _ ↦ 0 := by
      ext u
      simp [hj_zero_of_not_mem hnot u]
    rw [hzero, integral_zero]
  have hdiag_int : Integrable (fun u : proc.domain ↦ proc.covKernel (u, u))
      proc.domainMeasure :=
    (⟨fun u : proc.domain ↦ proc.covKernel (u, u),
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm_int (j : J) :
      Integrable (fun u : proc.domain ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2)
        proc.domainMeasure :=
    (⟨fun u : proc.domain ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2,
      (proc.continuous_field_subtype.inner continuous_const).pow 2⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt_J₀ (u : proc.domain) :
      HasSum (fun j : J₀ ↦ ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2)
        (proc.covKernel (u, u)) := by
    have hsumm_J₀ : Summable (fun j : J₀ ↦ ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2) :=
      (hpt u).1.subtype (· ∈ J₀)
    have htsum_J₀ : ∑' j : J₀, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 =
        proc.covKernel (u, u) := by
      rw [← (hpt u).2]
      refine tsum_subtype_eq_of_support_subset
        (fun j : J ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2) J₀ fun j hj ↦ ?_
      simp only [Function.mem_support, ne_eq] at hj
      by_contra hnot
      exact hj (by simp [hj_zero_of_not_mem hnot u])
    simpa [htsum_J₀] using hsumm_J₀.hasSum
  have hlint_eq : ∑' j : J₀,
      ∫⁻ u : proc.domain, ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ ∂proc.domainMeasure =
      ∫⁻ u : proc.domain, ‖proc.covKernel (u, u)‖ₑ ∂proc.domainMeasure := by
    rw [← MeasureTheory.lintegral_tsum
      (fun j : J₀ ↦ (hterm_int j.1).aemeasurable.eNorm)]
    refine lintegral_congr fun u ↦ ?_
    have hnn : ∀ j : J₀, 0 ≤ ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 := fun _ ↦ sq_nonneg _
    have hsum_enorm :
        (∑' j : J₀, ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ) =
          ∑' j : J₀, ENNReal.ofReal (⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2) :=
      tsum_congr fun j ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [hsum_enorm, ← ENNReal.ofReal_tsum_of_nonneg hnn (hpt_J₀ u).summable, (hpt_J₀ u).tsum_eq,
      Real.eNorm_eq_ofReal (proc.diag_pos u).le]
  have hlint_lt_top : ∑' j : J₀,
      ∫⁻ u : proc.domain, ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ ∂proc.domainMeasure < ⊤ := by
    rw [hlint_eq]
    exact hdiag_int.2
  exact ⟨J₀, inferInstance, hsupp_norm, hpt_J₀, hlint_lt_top⟩

private lemma hilbertBasis_tsum_norm_sq_analysisOp {J : Type*}
    (b : HilbertBasis J ℝ proc.processHilbertSpace) :
    Summable (fun j : J ↦ ‖proc.analysisOp (b j)‖ ^ 2) ∧
      ∑' j : J, ‖proc.analysisOp (b j)‖ ^ 2 =
        ∫ u : proc.domain, proc.covKernel (u, u) ∂proc.domainMeasure := by
  obtain ⟨J₀, _, hsupp_norm, hpt_J₀, hlint_lt_top⟩ := proc.hilbertBasis_lintegral_tsum_eq b
  have hterm_int (j : J) :
      Integrable (fun u : proc.domain ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2)
        proc.domainMeasure :=
    (⟨fun u : proc.domain ↦ ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2,
      (proc.continuous_field_subtype.inner continuous_const).pow 2⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlint_coe (j : J₀) :
      ∫⁻ u : proc.domain, ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ ∂proc.domainMeasure =
        ENNReal.ofReal (∫ u : proc.domain, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2
          ∂proc.domainMeasure) := by
    have hnonneg : 0 ≤ᶠ[ae proc.domainMeasure]
        fun u : proc.domain ↦ ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 :=
      Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    have h1 : ∫⁻ u : proc.domain, ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ
        ∂proc.domainMeasure =
        ∫⁻ u : proc.domain, ENNReal.ofReal (⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2)
          ∂proc.domainMeasure :=
      lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hterm_int j.1) hnonneg]
  simp_rw [hlint_coe] at hlint_lt_top
  have hsumm_J₀_int : Summable fun j : J₀ ↦
      ∫ u : proc.domain, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure := by
    refine summable_of_sum_le (c := (∑' j : J₀, ENNReal.ofReal
        (∫ u : proc.domain, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure)).toReal)
      (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun F ↦ ?_
    have hF_le : (∑ j ∈ F, ENNReal.ofReal
        (∫ u : proc.domain, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure)) ≤
        ∑' j : J₀, ENNReal.ofReal
          (∫ u : proc.domain, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure) :=
      sum_le_tsum F
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hF_le
    exact (ENNReal.ofReal_le_iff_le_toReal hlint_lt_top.ne).mp hF_le
  have htsum_J₀_int :
      ∑' j : J₀, ∫ u : proc.domain, ⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2
        ∂proc.domainMeasure =
      ∫ u : proc.domain, proc.covKernel (u, u) ∂proc.domainMeasure := by
    have hne_top : (∑' j : J₀, ∫⁻ u : proc.domain,
        ‖⟪proc.field u, (b j.1 : Lp ℝ 2 P)⟫_ℝ ^ 2‖ₑ ∂proc.domainMeasure) ≠ ⊤ := by
      simp_rw [hlint_coe]
      exact hlint_lt_top.ne
    rw [← MeasureTheory.integral_tsum
      (fun j : J₀ ↦ (hterm_int j.1).aestronglyMeasurable) hne_top]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    exact (hpt_J₀ u).tsum_eq
  have hnorm_j (j : J) :
      ∫ u : proc.domain, ⟪proc.field u, (b j : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure =
        ‖proc.analysisOp (b j)‖ ^ 2 :=
    (proc.norm_sq_analysisOp (b j)).symm
  simp_rw [hnorm_j] at hsumm_J₀_int htsum_J₀_int
  have hsumm_all : Summable (fun j : J ↦ ‖proc.analysisOp (b j)‖ ^ 2) := by
    have hind : Summable (J₀.indicator fun j : J ↦ ‖proc.analysisOp (b j)‖ ^ 2) :=
      (summable_subtype_iff_indicator (s := J₀)).mp hsumm_J₀_int
    rwa [Set.indicator_eq_self.mpr hsupp_norm] at hind
  have htsum_all : ∑' j : J, ‖proc.analysisOp (b j)‖ ^ 2 =
      ∫ u : proc.domain, proc.covKernel (u, u) ∂proc.domainMeasure := by
    rw [← tsum_subtype_eq_of_support_subset _ J₀ hsupp_norm]
    exact htsum_J₀_int
  exact ⟨hsumm_all, htsum_all⟩

/-- Trace identity (Equation (3) of `arXiv:2311.03201v1`):
$\sum_{i=0}^\infty \lambda_i = \int_D K(s, s)\,ds$. -/
theorem kl_trace_identity :
    Summable proc.klEigenvalue ∧
      ∑' r : ℕ, proc.klEigenvalue r =
        ∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure := by
  obtain ⟨s, e, nu, _, hTe, hnu_nn, hnull, hadj_norm_sq⟩ := proc.exists_kl_eigensystem
  obtain ⟨J, b, -⟩ := exists_hilbertBasis ℝ proc.processHilbertSpace
  have hparseval_adj (i : s) :
      nu i = ∑' j : J, ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2 := by
    rw [← hadj_norm_sq i, ← (hilbertBasis_tsum_inner_sq b (proc.analysisOp.adjoint (e i))).2]
    refine tsum_congr fun j ↦ ?_
    rw [real_inner_comm]
  have hsum_j_bound (j : J) :
      Summable (fun i : s ↦ ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2) ∧
        ∑' i : s, ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2 = ‖proc.analysisOp (b j)‖ ^ 2 := by
    obtain ⟨hsumm, hp⟩ := hilbertBasis_tsum_inner_sq e (proc.analysisOp (b j))
    have hsum_eq : (fun i : s ↦ ⟪e i, proc.analysisOp (b j)⟫_ℝ ^ 2) =
        fun i : s ↦ ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2 := by
      ext i
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [hsum_eq] at hsumm hp
    exact ⟨hsumm, hp⟩
  have hsum_b := proc.hilbertBasis_tsum_norm_sq_analysisOp b
  have hprod_swap : Summable (fun p : J × s ↦ ⟪proc.analysisOp.adjoint (e p.2), b p.1⟫_ℝ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    refine ⟨fun j ↦ (hsum_j_bound j).1, ?_⟩
    simp_rw [fun j ↦ (hsum_j_bound j).2]
    exact hsum_b.1
  have hprod_sum : Summable (fun p : s × J ↦ ⟪proc.analysisOp.adjoint (e p.1), b p.2⟫_ℝ ^ 2) :=
    (Equiv.summable_iff (Equiv.prodComm s J)).mpr hprod_swap
  have hnu_sum : Summable nu := by
    have h1 := hprod_sum
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)] at h1
    have heq : (fun i : s ↦ ∑' j : J, ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2) = nu :=
      funext fun i ↦ (hparseval_adj i).symm
    have h2 := h1.2
    rwa [heq] at h2
  have hnu_tsum : ∑' i : s, nu i =
      ∫ u : proc.domain, proc.covKernel (u, u) ∂proc.domainMeasure := by
    calc ∑' i : s, nu i
        = ∑' i : s, ∑' j : J, ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2 :=
          tsum_congr hparseval_adj
      _ = ∑' j : J, ∑' i : s, ⟪proc.analysisOp.adjoint (e i), b j⟫_ℝ ^ 2 :=
          tsum_comm_of_summable_prod hprod_sum
      _ = ∑' j : J, ‖proc.analysisOp (b j)‖ ^ 2 :=
          tsum_congr fun j ↦ (hsum_j_bound j).2
      _ = ∫ u : proc.domain, proc.covKernel (u, u) ∂proc.domainMeasure := hsum_b.2
  have hkl_eq : proc.klEigenvalue = TauCeti.decreasingRearrangement nu :=
    funext fun r ↦ proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn r
  rw [hkl_eq]
  exact ⟨(TauCeti.summable_decreasingRearrangement_iff hnu_nn hnull).2 hnu_sum,
    (TauCeti.tsum_decreasingRearrangement hnu_nn hnull).trans hnu_tsum⟩

/-- Summability of the KL eigenvalues $\sum_{r=0}^\infty \lambda_r < \infty$. -/
theorem summable_klEigenvalue : Summable proc.klEigenvalue :=
  proc.kl_trace_identity.1

/-- Convergence of the KL eigenvalues $\lambda_r \to 0$ as $r \to \infty$. -/
theorem tendsto_klEigenvalue_atTop : Tendsto proc.klEigenvalue atTop (𝓝 0) :=
  proc.summable_klEigenvalue.tendsto_atTop_zero

private lemma norm_sq_analysisOp_eq_tsum
    {s : Set (Lp ℝ 2 proc.domainMeasure)}
    (e : HilbertBasis s ℝ (Lp ℝ 2 proc.domainMeasure)) (nu : s → ℝ)
    (hnu_nn : ∀ i : s, 0 ≤ nu i)
    (hadj_norm_sq : ∀ i : s, ‖proc.analysisOp.adjoint (e i)‖ ^ 2 = nu i)
    (v : proc.processHilbertSpace) :
    ‖proc.analysisOp v‖ ^ 2 =
      ∑' i : {i : s // 0 < nu i},
        nu i.1 * ⟪(Real.sqrt (nu i.1))⁻¹ • proc.analysisOp.adjoint (e i.1), v⟫_ℝ ^ 2 := by
  obtain ⟨hsumm_e, hp_e⟩ := hilbertBasis_tsum_inner_sq e (proc.analysisOp v)
  have heq_e : (fun i : s ↦ ⟪e i, proc.analysisOp v⟫_ℝ ^ 2) =
      fun i : s ↦ ⟪proc.analysisOp.adjoint (e i), v⟫_ℝ ^ 2 := by
    ext i
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hsumm_e' : Summable fun i : s ↦ ⟪proc.analysisOp.adjoint (e i), v⟫_ℝ ^ 2 := by
    rwa [← heq_e]
  rw [heq_e] at hp_e
  rw [← hp_e, ← tsum_subtype_eq_of_support_subset
    (fun i : s ↦ ⟪proc.analysisOp.adjoint (e i), v⟫_ℝ ^ 2) ({i : s | 0 < nu i} : Set s)]
  · refine tsum_congr fun i ↦ ?_
    simp only [inner_smul_left, conj_trivial, mul_pow, inv_pow, Real.sq_sqrt i.2.le]
    have hne : nu i.1 ≠ 0 := ne_of_gt i.2
    field_simp
  · intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    change 0 < nu i
    by_contra hle
    push Not at hle
    have hnu0 : nu i = 0 := le_antisymm hle (hnu_nn i)
    have hadj0 : proc.analysisOp.adjoint (e i) = 0 := by
      rw [← norm_eq_zero]
      have hsq := hadj_norm_sq i
      rw [hnu0] at hsq
      nlinarith [norm_nonneg (proc.analysisOp.adjoint (e i))]
    exact hi (by simp [hadj0])

/-- Spectral Bessel expansion of $\|S u\|_{L^2(D)}^2$ along any orthonormal subspace basis:
for any orthonormal family `u : Fin k → proc.processHilbertSpace`,
$\sum_{j=0}^{k-1} \|S u_j\|_{L^2(D)}^2 \le \sum_{r=0}^{k-1} \lambda_r$. -/
theorem sum_norm_sq_analysisOp_le_sum_klEigenvalue {k : ℕ}
    (u : Fin k → proc.processHilbertSpace) (hu : Orthonormal ℝ u) :
    ∑ j : Fin k, ‖proc.analysisOp (u j)‖ ^ 2 ≤
      ∑ r ∈ Finset.range k, proc.klEigenvalue r := by
  classical
  obtain ⟨s, e, nu, _, hTe, hnu_nn, _, hadj_norm_sq⟩ := proc.exists_kl_eigensystem
  have hbdd : BddAbove (Set.range nu) := ⟨‖proc.kernelIntegralOp‖, by
    rintro _ ⟨i, rfl⟩
    simpa [hTe i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnu_nn i), e.orthonormal.1 i] using
      proc.kernelIntegralOp.le_opNorm (e i)⟩
  let P_pos := {i : s // 0 < nu i}
  let ξ : P_pos → proc.processHilbertSpace := fun i ↦
    (Real.sqrt (nu i.1))⁻¹ • proc.analysisOp.adjoint (e i.1)
  have hξ_orth : Orthonormal ℝ ξ := by
    rw [orthonormal_iff_ite]
    intro i l
    simp only [ξ, inner_smul_left, inner_smul_right, conj_trivial,
      ← proc.inner_kernelIntegralOp_eq_inner_adjoint, hTe l.1]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i.1, one_pow, mul_one, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt i.2.le, inv_mul_cancel₀ (ne_of_gt i.2)]
    · have hval : i.1 ≠ l.1 := fun h ↦ hil (Subtype.ext h)
      simp only [ite_eq_right_iff.mpr fun h ↦ (hil h).elim, e.orthonormal.inner_eq_zero hval,
        mul_zero]
  let w : P_pos → ℝ := fun i ↦ ∑ j : Fin k, ⟪ξ i, u j⟫_ℝ ^ 2
  have hw_nn (i : P_pos) : 0 ≤ w i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_le_one (i : P_pos) : w i ≤ 1 := by
    have hbessel := hu.sum_inner_products_le (s := Finset.univ) (ξ i)
    have heq : ∑ j : Fin k, ‖⟪u j, ξ i⟫_ℝ‖ ^ 2 = w i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [heq] at hbessel
    calc w i ≤ ‖ξ i‖ ^ 2 := hbessel
      _ = 1 := by rw [hξ_orth.1 i, one_pow]
  have hw_j_sum (j : Fin k) :
      Summable (fun i : P_pos ↦ ⟪ξ i, u j⟫_ℝ ^ 2) ∧
        ∑' i : P_pos, ⟪ξ i, u j⟫_ℝ ^ 2 ≤ 1 := by
    have hsumm0 : Summable fun i : P_pos ↦ ‖⟪ξ i, u j⟫_ℝ‖ ^ 2 :=
      hξ_orth.inner_products_summable (u j)
    have hbessel0 := hξ_orth.tsum_inner_products_le (u j)
    simp only [Real.norm_eq_abs, sq_abs] at hsumm0 hbessel0
    refine ⟨hsumm0, ?_⟩
    calc ∑' i : P_pos, ⟪ξ i, u j⟫_ℝ ^ 2 ≤ ‖u j‖ ^ 2 := hbessel0
      _ = 1 := by rw [hu.1 j, one_pow]
  have hw_sum : Summable w := summable_sum fun j _ ↦ (hw_j_sum j).1
  have hw_tot : ∑' i : P_pos, w i ≤ (k : ℝ) := by
    rw [Summable.tsum_finsetSum fun j _ ↦ (hw_j_sum j).1]
    calc ∑ j : Fin k, ∑' i : P_pos, ⟪ξ i, u j⟫_ℝ ^ 2
        ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hw_j_sum j).2
      _ = (k : ℝ) := by simp
  have hnu_pos_bdd : BddAbove (Set.range fun i : P_pos ↦ nu i.1) :=
    hbdd.mono (Set.range_comp_subset_range Subtype.val nu)
  have hky := kyFan_bessel_sum_le (fun i : P_pos ↦ nu i.1) (fun i ↦ hnu_nn i.1)
    hnu_pos_bdd w hw_nn hw_le_one hw_sum k hw_tot
  have hrearr : ∀ r, TauCeti.decreasingRearrangement (fun i : P_pos ↦ nu i.1) r =
      proc.klEigenvalue r := fun r ↦ by
    rw [proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn r]
    exact TauCeti.decreasingRearrangement_comp_subtypeVal (S := ({i : s | 0 < nu i} : Set s))
      (fun _ hpos ↦ hpos) r
  simp_rw [hrearr] at hky
  have hlhs : ∑ j : Fin k, ‖proc.analysisOp (u j)‖ ^ 2 = ∑' i : P_pos, nu i.1 * w i := by
    simp_rw [norm_sq_analysisOp_eq_tsum proc e nu hnu_nn hadj_norm_sq, w, mul_sum]
    refine (Summable.tsum_finsetSum fun j _ ↦ ?_).symm
    have ⟨M, hM⟩ := hbdd
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hnu_nn i.1) (sq_nonneg _))
      (fun i ↦ mul_le_mul_of_nonneg_right (hM ⟨i.1, rfl⟩) (sq_nonneg _))
      ((hw_j_sum j).1.mul_left M)
  rw [hlhs]
  exact hky

/-- Integrated mean squared orthogonal projection error onto a finite-dimensional subspace
$W \le H$ decomposes as $\int_D K(s, s)\,ds - \sum_{j=0}^{k-1} \|S u_j\|_{L^2(D)}^2$ for any
orthonormal basis $\{u_0, \dots, u_{k-1}\}$ of $W$. -/
theorem integral_projection_error_eq_sub {k : ℕ} (W : Submodule ℝ proc.processHilbertSpace)
    [FiniteDimensional ℝ W] (u : OrthonormalBasis (Fin k) ℝ W) :
    ∫ s : proc.domain,
        ‖proc.field s - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s)‖ ^ 2
          ∂proc.domainMeasure =
      (∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure) -
        ∑ j : Fin k, ‖proc.analysisOp (u j : proc.processHilbertSpace)‖ ^ 2 := by
  let W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  let b_Lp : OrthonormalBasis (Fin k) ℝ W_Lp :=
    (OrthonormalBasis.mk (v := fun j : Fin k ↦
        (⟨((u j : proc.processHilbertSpace) : Lp ℝ 2 P),
          Submodule.mem_map_of_mem (u j).2⟩ : W_Lp))
      (by
        rw [orthonormal_iff_ite]
        intro j l
        change ⟪u j, u l⟫_ℝ = _
        rw [orthonormal_iff_ite.mp u.orthonormal j l])
      (by
        have hspan := u.toBasis.span_eq
        rintro ⟨x, hx⟩ -
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
        have hy_mem : (⟨y, hy⟩ : W) ∈ Submodule.span ℝ (Set.range u) := hspan ▸ trivial
        refine Submodule.span_induction
          (p := fun (w : W) _ ↦
            (⟨(w : proc.processHilbertSpace), Submodule.mem_map_of_mem w.2⟩ : W_Lp) ∈
              Submodule.span ℝ (Set.range fun j : Fin k ↦
                (⟨((u j : proc.processHilbertSpace) : Lp ℝ 2 P),
                  Submodule.mem_map_of_mem (u j).2⟩ : W_Lp)))
          (fun w hw ↦ ?_) (zero_mem _)
          (fun _ _ _ _ ha hb ↦ add_mem ha hb)
          (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hy_mem
        obtain ⟨j, rfl⟩ := hw
        exact Submodule.subset_span ⟨j, rfl⟩))
  have hpt (s : proc.domain) :
      ‖proc.field s - W_Lp.starProjection (proc.field s)‖ ^ 2 =
        proc.covKernel (s, s) -
          ∑ j : Fin k, ⟪proc.field s, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
    have hpyth : ‖proc.field s - W_Lp.starProjection (proc.field s)‖ ^ 2 +
        ‖W_Lp.starProjection (proc.field s)‖ ^ 2 = ‖proc.field s‖ ^ 2 := by
      have horth : ⟪proc.field s - W_Lp.starProjection (proc.field s),
          W_Lp.starProjection (proc.field s)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.sub_starProjection_mem_orthogonal (proc.field s))
          (Submodule.le_orthogonal_orthogonal (K := W_Lp)
            (Submodule.starProjection_apply_mem W_Lp (proc.field s)))
      have hadd := norm_add_sq_real (proc.field s - W_Lp.starProjection (proc.field s))
        (W_Lp.starProjection (proc.field s))
      rw [sub_add_cancel, horth] at hadd
      linarith
    have hproj_norm : ‖W_Lp.starProjection (proc.field s)‖ ^ 2 =
        ∑ j : Fin k, ⟪proc.field s, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2 := by
      let ps : W_Lp := ⟨W_Lp.starProjection (proc.field s),
        Submodule.starProjection_apply_mem W_Lp (proc.field s)⟩
      have hp : ∑ j : Fin k, ⟪b_Lp j, ps⟫_ℝ ^ 2 = ‖W_Lp.starProjection (proc.field s)‖ ^ 2 :=
        orthonormalBasis_sum_inner_sq b_Lp ps
      rw [← hp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      have hmem_j : (b_Lp j : Lp ℝ 2 P) ∈ W_Lp := (b_Lp j).2
      have hproj_inner : ⟪W_Lp.starProjection (proc.field s), (b_Lp j : Lp ℝ 2 P)⟫_ℝ =
          ⟪proc.field s, (b_Lp j : Lp ℝ 2 P)⟫_ℝ := by
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hmem_j]
      change ⟪W_Lp.starProjection (proc.field s), (b_Lp j : Lp ℝ 2 P)⟫_ℝ ^ 2 =
        ⟪proc.field s, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2
      rw [hproj_inner]
      simp [b_Lp]
    have hfs : ‖proc.field s‖ ^ 2 = proc.covKernel (s, s) := by
      rw [← real_inner_self_eq_norm_sq, proc.inner_field_eq]
    linarith
  have hdiag_int : Integrable (fun s : proc.domain ↦ proc.covKernel (s, s))
      proc.domainMeasure :=
    (⟨fun s : proc.domain ↦ proc.covKernel (s, s),
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm_int (j : Fin k) :
      Integrable (fun s : proc.domain ↦
        ⟪proc.field s, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2) proc.domainMeasure :=
    (⟨fun s : proc.domain ↦ ⟪proc.field s, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2,
      (proc.continuous_field_subtype.inner continuous_const).pow 2⟩ :
        C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : Integrable (fun s : proc.domain ↦
      ∑ j : Fin k, ⟪proc.field s, ((u j : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ ^ 2)
      proc.domainMeasure :=
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub hdiag_int hsum_int, integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  simp_rw [← proc.norm_sq_analysisOp]

/-- **Optimality A (Lower Bound)** (Equation (4) and Optimality A of `arXiv:2311.03201v1`):
for every $k$-dimensional subspace $W_k \le H$, the integrated mean squared projection error
satisfies $\int_D E(Y(s) - \Pi[Y(s) \mid W_k])^2\,ds \ge \sum_{i = k}^\infty \lambda_i$. -/
theorem kl_optimality_A_lower_bound {k : ℕ} (W : Submodule ℝ proc.processHilbertSpace)
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = k) :
    ∑' i : ℕ, proc.klEigenvalue (i + k) ≤
      ∫ s : proc.domain,
        ‖proc.field s - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s)‖ ^ 2
          ∂proc.domainMeasure := by
  let u : OrthonormalBasis (Fin k) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  rw [proc.integral_projection_error_eq_sub W u, ← proc.kl_trace_identity.2]
  have hsplit := (proc.summable_klEigenvalue.sum_add_tsum_nat_add k).symm
  have hky := proc.sum_norm_sq_analysisOp_le_sum_klEigenvalue
    (fun j : Fin k ↦ (u j : proc.processHilbertSpace))
    (by
      rw [orthonormal_iff_ite]
      intro j l
      change ⟪u j, u l⟫_ℝ = _
      exact orthonormal_iff_ite.mp u.orthonormal j l)
  linarith [hsplit]

/-- **Optimality A (Attainment)** (Equation (4) and Optimality A of `arXiv:2311.03201v1`):
for every $k$ with $\dim H \ge k$ (including infinite-dimensional $H$), there exists a
$k$-dimensional subspace $W_k \le H$ achieving
$\int_D E(Y(s) - \Pi[Y(s) \mid W_k])^2\,ds = \sum_{i = k}^\infty \lambda_i$. -/
theorem kl_optimality_A_attained {k : ℕ}
    (hk : ¬ FiniteDimensional ℝ proc.processHilbertSpace ∨
      k ≤ Module.finrank ℝ proc.processHilbertSpace) :
    ∃ (W : Submodule ℝ proc.processHilbertSpace) (_ : FiniteDimensional ℝ W),
      Module.finrank ℝ W = k ∧
      ∫ s : proc.domain,
        ‖proc.field s - (W.map proc.processHilbertSpace.subtype).starProjection (proc.field s)‖ ^ 2
          ∂proc.domainMeasure = ∑' i : ℕ, proc.klEigenvalue (i + k) := by
  classical
  obtain ⟨s, e, nu, _, hTe, hnu_nn, hnull, hadj_norm_sq⟩ := proc.exists_kl_eigensystem
  have hbdd : BddAbove (Set.range nu) := hnull.bddAbove_range_of_cofinite
  let P_pos := {i : s // 0 < nu i}
  let ξ : P_pos → proc.processHilbertSpace := fun i ↦
    (Real.sqrt (nu i.1))⁻¹ • proc.analysisOp.adjoint (e i.1)
  have hξ_orth : Orthonormal ℝ ξ := by
    rw [orthonormal_iff_ite]
    intro i l
    simp only [ξ, inner_smul_left, inner_smul_right, conj_trivial,
      ← proc.inner_kernelIntegralOp_eq_inner_adjoint, hTe l.1]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i.1, one_pow, mul_one, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt i.2.le, inv_mul_cancel₀ (ne_of_gt i.2)]
    · have hval : i.1 ≠ l.1 := fun h ↦ hil (Subtype.ext h)
      simp only [ite_eq_right_iff.mpr fun h ↦ (hil h).elim, e.orthonormal.inner_eq_zero hval,
        mul_zero]
  have hkl_rearr (r : ℕ) :
      proc.klEigenvalue r = TauCeti.decreasingRearrangement (fun i : P_pos ↦ nu i.1) r := by
    rw [proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn r]
    exact (TauCeti.decreasingRearrangement_comp_subtypeVal (S := ({i : s | 0 < nu i} : Set s))
      (fun _ hpos ↦ hpos) r).symm
  have hex_sub : ∃ (S : Finset P_pos), S.card ≤ k ∧
      ∑ r ∈ Finset.range k, proc.klEigenvalue r ≤ ∑ i ∈ S, nu i.1 := by
    by_cases hkl_k : proc.klEigenvalue k = 0
    · have hfin0 : {i : P_pos | 0 < nu i.1}.Finite := by
        have hsub : {i : P_pos | 0 < nu i.1} ⊆
            Subtype.val ⁻¹' {i : s | TauCeti.decreasingRearrangement nu k < nu i} := by
          intro i hi
          rw [Set.mem_preimage, Set.mem_ofPred_eq,
            ← proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn k, hkl_k]
          exact hi
        exact ((TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).preimage
          Subtype.val_injective.injOn).subset hsub
      set S : Finset P_pos := hfin0.toFinset
      have hS_all : ∀ i : P_pos, i ∈ S := fun i ↦ hfin0.mem_toFinset.mpr i.2
      have hS_card : S.card ≤ k := by
        have hsub : S.image Subtype.val ⊆
            (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).toFinset := by
          intro j hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            ← proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn k, hkl_k]
          exact i.2
        calc S.card = (S.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).toFinset.card :=
              Finset.card_le_card hsub
          _ ≤ k := TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun j hj ↦
            (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).mem_toFinset.mp hj
      refine ⟨S, hS_card, ?_⟩
      rw [← Finset.sum_range_add_sum_Ico _ hS_card]
      have htail0 : ∑ r ∈ Finset.Ico S.card k, proc.klEigenvalue r ≤ 0 := by
        refine Finset.sum_nonpos fun r hr ↦ ?_
        have hge : S.card ≤ r := (Finset.mem_Ico.mp hr).1
        have hle_Scard : proc.klEigenvalue S.card ≤ 0 := by
          rw [hkl_rearr]
          exact TauCeti.decreasingRearrangement_le_of_card_le le_rfl (le_refl S.card)
            fun i hi ↦ (hi (hS_all i)).elim
        exact (proc.klEigenvalue_antitone hge).trans hle_Scard
      have hhead : ∑ r ∈ Finset.range S.card, proc.klEigenvalue r ≤ ∑ i ∈ S, nu i.1 := by
        let eqS : S ≃ Fin S.card := Finset.equivFin S
        let f : Fin S.card → ℝ := fun t ↦ nu (eqS.symm t).1.1
        let σ := Tuple.sortDesc f
        have hsum_S : ∑ i ∈ S, nu i.1 = ∑ t : Fin S.card, f (σ t) := by
          have h1 : ∑ i ∈ S, nu i.1 = ∑ x : S, nu x.1.1 :=
            (Finset.sum_coe_sort S fun x ↦ nu x.1).symm
          rw [h1, ← eqS.symm.sum_comp, ← Equiv.sum_comp σ]
        rw [hsum_S, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [hkl_rearr]
        let P_t : Finset P_pos := (Finset.univ.filter fun u : Fin S.card ↦ u < t).image
          (fun u ↦ (eqS.symm (σ u)).1)
        have hcard_Pt : P_t.card ≤ t.1 := by
          calc P_t.card ≤ (Finset.univ.filter fun u : Fin S.card ↦ u < t).card :=
                Finset.card_image_le
            _ = t.1 := by
                rw [← Finset.card_range t.1]
                refine Finset.card_bij (fun (u : Fin S.card) _ ↦ u.1)
                  (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun r hr ↦ ⟨⟨r, by have := t.isLt; have := Finset.mem_range.mp hr; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Finset.mem_range.mp hr⟩, rfl⟩)
        refine TauCeti.decreasingRearrangement_le_of_card_le
          (hnu_nn (eqS.symm (σ t)).1.1) hcard_Pt fun i hi ↦ ?_
        have hmem_S : i ∈ S := hS_all i
        let u : Fin S.card := σ.symm (eqS ⟨i, hmem_S⟩)
        have hu_eq : (eqS.symm (σ u)).1 = i := by simp [u]
        have hnot_lt : ¬ u < t := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hu_eq⟩)
        have hle : t ≤ u := not_lt.mp hnot_lt
        have hval : nu i.1 = f (σ u) := by simp [f, hu_eq]
        rw [hval]
        exact Tuple.antitone_sortDesc f hle
      linarith
    · set a : ℝ := proc.klEigenvalue k
      have ha_pos : 0 < a := lt_of_le_of_ne (proc.klEigenvalue_nonneg k) (Ne.symm hkl_k)
      have ha_rearr : TauCeti.decreasingRearrangement (fun i : P_pos ↦ nu i.1) k = a :=
        (hkl_rearr k).symm
      have hfin_gt : {i : P_pos | a < nu i.1}.Finite := by
        have hsub : {i : P_pos | a < nu i.1} ⊆
            Subtype.val ⁻¹' {i : s | TauCeti.decreasingRearrangement nu k < nu i} := by
          intro i hi
          rw [Set.mem_preimage, Set.mem_ofPred_eq,
            ← proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn k]
          exact hi
        exact ((TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).preimage
          Subtype.val_injective.injOn).subset hsub
      have hfin_ge : {i : P_pos | a ≤ nu i.1}.Finite := by
        have hsub : {i : P_pos | a ≤ nu i.1} ⊆
            Subtype.val ⁻¹' {i : s | a / 2 < nu i} := by
          intro i hi
          rw [Set.mem_ofPred_eq] at hi
          rw [Set.mem_preimage, Set.mem_ofPred_eq]
          linarith [ha_pos]
        have hfin_half : {i : s | a / 2 < nu i}.Finite := by
          have hcomp : {i : s | a / 2 < nu i}ᶜ ∈ cofinite := by
            have hev_lt : ∀ᶠ i : s in cofinite, nu i < a / 2 :=
              (tendsto_order.mp hnull).2 (a / 2) (half_pos ha_pos)
            refine hev_lt.mono fun i hi hmem ↦ ?_
            rw [Set.mem_ofPred_eq] at hmem
            linarith
          simpa using Filter.mem_cofinite.mp hcomp
        exact (hfin_half.preimage Subtype.val_injective.injOn).subset hsub
      set S_gt : Finset P_pos := hfin_gt.toFinset
      set S_ge : Finset P_pos := hfin_ge.toFinset
      have hgt_sub_ge : S_gt ⊆ S_ge := by
        intro i hi
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
        exact hi.le
      have hSgt_card : S_gt.card ≤ k := by
        have hsub : S_gt.image Subtype.val ⊆
            (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).toFinset := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
          rwa [← proc.klEigenvalue_eq_decreasingRearrangement e nu hTe hnu_nn k]
        calc S_gt.card = (S_gt.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).toFinset.card :=
              Finset.card_le_card hsub
          _ ≤ k := TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun j hj ↦
            (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k).mem_toFinset.mp hj
      have hk_le_Sge : k ≤ S_ge.card := by
        by_contra hlt_k
        push Not at hlt_k
        have hSge_le : S_ge.card ≤ k := by omega
        have hfin_half : {i : P_pos | a / 2 < nu i.1}.Finite := by
          have hsub : {i : P_pos | a / 2 < nu i.1} ⊆
              Subtype.val ⁻¹' {i : s | a / 2 < nu i} := fun _ hi ↦ hi
          have hcomp : {i : s | a / 2 < nu i}ᶜ ∈ cofinite := by
            have hev_lt : ∀ᶠ i : s in cofinite, nu i < a / 2 :=
              (tendsto_order.mp hnull).2 (a / 2) (half_pos ha_pos)
            refine hev_lt.mono fun i hi hmem ↦ ?_
            rw [Set.mem_ofPred_eq] at hmem
            linarith
          have hfin_half_s : {i : s | a / 2 < nu i}.Finite := by
            simpa using Filter.mem_cofinite.mp hcomp
          exact (hfin_half_s.preimage Subtype.val_injective.injOn).subset hsub
        set S_diff : Finset P_pos := hfin_half.toFinset \ S_ge
        let b : ℝ := if hne : S_diff.Nonempty then
          max (a / 2) (S_diff.sup' hne fun i ↦ nu i.1) else a / 2
        have hb_nn : 0 ≤ b := by
          dsimp only [b]
          split_ifs
          · exact le_max_of_le_left (half_pos ha_pos).le
          · exact (half_pos ha_pos).le
        have hb_lt_a : b < a := by
          dsimp only [b]
          split_ifs with hne
          · rw [max_lt_iff]
            refine ⟨by linarith, ?_⟩
            rw [Finset.sup'_lt_iff]
            intro i hi
            have hnot_ge : i ∉ S_ge := (Finset.mem_sdiff.mp hi).2
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hnot_ge
            exact hnot_ge
          · linarith
        have hle_b : ∀ i ∉ S_ge, nu i.1 ≤ b := by
          intro i hi
          by_cases hhalf : a / 2 < nu i.1
          · have hmem_diff : i ∈ S_diff :=
              Finset.mem_sdiff.mpr ⟨hfin_half.mem_toFinset.mpr hhalf, hi⟩
            have hne : S_diff.Nonempty := ⟨i, hmem_diff⟩
            dsimp only [b]
            rw [dite_eq_left hne]
            exact le_max_of_le_right (Finset.le_sup' (fun x : P_pos ↦ nu x.1) hmem_diff)
          · push Not at hhalf
            dsimp only [b]
            split_ifs
            · exact le_max_of_le_left hhalf
            · exact hhalf
        have hrearr_le := TauCeti.decreasingRearrangement_le_of_card_le hb_nn hSge_le hle_b
        linarith
      have hgt_le_ge_card : S_gt.card ≤ S_ge.card := Finset.card_le_card hgt_sub_ge
      have hsdiff_card : (S_ge \ S_gt).card = S_ge.card - S_gt.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hgt_sub_ge]
      obtain ⟨R, hR_sub, hR_card⟩ :=
        Finset.exists_subset_card_eq (by omega : k - S_gt.card ≤ (S_ge \ S_gt).card)
      set T : Finset P_pos := S_gt ∪ R
      have hdisj_gt_R : Disjoint S_gt R :=
        Finset.disjoint_left.mpr fun i hiS hiR ↦ (Finset.mem_sdiff.mp (hR_sub hiR)).2 hiS
      have hT_card : T.card = k := by
        rw [Finset.card_union_of_disjoint hdisj_gt_R, hR_card]
        omega
      have hSgt_sub_T : S_gt ⊆ T := Finset.subset_union_left
      have hT_sub_Sge : T ⊆ S_ge :=
        Finset.union_subset hgt_sub_ge (hR_sub.trans Finset.sdiff_subset)
      refine ⟨T, hT_card.le, ?_⟩
      let eqT : T ≃ Fin T.card := Finset.equivFin T
      let f : Fin T.card → ℝ := fun t ↦ nu (eqT.symm t).1.1
      let σ := Tuple.sortDesc f
      have hsum_T : ∑ i ∈ T, nu i.1 = ∑ t : Fin T.card, f (σ t) := by
        have h1 : ∑ i ∈ T, nu i.1 = ∑ x : T, nu x.1.1 :=
          (Finset.sum_coe_sort T fun x ↦ nu x.1).symm
        rw [h1, ← eqT.symm.sum_comp, ← Equiv.sum_comp σ]
      rw [hsum_T, ← hT_card, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [hkl_rearr]
      let P_t : Finset P_pos := (Finset.univ.filter fun u : Fin T.card ↦ u < t).image
        (fun u ↦ (eqT.symm (σ u)).1)
      have hcard_Pt : P_t.card ≤ t.1 := by
        calc P_t.card ≤ (Finset.univ.filter fun u : Fin T.card ↦ u < t).card :=
              Finset.card_image_le
          _ = t.1 := by
              rw [← Finset.card_range t.1]
              refine Finset.card_bij (fun (u : Fin T.card) _ ↦ u.1)
                (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun r hr ↦ ⟨⟨r, by have := t.isLt; have := Finset.mem_range.mp hr; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.mem_range.mp hr⟩, rfl⟩)
      refine TauCeti.decreasingRearrangement_le_of_card_le
        (hnu_nn (eqT.symm (σ t)).1.1) hcard_Pt fun i hi ↦ ?_
      by_cases hiT : i ∈ T
      · let u : Fin T.card := σ.symm (eqT ⟨i, hiT⟩)
        have hu_eq : (eqT.symm (σ u)).1 = i := by simp [u]
        have hnot_lt : ¬ u < t := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hu_eq⟩)
        have hle : t ≤ u := not_lt.mp hnot_lt
        have hval : nu i.1 = f (σ u) := by simp [f, hu_eq]
        rw [hval]
        exact Tuple.antitone_sortDesc f hle
      · have hnot_gt : i ∉ S_gt := fun hmem ↦ hiT (hSgt_sub_T hmem)
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hnot_gt
        have ht_ge : a ≤ f (σ t) := by
          have ht_mem : (eqT.symm (σ t)).1 ∈ S_ge := hT_sub_Sge (eqT.symm (σ t)).2
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht_mem
          exact ht_mem
        exact hnot_gt.trans ht_ge
  obtain ⟨S, hS_card, hS_sum⟩ := hex_sub
  let W₀ : Submodule ℝ proc.processHilbertSpace :=
    Submodule.span ℝ (Set.range fun i : S ↦ ξ i.1)
  have hfin_W₀ : FiniteDimensional ℝ W₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim_W₀ : Module.finrank ℝ W₀ = S.card := by
    have hli : LinearIndependent ℝ (fun i : S ↦ ξ i.1) :=
      hξ_orth.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  obtain ⟨W, hfin_W, hW₀_le, hdim_W⟩ :=
    exists_finrank_subspace_sup W₀ (hdim_W₀ ▸ hS_card) hk
  refine ⟨W, hfin_W, hdim_W, le_antisymm ?_ (proc.kl_optimality_A_lower_bound W hdim_W)⟩
  let u : OrthonormalBasis (Fin k) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdim_W)
  rw [proc.integral_projection_error_eq_sub W u, ← proc.kl_trace_identity.2]
  have hsplit := (proc.summable_klEigenvalue.sum_add_tsum_nat_add k).symm
  have hS_le_u : ∑ i ∈ S, nu i.1 ≤
      ∑ j : Fin k, ‖proc.analysisOp (u j : proc.processHilbertSpace)‖ ^ 2 := by
    have hsumm_j (j : Fin k) :
        Summable fun p : P_pos ↦ nu p.1 * ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
      have ⟨M, hM⟩ := hbdd
      have hsumm0 : Summable fun p : P_pos ↦ ‖⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ‖ ^ 2 :=
        hξ_orth.inner_products_summable (u j : proc.processHilbertSpace)
      simp only [Real.norm_eq_abs, sq_abs] at hsumm0
      refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hnu_nn p.1) (sq_nonneg _))
        (fun p ↦ mul_le_mul_of_nonneg_right (hM ⟨p.1, rfl⟩) (sq_nonneg _))
        (hsumm0.mul_left M)
    have hsum_u : ∑ j : Fin k, ‖proc.analysisOp (u j : proc.processHilbertSpace)‖ ^ 2 =
        ∑' p : P_pos, nu p.1 * ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
      simp_rw [norm_sq_analysisOp_eq_tsum proc e nu hnu_nn hadj_norm_sq]
      rw [← Summable.tsum_finsetSum fun j _ ↦ hsumm_j j]
      exact tsum_congr fun p ↦ (Finset.mul_sum _ _ _).symm
    have hsumm_tot :
        Summable fun p : P_pos ↦
          nu p.1 * ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
      refine (summable_sum (s := Finset.univ) fun j _ ↦ hsumm_j j).congr fun p ↦ ?_
      exact (Finset.mul_sum _ _ _).symm
    rw [hsum_u]
    calc ∑ i ∈ S, nu i.1
        = ∑ i ∈ S, nu i.1 * ∑ j : Fin k, ⟪ξ i, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hmem_W : ξ i ∈ W := hW₀_le (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
          let xi_W : W := ⟨ξ i, hmem_W⟩
          have hp := orthonormalBasis_sum_inner_sq u xi_W
          have heq : ∑ j : Fin k, ⟪ξ i, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 = ‖xi_W‖ ^ 2 := by
            rw [← hp]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_comm]
            rfl
          have hnorm_xi : ‖xi_W‖ ^ 2 = 1 := by
            change ‖ξ i‖ ^ 2 = 1
            rw [hξ_orth.1 i, one_pow]
          rw [heq, hnorm_xi, mul_one]
      _ ≤ ∑' p : P_pos, nu p.1 * ∑ j : Fin k, ⟪ξ p, (u j : proc.processHilbertSpace)⟫_ℝ ^ 2 :=
          hsumm_tot.sum_le_tsum S fun p _ ↦ mul_nonneg (hnu_nn p.1)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [hsplit]

end CenteredSpatialProcess

end Papers.arxiv_2311_03201

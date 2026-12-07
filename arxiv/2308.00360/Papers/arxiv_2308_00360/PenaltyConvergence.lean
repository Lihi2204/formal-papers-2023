module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2308_00360.PenaltySubproblem
public import Papers.arxiv_2308_00360.Rounding

/-!
# Convergence Analysis and Support Identification for the Quadratic Penalty Method

Lean 4 formalization of the convergence and support/argmax identification results in Section 4
and Appendix A of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v2`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

This module establishes global relaxation optimality of penalty-method accumulation points,
existence of cluster points for penalty-minimizer sequences, exact argmax/support stabilization
under unit-simplex sparsity or unique blockwise maxima, and the sharp inclusion and iff
characterizations for the tied-argmax regime.

## Main declarations

- **Accumulation-point convergence**: `Papers.arxiv_2308_00360.theorem2_penalty_convergence`,
  `Papers.arxiv_2308_00360.theorem2_cluster_pt`,
  `Papers.arxiv_2308_00360.theorem2_of_isGeometricPenaltySeq`,
  `Papers.arxiv_2308_00360.exists_mapClusterPt_isRelaxationOptimal`.
- **Support and argmax identification**:
  `Papers.arxiv_2308_00360.argmaxSupport_eq_posSupport_iff`,
  `Papers.arxiv_2308_00360.argmaxSupport_eq_iff`,
  `Papers.arxiv_2308_00360.theorem3_i`,
  `Papers.arxiv_2308_00360.theorem3_ii`,
  `Papers.arxiv_2308_00360.theorem3_iii_subset_repair`,
  `Papers.arxiv_2308_00360.theorem3_iii_eq_iff`,
  `Papers.arxiv_2308_00360.theorem4`,
  `Papers.arxiv_2308_00360.theorem4_supports`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v2`):

- Section 4:
  - Convergence of accumulation points:
    `theorem2_penalty_convergence`, `theorem2_cluster_pt`,
    `theorem2_of_isGeometricPenaltySeq`, `exists_mapClusterPt_isRelaxationOptimal`.
  - Support and argmax identification (`\label{theorem3}`(i)–(iii)):
    `argmaxSupport_eq_posSupport_iff`, `argmaxSupport_eq_iff`, `theorem3_i`, `theorem3_ii`,
    `theorem3_iii_subset_repair`, `theorem3_iii_eq_iff`, `theorem4`, `theorem4_supports`.
- Appendix A, lines 852–902:
  - Proofs of `\label{theorem3}`(i)–(iii) and `\label{theorem4}` (`theorem3_i`, `theorem3_ii`,
    `theorem3_iii_subset_repair`, `theorem3_iii_eq_iff`, `theorem4`, `theorem4_supports`).

## Formalization Notes

- In `\label{theorem3}`(iii) (`interactnlmsample.tex`, lines 394–397 and Appendix A,
  lines 886–896), when a fractional relaxation optimum `z` has `‖z‖₀ > n` and a tied blockwise
  argmax `1 < |J_i(z)|`, the stated conclusion claims an infinite subsequence `K' ⊆ K` and a
  QSAP-optimal `x^*` with `J^k = Γ^*` for all `k ≥ k₀`, `k ∈ K'`. Because a penalty-minimizer
  sequence `x^k` can preserve an exact tie in block `i` for every `k`, equality `J^k = Γ^*` need
  not hold; see `Papers.arxiv_2308_00360.theorem3_iii_subset_repair` and
  `Papers.arxiv_2308_00360.theorem3_iii_eq_iff` for the sharp repaired statements and
  `Papers.arxiv_2308_00360.theorem3_iii_counterexample` for the disproof.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2308_00360

/-! ### 1. Convergence of Accumulation Points -/

section Convergence

variable {ι : Type*} {κ : ι → Type*}

private lemma neBot_atTop_inf_principal_of_infinite {K : Set ℕ} (hK : K.Infinite) :
    (Filter.atTop ⊓ Filter.principal K).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨n, hn⟩ := Filter.mem_atTop_sets.mp hU
  obtain ⟨k, hkK, hkn⟩ := hK.exists_gt n
  exact ⟨k, hn k hkn.le, hkK⟩

private lemma eventually_atTop_inf_principal_iff {K : Set ℕ} {P : ℕ → Prop} :
    (∀ᶠ k in Filter.atTop ⊓ Filter.principal K, P k) ↔
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → k ∈ K → P k := by
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]

private lemma neBot_atTop_inf_comap_of_mapClusterPt {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {z : α} (hz : MapClusterPt z Filter.atTop x) :
    (Filter.atTop ⊓ Filter.comap x (𝓝 z)).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set ℕ) ∈ Filter.atTop ⊓ Filter.comap x (𝓝 z) := by
    rw [hbot]; trivial
  obtain ⟨A, hA, B, ⟨U, hU, hUB⟩, hAB⟩ := Filter.mem_inf_iff.mp hmem
  have hdisj : U ∩ (x '' A) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    rintro hyU k hkA rfl
    have hkB : k ∈ B := hUB hyU
    have hmem_empty : k ∈ A ∩ B := ⟨hkA, hkB⟩
    rw [← hAB] at hmem_empty
    exact hmem_empty
  have hmap : x '' A ∈ Filter.map x Filter.atTop := Filter.image_mem_map hA
  have hinf : (∅ : Set α) ∈ 𝓝 z ⊓ Filter.map x Filter.atTop := by
    rw [← hdisj]
    exact Filter.inter_mem_inf hU hmap
  exact hz.ne (Filter.empty_mem_iff_bot.mp hinf)

private lemma isRelaxationOptimal_of_tendsto_filter [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} {z : (Σ i, κ i) → ℝ}
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ Filter.atTop)
    (hσ_pos : ∀ k, 0 < σ k) (hσ_top : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (hopt : ∀ k, IsPenaltyOptimal a B (σ k) (x (k + 1)))
    (hconv : Filter.Tendsto x F (𝓝 z)) :
    IsRelaxationOptimal a B z := by
  have hsub1 : Filter.Tendsto (fun k : ℕ ↦ k - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + 1, fun a ha ↦ Nat.le_sub_of_add_le ha⟩
  have hσ_shift : Filter.Tendsto (fun k : ℕ ↦ σ (k - 1)) F Filter.atTop :=
    hσ_top.comp (hsub1.mono_left hF)
  have hev_ge1 : ∀ᶠ k in F, 1 ≤ k := (Filter.eventually_ge_atTop 1).filter_mono hF
  have hev_opt : ∀ᶠ k in F, IsPenaltyOptimal a B (σ (k - 1)) (x k) := by
    refine hev_ge1.mono fun k hk ↦ ?_
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    simpa [hk_eq] using hopt (k - 1)
  have hz_nn : ∀ p, 0 ≤ z p := by
    intro p
    have hp_tend : Filter.Tendsto (fun k ↦ x k p) F (𝓝 (z p)) :=
      (continuous_apply p).continuousAt.tendsto.comp hconv
    have hp_ev : ∀ᶠ k in F, 0 ≤ x k p :=
      hev_opt.mono fun k hk ↦ hk.isPenaltyFeasible.nonneg p
    exact ge_of_tendsto hp_tend hp_ev
  obtain ⟨y₀, hy₀⟩ := nonempty_relaxationFeasibleSet (ι := ι) (κ := κ)
  let pen : ((Σ i, κ i) → ℝ) → ℝ := fun v ↦ ∑ i, (∑ r, v ⟨i, r⟩ - 1) ^ 2
  have hpen_cont : Continuous pen := by
    dsimp [pen]
    fun_prop
  have hpen_tend : Filter.Tendsto (fun k ↦ pen (x k)) F (𝓝 (pen z)) :=
    hpen_cont.continuousAt.tendsto.comp hconv
  have hobj_tend : Filter.Tendsto (fun k ↦ qsapObj a B (x k)) F (𝓝 (qsapObj a B z)) :=
    (continuous_qsapObj a B).continuousAt.tendsto.comp hconv
  have hobj_le : ∀ y, IsRelaxationFeasible y → qsapObj a B z ≤ qsapObj a B y := by
    intro y hy
    refine le_of_tendsto hobj_tend (hev_opt.mono fun k hk ↦ ?_)
    have hpen_le := hk.le_of_isPenaltyFeasible hy.isPenaltyFeasible
    rw [penaltyObj_eq_qsapObj_of_isRelaxationFeasible a B (σ (k - 1)) hy] at hpen_le
    exact le_trans (qsapObj_le_penaltyObj a B (hσ_pos (k - 1)).le (x k)) hpen_le
  have hpen_zero : pen z = 0 := by
    have hpen_nn : 0 ≤ pen z := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hobj_lb : ∀ᶠ k in F, qsapObj a B z - 1 ≤ qsapObj a B (x k) :=
      (hobj_tend.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    let C : ℝ := qsapObj a B y₀ - qsapObj a B z + 1
    have hbound : ∀ᶠ k in F, pen (x k) ≤ C / (σ (k - 1) / 2) := by
      refine (hev_opt.and hobj_lb).mono fun k ⟨hk, hlb⟩ ↦ ?_
      have hpen_le := hk.le_of_isPenaltyFeasible hy₀.isPenaltyFeasible
      rw [penaltyObj_eq_qsapObj_of_isRelaxationFeasible a B (σ (k - 1)) hy₀, penaltyObj_def]
        at hpen_le
      have hmul : (σ (k - 1) / 2) * pen (x k) ≤ C := by
        dsimp [pen, C] at hpen_le ⊢
        linarith
      have hpos_half : 0 < σ (k - 1) / 2 := half_pos (hσ_pos (k - 1))
      exact (le_div_iff₀' hpos_half).mpr hmul
    have hdiv_tend : Filter.Tendsto (fun k ↦ C / (σ (k - 1) / 2)) F (𝓝 0) := by
      have hhalf_top : Filter.Tendsto (fun k ↦ σ (k - 1) / 2) F Filter.atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.atTop_mul_const
          (by norm_num : (0 : ℝ) < 1 / 2) hσ_shift
      exact tendsto_const_nhds.div_atTop hhalf_top
    have hpen_le0 : pen z ≤ 0 := le_of_tendsto_of_tendsto hpen_tend hdiv_tend hbound
    exact le_antisymm hpen_le0 hpen_nn
  have hz_sum : ∀ i, ∑ r, z ⟨i, r⟩ = 1 := by
    intro i
    have hsq0 : (∑ r, z ⟨i, r⟩ - 1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hpen_zero i
        (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq0]
  exact ⟨⟨hz_sum, fun i r ↦ hz_nn ⟨i, r⟩⟩, hobj_le⟩

/-- Any limit of an infinite subsequence of global penalty minimizers with `σ k → +∞` is a
global optimal solution of the continuous relaxation RQSAP. -/
theorem theorem2_penalty_convergence [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ}
    (hσ_pos : ∀ k, 0 < σ k) (hσ_top : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (hopt : ∀ k, IsPenaltyOptimal a B (σ k) (x (k + 1)))
    (hK : K.Infinite) (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z)) :
    IsRelaxationOptimal a B z := by
  have hne : (Filter.atTop ⊓ Filter.principal K).NeBot :=
    neBot_atTop_inf_principal_of_infinite hK
  exact isRelaxationOptimal_of_tendsto_filter inf_le_left hσ_pos hσ_top hopt hconv

/-- Any cluster point (accumulation point) of a sequence of global penalty minimizers with
`σ k → +∞` is a global optimal solution of the continuous relaxation RQSAP. -/
theorem theorem2_cluster_pt [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} {z : (Σ i, κ i) → ℝ}
    (hσ_pos : ∀ k, 0 < σ k) (hσ_top : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (hopt : ∀ k, IsPenaltyOptimal a B (σ k) (x (k + 1)))
    (hz : MapClusterPt z Filter.atTop x) :
    IsRelaxationOptimal a B z := by
  have hne : (Filter.atTop ⊓ Filter.comap x (𝓝 z)).NeBot :=
    neBot_atTop_inf_comap_of_mapClusterPt hz
  exact isRelaxationOptimal_of_tendsto_filter inf_le_left hσ_pos hσ_top hopt
    (Filter.tendsto_comap.mono_left inf_le_right)

/-- Direct corollary for geometric penalty schedules: any cluster point of a penalty-minimizer
sequence under a geometric schedule `IsGeometricPenaltySeq σ₀ ρ σ` is globally optimal for
the continuous relaxation RQSAP. -/
theorem theorem2_of_isGeometricPenaltySeq [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ₀ ρ : ℝ} {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} {z : (Σ i, κ i) → ℝ}
    (hgeom : IsGeometricPenaltySeq σ₀ ρ σ)
    (hx : IsPenaltyMinimizerSeq a B σ x)
    (hz : MapClusterPt z Filter.atTop x) :
    IsRelaxationOptimal a B z :=
  theorem2_cluster_pt hgeom.pos hgeom.tendsto_atTop hx.isPenaltyOptimal_succ hz

private lemma quad_penalty_term_sq_ge {σ nm a s : ℝ}
    (hnm : 0 ≤ nm) (ha : 0 ≤ a) (hσ : 4 * nm + 4 * a + 8 ≤ σ) (hs2 : 2 ≤ s) :
    s ^ 2 ≤ (σ / 2) * (s - 1) ^ 2 - (nm / 2) * s ^ 2 - a * s := by
  have hsub : s / 2 ≤ s - 1 := by linarith
  have hsq_half : s ^ 2 / 4 ≤ (s - 1) ^ 2 := by
    have := sq_le_sq' (by linarith) hsub
    linarith
  have hp1 : (σ / 8) * s ^ 2 ≤ (σ / 2) * (s - 1) ^ 2 := by nlinarith
  have hp3 : a * s ≤ (a / 2) * s ^ 2 := by
    have hlin_sq : s ≤ s ^ 2 / 2 := by nlinarith
    nlinarith
  have hcoef : 1 ≤ σ / 8 - nm / 2 - a / 2 := by linarith
  have hsq_pos : 0 ≤ s ^ 2 := sq_nonneg s
  have h1 : s ^ 2 ≤ (σ / 8 - nm / 2 - a / 2) * s ^ 2 := by nlinarith
  linarith

private lemma quad_penalty_term_lower {σ nm a s : ℝ}
    (hnm : 0 ≤ nm) (ha : 0 ≤ a) (hs : 0 ≤ s) (hσ : 4 * nm + 4 * a + 8 ≤ σ) :
    -(2 * nm + 2 * a) ≤ (σ / 2) * (s - 1) ^ 2 - (nm / 2) * s ^ 2 - a * s := by
  by_cases hs2 : s ≤ 2
  · have hp1 : 0 ≤ (σ / 2) * (s - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hsq4 : s ^ 2 ≤ 4 := by nlinarith
    have hp2 : (nm / 2) * s ^ 2 ≤ 2 * nm := by nlinarith
    have hp3 : a * s ≤ 2 * a := by nlinarith
    linarith
  · have hsq_ge := quad_penalty_term_sq_ge hnm ha hσ (not_le.mp hs2).le
    have hsq_nn : 0 ≤ s ^ 2 := sq_nonneg s
    linarith

/-- Any penalty-minimizer sequence admits at least one cluster point `z`, and every such cluster
point is globally optimal for the continuous relaxation RQSAP. -/
theorem exists_mapClusterPt_isRelaxationOptimal [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ}
    (hseq : IsPenaltyMinimizerSeq a B σ x) :
    ∃ z, MapClusterPt z Filter.atTop x ∧ IsRelaxationOptimal a B z := by
  classical
  obtain ⟨y₀, hy₀⟩ := nonempty_relaxationFeasibleSet (ι := ι) (κ := κ)
  let M : ℝ := ∑ p, ∑ q, |B p q|
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ abs_nonneg _
  have hB : ∀ p q, |B p q| ≤ M := fun p q ↦
    le_trans (Finset.single_le_sum (fun r _ ↦ abs_nonneg (B p r)) (Finset.mem_univ q))
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg (B r s))
        (Finset.mem_univ p))
  let A : ℝ := ∑ p, |a p|
  have hA : 0 ≤ A := Finset.sum_nonneg fun p _ ↦ abs_nonneg _
  have ha : ∀ p, |a p| ≤ A := fun p ↦
    Finset.single_le_sum (fun q _ ↦ abs_nonneg (a q)) (Finset.mem_univ p)
  let n : ℝ := (Fintype.card ι : ℝ)
  have hnm : 0 ≤ n * M := mul_nonneg (Nat.cast_nonneg _) hM
  let C : ℝ := qsapObj a B y₀
  let K0 : ℝ := 2 * (n * M) + 2 * A
  let R : ℝ := max 2 (|C| + n * K0 + 1)
  let thresh : ℝ := 4 * (n * M) + 4 * A + 8
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (hseq.sigma_tendsto_atTop.eventually (Filter.eventually_ge_atTop thresh))
  let box : Set ((Σ i, κ i) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 R
  have hev_box : ∀ᶠ k in Filter.atTop, x k ∈ box := by
    rw [Filter.eventually_atTop]
    refine ⟨k₀ + 1, fun k hk p _ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show k₀ + 1 + m = (k₀ + m) + 1 by omega]
    have hopt := hseq.isPenaltyOptimal_succ (k₀ + m)
    refine ⟨hopt.isPenaltyFeasible.nonneg p, ?_⟩
    have hpen_le : penaltyObj a B (σ (k₀ + m)) (x ((k₀ + m) + 1)) ≤ C := by
      have h1 := hopt.le_of_isPenaltyFeasible hy₀.isPenaltyFeasible
      rwa [penaltyObj_eq_qsapObj_of_isRelaxationFeasible a B (σ (k₀ + m)) hy₀] at h1
    have hlb := penaltyObj_lower_bound a B (σ := σ (k₀ + m)) hM hB ha hopt.isPenaltyFeasible
    have hσm : thresh ≤ σ (k₀ + m) := hk₀ (k₀ + m) (by omega)
    let s : ι → ℝ := fun i ↦ ∑ r, x ((k₀ + m) + 1) ⟨i, r⟩
    have hs_nn : ∀ i, 0 ≤ s i := fun i ↦
      Finset.sum_nonneg fun r _ ↦ hopt.isPenaltyFeasible.nonneg ⟨i, r⟩
    have hsi_le : s p.1 ≤ R := by
      by_contra hgt
      rw [not_le] at hgt
      have hsq_ge := quad_penalty_term_sq_ge hnm hA hσm (lt_of_le_of_lt (le_max_left _ _) hgt).le
      have hsq_gt : |C| + n * K0 < (s p.1) ^ 2 := by
        have hR2 : |C| + n * K0 + 1 ≤ R := le_max_right _ _
        have h1 : |C| + n * K0 < s p.1 := by linarith
        have h2 : 2 ≤ s p.1 := (lt_of_le_of_lt (le_max_left _ _) hgt).le
        nlinarith
      have hrest : -((n - 1) * K0) ≤
          ∑ j ∈ Finset.univ.erase p.1,
            ((σ (k₀ + m) / 2) * (s j - 1) ^ 2 - (n * M / 2) * (s j) ^ 2 - A * s j) := by
        have hsum_le := Finset.sum_le_sum (s := Finset.univ.erase p.1) (f := fun _ ↦ -K0)
          (g := fun j ↦ (σ (k₀ + m) / 2) * (s j - 1) ^ 2 - (n * M / 2) * (s j) ^ 2 - A * s j)
          fun j _ ↦ quad_penalty_term_lower hnm hA (hs_nn j) hσm
        have hcard : ((Finset.univ.erase p.1 : Finset ι).card : ℝ) = n - 1 := by
          dsimp [n]
          rw [Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ,
            Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨p.1⟩)]
          norm_num
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_le
        linarith
      have hsum_eq_lb :
          (∑ i : ι, ((σ (k₀ + m) / 2) * (s i - 1) ^ 2 - (n * M / 2) * (s i) ^ 2 - A * s i)) =
          ∑ i : ι, (((σ (k₀ + m) - (Fintype.card ι : ℝ) * M) / 2) * (s i) ^ 2 -
            (σ (k₀ + m) + A) * s i + σ (k₀ + m) / 2) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [n]; ring
      have hsum_gt : C < ∑ i : ι,
          (((σ (k₀ + m) - (Fintype.card ι : ℝ) * M) / 2) * (s i) ^ 2 -
            (σ (k₀ + m) + A) * s i + σ (k₀ + m) / 2) := by
        rw [← hsum_eq_lb, ← Finset.add_sum_erase Finset.univ
          (fun i ↦ (σ (k₀ + m) / 2) * (s i - 1) ^ 2 - (n * M / 2) * (s i) ^ 2 - A * s i)
          (Finset.mem_univ p.1)]
        linarith [le_abs_self C]
      exact absurd (lt_of_lt_of_le hsum_gt (le_trans hlb hpen_le)) (lt_irrefl C)
    exact le_trans
      (Finset.single_le_sum (fun r _ ↦ hopt.isPenaltyFeasible.nonneg ⟨p.1, r⟩)
        (Finset.mem_univ p.2))
      hsi_le
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨z, _, hz_cl⟩ := hbox_compact.exists_clusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev_box))
  exact ⟨z, hz_cl, theorem2_cluster_pt hseq.sigma_pos hseq.sigma_tendsto_atTop
    hseq.isPenaltyOptimal_succ hz_cl⟩

end Convergence

/-! ### 2. Support and Argmax Identification -/

section SupportAndArgmaxIdentification

variable {ι : Type*} {κ : ι → Type*}

/-- Global argmax equality `argmaxSupport x = posSupport y` holds if and only if each blockwise
argmax equals the corresponding blockwise positive support. -/
theorem argmaxSupport_eq_posSupport_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {x y : (Σ i, κ i) → ℝ} :
    argmaxSupport x = posSupport y ↔ ∀ i, blockArgmax x i = blockPosSupport y i := by
  constructor
  · intro h i
    ext r
    have hp := Finset.ext_iff.mp h ⟨i, r⟩
    simpa [mem_argmaxSupport_iff, mem_posSupport_iff, mem_blockPosSupport_iff] using hp
  · intro h
    ext ⟨i, r⟩
    have hr := Finset.ext_iff.mp (h i) r
    simpa [mem_argmaxSupport_iff, mem_posSupport_iff, mem_blockPosSupport_iff] using hr

/-- Global argmax equality `argmaxSupport x = argmaxSupport y` holds if and only if every block
has the same argmax set. -/
theorem argmaxSupport_eq_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {x y : (Σ i, κ i) → ℝ} :
    argmaxSupport x = argmaxSupport y ↔ ∀ i, blockArgmax x i = blockArgmax y i := by
  constructor
  · intro h i
    ext r
    have hp := Finset.ext_iff.mp h ⟨i, r⟩
    simpa [mem_argmaxSupport_iff] using hp
  · intro h
    ext ⟨i, r⟩
    have hr := Finset.ext_iff.mp (h i) r
    simpa [mem_argmaxSupport_iff] using hr

/-- If a relaxation-optimal vector `z` has sparsity `l0Norm z = Fintype.card ι` and a sequence
`x` converges to `z` along an index set `K`, then `z` is QSAP-optimal and for all sufficiently
large `k ∈ K`, `argmaxSupport (x k) = posSupport z`. -/
theorem theorem3_i [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ}
    (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (hz : IsRelaxationOptimal a B z) (hl0 : l0Norm z = Fintype.card ι) :
    IsQSAPOptimal a B z ∧
      ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k, k₀ ≤ k → k ∈ K → argmaxSupport (x k) = posSupport z := by
  classical
  have hz_qsap : IsQSAPFeasible z :=
    isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mpr ⟨hz.isRelaxationFeasible, hl0⟩
  have hz_opt : IsQSAPOptimal a B z :=
    ⟨hz_qsap, fun y hy ↦ hz.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩
  choose r_sel hr_eq hr_uniq using fun i ↦ hz_qsap.existsUnique_eq_one i
  have hzero_other : ∀ i (s : κ i), s ≠ r_sel i → z ⟨i, s⟩ = 0 := by
    intro i s hne
    rcases hz_qsap.eq_zero_or_eq_one i s with h0 | h1
    · exact h0
    · exact absurd (hr_uniq i s h1) hne
  have hev_block : ∀ i : ι,
      ∀ᶠ k in Filter.atTop ⊓ Filter.principal K,
        (1 / 2 : ℝ) < x k ⟨i, r_sel i⟩ ∧ ∀ s : κ i, s ≠ r_sel i → x k ⟨i, s⟩ < 1 / 2 := by
    intro i
    have hmain : ∀ᶠ k in Filter.atTop ⊓ Filter.principal K, (1 / 2 : ℝ) < x k ⟨i, r_sel i⟩ := by
      have htend := (continuous_apply (⟨i, r_sel i⟩ : Σ j, κ j)).continuousAt.tendsto.comp hconv
      exact htend.eventually (lt_mem_nhds (by rw [hr_eq i]; norm_num))
    have hother : ∀ s : κ i,
        ∀ᶠ k in Filter.atTop ⊓ Filter.principal K, s ≠ r_sel i → x k ⟨i, s⟩ < 1 / 2 := by
      intro s
      by_cases hne : s = r_sel i
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hne h
      · have htend := (continuous_apply (⟨i, s⟩ : Σ j, κ j)).continuousAt.tendsto.comp hconv
        have hlt := htend.eventually
          (gt_mem_nhds (by rw [hzero_other i s hne]; norm_num : z ⟨i, s⟩ < 1 / 2))
        exact hlt.mono fun _ h _ ↦ h
    exact hmain.and (Filter.eventually_all.mpr hother)
  have hev_all : ∀ᶠ k in Filter.atTop ⊓ Filter.principal K,
      ∀ i : ι, (1 / 2 : ℝ) < x k ⟨i, r_sel i⟩ ∧ ∀ s : κ i, s ≠ r_sel i → x k ⟨i, s⟩ < 1 / 2 :=
    Filter.eventually_all.mpr hev_block
  rw [eventually_atTop_inf_principal_iff] at hev_all
  obtain ⟨k₀, hk₀⟩ := hev_all
  refine ⟨hz_opt, max k₀ 1, by positivity, fun k hk hkK ↦ ?_⟩
  have hk' := hk₀ k (le_trans (le_max_left _ _) hk) hkK
  rw [argmaxSupport_eq_posSupport_iff]
  intro i
  obtain ⟨hgt, hlt⟩ := hk' i
  ext r
  rw [mem_blockArgmax_iff, mem_blockPosSupport_iff]
  constructor
  · intro hmax
    by_cases hreq : r = r_sel i
    · rw [hreq, hr_eq i]
      norm_num
    · have h1 := hmax (r_sel i)
      have h2 := hlt r hreq
      linarith
  · intro hpos s
    have hreq : r = r_sel i := by
      by_contra hne
      rw [hzero_other i r hne] at hpos
      exact absurd hpos (by norm_num)
    subst hreq
    by_cases hseq : s = r_sel i
    · subst hseq; rfl
    · exact le_trans (hlt s hseq).le hgt.le

private lemma eventually_blockArgmax_subset_of_tendsto [∀ i, Fintype (κ i)]
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ}
    (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (i : ι) :
    ∀ᶠ k in Filter.atTop ⊓ Filter.principal K, blockArgmax (x k) i ⊆ blockArgmax z i := by
  have hpair : ∀ r s : κ i, z ⟨i, r⟩ < z ⟨i, s⟩ →
      ∀ᶠ k in Filter.atTop ⊓ Filter.principal K, x k ⟨i, r⟩ < x k ⟨i, s⟩ := by
    intro r s hrs
    have htr := (continuous_apply (⟨i, r⟩ : Σ j, κ j)).continuousAt.tendsto.comp hconv
    have hts := (continuous_apply (⟨i, s⟩ : Σ j, κ j)).continuousAt.tendsto.comp hconv
    have hdiff := hts.sub htr
    exact (hdiff.eventually (lt_mem_nhds (sub_pos.mpr hrs))).mono fun _ h ↦ sub_pos.mp h
  have hall : ∀ᶠ k in Filter.atTop ⊓ Filter.principal K,
      ∀ r s : κ i, z ⟨i, r⟩ < z ⟨i, s⟩ → x k ⟨i, r⟩ < x k ⟨i, s⟩ := by
    refine Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun s ↦ ?_
    by_cases hrs : z ⟨i, r⟩ < z ⟨i, s⟩
    · exact (hpair r s hrs).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hrs
  refine hall.mono fun k hk r hr ↦ ?_
  rw [mem_blockArgmax_iff] at hr ⊢
  intro s
  by_contra hgt
  push Not at hgt
  exact absurd (hk r s hgt) (not_lt.mpr (hr s))

private lemma blockArgmax_subset_blockPosSupport_of_isRelaxationFeasible [∀ i, Fintype (κ i)]
    {z : (Σ i, κ i) → ℝ} (hz : IsRelaxationFeasible z) (i : ι) :
    blockArgmax z i ⊆ blockPosSupport z i := by
  intro r hr
  rw [mem_blockArgmax_iff] at hr
  rw [mem_blockPosSupport_iff]
  obtain ⟨s, hs⟩ := hz.blockPosSupport_nonempty i
  rw [mem_blockPosSupport_iff] at hs
  exact lt_of_lt_of_le hs (hr s)

/-- Unique-argmax support identification: if `B` is symmetric and block-hollow, `x` converges
to a relaxation-optimal vector `z` along `K`, and every block of `z` has a unique maximizer
(`|J_i(z)| = 1`), then there exist `k₀ > 0` and a QSAP-optimal solution `xStar` such that
`argmaxSupport (x k) = posSupport xStar` for all `k ≥ k₀` in `K`. -/
theorem theorem3_ii [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ}
    (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (hz : IsRelaxationOptimal a B z)
    (huniq : ∀ i, (blockArgmax z i).card = 1) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ xStar, IsQSAPOptimal a B xStar ∧
      ∀ k, k₀ ≤ k → k ∈ K → argmaxSupport (x k) = posSupport xStar := by
  classical
  have hne_block : ∀ i, Nonempty (κ i) := fun i ↦
    ⟨(hz.isRelaxationFeasible.blockPosSupport_nonempty i).choose⟩
  choose sel hsel_eq using fun i ↦ Finset.card_eq_one.mp (huniq i)
  have hsel_mem : ∀ i, sel i ∈ blockPosSupport z i := fun i ↦
    blockArgmax_subset_blockPosSupport_of_isRelaxationFeasible hz.isRelaxationFeasible i
      (by rw [hsel_eq i]; exact Finset.mem_singleton_self _)
  obtain ⟨-, hqsap_opt, -⟩ := isQSAPOptimal_of_blockChoice hsym hhol hz sel hsel_mem
  have hev_sub : ∀ᶠ k in Filter.atTop ⊓ Filter.principal K,
      ∀ i : ι, blockArgmax (x k) i ⊆ blockArgmax z i :=
    Filter.eventually_all.mpr fun i ↦ eventually_blockArgmax_subset_of_tendsto hconv i
  rw [eventually_atTop_inf_principal_iff] at hev_sub
  obtain ⟨k₀, hk₀⟩ := hev_sub
  refine ⟨max k₀ 1, by positivity, basisVec sel, hqsap_opt, fun k hk hkK ↦ ?_⟩
  rw [argmaxSupport_eq_posSupport_iff]
  intro i
  have hsub : blockArgmax (x k) i ⊆ {sel i} := by
    rw [← hsel_eq i]
    exact hk₀ k (le_trans (le_max_left _ _) hk) hkK i
  have hne_arg : (blockArgmax (x k) i).Nonempty := blockArgmax_nonempty (x k) i
  have hblock_eq : blockArgmax (x k) i = {sel i} := by
    obtain ⟨r, hr⟩ := hne_arg
    have hreq : r = sel i := Finset.mem_singleton.mp (hsub hr)
    subst hreq
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hr)
  have hpos_eq : blockPosSupport (basisVec sel) i = {sel i} := by
    ext r
    simp only [mem_blockPosSupport_iff, basisVec_apply, Finset.mem_singleton]
    constructor
    · intro hpos
      by_contra hne
      simp [hne] at hpos
    · rintro rfl
      simp
  rw [hblock_eq, hpos_eq]

/-- Sharp inclusion repair for the general (possibly tied-argmax) regime: under symmetry and
block-hollowness of `B`, whenever `x` converges to a relaxation-optimal vector `z` along an
infinite index set `K`, there exist an infinite subset `K' ⊆ K`, `k₀ > 0`, and a QSAP-optimal
solution `xStar` such that `posSupport xStar ⊆ argmaxSupport (x k)` for all `k ≥ k₀` in `K'`. -/
theorem theorem3_iii_subset_repair [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ}
    (hK : K.Infinite)
    (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (hz : IsRelaxationOptimal a B z) :
    ∃ K' ⊆ K, K'.Infinite ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ xStar,
      IsQSAPOptimal a B xStar ∧ ∀ k, k₀ ≤ k → k ∈ K' → posSupport xStar ⊆ argmaxSupport (x k) := by
  classical
  have hne_block : ∀ i, Nonempty (κ i) := fun i ↦
    ⟨(hz.isRelaxationFeasible.blockPosSupport_nonempty i).choose⟩
  have hev_sub : ∀ᶠ k in Filter.atTop ⊓ Filter.principal K,
      ∀ i : ι, blockArgmax (x k) i ⊆ blockArgmax z i :=
    Filter.eventually_all.mpr fun i ↦ eventually_blockArgmax_subset_of_tendsto hconv i
  rw [eventually_atTop_inf_principal_iff] at hev_sub
  obtain ⟨k₀, hk₀⟩ := hev_sub
  let k₁ : ℕ := max k₀ 1
  let K_tail : Set ℕ := K \ {k : ℕ | k < k₁}
  have hK_tail_inf : K_tail.Infinite := hK.sdiff (Set.finite_lt_nat k₁)
  have hK_tail_inf_inst : Infinite K_tail := hK_tail_inf.to_subtype
  let pick : K_tail → ((i : ι) → κ i) := fun k i ↦ (blockArgmax_nonempty (x k.1) i).choose
  have hpick_mem : ∀ (k : K_tail) (i : ι), pick k i ∈ blockArgmax (x k.1) i :=
    fun k i ↦ (blockArgmax_nonempty (x k.1) i).choose_spec
  obtain ⟨sel, hsel_inf⟩ := @Finite.exists_infinite_fiber K_tail ((i : ι) → κ i)
    hK_tail_inf_inst _ pick
  let K' : Set ℕ := {k : ℕ | ∃ hk : k ∈ K_tail, pick ⟨k, hk⟩ = sel}
  have hK'_sub : K' ⊆ K := fun _ ⟨hk, _⟩ ↦ hk.1
  have hK'_inf : K'.Infinite := by
    let embed : (pick ⁻¹' {sel}) → ℕ := fun u ↦ u.1.1
    have hinj : Function.Injective embed := fun u v h ↦ Subtype.ext (Subtype.ext h)
    have hrange : Set.range embed = K' := by
      ext k
      simp only [Set.mem_range, K', Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨k', hk'⟩, hpick⟩, rfl⟩
        exact ⟨hk', hpick⟩
      · rintro ⟨hk, hpick⟩
        exact ⟨⟨⟨k, hk⟩, hpick⟩, rfl⟩
    have hinf_range : (Set.range embed).Infinite :=
      @Set.infinite_range_of_injective (pick ⁻¹' {sel}) ℕ hsel_inf embed hinj
    rwa [hrange] at hinf_range
  have hsel_in_tail : ∀ k ∈ K', k₁ ≤ k ∧ k ∈ K ∧ ∀ i, sel i ∈ blockArgmax (x k) i := by
    rintro k ⟨hk_tail, hpick⟩
    refine ⟨not_lt.mp hk_tail.2, hk_tail.1, fun i ↦ ?_⟩
    rw [← hpick]
    exact hpick_mem ⟨k, hk_tail⟩ i
  obtain ⟨kwit, hkwit_mem⟩ := hK'_inf.nonempty
  obtain ⟨hkwit_ge, hkwit_K, hkwit_pick⟩ := hsel_in_tail kwit hkwit_mem
  have hsel_z : ∀ i, sel i ∈ blockPosSupport z i := fun i ↦
    blockArgmax_subset_blockPosSupport_of_isRelaxationFeasible hz.isRelaxationFeasible i
      (hk₀ kwit (le_trans (le_max_left _ _) hkwit_ge) hkwit_K i (hkwit_pick i))
  obtain ⟨-, hqsap_opt, -⟩ := isQSAPOptimal_of_blockChoice hsym hhol hz sel hsel_z
  refine ⟨K', hK'_sub, hK'_inf, k₁, by positivity, basisVec sel, hqsap_opt, ?_⟩
  intro k _ hkK' ⟨i, r⟩ hp
  rw [mem_posSupport_iff, basisVec_apply] at hp
  by_cases hrs : r = sel i
  · subst hrs
    rw [mem_argmaxSupport_iff]
    exact (hsel_in_tail k hkK').2.2 i
  · simp [hrs] at hp

/-- Necessary and sufficient condition for full argmax-support equality along a subsequence: under
symmetry and block-hollowness of `B`, when `x` converges to a relaxation-optimal `z` along `K`,
there exist an infinite subsequence `K' ⊆ K`, `k₀ > 0`, and a QSAP-optimal `xStar` with
`argmaxSupport (x k) = posSupport xStar` for all `k ≥ k₀` in `K'` if and only if every block of
`x k` has a unique argmax infinitely often in `K`. -/
theorem theorem3_iii_eq_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ}
    (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (hz : IsRelaxationOptimal a B z) :
    (∃ K' ⊆ K, K'.Infinite ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ xStar,
        IsQSAPOptimal a B xStar ∧
          ∀ k, k₀ ≤ k → k ∈ K' → argmaxSupport (x k) = posSupport xStar) ↔
      {k ∈ K | ∀ i, (blockArgmax (x k) i).card = 1}.Infinite := by
  classical
  constructor
  · rintro ⟨K', hK'_sub, hK'_inf, k₀, -, xStar, hxStar, heq⟩
    have hK'_tail : (K' \ {k : ℕ | k < k₀}).Infinite := hK'_inf.sdiff (Set.finite_lt_nat k₀)
    refine hK'_tail.mono fun k hk ↦ ?_
    have hkK' : k ∈ K' := hk.1
    have hk_ge : k₀ ≤ k := not_lt.mp hk.2
    refine ⟨hK'_sub hkK', fun i ↦ ?_⟩
    have hblock := (argmaxSupport_eq_posSupport_iff.mp (heq k hk_ge hkK')) i
    rw [hblock]
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := hxStar.isQSAPFeasible.existsUnique_eq_one i
    have hpos_eq : blockPosSupport xStar i = {r₀} := by
      ext r
      rw [mem_blockPosSupport_iff, Finset.mem_singleton]
      constructor
      · intro hr
        rcases hxStar.isQSAPFeasible.eq_zero_or_eq_one i r with h0 | h1
        · linarith
        · exact hr₀_uniq r h1
      · rintro rfl
        linarith
    rw [hpos_eq, Finset.card_singleton]
  · intro huniq_inf
    let K_u : Set ℕ := {k ∈ K | ∀ i, (blockArgmax (x k) i).card = 1}
    have hconv_u : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K_u) (𝓝 z) :=
      hconv.mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr fun _ h ↦ h.1))
    obtain ⟨K', hK'_sub_u, hK'_inf, k₀, hk₀, xStar, hxStar, hsub⟩ :=
      theorem3_iii_subset_repair hsym hhol huniq_inf hconv_u hz
    refine ⟨K', hK'_sub_u.trans fun _ h ↦ h.1, hK'_inf, k₀, hk₀, xStar, hxStar, ?_⟩
    intro k hk hkK'
    rw [argmaxSupport_eq_posSupport_iff]
    intro i
    have hsub_i : blockPosSupport xStar i ⊆ blockArgmax (x k) i := by
      intro r hr
      have hmem : (⟨i, r⟩ : Σ j, κ j) ∈ posSupport xStar := by
        rw [mem_posSupport_iff]
        exact mem_blockPosSupport_iff.mp hr
      exact mem_argmaxSupport_iff.mp (hsub k hk hkK' hmem)
    have hcard_x : (blockArgmax (x k) i).card = 1 := (hK'_sub_u hkK').2 i
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := hxStar.isQSAPFeasible.existsUnique_eq_one i
    have hpos_eq : blockPosSupport xStar i = {r₀} := by
      ext r
      rw [mem_blockPosSupport_iff, Finset.mem_singleton]
      constructor
      · intro hr
        rcases hxStar.isQSAPFeasible.eq_zero_or_eq_one i r with h0 | h1
        · linarith
        · exact hr₀_uniq r h1
      · rintro rfl
        linarith
    have hcard_pos : (blockPosSupport xStar i).card = 1 := by
      rw [hpos_eq, Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub_i (by omega)).symm

/-- If `x` converges along an infinite index set `K` to a relaxation-optimal vector `z` and
`l0Norm (x k) = Fintype.card ι` holds for all `k ≥ k₀` in `K`, then `z` is QSAP-optimal and
there exists `k₁ ≥ k₀` such that `posSupport (x k) = posSupport z` for all `k ≥ k₁` in `K`. -/
theorem theorem4 [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ} {k₀ : ℕ}
    (hK : K.Infinite) (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (hz : IsRelaxationOptimal a B z)
    (hk0 : ∀ k, k₀ ≤ k → k ∈ K → l0Norm (x k) = Fintype.card ι) :
    IsQSAPOptimal a B z ∧
      ∃ k₁ : ℕ, k₀ ≤ k₁ ∧ ∀ k, k₁ ≤ k → k ∈ K → posSupport (x k) = posSupport z := by
  have hev_sub : ∀ᶠ k in Filter.atTop ⊓ Filter.principal K, posSupport z ⊆ posSupport (x k) := by
    have hmem : ∀ p : Σ i, κ i,
        ∀ᶠ k in Filter.atTop ⊓ Filter.principal K, p ∈ posSupport z → 0 < x k p := by
      intro p
      by_cases hp : p ∈ posSupport z
      · have hp' : 0 < z p := mem_posSupport_iff.mp hp
        have htend := (continuous_apply p).continuousAt.tendsto.comp hconv
        exact (htend.eventually (lt_mem_nhds hp')).mono fun _ h _ ↦ h
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
    exact (Filter.eventually_all.mpr hmem).mono fun k hk p hp ↦ by
      rw [mem_posSupport_iff]
      exact hk p hp
  rw [eventually_atTop_inf_principal_iff] at hev_sub
  obtain ⟨k', hk'⟩ := hev_sub
  let k₁ : ℕ := max k₀ k'
  have hz_card_ge : Fintype.card ι ≤ (posSupport z).card := by
    rw [card_posSupport_eq_l0Norm fun p ↦ hz.isRelaxationFeasible.nonneg p.1 p.2]
    exact hz.isRelaxationFeasible.l0Norm_ge
  have hcard_and_eq : ∀ k, k₁ ≤ k → k ∈ K →
      (posSupport z).card = Fintype.card ι ∧ posSupport (x k) = posSupport z := by
    intro k hk hkK
    have hsub1 : posSupport z ⊆ posSupport (x k) :=
      hk' k (le_trans (le_max_right _ _) hk) hkK
    have hsub2 : posSupport (x k) ⊆ Finset.univ.filter (fun p ↦ x k p ≠ 0) := by
      intro p hp
      rw [mem_posSupport_iff] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.ne'⟩
    have hc1 : (posSupport z).card ≤ (posSupport (x k)).card := Finset.card_le_card hsub1
    have hc2 : (posSupport (x k)).card ≤ l0Norm (x k) := by
      rw [l0Norm_def]
      exact Finset.card_le_card hsub2
    have hl0k : l0Norm (x k) = Fintype.card ι :=
      hk0 k (le_trans (le_max_left _ _) hk) hkK
    have hz_eq : (posSupport z).card = Fintype.card ι := by omega
    have hxk_eq : (posSupport (x k)).card ≤ (posSupport z).card := by omega
    exact ⟨hz_eq, (Finset.eq_of_subset_of_card_le hsub1 hxk_eq).symm⟩
  obtain ⟨k_wit, hk_wit_K, hk_wit_gt⟩ := hK.exists_gt k₁
  have hz_card : (posSupport z).card = Fintype.card ι :=
    (hcard_and_eq k_wit hk_wit_gt.le hk_wit_K).1
  have hz_l0 : l0Norm z = Fintype.card ι := by
    rw [← card_posSupport_eq_l0Norm fun p ↦ hz.isRelaxationFeasible.nonneg p.1 p.2, hz_card]
  have hz_qsap : IsQSAPFeasible z :=
    isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mpr ⟨hz.isRelaxationFeasible, hz_l0⟩
  have hz_opt : IsQSAPOptimal a B z :=
    ⟨hz_qsap, fun y hy ↦ hz.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩
  exact ⟨hz_opt, k₁, le_max_left _ _, fun k hk hkK ↦ (hcard_and_eq k hk hkK).2⟩

/-- Under the sparsity stabilization assumption `l0Norm (x k) = Fintype.card ι` for `k ≥ k₀` in
`K`, eventually `zeroSupport (x k) = zeroSupport z` and `argmaxSupport (x k) = posSupport z` also
hold along `K`. -/
theorem theorem4_supports [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {x : ℕ → (Σ i, κ i) → ℝ} {K : Set ℕ} {z : (Σ i, κ i) → ℝ} {k₀ : ℕ}
    (hK : K.Infinite) (hconv : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z))
    (hz : IsRelaxationOptimal a B z)
    (hk0 : ∀ k, k₀ ≤ k → k ∈ K → l0Norm (x k) = Fintype.card ι) :
    ∃ k₁ : ℕ, k₀ ≤ k₁ ∧ ∀ k, k₁ ≤ k → k ∈ K →
      posSupport (x k) = posSupport z ∧ zeroSupport (x k) = zeroSupport z ∧
        argmaxSupport (x k) = posSupport z := by
  obtain ⟨hz_opt, k₁, hk₁, hpos⟩ := theorem4 hK hconv hz hk0
  refine ⟨k₁, hk₁, fun k hk hkK ↦ ?_⟩
  have hpos_k : posSupport (x k) = posSupport z := hpos k hk hkK
  have hsub_ne : posSupport (x k) ⊆ Finset.univ.filter (fun p ↦ x k p ≠ 0) :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, (mem_posSupport_iff.mp hp).ne'⟩
  have hcard_pos : (posSupport (x k)).card = l0Norm (x k) := by
    rw [hpos_k, card_posSupport_eq_l0Norm fun p ↦ hz.isRelaxationFeasible.nonneg p.1 p.2,
      hk0 k (le_trans hk₁ hk) hkK]
    exact (isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mp hz_opt.isQSAPFeasible).2
  have hne_eq : posSupport (x k) = Finset.univ.filter (fun p ↦ x k p ≠ 0) :=
    Finset.eq_of_subset_of_card_le hsub_ne (by rw [l0Norm_def] at hcard_pos; exact hcard_pos.ge)
  have hx_nn : ∀ p, 0 ≤ x k p := fun p ↦ by
    by_contra hlt
    have hp_ne : p ∈ Finset.univ.filter (fun q ↦ x k q ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (not_le.mp hlt).ne⟩
    rw [← hne_eq, mem_posSupport_iff] at hp_ne
    linarith [not_le.mp hlt]
  have hzero_k : zeroSupport (x k) = zeroSupport z := by
    ext p
    have hmem : 0 < x k p ↔ 0 < z p := by
      simpa only [mem_posSupport_iff] using Finset.ext_iff.mp hpos_k p
    simp only [mem_zeroSupport_iff]
    constructor
    · intro hx0
      by_contra hz0
      linarith [hmem.mpr (lt_of_le_of_ne (hz.isRelaxationFeasible.nonneg p.1 p.2) (Ne.symm hz0))]
    · intro hz0
      by_contra hx0
      linarith [hmem.mp (lt_of_le_of_ne (hx_nn p) (Ne.symm hx0))]
  have harg_k : argmaxSupport (x k) = posSupport z := by
    rw [← hpos_k, argmaxSupport_eq_posSupport_iff]
    intro i
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := hz_opt.isQSAPFeasible.existsUnique_eq_one i
    have hx_pos0 : 0 < x k ⟨i, r₀⟩ := by
      have hz_mem : (⟨i, r₀⟩ : Σ j, κ j) ∈ posSupport z := by
        rw [mem_posSupport_iff, hr₀]; norm_num
      rw [← hpos_k, mem_posSupport_iff] at hz_mem
      exact hz_mem
    have hx_zero_other : ∀ s : κ i, s ≠ r₀ → x k ⟨i, s⟩ = 0 := fun s hne ↦ by
      have hz0 : z ⟨i, s⟩ = 0 :=
        (hz_opt.isQSAPFeasible.eq_zero_or_eq_one i s).resolve_right fun h1 ↦ hne (hr₀_uniq s h1)
      simpa [hz0] using Finset.ext_iff.mp hzero_k ⟨i, s⟩
    ext r
    rw [mem_blockArgmax_iff, mem_blockPosSupport_iff]
    constructor
    · intro hmax
      by_cases hreq : r = r₀
      · rwa [hreq]
      · have hle := hmax r₀; rw [hx_zero_other r hreq] at hle; linarith
    · intro hpos s
      have hreq : r = r₀ := by
        by_contra hne; rw [hx_zero_other r hne] at hpos; exact absurd hpos (by norm_num)
      rw [hreq]
      by_cases hseq : s = r₀
      · rw [hseq]
      · rw [hx_zero_other s hseq]; exact hx_pos0.le
  exact ⟨hpos_k, hzero_k, harg_k⟩

end SupportAndArgmaxIdentification

end Papers.arxiv_2308_00360

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Attractor for minimal
   iterated function systems", arXiv:2303.12349, https://arxiv.org/abs/2303.12349. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12349.Defs

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Attractors and Hyperspace Equicontinuity for Forward Minimal Iterated Function Systems

Singleton and global equicontinuity of Hutchinson iterates, uniform hitting-time bounds for open
trapping neighborhoods and metric balls, global Hausdorff attraction of the whole phase space, and
non-contractive / non-equicontinuous `unitInterval` witnesses from Section 2 of Aliasghar
Sarizadeh, *Attractor for minimal iterated function systems* (`arXiv:2303.12349v1`, *Collectanea
Mathematica*, DOI `10.1007/s13348-023-00422-8`).

## Main declarations

- `Papers.arxiv_2303_12349.equicontinuousAt_iterate_hutchinsonOp_singleton`,
  `Papers.arxiv_2303_12349.continuousAt_id_hutchinsonSupDist_singleton`,
  `Papers.arxiv_2303_12349.uniformEquicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS`:
  equicontinuity of $\{F^{[n]}\}_{n \in \mathbb{N}}$ at $\{x\} \in \mathcal{K}(X)$ from pointwise
  IFS equicontinuity at $x$, continuity of
  $\mathrm{id} : (\mathcal{K}(X), d_{\mathrm{H}}) \to (\mathcal{K}(X), d_F)$ at $\{x\}$, and global
  uniform equicontinuity of $(\mathcal{K}(X), F)$ on compact metric spaces when $(X, \Phi^+)$ is
  equicontinuous.
- `Papers.arxiv_2303_12349.exists_wordLen_bound_forall_exists_mem_open`,
  `Papers.arxiv_2303_12349.exists_threshold_forall_iterate_hutchinsonOp_inter_nonempty`,
  `Papers.arxiv_2303_12349.exists_threshold_forall_iterate_hutchinsonOp_ball_nonempty`,
  `Papers.arxiv_2303_12349.exists_forall_dist_iterate_hutchinsonOp_singleton_top_lt`,
  `Papers.arxiv_2303_12349.exists_forall_dist_iterate_hutchinsonOp_top_lt`:
  bounded-word-length hitting of open sets, uniform iterate hitting of forward-invariant open sets
  and open balls around arbitrary targets, and uniform Hausdorff convergence $F^{[j]}(B) \to X$.
- `Papers.arxiv_2303_12349.isIFSAttractor_top_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.isAsymptoticallyStableIFS_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.isIFSStrictAttractor_top_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.ifsAttractorBasin_top_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.uniformEquicontinuous_iterate_hutchinsonOp_of_forall_dist_top_lt`,
  `Papers.arxiv_2303_12349.uniformEquicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS`,
Papers.arxiv_2303_12349.toTopologicalSpace_hutchinsonSupDistMetricSpace_eq_of_isForwardMinimalIFS,
  `Papers.arxiv_2303_12349.isIFSAttractor_top_and_equicontinuous_of_isForwardMinimalIFS`: global
  attraction of the whole phase space `⊤ : NonemptyCompacts X` and uniform equicontinuity of
  $(\mathcal{K}(X), F)$ for forward minimal IFSs admitting a generator with a metric attracting
  fixed point.
- `Papers.arxiv_2303_12349.isIFSAttractor_top_of_subfamily`,
  `Papers.arxiv_2303_12349.not_isHyperbolicIFS_tentFoldUnitIFS`,
  `Papers.arxiv_2303_12349.not_isQuasiSymmetricIFS_tentFoldUnitIFS`,
  `Papers.arxiv_2303_12349.isIFSAttractor_tentFoldUnitIFS_top`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_tentFoldUnitIFS`,
  `Papers.arxiv_2303_12349.dyadicTentUnitIFS`,
  `Papers.arxiv_2303_12349.isIFSSensitivePt_dyadicTentUnitIFS_zero`,
Papers.arxiv_2303_12349.exists_not_isIFSEquicontinuousPt_and_equicontinuous_iterate_hutchinsonOp:
  subfamily persistence of the whole-space attractor, non-hyperbolic / non-quasi-symmetric
  instantiation on `Papers.arxiv_2303_12349.tentFoldUnitIFS`, and a forward minimal `unitInterval`
  witness refuting the converse of singleton equicontinuity transfer.

## Source correspondence

- Section 2, Proposition `\label{4.6}` (lines 300–303):
  `Papers.arxiv_2303_12349.equicontinuousAt_iterate_hutchinsonOp_singleton`,
  `Papers.arxiv_2303_12349.continuousAt_id_hutchinsonSupDist_singleton`,
  `Papers.arxiv_2303_12349.uniformEquicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS`.
- Section 2, Example `\label{4.7}` (lines 305–337):
  `Papers.arxiv_2303_12349.isIFSAttractor_top_of_subfamily`,
  `Papers.arxiv_2303_12349.dyadicTentUnitIFS`,
  `Papers.arxiv_2303_12349.isIFSSensitivePt_dyadicTentUnitIFS_zero`,
  `Papers.arxiv_2303_12349.not_isIFSEquicontinuousPt_dyadicTentUnitIFS_zero`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_dyadicTentUnitIFS`,
Papers.arxiv_2303_12349.exists_not_isIFSEquicontinuousPt_and_equicontinuous_iterate_hutchinsonOp.
- Section 2, Eqs. `\label{minimalpro}`, `\label{forallx}` (lines 362–419):
  `Papers.arxiv_2303_12349.exists_wordLen_bound_forall_exists_mem_open`,
  `Papers.arxiv_2303_12349.exists_threshold_forall_iterate_hutchinsonOp_inter_nonempty`,
  `Papers.arxiv_2303_12349.exists_threshold_forall_iterate_hutchinsonOp_ball_nonempty`,
  `Papers.arxiv_2303_12349.exists_forall_dist_iterate_hutchinsonOp_singleton_top_lt`,
  `Papers.arxiv_2303_12349.exists_forall_dist_iterate_hutchinsonOp_top_lt`.
- Section 1, Theorem `\label{attfixed}` (`\label{p1}`–`\label{p2}`, lines 185–194) & Section 2
  proofs (lines 362–460):
  `Papers.arxiv_2303_12349.isIFSAttractor_top_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.isAsymptoticallyStableIFS_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.isIFSStrictAttractor_top_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.ifsAttractorBasin_top_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.uniformEquicontinuous_iterate_hutchinsonOp_of_forall_dist_top_lt`,
  `Papers.arxiv_2303_12349.uniformEquicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS`,
  `Papers.arxiv_2303_12349.equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS`,
Papers.arxiv_2303_12349.toTopologicalSpace_hutchinsonSupDistMetricSpace_eq_of_isForwardMinimalIFS,
  `Papers.arxiv_2303_12349.isIFSAttractor_top_and_equicontinuous_of_isForwardMinimalIFS`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_12349

open Set Filter TopologicalSpace Metric Dynamics
open scoped NNReal Topology

/-! ### 1. Singleton and global equicontinuity of Hutchinson iterates -/

section SingletonEquicontinuity

variable {ι X : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]

/-- If $x \in X$ is an equicontinuous point of $(X, \Phi^+)$, then the singleton
$\{x\} \in \mathcal{K}(X)$ is an equicontinuous point of the Hutchinson cascade
$\{F^{[n]}\}_{n \in \mathbb{N}}$ on `NonemptyCompacts X`. -/
theorem equicontinuousAt_iterate_hutchinsonOp_singleton {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) {x : X} (hx : IsIFSEquicontinuousPt w x) :
    EquicontinuousAt (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) ({x} : NonemptyCompacts X) := by
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ', hδ', hball⟩ := isIFSEquicontinuousPt_iff.mp hx (ε / 2) (half_pos hε)
  refine ⟨min δ' (ε / 2), lt_min hδ' (half_pos hε), fun K hK n ↦ ?_⟩
  have hK_mem : ∀ y ∈ (K : Set X), dist y x < δ' := fun y hy ↦ by
    have hK_dist : hausdorffDist (K : Set X) ({x} : Set X) < min δ' (ε / 2) := hK
    obtain ⟨z, hz, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hK_dist (edist_ne_top K {x})
    rw [mem_singleton_iff] at hz
    subst hz
    exact hyz.trans_le (min_le_left _ _)
  cases n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [dist_comm]
    exact (hK.trans_le (min_le_right _ _)).trans (half_lt_self hε)
  | succ m =>
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
    · intro u hu
      rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff] at hu
      obtain ⟨φ, hφ, z, hz, rfl⟩ := hu
      rw [NonemptyCompacts.mem_singleton] at hz
      subst hz
      obtain ⟨y₀, hy₀⟩ := K.nonempty
      have hφ_semi : φ ∈ ifsSemigroup w := mem_ifsSemigroup_of_mem_ifsStepSet (Nat.succ_pos m) hφ
      refine ⟨φ y₀, ?_, (hball y₀ (hK_mem y₀ hy₀) φ hφ_semi).le⟩
      rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff]
      exact ⟨φ, hφ, y₀, hy₀, rfl⟩
    · intro v hv
      rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff] at hv
      obtain ⟨φ, hφ, y, hy, rfl⟩ := hv
      have hφ_semi : φ ∈ ifsSemigroup w := mem_ifsSemigroup_of_mem_ifsStepSet (Nat.succ_pos m) hφ
      refine ⟨φ x, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff]
        exact ⟨φ, hφ, x, (NonemptyCompacts.mem_singleton x x).mpr rfl, rfl⟩
      · rw [dist_comm]
        exact (hball y (hK_mem y hy) φ hφ_semi).le

section Compact

variable [CompactSpace X]

/-- On a compact metric space $X$, if $x \in X$ is an equicontinuous point of $(X, \Phi^+)$, then
the identity map $\mathrm{id} : (\mathcal{K}(X), d_{\mathrm{H}}) \to (\mathcal{K}(X), d_F)$ is
continuous at $\{x\} \in \mathcal{K}(X)$. -/
theorem continuousAt_id_hutchinsonSupDist_singleton {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) {x : X} (hx : IsIFSEquicontinuousPt w x) :
    @ContinuousAt (NonemptyCompacts X) (NonemptyCompacts X) inferInstance
      (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace id
      ({x} : NonemptyCompacts X) :=
  (equicontinuousAt_iterate_hutchinsonOp_iff_continuousAt_id w hw {x}).mp
    (equicontinuousAt_iterate_hutchinsonOp_singleton hw hx)

/-- On a compact metric space $X$, if $(X, \Phi^+)$ is an equicontinuous IFS, then the Hutchinson
iterates $\{F^{[n]}\}_{n \in \mathbb{N}}$ are uniformly equicontinuous on `NonemptyCompacts X`. -/
theorem uniformEquicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (heq : IsEquicontinuousIFS w) :
    UniformEquicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) := by
  have hunif : UniformEquicontinuous (fun φ : ifsSemigroup w ↦ (φ : X → X)) :=
    CompactSpace.uniformEquicontinuous_of_equicontinuous
      (isEquicontinuousIFS_iff_equicontinuous.mp heq)
  rw [Metric.uniformEquicontinuous_iff] at hunif ⊢
  intro ε hε
  obtain ⟨δ', hδ', hball⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨min δ' (ε / 2), lt_min hδ' (half_pos hε), fun A B hAB n ↦ ?_⟩
  have hAB' : hausdorffDist (A : Set X) (B : Set X) < δ' := hAB.trans_le (min_le_left _ _)
  cases n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact (hAB.trans_le (min_le_right _ _)).trans (half_lt_self hε)
  | succ m =>
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
    · intro u hu
      rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff] at hu
      obtain ⟨φ, hφ, a, ha, rfl⟩ := hu
      obtain ⟨b, hb, hab⟩ := exists_dist_lt_of_hausdorffDist_lt ha hAB' (edist_ne_top A B)
      have hφ_semi : φ ∈ ifsSemigroup w := mem_ifsSemigroup_of_mem_ifsStepSet (Nat.succ_pos m) hφ
      refine ⟨φ b, ?_, (hball a b hab ⟨φ, hφ_semi⟩).le⟩
      rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff]
      exact ⟨φ, hφ, b, hb, rfl⟩
    · intro v hv
      rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff] at hv
      obtain ⟨φ, hφ, b, hb, rfl⟩ := hv
      obtain ⟨a, ha, hab⟩ := exists_dist_lt_of_hausdorffDist_lt' hb hAB' (edist_ne_top A B)
      have hφ_semi : φ ∈ ifsSemigroup w := mem_ifsSemigroup_of_mem_ifsStepSet (Nat.succ_pos m) hφ
      refine ⟨φ a, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff]
        exact ⟨φ, hφ, a, ha, rfl⟩
      · rw [dist_comm]
        exact (hball a b hab ⟨φ, hφ_semi⟩).le

/-- On a compact metric space $X$, if $(X, \Phi^+)$ is an equicontinuous IFS, then the Hutchinson
cascade $(\mathcal{K}(X), F)$ is equicontinuous on `NonemptyCompacts X`. -/
theorem equicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (heq : IsEquicontinuousIFS w) :
    Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) :=
  (uniformEquicontinuous_iterate_hutchinsonOp_of_isEquicontinuousIFS hw heq).equicontinuous

end Compact

end SingletonEquicontinuity

/-! ### 2. Uniform hitting thresholds and Hausdorff convergence to the whole space -/

section UniformHitting

variable {ι X : Type*}

/-- On a compact topological space $X$, if $(X, \Phi^+)$ is forward minimal with continuous
generators, then for every nonempty open set $U \subseteq X$ there exists a word-length bound
$k_U \in \mathbb{N}$ such that every $x \in X$ is mapped into $U$ by some $\varphi \in \Phi^+$ with
$|\varphi| \le k_U$. -/
theorem exists_wordLen_bound_forall_exists_mem_open [TopologicalSpace X] [CompactSpace X]
    [Nonempty ι] {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ kU : ℕ, ∀ x : X, ∃ (φ : X → X) (hφ : φ ∈ ifsSemigroup w),
      ifsWordLen w φ hφ ≤ kU ∧ φ x ∈ U := by
  obtain ⟨S, hS_ne, hS_sub, hS_univ⟩ := hmin.exists_finset_preimage_eq_univ hw hU_open hU_ne
  let kU : ℕ := S.attach.sup' hS_ne.attach (fun φ ↦ ifsWordLen w φ.1 (hS_sub φ.2))
  refine ⟨kU, fun x ↦ ?_⟩
  have hx : x ∈ ⋃ φ ∈ S, φ ⁻¹' U := hS_univ.symm ▸ mem_univ x
  obtain ⟨φ, hφS, hxU⟩ := mem_iUnion₂.mp hx
  exact ⟨φ, hS_sub hφS,
    Finset.le_sup' (fun ψ : {ψ // ψ ∈ S} ↦ ifsWordLen w ψ.1 (hS_sub ψ.2))
      (Finset.mem_attach S ⟨φ, hφS⟩),
    hxU⟩

/-- On a compact topological space $X$, if $(X, \Phi^+)$ is forward minimal and $U \subseteq X$ is
a nonempty open set preserved by some generator $w_{i_0}$, then there exists $k_U \in \mathbb{N}$
such that $F^{[n]}(\{x\}) \cap U \neq \emptyset$ for all $x \in X$ and all $n \ge k_U$. -/
theorem exists_threshold_forall_iterate_hutchinsonOp_inter_nonempty [TopologicalSpace X]
    [CompactSpace X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hmin : IsForwardMinimalIFS w) {i₀ : ι} {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_inv : Set.MapsTo (w i₀) U U) :
    ∃ kU : ℕ, ∀ x : X, ∀ n ≥ kU, (((hutchinsonOp w hw)^[n] {x} : Set X) ∩ U).Nonempty := by
  obtain ⟨kU, hkU⟩ := exists_wordLen_bound_forall_exists_mem_open hw hmin hU_open hU_ne
  refine ⟨kU, fun x n hn ↦ ?_⟩
  obtain ⟨φ, hφ, hlen, hxU⟩ := hkU x
  let ℓ : ℕ := ifsWordLen w φ hφ
  have hℓ_le : ℓ ≤ n := hlen.trans hn
  let ψ : X → X := (w i₀)^[n - ℓ] ∘ φ
  have hψ_step : ψ ∈ ifsStepSet w n := by
    have hcomp := comp_mem_ifsStepSet_add (iterate_mem_ifsStepSet w i₀ (n - ℓ))
      (mem_ifsStepSet_ifsWordLen hφ)
    rwa [Nat.sub_add_cancel hℓ_le] at hcomp
  have hψx_mem : ψ x ∈ ((hutchinsonOp w hw)^[n] {x} : Set X) := by
    rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff]
    exact ⟨ψ, hψ_step, x, (NonemptyCompacts.mem_singleton x x).mpr rfl, rfl⟩
  have hiter_maps : ∀ m : ℕ, Set.MapsTo ((w i₀)^[m]) U U := fun m ↦ by
    induction m with
    | zero => exact mapsTo_id U
    | succ m ih => rw [Function.iterate_succ']; exact hU_inv.comp ih
  exact ⟨ψ x, hψx_mem, hiter_maps (n - ℓ) hxU⟩

/-- On a compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator $w_{i_0}$
admits a metric attracting fixed point $p \in X$, then for every $y_0 \in X$ and $r > 0$ there
exists $N \in \mathbb{N}$ such that $F^{[j]}(\{x\}) \cap B(y_0, r) \neq \emptyset$ for all
$x \in X$ and all $j \ge N$. -/
theorem exists_threshold_forall_iterate_hutchinsonOp_ball_nonempty [MetricSpace X] [CompactSpace X]
    [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hmin : IsForwardMinimalIFS w) {i₀ : ι} {p : X} (hattr : IsMetricAttractingFixedPt (w i₀) p)
    (y₀ : X) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ x : X, ∀ j ≥ N,
      (((hutchinsonOp w hw)^[j] {x} : Set X) ∩ Metric.ball y₀ r).Nonempty := by
  obtain ⟨U, hU_open, hpU, htrap, hinter⟩ :=
    (isMetricAttractingFixedPt_iff_exists_trapping_nhds (hw i₀)).mp hattr
  obtain ⟨kU, hkU⟩ := exists_wordLen_bound_forall_exists_mem_open hw hmin hU_open ⟨p, hpU⟩
  have hp_trans : IsIFSTransitivePt w p :=
    (isForwardMinimalIFS_iff_forall_isIFSTransitivePt hw).mp hmin p
  obtain ⟨φ', hφ', hφ'p⟩ :=
    hp_trans.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  obtain ⟨n₀, hn₀⟩ := exists_iterate_subset_of_trapping_nhds (hw i₀) htrap hinter
    (Metric.isOpen_ball.preimage (continuous_of_mem_ifsSemigroup hw hφ')) hφ'p
  let ℓ' : ℕ := ifsWordLen w φ' hφ'
  refine ⟨kU + n₀ + ℓ', fun x j hj ↦ ?_⟩
  obtain ⟨φ, hφ, hlen, hxU⟩ := hkU x
  let ℓ : ℕ := ifsWordLen w φ hφ
  let n : ℕ := j - ℓ - ℓ'
  have hn_ge : n₀ ≤ n := by omega
  have hj_eq : ℓ' + (n + ℓ) = j := by omega
  let ψ : X → X := φ' ∘ ((w i₀)^[n] ∘ φ)
  have hψ_step : ψ ∈ ifsStepSet w j := by
    have hcomp := comp_mem_ifsStepSet_add (mem_ifsStepSet_ifsWordLen hφ')
      (comp_mem_ifsStepSet_add (iterate_mem_ifsStepSet w i₀ n) (mem_ifsStepSet_ifsWordLen hφ))
    rwa [hj_eq] at hcomp
  have hψx_mem : ψ x ∈ ((hutchinsonOp w hw)^[j] {x} : Set X) := by
    rw [SetLike.mem_coe, mem_iterate_hutchinsonOp_iff]
    exact ⟨ψ, hψ_step, x, (NonemptyCompacts.mem_singleton x x).mpr rfl, rfl⟩
  have hψx_ball : ψ x ∈ Metric.ball y₀ r := hn₀ n hn_ge (mem_image_of_mem _ hxU)
  exact ⟨ψ x, hψx_mem, hψx_ball⟩

/-- On a nonempty compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator
admits a metric attracting fixed point, then for every $\varepsilon > 0$ there exists
$N \in \mathbb{N}$ such that $d_{\mathrm{H}}(F^{[j]}(\{x\}), X) < \varepsilon$ uniformly for all
$x \in X$ and all $j \ge N$. -/
theorem exists_forall_dist_iterate_hutchinsonOp_singleton_top_lt [MetricSpace X] [CompactSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hmin : IsForwardMinimalIFS w) (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : X, ∀ j ≥ N,
      dist ((hutchinsonOp w hw)^[j] {x}) (⊤ : NonemptyCompacts X) < ε := by
  obtain ⟨i₀, p, hp⟩ := hattr
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ Metric.ball y (ε / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hε)⟩)
  choose Ny hNy using fun y : X ↦
    exists_threshold_forall_iterate_hutchinsonOp_ball_nonempty hw hmin hp y (half_pos hε)
  refine ⟨F.sup Ny, fun x j hj ↦ dist_top_lt_of_forall_exists_dist_lt fun z ↦ ?_⟩
  obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  obtain ⟨a, ha_mem, hay⟩ := hNy y x j ((Finset.le_sup hyF).trans hj)
  refine ⟨a, ha_mem, ?_⟩
  calc dist z a
      ≤ dist z y + dist y a := dist_triangle z y a
    _ = dist z y + dist a y := by rw [dist_comm y a]
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hzy) (Metric.mem_ball.mp hay)
    _ = ε := add_halves ε

/-- On a nonempty compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator
admits a metric attracting fixed point, then for every $\varepsilon > 0$ there exists
$N \in \mathbb{N}$ such that $d_{\mathrm{H}}(F^{[j]}(B), X) < \varepsilon$ uniformly for all
$B \in \mathcal{K}(X)$ and all $j \ge N$. -/
theorem exists_forall_dist_iterate_hutchinsonOp_top_lt [MetricSpace X] [CompactSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    (hmin : IsForwardMinimalIFS w) (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ B : NonemptyCompacts X, ∀ j ≥ N,
      dist ((hutchinsonOp w hw)^[j] B) (⊤ : NonemptyCompacts X) < ε := by
  obtain ⟨N, hN⟩ := exists_forall_dist_iterate_hutchinsonOp_singleton_top_lt hw hmin hattr hε
  refine ⟨N, fun B j hj ↦ ?_⟩
  obtain ⟨x, hx⟩ := B.nonempty
  have hiter_le : (hutchinsonOp w hw)^[j] {x} ≤ (hutchinsonOp w hw)^[j] B :=
    (mono_hutchinsonOp w hw).iterate j (NonemptyCompacts.singleton_le_iff.mpr hx)
  exact (dist_top_le_of_le hiter_le).trans_lt (hN x j hj)

end UniformHitting

/-! ### 3. Global phase-space attractor and hyperspace equicontinuity for forward minimal IFSs -/

section MinimalAttractor

variable {ι X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- On a nonempty compact metric space $X$, if a finite continuous IFS $(X, \Phi^+)$ is forward
minimal and some generator admits a metric attracting fixed point, then the whole phase space
`⊤ : NonemptyCompacts X` is an attractor of $(X, \Phi^+)$. -/
theorem isIFSAttractor_top_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    IsIFSAttractor w hw (⊤ : NonemptyCompacts X) := by
  refine isIFSAttractor_iff.mpr fun B ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_forall_dist_iterate_hutchinsonOp_top_lt hw hmin hattr hε
  exact ⟨N, fun j hj ↦ hN B j hj⟩

/-- Every forward minimal finite continuous IFS on a nonempty compact metric space admitting a
generator with a metric attracting fixed point is asymptotically stable. -/
theorem isAsymptoticallyStableIFS_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    IsAsymptoticallyStableIFS w hw :=
  isAsymptoticallyStableIFS_iff.mpr ⟨⊤, isIFSAttractor_top_of_isForwardMinimalIFS hw hmin hattr⟩

/-- On a nonempty compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator
admits a metric attracting fixed point, then `⊤ : NonemptyCompacts X` is a strict attractor. -/
theorem isIFSStrictAttractor_top_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    IsIFSStrictAttractor w hw (⊤ : NonemptyCompacts X) :=
  (isIFSAttractor_top_of_isForwardMinimalIFS hw hmin hattr).isStrictAttractor

/-- Under the hypotheses of
`Papers.arxiv_2303_12349.isIFSAttractor_top_of_isForwardMinimalIFS`, the attractor basin
`Papers.arxiv_2303_12349.ifsAttractorBasin w hw ⊤` is the entire space `Set.univ`. -/
theorem ifsAttractorBasin_top_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    ifsAttractorBasin w hw (⊤ : NonemptyCompacts X) = Set.univ :=
  strictAttractorBasin_eq_univ_iff.mpr
    (isIFSAttractor_top_of_isForwardMinimalIFS hw hmin hattr)

/-- On a nonempty compact metric space $X$, if the Hutchinson iterates $F^{[j]}(B)$ converge to
`⊤ : NonemptyCompacts X` uniformly in $B \in \mathcal{K}(X)$, then $\{F^{[n]}\}_{n \in \mathbb{N}}$
is uniformly equicontinuous on `NonemptyCompacts X`. -/
theorem uniformEquicontinuous_iterate_hutchinsonOp_of_forall_dist_top_lt {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i))
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ B : NonemptyCompacts X, ∀ j ≥ N,
      dist ((hutchinsonOp w hw)^[j] B) (⊤ : NonemptyCompacts X) < ε) :
    UniformEquicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  have huc : ∀ j : ℕ, UniformContinuous ((hutchinsonOp w hw)^[j]) := fun j ↦ by
    induction j with
    | zero => exact uniformContinuous_id
    | succ j ih => rw [Function.iterate_succ']; exact (uniformContinuous_hutchinsonOp w hw).comp ih
  have hfin : ∀ M : ℕ, ∃ δ > 0, ∀ D D' : NonemptyCompacts X, dist D D' < δ →
      ∀ j < M, dist ((hutchinsonOp w hw)^[j] D) ((hutchinsonOp w hw)^[j] D') < ε := fun M ↦ by
    induction M with
    | zero => exact ⟨1, zero_lt_one, fun _ _ _ j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuous_iff.mp (huc n) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun D D' hDD' j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact h₁ D D' (hDD'.trans_le (min_le_left _ _)) j hlt
      · exact h₂ (hDD'.trans_le (min_le_right _ _))
  obtain ⟨δ, hδ, hδ_lt⟩ := hfin N
  refine ⟨δ, hδ, fun D D' hDD' j ↦ ?_⟩
  by_cases hj : j < N
  · exact hδ_lt D D' hDD' j hj
  · have hjN : N ≤ j := Nat.le_of_not_lt hj
    calc dist ((hutchinsonOp w hw)^[j] D) ((hutchinsonOp w hw)^[j] D')
        ≤ dist ((hutchinsonOp w hw)^[j] D) ⊤ + dist ⊤ ((hutchinsonOp w hw)^[j] D') :=
          dist_triangle _ _ _
      _ = dist ((hutchinsonOp w hw)^[j] D) ⊤ + dist ((hutchinsonOp w hw)^[j] D') ⊤ := by
          rw [dist_comm ⊤]
      _ < ε / 2 + ε / 2 := add_lt_add (hN D j hjN) (hN D' j hjN)
      _ = ε := add_halves ε

/-- On a nonempty compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator
admits a metric attracting fixed point, then $\{F^{[n]}\}_{n \in \mathbb{N}}$ is uniformly
equicontinuous on `NonemptyCompacts X`. -/
theorem uniformEquicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    UniformEquicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) :=
  uniformEquicontinuous_iterate_hutchinsonOp_of_forall_dist_top_lt hw
    fun _ hε ↦ exists_forall_dist_iterate_hutchinsonOp_top_lt hw hmin hattr hε

/-- On a nonempty compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator
admits a metric attracting fixed point, then the hyperspace cascade $(\mathcal{K}(X), F)$ is
equicontinuous on `NonemptyCompacts X`. -/
theorem equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) :=
  (uniformEquicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS hw hmin hattr).equicontinuous

/-- On a nonempty compact metric space $X$, if $(X, \Phi^+)$ is forward minimal and some generator
admits a metric attracting fixed point, then the supremum metric $d_F$ induces the Hausdorff
topology on `NonemptyCompacts X`. -/
theorem toTopologicalSpace_hutchinsonSupDistMetricSpace_eq_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (NonemptyCompacts X)) := by
  have heq := equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS hw hmin hattr
  have hcont₁₂ : @Continuous (NonemptyCompacts X) (NonemptyCompacts X)
      (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace inferInstance id :=
    (@continuous_iff_continuousAt (NonemptyCompacts X) (NonemptyCompacts X)
      (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace inferInstance id).mpr
      fun K ↦ (@Metric.continuousAt_iff (NonemptyCompacts X) (NonemptyCompacts X)
        (hutchinsonSupDistMetricSpace w hw).toPseudoMetricSpace inferInstance id K).mpr
        fun ε hε ↦ ⟨ε, hε, fun {L} hLK ↦ (dist_le_hutchinsonSupDist w hw L K).trans_lt hLK⟩
  have hcont₂₁ : @Continuous (NonemptyCompacts X) (NonemptyCompacts X)
      inferInstance (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace id :=
    (@continuous_iff_continuousAt (NonemptyCompacts X) (NonemptyCompacts X)
      inferInstance (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace id).mpr
      fun K ↦ (equicontinuousAt_iterate_hutchinsonOp_iff_continuousAt_id w hw K).mp (heq K)
  exact TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ @Continuous.isOpen_preimage _ _ inferInstance
        (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace id hcont₂₁ s hs,
      fun hs ↦ @Continuous.isOpen_preimage _ _
        (hutchinsonSupDistMetricSpace w hw).toUniformSpace.toTopologicalSpace inferInstance
        id hcont₁₂ s hs⟩

/-- Combined statement for forward minimal finite continuous IFSs on a nonempty compact metric
space admitting a generator with a metric attracting fixed point: the whole phase space `⊤` is an
attractor and the hyperspace cascade $(\mathcal{K}(X), F)$ is equicontinuous. -/
theorem isIFSAttractor_top_and_equicontinuous_of_isForwardMinimalIFS {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (hmin : IsForwardMinimalIFS w)
    (hattr : ∃ i : ι, ∃ p : X, IsMetricAttractingFixedPt (w i) p) :
    IsIFSAttractor w hw (⊤ : NonemptyCompacts X) ∧
      Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) :=
  ⟨isIFSAttractor_top_of_isForwardMinimalIFS hw hmin hattr,
    equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS hw hmin hattr⟩

end MinimalAttractor

/-! ### 4. Subfamily persistence and `unitInterval` witnesses -/

section SubfamilyAndWitnesses

/-- If `⊤ : NonemptyCompacts X` is an attractor of a finite continuous subfamily `w'`, then `⊤` is
also an attractor of the ambient finite continuous IFS `w`. -/
theorem isIFSAttractor_top_of_subfamily {ι κ X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    {w : ι → X → X} (hw : ∀ i : ι, Continuous (w i))
    {w' : κ → X → X} (hw' : ∀ j : κ, Continuous (w' j))
    (hsub : ∀ j : κ, ∃ i : ι, w' j = w i)
    (hattr : IsIFSAttractor w' hw' (⊤ : NonemptyCompacts X)) :
    IsIFSAttractor w hw (⊤ : NonemptyCompacts X) := by
  refine isIFSAttractor_iff.mpr fun B ↦ ?_
  have hle : ∀ j : ℕ, (hutchinsonOp w' hw')^[j] B ≤ (hutchinsonOp w hw)^[j] B := fun j ↦ by
    change ((hutchinsonOp w' hw')^[j] B : Set X) ⊆ ((hutchinsonOp w hw)^[j] B : Set X)
    rw [coe_iterate_hutchinsonOp, coe_iterate_hutchinsonOp]
    exact iUnion₂_subset fun φ hφ ↦
      subset_iUnion₂_of_subset φ (ifsStepSet_subset_of_subfamily hsub j hφ) Subset.rfl
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ dist_top_le_of_le (hle j))
    (tendsto_iff_dist_tendsto_zero.mp (hattr.tendsto B))

/-- `Papers.arxiv_2303_12349.tentFoldUnitIFS` is not hyperbolic: its third branch fixes both
`1 / 2` and `1`. -/
theorem not_isHyperbolicIFS_tentFoldUnitIFS : ¬ IsHyperbolicIFS tentFoldUnitIFS := by
  rintro ⟨r, hr⟩
  let halfPt : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : tentFoldUnitIFS 2 halfPt = halfPt := by
    ext
    simp only [coe_tentFoldUnitIFS_two, coe_unitTentMap_apply, halfPt]
    norm_num
  have hone : tentFoldUnitIFS 2 1 = 1 := by
    ext
    simp only [coe_tentFoldUnitIFS_two, unitTentMap_one, Set.Icc.coe_zero, Set.Icc.coe_one]
    norm_num
  have hdist := hr.dist_le_mul 2 1 halfPt
  rw [hone, hhalf] at hdist
  have hd : dist (1 : unitInterval) halfPt = 1 / 2 := by
    change |(1 : ℝ) - 1 / 2| = 1 / 2
    norm_num
  rw [hd] at hdist
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr.lt_one
  linarith

/-- `Papers.arxiv_2303_12349.tentFoldUnitIFS` is not quasi-symmetric, since every map in its
semigroup identifies `0` and `1` and therefore `id` cannot belong to
`Papers.arxiv_2303_12349.ifsSemigroup tentFoldUnitIFS`. -/
theorem not_isQuasiSymmetricIFS_tentFoldUnitIFS : ¬ IsQuasiSymmetricIFS tentFoldUnitIFS := by
  intro hqs
  obtain ⟨hsup, hne⟩ := ifsSupDist_tentFoldUnitIFS_zero_one
  have hid := dist_apply_le_ifsSupDist hqs.id_mem_ifsSemigroup (0 : unitInterval) 1
  rw [hsup, id_eq, id_eq] at hid
  exact hne (dist_le_zero.mp hid)

/-- Although neither hyperbolic nor quasi-symmetric,
`Papers.arxiv_2303_12349.tentFoldUnitIFS` admits the whole unit interval `⊤` as an attractor. -/
theorem isIFSAttractor_tentFoldUnitIFS_top :
    IsIFSAttractor tentFoldUnitIFS continuous_tentFoldUnitIFS
      (⊤ : NonemptyCompacts unitInterval) :=
  isIFSAttractor_top_of_isForwardMinimalIFS continuous_tentFoldUnitIFS
    isForwardMinimalIFS_tentFoldUnitIFS ⟨0, 0, isMetricAttractingFixedPt_tentFoldUnitIFS_zero⟩

/-- The Hutchinson cascade of `Papers.arxiv_2303_12349.tentFoldUnitIFS` is equicontinuous on
`NonemptyCompacts unitInterval`. -/
theorem equicontinuous_iterate_hutchinsonOp_tentFoldUnitIFS :
    Equicontinuous
      (fun n : ℕ ↦ (hutchinsonOp tentFoldUnitIFS continuous_tentFoldUnitIFS)^[n]) :=
  equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS continuous_tentFoldUnitIFS
    isForwardMinimalIFS_tentFoldUnitIFS ⟨0, 0, isMetricAttractingFixedPt_tentFoldUnitIFS_zero⟩

/-- The 3-branch continuous IFS on `unitInterval` combining the two dyadic contractions
`Papers.arxiv_2303_12349.dyadicUnitIFS 0`, `Papers.arxiv_2303_12349.dyadicUnitIFS 1` with the
full tent map `Papers.arxiv_2303_12349.unitTentMap`. -/
@[expose] noncomputable def dyadicTentUnitIFS : Fin 3 → unitInterval → unitInterval
  | ⟨0, _⟩ => dyadicUnitIFS 0
  | ⟨1, _⟩ => dyadicUnitIFS 1
  | ⟨2, _⟩ => unitTentMap

lemma dyadicTentUnitIFS_def : dyadicTentUnitIFS = fun i : Fin 3 ↦ match i with
    | ⟨0, _⟩ => dyadicUnitIFS 0
    | ⟨1, _⟩ => dyadicUnitIFS 1
    | ⟨2, _⟩ => unitTentMap := rfl

@[simp, grind =] lemma dyadicTentUnitIFS_zero : dyadicTentUnitIFS 0 = dyadicUnitIFS 0 := rfl
@[simp, grind =] lemma dyadicTentUnitIFS_one : dyadicTentUnitIFS 1 = dyadicUnitIFS 1 := rfl
@[simp, grind =] lemma dyadicTentUnitIFS_two : dyadicTentUnitIFS 2 = unitTentMap := rfl

/-- Every branch of `Papers.arxiv_2303_12349.dyadicTentUnitIFS` is continuous on
`unitInterval`. -/
theorem continuous_dyadicTentUnitIFS (i : Fin 3) : Continuous (dyadicTentUnitIFS i) := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact continuous_dyadicUnitIFS 0
  · exact continuous_dyadicUnitIFS 1
  · exact continuous_unitTentMap
  · omega

/-- `Papers.arxiv_2303_12349.dyadicTentUnitIFS` is forward minimal on `unitInterval` since it
extends `Papers.arxiv_2303_12349.dyadicUnitIFS`. -/
theorem isForwardMinimalIFS_dyadicTentUnitIFS : IsForwardMinimalIFS dyadicTentUnitIFS :=
  IsForwardMinimalIFS.of_subfamily
    (fun j : Fin 2 ↦ by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)
    isForwardMinimalIFS_dyadicUnitIFS

/-- The origin `0 : unitInterval` is a metric attracting fixed point of
`Papers.arxiv_2303_12349.dyadicTentUnitIFS 0`. -/
theorem isMetricAttractingFixedPt_dyadicTentUnitIFS_zero :
    IsMetricAttractingFixedPt (dyadicTentUnitIFS 0) 0 :=
  isMetricAttractingFixedPt_dyadicUnitIFS_zero

/-- The whole unit interval `⊤` is an attractor of
`Papers.arxiv_2303_12349.dyadicTentUnitIFS`. -/
theorem isIFSAttractor_dyadicTentUnitIFS_top :
    IsIFSAttractor dyadicTentUnitIFS continuous_dyadicTentUnitIFS
      (⊤ : NonemptyCompacts unitInterval) :=
  isIFSAttractor_top_of_isForwardMinimalIFS continuous_dyadicTentUnitIFS
    isForwardMinimalIFS_dyadicTentUnitIFS
    ⟨0, 0, isMetricAttractingFixedPt_dyadicTentUnitIFS_zero⟩

/-- The Hutchinson cascade of `Papers.arxiv_2303_12349.dyadicTentUnitIFS` is equicontinuous on
`NonemptyCompacts unitInterval`. -/
theorem equicontinuous_iterate_hutchinsonOp_dyadicTentUnitIFS :
    Equicontinuous
      (fun n : ℕ ↦ (hutchinsonOp dyadicTentUnitIFS continuous_dyadicTentUnitIFS)^[n]) :=
  equicontinuous_iterate_hutchinsonOp_of_isForwardMinimalIFS continuous_dyadicTentUnitIFS
    isForwardMinimalIFS_dyadicTentUnitIFS
    ⟨0, 0, isMetricAttractingFixedPt_dyadicTentUnitIFS_zero⟩

/-- The origin `0 : unitInterval` is a sensitive point of
`Papers.arxiv_2303_12349.dyadicTentUnitIFS` because iterates of
`Papers.arxiv_2303_12349.unitTentMap` double dyadic points $2^{-(n+1)}$ up to $1 / 2$. -/
theorem isIFSSensitivePt_dyadicTentUnitIFS_zero :
    IsIFSSensitivePt dyadicTentUnitIFS 0 := by
  refine isIFSSensitivePt_iff_exists_pos.mpr ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let n : ℕ := m + 1
  have hn_pos : 1 ≤ n := Nat.succ_pos m
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hpow_le_one : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  let x : unitInterval := ⟨(1 / 2 : ℝ) ^ (n + 1), hpow_nonneg, hpow_le_one⟩
  have hx_dist : dist x 0 < δ := by
    have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hd : dist x 0 = (1 / 2 : ℝ) ^ (n + 1) := by
      change |(1 / 2 : ℝ) ^ (n + 1) - 0| = (1 / 2 : ℝ) ^ (n + 1)
      rw [sub_zero, abs_of_nonneg hpow_nonneg]
    exact hd.trans_lt (hle.trans_lt hm)
  have hiter_val : ∀ k ≤ n, ((unitTentMap^[k] x : unitInterval) : ℝ) =
      (1 / 2 : ℝ) ^ (n + 1 - k) := fun k hk ↦ by
    induction k with
    | zero => simp only [Function.iterate_zero_apply, tsub_zero, x]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have ihk := ih hk_le
      have hsub_ge : 2 ≤ n + 1 - k := by omega
      have hval_half : ((unitTentMap^[k] x : unitInterval) : ℝ) ≤ 1 / 2 := by
        rw [ihk]
        calc (1 / 2 : ℝ) ^ (n + 1 - k)
            ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub_ge
          _ ≤ 1 / 2 := by norm_num
      rw [Function.iterate_succ_apply', coe_unitTentMap_apply,
        abs_of_nonpos (by linarith [hval_half])]
      have h2 : 1 - -(2 * ((unitTentMap^[k] x : unitInterval) : ℝ) - 1) =
          2 * ((unitTentMap^[k] x : unitInterval) : ℝ) := by ring
      rw [h2, ihk]
      have hexp : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  have hiter_zero : unitTentMap^[n] 0 = 0 :=
    (show Function.IsFixedPt unitTentMap 0 from unitTentMap_zero).iterate n
  have hφ_mem : unitTentMap^[n] ∈ ifsSemigroup dyadicTentUnitIFS := by
    simpa only [dyadicTentUnitIFS_two] using iterate_mem_ifsSemigroup dyadicTentUnitIFS 2 hn_pos
  refine ⟨x, hx_dist, unitTentMap^[n], hφ_mem, ?_⟩
  rw [hiter_zero]
  change (1 / 2 : ℝ) ≤ |(0 : ℝ) - ((unitTentMap^[n] x : unitInterval) : ℝ)|
  rw [hiter_val n le_rfl, show n + 1 - n = 1 by omega]
  norm_num

/-- The origin `0 : unitInterval` is not an equicontinuous point of
`Papers.arxiv_2303_12349.dyadicTentUnitIFS`. -/
theorem not_isIFSEquicontinuousPt_dyadicTentUnitIFS_zero :
    ¬ IsIFSEquicontinuousPt dyadicTentUnitIFS 0 :=
  isIFSSensitivePt_iff.mp isIFSSensitivePt_dyadicTentUnitIFS_zero

/-- Counterexample to the converse of
`Papers.arxiv_2303_12349.equicontinuousAt_iterate_hutchinsonOp_singleton`: there exist a forward
minimal finite continuous IFS on `unitInterval` and a point `x : unitInterval` such that `x` is not
an equicontinuous point of $(X, \Phi^+)$, yet the Hutchinson cascade $(\mathcal{K}(X), F)$ is
globally equicontinuous (and in particular equicontinuous at `{x}`). -/
theorem exists_not_isIFSEquicontinuousPt_and_equicontinuous_iterate_hutchinsonOp :
    ∃ (w : Fin 3 → unitInterval → unitInterval) (hw : ∀ i : Fin 3, Continuous (w i))
      (x : unitInterval),
      IsForwardMinimalIFS w ∧ ¬ IsIFSEquicontinuousPt w x ∧
        Equicontinuous (fun n : ℕ ↦ (hutchinsonOp w hw)^[n]) ∧
        EquicontinuousAt (fun n : ℕ ↦ (hutchinsonOp w hw)^[n])
          ({x} : NonemptyCompacts unitInterval) :=
  ⟨dyadicTentUnitIFS, continuous_dyadicTentUnitIFS, 0,
    isForwardMinimalIFS_dyadicTentUnitIFS,
    not_isIFSEquicontinuousPt_dyadicTentUnitIFS_zero,
    equicontinuous_iterate_hutchinsonOp_dyadicTentUnitIFS,
    equicontinuous_iterate_hutchinsonOp_dyadicTentUnitIFS {0}⟩

end SubfamilyAndWitnesses

end Papers.arxiv_2303_12349

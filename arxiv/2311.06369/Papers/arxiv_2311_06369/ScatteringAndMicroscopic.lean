module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "New classical integrable systems from generalized $T\bar{T}$-deformations",
   arXiv:2311.06369 (v1), https://arxiv.org/abs/2311.06369v1, DOI:
   https://doi.org/10.1103/PhysRevLett.132.251602. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_06369.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Short-Range Cluster Decoupling, Factorised Scattering, and Microscopic Dynamics

Formalization of the scattering, constructive realization, and microscopic metric properties of
semiclassical Bethe systems from Doyon, Hübner, and Yoshimura (`arXiv:2311.06369v1`, compiled in
`main.tex` lines 222–239):

- **Short-range quasi-potentials**: quantitative cluster decoupling bound for `physicalMomMap`
  and convergence of charge quasi-potentials $V_a^{[\psi]}$ and $V^{[\psi]}$ under spatial
  cluster separation (`tendsto_chargeQuasiPotential_cluster_split`,
  `tendsto_quasiPotential_cluster_split`).
- **Elastic and factorised many-body scattering**: asymptotic spatial separation, conservation of
  asymptotic momenta $p_i(t) \to \theta_i$, and factorised scattering displacements
  $s_i^+ - s_i^- = \omega_i(\bm{\theta})$ (`tendsto_momCoord_atTop_and_atBot`,
  `factorised_scattering_shift`).
- **Constructive realization of symmetric two-body shifts**: explicit kernel
  $\psi(x, \theta) = \frac{x}{2\sqrt{x^2+\alpha^2}} \int_0^\theta \varphi(u)\,\mathrm{d}u$
  reproducing any continuous even shift $\varphi(\theta)$ (`realizedKernel`,
  `twoBodyShift_realizedKernel`), instantiated on the Lieb–Liniger shift.
- **Microscopic dynamics and two-body fold creation**: coordinate derivative
  $\partial_{x_i} y_i = K_i$, two-body center-of-mass invariance, slowdown for repulsive kernels,
  and an explicit three-branch multivalued fold witness for negative shifts (`foldWitnessKernel`).

## Source correspondence

- `main.tex` lines 222–239.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06369

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

private lemma tendsto_finset_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds (x := (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Short-Range Cluster Decoupling of Quasi-Potentials -/

private lemma univ_erase_eq_union_of_partition {N : ℕ} {I₁ I₂ : Finset (Fin N)}
    (hdisj : Disjoint I₁ I₂) (hunion : I₁ ∪ I₂ = Finset.univ) {i : Fin N} (hi : i ∈ I₁) :
    Finset.univ.erase i = I₁.erase i ∪ I₂ := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ j) with hj₁ | hj₂
    · exact Or.inl ⟨hne, hj₁⟩
    · exact Or.inr hj₂
  · rintro (⟨hne, _⟩ | hj₂)
    · exact hne
    · exact fun hji ↦ Finset.disjoint_left.mp hdisj hi (hji ▸ hj₂)

private lemma cluster_coord_diff_le {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    {I₁ I₂ : Finset (Fin N)} (hdisj : Disjoint I₁ I₂) (hunion : I₁ ∪ I₂ = Finset.univ)
    {x θ_full θ_split : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 ≤ δ) {i : Fin N} (hi : i ∈ I₁)
    (h1 : (physicalMomMap ψ x θ_full).ofLp i =
      θ_split.ofLp i +
        ∑ j ∈ I₁.erase i, partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j))
    (hcross : ∀ j ∈ I₂,
      |partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j)| ≤ δ) :
    |(physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split).ofLp i| ≤ (N : ℝ) * δ := by
  have herase := univ_erase_eq_union_of_partition hdisj hunion hi
  have hdisj' : Disjoint (I₁.erase i) I₂ := hdisj.mono_left (Finset.erase_subset i I₁)
  rw [PiLp.sub_apply, h1, physicalMomMap_ofLp, herase, Finset.sum_union hdisj']
  have hsub : (θ_split.ofLp i + ∑ j ∈ I₁.erase i,
        partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j)) -
      (θ_split.ofLp i + (∑ j ∈ I₁.erase i,
        partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j) +
        ∑ j ∈ I₂, partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j))) =
      - ∑ j ∈ I₂, partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j) := by ring
  rw [hsub, abs_neg]
  calc |∑ j ∈ I₂, partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j)|
      ≤ ∑ j ∈ I₂, |partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ I₂, δ := Finset.sum_le_sum hcross
    _ = (I₂.card : ℝ) * δ := by simp
    _ ≤ (N : ℝ) * δ := by gcongr; exact_mod_cast I₂.card_le_univ.trans_eq (Fintype.card_fin N)

/-- Quantitative cluster decoupling bound: under coercivity of `physicalMomMap ψ x` and a uniform
bound `δ ≥ 0` on cross-cluster interactions between `I₁` and `I₂`, the full and cluster-split
rapidities satisfy `‖θ_full - θ_split‖ ≤ Real.sqrt N * ((N : ℝ) * δ)`. -/
theorem norm_sub_le_of_cluster_decoupling {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    {I₁ I₂ : Finset (Fin N)} (hdisj : Disjoint I₁ I₂) (hunion : I₁ ∪ I₂ = Finset.univ)
    {x θ_full θ_split : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcoerc : ‖θ_full - θ_split‖ ≤ ‖physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split‖)
    (h1 : ∀ i ∈ I₁, (physicalMomMap ψ x θ_full).ofLp i =
      θ_split.ofLp i +
        ∑ j ∈ I₁.erase i, partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j))
    (h2 : ∀ i ∈ I₂, (physicalMomMap ψ x θ_full).ofLp i =
      θ_split.ofLp i +
        ∑ j ∈ I₂.erase i, partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j))
    (hcross₁ : ∀ i ∈ I₁, ∀ j ∈ I₂,
      |partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j)| ≤ δ)
    (hcross₂ : ∀ i ∈ I₂, ∀ j ∈ I₁,
      |partialX ψ (x.ofLp i - x.ofLp j) (θ_split.ofLp i - θ_split.ofLp j)| ≤ δ) :
    ‖θ_full - θ_split‖ ≤ Real.sqrt N * ((N : ℝ) * δ) := by
  have hcomp : ∀ i : Fin N,
      |(physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split).ofLp i| ≤ (N : ℝ) * δ := by
    intro i
    rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i) with hi₁ | hi₂
    · exact cluster_coord_diff_le hdisj hunion hδ hi₁ (h1 i hi₁) (hcross₁ i hi₁)
    · exact cluster_coord_diff_le hdisj.symm (by rw [Finset.union_comm, hunion]) hδ hi₂
        (h2 i hi₂) (hcross₂ i hi₂)
  have hnonneg : 0 ≤ (N : ℝ) * δ := mul_nonneg (Nat.cast_nonneg N) hδ
  have hnorm_sq : ‖physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split‖ ^ 2 ≤
      (Real.sqrt N * ((N : ℝ) * δ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖(physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin N, ((N : ℝ) * δ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg, abs_abs]; exact hcomp i)
      _ = (Real.sqrt N * ((N : ℝ) * δ)) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hnorm_nonneg : 0 ≤ Real.sqrt N * ((N : ℝ) * δ) := mul_nonneg (Real.sqrt_nonneg _) hnonneg
  have hnorm : ‖physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split‖ ≤
      Real.sqrt N * ((N : ℝ) * δ) := by
    nlinarith [norm_nonneg (physicalMomMap ψ x θ_full - physicalMomMap ψ x θ_split)]
  exact hcoerc.trans hnorm

private lemma tendsto_partialX_comp_abs_atTop {ψ : ℝ × ℝ → ℝ}
    (hdecay : HasShortRangeDecay ψ) {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto (fun t ↦ |u t|) l atTop) (Δθ : ℝ) :
    Tendsto (fun t ↦ partialX ψ (u t) Δθ) l (𝓝 0) := by
  obtain ⟨htop_raw, hbot_raw⟩ := (hasShortRangeDecay_iff.mp hdecay) Δθ
  have htop : Tendsto (fun v : ℝ ↦ partialX ψ v Δθ) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.mul htop_raw
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [abs_of_pos hv]; field_simp [hv.ne']
  have hbot : Tendsto (fun v : ℝ ↦ partialX ψ v Δθ) atBot (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).mul hbot_raw
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with v hv
    rw [abs_of_neg hv]; dsimp only [Function.comp_def]; field_simp [hv.ne]
  rw [Metric.tendsto_nhds] at htop hbot ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (htop ε hε)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (hbot ε hε)
  filter_upwards [hu.eventually (Filter.eventually_ge_atTop (max M₁ (-M₂)))] with t ht
  rcases le_total 0 (u t) with hpos | hneg
  · rw [abs_of_nonneg hpos] at ht
    exact hM₁ (u t) ((le_max_left M₁ (-M₂)).trans ht)
  · rw [abs_of_nonpos hneg] at ht
    exact hM₂ (u t) (by linarith [(le_max_right M₁ (-M₂)).trans ht])

private def spliceClusterMom {N N₁ N₂ : ℕ} (e₁ : Fin N₁ ↪ Fin N) (e₂ : Fin N₂ ↪ Fin N)
    (θ₁ : EuclideanSpace ℝ (Fin N₁)) (θ₂ : EuclideanSpace ℝ (Fin N₂)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    if h₁ : ∃ k : Fin N₁, e₁ k = i then θ₁.ofLp (Classical.choose h₁)
    else if h₂ : ∃ k : Fin N₂, e₂ k = i then θ₂.ofLp (Classical.choose h₂)
    else 0

private lemma spliceClusterMom_apply_left {N N₁ N₂ : ℕ} (e₁ : Fin N₁ ↪ Fin N)
    (e₂ : Fin N₂ ↪ Fin N) (θ₁ : EuclideanSpace ℝ (Fin N₁)) (θ₂ : EuclideanSpace ℝ (Fin N₂))
    (k : Fin N₁) :
    (spliceClusterMom e₁ e₂ θ₁ θ₂).ofLp (e₁ k) = θ₁.ofLp k := by
  have hex : ∃ k' : Fin N₁, e₁ k' = e₁ k := ⟨k, rfl⟩
  simp only [spliceClusterMom, hex, ↓reduceDIte]
  exact congrArg θ₁.ofLp (e₁.injective (Classical.choose_spec hex))

private lemma spliceClusterMom_apply_right {N N₁ N₂ : ℕ} {e₁ : Fin N₁ ↪ Fin N}
    {e₂ : Fin N₂ ↪ Fin N}
    (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (θ₁ : EuclideanSpace ℝ (Fin N₁)) (θ₂ : EuclideanSpace ℝ (Fin N₂)) (k : Fin N₂) :
    (spliceClusterMom e₁ e₂ θ₁ θ₂).ofLp (e₂ k) = θ₂.ofLp k := by
  have hnot₁ : ¬ ∃ k' : Fin N₁, e₁ k' = e₂ k := by
    rintro ⟨k', hk'⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_map.mpr ⟨k', Finset.mem_univ _, rfl⟩)
      (hk' ▸ Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hex₂ : ∃ k' : Fin N₂, e₂ k' = e₂ k := ⟨k, rfl⟩
  simp only [spliceClusterMom, hnot₁, hex₂, ↓reduceDIte]
  exact congrArg θ₂.ofLp (e₂.injective (Classical.choose_spec hex₂))

private lemma map_erase_eq {N N₁ : ℕ} (e : Fin N₁ ↪ Fin N) (k : Fin N₁) :
    (Finset.univ.map e).erase (e k) = (Finset.univ.erase k).map e := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨hne, k', rfl⟩
    exact ⟨k', fun h ↦ hne (congrArg e h), rfl⟩
  · rintro ⟨k', hne, rfl⟩
    exact ⟨fun h ↦ hne (e.injective h), k', rfl⟩

/-- Short-range cluster decoupling for the $a$-th charge quasi-potential $V_a^{[\psi]}$:
when two particle clusters indexed by `e₁ : Fin N₁ ↪ Fin N` and `e₂ : Fin N₂ ↪ Fin N` partition
`Fin N` and separate spatially (`|x_i(t) - x_j(t)| → ∞` for `i ∈ I₁, j ∈ I₂`) under
`HasShortRangeDecay ψ` and uniform coercivity of `physicalMomMap ψ (x t)`,
`chargeQuasiPotential θMap a (x t, p t) - (chargeQuasiPotential θMap₁ a (x₁, p₁) +
chargeQuasiPotential θMap₂ a (x₂, p₂)) → 0`. -/
theorem tendsto_chargeQuasiPotential_cluster_split {N N₁ N₂ : ℕ} {ψ : ℝ × ℝ → ℝ}
    {ι : Type*} {l : Filter ι}
    (e₁ : Fin N₁ ↪ Fin N) (e₂ : Fin N₂ ↪ Fin N)
    (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (hunion : Finset.univ.map e₁ ∪ Finset.univ.map e₂ = Finset.univ)
    {x p : ι → EuclideanSpace ℝ (Fin N)}
    {x₁ p₁ : EuclideanSpace ℝ (Fin N₁)} {x₂ p₂ : EuclideanSpace ℝ (Fin N₂)}
    {θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)}
    {θMap₁ : PhaseSpace N₁ → EuclideanSpace ℝ (Fin N₁)}
    {θMap₂ : PhaseSpace N₂ → EuclideanSpace ℝ (Fin N₂)}
    (hx₁ : ∀ t (k k' : Fin N₁), (x t).ofLp (e₁ k) - (x t).ofLp (e₁ k') = x₁.ofLp k - x₁.ofLp k')
    (hx₂ : ∀ t (k k' : Fin N₂), (x t).ofLp (e₂ k) - (x t).ofLp (e₂ k') = x₂.ofLp k - x₂.ofLp k')
    (hp₁ : ∀ t (k : Fin N₁), (p t).ofLp (e₁ k) = p₁.ofLp k)
    (hp₂ : ∀ t (k : Fin N₂), (p t).ofLp (e₂ k) = p₂.ofLp k)
    (hsol : ∀ t, physicalMomMap ψ (x t) (θMap (x t, p t)) = p t)
    (hsol₁ : physicalMomMap ψ x₁ (θMap₁ (x₁, p₁)) = p₁)
    (hsol₂ : physicalMomMap ψ x₂ (θMap₂ (x₂, p₂)) = p₂)
    (hcoerc : ∀ t θ θ', ‖θ - θ'‖ ≤ ‖physicalMomMap ψ (x t) θ - physicalMomMap ψ (x t) θ'‖)
    (hdecay : HasShortRangeDecay ψ)
    (hsep : ∀ i ∈ Finset.univ.map e₁, ∀ j ∈ Finset.univ.map e₂,
      Tendsto (fun t ↦ |(x t).ofLp i - (x t).ofLp j|) l atTop)
    (a : ℕ) :
    Tendsto (fun t ↦ chargeQuasiPotential θMap a (x t, p t) -
      (chargeQuasiPotential θMap₁ a (x₁, p₁) + chargeQuasiPotential θMap₂ a (x₂, p₂))) l (𝓝 0) := by
  let I₁ := Finset.univ.map e₁
  let I₂ := Finset.univ.map e₂
  let θ_split := spliceClusterMom e₁ e₂ (θMap₁ (x₁, p₁)) (θMap₂ (x₂, p₂))
  have h1 : ∀ t, ∀ i ∈ I₁, (physicalMomMap ψ (x t) (θMap (x t, p t))).ofLp i =
      θ_split.ofLp i + ∑ j ∈ I₁.erase i,
        partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ_split.ofLp i - θ_split.ofLp j) := by
    intro t i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    rw [hsol t, hp₁ t k, ← hsol₁, physicalMomMap_ofLp, spliceClusterMom_apply_left, map_erase_eq,
      Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    dsimp only [θ_split]
    rw [hx₁ t k k', spliceClusterMom_apply_left]
  have h2 : ∀ t, ∀ i ∈ I₂, (physicalMomMap ψ (x t) (θMap (x t, p t))).ofLp i =
      θ_split.ofLp i + ∑ j ∈ I₂.erase i,
        partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ_split.ofLp i - θ_split.ofLp j) := by
    intro t i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    rw [hsol t, hp₂ t k, ← hsol₂, physicalMomMap_ofLp, spliceClusterMom_apply_right hdisj,
      map_erase_eq, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    dsimp only [θ_split]
    rw [hx₂ t k k', spliceClusterMom_apply_right hdisj]
  have hθ_tendsto : Tendsto (fun t ↦ θMap (x t, p t)) l (𝓝 θ_split) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hN : N = 0
    · subst hN
      exact Filter.Eventually.of_forall fun t ↦ by
        have heq : θMap (x t, p t) = θ_split := by ext i; exact Fin.elim0 i
        simpa [heq] using hε
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      let c : ℝ := Real.sqrt N * (N : ℝ)
      have hcpos : 0 < c := mul_pos (Real.sqrt_pos.mpr hNpos) hNpos
      let δ : ℝ := ε / (2 * c)
      have hδpos : 0 < δ := div_pos hε (by positivity)
      have hall₁ : ∀ᶠ t in l, ∀ i ∈ I₁, ∀ j ∈ I₂,
          |partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ_split.ofLp i - θ_split.ofLp j)| ≤ δ := by
        rw [Filter.eventually_all_finset]; intro i hi
        rw [Filter.eventually_all_finset]; intro j hj
        have ht := tendsto_partialX_comp_abs_atTop hdecay (hsep i hi j hj)
          (θ_split.ofLp i - θ_split.ofLp j)
        exact (Metric.tendsto_nhds.mp ht δ hδpos).mono fun t ht' ↦ by
          simpa [Real.dist_eq] using ht'.le
      have hall₂ : ∀ᶠ t in l, ∀ i ∈ I₂, ∀ j ∈ I₁,
          |partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ_split.ofLp i - θ_split.ofLp j)| ≤ δ := by
        rw [Filter.eventually_all_finset]; intro i hi
        rw [Filter.eventually_all_finset]; intro j hj
        have hsep' : Tendsto (fun t ↦ |(x t).ofLp i - (x t).ofLp j|) l atTop := by
          simpa only [abs_sub_comm] using hsep j hj i hi
        have ht := tendsto_partialX_comp_abs_atTop hdecay hsep' (θ_split.ofLp i - θ_split.ofLp j)
        exact (Metric.tendsto_nhds.mp ht δ hδpos).mono fun t ht' ↦ by
          simpa [Real.dist_eq] using ht'.le
      filter_upwards [hall₁, hall₂] with t ht₁ ht₂
      rw [dist_eq_norm]
      have hbnd := norm_sub_le_of_cluster_decoupling hdisj hunion hδpos.le
        (hcoerc t (θMap (x t, p t)) θ_split) (h1 t) (h2 t) ht₁ ht₂
      have hmul : Real.sqrt N * ((N : ℝ) * δ) = ε / 2 := by
        dsimp only [δ, c]; field_simp [hcpos.ne']
      linarith
  have hsum_θ_split : ∑ i : Fin N, (θ_split.ofLp i) ^ a =
      conservedCharge θMap₁ a (x₁, p₁) + conservedCharge θMap₂ a (x₂, p₂) := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
      conservedCharge_def, conservedCharge_def]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ by rw [spliceClusterMom_apply_left])
      (Finset.sum_congr rfl fun k _ ↦ by rw [spliceClusterMom_apply_right hdisj])
  have hsum_p : ∀ t, ∑ i : Fin N, ((p t).ofLp i) ^ a =
      (∑ k : Fin N₁, (p₁.ofLp k) ^ a) + ∑ k : Fin N₂, (p₂.ofLp k) ^ a := by
    intro t
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ by rw [hp₁ t k])
      (Finset.sum_congr rfl fun k _ ↦ by rw [hp₂ t k])
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (z.ofLp i) ^ a) := by
    fun_prop
  have hlim := (hcont.continuousAt.tendsto.comp hθ_tendsto).sub_const
    (conservedCharge θMap₁ a (x₁, p₁) + conservedCharge θMap₂ a (x₂, p₂))
  rw [Function.comp_def, hsum_θ_split, sub_self] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [chargeQuasiPotential_def, chargeQuasiPotential_def, chargeQuasiPotential_def,
    conservedCharge_def, conservedCharge_def, conservedCharge_def, hsum_p t]
  ring

/-- Short-range cluster decoupling for the energy quasi-potential $V^{[\psi]}$. -/
theorem tendsto_quasiPotential_cluster_split {N N₁ N₂ : ℕ} {ψ : ℝ × ℝ → ℝ}
    {ι : Type*} {l : Filter ι}
    (e₁ : Fin N₁ ↪ Fin N) (e₂ : Fin N₂ ↪ Fin N)
    (hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (hunion : Finset.univ.map e₁ ∪ Finset.univ.map e₂ = Finset.univ)
    {x p : ι → EuclideanSpace ℝ (Fin N)}
    {x₁ p₁ : EuclideanSpace ℝ (Fin N₁)} {x₂ p₂ : EuclideanSpace ℝ (Fin N₂)}
    {θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)}
    {θMap₁ : PhaseSpace N₁ → EuclideanSpace ℝ (Fin N₁)}
    {θMap₂ : PhaseSpace N₂ → EuclideanSpace ℝ (Fin N₂)}
    (hx₁ : ∀ t (k k' : Fin N₁), (x t).ofLp (e₁ k) - (x t).ofLp (e₁ k') = x₁.ofLp k - x₁.ofLp k')
    (hx₂ : ∀ t (k k' : Fin N₂), (x t).ofLp (e₂ k) - (x t).ofLp (e₂ k') = x₂.ofLp k - x₂.ofLp k')
    (hp₁ : ∀ t (k : Fin N₁), (p t).ofLp (e₁ k) = p₁.ofLp k)
    (hp₂ : ∀ t (k : Fin N₂), (p t).ofLp (e₂ k) = p₂.ofLp k)
    (hsol : ∀ t, physicalMomMap ψ (x t) (θMap (x t, p t)) = p t)
    (hsol₁ : physicalMomMap ψ x₁ (θMap₁ (x₁, p₁)) = p₁)
    (hsol₂ : physicalMomMap ψ x₂ (θMap₂ (x₂, p₂)) = p₂)
    (hcoerc : ∀ t θ θ', ‖θ - θ'‖ ≤ ‖physicalMomMap ψ (x t) θ - physicalMomMap ψ (x t) θ'‖)
    (hdecay : HasShortRangeDecay ψ)
    (hsep : ∀ i ∈ Finset.univ.map e₁, ∀ j ∈ Finset.univ.map e₂,
      Tendsto (fun t ↦ |(x t).ofLp i - (x t).ofLp j|) l atTop) :
    Tendsto (fun t ↦ quasiPotential θMap (x t, p t) -
      (quasiPotential θMap₁ (x₁, p₁) + quasiPotential θMap₂ (x₂, p₂))) l (𝓝 0) := by
  have hmul := (tendsto_chargeQuasiPotential_cluster_split e₁ e₂ hdisj hunion
    hx₁ hx₂ hp₁ hp₂ hsol hsol₁ hsol₂ hcoerc hdecay hsep 2).const_mul (1 / 2 : ℝ)
  norm_num at hmul
  refine hmul.congr fun t ↦ ?_
  rw [quasiPotential_def, quasiPotential_def, quasiPotential_def,
    deformedHamiltonian_def, deformedHamiltonian_def, deformedHamiltonian_def,
    chargeQuasiPotential_def, chargeQuasiPotential_def, chargeQuasiPotential_def,
    conservedCharge_def, conservedCharge_def, conservedCharge_def,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
  ring

/-! ### 2. Elastic and Factorised Many-Body Scattering -/

/-- Asymptotic directional separation of two particles with distinct asymptotic momenta
$\theta_i \neq \theta_j$ as $t \to \pm\infty$. -/
theorem tendsto_pos_sub_atTop_of_gt {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    {y₀ θ : EuclideanSpace ℝ (Fin N)} {x p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hrel : ∀ t : ℝ, IsCanonicalRelated ψ (x t, p t) (y₀ + t • θ, θ))
    (hbdd : ∃ C : ℝ, ∀ u Δθ : ℝ, |partialTheta ψ u Δθ| ≤ C)
    {i j : Fin N} (hθ : θ.ofLp j < θ.ofLp i) :
    Tendsto (fun t : ℝ ↦ (x t).ofLp i - (x t).ofLp j) atTop atTop ∧
    Tendsto (fun t : ℝ ↦ (x t).ofLp i - (x t).ofLp j) atBot atBot := by
  obtain ⟨C, hC⟩ := hbdd
  have hCnonneg : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  let B : ℝ := |y₀.ofLp i - y₀.ofLp j| + 2 * ((N : ℝ) * C)
  have hdiff : ∀ t : ℝ,
      |((x t).ofLp i - (x t).ofLp j) - (θ.ofLp i - θ.ofLp j) * t| ≤ B := by
    intro t
    have hy := (isCanonicalRelated_iff.mp (hrel t)).1
    have hyi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) hy
    have hyj := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp j) hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, asymptoticPosMap_ofLp] at hyi hyj
    set S₁ := ∑ k ∈ Finset.univ.erase i,
      partialTheta ψ ((x t).ofLp i - (x t).ofLp k) (θ.ofLp i - θ.ofLp k)
    set S₂ := ∑ k ∈ Finset.univ.erase j,
      partialTheta ψ ((x t).ofLp j - (x t).ofLp k) (θ.ofLp j - θ.ofLp k)
    have hcard₁ : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.univ.erase i).card_le_univ.trans_eq (Fintype.card_fin N)
    have hcard₂ : ((Finset.univ.erase j).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.univ.erase j).card_le_univ.trans_eq (Fintype.card_fin N)
    have hS₁ : |S₁| ≤ (N : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hC _ _).trans <| by
        simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
    have hS₂ : |S₂| ≤ (N : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hC _ _).trans <| by
        simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
    have heq : ((x t).ofLp i - (x t).ofLp j) - (θ.ofLp i - θ.ofLp j) * t =
        (y₀.ofLp i - y₀.ofLp j) - (S₁ - S₂) := by linarith
    rw [heq]
    calc |(y₀.ofLp i - y₀.ofLp j) - (S₁ - S₂)|
        ≤ |y₀.ofLp i - y₀.ofLp j| + |S₁ - S₂| := abs_sub _ _
      _ ≤ |y₀.ofLp i - y₀.ofLp j| + (|S₁| + |S₂|) := add_le_add_right (abs_sub _ _) _
      _ ≤ B := by dsimp only [B]; linarith
  have hΔθ : 0 < θ.ofLp i - θ.ofLp j := sub_pos.mpr hθ
  refine ⟨tendsto_atTop.mpr fun M ↦ ?_, tendsto_atBot.mpr fun M ↦ ?_⟩
  · filter_upwards [tendsto_atTop.mp (tendsto_id.const_mul_atTop hΔθ) (M + B)] with t ht
    dsimp only [id_eq] at ht
    linarith [(abs_le.mp (hdiff t)).1]
  · filter_upwards [tendsto_atBot.mp (Tendsto.const_mul_atBot hΔθ tendsto_id) (M - B)] with t ht
    dsimp only [id_eq] at ht
    linarith [(abs_le.mp (hdiff t)).2]

/-- Asymptotic separation `|(x t)_i - (x t)_j| → ∞` as `t → ±∞` for distinct particles `i ≠ j`
with distinct asymptotic momenta. -/
theorem tendsto_abs_pos_sub_atTop_and_atBot {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    {y₀ θ : EuclideanSpace ℝ (Fin N)} {x p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hrel : ∀ t : ℝ, IsCanonicalRelated ψ (x t, p t) (y₀ + t • θ, θ))
    (hdist : ∀ i j : Fin N, i ≠ j → θ.ofLp i ≠ θ.ofLp j)
    (hbdd : ∃ C : ℝ, ∀ u Δθ : ℝ, |partialTheta ψ u Δθ| ≤ C)
    {i j : Fin N} (hij : i ≠ j) :
    Tendsto (fun t : ℝ ↦ |(x t).ofLp i - (x t).ofLp j|) atTop atTop ∧
    Tendsto (fun t : ℝ ↦ |(x t).ofLp i - (x t).ofLp j|) atBot atTop := by
  rcases lt_or_gt_of_ne (hdist i j hij) with hlt | hgt
  · obtain ⟨htop, hbot⟩ := tendsto_pos_sub_atTop_of_gt hrel hbdd hlt
    exact ⟨(tendsto_abs_atTop_atTop.comp htop).congr fun t ↦ abs_sub_comm _ _,
      (tendsto_abs_atBot_atTop.comp hbot).congr fun t ↦ abs_sub_comm _ _⟩
  · obtain ⟨htop, hbot⟩ := tendsto_pos_sub_atTop_of_gt hrel hbdd hgt
    exact ⟨tendsto_abs_atTop_atTop.comp htop, tendsto_abs_atBot_atTop.comp hbot⟩

/-- Elastic momentum conservation: along a trajectory with distinct asymptotic momenta and
decaying $\partial_x\psi(\pm\infty, \Delta\theta) = 0$, every physical momentum converges to its
asymptotic rapidity $p_i(t) \to \theta_i$ as $t \to \pm\infty$. -/
theorem tendsto_momCoord_atTop_and_atBot {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    {y₀ θ : EuclideanSpace ℝ (Fin N)} {x p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hrel : ∀ t : ℝ, IsCanonicalRelated ψ (x t, p t) (y₀ + t • θ, θ))
    (hdist : ∀ i j : Fin N, i ≠ j → θ.ofLp i ≠ θ.ofLp j)
    (hbdd : ∃ C : ℝ, ∀ u Δθ : ℝ, |partialTheta ψ u Δθ| ≤ C)
    (hXdecay : ∀ Δθ : ℝ,
      Tendsto (fun u : ℝ ↦ partialX ψ u Δθ) atTop (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦ partialX ψ u Δθ) atBot (𝓝 0))
    (i : Fin N) :
    Tendsto (fun t : ℝ ↦ (p t).ofLp i) atTop (𝓝 (θ.ofLp i)) ∧
    Tendsto (fun t : ℝ ↦ (p t).ofLp i) atBot (𝓝 (θ.ofLp i)) := by
  have hp_eq : ∀ t : ℝ, (p t).ofLp i =
      θ.ofLp i + ∑ j ∈ Finset.univ.erase i,
        partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ.ofLp i - θ.ofLp j) := fun t ↦ by
    have hpi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i)
      (isCanonicalRelated_iff.mp (hrel t)).2
    simpa only [physicalMomMap_ofLp] using hpi
  have hterm : ∀ j ∈ Finset.univ.erase i,
      Tendsto (fun t : ℝ ↦
        partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ.ofLp i - θ.ofLp j)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        partialX ψ ((x t).ofLp i - (x t).ofLp j) (θ.ofLp i - θ.ofLp j)) atBot (𝓝 0) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨hXtop, hXbot⟩ := hXdecay (θ.ofLp i - θ.ofLp j)
    rcases lt_or_gt_of_ne (hdist i j hij) with hlt | hgt
    · obtain ⟨htop, hbot⟩ := tendsto_pos_sub_atTop_of_gt hrel hbdd hlt
      exact ⟨hXbot.comp ((tendsto_neg_atTop_atBot.comp htop).congr fun t ↦ neg_sub _ _),
        hXtop.comp ((tendsto_neg_atBot_atTop.comp hbot).congr fun t ↦ neg_sub _ _)⟩
    · obtain ⟨htop, hbot⟩ := tendsto_pos_sub_atTop_of_gt hrel hbdd hgt
      exact ⟨hXtop.comp htop, hXbot.comp hbot⟩
  refine ⟨?_, ?_⟩
  · have hsum := tendsto_finset_sum (Finset.univ.erase i) fun j hj ↦ (hterm j hj).1
    simp only [Finset.sum_const_zero] at hsum
    simpa [hp_eq] using hsum.const_add (θ.ofLp i)
  · have hsum := tendsto_finset_sum (Finset.univ.erase i) fun j hj ↦ (hterm j hj).2
    simp only [Finset.sum_const_zero] at hsum
    simpa [hp_eq] using hsum.const_add (θ.ofLp i)

/-- Evaluation of `twoBodyShift ψ Δθ` from asymptotic limits `L⁺ Δθ` and `L⁻ Δθ` of
`partialTheta ψ u Δθ` as `u → ±∞`. -/
theorem twoBodyShift_eq_sub_of_tendsto {ψ : ℝ × ℝ → ℝ} {Lplus Lminus : ℝ → ℝ} (Δθ : ℝ)
    (hLplus : Tendsto (fun u : ℝ ↦ partialTheta ψ u Δθ) atTop (𝓝 (Lplus Δθ)))
    (hLminus : Tendsto (fun u : ℝ ↦ partialTheta ψ u Δθ) atBot (𝓝 (Lminus Δθ))) :
    twoBodyShift ψ Δθ = Lplus Δθ - Lminus Δθ := by
  rw [twoBodyShift_def]
  exact (hLplus.sub (hLminus.comp tendsto_neg_atTop_atBot)).limUnder_eq

/-- Outgoing asymptotic spatial displacement $s_i^+$ of particle $i$. -/
def asympShiftPlus {N : ℕ} (Lplus Lminus : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  - ∑ j ∈ Finset.univ.erase i,
      if θ.ofLp j < θ.ofLp i then Lplus (θ.ofLp i - θ.ofLp j) else Lminus (θ.ofLp i - θ.ofLp j)

/-- Incoming asymptotic spatial displacement $s_i^-$ of particle $i$. -/
def asympShiftMinus {N : ℕ} (Lplus Lminus : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  - ∑ j ∈ Finset.univ.erase i,
      if θ.ofLp j < θ.ofLp i then Lminus (θ.ofLp i - θ.ofLp j) else Lplus (θ.ofLp i - θ.ofLp j)

/-- Factorised many-body scattering: the particle trajectories satisfy
$x_i(t) - (y_{0,i} + \theta_i t) \to s_i^\pm$ as $t \to \pm\infty$, and the total scattering
displacement $s_i^+ - s_i^-$ equals $\omega_i(\bm{\theta}) = \sum_{j \neq i}
\mathrm{sgn}(\theta_j - \theta_i)\varphi(\theta_i - \theta_j)$. -/
theorem factorised_scattering_shift {N : ℕ} {ψ : ℝ × ℝ → ℝ} {Lplus Lminus : ℝ → ℝ}
    {y₀ θ : EuclideanSpace ℝ (Fin N)} {x p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hrel : ∀ t : ℝ, IsCanonicalRelated ψ (x t, p t) (y₀ + t • θ, θ))
    (hdist : ∀ i j : Fin N, i ≠ j → θ.ofLp i ≠ θ.ofLp j)
    (hbdd : ∃ C : ℝ, ∀ u Δθ : ℝ, |partialTheta ψ u Δθ| ≤ C)
    (hLplus : ∀ Δθ : ℝ, Tendsto (fun u : ℝ ↦ partialTheta ψ u Δθ) atTop (𝓝 (Lplus Δθ)))
    (hLminus : ∀ Δθ : ℝ, Tendsto (fun u : ℝ ↦ partialTheta ψ u Δθ) atBot (𝓝 (Lminus Δθ)))
    (i : Fin N) :
    Tendsto (fun t : ℝ ↦ (x t).ofLp i - (y₀.ofLp i + θ.ofLp i * t)) atTop
      (𝓝 (asympShiftPlus Lplus Lminus θ i)) ∧
    Tendsto (fun t : ℝ ↦ (x t).ofLp i - (y₀.ofLp i + θ.ofLp i * t)) atBot
      (𝓝 (asympShiftMinus Lplus Lminus θ i)) ∧
    asympShiftPlus Lplus Lminus θ i - asympShiftMinus Lplus Lminus θ i =
      factorisedScatteringShift (twoBodyShift ψ) θ i := by
  have hx_eq : ∀ t : ℝ, (x t).ofLp i - (y₀.ofLp i + θ.ofLp i * t) =
      - ∑ j ∈ Finset.univ.erase i,
          partialTheta ψ ((x t).ofLp i - (x t).ofLp j) (θ.ofLp i - θ.ofLp j) := fun t ↦ by
    have hyi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i)
      (isCanonicalRelated_iff.mp (hrel t)).1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, asymptoticPosMap_ofLp] at hyi
    linarith
  have hterm : ∀ j ∈ Finset.univ.erase i,
      Tendsto (fun t : ℝ ↦ partialTheta ψ ((x t).ofLp i - (x t).ofLp j) (θ.ofLp i - θ.ofLp j))
        atTop (𝓝 (if θ.ofLp j < θ.ofLp i then Lplus (θ.ofLp i - θ.ofLp j)
          else Lminus (θ.ofLp i - θ.ofLp j))) ∧
      Tendsto (fun t : ℝ ↦ partialTheta ψ ((x t).ofLp i - (x t).ofLp j) (θ.ofLp i - θ.ofLp j))
        atBot (𝓝 (if θ.ofLp j < θ.ofLp i then Lminus (θ.ofLp i - θ.ofLp j)
          else Lplus (θ.ofLp i - θ.ofLp j))) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rcases lt_or_gt_of_ne (hdist i j hij) with hlt | hgt
    · have hnot : ¬ (θ.ofLp j < θ.ofLp i) := not_lt.mpr hlt.le
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      obtain ⟨htop, hbot⟩ := tendsto_pos_sub_atTop_of_gt hrel hbdd hlt
      exact ⟨(hLminus _).comp ((tendsto_neg_atTop_atBot.comp htop).congr fun t ↦ neg_sub _ _),
        (hLplus _).comp ((tendsto_neg_atBot_atTop.comp hbot).congr fun t ↦ neg_sub _ _)⟩
    · simp only [hgt, ↓reduceIte]
      obtain ⟨htop, hbot⟩ := tendsto_pos_sub_atTop_of_gt hrel hbdd hgt
      exact ⟨(hLplus _).comp htop, (hLminus _).comp hbot⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hx_eq, asympShiftPlus] using
      (tendsto_finset_sum (Finset.univ.erase i) fun j hj ↦ (hterm j hj).1).neg
  · simpa only [hx_eq, asympShiftMinus] using
      (tendsto_finset_sum (Finset.univ.erase i) fun j hj ↦ (hterm j hj).2).neg
  · rw [asympShiftPlus, asympShiftMinus, factorisedScatteringShift_def, neg_sub_neg,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [twoBodyShift_eq_sub_of_tendsto _ (hLplus _) (hLminus _)]
    rcases lt_or_gt_of_ne (hdist i j hij) with hlt | hgt
    · have hnot : ¬ (θ.ofLp j < θ.ofLp i) := not_lt.mpr hlt.le
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, realSign_pos (sub_pos.mpr hlt),
        one_mul]
    · simp only [hgt, ↓reduceIte, realSign_neg (sub_neg.mpr hgt)]
      ring

/-! ### 3. Constructive Realization of Arbitrary Symmetric Two-Body Shifts -/

/-- Constructive kernel $\psi(x, \theta) = \frac{x}{2\sqrt{x^2 + \alpha^2}} \int_0^\theta
\varphi(u)\,\mathrm{d}u$ realizing a prescribed symmetric two-body scattering shift $\varphi$. -/
@[expose] def realizedKernel (φ : ℝ → ℝ) (α : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 / (2 * Real.sqrt (z.1 ^ 2 + α ^ 2))) * ∫ u in (0 : ℝ)..z.2, φ u

lemma realizedKernel_def (φ : ℝ → ℝ) (α : ℝ) (z : ℝ × ℝ) :
    realizedKernel φ α z =
      (z.1 / (2 * Real.sqrt (z.1 ^ 2 + α ^ 2))) * ∫ u in (0 : ℝ)..z.2, φ u :=
  rfl

@[simp]
lemma realizedKernel_apply (φ : ℝ → ℝ) (α x θ : ℝ) :
    realizedKernel φ α (x, θ) =
      (x / (2 * Real.sqrt (x ^ 2 + α ^ 2))) * ∫ u in (0 : ℝ)..θ, φ u :=
  rfl

/-- Symmetry $\psi(-x, -\theta) = \psi(x, \theta)$ of `realizedKernel φ α` for any even
function $\varphi$. -/
theorem isSymmetricKernel_realizedKernel {φ : ℝ → ℝ} (hφ_even : Function.Even φ) (α : ℝ) :
    IsSymmetricKernel (realizedKernel φ α) := by
  rw [isSymmetricKernel_iff]
  intro x θ
  simp only [realizedKernel_apply, neg_sq]
  have hint : ∫ u in (0 : ℝ)..(-θ), φ u = - ∫ u in (0 : ℝ)..θ, φ u := by
    have hcomp := intervalIntegral.integral_comp_neg φ (a := (0 : ℝ)) (b := θ)
    have heven : ∫ u in (0 : ℝ)..θ, φ (-u) = ∫ u in (0 : ℝ)..θ, φ u :=
      intervalIntegral.integral_congr fun u _ ↦ hφ_even u
    rw [heven, neg_zero, intervalIntegral.integral_symm 0 (-θ)] at hcomp
    linarith
  rw [hint]
  ring

private lemma hasDerivAt_spatialStep {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u / (2 * Real.sqrt (u ^ 2 + α ^ 2)))
      (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2))) x := by
  have hpos : 0 < x ^ 2 + α ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (x ^ 2 + α ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + α ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (α ^ 2)
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt (u ^ 2 + α ^ 2))
      (2 * ((1 / (2 * Real.sqrt (x ^ 2 + α ^ 2))) * (2 * x))) x :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp x h1).const_mul 2
  refine ((hasDerivAt_id x).div h2 (by positivity)).congr_deriv ?_
  have hsq : Real.sqrt (x ^ 2 + α ^ 2) ^ 2 = x ^ 2 + α ^ 2 := Real.sq_sqrt hpos.le
  dsimp only [id_eq]
  field_simp [hsqrt.ne']
  nlinarith

private lemma tendsto_x_div_sqrt_add_sq {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + α ^ 2)) atTop (𝓝 1) := by
  have hsqrt_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + α ^ 2 / x ^ 2)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ α ^ 2 / x ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := α ^ 2)).div_atTop (tendsto_pow_atTop (by decide))
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).sqrt
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.sqrt (1 + α ^ 2 / x ^ 2)) atTop (𝓝 (1 / 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt_lim one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.ne'
  have hrewrite : x ^ 2 + α ^ 2 = x ^ 2 * (1 + α ^ 2 / x ^ 2) := by field_simp [hx2.ne']
  rw [hrewrite, Real.sqrt_mul hx2.le, Real.sqrt_sq hx.le]
  field_simp [hx.ne']

/-- Spatial partial derivative $\partial_x \psi(x, \theta)$ of `realizedKernel φ α`. -/
theorem partialX_realizedKernel (φ : ℝ → ℝ) {α : ℝ} (hα : α ≠ 0) (x θ : ℝ) :
    partialX (realizedKernel φ α) x θ =
      (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2))) * ∫ u in (0 : ℝ)..θ, φ u := by
  rw [partialX_def]
  exact ((hasDerivAt_spatialStep hα x).mul_const (∫ u in (0 : ℝ)..θ, φ u)).deriv

/-- Rapidity partial derivative $\partial_\theta \psi(x, \theta)$ of `realizedKernel φ α`. -/
theorem partialTheta_realizedKernel {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (α x θ : ℝ) :
    partialTheta (realizedKernel φ α) x θ = (x / (2 * Real.sqrt (x ^ 2 + α ^ 2))) * φ θ := by
  rw [partialTheta_def]
  have hint : HasDerivAt (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, φ u) (φ θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 θ)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hφ_cont.continuousAt
  exact (hint.const_mul (x / (2 * Real.sqrt (x ^ 2 + α ^ 2)))).deriv

/-- Mixed partial derivative $\partial_\theta \partial_x \psi(x, \theta)$ of
`realizedKernel φ α`. -/
theorem mixedPartial_realizedKernel {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {α : ℝ}
    (hα : α ≠ 0) (x θ : ℝ) :
    mixedPartial (realizedKernel φ α) x θ =
      (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2))) * φ θ := by
  rw [mixedPartial_def, partialTheta_def]
  have hfn : (fun v : ℝ ↦ Function.uncurry (partialX (realizedKernel φ α)) (x, v)) =
      fun v : ℝ ↦ (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2))) *
        ∫ u in (0 : ℝ)..v, φ u := funext fun v ↦ partialX_realizedKernel φ hα x v
  rw [hfn]
  have hint : HasDerivAt (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, φ u) (φ θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 θ)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hφ_cont.continuousAt
  exact (hint.const_mul _).deriv

/-- Short-range decay $|x|\,\partial_x \psi(x, \theta) \to 0$ as $|x| \to \infty$ for
`realizedKernel φ α` when $\alpha \neq 0$. -/
theorem hasShortRangeDecay_realizedKernel (φ : ℝ → ℝ) {α : ℝ} (hα : α ≠ 0) :
    HasShortRangeDecay (realizedKernel φ α) := by
  rw [hasShortRangeDecay_iff]
  intro θ
  have hbnd : ∀ x : ℝ, x ≠ 0 →
      |x| * (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2))) ≤
        α ^ 2 / (2 * x ^ 2) := by
    intro x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have h2 : |x| ≤ Real.sqrt (x ^ 2 + α ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg α))
    have hden : 2 * x ^ 2 * |x| ≤ 2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2) := by
      nlinarith [abs_pos.mpr hx]
    calc |x| * (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2)))
        = (|x| * α ^ 2) / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2)) := by ring
      _ ≤ (|x| * α ^ 2) / (2 * x ^ 2 * |x|) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = α ^ 2 / (2 * x ^ 2) := by
          have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
          field_simp [habs, hx]
  have hstep_top : Tendsto (fun x : ℝ ↦
      |x| * (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2)))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hdom : Tendsto (fun x : ℝ ↦ α ^ 2 / (2 * x ^ 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := α ^ 2)).div_atTop (Tendsto.const_mul_atTop (by norm_num) hsq)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ne_atTop 0).mono fun x hx ↦ hbnd x hx)
  have hstep_bot : Tendsto (fun x : ℝ ↦
      |x| * (α ^ 2 / (2 * (x ^ 2 + α ^ 2) * Real.sqrt (x ^ 2 + α ^ 2)))) atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr fun x ↦ neg_sq x
    have hdom : Tendsto (fun x : ℝ ↦ α ^ 2 / (2 * x ^ 2)) atBot (𝓝 0) :=
      (tendsto_const_nhds (x := α ^ 2)).div_atTop (Tendsto.const_mul_atTop (by norm_num) hsq)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ne_atBot 0).mono fun x hx ↦ hbnd x hx)
  refine ⟨?_, ?_⟩
  · have h := hstep_top.mul_const (∫ u in (0 : ℝ)..θ, φ u)
    rw [zero_mul] at h
    exact h.congr fun x ↦ by rw [partialX_realizedKernel φ hα x θ]; ring
  · have h := hstep_bot.mul_const (∫ u in (0 : ℝ)..θ, φ u)
    rw [zero_mul] at h
    exact h.congr fun x ↦ by rw [partialX_realizedKernel φ hα x θ]; ring

/-- Exact recovery of any continuous two-body scattering shift:
`twoBodyShift (realizedKernel φ α) θ = φ θ`. -/
theorem twoBodyShift_realizedKernel {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {α : ℝ}
    (hα : α ≠ 0) (θ : ℝ) :
    twoBodyShift (realizedKernel φ α) θ = φ θ := by
  rw [twoBodyShift_def]
  have hmul := (tendsto_x_div_sqrt_add_sq hα).mul_const (φ θ)
  rw [one_mul] at hmul
  have hlim : Tendsto (fun x : ℝ ↦
      partialTheta (realizedKernel φ α) x θ - partialTheta (realizedKernel φ α) (-x) θ)
      atTop (𝓝 (φ θ)) :=
    hmul.congr fun x ↦ by
      rw [partialTheta_realizedKernel hφ_cont α x θ, partialTheta_realizedKernel hφ_cont α (-x) θ,
        neg_sq]
      ring
  exact hlim.limUnder_eq

/-- Repulsive metric positivity: if $\varphi(\theta) \ge 0$ everywhere, then
$0 \le \partial_\theta \partial_x \psi(x, \theta)$ for `realizedKernel φ α`. -/
theorem mixedPartial_realizedKernel_nonneg {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nonneg : ∀ θ : ℝ, 0 ≤ φ θ) {α : ℝ} (hα : α ≠ 0) (x θ : ℝ) :
    0 ≤ mixedPartial (realizedKernel φ α) x θ := by
  rw [mixedPartial_realizedKernel hφ_cont hα x θ]
  have hpos : 0 < x ^ 2 + α ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (x ^ 2 + α ^ 2) := Real.sqrt_pos.mpr hpos
  exact mul_nonneg (by positivity) (hφ_nonneg θ)

/-- The Lieb–Liniger two-body scattering shift $\varphi_{\mathrm{LL}}(\theta) =
\frac{2c}{c^2 + \theta^2}$. -/
@[expose] def liebLinigerShift (c θ : ℝ) : ℝ :=
  2 * c / (c ^ 2 + θ ^ 2)

lemma liebLinigerShift_def (c θ : ℝ) :
    liebLinigerShift c θ = 2 * c / (c ^ 2 + θ ^ 2) :=
  rfl

@[simp]
lemma liebLinigerShift_apply (c θ : ℝ) :
    liebLinigerShift c θ = 2 * c / (c ^ 2 + θ ^ 2) :=
  rfl

/-- Explicit non-vacuous realization of the repulsive Lieb–Liniger shift ($c > 0$, $\alpha \neq 0$):
`realizedKernel (liebLinigerShift c) α` is a symmetric short-range kernel with two-body shift
$\varphi_{\mathrm{LL}}(\theta)$ and nonnegative mixed partial derivative. -/
theorem realizedKernel_liebLiniger_properties {c α : ℝ} (hc : 0 < c) (hα : α ≠ 0) :
    IsSymmetricKernel (realizedKernel (liebLinigerShift c) α) ∧
    HasShortRangeDecay (realizedKernel (liebLinigerShift c) α) ∧
    (∀ θ : ℝ, twoBodyShift (realizedKernel (liebLinigerShift c) α) θ = liebLinigerShift c θ) ∧
    (∀ x θ : ℝ, 0 ≤ mixedPartial (realizedKernel (liebLinigerShift c) α) x θ) := by
  have hcont : Continuous (liebLinigerShift c) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun θ ↦ by positivity
  have heven : Function.Even (liebLinigerShift c) := fun θ ↦ by simp [liebLinigerShift_apply]
  have hnonneg : ∀ θ : ℝ, 0 ≤ liebLinigerShift c θ := fun θ ↦ by
    rw [liebLinigerShift_apply]; positivity
  exact ⟨isSymmetricKernel_realizedKernel heven α,
    hasShortRangeDecay_realizedKernel (liebLinigerShift c) hα,
    fun θ ↦ twoBodyShift_realizedKernel hcont hα θ,
    fun x θ ↦ mixedPartial_realizedKernel_nonneg hcont hnonneg hα x θ⟩

/-! ### 4. Microscopic Dynamics, Two-Body Slowdown, and Fold Pair Creation -/

private lemma partialX_eq_fderiv_fst {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x θ : ℝ) :
    partialX ψ x θ = fderiv ℝ ψ (x, θ) (1, 0) := by
  have hdiff : DifferentiableAt ℝ ψ (x, θ) := (hψ.differentiable (by decide)).differentiableAt
  have hline : HasDerivAt (fun u : ℝ ↦ (u, θ)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x θ)
  rw [partialX_def]
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x hline).deriv

private lemma partialTheta_eq_fderiv_snd {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x θ : ℝ) :
    partialTheta ψ x θ = fderiv ℝ ψ (x, θ) (0, 1) := by
  have hdiff : DifferentiableAt ℝ ψ (x, θ) := (hψ.differentiable (by decide)).differentiableAt
  have hline : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  rw [partialTheta_def]
  exact (hdiff.hasFDerivAt.comp_hasDerivAt θ hline).deriv

/-- Schwarz symmetry $\partial_x \partial_\theta \psi(x, \theta) = \partial_\theta \partial_x
\psi(x, \theta)$ for twice continuously differentiable kernels. -/
theorem deriv_partialTheta_eq_mixedPartial {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (Δx Δθ : ℝ) :
    deriv (fun w : ℝ ↦ partialTheta ψ w Δθ) Δx = mixedPartial ψ Δx Δθ := by
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (Δx, Δθ) :=
    (hfderiv_c1.differentiable (by decide)).differentiableAt
  have hclm : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z v) (Δx, Δθ) w =
        fderiv ℝ (fderiv ℝ ψ) (Δx, Δθ) w v := by
    intro v w
    have h := congrArg (fun L ↦ L w)
      (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v (Δx, Δθ))).fderiv
    simpa using h
  have hdiff_fst : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (1, 0)) (Δx, Δθ) :=
    (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (Δx, Δθ))).differentiableAt
  have hdiff_snd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (0, 1)) (Δx, Δθ) :=
    (hfderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (Δx, Δθ))).differentiableAt
  have h1 : deriv (fun w : ℝ ↦ partialTheta ψ w Δθ) Δx =
      fderiv ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (0, 1)) (Δx, Δθ) (1, 0) := by
    have hfun : (fun w : ℝ ↦ partialTheta ψ w Δθ) = fun w : ℝ ↦ fderiv ℝ ψ (w, Δθ) (0, 1) :=
      funext fun w ↦ partialTheta_eq_fderiv_snd hψ w Δθ
    rw [hfun]
    have hline : HasDerivAt (fun w : ℝ ↦ (w, Δθ)) (1, 0) Δx :=
      (hasDerivAt_id Δx).prodMk (hasDerivAt_const Δx Δθ)
    exact (hdiff_snd.hasFDerivAt.comp_hasDerivAt Δx hline).deriv
  have h2 : mixedPartial ψ Δx Δθ =
      fderiv ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (1, 0)) (Δx, Δθ) (0, 1) := by
    rw [mixedPartial_def, partialTheta_def]
    have hfun : (fun v : ℝ ↦ Function.uncurry (partialX ψ) (Δx, v)) =
        fun v : ℝ ↦ fderiv ℝ ψ (Δx, v) (1, 0) :=
      funext fun v ↦ partialX_eq_fderiv_fst hψ Δx v
    rw [hfun]
    have hline : HasDerivAt (fun v : ℝ ↦ (Δx, v)) (0, 1) Δθ :=
      (hasDerivAt_const Δθ Δx).prodMk (hasDerivAt_id Δθ)
    exact (hdiff_fst.hasFDerivAt.comp_hasDerivAt Δθ hline).deriv
  rw [h1, h2, hclm (0, 1) (1, 0), hclm (1, 0) (0, 1)]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- Microscopic metric identity $\frac{\partial y_i}{\partial x_i}(\bm{x}, \bm{\theta}) =
K_i(\bm{x}, \bm{\theta})$. -/
theorem deriv_asymptoticPosMap_coord_eq_effectiveSpaceFactor {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (x θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    deriv (fun u : ℝ ↦
        (asymptoticPosMap ψ (WithLp.toLp 2 (Function.update x.ofLp i u)) θ).ofLp i)
      (x.ofLp i) = effectiveSpaceFactor ψ x θ i := by
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by decide)
  have hdiff_pT : ∀ Δθ : ℝ, Differentiable ℝ (fun w : ℝ ↦ partialTheta ψ w Δθ) := by
    intro Δθ w
    have hfun : (fun u : ℝ ↦ partialTheta ψ u Δθ) = fun u : ℝ ↦ fderiv ℝ ψ (u, Δθ) (0, 1) :=
      funext fun u ↦ partialTheta_eq_fderiv_snd hψ u Δθ
    rw [hfun]
    have hdiff_snd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (0, 1)) (w, Δθ) :=
      ((hfderiv_c1.clm_apply contDiff_const).differentiable (by decide)).differentiableAt
    have hline : HasDerivAt (fun u : ℝ ↦ (u, Δθ)) (1, 0) w :=
      (hasDerivAt_id w).prodMk (hasDerivAt_const w Δθ)
    exact (hdiff_snd.hasFDerivAt.comp_hasDerivAt w hline).differentiableAt
  have hfun : (fun u : ℝ ↦
      (asymptoticPosMap ψ (WithLp.toLp 2 (Function.update x.ofLp i u)) θ).ofLp i) =
      fun u : ℝ ↦ u + ∑ j ∈ Finset.univ.erase i,
        partialTheta ψ (u - x.ofLp j) (θ.ofLp i - θ.ofLp j) := by
    ext u
    rw [asymptoticPosMap_ofLp]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun, effectiveSpaceFactor_def]
  have hsum_deriv : HasDerivAt (fun u : ℝ ↦ ∑ j ∈ Finset.univ.erase i,
      partialTheta ψ (u - x.ofLp j) (θ.ofLp i - θ.ofLp j))
      (∑ j ∈ Finset.univ.erase i,
        mixedPartial ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j)) (x.ofLp i) := by
    have h1 := HasDerivAt.sum (u := Finset.univ.erase i) fun j _ ↦ by
      have hcomp := (hdiff_pT (θ.ofLp i - θ.ofLp j) (x.ofLp i - x.ofLp j)).hasDerivAt.comp
        (x.ofLp i) ((hasDerivAt_id (x.ofLp i)).sub_const (x.ofLp j))
      rw [mul_one, deriv_partialTheta_eq_mixedPartial hψ] at hcomp
      exact hcomp
    convert h1 using 1
    ext u
    simp
  exact ((hasDerivAt_id (x.ofLp i)).add hsum_deriv).deriv

/-- Antisymmetry $\partial_\theta \psi(-x, -\theta) = -\partial_\theta \psi(x, \theta)$ of
the rapidity derivative for an inversion-symmetric kernel. -/
theorem partialTheta_neg_neg_of_isSymmetricKernel {ψ : ℝ × ℝ → ℝ}
    (hsym : IsSymmetricKernel ψ) {Δx Δθ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun v : ℝ ↦ ψ (Δx, v)) Δθ) :
    partialTheta ψ (-Δx) (-Δθ) = - partialTheta ψ Δx Δθ := by
  rw [partialTheta_def, partialTheta_def]
  have hfun : (fun v : ℝ ↦ ψ (-Δx, v)) = fun v : ℝ ↦ ψ (Δx, -v) := funext fun v ↦ by
    simpa only [neg_neg] using (isSymmetricKernel_iff.mp hsym) Δx (-v)
  rw [hfun]
  have hdiff' : DifferentiableAt ℝ (fun v : ℝ ↦ ψ (Δx, v)) (-(-Δθ)) := by
    simpa only [neg_neg] using hdiff
  have hcomp := (hdiff'.hasDerivAt.comp (-Δθ) (hasDerivAt_neg (-Δθ))).deriv
  simp only [neg_neg, mul_neg, mul_one] at hcomp
  exact hcomp

/-- Two-body center-of-mass invariance $y_0 + y_1 = x_0 + x_1$ for symmetric kernels. -/
theorem twoBody_centerOfMass_invariant {ψ : ℝ × ℝ → ℝ} (hsym : IsSymmetricKernel ψ)
    (x θ : EuclideanSpace ℝ (Fin 2))
    (hdiff : DifferentiableAt ℝ (fun v : ℝ ↦ ψ (x.ofLp 0 - x.ofLp 1, v))
      (θ.ofLp 0 - θ.ofLp 1)) :
    (asymptoticPosMap ψ x θ).ofLp 0 + (asymptoticPosMap ψ x θ).ofLp 1 =
      x.ofLp 0 + x.ofLp 1 := by
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [asymptoticPosMap_ofLp, asymptoticPosMap_ofLp, he0, he1,
    Finset.sum_singleton, Finset.sum_singleton,
    show x.ofLp 1 - x.ofLp 0 = -(x.ofLp 0 - x.ofLp 1) by ring,
    show θ.ofLp 1 - θ.ofLp 0 = -(θ.ofLp 0 - θ.ofLp 1) by ring,
    partialTheta_neg_neg_of_isSymmetricKernel hsym hdiff]
  ring

/-- Two-body relative coordinate equation
$y_0 - y_1 = (x_0 - x_1) + 2\,\partial_\theta\psi(x_0 - x_1, \theta_0 - \theta_1)$
for symmetric kernels. -/
theorem twoBody_relativePos_eq {ψ : ℝ × ℝ → ℝ} (hsym : IsSymmetricKernel ψ)
    (x θ : EuclideanSpace ℝ (Fin 2))
    (hdiff : DifferentiableAt ℝ (fun v : ℝ ↦ ψ (x.ofLp 0 - x.ofLp 1, v))
      (θ.ofLp 0 - θ.ofLp 1)) :
    (asymptoticPosMap ψ x θ).ofLp 0 - (asymptoticPosMap ψ x θ).ofLp 1 =
      (x.ofLp 0 - x.ofLp 1) +
        2 * partialTheta ψ (x.ofLp 0 - x.ofLp 1) (θ.ofLp 0 - θ.ofLp 1) := by
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [asymptoticPosMap_ofLp, asymptoticPosMap_ofLp, he0, he1,
    Finset.sum_singleton, Finset.sum_singleton,
    show x.ofLp 1 - x.ofLp 0 = -(x.ofLp 0 - x.ofLp 1) by ring,
    show θ.ofLp 1 - θ.ofLp 0 = -(θ.ofLp 0 - θ.ofLp 1) by ring,
    partialTheta_neg_neg_of_isSymmetricKernel hsym hdiff]
  ring

/-- Repulsive two-body slowdown: when $\partial_\theta \partial_x \psi \ge 0$ and
$\theta_1 < \theta_0$, the relative velocity satisfies $0 < \dot{r}(t) \le \theta_0 - \theta_1$. -/
theorem twoBody_relative_velocity_le {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hsym : IsSymmetricKernel ψ) {y₀ θ : EuclideanSpace ℝ (Fin 2)}
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hrel : ∀ t : ℝ, IsCanonicalRelated ψ (x t, p t) (y₀ + t • θ, θ))
    {t : ℝ}
    (hr_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (x s).ofLp 0 - (x s).ofLp 1) t)
    (hK : 0 ≤ mixedPartial ψ ((x t).ofLp 0 - (x t).ofLp 1) (θ.ofLp 0 - θ.ofLp 1))
    (hθ : θ.ofLp 1 < θ.ofLp 0) :
    0 < deriv (fun s : ℝ ↦ (x s).ofLp 0 - (x s).ofLp 1) t ∧
    deriv (fun s : ℝ ↦ (x s).ofLp 0 - (x s).ofLp 1) t ≤ θ.ofLp 0 - θ.ofLp 1 := by
  set r : ℝ → ℝ := fun s ↦ (x s).ofLp 0 - (x s).ofLp 1
  set Δy₀ : ℝ := y₀.ofLp 0 - y₀.ofLp 1
  set Δθ : ℝ := θ.ofLp 0 - θ.ofLp 1
  have hdiff_v : ∀ s : ℝ, DifferentiableAt ℝ (fun v : ℝ ↦ ψ (r s, v)) Δθ := by
    intro s
    have hdiffψ : DifferentiableAt ℝ ψ (r s, Δθ) :=
      (hψ.differentiable (by decide)).differentiableAt
    have hline : HasDerivAt (fun v : ℝ ↦ (r s, v)) (0, 1) Δθ :=
      (hasDerivAt_const Δθ (r s)).prodMk (hasDerivAt_id Δθ)
    exact (hdiffψ.hasFDerivAt.comp_hasDerivAt Δθ hline).differentiableAt
  have heq : ∀ s : ℝ, Δy₀ + Δθ * s = r s + 2 * partialTheta ψ (r s) Δθ := by
    intro s
    have hy := (isCanonicalRelated_iff.mp (hrel s)).1
    have hy0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hy
    have hy1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy0 hy1
    have hrel_s := twoBody_relativePos_eq hsym (x s) θ (hdiff_v s)
    dsimp only [r, Δy₀, Δθ]; linarith
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by decide)
  have hdiff_pT : DifferentiableAt ℝ (fun w : ℝ ↦ partialTheta ψ w Δθ) (r t) := by
    have hfun : (fun u : ℝ ↦ partialTheta ψ u Δθ) = fun u : ℝ ↦ fderiv ℝ ψ (u, Δθ) (0, 1) :=
      funext fun u ↦ partialTheta_eq_fderiv_snd hψ u Δθ
    rw [hfun]
    have hdiff_snd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (0, 1)) (r t, Δθ) :=
      ((hfderiv_c1.clm_apply contDiff_const).differentiable (by decide)).differentiableAt
    have hline : HasDerivAt (fun u : ℝ ↦ (u, Δθ)) (1, 0) (r t) :=
      (hasDerivAt_id (r t)).prodMk (hasDerivAt_const (r t) Δθ)
    exact (hdiff_snd.hasFDerivAt.comp_hasDerivAt (r t) hline).differentiableAt
  have hlhs : HasDerivAt (fun s : ℝ ↦ Δy₀ + Δθ * s) Δθ t := by
    simpa using ((hasDerivAt_id t).const_mul Δθ).const_add Δy₀
  have hrhs : HasDerivAt (fun s : ℝ ↦ r s + 2 * partialTheta ψ (r s) Δθ)
      (deriv r t * (1 + 2 * mixedPartial ψ (r t) Δθ)) t := by
    have hcomp := (hdiff_pT.hasDerivAt.comp t hr_diff.hasDerivAt).const_mul 2
    rw [deriv_partialTheta_eq_mixedPartial hψ] at hcomp
    exact (hr_diff.hasDerivAt.add hcomp).congr_deriv (by ring)
  rw [funext heq] at hlhs
  have hvel_eq : deriv r t * (1 + 2 * mixedPartial ψ (r t) Δθ) = Δθ := hrhs.unique hlhs
  have hΔθpos : 0 < Δθ := sub_pos.mpr hθ
  have hfac : 1 ≤ 1 + 2 * mixedPartial ψ (r t) Δθ := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Explicit negative-shift kernel $\psi(x, \theta) = \frac{x}{\sqrt{x^2 + 1}}\,2\arctan(-\theta)$
($c = -1, \alpha = 1$) exhibiting multivalued fold pair creation/annihilation. -/
@[expose] def foldWitnessKernel (z : ℝ × ℝ) : ℝ :=
  (z.1 / Real.sqrt (z.1 ^ 2 + 1)) * (2 * Real.arctan (-z.2))

lemma foldWitnessKernel_def (z : ℝ × ℝ) :
    foldWitnessKernel z = (z.1 / Real.sqrt (z.1 ^ 2 + 1)) * (2 * Real.arctan (-z.2)) :=
  rfl

@[simp]
lemma foldWitnessKernel_apply (x θ : ℝ) :
    foldWitnessKernel (x, θ) = (x / Real.sqrt (x ^ 2 + 1)) * (2 * Real.arctan (-θ)) :=
  rfl

/-- `foldWitnessKernel` is inversion-symmetric. -/
theorem isSymmetricKernel_foldWitnessKernel : IsSymmetricKernel foldWitnessKernel := by
  rw [isSymmetricKernel_iff]
  intro x θ
  simp only [foldWitnessKernel_apply, neg_sq, neg_neg, Real.arctan_neg]
  ring

/-- Explicit rapidity derivative of `foldWitnessKernel`. -/
theorem partialTheta_foldWitnessKernel (x θ : ℝ) :
    partialTheta foldWitnessKernel x θ =
      (x / Real.sqrt (x ^ 2 + 1)) * (-2 / (1 + θ ^ 2)) := by
  rw [partialTheta_def]
  have h1 : HasDerivAt (fun v : ℝ ↦ 2 * Real.arctan (-v)) (-2 / (1 + θ ^ 2)) θ := by
    have hcomp := ((Real.hasDerivAt_arctan (-θ)).comp θ (hasDerivAt_neg θ)).const_mul 2
    refine hcomp.congr_deriv ?_
    rw [neg_sq]; ring
  exact (h1.const_mul (x / Real.sqrt (x ^ 2 + 1))).deriv

/-- `foldWitnessKernel` has strictly negative two-body scattering shift. -/
theorem twoBodyShift_foldWitnessKernel_neg (Δθ : ℝ) :
    twoBodyShift foldWitnessKernel Δθ < 0 := by
  rw [twoBodyShift_def]
  have hmul := (tendsto_x_div_sqrt_add_sq one_ne_zero).mul_const (-4 / (1 + Δθ ^ 2))
  rw [one_mul] at hmul
  have hlim : Tendsto (fun x : ℝ ↦
      partialTheta foldWitnessKernel x Δθ - partialTheta foldWitnessKernel (-x) Δθ)
      atTop (𝓝 (-4 / (1 + Δθ ^ 2))) :=
    hmul.congr fun x ↦ by
      rw [partialTheta_foldWitnessKernel x Δθ, partialTheta_foldWitnessKernel (-x) Δθ, neg_sq]
      ring
  rw [hlim.limUnder_eq]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- Exact three-branch multivalued fold witness for `foldWitnessKernel`: at relative momentum
$\theta_0 - \theta_1 = 1$, three distinct relative positions $r_1 = -\sqrt{3} < 0 = r_0 <
\sqrt{3} = r_2$ map to the identical asymptotic coordinate $\bm{y} = (0, 0)$. -/
theorem foldWitnessKernel_three_solutions_at_zero :
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), -(1 / 2 : ℝ)]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.sqrt 3 / 2), Real.sqrt 3 / 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), (0 : ℝ)]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, -(Real.sqrt 3 / 2)]
    θ.ofLp 1 < θ.ofLp 0 ∧
    x₁.ofLp 0 - x₁.ofLp 1 < 0 ∧
    x₀.ofLp 0 - x₀.ofLp 1 = 0 ∧
    0 < x₂.ofLp 0 - x₂.ofLp 1 ∧
    asymptoticPosMap foldWitnessKernel x₁ θ = asymptoticPosMap foldWitnessKernel x₀ θ ∧
    asymptoticPosMap foldWitnessKernel x₀ θ = asymptoticPosMap foldWitnessKernel x₂ θ := by
  intro θ x₁ x₀ x₂
  have hΔθ : θ.ofLp 0 - θ.ofLp 1 = 1 := by dsimp [θ]; norm_num
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt4 : Real.sqrt (Real.sqrt 3 ^ 2 + 1) = 2 := by
    rw [Real.sq_sqrt (by norm_num), show (3 : ℝ) + 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun v : ℝ ↦ foldWitnessKernel (x.ofLp 0 - x.ofLp 1, v))
        (θ.ofLp 0 - θ.ofLp 1) := by
    intro x
    have h1 : HasDerivAt (fun v : ℝ ↦ 2 * Real.arctan (-v))
        (-2 / (1 + (θ.ofLp 0 - θ.ofLp 1) ^ 2)) (θ.ofLp 0 - θ.ofLp 1) := by
      have hcomp := ((Real.hasDerivAt_arctan (-(θ.ofLp 0 - θ.ofLp 1))).comp
        (θ.ofLp 0 - θ.ofLp 1) (hasDerivAt_neg _)).const_mul 2
      refine hcomp.congr_deriv ?_
      rw [neg_sq]; ring
    exact (h1.const_mul ((x.ofLp 0 - x.ofLp 1) /
      Real.sqrt ((x.ofLp 0 - x.ofLp 1) ^ 2 + 1))).differentiableAt
  have hy_zero : ∀ x : EuclideanSpace ℝ (Fin 2),
      x.ofLp 0 + x.ofLp 1 = 0 →
      (x.ofLp 0 - x.ofLp 1) + 2 * partialTheta foldWitnessKernel (x.ofLp 0 - x.ofLp 1) 1 = 0 →
      asymptoticPosMap foldWitnessKernel x θ = 0 := by
    intro x hcom hrel
    have h1 := twoBody_centerOfMass_invariant isSymmetricKernel_foldWitnessKernel x θ (hdiff x)
    have h2 := twoBody_relativePos_eq isSymmetricKernel_foldWitnessKernel x θ (hdiff x)
    rw [hΔθ] at h2
    ext i
    fin_cases i
    · change (asymptoticPosMap foldWitnessKernel x θ).ofLp 0 = 0; linarith
    · change (asymptoticPosMap foldWitnessKernel x θ).ofLp 1 = 0; linarith
  have hr₁ : x₁.ofLp 0 - x₁.ofLp 1 = -Real.sqrt 3 := by dsimp [x₁]; ring
  have hr₀ : x₀.ofLp 0 - x₀.ofLp 1 = 0 := by dsimp [x₀]; norm_num
  have hr₂ : x₂.ofLp 0 - x₂.ofLp 1 = Real.sqrt 3 := by dsimp [x₂]; ring
  have hy₁ : asymptoticPosMap foldWitnessKernel x₁ θ = 0 := by
    refine hy_zero x₁ (by dsimp [x₁]; ring) ?_
    rw [hr₁, partialTheta_foldWitnessKernel, neg_sq, hsqrt4]; ring
  have hy₀ : asymptoticPosMap foldWitnessKernel x₀ θ = 0 := by
    refine hy_zero x₀ (by dsimp [x₀]; norm_num) ?_
    rw [hr₀, partialTheta_foldWitnessKernel]; norm_num
  have hy₂ : asymptoticPosMap foldWitnessKernel x₂ θ = 0 := by
    refine hy_zero x₂ (by dsimp [x₂]; ring) ?_
    rw [hr₂, partialTheta_foldWitnessKernel, hsqrt4]; ring
  exact ⟨by dsimp [θ]; norm_num, by linarith, hr₀, by linarith,
    by rw [hy₁, hy₀], by rw [hy₀, hy₂]⟩

/-- Open interval of relative asymptotic positions $y_{12} \in (1 - \sqrt{2}, \sqrt{2} - 1)$
admitting three strictly ordered relative positions $r_1 < r_0 < r_2$ ($r_1 < 0 < r_2$) solving
the two-body relation $r + 2\,\partial_\theta \psi(r, 1) = y_{12}$ for `foldWitnessKernel`. -/
theorem foldWitnessKernel_three_roots_on_interval {yRel : ℝ}
    (hy : yRel ∈ Set.Ioo (1 - Real.sqrt 2) (Real.sqrt 2 - 1)) :
    ∃ r₁ r₀ r₂ : ℝ, r₁ < 0 ∧ 0 < r₂ ∧
      r₁ < r₀ ∧ r₀ < r₂ ∧
      r₁ + 2 * partialTheta foldWitnessKernel r₁ 1 = yRel ∧
      r₀ + 2 * partialTheta foldWitnessKernel r₀ 1 = yRel ∧
      r₂ + 2 * partialTheta foldWitnessKernel r₂ 1 = yRel := by
  let g : ℝ → ℝ := fun r ↦ r + 2 * partialTheta foldWitnessKernel r 1
  have hg_formula : ∀ r : ℝ, g r = r * (1 - 2 / Real.sqrt (r ^ 2 + 1)) := fun r ↦ by
    dsimp only [g]; rw [partialTheta_foldWitnessKernel]; ring
  have hg_cont : Continuous g := by
    rw [show g = fun r : ℝ ↦ r * (1 - 2 / Real.sqrt (r ^ 2 + 1)) from funext hg_formula]
    refine continuous_id.mul (continuous_const.sub (continuous_const.div ?_ fun r ↦ ?_))
    · exact ((continuous_pow 2).add continuous_const).sqrt
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt9 : Real.sqrt ((2 * Real.sqrt 2) ^ 2 + 1) = 3 := by
    have h9 : (2 * Real.sqrt 2) ^ 2 + 1 = 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsqrt2_lt3 : Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
  have hg_neg_outer : g (-(2 * Real.sqrt 2)) = -(2 / 3) * Real.sqrt 2 := by
    rw [hg_formula, neg_sq, hsqrt9]; ring
  have hg_neg_one : g (-1) = Real.sqrt 2 - 1 := by
    rw [hg_formula, show Real.sqrt ((-1 : ℝ) ^ 2 + 1) = Real.sqrt 2 by norm_num]
    field_simp [hne2]; nlinarith
  have hg_one : g 1 = 1 - Real.sqrt 2 := by
    rw [hg_formula, show Real.sqrt ((1 : ℝ) ^ 2 + 1) = Real.sqrt 2 by norm_num]
    field_simp [hne2]; nlinarith
  have hg_pos_outer : g (2 * Real.sqrt 2) = (2 / 3) * Real.sqrt 2 := by
    rw [hg_formula, hsqrt9]; ring
  rw [Set.mem_Ioo] at hy
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    (intermediate_value_Icc (by linarith : -(2 * Real.sqrt 2) ≤ -1) hg_cont.continuousOn)
      (⟨by linarith [hy.1, hg_neg_outer, hsqrt2_lt3], by linarith [hy.2, hg_neg_one]⟩ :
        yRel ∈ Set.Icc (g (-(2 * Real.sqrt 2))) (g (-1)))
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    (intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hg_cont.continuousOn)
      (⟨by linarith [hy.1, hg_one], by linarith [hy.2, hg_neg_one]⟩ :
        yRel ∈ Set.Icc (g 1) (g (-1)))
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
    (intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 2 * Real.sqrt 2) hg_cont.continuousOn)
      (⟨by linarith [hy.1, hg_one], by linarith [hy.2, hg_pos_outer, hsqrt2_lt3]⟩ :
        yRel ∈ Set.Icc (g 1) (g (2 * Real.sqrt 2)))
  have hr₁_lt : r₁ < -1 := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by
    have : g (-1) = yRel := h ▸ hr₁_eq; linarith [hy.2, hg_neg_one]
  have h_neg_one_lt : -1 < r₀ := lt_of_le_of_ne hr₀_mem.1 fun h ↦ by
    have : g (-1) = yRel := h.symm ▸ hr₀_eq; linarith [hy.2, hg_neg_one]
  have hr₀_lt : r₀ < 1 := lt_of_le_of_ne hr₀_mem.2 fun h ↦ by
    have : g 1 = yRel := h ▸ hr₀_eq; linarith [hy.1, hg_one]
  have h_one_lt : 1 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    have : g 1 = yRel := h.symm ▸ hr₂_eq; linarith [hy.1, hg_one]
  exact ⟨r₁, r₀, r₂, by linarith, by linarith, by linarith, by linarith,
    hr₁_eq, hr₀_eq, hr₂_eq⟩

end

end Papers.arxiv_2311_06369
